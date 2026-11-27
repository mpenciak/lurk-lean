module

public import Lurk.VM.StepCircuit
public import LurkProofs.VM.Collision
public import LurkProofs.VM.StepOps
public import LurkProofs.VM.StepRules
public import LurkProofs.Lang.BigStep
public import LurkProofs.PublicInput
public import LurkProofs.Compiler

/-! # Top-Level Soundness, Completeness, and `BigStep` Bridge for `lurkStepCircuit` (`E5f`, `D60`, `R10`). -/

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
  intro h s v hco; unfold Store.toCommOracle at hco; revert hco; split
  · intro hco; cases hco
  · rename_i s' p' hget; intro hco; cases hco; exact (Classical.choose_spec (hCons.2 h s p' hget)).2.2.2

theorem Store.toCommOracle_wellFormed (store : Store) (hCons : Store.Consistent store) :
    CommOracle.WellFormed (Store.toCommOracle store hCons) := by
  refine ⟨Store.toCommOracle_valid store hCons, fun h s v hco => ?_⟩
  unfold Store.toCommOracle at hco; revert hco; split
  · intro hco; cases hco
  · rename_i s' p' hget; intro hco; cases hco
    have hspec := Classical.choose_spec (hCons.2 h s p' hget); exact ⟨hspec.1, hspec.2.1⟩

theorem Store.toCommOracle_matches (store : Store) (hCons : Store.Consistent store) :
    Store.MatchesOracle store (Store.toCommOracle store hCons) := by
  intro h s v hco; unfold Store.toCommOracle at hco; revert hco; split
  · intro hco; cases hco
  · rename_i s' p' hget; intro hco; cases hco
    rw [(Classical.choose_spec (hCons.2 h s p' hget)).2.2.1]; exact hget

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
    (hnone : co d = none) : LurkProofs.Lang.OracleExtends co (CommOracle.extendAt co d sec v) := by
  intro h p hco; have hne : h ≠ d := fun heq => by subst heq; rw [hnone] at hco; cases hco
  simp [CommOracle.extendAt, hne, hco]

theorem CommOracle.extendAt_wellFormed {co : Lang.CommOracle} (hCoWF : CommOracle.WellFormed co)
    {d sec : VestaFp} {v : Lang.Val} (hwf : Lang.Val.WellFormed v) (hss : Val.ShortSyms v)
    (hhash : Lang.commitHash sec v = d) : CommOracle.WellFormed (CommOracle.extendAt co d sec v) := by
  refine ⟨fun h s v' hget => ?_, fun h s v' hget => ?_⟩ <;>
    (unfold CommOracle.extendAt at hget; split_ifs at hget with heq)
  · cases hget; exact heq ▸ hhash
  · exact hCoWF.1 h s v' hget
  · cases hget; exact ⟨hwf, hss⟩
  · exact hCoWF.2 h s v' hget

/-- Store readiness for a single `stepValCont` transition on value `v` and continuation `k`. -/
def ValContStoreReady (store : Store) (co : Lang.CommOracle) (v : Lang.Val) : Lang.Cont → Prop
  | .outermost | .terminal | .error | .lookup _ _ => True
  | .arg argE savedEnv k' =>
      storeHasPair store (Lang.mkPair (Lang.encodeExpr argE) (Lang.encodeEnv savedEnv)) (Lang.encodeCont k') ∧
      storeHasPair store (Lang.encodeExpr argE) (Lang.encodeEnv savedEnv)
  | .func fnVal k' =>
      storeHasPair store (Lang.encodeVal fnVal) (Lang.encodeCont k') ∧
      (∀ body cEnv, fnVal = .closure body cEnv → storeHasPair store (Lang.encodeExpr body) (Lang.encodeEnv cEnv)) ∧
      (∀ fnBody cEnv, fnVal = .recClosure fnBody cEnv → storeHasPair store (Lang.encodeExpr fnBody) (Lang.encodeEnv cEnv))
  | .let_ body savedEnv k' =>
      storeHasPair store (Lang.mkPair (Lang.encodeExpr body) (Lang.encodeEnv savedEnv)) (Lang.encodeCont k') ∧
      storeHasPair store (Lang.encodeExpr body) (Lang.encodeEnv savedEnv)
  | .if_ t e savedEnv k' =>
      storeHasPair store (Lang.mkPair (Lang.mkPair (Lang.encodeExpr t) (Lang.encodeExpr e)) (Lang.encodeEnv savedEnv)) (Lang.encodeCont k') ∧
      storeHasPair store (Lang.mkPair (Lang.encodeExpr t) (Lang.encodeExpr e)) (Lang.encodeEnv savedEnv) ∧
      storeHasPair store (Lang.encodeExpr t) (Lang.encodeExpr e)
  | .unop op k' =>
      storeHasPair store (op1Ptr op) (Lang.encodeCont k') ∧
      ((op = .car ∨ op = .cdr) → ∀ a d, v = .cons a d → storeHasPair store (Lang.encodeVal a) (Lang.encodeVal d)) ∧
      ((op = .open_ ∨ op = .secret) → ∀ h, (v = .comm h ∨ v = .num h) →
        ∃ s v', co h = some (s, v') ∧ store.comms[h]? = some (s, Lang.encodeVal v'))
  | .binop1 op a2 savedEnv k' =>
      storeHasPair store (Lang.mkPair (op2Ptr op) (Lang.encodeExpr a2)) (Lang.mkPair (Lang.encodeEnv savedEnv) (Lang.encodeCont k')) ∧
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

def oracleStepQueries (co : Lang.CommOracle) (st : Lang.State) : List (Vector VestaFp 5) :=
  match st.control, st.cont with
  | .expr (.val (.comm d)), .unop .open_ _ | .expr (.val (.num d)), .unop .open_ _
  | .expr (.val (.comm d)), .unop .secret _ | .expr (.val (.num d)), .unop .secret _ =>
    match co d with | some (s, v) => [commPermInput s (Lang.encodeVal v)] | none => []
  | _, _ => []

theorem allActiveDomainTags_oracleStepQueries (co : Lang.CommOracle) (st : Lang.State) :
    AllActiveDomainTags (oracleStepQueries co st) := by
  rcases st with ⟨ctrl, _, k⟩
  cases ctrl with
  | lookup _ => exact allActiveDomainTags_nil
  | expr e => cases e with
    | val v => cases v with
      | comm d | num d => cases k with
        | unop op _ => cases op with
          | open_ | secret =>
            unfold oracleStepQueries; dsimp only
            cases co d with
            | none => exact allActiveDomainTags_nil
            | some p => exact allActiveDomainTags_cons (isActiveDomainTag_comm p.1 (Lang.encodeVal p.2)) allActiveDomainTags_nil
          | _ => exact allActiveDomainTags_nil
        | _ => exact allActiveDomainTags_nil
      | _ => exact allActiveDomainTags_nil
    | _ => exact allActiveDomainTags_nil

def eqStepQueries (st : Lang.State) : List (Vector VestaFp 5) :=
  match st.control, st.cont with
  | .expr (.val v), .binop2 .eq v1 _ => if v1 = v then [] else valQueries v1 ++ valQueries v
  | _, _ => []

theorem allActiveDomainTags_eqStepQueries (st : Lang.State) :
    AllActiveDomainTags (eqStepQueries st) := by
  rcases st with ⟨ctrl, _, k⟩
  cases ctrl with
  | lookup _ => exact allActiveDomainTags_nil
  | expr e => cases e with
    | val v => cases k with
      | binop2 op v1 _ => cases op with
        | eq =>
          unfold eqStepQueries; dsimp only; split_ifs
          · exact allActiveDomainTags_nil
          · exact allActiveDomainTags_append (allActiveDomainTags_valQueries v1) (allActiveDomainTags_valQueries v)
        | _ => exact allActiveDomainTags_nil
      | _ => exact allActiveDomainTags_nil
    | _ => exact allActiveDomainTags_nil

def cekEqTraceQueries (co : Lang.CommOracle) : Nat → Lang.State → List (Vector VestaFp 5)
  | 0, _ => []
  | k + 1, st => eqStepQueries st ++ match Lang.CEK.step? co st with | some st' => cekEqTraceQueries co k st' | none => []

theorem allActiveDomainTags_cekEqTraceQueries (co : Lang.CommOracle) :
    ∀ (k : Nat) (st : Lang.State), AllActiveDomainTags (cekEqTraceQueries co k st)
  | 0, _ => allActiveDomainTags_nil
  | k + 1, st => by
    unfold cekEqTraceQueries; refine allActiveDomainTags_append (allActiveDomainTags_eqStepQueries st) ?_
    cases Lang.CEK.step? co st with | none => exact allActiveDomainTags_nil | some st' => exact allActiveDomainTags_cekEqTraceQueries co k st'

theorem not_hasLane1Collision_cekEqTraceQueries_zero (co : Lang.CommOracle) (st : Lang.State) :
    ¬ HasLane1Collision (cekEqTraceQueries co 0 st) := not_hasLane1Collision_nil

end StoreAndOracle

/-! ## Section 2: `stepValCont` Verification -/

section StepValCont

private theorem sum_ite_eq_of_nodup (x : VestaFp) :
    ∀ (xs : List VestaFp), xs.Nodup → (xs.map fun t => if x = t then (1 : VestaFp) else 0).sum = if x ∈ xs then 1 else 0
  | [], _ => by simp
  | a :: as, hnd => by
    rw [List.nodup_cons] at hnd
    simp only [List.map_cons, List.sum_cons, sum_ite_eq_of_nodup x as hnd.2, List.mem_cons]
    by_cases hxa : x = a
    · subst hxa; simp [hnd.1]
    · simp [hxa]

private theorem nodup_of_map_toNat {xs : List VestaFp} (h : (xs.map VestaFp.toNat).Nodup) : xs.Nodup :=
  List.Nodup.of_map VestaFp.toNat h

private theorem valContTags_nodup :
    ([Tag.outermost, Tag.argCont, Tag.funcCont, Tag.letCont, Tag.ifCont, Tag.unopCont, Tag.binop1Cont, Tag.binop2Cont] : List VestaFp).Nodup :=
  nodup_of_map_toNat (by simp only [List.map_cons, List.map_nil, tag_outermost_toNat, tag_argCont_toNat, tag_funcCont_toNat, tag_letCont_toNat, tag_ifCont_toNat, tag_unopCont_toNat, tag_binop1Cont_toNat, tag_binop2Cont_toNat]; decide)

private theorem valCont_sum_eq_ite (x : VestaFp) :
    (if x = Tag.outermost then (1 : VestaFp) else 0) + (if x = Tag.argCont then 1 else 0) +
    (if x = Tag.funcCont then 1 else 0) + (if x = Tag.letCont then 1 else 0) +
    (if x = Tag.ifCont then 1 else 0) + (if x = Tag.unopCont then 1 else 0) +
    (if x = Tag.binop1Cont then 1 else 0) + (if x = Tag.binop2Cont then 1 else 0) =
      if x ∈ ([Tag.outermost, Tag.argCont, Tag.funcCont, Tag.letCont, Tag.ifCont, Tag.unopCont, Tag.binop1Cont, Tag.binop2Cont] : List VestaFp) then 1 else 0 := by
  have h := sum_ite_eq_of_nodup x _ valContTags_nodup
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero] at h; rw [← h]; ring

private theorem tag_closure_ne_recClosure : Tag.closure ≠ Tag.recClosure := tag_ne_of_toNat_ne (by simp)

private theorem isBool_closSum (x : VestaFp) :
    IsBool ((if x = Tag.closure then (1 : VestaFp) else 0) + if x = Tag.recClosure then 1 else 0) :=
  isBool_add_of_disjoint (isBool_ite_eq _ _) (isBool_ite_eq _ _) fun ⟨h1, h2⟩ => by
    split_ifs at h1 h2 with hc hr <;> first | exact tag_closure_ne_recClosure (hc.symm.trans hr) | exact zero_ne_one h2 | exact zero_ne_one h1

private theorem isBool_valCont_sub_outermost (x : VestaFp) :
    IsBool (
      ((if x = Tag.outermost then (1 : VestaFp) else 0) +
       (if x = Tag.argCont then 1 else 0) + (if x = Tag.funcCont then 1 else 0) +
       (if x = Tag.letCont then 1 else 0) + (if x = Tag.ifCont then 1 else 0) +
       (if x = Tag.unopCont then 1 else 0) + (if x = Tag.binop1Cont then 1 else 0) +
       (if x = Tag.binop2Cont then 1 else 0)) - (if x = Tag.outermost then 1 else 0)) := by
  rw [valCont_sum_eq_ite]; by_cases h0 : x = Tag.outermost
  · subst h0; simp [IsBool]
  · simp only [h0, ite_false, sub_zero]; split_ifs <;> simp [IsBool]

private theorem isBool_valCont_pairK1_add_func (x : VestaFp) {f : VestaFp} (hf : IsBool f) :
    IsBool (
      (if x = Tag.argCont then (1 : VestaFp) else 0) + (if x = Tag.letCont then 1 else 0) +
      (if x = Tag.ifCont then 1 else 0) + (if x = Tag.binop1Cont then 1 else 0) +
      (if x = Tag.binop2Cont then 1 else 0) +
      (if (if x = Tag.funcCont then (1 : VestaFp) else 0) = 1 ∧ f = 1 then 1 else 0)) := by
  by_cases h2 : x = Tag.funcCont
  · subst h2; rcases hf with rfl | rfl <;> simp [tag_ne_of_toNat_ne, IsBool]
  · simp only [h2, ite_false, zero_ne_one, false_and, add_zero]
    have hnd : ([Tag.argCont, Tag.letCont, Tag.ifCont, Tag.binop1Cont, Tag.binop2Cont] : List VestaFp).Nodup :=
      nodup_of_map_toNat (by simp [tag_argCont_toNat, tag_letCont_toNat, tag_ifCont_toNat, tag_binop1Cont_toNat, tag_binop2Cont_toNat])
    have hsum := sum_ite_eq_of_nodup x _ hnd
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero] at hsum
    have : (if x = Tag.argCont then (1 : VestaFp) else 0) + (if x = Tag.letCont then 1 else 0) +
        (if x = Tag.ifCont then 1 else 0) + (if x = Tag.binop1Cont then 1 else 0) +
        (if x = Tag.binop2Cont then 1 else 0) = if x ∈ [Tag.argCont, Tag.letCont, Tag.ifCont, Tag.binop1Cont, Tag.binop2Cont] then 1 else 0 := by
      rw [← hsum]; ring
    rw [this]; split_ifs <;> simp [IsBool]

private theorem isBool_valCont_if_or_b1 (x : VestaFp) :
    IsBool ((if x = Tag.ifCont then (1 : VestaFp) else 0) + (if x = Tag.binop1Cont then 1 else 0)) := by
  by_cases h4 : x = Tag.ifCont
  · subst h4; simp [tag_ne_of_toNat_ne, IsBool]
  · simp only [h4, ite_false, zero_add]; split_ifs <;> simp [IsBool]

private theorem encodeVal_u64_bound' (val : Lang.Val) :
    (Lang.encodeVal val).tag = Tag.u64 → (Lang.encodeVal val).hash.toNat < 2 ^ 64 := by
  intro htag; cases val with
  | u64 u => exact vestaFp_ofNat_u64_lt u
  | _ => have := congrArg VestaFp.toNat htag; simp [Lang.encodeVal, nilPtr] at this

private theorem val_tag_eq_nil_iff (v : Lang.Val) : (Lang.encodeVal v).tag = Tag.nil ↔ v = .nil := by
  cases v with | nil => exact ⟨fun _ => rfl, fun _ => rfl⟩ | _ => exact ⟨fun h => by have := congrArg VestaFp.toNat h; simp [Lang.encodeVal] at this, fun h => nomatch h⟩

private theorem val_tag_eq_closure_iff (v : Lang.Val) : (Lang.encodeVal v).tag = Tag.closure ↔ ∃ body cEnv, v = .closure body cEnv := by
  cases v with | closure b e => exact ⟨fun _ => ⟨b, e, rfl⟩, fun _ => rfl⟩ | _ => exact ⟨fun h => by have := congrArg VestaFp.toNat h; simp [Lang.encodeVal, nilPtr] at this, fun ⟨_, _, h⟩ => nomatch h⟩

private theorem val_tag_eq_recClosure_iff (v : Lang.Val) : (Lang.encodeVal v).tag = Tag.recClosure ↔ ∃ fnBody cEnv, v = .recClosure fnBody cEnv := by
  cases v with | recClosure b e => exact ⟨fun _ => ⟨b, e, rfl⟩, fun _ => rfl⟩ | _ => exact ⟨fun h => by have := congrArg VestaFp.toNat h; simp [Lang.encodeVal, nilPtr] at this, fun ⟨_, _, h⟩ => nomatch h⟩

private theorem valCont_cases_sum_one {H : Type} (env : Env VestaFp)
    (c0 c1 c2 c3 c4 c5 c6 c7 k : Lin VestaFp) (o0 o1 o2 o3 o4 o5 o6 o7 o8 : StepOut (Lin VestaFp))
    (hk : k.eval env = c0.eval env + c1.eval env + c2.eval env + c3.eval env + c4.eval env + c5.eval env + c6.eval env + c7.eval env) :
    (caseSelectOneHotStepOutSpec (H := H)).pre
      (evalShape (In := ListOf (Both Single StepOut)) env
        [(c0, o0), (c1, o1), (c2, o2), (c3, o3), (c4, o4), (c5, o5), (c6, o6), (c7, o7), (1 - k, o8)]) := by
  right; simp only [evalShape_listOf, evalShape_both, evalShape_single, List.map_cons, List.map_nil,
    List.sum_cons, List.sum_nil, add_zero, Lin.eval_sub, Lin.eval_one, hk]; ring

private theorem weightedSumStepOut_cons_zero (o : StepOut VestaFp) (rest : List (VestaFp × StepOut VestaFp)) :
    weightedSumStepOut ((0, o) :: rest) = weightedSumStepOut rest := by
  simp [weightedSumStepOut, weightedSumPtr, weightedSum]

private theorem weightedSumStepOut_cons_one (o : StepOut VestaFp) (rest : List (VestaFp × StepOut VestaFp))
    (hrest : ∀ p ∈ rest, p.1 = 0) : weightedSumStepOut ((1, o) :: rest) = o := by
  have hw : ∀ (f : StepOut VestaFp → VestaFp), (rest.map fun x => x.1 * f x.2).sum = 0 := fun f => by
    simpa [weightedSum, List.map_map, Function.comp_def] using
      weightedSum_of_allZero (rest.map fun p => (p.1, f p.2)) fun q hq => by
        rcases List.mem_map.mp hq with ⟨p, hp, rfl⟩; exact hrest p hp
  rcases o with ⟨⟨ct, ch⟩, ⟨et, eh⟩, ⟨kt, kh⟩, ie⟩
  simp only [weightedSumStepOut, weightedSumPtr, weightedSum, List.map_cons, List.map_map,
    Function.comp_def, List.sum_cons, one_mul]
  rw [hw (fun p => p.ctrl.tag), hw (fun p => p.ctrl.hash), hw (fun p => p.env.tag),
    hw (fun p => p.env.hash), hw (fun p => p.cont.tag), hw (fun p => p.cont.hash), hw (fun p => p.isErr)]
  simp only [add_zero]

variable {H : Type}

private theorem evalShape_stepOut_single (env : Env VestaFp) (x : StepOut (Lin VestaFp) × Lin VestaFp) :
    evalShape (In := Both StepOut Single) env x = (evalShape (In := StepOut) env x.1, x.2.eval env) := rfl

private theorem evalShape_listOf_stepOutCase (env : Env VestaFp) (cases : List (Lin VestaFp × StepOut (Lin VestaFp))) :
    evalShape (In := ListOf (Both Single StepOut)) env cases = cases.map fun p => (p.1.eval env, evalShape (In := StepOut) env p.2) := rfl

private theorem ptr_wellFormedCanon_of_isCanonicalPtr {p : Ptr VestaFp} (h : isCanonicalPtr p = true) : Ptr.WellFormedCanon p := by
  unfold isCanonicalPtr at h
  refine ⟨fun hnil => by simpa [hnil] using h, fun hu64 => ?_⟩
  have hne : (Tag.u64 == Tag.nil) = false := beq_eq_false_iff_ne.mpr (tag_ne_of_toNat_ne (by simp))
  simpa [hu64, hne] using h

private theorem ptr_wellFormedCanon_of_checkWellFormedValPtr {what : String} {p q : Ptr VestaFp}
    (h : checkWellFormedValPtr what p = .ok q) : q = p ∧ Ptr.WellFormedCanon p := by
  unfold checkWellFormedValPtr isWellFormedValPtr at h
  split at h <;> cases h
  exact ⟨rfl, ptr_wellFormedCanon_of_isCanonicalPtr (Bool.and_eq_true_iff.mp ‹_›).2⟩

private theorem ptr_wellFormedCanon_of_ne {p : Ptr VestaFp} (h1 : p.tag ≠ Tag.nil) (h2 : p.tag ≠ Tag.u64) : Ptr.WellFormedCanon p :=
  ⟨fun h => absurd h h1, fun h => absurd h h2⟩

private theorem evalPtrOp1_res_wellFormedCanon (store : Store) (opPtr vPtr res' : Ptr VestaFp)
    (s' : Store) (hv : Ptr.WellFormedVal vPtr) (h : evalPtrOp1 store opPtr vPtr = .ok (some (res', s'))) :
    Ptr.WellFormedCanon res' := by
  have hnilNeU64 : Tag.nil ≠ Tag.u64 := tag_ne_of_toNat_ne (by simp)
  have hnilWF : Ptr.WellFormedCanon nilPtr := ⟨fun _ => rfl, fun h' => absurd h' hnilNeU64⟩
  have htagWF : ∀ {p : Ptr VestaFp}, p.tag.toNat ≠ 0 → p.tag.toNat ≠ 4 → Ptr.WellFormedCanon p := fun h0 h4 =>
    ptr_wellFormedCanon_of_ne (tag_ne_of_toNat_ne (by simpa)) (tag_ne_of_toNat_ne (by simpa))
  have hchkOk : ∀ {α : Type} {m : Except String α} {f : α → Ptr VestaFp} {what : String} {r : Ptr VestaFp} {s'' : Store},
      (do let x ← m; let y ← checkWellFormedValPtr what (f x); pure (some (y, store))) = .ok (some (r, s'')) → Ptr.WellFormedCanon r := by
    intro α m f what r s'' hm
    cases hm' : m with | error _ => simp [hm', bind, Except.bind] at hm | ok x =>
      simp only [hm', bind, Except.bind] at hm
      cases hc : checkWellFormedValPtr what (f x) with | error _ => simp [hc] at hm | ok y =>
        simp only [hc, pure, Except.pure, Except.ok.injEq, Option.some.injEq, Prod.mk.injEq] at hm
        obtain ⟨rfl, _⟩ := hm; rw [(ptr_wellFormedCanon_of_checkWellFormedValPtr hc).1]; exact (ptr_wellFormedCanon_of_checkWellFormedValPtr hc).2
  unfold evalPtrOp1 at h
  split at h; · cases h
  split at h
  · split at h; · cases h; exact hnilWF
    split at h; · exact hchkOk h
    · cases h
  · split at h; · cases h; exact hnilWF
    split at h; · exact hchkOk h
    · cases h
  · split at h <;> cases h; · exact hnilWF
    exact htagWF (by simp [tPtr]) (by simp [tPtr])
  · simp only [Store.internComm, Except.ok.injEq, Option.some.injEq, Prod.mk.injEq] at h
    rw [← h.1]; exact htagWF (by simp) (by simp)
  · split at h; · exact hchkOk h
    · cases h
  · split at h
    · cases hm : openComm store vPtr.hash with | error _ => simp [hm, bind, Except.bind] at h | ok sp =>
        simp only [hm, bind, Except.bind] at h
        cases hc : checkWellFormedValPtr "secret" sp.2 with | error _ => simp [hc] at h | ok _ =>
          simp only [hc, Except.ok.injEq, Option.some.injEq, Prod.mk.injEq] at h
          rw [← h.1]; exact htagWF (by simp) (by simp)
    · cases h
  · split at h <;> cases h; exact htagWF (by simp) (by simp)
  · split at h
    · cases h; have hu : vPtr.tag = Tag.u64 := eq_of_beq ‹_›
      exact ⟨fun h' => absurd (hu.symm.trans h') hnilNeU64.symm, fun _ => hv.2.2 hu⟩
    · split at h <;> cases h
      exact ⟨fun h' => absurd h' hnilNeU64.symm, fun _ => by
        have hlt : (UInt64.ofNat vPtr.hash.toNat).toNat < 2 ^ 64 := UInt64.toNat_lt _
        rw [vestaFp_ofNat_toNat_of_lt (lt_trans hlt pow64_lt_pasta_q)]; exact hlt⟩
  · split at h <;> cases h; exact htagWF (by simp) (by simp)
  · cases h

private theorem stepOp2PtrPost_wellFormedCanon {opPtr v1 v2 res : Ptr VestaFp}
    (hpre : stepOp2PtrPre (1, opPtr, v1, v2)) (hpost : stepOp2PtrPost (1, opPtr, v1, v2) (res, 0)) :
    Ptr.WellFormedCanon res := by
  have hnilNeU64 : Tag.nil ≠ Tag.u64 := tag_ne_of_toNat_ne (by simp)
  have h1 := hpost.2 rfl; have ⟨hv1b, _⟩ := hpre.2 rfl
  have hT : Ptr.WellFormedCanon tPtr := ptr_wellFormedCanon_of_ne (tag_ne_of_toNat_ne (by simp [tPtr])) (tag_ne_of_toNat_ne (by simp [tPtr]))
  have hNil : Ptr.WellFormedCanon nilPtr := ⟨fun _ => rfl, fun h => absurd h hnilNeU64⟩
  have hu64Lt : ∀ {n : Nat}, n < 2 ^ 64 → Ptr.WellFormedCanon ⟨Tag.u64, VestaFp.ofNat n⟩ := fun hn =>
    ⟨fun h => absurd h hnilNeU64.symm, fun _ => by rw [vestaFp_ofNat_toNat_of_lt (lt_trans hn pow64_lt_pasta_q)]; exact hn⟩
  have hneWF : ∀ {t x : VestaFp}, t.toNat ≠ 0 → t.toNat ≠ 4 → Ptr.WellFormedCanon ⟨t, x⟩ := fun h0 h4 =>
    ptr_wellFormedCanon_of_ne (tag_ne_of_toNat_ne (by simpa)) (tag_ne_of_toNat_ne (by simpa))
  have hIfBool : ∀ {P : Prop} [Decidable P] {c : Prop} [Decidable c] {A : Prop},
      (if P then A ∧ res = (if c then tPtr else nilPtr) else (0 : VestaFp) = 1) →
      Ptr.WellFormedCanon res := fun h => by
    split_ifs at h
    · rw [h.2]; exact hT
    · rw [h.2]; exact hNil
    · exact absurd h zero_ne_one
  have hArith : ∀ {P Q : Prop} [Decidable P] [Decidable Q] {A B : Prop} {x : VestaFp} {n : Nat}, n < 2 ^ 64 →
      (if P then A ∧ res = ⟨Tag.num, x⟩ else if Q then B ∧ res = ⟨Tag.u64, VestaFp.ofNat n⟩ else (0 : VestaFp) = 1) →
      Ptr.WellFormedCanon res := fun hn h => by
    split_ifs at h
    · rw [h.2]; exact hneWF (by simp) (by simp)
    · rw [h.2]; exact hu64Lt hn
    · exact absurd h zero_ne_one
  by_cases h : opPtr.tag = Tag.op
  swap; · simp only [ne_eq, h, not_false_eq_true, ↓reduceIte] at h1; exact absurd h1 zero_ne_one
  simp only [ne_eq, h, not_true_eq_false, ↓reduceIte] at h1
  by_cases h : opPtr.hash = VestaFp.ofNat 0; · simp only [h, ↓reduceIte] at h1; rw [h1.2]; exact hneWF (by simp) (by simp)
  simp only [h, ↓reduceIte] at h1
  by_cases h : opPtr.hash = VestaFp.ofNat 1
  · simp only [h, ↓reduceIte] at h1; split_ifs at h1
    · rw [h1.2]; exact hneWF (by simp) (by simp)
    · exact absurd h1 zero_ne_one
  simp only [h, ↓reduceIte] at h1
  by_cases h : opPtr.hash = VestaFp.ofNat 2
  · simp only [h, ↓reduceIte] at h1; rw [h1.2]; split_ifs
    · exact hT
    · exact hNil
  simp only [h, ↓reduceIte] at h1
  by_cases h : opPtr.hash = VestaFp.ofNat 3; · simp only [h, ↓reduceIte] at h1; exact hIfBool h1
  simp only [h, ↓reduceIte] at h1
  by_cases h : opPtr.hash = VestaFp.ofNat 4; · simp only [h, ↓reduceIte] at h1; exact hArith (Nat.mod_lt _ (Nat.pow_pos (by omega))) h1
  simp only [h, ↓reduceIte] at h1
  by_cases h : opPtr.hash = VestaFp.ofNat 5; · simp only [h, ↓reduceIte] at h1; exact hArith (Nat.mod_lt _ (Nat.pow_pos (by omega))) h1
  simp only [h, ↓reduceIte] at h1
  by_cases h : opPtr.hash = VestaFp.ofNat 6; · simp only [h, ↓reduceIte] at h1; exact hArith (Nat.mod_lt _ (Nat.pow_pos (by omega))) h1
  simp only [h, ↓reduceIte] at h1
  by_cases h : opPtr.hash = VestaFp.ofNat 7
  · simp only [h, ↓reduceIte] at h1; split_ifs at h1 with _ hu
    · rw [h1.2]; exact hneWF (by simp) (by simp)
    · rw [h1.2]; exact hu64Lt (Nat.lt_of_le_of_lt (Nat.div_le_self _ _) (hv1b hu.1))
    · exact absurd h1 zero_ne_one
  simp only [h, ↓reduceIte] at h1
  by_cases h : opPtr.hash = VestaFp.ofNat 8
  · simp only [h, ↓reduceIte] at h1; split_ifs at h1 with hu
    · rw [h1.2]; exact hu64Lt (Nat.lt_of_le_of_lt (Nat.mod_le _ _) (hv1b hu.1))
    · exact absurd h1 zero_ne_one
  simp only [h, ↓reduceIte] at h1
  by_cases h : opPtr.hash = VestaFp.ofNat 9; · simp only [h, ↓reduceIte] at h1; exact hIfBool h1
  simp only [h, ↓reduceIte] at h1
  by_cases h : opPtr.hash = VestaFp.ofNat 10; · simp only [h, ↓reduceIte] at h1; exact hIfBool h1
  simp only [h, ↓reduceIte] at h1
  by_cases h : opPtr.hash = VestaFp.ofNat 11; · simp only [h, ↓reduceIte] at h1; exact hIfBool h1
  simp only [h, ↓reduceIte] at h1
  by_cases h : opPtr.hash = VestaFp.ofNat 12; · simp only [h, ↓reduceIte] at h1; exact hIfBool h1
  simp only [h, ↓reduceIte] at h1; exact absurd h1 zero_ne_one

private theorem checkWellFormedValPtr_encodeVal (what : String) (v : Lang.Val) :
    checkWellFormedValPtr what (Lang.encodeVal v) = .ok (Lang.encodeVal v) := by
  have hwf := encodeVal_wellFormedVal v
  have htag : isValTag (Lang.encodeVal v).tag = true := by
    rcases (tag_toNat_lt_8_iff _).mp hwf.1 with h | h | h | h | h | h | h | h <;> simp [isValTag, h]
  have hcan : isCanonicalPtr (Lang.encodeVal v) = true := by
    unfold isCanonicalPtr; split_ifs with h1 h2
    · exact beq_iff_eq.mpr (hwf.2.1 (beq_iff_eq.mp h1))
    · exact decide_eq_true (hwf.2.2 (beq_iff_eq.mp h2))
    · rfl
  simp [checkWellFormedValPtr, isWellFormedValPtr, htag, hcan]

private theorem evalPtrOp1_matches_evalOp1 (store : Store) (co : Lang.CommOracle)
    (op : Lang.Op1) (v : Lang.Val)
    (hcons : (op = .car ∨ op = .cdr) → ∀ a d, v = .cons a d → storeHasPair store (Lang.encodeVal a) (Lang.encodeVal d))
    (hcomm : (op = .open_ ∨ op = .secret) → ∀ d, (v = .comm d ∨ v = .num d) →
      ∃ s v', co d = some (s, v') ∧ store.comms[d]? = some (s, Lang.encodeVal v')) :
    match evalPtrOp1 store (op1Ptr op) (Lang.encodeVal v) with
    | .ok (some (res', _)) => ∃ v', Lang.evalOp1 co op v = .ok v' ∧ res' = Lang.encodeVal v'
    | .ok none => Lang.evalOp1 co op v = .typeError
    | .error _ => False := by
  have htag : (op1Ptr op).tag = Tag.op := rfl
  have hc : (op1Ptr op).hash.toNat = op.code := vestaFp_ofNat_toNat_of_lt (op1_code_lt op)
  have hne : ∀ {t1 t2 : VestaFp}, t1.toNat ≠ t2.toNat → (t1 == t2) = false := fun h => beq_eq_false_iff_ne.mpr (tag_ne_of_toNat_ne h)
  cases op with
  | car =>
    unfold evalPtrOp1; rw [htag, hc]; simp only [Lang.Op1.code, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]
    cases v with
    | nil => simp only [Lang.encodeVal, nilPtr, beq_self_eq_true, ↓reduceIte]; exact ⟨.nil, rfl, rfl⟩
    | cons a d =>
      have hp := hcons (Or.inl rfl) a d rfl; unfold storeHasPair at hp
      simp only [Lang.encodeVal, hne (by simp : Tag.cons.toNat ≠ Tag.nil.toNat), Bool.false_eq_true, ↓reduceIte, beq_self_eq_true, unpair, hp, bind, Except.bind, checkWellFormedValPtr_encodeVal]; exact ⟨a, rfl, rfl⟩
    | _ => simp [Lang.encodeVal, hne]; rfl
  | cdr =>
    unfold evalPtrOp1; rw [htag, hc]; simp only [Lang.Op1.code, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]
    cases v with
    | nil => simp only [Lang.encodeVal, nilPtr, beq_self_eq_true, ↓reduceIte]; exact ⟨.nil, rfl, rfl⟩
    | cons a d =>
      have hp := hcons (Or.inr rfl) a d rfl; unfold storeHasPair at hp
      simp only [Lang.encodeVal, hne (by simp : Tag.cons.toNat ≠ Tag.nil.toNat), Bool.false_eq_true, ↓reduceIte, beq_self_eq_true, unpair, hp, bind, Except.bind, checkWellFormedValPtr_encodeVal]; exact ⟨d, rfl, rfl⟩
    | _ => simp [Lang.encodeVal, hne]; rfl
  | atom =>
    unfold evalPtrOp1; rw [htag, hc]; simp only [Lang.Op1.code, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]
    cases v with
    | cons _ _ => simp only [Lang.encodeVal, beq_self_eq_true, ↓reduceIte]; exact ⟨.nil, rfl, rfl⟩
    | _ => simp [Lang.encodeVal, nilPtr, hne]; exact ⟨.sym "t", rfl, rfl⟩
  | commit =>
    unfold evalPtrOp1; rw [htag, hc]; simp only [Lang.Op1.code, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte, Store.internComm]; exact ⟨.comm (Lang.commitHash 0 v), rfl, rfl⟩
  | open_ =>
    unfold evalPtrOp1; rw [htag, hc]; simp only [Lang.Op1.code, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]
    cases v with
    | comm d => obtain ⟨s, v', hco, hst⟩ := hcomm (Or.inl rfl) d (Or.inl rfl); simp only [Lang.encodeVal, beq_self_eq_true, Bool.true_or, ↓reduceIte, openComm, hst, bind, Except.bind, checkWellFormedValPtr_encodeVal]; exact ⟨v', by simp [Lang.evalOp1, hco], rfl⟩
    | num d => obtain ⟨s, v', hco, hst⟩ := hcomm (Or.inl rfl) d (Or.inr rfl); simp only [Lang.encodeVal, beq_self_eq_true, Bool.or_true, ↓reduceIte, openComm, hst, bind, Except.bind, checkWellFormedValPtr_encodeVal]; exact ⟨v', by simp [Lang.evalOp1, hco], rfl⟩
    | _ => simp [Lang.encodeVal, nilPtr, hne]; rfl
  | secret =>
    unfold evalPtrOp1; rw [htag, hc]; simp only [Lang.Op1.code, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]
    cases v with
    | comm d => obtain ⟨s, v', hco, hst⟩ := hcomm (Or.inr rfl) d (Or.inl rfl); simp only [Lang.encodeVal, beq_self_eq_true, Bool.true_or, ↓reduceIte, openComm, hst, bind, Except.bind, checkWellFormedValPtr_encodeVal]; exact ⟨.num s, by simp [Lang.evalOp1, hco], rfl⟩
    | num d => obtain ⟨s, v', hco, hst⟩ := hcomm (Or.inr rfl) d (Or.inr rfl); simp only [Lang.encodeVal, beq_self_eq_true, Bool.or_true, ↓reduceIte, openComm, hst, bind, Except.bind, checkWellFormedValPtr_encodeVal]; exact ⟨.num s, by simp [Lang.evalOp1, hco], rfl⟩
    | _ => simp [Lang.encodeVal, nilPtr, hne]; rfl
  | num =>
    unfold evalPtrOp1; rw [htag, hc]; simp only [Lang.Op1.code, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]
    cases v with
    | num n => simp only [Lang.encodeVal, beq_self_eq_true, Bool.true_or, ↓reduceIte]; exact ⟨.num n, rfl, rfl⟩
    | u64 u => simp only [Lang.encodeVal, beq_self_eq_true, Bool.or_true, Bool.true_or, ↓reduceIte]; exact ⟨.num (VestaFp.ofNat u.toNat), rfl, rfl⟩
    | comm d => simp only [Lang.encodeVal, beq_self_eq_true, Bool.or_true, ↓reduceIte]; exact ⟨.num d, rfl, rfl⟩
    | _ => simp [Lang.encodeVal, nilPtr, hne]; rfl
  | u64 =>
    unfold evalPtrOp1; rw [htag, hc]; simp only [Lang.Op1.code, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]
    cases v with
    | u64 u => simp only [Lang.encodeVal, beq_self_eq_true, ↓reduceIte]; exact ⟨.u64 u, rfl, rfl⟩
    | num n => simp only [Lang.encodeVal, hne (by simp : Tag.num.toNat ≠ Tag.u64.toNat), Bool.false_eq_true, ↓reduceIte, beq_self_eq_true]; exact ⟨.u64 (UInt64.ofNat n.toNat), rfl, rfl⟩
    | _ => simp [Lang.encodeVal, nilPtr, hne]; rfl
  | comm =>
    unfold evalPtrOp1; rw [htag, hc]; simp only [Lang.Op1.code, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]
    cases v with
    | comm d => simp only [Lang.encodeVal, beq_self_eq_true, Bool.true_or, ↓reduceIte]; exact ⟨.comm d, rfl, rfl⟩
    | num n => simp only [Lang.encodeVal, beq_self_eq_true, Bool.or_true, ↓reduceIte]; exact ⟨.comm n, rfl, rfl⟩
    | _ => simp [Lang.encodeVal, nilPtr, hne]; rfl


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

private abbrev ValContP1.Wf (b : Bool) (m : Nat) (p : ValContP1) : Prop :=
  p.isOutermost.wfBelow b m ∧ p.isArgCont.wfBelow b m ∧ p.isFuncCont.wfBelow b m ∧ p.isLetCont.wfBelow b m ∧
  p.isIfCont.wfBelow b m ∧ p.isUnopCont.wfBelow b m ∧ p.isBinop1Cont.wfBelow b m ∧ p.isBinop2Cont.wfBelow b m ∧
  p.knownCont.wfBelow b m ∧ p.activeUnconsCont.wfBelow b m ∧
  AllWires.all (T := Ptr) (Lin.wfBelow b m) p.k1 ∧ AllWires.all (T := Ptr) (Lin.wfBelow b m) p.k2

private abbrev ValContP1.Eval (env : Env VestaFp) (active : Lin VestaFp) (cont : Ptr (Lin VestaFp)) (p : ValContP1) : Prop :=
  p.isOutermost.eval env = (if cont.tag.eval env = Tag.outermost then 1 else 0) ∧
  p.isArgCont.eval env = (if cont.tag.eval env = Tag.argCont then 1 else 0) ∧
  p.isFuncCont.eval env = (if cont.tag.eval env = Tag.funcCont then 1 else 0) ∧
  p.isLetCont.eval env = (if cont.tag.eval env = Tag.letCont then 1 else 0) ∧
  p.isIfCont.eval env = (if cont.tag.eval env = Tag.ifCont then 1 else 0) ∧
  p.isUnopCont.eval env = (if cont.tag.eval env = Tag.unopCont then 1 else 0) ∧
  p.isBinop1Cont.eval env = (if cont.tag.eval env = Tag.binop1Cont then 1 else 0) ∧
  p.isBinop2Cont.eval env = (if cont.tag.eval env = Tag.binop2Cont then 1 else 0) ∧
  p.knownCont.eval env = p.isOutermost.eval env + p.isArgCont.eval env + p.isFuncCont.eval env +
    p.isLetCont.eval env + p.isIfCont.eval env + p.isUnopCont.eval env + p.isBinop1Cont.eval env + p.isBinop2Cont.eval env ∧
  p.activeUnconsCont.eval env = (if active.eval env = 1 ∧ p.knownCont.eval env - p.isOutermost.eval env = 1 then 1 else 0)

private abbrev ValContP1.Sound (env : Env VestaFp) (qs : List (Vector VestaFp 5)) (cont : Ptr (Lin VestaFp)) (p : ValContP1) : Prop :=
  (p.activeUnconsCont.eval env = 1 → Lang.hashPair (evalShape (In := Ptr) env p.k1) (evalShape (In := Ptr) env p.k2) = cont.hash.eval env) ∧
  (p.activeUnconsCont.eval env = 1 → pairPermInput (evalShape (In := Ptr) env p.k1) (evalShape (In := Ptr) env p.k2) ∈ qs)

private abbrev ValContP1.Honest (store : Store) (env : Env VestaFp) (cont : Ptr (Lin VestaFp)) (p : ValContP1) : Prop :=
  ∀ a b, p.activeUnconsCont.eval env = 1 → store.pairs[cont.hash.eval env]? = some (a, b) →
    evalShape (In := Ptr) env p.k1 = a ∧ evalShape (In := Ptr) env p.k2 = b

private theorem isBool_of_ite {x : VestaFp} {P : Prop} [Decidable P] (h : x = if P then 1 else 0) : IsBool x := by
  rw [h]; split_ifs <;> simp [IsBool]

private theorem eq_ite_const {env : Env VestaFp} {y x c : VestaFp}
    {d1 : Decidable (x = (Lin.const c).eval env)} {d2 : Decidable (x = c)}
    (h : y = @ite VestaFp (x = (Lin.const c).eval env) d1 1 0) : y = @ite VestaFp (x = c) d2 1 0 := by
  rw [h]; cases d1 <;> cases d2 <;> simp_all [Lin.eval_const]

private theorem eq_ite_and {y a₁ b₁ a₂ b₂ : VestaFp}
    {d1 : Decidable (a₁ = 1 ∧ b₁ = 1)} {d2 : Decidable (a₂ = 1 ∧ b₂ = 1)}
    (h : y = @ite VestaFp (a₁ = 1 ∧ b₁ = 1) d1 1 0) (ha : a₁ = a₂) (hb : b₁ = b₂) :
    y = @ite VestaFp (a₂ = 1 ∧ b₂ = 1) d2 1 0 := by
  rw [h]; subst ha; subst hb; cases d1 <;> cases d2 <;> simp_all

private theorem encodeCont_tag_eq_terminal (k : Lang.Cont) (h : (Lang.encodeCont k).tag = Tag.terminal) : k = .terminal := by
  cases k <;> simp [Lang.encodeCont, outermostPtr, terminalPtr, errorContPtr, tag_ne_of_toNat_ne] at h ⊢

private theorem encodeCont_tag_eq_error (k : Lang.Cont) (h : (Lang.encodeCont k).tag = Tag.error) : k = .error := by
  cases k <;> simp [Lang.encodeCont, outermostPtr, terminalPtr, errorContPtr, tag_ne_of_toNat_ne] at h ⊢

private structure ValContP2 where
  fnIsClos : Lin VestaFp
  fnIsRecClos : Lin VestaFp
  funcClosOrRec : Lin VestaFp
  activeU2 : Lin VestaFp
  u2A : Ptr (Lin VestaFp)
  u2B : Ptr (Lin VestaFp)
  activeU3 : Lin VestaFp
  u3Target : Ptr (Lin VestaFp)
  u3A : Ptr (Lin VestaFp)
  u3B : Ptr (Lin VestaFp)
  vIsNil : Lin VestaFp
  branch : Ptr (Lin VestaFp)

private abbrev ValContP2.Wf (b : Bool) (m : Nat) (p : ValContP2) : Prop :=
  p.fnIsClos.wfBelow b m ∧ p.fnIsRecClos.wfBelow b m ∧ p.funcClosOrRec.wfBelow b m ∧ p.activeU2.wfBelow b m ∧
  AllWires.all (T := Ptr) (Lin.wfBelow b m) p.u2A ∧ AllWires.all (T := Ptr) (Lin.wfBelow b m) p.u2B ∧
  p.activeU3.wfBelow b m ∧ AllWires.all (T := Ptr) (Lin.wfBelow b m) p.u3Target ∧
  AllWires.all (T := Ptr) (Lin.wfBelow b m) p.u3A ∧ AllWires.all (T := Ptr) (Lin.wfBelow b m) p.u3B ∧
  p.vIsNil.wfBelow b m ∧ AllWires.all (T := Ptr) (Lin.wfBelow b m) p.branch

private abbrev ValContP2.Eval (env : Env VestaFp) (active : Lin VestaFp) (vPtr : Ptr (Lin VestaFp)) (p1 : ValContP1) (p2 : ValContP2) : Prop :=
  p2.fnIsClos.eval env = (if p1.k1.tag.eval env = Tag.closure then 1 else 0) ∧
  p2.fnIsRecClos.eval env = (if p1.k1.tag.eval env = Tag.recClosure then 1 else 0) ∧
  p2.funcClosOrRec.eval env = (if p1.isFuncCont.eval env = 1 ∧ p2.fnIsClos.eval env + p2.fnIsRecClos.eval env = 1 then 1 else 0) ∧
  p2.activeU2.eval env = (if active.eval env = 1 ∧ p1.isArgCont.eval env + p1.isLetCont.eval env + p1.isIfCont.eval env + p1.isBinop1Cont.eval env + p1.isBinop2Cont.eval env + p2.funcClosOrRec.eval env = 1 then 1 else 0) ∧
  p2.activeU3.eval env = (if active.eval env = 1 ∧ p1.isIfCont.eval env + p1.isBinop1Cont.eval env = 1 then 1 else 0) ∧
  evalShape (In := Ptr) env p2.u3Target = (if p1.isBinop1Cont.eval env = 1 then evalShape (In := Ptr) env p1.k2 else evalShape (In := Ptr) env p2.u2A) ∧
  p2.vIsNil.eval env = (if vPtr.tag.eval env = Tag.nil then 1 else 0) ∧
  evalShape (In := Ptr) env p2.branch = (if p2.vIsNil.eval env = 1 then evalShape (In := Ptr) env p2.u3B else evalShape (In := Ptr) env p2.u3A)

private abbrev ValContP2.Sound (env : Env VestaFp) (qs : List (Vector VestaFp 5)) (p1 : ValContP1) (p2 : ValContP2) : Prop :=
  (p2.activeU2.eval env = 1 → Lang.hashPair (evalShape (In := Ptr) env p2.u2A) (evalShape (In := Ptr) env p2.u2B) = p1.k1.hash.eval env) ∧
  (p2.activeU2.eval env = 1 → pairPermInput (evalShape (In := Ptr) env p2.u2A) (evalShape (In := Ptr) env p2.u2B) ∈ qs) ∧
  (p2.activeU3.eval env = 1 → Lang.hashPair (evalShape (In := Ptr) env p2.u3A) (evalShape (In := Ptr) env p2.u3B) = p2.u3Target.hash.eval env) ∧
  (p2.activeU3.eval env = 1 → pairPermInput (evalShape (In := Ptr) env p2.u3A) (evalShape (In := Ptr) env p2.u3B) ∈ qs)

private abbrev ValContP2.Honest (store : Store) (env : Env VestaFp) (p1 : ValContP1) (p2 : ValContP2) : Prop :=
  (∀ a b, p2.activeU2.eval env = 1 → store.pairs[p1.k1.hash.eval env]? = some (a, b) → evalShape (In := Ptr) env p2.u2A = a ∧ evalShape (In := Ptr) env p2.u2B = b) ∧
  (∀ a b, p2.activeU3.eval env = 1 → store.pairs[p2.u3Target.hash.eval env]? = some (a, b) → evalShape (In := Ptr) env p2.u3A = a ∧ evalShape (In := Ptr) env p2.u3B = b)

private structure ValContOps where
  activeUnop : Lin VestaFp
  op1Val : Ptr (Lin VestaFp)
  op1Err : Lin VestaFp
  secU64Hash : Lin VestaFp
  activeB2 : Lin VestaFp
  op2Val : Ptr (Lin VestaFp)
  op2Err : Lin VestaFp

private abbrev ValContOps.Wf (b : Bool) (m : Nat) (o : ValContOps) : Prop :=
  o.activeUnop.wfBelow b m ∧ AllWires.all (T := Ptr) (Lin.wfBelow b m) o.op1Val ∧
  o.op1Err.wfBelow b m ∧ o.secU64Hash.wfBelow b m ∧ o.activeB2.wfBelow b m ∧
  AllWires.all (T := Ptr) (Lin.wfBelow b m) o.op2Val ∧ o.op2Err.wfBelow b m

private abbrev ValContOps.Eval (env : Env VestaFp) (active : Lin VestaFp) (p1 : ValContP1) (o : ValContOps) : Prop :=
  o.activeUnop.eval env = (if active.eval env = 1 ∧ p1.isUnopCont.eval env = 1 then 1 else 0) ∧
  o.activeB2.eval env = (if active.eval env = 1 ∧ p1.isBinop2Cont.eval env = 1 then 1 else 0)

private abbrev ValContOps.Sound (env : Env VestaFp) (qs : List (Vector VestaFp 5)) (vPtr : Ptr (Lin VestaFp)) (p1 : ValContP1) (p2 : ValContP2) (o : ValContOps) : Prop :=
  stepOp1PtrPostWithQueries qs (o.activeUnop.eval env, evalShape (In := Ptr) env p1.k1, evalShape (In := Ptr) env vPtr)
    ((evalShape (In := Ptr) env o.op1Val, o.op1Err.eval env), o.secU64Hash.eval env) ∧
  (stepOp2PtrPre (o.activeB2.eval env, evalShape (In := Ptr) env p2.u2A, evalShape (In := Ptr) env p2.u2B, evalShape (In := Ptr) env vPtr) →
    stepOp2PtrPost (o.activeB2.eval env, evalShape (In := Ptr) env p2.u2A, evalShape (In := Ptr) env p2.u2B, evalShape (In := Ptr) env vPtr)
      (evalShape (In := Ptr) env o.op2Val, o.op2Err.eval env))

private abbrev ValContOps.Complete (store : Store) (env : Env VestaFp) (vPtr : Ptr (Lin VestaFp)) (p1 : ValContP1) (p2 : ValContP2) (o : ValContOps) : Prop :=
  stepOp1PtrPost (o.activeUnop.eval env, evalShape (In := Ptr) env p1.k1, evalShape (In := Ptr) env vPtr)
    ((evalShape (In := Ptr) env o.op1Val, o.op1Err.eval env), o.secU64Hash.eval env) ∧
  ((o.activeUnop.eval env = 1 →
      match evalPtrOp1 store (evalShape (In := Ptr) env p1.k1) (evalShape (In := Ptr) env vPtr) with
      | .ok (some (res', _)) => o.op1Err.eval env = 0 ∧ evalShape (In := Ptr) env o.op1Val = res'
      | .ok none => o.op1Err.eval env = 1 | .error _ => False) ∧
   ((o.secU64Hash.eval env).toNat < 2 ^ 64 ∧ (o.secU64Hash.eval env ≠ 0 → o.op1Err.eval env = 0 ∧ o.op1Val.tag.eval env = Tag.num))) ∧
  stepOp2PtrPre (o.activeB2.eval env, evalShape (In := Ptr) env p2.u2A, evalShape (In := Ptr) env p2.u2B, evalShape (In := Ptr) env vPtr) ∧
  stepOp2PtrPost (o.activeB2.eval env, evalShape (In := Ptr) env p2.u2A, evalShape (In := Ptr) env p2.u2B, evalShape (In := Ptr) env vPtr)
    (evalShape (In := Ptr) env o.op2Val, o.op2Err.eval env)

private structure ValContP2a where
  fnIsClos : Lin VestaFp
  fnIsRecClos : Lin VestaFp
  funcClosOrRec : Lin VestaFp
  activeU2 : Lin VestaFp
  u2A : Ptr (Lin VestaFp)
  u2B : Ptr (Lin VestaFp)

private abbrev ValContP2a.Wf (b : Bool) (m : Nat) (p : ValContP2a) : Prop :=
  p.fnIsClos.wfBelow b m ∧ p.fnIsRecClos.wfBelow b m ∧ p.funcClosOrRec.wfBelow b m ∧ p.activeU2.wfBelow b m ∧
  AllWires.all (T := Ptr) (Lin.wfBelow b m) p.u2A ∧ AllWires.all (T := Ptr) (Lin.wfBelow b m) p.u2B

private abbrev ValContP2a.Eval (env : Env VestaFp) (active : Lin VestaFp) (p1 : ValContP1) (p : ValContP2a) : Prop :=
  p.fnIsClos.eval env = (if p1.k1.tag.eval env = Tag.closure then 1 else 0) ∧
  p.fnIsRecClos.eval env = (if p1.k1.tag.eval env = Tag.recClosure then 1 else 0) ∧
  p.funcClosOrRec.eval env = (if p1.isFuncCont.eval env = 1 ∧ p.fnIsClos.eval env + p.fnIsRecClos.eval env = 1 then 1 else 0) ∧
  p.activeU2.eval env = (if active.eval env = 1 ∧ p1.isArgCont.eval env + p1.isLetCont.eval env + p1.isIfCont.eval env + p1.isBinop1Cont.eval env + p1.isBinop2Cont.eval env + p.funcClosOrRec.eval env = 1 then 1 else 0)

private abbrev ValContP2a.Sound (env : Env VestaFp) (qs : List (Vector VestaFp 5)) (p1 : ValContP1) (p : ValContP2a) : Prop :=
  (p.activeU2.eval env = 1 → Lang.hashPair (evalShape (In := Ptr) env p.u2A) (evalShape (In := Ptr) env p.u2B) = p1.k1.hash.eval env) ∧
  (p.activeU2.eval env = 1 → pairPermInput (evalShape (In := Ptr) env p.u2A) (evalShape (In := Ptr) env p.u2B) ∈ qs)

private abbrev ValContP2a.Honest (store : Store) (env : Env VestaFp) (p1 : ValContP1) (p : ValContP2a) : Prop :=
  ∀ a b, p.activeU2.eval env = 1 → store.pairs[p1.k1.hash.eval env]? = some (a, b) → evalShape (In := Ptr) env p.u2A = a ∧ evalShape (In := Ptr) env p.u2B = b

private structure ValContT1 where
  funcRecClos : Lin VestaFp
  h1A0 : Ptr (Lin VestaFp)
  h1A : Ptr (Lin VestaFp)
  h1B0 : Ptr (Lin VestaFp)
  h1B : Ptr (Lin VestaFp)
  h1 : Lin VestaFp

private abbrev ValContT1.Wf (b : Bool) (m : Nat) (t : ValContT1) : Prop :=
  t.funcRecClos.wfBelow b m ∧ AllWires.all (T := Ptr) (Lin.wfBelow b m) t.h1A0 ∧ AllWires.all (T := Ptr) (Lin.wfBelow b m) t.h1A ∧
  AllWires.all (T := Ptr) (Lin.wfBelow b m) t.h1B0 ∧ AllWires.all (T := Ptr) (Lin.wfBelow b m) t.h1B ∧ t.h1.wfBelow b m

private abbrev ValContT1.Eval (env : Env VestaFp) (vPtr : Ptr (Lin VestaFp)) (p1 : ValContP1) (p2 : ValContP2) (t : ValContT1) : Prop :=
  t.funcRecClos.eval env = (if p1.isFuncCont.eval env = 1 ∧ p2.fnIsRecClos.eval env = 1 then 1 else 0) ∧
  evalShape (In := Ptr) env t.h1A0 = (if t.funcRecClos.eval env = 1 then evalShape (In := Ptr) env p1.k1 else evalShape (In := Ptr) env vPtr) ∧
  evalShape (In := Ptr) env t.h1A = (if p1.isBinop1Cont.eval env = 1 then evalShape (In := Ptr) env p2.u2A else evalShape (In := Ptr) env t.h1A0) ∧
  evalShape (In := Ptr) env t.h1B0 = (if p1.isArgCont.eval env = 1 then evalShape (In := Ptr) env p1.k2 else evalShape (In := Ptr) env p2.u2B) ∧
  evalShape (In := Ptr) env t.h1B = (if p1.isBinop1Cont.eval env = 1 then evalShape (In := Ptr) env vPtr else evalShape (In := Ptr) env t.h1B0) ∧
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

private theorem zero_toNat_lt_pow64 : (0 : VestaFp).toNat < 2 ^ 64 := by
  rw [← Nat.cast_zero (R := VestaFp), vestaFp_natCast_eq_ofNat,
      vestaFp_ofNat_toNat_of_lt (lt_trans (by omega : 0 < 100) hundred_lt_pasta_q)]; omega

private theorem valCont_eval_sels {env : Env VestaFp} {active : Lin VestaFp} {cont : Ptr (Lin VestaFp)}
    {p1 : ValContP1} (hp1E : p1.Eval env active cont) :
    (cont.tag.eval env = Tag.outermost →
      p1.isOutermost.eval env = 1 ∧ p1.isArgCont.eval env = 0 ∧ p1.isFuncCont.eval env = 0 ∧ p1.isLetCont.eval env = 0 ∧ p1.isIfCont.eval env = 0 ∧
      p1.isUnopCont.eval env = 0 ∧ p1.isBinop1Cont.eval env = 0 ∧ p1.isBinop2Cont.eval env = 0 ∧ p1.knownCont.eval env = 1 ∧ p1.activeUnconsCont.eval env = 0) ∧
    (cont.tag.eval env = Tag.lookupCont →
      p1.isOutermost.eval env = 0 ∧ p1.isArgCont.eval env = 0 ∧ p1.isFuncCont.eval env = 0 ∧ p1.isLetCont.eval env = 0 ∧ p1.isIfCont.eval env = 0 ∧
      p1.isUnopCont.eval env = 0 ∧ p1.isBinop1Cont.eval env = 0 ∧ p1.isBinop2Cont.eval env = 0 ∧ p1.knownCont.eval env = 0 ∧ p1.activeUnconsCont.eval env = 0) ∧
    (cont.tag.eval env = Tag.argCont → active.eval env = 1 →
      p1.isOutermost.eval env = 0 ∧ p1.isArgCont.eval env = 1 ∧ p1.isFuncCont.eval env = 0 ∧ p1.isLetCont.eval env = 0 ∧ p1.isIfCont.eval env = 0 ∧
      p1.isUnopCont.eval env = 0 ∧ p1.isBinop1Cont.eval env = 0 ∧ p1.isBinop2Cont.eval env = 0 ∧ p1.knownCont.eval env = 1 ∧ p1.activeUnconsCont.eval env = 1) ∧
    (cont.tag.eval env = Tag.funcCont → active.eval env = 1 →
      p1.isOutermost.eval env = 0 ∧ p1.isArgCont.eval env = 0 ∧ p1.isFuncCont.eval env = 1 ∧ p1.isLetCont.eval env = 0 ∧ p1.isIfCont.eval env = 0 ∧
      p1.isUnopCont.eval env = 0 ∧ p1.isBinop1Cont.eval env = 0 ∧ p1.isBinop2Cont.eval env = 0 ∧ p1.knownCont.eval env = 1 ∧ p1.activeUnconsCont.eval env = 1) ∧
    (cont.tag.eval env = Tag.letCont → active.eval env = 1 →
      p1.isOutermost.eval env = 0 ∧ p1.isArgCont.eval env = 0 ∧ p1.isFuncCont.eval env = 0 ∧ p1.isLetCont.eval env = 1 ∧ p1.isIfCont.eval env = 0 ∧
      p1.isUnopCont.eval env = 0 ∧ p1.isBinop1Cont.eval env = 0 ∧ p1.isBinop2Cont.eval env = 0 ∧ p1.knownCont.eval env = 1 ∧ p1.activeUnconsCont.eval env = 1) ∧
    (cont.tag.eval env = Tag.ifCont → active.eval env = 1 →
      p1.isOutermost.eval env = 0 ∧ p1.isArgCont.eval env = 0 ∧ p1.isFuncCont.eval env = 0 ∧ p1.isLetCont.eval env = 0 ∧ p1.isIfCont.eval env = 1 ∧
      p1.isUnopCont.eval env = 0 ∧ p1.isBinop1Cont.eval env = 0 ∧ p1.isBinop2Cont.eval env = 0 ∧ p1.knownCont.eval env = 1 ∧ p1.activeUnconsCont.eval env = 1) ∧
    (cont.tag.eval env = Tag.unopCont → active.eval env = 1 →
      p1.isOutermost.eval env = 0 ∧ p1.isArgCont.eval env = 0 ∧ p1.isFuncCont.eval env = 0 ∧ p1.isLetCont.eval env = 0 ∧ p1.isIfCont.eval env = 0 ∧
      p1.isUnopCont.eval env = 1 ∧ p1.isBinop1Cont.eval env = 0 ∧ p1.isBinop2Cont.eval env = 0 ∧ p1.knownCont.eval env = 1 ∧ p1.activeUnconsCont.eval env = 1) ∧
    (cont.tag.eval env = Tag.binop1Cont → active.eval env = 1 →
      p1.isOutermost.eval env = 0 ∧ p1.isArgCont.eval env = 0 ∧ p1.isFuncCont.eval env = 0 ∧ p1.isLetCont.eval env = 0 ∧ p1.isIfCont.eval env = 0 ∧
      p1.isUnopCont.eval env = 0 ∧ p1.isBinop1Cont.eval env = 1 ∧ p1.isBinop2Cont.eval env = 0 ∧ p1.knownCont.eval env = 1 ∧ p1.activeUnconsCont.eval env = 1) ∧
    (cont.tag.eval env = Tag.binop2Cont → active.eval env = 1 →
      p1.isOutermost.eval env = 0 ∧ p1.isArgCont.eval env = 0 ∧ p1.isFuncCont.eval env = 0 ∧ p1.isLetCont.eval env = 0 ∧ p1.isIfCont.eval env = 0 ∧
      p1.isUnopCont.eval env = 0 ∧ p1.isBinop1Cont.eval env = 0 ∧ p1.isBinop2Cont.eval env = 1 ∧ p1.knownCont.eval env = 1 ∧ p1.activeUnconsCont.eval env = 1) := by
  obtain ⟨h0, h1, h2, h3, h4, h5, h6, h7, hk, hu1⟩ := hp1E
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    (intro ht
     have hne : ∀ {t1 t2 : VestaFp}, t1.toNat ≠ t2.toNat → t1 ≠ t2 := tag_ne_of_toNat_ne
     first
     | (intro hact; simp [h0, h1, h2, h3, h4, h5, h6, h7, hk, hu1, ht, hne, hact])
     | simp [h0, h1, h2, h3, h4, h5, h6, h7, hk, hu1, ht, hne])

private theorem valCont_u1_adv {proj : H → Store} {h : H} {env : Env VestaFp}
    {active : Lin VestaFp} {vPtr envPtr cont : Ptr (Lin VestaFp)}
    (hpre : StepValContCompletePre proj h env active vPtr envPtr cont)
    {isOutermost isArgCont isFuncCont isLetCont isIfCont isUnopCont isBinop1Cont isBinop2Cont knownCont activeUnconsCont : Lin VestaFp}
    (h0 : isOutermost.eval env = if cont.tag.eval env = Tag.outermost then 1 else 0)
    (h1 : isArgCont.eval env = if cont.tag.eval env = Tag.argCont then 1 else 0)
    (h2 : isFuncCont.eval env = if cont.tag.eval env = Tag.funcCont then 1 else 0)
    (h3 : isLetCont.eval env = if cont.tag.eval env = Tag.letCont then 1 else 0)
    (h4 : isIfCont.eval env = if cont.tag.eval env = Tag.ifCont then 1 else 0)
    (h5 : isUnopCont.eval env = if cont.tag.eval env = Tag.unopCont then 1 else 0)
    (h6 : isBinop1Cont.eval env = if cont.tag.eval env = Tag.binop1Cont then 1 else 0)
    (h7 : isBinop2Cont.eval env = if cont.tag.eval env = Tag.binop2Cont then 1 else 0)
    (hk : knownCont.eval env = isOutermost.eval env + isArgCont.eval env + isFuncCont.eval env + isLetCont.eval env +
      isIfCont.eval env + isUnopCont.eval env + isBinop1Cont.eval env + isBinop2Cont.eval env)
    (hactU : activeUnconsCont.eval env = if active.eval env = 1 ∧ knownCont.eval env - isOutermost.eval env = 1 then 1 else 0) :
    activeUnconsCont.eval env = 0 ∨
      (activeUnconsCont.eval env = 1 ∧ ∃ a b, (proj h).pairs[cont.hash.eval env]? = some (a, b) ∧ Lang.hashPair a b = cont.hash.eval env) := by
  rcases hpre with hact0 | ⟨_, _, _, k, _, ⟨_, _, _, _, hk_ne, _, _, hcont, hact1⟩, hstore⟩
  · exact Or.inl (by simp [hactU, hact0])
  · have hct : cont.tag.eval env = (Lang.encodeCont k).tag := congrArg Ptr.tag hcont
    have hch : cont.hash.eval env = (Lang.encodeCont k).hash := congrArg Ptr.hash hcont
    cases k with
    | terminal => exact absurd rfl hk_ne.1
    | error => exact absurd rfl hk_ne.2
    | outermost | lookup _ _ =>
      exact Or.inl (by simp [hactU, hk, h0, h1, h2, h3, h4, h5, h6, h7, hct, Lang.encodeCont, outermostPtr, tag_ne_of_toNat_ne])
    | arg _ _ _ | func _ _ | let_ _ _ _ | if_ _ _ _ _ | unop _ _ | binop1 _ _ _ _ | binop2 _ _ _ =>
      exact Or.inr ⟨by simp [hactU, hact1, hk, h0, h1, h2, h3, h4, h5, h6, h7, hct, Lang.encodeCont, tag_ne_of_toNat_ne],
        _, _, by rw [hch]; exact hstore.1, by rw [hch]; rfl⟩

private theorem valCont_u2_adv {proj : H → Store} {h : H} {env : Env VestaFp}
    {active : Lin VestaFp} {vPtr envPtr cont : Ptr (Lin VestaFp)} {p1 : ValContP1}
    (hpre : StepValContCompletePre proj h env active vPtr envPtr cont)
    (hp1E : p1.Eval env active cont) (hp1H : p1.Honest (proj h) env cont)
    {fnIsClos fnIsRecClos funcClosOrRec activeU2 : Lin VestaFp}
    (hfc : fnIsClos.eval env = if p1.k1.tag.eval env = Tag.closure then 1 else 0)
    (hfr : fnIsRecClos.eval env = if p1.k1.tag.eval env = Tag.recClosure then 1 else 0)
    (hfcr : funcClosOrRec.eval env = if p1.isFuncCont.eval env = 1 ∧ fnIsClos.eval env + fnIsRecClos.eval env = 1 then 1 else 0)
    (hactU2 : activeU2.eval env = if active.eval env = 1 ∧
        p1.isArgCont.eval env + p1.isLetCont.eval env + p1.isIfCont.eval env +
        p1.isBinop1Cont.eval env + p1.isBinop2Cont.eval env + funcClosOrRec.eval env = 1 then 1 else 0) :
    activeU2.eval env = 0 ∨
      (activeU2.eval env = 1 ∧ ∃ a b, (proj h).pairs[p1.k1.hash.eval env]? = some (a, b) ∧ Lang.hashPair a b = p1.k1.hash.eval env) := by
  rcases hpre with hact0 | ⟨_, _, _, k, _, ⟨_, _, _, _, hk_ne, _, _, hcont, hact1⟩, hstore⟩
  · exact Or.inl (by simp [hactU2, hact0])
  · obtain ⟨h0, h1, h2, h3, h4, h5, h6, h7, hk, hu1⟩ := hp1E
    have hct : cont.tag.eval env = (Lang.encodeCont k).tag := congrArg Ptr.tag hcont
    have hch : cont.hash.eval env = (Lang.encodeCont k).hash := congrArg Ptr.hash hcont
    cases k with
    | terminal => exact absurd rfl hk_ne.1
    | error => exact absurd rfl hk_ne.2
    | outermost | lookup _ _ | unop _ _ =>
      exact Or.inl (by simp [hactU2, hfcr, h1, h2, h3, h4, h6, h7, hct, Lang.encodeCont, outermostPtr, tag_ne_of_toNat_ne])
    | arg _ _ _ | let_ _ _ _ | if_ _ _ _ _ | binop1 _ _ _ _ | binop2 _ _ _ =>
      have hu1' : p1.activeUnconsCont.eval env = 1 := by simp [hu1, hact1, hk, h0, h1, h2, h3, h4, h5, h6, h7, hct, Lang.encodeCont, tag_ne_of_toNat_ne]
      obtain ⟨hp1, _⟩ := hp1H _ _ hu1' (by rw [hch]; exact hstore.1)
      have hp1h := congrArg Ptr.hash hp1; simp only [evalShape_ptr] at hp1h
      refine Or.inr ⟨by simp [hactU2, hact1, hfcr, h1, h2, h3, h4, h6, h7, hct, Lang.encodeCont, tag_ne_of_toNat_ne], _, _, ?_, hp1h.symm⟩
      rw [hp1h]; first | exact hstore.2 | exact hstore.2.1
    | func fnVal _ =>
      have hu1' : p1.activeUnconsCont.eval env = 1 := by simp [hu1, hact1, hk, h0, h1, h2, h3, h4, h5, h6, h7, hct, Lang.encodeCont, tag_ne_of_toNat_ne]
      obtain ⟨hfnEq, _⟩ := hp1H _ _ hu1' (by rw [hch]; exact hstore.1)
      have hft : p1.k1.tag.eval env = (Lang.encodeVal fnVal).tag := by simpa [evalShape_ptr] using congrArg Ptr.tag hfnEq
      have hfh : p1.k1.hash.eval env = (Lang.encodeVal fnVal).hash := by simpa [evalShape_ptr] using congrArg Ptr.hash hfnEq
      cases fnVal with
      | closure body cEnv =>
        exact Or.inr ⟨by simp [hactU2, hact1, hfcr, h1, h2, h3, h4, h6, h7, hfc, hfr, hct, hft, Lang.encodeCont, Lang.encodeVal, tag_ne_of_toNat_ne],
          _, _, by rw [hfh]; exact hstore.2.1 body cEnv rfl, by rw [hfh]; rfl⟩
      | recClosure fnBody cEnv =>
        exact Or.inr ⟨by simp [hactU2, hact1, hfcr, h1, h2, h3, h4, h6, h7, hfc, hfr, hct, hft, Lang.encodeCont, Lang.encodeVal, tag_ne_of_toNat_ne],
          _, _, by rw [hfh]; exact hstore.2.2 fnBody cEnv rfl, by rw [hfh]; rfl⟩
      | nil | cons _ _ | sym _ | num _ | u64 _ | comm _ =>
        exact Or.inl (by simp [hactU2, hfcr, h1, h2, h3, h4, h6, h7, hfc, hfr, hct, hft, Lang.encodeCont, Lang.encodeVal, nilPtr, tag_ne_of_toNat_ne])

private theorem valCont_u3_adv {proj : H → Store} {h : H} {env : Env VestaFp}
    {active : Lin VestaFp} {vPtr envPtr cont : Ptr (Lin VestaFp)} {p1 : ValContP1}
    (hpre : StepValContCompletePre proj h env active vPtr envPtr cont)
    (hp1E : p1.Eval env active cont) (hp1H : p1.Honest (proj h) env cont)
    {fnIsClos fnIsRecClos funcClosOrRec activeU2 activeU3 : Lin VestaFp}
    {u2A u2B u3Target : Ptr (Lin VestaFp)}
    (hfcr : funcClosOrRec.eval env = if p1.isFuncCont.eval env = 1 ∧ fnIsClos.eval env + fnIsRecClos.eval env = 1 then 1 else 0)
    (hactU2 : activeU2.eval env = if active.eval env = 1 ∧
        p1.isArgCont.eval env + p1.isLetCont.eval env + p1.isIfCont.eval env +
        p1.isBinop1Cont.eval env + p1.isBinop2Cont.eval env + funcClosOrRec.eval env = 1 then 1 else 0)
    (hu2H : ∀ a b, activeU2.eval env = 1 → (proj h).pairs[p1.k1.hash.eval env]? = some (a, b) →
      evalShape (In := Ptr) env u2A = a ∧ evalShape (In := Ptr) env u2B = b)
    (hactU3 : activeU3.eval env = if active.eval env = 1 ∧ p1.isIfCont.eval env + p1.isBinop1Cont.eval env = 1 then 1 else 0)
    (hu3T : evalShape (In := Ptr) env u3Target = if p1.isBinop1Cont.eval env = 1 then evalShape (In := Ptr) env p1.k2 else evalShape (In := Ptr) env u2A) :
    activeU3.eval env = 0 ∨
      (activeU3.eval env = 1 ∧ ∃ a b, (proj h).pairs[u3Target.hash.eval env]? = some (a, b) ∧ Lang.hashPair a b = u3Target.hash.eval env) := by
  rcases hpre with hact0 | ⟨_, _, _, k, _, ⟨_, _, _, _, _, _, _, hcont, hact1⟩, hstore⟩
  · exact Or.inl (by simp [hactU3, hact0])
  · have hsels := valCont_eval_sels hp1E
    have hct : cont.tag.eval env = (Lang.encodeCont k).tag := congrArg Ptr.tag hcont
    have hch : cont.hash.eval env = (Lang.encodeCont k).hash := congrArg Ptr.hash hcont
    cases k with
    | if_ t e _ _ =>
      obtain ⟨_, h1, h2, h3, h4, _, h6, h7, _, hu1⟩ := hsels.2.2.2.2.2.1 (by simpa [Lang.encodeCont] using hct) hact1
      obtain ⟨hp1, _⟩ := hp1H _ _ hu1 (by rw [hch]; exact hstore.1)
      have hp1h := congrArg Ptr.hash hp1; simp only [evalShape_ptr] at hp1h
      obtain ⟨hp2, _⟩ := hu2H _ _ (by simp [hactU2, hact1, hfcr, h1, h2, h3, h4, h6, h7]) (by rw [hp1h]; exact hstore.2.1)
      have hp2h := congrArg Ptr.hash hp2; simp only [evalShape_ptr] at hp2h
      have hu3h : u3Target.hash.eval env = Lang.hashPair (Lang.encodeExpr t) (Lang.encodeExpr e) := by
        have := congrArg Ptr.hash hu3T; simp only [evalShape_ptr, h6, zero_ne_one, ite_false] at this; exact this.trans hp2h
      exact Or.inr ⟨by simp [hactU3, hact1, h4, h6], _, _, by rw [hu3h]; exact hstore.2.2, hu3h.symm⟩
    | binop1 _ _ savedEnv k' =>
      obtain ⟨_, _, _, _, h4, _, h6, _, _, hu1⟩ := hsels.2.2.2.2.2.2.2.1 (by simpa [Lang.encodeCont] using hct) hact1
      obtain ⟨_, hp2⟩ := hp1H _ _ hu1 (by rw [hch]; exact hstore.1)
      have hp2h := congrArg Ptr.hash hp2; simp only [evalShape_ptr] at hp2h
      have hu3h : u3Target.hash.eval env = Lang.hashPair (Lang.encodeEnv savedEnv) (Lang.encodeCont k') := by
        have := congrArg Ptr.hash hu3T; simp only [evalShape_ptr, h6, ite_true] at this; exact this.trans hp2h
      exact Or.inr ⟨by simp [hactU3, hact1, h4, h6], _, _, by rw [hu3h]; exact hstore.2.2, hu3h.symm⟩
    | _ =>
      exact Or.inl (by simp [hactU3, hp1E.2.2.2.2.1, hp1E.2.2.2.2.2.2.1, hct, Lang.encodeCont, outermostPtr, terminalPtr, errorContPtr, tag_ne_of_toNat_ne])

private theorem valCont_op1_adv {proj : H → Store} {h : H} {env : Env VestaFp}
    {active : Lin VestaFp} {vPtr envPtr cont : Ptr (Lin VestaFp)} {p1 : ValContP1}
    (hpre : StepValContCompletePre proj h env active vPtr envPtr cont)
    (hp1E : p1.Eval env active cont) (hp1H : p1.Honest (proj h) env cont)
    {activeUnop : Lin VestaFp}
    (hactU : activeUnop.eval env = if active.eval env = 1 ∧ p1.isUnopCont.eval env = 1 then 1 else 0) :
    stepOp1PtrAdvice proj h (activeUnop.eval env, evalShape (In := Ptr) env p1.k1, evalShape (In := Ptr) env vPtr) := by
  rcases hpre with hact0 | ⟨co, v, sEnv, k, hCoValid, hact, hstore⟩
  · left; simp [hactU, hact0]
  · obtain ⟨_, _, _, _, _, hv, _, hcont, hact1⟩ := hact
    have hcontTag : cont.tag.eval env = (Lang.encodeCont k).tag := congrArg Ptr.tag hcont
    have hcontHash : cont.hash.eval env = (Lang.encodeCont k).hash := congrArg Ptr.hash hcont
    cases k with
    | unop op k' =>
      obtain ⟨_, _, _, _, _, h5, _, _, _, hu1⟩ := (valCont_eval_sels hp1E).2.2.2.2.2.2.1 (by simpa [Lang.encodeCont] using hcontTag) hact1
      obtain ⟨hopEq, _⟩ := hp1H _ _ hu1 (by rw [hcontHash]; exact hstore.1)
      rw [hopEq, hv]; refine Or.inr ⟨by simp [hactU, hact1, h5], ?_, ?_⟩
      · intro _ h01 hvcons
        have hop_or : op = .car ∨ op = .cdr := by
          cases op with | car => exact Or.inl rfl | cdr => exact Or.inr rfl | _ =>
            rcases h01 with h' | h' <;> exact absurd h' (vestaFp_ofNat_ne_of_lt_100 (by decide) (by decide) (by decide))
        cases v with
        | cons a d => exact ⟨Lang.encodeVal a, Lang.encodeVal d, hstore.2.1 hop_or a d rfl, rfl, encodeVal_wellFormedVal a, encodeVal_wellFormedVal d⟩
        | _ => have := congrArg VestaFp.toNat hvcons; simp [Lang.encodeVal, nilPtr] at this
      · intro _ h45 hvcn
        have hop_or : op = .open_ ∨ op = .secret := by
          cases op with | open_ => exact Or.inl rfl | secret => exact Or.inr rfl | _ =>
            rcases h45 with h' | h' <;> exact absurd h' (vestaFp_ofNat_ne_of_lt_100 (by decide) (by decide) (by decide))
        cases v with
        | comm d => obtain ⟨s, v', hco, hst⟩ := hstore.2.2 hop_or d (Or.inl rfl); exact ⟨s, Lang.encodeVal v', hst, hCoValid d s v' hco, encodeVal_wellFormedVal v'⟩
        | num d => obtain ⟨s, v', hco, hst⟩ := hstore.2.2 hop_or d (Or.inr rfl); exact ⟨s, Lang.encodeVal v', hst, hCoValid d s v' hco, encodeVal_wellFormedVal v'⟩
        | _ => rcases hvcn with h' | h' <;> (have := congrArg VestaFp.toNat h'; simp [Lang.encodeVal, nilPtr] at this)
    | _ =>
      have hnu : cont.tag.eval env ≠ Tag.unopCont := by rw [hcontTag]; exact tag_ne_of_toNat_ne (by simp [Lang.encodeCont, outermostPtr, terminalPtr, errorContPtr])
      exact Or.inl (by simp [hactU, hp1E.2.2.2.2.2.1, hnu])

private theorem valCont_op2_pre {proj : H → Store} {h : H} {env : Env VestaFp}
    {active : Lin VestaFp} {vPtr envPtr cont : Ptr (Lin VestaFp)} {p1 : ValContP1} {p2 : ValContP2}
    (hpre : StepValContCompletePre proj h env active vPtr envPtr cont)
    (hp1E : p1.Eval env active cont) (hp1H : p1.Honest (proj h) env cont)
    (hp2E : p2.Eval env active vPtr p1) (hp2H : p2.Honest (proj h) env p1)
    {activeB2 : Lin VestaFp}
    (hactB2 : activeB2.eval env = if active.eval env = 1 ∧ p1.isBinop2Cont.eval env = 1 then 1 else 0) :
    stepOp2PtrPre (activeB2.eval env, evalShape (In := Ptr) env p2.u2A, evalShape (In := Ptr) env p2.u2B, evalShape (In := Ptr) env vPtr) := by
  refine ⟨by rw [hactB2]; split_ifs <;> simp [IsBool], fun h1 => ?_⟩
  rcases hpre with hact0 | ⟨co, v, sEnv, k, _, hact, hstore⟩
  · simp [hactB2, hact0] at h1
  · obtain ⟨_, _, _, _, _, hv, _, hcont, hact1⟩ := hact
    have hcontTag : cont.tag.eval env = (Lang.encodeCont k).tag := congrArg Ptr.tag hcont
    have hcontHash : cont.hash.eval env = (Lang.encodeCont k).hash := congrArg Ptr.hash hcont
    cases k with
    | binop2 op v1 k' =>
      obtain ⟨_, h1', h2, h3, h4, _, h6, h7, _, hu1⟩ := (valCont_eval_sels hp1E).2.2.2.2.2.2.2.2 (by simpa [Lang.encodeCont] using hcontTag) hact1
      have hu2 : p2.activeU2.eval env = 1 := by simp [hp2E.2.2.2.1, hact1, hp2E.2.2.1, h1', h2, h3, h4, h6, h7]
      obtain ⟨hp1, _⟩ := hp1H _ _ hu1 (by rw [hcontHash]; exact hstore.1)
      have hp1h := congrArg Ptr.hash hp1; simp only [evalShape_ptr] at hp1h
      obtain ⟨_, hv1⟩ := hp2H.1 _ _ hu2 (by rw [hp1h]; exact hstore.2)
      rw [hv1, hv]; exact ⟨encodeVal_u64_bound' v1, encodeVal_u64_bound' v⟩
    | _ =>
      have hnb : cont.tag.eval env ≠ Tag.binop2Cont := by rw [hcontTag]; exact tag_ne_of_toNat_ne (by simp [Lang.encodeCont, outermostPtr, terminalPtr, errorContPtr])
      simp [hactB2, hp1E.2.2.2.2.2.2.2.1, hnb] at h1

/-- Shared CEK transition + canonicality witness for non-op `stepValCont` branches (used by both
`.sound` and `.complete` resolution). -/
private theorem valCont_match_outermost {env : Env VestaFp} {vPtr : Ptr (Lin VestaFp)} {v : Lang.Val}
    {co : Lang.CommOracle} {sEnv : Lang.Env} (hv : evalShape (In := Ptr) env vPtr = Lang.encodeVal v) :
    (∃ st', Lang.CEK.step? co ⟨.expr (.val v), sEnv, .outermost⟩ = some st' ∧
      stepOutMatchesState (evalShape (In := StepOut) env ⟨vPtr, envEmptyPtrLin, terminalPtrLin, 0⟩) st') ∧
    IsBool (evalShape (In := StepOut) env ⟨vPtr, envEmptyPtrLin, terminalPtrLin, 0⟩).isErr ∧
    ((evalShape (In := StepOut) env ⟨vPtr, envEmptyPtrLin, terminalPtrLin, 0⟩).isErr = 0 →
      Ptr.WellFormedCanon (evalShape (In := StepOut) env ⟨vPtr, envEmptyPtrLin, terminalPtrLin, 0⟩).ctrl) := by
  refine ⟨⟨⟨.expr (.val v), [], .terminal⟩, rfl, Or.inl (by simp [evalShape_stepOut]), ?_⟩, IsBool.zero, fun _ => ?_⟩
  · simp only [evalShape_stepOut, evalShape_envEmptyPtrLin, evalShape_terminalPtrLin, Lin.eval_zero, zero_ne_one, ite_false,
      Lang.encodeControl, Lang.encodeExpr, Lang.encodeEnv, Lang.encodeCont]; exact ⟨hv, trivial, trivial⟩
  · simp only [evalShape_stepOut]; rw [hv]; exact (encodeVal_wellFormedVal v).2

private theorem valCont_match_lookup {env : Env VestaFp} {v : Lang.Val} {co : Lang.CommOracle}
    {sEnv : Lang.Env} {savedEnv : Lang.Env} {k' : Lang.Cont} :
    (∃ st', Lang.CEK.step? co ⟨.expr (.val v), sEnv, .lookup savedEnv k'⟩ = some st' ∧
      stepOutMatchesState (evalShape (In := StepOut) env errorStepOut) st') ∧
    IsBool (evalShape (In := StepOut) env errorStepOut).isErr ∧
    ((evalShape (In := StepOut) env errorStepOut).isErr = 0 → Ptr.WellFormedCanon (evalShape (In := StepOut) env errorStepOut).ctrl) :=
  ⟨⟨Lang.State.errorState, rfl, by simp [stepOutMatchesState, errorStepOut, IsBool]⟩, IsBool.one, fun h => absurd h one_ne_zero⟩

private theorem valCont_match_arg {env : Env VestaFp} {vPtr : Ptr (Lin VestaFp)} {p1 : ValContP1} {p2 : ValContP2}
    {funcRecClos h1 : Lin VestaFp} {h1A0 h1A h1B0 h1B : Ptr (Lin VestaFp)}
    {co : Lang.CommOracle} {v : Lang.Val} {sEnv savedEnv : Lang.Env} {argE : Lang.Expr} {k' : Lang.Cont}
    (h1' : p1.isArgCont.eval env = 1) (h2' : p1.isFuncCont.eval env = 0) (h6 : p1.isBinop1Cont.eval env = 0)
    (hfuncRecClos : funcRecClos.eval env = if p1.isFuncCont.eval env = 1 ∧ p2.fnIsRecClos.eval env = 1 then 1 else 0)
    (hh1A0 : evalShape (In := Ptr) env h1A0 = if funcRecClos.eval env = 1 then evalShape (In := Ptr) env p1.k1 else evalShape (In := Ptr) env vPtr)
    (hh1A : evalShape (In := Ptr) env h1A = if p1.isBinop1Cont.eval env = 1 then evalShape (In := Ptr) env p2.u2A else evalShape (In := Ptr) env h1A0)
    (hh1B0 : evalShape (In := Ptr) env h1B0 = if p1.isArgCont.eval env = 1 then evalShape (In := Ptr) env p1.k2 else evalShape (In := Ptr) env p2.u2B)
    (hh1B : evalShape (In := Ptr) env h1B = if p1.isBinop1Cont.eval env = 1 then evalShape (In := Ptr) env vPtr else evalShape (In := Ptr) env h1B0)
    (hh1 : h1.eval env = Lang.hashPair (evalShape (In := Ptr) env h1A) (evalShape (In := Ptr) env h1B))
    (hv : evalShape (In := Ptr) env vPtr = Lang.encodeVal v) (hk' : evalShape (In := Ptr) env p1.k2 = Lang.encodeCont k')
    (harg : evalShape (In := Ptr) env p2.u2A = Lang.encodeExpr argE) (hsaved : evalShape (In := Ptr) env p2.u2B = Lang.encodeEnv savedEnv) :
    (∃ st', Lang.CEK.step? co ⟨.expr (.val v), sEnv, .arg argE savedEnv k'⟩ = some st' ∧
      stepOutMatchesState (evalShape (In := StepOut) env ⟨p2.u2A, p2.u2B, ⟨.const Tag.funcCont, h1⟩, 0⟩) st') ∧
    IsBool (evalShape (In := StepOut) env ⟨p2.u2A, p2.u2B, ⟨.const Tag.funcCont, h1⟩, 0⟩).isErr ∧
    ((evalShape (In := StepOut) env ⟨p2.u2A, p2.u2B, ⟨.const Tag.funcCont, h1⟩, 0⟩).isErr = 0 →
      Ptr.WellFormedCanon (evalShape (In := StepOut) env ⟨p2.u2A, p2.u2B, ⟨.const Tag.funcCont, h1⟩, 0⟩).ctrl) := by
  have hfr0 : funcRecClos.eval env = 0 := by simp [hfuncRecClos, h2']
  refine ⟨⟨⟨.expr argE, savedEnv, .func v k'⟩, rfl, Or.inl (by simp [evalShape_stepOut]), ?_⟩, IsBool.zero, fun _ => ?_⟩
  · simp only [evalShape_stepOut, Lin.eval_zero, zero_ne_one, ite_false, Lang.encodeControl, Lang.encodeCont]
    refine ⟨harg, hsaved, ?_⟩; rw [evalShape_ptr]
    simp only [Lin.eval_const, hh1, hh1A, hh1A0, hh1B, hh1B0, hfr0, h1', h6, zero_ne_one, ite_true, ite_false, hv, hk']
  · simp only [evalShape_stepOut]; rw [harg]; exact encodeControl_wellFormedCanon (.expr argE)

private theorem valCont_match_let {env : Env VestaFp} {vPtr : Ptr (Lin VestaFp)} {p1 : ValContP1} {p2 : ValContP2}
    {funcRecClos h1 : Lin VestaFp} {h1A0 h1A h1B0 h1B : Ptr (Lin VestaFp)}
    {co : Lang.CommOracle} {v : Lang.Val} {sEnv savedEnv : Lang.Env} {body : Lang.Expr} {k' : Lang.Cont}
    (h1' : p1.isArgCont.eval env = 0) (h2' : p1.isFuncCont.eval env = 0) (h6 : p1.isBinop1Cont.eval env = 0)
    (hfuncRecClos : funcRecClos.eval env = if p1.isFuncCont.eval env = 1 ∧ p2.fnIsRecClos.eval env = 1 then 1 else 0)
    (hh1A0 : evalShape (In := Ptr) env h1A0 = if funcRecClos.eval env = 1 then evalShape (In := Ptr) env p1.k1 else evalShape (In := Ptr) env vPtr)
    (hh1A : evalShape (In := Ptr) env h1A = if p1.isBinop1Cont.eval env = 1 then evalShape (In := Ptr) env p2.u2A else evalShape (In := Ptr) env h1A0)
    (hh1B0 : evalShape (In := Ptr) env h1B0 = if p1.isArgCont.eval env = 1 then evalShape (In := Ptr) env p1.k2 else evalShape (In := Ptr) env p2.u2B)
    (hh1B : evalShape (In := Ptr) env h1B = if p1.isBinop1Cont.eval env = 1 then evalShape (In := Ptr) env vPtr else evalShape (In := Ptr) env h1B0)
    (hh1 : h1.eval env = Lang.hashPair (evalShape (In := Ptr) env h1A) (evalShape (In := Ptr) env h1B))
    (hv : evalShape (In := Ptr) env vPtr = Lang.encodeVal v) (hk' : evalShape (In := Ptr) env p1.k2 = Lang.encodeCont k')
    (hbody : evalShape (In := Ptr) env p2.u2A = Lang.encodeExpr body) (hsaved : evalShape (In := Ptr) env p2.u2B = Lang.encodeEnv savedEnv) :
    (∃ st', Lang.CEK.step? co ⟨.expr (.val v), sEnv, .let_ body savedEnv k'⟩ = some st' ∧
      stepOutMatchesState (evalShape (In := StepOut) env ⟨p2.u2A, ⟨.const Tag.envCons, h1⟩, p1.k2, 0⟩) st') ∧
    IsBool (evalShape (In := StepOut) env ⟨p2.u2A, ⟨.const Tag.envCons, h1⟩, p1.k2, 0⟩).isErr ∧
    ((evalShape (In := StepOut) env ⟨p2.u2A, ⟨.const Tag.envCons, h1⟩, p1.k2, 0⟩).isErr = 0 →
      Ptr.WellFormedCanon (evalShape (In := StepOut) env ⟨p2.u2A, ⟨.const Tag.envCons, h1⟩, p1.k2, 0⟩).ctrl) := by
  have hfr0 : funcRecClos.eval env = 0 := by simp [hfuncRecClos, h2']
  refine ⟨⟨⟨.expr body, v :: savedEnv, k'⟩, rfl, Or.inl (by simp [evalShape_stepOut]), ?_⟩, IsBool.zero, fun _ => ?_⟩
  · simp only [evalShape_stepOut, Lin.eval_zero, zero_ne_one, ite_false, Lang.encodeControl, Lang.encodeEnv]
    refine ⟨hbody, ?_, hk'⟩; rw [evalShape_ptr]
    simp only [Lin.eval_const, hh1, hh1A, hh1A0, hh1B, hh1B0, hfr0, h1', h6, zero_ne_one, ite_false, hv, hsaved]
  · simp only [evalShape_stepOut]; rw [hbody]; exact encodeControl_wellFormedCanon (.expr body)

private theorem valCont_match_if {env : Env VestaFp} {vPtr : Ptr (Lin VestaFp)} {p1 : ValContP1} {p2 : ValContP2}
    {co : Lang.CommOracle} {v : Lang.Val} {sEnv savedEnv : Lang.Env} {t e : Lang.Expr} {k' : Lang.Cont}
    (hvIsNil : p2.vIsNil.eval env = if vPtr.tag.eval env = Tag.nil then 1 else 0)
    (hbranch : evalShape (In := Ptr) env p2.branch = if p2.vIsNil.eval env = 1 then evalShape (In := Ptr) env p2.u3B else evalShape (In := Ptr) env p2.u3A)
    (hv : evalShape (In := Ptr) env vPtr = Lang.encodeVal v) (hk' : evalShape (In := Ptr) env p1.k2 = Lang.encodeCont k')
    (hsaved : evalShape (In := Ptr) env p2.u2B = Lang.encodeEnv savedEnv)
    (htE : evalShape (In := Ptr) env p2.u3A = Lang.encodeExpr t) (heE : evalShape (In := Ptr) env p2.u3B = Lang.encodeExpr e) :
    (∃ st', Lang.CEK.step? co ⟨.expr (.val v), sEnv, .if_ t e savedEnv k'⟩ = some st' ∧
      stepOutMatchesState (evalShape (In := StepOut) env ⟨p2.branch, p2.u2B, p1.k2, 0⟩) st') ∧
    IsBool (evalShape (In := StepOut) env ⟨p2.branch, p2.u2B, p1.k2, 0⟩).isErr ∧
    ((evalShape (In := StepOut) env ⟨p2.branch, p2.u2B, p1.k2, 0⟩).isErr = 0 →
      Ptr.WellFormedCanon (evalShape (In := StepOut) env ⟨p2.branch, p2.u2B, p1.k2, 0⟩).ctrl) := by
  have hvTag : vPtr.tag.eval env = (Lang.encodeVal v).tag := congrArg Ptr.tag hv
  refine ⟨?_, IsBool.zero, fun _ => ?_⟩
  · by_cases hvnil : v = .nil
    · subst hvnil; have hn1 : p2.vIsNil.eval env = 1 := by simp [hvIsNil, hvTag, Lang.encodeVal, nilPtr]
      refine ⟨⟨.expr e, savedEnv, k'⟩, by simp [Lang.CEK.step?], Or.inl (by simp [evalShape_stepOut]), ?_⟩
      simp only [evalShape_stepOut, Lin.eval_zero, zero_ne_one, ite_false, hbranch, hn1, ite_true, Lang.encodeControl]; exact ⟨heE, hsaved, hk'⟩
    · have hne : (Lang.encodeVal v).tag ≠ Tag.nil := fun h => hvnil ((val_tag_eq_nil_iff v).mp h)
      have hn0 : p2.vIsNil.eval env = 0 := by simp [hvIsNil, hvTag, hne]
      refine ⟨⟨.expr t, savedEnv, k'⟩, by simp [Lang.CEK.step?, beq_false_of_ne hvnil], Or.inl (by simp [evalShape_stepOut]), ?_⟩
      simp only [evalShape_stepOut, Lin.eval_zero, zero_ne_one, ite_false, hbranch, hn0, Lang.encodeControl]; exact ⟨htE, hsaved, hk'⟩
  · simp only [evalShape_stepOut]; rw [hbranch]; split_ifs
    · rw [heE]; exact encodeControl_wellFormedCanon (.expr e)
    · rw [htE]; exact encodeControl_wellFormedCanon (.expr t)

private theorem valCont_match_binop1 {env : Env VestaFp} {vPtr : Ptr (Lin VestaFp)} {p1 : ValContP1} {p2 : ValContP2}
    {h1 h2 : Lin VestaFp} {h1A h1B h2A h2B : Ptr (Lin VestaFp)}
    {co : Lang.CommOracle} {v : Lang.Val} {sEnv savedEnv : Lang.Env} {op : Lang.Op2} {a2 : Lang.Expr} {k' : Lang.Cont}
    (h6 : p1.isBinop1Cont.eval env = 1)
    (hh1A : evalShape (In := Ptr) env h1A = evalShape (In := Ptr) env p2.u2A)
    (hh1B : evalShape (In := Ptr) env h1B = evalShape (In := Ptr) env vPtr)
    (hh1 : h1.eval env = Lang.hashPair (evalShape (In := Ptr) env h1A) (evalShape (In := Ptr) env h1B))
    (hh2A : evalShape (In := Ptr) env h2A = if p1.isBinop1Cont.eval env = 1 then ⟨Tag.pair, h1.eval env⟩ else evalShape (In := Ptr) env vPtr)
    (hh2B : evalShape (In := Ptr) env h2B = if p1.isBinop1Cont.eval env = 1 then evalShape (In := Ptr) env p2.u3B else ⟨Tag.envCons, h1.eval env⟩)
    (hh2 : h2.eval env = Lang.hashPair (evalShape (In := Ptr) env h2A) (evalShape (In := Ptr) env h2B))
    (hv : evalShape (In := Ptr) env vPtr = Lang.encodeVal v) (hopEq : evalShape (In := Ptr) env p2.u2A = op2Ptr op)
    (ha2 : evalShape (In := Ptr) env p2.u2B = Lang.encodeExpr a2) (hsaved : evalShape (In := Ptr) env p2.u3A = Lang.encodeEnv savedEnv)
    (hk' : evalShape (In := Ptr) env p2.u3B = Lang.encodeCont k') :
    (∃ st', Lang.CEK.step? co ⟨.expr (.val v), sEnv, .binop1 op a2 savedEnv k'⟩ = some st' ∧
      stepOutMatchesState (evalShape (In := StepOut) env ⟨p2.u2B, p2.u3A, ⟨.const Tag.binop2Cont, h2⟩, 0⟩) st') ∧
    IsBool (evalShape (In := StepOut) env ⟨p2.u2B, p2.u3A, ⟨.const Tag.binop2Cont, h2⟩, 0⟩).isErr ∧
    ((evalShape (In := StepOut) env ⟨p2.u2B, p2.u3A, ⟨.const Tag.binop2Cont, h2⟩, 0⟩).isErr = 0 →
      Ptr.WellFormedCanon (evalShape (In := StepOut) env ⟨p2.u2B, p2.u3A, ⟨.const Tag.binop2Cont, h2⟩, 0⟩).ctrl) := by
  refine ⟨⟨⟨.expr a2, savedEnv, .binop2 op v k'⟩, rfl, Or.inl (by simp [evalShape_stepOut]), ?_⟩, IsBool.zero, fun _ => ?_⟩
  · simp only [evalShape_stepOut, Lin.eval_zero, zero_ne_one, ite_false, Lang.encodeControl, Lang.encodeCont, Lang.mkPair]
    refine ⟨ha2, hsaved, ?_⟩; rw [evalShape_ptr]
    simp only [Lin.eval_const, hh2, hh2A, hh2B, hh1, hh1A, hh1B, h6, ite_true, hopEq, hv, hk']
  · simp only [evalShape_stepOut]; rw [ha2]; exact encodeControl_wellFormedCanon (.expr a2)

private theorem valCont_match_func_clos {env : Env VestaFp} {co : Lang.CommOracle}
    {v : Lang.Val} {sEnv cEnv : Lang.Env} {body : Lang.Expr} {k' : Lang.Cont}
    {vPtr : Ptr (Lin VestaFp)} {p1 : ValContP1} {p2 : ValContP2}
    {funcRecClos h1 h2 fnNewEnvH : Lin VestaFp} {h1A0 h1A h1B0 h1B : Ptr (Lin VestaFp)}
    (h1' : p1.isArgCont.eval env = 0) (h6 : p1.isBinop1Cont.eval env = 0)
    (hc1 : p2.fnIsClos.eval env = 1) (hr0 : p2.fnIsRecClos.eval env = 0) (hfr0 : funcRecClos.eval env = 0)
    (hh1A0 : evalShape (In := Ptr) env h1A0 = if funcRecClos.eval env = 1 then evalShape (In := Ptr) env p1.k1 else evalShape (In := Ptr) env vPtr)
    (hh1A : evalShape (In := Ptr) env h1A = if p1.isBinop1Cont.eval env = 1 then evalShape (In := Ptr) env p2.u2A else evalShape (In := Ptr) env h1A0)
    (hh1B0 : evalShape (In := Ptr) env h1B0 = if p1.isArgCont.eval env = 1 then evalShape (In := Ptr) env p1.k2 else evalShape (In := Ptr) env p2.u2B)
    (hh1B : evalShape (In := Ptr) env h1B = if p1.isBinop1Cont.eval env = 1 then evalShape (In := Ptr) env vPtr else evalShape (In := Ptr) env h1B0)
    (hh1 : h1.eval env = Lang.hashPair (evalShape (In := Ptr) env h1A) (evalShape (In := Ptr) env h1B))
    (hfnNewEnvH : fnNewEnvH.eval env = if p2.fnIsClos.eval env = 1 then h1.eval env else h2.eval env)
    (hv : evalShape (In := Ptr) env vPtr = Lang.encodeVal v)
    (hk' : evalShape (In := Ptr) env p1.k2 = Lang.encodeCont k')
    (hbody : evalShape (In := Ptr) env p2.u2A = Lang.encodeExpr body)
    (hcenv : evalShape (In := Ptr) env p2.u2B = Lang.encodeEnv cEnv) :
    ∃ st', Lang.CEK.step? co ⟨.expr (.val v), sEnv, .func (.closure body cEnv) k'⟩ = some st' ∧
      stepOutMatchesState (evalShape (In := StepOut) env ⟨p2.u2A, ⟨.const Tag.envCons, fnNewEnvH⟩, p1.k2, 1 - (p2.fnIsClos + p2.fnIsRecClos)⟩) st' := by
  refine ⟨⟨.expr body, v :: cEnv, k'⟩, rfl, by simp [hc1, hr0, IsBool], ?_⟩
  simp only [evalShape_stepOut, Lin.eval_sub, Lin.eval_add, Lin.eval_one, hc1, hr0, add_zero, sub_self, zero_ne_one, ite_false, Lang.encodeControl, Lang.encodeEnv]
  refine ⟨hbody, ?_, hk'⟩; rw [evalShape_ptr]
  simp only [Lin.eval_const, hfnNewEnvH, hc1, ite_true, hh1, hh1A, hh1A0, hh1B, hh1B0, hfr0, h1', h6, zero_ne_one, ite_false, hv, hcenv]

private theorem valCont_match_func_recClos {env : Env VestaFp} {co : Lang.CommOracle}
    {v : Lang.Val} {sEnv cEnv : Lang.Env} {fnBody : Lang.Expr} {k' : Lang.Cont}
    {vPtr : Ptr (Lin VestaFp)} {p1 : ValContP1} {p2 : ValContP2}
    {funcRecClos h1 h2 fnNewEnvH : Lin VestaFp} {h1A0 h1A h1B0 h1B h2A h2B : Ptr (Lin VestaFp)}
    (h1' : p1.isArgCont.eval env = 0) (h6 : p1.isBinop1Cont.eval env = 0)
    (hc0 : p2.fnIsClos.eval env = 0) (hr1 : p2.fnIsRecClos.eval env = 1) (hfr1 : funcRecClos.eval env = 1)
    (hh1A0 : evalShape (In := Ptr) env h1A0 = if funcRecClos.eval env = 1 then evalShape (In := Ptr) env p1.k1 else evalShape (In := Ptr) env vPtr)
    (hh1A : evalShape (In := Ptr) env h1A = if p1.isBinop1Cont.eval env = 1 then evalShape (In := Ptr) env p2.u2A else evalShape (In := Ptr) env h1A0)
    (hh1B0 : evalShape (In := Ptr) env h1B0 = if p1.isArgCont.eval env = 1 then evalShape (In := Ptr) env p1.k2 else evalShape (In := Ptr) env p2.u2B)
    (hh1B : evalShape (In := Ptr) env h1B = if p1.isBinop1Cont.eval env = 1 then evalShape (In := Ptr) env vPtr else evalShape (In := Ptr) env h1B0)
    (hh1 : h1.eval env = Lang.hashPair (evalShape (In := Ptr) env h1A) (evalShape (In := Ptr) env h1B))
    (hh2A : evalShape (In := Ptr) env h2A = if p1.isBinop1Cont.eval env = 1 then ⟨Tag.pair, h1.eval env⟩ else evalShape (In := Ptr) env vPtr)
    (hh2B : evalShape (In := Ptr) env h2B = if p1.isBinop1Cont.eval env = 1 then evalShape (In := Ptr) env p2.u3B else ⟨Tag.envCons, h1.eval env⟩)
    (hh2 : h2.eval env = Lang.hashPair (evalShape (In := Ptr) env h2A) (evalShape (In := Ptr) env h2B))
    (hfnNewEnvH : fnNewEnvH.eval env = if p2.fnIsClos.eval env = 1 then h1.eval env else h2.eval env)
    (hv : evalShape (In := Ptr) env vPtr = Lang.encodeVal v)
    (hfnEq : evalShape (In := Ptr) env p1.k1 = Lang.encodeVal (.recClosure fnBody cEnv))
    (hk' : evalShape (In := Ptr) env p1.k2 = Lang.encodeCont k')
    (hbody : evalShape (In := Ptr) env p2.u2A = Lang.encodeExpr fnBody)
    (hrenv : evalShape (In := Ptr) env p2.u2B = Lang.encodeEnv cEnv) :
    ∃ st', Lang.CEK.step? co ⟨.expr (.val v), sEnv, .func (.recClosure fnBody cEnv) k'⟩ = some st' ∧
      stepOutMatchesState (evalShape (In := StepOut) env ⟨p2.u2A, ⟨.const Tag.envCons, fnNewEnvH⟩, p1.k2, 1 - (p2.fnIsClos + p2.fnIsRecClos)⟩) st' := by
  refine ⟨⟨.expr fnBody, v :: .recClosure fnBody cEnv :: cEnv, k'⟩, rfl, by simp [hc0, hr1, IsBool], ?_⟩
  simp only [evalShape_stepOut, Lin.eval_sub, Lin.eval_add, Lin.eval_one, hc0, hr1, zero_add, sub_self, zero_ne_one, ite_false, Lang.encodeControl, Lang.encodeEnv]
  refine ⟨hbody, ?_, hk'⟩; rw [evalShape_ptr]
  simp only [Lin.eval_const, hfnNewEnvH, hc0, zero_ne_one, ite_false, hh2, hh2A, hh2B, hh1, hh1A, hh1A0, hh1B, hh1B0, hfr1, ite_true, h1', h6, hv, hfnEq, hrenv]

private theorem stepValCont_sound_unop {env : Env VestaFp} {qs : List (Vector VestaFp 5)}
    {co : Lang.CommOracle} {v : Lang.Val} {sEnv : Lang.Env} {op : Lang.Op1} {k' : Lang.Cont}
    {vPtr envPtr k2 op1Val : Ptr (Lin VestaFp)} {op1Err secU64Hash : Lin VestaFp}
    (hCoWF : CommOracle.WellFormed co)
    (hv : evalShape (In := Ptr) env vPtr = Lang.encodeVal v)
    (henv : evalShape (In := Ptr) env envPtr = Lang.encodeEnv sEnv)
    (hk' : evalShape (In := Ptr) env k2 = Lang.encodeCont k')
    (hstQs : ∀ q ∈ stateQueries ⟨.expr (.val v), sEnv, .unop op k'⟩, q ∈ qs)
    (horQs : ∀ q ∈ oracleStepQueries co ⟨.expr (.val v), sEnv, .unop op k'⟩, q ∈ qs)
    (hop1Post : stepOp1PtrPostWithQueries qs (1, op1Ptr op, Lang.encodeVal v)
      ((evalShape (In := Ptr) env op1Val, op1Err.eval env), secU64Hash.eval env)) :
    let outS := evalShape (In := StepOut) env ⟨op1Val, envPtr, k2, op1Err⟩
    HasLane1Collision qs ∨
      (∃ co' st', LurkProofs.Lang.OracleExtends co co' ∧ CommOracle.WellFormed co' ∧
        Lang.CEK.step? co' ⟨.expr (.val v), sEnv, .unop op k'⟩ = some st' ∧ stepOutMatchesState outS st') ∨
      (outS.isErr = 0 ∧ (((if outS.ctrl.tag = Tag.u64 then outS.ctrl.hash else 0) + secU64Hash.eval env).toNat < 2 ^ 64 →
        (∃ co' st', LurkProofs.Lang.OracleExtends co co' ∧ CommOracle.WellFormed co' ∧
          Lang.CEK.step? co' ⟨.expr (.val v), sEnv, .unop op k'⟩ = some st' ∧ stepOutMatchesState outS st') ∨
        StepOpensOpaqueCompound co ⟨.expr (.val v), sEnv, .unop op k'⟩)) := by
  intro outS
  have hrel := stepOp1_sound_of_ptrPost hop1Post (fun _ hq => hstQs _ (by simp [stateQueries, controlQueries, exprQueries, hq]))
  have liftSame : (HasLane1Collision qs ∨ ∃ st', Lang.CEK.step? co ⟨.expr (.val v), sEnv, .unop op k'⟩ = some st' ∧ stepOutMatchesState outS st') →
      HasLane1Collision qs ∨
        (∃ co' st', LurkProofs.Lang.OracleExtends co co' ∧ CommOracle.WellFormed co' ∧
          Lang.CEK.step? co' ⟨.expr (.val v), sEnv, .unop op k'⟩ = some st' ∧ stepOutMatchesState outS st') ∨
        (outS.isErr = 0 ∧ (((if outS.ctrl.tag = Tag.u64 then outS.ctrl.hash else 0) + secU64Hash.eval env).toNat < 2 ^ 64 →
          (∃ co' st', LurkProofs.Lang.OracleExtends co co' ∧ CommOracle.WellFormed co' ∧
            Lang.CEK.step? co' ⟨.expr (.val v), sEnv, .unop op k'⟩ = some st' ∧ stepOutMatchesState outS st') ∨
          StepOpensOpaqueCompound co ⟨.expr (.val v), sEnv, .unop op k'⟩)) :=
    fun h => h.elim Or.inl fun ⟨st', hst', hm⟩ => Or.inr (Or.inl ⟨co, st', LurkProofs.Lang.OracleExtends.refl co, hCoWF, hst', hm⟩)
  have finishOk : ∀ v' : Lang.Val, Lang.evalOp1 co op v = .ok v' →
      op1Err.eval env = 0 ∧ evalShape (In := Ptr) env op1Val = Lang.encodeVal v' →
      HasLane1Collision qs ∨ ∃ st', Lang.CEK.step? co ⟨.expr (.val v), sEnv, .unop op k'⟩ = some st' ∧ stepOutMatchesState outS st' :=
    fun v' hop ⟨he0, hr⟩ => Or.inr ⟨⟨.expr (.val v'), sEnv, k'⟩, by simp [Lang.CEK.step?, hop], Or.inl he0,
      by simp only [outS, evalShape_stepOut, he0, zero_ne_one, ite_false, Lang.encodeControl, Lang.encodeExpr]; exact ⟨hr, henv, hk'⟩⟩
  have finishErr : Lang.evalOp1 co op v = .typeError → op1Err.eval env = 1 →
      HasLane1Collision qs ∨ ∃ st', Lang.CEK.step? co ⟨.expr (.val v), sEnv, .unop op k'⟩ = some st' ∧ stepOutMatchesState outS st' :=
    fun hop he1 => Or.inr ⟨Lang.State.errorState, by simp [Lang.CEK.step?, hop], by simp [outS, stepOutMatchesState, he1, IsBool]⟩
  cases op with
  | car => apply liftSame; cases v with | cons a _ => exact hrel.elim Or.inl (finishOk a rfl) | nil => exact finishOk .nil rfl hrel | _ => exact finishErr rfl hrel
  | cdr => apply liftSame; cases v with | cons _ d => exact hrel.elim Or.inl (finishOk d rfl) | nil => exact finishOk .nil rfl hrel | _ => exact finishErr rfl hrel
  | atom => apply liftSame; cases v with | cons _ _ => exact finishOk .nil rfl hrel | _ => exact finishOk (.sym "t") rfl hrel
  | commit => exact liftSame (finishOk (.comm (Lang.commitHash 0 v)) rfl hrel)
  | num | u64 | comm => apply liftSame; cases v <;> first | exact finishOk _ rfl hrel | exact finishErr rfl hrel
  | open_ =>
    cases v with
    | comm d | num d =>
      dsimp only at hrel; obtain ⟨he0, ⟨sec, hcomm, hcommMem⟩, hvt, hnc, hsec0⟩ := hrel
      cases hco : co d with
      | some p' =>
        rcases p' with ⟨s', v'⟩; apply liftSame
        rcases poseidonCommHash_eq_imp_eq_or_collision (hcomm.trans (hCoWF.1 d s' v' hco).symm) with ⟨_, hp⟩ | hcol
        · exact finishOk v' (by simp [Lang.evalOp1, hco]) ⟨he0, hp⟩
        · exact Or.inl (HasLane1Collision.of_two hcommMem (horQs _ (by simp [oracleStepQueries, hco])) hcol)
      | none =>
        refine Or.inr (Or.inr ⟨he0, fun hPool => ?_⟩)
        have hwfP : Ptr.WellFormedVal (evalShape (In := Ptr) env op1Val) := ⟨hvt, hnc, fun hu => by
          have hctrl : outS.ctrl = evalShape (In := Ptr) env op1Val := rfl
          rw [hctrl, hsec0, add_zero] at hPool; split_ifs at hPool; exact hPool⟩
        rcases wellFormedVal_decodes_or_undecodedCompound hwfP with ⟨v', hwfV', hssV', hvEq⟩ | hundec
        · refine Or.inl ⟨CommOracle.extendAt co d sec v', ⟨.expr (.val v'), sEnv, k'⟩, CommOracle.extendAt_extends hco,
            CommOracle.extendAt_wellFormed hCoWF hwfV' hssV' (by unfold Lang.commitHash; rw [hvEq]; exact hcomm),
            by simp [Lang.CEK.step?, Lang.evalOp1, CommOracle.extendAt], Or.inl he0,
            by simp only [outS, evalShape_stepOut, he0, zero_ne_one, ite_false, Lang.encodeControl, Lang.encodeExpr]; exact ⟨hvEq.symm, henv, hk'⟩⟩
        · exact Or.inr ⟨hco, sec, evalShape (In := Ptr) env op1Val, hcomm, hwfP, hundec⟩
    | _ => exact liftSame (finishErr rfl hrel)
  | secret =>
    cases v with
    | comm d | num d =>
      dsimp only at hrel; obtain ⟨he0, sec, payload, hcomm, hcommMem, hres, hvt, hnc, hsecEq⟩ := hrel
      cases hco : co d with
      | some p' =>
        rcases p' with ⟨s', v'⟩; apply liftSame
        rcases poseidonCommHash_eq_imp_eq_or_collision (hcomm.trans (hCoWF.1 d s' v' hco).symm) with ⟨hsec, _⟩ | hcol
        · exact finishOk (.num s') (by simp [Lang.evalOp1, hco]) ⟨he0, by rw [hres, hsec]; rfl⟩
        · exact Or.inl (HasLane1Collision.of_two hcommMem (horQs _ (by simp [oracleStepQueries, hco])) hcol)
      | none =>
        refine Or.inr (Or.inr ⟨he0, fun hPool => ?_⟩)
        have hwfP : Ptr.WellFormedVal payload := ⟨hvt, hnc, fun hu => by
          have hne : Tag.num ≠ Tag.u64 := tag_ne_of_toNat_ne (by simp)
          have hctrl : outS.ctrl = evalShape (In := Ptr) env op1Val := rfl
          rw [hctrl, hres, hsecEq] at hPool; simp only [hne, hu, ↓reduceIte, zero_add] at hPool; exact hPool⟩
        rcases wellFormedVal_decodes_or_undecodedCompound hwfP with ⟨v', hwfV', hssV', hvEq⟩ | hundec
        · refine Or.inl ⟨CommOracle.extendAt co d sec v', ⟨.expr (.val (.num sec)), sEnv, k'⟩, CommOracle.extendAt_extends hco,
            CommOracle.extendAt_wellFormed hCoWF hwfV' hssV' (by unfold Lang.commitHash; rw [hvEq]; exact hcomm),
            by simp [Lang.CEK.step?, Lang.evalOp1, CommOracle.extendAt], Or.inl he0,
            by simp only [outS, evalShape_stepOut, he0, zero_ne_one, ite_false, Lang.encodeControl, Lang.encodeExpr, Lang.encodeVal]; exact ⟨hres, henv, hk'⟩⟩
        · exact Or.inr ⟨hco, sec, payload, hcomm, hwfP, hundec⟩
    | _ => exact liftSame (finishErr rfl hrel)

/-- Pure CEK resolution for `stepValCont` in `.sound` mode (`AUD-26`, `AUD-27`). -/
private theorem stepValCont_sound_resolve {env : Env VestaFp} {qs : List (Vector VestaFp 5)}
    {active : Lin VestaFp} {vPtr envPtr cont : Ptr (Lin VestaFp)}
    {p1 : ValContP1} {p2 : ValContP2} {o : ValContOps}
    (hp1E : p1.Eval env active cont) (hp1S : p1.Sound env qs cont)
    (hp2E : p2.Eval env active vPtr p1) (hp2S : p2.Sound env qs p1)
    (hoE : o.Eval env active p1) (hoS : o.Sound env qs vPtr p1 p2)
    {funcRecClos h1 h2 fnNewEnvH : Lin VestaFp} {h1A0 h1A h1B0 h1B h2A h2B : Ptr (Lin VestaFp)} {out : StepOut (Lin VestaFp)}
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
  dsimp only; rw [evalShape_stepOut_single, hsel]
  have hsels := valCont_eval_sels hp1E
  obtain ⟨hkPair, hkPairMem⟩ := hp1S
  obtain ⟨hfnIsClos, hfnIsRecClos, hfuncClosOrRec, hactiveU2, hactiveU3, hu3Target, hvIsNil, hbranch⟩ := hp2E
  obtain ⟨hu2Pair, hu2PairMem, hu3Pair, hu3PairMem⟩ := hp2S
  obtain ⟨hactiveUnop, hactiveB2⟩ := hoE; obtain ⟨hop1Post, hop2Post⟩ := hoS
  have hcontTag : cont.tag.eval env = (Lang.encodeCont st.cont).tag := congrArg Ptr.tag hcont
  have hcontHash : cont.hash.eval env = (Lang.encodeCont st.cont).hash := congrArg Ptr.hash hcont
  rcases st with ⟨sCtrl, sEnv, sCont⟩
  simp only at hctrl_v hwf hss hcont_ne henv hcont hcontTag hcontHash hstQs horQs; subst hctrl_v
  have liftSame : ∀ {outS : StepOut VestaFp} {secH : VestaFp},
      (HasLane1Collision qs ∨ ∃ st', Lang.CEK.step? co ⟨.expr (.val v), sEnv, sCont⟩ = some st' ∧ stepOutMatchesState outS st') →
      HasLane1Collision qs ∨
        (∃ co' st', LurkProofs.Lang.OracleExtends co co' ∧ CommOracle.WellFormed co' ∧
          Lang.CEK.step? co' ⟨.expr (.val v), sEnv, sCont⟩ = some st' ∧ stepOutMatchesState outS st') ∨
        (outS.isErr = 0 ∧ (((if outS.ctrl.tag = Tag.u64 then outS.ctrl.hash else 0) + secH).toNat < 2 ^ 64 →
          (∃ co' st', LurkProofs.Lang.OracleExtends co co' ∧ CommOracle.WellFormed co' ∧
            Lang.CEK.step? co' ⟨.expr (.val v), sEnv, sCont⟩ = some st' ∧ stepOutMatchesState outS st') ∨
          StepOpensOpaqueCompound co ⟨.expr (.val v), sEnv, sCont⟩)) := fun h =>
    h.elim Or.inl fun ⟨st', hst', hm⟩ => Or.inr (Or.inl ⟨co, st', LurkProofs.Lang.OracleExtends.refl co, hCoWF, hst', hm⟩)
  cases sCont with
  | terminal => exact absurd rfl hcont_ne.1
  | error => exact absurd rfl hcont_ne.2
  | outermost =>
    obtain ⟨h0, h1', h2', h3, h4, h5, h6, h7, hk, _⟩ := hsels.1 (by simpa [Lang.encodeCont, outermostPtr] using hcontTag)
    rw [h0, h1', h2', h3, h4, h5, h6, h7, hk, sub_self, weightedSumStepOut_cons_one _ _ (by simp)]
    exact liftSame (Or.inr (valCont_match_outermost hv).1)
  | lookup _ _ =>
    obtain ⟨h0, h1', h2', h3, h4, h5, h6, h7, hk, _⟩ := hsels.2.1 (by simpa [Lang.encodeCont] using hcontTag)
    rw [h0, h1', h2', h3, h4, h5, h6, h7, hk, sub_zero]; simp only [weightedSumStepOut_cons_zero]
    rw [weightedSumStepOut_cons_one _ _ (by simp)]; exact liftSame (Or.inr valCont_match_lookup.1)
  | arg argE savedEnv k' =>
    apply liftSame
    obtain ⟨h0, h1', h2', h3, h4, h5, h6, h7, hk, hactU1⟩ := hsels.2.2.1 (by simpa [Lang.encodeCont] using hcontTag) hact
    have hactU2 : p2.activeU2.eval env = 1 := by simp [hactiveU2, hact, hfuncClosOrRec, h1', h2', h3, h4, h6, h7]
    have hp1 := hkPair hactU1; rw [hcontHash] at hp1; simp only [Lang.encodeCont] at hp1
    rcases hashPair_eq_imp_eq_or_collision hp1 with ⟨hpArgEnv, hk'⟩ | hcol
    · have hp1h := congrArg Ptr.hash hpArgEnv; simp only [evalShape_ptr, Lang.mkPair] at hp1h
      have hp2 := hu2Pair hactU2; rw [hp1h] at hp2
      rcases hashPair_eq_imp_eq_or_collision hp2 with ⟨hargE, hsaved⟩ | hcol
      · rw [h0, h1', h2', h3, h4, h5, h6, h7, hk, sub_self]; simp only [weightedSumStepOut_cons_zero]; rw [weightedSumStepOut_cons_one _ _ (by simp)]
        exact Or.inr (valCont_match_arg h1' h2' h6 hfuncRecClos hh1A0 hh1A hh1B0 hh1B hh1 hv hk' hargE hsaved).1
      · exact Or.inl (HasLane1Collision.of_two (hu2PairMem hactU2) (hstQs _ (by simp [stateQueries, contQueries])) hcol)
    · exact Or.inl (HasLane1Collision.of_two (hkPairMem hactU1) (hstQs _ (by simp [stateQueries, contQueries])) hcol)
  | func fnVal k' =>
    apply liftSame
    obtain ⟨h0, h1', h2', h3, h4, h5, h6, h7, hk, hactU1⟩ := hsels.2.2.2.1 (by simpa [Lang.encodeCont] using hcontTag) hact
    have hp1 := hkPair hactU1; rw [hcontHash] at hp1; simp only [Lang.encodeCont] at hp1
    rcases hashPair_eq_imp_eq_or_collision hp1 with ⟨hfnEq, hk'⟩ | hcol
    · have hfnTag : p1.k1.tag.eval env = (Lang.encodeVal fnVal).tag := by simpa [evalShape_ptr] using congrArg Ptr.tag hfnEq
      have hfnHash : p1.k1.hash.eval env = (Lang.encodeVal fnVal).hash := by simpa [evalShape_ptr] using congrArg Ptr.hash hfnEq
      rw [h0, h1', h2', h3, h4, h5, h6, h7, hk, sub_self]; simp only [weightedSumStepOut_cons_zero]; rw [weightedSumStepOut_cons_one _ _ (by simp)]
      cases fnVal with
      | closure body cEnv =>
        have hc1 : p2.fnIsClos.eval env = 1 := by simp [hfnIsClos, hfnTag, Lang.encodeVal]
        have hr0 : p2.fnIsRecClos.eval env = 0 := by simp [hfnIsRecClos, hfnTag, Lang.encodeVal, tag_closure_ne_recClosure]
        have hactU2 : p2.activeU2.eval env = 1 := by simp [hactiveU2, hact, hfuncClosOrRec, h1', h2', h3, h4, h6, h7, hc1, hr0]
        have hp2 := hu2Pair hactU2; rw [hfnHash] at hp2; simp only [Lang.encodeVal] at hp2
        rcases hashPair_eq_imp_eq_or_collision hp2 with ⟨hbody, hcenv⟩ | hcol
        · exact Or.inr (valCont_match_func_clos h1' h6 hc1 hr0 (by simp [hfuncRecClos, hr0]) hh1A0 hh1A hh1B0 hh1B hh1 hfnNewEnvH hv hk' hbody hcenv)
        · exact Or.inl (HasLane1Collision.of_two (hu2PairMem hactU2) (hstQs _ (by simp [stateQueries, contQueries, valQueries])) hcol)
      | recClosure fnBody cEnv =>
        have hc0 : p2.fnIsClos.eval env = 0 := by simp [hfnIsClos, hfnTag, Lang.encodeVal, tag_closure_ne_recClosure.symm]
        have hr1 : p2.fnIsRecClos.eval env = 1 := by simp [hfnIsRecClos, hfnTag, Lang.encodeVal]
        have hactU2 : p2.activeU2.eval env = 1 := by simp [hactiveU2, hact, hfuncClosOrRec, h1', h2', h3, h4, h6, h7, hc0, hr1]
        have hp2 := hu2Pair hactU2; rw [hfnHash] at hp2; simp only [Lang.encodeVal] at hp2
        rcases hashPair_eq_imp_eq_or_collision hp2 with ⟨hbody, hrenv⟩ | hcol
        · exact Or.inr (valCont_match_func_recClos h1' h6 hc0 hr1 (by simp [hfuncRecClos, h2', hr1]) hh1A0 hh1A hh1B0 hh1B hh1 hh2A hh2B hh2 hfnNewEnvH hv hfnEq hk' hbody hrenv)
        · exact Or.inl (HasLane1Collision.of_two (hu2PairMem hactU2) (hstQs _ (by simp [stateQueries, contQueries, valQueries])) hcol)
      | nil | cons _ _ | sym _ | num _ | u64 _ | comm _ =>
        exact Or.inr ⟨Lang.State.errorState, rfl, by simp [stepOutMatchesState, hfnIsClos, hfnIsRecClos, hfnTag, tag_ne_of_toNat_ne, Lang.encodeVal, nilPtr, IsBool]⟩
    · exact Or.inl (HasLane1Collision.of_two (hkPairMem hactU1) (hstQs _ (by simp [stateQueries, contQueries])) hcol)
  | let_ body savedEnv k' =>
    apply liftSame
    obtain ⟨h0, h1', h2', h3, h4, h5, h6, h7, hk, hactU1⟩ := hsels.2.2.2.2.1 (by simpa [Lang.encodeCont] using hcontTag) hact
    have hactU2 : p2.activeU2.eval env = 1 := by simp [hactiveU2, hact, hfuncClosOrRec, h1', h2', h3, h4, h6, h7]
    have hp1 := hkPair hactU1; rw [hcontHash] at hp1; simp only [Lang.encodeCont] at hp1
    rcases hashPair_eq_imp_eq_or_collision hp1 with ⟨hpBodyEnv, hk'⟩ | hcol
    · have hp1h := congrArg Ptr.hash hpBodyEnv; simp only [evalShape_ptr, Lang.mkPair] at hp1h
      have hp2 := hu2Pair hactU2; rw [hp1h] at hp2
      rcases hashPair_eq_imp_eq_or_collision hp2 with ⟨hbody, hsaved⟩ | hcol
      · rw [h0, h1', h2', h3, h4, h5, h6, h7, hk, sub_self]; simp only [weightedSumStepOut_cons_zero]; rw [weightedSumStepOut_cons_one _ _ (by simp)]
        exact Or.inr (valCont_match_let h1' h2' h6 hfuncRecClos hh1A0 hh1A hh1B0 hh1B hh1 hv hk' hbody hsaved).1
      · exact Or.inl (HasLane1Collision.of_two (hu2PairMem hactU2) (hstQs _ (by simp [stateQueries, contQueries])) hcol)
    · exact Or.inl (HasLane1Collision.of_two (hkPairMem hactU1) (hstQs _ (by simp [stateQueries, contQueries])) hcol)
  | if_ thenE elseE savedEnv k' =>
    apply liftSame
    obtain ⟨h0, h1', h2', h3, h4, h5, h6, h7, hk, hactU1⟩ := hsels.2.2.2.2.2.1 (by simpa [Lang.encodeCont] using hcontTag) hact
    have hactU2 : p2.activeU2.eval env = 1 := by simp [hactiveU2, hact, hfuncClosOrRec, h1', h2', h3, h4, h6, h7]
    have hactU3 : p2.activeU3.eval env = 1 := by simp [hactiveU3, hact, h4, h6]
    have hp1 := hkPair hactU1; rw [hcontHash] at hp1; simp only [Lang.encodeCont] at hp1
    rcases hashPair_eq_imp_eq_or_collision hp1 with ⟨hpBEnv, hk'⟩ | hcol
    · have hp1h := congrArg Ptr.hash hpBEnv; simp only [evalShape_ptr, Lang.mkPair] at hp1h
      have hp2 := hu2Pair hactU2; rw [hp1h] at hp2
      rcases hashPair_eq_imp_eq_or_collision hp2 with ⟨hpBr, hsaved⟩ | hcol
      · have hp2h := congrArg Ptr.hash hpBr; simp only [evalShape_ptr] at hp2h
        have hu3h : p2.u3Target.hash.eval env = Lang.hashPair (Lang.encodeExpr thenE) (Lang.encodeExpr elseE) := by
          have := congrArg Ptr.hash hu3Target; simp only [evalShape_ptr, h6, zero_ne_one, ite_false] at this; exact this.trans hp2h
        have hp3 := hu3Pair hactU3; rw [hu3h] at hp3
        rcases hashPair_eq_imp_eq_or_collision hp3 with ⟨hthen, helse⟩ | hcol
        · rw [h0, h1', h2', h3, h4, h5, h6, h7, hk, sub_self]; simp only [weightedSumStepOut_cons_zero]; rw [weightedSumStepOut_cons_one _ _ (by simp)]
          exact Or.inr (valCont_match_if hvIsNil hbranch hv hk' hsaved hthen helse).1
        · exact Or.inl (HasLane1Collision.of_two (hu3PairMem hactU3) (hstQs _ (by simp [stateQueries, contQueries])) hcol)
      · exact Or.inl (HasLane1Collision.of_two (hu2PairMem hactU2) (hstQs _ (by simp [stateQueries, contQueries, Lang.mkPair])) hcol)
    · exact Or.inl (HasLane1Collision.of_two (hkPairMem hactU1) (hstQs _ (by simp [stateQueries, contQueries])) hcol)
  | unop op k' =>
    obtain ⟨h0, h1', h2', h3, h4, h5, h6, h7, hk, hactU1⟩ := hsels.2.2.2.2.2.2.1 (by simpa [Lang.encodeCont] using hcontTag) hact
    have hact1 : o.activeUnop.eval env = 1 := by simp [hactiveUnop, hact, h5]
    have hp1 := hkPair hactU1; rw [hcontHash] at hp1; simp only [Lang.encodeCont] at hp1
    rcases hashPair_eq_imp_eq_or_collision hp1 with ⟨hopEq, hk'⟩ | hcol
    · rw [h0, h1', h2', h3, h4, h5, h6, h7, hk, sub_self]; simp only [weightedSumStepOut_cons_zero]; rw [weightedSumStepOut_cons_one _ _ (by simp)]
      rw [hact1, hopEq, hv] at hop1Post
      exact stepValCont_sound_unop hCoWF hv henv hk' hstQs horQs hop1Post
    · exact Or.inl (HasLane1Collision.of_two (hkPairMem hactU1) (hstQs _ (by simp [stateQueries, contQueries])) hcol)
  | binop1 op a2 savedEnv k' =>
    apply liftSame
    obtain ⟨h0, h1', h2', h3, h4, h5, h6, h7, hk, hactU1⟩ := hsels.2.2.2.2.2.2.2.1 (by simpa [Lang.encodeCont] using hcontTag) hact
    have hactU2 : p2.activeU2.eval env = 1 := by simp [hactiveU2, hact, hfuncClosOrRec, h1', h2', h3, h4, h6, h7]
    have hactU3 : p2.activeU3.eval env = 1 := by simp [hactiveU3, hact, h4, h6]
    have hp1 := hkPair hactU1; rw [hcontHash] at hp1; simp only [Lang.encodeCont] at hp1
    rcases hashPair_eq_imp_eq_or_collision hp1 with ⟨hpOpA2, hpEnvK⟩ | hcol
    · have hp1h := congrArg Ptr.hash hpOpA2; simp only [evalShape_ptr, Lang.mkPair] at hp1h
      have hp2 := hu2Pair hactU2; rw [hp1h] at hp2
      rcases hashPair_eq_imp_eq_or_collision hp2 with ⟨hopEq, ha2⟩ | hcol
      · have hp2h := congrArg Ptr.hash hpEnvK; simp only [evalShape_ptr] at hp2h
        have hu3h : p2.u3Target.hash.eval env = Lang.hashPair (Lang.encodeEnv savedEnv) (Lang.encodeCont k') := by
          have := congrArg Ptr.hash hu3Target; simp only [evalShape_ptr, h6, ite_true] at this; exact this.trans hp2h
        have hp3 := hu3Pair hactU3; rw [hu3h] at hp3
        rcases hashPair_eq_imp_eq_or_collision hp3 with ⟨hsaved, hk'⟩ | hcol
        · rw [h0, h1', h2', h3, h4, h5, h6, h7, hk, sub_self]; simp only [weightedSumStepOut_cons_zero]; rw [weightedSumStepOut_cons_one _ _ (by simp)]
          exact Or.inr (valCont_match_binop1 h6 (by simpa [h6] using hh1A) (by simpa [h6] using hh1B) hh1 hh2A hh2B hh2 hv hopEq ha2 hsaved hk').1
        · exact Or.inl (HasLane1Collision.of_two (hu3PairMem hactU3) (hstQs _ (by simp [stateQueries, contQueries])) hcol)
      · exact Or.inl (HasLane1Collision.of_two (hu2PairMem hactU2) (hstQs _ (by simp [stateQueries, contQueries])) hcol)
    · exact Or.inl (HasLane1Collision.of_two (hkPairMem hactU1) (hstQs _ (by simp [stateQueries, contQueries])) hcol)
  | binop2 op v1 k' =>
    apply liftSame
    obtain ⟨h0, h1', h2', h3, h4, h5, h6, h7, hk, hactU1⟩ := hsels.2.2.2.2.2.2.2.2 (by simpa [Lang.encodeCont] using hcontTag) hact
    have hactU2 : p2.activeU2.eval env = 1 := by simp [hactiveU2, hact, hfuncClosOrRec, h1', h2', h3, h4, h6, h7]
    have hact1 : o.activeB2.eval env = 1 := by simp [hactiveB2, hact, h7]
    have hp1 := hkPair hactU1; rw [hcontHash] at hp1; simp only [Lang.encodeCont] at hp1
    rcases hashPair_eq_imp_eq_or_collision hp1 with ⟨hpOpV1, hk'⟩ | hcol
    · have hp1h := congrArg Ptr.hash hpOpV1; simp only [evalShape_ptr, Lang.mkPair] at hp1h
      have hp2 := hu2Pair hactU2; rw [hp1h] at hp2
      rcases hashPair_eq_imp_eq_or_collision hp2 with ⟨hopEq, hv1⟩ | hcol
      · rw [h0, h1', h2', h3, h4, h5, h6, h7, hk, sub_self]; simp only [weightedSumStepOut_cons_zero]; rw [weightedSumStepOut_cons_one _ _ (by simp)]
        rw [hact1, hopEq, hv1, hv] at hop2Post
        have hrel := stepOp2_sound_of_ptrPost hwf.2.2.1 hwf.1 hss.2.2.1 hss.1
          (hop2Post ⟨IsBool.one, fun _ => ⟨encodeVal_u64_bound' v1, encodeVal_u64_bound' v⟩⟩)
        cases hop : Lang.evalOp2 op v1 v with
        | ok v' =>
          rw [hop] at hrel; dsimp only at hrel
          rcases hrel with ⟨he0, hr⟩ | hcol
          · exact Or.inr ⟨⟨.expr (.val v'), sEnv, k'⟩, by simp [Lang.CEK.step?, hop], Or.inl he0,
              by simp only [evalShape_stepOut, he0, zero_ne_one, ite_false, Lang.encodeControl, Lang.encodeExpr]; exact ⟨hr, henv, hk'⟩⟩
          · exact Or.inl (hcol.mono fun q hq => hstQs _ <| by rcases List.mem_append.mp hq with hq | hq <;> simp [stateQueries, contQueries, controlQueries, exprQueries, hq])
        | error =>
          rw [hop] at hrel; dsimp only at hrel; exact Or.inr ⟨Lang.State.errorState, by simp [Lang.CEK.step?, hop], by simp [stepOutMatchesState, hrel, IsBool]⟩
      · exact Or.inl (HasLane1Collision.of_two (hu2PairMem hactU2) (hstQs _ (by simp [stateQueries, contQueries])) hcol)
    · exact Or.inl (HasLane1Collision.of_two (hkPairMem hactU1) (hstQs _ (by simp [stateQueries, contQueries])) hcol)

/-- Pure CEK resolution for `stepValCont` in `.complete` mode (`AUD-26`, `AUD-27`). -/
private theorem stepValCont_complete_resolve {proj : H → Store} {h : H} {env : Env VestaFp}
    {active : Lin VestaFp} {vPtr envPtr cont : Ptr (Lin VestaFp)}
    {p1 : ValContP1} {p2 : ValContP2} {o : ValContOps}
    (hp1E : p1.Eval env active cont) (hp1H : p1.Honest (proj h) env cont)
    (hp2E : p2.Eval env active vPtr p1) (hp2H : p2.Honest (proj h) env p1)
    (hoE : o.Eval env active p1) (hoC : o.Complete (proj h) env vPtr p1 p2)
    {funcRecClos h1 h2 fnNewEnvH : Lin VestaFp} {h1A0 h1A h1B0 h1B h2A h2B : Ptr (Lin VestaFp)} {out : StepOut (Lin VestaFp)}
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
  have hsels := valCont_eval_sels hp1E
  obtain ⟨hfnIsClos, hfnIsRecClos, hfuncClosOrRec, hactiveU2, hactiveU3, hu3Target, hvIsNil, hbranch⟩ := hp2E
  obtain ⟨hactiveUnop, hactiveB2⟩ := hoE; obtain ⟨hop1PtrPost, hop1Honest, hop2Pre, hop2Post⟩ := hoC
  refine ⟨fun hact0 => hop1PtrPost.2.1 (by simp [hactiveUnop, hact0]), fun co v sEnv k hCoValid hact hstore => ?_⟩
  obtain ⟨hwfV, hssV, hwfK, hssK, hk_ne, hv, henv, hcont, hact1⟩ := hact
  have hcontTag : cont.tag.eval env = (Lang.encodeCont k).tag := congrArg Ptr.tag hcont
  have hcontHash : cont.hash.eval env = (Lang.encodeCont k).hash := congrArg Ptr.hash hcont
  have hsec0_of : p1.isUnopCont.eval env = 0 → o.secU64Hash.eval env = 0 := fun h5 => hop1PtrPost.2.1 (by simp [hactiveUnop, h5])
  dsimp only; rw [evalShape_stepOut_single, hsel]
  cases k with
  | terminal => exact absurd rfl hk_ne.1
  | error => exact absurd rfl hk_ne.2
  | outermost =>
    obtain ⟨h0, h1', h2', h3, h4, h5, h6, h7, hk, _⟩ := hsels.1 (by simpa [Lang.encodeCont, outermostPtr] using hcontTag)
    rw [h0, h1', h2', h3, h4, h5, h6, h7, hk, sub_self, weightedSumStepOut_cons_one _ _ (by simp), hsec0_of h5]
    have hm := valCont_match_outermost (co := co) (sEnv := sEnv) hv
    exact ⟨Or.inr hm.1, hm.2.1, hm.2.2, zero_toNat_lt_pow64, fun h => absurd rfl h⟩
  | lookup _ _ =>
    obtain ⟨h0, h1', h2', h3, h4, h5, h6, h7, hk, _⟩ := hsels.2.1 (by simpa [Lang.encodeCont] using hcontTag)
    rw [h0, h1', h2', h3, h4, h5, h6, h7, hk, sub_zero]; simp only [weightedSumStepOut_cons_zero]
    rw [weightedSumStepOut_cons_one _ _ (by simp), hsec0_of h5]
    have hm := valCont_match_lookup (env := env) (v := v) (co := co) (sEnv := sEnv) (savedEnv := ‹_›) (k' := ‹_›)
    exact ⟨Or.inr hm.1, hm.2.1, hm.2.2, zero_toNat_lt_pow64, fun h => absurd rfl h⟩
  | arg argE savedEnv k' =>
    obtain ⟨h0, h1', h2', h3, h4, h5, h6, h7, hk, hu1⟩ := hsels.2.2.1 (by simpa [Lang.encodeCont] using hcontTag) hact1
    obtain ⟨hp1, hk'⟩ := hp1H _ _ hu1 (by rw [hcontHash]; exact hstore.1)
    have hp1h := congrArg Ptr.hash hp1; simp only [evalShape_ptr] at hp1h
    obtain ⟨harg, hsaved⟩ := hp2H.1 _ _ (by simp [hactiveU2, hact1, hfuncClosOrRec, h1', h2', h3, h4, h6, h7]) (by rw [hp1h]; exact hstore.2)
    rw [h0, h1', h2', h3, h4, h5, h6, h7, hk, sub_self]; simp only [weightedSumStepOut_cons_zero]; rw [weightedSumStepOut_cons_one _ _ (by simp), hsec0_of h5]
    have hm := valCont_match_arg (co := co) (sEnv := sEnv) h1' h2' h6 hfuncRecClos hh1A0 hh1A hh1B0 hh1B hh1 hv hk' harg hsaved
    exact ⟨Or.inr hm.1, hm.2.1, hm.2.2, zero_toNat_lt_pow64, fun h => absurd rfl h⟩
  | func fnVal k' =>
    obtain ⟨h0, h1', h2', h3, h4, h5, h6, h7, hk, hu1⟩ := hsels.2.2.2.1 (by simpa [Lang.encodeCont] using hcontTag) hact1
    obtain ⟨hfnEq, hk'⟩ := hp1H _ _ hu1 (by rw [hcontHash]; exact hstore.1)
    have hft : p1.k1.tag.eval env = (Lang.encodeVal fnVal).tag := by simpa [evalShape_ptr] using congrArg Ptr.tag hfnEq
    have hfh : p1.k1.hash.eval env = (Lang.encodeVal fnVal).hash := by simpa [evalShape_ptr] using congrArg Ptr.hash hfnEq
    rw [h0, h1', h2', h3, h4, h5, h6, h7, hk, sub_self]; simp only [weightedSumStepOut_cons_zero]; rw [weightedSumStepOut_cons_one _ _ (by simp), hsec0_of h5]
    have hm : ∃ st', Lang.CEK.step? co ⟨.expr (.val v), sEnv, .func fnVal k'⟩ = some st' ∧
        stepOutMatchesState (evalShape (In := StepOut) env ⟨p2.u2A, ⟨.const Tag.envCons, fnNewEnvH⟩, p1.k2, 1 - (p2.fnIsClos + p2.fnIsRecClos)⟩) st' := by
      cases fnVal with
      | closure body cEnv =>
        have hc1 : p2.fnIsClos.eval env = 1 := by simp [hfnIsClos, hft, Lang.encodeVal]
        have hr0 : p2.fnIsRecClos.eval env = 0 := by simp [hfnIsRecClos, hft, Lang.encodeVal, tag_closure_ne_recClosure]
        obtain ⟨hbody, hcenv⟩ := hp2H.1 _ _ (by simp [hactiveU2, hact1, hfuncClosOrRec, h1', h2', h3, h4, h6, h7, hc1, hr0]) (by rw [hfh]; exact hstore.2.1 body cEnv rfl)
        exact valCont_match_func_clos h1' h6 hc1 hr0 (by simp [hfuncRecClos, hr0]) hh1A0 hh1A hh1B0 hh1B hh1 hfnNewEnvH hv hk' hbody hcenv
      | recClosure fnBody cEnv =>
        have hc0 : p2.fnIsClos.eval env = 0 := by simp [hfnIsClos, hft, Lang.encodeVal, tag_closure_ne_recClosure.symm]
        have hr1 : p2.fnIsRecClos.eval env = 1 := by simp [hfnIsRecClos, hft, Lang.encodeVal]
        obtain ⟨hbody, hrenv⟩ := hp2H.1 _ _ (by simp [hactiveU2, hact1, hfuncClosOrRec, h1', h2', h3, h4, h6, h7, hc0, hr1]) (by rw [hfh]; exact hstore.2.2 fnBody cEnv rfl)
        exact valCont_match_func_recClos h1' h6 hc0 hr1 (by simp [hfuncRecClos, h2', hr1]) hh1A0 hh1A hh1B0 hh1B hh1 hh2A hh2B hh2 hfnNewEnvH hv hfnEq hk' hbody hrenv
      | nil | cons _ _ | sym _ | num _ | u64 _ | comm _ =>
        exact ⟨Lang.State.errorState, rfl, by simp [stepOutMatchesState, hfnIsClos, hfnIsRecClos, hft, tag_ne_of_toNat_ne, Lang.encodeVal, nilPtr, IsBool]⟩
    obtain ⟨st', hst', hmat⟩ := hm
    exact ⟨Or.inr ⟨st', hst', hmat⟩, hmat.1, fun herr0 => by
      have hm2 := hmat.2; rw [ite_eq_right_iff.mpr (fun h => absurd (herr0.symm.trans h) zero_ne_one)] at hm2
      rw [hm2.1]; exact encodeControl_wellFormedCanon st'.control, zero_toNat_lt_pow64, fun h => absurd rfl h⟩
  | let_ body savedEnv k' =>
    obtain ⟨h0, h1', h2', h3, h4, h5, h6, h7, hk, hu1⟩ := hsels.2.2.2.2.1 (by simpa [Lang.encodeCont] using hcontTag) hact1
    obtain ⟨hp1, hk'⟩ := hp1H _ _ hu1 (by rw [hcontHash]; exact hstore.1)
    have hp1h := congrArg Ptr.hash hp1; simp only [evalShape_ptr] at hp1h
    obtain ⟨hbody, hsaved⟩ := hp2H.1 _ _ (by simp [hactiveU2, hact1, hfuncClosOrRec, h1', h2', h3, h4, h6, h7]) (by rw [hp1h]; exact hstore.2)
    rw [h0, h1', h2', h3, h4, h5, h6, h7, hk, sub_self]; simp only [weightedSumStepOut_cons_zero]; rw [weightedSumStepOut_cons_one _ _ (by simp), hsec0_of h5]
    have hm := valCont_match_let (co := co) (sEnv := sEnv) h1' h2' h6 hfuncRecClos hh1A0 hh1A hh1B0 hh1B hh1 hv hk' hbody hsaved
    exact ⟨Or.inr hm.1, hm.2.1, hm.2.2, zero_toNat_lt_pow64, fun h => absurd rfl h⟩
  | if_ t e savedEnv k' =>
    obtain ⟨h0, h1', h2', h3, h4, h5, h6, h7, hk, hu1⟩ := hsels.2.2.2.2.2.1 (by simpa [Lang.encodeCont] using hcontTag) hact1
    obtain ⟨hp1, hk'⟩ := hp1H _ _ hu1 (by rw [hcontHash]; exact hstore.1)
    have hp1h := congrArg Ptr.hash hp1; simp only [evalShape_ptr] at hp1h
    obtain ⟨hp2, hsaved⟩ := hp2H.1 _ _ (by simp [hactiveU2, hact1, hfuncClosOrRec, h1', h2', h3, h4, h6, h7]) (by rw [hp1h]; exact hstore.2.1)
    have hp2h := congrArg Ptr.hash hp2; simp only [evalShape_ptr] at hp2h
    have hu3h : p2.u3Target.hash.eval env = Lang.hashPair (Lang.encodeExpr t) (Lang.encodeExpr e) := by
      have := congrArg Ptr.hash hu3Target; simp only [evalShape_ptr, h6, zero_ne_one, ite_false] at this; exact this.trans hp2h
    obtain ⟨htE, heE⟩ := hp2H.2 _ _ (by simp [hactiveU3, hact1, h4, h6]) (by rw [hu3h]; exact hstore.2.2)
    rw [h0, h1', h2', h3, h4, h5, h6, h7, hk, sub_self]; simp only [weightedSumStepOut_cons_zero]; rw [weightedSumStepOut_cons_one _ _ (by simp), hsec0_of h5]
    have hm := valCont_match_if (co := co) (sEnv := sEnv) hvIsNil hbranch hv hk' hsaved htE heE
    exact ⟨Or.inr hm.1, hm.2.1, hm.2.2, zero_toNat_lt_pow64, fun h => absurd rfl h⟩
  | unop op k' =>
    obtain ⟨h0, h1', h2', h3, h4, h5, h6, h7, hk, hu1⟩ := hsels.2.2.2.2.2.2.1 (by simpa [Lang.encodeCont] using hcontTag) hact1
    obtain ⟨hopEq, hk'⟩ := hp1H _ _ hu1 (by rw [hcontHash]; exact hstore.1)
    have hactU : o.activeUnop.eval env = 1 := by simp [hactiveUnop, hact1, h5]
    rw [h0, h1', h2', h3, h4, h5, h6, h7, hk, sub_self]; simp only [weightedSumStepOut_cons_zero]; rw [weightedSumStepOut_cons_one _ _ (by simp)]
    obtain ⟨hop1Eval, hop1SecBound⟩ := hop1Honest
    refine ⟨Or.inr ?_, hop1PtrPost.1, fun herr0 => ?_, hop1SecBound.1, hop1SecBound.2⟩
    · have heval := hop1Eval hactU; rw [hopEq, hv] at heval
      have hmatch := evalPtrOp1_matches_evalOp1 (proj h) co op v hstore.2.1 hstore.2.2
      cases hres : evalPtrOp1 (proj h) (op1Ptr op) (Lang.encodeVal v) with
      | error e => rw [hres] at heval; exact False.elim heval
      | ok opt =>
        rw [hres] at heval hmatch
        cases opt with
        | none => exact ⟨Lang.State.errorState, by simp [Lang.CEK.step?, hmatch], by simp [stepOutMatchesState, heval, IsBool]⟩
        | some rs =>
          obtain ⟨v', hopOk, hptrEq⟩ := hmatch
          exact ⟨⟨.expr (.val v'), sEnv, k'⟩, by simp [Lang.CEK.step?, hopOk], Or.inl heval.1,
            by simp only [evalShape_stepOut, heval.1, zero_ne_one, ite_false, Lang.encodeControl, Lang.encodeExpr]; exact ⟨heval.2.trans hptrEq, henv, hk'⟩⟩
    · simp only [evalShape_stepOut] at herr0 ⊢; have heval := hop1Eval hactU
      cases hres : evalPtrOp1 (proj h) (evalShape (In := Ptr) env p1.k1) (evalShape (In := Ptr) env vPtr) with
      | error _ => rw [hres] at heval; exact False.elim heval
      | ok opt =>
        rw [hres] at heval
        cases opt with
        | none => exact absurd (herr0.symm.trans heval) zero_ne_one
        | some rs => rw [heval.2]; exact evalPtrOp1_res_wellFormedCanon (proj h) _ _ rs.1 rs.2 (by rw [hv]; exact encodeVal_wellFormedVal v) hres
  | binop1 op a2 savedEnv k' =>
    obtain ⟨h0, h1', h2', h3, h4, h5, h6, h7, hk, hu1⟩ := hsels.2.2.2.2.2.2.2.1 (by simpa [Lang.encodeCont] using hcontTag) hact1
    obtain ⟨hp1, hp2k⟩ := hp1H _ _ hu1 (by rw [hcontHash]; exact hstore.1)
    have hp1h := congrArg Ptr.hash hp1; simp only [evalShape_ptr] at hp1h
    obtain ⟨hopEq, ha2⟩ := hp2H.1 _ _ (by simp [hactiveU2, hact1, hfuncClosOrRec, h1', h2', h3, h4, h6, h7]) (by rw [hp1h]; exact hstore.2.1)
    have hp2kh := congrArg Ptr.hash hp2k; simp only [evalShape_ptr] at hp2kh
    have hu3h : p2.u3Target.hash.eval env = Lang.hashPair (Lang.encodeEnv savedEnv) (Lang.encodeCont k') := by
      have := congrArg Ptr.hash hu3Target; simp only [evalShape_ptr, h6, ite_true] at this; exact this.trans hp2kh
    obtain ⟨hsaved, hk'⟩ := hp2H.2 _ _ (by simp [hactiveU3, hact1, h4, h6]) (by rw [hu3h]; exact hstore.2.2)
    rw [h0, h1', h2', h3, h4, h5, h6, h7, hk, sub_self]; simp only [weightedSumStepOut_cons_zero]; rw [weightedSumStepOut_cons_one _ _ (by simp), hsec0_of h5]
    have hm := valCont_match_binop1 (co := co) (sEnv := sEnv) h6 (by simpa [h6] using hh1A) (by simpa [h6] using hh1B) hh1 hh2A hh2B hh2 hv hopEq ha2 hsaved hk'
    exact ⟨Or.inr hm.1, hm.2.1, hm.2.2, zero_toNat_lt_pow64, fun h => absurd rfl h⟩
  | binop2 op v1 k' =>
    obtain ⟨h0, h1', h2', h3, h4, h5, h6, h7, hk, hu1⟩ := hsels.2.2.2.2.2.2.2.2 (by simpa [Lang.encodeCont] using hcontTag) hact1
    obtain ⟨hp1, hk'⟩ := hp1H _ _ hu1 (by rw [hcontHash]; exact hstore.1)
    have hp1h := congrArg Ptr.hash hp1; simp only [evalShape_ptr] at hp1h
    obtain ⟨hopEq, hv1⟩ := hp2H.1 _ _ (by simp [hactiveU2, hact1, hfuncClosOrRec, h1', h2', h3, h4, h6, h7]) (by rw [hp1h]; exact hstore.2)
    have hactB2 : o.activeB2.eval env = 1 := by simp [hactiveB2, hact1, h7]
    rw [h0, h1', h2', h3, h4, h5, h6, h7, hk, sub_self]; simp only [weightedSumStepOut_cons_zero]; rw [weightedSumStepOut_cons_one _ _ (by simp), hsec0_of h5]
    refine ⟨?_, hop2Post.1, fun herr0 => ?_, zero_toNat_lt_pow64, fun h => absurd rfl h⟩
    · by_cases hNoEq : op = .eq → v1 ≠ v → Lang.encodeVal v1 ≠ Lang.encodeVal v
      · right; rw [hactB2, hopEq, hv1, hv] at hop2Post
        have hrel := stepOp2_sound_of_ptrPost_exact hNoEq hop2Post
        cases hop : Lang.evalOp2 op v1 v with
        | ok v' =>
          rw [hop] at hrel; dsimp only at hrel; refine ⟨⟨.expr (.val v'), sEnv, k'⟩, by simp [Lang.CEK.step?, hop], Or.inl hrel.1, ?_⟩
          rw [ite_eq_right_iff.mpr (by simp [evalShape_stepOut, hrel.1])]; exact ⟨hrel.2, henv, hk'⟩
        | error =>
          rw [hop] at hrel; dsimp only at hrel; refine ⟨Lang.State.errorState, by simp [Lang.CEK.step?, hop], Or.inr hrel, ?_⟩
          rw [ite_eq_left_iff.mpr (fun h => absurd (by simp [evalShape_stepOut, hrel]) h)]
      · left; push Not at hNoEq; obtain ⟨rfl, hne, henc⟩ := hNoEq
        rcases encodeVal_eq_imp_eq_or_collision hwfK.1 hwfV hssK.1 hssV henc with rfl | hcol
        · exact absurd rfl hne
        · simpa [eqStepQueries, hne] using hcol
    · simp only [evalShape_stepOut] at herr0 ⊢; rw [hactB2] at hop2Pre hop2Post
      rw [herr0] at hop2Post; exact stepOp2PtrPost_wellFormedCanon hop2Pre hop2Post

private theorem stepValContTail2_vmTriple (proj : H → Store) (active : Lin VestaFp)
    (vPtr envPtr cont : Ptr (Lin VestaFp)) (p1 : ValContP1) (p2 : ValContP2) (o : ValContOps) (t1 : ValContT1)
    (post : (StepOut (Lin VestaFp) × Lin VestaFp) → VMMode H → Nat → Prop) (eposts : Std.WP.EStackEnd) :
    Std.WP.Triple (stepValContTail2 (H := H) vPtr envPtr p1 p2 o t1)
      (fun mode n =>
        (match mode with
          | .sound env qs => p1.Eval env active cont ∧ p1.Sound env qs cont ∧ p2.Eval env active vPtr p1 ∧ p2.Sound env qs p1 ∧ o.Eval env active p1 ∧ o.Sound env qs vPtr p1 p2 ∧ t1.Eval env vPtr p1 p2
          | .complete h env => p1.Eval env active cont ∧ p1.Honest (proj h) env cont ∧ p2.Eval env active vPtr p1 ∧ p2.Honest (proj h) env p1 ∧ o.Eval env active p1 ∧ o.Complete (proj h) env vPtr p1 p2 ∧ t1.Eval env vPtr p1 p2
          | .causal b => AllWires.all (T := Ptr) (Lin.wfBelow b n) vPtr ∧ AllWires.all (T := Ptr) (Lin.wfBelow b n) envPtr ∧ p1.Wf b n ∧ p2.Wf b n ∧ o.Wf b n ∧ t1.Wf b n) ∧
        ∀ out m, n ≤ m → (match mode with
          | .sound env qs => StepValContSoundPost env qs active vPtr envPtr cont out
          | .complete h env => StepValContCompletePost proj h env active vPtr envPtr cont out
          | .causal b => AllWires.all (T := Both StepOut Single) (Lin.wfBelow b m) out) → post out mode m)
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
           (try dsimp only [outermostOut, argOut, funcOut, letOut, ifOut, unopOut, b1Out, b2Out, isOtherCont])
           (try simp only [List.mem_cons, List.mem_nil_iff, or_false] at *)
           first
           | (intro _ hmem; rcases hmem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> (dsimp only [AllWires.all]; destruct_wf; solve_wfBelow_atom))
           | (destruct_wf; solve_wfBelow_atom))
        | (have hS := (by assumption : p1.Eval _ active cont ∧ p1.Sound _ _ cont ∧ _)
           obtain ⟨hp1E, hp1S, hp2E, hp2S, hoE, hoS, ht1E⟩ := hS
           first
           | exact isBool_of_ite hp1E.2.2.2.2.2.2.1 | exact isBool_of_ite hp2E.1
           | exact valCont_cases_sum_one (H := H) _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hp1E.2.2.2.2.2.2.2.2.1
           | (apply hcont_in _ _ (by omega)
              have hh2H := (by assumption : h2.eval _ = _ ∧ _)
              exact stepValCont_sound_resolve hp1E hp1S hp2E hp2S hoE hoS
                ht1E.1 ht1E.2.1 ht1E.2.2.1 ht1E.2.2.2.1 ht1E.2.2.2.2.1 ht1E.2.2.2.2.2
                (by simpa [evalShape_ptr, Lin.eval_const] using (by assumption : evalShape (In := Ptr) _ h2A = _))
                (by simpa [evalShape_ptr, Lin.eval_const] using (by assumption : evalShape (In := Ptr) _ h2B = _))
                (by simpa [evalShape_ptr] using hh2H.1) (by assumption)
                (by simpa [evalShape_stepOut, evalShape_listOf_stepOutCase, isOtherCont, Lin.eval_sub, Lin.eval_one] using (by assumption : evalShape (In := StepOut) _ out = _))))
        | (have hC := (by assumption : p1.Eval _ active cont ∧ p1.Honest (proj _) _ cont ∧ _)
           obtain ⟨hp1E, hp1H, hp2E, hp2H, hoE, hoC, ht1E⟩ := hC
           first
           | exact ⟨isBool_of_ite hp1E.2.2.2.2.2.2.1, trivial⟩ | exact isBool_of_ite hp2E.1
           | exact ⟨valCont_cases_sum_one (H := H) _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hp1E.2.2.2.2.2.2.2.2.1, trivial⟩
           | (apply hcont_in _ _ (by omega)
              exact stepValCont_complete_resolve hp1E hp1H hp2E hp2H hoE hoC
                ht1E.1 ht1E.2.1 ht1E.2.2.1 ht1E.2.2.2.1 ht1E.2.2.2.2.1 ht1E.2.2.2.2.2
                (by simpa [evalShape_ptr, Lin.eval_const] using (by assumption : evalShape (In := Ptr) _ h2A = _))
                (by simpa [evalShape_ptr, Lin.eval_const] using (by assumption : evalShape (In := Ptr) _ h2B = _))
                (by simpa [evalShape_ptr] using (by assumption : h2.eval _ = _)) (by assumption)
                (by simpa [evalShape_stepOut, evalShape_listOf_stepOutCase, isOtherCont, Lin.eval_sub, Lin.eval_one] using (by assumption : evalShape (In := StepOut) _ out = _))))

private theorem stepValContTail1_vmTriple (proj : H → Store) (active : Lin VestaFp)
    (vPtr envPtr cont : Ptr (Lin VestaFp)) (p1 : ValContP1) (p2 : ValContP2) (o : ValContOps)
    (post : (StepOut (Lin VestaFp) × Lin VestaFp) → VMMode H → Nat → Prop) (eposts : Std.WP.EStackEnd) :
    Std.WP.Triple (stepValContTail1 (H := H) vPtr envPtr p1 p2 o)
      (fun mode n =>
        (match mode with
          | .sound env qs => p1.Eval env active cont ∧ p1.Sound env qs cont ∧ p2.Eval env active vPtr p1 ∧ p2.Sound env qs p1 ∧ o.Eval env active p1 ∧ o.Sound env qs vPtr p1 p2
          | .complete h env => p1.Eval env active cont ∧ p1.Honest (proj h) env cont ∧ p2.Eval env active vPtr p1 ∧ p2.Honest (proj h) env p1 ∧ o.Eval env active p1 ∧ o.Complete (proj h) env vPtr p1 p2
          | .causal b => AllWires.all (T := Ptr) (Lin.wfBelow b n) vPtr ∧ AllWires.all (T := Ptr) (Lin.wfBelow b n) envPtr ∧ p1.Wf b n ∧ p2.Wf b n ∧ o.Wf b n) ∧
        ∀ out m, n ≤ m → (match mode with
          | .sound env qs => StepValContSoundPost env qs active vPtr envPtr cont out
          | .complete h env => StepValContCompletePost proj h env active vPtr envPtr cont out
          | .causal b => AllWires.all (T := Both StepOut Single) (Lin.wfBelow b m) out) → post out mode m)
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
        | (destruct_wf; solve_wfBelow_atom)
        | (obtain ⟨hp1E, hp1S, hp2E, hp2S, hoE, hoS⟩ := hpre_in
           first
           | exact ⟨isBool_of_ite hp1E.2.2.1, isBool_of_ite hp2E.2.1⟩
           | exact ⟨⟨isBool_of_ite hp1E.2.2.1, isBool_of_ite hp2E.2.1⟩, trivial⟩
           | exact isBool_of_ite (by assumption : funcRecClos.eval _ = _)
           | exact ⟨isBool_of_ite (by assumption : funcRecClos.eval _ = _), trivial⟩
           | exact isBool_of_ite hp1E.2.2.2.2.2.2.1 | exact ⟨isBool_of_ite hp1E.2.2.2.2.2.2.1, trivial⟩
           | exact isBool_of_ite hp1E.2.1 | exact ⟨isBool_of_ite hp1E.2.1, trivial⟩
           | exact ⟨hp1E, hp1S, hp2E, hp2S, hoE, hoS, by assumption,
               by simpa [evalShape_ptr] using (by assumption : evalShape (In := Ptr) _ h1A0 = _),
               by simpa [evalShape_ptr] using (by assumption : evalShape (In := Ptr) _ h1A = _),
               by simpa [evalShape_ptr] using (by assumption : evalShape (In := Ptr) _ h1B0 = _),
               by simpa [evalShape_ptr] using (by assumption : evalShape (In := Ptr) _ h1B = _),
               by first | exact (by simpa [evalShape_ptr] using (by assumption : h1.eval _ = _ ∧ _).1)
                        | exact (by simpa [evalShape_ptr] using (by assumption : h1.eval _ = _))⟩)

private theorem stepValContOps_vmTriple (proj : H → Store) (active : Lin VestaFp)
    (vPtr envPtr cont : Ptr (Lin VestaFp)) (p1 : ValContP1) (p2 : ValContP2)
    (post : (StepOut (Lin VestaFp) × Lin VestaFp) → VMMode H → Nat → Prop) (eposts : Std.WP.EStackEnd) :
    Std.WP.Triple (stepValContOps proj active vPtr envPtr p1 p2)
      (fun mode n =>
        (match mode with
          | .sound env qs => IsBool (active.eval env) ∧ p1.Eval env active cont ∧ p1.Sound env qs cont ∧ p2.Eval env active vPtr p1 ∧ p2.Sound env qs p1
          | .complete h env => StepValContCompletePre proj h env active vPtr envPtr cont ∧ p1.Eval env active cont ∧ p1.Honest (proj h) env cont ∧ p2.Eval env active vPtr p1 ∧ p2.Honest (proj h) env p1
          | .causal b => active.wfBelow b n ∧ AllWires.all (T := Ptr) (Lin.wfBelow b n) vPtr ∧ AllWires.all (T := Ptr) (Lin.wfBelow b n) envPtr ∧ p1.Wf b n ∧ p2.Wf b n) ∧
        ∀ out m, n ≤ m → (match mode with
          | .sound env qs => StepValContSoundPost env qs active vPtr envPtr cont out
          | .complete h env => StepValContCompletePost proj h env active vPtr envPtr cont out
          | .causal b => AllWires.all (T := Both StepOut Single) (Lin.wfBelow b m) out) → post out mode m)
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
        | (destruct_wf; solve_wfBelow_atom)
        | (have hS := (by assumption : IsBool (active.eval _) ∧ p1.Eval _ active cont ∧ p1.Sound _ _ cont ∧ _)
           obtain ⟨hactB, hp1E, hp1S, hp2E, hp2S⟩ := hS
           first
           | exact ⟨hactB, isBool_of_ite hp1E.2.2.2.2.2.1⟩
           | exact isBool_of_ite (by assumption : activeUnop.eval _ = _)
           | exact ⟨hactB, isBool_of_ite hp1E.2.2.2.2.2.2.2.1⟩
           | exact ⟨hp1E, hp1S, hp2E, hp2S, ⟨by assumption, by assumption⟩, by assumption, by assumption⟩)
        | (have hC := (by assumption : StepValContCompletePre proj _ _ active vPtr envPtr cont ∧ _)
           obtain ⟨hpre, hp1E, hp1H, hp2E, hp2H⟩ := hC
           have hactB := stepValContCompletePre_isBool hpre
           first
           | exact ⟨⟨hactB, isBool_of_ite hp1E.2.2.2.2.2.1⟩, trivial⟩
           | exact ⟨isBool_of_ite (by assumption : activeUnop.eval _ = _), valCont_op1_adv hpre hp1E hp1H (by assumption)⟩
           | exact ⟨⟨hactB, isBool_of_ite hp1E.2.2.2.2.2.2.2.1⟩, trivial⟩
           | exact valCont_op2_pre hpre hp1E hp1H hp2E hp2H (by assumption)
           | (have hop1C := (by assumption : stepOp1PtrPost _ _ ∧ stepOp1HonestPost _ _ _ _ _)
              have hactU := (by assumption : activeUnop.eval _ = _)
              have hop1Done := stepOp1_complete_of_post (isBool_of_ite hactU) hop1C.1
                (by simpa [stepOp1PtrAdvice] using valCont_op1_adv hpre hp1E hp1H hactU) hop1C.2
              exact ⟨hp1E, hp1H, hp2E, hp2H, ⟨hactU, by assumption⟩, hop1C.1, ⟨hop1Done.2, hop1Done.1⟩,
                valCont_op2_pre hpre hp1E hp1H hp2E hp2H (by assumption), by assumption⟩))

private theorem valCont_ifOrB1_isBool {env : Env VestaFp} {active : Lin VestaFp}
    {cont : Ptr (Lin VestaFp)} {p1 : ValContP1} (hp1E : p1.Eval env active cont) :
    IsBool ((p1.isIfCont + p1.isBinop1Cont).eval env) := by
  rw [Lin.eval_add, hp1E.2.2.2.2.1, hp1E.2.2.2.2.2.2.1]; exact isBool_valCont_if_or_b1 _

private theorem stepValContP2b_vmTriple (proj : H → Store) (active : Lin VestaFp)
    (vPtr envPtr cont : Ptr (Lin VestaFp)) (p1 : ValContP1) (p2a : ValContP2a)
    (post : (StepOut (Lin VestaFp) × Lin VestaFp) → VMMode H → Nat → Prop) (eposts : Std.WP.EStackEnd) :
    Std.WP.Triple (stepValContP2b proj active vPtr envPtr p1 p2a)
      (fun mode n =>
        (match mode with
          | .sound env qs => IsBool (active.eval env) ∧ p1.Eval env active cont ∧ p1.Sound env qs cont ∧ p2a.Eval env active p1 ∧ p2a.Sound env qs p1
          | .complete h env => StepValContCompletePre proj h env active vPtr envPtr cont ∧ p1.Eval env active cont ∧ p1.Honest (proj h) env cont ∧ p2a.Eval env active p1 ∧ p2a.Honest (proj h) env p1
          | .causal b => active.wfBelow b n ∧ AllWires.all (T := Ptr) (Lin.wfBelow b n) vPtr ∧ AllWires.all (T := Ptr) (Lin.wfBelow b n) envPtr ∧ p1.Wf b n ∧ p2a.Wf b n) ∧
        ∀ out m, n ≤ m → (match mode with
          | .sound env qs => StepValContSoundPost env qs active vPtr envPtr cont out
          | .complete h env => StepValContCompletePost proj h env active vPtr envPtr cont out
          | .causal b => AllWires.all (T := Both StepOut Single) (Lin.wfBelow b m) out) → post out mode m)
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
        | (destruct_wf; solve_wfBelow_atom)
        | (obtain ⟨hpre, hp1E, hp1SH, hp2aE, hp2aSH⟩ := hpre_in
           have hactB := (by first | exact hpre | exact stepValContCompletePre_isBool hpre : IsBool (active.eval _))
           have hifB := valCont_ifOrB1_isBool hp1E
           first
           | exact ⟨hactB, hifB⟩ | exact ⟨⟨hactB, hifB⟩, trivial⟩
           | exact isBool_of_ite hp1E.2.2.2.2.2.2.1 | exact ⟨isBool_of_ite hp1E.2.2.2.2.2.2.1, trivial⟩
           | exact valCont_u3_adv hpre hp1E hp1SH hp2aE.2.2.1 hp2aE.2.2.2 hp2aSH
               (eq_ite_and (by assumption : activeU3.eval _ = _) rfl (Lin.eval_add _ _ _))
               (by simpa only [evalShape_ptr] using (by assumption : evalShape (In := Ptr) _ u3Target = _))
           | exact isBool_of_ite (by assumption : vIsNil.eval _ = _)
           | exact ⟨isBool_of_ite (by assumption : vIsNil.eval _ = _), trivial⟩
           | (have hU3 := (by assumption : (activeU3.eval _ = 1 → _) ∧ _)
              refine ⟨hpre, hp1E, hp1SH,
                ⟨hp2aE.1, hp2aE.2.1, hp2aE.2.2.1, hp2aE.2.2.2,
                 eq_ite_and (by assumption : activeU3.eval _ = _) rfl (Lin.eval_add _ _ _),
                 by simpa only [evalShape_ptr] using (by assumption : evalShape (In := Ptr) _ u3Target = _),
                 eq_ite_const (by assumption : vIsNil.eval _ = _),
                 by simpa only [evalShape_ptr] using (by assumption : evalShape (In := Ptr) _ branch = _)⟩, ?_⟩
              first
              | exact ⟨hp2aSH.1, hp2aSH.2, by simpa only [evalShape_ptr] using hU3.1, fun _ => by simpa only [evalShape_ptr] using hU3.2⟩
              | exact ⟨hp2aSH, fun a b h1 hget => by simpa only [evalShape_ptr] using hU3.2 a b h1 hget⟩))

private theorem stepValContP2a_vmTriple (proj : H → Store) (active : Lin VestaFp)
    (vPtr envPtr cont : Ptr (Lin VestaFp)) (p1 : ValContP1)
    (post : (StepOut (Lin VestaFp) × Lin VestaFp) → VMMode H → Nat → Prop) (eposts : Std.WP.EStackEnd) :
    Std.WP.Triple (stepValContP2a proj active vPtr envPtr p1)
      (fun mode n =>
        (match mode with
          | .sound env qs => IsBool (active.eval env) ∧ p1.Eval env active cont ∧ p1.Sound env qs cont
          | .complete h env => StepValContCompletePre proj h env active vPtr envPtr cont ∧ p1.Eval env active cont ∧ p1.Honest (proj h) env cont
          | .causal b => active.wfBelow b n ∧ AllWires.all (T := Ptr) (Lin.wfBelow b n) vPtr ∧ AllWires.all (T := Ptr) (Lin.wfBelow b n) envPtr ∧ p1.Wf b n) ∧
        ∀ out m, n ≤ m → (match mode with
          | .sound env qs => StepValContSoundPost env qs active vPtr envPtr cont out
          | .complete h env => StepValContCompletePost proj h env active vPtr envPtr cont out
          | .causal b => AllWires.all (T := Both StepOut Single) (Lin.wfBelow b m) out) → post out mode m)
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
        | ((try dsimp only [pairK1Sel]); destruct_wf; solve_wfBelow_atom)
        | (obtain ⟨hpre, hp1E, hp1SH⟩ := hpre_in
           have hactB := (by first | exact hpre | exact stepValContCompletePre_isBool hpre : IsBool (active.eval _))
           have hC1 := (by assumption : fnIsClos.eval _ = _)
           have hC2 := (by assumption : fnIsRecClos.eval _ = _)
           first
           | exact ⟨isBool_of_ite hp1E.2.2.1, valCont_closSum_isBool hC1 hC2⟩
           | exact ⟨⟨isBool_of_ite hp1E.2.2.1, valCont_closSum_isBool hC1 hC2⟩, trivial⟩
           | (have hFC := (by assumption : funcClosOrRec.eval _ = _)
              dsimp only [pairK1Sel]
              first | exact ⟨hactB, valCont_pairK1_isBool hp1E hC1 hC2 hFC⟩
                    | exact ⟨⟨hactB, valCont_pairK1_isBool hp1E hC1 hC2 hFC⟩, trivial⟩)
           | exact valCont_u2_adv hpre hp1E hp1SH
               (eq_ite_const hC1) (eq_ite_const hC2)
               (eq_ite_and (by assumption : funcClosOrRec.eval _ = _) rfl (Lin.eval_add _ _ _))
               (eq_ite_and (by assumption : activeU2.eval _ = _) rfl (by simp only [pairK1Sel, Lin.eval_add]))
           | (have hU2 := (by assumption : (activeU2.eval _ = 1 → _) ∧ _)
              refine ⟨hpre, hp1E, hp1SH,
                ⟨eq_ite_const hC1, eq_ite_const hC2,
                 eq_ite_and (by assumption : funcClosOrRec.eval _ = _) rfl (Lin.eval_add _ _ _),
                 eq_ite_and (by assumption : activeU2.eval _ = _) rfl (by simp only [pairK1Sel, Lin.eval_add])⟩, ?_⟩
              first
              | exact ⟨by simpa only [evalShape_ptr] using hU2.1, fun _ => by simpa only [evalShape_ptr] using hU2.2⟩
              | exact fun a b h1 hget => by simpa only [evalShape_ptr] using hU2.2 a b h1 hget))

private theorem stepValContP1_vmTriple (proj : H → Store) (active : Lin VestaFp)
    (vPtr envPtr cont : Ptr (Lin VestaFp))
    (post : (StepOut (Lin VestaFp) × Lin VestaFp) → VMMode H → Nat → Prop) (eposts : Std.WP.EStackEnd) :
    Std.WP.Triple (stepValContP1 proj active vPtr envPtr cont)
      (fun mode n =>
        (match mode with
          | .sound env _ => IsBool (active.eval env)
          | .complete h env => StepValContCompletePre proj h env active vPtr envPtr cont
          | .causal b => active.wfBelow b n ∧ AllWires.all (T := Ptr) (Lin.wfBelow b n) vPtr ∧ AllWires.all (T := Ptr) (Lin.wfBelow b n) envPtr ∧ AllWires.all (T := Ptr) (Lin.wfBelow b n) cont) ∧
        ∀ out m, n ≤ m → (match mode with
          | .sound env qs => StepValContSoundPost env qs active vPtr envPtr cont out
          | .complete h env => StepValContCompletePost proj h env active vPtr envPtr cont out
          | .causal b => AllWires.all (T := Both StepOut Single) (Lin.wfBelow b m) out) → post out mode m)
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
        | (destruct_wf; solve_wfBelow_atom)
        | (have hk := (by assumption : knownCont.eval _ = _)
           have h0 := (by assumption : isOutermost.eval _ = _); have h1 := (by assumption : isArgCont.eval _ = _)
           have h2 := (by assumption : isFuncCont.eval _ = _); have h3 := (by assumption : isLetCont.eval _ = _)
           have h4 := (by assumption : isIfCont.eval _ = _); have h5 := (by assumption : isUnopCont.eval _ = _)
           have h6 := (by assumption : isBinop1Cont.eval _ = _); have h7 := (by assumption : isBinop2Cont.eval _ = _)
           have hsubB := valCont_known_sub_outer_isBool hk h0 h1 h2 h3 h4 h5 h6 h7
           first
           | exact ⟨(by assumption : IsBool (active.eval _)), hsubB⟩
           | exact ⟨⟨stepValContCompletePre_isBool (by assumption), hsubB⟩, trivial⟩
           | exact valCont_u1_adv (by assumption)
               (eq_ite_const h0) (eq_ite_const h1) (eq_ite_const h2) (eq_ite_const h3)
               (eq_ite_const h4) (eq_ite_const h5) (eq_ite_const h6) (eq_ite_const h7)
               (by simpa only [Lin.eval_add] using hk)
               (eq_ite_and (by assumption : activeUnconsCont.eval _ = _) rfl (Lin.eval_sub _ _ _))
           | (have hU1 := (by assumption : (activeUnconsCont.eval _ = 1 → _) ∧ _)
              refine ⟨hpre_in,
                ⟨eq_ite_const h0, eq_ite_const h1, eq_ite_const h2, eq_ite_const h3,
                 eq_ite_const h4, eq_ite_const h5, eq_ite_const h6, eq_ite_const h7,
                 by simpa only [Lin.eval_add] using hk,
                 eq_ite_and (by assumption : activeUnconsCont.eval _ = _) rfl (Lin.eval_sub _ _ _)⟩, ?_⟩
              first
              | exact ⟨by simpa only [evalShape_ptr] using hU1.1, fun _ => by simpa only [evalShape_ptr] using hU1.2⟩
              | exact fun a b h1' hget => by simpa only [evalShape_ptr] using hU1.2 a b h1' hget))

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
          | .causal b => active.wfBelow b n ∧ AllWires.all (T := Ptr) (Lin.wfBelow b n) vPtr ∧ AllWires.all (T := Ptr) (Lin.wfBelow b n) envPtr ∧ AllWires.all (T := Ptr) (Lin.wfBelow b n) cont) ∧
        ∀ out m, n ≤ m → (match mode with
          | .sound env qs => StepValContSoundPost env qs active vPtr envPtr cont out
          | .complete h env => StepValContCompletePost proj h env active vPtr envPtr cont out
          | .causal b => AllWires.all (T := Both StepOut Single) (Lin.wfBelow b m) out) → post out mode m)
      post eposts := by
  rw [stepValCont_eq_split]
  sym =>
    vcgen [stepValContP1_vmTriple proj active vPtr envPtr cont]
    all_goals tactic =>
      split_vmmode
      all_goals
        have hA := (by assumption : _ ∧ ∀ out m, _ ≤ m → _ → post out _ m)
        first | exact hA.1 | (apply hA.2 _ _ (by omega); assumption)

end VMWP

theorem stepValCont_sound (proj : H → Store) (n : Nat) (env : Env VestaFp)
    (active : Lin VestaFp) (vPtr envPtr cont : Ptr (Lin VestaFp))
    (co : Lang.CommOracle) (hCoWF : CommOracle.WellFormed co)
    (st : Lang.State) (v : Lang.Val) (hctrl_v : st.control = .expr (.val v))
    (hwf : State.WellFormed st) (hss : State.ShortSyms st)
    (hcont_ne : st.cont ≠ .terminal ∧ st.cont ≠ .error)
    (hv : evalShape (In := Ptr) env vPtr = Lang.encodeVal v)
    (henv : evalShape (In := Ptr) env envPtr = Lang.encodeEnv st.env)
    (hcont : evalShape (In := Ptr) env cont = Lang.encodeCont st.cont)
    (hact : active.eval env = 1)
    (hc : ConstraintsHold env ((stepValCont proj active vPtr envPtr cont).ops n)) :
    let out := evalShape (In := Both StepOut Single) env ((stepValCont proj active vPtr envPtr cont).output n)
    HasLane1Collision (stateQueries st ++ oracleStepQueries co st ++
        circuitPoseidonQueries env ((stepValCont proj active vPtr envPtr cont).ops n)) ∨
      (∃ co' st', LurkProofs.Lang.OracleExtends co co' ∧ CommOracle.WellFormed co' ∧
        Lang.CEK.step? co' st = some st' ∧ stepOutMatchesState out.1 st') ∨
      (out.1.isErr = 0 ∧ (((if out.1.ctrl.tag = Tag.u64 then out.1.ctrl.hash else 0) + out.2).toNat < 2 ^ 64 →
          (∃ co' st', LurkProofs.Lang.OracleExtends co co' ∧ CommOracle.WellFormed co' ∧
            Lang.CEK.step? co' st = some st' ∧ stepOutMatchesState out.1 st') ∨
          StepOpensOpaqueCompound co st)) := by
  let qs := stateQueries st ++ oracleStepQueries co st ++ circuitPoseidonQueries env ((stepValCont proj active vPtr envPtr cont).ops n)
  have ht := (VMWP.stepValCont_vmTriple proj active vPtr envPtr cont
    (fun out mode _ => match mode with | .sound env' qs' => StepValContSoundPost env' qs' active vPtr envPtr cont out | _ => True) Std.WP.EStackEnd.mk).1 (.sound env qs) n
  rw [VMWP.wp_vm_eq] at ht
  exact ht ⟨Or.inr hact, fun _ _ _ hp => hp⟩ hc (fun _ hq => List.mem_append_right _ hq)
    co hCoWF st v hctrl_v hwf hss hcont_ne hv henv hcont hact
    (fun _ hq => List.mem_append_left _ (List.mem_append_left _ hq))
    (fun _ hq => List.mem_append_left _ (List.mem_append_right _ hq))

theorem stepValCont_complete_inactive (proj : H → Store) (n : Nat) (h : H) (env : Env VestaFp)
    (active : Lin VestaFp) (vPtr envPtr cont : Ptr (Lin VestaFp)) (hact0 : active.eval env = 0)
    (hh : Honest h env n ((stepValCont proj active vPtr envPtr cont).ops n)) :
    ConstraintsHold env ((stepValCont proj active vPtr envPtr cont).ops n) ∧
      ((stepValCont proj active vPtr envPtr cont).output n).2.eval env = 0 := by
  have ht := (VMWP.stepValCont_vmTriple proj active vPtr envPtr cont
    (fun out mode _ => match mode with | .complete h' env' => StepValContCompletePost proj h' env' active vPtr envPtr cont out | _ => True) Std.WP.EStackEnd.mk).1 (.complete h env) n
  rw [VMWP.wp_vm_eq] at ht; obtain ⟨hc, hpost⟩ := ht ⟨Or.inl hact0, fun _ _ _ hp => hp⟩ hh; exact ⟨hc, hpost.1 hact0⟩

theorem stepValCont_complete_active (proj : H → Store) (n : Nat) (h : H) (env : Env VestaFp)
    (active : Lin VestaFp) (vPtr envPtr cont : Ptr (Lin VestaFp))
    (co : Lang.CommOracle) (hCoValid : co.Valid) (v : Lang.Val) (sEnv : Lang.Env) (k : Lang.Cont)
    (hwfV : Lang.Val.WellFormed v) (hssV : Val.ShortSyms v) (hwfK : Cont.WellFormed k) (hssK : Cont.ShortSyms k)
    (hk_ne : k ≠ .terminal ∧ k ≠ .error)
    (hv : evalShape (In := Ptr) env vPtr = Lang.encodeVal v)
    (henv : evalShape (In := Ptr) env envPtr = Lang.encodeEnv sEnv)
    (hcont : evalShape (In := Ptr) env cont = Lang.encodeCont k)
    (hact1 : active.eval env = 1) (hstore : ValContStoreReady (proj h) co v k)
    (hh : Honest h env n ((stepValCont proj active vPtr envPtr cont).ops n)) :
    ConstraintsHold env ((stepValCont proj active vPtr envPtr cont).ops n) ∧
      let out := evalShape (In := Both StepOut Single) env ((stepValCont proj active vPtr envPtr cont).output n)
      (HasLane1Collision (eqStepQueries ⟨.expr (.val v), sEnv, k⟩) ∨
        ∃ st', Lang.CEK.step? co ⟨.expr (.val v), sEnv, k⟩ = some st' ∧ stepOutMatchesState out.1 st') ∧
      IsBool out.1.isErr ∧ (out.1.isErr = 0 → Ptr.WellFormedCanon out.1.ctrl) ∧
      out.2.toNat < 2 ^ 64 ∧ (out.2 ≠ 0 → out.1.isErr = 0 ∧ out.1.ctrl.tag = Tag.num) := by
  have hactPre : StepValContActivePre env active vPtr envPtr cont v sEnv k := ⟨hwfV, hssV, hwfK, hssK, hk_ne, hv, henv, hcont, hact1⟩
  have ht := (VMWP.stepValCont_vmTriple proj active vPtr envPtr cont
    (fun out mode _ => match mode with | .complete h' env' => StepValContCompletePost proj h' env' active vPtr envPtr cont out | _ => True) Std.WP.EStackEnd.mk).1 (.complete h env) n
  rw [VMWP.wp_vm_eq] at ht; obtain ⟨hc, hpost⟩ := ht ⟨Or.inr ⟨co, v, sEnv, k, hCoValid, hactPre, hstore⟩, fun _ _ _ hp => hp⟩ hh
  exact ⟨hc, hpost.2 co v sEnv k hCoValid hactPre hstore⟩

theorem stepValCont_causal (proj : H → Store) :
    GadgetCausal (F := VestaFp) (H := H) (In := Quad Single Ptr Ptr Ptr) (Out := Both StepOut Single)
      (fun inp => stepValCont proj inp.1 inp.2.1 inp.2.2.1 inp.2.2.2) := by
  intro n ⟨active, vPtr, envPtr, cont⟩ hinp
  have ht := (VMWP.stepValCont_vmTriple proj active vPtr envPtr cont
    (fun out mode m => match mode with | .causal b => AllWires.all (T := Both StepOut Single) (Lin.wfBelow b m) out | _ => True) Std.WP.EStackEnd.mk).1 (.causal false) n
  rw [VMWP.wp_vm_eq] at ht
  obtain ⟨hc, hout⟩ := ht ⟨⟨⟨trivial, hinp.1⟩, ⟨⟨trivial, hinp.2.1.1⟩, ⟨trivial, hinp.2.1.2⟩⟩,
    ⟨⟨trivial, hinp.2.2.1.1⟩, ⟨trivial, hinp.2.2.1.2⟩⟩, ⟨⟨trivial, hinp.2.2.2.1⟩, ⟨trivial, hinp.2.2.2.2⟩⟩⟩, fun _ _ _ hp => hp⟩
  exact ⟨hc, LawfulShape.all_wfBelow_false_iff.mp hout⟩

end StepValCont

/-! ## Section 3: Top-Level `lurkStepBody` Verification -/

section LurkStepBody

private theorem valTags_nodup :
    ([Tag.nil, Tag.cons, Tag.sym, Tag.num, Tag.u64, Tag.comm, Tag.closure, Tag.recClosure] : List VestaFp).Nodup :=
  nodup_of_map_toNat (by simp only [List.map_cons, List.map_nil, tag_nil_toNat, tag_cons_toNat, tag_sym_toNat, tag_num_toNat, tag_u64_toNat, tag_comm_toNat, tag_closure_toNat, tag_recClosure_toNat]; decide)

private theorem allCtrlTags_nodup :
    ([Tag.nil, Tag.cons, Tag.sym, Tag.num, Tag.u64, Tag.comm, Tag.closure, Tag.recClosure,
      Tag.var, Tag.lookupCtrl, Tag.lam, Tag.letrec, Tag.app, Tag.let_, Tag.ifExpr, Tag.unopExpr, Tag.binopExpr] : List VestaFp).Nodup :=
  nodup_of_map_toNat (by simp only [List.map_cons, List.map_nil, tag_nil_toNat, tag_cons_toNat, tag_sym_toNat, tag_num_toNat, tag_u64_toNat, tag_comm_toNat, tag_closure_toNat, tag_recClosure_toNat, tag_var_toNat, tag_lookupCtrl_toNat, tag_lam_toNat, tag_letrec_toNat, tag_app_toNat, tag_let_toNat, tag_ifExpr_toNat, tag_unopExpr_toNat, tag_binopExpr_toNat]; decide)

private theorem valTags_sum_eq_ite (x : VestaFp) :
    (if x = Tag.nil then (1 : VestaFp) else 0) + (if x = Tag.cons then 1 else 0) + (if x = Tag.sym then 1 else 0) + (if x = Tag.num then 1 else 0) +
    (if x = Tag.u64 then 1 else 0) + (if x = Tag.comm then 1 else 0) + (if x = Tag.closure then 1 else 0) + (if x = Tag.recClosure then 1 else 0) =
      if x ∈ ([Tag.nil, Tag.cons, Tag.sym, Tag.num, Tag.u64, Tag.comm, Tag.closure, Tag.recClosure] : List VestaFp) then 1 else 0 := by
  have h := sum_ite_eq_of_nodup x _ valTags_nodup
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero] at h; rw [← h]; ring

private theorem allCtrlTags_sum_eq_ite (x : VestaFp) :
    ((if x = Tag.nil then (1 : VestaFp) else 0) + (if x = Tag.cons then 1 else 0) + (if x = Tag.sym then 1 else 0) + (if x = Tag.num then 1 else 0) +
     (if x = Tag.u64 then 1 else 0) + (if x = Tag.comm then 1 else 0) + (if x = Tag.closure then 1 else 0) + (if x = Tag.recClosure then 1 else 0)) +
    (if x = Tag.var then 1 else 0) + (if x = Tag.lookupCtrl then 1 else 0) + (if x = Tag.lam then 1 else 0) + (if x = Tag.letrec then 1 else 0) +
    (if x = Tag.app then 1 else 0) + (if x = Tag.let_ then 1 else 0) + (if x = Tag.ifExpr then 1 else 0) + (if x = Tag.unopExpr then 1 else 0) +
    (if x = Tag.binopExpr then 1 else 0) =
      if x ∈ ([Tag.nil, Tag.cons, Tag.sym, Tag.num, Tag.u64, Tag.comm, Tag.closure, Tag.recClosure,
        Tag.var, Tag.lookupCtrl, Tag.lam, Tag.letrec, Tag.app, Tag.let_, Tag.ifExpr, Tag.unopExpr, Tag.binopExpr] : List VestaFp) then 1 else 0 := by
  have h := sum_ite_eq_of_nodup x _ allCtrlTags_nodup
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero] at h; rw [← h]; ring

private theorem tag_terminal_ne_error : Tag.terminal ≠ Tag.error := tag_ne_of_toNat_ne (by simp)

private theorem isBool_stutterSum (x : VestaFp) :
    IsBool ((if x = Tag.terminal then (1 : VestaFp) else 0) + if x = Tag.error then 1 else 0) :=
  isBool_add_of_disjoint (isBool_ite_eq _ _) (isBool_ite_eq _ _) fun ⟨h1, h2⟩ => by
    split_ifs at h1 h2 with ht he <;> first | exact tag_terminal_ne_error (ht.symm.trans he) | exact zero_ne_one h2 | exact zero_ne_one h1

private theorem encodeVal_tag_mem_valTags (v : Lang.Val) :
    (Lang.encodeVal v).tag ∈ ([Tag.nil, Tag.cons, Tag.sym, Tag.num, Tag.u64, Tag.comm, Tag.closure, Tag.recClosure] : List VestaFp) := by
  cases v <;> simp [Lang.encodeVal, nilPtr]

private theorem encodeVal_tag_ne_nonVal (v : Lang.Val) (t : VestaFp) (ht : 8 ≤ t.toNat) :
    (Lang.encodeVal v).tag ≠ t := fun h => by have := encodeVal_tag_le_7 v; have := congrArg VestaFp.toNat h; omega

private theorem nonVal_tag_not_mem_valTags (t : VestaFp) (ht : 8 ≤ t.toNat) :
    t ∉ ([Tag.nil, Tag.cons, Tag.sym, Tag.num, Tag.u64, Tag.comm, Tag.closure, Tag.recClosure] : List VestaFp) := by
  intro hmem; simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
  rcases hmem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp at ht

private theorem boolAnd_eq_mul {a b : VestaFp} (ha : IsBool a) (hb : IsBool b) :
    (if a = 1 ∧ b = 1 then (1 : VestaFp) else 0) = a * b := by rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;> simp

private theorem lurkStep_sels_oneHot {H : Type} {env : Env VestaFp}
    {isStutter isRunning ctrlIsVal ctrlIsVar ctrlIsLookup ctrlIsLam ctrlIsLetrec ctrlIsApp
     ctrlIsLet ctrlIsIf ctrlIsUnop ctrlIsBinop knownCtrl
     selVal selVar selLookup selLam selLetrec selApp selLet selIf selUnop selBinop selUnknown : Lin VestaFp}
    (hStutB : IsBool (isStutter.eval env)) (hRun : isRunning.eval env = 1 - isStutter.eval env)
    (hValB : IsBool (ctrlIsVal.eval env)) (hVarB : IsBool (ctrlIsVar.eval env)) (hLkB : IsBool (ctrlIsLookup.eval env))
    (hLamB : IsBool (ctrlIsLam.eval env)) (hLrB : IsBool (ctrlIsLetrec.eval env)) (hAppB : IsBool (ctrlIsApp.eval env))
    (hLetB : IsBool (ctrlIsLet.eval env)) (hIfB : IsBool (ctrlIsIf.eval env)) (hUnB : IsBool (ctrlIsUnop.eval env))
    (hBinB : IsBool (ctrlIsBinop.eval env)) (hKnownB : IsBool (knownCtrl.eval env))
    (hKnown : knownCtrl.eval env = ctrlIsVal.eval env + ctrlIsVar.eval env + ctrlIsLookup.eval env + ctrlIsLam.eval env +
      ctrlIsLetrec.eval env + ctrlIsApp.eval env + ctrlIsLet.eval env + ctrlIsIf.eval env + ctrlIsUnop.eval env + ctrlIsBinop.eval env)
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
    (hsUnk : selUnknown.eval env = if isRunning.eval env = 1 ∧ (1 - knownCtrl.eval env) = 1 then 1 else 0) :
    (assertOneHotStrictSpec (F := VestaFp) (H := H)).prop
      (evalShape (In := ListOf Single) env [isStutter, selVal, selVar, selLookup, selLam, selLetrec, selApp, selLet, selIf, selUnop, selBinop, selUnknown]) := by
  have hRunB : IsBool (isRunning.eval env) := by rw [hRun]; exact isBool_one_sub hStutB
  simp only [assertOneHotStrictSpec, evalShape_listOf, evalShape_single, List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false, List.sum_cons, List.sum_nil, add_zero]
  refine ⟨fun x hx => by
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact hStutB
    all_goals exact isBool_of_ite (by assumption), ?_, by simp only [List.length_cons, List.length_nil]; decide⟩
  rw [hsVal, hsVar, hsLk, hsLam, hsLr, hsApp, hsLet, hsIf, hsUn, hsBin, hsUnk,
    boolAnd_eq_mul hRunB hValB, boolAnd_eq_mul hRunB hVarB, boolAnd_eq_mul hRunB hLkB, boolAnd_eq_mul hRunB hLamB,
    boolAnd_eq_mul hRunB hLrB, boolAnd_eq_mul hRunB hAppB, boolAnd_eq_mul hRunB hLetB, boolAnd_eq_mul hRunB hIfB,
    boolAnd_eq_mul hRunB hUnB, boolAnd_eq_mul hRunB hBinB, boolAnd_eq_mul hRunB (isBool_one_sub hKnownB), hRun, hKnown]; ring

private theorem finish_stepOut_route (env : Env VestaFp)
    (chosen : StepOut (Lin VestaFp)) (outCtrl outEnv outCont : Ptr (Lin VestaFp)) (st' : Lang.State)
    (hmatch : stepOutMatchesState (evalShape (In := StepOut) env chosen) st')
    (hCtrl : evalShape (In := Ptr) env outCtrl = if chosen.isErr.eval env = 1 then nilPtr else evalShape (In := Ptr) env chosen.ctrl)
    (hEnv : evalShape (In := Ptr) env outEnv = if chosen.isErr.eval env = 1 then envEmptyPtr else evalShape (In := Ptr) env chosen.env)
    (hCont : evalShape (In := Ptr) env outCont = if chosen.isErr.eval env = 1 then errorContPtr else evalShape (In := Ptr) env chosen.cont) :
    evalShape (In := Vec 6) env #v[outCtrl.tag, outCtrl.hash, outEnv.tag, outEnv.hash, outCont.tag, outCont.hash] = Lang.encodeState st' := by
  obtain ⟨hBool, hBody⟩ := hmatch; simp only [evalShape_stepOut] at hBool hBody
  ext i hi; simp only [evalShape_vecOf, evalShape_single, Vector.getElem_map]
  rcases hBool with h0 | h1
  · simp only [h0, zero_ne_one, ↓reduceIte] at hBody hCtrl hEnv hCont
    rw [hBody.1] at hCtrl; rw [hBody.2.1] at hEnv; rw [hBody.2.2] at hCont
    match i with | 0 => exact congrArg Ptr.tag hCtrl | 1 => exact congrArg Ptr.hash hCtrl | 2 => exact congrArg Ptr.tag hEnv | 3 => exact congrArg Ptr.hash hEnv | 4 => exact congrArg Ptr.tag hCont | 5 => exact congrArg Ptr.hash hCont
  · simp only [h1, ↓reduceIte] at hBody hCtrl hEnv hCont; subst hBody
    match i with | 0 => exact congrArg Ptr.tag hCtrl | 1 => exact congrArg Ptr.hash hCtrl | 2 => exact congrArg Ptr.tag hEnv | 3 => exact congrArg Ptr.hash hEnv | 4 => exact congrArg Ptr.tag hCont | 5 => exact congrArg Ptr.hash hCont

variable {H : Type}

def lurkStepQueries (proj : H → Store) (co : Lang.CommOracle)
    (st : Lang.State) (n : Nat) (env : Env VestaFp) (zIn : Vector (Lin VestaFp) 6) : List (Vector VestaFp 5) :=
  stateQueries st ++ oracleStepQueries co st ++ circuitPoseidonQueries env ((lurkStepBody proj zIn).ops n)

theorem allActiveDomainTags_lurkStepQueries (proj : H → Store) (co : Lang.CommOracle)
    (st : Lang.State) (n : Nat) (env : Env VestaFp) (zIn : Vector (Lin VestaFp) 6) :
    AllActiveDomainTags (lurkStepQueries proj co st n env zIn) :=
  allActiveDomainTags_append (allActiveDomainTags_append (allActiveDomainTags_stateQueries st) (allActiveDomainTags_oracleStepQueries co st)) (allActiveDomainTags_circuitPoseidonQueries env _)

/-- Non-vacuous relational postcondition for `lurkStepBody` (`AUD-27`, `AUD-31`). -/
def LurkStepBodyRel (zIn zOut : Vector VestaFp 6) : Prop :=
  ∃ (H' : Type) (proj' : H' → Store) (n : Nat) (zInW : Vector (Lin VestaFp) 6) (env : Env VestaFp),
    evalShape (In := Vec 6) env zInW = zIn ∧ ConstraintsHold env ((lurkStepBody proj' zInW).ops n) ∧
    evalShape (In := Vec 6) env ((lurkStepBody proj' zInW).output n) = zOut

def lurkStepBodySpec (proj : H → Store) (co : Lang.CommOracle) : Spec VestaFp H (Vec 6) (Vec 6) where
  pre _ := True
  advice h zIn := ∃ st : Lang.State, State.WellFormed st ∧ State.ShortSyms st ∧ zIn = Lang.encodeState st ∧ StepStoreReady (proj h) co st
  post := LurkStepBodyRel

private theorem evalShape_listOf_both_stepOut_cons (env : Env VestaFp) (p : Lin VestaFp × StepOut (Lin VestaFp)) (ps : List (Lin VestaFp × StepOut (Lin VestaFp))) :
    evalShape (In := ListOf (Both Single StepOut)) env (p :: ps) = (p.1.eval env, evalShape (In := StepOut) env p.2) :: evalShape (In := ListOf (Both Single StepOut)) env ps := rfl

private theorem evalShape_listOf_both_stepOut_nil (env : Env VestaFp) :
    evalShape (In := ListOf (Both Single StepOut)) env [] = [] := rfl

/-! ### Single-Pass `VMMode` `vcgen` Verification of `lurkStepBody` -/

private theorem selectPtr_vmSpec_cond {H : Type} (cond : Lin VestaFp) (a b : Ptr (Lin VestaFp))
    (post : Ptr (Lin VestaFp) → VMMode H → Nat → Prop) (eposts : Std.WP.EStackEnd) :
    Std.WP.Triple (Lurk.VM.selectPtr (H := H) cond a b)
      (fun mode n =>
        (match mode with
          | .sound _ _ => True | .complete _ env => IsBool (cond.eval env)
          | .causal b' => cond.wfBelow b' n ∧ AllWires.all (T := Ptr) (Lin.wfBelow b' n) a ∧ AllWires.all (T := Ptr) (Lin.wfBelow b' n) b) ∧
        ∀ out m, n ≤ m → (match mode with
          | .sound env _ => IsBool (cond.eval env) → evalShape (In := Ptr) env out = if cond.eval env = 1 then evalShape (In := Ptr) env a else evalShape (In := Ptr) env b
          | .complete _ env => evalShape (In := Ptr) env out = if cond.eval env = 1 then evalShape (In := Ptr) env a else evalShape (In := Ptr) env b
          | .causal b' => AllWires.all (T := Ptr) (Lin.wfBelow b' m) out) → post out mode m) post eposts := by
  refine ⟨fun mode n ⟨hpre, hcont⟩ => ?_⟩
  cases mode with
  | sound env qs =>
    intro hc hqs; by_cases hb : IsBool (cond.eval env)
    · exact (VMWP.selectPtr_vmSpec cond a b post eposts).1 (.sound env qs) n ⟨hb, fun out m hle hp => hcont out m hle (fun _ => hp)⟩ hc hqs
    · exact hcont _ _ (Nat.le_add_right _ _) (fun h => absurd h hb)
  | complete h env => exact (VMWP.selectPtr_vmSpec cond a b post eposts).1 (.complete h env) n ⟨⟨hpre, trivial⟩, hcont⟩
  | causal b' => exact (VMWP.selectPtr_vmSpec cond a b post eposts).1 (.causal b') n ⟨hpre, hcont⟩

private theorem toBits64_vmSpec {H : Type} (x : Lin VestaFp)
    (post : Vector (Lin VestaFp) 64 → VMMode H → Nat → Prop) (eposts : Std.WP.EStackEnd) :
    Std.WP.Triple (toBits (F := VestaFp) (H := H) 64 x)
      (fun mode n =>
        (match mode with | .sound _ _ => True | .complete _ env => (x.eval env).toNat < 2 ^ 64 | .causal b' => x.wfBelow b' n) ∧
        ∀ out m, n ≤ m → (match mode with | .sound env _ | .complete _ env => (x.eval env).toNat < 2 ^ 64 | .causal b' => AllWires.all (T := Vec 64) (Lin.wfBelow b' m) out) → post out mode m) post eposts := by
  have h := VMWP.relocVerified_vmSpec (toBits_relocVerified_canonical (F := VestaFp) (H := H) 64 vestaFp_mod_ge_64) x post eposts
  refine ⟨fun mode n ⟨hpre, hcont⟩ => ?_⟩
  cases mode with
  | sound env qs => exact h.1 (.sound env qs) n ⟨trivial, fun out m hle hp => hcont out m hle (by simpa [toBitsCanonicalSpec, vestaFp_toNat_eq] using hp.2.1)⟩
  | complete adv env => exact h.1 (.complete adv env) n ⟨⟨trivial, by simpa [toBitsCanonicalSpec, vestaFp_toNat_eq] using hpre⟩, fun out m hle hp => hcont out m hle (by simpa [toBitsCanonicalSpec, vestaFp_toNat_eq] using hp.2.1)⟩
  | causal b' => exact h.1 (.causal b') n ⟨hpre, hcont⟩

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
  isError : Lin VestaFp
  cNil : Lin VestaFp
  cCons : Lin VestaFp
  cSym : Lin VestaFp
  cNum : Lin VestaFp
  cU64 : Lin VestaFp
  cComm : Lin VestaFp
  cClos : Lin VestaFp
  cRecClos : Lin VestaFp
  ctrlIsVal : Lin VestaFp

private abbrev LurkStepT1.Wf (b : Bool) (m : Nat) (t : LurkStepT1) : Prop :=
  t.isTerminal.wfBelow b m ∧ t.isError.wfBelow b m ∧ t.cNil.wfBelow b m ∧ t.cCons.wfBelow b m ∧
  t.cSym.wfBelow b m ∧ t.cNum.wfBelow b m ∧ t.cU64.wfBelow b m ∧ t.cComm.wfBelow b m ∧
  t.cClos.wfBelow b m ∧ t.cRecClos.wfBelow b m ∧ t.ctrlIsVal.wfBelow b m

private abbrev LurkStepT1.Eval (env : Env VestaFp) (zIn : Vector (Lin VestaFp) 6) (t : LurkStepT1) : Prop :=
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
  t.ctrlIsVal.eval env = t.cNil.eval env + t.cCons.eval env + t.cSym.eval env + t.cNum.eval env +
    t.cU64.eval env + t.cComm.eval env + t.cClos.eval env + t.cRecClos.eval env

private structure LurkStepT2 where
  ctrlIsVar : Lin VestaFp
  ctrlIsLookup : Lin VestaFp
  ctrlIsLam : Lin VestaFp
  ctrlIsLetrec : Lin VestaFp
  ctrlIsApp : Lin VestaFp
  ctrlIsLet : Lin VestaFp
  ctrlIsIf : Lin VestaFp
  ctrlIsUnop : Lin VestaFp
  ctrlIsBinop : Lin VestaFp
  knownCtrl : Lin VestaFp

private abbrev LurkStepT2.Wf (b : Bool) (m : Nat) (t : LurkStepT2) : Prop :=
  t.ctrlIsVar.wfBelow b m ∧ t.ctrlIsLookup.wfBelow b m ∧ t.ctrlIsLam.wfBelow b m ∧
  t.ctrlIsLetrec.wfBelow b m ∧ t.ctrlIsApp.wfBelow b m ∧ t.ctrlIsLet.wfBelow b m ∧
  t.ctrlIsIf.wfBelow b m ∧ t.ctrlIsUnop.wfBelow b m ∧ t.ctrlIsBinop.wfBelow b m ∧ t.knownCtrl.wfBelow b m

private abbrev LurkStepT2.Eval (env : Env VestaFp) (zIn : Vector (Lin VestaFp) 6) (t1 : LurkStepT1) (t2 : LurkStepT2) : Prop :=
  t2.ctrlIsVar.eval env = (if zIn[0].eval env = Tag.var then 1 else 0) ∧
  t2.ctrlIsLookup.eval env = (if zIn[0].eval env = Tag.lookupCtrl then 1 else 0) ∧
  t2.ctrlIsLam.eval env = (if zIn[0].eval env = Tag.lam then 1 else 0) ∧
  t2.ctrlIsLetrec.eval env = (if zIn[0].eval env = Tag.letrec then 1 else 0) ∧
  t2.ctrlIsApp.eval env = (if zIn[0].eval env = Tag.app then 1 else 0) ∧
  t2.ctrlIsLet.eval env = (if zIn[0].eval env = Tag.let_ then 1 else 0) ∧
  t2.ctrlIsIf.eval env = (if zIn[0].eval env = Tag.ifExpr then 1 else 0) ∧
  t2.ctrlIsUnop.eval env = (if zIn[0].eval env = Tag.unopExpr then 1 else 0) ∧
  t2.ctrlIsBinop.eval env = (if zIn[0].eval env = Tag.binopExpr then 1 else 0) ∧
  t2.knownCtrl.eval env = t1.ctrlIsVal.eval env + t2.ctrlIsVar.eval env + t2.ctrlIsLookup.eval env +
    t2.ctrlIsLam.eval env + t2.ctrlIsLetrec.eval env + t2.ctrlIsApp.eval env +
    t2.ctrlIsLet.eval env + t2.ctrlIsIf.eval env + t2.ctrlIsUnop.eval env + t2.ctrlIsBinop.eval env

private structure LurkStepSels1 where
  selVal : Lin VestaFp
  selVar : Lin VestaFp
  selLookup : Lin VestaFp
  selLam : Lin VestaFp
  selLetrec : Lin VestaFp
  selApp : Lin VestaFp

private abbrev LurkStepSels1.Wf (b : Bool) (m : Nat) (s : LurkStepSels1) : Prop :=
  s.selVal.wfBelow b m ∧ s.selVar.wfBelow b m ∧ s.selLookup.wfBelow b m ∧
  s.selLam.wfBelow b m ∧ s.selLetrec.wfBelow b m ∧ s.selApp.wfBelow b m

private abbrev LurkStepSels1.Eval (env : Env VestaFp) (t1 : LurkStepT1) (t2 : LurkStepT2) (s : LurkStepSels1) : Prop :=
  let run := 1 - (t1.isTerminal.eval env + t1.isError.eval env)
  s.selVal.eval env = (if run = 1 ∧ t1.ctrlIsVal.eval env = 1 then 1 else 0) ∧
  s.selVar.eval env = (if run = 1 ∧ t2.ctrlIsVar.eval env = 1 then 1 else 0) ∧
  s.selLookup.eval env = (if run = 1 ∧ t2.ctrlIsLookup.eval env = 1 then 1 else 0) ∧
  s.selLam.eval env = (if run = 1 ∧ t2.ctrlIsLam.eval env = 1 then 1 else 0) ∧
  s.selLetrec.eval env = (if run = 1 ∧ t2.ctrlIsLetrec.eval env = 1 then 1 else 0) ∧
  s.selApp.eval env = (if run = 1 ∧ t2.ctrlIsApp.eval env = 1 then 1 else 0)

private structure LurkStepSels where
  selVal : Lin VestaFp
  selVar : Lin VestaFp
  selLookup : Lin VestaFp
  selLam : Lin VestaFp
  selLetrec : Lin VestaFp
  selApp : Lin VestaFp
  selLet : Lin VestaFp
  selIf : Lin VestaFp
  selUnop : Lin VestaFp
  selBinop : Lin VestaFp
  selUnknown : Lin VestaFp

private abbrev LurkStepSels.Wf (b : Bool) (m : Nat) (s : LurkStepSels) : Prop :=
  s.selVal.wfBelow b m ∧ s.selVar.wfBelow b m ∧ s.selLookup.wfBelow b m ∧ s.selLam.wfBelow b m ∧
  s.selLetrec.wfBelow b m ∧ s.selApp.wfBelow b m ∧ s.selLet.wfBelow b m ∧ s.selIf.wfBelow b m ∧
  s.selUnop.wfBelow b m ∧ s.selBinop.wfBelow b m ∧ s.selUnknown.wfBelow b m

private abbrev LurkStepSels.Eval (env : Env VestaFp) (t1 : LurkStepT1) (t2 : LurkStepT2) (s : LurkStepSels) : Prop :=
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
    s.selLet.eval env + s.selIf.eval env + s.selUnop.eval env + s.selBinop.eval env + s.selUnknown.eval env = 1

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
  have hi : ∀ i (hi : i < 6), zIn[i].eval env = (Lang.encodeState st)[i] := fun i hi => by
    simpa [evalShape_vec, Vector.getElem_map] using congrArg (fun v : Vector VestaFp 6 => v[i]) hzIn
  exact ⟨by cases hc' : Lang.encodeControl st.control; simp [evalShape_ptr, hi 0 (by omega), hi 1 (by omega), Lang.encodeState, hc'],
    by cases he' : Lang.encodeEnv st.env; simp [evalShape_ptr, hi 2 (by omega), hi 3 (by omega), Lang.encodeState, he'],
    by cases hk' : Lang.encodeCont st.cont; simp [evalShape_ptr, hi 4 (by omega), hi 5 (by omega), Lang.encodeState, hk']⟩

private theorem lurkStepT1_bools {env : Env VestaFp} {zIn : Vector (Lin VestaFp) 6} {t1 : LurkStepT1} (ht1 : t1.Eval env zIn) :
    IsBool ((t1.isTerminal + t1.isError).eval env) ∧ IsBool ((1 - (t1.isTerminal + t1.isError)).eval env) ∧ IsBool (t1.ctrlIsVal.eval env) := by
  obtain ⟨hT, hE, hN, hC, hS, hNum, hU, hCm, hCl, hRc, hVal⟩ := ht1
  have hSt : IsBool ((t1.isTerminal + t1.isError).eval env) := by rw [Lin.eval_add, hT, hE]; exact isBool_stutterSum _
  exact ⟨hSt, by simp only [Lin.eval_sub, Lin.eval_one]; exact isBool_one_sub hSt,
    by rw [hVal, hN, hC, hS, hNum, hU, hCm, hCl, hRc, valTags_sum_eq_ite]; split_ifs <;> simp [IsBool]⟩

private theorem lurkStepT2_known_isBool {env : Env VestaFp} {zIn : Vector (Lin VestaFp) 6}
    {t1 : LurkStepT1} {t2 : LurkStepT2} (ht1 : t1.Eval env zIn) (ht2 : t2.Eval env zIn t1) :
    IsBool (t2.knownCtrl.eval env) ∧ IsBool ((1 - t2.knownCtrl).eval env) := by
  obtain ⟨_, _, hN, hC, hS, hNum, hU, hCm, hCl, hRc, hVal⟩ := ht1
  obtain ⟨hVar, hLk, hLam, hLr, hApp, hLet, hIf, hUn, hBin, hKnown⟩ := ht2
  have hKB : IsBool (t2.knownCtrl.eval env) := by
    rw [hKnown, hVal, hN, hC, hS, hNum, hU, hCm, hCl, hRc, hVar, hLk, hLam, hLr, hApp, hLet, hIf, hUn, hBin, allCtrlTags_sum_eq_ite]; split_ifs <;> simp [IsBool]
  exact ⟨hKB, by simpa [Lin.eval_sub, Lin.eval_one] using isBool_one_sub hKB⟩

private theorem lurkStepSels_compoundSoundPre {env : Env VestaFp} {zIn : Vector (Lin VestaFp) 6}
    {t1 : LurkStepT1} {t2 : LurkStepT2} {s : LurkStepSels} (_ht1 : t1.Eval env zIn) (ht2 : t2.Eval env zIn t1) (hs : s.Eval env t1 t2) :
    StepCompoundSoundPre env s.selLetrec s.selApp s.selLet s.selIf s.selUnop s.selBinop := by
  obtain ⟨_, _, _, _, hLr, hApp, hLet, hIf, hUn, hBin, _, _⟩ := hs
  refine ⟨?_, isBool_of_ite hUn, isBool_of_ite hBin, isBool_of_ite hLr⟩; rw [Lin.eval_add, Lin.eval_add]
  have hneAL : Tag.app ≠ Tag.let_ := tag_ne_of_toNat_ne (by simp); have hneAI : Tag.app ≠ Tag.ifExpr := tag_ne_of_toNat_ne (by simp)
  have hneLI : Tag.let_ ≠ Tag.ifExpr := tag_ne_of_toNat_ne (by simp)
  have hAB := isBool_add_of_disjoint (isBool_of_ite hApp) (isBool_of_ite hLet) (by rintro ⟨hA, hL⟩; rw [hApp] at hA; rw [hLet] at hL; split_ifs at hA hL <;> simp_all [ht2.2.2.2.2.1, ht2.2.2.2.2.2.1])
  exact isBool_add_of_disjoint hAB (isBool_of_ite hIf) (by rintro ⟨hAL, hI⟩; rw [hIf] at hI; rw [hApp, hLet] at hAL; split_ifs at hAL hI <;> simp_all [ht2.2.2.2.2.1, ht2.2.2.2.2.2.1, ht2.2.2.2.2.2.2.1])

private abbrev lurkStepCases (env : Env VestaFp) (zIn : Vector (Lin VestaFp) 6) (t1 : LurkStepT1) (s : LurkStepSels)
    (valRes : StepOut (Lin VestaFp) × Lin VestaFp) (varLkOut : StepOut (Lin VestaFp) × StepOut (Lin VestaFp))
    (compOut : CompoundOuts (Lin VestaFp)) : List (VestaFp × StepOut VestaFp) :=
  [(t1.isTerminal.eval env + t1.isError.eval env, evalShape (In := StepOut) env ⟨⟨zIn[0], zIn[1]⟩, ⟨zIn[2], zIn[3]⟩, ⟨zIn[4], zIn[5]⟩, 0⟩),
   (s.selVal.eval env, evalShape (In := StepOut) env valRes.1), (s.selVar.eval env, evalShape (In := StepOut) env varLkOut.1),
   (s.selLookup.eval env, evalShape (In := StepOut) env varLkOut.2), (s.selLam.eval env, evalShape (In := StepOut) env compOut.lam),
   (s.selLetrec.eval env, evalShape (In := StepOut) env compOut.letrec), (s.selApp.eval env, evalShape (In := StepOut) env compOut.app),
   (s.selLet.eval env, evalShape (In := StepOut) env compOut.let_), (s.selIf.eval env, evalShape (In := StepOut) env compOut.ifExpr),
   (s.selUnop.eval env, evalShape (In := StepOut) env compOut.unopExpr), (s.selBinop.eval env, evalShape (In := StepOut) env compOut.binopExpr),
   (s.selUnknown.eval env, evalShape (In := StepOut) env errorStepOut)]

private theorem lurkStepSub_route {env : Env VestaFp}
    {zIn : Vector (Lin VestaFp) 6} {t1 : LurkStepT1} {t2 : LurkStepT2} {s : LurkStepSels}
    {valRes : StepOut (Lin VestaFp) × Lin VestaFp} {varLkOut : StepOut (Lin VestaFp) × StepOut (Lin VestaFp)}
    {compOut : CompoundOuts (Lin VestaFp)} {chosen : StepOut (Lin VestaFp)}
    (ht1 : t1.Eval env zIn) (ht2 : t2.Eval env zIn t1) (hs : s.Eval env t1 t2)
    (hchosen : evalShape (In := StepOut) env chosen = weightedSumStepOut (lurkStepCases env zIn t1 s valRes varLkOut compOut))
    (hst0 : t1.isTerminal.eval env + t1.isError.eval env = 0)
    (sCtrl : Lang.Control) (hctrlTag : zIn[0].eval env = (Lang.encodeControl sCtrl).tag) :
    match sCtrl with
    | .lookup _ =>
        s.selVal.eval env = 0 ∧ s.selVar.eval env = 0 ∧ s.selLookup.eval env = 1 ∧
        evalShape (In := StepOut) env chosen = evalShape (In := StepOut) env varLkOut.2
    | .expr (.val _) =>
        s.selVal.eval env = 1 ∧
        evalShape (In := StepOut) env chosen = evalShape (In := StepOut) env valRes.1
    | .expr (.var _) =>
        s.selVal.eval env = 0 ∧ s.selVar.eval env = 1 ∧ s.selLookup.eval env = 0 ∧
        evalShape (In := StepOut) env chosen = evalShape (In := StepOut) env varLkOut.1
    | .expr e =>
        s.selVal.eval env = 0 ∧
        CompoundSelActive (s.selLam.eval env) (s.selLetrec.eval env) (s.selApp.eval env)
          (s.selLet.eval env) (s.selIf.eval env) (s.selUnop.eval env) (s.selBinop.eval env) e ∧
        evalShape (In := StepOut) env chosen = compoundOutForExpr (evalShape (In := CompoundOuts) env compOut) e := by
  obtain ⟨_, _, hN, hC, hS, hNum, hU, hCm, hCl, hRc, hVal⟩ := ht1
  obtain ⟨hVar, hLk, hLam, hLr, hApp, hLet, hIf, hUn, hBin, hKnown⟩ := ht2
  obtain ⟨hsVal, hsVar, hsLk, hsLam, hsLr, hsApp, hsLet, hsIf, hsUn, hsBin, hsUnk, _⟩ := hs
  have hrun1 : 1 - (t1.isTerminal.eval env + t1.isError.eval env) = 1 := by simp [hst0]
  cases sCtrl with
  | lookup idx =>
    have ht : zIn[0].eval env = Tag.lookupCtrl := by simpa [Lang.encodeControl] using hctrlTag
    have hVal0 : t1.ctrlIsVal.eval env = 0 := by rw [hVal, hN, hC, hS, hNum, hU, hCm, hCl, hRc, valTags_sum_eq_ite, ht]; simp [nonVal_tag_not_mem_valTags Tag.lookupCtrl (by simp)]
    have hKnown1 : t2.knownCtrl.eval env = 1 := by rw [hKnown, hVal0, hVar, hLk, hLam, hLr, hApp, hLet, hIf, hUn, hBin, ht]; simp [tag_ne_of_toNat_ne]
    refine ⟨by simp [hsVal, hVal0], by simp [hsVar, hVar, ht, tag_ne_of_toNat_ne], by simp [hsLk, hLk, hrun1, ht], ?_⟩
    rw [hchosen, lurkStepCases, hst0, hsVal, hsVar, hsLk, hsLam, hsLr, hsApp, hsLet, hsIf, hsUn, hsBin, hsUnk]
    simp [hrun1, hVal0, hKnown1, hVar, hLk, hLam, hLr, hApp, hLet, hIf, hUn, hBin, ht, tag_ne_of_toNat_ne, weightedSumStepOut_cons_zero]
    exact weightedSumStepOut_cons_one _ _ (by simp)
  | expr e =>
    cases e with
    | val v =>
      have hVal1 : t1.ctrlIsVal.eval env = 1 := by rw [hVal, hN, hC, hS, hNum, hU, hCm, hCl, hRc, valTags_sum_eq_ite, hctrlTag]; simp [Lang.encodeControl, Lang.encodeExpr, encodeVal_tag_mem_valTags v]
      have hne : ∀ t : VestaFp, 8 ≤ t.toNat → zIn[0].eval env ≠ t := fun t ht => by rw [hctrlTag]; exact encodeVal_tag_ne_nonVal v t ht
      have hKnown1 : t2.knownCtrl.eval env = 1 := by
        rw [hKnown, hVal1, hVar, hLk, hLam, hLr, hApp, hLet, hIf, hUn, hBin]
        simp [hne Tag.var (by simp), hne Tag.lookupCtrl (by simp), hne Tag.lam (by simp), hne Tag.letrec (by simp),
          hne Tag.app (by simp), hne Tag.let_ (by simp), hne Tag.ifExpr (by simp), hne Tag.unopExpr (by simp), hne Tag.binopExpr (by simp)]
      refine ⟨by simp [hsVal, hrun1, hVal1], ?_⟩
      rw [hchosen, lurkStepCases, hst0, hsVal, hsVar, hsLk, hsLam, hsLr, hsApp, hsLet, hsIf, hsUn, hsBin, hsUnk]
      simp [hrun1, hVal1, hKnown1, hVar, hLk, hLam, hLr, hApp, hLet, hIf, hUn, hBin,
        hne Tag.var (by simp), hne Tag.lookupCtrl (by simp), hne Tag.lam (by simp), hne Tag.letrec (by simp),
        hne Tag.app (by simp), hne Tag.let_ (by simp), hne Tag.ifExpr (by simp), hne Tag.unopExpr (by simp),
        hne Tag.binopExpr (by simp), weightedSumStepOut_cons_zero]
      exact weightedSumStepOut_cons_one _ _ (by simp)
    | var idx =>
      have ht : zIn[0].eval env = Tag.var := by simpa [Lang.encodeControl, Lang.encodeExpr] using hctrlTag
      have hVal0 : t1.ctrlIsVal.eval env = 0 := by rw [hVal, hN, hC, hS, hNum, hU, hCm, hCl, hRc, valTags_sum_eq_ite, ht]; simp [nonVal_tag_not_mem_valTags Tag.var (by simp)]
      have hKnown1 : t2.knownCtrl.eval env = 1 := by rw [hKnown, hVal0, hVar, hLk, hLam, hLr, hApp, hLet, hIf, hUn, hBin, ht]; simp [tag_ne_of_toNat_ne]
      refine ⟨by simp [hsVal, hVal0], by simp [hsVar, hVar, hrun1, ht], by simp [hsLk, hLk, ht, tag_ne_of_toNat_ne], ?_⟩
      rw [hchosen, lurkStepCases, hst0, hsVal, hsVar, hsLk, hsLam, hsLr, hsApp, hsLet, hsIf, hsUn, hsBin, hsUnk]
      simp [hrun1, hVal0, hKnown1, hVar, hLk, hLam, hLr, hApp, hLet, hIf, hUn, hBin, ht, tag_ne_of_toNat_ne, weightedSumStepOut_cons_zero]
      exact weightedSumStepOut_cons_one _ _ (by simp)
    | lam _ | letrec _ _ | app _ _ | let_ _ _ | if_ _ _ _ | unop _ _ | binop _ _ _ =>
      have hVal0 : t1.ctrlIsVal.eval env = 0 := by
        rw [hVal, hN, hC, hS, hNum, hU, hCm, hCl, hRc, valTags_sum_eq_ite, hctrlTag]; simp only [Lang.encodeControl, Lang.encodeExpr]; simp [tag_ne_of_toNat_ne]
      have hKnown1 : t2.knownCtrl.eval env = 1 := by
        rw [hKnown, hVal0, hVar, hLk, hLam, hLr, hApp, hLet, hIf, hUn, hBin, hctrlTag]; simp [Lang.encodeControl, Lang.encodeExpr, tag_ne_of_toNat_ne]
      refine ⟨by simp [hsVal, hVal0], by simp [CompoundSelActive, hsLam, hsLr, hsApp, hsLet, hsIf, hsUn, hsBin,
        hLam, hLr, hApp, hLet, hIf, hUn, hBin, hrun1, hctrlTag, Lang.encodeControl, Lang.encodeExpr, tag_ne_of_toNat_ne], ?_⟩
      rw [hchosen, lurkStepCases, hst0, hsVal, hsVar, hsLk, hsLam, hsLr, hsApp, hsLet, hsIf, hsUn, hsBin, hsUnk]
      simp [compoundOutForExpr, evalShape_compoundOuts, hrun1, hVal0, hKnown1, hVar, hLk, hLam, hLr, hApp, hLet, hIf, hUn, hBin,
        hctrlTag, Lang.encodeControl, Lang.encodeExpr, tag_ne_of_toNat_ne, weightedSumStepOut_cons_zero]
      exact weightedSumStepOut_cons_one _ _ (by simp)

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
  obtain ⟨hVar, hLk, hLam, hLr, hApp, hLet, hIf, hUn, hBin, _⟩ := ht2
  obtain ⟨hsVal, hsVar, hsLk, hsLam, hsLr, hsApp, hsLet, hsIf, hsUn, hsBin, _, _⟩ := hs
  by_cases hstut : st.cont = .terminal ∨ st.cont = .error
  · have hrun0 : 1 - (t1.isTerminal.eval env + t1.isError.eval env) = 0 := by
      rcases hstut with h' | h'
      · simp [hT, hE, show zIn[4].eval env = Tag.terminal from by simpa [h', Lang.encodeCont, terminalPtr] using hcontTag, tag_terminal_ne_error]
      · simp [hT, hE, show zIn[4].eval env = Tag.error from by simpa [h', Lang.encodeCont, errorContPtr] using hcontTag, tag_terminal_ne_error.symm]
    exact ⟨Or.inl (by simp [hsVal, hrun0]), Or.inl ⟨by simp [hsVar, hrun0], by simp [hsLk, hrun0]⟩,
      Or.inl ⟨by simp [hsLam, hrun0], by simp [hsLr, hrun0], by simp [hsApp, hrun0],
              by simp [hsLet, hrun0], by simp [hsIf, hrun0], by simp [hsUn, hrun0], by simp [hsBin, hrun0]⟩⟩
  · push Not at hstut
    have hrun1 : 1 - (t1.isTerminal.eval env + t1.isError.eval env) = 1 := by
      simp [hT, hE, show zIn[4].eval env ≠ Tag.terminal from fun h' => hstut.1 (encodeCont_tag_eq_terminal st.cont (hcontTag.symm.trans h')),
        show zIn[4].eval env ≠ Tag.error from fun h' => hstut.2 (encodeCont_tag_eq_error st.cont (hcontTag.symm.trans h'))]
    unfold StepStoreReady at hready
    simp only [show ¬ (st.cont = .terminal ∨ st.cont = .error) from fun h' => h'.elim hstut.1 hstut.2, ↓reduceIte] at hready
    rcases st with ⟨sCtrl, sEnv, sCont⟩
    simp only at hwf hss hctrl henv hcont hcontTag hctrlTag hstut hready
    cases sCtrl with
    | lookup idx =>
      have ht : zIn[0].eval env = Tag.lookupCtrl := by simpa [Lang.encodeControl] using hctrlTag
      have hVal0 : t1.ctrlIsVal.eval env = 0 := by rw [hVal, hN, hC, hS, hNum, hU, hCm, hCl, hRc, valTags_sum_eq_ite, ht]; simp [nonVal_tag_not_mem_valTags Tag.lookupCtrl (by simp)]
      exact ⟨Or.inl (by simp [hsVal, hVal0]),
        Or.inr ⟨⟨.lookup idx, sEnv, sCont⟩, ⟨hwf, hstut, hctrl, henv, hcont, Or.inr ⟨by simp [hsVar, hVar, ht, tag_ne_of_toNat_ne], by simp [hsLk, hLk, hrun1, ht], rfl⟩⟩, hready⟩,
        Or.inl ⟨by simp [hsLam, hLam, ht, tag_ne_of_toNat_ne], by simp [hsLr, hLr, ht, tag_ne_of_toNat_ne], by simp [hsApp, hApp, ht, tag_ne_of_toNat_ne],
          by simp [hsLet, hLet, ht, tag_ne_of_toNat_ne], by simp [hsIf, hIf, ht, tag_ne_of_toNat_ne], by simp [hsUn, hUn, ht, tag_ne_of_toNat_ne], by simp [hsBin, hBin, ht, tag_ne_of_toNat_ne]⟩⟩
    | expr e =>
      cases e with
      | val v =>
        have hVal1 : t1.ctrlIsVal.eval env = 1 := by rw [hVal, hN, hC, hS, hNum, hU, hCm, hCl, hRc, valTags_sum_eq_ite, hctrlTag]; simp [Lang.encodeControl, Lang.encodeExpr, encodeVal_tag_mem_valTags v]
        have hne : ∀ t : VestaFp, 8 ≤ t.toNat → zIn[0].eval env ≠ t := fun t ht => by rw [hctrlTag]; exact encodeVal_tag_ne_nonVal v t ht
        exact ⟨Or.inr ⟨co, v, sEnv, sCont, hCoWF.1, ⟨hwf.1, hss.1, hwf.2.2, hss.2.2, hstut, hctrl, henv, hcont, by simp [hsVal, hrun1, hVal1]⟩, hready⟩,
          Or.inl ⟨by simp [hsVar, hVar, hne Tag.var (by simp)], by simp [hsLk, hLk, hne Tag.lookupCtrl (by simp)]⟩,
          Or.inl ⟨by simp [hsLam, hLam, hne Tag.lam (by simp)], by simp [hsLr, hLr, hne Tag.letrec (by simp)], by simp [hsApp, hApp, hne Tag.app (by simp)],
            by simp [hsLet, hLet, hne Tag.let_ (by simp)], by simp [hsIf, hIf, hne Tag.ifExpr (by simp)], by simp [hsUn, hUn, hne Tag.unopExpr (by simp)], by simp [hsBin, hBin, hne Tag.binopExpr (by simp)]⟩⟩
      | var idx =>
        have ht : zIn[0].eval env = Tag.var := by simpa [Lang.encodeControl, Lang.encodeExpr] using hctrlTag
        have hVal0 : t1.ctrlIsVal.eval env = 0 := by rw [hVal, hN, hC, hS, hNum, hU, hCm, hCl, hRc, valTags_sum_eq_ite, ht]; simp [nonVal_tag_not_mem_valTags Tag.var (by simp)]
        exact ⟨Or.inl (by simp [hsVal, hVal0]),
          Or.inr ⟨⟨.expr (.var idx), sEnv, sCont⟩, ⟨hwf, hstut, hctrl, henv, hcont, Or.inl ⟨by simp [hsVar, hVar, hrun1, ht], by simp [hsLk, hLk, ht, tag_ne_of_toNat_ne], rfl⟩⟩, hready⟩,
          Or.inl ⟨by simp [hsLam, hLam, ht, tag_ne_of_toNat_ne], by simp [hsLr, hLr, ht, tag_ne_of_toNat_ne], by simp [hsApp, hApp, ht, tag_ne_of_toNat_ne],
            by simp [hsLet, hLet, ht, tag_ne_of_toNat_ne], by simp [hsIf, hIf, ht, tag_ne_of_toNat_ne], by simp [hsUn, hUn, ht, tag_ne_of_toNat_ne], by simp [hsBin, hBin, ht, tag_ne_of_toNat_ne]⟩⟩
      | lam _ | letrec _ _ | app _ _ | let_ _ _ | if_ _ _ _ | unop _ _ | binop _ _ _ =>
        have hVal0 : t1.ctrlIsVal.eval env = 0 := by rw [hVal, hN, hC, hS, hNum, hU, hCm, hCl, hRc, valTags_sum_eq_ite, hctrlTag]; simp only [Lang.encodeControl, Lang.encodeExpr]; simp [tag_ne_of_toNat_ne]
        exact ⟨Or.inl (by simp [hsVal, hVal0]),
          Or.inl ⟨by simp [hsVar, hVar, hctrlTag, Lang.encodeControl, Lang.encodeExpr, tag_ne_of_toNat_ne],
                  by simp [hsLk, hLk, hctrlTag, Lang.encodeControl, Lang.encodeExpr, tag_ne_of_toNat_ne]⟩,
          Or.inr ⟨⟨.expr _, sEnv, sCont⟩, _, ⟨rfl, hstut, hctrl, henv, hcont, by
            simp [CompoundSelActive, hsLam, hsLr, hsApp, hsLet, hsIf, hsUn, hsBin, hLam, hLr, hApp, hLet, hIf, hUn, hBin, hrun1, hctrlTag, Lang.encodeControl, Lang.encodeExpr, tag_ne_of_toNat_ne]⟩, hready⟩⟩

private theorem lurkStepSub_stutter_eq {env : Env VestaFp}
    {zIn : Vector (Lin VestaFp) 6} {t1 : LurkStepT1} {t2 : LurkStepT2} {s : LurkStepSels}
    {valRes : StepOut (Lin VestaFp) × Lin VestaFp} {varLkOut : StepOut (Lin VestaFp) × StepOut (Lin VestaFp)}
    {compOut : CompoundOuts (Lin VestaFp)} {chosen : StepOut (Lin VestaFp)}
    (ht1 : t1.Eval env zIn) (hs : s.Eval env t1 t2)
    (hchosen : evalShape (In := StepOut) env chosen = weightedSumStepOut (lurkStepCases env zIn t1 s valRes varLkOut compOut))
    (hte : zIn[4].eval env = Tag.terminal ∨ zIn[4].eval env = Tag.error) :
    (1 - (t1.isTerminal.eval env + t1.isError.eval env) = 0) ∧
    evalShape (In := StepOut) env chosen =
      ⟨evalShape (In := Ptr) env ⟨zIn[0], zIn[1]⟩, evalShape (In := Ptr) env ⟨zIn[2], zIn[3]⟩, evalShape (In := Ptr) env ⟨zIn[4], zIn[5]⟩, 0⟩ := by
  obtain ⟨hT, hE, _⟩ := ht1; obtain ⟨hsVal, hsVar, hsLk, hsLam, hsLr, hsApp, hsLet, hsIf, hsUn, hsBin, hsUnk, _⟩ := hs
  have hst1 : t1.isTerminal.eval env + t1.isError.eval env = 1 := by
    rcases hte with h' | h' <;> simp [hT, hE, h', tag_terminal_ne_error, tag_terminal_ne_error.symm]
  have hrun0 : 1 - (t1.isTerminal.eval env + t1.isError.eval env) = 0 := by simp [hst1]
  refine ⟨hrun0, ?_⟩; rw [hchosen, lurkStepCases, hst1]
  simp only [hsVal, hsVar, hsLk, hsLam, hsLr, hsApp, hsLet, hsIf, hsUn, hsBin, hsUnk, hrun0, zero_ne_one, false_and, ↓reduceIte]
  rw [weightedSumStepOut_cons_one _ _ (by simp)]; rfl

private theorem lurkStepSub_sound_resolve {env : Env VestaFp} {qs : List (Vector VestaFp 5)}
    {zIn : Vector (Lin VestaFp) 6} {t1 : LurkStepT1} {t2 : LurkStepT2} {s : LurkStepSels}
    {valRes : StepOut (Lin VestaFp) × Lin VestaFp} {varLkOut : StepOut (Lin VestaFp) × StepOut (Lin VestaFp)}
    {compOut : CompoundOuts (Lin VestaFp)} {chosen : StepOut (Lin VestaFp)}
    (ht1 : t1.Eval env zIn) (ht2 : t2.Eval env zIn t1) (hs : s.Eval env t1 t2)
    (hValP : StepValContSoundPost env qs s.selVal ⟨zIn[0], zIn[1]⟩ ⟨zIn[2], zIn[3]⟩ ⟨zIn[4], zIn[5]⟩ valRes)
    (hVarP : StepVarLookupSoundPost env qs s.selVar s.selLookup ⟨zIn[0], zIn[1]⟩ ⟨zIn[2], zIn[3]⟩ ⟨zIn[4], zIn[5]⟩ varLkOut)
    (hCompP : StepCompoundSoundPost env qs s.selLam s.selLetrec s.selApp s.selLet s.selIf s.selUnop s.selBinop
      ⟨zIn[0], zIn[1]⟩ ⟨zIn[2], zIn[3]⟩ ⟨zIn[4], zIn[5]⟩ compOut)
    (hchosen : evalShape (In := StepOut) env chosen = weightedSumStepOut (lurkStepCases env zIn t1 s valRes varLkOut compOut)) :
    LurkStepSubSound env qs zIn t1 t2 s chosen valRes.2 := by
  have hStutEq := fun hte => (lurkStepSub_stutter_eq ht1 hs hchosen hte).2
  refine ⟨hStutEq, fun co hCoWF st hwf hss hzIn hstQs horQs => ?_⟩
  obtain ⟨hctrl, henv, hcont⟩ := lurkStep_eval_zIn hzIn
  have hcontTag : zIn[4].eval env = (Lang.encodeCont st.cont).tag := congrArg Ptr.tag hcont
  have hctrlTag : zIn[0].eval env = (Lang.encodeControl st.control).tag := congrArg Ptr.tag hctrl
  by_cases hstut : st.cont = .terminal ∨ st.cont = .error
  · have hte : zIn[4].eval env = Tag.terminal ∨ zIn[4].eval env = Tag.error :=
      hstut.elim (fun h' => Or.inl (by simpa [h', Lang.encodeCont, terminalPtr] using hcontTag))
        (fun h' => Or.inr (by simpa [h', Lang.encodeCont, errorContPtr] using hcontTag))
    refine Or.inr (Or.inl ⟨co, st, LurkProofs.Lang.OracleExtends.refl co, hCoWF, ?_,
      by rw [hStutEq hte]; exact ⟨IsBool.zero, by simpa [zero_ne_one] using ⟨hctrl, henv, hcont⟩⟩⟩)
    rcases hstut with h' | h' <;> cases st <;> simp only at h' <;> subst h' <;> rfl
  · push Not at hstut
    have hst0 : t1.isTerminal.eval env + t1.isError.eval env = 0 := by
      simp [ht1.1, ht1.2.1, show zIn[4].eval env ≠ Tag.terminal from fun h' => hstut.1 (encodeCont_tag_eq_terminal st.cont (hcontTag.symm.trans h')),
        show zIn[4].eval env ≠ Tag.error from fun h' => hstut.2 (encodeCont_tag_eq_error st.cont (hcontTag.symm.trans h'))]
    have hrun1 : 1 - (t1.isTerminal.eval env + t1.isError.eval env) = 1 := by simp [hst0]
    have hrt := lurkStepSub_route ht1 ht2 hs hchosen hst0 st.control hctrlTag
    rcases st with ⟨sCtrl, sEnv, sCont⟩
    simp only at hwf hss hctrl henv hcont hcontTag hctrlTag hstut hstQs horQs hrt
    cases sCtrl with
    | lookup idx =>
      obtain ⟨_, hsVar0, hsLk1, hch⟩ := hrt
      rcases hVarP.2.2 co ⟨.lookup idx, sEnv, sCont⟩ ⟨hwf, hstut, hctrl, henv, hcont, Or.inr ⟨hsVar0, hsLk1, rfl⟩⟩ hstQs with hcol | ⟨st', hstep, hm⟩
      · exact Or.inl hcol
      · rw [hch]; simp only [hsVar0, zero_ne_one, ↓reduceIte] at hm
        exact Or.inr (Or.inl ⟨co, st', LurkProofs.Lang.OracleExtends.refl co, hCoWF, hstep, hm⟩)
    | expr e =>
      cases e with
      | val v =>
        obtain ⟨hsVal1, hch⟩ := hrt
        have hres := hValP co hCoWF ⟨.expr (.val v), sEnv, sCont⟩ v rfl hwf hss hstut hctrl henv hcont hsVal1 hstQs horQs
        dsimp only at hres; rw [evalShape_stepOut_single, ← hch] at hres
        rcases hres with hcol | hstep | ⟨he0, hPool⟩
        · exact Or.inl hcol
        · exact Or.inr (Or.inl hstep)
        · exact Or.inr (Or.inr ⟨hrun1, by simpa [evalShape_stepOut] using he0, hPool⟩)
      | var idx =>
        obtain ⟨_, hsVar1, hsLk0, hch⟩ := hrt
        rcases hVarP.2.2 co ⟨.expr (.var idx), sEnv, sCont⟩ ⟨hwf, hstut, hctrl, henv, hcont, Or.inl ⟨hsVar1, hsLk0, rfl⟩⟩ hstQs with hcol | ⟨st', hstep, hm⟩
        · exact Or.inl hcol
        · rw [hch]; simp only [hsVar1, ↓reduceIte] at hm
          exact Or.inr (Or.inl ⟨co, st', LurkProofs.Lang.OracleExtends.refl co, hCoWF, hstep, hm⟩)
      | lam _ | letrec _ _ | app _ _ | let_ _ _ | if_ _ _ _ | unop _ _ | binop _ _ _ =>
        obtain ⟨_, hcsel, hch⟩ := hrt
        rcases hCompP.2 co ⟨.expr _, sEnv, sCont⟩ _ ⟨rfl, hstut, hctrl, henv, hcont, hcsel⟩ hstQs with hcol | ⟨st', hstep, _, hm⟩
        · exact Or.inl hcol
        · rw [← hch] at hm; exact Or.inr (Or.inl ⟨co, st', LurkProofs.Lang.OracleExtends.refl co, hCoWF, hstep, hm⟩)

private theorem lurkStepSub_complete_resolve {proj : H → Store} {h : H} {env : Env VestaFp}
    {zIn : Vector (Lin VestaFp) 6} {t1 : LurkStepT1} {t2 : LurkStepT2} {s : LurkStepSels}
    {valRes : StepOut (Lin VestaFp) × Lin VestaFp} {varLkOut : StepOut (Lin VestaFp) × StepOut (Lin VestaFp)}
    {compOut : CompoundOuts (Lin VestaFp)} {chosen : StepOut (Lin VestaFp)}
    (hpre : LurkStepCompletePre proj h env zIn)
    (ht1 : t1.Eval env zIn) (ht2 : t2.Eval env zIn t1) (hs : s.Eval env t1 t2)
    (hValP : StepValContCompletePost proj h env s.selVal ⟨zIn[0], zIn[1]⟩ ⟨zIn[2], zIn[3]⟩ ⟨zIn[4], zIn[5]⟩ valRes)
    (hVarP : StepVarLookupCompletePost proj h env s.selVar s.selLookup ⟨zIn[0], zIn[1]⟩ ⟨zIn[2], zIn[3]⟩ ⟨zIn[4], zIn[5]⟩ varLkOut)
    (hCompP : StepCompoundCompletePost proj h env s.selLam s.selLetrec s.selApp s.selLet s.selIf s.selUnop s.selBinop
      ⟨zIn[0], zIn[1]⟩ ⟨zIn[2], zIn[3]⟩ ⟨zIn[4], zIn[5]⟩ compOut)
    (hchosen : evalShape (In := StepOut) env chosen = weightedSumStepOut (lurkStepCases env zIn t1 s valRes varLkOut compOut)) :
    LurkStepSubComplete proj h env zIn t1 chosen valRes.2 := by
  have hStut := lurkStepSub_stutter_eq ht1 hs hchosen
  have hCanonOf : ∀ {st' : Lang.State}, stepOutMatchesState (evalShape (In := StepOut) env chosen) st' →
      chosen.isErr.eval env = 0 → Ptr.WellFormedCanon (evalShape (In := Ptr) env chosen.ctrl) := fun {st'} hm he0 => by
    have hm2 := hm.2; simp only [evalShape_stepOut, he0, zero_ne_one, ↓reduceIte] at hm2
    rw [hm2.1]; exact encodeControl_wellFormedCanon st'.control
  have hStep : ∀ (co : Lang.CommOracle) (st : Lang.State),
      CommOracle.WellFormed co → State.WellFormed st → State.ShortSyms st →
      evalShape (In := Vec 6) env zIn = Lang.encodeState st → StepStoreReady (proj h) co st →
      IsBool (chosen.isErr.eval env) ∧
      (1 - (t1.isTerminal.eval env + t1.isError.eval env) = 1 → chosen.isErr.eval env = 0 → Ptr.WellFormedCanon (evalShape (In := Ptr) env chosen.ctrl)) ∧
      (valRes.2.eval env).toNat < 2 ^ 64 ∧
      (valRes.2.eval env ≠ 0 → chosen.isErr.eval env = 0 ∧ chosen.ctrl.tag.eval env = Tag.num) ∧
      (HasLane1Collision (eqStepQueries st) ∨ ∃ st', Lang.CEK.step? co st = some st' ∧ stepOutMatchesState (evalShape (In := StepOut) env chosen) st') := by
    intro co st hCoWF hwf hss hzIn hready
    obtain ⟨hctrl, henv, hcont⟩ := lurkStep_eval_zIn hzIn
    have hcontTag : zIn[4].eval env = (Lang.encodeCont st.cont).tag := congrArg Ptr.tag hcont
    have hctrlTag : zIn[0].eval env = (Lang.encodeControl st.control).tag := congrArg Ptr.tag hctrl
    by_cases hstut : st.cont = .terminal ∨ st.cont = .error
    · have hte : zIn[4].eval env = Tag.terminal ∨ zIn[4].eval env = Tag.error :=
        hstut.elim (fun h' => Or.inl (by simpa [h', Lang.encodeCont, terminalPtr] using hcontTag))
          (fun h' => Or.inr (by simpa [h', Lang.encodeCont, errorContPtr] using hcontTag))
      obtain ⟨hrun0, hch⟩ := hStut hte
      have hsec0 : valRes.2.eval env = 0 := hValP.1 (by simp [hs.1, hrun0])
      have he0 : chosen.isErr.eval env = 0 := congrArg StepOut.isErr hch
      refine ⟨Or.inl he0, fun h1 _ => absurd (hrun0.symm.trans h1) zero_ne_one, by rw [hsec0]; exact zero_toNat_lt_pow64,
        fun hne => absurd hsec0 hne, Or.inr ⟨st, ?_, Or.inl (by simpa [evalShape_stepOut] using he0), by rw [hch]; simpa [zero_ne_one] using ⟨hctrl, henv, hcont⟩⟩⟩
      rcases hstut with h' | h' <;> cases st <;> simp only at h' <;> subst h' <;> rfl
    · push Not at hstut
      have hst0 : t1.isTerminal.eval env + t1.isError.eval env = 0 := by
        simp [ht1.1, ht1.2.1, show zIn[4].eval env ≠ Tag.terminal from fun h' => hstut.1 (encodeCont_tag_eq_terminal st.cont (hcontTag.symm.trans h')),
          show zIn[4].eval env ≠ Tag.error from fun h' => hstut.2 (encodeCont_tag_eq_error st.cont (hcontTag.symm.trans h'))]
      unfold StepStoreReady at hready
      simp only [show ¬ (st.cont = .terminal ∨ st.cont = .error) from fun h' => h'.elim hstut.1 hstut.2, ↓reduceIte] at hready
      have hrt := lurkStepSub_route ht1 ht2 hs hchosen hst0 st.control hctrlTag
      rcases st with ⟨sCtrl, sEnv, sCont⟩
      simp only at hwf hss hctrl henv hcont hcontTag hctrlTag hstut hready hrt
      cases sCtrl with
      | lookup idx =>
        obtain ⟨hsVal0, hsVar0, hsLk1, hch⟩ := hrt
        have hsec0 : valRes.2.eval env = 0 := hValP.1 hsVal0
        obtain ⟨st', hstep, hm⟩ := hVarP.2.2 co ⟨.lookup idx, sEnv, sCont⟩ ⟨hwf, hstut, hctrl, henv, hcont, Or.inr ⟨hsVar0, hsLk1, rfl⟩⟩ hready
        simp only [hsVar0, zero_ne_one, ↓reduceIte] at hm; rw [← hch] at hm
        exact ⟨hm.1, fun _ => hCanonOf hm, by rw [hsec0]; exact zero_toNat_lt_pow64, fun hne => absurd hsec0 hne, Or.inr ⟨st', hstep, hm⟩⟩
      | expr e =>
        cases e with
        | val v =>
          obtain ⟨hsVal1, hch⟩ := hrt
          have hres := hValP.2 co v sEnv sCont hCoWF.1 ⟨hwf.1, hss.1, hwf.2.2, hss.2.2, hstut, hctrl, henv, hcont, hsVal1⟩ hready
          dsimp only at hres; rw [evalShape_stepOut_single, ← hch] at hres
          obtain ⟨hmatch, hErrB, hCanon, hSecLt, hSecImp⟩ := hres
          exact ⟨hErrB, fun _ => hCanon, hSecLt, hSecImp, hmatch⟩
        | var idx =>
          obtain ⟨hsVal0, hsVar1, hsLk0, hch⟩ := hrt
          have hsec0 : valRes.2.eval env = 0 := hValP.1 hsVal0
          obtain ⟨st', hstep, hm⟩ := hVarP.2.2 co ⟨.expr (.var idx), sEnv, sCont⟩ ⟨hwf, hstut, hctrl, henv, hcont, Or.inl ⟨hsVar1, hsLk0, rfl⟩⟩ hready
          simp only [hsVar1, ↓reduceIte] at hm; rw [← hch] at hm
          exact ⟨hm.1, fun _ => hCanonOf hm, by rw [hsec0]; exact zero_toNat_lt_pow64, fun hne => absurd hsec0 hne, Or.inr ⟨st', hstep, hm⟩⟩
        | lam _ | letrec _ _ | app _ _ | let_ _ _ | if_ _ _ _ | unop _ _ | binop _ _ _ =>
          obtain ⟨hsVal0, hcsel, hch⟩ := hrt
          have hsec0 : valRes.2.eval env = 0 := hValP.1 hsVal0
          obtain ⟨st', hstep, _, hm⟩ := hCompP.2 co ⟨.expr _, sEnv, sCont⟩ _ ⟨rfl, hstut, hctrl, henv, hcont, hcsel⟩ hready
          rw [← hch] at hm
          exact ⟨hm.1, fun _ => hCanonOf hm, by rw [hsec0]; exact zero_toNat_lt_pow64, fun hne => absurd hsec0 hne, Or.inr ⟨st', hstep, hm⟩⟩
  obtain ⟨co0, st0, hCoWF0, hwf0, hss0, hzIn0, hready0⟩ := hpre
  obtain ⟨hErrB, hCanon, hSecLt, hSecImp, _⟩ := hStep co0 st0 hCoWF0 hwf0 hss0 hzIn0 hready0
  exact ⟨hErrB, hCanon, hSecLt, hSecImp, fun co st hCoWF hwf hss hzIn hready => (hStep co st hCoWF hwf hss hzIn hready).2.2.2.2⟩

private theorem lurkStepTail_sound_resolve {env : Env VestaFp} {qs : List (Vector VestaFp 5)}
    {zIn : Vector (Lin VestaFp) 6} {t1 : LurkStepT1} {t2 : LurkStepT2} {s : LurkStepSels}
    {chosen : StepOut (Lin VestaFp)} {secU64Hash : Lin VestaFp} {outCtrl outEnv outCont : Ptr (Lin VestaFp)} {outU64Hash : Lin VestaFp}
    (hSub : LurkStepSubSound env qs zIn t1 t2 s chosen secU64Hash)
    (hCtrl : IsBool (chosen.isErr.eval env) → evalShape (In := Ptr) env outCtrl = if chosen.isErr.eval env = 1 then nilPtr else evalShape (In := Ptr) env chosen.ctrl)
    (hEnv : IsBool (chosen.isErr.eval env) → evalShape (In := Ptr) env outEnv = if chosen.isErr.eval env = 1 then envEmptyPtr else evalShape (In := Ptr) env chosen.env)
    (hCont : IsBool (chosen.isErr.eval env) → evalShape (In := Ptr) env outCont = if chosen.isErr.eval env = 1 then errorContPtr else evalShape (In := Ptr) env chosen.cont)
    (hU64 : outU64Hash.eval env = if 1 - (t1.isTerminal.eval env + t1.isError.eval env) = 1 ∧ outCtrl.tag.eval env = Tag.u64 then outCtrl.hash.eval env else 0)
    (hBits : (outU64Hash.eval env + secU64Hash.eval env).toNat < 2 ^ 64) :
    LurkStepSoundPost env qs zIn #v[outCtrl.tag, outCtrl.hash, outEnv.tag, outEnv.hash, outCont.tag, outCont.hash] := by
  refine ⟨fun hte => ?_, fun co hCoWF st hwf hss hzIn hstQs horQs => ?_⟩
  · have hch := hSub.1 hte; have he0 : chosen.isErr.eval env = 0 := congrArg StepOut.isErr hch
    have hC : evalShape (In := Ptr) env outCtrl = evalShape (In := Ptr) env ⟨zIn[0], zIn[1]⟩ := Eq.trans (by simpa [he0] using hCtrl (Or.inl he0)) (congrArg StepOut.ctrl hch)
    have hE : evalShape (In := Ptr) env outEnv = evalShape (In := Ptr) env ⟨zIn[2], zIn[3]⟩ := Eq.trans (by simpa [he0] using hEnv (Or.inl he0)) (congrArg StepOut.env hch)
    have hK : evalShape (In := Ptr) env outCont = evalShape (In := Ptr) env ⟨zIn[4], zIn[5]⟩ := Eq.trans (by simpa [he0] using hCont (Or.inl he0)) (congrArg StepOut.cont hch)
    ext i hi; simp only [evalShape_vec, Vector.getElem_map]
    match i with | 0 => exact congrArg Ptr.tag hC | 1 => exact congrArg Ptr.hash hC | 2 => exact congrArg Ptr.tag hE | 3 => exact congrArg Ptr.hash hE | 4 => exact congrArg Ptr.tag hK | 5 => exact congrArg Ptr.hash hK
  · rcases hSub.2 co hCoWF st hwf hss hzIn hstQs horQs with hcol | ⟨co', st', hext, hCoWF', hst', hmatch⟩ | ⟨hrun1, he0, hPoolCont⟩
    · exact Or.inl hcol
    · have ⟨hwf', hss'⟩ := cek_step?_preserves_wf_shortSyms hCoWF' hwf hss hst'
      exact Or.inr (Or.inl ⟨co', hext, hCoWF', st', hwf', hss', hst', finish_stepOut_route env chosen outCtrl outEnv outCont st' hmatch (hCtrl hmatch.1) (hEnv hmatch.1) (hCont hmatch.1)⟩)
    · have houtCtrlEq : evalShape (In := Ptr) env outCtrl = evalShape (In := Ptr) env chosen.ctrl := by simpa [he0] using hCtrl (Or.inl he0)
      have houtT : outCtrl.tag.eval env = chosen.ctrl.tag.eval env := congrArg Ptr.tag houtCtrlEq
      have houtH : outCtrl.hash.eval env = chosen.ctrl.hash.eval env := congrArg Ptr.hash houtCtrlEq
      have hPool : ((if chosen.ctrl.tag.eval env = Tag.u64 then chosen.ctrl.hash.eval env else 0) + secU64Hash.eval env).toNat < 2 ^ 64 := by
        rw [hU64, hrun1, houtT, houtH] at hBits; simpa [true_and] using hBits
      rcases hPoolCont hPool with ⟨co', st', hext, hCoWF', hst', hmatch⟩ | hopaque
      · have ⟨hwf', hss'⟩ := cek_step?_preserves_wf_shortSyms hCoWF' hwf hss hst'
        exact Or.inr (Or.inl ⟨co', hext, hCoWF', st', hwf', hss', hst', finish_stepOut_route env chosen outCtrl outEnv outCont st' hmatch (hCtrl hmatch.1) (hEnv hmatch.1) (hCont hmatch.1)⟩)
      · exact Or.inr (Or.inr hopaque)

private theorem lurkStepTail_complete_nilCanon {env : Env VestaFp}
    {t1 : LurkStepT1} {chosen : StepOut (Lin VestaFp)} {outCtrl : Ptr (Lin VestaFp)}
    (hRunB : IsBool ((1 - (t1.isTerminal + t1.isError)).eval env)) (hErrB : IsBool (chosen.isErr.eval env))
    (hCanon : 1 - (t1.isTerminal.eval env + t1.isError.eval env) = 1 → chosen.isErr.eval env = 0 → Ptr.WellFormedCanon (evalShape (In := Ptr) env chosen.ctrl))
    (hCtrl : evalShape (In := Ptr) env outCtrl = if chosen.isErr.eval env = 1 then evalShape (In := Ptr) env nilPtrLin else evalShape (In := Ptr) env chosen.ctrl) :
    IsBool ((1 - (t1.isTerminal + t1.isError)).eval env) ∧ ((1 - (t1.isTerminal + t1.isError)).eval env = 1 → outCtrl.tag.eval env = 0 → outCtrl.hash.eval env = 0) := by
  refine ⟨hRunB, fun hrun1 htag0 => ?_⟩; rw [evalShape_ptr, evalShape_nilPtrLin, evalShape_ptr] at hCtrl
  rcases hErrB with he0 | he1
  · simp only [he0, zero_ne_one, ↓reduceIte] at hCtrl; injection hCtrl with hT hH
    rw [hH]; exact (hCanon (by simpa only [Lin.eval_sub, Lin.eval_add, Lin.eval_one] using hrun1) he0).1 (hT.symm.trans htag0)
  · simp only [he1, ↓reduceIte, nilPtr] at hCtrl; exact congrArg Ptr.hash hCtrl

private theorem lurkStepTail_complete_u64Bound {env : Env VestaFp}
    {t1 : LurkStepT1} {chosen : StepOut (Lin VestaFp)} {outCtrl : Ptr (Lin VestaFp)} {outU64Hash secU64Hash : Lin VestaFp}
    (hErrB : IsBool (chosen.isErr.eval env))
    (hCanon : 1 - (t1.isTerminal.eval env + t1.isError.eval env) = 1 → chosen.isErr.eval env = 0 → Ptr.WellFormedCanon (evalShape (In := Ptr) env chosen.ctrl))
    (hSecLt : (secU64Hash.eval env).toNat < 2 ^ 64)
    (hSecImp : secU64Hash.eval env ≠ 0 → chosen.isErr.eval env = 0 ∧ chosen.ctrl.tag.eval env = Tag.num)
    (hCtrl : evalShape (In := Ptr) env outCtrl = if chosen.isErr.eval env = 1 then evalShape (In := Ptr) env nilPtrLin else evalShape (In := Ptr) env chosen.ctrl)
    (hU64 : outU64Hash.eval env = if (1 - (t1.isTerminal + t1.isError)).eval env = 1 ∧ outCtrl.tag.eval env = Tag.u64 then outCtrl.hash.eval env else 0) :
    ((outU64Hash + secU64Hash).eval env).toNat < 2 ^ 64 := by
  rw [evalShape_ptr, evalShape_nilPtrLin, evalShape_ptr] at hCtrl; rw [Lin.eval_add]
  by_cases hsec0 : secU64Hash.eval env = 0
  · rw [hsec0, add_zero, hU64]; split_ifs with hc'
    · rcases hErrB with he0 | he1
      · simp only [he0, zero_ne_one, ↓reduceIte] at hCtrl
        have hT : outCtrl.tag.eval env = chosen.ctrl.tag.eval env := congrArg Ptr.tag hCtrl
        have hH : outCtrl.hash.eval env = chosen.ctrl.hash.eval env := congrArg Ptr.hash hCtrl
        rw [hH]; exact (hCanon (by simpa only [Lin.eval_sub, Lin.eval_add, Lin.eval_one] using hc'.1) he0).2 (hT.symm.trans hc'.2)
      · simp only [he1, ↓reduceIte, nilPtr] at hCtrl; exact absurd ((congrArg Ptr.tag hCtrl).symm.trans hc'.2) (tag_ne_of_toNat_ne (by decide))
    · show (0 : VestaFp).toNat < 2 ^ 64; decide
  · obtain ⟨he0, hnum⟩ := hSecImp hsec0; simp only [he0, zero_ne_one, ↓reduceIte] at hCtrl
    have hT : outCtrl.tag.eval env = chosen.ctrl.tag.eval env := congrArg Ptr.tag hCtrl
    have hout0 : outU64Hash.eval env = 0 := by rw [hU64, hT.trans hnum]; simp [tag_ne_of_toNat_ne]
    rw [hout0, zero_add]; exact hSecLt

private theorem lurkStepTail_vmTriple (proj : H → Store) (zIn : Vector (Lin VestaFp) 6)
    (t1 : LurkStepT1) (t2 : LurkStepT2) (s : LurkStepSels)
    (chosen : StepOut (Lin VestaFp)) (secU64Hash : Lin VestaFp)
    (post : Vector (Lin VestaFp) 6 → VMMode H → Nat → Prop) (eposts : Std.WP.EStackEnd) :
    Std.WP.Triple (lurkStepTail (H := H) zIn t1 chosen secU64Hash)
      (fun mode n =>
        (match mode with
          | .sound env qs => t1.Eval env zIn ∧ LurkStepSubSound env qs zIn t1 t2 s chosen secU64Hash
          | .complete h env => t1.Eval env zIn ∧ LurkStepSubComplete proj h env zIn t1 chosen secU64Hash
          | .causal b => t1.isTerminal.wfBelow b n ∧ t1.isError.wfBelow b n ∧ AllWires.all (T := StepOut) (Lin.wfBelow b n) chosen ∧ secU64Hash.wfBelow b n) ∧
        ∀ out m, n ≤ m → (match mode with
          | .sound env qs => LurkStepSoundPost env qs zIn out
          | .complete h env => LurkStepCompletePost proj h env zIn out
          | .causal b => AllWires.all (T := Vec 6) (Lin.wfBelow b m) out) → post out mode m)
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
           try dsimp only [isRunning, isStutter]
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
           | exact hErrB | (dsimp only [isRunning, isStutter]; exact ⟨hRunB, trivial⟩)
           | (dsimp only [isRunning, isStutter]; exact lurkStepTail_complete_nilCanon hRunB hErrB hCanon (by assumption))
           | (dsimp only [isRunning, isStutter] at *; exact lurkStepTail_complete_u64Bound hErrB hCanon hSecLt hSecImp (by assumption : evalShape (In := Ptr) _ outCtrl = _) (by assumption : outU64Hash.eval _ = _))
           | (apply hcont_in _ _ (by omega)
              intro co st hCoWF hwf hss hzIn hready
              rcases hMatch co st hCoWF hwf hss hzIn hready with hcol | ⟨st', hst', hm⟩
              · exact Or.inl hcol
              · have ⟨hwf', hss'⟩ := cek_step?_preserves_wf_shortSyms hCoWF hwf hss hst'
                exact Or.inr ⟨st', hwf', hss', hst', finish_stepOut_route _ chosen outCtrl outEnv outCont st' hm
                  (by simpa [evalShape_nilPtrLin] using (by assumption : evalShape (In := Ptr) _ outCtrl = _))
                  (by simpa [evalShape_envEmptyPtrLin] using (by assumption : evalShape (In := Ptr) _ outEnv = _))
                  (by simpa [evalShape_errorContPtrLin] using (by assumption : evalShape (In := Ptr) _ outCont = _))⟩))

private theorem lurkStepSub_cases_wf {b : Bool} {m0 m1 m2 m3 : Nat}
    (h01 : m0 ≤ m1) (h12 : m1 ≤ m2) (h23 : m2 ≤ m3)
    {zIn : Vector (Lin VestaFp) 6} {t1 : LurkStepT1} {s : LurkStepSels}
    {valOut varOut lookupOut : StepOut (Lin VestaFp)} {comp : CompoundOuts (Lin VestaFp)}
    (hz : AllWires.all (T := Vec 6) (Lin.wfBelow b m0) zIn)
    (ht : t1.isTerminal.wfBelow b m0) (he : t1.isError.wfBelow b m0) (hs : s.Wf b m0)
    (hv : AllWires.all (T := StepOut) (Lin.wfBelow b m1) valOut)
    (hvar : AllWires.all (T := StepOut) (Lin.wfBelow b m2) varOut)
    (hlk : AllWires.all (T := StepOut) (Lin.wfBelow b m2) lookupOut)
    (hc : AllWires.all (T := CompoundOuts) (Lin.wfBelow b m3) comp) :
    AllWires.all (T := ListOf (Both Single StepOut)) (Lin.wfBelow b m3)
      [(t1.isTerminal + t1.isError, ⟨⟨zIn[0], zIn[1]⟩, ⟨zIn[2], zIn[3]⟩, ⟨zIn[4], zIn[5]⟩, 0⟩),
       (s.selVal, valOut), (s.selVar, varOut), (s.selLookup, lookupOut), (s.selLam, comp.lam),
       (s.selLetrec, comp.letrec), (s.selApp, comp.app), (s.selLet, comp.let_), (s.selIf, comp.ifExpr),
       (s.selUnop, comp.unopExpr), (s.selBinop, comp.binopExpr), (s.selUnknown, errorStepOut)] := by
  have hm03 : m0 ≤ m3 := by omega
  have hz' : ∀ i (hi : i < 6), zIn[i].wfBelow b m3 := fun i hi => Lin.wfBelow_mono hm03 ((allWires_vecOf (S := Single) (P := Lin.wfBelow b m0) zIn).mp hz i hi)
  have hso : ∀ {k} {o : StepOut (Lin VestaFp)}, k ≤ m3 → AllWires.all (T := StepOut) (Lin.wfBelow b k) o →
      AllWires.all (T := StepOut) (Lin.wfBelow b m3) o := fun hk ho => LawfulShape.all_mono (fun _ h => Lin.wfBelow_mono hk h) ho
  intro p hmem
  rcases (by simpa using hmem : _) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨(Lin.wfBelow_add _ _ _ _).mpr ⟨Lin.wfBelow_mono hm03 ht, Lin.wfBelow_mono hm03 he⟩,
      ⟨hz' 0 (by omega), hz' 1 (by omega)⟩, ⟨hz' 2 (by omega), hz' 3 (by omega)⟩, ⟨hz' 4 (by omega), hz' 5 (by omega)⟩, (Lin.wfBelow_zero _ _).mpr trivial⟩
  · exact ⟨Lin.wfBelow_mono hm03 hs.1, hso (by omega) hv⟩
  · exact ⟨Lin.wfBelow_mono hm03 hs.2.1, hso (by omega) hvar⟩
  · exact ⟨Lin.wfBelow_mono hm03 hs.2.2.1, hso (by omega) hlk⟩
  · exact ⟨Lin.wfBelow_mono hm03 hs.2.2.2.1, hc.1⟩
  · exact ⟨Lin.wfBelow_mono hm03 hs.2.2.2.2.1, hc.2.1⟩
  · exact ⟨Lin.wfBelow_mono hm03 hs.2.2.2.2.2.1, hc.2.2.1⟩
  · exact ⟨Lin.wfBelow_mono hm03 hs.2.2.2.2.2.2.1, hc.2.2.2.1⟩
  · exact ⟨Lin.wfBelow_mono hm03 hs.2.2.2.2.2.2.2.1, hc.2.2.2.2.1⟩
  · exact ⟨Lin.wfBelow_mono hm03 hs.2.2.2.2.2.2.2.2.1, hc.2.2.2.2.2.1⟩
  · exact ⟨Lin.wfBelow_mono hm03 hs.2.2.2.2.2.2.2.2.2.1, hc.2.2.2.2.2.2⟩
  · exact ⟨Lin.wfBelow_mono hm03 hs.2.2.2.2.2.2.2.2.2.2, ⟨(Lin.wfBelow_const _ _ _).mpr trivial, (Lin.wfBelow_const _ _ _).mpr trivial⟩,
      ⟨(Lin.wfBelow_const _ _ _).mpr trivial, (Lin.wfBelow_const _ _ _).mpr trivial⟩, ⟨(Lin.wfBelow_const _ _ _).mpr trivial, (Lin.wfBelow_const _ _ _).mpr trivial⟩, (Lin.wfBelow_one _ _).mpr trivial⟩

local macro "solve_wfBelow_vec" hz:ident : tactic =>
  `(tactic|
    (try simp only [Lin.wfBelow_const, Lin.wfBelow_one, Lin.wfBelow_zero, Lin.wfBelow_add,
      Lin.wfBelow_sub, Lin.wfBelow_scale, Lin.noPub_const, Lin.noPub_one, Lin.noPub_zero,
      Lin.noPub_add, Lin.noPub_sub, Lin.noPub_scale, true_and, and_true]) <;>
    (repeat' (first
      | exact trivial
      | (intro i hi; apply vm_wfBelow_mono' ($hz i hi); omega)
      | (change Lin.wfBelow _ _ _; apply vm_wfBelow_mono'; assumption; omega)
      | apply And.intro)) <;> done)

private theorem lurkStepSub_vmTriple (proj : H → Store) (zIn : Vector (Lin VestaFp) 6)
    (t1 : LurkStepT1) (t2 : LurkStepT2) (s : LurkStepSels)
    (post : Vector (Lin VestaFp) 6 → VMMode H → Nat → Prop) (eposts : Std.WP.EStackEnd) :
    Std.WP.Triple (lurkStepSub proj zIn t1 s)
      (fun mode n =>
        (match mode with
          | .sound env _ => t1.Eval env zIn ∧ t2.Eval env zIn t1 ∧ s.Eval env t1 t2
          | .complete h env => LurkStepCompletePre proj h env zIn ∧ t1.Eval env zIn ∧ t2.Eval env zIn t1 ∧ s.Eval env t1 t2
          | .causal b => AllWires.all (T := Vec 6) (Lin.wfBelow b n) zIn ∧ t1.isTerminal.wfBelow b n ∧ t1.isError.wfBelow b n ∧ s.Wf b n) ∧
        ∀ out m, n ≤ m → (match mode with
          | .sound env qs => LurkStepSoundPost env qs zIn out
          | .complete h env => LurkStepCompletePost proj h env zIn out
          | .causal b => AllWires.all (T := Vec 6) (Lin.wfBelow b m) out) → post out mode m)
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
           | (have hz0 := hz 0 (by omega); have hz1 := hz 1 (by omega); have hz2 := hz 2 (by omega)
              have hz3 := hz 3 (by omega); have hz4 := hz 4 (by omega); have hz5 := hz 5 (by omega)
              (try dsimp only [ctrl, env, cont]); destruct_wf; solve_wfBelow_atom))
        | (have hS := (by assumption : t1.Eval _ zIn ∧ t2.Eval _ zIn t1 ∧ s.Eval _ t1 t2)
           obtain ⟨ht1E, ht2E, hsE⟩ := hS
           first
           | exact isBool_of_ite hsE.1
           | (refine ⟨isBool_of_ite hsE.2.1, isBool_of_ite hsE.2.2.1, fun ⟨hv, hl⟩ => ?_⟩
              have hne : Tag.var ≠ Tag.lookupCtrl := tag_ne_of_toNat_ne (by simp)
              rw [hsE.2.1] at hv; rw [hsE.2.2.1] at hl; split_ifs at hv hl <;> simp_all [ht2E.1, ht2E.2.1])
           | exact lurkStepSels_compoundSoundPre ht1E ht2E hsE
           | (right; simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, isStutter, Lin.eval_add]
              rw [← hsE.2.2.2.2.2.2.2.2.2.2.2]; ring)
           | exact ⟨ht1E, lurkStepSub_sound_resolve ht1E ht2E hsE (by assumption) (by assumption) (by assumption)
               (by simpa [evalShape_listOf_both_stepOut_cons, evalShape_listOf_both_stepOut_nil, isStutter, stutterOut, ctrl, env, cont, Lin.eval_add] using (by assumption : evalShape (In := StepOut) _ chosen = _))⟩)
        | (have hC := (by assumption : LurkStepCompletePre proj _ _ zIn ∧ _)
           obtain ⟨hpre, ht1E, ht2E, hsE⟩ := hC
           have ⟨hValPre, hVarPre, hCompPre⟩ := lurkStepSels_dispatches hpre ht1E ht2E hsE
           first
           | exact hValPre | exact hVarPre | exact hCompPre
           | (refine ⟨Or.inr ?_, trivial⟩
              simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, isStutter, Lin.eval_add]
              rw [← hsE.2.2.2.2.2.2.2.2.2.2.2]; ring)
           | exact ⟨ht1E, lurkStepSub_complete_resolve hpre ht1E ht2E hsE (by assumption) (by assumption) (by assumption)
               (by simpa [evalShape_listOf_both_stepOut_cons, evalShape_listOf_both_stepOut_nil, isStutter, stutterOut, ctrl, env, cont, Lin.eval_add] using (by assumption : evalShape (In := StepOut) _ chosen = _))⟩)

private theorem lurkStepSels2_vmTriple (proj : H → Store) (zIn : Vector (Lin VestaFp) 6)
    (t1 : LurkStepT1) (t2 : LurkStepT2) (s1 : LurkStepSels1)
    (post : Vector (Lin VestaFp) 6 → VMMode H → Nat → Prop) (eposts : Std.WP.EStackEnd) :
    Std.WP.Triple (lurkStepSels2 proj zIn t1 t2 s1)
      (fun mode n =>
        (match mode with
          | .sound env _ => t1.Eval env zIn ∧ t2.Eval env zIn t1 ∧ s1.Eval env t1 t2
          | .complete h env => LurkStepCompletePre proj h env zIn ∧ t1.Eval env zIn ∧ t2.Eval env zIn t1 ∧ s1.Eval env t1 t2
          | .causal b => AllWires.all (T := Vec 6) (Lin.wfBelow b n) zIn ∧ t1.isTerminal.wfBelow b n ∧ t1.isError.wfBelow b n ∧ t2.Wf b n ∧ s1.Wf b n) ∧
        ∀ out m, n ≤ m → (match mode with
          | .sound env qs => LurkStepSoundPost env qs zIn out
          | .complete h env => LurkStepCompletePost proj h env zIn out
          | .causal b => AllWires.all (T := Vec 6) (Lin.wfBelow b m) out) → post out mode m)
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
           (try dsimp only [ctrlIsUnknown, isRunning, isStutter])
           first
           | (intro _ hmem; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hmem; rcases hmem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> (destruct_wf; solve_wfBelow_atom))
           | (destruct_wf; solve_wfBelow_vec hzIn))
        | (have hE := (by first | exact hpre_in | exact hpre_in.2 : t1.Eval _ zIn ∧ t2.Eval _ zIn t1 ∧ s1.Eval _ t1 t2)
           obtain ⟨ht1E, ht2E, hs1E⟩ := hE
           have ⟨hStB, hRunB, hValB⟩ := lurkStepT1_bools ht1E
           have ⟨hKB, hUnkB⟩ := lurkStepT2_known_isBool ht1E ht2E
           first
           | (dsimp only [isRunning, isStutter]; first | exact ⟨hRunB, isBool_of_ite ht2E.2.2.2.2.2.1⟩ | exact ⟨⟨hRunB, isBool_of_ite ht2E.2.2.2.2.2.1⟩, trivial⟩)
           | (dsimp only [isRunning, isStutter]; first | exact ⟨hRunB, isBool_of_ite ht2E.2.2.2.2.2.2.1⟩ | exact ⟨⟨hRunB, isBool_of_ite ht2E.2.2.2.2.2.2.1⟩, trivial⟩)
           | (dsimp only [isRunning, isStutter]; first | exact ⟨hRunB, isBool_of_ite ht2E.2.2.2.2.2.2.2.1⟩ | exact ⟨⟨hRunB, isBool_of_ite ht2E.2.2.2.2.2.2.2.1⟩, trivial⟩)
           | (dsimp only [isRunning, isStutter]; first | exact ⟨hRunB, isBool_of_ite ht2E.2.2.2.2.2.2.2.2.1⟩ | exact ⟨⟨hRunB, isBool_of_ite ht2E.2.2.2.2.2.2.2.2.1⟩, trivial⟩)
           | (dsimp only [isRunning, isStutter, ctrlIsUnknown]; first | exact ⟨hRunB, hUnkB⟩ | exact ⟨⟨hRunB, hUnkB⟩, trivial⟩)
           | (have hOH := lurkStep_sels_oneHot (H := H) (isStutter := isStutter) (isRunning := isRunning)
                hStB (by simp only [isRunning, Lin.eval_sub, Lin.eval_one])
                hValB (isBool_of_ite ht2E.1) (isBool_of_ite ht2E.2.1) (isBool_of_ite ht2E.2.2.1)
                (isBool_of_ite ht2E.2.2.2.1) (isBool_of_ite ht2E.2.2.2.2.1)
                (isBool_of_ite ht2E.2.2.2.2.2.1) (isBool_of_ite ht2E.2.2.2.2.2.2.1)
                (isBool_of_ite ht2E.2.2.2.2.2.2.2.1) (isBool_of_ite ht2E.2.2.2.2.2.2.2.2.1)
                hKB ht2E.2.2.2.2.2.2.2.2.2
                (eq_ite_and hs1E.1 (Eq.symm (by simp only [isRunning, isStutter, Lin.eval_sub, Lin.eval_add, Lin.eval_one])) rfl)
                (eq_ite_and hs1E.2.1 (Eq.symm (by simp only [isRunning, isStutter, Lin.eval_sub, Lin.eval_add, Lin.eval_one])) rfl)
                (eq_ite_and hs1E.2.2.1 (Eq.symm (by simp only [isRunning, isStutter, Lin.eval_sub, Lin.eval_add, Lin.eval_one])) rfl)
                (eq_ite_and hs1E.2.2.2.1 (Eq.symm (by simp only [isRunning, isStutter, Lin.eval_sub, Lin.eval_add, Lin.eval_one])) rfl)
                (eq_ite_and hs1E.2.2.2.2.1 (Eq.symm (by simp only [isRunning, isStutter, Lin.eval_sub, Lin.eval_add, Lin.eval_one])) rfl)
                (eq_ite_and hs1E.2.2.2.2.2 (Eq.symm (by simp only [isRunning, isStutter, Lin.eval_sub, Lin.eval_add, Lin.eval_one])) rfl)
                (eq_ite_and (by assumption : selLet.eval _ = _) rfl rfl) (eq_ite_and (by assumption : selIf.eval _ = _) rfl rfl)
                (eq_ite_and (by assumption : selUnop.eval _ = _) rfl rfl) (eq_ite_and (by assumption : selBinop.eval _ = _) rfl rfl)
                (eq_ite_and (by assumption : selUnknown.eval _ = _) rfl (by simp only [ctrlIsUnknown, Lin.eval_sub, Lin.eval_one]))
              simpa [assertOneHotStrictSpec, evalShape_listOf, evalShape_single, List.length_map] using hOH)
           | (have hOH := (by assumption : _ ∧ (List.map (Lin.eval _) [isStutter, s1.selVal, s1.selVar, s1.selLookup, s1.selLam, s1.selLetrec, s1.selApp, selLet, selIf, selUnop, selBinop, selUnknown]).sum = (1 : VestaFp) ∧ _)
              have hSels : LurkStepSels.Eval _ t1 t2 ⟨s1.selVal, s1.selVar, s1.selLookup, s1.selLam, s1.selLetrec, s1.selApp, selLet, selIf, selUnop, selBinop, selUnknown⟩ :=
                ⟨hs1E.1, hs1E.2.1, hs1E.2.2.1, hs1E.2.2.2.1, hs1E.2.2.2.2.1, hs1E.2.2.2.2.2,
                 eq_ite_and (by assumption : selLet.eval _ = _) (by simp only [isRunning, isStutter, Lin.eval_sub, Lin.eval_add, Lin.eval_one]) rfl,
                 eq_ite_and (by assumption : selIf.eval _ = _) (by simp only [isRunning, isStutter, Lin.eval_sub, Lin.eval_add, Lin.eval_one]) rfl,
                 eq_ite_and (by assumption : selUnop.eval _ = _) (by simp only [isRunning, isStutter, Lin.eval_sub, Lin.eval_add, Lin.eval_one]) rfl,
                 eq_ite_and (by assumption : selBinop.eval _ = _) (by simp only [isRunning, isStutter, Lin.eval_sub, Lin.eval_add, Lin.eval_one]) rfl,
                 eq_ite_and (by assumption : selUnknown.eval _ = _) (by simp only [isRunning, isStutter, Lin.eval_sub, Lin.eval_add, Lin.eval_one]) (by simp only [ctrlIsUnknown, Lin.eval_sub, Lin.eval_one]),
                 by have hs := hOH.2.1; simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, isStutter, Lin.eval_add] at hs; rw [← hs]; ring⟩
              first | exact ⟨hpre_in.1, ht1E, ht2E, hSels⟩ | exact ⟨ht1E, ht2E, hSels⟩))

private theorem lurkStepSels1_vmTriple (proj : H → Store) (zIn : Vector (Lin VestaFp) 6)
    (t1 : LurkStepT1) (t2 : LurkStepT2)
    (post : Vector (Lin VestaFp) 6 → VMMode H → Nat → Prop) (eposts : Std.WP.EStackEnd) :
    Std.WP.Triple (lurkStepSels1 proj zIn t1 t2)
      (fun mode n =>
        (match mode with
          | .sound env _ => t1.Eval env zIn ∧ t2.Eval env zIn t1
          | .complete h env => LurkStepCompletePre proj h env zIn ∧ t1.Eval env zIn ∧ t2.Eval env zIn t1
          | .causal b => AllWires.all (T := Vec 6) (Lin.wfBelow b n) zIn ∧ t1.isTerminal.wfBelow b n ∧ t1.isError.wfBelow b n ∧ t1.ctrlIsVal.wfBelow b n ∧ t2.Wf b n) ∧
        ∀ out m, n ≤ m → (match mode with
          | .sound env qs => LurkStepSoundPost env qs zIn out
          | .complete h env => LurkStepCompletePost proj h env zIn out
          | .causal b => AllWires.all (T := Vec 6) (Lin.wfBelow b m) out) → post out mode m)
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
           (try dsimp only [isRunning, isStutter]); destruct_wf; solve_wfBelow_vec hzIn)
        | (have hE := (by first | exact hpre_in | exact hpre_in.2 : t1.Eval _ zIn ∧ t2.Eval _ zIn t1)
           obtain ⟨ht1E, ht2E⟩ := hE
           have ⟨_, hRunB, hValB⟩ := lurkStepT1_bools ht1E
           first
           | (dsimp only [isRunning, isStutter]; first | exact ⟨hRunB, hValB⟩ | exact ⟨⟨hRunB, hValB⟩, trivial⟩)
           | (dsimp only [isRunning, isStutter]; first | exact ⟨hRunB, isBool_of_ite ht2E.1⟩ | exact ⟨⟨hRunB, isBool_of_ite ht2E.1⟩, trivial⟩)
           | (dsimp only [isRunning, isStutter]; first | exact ⟨hRunB, isBool_of_ite ht2E.2.1⟩ | exact ⟨⟨hRunB, isBool_of_ite ht2E.2.1⟩, trivial⟩)
           | (dsimp only [isRunning, isStutter]; first | exact ⟨hRunB, isBool_of_ite ht2E.2.2.1⟩ | exact ⟨⟨hRunB, isBool_of_ite ht2E.2.2.1⟩, trivial⟩)
           | (dsimp only [isRunning, isStutter]; first | exact ⟨hRunB, isBool_of_ite ht2E.2.2.2.1⟩ | exact ⟨⟨hRunB, isBool_of_ite ht2E.2.2.2.1⟩, trivial⟩)
           | (dsimp only [isRunning, isStutter]; first | exact ⟨hRunB, isBool_of_ite ht2E.2.2.2.2.1⟩ | exact ⟨⟨hRunB, isBool_of_ite ht2E.2.2.2.2.1⟩, trivial⟩)
           | (have hS1 : LurkStepSels1.Eval _ t1 t2 ⟨selVal, selVar, selLookup, selLam, selLetrec, selApp⟩ :=
                ⟨by simpa only [isRunning, isStutter, Lin.eval_sub, Lin.eval_add, Lin.eval_one] using (by assumption : selVal.eval _ = _),
                 by simpa only [isRunning, isStutter, Lin.eval_sub, Lin.eval_add, Lin.eval_one] using (by assumption : selVar.eval _ = _),
                 by simpa only [isRunning, isStutter, Lin.eval_sub, Lin.eval_add, Lin.eval_one] using (by assumption : selLookup.eval _ = _),
                 by simpa only [isRunning, isStutter, Lin.eval_sub, Lin.eval_add, Lin.eval_one] using (by assumption : selLam.eval _ = _),
                 by simpa only [isRunning, isStutter, Lin.eval_sub, Lin.eval_add, Lin.eval_one] using (by assumption : selLetrec.eval _ = _),
                 by simpa only [isRunning, isStutter, Lin.eval_sub, Lin.eval_add, Lin.eval_one] using (by assumption : selApp.eval _ = _)⟩
              first | exact ⟨hpre_in.1, ht1E, ht2E, hS1⟩ | exact ⟨ht1E, ht2E, hS1⟩))

private theorem lurkStepTags2_vmTriple (proj : H → Store) (zIn : Vector (Lin VestaFp) 6)
    (t1 : LurkStepT1) (post : Vector (Lin VestaFp) 6 → VMMode H → Nat → Prop) (eposts : Std.WP.EStackEnd) :
    Std.WP.Triple (lurkStepTags2 proj zIn t1)
      (fun mode n =>
        (match mode with
          | .sound env _ => t1.Eval env zIn
          | .complete h env => LurkStepCompletePre proj h env zIn ∧ t1.Eval env zIn
          | .causal b => AllWires.all (T := Vec 6) (Lin.wfBelow b n) zIn ∧ t1.isTerminal.wfBelow b n ∧ t1.isError.wfBelow b n ∧ t1.ctrlIsVal.wfBelow b n) ∧
        ∀ out m, n ≤ m → (match mode with
          | .sound env qs => LurkStepSoundPost env qs zIn out
          | .complete h env => LurkStepCompletePost proj h env zIn out
          | .causal b => AllWires.all (T := Vec 6) (Lin.wfBelow b m) out) → post out mode m)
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
           obtain ⟨hzIn, hrest⟩ := hCw; have hz0 := hzIn 0 (by omega)
           (try dsimp only [ctrl]); destruct_wf; solve_wfBelow_vec hzIn)
        | exact ⟨trivial, trivial⟩
        | (have hT2 : LurkStepT2.Eval _ zIn t1 ⟨ctrlIsVar, ctrlIsLookup, ctrlIsLam, ctrlIsLetrec, ctrlIsApp, ctrlIsLet, ctrlIsIf, ctrlIsUnop, ctrlIsBinop, knownCtrl⟩ :=
             ⟨by simpa [ctrl, Lin.eval_const] using (by assumption : ctrlIsVar.eval _ = _),
              by simpa [ctrl, Lin.eval_const] using (by assumption : ctrlIsLookup.eval _ = _),
              by simpa [ctrl, Lin.eval_const] using (by assumption : ctrlIsLam.eval _ = _),
              by simpa [ctrl, Lin.eval_const] using (by assumption : ctrlIsLetrec.eval _ = _),
              by simpa [ctrl, Lin.eval_const] using (by assumption : ctrlIsApp.eval _ = _),
              by simpa [ctrl, Lin.eval_const] using (by assumption : ctrlIsLet.eval _ = _),
              by simpa [ctrl, Lin.eval_const] using (by assumption : ctrlIsIf.eval _ = _),
              by simpa [ctrl, Lin.eval_const] using (by assumption : ctrlIsUnop.eval _ = _),
              by simpa [ctrl, Lin.eval_const] using (by assumption : ctrlIsBinop.eval _ = _),
              by simpa [Lin.eval_add] using (by assumption : knownCtrl.eval _ = _)⟩
           first | exact ⟨hpre_in.1, hpre_in.2, hT2⟩ | exact ⟨hpre_in, hT2⟩)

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
          | .complete h env => LurkStepCompletePre proj h env zIn ∧ LurkStepT1aEval env zIn isTerminal isError cNil cCons cSym
          | .causal b => AllWires.all (T := Vec 6) (Lin.wfBelow b n) zIn ∧ isTerminal.wfBelow b n ∧ isError.wfBelow b n ∧ cNil.wfBelow b n ∧ cCons.wfBelow b n ∧ cSym.wfBelow b n) ∧
        ∀ out m, n ≤ m → (match mode with
          | .sound env qs => LurkStepSoundPost env qs zIn out
          | .complete h env => LurkStepCompletePost proj h env zIn out
          | .causal b => AllWires.all (T := Vec 6) (Lin.wfBelow b m) out) → post out mode m)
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
           obtain ⟨hzIn, hrest⟩ := hCw; have hz0 := hzIn 0 (by omega)
           (try dsimp only [ctrl]); destruct_wf; solve_wfBelow_vec hzIn)
        | exact ⟨trivial, trivial⟩
        | (have hT1a := (by first | exact hpre_in | exact hpre_in.2 : LurkStepT1aEval _ zIn isTerminal isError cNil cCons cSym)
           obtain ⟨hT, hE, hN, hCo, hSy⟩ := hT1a
           have hT1 : LurkStepT1.Eval _ zIn ⟨isTerminal, isError, cNil, cCons, cSym, cNum, cU64, cComm, cClos, cRecClos, ctrlIsVal⟩ :=
             ⟨hT, hE, hN, hCo, hSy,
              by simpa [ctrl, Lin.eval_const] using (by assumption : cNum.eval _ = _),
              by simpa [ctrl, Lin.eval_const] using (by assumption : cU64.eval _ = _),
              by simpa [ctrl, Lin.eval_const] using (by assumption : cComm.eval _ = _),
              by simpa [ctrl, Lin.eval_const] using (by assumption : cClos.eval _ = _),
              by simpa [ctrl, Lin.eval_const] using (by assumption : cRecClos.eval _ = _),
              by simpa [Lin.eval_add] using (by assumption : ctrlIsVal.eval _ = _)⟩
           first | exact ⟨hpre_in.1, hT1⟩ | exact hT1)

private theorem lurkStepTags1_vmTriple (proj : H → Store) (zIn : Vector (Lin VestaFp) 6)
    (post : Vector (Lin VestaFp) 6 → VMMode H → Nat → Prop) (eposts : Std.WP.EStackEnd) :
    Std.WP.Triple (lurkStepTags1 proj zIn)
      (fun mode n =>
        (match mode with
          | .sound _ _ => True
          | .complete h env => LurkStepCompletePre proj h env zIn
          | .causal b => AllWires.all (T := Vec 6) (Lin.wfBelow b n) zIn) ∧
        ∀ out m, n ≤ m → (match mode with
          | .sound env qs => LurkStepSoundPost env qs zIn out
          | .complete h env => LurkStepCompletePost proj h env zIn out
          | .causal b => AllWires.all (T := Vec 6) (Lin.wfBelow b m) out) → post out mode m)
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
           have hz0 := hzIn 0 (by omega); have hz4 := hzIn 4 (by omega)
           (try dsimp only [ctrl, cont]); solve_wfBelow_vec hzIn)
        | exact ⟨trivial, trivial⟩
        | (have hT1a : LurkStepT1aEval _ zIn isTerminal isError cNil cCons _ :=
             ⟨eq_ite_const (by assumption : isTerminal.eval _ = _), eq_ite_const (by assumption : isError.eval _ = _),
              eq_ite_const (by assumption : cNil.eval _ = _), eq_ite_const (by assumption : cCons.eval _ = _), eq_ite_const (by assumption)⟩
           first | exact ⟨hpre_in, hT1a⟩ | exact hT1a)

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
        ∀ out m, n ≤ m → (match mode with
          | .sound env qs => LurkStepSoundPost env qs zIn out
          | .complete h env => LurkStepCompletePost proj h env zIn out
          | .causal b => AllWires.all (T := Vec 6) (Lin.wfBelow b m) out) → post out mode m)
      post eposts := by
  rw [lurkStepBody_eq_split]
  sym =>
    vcgen [lurkStepTags1_vmTriple proj zIn]
    all_goals tactic =>
      split_vmmode
      all_goals
        have hA := (by assumption : _ ∧ ∀ out m, _ ≤ m → _ → post out _ m)
        first | exact hA.1 | (apply hA.2 _ _ (by omega); assumption)

end VMWP

theorem lurkStepBody_sound_queries (proj : H → Store) (co : Lang.CommOracle)
    (hCoWF : CommOracle.WellFormed co) (n : Nat) (env : Env VestaFp) (zIn : Vector (Lin VestaFp) 6)
    (st : Lang.State) (hwf : State.WellFormed st) (hss : State.ShortSyms st)
    (hzIn : evalShape (In := Vec 6) env zIn = Lang.encodeState st)
    (hc : ConstraintsHold env ((lurkStepBody proj zIn).ops n)) :
    HasLane1Collision (lurkStepQueries proj co st n env zIn) ∨
      (∃ co' : Lang.CommOracle, LurkProofs.Lang.OracleExtends co co' ∧ CommOracle.WellFormed co' ∧
        ∃ st' : Lang.State, State.WellFormed st' ∧ State.ShortSyms st' ∧ Lang.CEK.step? co' st = some st' ∧
          evalShape (In := Vec 6) env ((lurkStepBody proj zIn).output n) = Lang.encodeState st') ∨
      StepOpensOpaqueCompound co st := by
  let qs := lurkStepQueries proj co st n env zIn
  have ht := (VMWP.lurkStepBody_vmTriple proj zIn
    (fun out mode _ => match mode with | .sound env' qs' => LurkStepSoundPost env' qs' zIn out | _ => True) Std.WP.EStackEnd.mk).1 (.sound env qs) n
  rw [VMWP.wp_vm_eq] at ht
  exact (ht ⟨trivial, fun _ _ _ hp => hp⟩ hc (fun _ hq => List.mem_append_right _ hq)).2 co hCoWF st hwf hss hzIn
    (fun _ hq => List.mem_append_left _ (List.mem_append_left _ hq)) (fun _ hq => List.mem_append_left _ (List.mem_append_right _ hq))

theorem lurkStepBody_sound (proj : H → Store) (co : Lang.CommOracle) :
    (lurkStepBodySpec (H := H) proj co).Sound (lurkStepBody proj) := fun n env zIn _ hc => ⟨H, proj, n, zIn, env, rfl, hc, rfl⟩

theorem lurkStepBodyRel_errorState_unique {zOut : Vector VestaFp 6}
    (h : LurkStepBodyRel (Lang.encodeState Lang.State.errorState) zOut) : zOut = Lang.encodeState Lang.State.errorState := by
  obtain ⟨H', proj', n, zIn, env, hzIn, hc, hzOut⟩ := h; subst hzOut
  have h4 : zIn[4].eval env = Tag.error := by simpa [evalShape_vecOf, evalShape_single, Lang.encodeState, Lang.State.errorState, Lang.encodeCont, errorContPtr] using congrArg (fun v : Vector VestaFp 6 => v[4]) hzIn
  have ht := (VMWP.lurkStepBody_vmTriple proj' zIn (fun out mode _ => match mode with | .sound env' qs' => LurkStepSoundPost env' qs' zIn out | _ => True) Std.WP.EStackEnd.mk).1
    (.sound env (circuitPoseidonQueries env ((lurkStepBody proj' zIn).ops n))) n
  rw [VMWP.wp_vm_eq] at ht; exact ((ht ⟨trivial, fun _ _ _ hp => hp⟩ hc (querySub_refl _)).1 (Or.inr h4)).trans hzIn

theorem not_lurkStepBodyRel_error_to_nil :
    ¬ LurkStepBodyRel (Lang.encodeState Lang.State.errorState) (Lang.encodeState (Lang.State.init (.val .nil))) := fun h =>
  (tag_ne_of_toNat_ne (by simp) : Tag.outermost ≠ Tag.error)
    (by simpa [Lang.encodeState, Lang.State.init, Lang.State.errorState, Lang.encodeCont, outermostPtr, errorContPtr] using congrArg (fun v : Vector VestaFp 6 => v[4]) (lurkStepBodyRel_errorState_unique h))

theorem lurkStepBody_complete_exact (proj : H → Store) (co : Lang.CommOracle) (hCoWF : CommOracle.WellFormed co)
    (n : Nat) (h : H) (env : Env VestaFp) (zIn : Vector (Lin VestaFp) 6)
    (st : Lang.State) (hwf : State.WellFormed st) (hss : State.ShortSyms st)
    (hzIn : evalShape (In := Vec 6) env zIn = Lang.encodeState st) (hready : StepStoreReady (proj h) co st)
    (hh : Honest h env n ((lurkStepBody proj zIn).ops n)) :
    ConstraintsHold env ((lurkStepBody proj zIn).ops n) ∧
      (HasLane1Collision (eqStepQueries st) ∨ ∃ st' : Lang.State, State.WellFormed st' ∧ State.ShortSyms st' ∧
        Lang.CEK.step? co st = some st' ∧ evalShape (In := Vec 6) env ((lurkStepBody proj zIn).output n) = Lang.encodeState st') := by
  have ht := (VMWP.lurkStepBody_vmTriple proj zIn (fun out mode _ => match mode with | .complete h' env' => LurkStepCompletePost proj h' env' zIn out | _ => True) Std.WP.EStackEnd.mk).1 (.complete h env) n
  rw [VMWP.wp_vm_eq] at ht; obtain ⟨hc, hpost⟩ := ht ⟨⟨co, st, hCoWF, hwf, hss, hzIn, hready⟩, fun _ _ _ hp => hp⟩ hh
  exact ⟨hc, hpost co st hCoWF hwf hss hzIn hready⟩

theorem lurkStepBody_complete (proj : H → Store) (co : Lang.CommOracle) (hCoWF : CommOracle.WellFormed co) :
    (lurkStepBodySpec (H := H) proj co).Complete (lurkStepBody proj) := fun n h env zIn _ ⟨st, hwf, hss, hzIn, hready⟩ hh =>
  (lurkStepBody_complete_exact proj co hCoWF n h env zIn st hwf hss hzIn hready hh).1

theorem lurkStepBody_implements (proj : H → Store) (co : Lang.CommOracle) (hCoWF : CommOracle.WellFormed co) :
    (lurkStepBodySpec (H := H) proj co).Implements (lurkStepBody proj) :=
  ⟨lurkStepBody_sound proj co, lurkStepBody_complete proj co hCoWF⟩

theorem lurkStepBody_causal (proj : H → Store) :
    GadgetCausal (F := VestaFp) (H := H) (In := Vec 6) (Out := Vec 6) (lurkStepBody proj) := by
  intro n zIn hzIn
  have ht := (VMWP.lurkStepBody_vmTriple proj zIn (fun out mode m => match mode with | .causal b => AllWires.all (T := Vec 6) (Lin.wfBelow b m) out | _ => True) Std.WP.EStackEnd.mk).1 (.causal false) n
  rw [VMWP.wp_vm_eq] at ht; obtain ⟨hc, hout⟩ := ht ⟨LawfulShape.all_wfBelow_false_iff.mpr hzIn, fun _ _ _ hp => hp⟩
  exact ⟨hc, LawfulShape.all_wfBelow_false_iff.mp hout⟩

theorem lurkStepBody_verified (proj : H → Store) (co : Lang.CommOracle) (hCoWF : CommOracle.WellFormed co) :
    (lurkStepBodySpec (H := H) proj co).Verified (lurkStepBody proj) :=
  ⟨lurkStepBody_implements proj co hCoWF, lurkStepBody_causal proj⟩


end LurkStepBody

/-! ## Section 4: Compiled `R1CS.isSat` End-to-End Theorems & Multi-Step `BigStep` Bridge -/

section CompiledAndBigStep

theorem encodePub_vec6 (v : Vector VestaFp 6) : PubShape.encodePub (T := Vec 6) v = v.toArray := by
  have hsz : (PubShape.encodePub (T := Vec 6) v).size = 6 := LawfulPubShape.encodePub_size (T := Vec 6) v
  apply Array.ext
  · simp [hsz]
  · intro i hi1 hi2; have hi6 : i < 6 := by omega
    have hget := congrArg (fun w : Vector VestaFp 6 => w[i]'hi6) (LawfulPubShape.decodePub_encodePub (T := Vec 6) v)
    simp only [decodePub_vecOf, decodePub_single, pubWidth_single, Vector.getElem_ofFn, Nat.zero_add, Nat.mul_one, Array.getD, hi1, ↓reduceDIte] at hget; exact hget

variable {H : Type}

theorem not_stepOpensOpaqueCompound_of_step? {co : Lang.CommOracle} {st st' : Lang.State}
    (hstep : Lang.CEK.step? co st = some st') : ¬ StepOpensOpaqueCompound co st := by
  intro hop; rcases st with ⟨ctrl, sEnv, k⟩
  cases ctrl with
  | lookup _ => exact hop
  | expr e => cases e with
    | val v => cases k with
      | unop op k' => cases op <;> cases v <;> simp only [StepOpensOpaqueCompound, UncoveredOpaqueOpening] at hop <;> (simp only [Lang.CEK.step?, Lang.evalOp1, hop.1] at hstep; cases hstep)
      | _ => simp only [StepOpensOpaqueCompound] at hop
    | _ => simp only [StepOpensOpaqueCompound] at hop

theorem not_stepOpensOpaqueCompound_of_storeReady {store : Store} {co : Lang.CommOracle} {st : Lang.State}
    (hready : StepStoreReady store co st) : ¬ StepOpensOpaqueCompound co st := by
  intro hop; rcases st with ⟨ctrl, sEnv, k⟩
  cases ctrl with
  | lookup _ => exact hop
  | expr e => cases e with
    | val v => cases k with
      | unop op k' =>
        simp only [StepStoreReady, reduceCtorEq, or_self, ↓reduceIte, ValContStoreReady] at hready
        cases op with
        | open_ => cases v with
          | comm d => obtain ⟨_, _, hco, _⟩ := hready.2.2 (Or.inl rfl) d (Or.inl rfl); simp only [StepOpensOpaqueCompound, UncoveredOpaqueOpening, hco] at hop; cases hop.1
          | num d => obtain ⟨_, _, hco, _⟩ := hready.2.2 (Or.inl rfl) d (Or.inr rfl); simp only [StepOpensOpaqueCompound, UncoveredOpaqueOpening, hco] at hop; cases hop.1
          | _ => simp only [StepOpensOpaqueCompound] at hop
        | secret => cases v with
          | comm d => obtain ⟨_, _, hco, _⟩ := hready.2.2 (Or.inr rfl) d (Or.inl rfl); simp only [StepOpensOpaqueCompound, UncoveredOpaqueOpening, hco] at hop; cases hop.1
          | num d => obtain ⟨_, _, hco, _⟩ := hready.2.2 (Or.inr rfl) d (Or.inr rfl); simp only [StepOpensOpaqueCompound, UncoveredOpaqueOpening, hco] at hop; cases hop.1
          | _ => simp only [StepOpensOpaqueCompound] at hop
        | _ => simp only [StepOpensOpaqueCompound] at hop
      | _ => simp only [StepOpensOpaqueCompound] at hop
    | _ => simp only [StepOpensOpaqueCompound] at hop

theorem cek_step?_of_extends_of_storeReady {store : Store} {co co' : Lang.CommOracle} {st st' : Lang.State}
    (hready : StepStoreReady store co st) (hext : LurkProofs.Lang.OracleExtends co co')
    (hstep : Lang.CEK.step? co' st = some st') : Lang.CEK.step? co st = some st' := by
  rcases st with ⟨ctrl, sEnv, k⟩
  cases k with
  | terminal | error => exact hstep
  | unop op k' => cases ctrl with
    | lookup _ => exact hstep
    | expr e => cases e with
      | val v =>
        simp only [StepStoreReady, reduceCtorEq, or_self, ↓reduceIte, ValContStoreReady] at hready; simp only [Lang.CEK.step?] at hstep ⊢
        cases op with
        | open_ => cases v with
          | comm d => obtain ⟨s, v', hco, _⟩ := hready.2.2 (Or.inl rfl) d (Or.inl rfl); simpa [Lang.evalOp1, hco, hext d (s, v') hco] using hstep
          | num d => obtain ⟨s, v', hco, _⟩ := hready.2.2 (Or.inl rfl) d (Or.inr rfl); simpa [Lang.evalOp1, hco, hext d (s, v') hco] using hstep
          | _ => exact hstep
        | secret => cases v with
          | comm d => obtain ⟨s, v', hco, _⟩ := hready.2.2 (Or.inr rfl) d (Or.inl rfl); simpa [Lang.evalOp1, hco, hext d (s, v') hco] using hstep
          | num d => obtain ⟨s, v', hco, _⟩ := hready.2.2 (Or.inr rfl) d (Or.inr rfl); simpa [Lang.evalOp1, hco, hext d (s, v') hco] using hstep
          | _ => exact hstep
        | _ => exact hstep
      | _ => exact hstep
  | func fnVal k' => cases ctrl with | lookup _ => exact hstep | expr e => cases e with | val _ => cases fnVal <;> simpa only [Lang.CEK.step?] using hstep | _ => simpa only [Lang.CEK.step?] using hstep
  | _ => cases ctrl with | lookup _ => simpa only [Lang.CEK.step?] using hstep | expr e => cases e <;> simpa only [Lang.CEK.step?] using hstep

theorem encodeState_eq_errorState {st : Lang.State}
    (h : Lang.encodeState st = Lang.encodeState Lang.State.errorState) : st = Lang.State.errorState := by
  have hcontEq : Lang.encodeCont st.cont = ⟨Tag.error, 0⟩ := by
    have h4 := congrArg (fun v : Vector VestaFp 6 => v[4]) h; have h5 := congrArg (fun v : Vector VestaFp 6 => v[5]) h
    cases hk : Lang.encodeCont st.cont; simp only [Lang.encodeState, Lang.State.errorState, Lang.encodeCont, errorContPtr, hk] at h4 h5; congr
  have henvEq : Lang.encodeEnv st.env = ⟨Tag.envEmpty, 0⟩ := by
    have h2 := congrArg (fun v : Vector VestaFp 6 => v[2]) h; have h3 := congrArg (fun v : Vector VestaFp 6 => v[3]) h
    cases he : Lang.encodeEnv st.env; simp only [Lang.encodeState, Lang.State.errorState, Lang.encodeEnv, envEmptyPtr, he] at h2 h3; congr
  have hctrlTag : (Lang.encodeControl st.control).tag = Tag.nil := by
    simpa [Lang.encodeState, Lang.State.errorState, Lang.encodeControl, Lang.encodeExpr, Lang.encodeVal, nilPtr] using congrArg (fun v : Vector VestaFp 6 => v[0]) h
  have hctrlNil : st.control = .expr (.val .nil) := by
    cases hc : st.control with
    | lookup _ => rw [hc] at hctrlTag; exact absurd hctrlTag (tag_ne_of_toNat_ne (by simp [Lang.encodeControl]))
    | expr e => rw [hc] at hctrlTag; cases e with
      | val v => have hv := (val_tag_eq_nil_iff v).mp hctrlTag; subst hv; rfl
      | _ => exact absurd hctrlTag (tag_ne_of_toNat_ne (by simp [Lang.encodeControl, Lang.encodeExpr]))
  have hkErr := (encodeCont_eq_error hcontEq).1; have henvNil := (encodeEnv_eq_empty henvEq).1
  cases st; simp only at hctrlNil henvNil hkErr; subst hctrlNil henvNil hkErr; rfl

/-- **Theorem 1 — Single-Step Soundness without `CommOracleCoversStep` (`AUD-26`, `AUD-27`)**. -/
theorem lurkStep_compile_sound (proj : H → Store) (co : Lang.CommOracle)
    (hCoWF : CommOracle.WellFormed co) {c : Compiled VestaFp H}
    (hcomp : compileWithPubShape (In := Vec 6) (lurkStepBody proj) = .ok c)
    {st : Lang.State} (hwf : State.WellFormed st) (hss : State.ShortSyms st)
    {aux : Array VestaFp} (haux : aux.size = c.shape.numAux)
    (hsat : c.shape.isSat (R1CS.assemble aux (Lang.encodeState st).toArray) = true) :
    HasLane1Collision (lurkStepQueries proj co st 0 (Env.ofArrays (Lang.encodeState st).toArray aux) (PubShape.pubWires (T := Vec 6) 0)) ∨
      (∃ co' : Lang.CommOracle, LurkProofs.Lang.OracleExtends co co' ∧ CommOracle.WellFormed co' ∧
        ∃ st' : Lang.State, State.WellFormed st' ∧ State.ShortSyms st' ∧ Lang.CEK.step? co' st = some st' ∧
          evalShape (In := Vec 6) (Env.ofArrays (Lang.encodeState st).toArray aux)
            ((lurkStepBody proj (PubShape.pubWires (T := Vec 6) 0)).output 0) = Lang.encodeState st') ∨
      StepOpensOpaqueCompound co st :=
  lurkStepBody_sound_queries proj co hCoWF 0 (Env.ofArrays (Lang.encodeState st).toArray aux) (PubShape.pubWires (T := Vec 6) 0) st hwf hss
    (by rw [← encodePub_vec6]; exact LawfulPubShape.evalShape_pubWires_encodePub (T := Vec 6) (Lang.encodeState st) aux)
    ((compileOps_isSat_iff_constraintsHold hcomp haux (by simp)).mp hsat)

/-- **Theorem 2 — Single-Step Completeness (`R10`, `AUD-27`)**. -/
theorem lurkStep_compile_complete (proj : H → Store) (co : Lang.CommOracle)
    (hCoWF : CommOracle.WellFormed co) {c : Compiled VestaFp H}
    (hcomp : compileWithPubShape (In := Vec 6) (lurkStepBody proj) = .ok c)
    {h : H} {st st' : Lang.State} (hwf : State.WellFormed st) (hss : State.ShortSyms st)
    (hready : StepStoreReady (proj h) co st) (hstep : Lang.CEK.step? co st = some st') :
    c.isSat h (Lang.encodeState st).toArray = true ∧
      (HasLane1Collision (eqStepQueries st) ∨
        evalShape (In := Vec 6) (Env.ofArrays (Lang.encodeState st).toArray (c.witgen h (Lang.encodeState st).toArray))
          ((lurkStepBody proj (PubShape.pubWires (T := Vec 6) 0)).output 0) = Lang.encodeState st') := by
  have hcausal : OpsCausal 0 ((lurkStepBody proj (PubShape.pubWires (T := Vec 6) 0)).ops 0) :=
    (lurkStepBody_causal proj 0 (PubShape.pubWires (T := Vec 6) 0) (LawfulPubShape.pubWires_auxBelow (T := Vec 6) 0)).1
  obtain ⟨hc, hres⟩ := lurkStepBody_complete_exact proj co hCoWF 0 h
    (Env.ofArrays (Lang.encodeState st).toArray (c.witgen h (Lang.encodeState st).toArray))
    (PubShape.pubWires (T := Vec 6) 0) st hwf hss
    (by rw [← encodePub_vec6]; exact LawfulPubShape.evalShape_pubWires_encodePub (T := Vec 6) (Lang.encodeState st) _)
    hready (compileOps_witgen_honest hcomp hcausal h (Lang.encodeState st).toArray)
  refine ⟨(compileOps_isSat_iff_constraintsHold hcomp (compileOps_witgen_size hcomp h (Lang.encodeState st).toArray) (by simp)).mpr hc, ?_⟩
  rcases hres with hcol | ⟨_, _, _, hstep'', hout⟩
  · exact Or.inl hcol
  · rw [hstep] at hstep''; cases hstep''; exact Or.inr hout

/-- **Multi-Step CEK Soundness Lemma without `CommOracleCoversStep` (`AUD-26`, `AUD-27`)**. -/
theorem lurkStep_multistep_cek (proj : H → Store) {c : Compiled VestaFp H}
    (hcomp : compileWithPubShape (In := Vec 6) (lurkStepBody proj) = .ok c) :
    ∀ (N : Nat) (co : Lang.CommOracle), CommOracle.WellFormed co →
      ∀ (st0 : Lang.State) (z : Fin (N + 1) → Vector VestaFp 6) (aux : Fin N → Array VestaFp),
        State.WellFormed st0 → State.ShortSyms st0 → z 0 = Lang.encodeState st0 →
        (∀ i : Fin N, (aux i).size = c.shape.numAux) →
        (∀ i : Fin N, c.shape.isSat (R1CS.assemble (aux i) (z i.castSucc).toArray) = true) →
        (∀ i : Fin N, z i.succ = evalShape (In := Vec 6) (Env.ofArrays (z i.castSucc).toArray (aux i))
            ((lurkStepBody proj (PubShape.pubWires (T := Vec 6) 0)).output 0)) →
        (∃ co' : Lang.CommOracle, LurkProofs.Lang.OracleExtends co co' ∧ CommOracle.WellFormed co' ∧
          ∃ (k : Fin N) (stK : Lang.State), State.WellFormed stK ∧ State.ShortSyms stK ∧
            Lang.CEK.Steps co' k.val st0 stK ∧ z k.castSucc = Lang.encodeState stK ∧
            HasLane1Collision (lurkStepQueries proj co' stK 0 (Env.ofArrays (z k.castSucc).toArray (aux k)) (PubShape.pubWires (T := Vec 6) 0))) ∨
          (∃ co' : Lang.CommOracle, LurkProofs.Lang.OracleExtends co co' ∧ CommOracle.WellFormed co' ∧
            ∃ stN, State.WellFormed stN ∧ State.ShortSyms stN ∧ Lang.CEK.Steps co' N st0 stN ∧ z (Fin.last N) = Lang.encodeState stN) ∨
          (∃ co' : Lang.CommOracle, LurkProofs.Lang.OracleExtends co co' ∧ CommOracle.WellFormed co' ∧
            ∃ k < N, ∃ stK, State.WellFormed stK ∧ State.ShortSyms stK ∧ Lang.CEK.Steps co' k st0 stK ∧ StepOpensOpaqueCompound co' stK)
  | 0, co, hCoWF, st0, z, _, hwf0, hss0, hz0, _, _, _ => Or.inr (Or.inl ⟨co, LurkProofs.Lang.OracleExtends.refl co, hCoWF, st0, hwf0, hss0, Lang.CEK.Steps.refl st0, hz0⟩)
  | N + 1, co, hCoWF, st0, z, aux, hwf0, hss0, hz0, haux, hsat, hnext => by
      rcases lurkStep_compile_sound proj co hCoWF hcomp hwf0 hss0 (haux 0) (by rw [← hz0]; exact hsat 0) with
        hcol | ⟨co1, hext01, hCoWF1, st1, hwf1, hss1, hstep1, hout1⟩ | hopaque0
      · exact Or.inl ⟨co, LurkProofs.Lang.OracleExtends.refl co, hCoWF, 0, st0, hwf0, hss0, Lang.CEK.Steps.refl st0, hz0, by rwa [Fin.castSucc_zero, hz0]⟩
      · have hz1 : z ⟨1, by omega⟩ = Lang.encodeState st1 := by have hn := hnext 0; simp only [Fin.succ_zero_eq_one, Fin.castSucc_zero, hz0] at hn; exact hn.trans hout1
        rcases lurkStep_multistep_cek proj hcomp N co1 hCoWF1 st1 (fun j => z j.succ) (fun j => aux j.succ) hwf1 hss1 hz1
            (fun i => haux i.succ) (fun i => by simpa [Fin.castSucc_succ] using hsat i.succ) (fun i => by simpa [Fin.castSucc_succ] using hnext i.succ) with
          ⟨co2, hext12, hCoWF2, k, stK, hwfK, hssK, hstepsK, hzK, hcolK⟩ | ⟨co2, hext12, hCoWF2, stN, hwfN, hssN, hsteps, hzN⟩ | ⟨co2, hext12, hCoWF2, k, hk, stK, hwfK, hssK, hstepsK, hopaqueK⟩
        · exact Or.inl ⟨co2, LurkProofs.Lang.OracleExtends.trans hext01 hext12, hCoWF2, k.succ, stK, hwfK, hssK,
            Lang.CEK.Steps.step (LurkProofs.Lang.CEK.step?_mono hext12 hstep1) hstepsK, by simpa [Fin.castSucc_succ] using hzK, by simpa [Fin.castSucc_succ] using hcolK⟩
        · exact Or.inr (Or.inl ⟨co2, LurkProofs.Lang.OracleExtends.trans hext01 hext12, hCoWF2, stN, hwfN, hssN,
            Lang.CEK.Steps.step (LurkProofs.Lang.CEK.step?_mono hext12 hstep1) hsteps, by simpa [Fin.succ_last] using hzN⟩)
        · exact Or.inr (Or.inr ⟨co2, LurkProofs.Lang.OracleExtends.trans hext01 hext12, hCoWF2, k + 1, Nat.succ_lt_succ hk, stK, hwfK, hssK,
            Lang.CEK.Steps.step (LurkProofs.Lang.CEK.step?_mono hext12 hstep1) hstepsK, hopaqueK⟩)
      · exact Or.inr (Or.inr ⟨co, LurkProofs.Lang.OracleExtends.refl co, hCoWF, 0, Nat.zero_lt_succ N, st0, hwf0, hss0, Lang.CEK.Steps.refl st0, hopaque0⟩)

private theorem cek_steps_terminal_val_of_vec {co' : Lang.CommOracle} {K : Nat} {e : Lang.Expr} {stN : Lang.State} {vPtr : Ptr VestaFp}
    (hwfN : State.WellFormed stN) (hssN : State.ShortSyms stN) (hsteps : Lang.CEK.Steps co' K (Lang.State.init e) stN)
    (heqVec : Lang.encodeState stN = #v[vPtr.tag, vPtr.hash, Tag.envEmpty, 0, Tag.terminal, 0]) :
    ∃ v : Lang.Val, Lang.Val.WellFormed v ∧ Val.ShortSyms v ∧ LurkProofs.Lang.BigStep co' [] e (.val v) ∧ vPtr = Lang.encodeVal v := by
  have hkTerm : stN.cont = .terminal := (encodeCont_eq_terminal (by
    have h4 := congrArg (fun v : Vector VestaFp 6 => v[4]) heqVec; have h5 := congrArg (fun v : Vector VestaFp 6 => v[5]) heqVec
    cases hk : Lang.encodeCont stN.cont; simp only [Lang.encodeState, hk] at h4 h5; congr)).1
  have henvNil : stN.env = [] := (encodeEnv_eq_empty (by
    have h2 := congrArg (fun v : Vector VestaFp 6 => v[2]) heqVec; have h3 := congrArg (fun v : Vector VestaFp 6 => v[3]) heqVec
    cases he : Lang.encodeEnv stN.env; simp only [Lang.encodeState, he] at h2 h3; congr)).1
  obtain ⟨v, hvCtrl⟩ := LurkProofs.Lang.cek_steps_terminal_has_val (s1 := Lang.State.init e) (Or.inr (Or.inr trivial)) (fun h => by cases h) hsteps hkTerm
  have hstN_eq : stN = ⟨.expr (.val v), [], .terminal⟩ := by cases stN; simp only at hvCtrl henvNil hkTerm; subst hvCtrl henvNil hkTerm; rfl
  subst hstN_eq
  exact ⟨v, hwfN.1, hssN.1, LurkProofs.Lang.BigStep.ofCEK_val hsteps, by
    have h0 := congrArg (fun w : Vector VestaFp 6 => w[0]) heqVec; have h1 := congrArg (fun w : Vector VestaFp 6 => w[1]) heqVec
    cases vPtr; cases hv' : Lang.encodeVal v; simp only [Lang.encodeState, Lang.encodeControl, Lang.encodeExpr, hv'] at h0 h1; congr <;> exact Eq.symm (by assumption)⟩

/-- **Theorem 3a — Multi-Step `BigStep` Bridge (Terminating Value, `AUD-26`, `AUD-27`)**. -/
theorem lurkStep_multistep_bigStep_val (proj : H → Store) (co : Lang.CommOracle) (hCoWF : CommOracle.WellFormed co)
    {c : Compiled VestaFp H} (hcomp : compileWithPubShape (In := Vec 6) (lurkStepBody proj) = .ok c)
    {N : Nat} {e : Lang.Expr} {vPtr : Ptr VestaFp} (hwf : Lang.Expr.WellFormed e) (hss : Expr.ShortSyms e)
    (z : Fin (N + 1) → Vector VestaFp 6) (aux : Fin N → Array VestaFp)
    (hz0 : z 0 = Lang.encodeState (Lang.State.init e))
    (hzEnd : z (Fin.last N) = #v[vPtr.tag, vPtr.hash, Tag.envEmpty, 0, Tag.terminal, 0])
    (haux : ∀ i : Fin N, (aux i).size = c.shape.numAux)
    (hsat : ∀ i : Fin N, c.shape.isSat (R1CS.assemble (aux i) (z i.castSucc).toArray) = true)
    (hnext : ∀ i : Fin N, z i.succ = evalShape (In := Vec 6) (Env.ofArrays (z i.castSucc).toArray (aux i))
        ((lurkStepBody proj (PubShape.pubWires (T := Vec 6) 0)).output 0)) :
    (∃ co' : Lang.CommOracle, LurkProofs.Lang.OracleExtends co co' ∧ CommOracle.WellFormed co' ∧
      ∃ (k : Fin N) (stK : Lang.State), State.WellFormed stK ∧ State.ShortSyms stK ∧
        Lang.CEK.Steps co' k.val (Lang.State.init e) stK ∧ z k.castSucc = Lang.encodeState stK ∧
        HasLane1Collision (lurkStepQueries proj co' stK 0 (Env.ofArrays (z k.castSucc).toArray (aux k)) (PubShape.pubWires (T := Vec 6) 0))) ∨
      (∃ co' : Lang.CommOracle, LurkProofs.Lang.OracleExtends co co' ∧ CommOracle.WellFormed co' ∧
        ∃ v : Lang.Val, Lang.Val.WellFormed v ∧ Val.ShortSyms v ∧ LurkProofs.Lang.BigStep co' [] e (.val v) ∧ vPtr = Lang.encodeVal v) ∨
      (∃ co' : Lang.CommOracle, LurkProofs.Lang.OracleExtends co co' ∧ CommOracle.WellFormed co' ∧
        ∃ k < N, ∃ stK, State.WellFormed stK ∧ State.ShortSyms stK ∧ Lang.CEK.Steps co' k (Lang.State.init e) stK ∧ StepOpensOpaqueCompound co' stK) := by
  rcases lurkStep_multistep_cek proj hcomp N co hCoWF (Lang.State.init e) z aux ⟨hwf, trivial, trivial⟩ ⟨hss, trivial, trivial⟩ hz0 haux hsat hnext
    with hcol | ⟨co', hext, hCoWF', stN, hwfN, hssN, hsteps, hzN⟩ | hopaque
  · exact Or.inl hcol
  · exact Or.inr (Or.inl ⟨co', hext, hCoWF', cek_steps_terminal_val_of_vec hwfN hssN hsteps (hzN.symm.trans hzEnd)⟩)
  · exact Or.inr (Or.inr hopaque)

/-- **Theorem 3b — Multi-Step `BigStep` Bridge (Deterministic Error, `AUD-26`, `AUD-27`)**. -/
theorem lurkStep_multistep_bigStep_err (proj : H → Store) (co : Lang.CommOracle) (hCoWF : CommOracle.WellFormed co)
    {c : Compiled VestaFp H} (hcomp : compileWithPubShape (In := Vec 6) (lurkStepBody proj) = .ok c)
    {N : Nat} {e : Lang.Expr} (hwf : Lang.Expr.WellFormed e) (hss : Expr.ShortSyms e)
    (z : Fin (N + 1) → Vector VestaFp 6) (aux : Fin N → Array VestaFp)
    (hz0 : z 0 = Lang.encodeState (Lang.State.init e))
    (hzEnd : z (Fin.last N) = Lang.encodeState Lang.State.errorState)
    (haux : ∀ i : Fin N, (aux i).size = c.shape.numAux)
    (hsat : ∀ i : Fin N, c.shape.isSat (R1CS.assemble (aux i) (z i.castSucc).toArray) = true)
    (hnext : ∀ i : Fin N, z i.succ = evalShape (In := Vec 6) (Env.ofArrays (z i.castSucc).toArray (aux i))
        ((lurkStepBody proj (PubShape.pubWires (T := Vec 6) 0)).output 0)) :
    (∃ co' : Lang.CommOracle, LurkProofs.Lang.OracleExtends co co' ∧ CommOracle.WellFormed co' ∧
      ∃ (k : Fin N) (stK : Lang.State), State.WellFormed stK ∧ State.ShortSyms stK ∧
        Lang.CEK.Steps co' k.val (Lang.State.init e) stK ∧ z k.castSucc = Lang.encodeState stK ∧
        HasLane1Collision (lurkStepQueries proj co' stK 0 (Env.ofArrays (z k.castSucc).toArray (aux k)) (PubShape.pubWires (T := Vec 6) 0))) ∨
      (∃ co' : Lang.CommOracle, LurkProofs.Lang.OracleExtends co co' ∧ CommOracle.WellFormed co' ∧ LurkProofs.Lang.BigStep co' [] e .err) ∨
      (∃ co' : Lang.CommOracle, LurkProofs.Lang.OracleExtends co co' ∧ CommOracle.WellFormed co' ∧
        ∃ k < N, ∃ stK, State.WellFormed stK ∧ State.ShortSyms stK ∧ Lang.CEK.Steps co' k (Lang.State.init e) stK ∧ StepOpensOpaqueCompound co' stK) := by
  rcases lurkStep_multistep_cek proj hcomp N co hCoWF (Lang.State.init e) z aux ⟨hwf, trivial, trivial⟩ ⟨hss, trivial, trivial⟩ hz0 haux hsat hnext
    with hcol | ⟨co', hext, hCoWF', stN, _, _, hsteps, hzN⟩ | hopaque
  · exact Or.inl hcol
  · have hstErr := encodeState_eq_errorState (hzN.symm.trans hzEnd); subst hstErr; exact Or.inr (Or.inl ⟨co', hext, hCoWF', LurkProofs.Lang.BigStep.ofCEK_err hsteps⟩)
  · exact Or.inr (Or.inr hopaque)

end CompiledAndBigStep

/-! ## Section 5: Multi-Frame Batching (`lurkMultiStepBody`, `rc` steps/cycle, F4) -/

section MultiFrameBatching

variable {H : Type}

theorem cek_steps_trans {co : Lang.CommOracle} {m n : Nat} {s1 s2 s3 : Lang.State}
    (h1 : Lang.CEK.Steps co m s1 s2) (h2 : Lang.CEK.Steps co n s2 s3) : Lang.CEK.Steps co (m + n) s1 s3 := by
  induction h1 with | refl => simpa using h2 | @step _ _ _ _ hstep _ ih => simpa [Nat.succ_add] using Lang.CEK.Steps.step hstep (ih h2)

/-- Non-vacuous relational postcondition for `lurkMultiStepBody rc` (`AUD-27`, `AUD-31`). -/
def LurkMultiStepBodyRel (rc : Nat) (zIn zOut : Vector VestaFp 6) : Prop :=
  ∃ (H' : Type) (proj' : H' → Store) (n : Nat) (zInW : Vector (Lin VestaFp) 6) (env : Env VestaFp),
    evalShape (In := Vec 6) env zInW = zIn ∧ ConstraintsHold env ((lurkMultiStepBody proj' rc zInW).ops n) ∧
    evalShape (In := Vec 6) env ((lurkMultiStepBody proj' rc zInW).output n) = zOut

def lurkMultiStepBodySpec (proj : H → Store) (co : Lang.CommOracle) (rc : Nat) : Spec VestaFp H (Vec 6) (Vec 6) where
  pre _ := True
  advice h zIn := ∃ st : Lang.State, State.WellFormed st ∧ State.ShortSyms st ∧ zIn = Lang.encodeState st ∧
    ¬ HasLane1Collision (cekEqTraceQueries co (rc - 1) st) ∧
    ∀ (k : Nat) (st' : Lang.State), k < rc → Lang.CEK.Steps co k st st' → StepStoreReady (proj h) co st'
  post := LurkMultiStepBodyRel rc

theorem lurkMultiStepBody_sound_queries (proj : H → Store) :
    ∀ (rc : Nat) (co : Lang.CommOracle), CommOracle.WellFormed co →
      ∀ (n : Nat) (env : Env VestaFp) (zIn : Vector (Lin VestaFp) 6) (st : Lang.State),
        State.WellFormed st → State.ShortSyms st → evalShape (In := Vec 6) env zIn = Lang.encodeState st →
        ConstraintsHold env ((lurkMultiStepBody proj rc zIn).ops n) →
        (∃ co' : Lang.CommOracle, LurkProofs.Lang.OracleExtends co co' ∧ CommOracle.WellFormed co' ∧
          ∃ k < rc, ∃ stK : Lang.State, State.WellFormed stK ∧ State.ShortSyms stK ∧ Lang.CEK.Steps co' k st stK ∧
            HasLane1Collision (stateQueries stK ++ oracleStepQueries co' stK ++ circuitPoseidonQueries env ((lurkMultiStepBody proj rc zIn).ops n))) ∨
        (∃ co' : Lang.CommOracle, LurkProofs.Lang.OracleExtends co co' ∧ CommOracle.WellFormed co' ∧
          ∃ st' : Lang.State, State.WellFormed st' ∧ State.ShortSyms st' ∧ Lang.CEK.Steps co' rc st st' ∧
            evalShape (In := Vec 6) env ((lurkMultiStepBody proj rc zIn).output n) = Lang.encodeState st') ∨
        (∃ co' : Lang.CommOracle, LurkProofs.Lang.OracleExtends co co' ∧ CommOracle.WellFormed co' ∧
          ∃ k < rc, ∃ stK : Lang.State, State.WellFormed stK ∧ State.ShortSyms stK ∧ Lang.CEK.Steps co' k st stK ∧ StepOpensOpaqueCompound co' stK)
  | 0, co, hCoWF => fun _ _ _ st hwf hss hz _ => Or.inr (Or.inl ⟨co, LurkProofs.Lang.OracleExtends.refl co, hCoWF, st, hwf, hss, Lang.CEK.Steps.refl st, by simpa [lurkMultiStepBody] using hz⟩)
  | k + 1, co, hCoWF => by
    intro n env zIn st hwf hss hz hc
    have hqLeft : ∀ q ∈ circuitPoseidonQueries env ((lurkStepBody proj zIn).ops n), q ∈ circuitPoseidonQueries env ((lurkMultiStepBody proj (k + 1) zIn).ops n) :=
      fun q hq => by dsimp only [lurkMultiStepBody]; rw [Circuit.ops_bind]; exact mem_circuitPoseidonQueries_append_left (mem_circuitPoseidonQueries_scope hq)
    have hqRight : ∀ q ∈ circuitPoseidonQueries env ((lurkMultiStepBody proj k ((lurkStepBody proj zIn).output n)).ops (n + (lurkStepBody proj zIn).size n)),
        q ∈ circuitPoseidonQueries env ((lurkMultiStepBody proj (k + 1) zIn).ops n) :=
      fun q hq => by dsimp only [lurkMultiStepBody]; rw [Circuit.ops_bind, size_scope, output_scope]; exact mem_circuitPoseidonQueries_append_right hq
    dsimp only [lurkMultiStepBody] at hc ⊢
    rw [Circuit.constraintsHold_bind_eq, constraintsHold_scope, size_scope, output_scope] at hc; rw [Circuit.output_bind_eq, output_scope, size_scope]
    rcases lurkStepBody_sound_queries proj co hCoWF n env zIn st hwf hss hz hc.1 with hcol | ⟨co1, hext01, hCoWF1, st1, hwf1, hss1, hs1, hz1⟩ | hopaque0
    · exact Or.inl ⟨co, LurkProofs.Lang.OracleExtends.refl co, hCoWF, 0, Nat.zero_lt_succ k, st, hwf, hss, Lang.CEK.Steps.refl st,
        hcol.mono fun q hq => (List.mem_append.mp hq).elim (List.mem_append_left _) (fun hq2 => List.mem_append_right _ (hqLeft q hq2))⟩
    · rcases lurkMultiStepBody_sound_queries proj k co1 hCoWF1 (n + (lurkStepBody proj zIn).size n) env ((lurkStepBody proj zIn).output n) st1 hwf1 hss1 hz1 hc.2 with
        ⟨co2, hext12, hCoWF2, j, hj, stJ, hwfJ, hssJ, hstepsJ, hcolJ⟩ | ⟨co2, hext12, hCoWF2, stEnd, hwfE, hssE, hstepsE, hzE⟩ | ⟨co2, hext12, hCoWF2, j, hj, stJ, hwfJ, hssJ, hstepsJ, hopaqueJ⟩
      · exact Or.inl ⟨co2, LurkProofs.Lang.OracleExtends.trans hext01 hext12, hCoWF2, j + 1, Nat.succ_lt_succ hj, stJ, hwfJ, hssJ,
          Lang.CEK.Steps.step (LurkProofs.Lang.CEK.step?_mono hext12 hs1) hstepsJ,
          hcolJ.mono fun q hq => (List.mem_append.mp hq).elim (List.mem_append_left _) (fun hq2 => List.mem_append_right _ (hqRight q hq2))⟩
      · exact Or.inr (Or.inl ⟨co2, LurkProofs.Lang.OracleExtends.trans hext01 hext12, hCoWF2, stEnd, hwfE, hssE, Lang.CEK.Steps.step (LurkProofs.Lang.CEK.step?_mono hext12 hs1) hstepsE, hzE⟩)
      · exact Or.inr (Or.inr ⟨co2, LurkProofs.Lang.OracleExtends.trans hext01 hext12, hCoWF2, j + 1, Nat.succ_lt_succ hj, stJ, hwfJ, hssJ, Lang.CEK.Steps.step (LurkProofs.Lang.CEK.step?_mono hext12 hs1) hstepsJ, hopaqueJ⟩)
    · exact Or.inr (Or.inr ⟨co, LurkProofs.Lang.OracleExtends.refl co, hCoWF, 0, Nat.zero_lt_succ k, st, hwf, hss, Lang.CEK.Steps.refl st, hopaque0⟩)

theorem lurkMultiStepBody_sound (proj : H → Store) (rc : Nat) (co : Lang.CommOracle) :
    (lurkMultiStepBodySpec (H := H) proj co rc).Sound (lurkMultiStepBody proj rc) := fun n env zIn _ hc => ⟨H, proj, n, zIn, env, rfl, hc, rfl⟩

theorem lurkMultiStepBody_complete_exact (proj : H → Store) (co : Lang.CommOracle) (hCoWF : CommOracle.WellFormed co) :
    ∀ (rc : Nat) (n : Nat) (h : H) (env : Env VestaFp) (zIn : Vector (Lin VestaFp) 6) (st : Lang.State),
      State.WellFormed st → State.ShortSyms st → evalShape (In := Vec 6) env zIn = Lang.encodeState st →
      ¬ HasLane1Collision (cekEqTraceQueries co (rc - 1) st) →
      (∀ (k : Nat) (st' : Lang.State), k < rc → Lang.CEK.Steps co k st st' → StepStoreReady (proj h) co st') →
      Honest h env n ((lurkMultiStepBody proj rc zIn).ops n) →
      ConstraintsHold env ((lurkMultiStepBody proj rc zIn).ops n) ∧
        (HasLane1Collision (cekEqTraceQueries co rc st) ∨ ∃ st' : Lang.State, State.WellFormed st' ∧ State.ShortSyms st' ∧
          Lang.CEK.Steps co rc st st' ∧ evalShape (In := Vec 6) env ((lurkMultiStepBody proj rc zIn).output n) = Lang.encodeState st')
  | 0 => fun _ _ _ _ st hwf hss hz _ _ _ => ⟨by simp [lurkMultiStepBody, constraintsHold_nil], Or.inr ⟨st, hwf, hss, Lang.CEK.Steps.refl st, by simpa [lurkMultiStepBody] using hz⟩⟩
  | k + 1 => by
    intro n h env zIn st hwf hss hz hNoEq hready hh
    dsimp only [lurkMultiStepBody] at hh ⊢
    rw [Circuit.honest_bind_eq, honest_scope, size_scope, output_scope] at hh
    rw [Circuit.constraintsHold_bind_eq, constraintsHold_scope, size_scope, output_scope]; rw [Circuit.output_bind_eq, output_scope, size_scope]
    obtain ⟨hc1, hres1⟩ := lurkStepBody_complete_exact proj co hCoWF n h env zIn st hwf hss hz (hready 0 st (by omega) (Lang.CEK.Steps.refl st)) hh.1
    cases k with
    | zero =>
      refine ⟨⟨hc1, by simp [lurkMultiStepBody, constraintsHold_nil]⟩, ?_⟩
      rcases hres1 with hcol | ⟨st1, hwf1, hss1, hstep1, hz1⟩
      · exact Or.inl (hcol.mono fun q hq => by unfold cekEqTraceQueries; exact List.mem_append_left _ hq)
      · exact Or.inr ⟨st1, hwf1, hss1, Lang.CEK.Steps.step hstep1 (Lang.CEK.Steps.refl st1), by simpa [lurkMultiStepBody] using hz1⟩
    | succ k' =>
      have hNoEq' : ¬ HasLane1Collision (cekEqTraceQueries co (k' + 1) st) := by simpa using hNoEq
      obtain ⟨st1, hwf1, hss1, hstep1, hz1⟩ := hres1.resolve_left (fun hcol => hNoEq' (hcol.mono fun q hq => by unfold cekEqTraceQueries; exact List.mem_append_left _ hq))
      have hNoEq1 : ¬ HasLane1Collision (cekEqTraceQueries co k' st1) := fun hcol => hNoEq' (by rw [show cekEqTraceQueries co (k' + 1) st = eqStepQueries st ++ cekEqTraceQueries co k' st1 by simp [cekEqTraceQueries, hstep1]]; exact hcol.append_right)
      obtain ⟨hc2, hres2⟩ := lurkMultiStepBody_complete_exact proj co hCoWF (k' + 1) (n + (lurkStepBody proj zIn).size n) h env ((lurkStepBody proj zIn).output n) st1 hwf1 hss1 hz1
        (by simpa using hNoEq1) (fun j st' hj hsteps => hready (j + 1) st' (by omega) (Lang.CEK.Steps.step hstep1 hsteps)) hh.2
      refine ⟨⟨hc1, hc2⟩, ?_⟩
      rcases hres2 with hcol2 | ⟨stEnd, hwfE, hssE, hstepsE, hzE⟩
      · exact Or.inl (by rw [show cekEqTraceQueries co (k' + 2) st = eqStepQueries st ++ cekEqTraceQueries co (k' + 1) st1 by simp [cekEqTraceQueries, hstep1]]; exact hcol2.append_right)
      · exact Or.inr ⟨stEnd, hwfE, hssE, Lang.CEK.Steps.step hstep1 hstepsE, hzE⟩

theorem lurkMultiStepBody_complete (proj : H → Store) (co : Lang.CommOracle) (hCoWF : CommOracle.WellFormed co) (rc : Nat) :
    (lurkMultiStepBodySpec (H := H) proj co rc).Complete (lurkMultiStepBody proj rc) := fun n h env zIn _ ⟨st, hwf, hss, hz, hNoEq, hready⟩ hh =>
  (lurkMultiStepBody_complete_exact proj co hCoWF rc n h env zIn st hwf hss hz hNoEq hready hh).1

theorem lurkMultiStepBody_causal (proj : H → Store) :
    ∀ rc : Nat, GadgetCausal (F := VestaFp) (H := H) (In := Vec 6) (Out := Vec 6) (lurkMultiStepBody proj rc)
  | 0 => fun _ _ hzIn => by simpa [lurkMultiStepBody] using hzIn
  | k + 1 => fun n zIn hzIn => by
    dsimp only [lurkMultiStepBody]
    exact causal_bind (P := fun m z => AllWires.all (T := Vec 6) (Lin.auxBelow m) z) (Q := fun m z => AllWires.all (T := Vec 6) (Lin.auxBelow m) z)
      (by rw [opsCausal_scope, size_scope, output_scope]; exact lurkStepBody_causal proj n zIn hzIn)
      (fun m zNext _ hzNext => lurkMultiStepBody_causal proj k m zNext hzNext)

theorem lurkMultiStepBody_verified (proj : H → Store) (co : Lang.CommOracle) (hCoWF : CommOracle.WellFormed co) (rc : Nat) :
    (lurkMultiStepBodySpec (H := H) proj co rc).Verified (lurkMultiStepBody proj rc) :=
  ⟨⟨lurkMultiStepBody_sound proj rc co, lurkMultiStepBody_complete proj co hCoWF rc⟩, lurkMultiStepBody_causal proj rc⟩

theorem lurkMultiStep_compile_sound (proj : H → Store) (co : Lang.CommOracle) (hCoWF : CommOracle.WellFormed co) (rc : Nat)
    {c : Compiled VestaFp H} (hcomp : compileWithPubShape (In := Vec 6) (lurkMultiStepBody proj rc) = .ok c)
    {st : Lang.State} (hwf : State.WellFormed st) (hss : State.ShortSyms st)
    {aux : Array VestaFp} (haux : aux.size = c.shape.numAux)
    (hsat : c.shape.isSat (R1CS.assemble aux (Lang.encodeState st).toArray) = true) :
    (∃ co' : Lang.CommOracle, LurkProofs.Lang.OracleExtends co co' ∧ CommOracle.WellFormed co' ∧
      ∃ k < rc, ∃ stK : Lang.State, State.WellFormed stK ∧ State.ShortSyms stK ∧ Lang.CEK.Steps co' k st stK ∧
        HasLane1Collision (stateQueries stK ++ oracleStepQueries co' stK ++
          circuitPoseidonQueries (Env.ofArrays (Lang.encodeState st).toArray aux) ((lurkMultiStepBody proj rc (PubShape.pubWires (T := Vec 6) 0)).ops 0))) ∨
      (∃ co' : Lang.CommOracle, LurkProofs.Lang.OracleExtends co co' ∧ CommOracle.WellFormed co' ∧
        ∃ st', State.WellFormed st' ∧ State.ShortSyms st' ∧ Lang.CEK.Steps co' rc st st' ∧
          evalShape (In := Vec 6) (Env.ofArrays (Lang.encodeState st).toArray aux) ((lurkMultiStepBody proj rc (PubShape.pubWires (T := Vec 6) 0)).output 0) = Lang.encodeState st') ∨
      (∃ co' : Lang.CommOracle, LurkProofs.Lang.OracleExtends co co' ∧ CommOracle.WellFormed co' ∧
        ∃ k < rc, ∃ stK, State.WellFormed stK ∧ State.ShortSyms stK ∧ Lang.CEK.Steps co' k st stK ∧ StepOpensOpaqueCompound co' stK) :=
  lurkMultiStepBody_sound_queries proj rc co hCoWF 0 (Env.ofArrays (Lang.encodeState st).toArray aux) (PubShape.pubWires (T := Vec 6) 0) st hwf hss
    (by rw [← encodePub_vec6]; exact LawfulPubShape.evalShape_pubWires_encodePub (T := Vec 6) (Lang.encodeState st) aux)
    ((compileOps_isSat_iff_constraintsHold hcomp haux (by simp)).mp hsat)

theorem lurkMultiStep_compile_complete (proj : H → Store) (co : Lang.CommOracle) (hCoWF : CommOracle.WellFormed co) (rc : Nat)
    {c : Compiled VestaFp H} (hcomp : compileWithPubShape (In := Vec 6) (lurkMultiStepBody proj rc) = .ok c)
    {h : H} {st : Lang.State} (hwf : State.WellFormed st) (hss : State.ShortSyms st)
    (hNoEq : ¬ HasLane1Collision (cekEqTraceQueries co (rc - 1) st))
    (hready : ∀ (k : Nat) (st' : Lang.State), k < rc → Lang.CEK.Steps co k st st' → StepStoreReady (proj h) co st') :
    c.isSat h (Lang.encodeState st).toArray = true := by
  have hsat' := (lurkMultiStepBody_verified proj co hCoWF rc).compilePub_complete_isSat hcomp (h := h) (x := Lang.encodeState st) trivial ⟨st, hwf, hss, rfl, hNoEq, hready⟩
  rwa [encodePub_vec6] at hsat'

theorem lurkMultiStep_multistep_cek (proj : H → Store) (rc : Nat) {c : Compiled VestaFp H}
    (hcomp : compileWithPubShape (In := Vec 6) (lurkMultiStepBody proj rc) = .ok c) :
    ∀ (C : Nat) (co : Lang.CommOracle), CommOracle.WellFormed co →
      ∀ (st0 : Lang.State) (z : Fin (C + 1) → Vector VestaFp 6) (aux : Fin C → Array VestaFp),
        State.WellFormed st0 → State.ShortSyms st0 → z 0 = Lang.encodeState st0 →
        (∀ i : Fin C, (aux i).size = c.shape.numAux) →
        (∀ i : Fin C, c.shape.isSat (R1CS.assemble (aux i) (z i.castSucc).toArray) = true) →
        (∀ i : Fin C, z i.succ = evalShape (In := Vec 6) (Env.ofArrays (z i.castSucc).toArray (aux i))
            ((lurkMultiStepBody proj rc (PubShape.pubWires (T := Vec 6) 0)).output 0)) →
        (∃ co' : Lang.CommOracle, LurkProofs.Lang.OracleExtends co co' ∧ CommOracle.WellFormed co' ∧
          ∃ (i : Fin C) (j : Nat), j < rc ∧ ∃ stK : Lang.State, State.WellFormed stK ∧ State.ShortSyms stK ∧
            Lang.CEK.Steps co' (i.val * rc + j) st0 stK ∧
            HasLane1Collision (stateQueries stK ++ oracleStepQueries co' stK ++
              circuitPoseidonQueries (Env.ofArrays (z i.castSucc).toArray (aux i)) ((lurkMultiStepBody proj rc (PubShape.pubWires (T := Vec 6) 0)).ops 0))) ∨
          (∃ co' : Lang.CommOracle, LurkProofs.Lang.OracleExtends co co' ∧ CommOracle.WellFormed co' ∧
            ∃ stEnd, State.WellFormed stEnd ∧ State.ShortSyms stEnd ∧ Lang.CEK.Steps co' (C * rc) st0 stEnd ∧ z (Fin.last C) = Lang.encodeState stEnd) ∨
          (∃ co' : Lang.CommOracle, LurkProofs.Lang.OracleExtends co co' ∧ CommOracle.WellFormed co' ∧
            ∃ k < C * rc, ∃ stK, State.WellFormed stK ∧ State.ShortSyms stK ∧ Lang.CEK.Steps co' k st0 stK ∧ StepOpensOpaqueCompound co' stK)
  | 0, co, hCoWF, st0, z, _, hwf0, hss0, hz0, _, _, _ => Or.inr (Or.inl ⟨co, LurkProofs.Lang.OracleExtends.refl co, hCoWF, st0, hwf0, hss0, by simpa using Lang.CEK.Steps.refl st0, hz0⟩)
  | C + 1, co, hCoWF, st0, z, aux, hwf0, hss0, hz0, haux, hsat, hnext => by
      rcases lurkMultiStep_compile_sound proj co hCoWF rc hcomp hwf0 hss0 (haux 0) (by rw [← hz0]; exact hsat 0) with
        ⟨co1, hext01, hCoWF1, j, hj, stK, hwfK, hssK, hstepsK, hcolK⟩ | ⟨co1, hext01, hCoWF1, st1, hwf1, hss1, hsteps1, hout1⟩ | ⟨co1, hext01, hCoWF1, k, hk, stK, hwfK, hssK, hstepsK, hopaqueK⟩
      · exact Or.inl ⟨co1, hext01, hCoWF1, 0, j, hj, stK, hwfK, hssK, by simpa using hstepsK, by rwa [Fin.castSucc_zero, hz0]⟩
      · have hz1 : z ⟨1, by omega⟩ = Lang.encodeState st1 := by have hn := hnext 0; simp only [Fin.succ_zero_eq_one, Fin.castSucc_zero, hz0] at hn; exact hn.trans hout1
        have haddC : rc + C * rc = (C + 1) * rc := by ring
        rcases lurkMultiStep_multistep_cek proj rc hcomp C co1 hCoWF1 st1 (fun j => z j.succ) (fun j => aux j.succ) hwf1 hss1 hz1
            (fun i => haux i.succ) (fun i => by simpa [Fin.castSucc_succ] using hsat i.succ) (fun i => by simpa [Fin.castSucc_succ] using hnext i.succ) with
          ⟨co2, hext12, hCoWF2, i, j, hj, stK, hwfK, hssK, hstepsK, hcolK⟩ | ⟨co2, hext12, hCoWF2, stEnd, hwfE, hssE, hstepsE, hzE⟩ | ⟨co2, hext12, hCoWF2, k, hk, stK, hwfK, hssK, hstepsK, hopaqueK⟩
        · exact Or.inl ⟨co2, LurkProofs.Lang.OracleExtends.trans hext01 hext12, hCoWF2, i.succ, j, hj, stK, hwfK, hssK,
            by rw [← show rc + (i.val * rc + j) = i.succ.val * rc + j by simp only [Fin.val_succ]; ring]; exact cek_steps_trans (LurkProofs.Lang.CEK.Steps.mono hext12 hsteps1) hstepsK,
            by simpa [Fin.castSucc_succ] using hcolK⟩
        · exact Or.inr (Or.inl ⟨co2, LurkProofs.Lang.OracleExtends.trans hext01 hext12, hCoWF2, stEnd, hwfE, hssE,
            by rw [← haddC]; exact cek_steps_trans (LurkProofs.Lang.CEK.Steps.mono hext12 hsteps1) hstepsE, by simpa [Fin.succ_last] using hzE⟩)
        · exact Or.inr (Or.inr ⟨co2, LurkProofs.Lang.OracleExtends.trans hext01 hext12, hCoWF2, rc + k, by omega, stK, hwfK, hssK,
            cek_steps_trans (LurkProofs.Lang.CEK.Steps.mono hext12 hsteps1) hstepsK, hopaqueK⟩)
      · exact Or.inr (Or.inr ⟨co1, hext01, hCoWF1, k, by have : rc + C * rc = (C + 1) * rc := (by ring); omega, stK, hwfK, hssK, hstepsK, hopaqueK⟩)

theorem lurkMultiStep_bigStep_val (proj : H → Store) (co : Lang.CommOracle) (hCoWF : CommOracle.WellFormed co) (rc : Nat)
    {c : Compiled VestaFp H} (hcomp : compileWithPubShape (In := Vec 6) (lurkMultiStepBody proj rc) = .ok c)
    {C : Nat} {e : Lang.Expr} {vPtr : Ptr VestaFp} (hwf : Lang.Expr.WellFormed e) (hss : Expr.ShortSyms e)
    (z : Fin (C + 1) → Vector VestaFp 6) (aux : Fin C → Array VestaFp)
    (hz0 : z 0 = Lang.encodeState (Lang.State.init e))
    (hzEnd : z (Fin.last C) = #v[vPtr.tag, vPtr.hash, Tag.envEmpty, 0, Tag.terminal, 0])
    (haux : ∀ i : Fin C, (aux i).size = c.shape.numAux)
    (hsat : ∀ i : Fin C, c.shape.isSat (R1CS.assemble (aux i) (z i.castSucc).toArray) = true)
    (hnext : ∀ i : Fin C, z i.succ = evalShape (In := Vec 6) (Env.ofArrays (z i.castSucc).toArray (aux i))
        ((lurkMultiStepBody proj rc (PubShape.pubWires (T := Vec 6) 0)).output 0)) :
    (∃ co' : Lang.CommOracle, LurkProofs.Lang.OracleExtends co co' ∧ CommOracle.WellFormed co' ∧
      ∃ (i : Fin C) (j : Nat), j < rc ∧ ∃ stK : Lang.State, State.WellFormed stK ∧ State.ShortSyms stK ∧
        Lang.CEK.Steps co' (i.val * rc + j) (Lang.State.init e) stK ∧
        HasLane1Collision (stateQueries stK ++ oracleStepQueries co' stK ++
          circuitPoseidonQueries (Env.ofArrays (z i.castSucc).toArray (aux i)) ((lurkMultiStepBody proj rc (PubShape.pubWires (T := Vec 6) 0)).ops 0))) ∨
      (∃ co' : Lang.CommOracle, LurkProofs.Lang.OracleExtends co co' ∧ CommOracle.WellFormed co' ∧
        ∃ v : Lang.Val, Lang.Val.WellFormed v ∧ Val.ShortSyms v ∧ LurkProofs.Lang.BigStep co' [] e (.val v) ∧ vPtr = Lang.encodeVal v) ∨
      (∃ co' : Lang.CommOracle, LurkProofs.Lang.OracleExtends co co' ∧ CommOracle.WellFormed co' ∧
        ∃ k < C * rc, ∃ stK, State.WellFormed stK ∧ State.ShortSyms stK ∧ Lang.CEK.Steps co' k (Lang.State.init e) stK ∧ StepOpensOpaqueCompound co' stK) := by
  rcases lurkMultiStep_multistep_cek proj rc hcomp C co hCoWF (Lang.State.init e) z aux ⟨hwf, trivial, trivial⟩ ⟨hss, trivial, trivial⟩ hz0 haux hsat hnext
    with hcol | ⟨co', hext, hCoWF', stN, hwfN, hssN, hsteps, hzN⟩ | hopaque
  · exact Or.inl hcol
  · exact Or.inr (Or.inl ⟨co', hext, hCoWF', cek_steps_terminal_val_of_vec hwfN hssN hsteps (hzN.symm.trans hzEnd)⟩)
  · exact Or.inr (Or.inr hopaque)

theorem lurkMultiStep_bigStep_err (proj : H → Store) (co : Lang.CommOracle) (hCoWF : CommOracle.WellFormed co) (rc : Nat)
    {c : Compiled VestaFp H} (hcomp : compileWithPubShape (In := Vec 6) (lurkMultiStepBody proj rc) = .ok c)
    {C : Nat} {e : Lang.Expr} (hwf : Lang.Expr.WellFormed e) (hss : Expr.ShortSyms e)
    (z : Fin (C + 1) → Vector VestaFp 6) (aux : Fin C → Array VestaFp)
    (hz0 : z 0 = Lang.encodeState (Lang.State.init e))
    (hzEnd : z (Fin.last C) = Lang.encodeState Lang.State.errorState)
    (haux : ∀ i : Fin C, (aux i).size = c.shape.numAux)
    (hsat : ∀ i : Fin C, c.shape.isSat (R1CS.assemble (aux i) (z i.castSucc).toArray) = true)
    (hnext : ∀ i : Fin C, z i.succ = evalShape (In := Vec 6) (Env.ofArrays (z i.castSucc).toArray (aux i))
        ((lurkMultiStepBody proj rc (PubShape.pubWires (T := Vec 6) 0)).output 0)) :
    (∃ co' : Lang.CommOracle, LurkProofs.Lang.OracleExtends co co' ∧ CommOracle.WellFormed co' ∧
      ∃ (i : Fin C) (j : Nat), j < rc ∧ ∃ stK : Lang.State, State.WellFormed stK ∧ State.ShortSyms stK ∧
        Lang.CEK.Steps co' (i.val * rc + j) (Lang.State.init e) stK ∧
        HasLane1Collision (stateQueries stK ++ oracleStepQueries co' stK ++
          circuitPoseidonQueries (Env.ofArrays (z i.castSucc).toArray (aux i)) ((lurkMultiStepBody proj rc (PubShape.pubWires (T := Vec 6) 0)).ops 0))) ∨
      (∃ co' : Lang.CommOracle, LurkProofs.Lang.OracleExtends co co' ∧ CommOracle.WellFormed co' ∧ LurkProofs.Lang.BigStep co' [] e .err) ∨
      (∃ co' : Lang.CommOracle, LurkProofs.Lang.OracleExtends co co' ∧ CommOracle.WellFormed co' ∧
        ∃ k < C * rc, ∃ stK, State.WellFormed stK ∧ State.ShortSyms stK ∧ Lang.CEK.Steps co' k (Lang.State.init e) stK ∧ StepOpensOpaqueCompound co' stK) := by
  rcases lurkMultiStep_multistep_cek proj rc hcomp C co hCoWF (Lang.State.init e) z aux ⟨hwf, trivial, trivial⟩ ⟨hss, trivial, trivial⟩ hz0 haux hsat hnext
    with hcol | ⟨co', hext, hCoWF', stN, _, _, hsteps, hzN⟩ | hopaque
  · exact Or.inl hcol
  · have hstErr := encodeState_eq_errorState (hzN.symm.trans hzEnd); subst hstErr; exact Or.inr (Or.inl ⟨co', hext, hCoWF', LurkProofs.Lang.BigStep.ofCEK_err hsteps⟩)
  · exact Or.inr (Or.inr hopaque)

end MultiFrameBatching

end LurkProofs.VM
