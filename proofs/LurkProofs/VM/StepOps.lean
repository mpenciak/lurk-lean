module

public meta import Lean
public import Lurk.VM.StepCircuit
public import LurkProofs.VM.CircuitGadgets
public import LurkProofs.VM.Collision
public import LurkProofs.PastaField

/-!
# Verification of Pointer/Mux Helpers, `VMMode` Coprocessor `@[spec]`s, and `stepOp1`/`stepOp2`

1. Constant/boolean pointer helpers (`constPtr`, `boolPtrLin`) and `StepOut` shape instances.
2. Pointer & `StepOut` mux gadgets (`selectPtr`, `caseSelectPtr`, `caseSelectOneHotPtr`,
   `caseSelectOneHotStepOut`) via single-pass `RelocVerified`.
3. Four-mode query-logged `VMMode` `Std.WP` framework (`VMWP`) and `PoseidonPort` coprocessor
   `@[scoped spec]` triples.
4. Unary (`stepOp1`) and binary (`stepOp2`) built-in operator dispatchers: single-pass 4-mode
   `VMMode` triples plus semantic `Lang.Val` soundness/completeness (up to explicit finite-query
   `HasLane1Collision`, `AUD-27`).
-/

set_option experimental.vcgen true

@[expose] public section

namespace LurkProofs.VM

open Lurk Lurk.Lang Lurk.VM
open scoped Std.WP

/-! ## `VestaFp` Modulus, `UInt64`, Tag, and Boolean Helpers -/

section Helpers

theorem vestaFp_modulus_eq : FieldModel.modulus VestaFp = Pasta.q := rfl
theorem vestaFp_toNat_eq (x : VestaFp) : FieldModel.toNat x = x.toNat := rfl
theorem vestaFp_mod_ge_3 : 2 ^ 3 ≤ FieldModel.modulus VestaFp := by decide
theorem vestaFp_mod_ge_64 : 2 ^ 64 ≤ FieldModel.modulus VestaFp := by decide
theorem vestaFp_mod_ge_65 : 2 ^ 65 ≤ FieldModel.modulus VestaFp := by decide
theorem vestaFp_mod_ge_128 : 2 ^ 128 ≤ FieldModel.modulus VestaFp := by decide
theorem vestaFp_mod_ge_129 : 2 ^ 129 ≤ FieldModel.modulus VestaFp := by decide
theorem vestaFp_mod_le_255 : FieldModel.modulus VestaFp ≤ 2 ^ 255 := by decide

theorem isBool_ite_eq {F : Type} [FieldModel F] (a b : F) :
    IsBool (if a = b then (1 : F) else 0) := by split_ifs <;> simp [IsBool]

theorem isBool_one_sub {F : Type} [FieldModel F] {x : F} (hx : IsBool x) :
    IsBool (1 - x) := by rcases hx with rfl | rfl <;> simp [IsBool]

theorem isBool_add_of_disjoint {F : Type} [FieldModel F] {x y : F}
    (hx : IsBool x) (hy : IsBool y) (hdisj : ¬ (x = 1 ∧ y = 1)) : IsBool (x + y) := by
  rcases hx with rfl | rfl <;> rcases hy with rfl | rfl <;> simp_all [IsBool]

theorem isBool_eq_one_add_of_disjoint {F : Type} [FieldModel F] {x y : F}
    (hx : IsBool x) (hy : IsBool y) (hdisj : ¬ (x = 1 ∧ y = 1)) :
    (x + y = 1) ↔ (x = 1 ∨ y = 1) := by
  rcases hx with rfl | rfl <;> rcases hy with rfl | rfl <;> simp_all

theorem isBool_eq_zero_add_of_disjoint {F : Type} [FieldModel F] {x y : F}
    (hx : IsBool x) (hy : IsBool y) (hdisj : ¬ (x = 1 ∧ y = 1)) :
    (x + y = 0) ↔ (x = 0 ∧ y = 0) := by
  rcases hx with rfl | rfl <;> rcases hy with rfl | rfl <;> simp_all

theorem isBool_ite_add_disjoint {F : Type} [FieldModel F] {P Q : Prop} [Decidable P] [Decidable Q]
    (hdisj : ¬ (P ∧ Q)) :
    (if P then (1 : F) else 0) + (if Q then (1 : F) else 0) = if P ∨ Q then 1 else 0 := by
  by_cases hP : P <;> by_cases hQ : Q <;> simp_all

theorem vestaFp_ofNat_ne_of_lt_100 {a b : Nat} (ha : a < 100) (hb : b < 100) (hne : a ≠ b) :
    VestaFp.ofNat a ≠ VestaFp.ofNat b :=
  vestaFp_ofNat_ne_of_lt (lt_trans ha hundred_lt_pasta_q) (lt_trans hb hundred_lt_pasta_q) hne

@[grind =] theorem vestaFp_ofNat_eq_iff_of_lt_100 {a b : Nat} (ha : a < 100) (hb : b < 100) :
    VestaFp.ofNat a = VestaFp.ofNat b ↔ a = b :=
  ⟨fun h => by by_contra hne; exact vestaFp_ofNat_ne_of_lt_100 ha hb hne h, congrArg _⟩

theorem tag_ne_of_toNat_ne {a b : VestaFp} (h : a.toNat ≠ b.toNat) : a ≠ b :=
  fun heq => h (congrArg VestaFp.toNat heq)

theorem vestaFp_ofNat_toNat_u64 (u : UInt64) : (VestaFp.ofNat u.toNat).toNat = u.toNat :=
  vestaFp_ofNat_toNat_of_lt (lt_trans u.toNat_lt_size pow64_lt_pasta_q)

theorem vestaFp_ofNat_u64_lt (u : UInt64) : (VestaFp.ofNat u.toNat).toNat < 2 ^ 64 := by
  rw [vestaFp_ofNat_toNat_u64]; exact u.toNat_lt_size

theorem u64_ofNat_toNat_mod (n : Nat) : (UInt64.ofNat n).toNat = n % 2 ^ 64 := UInt64.toNat_ofNat'
theorem u64_add_toNat (a b : UInt64) : (a + b).toNat = (a.toNat + b.toNat) % 2 ^ 64 := UInt64.toNat_add a b
theorem u64_sub_toNat (a b : UInt64) : (a - b).toNat = (a.toNat + 2 ^ 64 - b.toNat) % 2 ^ 64 := by
  rw [UInt64.toNat_sub]; have hb : b.toNat < 2 ^ 64 := b.toNat_lt_size; congr 1; omega
theorem u64_mul_toNat (a b : UInt64) : (a * b).toNat = (a.toNat * b.toNat) % 2 ^ 64 := UInt64.toNat_mul a b
theorem u64_div_toNat (a b : UInt64) : (a / b).toNat = a.toNat / b.toNat := UInt64.toNat_div a b
theorem u64_mod_toNat (a b : UInt64) : (a % b).toNat = a.toNat % b.toNat := UInt64.toNat_mod a b
theorem encodeVal_ofBool (b : Bool) : encodeVal (Val.ofBool b) = boolPtr b := by cases b <;> rfl
theorem poseidonCommHash_eq_lang (s : VestaFp) (p : Ptr VestaFp) :
    LurkProofs.VM.poseidonCommHash Lang.poseidonT5Params s p = Lang.poseidonCommHash s p := rfl
theorem poseidonHashPtrs_eq_lang (a b : Ptr VestaFp) :
    poseidonHashPtrs Lang.poseidonT5Params a b = Lang.hashPair a b := rfl

end Helpers

/-! ## Explicit Circuit Poseidon Query Extractor (`AUD-27`) -/

section CircuitPoseidonQueries

/-- Extract the left (`a`) linear combination from every `Op.enforce` in `ops`. -/
def enforceAs {H : Type} : List (Op VestaFp H) → List (Lin VestaFp)
  | [] => []
  | .enforce a _ _ _ :: rest => a :: enforceAs rest
  | _ :: rest => enforceAs rest

theorem enforceAs_append {H : Type} (xs ys : List (Op VestaFp H)) :
    enforceAs (xs ++ ys) = enforceAs xs ++ enforceAs ys := by
  induction xs with | nil => rfl | cons x xs ih => cases x <;> simp [enforceAs, ih]

/-- Recover the 5-element input vector of a `poseidonPermCompactGadget Lang.poseidonT5Params`
invocation from the ops immediately following `.enter "poseidonPermCompact"`. -/
def extractPoseidon5At {H : Type} (env : Env VestaFp) (ops : List (Op VestaFp H)) :
    Option (Vector VestaFp 5) :=
  let rc0 := Lang.poseidonT5Params.roundConstants[0]
  match (enforceAs ops).take 13 with
  | [e0, _, _, e1, _, _, e2, _, _, e3, _, _, e4] =>
    let t := e0.eval env - rc0[0]
    if t == ((DomainTag.merkleArity4 : Nat) : VestaFp) ||
       t == ((DomainTag.lurkCommTag : Nat) : VestaFp) ||
       t == ((DomainTag.lurkSymTag : Nat) : VestaFp) then
      some #v[t, e1.eval env - rc0[1], e2.eval env - rc0[2], e3.eval env - rc0[3], e4.eval env - rc0[4]]
    else none
  | _ => none

theorem extractPoseidon5At_activeTag {H : Type} {env : Env VestaFp}
    {ops : List (Op VestaFp H)} {v : Vector VestaFp 5}
    (h : extractPoseidon5At env ops = some v) : IsActiveDomainTag v[0] := by
  unfold extractPoseidon5At at h; dsimp only at h
  split at h
  · split at h
    · rename_i htag; cases h; simp only [Bool.or_eq_true, beq_iff_eq] at htag
      rcases htag with (h1 | h2) | h3
      · exact Or.inl h1
      · exact Or.inr (Or.inl h2)
      · exact Or.inr (Or.inr h3)
    · cases h
  · cases h

theorem extractPoseidon5At_append_of_some {H : Type} {env : Env VestaFp}
    {ops1 ops2 : List (Op VestaFp H)} {v : Vector VestaFp 5}
    (h : extractPoseidon5At env ops1 = some v) :
    extractPoseidon5At env (ops1 ++ ops2) = some v := by
  have htake : ((enforceAs ops1).take 13).length = 13 := by
    unfold extractPoseidon5At at h; dsimp only at h; split at h
    · rename_i heq; rw [heq]; rfl
    · cases h
  have hle : 13 ≤ (enforceAs ops1).length := by rw [List.length_take] at htake; omega
  unfold extractPoseidon5At at h ⊢
  rwa [enforceAs_append, List.take_append_of_le_length hle]

/-- Explicit, choice-free finite list of all width-5 Poseidon permutation inputs queried by `ops`
under witness environment `env` (restricted to the 3 active Lurk domain tags). -/
def circuitPoseidonQueries {H : Type} (env : Env VestaFp) :
    List (Op VestaFp H) → List (Vector VestaFp 5)
  | [] => []
  | .enter name :: rest =>
    if name == "poseidonPermCompact" then
      match extractPoseidon5At env rest with
      | some v => v :: circuitPoseidonQueries env rest
      | none => circuitPoseidonQueries env rest
    else circuitPoseidonQueries env rest
  | _ :: rest => circuitPoseidonQueries env rest

theorem allActiveDomainTags_circuitPoseidonQueries {H : Type} (env : Env VestaFp)
    (ops : List (Op VestaFp H)) : AllActiveDomainTags (circuitPoseidonQueries env ops) := by
  induction ops with
  | nil => exact allActiveDomainTags_nil
  | cons op rest ih =>
    cases op with
    | enter name =>
      simp only [circuitPoseidonQueries]; split
      · cases hv : extractPoseidon5At env rest with
        | none => exact ih
        | some v => exact allActiveDomainTags_cons (extractPoseidon5At_activeTag hv) ih
      · exact ih
    | _ => exact ih

theorem mem_circuitPoseidonQueries_append_left {H : Type} {env : Env VestaFp}
    {ops1 ops2 : List (Op VestaFp H)} {q : Vector VestaFp 5}
    (hq : q ∈ circuitPoseidonQueries env ops1) :
    q ∈ circuitPoseidonQueries env (ops1 ++ ops2) := by
  induction ops1 with
  | nil => cases hq
  | cons op rest ih =>
    cases op with
    | enter name =>
      simp only [List.cons_append, circuitPoseidonQueries] at hq ⊢
      by_cases hname : (name == "poseidonPermCompact") = true
      · simp only [hname, ↓reduceIte] at hq ⊢
        cases hv : extractPoseidon5At env rest with
        | none =>
          rw [hv] at hq
          cases extractPoseidon5At env (rest ++ ops2) <;> simp [ih hq]
        | some v =>
          rw [hv] at hq; rw [extractPoseidon5At_append_of_some hv]
          rcases List.mem_cons.mp hq with rfl | hq'
          · exact List.mem_cons_self ..
          · exact List.mem_cons_of_mem _ (ih hq')
      · simp only [hname] at hq ⊢; exact ih hq
    | _ => exact ih hq

theorem mem_circuitPoseidonQueries_append_right {H : Type} {env : Env VestaFp}
    {ops1 ops2 : List (Op VestaFp H)} {q : Vector VestaFp 5}
    (hq : q ∈ circuitPoseidonQueries env ops2) :
    q ∈ circuitPoseidonQueries env (ops1 ++ ops2) := by
  induction ops1 with
  | nil => exact hq
  | cons op rest ih =>
    cases op with
    | enter name =>
      simp only [List.cons_append, circuitPoseidonQueries]; split
      · cases extractPoseidon5At env (rest ++ ops2) <;> simp [ih]
      · exact ih
    | _ => exact ih

theorem mem_circuitPoseidonQueries_scope {H : Type} {α : Type} {env : Env VestaFp}
    {name : String} {c : Circuit VestaFp H α} {n : Nat} {q : Vector VestaFp 5}
    (hq : q ∈ circuitPoseidonQueries env (c.ops n)) :
    q ∈ circuitPoseidonQueries env ((scope name c).ops n) := by
  rw [ops_scope]
  exact mem_circuitPoseidonQueries_append_right (ops1 := [.enter name])
    (mem_circuitPoseidonQueries_append_left hq)

private theorem sboxGadget_pow5_enforceAs {H : Type} (x : Lin VestaFp) (n : Nat) :
    enforceAs ((sboxGadget (H := H) .pow5 x).ops n) = [x, .var (.aux n), .var (.aux (n + 1))] := by
  simp only [sboxGadget, square, mul, ops_scope, Circuit.ops_bind, ops_alloc, ops_enforce,
    Circuit.ops_pure, output_alloc, size_alloc, size_enforce, Circuit.output_bind,
    Circuit.output_pure, Circuit.size_bind, Circuit.size_pure, Nat.add_zero, List.cons_append,
    List.nil_append, List.append_nil, enforceAs]

private theorem fullRoundGadget_pow5_5_enforceAs {H : Type}
    (mds : Vector (Vector VestaFp 5) 5) (rc : Vector VestaFp 5)
    (state : Vector (Lin VestaFp) 5) (n : Nat) :
    ∃ b1 b2 b3 b4 b5 b6 b7 b8 b9 b10,
      enforceAs ((fullRoundGadget (H := H) .pow5 mds rc state).ops n) =
        [state[0] + .const rc[0], b1, b2, state[1] + .const rc[1], b3, b4,
         state[2] + .const rc[2], b5, b6, state[3] + .const rc[3], b7, b8,
         state[4] + .const rc[4], b9, b10] := by
  simp only [fullRoundGadget, mapVecCircuit, mapPrefixAux, addRoundConstantsLin, ops_scope,
    Circuit.ops_bind, Circuit.ops_pure, List.nil_append, List.append_nil, enforceAs_append,
    enforceAs, sboxGadget_pow5_enforceAs, Vector.getElem_ofFn, Fin.getElem_fin, List.cons_append]
  exact ⟨_, _, _, _, _, _, _, _, _, _, rfl⟩

/-- Every `poseidonPermCompactGadget Lang.poseidonT5Params state` call whose lane 0 evaluates to an
active Lurk domain tag appears in `circuitPoseidonQueries`. -/
theorem poseidonPermCompactGadget_query_mem {H : Type} (n : Nat) (env : Env VestaFp)
    (state : Vector (Lin VestaFp) 5) (htag : IsActiveDomainTag (state[0].eval env)) :
    #v[state[0].eval env, state[1].eval env, state[2].eval env, state[3].eval env, state[4].eval env] ∈
      circuitPoseidonQueries env ((poseidonPermCompactGadget (H := H) Lang.poseidonT5Params state).ops n) := by
  have hsbox : Lang.poseidonT5Params.sboxExp = .pow5 := rfl
  unfold poseidonPermCompactGadget; rw [ops_scope]
  simp only [circuitPoseidonQueries, beq_self_eq_true, ↓reduceIte]
  have hhead : ∃ tail,
      ((do
          let s1 ← fullRoundsLoopGadget (H := H) Lang.poseidonT5Params 0 Lang.poseidonT5Params.halfFullRounds (by omega) state
          let s2 ← partialRoundsCompactLoopGadget Lang.poseidonT5Params Lang.poseidonT5Params.halfFullRounds Lang.poseidonT5Params.partialRounds (by omega) s1
          fullRoundsLoopGadget Lang.poseidonT5Params (Lang.poseidonT5Params.halfFullRounds + Lang.poseidonT5Params.partialRounds) Lang.poseidonT5Params.halfFullRounds (by omega) s2).ops n ++ [.exit]) =
        (fullRoundGadget (H := H) .pow5 Lang.poseidonT5Params.mds Lang.poseidonT5Params.roundConstants[0] state).ops n ++ tail := by
    simp only [Circuit.ops_bind, List.append_assoc]
    have hrfEq : (fullRoundsLoopGadget (H := H) Lang.poseidonT5Params 0 Lang.poseidonT5Params.halfFullRounds (by omega) state).ops n =
        (fullRoundsLoopGadget (H := H) Lang.poseidonT5Params 0 4 (by decide) state).ops n := by congr 1
    rw [hrfEq]; simp only [fullRoundsLoopGadget, Circuit.ops_bind, hsbox, List.append_assoc]; exact ⟨_, rfl⟩
  obtain ⟨tail, htail⟩ := hhead; rw [htail]
  have hextr : extractPoseidon5At env
      ((fullRoundGadget (H := H) .pow5 Lang.poseidonT5Params.mds Lang.poseidonT5Params.roundConstants[0] state).ops n) =
      some #v[state[0].eval env, state[1].eval env, state[2].eval env, state[3].eval env, state[4].eval env] := by
    obtain ⟨b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, he⟩ :=
      fullRoundGadget_pow5_5_enforceAs (H := H) Lang.poseidonT5Params.mds Lang.poseidonT5Params.roundConstants[0] state n
    unfold extractPoseidon5At; rw [he]
    have htagBool : (state[0].eval env == ((DomainTag.merkleArity4 : Nat) : VestaFp) ||
        state[0].eval env == ((DomainTag.lurkCommTag : Nat) : VestaFp) ||
        state[0].eval env == ((DomainTag.lurkSymTag : Nat) : VestaFp)) = true := by
      rcases htag with h | h | h <;> simp [h]
    simp only [List.take, Lin.eval_add, Lin.eval_const, add_sub_cancel_right, htagBool, ↓reduceIte]
  rw [extractPoseidon5At_append_of_some hextr]; exact List.mem_cons_self ..

end CircuitPoseidonQueries

/-! ## `StepOut` Shape Instances, `constPtr`, and `boolPtrLin` -/

section BasicPtrHelpers

instance : Shape StepOut where
  map f o := ⟨Shape.map f o.ctrl, Shape.map f o.env, Shape.map f o.cont, f o.isErr⟩

instance : AllWires StepOut where
  all P o := AllWires.all (T := Ptr) P o.ctrl ∧ AllWires.all (T := Ptr) P o.env ∧
    AllWires.all (T := Ptr) P o.cont ∧ P o.isErr

instance : LawfulShape StepOut where
  all_mono h hs := ⟨⟨h _ hs.1.1, h _ hs.1.2⟩, ⟨h _ hs.2.1.1, h _ hs.2.1.2⟩,
    ⟨h _ hs.2.2.1.1, h _ hs.2.2.1.2⟩, h _ hs.2.2.2⟩
  all_and h1 h2 := ⟨⟨⟨h1.1.1, h2.1.1⟩, ⟨h1.1.2, h2.1.2⟩⟩, ⟨⟨h1.2.1.1, h2.2.1.1⟩, ⟨h1.2.1.2, h2.2.1.2⟩⟩,
    ⟨⟨h1.2.2.1.1, h2.2.2.1.1⟩, ⟨h1.2.2.1.2, h2.2.2.1.2⟩⟩, ⟨h1.2.2.2, h2.2.2.2⟩⟩
  map_congr h := by
    rename_i s; rcases s with ⟨⟨ct, ch⟩, ⟨et, eh⟩, ⟨kt, kh⟩, ie⟩
    rcases h with ⟨⟨h1, h2⟩, ⟨h3, h4⟩, ⟨h5, h6⟩, h7⟩
    show StepOut.mk ⟨_, _⟩ ⟨_, _⟩ ⟨_, _⟩ _ = StepOut.mk ⟨_, _⟩ ⟨_, _⟩ ⟨_, _⟩ _
    rw [h1, h2, h3, h4, h5, h6, h7]
  map_id s := by rcases s with ⟨⟨_, _⟩, ⟨_, _⟩, ⟨_, _⟩, _⟩; rfl
  map_map _ _ s := by rcases s with ⟨⟨_, _⟩, ⟨_, _⟩, ⟨_, _⟩, _⟩; rfl
  all_map _ _ s := by rcases s with ⟨⟨_, _⟩, ⟨_, _⟩, ⟨_, _⟩, _⟩; exact Iff.rfl

@[simp] theorem evalShape_stepOut {F : Type} [PrimeField F] (env : Env F) (o : StepOut (Lin F)) :
    evalShape (In := StepOut) env o =
      ⟨evalShape (In := Ptr) env o.ctrl, evalShape (In := Ptr) env o.env,
       evalShape (In := Ptr) env o.cont, o.isErr.eval env⟩ := rfl

@[simp] theorem allWires_stepOut {α : Type} (P : α → Prop) (o : StepOut α) :
    AllWires.all (T := StepOut) P o ↔
      (P o.ctrl.tag ∧ P o.ctrl.hash) ∧ (P o.env.tag ∧ P o.env.hash) ∧
      (P o.cont.tag ∧ P o.cont.hash) ∧ P o.isErr := Iff.rfl

@[simp] theorem evalShape_constPtr (env : Env VestaFp) (p : Ptr VestaFp) :
    evalShape (In := Ptr) env (constPtr p) = p := by cases p; simp [constPtr, evalShape_ptr]

@[simp] theorem allWires_constPtr (n : Nat) (p : Ptr VestaFp) :
    AllWires.all (T := Ptr) (Lin.auxBelow n) (constPtr p) := by simp [constPtr]

@[simp] theorem evalShape_nilPtrLin (env : Env VestaFp) : evalShape (In := Ptr) env nilPtrLin = nilPtr := evalShape_constPtr env nilPtr
@[simp] theorem evalShape_tPtrLin (env : Env VestaFp) : evalShape (In := Ptr) env tPtrLin = tPtr := evalShape_constPtr env tPtr
@[simp] theorem evalShape_envEmptyPtrLin (env : Env VestaFp) : evalShape (In := Ptr) env envEmptyPtrLin = envEmptyPtr := evalShape_constPtr env envEmptyPtr
@[simp] theorem evalShape_terminalPtrLin (env : Env VestaFp) : evalShape (In := Ptr) env terminalPtrLin = terminalPtr := evalShape_constPtr env terminalPtr
@[simp] theorem evalShape_errorContPtrLin (env : Env VestaFp) : evalShape (In := Ptr) env errorContPtrLin = errorContPtr := evalShape_constPtr env errorContPtr

theorem evalShape_boolPtrLin (env : Env VestaFp) (b : Lin VestaFp) (hb : IsBool (b.eval env)) :
    evalShape (In := Ptr) env (boolPtrLin b) = if b.eval env = 1 then tPtr else nilPtr := by
  rcases hb with h | h <;> simp [boolPtrLin, evalShape_ptr, nilPtr, tPtr, Tag.nil, h]

@[simp] theorem allWires_constPtr_wfBelow (b : Bool) (n : Nat) (p : Ptr VestaFp) :
    AllWires.all (T := Ptr) (Lin.wfBelow b n) (constPtr p) := by simp [constPtr, Lin.wfBelow_const]

theorem allWires_boolPtrLin_wfBelow {b : Bool} {n : Nat} {x : Lin VestaFp} (hx : x.wfBelow b n) :
    AllWires.all (T := Ptr) (Lin.wfBelow b n) (boolPtrLin x) := by simp [boolPtrLin, Lin.wfBelow_scale, hx]

@[simp] theorem evalShape_errorStepOut (env : Env VestaFp) :
    evalShape (In := StepOut) env errorStepOut = ⟨nilPtr, envEmptyPtr, errorContPtr, 1⟩ := by
  simp [errorStepOut, evalShape_stepOut, nilPtrLin, envEmptyPtrLin, errorContPtrLin, constPtr, evalShape_ptr, nilPtr, envEmptyPtr, errorContPtr]

@[simp] theorem allWires_errorStepOut_wfBelow (b : Bool) (n : Nat) :
    AllWires.all (T := StepOut) (Lin.wfBelow b n) errorStepOut := by
  simp [errorStepOut, allWires_stepOut, nilPtrLin, envEmptyPtrLin, errorContPtrLin, constPtr, Lin.wfBelow_const, Lin.wfBelow_one]

end BasicPtrHelpers

/-! ## Pointer & `StepOut` Mux Gadgets (Single-Pass `RelocVerified`) -/

section PtrMuxGadgets

variable {H : Type}

def selectPtrSpec : Spec VestaFp H (Triple Single Ptr Ptr) Ptr where
  pre cab := IsBool cab.1
  post cab out := out = if cab.1 = 1 then cab.2.1 else cab.2.2

theorem selectPtr_relocVerified :
    (selectPtrSpec (H := H)).RelocVerified (fun cab => VM.selectPtr (H := H) cab.1 cab.2.1 cab.2.2) := by
  apply cwp_to_relocVerified; intro ⟨cond, a, b⟩; unfold VM.selectPtr
  sym =>
    vcgen
    all_goals tactic =>
      split_cmode
      all_goals
        try simp only [selectPtrSpec, IsBool] at *
        first | done | grind

/-- Pure weighted sum over tagged pointers (componentwise `weightedSum` on `tag` and `hash`). -/
def weightedSumPtr (cases : List (VestaFp × Ptr VestaFp)) : Ptr VestaFp :=
  ⟨weightedSum (cases.map fun p => (p.1, p.2.tag)), weightedSum (cases.map fun p => (p.1, p.2.hash))⟩

theorem weightedSumPtr_of_allZero (cases : List (VestaFp × Ptr VestaFp))
    (hall : ∀ p ∈ cases, p.1 = 0) : weightedSumPtr cases = ⟨0, 0⟩ := by
  unfold weightedSumPtr; congr 1 <;>
    exact weightedSum_of_allZero _ (fun q hq => by rcases List.mem_map.mp hq with ⟨p, hp, rfl⟩; exact hall p hp)

theorem weightedSumPtr_of_oneHot (cases : List (VestaFp × Ptr VestaFp))
    (j : Fin cases.length) (hj1 : cases[j].1 = 1)
    (hj0 : ∀ i : Fin cases.length, i ≠ j → cases[i].1 = 0) : weightedSumPtr cases = cases[j].2 := by
  have hfn : ∀ (f : Ptr VestaFp → VestaFp),
      weightedSum (cases.map fun p => (p.1, f p.2)) = f cases[j].2 := fun f => by
    have h := weightedSum_of_oneHot (cases.map fun p => (p.1, f p.2)) ⟨j.val, by simp⟩ (by simpa using hj1)
      (fun i hi => by
        have hi' : (⟨i.val, by simpa using i.isLt⟩ : Fin cases.length) ≠ j := fun h =>
          hi (Fin.ext (by simpa using congrArg Fin.val h))
        simpa using hj0 ⟨i.val, by simpa using i.isLt⟩ hi')
    simpa [Fin.getElem_fin, List.getElem_map] using h
  exact Ptr.ext (hfn Ptr.tag) (hfn Ptr.hash)

def caseSelectPtrSpec : Spec VestaFp H (ListOf (Both Single Ptr)) Ptr where
  post cases out := out = weightedSumPtr cases

theorem caseSelectPtr_relocVerified :
    (caseSelectPtrSpec (H := H)).RelocVerified (caseSelectPtr (H := H)) := by
  apply cwp_to_relocVerified; intro cases; unfold caseSelectPtr
  sym =>
    vcgen [(caseSelect_relocVerified (F := VestaFp) (H := H)).spec]
    all_goals tactic =>
      split_cmode
      all_goals
        try simp only [caseSelectPtrSpec, caseSelectSpec, weightedSumPtr, List.mem_map, List.map_map, Function.comp_def] at *
        first | done | exact ⟨trivial, trivial⟩ | grind

def caseSelectOneHotPtrSpec : Spec VestaFp H (ListOf (Both Single Ptr)) Ptr where
  pre cases := cases = [] ∨ (cases.map Prod.fst).sum = 1
  post cases out := out = weightedSumPtr cases

theorem caseSelectOneHotPtr_relocVerified :
    (caseSelectOneHotPtrSpec (H := H)).RelocVerified (caseSelectOneHotPtr (H := H)) := by
  apply cwp_to_relocVerified; intro cases; unfold caseSelectOneHotPtr
  sym =>
    vcgen [(caseSelectOneHot_relocVerified (F := VestaFp) (H := H)).spec]
    all_goals tactic =>
      split_cmode
      all_goals
        try simp only [caseSelectOneHotPtrSpec, caseSelectOneHotSpec, weightedSumPtr,
          List.mem_map, List.map_map, Function.comp_def, List.map_eq_nil_iff, and_true] at *
        first | done | assumption | grind

/-- Pure weighted sum over `StepOut` records. -/
def weightedSumStepOut (cases : List (VestaFp × StepOut VestaFp)) : StepOut VestaFp :=
  ⟨weightedSumPtr (cases.map fun p => (p.1, p.2.ctrl)),
   weightedSumPtr (cases.map fun p => (p.1, p.2.env)),
   weightedSumPtr (cases.map fun p => (p.1, p.2.cont)),
   weightedSum (cases.map fun p => (p.1, p.2.isErr))⟩

theorem weightedSumStepOut_of_oneHot (cases : List (VestaFp × StepOut VestaFp))
    (j : Fin cases.length) (hj1 : cases[j].1 = 1)
    (hj0 : ∀ i : Fin cases.length, i ≠ j → cases[i].1 = 0) : weightedSumStepOut cases = cases[j].2 := by
  have hptr : ∀ (f : StepOut VestaFp → Ptr VestaFp),
      weightedSumPtr (cases.map fun p => (p.1, f p.2)) = f cases[j].2 := fun f => by
    have h := weightedSumPtr_of_oneHot (cases.map fun p => (p.1, f p.2)) ⟨j.val, by simp⟩ (by simpa using hj1)
      (fun i hi => by
        have hi' : (⟨i.val, by simpa using i.isLt⟩ : Fin cases.length) ≠ j := fun h =>
          hi (Fin.ext (by simpa using congrArg Fin.val h))
        simpa using hj0 ⟨i.val, by simpa using i.isLt⟩ hi')
    simpa [Fin.getElem_fin, List.getElem_map] using h
  have herr := weightedSum_of_oneHot (cases.map fun p => (p.1, p.2.isErr)) ⟨j.val, by simp⟩ (by simpa using hj1)
    (fun i hi => by
      have hi' : (⟨i.val, by simpa using i.isLt⟩ : Fin cases.length) ≠ j := fun h =>
        hi (Fin.ext (by simpa using congrArg Fin.val h))
      simpa using hj0 ⟨i.val, by simpa using i.isLt⟩ hi')
  simp only [Fin.getElem_fin, List.getElem_map] at herr
  unfold weightedSumStepOut; rw [hptr StepOut.ctrl, hptr StepOut.env, hptr StepOut.cont, herr]; rfl

def caseSelectOneHotStepOutSpec : Spec VestaFp H (ListOf (Both Single StepOut)) StepOut where
  pre cases := cases = [] ∨ (cases.map Prod.fst).sum = 1
  post cases out := out = weightedSumStepOut cases

theorem caseSelectOneHotStepOut_relocVerified :
    (caseSelectOneHotStepOutSpec (H := H)).RelocVerified (caseSelectOneHotStepOut (H := H)) := by
  apply cwp_to_relocVerified; intro cases; unfold caseSelectOneHotStepOut
  sym =>
    vcgen [(caseSelectOneHot_relocVerified (F := VestaFp) (H := H)).spec,
           (caseSelectOneHotPtr_relocVerified (H := H)).spec]
    all_goals tactic =>
      split_cmode
      all_goals
        try simp only [caseSelectOneHotStepOutSpec, caseSelectOneHotPtrSpec, caseSelectOneHotSpec,
          weightedSumStepOut, List.mem_map, List.map_map, Function.comp_def, List.map_eq_nil_iff, and_true] at *
        first | done | assumption | grind

end PtrMuxGadgets

/-! ## Four-Mode Query-Logged `Std.WP` & Semantic `PoseidonPort` Coprocessor `@[spec]`s (`G2d`) -/

inductive VMMode (H : Type) where
  | sound (env : Env VestaFp) (qs : List (Vector VestaFp 5))
  | complete (h : H) (env : Env VestaFp)
  | causal (noPub : Bool)

def VMMode.toCMode {H : Type} : VMMode H → CMode VestaFp H
  | .sound env _ => .sound env
  | .complete h env => .complete h env
  | .causal b => .causal b

def vmwp {H α : Type} (c : Circuit VestaFp H α)
    (post : α → VMMode H → Nat → Prop) (mode : VMMode H) (n : Nat) : Prop :=
  match mode with
  | .sound env qs =>
      ConstraintsHold env (c.ops n) → QuerySub (circuitPoseidonQueries env (c.ops n)) qs →
      post (c.output n) (.sound env qs) (n + c.size n)
  | .complete h env =>
      Honest h env n (c.ops n) → ConstraintsHold env (c.ops n) ∧ post (c.output n) (.complete h env) (n + c.size n)
  | .causal false => OpsCausal n (c.ops n) ∧ post (c.output n) (.causal false) (n + c.size n)
  | .causal true => Reloc.OpsNoPub (c.ops n) ∧ Reloc.OpsAuxOnlyCausal n (c.ops n) ∧
      post (c.output n) (.causal true) (n + c.size n)

theorem vmwp_monotone {H α : Type} (c : Circuit VestaFp H α)
    {P Q : α → VMMode H → Nat → Prop} (hPQ : ∀ a m k, P a m k → Q a m k)
    (mode : VMMode H) (n : Nat) (h : vmwp c P mode n) : vmwp c Q mode n := by
  cases mode with
  | sound _ _ => intro hc hqs; exact hPQ _ _ _ (h hc hqs)
  | complete _ _ => intro hh; obtain ⟨hc, hp⟩ := h hh; exact ⟨hc, hPQ _ _ _ hp⟩
  | causal b => cases b with
    | false => obtain ⟨hc, hp⟩ := h; exact ⟨hc, hPQ _ _ _ hp⟩
    | true => obtain ⟨hnp, hac, hp⟩ := h; exact ⟨hnp, hac, hPQ _ _ _ hp⟩

theorem vmwp_bind_le {H α β : Type} (c : Circuit VestaFp H α) (f : α → Circuit VestaFp H β)
    (post : β → VMMode H → Nat → Prop) (mode : VMMode H) (n : Nat)
    (hwp : vmwp c (fun a => vmwp (f a) post) mode n) : vmwp (c >>= f) post mode n := by
  cases mode with
  | sound env qs =>
    intro hc hqs; rw [Circuit.ops_bind, constraintsHold_append] at hc
    have hqs1 : QuerySub (circuitPoseidonQueries env (c.ops n)) qs := fun q hq =>
      hqs q (by rw [Circuit.ops_bind]; exact mem_circuitPoseidonQueries_append_left hq)
    have hqs2 : QuerySub (circuitPoseidonQueries env ((f (c.output n)).ops (n + c.size n))) qs := fun q hq =>
      hqs q (by rw [Circuit.ops_bind]; exact mem_circuitPoseidonQueries_append_right hq)
    simpa [Circuit.output_bind, Circuit.size_bind, Nat.add_assoc] using hwp hc.1 hqs1 hc.2 hqs2
  | complete h env =>
    intro hh; rw [Circuit.ops_bind, honest_append, Circuit.allocCount_ops] at hh
    obtain ⟨hc1, h2⟩ := hwp hh.1; obtain ⟨hc2, hp⟩ := h2 hh.2
    exact ⟨by rw [Circuit.ops_bind, constraintsHold_append]; exact ⟨hc1, hc2⟩,
      by simpa [Circuit.output_bind, Circuit.size_bind, Nat.add_assoc] using hp⟩
  | causal b => cases b with
    | false =>
      obtain ⟨hc1, hc2, hp⟩ := hwp
      exact ⟨by rw [Circuit.ops_bind, opsCausal_append, Circuit.allocCount_ops]; exact ⟨hc1, hc2⟩,
        by simpa [Circuit.output_bind, Circuit.size_bind, Nat.add_assoc] using hp⟩
    | true =>
      obtain ⟨hnp1, hac1, hnp2, hac2, hp⟩ := hwp
      exact ⟨by rw [Reloc.opsNoPub_bind]; exact ⟨hnp1, hnp2⟩,
        by rw [Reloc.opsAuxOnlyCausal_bind]; exact ⟨hac1, hac2⟩,
        by simpa [Circuit.output_bind, Circuit.size_bind, Nat.add_assoc] using hp⟩

theorem vm_wfBelow_mono' {F : Type} {b : Bool} {n m : Nat} {l : Lin F}
    (hl : l.wfBelow b n) (hnm : n ≤ m) : l.wfBelow b m := Lin.wfBelow_mono hnm hl

theorem vm_noPub_of_wfBelow {F : Type} {n : Nat} {l : Lin F} (hl : l.wfBelow true n) : l.noPub := hl.1

macro "solve_wfBelow_atom" : tactic =>
  `(tactic|
    (try simp only [Lin.wfBelow_const, Lin.wfBelow_one, Lin.wfBelow_zero, Lin.wfBelow_add,
      Lin.wfBelow_sub, Lin.wfBelow_scale, Lin.noPub_const, Lin.noPub_one, Lin.noPub_zero,
      Lin.noPub_add, Lin.noPub_sub, Lin.noPub_scale, true_and, and_true]) <;>
    (repeat' (first
      | exact trivial
      | (change Lin.wfBelow _ _ _; apply vm_wfBelow_mono'; assumption; omega)
      | (change Lin.noPub _; apply vm_noPub_of_wfBelow; assumption)
      | apply And.intro)) <;> done)

syntax (name := splitVMModeTactic) "split_vmmode" : tactic
syntax (name := destructWfTactic) "destruct_wf" : tactic

meta section
open Lean Meta Elab Tactic in
@[tactic splitVMModeTactic]
def elabSplitVMModeTactic : Tactic := fun _ => do
  withMainContext do
    let mvarId ← getMainGoal
    for decl in (← getLCtx) do
      if decl.isImplementationDetail then continue
      if (← instantiateMVars decl.type).getAppFn.constName? == some ``LurkProofs.VM.VMMode then
        let mut out : List MVarId := []
        for sg in (← mvarId.cases decl.fvarId) do
          if sg.ctorName == ``LurkProofs.VM.VMMode.causal && sg.fields.size > 0 then
            for bsg in (← sg.mvarId.cases sg.fields[0]!.fvarId!) do out := out ++ [bsg.mvarId]
          else out := out ++ [sg.mvarId]
        replaceMainGoal out
        evalTactic (← `(tactic| all_goals dsimp only [evalShape, Shape.map, AllWires.all] at *))
        return ()

open Lean Meta Elab Tactic in
partial def isWfConjExpr (e : Lean.Expr) : Bool :=
  match e.and? with
  | some (a, b) => isWfConjExpr a && isWfConjExpr b
  | none => e.isAppOf ``Lin.wfBelow || e.isConstOf ``True

open Lean Meta Elab Tactic in
@[tactic destructWfTactic]
def elabDestructWfTactic : Tactic := fun _ => do
  let mut progress := true
  while progress do
    progress ← withMainContext do
      let mvarId ← getMainGoal
      for decl in (← getLCtx) do
        if decl.isImplementationDetail then continue
        let ty ← instantiateMVars decl.type
        if ty.and?.isSome && isWfConjExpr ty then
          replaceMainGoal ((← mvarId.cases decl.fvarId).toList.map (·.mvarId))
          return true
      return false
end

private theorem mul_cwp {H : Type} (a b : Lin VestaFp) (cm : CMode VestaFp H) (n : Nat)
    (hp : match cm with | .sound _ | .complete _ _ => True | .causal b' => a.wfBelow b' n ∧ b.wfBelow b' n) :
    cwp (mul (H := H) a b) (fun out cm' m => match cm' with | .sound env | .complete _ env => out.eval env = a.eval env * b.eval env | .causal b' => out.wfBelow b' m) cm n := by
  rw [← wp_circuit_eq]
  cases cm <;> exact (mul_spec (F := VestaFp) (H := H) a b _ Std.WP.EStackEnd.mk).1 _ n ⟨hp, fun _ _ _ hq => hq⟩

private theorem select_cwp {H : Type} (cond a b : Lin VestaFp) (cm : CMode VestaFp H) (n : Nat)
    (hp : match cm with | .sound env | .complete _ env => IsBool (cond.eval env) | .causal b' => cond.wfBelow b' n ∧ a.wfBelow b' n ∧ b.wfBelow b' n) :
    cwp (select (H := H) cond a b) (fun out cm' m => match cm' with | .sound env | .complete _ env => out.eval env = if cond.eval env = 1 then a.eval env else b.eval env | .causal b' => out.wfBelow b' m) cm n := by
  rw [← wp_circuit_eq]
  cases cm <;> exact (select_spec (F := VestaFp) (H := H) cond a b _ Std.WP.EStackEnd.mk).1 _ n ⟨hp, fun _ _ _ hq => hq⟩

private theorem materialize_cwp {H : Type} (a : Lin VestaFp) (label : String) (cm : CMode VestaFp H) (n : Nat)
    (hp : match cm with | .sound _ | .complete _ _ => True | .causal b' => a.wfBelow b' n) :
    cwp (materialize (H := H) a label) (fun out cm' m => match cm' with | .sound env | .complete _ env => out.eval env = a.eval env | .causal b' => out.wfBelow b' m) cm n := by
  rw [← wp_circuit_eq]
  cases cm <;> exact (materialize_spec (F := VestaFp) (H := H) a label _ Std.WP.EStackEnd.mk).1 _ n ⟨hp, fun _ _ _ hq => hq⟩

private theorem condAssertEq_cwp {H : Type} (cond a b : Lin VestaFp) (label : String) (cm : CMode VestaFp H) (n : Nat)
    (hp : match cm with | .sound _ => True | .complete _ env => cond.eval env ≠ 0 → a.eval env = b.eval env | .causal false => True | .causal true => cond.noPub ∧ a.noPub ∧ b.noPub) :
    cwp (condAssertEq (H := H) cond a b label) (fun _ cm' _ => match cm' with | .sound env | .complete _ env => cond.eval env ≠ 0 → a.eval env = b.eval env | .causal _ => True) cm n := by
  rw [← wp_circuit_eq]
  cases cm with
  | sound _ => exact (condAssertEq_spec (F := VestaFp) (H := H) cond a b label _ Std.WP.EStackEnd.mk).1 _ n ⟨trivial, fun _ _ hq => hq⟩
  | complete _ _ => exact (condAssertEq_spec (F := VestaFp) (H := H) cond a b label _ Std.WP.EStackEnd.mk).1 _ n ⟨hp, fun _ _ hq => hq⟩
  | causal b' => cases b' <;> exact (condAssertEq_spec (F := VestaFp) (H := H) cond a b label _ Std.WP.EStackEnd.mk).1 _ n ⟨hp, fun _ _ hq => hq⟩

private theorem allocN_cwp {H : Type} (k : Nat) (gen : H → Env VestaFp → Vector VestaFp k) (cm : CMode VestaFp H) (n : Nat)
    (hp : match cm with | .sound _ | .complete _ _ => True | .causal b' => GenWf b' n gen) :
    cwp (allocN (F := VestaFp) (H := H) k gen) (fun ws cm' m => match cm' with | .sound _ => True | .complete h env => (∀ (i : Nat) (hi : i < k), ws[i].eval env = (gen h env)[i]) ∧ evalShape (In := Vec k) env ws = gen h env | .causal b' => AllWires.all (T := Vec k) (Lin.wfBelow b' m) ws) cm n := by
  rw [← wp_circuit_eq]
  cases cm <;> exact (allocN_spec (F := VestaFp) (H := H) k gen _ Std.WP.EStackEnd.mk).1 _ n ⟨hp, fun _ _ _ hq => hq⟩

namespace VMWP

scoped instance (priority := high) instWPVMCircuit {H α : Type} :
    Std.WP.WP (Circuit VestaFp H α) α (VMMode H → Nat → Prop) Std.WP.EStackEnd where
  trans c := { apply := fun post _ => vmwp c post }
  trans_monotone c := fun _ _ _ _ _ hpost mode n h => vmwp_monotone c (fun a m k hp => hpost a m k hp) mode n h

scoped instance (priority := high) instWPMonadVMCircuit {H : Type} :
    Std.WP.WPMonad (Circuit VestaFp H) (VMMode H → Nat → Prop) Std.WP.EStackEnd where
  toWP _ := instWPVMCircuit
  pure_le_wp_pure a post _ mode n hp := by
    cases mode with
    | sound _ _ => intro _ _; simpa [vmwp] using hp
    | complete _ _ => intro _; exact ⟨by simp [Circuit.ops_pure], by simpa [vmwp] using hp⟩
    | causal b => cases b with
      | false => exact ⟨by simp [Circuit.ops_pure], by simpa [vmwp] using hp⟩
      | true => exact ⟨Reloc.opsNoPub_pure n a, Reloc.opsAuxOnlyCausal_pure n a, by simpa [vmwp] using hp⟩
  bind_le_wp_bind c f post _ mode n hwp := vmwp_bind_le c f post mode n hwp

theorem wp_vm_eq {H α : Type} (c : Circuit VestaFp H α)
    (post : α → VMMode H → Nat → Prop) (eposts : Std.WP.EStackEnd) :
    Std.WP.wp c post eposts = vmwp c post := rfl

@[scoped spec] theorem seqRight_vm_spec {H α β : Type}
    (c1 : Circuit VestaFp H α) (c2 : Circuit VestaFp H β)
    (post : β → VMMode H → Nat → Prop) (eposts : Std.WP.EStackEnd) :
    Std.WP.Triple (c1 *> c2) (Std.WP.wp (c1 >>= fun _ => c2) post eposts) post eposts :=
  ⟨fun _ _ h => h⟩

@[scoped spec] theorem scope_vm_spec {H α : Type} (name : String) (c : Circuit VestaFp H α)
    (post : α → VMMode H → Nat → Prop) (eposts : Std.WP.EStackEnd) :
    Std.WP.Triple (scope name c) (Std.WP.wp c post eposts) post eposts := by
  constructor; intro mode n hpre; rw [wp_vm_eq] at hpre ⊢
  cases mode with
  | sound env qs =>
    intro hc hqs; rw [constraintsHold_scope] at hc
    simpa [output_scope, size_scope] using hpre hc (fun q hq => hqs q (mem_circuitPoseidonQueries_scope hq))
  | complete h env =>
    intro hh; rw [honest_scope] at hh; obtain ⟨hc, hp⟩ := hpre hh
    exact ⟨by rw [constraintsHold_scope]; exact hc, by simpa [output_scope, size_scope] using hp⟩
  | causal b => cases b with
    | false =>
      obtain ⟨hc, hp⟩ := hpre
      exact ⟨by rw [opsCausal_scope]; exact hc, by simpa [output_scope, size_scope] using hp⟩
    | true =>
      obtain ⟨hnp, hac, hp⟩ := hpre
      exact ⟨(Reloc.opsNoPub_scope (F := VestaFp) n name c).mpr hnp,
        (Reloc.opsAuxOnlyCausal_scope (F := VestaFp) n name c).mpr hac,
        by simpa [output_scope, size_scope] using hp⟩

/-- Universal lifter: lift any `S.RelocVerified g` with optional `.sound` query refinement `QS`
and `.complete` honest-output refinement `QC` into a `VMMode` `Std.WP.Triple`. -/
theorem vmSpec_of_reloc_refined {H : Type} {In Out : Type → Type}
    [Shape In] [Shape Out] [AllWires In] [AllWires Out] [LawfulShape In] [LawfulShape Out]
    {S : Spec VestaFp H In Out} {g : In (Lin VestaFp) → Circuit VestaFp H (Out (Lin VestaFp))}
    (hv : S.RelocVerified g) (x : In (Lin VestaFp))
    (QS : Env VestaFp → List (Vector VestaFp 5) → Out (Lin VestaFp) → Prop)
    (QC : H → Env VestaFp → Out (Lin VestaFp) → Prop)
    (hsound : ∀ n env qs, S.pre (evalShape env x) → ConstraintsHold env ((g x).ops n) →
      QuerySub (circuitPoseidonQueries env ((g x).ops n)) qs → QS env qs ((g x).output n))
    (hcomp : ∀ n h env, S.pre (evalShape env x) → S.advice h (evalShape env x) →
      Honest h env n ((g x).ops n) → ConstraintsHold env ((g x).ops n) → QC h env ((g x).output n))
    (post : Out (Lin VestaFp) → VMMode H → Nat → Prop) (eposts : Std.WP.EStackEnd) :
    Std.WP.Triple (g x)
      (fun mode n =>
        (match mode with
          | .sound env _ => S.pre (evalShape env x)
          | .complete h env => S.pre (evalShape env x) ∧ S.advice h (evalShape env x)
          | .causal b => AllWires.all (Lin.wfBelow b n) x) ∧
        ∀ out m, n ≤ m →
          (match mode with
            | .sound env qs => S.post (evalShape env x) (evalShape env out) ∧ QS env qs out
            | .complete h env => S.post (evalShape env x) (evalShape env out) ∧ QC h env out
            | .causal b => AllWires.all (Lin.wfBelow b m) out) →
          post out mode m)
      post eposts := by
  constructor; intro mode n ⟨hpre, hcont⟩; rw [wp_vm_eq]
  cases mode with
  | sound env qs =>
    intro hc hqs
    exact hcont _ _ (Nat.le_add_right n _) ⟨hv.sound n env x hpre hc, hsound n env qs hpre hc hqs⟩
  | complete h env =>
    intro hh
    have hc := hv.complete n h env x hpre.1 hpre.2 hh
    exact ⟨hc, hcont _ _ (Nat.le_add_right n _) ⟨hv.sound n env x hpre.1 hc, hcomp n h env hpre.1 hpre.2 hh hc⟩⟩
  | causal b => cases b with
    | false =>
      have ⟨hc, hout⟩ := hv.causal n x (LawfulShape.all_wfBelow_false_iff.mp hpre)
      exact ⟨hc, hcont _ _ (Nat.le_add_right n _) (LawfulShape.all_wfBelow_false_iff.mpr hout)⟩
    | true =>
      exact ⟨hv.noPub_ops n x hpre, hv.auxOnlyCausal n x hpre,
        hcont _ _ (Nat.le_add_right n _) (hv.out_wfBelow n x hpre)⟩

/-- Universal lifter: lift any `S.RelocVerified g` into a `VMMode` `Std.WP.Triple`. -/
theorem relocVerified_vmSpec {H : Type} {In Out : Type → Type}
    [Shape In] [Shape Out] [AllWires In] [AllWires Out] [LawfulShape In] [LawfulShape Out]
    {S : Spec VestaFp H In Out} {g : In (Lin VestaFp) → Circuit VestaFp H (Out (Lin VestaFp))}
    (hv : S.RelocVerified g) (x : In (Lin VestaFp))
    (post : Out (Lin VestaFp) → VMMode H → Nat → Prop) (eposts : Std.WP.EStackEnd) :
    Std.WP.Triple (g x)
      (fun mode n =>
        (match mode with
          | .sound env _ => S.pre (evalShape env x)
          | .complete h env => S.pre (evalShape env x) ∧ S.advice h (evalShape env x)
          | .causal b => AllWires.all (Lin.wfBelow b n) x) ∧
        ∀ out m, n ≤ m →
          (match mode with
            | .sound env _ | .complete _ env => S.post (evalShape env x) (evalShape env out)
            | .causal b => AllWires.all (Lin.wfBelow b m) out) →
          post out mode m)
      post eposts := by
  have h := vmSpec_of_reloc_refined hv x (fun _ _ _ => True) (fun _ _ _ => True)
    (fun _ _ _ _ _ _ => trivial) (fun _ _ _ _ _ _ _ => trivial) post eposts
  exact ⟨fun mode n ⟨hp, hc⟩ => h.1 mode n ⟨hp, fun out m hle hq => hc out m hle (by cases mode <;> first | exact hq.1 | exact hq)⟩⟩

/-- Universal lifter for `AssertSpec.RelocVerified` child assertion gadgets into `VMMode`. -/
theorem assertRelocVerified_vmSpec {H : Type} {In : Type → Type}
    [Shape In] [AllWires In] [LawfulShape In]
    {A : AssertSpec VestaFp H In} {g : In (Lin VestaFp) → Circuit VestaFp H Unit}
    (hv : A.RelocVerified g) (x : In (Lin VestaFp))
    (post : Unit → VMMode H → Nat → Prop) (eposts : Std.WP.EStackEnd) :
    Std.WP.Triple (g x)
      (fun mode n =>
        (match mode with
          | .sound env _ => A.pre (evalShape env x)
          | .complete h env => A.pre (evalShape env x) ∧ A.prop (evalShape env x) ∧ A.advice h (evalShape env x)
          | .causal b => AllWires.all (Lin.wfBelow b n) x) ∧
        ∀ m, n ≤ m → (match mode with | .sound env _ | .complete _ env => A.prop (evalShape env x) | .causal _ => True) →
          post () mode m)
      post eposts := by
  constructor; intro mode n ⟨hpre, hcont⟩; rw [wp_vm_eq]
  cases mode with
  | sound env _ => intro hc _; exact hcont _ (Nat.le_add_right n _) (hv.sound n env x hpre hc)
  | complete h env =>
    intro hh; have hc := hv.complete n h env x hpre.1 hpre.2.1 hpre.2.2 hh
    exact ⟨hc, hcont _ (Nat.le_add_right n _) (hv.sound n env x hpre.1 hc)⟩
  | causal b => cases b with
    | false => exact ⟨(hv.causal n x (LawfulShape.all_wfBelow_false_iff.mp hpre)).1, hcont _ (Nat.le_add_right n _) trivial⟩
    | true => exact ⟨hv.noPub_ops n x hpre, hv.auxOnlyCausal n x hpre, hcont _ (Nat.le_add_right n _) trivial⟩

/-- Lift any `CMode` `cwp` implication into `VMMode`. -/
private theorem vmTriple_of_cwp {H α : Type} {c : Circuit VestaFp H α}
    {P : CMode VestaFp H → Nat → Prop} {Q : α → CMode VestaFp H → Nat → Prop}
    (ht : ∀ cm n, P cm n → cwp c Q cm n)
    (post : α → VMMode H → Nat → Prop) (eposts : Std.WP.EStackEnd) :
    Std.WP.Triple c (fun mode n => P mode.toCMode n ∧ ∀ out m, n ≤ m → Q out mode.toCMode m → post out mode m) post eposts := by
  constructor; intro mode n ⟨hpre, hcont⟩; rw [wp_vm_eq]
  have hrun := ht mode.toCMode n hpre
  cases mode with
  | sound _ _ => intro hc _; exact hcont _ _ (Nat.le_add_right n _) (hrun hc)
  | complete _ _ => intro hh; obtain ⟨hc, hq⟩ := hrun hh; exact ⟨hc, hcont _ _ (Nat.le_add_right n _) hq⟩
  | causal b => cases b with
    | false => obtain ⟨hc, hq⟩ := hrun; exact ⟨hc, hcont _ _ (Nat.le_add_right n _) hq⟩
    | true => obtain ⟨hnp, hac, hq⟩ := hrun; exact ⟨hnp, hac, hcont _ _ (Nat.le_add_right n _) hq⟩

private theorem vmwp_sound_of_triple {H α : Type} (c : Circuit VestaFp H α)
    {P : Prop} (Q : α → Prop) {env : Env VestaFp} {qs : List (Vector VestaFp 5)} {n : Nat}
    (hp : P) (hc : ConstraintsHold env (c.ops n)) (hqs : QuerySub (circuitPoseidonQueries env (c.ops n)) qs)
    (ht : Std.WP.Triple c (fun cm k => cm = .sound env qs ∧ k = n ∧ P)
      (fun out cm _ => match cm with | .sound env' qs' => env' = env → qs' = qs → Q out | _ => True)
      Std.WP.EStackEnd.mk) :
    Q (c.output n) :=
  ht.1 (.sound env qs) n ⟨rfl, rfl, hp⟩ hc hqs rfl rfl

/-! ### Lifted Core & VM Primitive `@[scoped spec]` Triples over `VMMode` -/

@[scoped spec] theorem mul_vmSpec {H : Type} (a b : Lin VestaFp)
    (post : Lin VestaFp → VMMode H → Nat → Prop) (eposts : Std.WP.EStackEnd) :
    Std.WP.Triple (mul (H := H) a b)
      (fun mode n =>
        (match mode with | .sound _ _ | .complete _ _ => True | .causal b' => a.wfBelow b' n ∧ b.wfBelow b' n) ∧
        ∀ out m, n ≤ m → (match mode with | .sound env _ | .complete _ env => out.eval env = a.eval env * b.eval env | .causal b' => out.wfBelow b' m) → post out mode m)
      post eposts := by
  have h := vmTriple_of_cwp (mul_cwp (H := H) a b) post eposts
  exact ⟨fun mode n ⟨hp, hc⟩ => h.1 mode n ⟨by cases mode <;> exact hp, fun out m hle hq => hc out m hle (by cases mode <;> exact hq)⟩⟩

@[scoped spec] theorem select_vmSpec {H : Type} (cond a b : Lin VestaFp)
    (post : Lin VestaFp → VMMode H → Nat → Prop) (eposts : Std.WP.EStackEnd) :
    Std.WP.Triple (select (H := H) cond a b)
      (fun mode n =>
        (match mode with | .sound env _ | .complete _ env => IsBool (cond.eval env) | .causal b' => cond.wfBelow b' n ∧ a.wfBelow b' n ∧ b.wfBelow b' n) ∧
        ∀ out m, n ≤ m → (match mode with | .sound env _ | .complete _ env => out.eval env = if cond.eval env = 1 then a.eval env else b.eval env | .causal b' => out.wfBelow b' m) → post out mode m)
      post eposts := by
  have h := vmTriple_of_cwp (select_cwp (H := H) cond a b) post eposts
  exact ⟨fun mode n ⟨hp, hc⟩ => h.1 mode n ⟨by cases mode <;> exact hp, fun out m hle hq => hc out m hle (by cases mode <;> exact hq)⟩⟩

@[scoped spec] theorem materialize_vmSpec {H : Type} (a : Lin VestaFp) (label : String)
    (post : Lin VestaFp → VMMode H → Nat → Prop) (eposts : Std.WP.EStackEnd) :
    Std.WP.Triple (materialize (H := H) a label)
      (fun mode n =>
        (match mode with | .sound _ _ | .complete _ _ => True | .causal b' => a.wfBelow b' n) ∧
        ∀ out m, n ≤ m → (match mode with | .sound env _ | .complete _ env => out.eval env = a.eval env | .causal b' => out.wfBelow b' m) → post out mode m)
      post eposts := by
  have h := vmTriple_of_cwp (materialize_cwp (H := H) a label) post eposts
  exact ⟨fun mode n ⟨hp, hc⟩ => h.1 mode n ⟨by cases mode <;> exact hp, fun out m hle hq => hc out m hle (by cases mode <;> exact hq)⟩⟩

@[scoped spec] theorem condAssertEq_vmSpec {H : Type} (cond a b : Lin VestaFp) (label : String)
    (post : Unit → VMMode H → Nat → Prop) (eposts : Std.WP.EStackEnd) :
    Std.WP.Triple (condAssertEq (H := H) cond a b label)
      (fun mode n =>
        (match mode with | .sound _ _ => True | .complete _ env => cond.eval env ≠ 0 → a.eval env = b.eval env | .causal b' => cond.wfBelow b' n ∧ a.wfBelow b' n ∧ b.wfBelow b' n) ∧
        ∀ m, n ≤ m → (match mode with | .sound env _ | .complete _ env => cond.eval env ≠ 0 → a.eval env = b.eval env | .causal _ => True) → post () mode m)
      post eposts := by
  have h := vmTriple_of_cwp (condAssertEq_cwp (H := H) cond a b label) post eposts
  exact ⟨fun mode n ⟨hp, hc⟩ => h.1 mode n ⟨by cases mode with | sound _ _ => trivial | complete _ _ => exact hp | causal b' => cases b' with | false => trivial | true => exact ⟨hp.1.1, hp.2.1.1, hp.2.2.1⟩, fun _ m hle hq => hc m hle (by cases mode <;> exact hq)⟩⟩

@[scoped spec] theorem allocN_vmSpec {H : Type} (k : Nat) (gen : H → Env VestaFp → Vector VestaFp k)
    (post : Vector (Lin VestaFp) k → VMMode H → Nat → Prop) (eposts : Std.WP.EStackEnd) :
    Std.WP.Triple (allocN k gen)
      (fun mode n =>
        (match mode with | .sound _ _ | .complete _ _ => True | .causal b' => GenWf b' n gen) ∧
        ∀ ws m, n ≤ m → (match mode with | .sound _ _ => True | .complete h env => (∀ (i : Nat) (hi : i < k), ws[i].eval env = (gen h env)[i]) ∧ evalShape (In := Vec k) env ws = gen h env | .causal b' => AllWires.all (T := Vec k) (Lin.wfBelow b' m) ws) → post ws mode m)
      post eposts := by
  have h := vmTriple_of_cwp (allocN_cwp (H := H) k gen) post eposts
  exact ⟨fun mode n ⟨hp, hc⟩ => h.1 mode n ⟨by cases mode <;> exact hp, fun ws m hle hq => hc ws m hle (by cases mode <;> exact hq)⟩⟩

@[scoped spec] theorem isEqual_vmSpec {H : Type} (a b : Lin VestaFp)
    (post : Lin VestaFp → VMMode H → Nat → Prop) (eposts : Std.WP.EStackEnd) :
    Std.WP.Triple (isEqual (H := H) a b)
      (fun mode n => (match mode with | .sound _ _ => True | .complete _ _ => True ∧ True | .causal b' => a.wfBelow b' n ∧ b.wfBelow b' n) ∧
        ∀ out m, n ≤ m → (match mode with | .sound env _ | .complete _ env => out.eval env = if a.eval env = b.eval env then 1 else 0 | .causal b' => out.wfBelow b' m) → post out mode m)
      post eposts := relocVerified_vmSpec (isEqual_relocVerified (F := VestaFp) (H := H)) (a, b) post eposts

@[scoped spec] theorem isZero_vmSpec {H : Type} (a : Lin VestaFp)
    (post : Lin VestaFp → VMMode H → Nat → Prop) (eposts : Std.WP.EStackEnd) :
    Std.WP.Triple (isZero (H := H) a)
      (fun mode n => (match mode with | .sound _ _ => True | .complete _ _ => True ∧ True | .causal b' => a.wfBelow b' n) ∧
        ∀ out m, n ≤ m → (match mode with | .sound env _ | .complete _ env => out.eval env = if a.eval env = 0 then 1 else 0 | .causal b' => out.wfBelow b' m) → post out mode m)
      post eposts := relocVerified_vmSpec (isZero_relocVerified (F := VestaFp) (H := H)) a post eposts

@[scoped spec] theorem boolAnd_vmSpec {H : Type} (a b : Lin VestaFp)
    (post : Lin VestaFp → VMMode H → Nat → Prop) (eposts : Std.WP.EStackEnd) :
    Std.WP.Triple (boolAnd (H := H) a b)
      (fun mode n => (match mode with | .sound env _ => IsBool (a.eval env) ∧ IsBool (b.eval env) | .complete _ env => (IsBool (a.eval env) ∧ IsBool (b.eval env)) ∧ True | .causal b' => a.wfBelow b' n ∧ b.wfBelow b' n) ∧
        ∀ out m, n ≤ m → (match mode with | .sound env _ | .complete _ env => out.eval env = if a.eval env = 1 ∧ b.eval env = 1 then 1 else 0 | .causal b' => out.wfBelow b' m) → post out mode m)
      post eposts := relocVerified_vmSpec (boolAnd_relocVerified (F := VestaFp) (H := H)) (a, b) post eposts

@[scoped spec] theorem divUnchecked_vmSpec {H : Type} (a b : Lin VestaFp)
    (post : Lin VestaFp → VMMode H → Nat → Prop) (eposts : Std.WP.EStackEnd) :
    Std.WP.Triple (divUnchecked (H := H) a b)
      (fun mode n => (match mode with | .sound env _ => b.eval env ≠ 0 | .complete _ env => b.eval env ≠ 0 ∧ True | .causal b' => a.wfBelow b' n ∧ b.wfBelow b' n) ∧
        ∀ out m, n ≤ m → (match mode with | .sound env _ | .complete _ env => out.eval env = a.eval env / b.eval env | .causal b' => out.wfBelow b' m) → post out mode m)
      post eposts := relocVerified_vmSpec (divUnchecked_relocVerified (F := VestaFp) (H := H)) (a, b) post eposts

@[scoped spec] theorem condSwap_vmSpec {H : Type} (cond a b : Lin VestaFp)
    (post : Lin VestaFp × Lin VestaFp → VMMode H → Nat → Prop) (eposts : Std.WP.EStackEnd) :
    Std.WP.Triple (condSwap (H := H) cond a b)
      (fun mode n => (match mode with | .sound env _ => IsBool (cond.eval env) | .complete _ env => IsBool (cond.eval env) ∧ True | .causal b' => cond.wfBelow b' n ∧ a.wfBelow b' n ∧ b.wfBelow b' n) ∧
        ∀ out m, n ≤ m → (match mode with | .sound env _ | .complete _ env => (out.1.eval env, out.2.eval env) = if cond.eval env = 1 then (b.eval env, a.eval env) else (a.eval env, b.eval env) | .causal b' => out.1.wfBelow b' m ∧ out.2.wfBelow b' m) → post out mode m)
      post eposts := relocVerified_vmSpec (condSwap_relocVerified (F := VestaFp) (H := H)) (cond, a, b) post eposts

@[scoped spec] theorem assertOneHotStrict_vmSpec {H : Type} (xs : List (Lin VestaFp))
    (post : Unit → VMMode H → Nat → Prop) (eposts : Std.WP.EStackEnd) :
    Std.WP.Triple (assertOneHotStrict (H := H) xs)
      (fun mode n =>
        (match mode with | .sound _ _ => True | .complete _ env => (∀ x ∈ xs.map (Lin.eval env), IsBool x) ∧ (xs.map (Lin.eval env)).sum = 1 ∧ xs.length ≤ FieldModel.modulus VestaFp | .causal b' => ∀ x ∈ xs, x.wfBelow b' n) ∧
        ∀ m, n ≤ m → (match mode with | .sound env _ | .complete _ env => (∀ x ∈ xs.map (Lin.eval env), IsBool x) ∧ (xs.map (Lin.eval env)).sum = 1 ∧ xs.length ≤ FieldModel.modulus VestaFp | .causal _ => True) → post () mode m)
      post eposts := by
  have h := assertRelocVerified_vmSpec (assertOneHotStrict_relocVerified (F := VestaFp) (H := H)) xs post eposts
  have hev : ∀ env, evalShape (In := ListOf Single) env xs = xs.map (Lin.eval env) := fun _ => rfl
  refine ⟨fun mode n ⟨hp, hc⟩ => ?_⟩
  cases mode with
  | sound env qs =>
    exact h.1 (.sound env qs) n ⟨trivial, fun m hle hq => hc m hle (by
      simpa only [assertOneHotStrictSpec, hev, List.length_map] using hq)⟩
  | complete h' env =>
    exact h.1 (.complete h' env) n ⟨⟨trivial, by
      simpa only [assertOneHotStrictSpec, hev, List.length_map] using hp, trivial⟩,
      fun m hle hq => hc m hle (by
        simpa only [assertOneHotStrictSpec, hev, List.length_map] using hq)⟩
  | causal b' => exact h.1 (.causal b') n ⟨hp, fun m hle hq => hc m hle hq⟩

@[scoped spec] theorem caseSelect_vmSpec {H : Type} (cases : List (Lin VestaFp × Lin VestaFp))
    (post : Lin VestaFp → VMMode H → Nat → Prop) (eposts : Std.WP.EStackEnd) :
    Std.WP.Triple (caseSelect (H := H) cases)
      (fun mode n => (match mode with | .sound _ _ => True | .complete _ _ => True ∧ True | .causal b' => AllWires.all (T := ListOf Pair) (Lin.wfBelow b' n) cases) ∧
        ∀ out m, n ≤ m → (match mode with | .sound env _ | .complete _ env => out.eval env = weightedSum (evalShape (In := ListOf Pair) env cases) | .causal b' => out.wfBelow b' m) → post out mode m)
      post eposts := relocVerified_vmSpec (caseSelect_relocVerified (F := VestaFp) (H := H)) cases post eposts

@[scoped spec] theorem caseSelectOneHot_vmSpec {H : Type} (cases : List (Lin VestaFp × Lin VestaFp))
    (post : Lin VestaFp → VMMode H → Nat → Prop) (eposts : Std.WP.EStackEnd) :
    Std.WP.Triple (caseSelectOneHot (H := H) cases)
      (fun mode n => (match mode with | .sound env _ => (caseSelectOneHotSpec (F := VestaFp) (H := H)).pre (evalShape (In := ListOf Pair) env cases) | .complete _ env => (caseSelectOneHotSpec (F := VestaFp) (H := H)).pre (evalShape (In := ListOf Pair) env cases) ∧ True | .causal b' => AllWires.all (T := ListOf Pair) (Lin.wfBelow b' n) cases) ∧
        ∀ out m, n ≤ m → (match mode with | .sound env _ | .complete _ env => out.eval env = weightedSum (evalShape (In := ListOf Pair) env cases) | .causal b' => out.wfBelow b' m) → post out mode m)
      post eposts := relocVerified_vmSpec (caseSelectOneHot_relocVerified (F := VestaFp) (H := H)) cases post eposts

@[scoped spec] theorem selectPtr_vmSpec {H : Type} (cond : Lin VestaFp) (a b : Ptr (Lin VestaFp))
    (post : Ptr (Lin VestaFp) → VMMode H → Nat → Prop) (eposts : Std.WP.EStackEnd) :
    Std.WP.Triple (VM.selectPtr (H := H) cond a b)
      (fun mode n => (match mode with | .sound env _ => IsBool (cond.eval env) | .complete _ env => IsBool (cond.eval env) ∧ True | .causal b' => cond.wfBelow b' n ∧ AllWires.all (T := Ptr) (Lin.wfBelow b' n) a ∧ AllWires.all (T := Ptr) (Lin.wfBelow b' n) b) ∧
        ∀ out m, n ≤ m → (match mode with | .sound env _ | .complete _ env => evalShape (In := Ptr) env out = if cond.eval env = 1 then evalShape (In := Ptr) env a else evalShape (In := Ptr) env b | .causal b' => AllWires.all (T := Ptr) (Lin.wfBelow b' m) out) → post out mode m)
      post eposts := relocVerified_vmSpec (selectPtr_relocVerified (H := H)) (cond, a, b) post eposts

@[scoped spec] theorem caseSelectPtr_vmSpec {H : Type} (cases : List (Lin VestaFp × Ptr (Lin VestaFp)))
    (post : Ptr (Lin VestaFp) → VMMode H → Nat → Prop) (eposts : Std.WP.EStackEnd) :
    Std.WP.Triple (caseSelectPtr (H := H) cases)
      (fun mode n => (match mode with | .sound _ _ => True | .complete _ _ => True ∧ True | .causal b' => AllWires.all (T := ListOf (Both Single Ptr)) (Lin.wfBelow b' n) cases) ∧
        ∀ out m, n ≤ m → (match mode with | .sound env _ | .complete _ env => evalShape (In := Ptr) env out = weightedSumPtr (evalShape (In := ListOf (Both Single Ptr)) env cases) | .causal b' => AllWires.all (T := Ptr) (Lin.wfBelow b' m) out) → post out mode m)
      post eposts := relocVerified_vmSpec (caseSelectPtr_relocVerified (H := H)) cases post eposts

@[scoped spec] theorem caseSelectOneHotPtr_vmSpec {H : Type} (cases : List (Lin VestaFp × Ptr (Lin VestaFp)))
    (post : Ptr (Lin VestaFp) → VMMode H → Nat → Prop) (eposts : Std.WP.EStackEnd) :
    Std.WP.Triple (caseSelectOneHotPtr (H := H) cases)
      (fun mode n => (match mode with | .sound env _ => (caseSelectOneHotPtrSpec (H := H)).pre (evalShape (In := ListOf (Both Single Ptr)) env cases) | .complete _ env => (caseSelectOneHotPtrSpec (H := H)).pre (evalShape (In := ListOf (Both Single Ptr)) env cases) ∧ True | .causal b' => AllWires.all (T := ListOf (Both Single Ptr)) (Lin.wfBelow b' n) cases) ∧
        ∀ out m, n ≤ m → (match mode with | .sound env _ | .complete _ env => evalShape (In := Ptr) env out = weightedSumPtr (evalShape (In := ListOf (Both Single Ptr)) env cases) | .causal b' => AllWires.all (T := Ptr) (Lin.wfBelow b' m) out) → post out mode m)
      post eposts := relocVerified_vmSpec (caseSelectOneHotPtr_relocVerified (H := H)) cases post eposts

@[scoped spec] theorem caseSelectOneHotStepOut_vmSpec {H : Type} (cases : List (Lin VestaFp × StepOut (Lin VestaFp)))
    (post : StepOut (Lin VestaFp) → VMMode H → Nat → Prop) (eposts : Std.WP.EStackEnd) :
    Std.WP.Triple (caseSelectOneHotStepOut (H := H) cases)
      (fun mode n => (match mode with | .sound env _ => (caseSelectOneHotStepOutSpec (H := H)).pre (evalShape (In := ListOf (Both Single StepOut)) env cases) | .complete _ env => (caseSelectOneHotStepOutSpec (H := H)).pre (evalShape (In := ListOf (Both Single StepOut)) env cases) ∧ True | .causal b' => AllWires.all (T := ListOf (Both Single StepOut)) (Lin.wfBelow b' n) cases) ∧
        ∀ out m, n ≤ m → (match mode with | .sound env _ | .complete _ env => evalShape (In := StepOut) env out = weightedSumStepOut (evalShape (In := ListOf (Both Single StepOut)) env cases) | .causal b' => AllWires.all (T := StepOut) (Lin.wfBelow b' m) out) → post out mode m)
      post eposts := relocVerified_vmSpec (caseSelectOneHotStepOut_relocVerified (H := H)) cases post eposts

@[scoped spec] theorem u64Truncate_vmSpec {H : Type} (active x : Lin VestaFp)
    (post : Lin VestaFp → VMMode H → Nat → Prop) (eposts : Std.WP.EStackEnd) :
    Std.WP.Triple (u64Truncate (H := H) active x 255)
      (fun mode n => (match mode with | .sound env _ => IsBool (active.eval env) | .complete _ env => IsBool (active.eval env) ∧ True | .causal b' => active.wfBelow b' n ∧ x.wfBelow b' n) ∧
        ∀ out m, n ≤ m → (match mode with | .sound env _ | .complete _ env => out.eval env = if active.eval env = 1 then VestaFp.ofNat ((x.eval env).toNat % 2 ^ 64) else 0 | .causal b' => out.wfBelow b' m) → post out mode m)
      post eposts := relocVerified_vmSpec (u64Truncate_relocVerified (F := VestaFp) (H := H) 255 (by omega) vestaFp_mod_ge_64 vestaFp_mod_le_255) (active, x) post eposts

@[scoped spec] theorem u64ArithPool_vmSpec {H : Type}
    (actAdd actSub actMul actDiv a b subA subB : Lin VestaFp)
    (post : Lin VestaFp × Lin VestaFp × Lin VestaFp → VMMode H → Nat → Prop) (eposts : Std.WP.EStackEnd) :
    Std.WP.Triple (u64ArithPool (H := H) actAdd actSub actMul actDiv a b subA subB)
      (fun mode n =>
        (match mode with
          | .sound env _ => (u64ArithPoolSpec (F := VestaFp) (H := H)).pre ((actAdd.eval env, actSub.eval env, actMul.eval env, actDiv.eval env), (a.eval env, b.eval env, subA.eval env, subB.eval env))
          | .complete _ env => (u64ArithPoolSpec (F := VestaFp) (H := H)).pre ((actAdd.eval env, actSub.eval env, actMul.eval env, actDiv.eval env), (a.eval env, b.eval env, subA.eval env, subB.eval env)) ∧ True
          | .causal b' => (actAdd.wfBelow b' n ∧ actSub.wfBelow b' n ∧ actMul.wfBelow b' n ∧ actDiv.wfBelow b' n) ∧ (a.wfBelow b' n ∧ b.wfBelow b' n ∧ subA.wfBelow b' n ∧ subB.wfBelow b' n)) ∧
        ∀ out m, n ≤ m → (match mode with
          | .sound env _ | .complete _ env => (u64ArithPoolSpec (F := VestaFp) (H := H)).post ((actAdd.eval env, actSub.eval env, actMul.eval env, actDiv.eval env), (a.eval env, b.eval env, subA.eval env, subB.eval env)) (out.1.eval env, out.2.1.eval env, out.2.2.eval env)
          | .causal b' => out.1.wfBelow b' m ∧ out.2.1.wfBelow b' m ∧ out.2.2.wfBelow b' m) → post out mode m)
      post eposts := relocVerified_vmSpec (u64ArithPool_relocVerified (F := VestaFp) (H := H) vestaFp_mod_ge_129) ((actAdd, actSub, actMul, actDiv), (a, b, subA, subB)) post eposts

@[scoped spec] theorem condAssertValTag_vmSpec {H : Type} (active tag : Lin VestaFp)
    (post : Unit → VMMode H → Nat → Prop) (eposts : Std.WP.EStackEnd) :
    Std.WP.Triple (condAssertValTag (H := H) active tag)
      (fun mode n => (match mode with | .sound env _ => IsBool (active.eval env) | .complete _ env => IsBool (active.eval env) ∧ (active.eval env = 1 → (tag.eval env).toNat < 8) | .causal b' => active.wfBelow b' n ∧ tag.wfBelow b' n) ∧
        ∀ m, n ≤ m → (match mode with | .sound env _ | .complete _ env => active.eval env = 1 → (tag.eval env).toNat < 8 | .causal _ => True) → post () mode m)
      post eposts := by
  have h := relocVerified_vmSpec (condAssertValTag_relocVerified (F := VestaFp) (H := H) vestaFp_mod_ge_3) (active, tag) post eposts
  exact ⟨fun mode n ⟨hp, hc⟩ => h.1 mode n ⟨hp, fun _ m hle hq => hc m hle (by cases mode <;> exact hq)⟩⟩

@[scoped spec] theorem condAssertNilCanon_vmSpec {H : Type} (active : Lin VestaFp) (p : Ptr (Lin VestaFp))
    (post : Unit → VMMode H → Nat → Prop) (eposts : Std.WP.EStackEnd) :
    Std.WP.Triple (condAssertNilCanon (H := H) active p)
      (fun mode n => (match mode with | .sound env _ => IsBool (active.eval env) | .complete _ env => IsBool (active.eval env) ∧ (active.eval env = 1 → p.tag.eval env = 0 → p.hash.eval env = 0) | .causal b' => active.wfBelow b' n ∧ AllWires.all (T := Ptr) (Lin.wfBelow b' n) p) ∧
        ∀ m, n ≤ m → (match mode with | .sound env _ | .complete _ env => active.eval env = 1 → p.tag.eval env = 0 → p.hash.eval env = 0 | .causal _ => True) → post () mode m)
      post eposts := by
  have h := relocVerified_vmSpec (condAssertNilCanon_relocVerified (F := VestaFp) (H := H)) (active, p) post eposts
  exact ⟨fun mode n ⟨hp, hc⟩ => h.1 mode n ⟨hp, fun _ m hle hq => hc m hle (by cases mode <;> exact hq)⟩⟩

@[scoped spec] theorem condU64HashGate_vmSpec {H : Type} (active : Lin VestaFp) (u64Tag : VestaFp) (p : Ptr (Lin VestaFp))
    (post : Lin VestaFp → VMMode H → Nat → Prop) (eposts : Std.WP.EStackEnd) :
    Std.WP.Triple (condU64HashGate (H := H) active u64Tag p)
      (fun mode n => (match mode with | .sound env _ => IsBool (active.eval env) | .complete _ env => IsBool (active.eval env) ∧ True | .causal b' => active.wfBelow b' n ∧ AllWires.all (T := Ptr) (Lin.wfBelow b' n) p) ∧
        ∀ out m, n ≤ m → (match mode with | .sound env _ | .complete _ env => out.eval env = if active.eval env = 1 ∧ p.tag.eval env = u64Tag then p.hash.eval env else 0 | .causal b' => out.wfBelow b' m) → post out mode m)
      post eposts := relocVerified_vmSpec (condU64HashGate_relocVerified (F := VestaFp) (H := H) u64Tag) (active, p) post eposts

/-! ### Semantic `PoseidonPort` Coprocessor `@[scoped spec]` Triples (`G2d`) -/

@[scoped spec] theorem poseidonPermCompactGadget_vmSpec {H : Type} (state : Vector (Lin VestaFp) 5)
    (post : Vector (Lin VestaFp) 5 → VMMode H → Nat → Prop) (eposts : Std.WP.EStackEnd) :
    Std.WP.Triple (poseidonPermCompactGadget (H := H) Lang.poseidonT5Params state)
      (fun mode n =>
        (match mode with | .sound _ _ | .complete _ _ => True | .causal b' => AllWires.all (T := Vec 5) (Lin.wfBelow b' n) state) ∧
        ∀ out m, n ≤ m → (match mode with
          | .sound env qs => evalShape (In := Vec 5) env out = poseidonPerm Lang.poseidonT5Params (evalShape (In := Vec 5) env state) ∧
              (IsActiveDomainTag (state[0].eval env) → #v[state[0].eval env, state[1].eval env, state[2].eval env, state[3].eval env, state[4].eval env] ∈ qs)
          | .complete _ env => evalShape (In := Vec 5) env out = poseidonPerm Lang.poseidonT5Params (evalShape (In := Vec 5) env state)
          | .causal b' => AllWires.all (T := Vec 5) (Lin.wfBelow b' m) out) → post out mode m)
      post eposts := by
  have h := vmSpec_of_reloc_refined (poseidonPermCompactGadget_relocVerified (F := VestaFp) (H := H) Lang.poseidonT5Params) state
    (fun env qs _ => IsActiveDomainTag (state[0].eval env) → #v[state[0].eval env, state[1].eval env, state[2].eval env, state[3].eval env, state[4].eval env] ∈ qs)
    (fun _ _ _ => True)
    (fun n env qs _ _ hqs htag => hqs _ (poseidonPermCompactGadget_query_mem (H := H) n env state htag))
    (fun _ _ _ _ _ _ _ => trivial) post eposts
  exact ⟨fun mode n ⟨hp, hc⟩ => h.1 mode n ⟨by cases mode <;> first | exact ⟨trivial, trivial⟩ | exact hp,
    fun out m hle hq => hc out m hle (by cases mode <;> first | exact hq.1 | exact hq)⟩⟩

@[scoped spec] theorem poseidonHashPtrsCompact_vmSpec {H : Type} (a b : Ptr (Lin VestaFp))
    (post : Lin VestaFp → VMMode H → Nat → Prop) (eposts : Std.WP.EStackEnd) :
    Std.WP.Triple (poseidonHashPtrsCompact (H := H) Lang.poseidonT5Params a b)
      (fun mode n =>
        (match mode with | .sound _ _ | .complete _ _ => True | .causal b' => AllWires.all (T := Ptr) (Lin.wfBelow b' n) a ∧ AllWires.all (T := Ptr) (Lin.wfBelow b' n) b) ∧
        ∀ out m, n ≤ m → (match mode with
          | .sound env qs => out.eval env = Lang.hashPair (evalShape (In := Ptr) env a) (evalShape (In := Ptr) env b) ∧
              pairPermInput (evalShape (In := Ptr) env a) (evalShape (In := Ptr) env b) ∈ qs
          | .complete _ env => out.eval env = Lang.hashPair (evalShape (In := Ptr) env a) (evalShape (In := Ptr) env b)
          | .causal b' => out.wfBelow b' m) → post out mode m)
      post eposts := by
  have h := vmSpec_of_reloc_refined (poseidonHashPtrsCompact_relocVerified (F := VestaFp) (H := H) Lang.poseidonT5Params) (a, b)
    (fun env qs _ => pairPermInput (evalShape (In := Ptr) env a) (evalShape (In := Ptr) env b) ∈ qs)
    (fun _ _ _ => True)
    (fun n env qs _ hc hqs => vmwp_sound_of_triple (poseidonHashPtrsCompact (H := H) Lang.poseidonT5Params a b)
      (fun _ => pairPermInput (evalShape (In := Ptr) env a) (evalShape (In := Ptr) env b) ∈ qs) trivial hc hqs (by
        unfold poseidonHashPtrsCompact; sym =>
          vcgen [scope_vm_spec, poseidonPermCompactGadget_vmSpec]
          all_goals tactic =>
            rcases ‹_ = VMMode.sound env qs ∧ _ = n ∧ True› with ⟨rfl, rfl, _⟩; dsimp only at *
            first
            | done
            | (intro _ _
               have hQ := ‹evalShape (In := Vec 5) env _ = poseidonPerm _ _ ∧ _›
               simpa [pairPermInput, evalShape_ptr, Lin.eval_const] using hQ.2 (Or.inl (by simp)))))
    (fun _ _ _ _ _ _ _ => trivial) post eposts
  exact ⟨fun mode n ⟨hp, hc⟩ => h.1 mode n ⟨by cases mode <;> first | exact ⟨trivial, trivial⟩ | exact hp,
    fun out m hle hq => hc out m hle (by cases mode <;> first | exact hq.1 | exact hq)⟩⟩

@[scoped spec] theorem poseidonCommHashCompact_vmSpec {H : Type} (secret : Lin VestaFp) (payload : Ptr (Lin VestaFp))
    (post : Lin VestaFp → VMMode H → Nat → Prop) (eposts : Std.WP.EStackEnd) :
    Std.WP.Triple (poseidonCommHashCompact (H := H) Lang.poseidonT5Params secret payload)
      (fun mode n =>
        (match mode with | .sound _ _ | .complete _ _ => True | .causal b' => secret.wfBelow b' n ∧ AllWires.all (T := Ptr) (Lin.wfBelow b' n) payload) ∧
        ∀ out m, n ≤ m → (match mode with
          | .sound env qs => out.eval env = Lang.poseidonCommHash (secret.eval env) (evalShape (In := Ptr) env payload) ∧
              commPermInput (secret.eval env) (evalShape (In := Ptr) env payload) ∈ qs
          | .complete _ env => out.eval env = Lang.poseidonCommHash (secret.eval env) (evalShape (In := Ptr) env payload)
          | .causal b' => out.wfBelow b' m) → post out mode m)
      post eposts := by
  have h := vmSpec_of_reloc_refined (poseidonCommHashCompact_relocVerified (F := VestaFp) (H := H) Lang.poseidonT5Params) (secret, payload)
    (fun env qs _ => commPermInput (secret.eval env) (evalShape (In := Ptr) env payload) ∈ qs)
    (fun _ _ _ => True)
    (fun n env qs _ hc hqs => vmwp_sound_of_triple (poseidonCommHashCompact (H := H) Lang.poseidonT5Params secret payload)
      (fun _ => commPermInput (secret.eval env) (evalShape (In := Ptr) env payload) ∈ qs) trivial hc hqs (by
        unfold poseidonCommHashCompact; sym =>
          vcgen [scope_vm_spec, poseidonPermCompactGadget_vmSpec]
          all_goals tactic =>
            rcases ‹_ = VMMode.sound env qs ∧ _ = n ∧ True› with ⟨rfl, rfl, _⟩; dsimp only at *
            first
            | done
            | (intro _ _
               have hQ := ‹evalShape (In := Vec 5) env _ = poseidonPerm _ _ ∧ _›
               simpa [commPermInput, evalShape_ptr, Lin.eval_const, Lin.eval_zero] using hQ.2 (Or.inr (Or.inl (by simp))))))
    (fun _ _ _ _ _ _ _ => trivial) post eposts
  exact ⟨fun mode n ⟨hp, hc⟩ => h.1 mode n ⟨by cases mode <;> first | exact ⟨trivial, trivial⟩ | exact hp,
    fun out m hle hq => hc out m hle (by cases mode <;> first | exact hq.1 | exact hq)⟩⟩

@[scoped spec] theorem condUnconsPair_vmSpec {H : Type} (proj : H → Store)
    (active : Lin VestaFp) (expectedTag : VestaFp) (p : Ptr (Lin VestaFp))
    (post : Ptr (Lin VestaFp) × Ptr (Lin VestaFp) → VMMode H → Nat → Prop) (eposts : Std.WP.EStackEnd) :
    Std.WP.Triple (condUnconsPair (H := H) proj Lang.poseidonT5Params active expectedTag p)
      (fun mode n =>
        (match mode with
          | .sound _ _ => True
          | .complete h env => active.eval env = 0 ∨ (active.eval env = 1 ∧ p.tag.eval env = expectedTag ∧
              ∃ a b, (proj h).pairs[p.hash.eval env]? = some (a, b) ∧ Lang.hashPair a b = p.hash.eval env)
          | .causal b' => active.wfBelow b' n ∧ AllWires.all (T := Ptr) (Lin.wfBelow b' n) p) ∧
        ∀ out m, n ≤ m → (match mode with
          | .sound env qs => (active.eval env = 1 → p.tag.eval env = expectedTag ∧
              Lang.hashPair (evalShape (In := Ptr) env out.1) (evalShape (In := Ptr) env out.2) = p.hash.eval env) ∧
              pairPermInput (evalShape (In := Ptr) env out.1) (evalShape (In := Ptr) env out.2) ∈ qs
          | .complete h env => (active.eval env = 1 → p.tag.eval env = expectedTag ∧
              Lang.hashPair (evalShape (In := Ptr) env out.1) (evalShape (In := Ptr) env out.2) = p.hash.eval env) ∧
              (∀ a b, active.eval env = 1 → (proj h).pairs[p.hash.eval env]? = some (a, b) →
                evalShape (In := Ptr) env out.1 = a ∧ evalShape (In := Ptr) env out.2 = b)
          | .causal b' => AllWires.all (T := Ptr) (Lin.wfBelow b' m) out.1 ∧ AllWires.all (T := Ptr) (Lin.wfBelow b' m) out.2) → post out mode m)
      post eposts := by
  have h := vmSpec_of_reloc_refined (condUnconsPair_relocVerified (F := VestaFp) (H := H) proj Lang.poseidonT5Params expectedTag) (active, p)
    (fun env qs out => pairPermInput (evalShape (In := Ptr) env out.1) (evalShape (In := Ptr) env out.2) ∈ qs)
    (fun h env out => ∀ a b, active.eval env = 1 → (proj h).pairs[p.hash.eval env]? = some (a, b) →
      evalShape (In := Ptr) env out.1 = a ∧ evalShape (In := Ptr) env out.2 = b)
    (fun n env qs _ hc hqs => vmwp_sound_of_triple (condUnconsPair (H := H) proj Lang.poseidonT5Params active expectedTag p)
      (fun out => pairPermInput (evalShape (In := Ptr) env out.1) (evalShape (In := Ptr) env out.2) ∈ qs) trivial hc hqs (by
        unfold condUnconsPair; sym =>
          vcgen [scope_vm_spec, seqRight_vm_spec, allocN_vmSpec, poseidonHashPtrsCompact_vmSpec, condAssertEq_vmSpec]
          all_goals tactic =>
            rcases ‹_ = VMMode.sound env qs ∧ _ = n ∧ True› with ⟨rfl, rfl, _⟩; dsimp only at *
            first | done | (intro _ _; exact (‹_ = Lang.hashPair _ _ ∧ _›).2)))
    (fun n h env _ _ hh _ a b hact hpair => by
      have hOut := condUnconsPair_honest_output (F := VestaFp) (H := H) proj Lang.poseidonT5Params expectedTag n h env active p a b hact hpair hh
      exact ⟨congrArg Prod.fst hOut, congrArg Prod.snd hOut⟩) post eposts
  exact ⟨fun mode n ⟨hp, hc⟩ => h.1 mode n ⟨by cases mode <;> first | exact ⟨trivial, hp⟩ | exact hp, hc⟩⟩

@[scoped spec] theorem condUnconsHash_vmSpec {H : Type} (proj : H → Store) (active pHash : Lin VestaFp)
    (post : Ptr (Lin VestaFp) × Ptr (Lin VestaFp) → VMMode H → Nat → Prop) (eposts : Std.WP.EStackEnd) :
    Std.WP.Triple (condUnconsHash (H := H) proj Lang.poseidonT5Params active pHash)
      (fun mode n =>
        (match mode with
          | .sound _ _ => True
          | .complete h env => active.eval env = 0 ∨ (active.eval env = 1 ∧
              ∃ a b, (proj h).pairs[pHash.eval env]? = some (a, b) ∧ Lang.hashPair a b = pHash.eval env)
          | .causal b' => active.wfBelow b' n ∧ pHash.wfBelow b' n) ∧
        ∀ out m, n ≤ m → (match mode with
          | .sound env qs => (active.eval env = 1 → Lang.hashPair (evalShape (In := Ptr) env out.1) (evalShape (In := Ptr) env out.2) = pHash.eval env) ∧
              pairPermInput (evalShape (In := Ptr) env out.1) (evalShape (In := Ptr) env out.2) ∈ qs
          | .complete h env => (active.eval env = 1 → Lang.hashPair (evalShape (In := Ptr) env out.1) (evalShape (In := Ptr) env out.2) = pHash.eval env) ∧
              (∀ a b, active.eval env = 1 → (proj h).pairs[pHash.eval env]? = some (a, b) →
                evalShape (In := Ptr) env out.1 = a ∧ evalShape (In := Ptr) env out.2 = b)
          | .causal b' => AllWires.all (T := Ptr) (Lin.wfBelow b' m) out.1 ∧ AllWires.all (T := Ptr) (Lin.wfBelow b' m) out.2) → post out mode m)
      post eposts := by
  have h := vmSpec_of_reloc_refined (condUnconsHash_relocVerified (F := VestaFp) (H := H) proj Lang.poseidonT5Params) (active, pHash)
    (fun env qs out => pairPermInput (evalShape (In := Ptr) env out.1) (evalShape (In := Ptr) env out.2) ∈ qs)
    (fun h env out => ∀ a b, active.eval env = 1 → (proj h).pairs[pHash.eval env]? = some (a, b) →
      evalShape (In := Ptr) env out.1 = a ∧ evalShape (In := Ptr) env out.2 = b)
    (fun n env qs _ hc hqs => vmwp_sound_of_triple (condUnconsHash (H := H) proj Lang.poseidonT5Params active pHash)
      (fun out => pairPermInput (evalShape (In := Ptr) env out.1) (evalShape (In := Ptr) env out.2) ∈ qs) trivial hc hqs (by
        unfold condUnconsHash; sym =>
          vcgen [scope_vm_spec, seqRight_vm_spec, allocN_vmSpec, poseidonHashPtrsCompact_vmSpec, condAssertEq_vmSpec]
          all_goals tactic =>
            rcases ‹_ = VMMode.sound env qs ∧ _ = n ∧ True› with ⟨rfl, rfl, _⟩; dsimp only at *
            first | done | (intro _ _; exact (‹_ = Lang.hashPair _ _ ∧ _›).2)))
    (fun n h env _ _ hh _ a b hact hpair => by
      have hOut := condUnconsHash_honest_output (F := VestaFp) (H := H) proj Lang.poseidonT5Params n h env active pHash a b hact hpair hh
      exact ⟨congrArg Prod.fst hOut, congrArg Prod.snd hOut⟩) post eposts
  exact ⟨fun mode n ⟨hp, hc⟩ => h.1 mode n ⟨by cases mode <;> first | exact ⟨trivial, hp⟩ | exact hp, hc⟩⟩

@[scoped spec] theorem condOpenComm_vmSpec {H : Type} (proj : H → Store) (active digest : Lin VestaFp)
    (post : Lin VestaFp × Ptr (Lin VestaFp) → VMMode H → Nat → Prop) (eposts : Std.WP.EStackEnd) :
    Std.WP.Triple (condOpenComm (H := H) proj Lang.poseidonT5Params active digest)
      (fun mode n =>
        (match mode with
          | .sound _ _ => True
          | .complete h env => active.eval env = 0 ∨ (active.eval env = 1 ∧
              ∃ s p, (proj h).comms[digest.eval env]? = some (s, p) ∧ Lang.poseidonCommHash s p = digest.eval env)
          | .causal b' => active.wfBelow b' n ∧ digest.wfBelow b' n) ∧
        ∀ out m, n ≤ m → (match mode with
          | .sound env qs => (active.eval env = 1 → Lang.poseidonCommHash (out.1.eval env) (evalShape (In := Ptr) env out.2) = digest.eval env) ∧
              commPermInput (out.1.eval env) (evalShape (In := Ptr) env out.2) ∈ qs
          | .complete h env => (active.eval env = 1 → Lang.poseidonCommHash (out.1.eval env) (evalShape (In := Ptr) env out.2) = digest.eval env) ∧
              (∀ s p, active.eval env = 1 → (proj h).comms[digest.eval env]? = some (s, p) →
                out.1.eval env = s ∧ evalShape (In := Ptr) env out.2 = p)
          | .causal b' => out.1.wfBelow b' m ∧ AllWires.all (T := Ptr) (Lin.wfBelow b' m) out.2) → post out mode m)
      post eposts := by
  have h := vmSpec_of_reloc_refined (condOpenComm_relocVerified (F := VestaFp) (H := H) proj Lang.poseidonT5Params) (active, digest)
    (fun env qs out => commPermInput (out.1.eval env) (evalShape (In := Ptr) env out.2) ∈ qs)
    (fun h env out => ∀ s p, active.eval env = 1 → (proj h).comms[digest.eval env]? = some (s, p) →
      out.1.eval env = s ∧ evalShape (In := Ptr) env out.2 = p)
    (fun n env qs _ hc hqs => vmwp_sound_of_triple (condOpenComm (H := H) proj Lang.poseidonT5Params active digest)
      (fun out => commPermInput (out.1.eval env) (evalShape (In := Ptr) env out.2) ∈ qs) trivial hc hqs (by
        unfold condOpenComm; sym =>
          vcgen [scope_vm_spec, seqRight_vm_spec, allocN_vmSpec, poseidonCommHashCompact_vmSpec, condAssertEq_vmSpec]
          all_goals tactic =>
            rcases ‹_ = VMMode.sound env qs ∧ _ = n ∧ True› with ⟨rfl, rfl, _⟩; dsimp only at *
            first | done | (intro _ _; exact (‹_ = Lang.poseidonCommHash _ _ ∧ _›).2)))
    (fun n h env _ _ hh _ s p hact hcomm => by
      have hOut := condOpenComm_honest_output (F := VestaFp) (H := H) proj Lang.poseidonT5Params n h env active digest s p hact hcomm hh
      exact ⟨congrArg Prod.fst hOut, congrArg Prod.snd hOut⟩) post eposts
  exact ⟨fun mode n ⟨hp, hc⟩ => h.1 mode n ⟨by cases mode <;> first | exact ⟨trivial, hp⟩ | exact hp, hc⟩⟩

@[scoped spec] theorem condUnconsOrHash_vmSpec {H : Type} (proj : H → Store)
    (activeUncons pHash : Lin VestaFp) (a b : Ptr (Lin VestaFp))
    (post : Ptr (Lin VestaFp) × Ptr (Lin VestaFp) × Lin VestaFp → VMMode H → Nat → Prop) (eposts : Std.WP.EStackEnd) :
    Std.WP.Triple (condUnconsOrHash (H := H) proj Lang.poseidonT5Params activeUncons pHash a b)
      (fun mode n =>
        (match mode with
          | .sound env _ => IsBool (activeUncons.eval env)
          | .complete h env => IsBool (activeUncons.eval env) ∧ (activeUncons.eval env = 0 ∨ (activeUncons.eval env = 1 ∧
              ∃ x y, (proj h).pairs[pHash.eval env]? = some (x, y) ∧ Lang.hashPair x y = pHash.eval env))
          | .causal b' => activeUncons.wfBelow b' n ∧ pHash.wfBelow b' n ∧ AllWires.all (T := Ptr) (Lin.wfBelow b' n) a ∧ AllWires.all (T := Ptr) (Lin.wfBelow b' n) b) ∧
        ∀ out m, n ≤ m → (match mode with
          | .sound env qs => (activeUncons.eval env = 1 → Lang.hashPair (evalShape (In := Ptr) env out.1) (evalShape (In := Ptr) env out.2.1) = pHash.eval env) ∧
              (activeUncons.eval env = 0 → out.2.2.eval env = Lang.hashPair (evalShape (In := Ptr) env a) (evalShape (In := Ptr) env b)) ∧
              (activeUncons.eval env = 1 → pairPermInput (evalShape (In := Ptr) env out.1) (evalShape (In := Ptr) env out.2.1) ∈ qs)
          | .complete h env => (activeUncons.eval env = 1 → Lang.hashPair (evalShape (In := Ptr) env out.1) (evalShape (In := Ptr) env out.2.1) = pHash.eval env) ∧
              (activeUncons.eval env = 0 → out.2.2.eval env = Lang.hashPair (evalShape (In := Ptr) env a) (evalShape (In := Ptr) env b)) ∧
              (∀ x y, activeUncons.eval env = 1 → (proj h).pairs[pHash.eval env]? = some (x, y) →
                evalShape (In := Ptr) env out.1 = x ∧ evalShape (In := Ptr) env out.2.1 = y)
          | .causal b' => AllWires.all (T := Ptr) (Lin.wfBelow b' m) out.1 ∧ AllWires.all (T := Ptr) (Lin.wfBelow b' m) out.2.1 ∧ out.2.2.wfBelow b' m) → post out mode m)
      post eposts := by
  have h := vmSpec_of_reloc_refined (condUnconsOrHash_relocVerified (F := VestaFp) (H := H) proj Lang.poseidonT5Params) (activeUncons, pHash, a, b)
    (fun env qs out => activeUncons.eval env = 1 → pairPermInput (evalShape (In := Ptr) env out.1) (evalShape (In := Ptr) env out.2.1) ∈ qs)
    (fun h env out => ∀ x y, activeUncons.eval env = 1 → (proj h).pairs[pHash.eval env]? = some (x, y) →
      evalShape (In := Ptr) env out.1 = x ∧ evalShape (In := Ptr) env out.2.1 = y)
    (fun n env qs hactB hc hqs => vmwp_sound_of_triple (condUnconsOrHash (H := H) proj Lang.poseidonT5Params activeUncons pHash a b)
      (fun out => activeUncons.eval env = 1 → pairPermInput (evalShape (In := Ptr) env out.1) (evalShape (In := Ptr) env out.2.1) ∈ qs)
      hactB hc hqs (by
        unfold condUnconsOrHash; sym =>
          vcgen [scope_vm_spec, seqRight_vm_spec, allocN_vmSpec, select_vmSpec, poseidonHashPtrsCompact_vmSpec, condAssertEq_vmSpec]
          all_goals tactic =>
            rcases ‹_ = VMMode.sound env qs ∧ _ = n ∧ IsBool (activeUncons.eval env)› with ⟨rfl, rfl, hB⟩; dsimp only at *
            first
            | done
            | exact hB
            | (intro _ _ hact1
               have hs1 := ‹Lin.eval env in1 = _›; have hs2 := ‹Lin.eval env in2 = _›
               have hs3 := ‹Lin.eval env in3 = _›; have hs4 := ‹Lin.eval env in4 = _›
               have hQ := ‹Lin.eval env _ = Lang.hashPair _ _ ∧ _›
               simpa [pairPermInput, evalShape_ptr, hs1, hs2, hs3, hs4, hact1] using hQ.2)))
    (fun n h env _ _ hh _ x y hact hpair =>
      condUnconsOrHash_honest_output (F := VestaFp) (H := H) proj Lang.poseidonT5Params n h env activeUncons pHash a b x y hact hpair hh) post eposts
  exact ⟨fun mode n ⟨hp, hc⟩ => h.1 mode n ⟨hp, fun out m hle hq => hc out m hle (by
    cases mode <;> first | exact ⟨hq.1.1, hq.1.2, hq.2⟩ | exact hq)⟩⟩

private def condOp1PoseidonBody {H : Type}
    (isCarCdr opCommit actCons actComm : Lin VestaFp) (v : Ptr (Lin VestaFp))
    (w : Vector (Lin VestaFp) 4) :
    Circuit VestaFp H (Ptr (Lin VestaFp) × Ptr (Lin VestaFp) × Lin VestaFp × Lin VestaFp × Ptr (Lin VestaFp)) := do
  let lane0 : Lin VestaFp :=
    .const ((DomainTag.lurkCommTag : Nat) : VestaFp) +
    .scale ((DomainTag.merkleArity4 : Nat) : VestaFp) isCarCdr -
    .scale ((DomainTag.lurkCommTag : Nat) : VestaFp) isCarCdr
  let lane1 ← select opCommit 0 w[0]
  let lane2 ← select opCommit v.tag w[1]
  let lane3 ← select opCommit v.hash w[2]
  let lane4 ← mul isCarCdr w[3]
  let out ← poseidonPermCompactGadget Lang.poseidonT5Params #v[lane0, lane1, lane2, lane3, lane4]
  let h := out[1]
  condAssertEq (actCons + actComm) h v.hash "condOp1Poseidon open hash"
  pure (⟨w[0], w[1]⟩, ⟨w[2], w[3]⟩, h, w[0], ⟨w[1], w[2]⟩)

private theorem condOp1PoseidonBody_queries {H : Type}
    (env : Env VestaFp) (qs : List (Vector VestaFp 5)) (n : Nat)
    (isCarCdr opCommit actCons actComm : Lin VestaFp) (v : Ptr (Lin VestaFp))
    (w : Vector (Lin VestaFp) 4) (hComB : IsBool (opCommit.eval env))
    (hCons : actCons.eval env = 1 → isCarCdr.eval env = 1 ∧ opCommit.eval env = 0)
    (hComm : actComm.eval env = 1 → isCarCdr.eval env = 0 ∧ opCommit.eval env = 0) :
    vmwp (condOp1PoseidonBody (H := H) isCarCdr opCommit actCons actComm v w)
      (fun out cm _ => match cm with
        | .sound env' qs' =>
            (actCons.eval env' = 1 → pairPermInput (evalShape (In := Ptr) env' out.1) (evalShape (In := Ptr) env' out.2.1) ∈ qs') ∧
            (actComm.eval env' = 1 → commPermInput (out.2.2.2.1.eval env') (evalShape (In := Ptr) env' out.2.2.2.2) ∈ qs')
        | _ => True) (.sound env qs) n := by
  unfold condOp1PoseidonBody; dsimp only
  refine vmwp_bind_le _ _ _ (.sound env qs) n ?_; rw [← wp_vm_eq]
  refine (select_vmSpec _ _ _ _ Std.WP.EStackEnd.mk).1 (.sound env qs) n ⟨hComB, fun lane1 _ _ hs1 => ?_⟩
  refine vmwp_bind_le _ _ _ (.sound env qs) _ ?_; rw [← wp_vm_eq]
  refine (select_vmSpec _ _ _ _ Std.WP.EStackEnd.mk).1 (.sound env qs) _ ⟨hComB, fun lane2 _ _ hs2 => ?_⟩
  refine vmwp_bind_le _ _ _ (.sound env qs) _ ?_; rw [← wp_vm_eq]
  refine (select_vmSpec _ _ _ _ Std.WP.EStackEnd.mk).1 (.sound env qs) _ ⟨hComB, fun lane3 _ _ hs3 => ?_⟩
  refine vmwp_bind_le _ _ _ (.sound env qs) _ ?_; rw [← wp_vm_eq]
  refine (mul_vmSpec _ _ _ Std.WP.EStackEnd.mk).1 (.sound env qs) _ ⟨trivial, fun lane4 _ _ hm4 => ?_⟩
  refine vmwp_bind_le _ _ _ (.sound env qs) _ ?_; rw [← wp_vm_eq]
  refine (poseidonPermCompactGadget_vmSpec _ _ Std.WP.EStackEnd.mk).1 (.sound env qs) _ ⟨trivial, fun _ _ _ hQ => ?_⟩
  rw [← wp_vm_eq]; refine (seqRight_vm_spec _ _ _ Std.WP.EStackEnd.mk).1 (.sound env qs) _ ?_; rw [wp_vm_eq]
  refine vmwp_bind_le _ _ _ (.sound env qs) _ ?_; rw [← wp_vm_eq]
  refine (condAssertEq_vmSpec _ _ _ _ _ Std.WP.EStackEnd.mk).1 (.sound env qs) _ ⟨trivial, fun _ _ _ _ _ => ?_⟩
  set lane0 : Lin VestaFp := .const ((DomainTag.lurkCommTag : Nat) : VestaFp) +
    .scale ((DomainTag.merkleArity4 : Nat) : VestaFp) isCarCdr - .scale ((DomainTag.lurkCommTag : Nat) : VestaFp) isCarCdr
  dsimp only at hs1 hs2 hs3 hm4 hQ ⊢; simp only [Circuit.output_pure]
  refine ⟨fun hC1 => ?_, fun hM1 => ?_⟩
  · obtain ⟨hcar1, hcom0⟩ := hCons hC1
    have hl0 : lane0.eval env = ((DomainTag.merkleArity4 : Nat) : VestaFp) := by
      simp only [lane0, Lin.eval_sub, Lin.eval_add, Lin.eval_const, Lin.eval_scale, hcar1, mul_one]; ring
    have hmem : #v[lane0.eval env, lane1.eval env, lane2.eval env, lane3.eval env, lane4.eval env] ∈ qs := hQ.2 (Or.inl hl0)
    simp only [hcom0, zero_ne_one, ↓reduceIte] at hs1 hs2 hs3; simp only [hcar1, one_mul] at hm4
    rw [hl0, hs1, hs2, hs3, hm4] at hmem; simpa only [pairPermInput, evalShape_ptr] using hmem
  · obtain ⟨hcar0, hcom0⟩ := hComm hM1
    have hl0 : lane0.eval env = ((DomainTag.lurkCommTag : Nat) : VestaFp) := by
      simp only [lane0, Lin.eval_sub, Lin.eval_add, Lin.eval_const, Lin.eval_scale, hcar0, mul_zero, add_zero, sub_zero]
    have hmem : #v[lane0.eval env, lane1.eval env, lane2.eval env, lane3.eval env, lane4.eval env] ∈ qs := hQ.2 (Or.inr (Or.inl hl0))
    simp only [hcom0, zero_ne_one, ↓reduceIte] at hs1 hs2 hs3; simp only [hcar0, zero_mul] at hm4
    rw [hl0, hs1, hs2, hs3, hm4] at hmem; simpa only [commPermInput, evalShape_ptr] using hmem

private theorem condOp1Poseidon_queries {H : Type} (proj : H → Store)
    (isCarCdr opCommit actCons actComm : Lin VestaFp) (v : Ptr (Lin VestaFp))
    (n : Nat) (env : Env VestaFp) (qs : List (Vector VestaFp 5))
    (hpre : (condOp1PoseidonSpec (F := VestaFp) (H := H) proj Lang.poseidonT5Params).pre
      (evalShape (In := Both (Quad Single Single Single Single) Ptr) env ((isCarCdr, opCommit, actCons, actComm), v)))
    (hc : ConstraintsHold env ((condOp1Poseidon (H := H) proj Lang.poseidonT5Params isCarCdr opCommit actCons actComm v).ops n))
    (hqs : QuerySub (circuitPoseidonQueries env ((condOp1Poseidon (H := H) proj Lang.poseidonT5Params isCarCdr opCommit actCons actComm v).ops n)) qs) :
    let out := (condOp1Poseidon (H := H) proj Lang.poseidonT5Params isCarCdr opCommit actCons actComm v).output n
    (actCons.eval env = 1 → pairPermInput (evalShape (In := Ptr) env out.1) (evalShape (In := Ptr) env out.2.1) ∈ qs) ∧
    (actComm.eval env = 1 → commPermInput (out.2.2.2.1.eval env) (evalShape (In := Ptr) env out.2.2.2.2) ∈ qs) := by
  dsimp only [condOp1PoseidonSpec, evalShape, Shape.map] at hpre
  have htr : vmwp (condOp1Poseidon (H := H) proj Lang.poseidonT5Params isCarCdr opCommit actCons actComm v)
      (fun out cm _ => match cm with
        | .sound env' qs' =>
            (actCons.eval env' = 1 → pairPermInput (evalShape (In := Ptr) env' out.1) (evalShape (In := Ptr) env' out.2.1) ∈ qs') ∧
            (actComm.eval env' = 1 → commPermInput (out.2.2.2.1.eval env') (evalShape (In := Ptr) env' out.2.2.2.2) ∈ qs')
        | _ => True) (.sound env qs) n := by
    unfold condOp1Poseidon; rw [← wp_vm_eq]
    refine (scope_vm_spec _ _ _ Std.WP.EStackEnd.mk).1 (.sound env qs) n ?_; rw [wp_vm_eq]
    refine vmwp_bind_le _ _ _ (.sound env qs) n fun _ _ => ?_
    exact condOp1PoseidonBody_queries env qs _ isCarCdr opCommit actCons actComm v _ hpre.2.1 hpre.2.2.2.2.1 hpre.2.2.2.2.2.1
  exact htr hc hqs

@[scoped spec] theorem condOp1Poseidon_vmSpec {H : Type} (proj : H → Store)
    (isCarCdr opCommit actCons actComm : Lin VestaFp) (v : Ptr (Lin VestaFp))
    (post : Ptr (Lin VestaFp) × Ptr (Lin VestaFp) × Lin VestaFp × Lin VestaFp × Ptr (Lin VestaFp) → VMMode H → Nat → Prop)
    (eposts : Std.WP.EStackEnd) :
    Std.WP.Triple (condOp1Poseidon (H := H) proj Lang.poseidonT5Params isCarCdr opCommit actCons actComm v)
      (fun mode n =>
        (match mode with
          | .sound env _ => (condOp1PoseidonSpec (F := VestaFp) (H := H) proj Lang.poseidonT5Params).pre
              ((isCarCdr.eval env, opCommit.eval env, actCons.eval env, actComm.eval env), evalShape (In := Ptr) env v)
          | .complete h env => (condOp1PoseidonSpec (F := VestaFp) (H := H) proj Lang.poseidonT5Params).pre
              ((isCarCdr.eval env, opCommit.eval env, actCons.eval env, actComm.eval env), evalShape (In := Ptr) env v) ∧
              (condOp1PoseidonSpec (F := VestaFp) (H := H) proj Lang.poseidonT5Params).advice h
                ((isCarCdr.eval env, opCommit.eval env, actCons.eval env, actComm.eval env), evalShape (In := Ptr) env v)
          | .causal b' => (isCarCdr.wfBelow b' n ∧ opCommit.wfBelow b' n ∧ actCons.wfBelow b' n ∧ actComm.wfBelow b' n) ∧
              AllWires.all (T := Ptr) (Lin.wfBelow b' n) v) ∧
        ∀ out m, n ≤ m → (match mode with
          | .sound env qs =>
              (actCons.eval env = 1 → Lang.hashPair (evalShape (In := Ptr) env out.1) (evalShape (In := Ptr) env out.2.1) = v.hash.eval env) ∧
              (opCommit.eval env = 1 → out.2.2.1.eval env = Lang.poseidonCommHash 0 (evalShape (In := Ptr) env v)) ∧
              (actComm.eval env = 1 → Lang.poseidonCommHash (out.2.2.2.1.eval env) (evalShape (In := Ptr) env out.2.2.2.2) = v.hash.eval env) ∧
              (actCons.eval env = 1 → pairPermInput (evalShape (In := Ptr) env out.1) (evalShape (In := Ptr) env out.2.1) ∈ qs) ∧
              (actComm.eval env = 1 → commPermInput (out.2.2.2.1.eval env) (evalShape (In := Ptr) env out.2.2.2.2) ∈ qs)
          | .complete h env =>
              (actCons.eval env = 1 → Lang.hashPair (evalShape (In := Ptr) env out.1) (evalShape (In := Ptr) env out.2.1) = v.hash.eval env) ∧
              (opCommit.eval env = 1 → out.2.2.1.eval env = Lang.poseidonCommHash 0 (evalShape (In := Ptr) env v)) ∧
              (actComm.eval env = 1 → Lang.poseidonCommHash (out.2.2.2.1.eval env) (evalShape (In := Ptr) env out.2.2.2.2) = v.hash.eval env) ∧
              (∀ a b, actCons.eval env = 1 → (proj h).pairs[v.hash.eval env]? = some (a, b) →
                evalShape (In := Ptr) env out.1 = a ∧ evalShape (In := Ptr) env out.2.1 = b) ∧
              (∀ s p, actCons.eval env = 0 → actComm.eval env = 1 → (proj h).comms[v.hash.eval env]? = some (s, p) →
                out.2.2.2.1.eval env = s ∧ evalShape (In := Ptr) env out.2.2.2.2 = p)
          | .causal b' => AllWires.all (T := Ptr) (Lin.wfBelow b' m) out.1 ∧ AllWires.all (T := Ptr) (Lin.wfBelow b' m) out.2.1 ∧
              out.2.2.1.wfBelow b' m ∧ out.2.2.2.1.wfBelow b' m ∧ AllWires.all (T := Ptr) (Lin.wfBelow b' m) out.2.2.2.2) → post out mode m)
      post eposts := by
  have h := vmSpec_of_reloc_refined (condOp1Poseidon_relocVerified (F := VestaFp) (H := H) proj Lang.poseidonT5Params)
    ((isCarCdr, opCommit, actCons, actComm), v)
    (fun env qs out =>
      (actCons.eval env = 1 → pairPermInput (evalShape (In := Ptr) env out.1) (evalShape (In := Ptr) env out.2.1) ∈ qs) ∧
      (actComm.eval env = 1 → commPermInput (out.2.2.2.1.eval env) (evalShape (In := Ptr) env out.2.2.2.2) ∈ qs))
    (fun h env out =>
      (∀ a b, actCons.eval env = 1 → (proj h).pairs[v.hash.eval env]? = some (a, b) →
        evalShape (In := Ptr) env out.1 = a ∧ evalShape (In := Ptr) env out.2.1 = b) ∧
      (∀ s p, actCons.eval env = 0 → actComm.eval env = 1 → (proj h).comms[v.hash.eval env]? = some (s, p) →
        out.2.2.2.1.eval env = s ∧ evalShape (In := Ptr) env out.2.2.2.2 = p))
    (fun n env qs hpre hc hqs => condOp1Poseidon_queries proj isCarCdr opCommit actCons actComm v n env qs hpre hc hqs)
    (fun n h env _ _ hh _ =>
      ⟨fun a b hact hpair => condOp1Poseidon_honest_cons (F := VestaFp) (H := H) proj Lang.poseidonT5Params n h env isCarCdr opCommit actCons actComm v a b hact hpair hh,
       fun s p hc0 hact hcomm => condOp1Poseidon_honest_comm (F := VestaFp) (H := H) proj Lang.poseidonT5Params n h env isCarCdr opCommit actCons actComm v s p hc0 hact hcomm hh⟩)
    post eposts
  exact ⟨fun mode n ⟨hp, hc⟩ => h.1 mode n ⟨hp, fun out m hle hq => hc out m hle (by
    cases mode <;> first | exact ⟨hq.1.1, hq.1.2.1, hq.1.2.2, hq.2.1, hq.2.2⟩ | exact hq)⟩⟩

@[scoped spec] theorem condOp2Poseidon_vmSpec {H : Type} (opCons : Lin VestaFp) (v1 v2 : Ptr (Lin VestaFp))
    (post : Lin VestaFp → VMMode H → Nat → Prop) (eposts : Std.WP.EStackEnd) :
    Std.WP.Triple (condOp2Poseidon (H := H) Lang.poseidonT5Params opCons v1 v2)
      (fun mode n => (match mode with | .sound env _ => IsBool (opCons.eval env) | .complete _ env => IsBool (opCons.eval env) ∧ True | .causal b' => opCons.wfBelow b' n ∧ AllWires.all (T := Ptr) (Lin.wfBelow b' n) v1 ∧ AllWires.all (T := Ptr) (Lin.wfBelow b' n) v2) ∧
        ∀ out m, n ≤ m → (match mode with | .sound env _ | .complete _ env => out.eval env = if opCons.eval env = 1 then Lang.hashPair (evalShape (In := Ptr) env v1) (evalShape (In := Ptr) env v2) else Lang.poseidonCommHash (v1.hash.eval env) (evalShape (In := Ptr) env v2) | .causal b' => out.wfBelow b' m) → post out mode m)
      post eposts := relocVerified_vmSpec (condOp2Poseidon_relocVerified (F := VestaFp) (H := H) Lang.poseidonT5Params) (opCons, v1, v2) post eposts

end VMWP

/-! ## Shared Operator Dispatch Helpers -/

section OpDispatchHelpers

private theorem opCode_eq_false {i j : Nat} (h : (i < 13 && j < 13 && i != j) = true := by decide) :
    (VestaFp.ofNat i = VestaFp.ofNat j) = False := by
  simp only [Bool.and_eq_true, decide_eq_true_eq, bne_iff_ne] at h
  exact eq_false (vestaFp_ofNat_ne_of_lt_100 (by omega) (by omega) h.2)

private theorem op1_ne (i j : Nat) (hi : i < 13) (hj : j < 13) (hne : i ≠ j) :
    VestaFp.ofNat i ≠ VestaFp.ofNat j := vestaFp_ofNat_ne_of_lt_100 (by omega) (by omega) hne

private theorem tag_ne_of_toNat {a b : VestaFp} (h : a.toNat ≠ b.toNat) : a ≠ b :=
  fun he => h (congrArg VestaFp.toNat he)

private theorem tag_eq_false_of_toNat {a b : VestaFp} (h : a.toNat ≠ b.toNat) : (a = b) = False :=
  eq_false (tag_ne_of_toNat h)

private theorem tag_nil_ne_cons : Tag.nil ≠ Tag.cons := tag_ne_of_toNat (by simp)
private theorem tag_num_ne_u64 : Tag.num ≠ Tag.u64 := tag_ne_of_toNat (by simp)
private theorem tag_num_ne_comm : Tag.num ≠ Tag.comm := tag_ne_of_toNat (by simp)
private theorem tag_u64_ne_comm : Tag.u64 ≠ Tag.comm := tag_ne_of_toNat (by simp)
private theorem zero_toNat_lt_pow64 : (0 : VestaFp).toNat < 2 ^ 64 := by
  rw [show (0 : VestaFp) = VestaFp.ofNat 0 from rfl, vestaFp_ofNat_toNat_of_lt (lt_trans (by omega : 0 < 100) hundred_lt_pasta_q)]; omega

private theorem isBool_of_eq_ite {a : VestaFp} {P : Prop} {d : Decidable P}
    (h : a = @ite _ P d 1 0) : IsBool a := by rw [h]; split_ifs <;> simp [IsBool]

private theorem isBool_one_sub_lin {env : Env VestaFp} {x : Lin VestaFp}
    (hx : IsBool (x.eval env)) : IsBool ((1 - x).eval env) := by
  rw [Lin.eval_sub, Lin.eval_one]; exact isBool_one_sub hx

private theorem isBool_add_ite_ne {α : Type} [DecidableEq α] {x a b : α} {y1 y2 : VestaFp}
    (hne : a ≠ b) (h1 : y1 = if x = a then 1 else 0) (h2 : y2 = if x = b then 1 else 0) :
    IsBool (y1 + y2) := by
  rw [h1, h2]; by_cases ha : x = a
  · subst ha; simp only [↓reduceIte, hne, add_zero]; exact Or.inr rfl
  · by_cases hb : x = b
    · subst hb; simp only [ha, ↓reduceIte, zero_add]; exact Or.inr rfl
    · simp only [ha, hb, ↓reduceIte, add_zero]; exact Or.inl rfl

private theorem isBool_add_ite3_ne {α : Type} [DecidableEq α] {x a b c : α} {y1 y2 y3 : VestaFp}
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (h1 : y1 = if x = a then 1 else 0) (h2 : y2 = if x = b then 1 else 0) (h3 : y3 = if x = c then 1 else 0) :
    IsBool (y1 + y2 + y3) := by
  rw [h1, h2, h3]; by_cases ha : x = a
  · subst ha; simp only [↓reduceIte, hab, hac, add_zero]; exact Or.inr rfl
  · by_cases hb : x = b
    · subst hb; simp only [ha, ↓reduceIte, hbc, zero_add, add_zero]; exact Or.inr rfl
    · by_cases hc : x = c
      · subst hc; simp only [ha, hb, ↓reduceIte, zero_add]; exact Or.inr rfl
      · simp only [ha, hb, hc, ↓reduceIte, add_zero]; exact Or.inl rfl

private theorem isBool_add_ite5_ne {α : Type} [DecidableEq α] {x a b c d e : α} {y1 y2 y3 y4 y5 : VestaFp}
    (hnd : [a, b, c, d, e].Nodup)
    (h1 : y1 = if x = a then 1 else 0) (h2 : y2 = if x = b then 1 else 0)
    (h3 : y3 = if x = c then 1 else 0) (h4 : y4 = if x = d then 1 else 0)
    (h5 : y5 = if x = e then 1 else 0) :
    IsBool (y1 + y2 + y3 + y4 + y5) := by
  rw [h1, h2, h3, h4, h5]
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or] at hnd
  rcases hnd with ⟨⟨hab, hac, had, hae⟩, ⟨hbc, hbd, hbe⟩, ⟨hcd, hce⟩, hde, _⟩
  by_cases ha : x = a; · subst ha; simp only [↓reduceIte, hab, hac, had, hae, add_zero]; exact Or.inr rfl
  by_cases hb : x = b; · subst hb; simp only [ha, ↓reduceIte, hbc, hbd, hbe, zero_add, add_zero]; exact Or.inr rfl
  by_cases hc : x = c; · subst hc; simp only [ha, hb, ↓reduceIte, hcd, hce, zero_add, add_zero]; exact Or.inr rfl
  by_cases hd : x = d; · subst hd; simp only [ha, hb, hc, ↓reduceIte, hde, zero_add, add_zero]; exact Or.inr rfl
  by_cases he : x = e
  · subst he; simp only [ha, hb, hc, hd, ↓reduceIte, zero_add]; exact Or.inr rfl
  · simp only [ha, hb, hc, hd, he, ↓reduceIte, add_zero]; exact Or.inl rfl

private theorem isBool_add_of_not_both {a b : VestaFp} (ha : IsBool a) (hb : IsBool b)
    (hd : ¬(a = 1 ∧ b = 1)) : IsBool (a + b) := by
  rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
  · exact IsBool.zero
  · simpa using IsBool.one
  · simpa using IsBool.one
  · exact absurd ⟨rfl, rfl⟩ hd

private theorem numDivB_ne_zero {P Q R : Prop} [Decidable P] [Decidable Q] [Decidable R]
    {v2h v2z bnz nds act b : VestaFp}
    (hv2z : v2z = if v2h = 0 then 1 else 0)
    (hbnz : bnz = if P ∧ 1 - v2z = 1 then 1 else 0)
    (hnds : nds = if Q ∧ bnz = 1 then 1 else 0)
    (hact : act = if R ∧ nds = 1 then 1 else 0)
    (hb : b = if act = 1 then v2h else 1) : b ≠ 0 := by
  rw [hb]; split_ifs with h1
  · intro hz; simp [hz] at hv2z; simp [hv2z] at hbnz; simp [hbnz] at hnds; simp [hnds] at hact
    exact one_ne_zero (h1.symm.trans hact)
  · exact one_ne_zero

private theorem isBool_add_lin_of_disjoint {env : Env VestaFp} {x y : Lin VestaFp}
    (hx : IsBool (x.eval env)) (hy : IsBool (y.eval env))
    (hdisj : ¬ (x.eval env = 1 ∧ y.eval env = 1)) : IsBool ((x + y).eval env) := by
  rw [Lin.eval_add]; exact isBool_add_of_disjoint hx hy hdisj

private theorem eq_of_ite_one {a : VestaFp} {P : Prop} {d : Decidable P}
    (h : a = @ite _ P d 1 0) (ha : a = 1) : P := by
  rw [h] at ha; split_ifs at ha with hp; exact hp; exact absurd ha zero_ne_one

private theorem eq_or_of_add_ite {env : Env VestaFp} {x y : Lin VestaFp} {P Q : Prop}
    {dP : Decidable P} {dQ : Decidable Q}
    (hx : x.eval env = @ite _ P dP 1 0) (hy : y.eval env = @ite _ Q dQ 1 0)
    (h1 : (x + y).eval env = 1) : P ∨ Q := by
  rw [Lin.eval_add, hx, hy] at h1; by_cases hp : P <;> by_cases hq : Q <;> simp_all

private theorem isBool_ite_sum_list {x : VestaFp} :
    ∀ (ks : List VestaFp), ks.Nodup →
      IsBool ((ks.map fun k => if x = k then (1 : VestaFp) else 0).sum)
  | [], _ => Or.inl rfl
  | k :: ks, hnd => by
    obtain ⟨hnot, hnd'⟩ := List.nodup_cons.mp hnd
    simp only [List.map_cons, List.sum_cons]
    by_cases hxk : x = k
    · subst hxk
      have hrest : (ks.map fun k' => if x = k' then (1 : VestaFp) else 0).sum = 0 :=
        List.sum_eq_zero fun y hy => by
          rcases List.mem_map.mp hy with ⟨k', hk', rfl⟩
          have hne : x ≠ k' := fun h => hnot (h ▸ hk')
          simp [hne]
      simp [hrest, IsBool]
    · simp only [hxk, ↓reduceIte, zero_add]; exact isBool_ite_sum_list ks hnd'

private theorem isBool_weightedSum_nodup {x : VestaFp} :
    ∀ (ps : List (VestaFp × VestaFp)),
      (ps.map Prod.fst).Nodup → (∀ p ∈ ps, IsBool p.2) →
      IsBool (weightedSum (ps.map fun p => (if x = p.1 then 1 else 0, p.2)))
  | [], _, _ => Or.inl rfl
  | (k, v) :: ps, hnd, hall => by
    obtain ⟨hnot, hnd'⟩ := List.nodup_cons.mp hnd
    simp only [List.map_cons, weightedSum, List.sum_cons] at *
    by_cases hxk : x = k
    · subst hxk
      have hws : (List.map (fun p => p.1 * p.2) (List.map (fun p => (if x = p.1 then (1 : VestaFp) else 0, p.2)) ps)).sum = 0 :=
        List.sum_eq_zero fun y hy => by
          rcases List.mem_map.mp hy with ⟨q, hq, rfl⟩
          rcases List.mem_map.mp hq with ⟨p, hp, rfl⟩
          have hne : x ≠ p.1 := fun h => hnot (List.mem_map.mpr ⟨p, hp, h.symm⟩)
          simp [hne]
      simp only [↓reduceIte, one_mul, hws, add_zero]
      exact hall (x, v) (List.mem_cons_self ..)
    · simp only [hxk, ↓reduceIte, zero_mul, zero_add]
      exact isBool_weightedSum_nodup ps hnd' (fun p hp => hall p (List.mem_cons_of_mem _ hp))

private theorem eval_boolPtrLin_fields {env : Env VestaFp} {b : Lin VestaFp} (hb : IsBool (b.eval env)) :
    ({ tag := (boolPtrLin b).tag.eval env, hash := (boolPtrLin b).hash.eval env } : Ptr VestaFp) =
      if b.eval env = 1 then tPtr else nilPtr := evalShape_boolPtrLin env b hb

private theorem toNat_pos_of_ne_zero (x : VestaFp) (hx : x ≠ 0) : 0 < x.toNat := by
  by_contra h; apply hx; rw [← FieldModel.cast_toNat x, vestaFp_toNat_eq, show x.toNat = 0 by omega]; rfl

end OpDispatchHelpers

/-! ## Unary Built-in Operator Dispatcher (`stepOp1`) -/

section StepOp1

variable {H : Type}

theorem isWellFormedValPtr_of_wellFormedVal {p : Ptr VestaFp} (h : Ptr.WellFormedVal p) :
    isWellFormedValPtr p = true := by
  rcases p with ⟨pt, ph⟩; simp only [Ptr.WellFormedVal, Ptr.WellFormedCanon] at h
  unfold isWellFormedValPtr isValTag isCanonicalPtr
  simp only [Bool.and_eq_true]
  refine ⟨?_, ?_⟩
  · rcases (tag_toNat_lt_8_iff pt).mp h.1 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
  · by_cases hnil : pt = Tag.nil
    · simp [hnil, h.2.1 hnil]
    · by_cases hu64 : pt = Tag.u64
      · have hlt := h.2.2 hu64
        simp only [hu64, show (Tag.u64 == Tag.nil) = false by decide, show (Tag.u64 == Tag.u64) = true by decide,
          Bool.false_eq_true, ↓reduceIte, decide_eq_true_eq]
        exact hlt
      · simp [hnil, hu64]

def stepOp1PtrAdvice (proj : H → Store) (h : H) (inp : Triple Single Ptr Ptr VestaFp) : Prop :=
  let (active, opPtr, v) := inp
  active = 0 ∨
  (active = 1 ∧
    (opPtr.tag = Tag.op → (opPtr.hash = VestaFp.ofNat 0 ∨ opPtr.hash = VestaFp.ofNat 1) →
      v.tag = Tag.cons →
      ∃ a b, (proj h).pairs[v.hash]? = some (a, b) ∧ Lang.hashPair a b = v.hash ∧
        Ptr.WellFormedVal a ∧ Ptr.WellFormedVal b) ∧
    (opPtr.tag = Tag.op → (opPtr.hash = VestaFp.ofNat 4 ∨ opPtr.hash = VestaFp.ofNat 5) →
      (v.tag = Tag.comm ∨ v.tag = Tag.num) →
      ∃ s p, (proj h).comms[v.hash]? = some (s, p) ∧ Lang.poseidonCommHash s p = v.hash ∧
        Ptr.WellFormedVal p))

def stepOp1PtrPost (inp : Triple Single Ptr Ptr VestaFp)
    (out : (Ptr VestaFp × VestaFp) × VestaFp) : Prop :=
  let (active, opPtr, v) := inp; let ((res, isErr), secU64Hash) := out
  IsBool isErr ∧ (active = 0 → secU64Hash = 0) ∧
  (active = 1 →
    if opPtr.tag ≠ Tag.op then isErr = 1 ∧ secU64Hash = 0
    else if opPtr.hash = VestaFp.ofNat 0 then
      if v.tag = Tag.cons then isErr = 0 ∧ (∃ b, Lang.hashPair res b = v.hash) ∧ res.tag.toNat < 8 ∧ (res.tag = Tag.nil → res.hash = 0) ∧ secU64Hash = 0
      else if v.tag = Tag.nil then isErr = 0 ∧ res = nilPtr ∧ secU64Hash = 0 else isErr = 1 ∧ secU64Hash = 0
    else if opPtr.hash = VestaFp.ofNat 1 then
      if v.tag = Tag.cons then isErr = 0 ∧ (∃ a, Lang.hashPair a res = v.hash) ∧ res.tag.toNat < 8 ∧ (res.tag = Tag.nil → res.hash = 0) ∧ secU64Hash = 0
      else if v.tag = Tag.nil then isErr = 0 ∧ res = nilPtr ∧ secU64Hash = 0 else isErr = 1 ∧ secU64Hash = 0
    else if opPtr.hash = VestaFp.ofNat 2 then isErr = 0 ∧ res = (if v.tag = Tag.cons then nilPtr else tPtr) ∧ secU64Hash = 0
    else if opPtr.hash = VestaFp.ofNat 3 then isErr = 0 ∧ res = ⟨Tag.comm, Lang.poseidonCommHash 0 v⟩ ∧ secU64Hash = 0
    else if opPtr.hash = VestaFp.ofNat 4 then
      if v.tag = Tag.comm ∨ v.tag = Tag.num then isErr = 0 ∧ (∃ sec, Lang.poseidonCommHash sec res = v.hash) ∧ res.tag.toNat < 8 ∧ (res.tag = Tag.nil → res.hash = 0) ∧ secU64Hash = 0
      else isErr = 1 ∧ secU64Hash = 0
    else if opPtr.hash = VestaFp.ofNat 5 then
      if v.tag = Tag.comm ∨ v.tag = Tag.num then
        isErr = 0 ∧ ∃ sec payload, Lang.poseidonCommHash sec payload = v.hash ∧ res = ⟨Tag.num, sec⟩ ∧
          payload.tag.toNat < 8 ∧ (payload.tag = Tag.nil → payload.hash = 0) ∧ secU64Hash = (if payload.tag = Tag.u64 then payload.hash else 0)
      else isErr = 1 ∧ secU64Hash = 0
    else if opPtr.hash = VestaFp.ofNat 6 then
      if v.tag = Tag.num ∨ v.tag = Tag.u64 ∨ v.tag = Tag.comm then isErr = 0 ∧ res = ⟨Tag.num, v.hash⟩ ∧ secU64Hash = 0
      else isErr = 1 ∧ secU64Hash = 0
    else if opPtr.hash = VestaFp.ofNat 7 then
      if v.tag = Tag.num then isErr = 0 ∧ res = ⟨Tag.u64, VestaFp.ofNat (v.hash.toNat % 2 ^ 64)⟩ ∧ secU64Hash = 0
      else if v.tag = Tag.u64 then isErr = 0 ∧ res = ⟨Tag.u64, v.hash⟩ ∧ secU64Hash = 0 else isErr = 1 ∧ secU64Hash = 0
    else if opPtr.hash = VestaFp.ofNat 8 then
      if v.tag = Tag.comm ∨ v.tag = Tag.num then isErr = 0 ∧ res = ⟨Tag.comm, v.hash⟩ ∧ secU64Hash = 0
      else isErr = 1 ∧ secU64Hash = 0
    else isErr = 1 ∧ secU64Hash = 0)

def stepOp1PtrPostWithQueries (qs : List (Vector VestaFp 5))
    (inp : Triple Single Ptr Ptr VestaFp) (out : (Ptr VestaFp × VestaFp) × VestaFp) : Prop :=
  let (active, opPtr, v) := inp; let ((res, isErr), secU64Hash) := out
  IsBool isErr ∧ (active = 0 → secU64Hash = 0) ∧
  (active = 1 →
    if opPtr.tag ≠ Tag.op then isErr = 1 ∧ secU64Hash = 0
    else if opPtr.hash = VestaFp.ofNat 0 then
      if v.tag = Tag.cons then isErr = 0 ∧ (∃ b, Lang.hashPair res b = v.hash ∧ pairPermInput res b ∈ qs) ∧ res.tag.toNat < 8 ∧ (res.tag = Tag.nil → res.hash = 0) ∧ secU64Hash = 0
      else if v.tag = Tag.nil then isErr = 0 ∧ res = nilPtr ∧ secU64Hash = 0 else isErr = 1 ∧ secU64Hash = 0
    else if opPtr.hash = VestaFp.ofNat 1 then
      if v.tag = Tag.cons then isErr = 0 ∧ (∃ a, Lang.hashPair a res = v.hash ∧ pairPermInput a res ∈ qs) ∧ res.tag.toNat < 8 ∧ (res.tag = Tag.nil → res.hash = 0) ∧ secU64Hash = 0
      else if v.tag = Tag.nil then isErr = 0 ∧ res = nilPtr ∧ secU64Hash = 0 else isErr = 1 ∧ secU64Hash = 0
    else if opPtr.hash = VestaFp.ofNat 2 then isErr = 0 ∧ res = (if v.tag = Tag.cons then nilPtr else tPtr) ∧ secU64Hash = 0
    else if opPtr.hash = VestaFp.ofNat 3 then isErr = 0 ∧ res = ⟨Tag.comm, Lang.poseidonCommHash 0 v⟩ ∧ secU64Hash = 0
    else if opPtr.hash = VestaFp.ofNat 4 then
      if v.tag = Tag.comm ∨ v.tag = Tag.num then isErr = 0 ∧ (∃ sec, Lang.poseidonCommHash sec res = v.hash ∧ commPermInput sec res ∈ qs) ∧ res.tag.toNat < 8 ∧ (res.tag = Tag.nil → res.hash = 0) ∧ secU64Hash = 0
      else isErr = 1 ∧ secU64Hash = 0
    else if opPtr.hash = VestaFp.ofNat 5 then
      if v.tag = Tag.comm ∨ v.tag = Tag.num then
        isErr = 0 ∧ ∃ sec payload, Lang.poseidonCommHash sec payload = v.hash ∧ commPermInput sec payload ∈ qs ∧
          res = ⟨Tag.num, sec⟩ ∧ payload.tag.toNat < 8 ∧ (payload.tag = Tag.nil → payload.hash = 0) ∧
          secU64Hash = (if payload.tag = Tag.u64 then payload.hash else 0)
      else isErr = 1 ∧ secU64Hash = 0
    else if opPtr.hash = VestaFp.ofNat 6 then
      if v.tag = Tag.num ∨ v.tag = Tag.u64 ∨ v.tag = Tag.comm then isErr = 0 ∧ res = ⟨Tag.num, v.hash⟩ ∧ secU64Hash = 0
      else isErr = 1 ∧ secU64Hash = 0
    else if opPtr.hash = VestaFp.ofNat 7 then
      if v.tag = Tag.num then isErr = 0 ∧ res = ⟨Tag.u64, VestaFp.ofNat (v.hash.toNat % 2 ^ 64)⟩ ∧ secU64Hash = 0
      else if v.tag = Tag.u64 then isErr = 0 ∧ res = ⟨Tag.u64, v.hash⟩ ∧ secU64Hash = 0 else isErr = 1 ∧ secU64Hash = 0
    else if opPtr.hash = VestaFp.ofNat 8 then
      if v.tag = Tag.comm ∨ v.tag = Tag.num then isErr = 0 ∧ res = ⟨Tag.comm, v.hash⟩ ∧ secU64Hash = 0
      else isErr = 1 ∧ secU64Hash = 0
    else isErr = 1 ∧ secU64Hash = 0)

theorem stepOp1PtrPostWithQueries_toPost {qs : List (Vector VestaFp 5)}
    {inp : Triple Single Ptr Ptr VestaFp} {out : (Ptr VestaFp × VestaFp) × VestaFp}
    (h : stepOp1PtrPostWithQueries qs inp out) : stepOp1PtrPost inp out := by
  rcases inp with ⟨active, opPtr, v⟩; rcases out with ⟨⟨res, isErr⟩, secU64Hash⟩
  unfold stepOp1PtrPostWithQueries at h; unfold stepOp1PtrPost; dsimp only at h ⊢
  refine ⟨h.1, h.2.1, fun hact => ?_⟩
  have h1 := h.2.2 hact
  by_cases htag : opPtr.tag = Tag.op
  · simp only [htag, ne_eq, not_true_eq_false, ↓reduceIte] at h1 ⊢
    by_cases h0 : opPtr.hash = VestaFp.ofNat 0
    · simp only [h0, ↓reduceIte] at h1 ⊢; split_ifs at h1 ⊢ <;> grind
    · simp only [h0, ↓reduceIte] at h1 ⊢; by_cases h1' : opPtr.hash = VestaFp.ofNat 1
      · simp only [h1', ↓reduceIte] at h1 ⊢; split_ifs at h1 ⊢ <;> grind
      · simp only [h1', ↓reduceIte] at h1 ⊢; by_cases h2 : opPtr.hash = VestaFp.ofNat 2
        · simp only [h2, ↓reduceIte] at h1 ⊢; exact h1
        · simp only [h2, ↓reduceIte] at h1 ⊢; by_cases h3 : opPtr.hash = VestaFp.ofNat 3
          · simp only [h3, ↓reduceIte] at h1 ⊢; exact h1
          · simp only [h3, ↓reduceIte] at h1 ⊢; by_cases h4 : opPtr.hash = VestaFp.ofNat 4
            · simp only [h4, ↓reduceIte] at h1 ⊢; split_ifs at h1 ⊢ <;> grind
            · simp only [h4, ↓reduceIte] at h1 ⊢; by_cases h5 : opPtr.hash = VestaFp.ofNat 5
              · simp only [h5, ↓reduceIte] at h1 ⊢; split_ifs at h1 ⊢ <;> grind
              · simp only [h5, ↓reduceIte] at h1 ⊢; exact h1
  · simp only [htag, ne_eq, not_false_eq_true, ↓reduceIte] at h1 ⊢; exact h1

def stepOp1HonestPost (store : Store) (active : VestaFp) (opPtr v : Ptr VestaFp)
    (out : (Ptr VestaFp × VestaFp) × VestaFp) : Prop :=
  active = 1 → opPtr.tag = Tag.op →
    (opPtr.hash = VestaFp.ofNat 0 → v.tag = Tag.cons → ∀ a b, store.pairs[v.hash]? = some (a, b) → out.1.1 = a) ∧
    (opPtr.hash = VestaFp.ofNat 1 → v.tag = Tag.cons → ∀ a b, store.pairs[v.hash]? = some (a, b) → out.1.1 = b) ∧
    (opPtr.hash = VestaFp.ofNat 4 → (v.tag = Tag.comm ∨ v.tag = Tag.num) → ∀ s p, store.comms[v.hash]? = some (s, p) → out.1.1 = p) ∧
    (opPtr.hash = VestaFp.ofNat 5 → (v.tag = Tag.comm ∨ v.tag = Tag.num) → ∀ s p, store.comms[v.hash]? = some (s, p) →
      out.1.1 = ⟨Tag.num, s⟩ ∧ out.2 = if p.tag = Tag.u64 then p.hash else 0)

private structure Op1Sels where
  isOpTag : Lin VestaFp
  opValid : Lin VestaFp
  opCar : Lin VestaFp
  opCdr : Lin VestaFp
  opAtom : Lin VestaFp
  opCommit : Lin VestaFp
  opOpen : Lin VestaFp
  opSecret : Lin VestaFp
  opNum : Lin VestaFp
  opU64 : Lin VestaFp
  opComm : Lin VestaFp
  vIsNil : Lin VestaFp
  vIsCons : Lin VestaFp
  vIsNum : Lin VestaFp
  vIsU64 : Lin VestaFp
  vIsComm : Lin VestaFp

private def Op1Sels.Eval (env : Env VestaFp) (active : Lin VestaFp) (opPtr v : Ptr (Lin VestaFp)) (s : Op1Sels) : Prop :=
  s.isOpTag.eval env = (if opPtr.tag.eval env = Tag.op then 1 else 0) ∧
  s.opValid.eval env = (if active.eval env = 1 ∧ s.isOpTag.eval env = 1 then 1 else 0) ∧
  s.opCar.eval env = (if opPtr.hash.eval env = VestaFp.ofNat 0 then 1 else 0) ∧
  s.opCdr.eval env = (if opPtr.hash.eval env = VestaFp.ofNat 1 then 1 else 0) ∧
  s.opAtom.eval env = (if opPtr.hash.eval env = VestaFp.ofNat 2 then 1 else 0) ∧
  s.opCommit.eval env = (if opPtr.hash.eval env = VestaFp.ofNat 3 then 1 else 0) ∧
  s.opOpen.eval env = (if opPtr.hash.eval env = VestaFp.ofNat 4 then 1 else 0) ∧
  s.opSecret.eval env = (if opPtr.hash.eval env = VestaFp.ofNat 5 then 1 else 0) ∧
  s.opNum.eval env = (if opPtr.hash.eval env = VestaFp.ofNat 6 then 1 else 0) ∧
  s.opU64.eval env = (if opPtr.hash.eval env = VestaFp.ofNat 7 then 1 else 0) ∧
  s.opComm.eval env = (if opPtr.hash.eval env = VestaFp.ofNat 8 then 1 else 0) ∧
  s.vIsNil.eval env = (if v.tag.eval env = Tag.nil then 1 else 0) ∧
  s.vIsCons.eval env = (if v.tag.eval env = Tag.cons then 1 else 0) ∧
  s.vIsNum.eval env = (if v.tag.eval env = Tag.num then 1 else 0) ∧
  s.vIsU64.eval env = (if v.tag.eval env = Tag.u64 then 1 else 0) ∧
  s.vIsComm.eval env = (if v.tag.eval env = Tag.comm then 1 else 0)

private def Op1Sels.Wf (b : Bool) (n : Nat) (s : Op1Sels) : Prop :=
  s.isOpTag.wfBelow b n ∧ s.opValid.wfBelow b n ∧ s.opCar.wfBelow b n ∧ s.opCdr.wfBelow b n ∧
  s.opAtom.wfBelow b n ∧ s.opCommit.wfBelow b n ∧ s.opOpen.wfBelow b n ∧ s.opSecret.wfBelow b n ∧
  s.opNum.wfBelow b n ∧ s.opU64.wfBelow b n ∧ s.opComm.wfBelow b n ∧ s.vIsNil.wfBelow b n ∧
  s.vIsCons.wfBelow b n ∧ s.vIsNum.wfBelow b n ∧ s.vIsU64.wfBelow b n ∧ s.vIsComm.wfBelow b n

private structure Op1Mid where
  carOrCdrCons : Lin VestaFp
  activeConsUnpack : Lin VestaFp
  openOrSecretValid : Lin VestaFp
  activeOpenComm : Lin VestaFp
  carPtr : Ptr (Lin VestaFp)
  cdrPtr : Ptr (Lin VestaFp)
  commitH : Lin VestaFp
  commSec : Lin VestaFp
  commPayload : Ptr (Lin VestaFp)
  carRes : Ptr (Lin VestaFp)
  cdrRes : Ptr (Lin VestaFp)
  u64Num : Lin VestaFp
  activeTrunc : Lin VestaFp
  truncHash : Lin VestaFp
  u64Hash : Lin VestaFp

private def Op1Mid.Eval (env : Env VestaFp) (v : Ptr (Lin VestaFp)) (s : Op1Sels) (m : Op1Mid) : Prop :=
  m.carOrCdrCons.eval env = (if (s.opCar + s.opCdr).eval env = 1 ∧ s.vIsCons.eval env = 1 then 1 else 0) ∧
  m.activeConsUnpack.eval env = (if s.opValid.eval env = 1 ∧ m.carOrCdrCons.eval env = 1 then 1 else 0) ∧
  m.openOrSecretValid.eval env = (if (s.opOpen + s.opSecret).eval env = 1 ∧ (s.vIsComm + s.vIsNum).eval env = 1 then 1 else 0) ∧
  m.activeOpenComm.eval env = (if s.opValid.eval env = 1 ∧ m.openOrSecretValid.eval env = 1 then 1 else 0) ∧
  (m.activeConsUnpack.eval env = 1 → Lang.hashPair (evalShape (In := Ptr) env m.carPtr) (evalShape (In := Ptr) env m.cdrPtr) = v.hash.eval env) ∧
  (s.opCommit.eval env = 1 → m.commitH.eval env = Lang.poseidonCommHash 0 (evalShape (In := Ptr) env v)) ∧
  (m.activeOpenComm.eval env = 1 → Lang.poseidonCommHash (m.commSec.eval env) (evalShape (In := Ptr) env m.commPayload) = v.hash.eval env) ∧
  evalShape (In := Ptr) env m.carRes = (if s.vIsCons.eval env = 1 then evalShape (In := Ptr) env m.carPtr else nilPtr) ∧
  evalShape (In := Ptr) env m.cdrRes = (if s.vIsCons.eval env = 1 then evalShape (In := Ptr) env m.cdrPtr else nilPtr) ∧
  m.u64Num.eval env = (if s.opU64.eval env = 1 ∧ s.vIsNum.eval env = 1 then 1 else 0) ∧
  m.activeTrunc.eval env = (if s.opValid.eval env = 1 ∧ m.u64Num.eval env = 1 then 1 else 0) ∧
  m.truncHash.eval env = (if m.activeTrunc.eval env = 1 then VestaFp.ofNat ((v.hash.eval env).toNat % 2 ^ 64) else 0) ∧
  m.u64Hash.eval env = (if s.vIsNum.eval env = 1 then m.truncHash.eval env else v.hash.eval env)

private def Op1Mid.Wf (b : Bool) (n : Nat) (m : Op1Mid) : Prop :=
  m.carOrCdrCons.wfBelow b n ∧ m.activeConsUnpack.wfBelow b n ∧ m.openOrSecretValid.wfBelow b n ∧
  m.activeOpenComm.wfBelow b n ∧ AllWires.all (T := Ptr) (Lin.wfBelow b n) m.carPtr ∧
  AllWires.all (T := Ptr) (Lin.wfBelow b n) m.cdrPtr ∧ m.commitH.wfBelow b n ∧ m.commSec.wfBelow b n ∧
  AllWires.all (T := Ptr) (Lin.wfBelow b n) m.commPayload ∧ AllWires.all (T := Ptr) (Lin.wfBelow b n) m.carRes ∧
  AllWires.all (T := Ptr) (Lin.wfBelow b n) m.cdrRes ∧ m.u64Num.wfBelow b n ∧ m.activeTrunc.wfBelow b n ∧
  m.truncHash.wfBelow b n ∧ m.u64Hash.wfBelow b n

private def stepOp1Tail (v : Ptr (Lin VestaFp)) (s : Op1Sels) (m : Op1Mid) :
    Circuit VestaFp H ((Ptr (Lin VestaFp) × Lin VestaFp) × Lin VestaFp) := do
  let vIsNilOrCons := s.vIsNil + s.vIsCons; let vIsCommOrNum := s.vIsComm + s.vIsNum
  let vIsNumOrU64 := s.vIsNum + s.vIsU64; let vIsNumU64Comm := s.vIsNum + s.vIsU64 + s.vIsComm
  let atomRes : Ptr (Lin VestaFp) := boolPtrLin (1 - s.vIsCons)
  let commitRes : Ptr (Lin VestaFp) := ⟨.const Tag.comm, m.commitH⟩
  let openRes : Ptr (Lin VestaFp) := m.commPayload
  let secretRes : Ptr (Lin VestaFp) := ⟨.const Tag.num, m.commSec⟩
  let numRes : Ptr (Lin VestaFp) := ⟨.const Tag.num, v.hash⟩
  let u64Res : Ptr (Lin VestaFp) := ⟨.const Tag.u64, m.u64Hash⟩
  let commRes : Ptr (Lin VestaFp) := ⟨.const Tag.comm, v.hash⟩
  let okPerOp ← caseSelect [(s.opCar, vIsNilOrCons), (s.opCdr, vIsNilOrCons), (s.opAtom, 1), (s.opCommit, 1),
    (s.opOpen, vIsCommOrNum), (s.opSecret, vIsCommOrNum), (s.opNum, vIsNumU64Comm), (s.opU64, vIsNumOrU64), (s.opComm, vIsCommOrNum)]
  let isOk ← boolAnd s.isOpTag okPerOp
  let resVal ← caseSelectPtr [(s.opCar, m.carRes), (s.opCdr, m.cdrRes), (s.opAtom, atomRes), (s.opCommit, commitRes),
    (s.opOpen, openRes), (s.opSecret, secretRes), (s.opNum, numRes), (s.opU64, u64Res), (s.opComm, commRes)]
  let activeOp1Advice := m.activeConsUnpack + m.activeOpenComm
  let op1AdvicePtr ← VM.selectPtr s.opSecret m.commPayload resVal
  condAssertValTag activeOp1Advice op1AdvicePtr.tag
  condAssertNilCanon activeOp1Advice op1AdvicePtr
  let activeSecret ← boolAnd m.activeOpenComm s.opSecret
  let secU64Hash ← condU64HashGate activeSecret Tag.u64 m.commPayload
  pure ((resVal, 1 - isOk), secU64Hash)

private def stepOp1Mid (proj : H → Store) (v : Ptr (Lin VestaFp)) (s : Op1Sels) :
    Circuit VestaFp H ((Ptr (Lin VestaFp) × Lin VestaFp) × Lin VestaFp) := do
  let params := Lang.poseidonT5Params; let vIsCommOrNum := s.vIsComm + s.vIsNum
  let carOrCdrCons ← boolAnd (s.opCar + s.opCdr) s.vIsCons
  let activeConsUnpack ← boolAnd s.opValid carOrCdrCons
  let openOrSecretValid ← boolAnd (s.opOpen + s.opSecret) vIsCommOrNum
  let activeOpenComm ← boolAnd s.opValid openOrSecretValid
  let (carPtr, cdrPtr, commitH, commSec, commPayload) ←
    condOp1Poseidon proj params (s.opCar + s.opCdr) s.opCommit activeConsUnpack activeOpenComm v
  let carRes ← VM.selectPtr s.vIsCons carPtr nilPtrLin
  let cdrRes ← VM.selectPtr s.vIsCons cdrPtr nilPtrLin
  let u64Num ← boolAnd s.opU64 s.vIsNum
  let activeTrunc ← boolAnd s.opValid u64Num
  let truncHash ← u64Truncate activeTrunc v.hash
  let u64Hash ← select s.vIsNum truncHash v.hash
  stepOp1Tail v s ⟨carOrCdrCons, activeConsUnpack, openOrSecretValid, activeOpenComm,
    carPtr, cdrPtr, commitH, commSec, commPayload, carRes, cdrRes, u64Num, activeTrunc, truncHash, u64Hash⟩

private theorem stepOp1_eq_split (proj : H → Store) (active : Lin VestaFp) (opPtr v : Ptr (Lin VestaFp)) :
    stepOp1 (H := H) proj active opPtr v = scope "stepOp1" (do
      let isOpTag ← isEqual opPtr.tag (.const Tag.op); let opValid ← boolAnd active isOpTag
      let opCar ← isEqual opPtr.hash (.const (VestaFp.ofNat 0)); let opCdr ← isEqual opPtr.hash (.const (VestaFp.ofNat 1))
      let opAtom ← isEqual opPtr.hash (.const (VestaFp.ofNat 2)); let opCommit ← isEqual opPtr.hash (.const (VestaFp.ofNat 3))
      let opOpen ← isEqual opPtr.hash (.const (VestaFp.ofNat 4)); let opSecret ← isEqual opPtr.hash (.const (VestaFp.ofNat 5))
      let opNum ← isEqual opPtr.hash (.const (VestaFp.ofNat 6)); let opU64 ← isEqual opPtr.hash (.const (VestaFp.ofNat 7))
      let opComm ← isEqual opPtr.hash (.const (VestaFp.ofNat 8))
      let vIsNil ← isEqual v.tag (.const Tag.nil); let vIsCons ← isEqual v.tag (.const Tag.cons)
      let vIsNum ← isEqual v.tag (.const Tag.num); let vIsU64 ← isEqual v.tag (.const Tag.u64)
      let vIsComm ← isEqual v.tag (.const Tag.comm)
      stepOp1Mid proj v ⟨isOpTag, opValid, opCar, opCdr, opAtom, opCommit, opOpen, opSecret,
        opNum, opU64, opComm, vIsNil, vIsCons, vIsNum, vIsU64, vIsComm⟩) := by
  unfold stepOp1 stepOp1Mid stepOp1Tail; rfl

section StepOp1VM

open scoped VMWP

private theorem op1_disj_co {env : Env VestaFp} {active : Lin VestaFp} {opPtr v : Ptr (Lin VestaFp)}
    {s : Op1Sels} {m : Op1Mid} (hs : s.Eval env active opPtr v) (hm : m.Eval env v s) :
    ¬ (m.activeConsUnpack.eval env = 1 ∧ m.activeOpenComm.eval env = 1) := by
  obtain ⟨_, _, h0, h1, _, _, h4, h5, _⟩ := hs; obtain ⟨hc1, hc2, ho1, ho2, _⟩ := hm
  simp only [Lin.eval_add] at hc1 ho1; grind

private theorem condOp1Poseidon_pre_of_op1 {proj : H → Store} {env : Env VestaFp}
    {active : Lin VestaFp} {opPtr v : Ptr (Lin VestaFp)} {s : Op1Sels}
    {carOrCdrCons activeConsUnpack openOrSecretValid activeOpenComm : Lin VestaFp}
    (hs : s.Eval env active opPtr v)
    (h1 : carOrCdrCons.eval env = if (s.opCar + s.opCdr).eval env = 1 ∧ s.vIsCons.eval env = 1 then 1 else 0)
    (h2 : activeConsUnpack.eval env = if s.opValid.eval env = 1 ∧ carOrCdrCons.eval env = 1 then 1 else 0)
    (h3 : openOrSecretValid.eval env = if (s.opOpen + s.opSecret).eval env = 1 ∧ (s.vIsComm + s.vIsNum).eval env = 1 then 1 else 0)
    (h4 : activeOpenComm.eval env = if s.opValid.eval env = 1 ∧ openOrSecretValid.eval env = 1 then 1 else 0) :
    (condOp1PoseidonSpec (F := VestaFp) (H := H) proj Lang.poseidonT5Params).pre
      (((s.opCar + s.opCdr).eval env, s.opCommit.eval env, activeConsUnpack.eval env, activeOpenComm.eval env),
       evalShape (In := Ptr) env v) := by
  have h0 := hs.2.2.1; have h1' := hs.2.2.2.1; have h3' := hs.2.2.2.2.2.1
  have h4' := hs.2.2.2.2.2.2.1; have h5' := hs.2.2.2.2.2.2.2.1; clear hs
  simp only [condOp1PoseidonSpec, IsBool, Lin.eval_add] at h1 h3 ⊢
  refine ⟨by grind, by grind, by grind, by grind, by grind, by grind, by grind⟩

private theorem opCode_cases9 (x : VestaFp) :
    x = VestaFp.ofNat 0 ∨ x = VestaFp.ofNat 1 ∨ x = VestaFp.ofNat 2 ∨ x = VestaFp.ofNat 3 ∨
    x = VestaFp.ofNat 4 ∨ x = VestaFp.ofNat 5 ∨ x = VestaFp.ofNat 6 ∨ x = VestaFp.ofNat 7 ∨
    x = VestaFp.ofNat 8 ∨ (x ≠ VestaFp.ofNat 0 ∧ x ≠ VestaFp.ofNat 1 ∧ x ≠ VestaFp.ofNat 2 ∧
      x ≠ VestaFp.ofNat 3 ∧ x ≠ VestaFp.ofNat 4 ∧ x ≠ VestaFp.ofNat 5 ∧ x ≠ VestaFp.ofNat 6 ∧
      x ≠ VestaFp.ofNat 7 ∧ x ≠ VestaFp.ofNat 8) := by
  by_cases h0 : x = VestaFp.ofNat 0; · exact Or.inl h0
  by_cases h1 : x = VestaFp.ofNat 1; · exact Or.inr (Or.inl h1)
  by_cases h2 : x = VestaFp.ofNat 2; · exact Or.inr (Or.inr (Or.inl h2))
  by_cases h3 : x = VestaFp.ofNat 3; · exact Or.inr (Or.inr (Or.inr (Or.inl h3)))
  by_cases h4 : x = VestaFp.ofNat 4; · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h4))))
  by_cases h5 : x = VestaFp.ofNat 5; · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h5)))))
  by_cases h6 : x = VestaFp.ofNat 6; · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h6))))))
  by_cases h7 : x = VestaFp.ofNat 7; · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h7)))))))
  by_cases h8 : x = VestaFp.ofNat 8; · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h8))))))))
  exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8⟩))))))))

private theorem ws_at {x : VestaFp} {l : List (VestaFp × VestaFp)} (h : x = weightedSum l)
    (j : Fin l.length) (hj1 : l[j].1 = 1) (hj0 : ∀ i : Fin l.length, i ≠ j → l[i].1 = 0) :
    x = l[j].2 := h.trans (weightedSum_of_oneHot l j hj1 hj0)

private theorem wsp_at {x : Ptr VestaFp} {l : List (VestaFp × Ptr VestaFp)} (h : x = weightedSumPtr l)
    (j : Fin l.length) (hj1 : l[j].1 = 1) (hj0 : ∀ i : Fin l.length, i ≠ j → l[i].1 = 0) :
    x = l[j].2 := h.trans (weightedSumPtr_of_oneHot l j hj1 hj0)

private theorem stepOp1Ptr_post_aux {env : Env VestaFp} {active : Lin VestaFp} {opPtr v : Ptr (Lin VestaFp)}
    {s : Op1Sels} {m : Op1Mid} {okPerOp isOk activeSecret secU64Hash : Lin VestaFp}
    {resVal op1AdvicePtr : Ptr (Lin VestaFp)} {qs : List (Vector VestaFp 5)}
    (hs : s.Eval env active opPtr v) (hm : m.Eval env v s)
    (hok : okPerOp.eval env = weightedSum [
      (s.opCar.eval env, s.vIsNil.eval env + s.vIsCons.eval env), (s.opCdr.eval env, s.vIsNil.eval env + s.vIsCons.eval env),
      (s.opAtom.eval env, 1), (s.opCommit.eval env, 1),
      (s.opOpen.eval env, s.vIsComm.eval env + s.vIsNum.eval env), (s.opSecret.eval env, s.vIsComm.eval env + s.vIsNum.eval env),
      (s.opNum.eval env, s.vIsNum.eval env + s.vIsU64.eval env + s.vIsComm.eval env),
      (s.opU64.eval env, s.vIsNum.eval env + s.vIsU64.eval env), (s.opComm.eval env, s.vIsComm.eval env + s.vIsNum.eval env)])
    (hisOk : isOk.eval env = if s.isOpTag.eval env = 1 ∧ okPerOp.eval env = 1 then 1 else 0)
    (hres : evalShape (In := Ptr) env resVal = weightedSumPtr [
      (s.opCar.eval env, evalShape (In := Ptr) env m.carRes), (s.opCdr.eval env, evalShape (In := Ptr) env m.cdrRes),
      (s.opAtom.eval env, if 1 - s.vIsCons.eval env = 1 then tPtr else nilPtr),
      (s.opCommit.eval env, ⟨Tag.comm, m.commitH.eval env⟩), (s.opOpen.eval env, evalShape (In := Ptr) env m.commPayload),
      (s.opSecret.eval env, ⟨Tag.num, m.commSec.eval env⟩), (s.opNum.eval env, ⟨Tag.num, v.hash.eval env⟩),
      (s.opU64.eval env, ⟨Tag.u64, m.u64Hash.eval env⟩), (s.opComm.eval env, ⟨Tag.comm, v.hash.eval env⟩)])
    (hadv : evalShape (In := Ptr) env op1AdvicePtr = if s.opSecret.eval env = 1 then evalShape (In := Ptr) env m.commPayload else evalShape (In := Ptr) env resVal)
    (hvt : m.activeConsUnpack.eval env + m.activeOpenComm.eval env = 1 → (op1AdvicePtr.tag.eval env).toNat < 8)
    (hnc : m.activeConsUnpack.eval env + m.activeOpenComm.eval env = 1 → op1AdvicePtr.tag.eval env = 0 → op1AdvicePtr.hash.eval env = 0)
    (hactSec : activeSecret.eval env = if m.activeOpenComm.eval env = 1 ∧ s.opSecret.eval env = 1 then 1 else 0)
    (hsecU64 : secU64Hash.eval env = if activeSecret.eval env = 1 ∧ m.commPayload.tag.eval env = Tag.u64 then m.commPayload.hash.eval env else 0)
    (hpairMem : m.activeConsUnpack.eval env = 1 → pairPermInput (evalShape (In := Ptr) env m.carPtr) (evalShape (In := Ptr) env m.cdrPtr) ∈ qs)
    (hcommMem : m.activeOpenComm.eval env = 1 → commPermInput (m.commSec.eval env) (evalShape (In := Ptr) env m.commPayload) ∈ qs) :
    stepOp1PtrPostWithQueries qs (active.eval env, evalShape (In := Ptr) env opPtr, evalShape (In := Ptr) env v)
      ((evalShape (In := Ptr) env resVal, 1 - isOk.eval env), secU64Hash.eval env) := by
  obtain ⟨hisOpTag, hopValid, hopCar, hopCdr, hopAtom, hopCommit, hopOpen, hopSecret, hopNum, hopU64, hopComm,
    hvIsNil, hvIsCons, hvIsNum, hvIsU64, hvIsComm⟩ := hs
  obtain ⟨hcarOrCdrCons, hactiveConsUnpack, hopenOrSecretValid, hactiveOpenComm,
    hpairRes, hcommitH, hcommRes, hcarRes, hcdrRes, hu64Num, hactiveTrunc, htruncHash, hu64Hash⟩ := hm
  simp only [Lin.eval_add] at hcarOrCdrCons hopenOrSecretValid
  unfold stepOp1PtrPostWithQueries; dsimp only [evalShape_ptr] at *
  have hnil0 : Tag.nil = 0 := Nat.cast_zero
  refine ⟨isBool_one_sub (isBool_of_eq_ite hisOk), fun hact0 => ?_, fun hact1 => ?_⟩
  · simp only [hact0, zero_ne_one, false_and, ↓reduceIte] at hopValid
    simp only [hopValid, zero_ne_one, false_and, ↓reduceIte] at hactiveOpenComm
    simp only [hactiveOpenComm, zero_ne_one, false_and, ↓reduceIte] at hactSec
    simp only [hactSec, zero_ne_one, false_and, ↓reduceIte] at hsecU64
    exact hsecU64
  by_cases htag : opPtr.tag.eval env = Tag.op
  · simp only [htag, hact1, ne_eq, not_true_eq_false, ↓reduceIte, true_and] at hisOpTag hopValid hisOk ⊢
    simp only [hisOpTag, ↓reduceIte, true_and] at hopValid hisOk
    have hsec0_of : s.opSecret.eval env = 0 → secU64Hash.eval env = 0 := fun h => by
      simp only [hsecU64, hactSec, h, zero_ne_one, and_false, false_and, ↓reduceIte]
    have hok0_err : okPerOp.eval env = 0 → 1 - isOk.eval env = 1 := fun h => by
      simp only [hisOk, h, zero_ne_one, ↓reduceIte, sub_zero]
    have hok1_err : okPerOp.eval env = 1 → 1 - isOk.eval env = 0 := fun h => by
      simp only [hisOk, h, ↓reduceIte, sub_self]
    rcases opCode_cases9 (opPtr.hash.eval env) with h0 | h1 | h2 | h3 | h4 | h5 | h6 | h7 | h8 | hother
    · simp (discharger := decide) only [h0, opCode_eq_false, ↓reduceIte] at hopCar hopCdr hopAtom hopCommit hopOpen hopSecret hopNum hopU64 hopComm ⊢
      have hsec0 := hsec0_of hopSecret
      have hok' := ws_at hok ⟨0, by simp⟩ hopCar (fun i hi => by fin_cases i <;> first | exact absurd rfl hi | assumption)
      have hres' := wsp_at hres ⟨0, by simp⟩ hopCar (fun i hi => by fin_cases i <;> first | exact absurd rfl hi | assumption)
      simp only [Fin.getElem_fin, List.getElem_cons_zero] at hok' hres'
      simp only [hopSecret, zero_ne_one, ↓reduceIte] at hadv
      by_cases hc : v.tag.eval env = Tag.cons
      · have hactC : m.activeConsUnpack.eval env = 1 := by
          simp only [hactiveConsUnpack, hopValid, hcarOrCdrCons, hopCar, hopCdr, hvIsCons, hc, add_zero, and_self, ↓reduceIte]
        have hactO : m.activeOpenComm.eval env = 0 := by
          simp only [hactiveOpenComm, hopenOrSecretValid, hopOpen, hopSecret, add_zero, zero_ne_one, false_and, and_false, ↓reduceIte]
        have hok1 : okPerOp.eval env = 1 := by
          simp only [hok', hvIsNil, hvIsCons, hc, tag_nil_ne_cons.symm, ↓reduceIte, zero_add]
        have hcar : ({ tag := resVal.tag.eval env, hash := resVal.hash.eval env } : Ptr VestaFp) =
            { tag := m.carPtr.tag.eval env, hash := m.carPtr.hash.eval env } := by
          simpa only [hvIsCons, hc, ↓reduceIte] using hres'.trans hcarRes
        simp only [hc, ↓reduceIte]
        refine ⟨hok1_err hok1, ⟨evalShape (In := Ptr) env m.cdrPtr, ?_, ?_⟩, ?_, ?_, hsec0⟩
        · rw [hcar]; exact hpairRes hactC
        · rw [hcar]; exact hpairMem hactC
        · have ht := congrArg Ptr.tag hadv; dsimp only at ht; rw [← ht]; exact hvt (by rw [hactC, hactO, add_zero])
        · intro h; have ht := congrArg Ptr.tag hadv; have hh := congrArg Ptr.hash hadv; dsimp only at ht hh
          rw [← hh]; exact hnc (by rw [hactC, hactO, add_zero]) (ht.trans (h.trans hnil0))
      · by_cases hn : v.tag.eval env = Tag.nil
        · have hok1 : okPerOp.eval env = 1 := by
            simp only [hok', hvIsNil, hvIsCons, hn, tag_nil_ne_cons, ↓reduceIte, add_zero]
          simp only [hn, ↓reduceIte]
          exact ⟨hok1_err hok1, by simpa only [hvIsCons, hc, ↓reduceIte, zero_ne_one] using hres'.trans hcarRes, hsec0⟩
        · have hok0 : okPerOp.eval env = 0 := by
            simp only [hok', hvIsNil, hvIsCons, hc, hn, ↓reduceIte, add_zero]
          simp only [hc, hn, ↓reduceIte]; exact ⟨hok0_err hok0, hsec0⟩
    · simp (discharger := decide) only [h1, opCode_eq_false, ↓reduceIte] at hopCar hopCdr hopAtom hopCommit hopOpen hopSecret hopNum hopU64 hopComm ⊢
      have hsec0 := hsec0_of hopSecret
      have hok' := ws_at hok ⟨1, by simp⟩ hopCdr (fun i hi => by fin_cases i <;> first | exact absurd rfl hi | assumption)
      have hres' := wsp_at hres ⟨1, by simp⟩ hopCdr (fun i hi => by fin_cases i <;> first | exact absurd rfl hi | assumption)
      simp only [Fin.getElem_fin, List.getElem_cons_zero, List.getElem_cons_succ] at hok' hres'
      simp only [hopSecret, zero_ne_one, ↓reduceIte] at hadv
      by_cases hc : v.tag.eval env = Tag.cons
      · have hactC : m.activeConsUnpack.eval env = 1 := by
          simp only [hactiveConsUnpack, hopValid, hcarOrCdrCons, hopCar, hopCdr, hvIsCons, hc, zero_add, and_self, ↓reduceIte]
        have hactO : m.activeOpenComm.eval env = 0 := by
          simp only [hactiveOpenComm, hopenOrSecretValid, hopOpen, hopSecret, add_zero, zero_ne_one, false_and, and_false, ↓reduceIte]
        have hok1 : okPerOp.eval env = 1 := by
          simp only [hok', hvIsNil, hvIsCons, hc, tag_nil_ne_cons.symm, ↓reduceIte, zero_add]
        have hcdr : ({ tag := resVal.tag.eval env, hash := resVal.hash.eval env } : Ptr VestaFp) =
            { tag := m.cdrPtr.tag.eval env, hash := m.cdrPtr.hash.eval env } := by
          simpa only [hvIsCons, hc, ↓reduceIte] using hres'.trans hcdrRes
        simp only [hc, ↓reduceIte]
        refine ⟨hok1_err hok1, ⟨evalShape (In := Ptr) env m.carPtr, ?_, ?_⟩, ?_, ?_, hsec0⟩
        · rw [hcdr]; exact hpairRes hactC
        · rw [hcdr]; exact hpairMem hactC
        · have ht := congrArg Ptr.tag hadv; dsimp only at ht; rw [← ht]; exact hvt (by rw [hactC, hactO, add_zero])
        · intro h; have ht := congrArg Ptr.tag hadv; have hh := congrArg Ptr.hash hadv; dsimp only at ht hh
          rw [← hh]; exact hnc (by rw [hactC, hactO, add_zero]) (ht.trans (h.trans hnil0))
      · by_cases hn : v.tag.eval env = Tag.nil
        · have hok1 : okPerOp.eval env = 1 := by
            simp only [hok', hvIsNil, hvIsCons, hn, tag_nil_ne_cons, ↓reduceIte, add_zero]
          simp only [hn, ↓reduceIte]
          exact ⟨hok1_err hok1, by simpa only [hvIsCons, hc, ↓reduceIte, zero_ne_one] using hres'.trans hcdrRes, hsec0⟩
        · have hok0 : okPerOp.eval env = 0 := by
            simp only [hok', hvIsNil, hvIsCons, hc, hn, ↓reduceIte, add_zero]
          simp only [hc, hn, ↓reduceIte]; exact ⟨hok0_err hok0, hsec0⟩
    · simp (discharger := decide) only [h2, opCode_eq_false, ↓reduceIte] at hopCar hopCdr hopAtom hopCommit hopOpen hopSecret hopNum hopU64 hopComm ⊢
      have hsec0 := hsec0_of hopSecret
      have hok' := ws_at hok ⟨2, by simp⟩ hopAtom (fun i hi => by fin_cases i <;> first | exact absurd rfl hi | assumption)
      have hres' := wsp_at hres ⟨2, by simp⟩ hopAtom (fun i hi => by fin_cases i <;> first | exact absurd rfl hi | assumption)
      simp only [Fin.getElem_fin, List.getElem_cons_zero, List.getElem_cons_succ] at hok' hres'
      refine ⟨hok1_err hok', ?_, hsec0⟩
      by_cases hc : v.tag.eval env = Tag.cons
      · simp only [hc, hvIsCons, ↓reduceIte, sub_self, zero_ne_one, ↓reduceIte] at hres' ⊢; exact hres'
      · simp only [hc, hvIsCons, ↓reduceIte, sub_zero, ↓reduceIte] at hres' ⊢; exact hres'
    · simp (discharger := decide) only [h3, opCode_eq_false, ↓reduceIte] at hopCar hopCdr hopAtom hopCommit hopOpen hopSecret hopNum hopU64 hopComm ⊢
      have hsec0 := hsec0_of hopSecret
      have hok' := ws_at hok ⟨3, by simp⟩ hopCommit (fun i hi => by fin_cases i <;> first | exact absurd rfl hi | assumption)
      have hres' := wsp_at hres ⟨3, by simp⟩ hopCommit (fun i hi => by fin_cases i <;> first | exact absurd rfl hi | assumption)
      simp only [Fin.getElem_fin, List.getElem_cons_zero, List.getElem_cons_succ] at hok' hres'
      exact ⟨hok1_err hok', by rw [hres', hcommitH hopCommit], hsec0⟩
    · simp (discharger := decide) only [h4, opCode_eq_false, ↓reduceIte] at hopCar hopCdr hopAtom hopCommit hopOpen hopSecret hopNum hopU64 hopComm ⊢
      have hsec0 := hsec0_of hopSecret
      have hok' := ws_at hok ⟨4, by simp⟩ hopOpen (fun i hi => by fin_cases i <;> first | exact absurd rfl hi | assumption)
      have hres' := wsp_at hres ⟨4, by simp⟩ hopOpen (fun i hi => by fin_cases i <;> first | exact absurd rfl hi | assumption)
      simp only [Fin.getElem_fin, List.getElem_cons_zero, List.getElem_cons_succ] at hok' hres'
      simp only [hopSecret, zero_ne_one, ↓reduceIte] at hadv
      by_cases hcn : v.tag.eval env = Tag.comm ∨ v.tag.eval env = Tag.num
      · have hcn1 : s.vIsComm.eval env + s.vIsNum.eval env = 1 := by
          rcases hcn with h | h
          · simp only [hvIsComm, hvIsNum, h, tag_num_ne_comm.symm, ↓reduceIte, add_zero]
          · simp only [hvIsComm, hvIsNum, h, tag_num_ne_comm, ↓reduceIte, zero_add]
        have hactC : m.activeConsUnpack.eval env = 0 := by
          simp only [hactiveConsUnpack, hcarOrCdrCons, hopCar, hopCdr, add_zero, zero_ne_one, false_and, and_false, ↓reduceIte]
        have hactO : m.activeOpenComm.eval env = 1 := by
          simp only [hactiveOpenComm, hopValid, hopenOrSecretValid, hopOpen, hopSecret, hcn1, add_zero, and_self, ↓reduceIte]
        simp only [hcn, ↓reduceIte]
        refine ⟨hok1_err (hok'.trans hcn1), ⟨m.commSec.eval env, ?_, ?_⟩, ?_, ?_, hsec0⟩
        · rw [hres']; exact hcommRes hactO
        · rw [hres']; exact hcommMem hactO
        · have ht := congrArg Ptr.tag hadv; dsimp only at ht; rw [← ht]; exact hvt (by rw [hactC, hactO, zero_add])
        · intro h; have ht := congrArg Ptr.tag hadv; have hh := congrArg Ptr.hash hadv; dsimp only at ht hh
          rw [← hh]; exact hnc (by rw [hactC, hactO, zero_add]) (ht.trans (h.trans hnil0))
      · have hcn0 : s.vIsComm.eval env + s.vIsNum.eval env = 0 := by
          push Not at hcn; simp only [hvIsComm, hvIsNum, hcn.1, hcn.2, ↓reduceIte, add_zero]
        simp only [hcn, ↓reduceIte]; exact ⟨hok0_err (hok'.trans hcn0), hsec0⟩
    · simp (discharger := decide) only [h5, opCode_eq_false, ↓reduceIte] at hopCar hopCdr hopAtom hopCommit hopOpen hopSecret hopNum hopU64 hopComm ⊢
      have hok' := ws_at hok ⟨5, by simp⟩ hopSecret (fun i hi => by fin_cases i <;> first | exact absurd rfl hi | assumption)
      have hres' := wsp_at hres ⟨5, by simp⟩ hopSecret (fun i hi => by fin_cases i <;> first | exact absurd rfl hi | assumption)
      simp only [Fin.getElem_fin, List.getElem_cons_zero, List.getElem_cons_succ] at hok' hres'
      simp only [hopSecret, ↓reduceIte] at hadv
      by_cases hcn : v.tag.eval env = Tag.comm ∨ v.tag.eval env = Tag.num
      · have hcn1 : s.vIsComm.eval env + s.vIsNum.eval env = 1 := by
          rcases hcn with h | h
          · simp only [hvIsComm, hvIsNum, h, tag_num_ne_comm.symm, ↓reduceIte, add_zero]
          · simp only [hvIsComm, hvIsNum, h, tag_num_ne_comm, ↓reduceIte, zero_add]
        have hactC : m.activeConsUnpack.eval env = 0 := by
          simp only [hactiveConsUnpack, hcarOrCdrCons, hopCar, hopCdr, add_zero, zero_ne_one, false_and, and_false, ↓reduceIte]
        have hactO : m.activeOpenComm.eval env = 1 := by
          simp only [hactiveOpenComm, hopValid, hopenOrSecretValid, hopOpen, hopSecret, hcn1, zero_add, and_self, ↓reduceIte]
        have has1 : activeSecret.eval env = 1 := by simp only [hactSec, hactO, hopSecret, and_self, ↓reduceIte]
        simp only [hcn, ↓reduceIte]
        refine ⟨hok1_err (hok'.trans hcn1), m.commSec.eval env, evalShape (In := Ptr) env m.commPayload,
          by simpa only [evalShape_ptr] using hcommRes hactO, by simpa only [evalShape_ptr] using hcommMem hactO, hres', ?_, ?_, ?_⟩
        · dsimp only [evalShape_ptr]; have ht := congrArg Ptr.tag hadv; dsimp only at ht; rw [← ht]; exact hvt (by rw [hactC, hactO, zero_add])
        · dsimp only [evalShape_ptr]; intro h; have ht := congrArg Ptr.tag hadv; have hh := congrArg Ptr.hash hadv; dsimp only at ht hh
          rw [← hh]; exact hnc (by rw [hactC, hactO, zero_add]) (ht.trans (h.trans hnil0))
        · rw [hsecU64, has1]; simp only [true_and, evalShape_ptr]; rfl
      · have hcn0 : s.vIsComm.eval env + s.vIsNum.eval env = 0 := by
          push Not at hcn; simp only [hvIsComm, hvIsNum, hcn.1, hcn.2, ↓reduceIte, add_zero]
        have hactO : m.activeOpenComm.eval env = 0 := by
          simp only [hactiveOpenComm, hopenOrSecretValid, hcn0, zero_ne_one, and_false, ↓reduceIte]
        simp only [hcn, ↓reduceIte]
        exact ⟨hok0_err (hok'.trans hcn0), by simp only [hsecU64, hactSec, hactO, zero_ne_one, false_and, ↓reduceIte]⟩
    · simp (discharger := decide) only [h6, opCode_eq_false, ↓reduceIte] at hopCar hopCdr hopAtom hopCommit hopOpen hopSecret hopNum hopU64 hopComm ⊢
      have hsec0 := hsec0_of hopSecret
      have hok' := ws_at hok ⟨6, by simp⟩ hopNum (fun i hi => by fin_cases i <;> first | exact absurd rfl hi | assumption)
      have hres' := wsp_at hres ⟨6, by simp⟩ hopNum (fun i hi => by fin_cases i <;> first | exact absurd rfl hi | assumption)
      simp only [Fin.getElem_fin, List.getElem_cons_zero, List.getElem_cons_succ] at hok' hres'
      by_cases hvalid : v.tag.eval env = Tag.num ∨ v.tag.eval env = Tag.u64 ∨ v.tag.eval env = Tag.comm
      · have hv1 : s.vIsNum.eval env + s.vIsU64.eval env + s.vIsComm.eval env = 1 := by
          rcases hvalid with h | h | h
          · simp only [hvIsNum, hvIsU64, hvIsComm, h, tag_num_ne_u64, tag_num_ne_comm, ↓reduceIte, add_zero]
          · simp only [hvIsNum, hvIsU64, hvIsComm, h, tag_num_ne_u64.symm, tag_u64_ne_comm, ↓reduceIte, zero_add, add_zero]
          · simp only [hvIsNum, hvIsU64, hvIsComm, h, tag_num_ne_comm.symm, tag_u64_ne_comm.symm, ↓reduceIte, zero_add]
        simp only [hvalid, ↓reduceIte]; exact ⟨hok1_err (hok'.trans hv1), hres', hsec0⟩
      · have hv0 : s.vIsNum.eval env + s.vIsU64.eval env + s.vIsComm.eval env = 0 := by
          push Not at hvalid; simp only [hvIsNum, hvIsU64, hvIsComm, hvalid.1, hvalid.2.1, hvalid.2.2, ↓reduceIte, add_zero]
        simp only [hvalid, ↓reduceIte]; exact ⟨hok0_err (hok'.trans hv0), hsec0⟩
    · simp (discharger := decide) only [h7, opCode_eq_false, ↓reduceIte] at hopCar hopCdr hopAtom hopCommit hopOpen hopSecret hopNum hopU64 hopComm ⊢
      have hsec0 := hsec0_of hopSecret
      have hok' := ws_at hok ⟨7, by simp⟩ hopU64 (fun i hi => by fin_cases i <;> first | exact absurd rfl hi | assumption)
      have hres' := wsp_at hres ⟨7, by simp⟩ hopU64 (fun i hi => by fin_cases i <;> first | exact absurd rfl hi | assumption)
      simp only [Fin.getElem_fin, List.getElem_cons_zero, List.getElem_cons_succ] at hok' hres'
      by_cases hnm : v.tag.eval env = Tag.num
      · have hok1 : okPerOp.eval env = 1 := by
          simp only [hok', hvIsNum, hvIsU64, hnm, tag_num_ne_u64, ↓reduceIte, add_zero]
        have htr1 : m.activeTrunc.eval env = 1 := by
          simp only [hactiveTrunc, hopValid, hu64Num, hopU64, hvIsNum, hnm, and_self, ↓reduceIte]
        simp only [hnm, ↓reduceIte]
        exact ⟨hok1_err hok1, by rw [hres', hu64Hash, hvIsNum]; simp only [hnm, ↓reduceIte, htruncHash, htr1], hsec0⟩
      · by_cases hu : v.tag.eval env = Tag.u64
        · have hok1 : okPerOp.eval env = 1 := by
            simp only [hok', hvIsNum, hvIsU64, hu, tag_num_ne_u64.symm, ↓reduceIte, zero_add]
          simp only [hu, ↓reduceIte]
          exact ⟨hok1_err hok1, by rw [hres', hu64Hash, hvIsNum]; simp only [hnm, ↓reduceIte, zero_ne_one], hsec0⟩
        · have hok0 : okPerOp.eval env = 0 := by
            simp only [hok', hvIsNum, hvIsU64, hnm, hu, ↓reduceIte, add_zero]
          simp only [hnm, hu, ↓reduceIte]; exact ⟨hok0_err hok0, hsec0⟩
    · simp (discharger := decide) only [h8, opCode_eq_false, ↓reduceIte] at hopCar hopCdr hopAtom hopCommit hopOpen hopSecret hopNum hopU64 hopComm ⊢
      have hsec0 := hsec0_of hopSecret
      have hok' := ws_at hok ⟨8, by simp⟩ hopComm (fun i hi => by fin_cases i <;> first | exact absurd rfl hi | assumption)
      have hres' := wsp_at hres ⟨8, by simp⟩ hopComm (fun i hi => by fin_cases i <;> first | exact absurd rfl hi | assumption)
      simp only [Fin.getElem_fin, List.getElem_cons_zero, List.getElem_cons_succ] at hok' hres'
      by_cases hcn : v.tag.eval env = Tag.comm ∨ v.tag.eval env = Tag.num
      · have hcn1 : s.vIsComm.eval env + s.vIsNum.eval env = 1 := by
          rcases hcn with h | h
          · simp only [hvIsComm, hvIsNum, h, tag_num_ne_comm.symm, ↓reduceIte, add_zero]
          · simp only [hvIsComm, hvIsNum, h, tag_num_ne_comm, ↓reduceIte, zero_add]
        simp only [hcn, ↓reduceIte]; exact ⟨hok1_err (hok'.trans hcn1), hres', hsec0⟩
      · have hcn0 : s.vIsComm.eval env + s.vIsNum.eval env = 0 := by
          push Not at hcn; simp only [hvIsComm, hvIsNum, hcn.1, hcn.2, ↓reduceIte, add_zero]
        simp only [hcn, ↓reduceIte]; exact ⟨hok0_err (hok'.trans hcn0), hsec0⟩
    · obtain ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8⟩ := hother
      simp only [h0, h1, h2, h3, h4, h5, h6, h7, h8, ↓reduceIte] at hopCar hopCdr hopAtom hopCommit hopOpen hopSecret hopNum hopU64 hopComm ⊢
      have hsec0 := hsec0_of hopSecret
      have hok0 : okPerOp.eval env = 0 :=
        hok.trans (weightedSum_of_allZero _ (by simp only [List.mem_cons, List.not_mem_nil, or_false]; rintro p (rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl) <;> assumption))
      exact ⟨hok0_err hok0, hsec0⟩
  · simp only [htag, ne_eq, not_false_eq_true, ↓reduceIte] at hisOpTag ⊢
    exact ⟨by simp only [hisOk, hisOpTag, zero_ne_one, false_and, ↓reduceIte, sub_zero],
           by simp only [hsecU64, hactSec, hactiveOpenComm, hopValid, hisOpTag, zero_ne_one, and_false, false_and, ↓reduceIte]⟩

private theorem stepOp1_honest_aux {store : Store} {env : Env VestaFp}
    {active : Lin VestaFp} {opPtr v : Ptr (Lin VestaFp)} {s : Op1Sels} {m : Op1Mid}
    {activeSecret secU64Hash isErr : Lin VestaFp} {resVal : Ptr (Lin VestaFp)}
    (hs : s.Eval env active opPtr v) (hm : m.Eval env v s)
    (hres : evalShape (In := Ptr) env resVal = weightedSumPtr [
      (s.opCar.eval env, evalShape (In := Ptr) env m.carRes), (s.opCdr.eval env, evalShape (In := Ptr) env m.cdrRes),
      (s.opAtom.eval env, if 1 - s.vIsCons.eval env = 1 then tPtr else nilPtr),
      (s.opCommit.eval env, ⟨Tag.comm, m.commitH.eval env⟩), (s.opOpen.eval env, evalShape (In := Ptr) env m.commPayload),
      (s.opSecret.eval env, ⟨Tag.num, m.commSec.eval env⟩), (s.opNum.eval env, ⟨Tag.num, v.hash.eval env⟩),
      (s.opU64.eval env, ⟨Tag.u64, m.u64Hash.eval env⟩), (s.opComm.eval env, ⟨Tag.comm, v.hash.eval env⟩)])
    (hactSec : activeSecret.eval env = if m.activeOpenComm.eval env = 1 ∧ s.opSecret.eval env = 1 then 1 else 0)
    (hsecU64 : secU64Hash.eval env = if activeSecret.eval env = 1 ∧ m.commPayload.tag.eval env = Tag.u64 then m.commPayload.hash.eval env else 0)
    (hhonCons : ∀ a b, m.activeConsUnpack.eval env = 1 → store.pairs[v.hash.eval env]? = some (a, b) →
      evalShape (In := Ptr) env m.carPtr = a ∧ evalShape (In := Ptr) env m.cdrPtr = b)
    (hhonComm : ∀ sec pay, m.activeConsUnpack.eval env = 0 → m.activeOpenComm.eval env = 1 →
      store.comms[v.hash.eval env]? = some (sec, pay) → m.commSec.eval env = sec ∧ evalShape (In := Ptr) env m.commPayload = pay) :
    stepOp1HonestPost store (active.eval env) (evalShape (In := Ptr) env opPtr) (evalShape (In := Ptr) env v)
      ((evalShape (In := Ptr) env resVal, isErr.eval env), secU64Hash.eval env) := by
  obtain ⟨hisOpTag, hopValid, hopCar, hopCdr, hopAtom, hopCommit, hopOpen, hopSecret, hopNum, hopU64, hopComm,
    _, hvIsCons, hvIsNum, _, hvIsComm⟩ := hs
  obtain ⟨hcarOrCdrCons, hactiveConsUnpack, hopenOrSecretValid, hactiveOpenComm,
    _, _, _, hcarRes, hcdrRes, _, _, _, _⟩ := hm
  simp only [Lin.eval_add] at hcarOrCdrCons hopenOrSecretValid
  intro hact1 htag; dsimp only [evalShape_ptr] at *
  simp only [hact1, htag, ↓reduceIte, true_and] at hisOpTag hopValid
  simp only [hisOpTag, ↓reduceIte] at hopValid
  refine ⟨fun h0 hcons a b hpre => ?_, fun h1 hcons a b hpre => ?_, fun h4 hcn sec pay hpre => ?_, fun h5 hcn sec pay hpre => ?_⟩
  · simp (discharger := decide) only [h0, hcons, opCode_eq_false, ↓reduceIte] at hopCar hopCdr hopAtom hopCommit hopOpen hopSecret hopNum hopU64 hopComm hvIsCons
    have hres' := wsp_at hres ⟨0, by simp⟩ hopCar (fun i hi => by fin_cases i <;> first | exact absurd rfl hi | assumption)
    simp only [Fin.getElem_fin, List.getElem_cons_zero] at hres'
    simp only [hopValid, hopCar, hopCdr, hvIsCons, add_zero, and_self, ↓reduceIte] at hcarOrCdrCons hactiveConsUnpack hcarRes
    rw [hres', hcarRes]; exact (hhonCons a b (by simp only [hactiveConsUnpack, hcarOrCdrCons, and_self, ↓reduceIte]) hpre).1
  · simp (discharger := decide) only [h1, hcons, opCode_eq_false, ↓reduceIte] at hopCar hopCdr hopAtom hopCommit hopOpen hopSecret hopNum hopU64 hopComm hvIsCons
    have hres' := wsp_at hres ⟨1, by simp⟩ hopCdr (fun i hi => by fin_cases i <;> first | exact absurd rfl hi | assumption)
    simp only [Fin.getElem_fin, List.getElem_cons_zero, List.getElem_cons_succ] at hres'
    simp only [hopValid, hopCar, hopCdr, hvIsCons, zero_add, and_self, ↓reduceIte] at hcarOrCdrCons hactiveConsUnpack hcdrRes
    rw [hres', hcdrRes]; exact (hhonCons a b (by simp only [hactiveConsUnpack, hcarOrCdrCons, and_self, ↓reduceIte]) hpre).2
  · simp (discharger := decide) only [h4, opCode_eq_false, ↓reduceIte] at hopCar hopCdr hopAtom hopCommit hopOpen hopSecret hopNum hopU64 hopComm
    have hres' := wsp_at hres ⟨4, by simp⟩ hopOpen (fun i hi => by fin_cases i <;> first | exact absurd rfl hi | assumption)
    simp only [Fin.getElem_fin, List.getElem_cons_zero, List.getElem_cons_succ] at hres'
    simp only [hopValid, hopCar, hopCdr, hopOpen, hopSecret, add_zero, zero_ne_one, false_and, true_and, ↓reduceIte] at hcarOrCdrCons hactiveConsUnpack hopenOrSecretValid hactiveOpenComm
    have hcm1 : m.activeOpenComm.eval env = 1 := by
      rcases hcn with h | h
      · simp only [h, tag_num_ne_comm.symm, ↓reduceIte] at hvIsComm hvIsNum
        simp only [hactiveOpenComm, hopenOrSecretValid, hvIsComm, hvIsNum, add_zero, ↓reduceIte]
      · simp only [h, tag_num_ne_comm, ↓reduceIte] at hvIsComm hvIsNum
        simp only [hactiveOpenComm, hopenOrSecretValid, hvIsComm, hvIsNum, zero_add, ↓reduceIte]
    rw [hres']; exact (hhonComm sec pay (by simp only [hactiveConsUnpack, hcarOrCdrCons, zero_ne_one, ↓reduceIte]) hcm1 hpre).2
  · simp (discharger := decide) only [h5, opCode_eq_false, ↓reduceIte] at hopCar hopCdr hopAtom hopCommit hopOpen hopSecret hopNum hopU64 hopComm
    have hres' := wsp_at hres ⟨5, by simp⟩ hopSecret (fun i hi => by fin_cases i <;> first | exact absurd rfl hi | assumption)
    simp only [Fin.getElem_fin, List.getElem_cons_zero, List.getElem_cons_succ] at hres'
    simp only [hopValid, hopCar, hopCdr, hopOpen, hopSecret, add_zero, zero_add, zero_ne_one, and_true, true_and, false_and, ↓reduceIte] at hcarOrCdrCons hactiveConsUnpack hopenOrSecretValid hactiveOpenComm hactSec
    have hcm1 : m.activeOpenComm.eval env = 1 := by
      rcases hcn with h | h
      · simp only [h, tag_num_ne_comm.symm, ↓reduceIte] at hvIsComm hvIsNum
        simp only [hactiveOpenComm, hopenOrSecretValid, hvIsComm, hvIsNum, add_zero, ↓reduceIte]
      · simp only [h, tag_num_ne_comm, ↓reduceIte] at hvIsComm hvIsNum
        simp only [hactiveOpenComm, hopenOrSecretValid, hvIsComm, hvIsNum, zero_add, ↓reduceIte]
    obtain ⟨hs', hp'⟩ := hhonComm sec pay (by simp only [hactiveConsUnpack, hcarOrCdrCons, zero_ne_one, ↓reduceIte]) hcm1 hpre
    have hpt : m.commPayload.tag.eval env = pay.tag := congrArg Ptr.tag hp'
    have hph : m.commPayload.hash.eval env = pay.hash := congrArg Ptr.hash hp'
    exact ⟨by rw [hres', hs'], by simp only [hsecU64, hactSec, hcm1, ↓reduceIte, true_and, hpt, hph]⟩

private theorem op1Advice_wf_of_complete {proj : H → Store} {h : H} {env : Env VestaFp}
    {active : Lin VestaFp} {opPtr v : Ptr (Lin VestaFp)} {s : Op1Sels} {m : Op1Mid}
    {resVal op1AdvicePtr : Ptr (Lin VestaFp)}
    (hadv : stepOp1PtrAdvice proj h (active.eval env, evalShape (In := Ptr) env opPtr, evalShape (In := Ptr) env v))
    (hs : s.Eval env active opPtr v) (hm : m.Eval env v s)
    (hhonCons : ∀ a b, m.activeConsUnpack.eval env = 1 → (proj h).pairs[v.hash.eval env]? = some (a, b) →
      evalShape (In := Ptr) env m.carPtr = a ∧ evalShape (In := Ptr) env m.cdrPtr = b)
    (hhonComm : ∀ sec pay, m.activeConsUnpack.eval env = 0 → m.activeOpenComm.eval env = 1 →
      (proj h).comms[v.hash.eval env]? = some (sec, pay) → m.commSec.eval env = sec ∧ evalShape (In := Ptr) env m.commPayload = pay)
    (hresVal : evalShape (In := Ptr) env resVal = weightedSumPtr [
      (s.opCar.eval env, evalShape (In := Ptr) env m.carRes), (s.opCdr.eval env, evalShape (In := Ptr) env m.cdrRes),
      (s.opAtom.eval env, evalShape (In := Ptr) env (boolPtrLin (1 - s.vIsCons))),
      (s.opCommit.eval env, ⟨Tag.comm, m.commitH.eval env⟩), (s.opOpen.eval env, evalShape (In := Ptr) env m.commPayload),
      (s.opSecret.eval env, ⟨Tag.num, m.commSec.eval env⟩), (s.opNum.eval env, ⟨Tag.num, v.hash.eval env⟩),
      (s.opU64.eval env, ⟨Tag.u64, m.u64Hash.eval env⟩), (s.opComm.eval env, ⟨Tag.comm, v.hash.eval env⟩)])
    (hop1Adv : evalShape (In := Ptr) env op1AdvicePtr =
      if s.opSecret.eval env = 1 then evalShape (In := Ptr) env m.commPayload else evalShape (In := Ptr) env resVal)
    (hactAdv1 : (m.activeConsUnpack + m.activeOpenComm).eval env = 1) :
    Ptr.WellFormedVal (evalShape (In := Ptr) env op1AdvicePtr) := by
  have hdisj := op1_disj_co hs hm
  obtain ⟨hisOpTag, hopValid, hopCar, hopCdr, hopAtom, hopCommit, hopOpen, hopSecret, hopNum, hopU64, hopComm,
    _, hvIsCons, hvIsNum, _, hvIsComm⟩ := hs
  obtain ⟨hcarOrCdrCons, hactiveConsUnpack, hopenOrSecretValid, hactiveOpenComm, _, _, _, hcarRes, hcdrRes, _⟩ := hm
  simp only [Lin.eval_add] at hcarOrCdrCons hopenOrSecretValid hactAdv1
  simp only [weightedSumPtr, weightedSum, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil] at hresVal
  rcases (isBool_eq_one_add_of_disjoint (isBool_of_eq_ite hactiveConsUnpack) (isBool_of_eq_ite hactiveOpenComm) hdisj).mp hactAdv1 with hC1 | hO1
  · have ⟨hv1, hcc1⟩ : s.opValid.eval env = 1 ∧ m.carOrCdrCons.eval env = 1 := by
      by_contra hn; simp [hn] at hactiveConsUnpack; exact one_ne_zero (hC1.symm.trans hactiveConsUnpack)
    have ⟨hact1, htag1⟩ : active.eval env = 1 ∧ s.isOpTag.eval env = 1 := by
      by_contra hn; simp [hn] at hopValid; exact one_ne_zero (hv1.symm.trans hopValid)
    have htag : opPtr.tag.eval env = Tag.op := by
      by_contra hn; simp [hn] at hisOpTag; exact one_ne_zero (htag1.symm.trans hisOpTag)
    have ⟨hcc01, hvc1⟩ : s.opCar.eval env + s.opCdr.eval env = 1 ∧ s.vIsCons.eval env = 1 := by
      by_contra hn; simp [hn] at hcarOrCdrCons; exact one_ne_zero (hcc1.symm.trans hcarOrCdrCons)
    have hcons : v.tag.eval env = Tag.cons := by
      by_contra hn; simp [hn] at hvIsCons; exact one_ne_zero (hvc1.symm.trans hvIsCons)
    have h01 : opPtr.hash.eval env = VestaFp.ofNat 0 ∨ opPtr.hash.eval env = VestaFp.ofNat 1 := by
      by_contra hn; push Not at hn; simp [hn.1, hn.2] at hopCar hopCdr; rw [hopCar, hopCdr, add_zero] at hcc01; exact zero_ne_one hcc01
    have hadv1 := hadv.resolve_left (by rw [hact1]; exact one_ne_zero)
    obtain ⟨a0, b0, hpair, _, hwfA, hwfB⟩ := hadv1.2.1 htag h01 hcons
    obtain ⟨ha, hb⟩ := hhonCons a0 b0 hC1 hpair
    rcases h01 with h0 | h1
    · simp (discharger := decide) only [h0, opCode_eq_false, ↓reduceIte] at hopCar hopCdr hopAtom hopCommit hopOpen hopSecret hopNum hopU64 hopComm
      simp only [hopCar, hopCdr, hopAtom, hopCommit, hopOpen, hopSecret, hopNum, hopU64, hopComm, hvc1,
        zero_mul, one_mul, add_zero, zero_ne_one, ↓reduceIte] at hresVal hop1Adv hcarRes
      rw [hop1Adv, hresVal, hcarRes, ha]; exact hwfA
    · simp (discharger := decide) only [h1, opCode_eq_false, ↓reduceIte] at hopCar hopCdr hopAtom hopCommit hopOpen hopSecret hopNum hopU64 hopComm
      simp only [hopCar, hopCdr, hopAtom, hopCommit, hopOpen, hopSecret, hopNum, hopU64, hopComm, hvc1,
        zero_mul, one_mul, add_zero, zero_add, zero_ne_one, ↓reduceIte] at hresVal hop1Adv hcdrRes
      rw [hop1Adv, hresVal, hcdrRes, hb]; exact hwfB
  · have ⟨hv1, hos1⟩ : s.opValid.eval env = 1 ∧ m.openOrSecretValid.eval env = 1 := by
      by_contra hn; simp [hn] at hactiveOpenComm; exact one_ne_zero (hO1.symm.trans hactiveOpenComm)
    have ⟨hact1, htag1⟩ : active.eval env = 1 ∧ s.isOpTag.eval env = 1 := by
      by_contra hn; simp [hn] at hopValid; exact one_ne_zero (hv1.symm.trans hopValid)
    have htag : opPtr.tag.eval env = Tag.op := by
      by_contra hn; simp [hn] at hisOpTag; exact one_ne_zero (htag1.symm.trans hisOpTag)
    have ⟨h451, hcn1⟩ : s.opOpen.eval env + s.opSecret.eval env = 1 ∧ s.vIsComm.eval env + s.vIsNum.eval env = 1 := by
      by_contra hn; simp [hn] at hopenOrSecretValid; exact one_ne_zero (hos1.symm.trans hopenOrSecretValid)
    have hcn : v.tag.eval env = Tag.comm ∨ v.tag.eval env = Tag.num := by
      by_contra hn; push Not at hn; simp [hn.1, hn.2] at hvIsComm hvIsNum; rw [hvIsComm, hvIsNum, add_zero] at hcn1; exact zero_ne_one hcn1
    have h45 : opPtr.hash.eval env = VestaFp.ofNat 4 ∨ opPtr.hash.eval env = VestaFp.ofNat 5 := by
      by_contra hn; push Not at hn; simp [hn.1, hn.2] at hopOpen hopSecret; rw [hopOpen, hopSecret, add_zero] at h451; exact zero_ne_one h451
    have hC0 : m.activeConsUnpack.eval env = 0 :=
      (isBool_of_eq_ite hactiveConsUnpack).resolve_right (fun h1 => hdisj ⟨h1, hO1⟩)
    have hadv1 := hadv.resolve_left (by rw [hact1]; exact one_ne_zero)
    obtain ⟨s0, p0, hcomm, _, hwfP⟩ := hadv1.2.2 htag h45 hcn
    obtain ⟨_, hp⟩ := hhonComm s0 p0 hC0 hO1 hcomm
    rcases h45 with h4 | h5
    · simp (discharger := decide) only [h4, opCode_eq_false, ↓reduceIte] at hopCar hopCdr hopAtom hopCommit hopOpen hopSecret hopNum hopU64 hopComm
      simp only [hopCar, hopCdr, hopAtom, hopCommit, hopOpen, hopSecret, hopNum, hopU64, hopComm,
        zero_mul, one_mul, add_zero, zero_add, zero_ne_one, ↓reduceIte] at hresVal hop1Adv
      rw [hop1Adv, hresVal, hp]; exact hwfP
    · simp only [h5, ↓reduceIte] at hopSecret
      simp only [hopSecret, ↓reduceIte] at hop1Adv
      rw [hop1Adv, hp]; exact hwfP

private theorem stepOp1Tail_vmTriple (proj : H → Store) (active : Lin VestaFp)
    (opPtr v : Ptr (Lin VestaFp)) (s : Op1Sels) (m : Op1Mid)
    (post : ((Ptr (Lin VestaFp) × Lin VestaFp) × Lin VestaFp) → VMMode H → Nat → Prop) (eposts : Std.WP.EStackEnd) :
    Std.WP.Triple (stepOp1Tail (H := H) v s m)
      (fun mode n =>
        (match mode with
          | .sound env qs => IsBool (active.eval env) ∧ s.Eval env active opPtr v ∧ m.Eval env v s ∧
              (m.activeConsUnpack.eval env = 1 → pairPermInput (evalShape (In := Ptr) env m.carPtr) (evalShape (In := Ptr) env m.cdrPtr) ∈ qs) ∧
              (m.activeOpenComm.eval env = 1 → commPermInput (m.commSec.eval env) (evalShape (In := Ptr) env m.commPayload) ∈ qs)
          | .complete h env => IsBool (active.eval env) ∧
              stepOp1PtrAdvice proj h (active.eval env, evalShape (In := Ptr) env opPtr, evalShape (In := Ptr) env v) ∧
              s.Eval env active opPtr v ∧ m.Eval env v s ∧
              (∀ a b, m.activeConsUnpack.eval env = 1 → (proj h).pairs[v.hash.eval env]? = some (a, b) →
                evalShape (In := Ptr) env m.carPtr = a ∧ evalShape (In := Ptr) env m.cdrPtr = b) ∧
              (∀ sec pay, m.activeConsUnpack.eval env = 0 → m.activeOpenComm.eval env = 1 →
                (proj h).comms[v.hash.eval env]? = some (sec, pay) →
                m.commSec.eval env = sec ∧ evalShape (In := Ptr) env m.commPayload = pay)
          | .causal b' => AllWires.all (T := Ptr) (Lin.wfBelow b' n) v ∧ s.Wf b' n ∧ m.Wf b' n) ∧
        ∀ out k, n ≤ k → (match mode with
          | .sound env qs => stepOp1PtrPostWithQueries qs (active.eval env, evalShape (In := Ptr) env opPtr, evalShape (In := Ptr) env v) (evalShape (In := Both (Both Ptr Single) Single) env out)
          | .complete h env => stepOp1PtrPost (active.eval env, evalShape (In := Ptr) env opPtr, evalShape (In := Ptr) env v) (evalShape (In := Both (Both Ptr Single) Single) env out) ∧
              stepOp1HonestPost (proj h) (active.eval env) (evalShape (In := Ptr) env opPtr) (evalShape (In := Ptr) env v) (evalShape (In := Both (Both Ptr Single) Single) env out)
          | .causal b' => AllWires.all (T := Both (Both Ptr Single) Single) (Lin.wfBelow b' k) out) → post out mode k)
      post eposts := by
  unfold stepOp1Tail
  sym =>
    vcgen
    all_goals tactic =>
      split_vmmode
      all_goals
        first
        | done
        | exact ⟨trivial, trivial⟩
        | (have hW := ‹((Lin.wfBelow _ _ v.tag ∧ Lin.wfBelow _ _ v.hash) ∧ s.Wf _ _ ∧ m.Wf _ _) ∧ _›
           obtain ⟨⟨⟨_, _⟩, hsWf, hmWf⟩, hcont⟩ := hW
           dsimp only [Op1Sels.Wf, Op1Mid.Wf] at *
           (try dsimp only [vIsNilOrCons, vIsCommOrNum, vIsNumOrU64, vIsNumU64Comm,
             atomRes, commitRes, openRes, secretRes, numRes, u64Res, commRes] at *)
           (try dsimp only [activeOp1Advice] at *)
           simp only [allWires_ptr] at *
           destruct_wf
           first
           | (intro q hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
              rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
                (refine ⟨?_, ?_⟩ <;> first | (solve_wfBelow_atom) | exact allWires_boolPtrLin_wfBelow (by solve_wfBelow_atom)))
           | solve_wfBelow_atom
           | (apply hcont _ _ (by omega); solve_wfBelow_atom))
        | ((first
             | (have hT := ‹(IsBool _ ∧ s.Eval _ _ _ _ ∧ m.Eval _ _ _ ∧ _) ∧ _›; obtain ⟨⟨_, hEvalS, hEvalM, _⟩, _⟩ := hT)
             | (have hT := ‹(IsBool _ ∧ stepOp1PtrAdvice _ _ _ ∧ s.Eval _ _ _ _ ∧ m.Eval _ _ _ ∧ _) ∧ _›; obtain ⟨⟨_, _, hEvalS, hEvalM, _⟩, _⟩ := hT))
           have hisOpTagB := isBool_of_eq_ite hEvalS.1
           have hopSecretB := isBool_of_eq_ite hEvalS.2.2.2.2.2.2.2.1
           have hactConsB := isBool_of_eq_ite hEvalM.2.1
           have hactOpenB := isBool_of_eq_ite hEvalM.2.2.2.1
           have hactAdvB := isBool_add_lin_of_disjoint hactConsB hactOpenB (op1_disj_co hEvalS hEvalM)
           first
           | exact hopSecretB | exact ⟨hopSecretB, trivial⟩ | exact hactAdvB
           | exact ⟨hactOpenB, hopSecretB⟩ | exact ⟨⟨hactOpenB, hopSecretB⟩, trivial⟩
           | (have hB := isBool_of_eq_ite ‹Lin.eval _ activeSecret = _›; first | exact hB | exact ⟨hB, trivial⟩)
           | ((first | refine ⟨hisOpTagB, ?_⟩ | refine ⟨⟨hisOpTagB, ?_⟩, trivial⟩)
              rw [‹Lin.eval _ okPerOp = weightedSum _›]
              obtain ⟨_, _, h0, h1, h2, h3, h4, h5, h6, h7, h8, hn, hc, hnum, hu, hcm⟩ := hEvalS
              simp only [List.map_cons, List.map_nil, vIsNilOrCons, vIsCommOrNum, vIsNumOrU64, vIsNumU64Comm,
                Lin.eval_add, Lin.eval_one, h0, h1, h2, h3, h4, h5, h6, h7, h8, hn, hc, hnum, hu, hcm]
              have hnd : ([VestaFp.ofNat 0, VestaFp.ofNat 1, VestaFp.ofNat 2, VestaFp.ofNat 3, VestaFp.ofNat 4,
                  VestaFp.ofNat 5, VestaFp.ofNat 6, VestaFp.ofNat 7, VestaFp.ofNat 8]).Nodup := by
                simp (discharger := decide) only [List.nodup_cons, List.nodup_nil, List.mem_cons, List.not_mem_nil, or_false, opCode_eq_false, not_false_eq_true, and_self]
              exact isBool_weightedSum_nodup [(VestaFp.ofNat 0, _), (VestaFp.ofNat 1, _), (VestaFp.ofNat 2, _),
                (VestaFp.ofNat 3, _), (VestaFp.ofNat 4, _), (VestaFp.ofNat 5, _), (VestaFp.ofNat 6, _),
                (VestaFp.ofNat 7, _), (VestaFp.ofNat 8, _)] hnd (by
                  intro p hp; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
                  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
                  · exact isBool_add_ite_ne tag_nil_ne_cons rfl rfl
                  · exact isBool_add_ite_ne tag_nil_ne_cons rfl rfl
                  · exact IsBool.one
                  · exact IsBool.one
                  · exact isBool_add_ite_ne tag_num_ne_comm.symm rfl rfl
                  · exact isBool_add_ite_ne tag_num_ne_comm.symm rfl rfl
                  · exact isBool_add_ite3_ne tag_num_ne_u64 tag_num_ne_comm tag_u64_ne_comm rfl rfl rfl
                  · exact isBool_add_ite_ne tag_num_ne_u64 rfl rfl
                  · exact isBool_add_ite_ne tag_num_ne_comm.symm rfl rfl))
           | ((first
                | (refine ⟨hactAdvB, fun hactAdv1 => (?_ : Ptr.WellFormedVal (evalShape (In := Ptr) _ op1AdvicePtr)).1⟩)
                | (refine ⟨hactAdvB, fun hactAdv1 hnil => (?_ : Ptr.WellFormedVal (evalShape (In := Ptr) _ op1AdvicePtr)).2.1 hnil⟩))
              have hA := ‹(IsBool _ ∧ stepOp1PtrAdvice _ _ _ ∧ s.Eval _ _ _ _ ∧ m.Eval _ _ _ ∧ _ ∧ _) ∧ _›
              exact op1Advice_wf_of_complete hA.1.2.1 hA.1.2.2.1 hA.1.2.2.2.1 hA.1.2.2.2.2.1 hA.1.2.2.2.2.2
                (by simpa [evalShape_ptr, List.map_cons, List.map_nil, atomRes, commitRes, openRes, secretRes, numRes, u64Res, commRes, Lin.eval_const] using ‹evalShape (In := Ptr) _ resVal = weightedSumPtr _›)
                ‹evalShape (In := Ptr) _ op1AdvicePtr = _› hactAdv1)
           | (have hok := ‹Lin.eval _ okPerOp = weightedSum _›
              have hisOk := ‹Lin.eval _ isOk = _›
              have hresVal := ‹evalShape (In := Ptr) _ resVal = weightedSumPtr _›
              have hop1Adv := ‹evalShape (In := Ptr) _ op1AdvicePtr = _›
              have hvalTag := ‹activeOp1Advice.eval _ = 1 → (op1AdvicePtr.tag.eval _).toNat < 8›
              have hnilCanon := ‹activeOp1Advice.eval _ = 1 → op1AdvicePtr.tag.eval _ = 0 → op1AdvicePtr.hash.eval _ = 0›
              have hactSec := ‹Lin.eval _ activeSecret = _›; have hsecU64 := ‹Lin.eval _ secU64Hash = _›
              have hvIsConsB := isBool_of_eq_ite hEvalS.2.2.2.2.2.2.2.2.2.2.2.2.1
              simp only [activeOp1Advice, Lin.eval_add] at hvalTag hnilCanon
              simp only [List.map_cons, List.map_nil, vIsNilOrCons, vIsCommOrNum, vIsNumOrU64, vIsNumU64Comm, Lin.eval_add, Lin.eval_one] at hok
              simp only [List.map_cons, List.map_nil, atomRes, commitRes, openRes, secretRes, numRes, u64Res, commRes,
                eval_boolPtrLin_fields (isBool_one_sub_lin hvIsConsB), Lin.eval_sub, Lin.eval_one, evalShape_ptr, Lin.eval_const] at hresVal
              first
              | (have hT := ‹(IsBool _ ∧ s.Eval _ _ _ _ ∧ m.Eval _ _ _ ∧ _ ∧ _) ∧ _›
                 obtain ⟨⟨_, _, _, hpairMem, hcommMem⟩, hcont⟩ := hT
                 apply hcont _ _ (by omega)
                 simpa [evalShape_both, evalShape_single, Lin.eval_sub, Lin.eval_one] using
                   stepOp1Ptr_post_aux hEvalS hEvalM hok hisOk hresVal hop1Adv hvalTag hnilCanon hactSec hsecU64 hpairMem hcommMem)
              | (have hT := ‹(IsBool _ ∧ stepOp1PtrAdvice _ _ _ ∧ s.Eval _ _ _ _ ∧ m.Eval _ _ _ ∧ _ ∧ _) ∧ _›
                 obtain ⟨⟨_, _, _, _, hhonCons, hhonComm⟩, hcont⟩ := hT
                 apply hcont _ _ (by omega)
                 have hpostQ := stepOp1Ptr_post_aux (qs := [_, _]) hEvalS hEvalM hok hisOk hresVal hop1Adv hvalTag hnilCanon hactSec hsecU64
                   (fun _ => List.mem_cons_self ..) (fun _ => List.mem_cons_of_mem _ (List.mem_cons_self ..))
                 exact ⟨by simpa [evalShape_both, evalShape_single, Lin.eval_sub, Lin.eval_one] using stepOp1PtrPostWithQueries_toPost hpostQ,
                        by simpa [evalShape_both, evalShape_single, Lin.eval_sub, Lin.eval_one] using stepOp1_honest_aux (isErr := 1 - isOk) hEvalS hEvalM hresVal hactSec hsecU64 hhonCons hhonComm⟩)))

private theorem stepOp1Mid_vmTriple (proj : H → Store) (active : Lin VestaFp)
    (opPtr v : Ptr (Lin VestaFp)) (s : Op1Sels)
    (post : ((Ptr (Lin VestaFp) × Lin VestaFp) × Lin VestaFp) → VMMode H → Nat → Prop) (eposts : Std.WP.EStackEnd) :
    Std.WP.Triple (stepOp1Mid (H := H) proj v s)
      (fun mode n =>
        (match mode with
          | .sound env _ => IsBool (active.eval env) ∧ s.Eval env active opPtr v
          | .complete h env => IsBool (active.eval env) ∧
              stepOp1PtrAdvice proj h (active.eval env, evalShape (In := Ptr) env opPtr, evalShape (In := Ptr) env v) ∧
              s.Eval env active opPtr v
          | .causal b' => AllWires.all (T := Ptr) (Lin.wfBelow b' n) v ∧ s.Wf b' n) ∧
        ∀ out k, n ≤ k → (match mode with
          | .sound env qs => stepOp1PtrPostWithQueries qs (active.eval env, evalShape (In := Ptr) env opPtr, evalShape (In := Ptr) env v) (evalShape (In := Both (Both Ptr Single) Single) env out)
          | .complete h env => stepOp1PtrPost (active.eval env, evalShape (In := Ptr) env opPtr, evalShape (In := Ptr) env v) (evalShape (In := Both (Both Ptr Single) Single) env out) ∧
              stepOp1HonestPost (proj h) (active.eval env) (evalShape (In := Ptr) env opPtr) (evalShape (In := Ptr) env v) (evalShape (In := Both (Both Ptr Single) Single) env out)
          | .causal b' => AllWires.all (T := Both (Both Ptr Single) Single) (Lin.wfBelow b' k) out) → post out mode k)
      post eposts := by
  unfold stepOp1Mid
  sym =>
    vcgen [stepOp1Tail_vmTriple proj active opPtr v s]
    all_goals tactic =>
      split_vmmode
      all_goals
        first
        | done
        | (have hA := ‹_ ∧ ∀ out k, _ → _ → post out _ k›; apply hA.2 _ _ (by omega); assumption)
        | (have hW := ‹((Lin.wfBelow _ _ v.tag ∧ Lin.wfBelow _ _ v.hash) ∧ s.Wf _ _) ∧ _›
           obtain ⟨⟨⟨_, _⟩, hsWf⟩, _⟩ := hW
           dsimp only [Op1Sels.Wf, Op1Mid.Wf] at *
           (try dsimp only [vIsCommOrNum] at *)
           (try simp only [allWires_ptr] at *)
           destruct_wf; solve_wfBelow_atom)
        | ((try dsimp only [vIsCommOrNum] at *)
           (first
             | (have hT := ‹(IsBool _ ∧ s.Eval _ _ _ _) ∧ _›; obtain ⟨⟨hactB, hEvalS⟩, _⟩ := hT)
             | (have hT := ‹(IsBool _ ∧ stepOp1PtrAdvice _ _ _ ∧ s.Eval _ _ _ _) ∧ _›; obtain ⟨⟨hactB, _, hEvalS⟩, _⟩ := hT))
           have hopValidB := isBool_of_eq_ite hEvalS.2.1
           have hvConsB := isBool_of_eq_ite hEvalS.2.2.2.2.2.2.2.2.2.2.2.2.1
           have hvNumB := isBool_of_eq_ite hEvalS.2.2.2.2.2.2.2.2.2.2.2.2.2.1
           have hopU64B := isBool_of_eq_ite hEvalS.2.2.2.2.2.2.2.2.2.1
           have hcarCdrB : IsBool ((s.opCar + s.opCdr).eval ‹Env VestaFp›) := by
             rw [Lin.eval_add]; exact isBool_add_ite_ne (op1_ne 0 1 (by decide) (by decide) (by decide)) hEvalS.2.2.1 hEvalS.2.2.2.1
           have hopenSecB : IsBool ((s.opOpen + s.opSecret).eval ‹Env VestaFp›) := by
             rw [Lin.eval_add]; exact isBool_add_ite_ne (op1_ne 4 5 (by decide) (by decide) (by decide)) hEvalS.2.2.2.2.2.2.1 hEvalS.2.2.2.2.2.2.2.1
           have hvCommNumB : IsBool ((s.vIsComm + s.vIsNum).eval ‹Env VestaFp›) := by
             rw [Lin.eval_add]; exact isBool_add_ite_ne tag_num_ne_comm.symm hEvalS.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 hEvalS.2.2.2.2.2.2.2.2.2.2.2.2.2.1
           first
           | exact ⟨hcarCdrB, hvConsB⟩ | exact ⟨⟨hcarCdrB, hvConsB⟩, trivial⟩
           | exact ⟨hopenSecB, hvCommNumB⟩ | exact ⟨⟨hopenSecB, hvCommNumB⟩, trivial⟩
           | exact hvConsB | exact ⟨hvConsB, trivial⟩ | exact hvNumB
           | exact ⟨hopU64B, hvNumB⟩ | exact ⟨⟨hopU64B, hvNumB⟩, trivial⟩
           | (have h1 := isBool_of_eq_ite ‹Lin.eval _ carOrCdrCons = _›; first | exact ⟨hopValidB, h1⟩ | exact ⟨⟨hopValidB, h1⟩, trivial⟩)
           | (have h1 := isBool_of_eq_ite ‹Lin.eval _ openOrSecretValid = _›; first | exact ⟨hopValidB, h1⟩ | exact ⟨⟨hopValidB, h1⟩, trivial⟩)
           | (have h1 := isBool_of_eq_ite ‹Lin.eval _ u64Num = _›; first | exact ⟨hopValidB, h1⟩ | exact ⟨⟨hopValidB, h1⟩, trivial⟩)
           | (have h1 := isBool_of_eq_ite ‹Lin.eval _ activeTrunc = _›; first | exact h1 | exact ⟨h1, trivial⟩)
           | (have hposPre := condOp1Poseidon_pre_of_op1 (H := H) (proj := proj) hEvalS
                ‹Lin.eval _ carOrCdrCons = _› ‹Lin.eval _ activeConsUnpack = _›
                ‹Lin.eval _ openOrSecretValid = _› ‹Lin.eval _ activeOpenComm = _›
              first
              | exact hposPre
              | (refine ⟨hposPre, ?_, ?_⟩
                 · intro hC1
                   have hadv := (‹(IsBool _ ∧ stepOp1PtrAdvice _ _ _ ∧ s.Eval _ _ _ _) ∧ _›).1.2.1
                   have h1 := eq_of_ite_one ‹Lin.eval _ activeConsUnpack = _› hC1
                   have h2 := eq_of_ite_one hEvalS.2.1 h1.1
                   have h3 := eq_of_ite_one ‹Lin.eval _ carOrCdrCons = _› h1.2
                   obtain ⟨a0, b0, hp, hh, _, _⟩ := (hadv.resolve_left (by rw [h2.1]; exact one_ne_zero)).2.1
                     (eq_of_ite_one hEvalS.1 h2.2) (eq_or_of_add_ite hEvalS.2.2.1 hEvalS.2.2.2.1 h3.1)
                     (eq_of_ite_one hEvalS.2.2.2.2.2.2.2.2.2.2.2.2.1 h3.2)
                   exact ⟨a0, b0, hp, hh⟩
                 · intro hO1
                   have hadv := (‹(IsBool _ ∧ stepOp1PtrAdvice _ _ _ ∧ s.Eval _ _ _ _) ∧ _›).1.2.1
                   have h1 := eq_of_ite_one ‹Lin.eval _ activeOpenComm = _› hO1
                   have h2 := eq_of_ite_one hEvalS.2.1 h1.1
                   have h3 := eq_of_ite_one ‹Lin.eval _ openOrSecretValid = _› h1.2
                   obtain ⟨s0, p0, hc, hh, _⟩ := (hadv.resolve_left (by rw [h2.1]; exact one_ne_zero)).2.2
                     (eq_of_ite_one hEvalS.1 h2.2)
                     (eq_or_of_add_ite hEvalS.2.2.2.2.2.2.1 hEvalS.2.2.2.2.2.2.2.1 h3.1)
                     (eq_or_of_add_ite hEvalS.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 hEvalS.2.2.2.2.2.2.2.2.2.2.2.2.2.1 h3.2)
                   exact ⟨s0, p0, hc, hh⟩))
           | (have hP := ‹(activeConsUnpack.eval _ = 1 → Lang.hashPair _ _ = _) ∧ _ ∧ _ ∧ _ ∧ _›
              obtain ⟨hp1, hp2, hp3, h4, h5⟩ := hP
              first
              | exact ⟨hactB, hEvalS,
                  ⟨‹Lin.eval _ carOrCdrCons = _›, ‹Lin.eval _ activeConsUnpack = _›,
                   ‹Lin.eval _ openOrSecretValid = _›, ‹Lin.eval _ activeOpenComm = _›, hp1, hp2, hp3,
                   by simpa [evalShape_nilPtrLin] using ‹evalShape (In := Ptr) _ carRes = _›,
                   by simpa [evalShape_nilPtrLin] using ‹evalShape (In := Ptr) _ cdrRes = _›,
                   ‹Lin.eval _ u64Num = _›, ‹Lin.eval _ activeTrunc = _›, ‹Lin.eval _ truncHash = _›, ‹Lin.eval _ u64Hash = _›⟩, h4, h5⟩
              | exact ⟨hactB, (‹(IsBool _ ∧ stepOp1PtrAdvice _ _ _ ∧ s.Eval _ _ _ _) ∧ _›).1.2.1, hEvalS,
                  ⟨‹Lin.eval _ carOrCdrCons = _›, ‹Lin.eval _ activeConsUnpack = _›,
                   ‹Lin.eval _ openOrSecretValid = _›, ‹Lin.eval _ activeOpenComm = _›, hp1, hp2, hp3,
                   by simpa [evalShape_nilPtrLin] using ‹evalShape (In := Ptr) _ carRes = _›,
                   by simpa [evalShape_nilPtrLin] using ‹evalShape (In := Ptr) _ cdrRes = _›,
                   ‹Lin.eval _ u64Num = _›, ‹Lin.eval _ activeTrunc = _›, ‹Lin.eval _ truncHash = _›, ‹Lin.eval _ u64Hash = _›⟩, h4, h5⟩))

@[scoped spec] theorem stepOp1_vmTriple (proj : H → Store) (active : Lin VestaFp) (opPtr v : Ptr (Lin VestaFp))
    (post : ((Ptr (Lin VestaFp) × Lin VestaFp) × Lin VestaFp) → VMMode H → Nat → Prop) (eposts : Std.WP.EStackEnd) :
    Std.WP.Triple (stepOp1 (H := H) proj active opPtr v)
      (fun mode n =>
        (match mode with
          | .sound env _ => IsBool (active.eval env)
          | .complete h env => IsBool (active.eval env) ∧
              stepOp1PtrAdvice proj h (active.eval env, evalShape (In := Ptr) env opPtr, evalShape (In := Ptr) env v)
          | .causal b' => active.wfBelow b' n ∧ AllWires.all (T := Ptr) (Lin.wfBelow b' n) opPtr ∧ AllWires.all (T := Ptr) (Lin.wfBelow b' n) v) ∧
        ∀ out k, n ≤ k → (match mode with
          | .sound env qs => stepOp1PtrPostWithQueries qs (active.eval env, evalShape (In := Ptr) env opPtr, evalShape (In := Ptr) env v) (evalShape (In := Both (Both Ptr Single) Single) env out)
          | .complete h env => stepOp1PtrPost (active.eval env, evalShape (In := Ptr) env opPtr, evalShape (In := Ptr) env v) (evalShape (In := Both (Both Ptr Single) Single) env out) ∧
              stepOp1HonestPost (proj h) (active.eval env) (evalShape (In := Ptr) env opPtr) (evalShape (In := Ptr) env v) (evalShape (In := Both (Both Ptr Single) Single) env out)
          | .causal b' => AllWires.all (T := Both (Both Ptr Single) Single) (Lin.wfBelow b' k) out) → post out mode k)
      post eposts := by
  rw [stepOp1_eq_split]
  sym =>
    vcgen [stepOp1Mid_vmTriple proj active opPtr v]
    all_goals tactic =>
      split_vmmode
      all_goals
        first
        | done | exact ⟨trivial, trivial⟩
        | (have hA := ‹_ ∧ ∀ out k, _ → _ → post out _ k›; apply hA.2 _ _ (by omega); assumption)
        | (have hW := ‹(Lin.wfBelow _ _ active ∧ (Lin.wfBelow _ _ opPtr.tag ∧ Lin.wfBelow _ _ opPtr.hash) ∧ (Lin.wfBelow _ _ v.tag ∧ Lin.wfBelow _ _ v.hash)) ∧ _›
           obtain ⟨hWf, _⟩ := hW
           (try dsimp only [Op1Sels.Wf] at *)
           destruct_wf; solve_wfBelow_atom)
        | (have h1B := isBool_of_eq_ite ‹Lin.eval _ isOpTag = _›
           first
           | exact ⟨(‹IsBool (active.eval _) ∧ _›).1, h1B⟩
           | exact ⟨⟨(‹(IsBool (active.eval _) ∧ _) ∧ _›).1.1, h1B⟩, trivial⟩)
        | ((first
             | refine ⟨(‹IsBool (active.eval _) ∧ _›).1, ?_⟩
             | refine ⟨(‹(IsBool (active.eval _) ∧ _) ∧ _›).1.1, (‹(IsBool (active.eval _) ∧ _) ∧ _›).1.2, ?_⟩)
           refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
             simp only [Lin.eval_const] at * <;> assumption)

/-! ### Semantic `Lang.Val` Soundness & Completeness for `stepOp1` -/

def StepOp1SoundRel (qs : List (Vector VestaFp 5)) (op : Op1) (val : Val)
    (res : Ptr VestaFp) (isErr secU64Hash : VestaFp) : Prop :=
  match op with
  | .car => match val with
    | .cons a _ => HasLane1Collision qs ∨ (isErr = 0 ∧ res = encodeVal a)
    | .nil => isErr = 0 ∧ res = nilPtr | _ => isErr = 1
  | .cdr => match val with
    | .cons _ d => HasLane1Collision qs ∨ (isErr = 0 ∧ res = encodeVal d)
    | .nil => isErr = 0 ∧ res = nilPtr | _ => isErr = 1
  | .atom => isErr = 0 ∧ res = match val with | .cons _ _ => nilPtr | _ => tPtr
  | .commit => isErr = 0 ∧ res = ⟨Tag.comm, commitHash 0 val⟩
  | .open_ => match val with
    | .comm h | .num h => isErr = 0 ∧ (∃ sec, Lang.poseidonCommHash sec res = h ∧ commPermInput sec res ∈ qs) ∧
        res.tag.toNat < 8 ∧ (res.tag = Tag.nil → res.hash = 0) ∧ secU64Hash = 0
    | _ => isErr = 1
  | .secret => match val with
    | .comm h | .num h => isErr = 0 ∧ ∃ sec payload, Lang.poseidonCommHash sec payload = h ∧
        commPermInput sec payload ∈ qs ∧ res = ⟨Tag.num, sec⟩ ∧
        payload.tag.toNat < 8 ∧ (payload.tag = Tag.nil → payload.hash = 0) ∧
        secU64Hash = (if payload.tag = Tag.u64 then payload.hash else 0)
    | _ => isErr = 1
  | .num | .u64 | .comm => match evalOp1 (fun _ => none) op val with
    | .ok v' => isErr = 0 ∧ res = encodeVal v' | .typeError | .missingPreimage => isErr = 1

theorem stepOp1_sound_of_ptrPost {qs : List (Vector VestaFp 5)} {op : Op1} {val : Val}
    {out : (Ptr VestaFp × VestaFp) × VestaFp}
    (hpost : stepOp1PtrPostWithQueries qs (1, VM.op1Ptr op, encodeVal val) out)
    (hvalQs : QuerySub (valQueries val) qs) :
    StepOp1SoundRel qs op val out.1.1 out.1.2 out.2 := by
  have h1 := hpost.2.2 rfl
  cases op <;> simp (discharger := decide) only [VM.op1Ptr, Op1.code, opCode_eq_false, ne_eq, not_true_eq_false, ite_true, ite_false, StepOp1SoundRel] at h1 ⊢
  · cases val with
    | cons a d =>
      simp only [encodeVal, ite_true] at h1
      obtain ⟨herr, ⟨x, hhash, hmem⟩, _⟩ := h1
      rcases hashPair_eq_imp_eq_or_collision hhash with ⟨ha, _⟩ | hcol
      · exact Or.inr ⟨herr, ha⟩
      · exact Or.inl (HasLane1Collision.of_two hmem (hvalQs _ (by simp [valQueries])) hcol)
    | nil => simp only [encodeVal, nilPtr, tag_nil_ne_cons, ite_true, ite_false] at h1; exact ⟨h1.1, h1.2.1⟩
    | sym _ | num _ | u64 _ | comm _ | closure _ _ | recClosure _ _ =>
      simp (discharger := simp) only [encodeVal, tag_eq_false_of_toNat, ite_false] at h1; exact h1.1
  · cases val with
    | cons a d =>
      simp only [encodeVal, ite_true] at h1
      obtain ⟨herr, ⟨x, hhash, hmem⟩, _⟩ := h1
      rcases hashPair_eq_imp_eq_or_collision hhash with ⟨_, hd⟩ | hcol
      · exact Or.inr ⟨herr, hd⟩
      · exact Or.inl (HasLane1Collision.of_two hmem (hvalQs _ (by simp [valQueries])) hcol)
    | nil => simp only [encodeVal, nilPtr, tag_nil_ne_cons, ite_true, ite_false] at h1; exact ⟨h1.1, h1.2.1⟩
    | sym _ | num _ | u64 _ | comm _ | closure _ _ | recClosure _ _ =>
      simp (discharger := simp) only [encodeVal, tag_eq_false_of_toNat, ite_false] at h1; exact h1.1
  · cases val with
    | cons a d => simp only [encodeVal, ite_true] at h1; exact ⟨h1.1, h1.2.1⟩
    | nil => simp only [encodeVal, nilPtr, tag_nil_ne_cons, ite_false] at h1; exact ⟨h1.1, h1.2.1⟩
    | sym _ | num _ | u64 _ | comm _ | closure _ _ | recClosure _ _ =>
      simp (discharger := simp) only [encodeVal, tag_eq_false_of_toNat, ite_false] at h1; exact ⟨h1.1, h1.2.1⟩
  · exact ⟨h1.1, h1.2.1⟩
  · cases val with
    | comm h => simp only [encodeVal, true_or, ite_true] at h1; exact h1
    | num h => simp only [encodeVal, or_true, ite_true] at h1; exact h1
    | nil => simp (discharger := simp) only [encodeVal, nilPtr, tag_eq_false_of_toNat, or_self, ite_false] at h1; exact h1.1
    | cons _ _ | sym _ | u64 _ | closure _ _ | recClosure _ _ =>
      simp (discharger := simp) only [encodeVal, tag_eq_false_of_toNat, or_self, ite_false] at h1; exact h1.1
  · cases val with
    | comm h => simp only [encodeVal, true_or, ite_true] at h1; exact h1
    | num h => simp only [encodeVal, or_true, ite_true] at h1; exact h1
    | nil => simp (discharger := simp) only [encodeVal, nilPtr, tag_eq_false_of_toNat, or_self, ite_false] at h1; exact h1.1
    | cons _ _ | sym _ | u64 _ | closure _ _ | recClosure _ _ =>
      simp (discharger := simp) only [encodeVal, tag_eq_false_of_toNat, or_self, ite_false] at h1; exact h1.1
  · cases val with
    | num h => simp only [encodeVal, evalOp1, true_or, ite_true] at h1 ⊢; exact ⟨h1.1, h1.2.1⟩
    | u64 u => simp only [encodeVal, evalOp1, true_or, or_true, ite_true] at h1 ⊢; exact ⟨h1.1, h1.2.1⟩
    | comm h => simp only [encodeVal, evalOp1, or_true, ite_true] at h1 ⊢; exact ⟨h1.1, h1.2.1⟩
    | nil => simp (discharger := simp) only [encodeVal, nilPtr, evalOp1, tag_eq_false_of_toNat, or_self, ite_false] at h1 ⊢; exact h1.1
    | cons _ _ | sym _ | closure _ _ | recClosure _ _ =>
      simp (discharger := simp) only [encodeVal, evalOp1, tag_eq_false_of_toNat, or_self, ite_false] at h1 ⊢; exact h1.1
  · cases val with
    | num h => simp only [encodeVal, evalOp1, u64_ofNat_toNat_mod, ite_true] at h1 ⊢; exact ⟨h1.1, h1.2.1⟩
    | u64 u => simp only [encodeVal, evalOp1, tag_num_ne_u64.symm, ite_true, ite_false] at h1 ⊢; exact ⟨h1.1, h1.2.1⟩
    | nil => simp (discharger := simp) only [encodeVal, nilPtr, evalOp1, tag_eq_false_of_toNat, ite_false] at h1 ⊢; exact h1.1
    | cons _ _ | sym _ | comm _ | closure _ _ | recClosure _ _ =>
      simp (discharger := simp) only [encodeVal, evalOp1, tag_eq_false_of_toNat, ite_false] at h1 ⊢; exact h1.1
  · cases val with
    | comm h => simp only [encodeVal, evalOp1, true_or, ite_true] at h1 ⊢; exact ⟨h1.1, h1.2.1⟩
    | num h => simp only [encodeVal, evalOp1, or_true, ite_true] at h1 ⊢; exact ⟨h1.1, h1.2.1⟩
    | nil => simp (discharger := simp) only [encodeVal, nilPtr, evalOp1, tag_eq_false_of_toNat, or_self, ite_false] at h1 ⊢; exact h1.1
    | cons _ _ | sym _ | u64 _ | closure _ _ | recClosure _ _ =>
      simp (discharger := simp) only [encodeVal, evalOp1, tag_eq_false_of_toNat, or_self, ite_false] at h1 ⊢; exact h1.1

end StepOp1VM

private theorem stepOp1_complete_aux (store : Store) (opV vV : Ptr VestaFp)
    (out : (Ptr VestaFp × VestaFp) × VestaFp)
    (hpost : stepOp1PtrPost (1, opV, vV) out)
    (hadv : stepOp1PtrAdvice (fun s => s) store (1, opV, vV))
    (hhonest : opV.tag = Tag.op →
      (opV.hash = VestaFp.ofNat 0 → vV.tag = Tag.cons → ∀ a b, store.pairs[vV.hash]? = some (a, b) → out.1.1 = a) ∧
      (opV.hash = VestaFp.ofNat 1 → vV.tag = Tag.cons → ∀ a b, store.pairs[vV.hash]? = some (a, b) → out.1.1 = b) ∧
      (opV.hash = VestaFp.ofNat 4 → (vV.tag = Tag.comm ∨ vV.tag = Tag.num) → ∀ s p, store.comms[vV.hash]? = some (s, p) → out.1.1 = p) ∧
      (opV.hash = VestaFp.ofNat 5 → (vV.tag = Tag.comm ∨ vV.tag = Tag.num) → ∀ s p, store.comms[vV.hash]? = some (s, p) → out.1.1 = ⟨Tag.num, s⟩)) :
    match evalPtrOp1 store opV vV with
    | .ok (some (res', _)) => out.1.2 = 0 ∧ out.1.1 = res'
    | .ok none => out.1.2 = 1 | .error _ => False := by
  have h1 := hpost.2.2 rfl
  by_cases htag : opV.tag = Tag.op
  · simp only [htag, ne_eq, not_true_eq_false, ↓reduceIte] at h1
    have hadv1 := hadv.resolve_left one_ne_zero
    have ⟨hcarH, hcdrH, hopenH, hsecH⟩ := hhonest htag
    have hcast : ∀ k, opV.hash.toNat = k → opV.hash = VestaFp.ofNat k := fun k hk => by
      rw [← FieldModel.cast_toNat opV.hash, vestaFp_toNat_eq, hk]; rfl
    clear hpost
    by_cases hn0 : opV.hash.toNat = 0
    · unfold evalPtrOp1; simp only [htag, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte, hn0]
      have hk := hcast 0 hn0; simp only [hk, ↓reduceIte] at h1
      by_cases hnil : vV.tag = Tag.nil
      · simp only [hnil, beq_self_eq_true, ↓reduceIte]; simp only [hnil, tag_nil_ne_cons, ↓reduceIte] at h1; exact ⟨h1.1, h1.2.1⟩
      · simp only [beq_iff_eq, hnil, ↓reduceIte]
        by_cases hcons : vV.tag = Tag.cons
        · obtain ⟨a, b, hpre, _, hwfA, _⟩ := hadv1.2.1 htag (Or.inl hk) hcons
          simp only [hcons, ↓reduceIte] at h1 ⊢
          simp only [unpair, checkWellFormedValPtr, isWellFormedValPtr_of_wellFormedVal hwfA, ↓reduceIte, hpre, bind, Except.bind]
          exact ⟨h1.1, hcarH hk hcons a b hpre⟩
        · simp only [hcons, hnil, ↓reduceIte] at h1 ⊢; exact h1.1
    by_cases hn1 : opV.hash.toNat = 1
    · unfold evalPtrOp1; simp only [htag, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte, hn1]
      have hk := hcast 1 hn1; simp (discharger := decide) only [hk, opCode_eq_false, ↓reduceIte] at h1
      by_cases hnil : vV.tag = Tag.nil
      · simp only [hnil, beq_self_eq_true, ↓reduceIte]; simp only [hnil, tag_nil_ne_cons, ↓reduceIte] at h1; exact ⟨h1.1, h1.2.1⟩
      · simp only [beq_iff_eq, hnil, ↓reduceIte]
        by_cases hcons : vV.tag = Tag.cons
        · obtain ⟨a, b, hpre, _, _, hwfB⟩ := hadv1.2.1 htag (Or.inr hk) hcons
          simp only [hcons, ↓reduceIte] at h1 ⊢
          simp only [unpair, checkWellFormedValPtr, isWellFormedValPtr_of_wellFormedVal hwfB, ↓reduceIte, hpre, bind, Except.bind]
          exact ⟨h1.1, hcdrH hk hcons a b hpre⟩
        · simp only [hcons, hnil, ↓reduceIte] at h1 ⊢; exact h1.1
    by_cases hn2 : opV.hash.toNat = 2
    · unfold evalPtrOp1; simp only [htag, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte, hn2]
      have hk := hcast 2 hn2; simp (discharger := decide) only [hk, opCode_eq_false, ↓reduceIte] at h1
      by_cases hcons : vV.tag = Tag.cons <;> simp [hcons] at h1 ⊢ <;> exact ⟨h1.1, h1.2.1⟩
    by_cases hn3 : opV.hash.toNat = 3
    · unfold evalPtrOp1; simp only [htag, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte, hn3]
      have hk := hcast 3 hn3; simp (discharger := decide) only [hk, opCode_eq_false, ↓reduceIte] at h1
      simpa [Store.internComm] using ⟨h1.1, h1.2.1⟩
    by_cases hn4 : opV.hash.toNat = 4
    · unfold evalPtrOp1; simp only [htag, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte, hn4]
      have hk := hcast 4 hn4; simp (discharger := decide) only [hk, opCode_eq_false, ↓reduceIte] at h1
      by_cases hcn : vV.tag = Tag.comm ∨ vV.tag = Tag.num
      · have hcnB : ((vV.tag == Tag.comm) || (vV.tag == Tag.num)) = true := by rcases hcn with h' | h' <;> simp [h']
        obtain ⟨s, p, hpre, _, hwfP⟩ := hadv1.2.2 htag (Or.inl hk) hcn
        simp only [hcn, ↓reduceIte] at h1
        simp only [hcnB, ↓reduceIte, openComm, checkWellFormedValPtr, isWellFormedValPtr_of_wellFormedVal hwfP, hpre, bind, Except.bind]
        exact ⟨h1.1, hopenH hk hcn s p hpre⟩
      · have hcnB : ((vV.tag == Tag.comm) || (vV.tag == Tag.num)) = false := by push Not at hcn; simp [hcn.1, hcn.2]
        simp only [hcn, hcnB, Bool.false_eq_true, ↓reduceIte] at h1 ⊢; exact h1.1
    by_cases hn5 : opV.hash.toNat = 5
    · unfold evalPtrOp1; simp only [htag, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte, hn5]
      have hk := hcast 5 hn5; simp (discharger := decide) only [hk, opCode_eq_false, ↓reduceIte] at h1
      by_cases hcn : vV.tag = Tag.comm ∨ vV.tag = Tag.num
      · have hcnB : ((vV.tag == Tag.comm) || (vV.tag == Tag.num)) = true := by rcases hcn with h' | h' <;> simp [h']
        obtain ⟨s, p, hpre, _, hwfP⟩ := hadv1.2.2 htag (Or.inr hk) hcn
        simp only [hcn, ↓reduceIte] at h1
        simp only [hcnB, ↓reduceIte, openComm, checkWellFormedValPtr, isWellFormedValPtr_of_wellFormedVal hwfP, hpre, bind, Except.bind]
        exact ⟨h1.1, hsecH hk hcn s p hpre⟩
      · have hcnB : ((vV.tag == Tag.comm) || (vV.tag == Tag.num)) = false := by push Not at hcn; simp [hcn.1, hcn.2]
        simp only [hcn, hcnB, Bool.false_eq_true, ↓reduceIte] at h1 ⊢; exact h1.1
    by_cases hn6 : opV.hash.toNat = 6
    · unfold evalPtrOp1; simp only [htag, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte, hn6]
      have hk := hcast 6 hn6; simp (discharger := decide) only [hk, opCode_eq_false, ↓reduceIte] at h1
      by_cases hty : vV.tag = Tag.num ∨ vV.tag = Tag.u64 ∨ vV.tag = Tag.comm
      · have htyB : ((vV.tag == Tag.num) || (vV.tag == Tag.u64) || (vV.tag == Tag.comm)) = true := by rcases hty with h' | h' | h' <;> simp [h']
        simp only [hty, htyB, ↓reduceIte] at h1 ⊢; exact ⟨h1.1, h1.2.1⟩
      · have htyB : ((vV.tag == Tag.num) || (vV.tag == Tag.u64) || (vV.tag == Tag.comm)) = false := by push Not at hty; simp [hty.1, hty.2.1, hty.2.2]
        simp only [hty, htyB, Bool.false_eq_true, ↓reduceIte] at h1 ⊢; exact h1.1
    by_cases hn7 : opV.hash.toNat = 7
    · unfold evalPtrOp1; simp only [htag, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte, hn7]
      have hk := hcast 7 hn7; simp (discharger := decide) only [hk, opCode_eq_false, ↓reduceIte] at h1
      by_cases hu64 : vV.tag = Tag.u64
      · simp only [hu64, beq_self_eq_true, ↓reduceIte]
        simp only [hu64, tag_num_ne_u64.symm, ↓reduceIte] at h1
        cases vV; simp only at hu64 h1 ⊢; subst hu64; exact ⟨h1.1, h1.2.1⟩
      · simp only [beq_iff_eq, hu64, ↓reduceIte]
        by_cases hnum : vV.tag = Tag.num
        · simp only [hnum, ↓reduceIte] at h1 ⊢; simpa [u64_ofNat_toNat_mod] using ⟨h1.1, h1.2.1⟩
        · simp only [hnum, hu64, ↓reduceIte] at h1 ⊢; exact h1.1
    by_cases hn8 : opV.hash.toNat = 8
    · unfold evalPtrOp1; simp only [htag, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte, hn8]
      have hk := hcast 8 hn8; simp (discharger := decide) only [hk, opCode_eq_false, ↓reduceIte] at h1
      by_cases hcn : vV.tag = Tag.comm ∨ vV.tag = Tag.num
      · have hcnB : ((vV.tag == Tag.comm) || (vV.tag == Tag.num)) = true := by rcases hcn with h' | h' <;> simp [h']
        simp only [hcn, hcnB, ↓reduceIte] at h1 ⊢; exact ⟨h1.1, h1.2.1⟩
      · have hcnB : ((vV.tag == Tag.comm) || (vV.tag == Tag.num)) = false := by push Not at hcn; simp [hcn.1, hcn.2]
        simp only [hcn, hcnB, Bool.false_eq_true, ↓reduceIte] at h1 ⊢; exact h1.1
    · obtain ⟨k', hk⟩ : ∃ k', opV.hash.toNat = k' + 9 := ⟨opV.hash.toNat - 9, by omega⟩
      unfold evalPtrOp1; simp only [htag, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte, hk]
      have hne : ∀ j < 9, opV.hash ≠ VestaFp.ofNat j := fun j hj heq => by
        have := congrArg VestaFp.toNat heq
        rw [hk, vestaFp_ofNat_toNat_of_lt (lt_trans (by omega : j < 100) hundred_lt_pasta_q)] at this; omega
      simp only [hne 0 (by omega), hne 1 (by omega), hne 2 (by omega), hne 3 (by omega),
        hne 4 (by omega), hne 5 (by omega), hne 6 (by omega), hne 7 (by omega), hne 8 (by omega), ↓reduceIte] at h1
      exact h1.1
  · unfold evalPtrOp1; simp only [bne_iff_ne, ne_eq, htag, not_false_eq_true, ↓reduceIte] at h1 ⊢; exact h1.1

private theorem stepOp1_complete_sec_bound (store : Store) (opV vV : Ptr VestaFp)
    (out : (Ptr VestaFp × VestaFp) × VestaFp)
    (hpost : stepOp1PtrPost (1, opV, vV) out)
    (hadv : stepOp1PtrAdvice (fun s => s) store (1, opV, vV))
    (hhonest : opV.tag = Tag.op → opV.hash = VestaFp.ofNat 5 → (vV.tag = Tag.comm ∨ vV.tag = Tag.num) →
      ∀ s p, store.comms[vV.hash]? = some (s, p) → out.1.1 = ⟨Tag.num, s⟩ ∧ out.2 = (if p.tag = Tag.u64 then p.hash else 0)) :
    out.2.toNat < 2 ^ 64 ∧ (out.2 ≠ 0 → out.1.2 = 0 ∧ out.1.1.tag = Tag.num) := by
  have hzero : out.2 = 0 → out.2.toNat < 2 ^ 64 ∧ (out.2 ≠ 0 → out.1.2 = 0 ∧ out.1.1.tag = Tag.num) := by
    intro h0; rw [h0]; exact ⟨zero_toNat_lt_pow64, fun h => absurd rfl h⟩
  have h1 := hpost.2.2 rfl
  by_cases h5 : opV.tag = Tag.op ∧ opV.hash = VestaFp.ofNat 5 ∧ (vV.tag = Tag.comm ∨ vV.tag = Tag.num)
  · obtain ⟨htag, hh5, hcn⟩ := h5
    simp (discharger := decide) only [htag, hh5, hcn, ne_eq, not_true_eq_false, opCode_eq_false, ↓reduceIte] at h1
    have hadv1 := hadv.resolve_left one_ne_zero
    obtain ⟨s, p, hpre, _, hwfP⟩ := hadv1.2.2 htag (Or.inr hh5) hcn
    obtain ⟨hres, hsec⟩ := hhonest htag hh5 hcn s p hpre
    refine ⟨?_, fun _ => ⟨h1.1, by rw [hres]⟩⟩
    rw [hsec]; split_ifs with hu; exact hwfP.2.2 hu; exact zero_toNat_lt_pow64
  · apply hzero
    by_cases htag : opV.tag = Tag.op
    · simp only [htag, ne_eq, not_true_eq_false, ↓reduceIte] at h1
      rcases opCode_cases9 opV.hash with h0 | h1' | h2 | h3 | h4 | hh5 | h6 | h7 | h8 | hother
      · simp only [h0, ↓reduceIte] at h1; split_ifs at h1 <;> first | exact h1.2.2.2.2 | exact h1.2.2 | exact h1.2
      · simp (discharger := decide) only [h1', opCode_eq_false, ↓reduceIte] at h1; split_ifs at h1 <;> first | exact h1.2.2.2.2 | exact h1.2.2 | exact h1.2
      · simp (discharger := decide) only [h2, opCode_eq_false, ↓reduceIte] at h1; exact h1.2.2
      · simp (discharger := decide) only [h3, opCode_eq_false, ↓reduceIte] at h1; exact h1.2.2
      · simp (discharger := decide) only [h4, opCode_eq_false, ↓reduceIte] at h1; split_ifs at h1 <;> first | exact h1.2.2.2.2 | exact h1.2
      · have hncn : ¬ (vV.tag = Tag.comm ∨ vV.tag = Tag.num) := fun hcn => h5 ⟨htag, hh5, hcn⟩
        simp (discharger := decide) only [hh5, hncn, opCode_eq_false, ↓reduceIte] at h1; exact h1.2
      · simp (discharger := decide) only [h6, opCode_eq_false, ↓reduceIte] at h1; split_ifs at h1 <;> first | exact h1.2.2 | exact h1.2
      · simp (discharger := decide) only [h7, opCode_eq_false, ↓reduceIte] at h1; split_ifs at h1 <;> first | exact h1.2.2 | exact h1.2
      · simp (discharger := decide) only [h8, opCode_eq_false, ↓reduceIte] at h1; split_ifs at h1 <;> first | exact h1.2.2 | exact h1.2
      · obtain ⟨h0, h1', h2, h3, h4, hh5, h6, h7, h8⟩ := hother
        simp only [h0, h1', h2, h3, h4, hh5, h6, h7, h8, ↓reduceIte] at h1; exact h1.2
    · simp only [htag, ne_eq, not_false_eq_true, ↓reduceIte] at h1; exact h1.2

theorem stepOp1_complete_of_post {store : Store} {active : VestaFp} {opV vV : Ptr VestaFp}
    {out : (Ptr VestaFp × VestaFp) × VestaFp}
    (hpre : IsBool active) (hpost : stepOp1PtrPost (active, opV, vV) out)
    (hadv : stepOp1PtrAdvice (fun s => s) store (active, opV, vV))
    (hhonest : stepOp1HonestPost store active opV vV out) :
    (out.2.toNat < 2 ^ 64 ∧ (out.2 ≠ 0 → out.1.2 = 0 ∧ out.1.1.tag = Tag.num)) ∧
    (active = 1 →
      match evalPtrOp1 store opV vV with
      | .ok (some (res', _)) => out.1.2 = 0 ∧ out.1.1 = res'
      | .ok none => out.1.2 = 1 | .error _ => False) := by
  refine ⟨?_, fun hact1 => ?_⟩
  · rcases hpre with rfl | rfl
    · rw [hpost.2.1 rfl]; exact ⟨zero_toNat_lt_pow64, fun h => absurd rfl h⟩
    · exact stepOp1_complete_sec_bound store opV vV out hpost hadv (fun htag => (hhonest rfl htag).2.2.2)
  · subst hact1
    exact stepOp1_complete_aux store opV vV out hpost hadv (fun htag =>
      let hh' := hhonest rfl htag
      ⟨hh'.1, hh'.2.1, hh'.2.2.1, fun h5 hcn s p hpre' => (hh'.2.2.2 h5 hcn s p hpre').1⟩)

end StepOp1

/-! ## Binary Built-in Operator Dispatcher (`stepOp2`) -/

section StepOp2

variable {H : Type}

def stepOp2PtrPre (inp : Quad Single Ptr Ptr Ptr VestaFp) : Prop :=
  let (active, _, v1, v2) := inp
  IsBool active ∧ (active = 1 → (v1.tag = Tag.u64 → v1.hash.toNat < 2 ^ 64) ∧ (v2.tag = Tag.u64 → v2.hash.toNat < 2 ^ 64))

def stepOp2PtrPost (inp : Quad Single Ptr Ptr Ptr VestaFp) (out : Ptr VestaFp × VestaFp) : Prop :=
  let (active, opPtr, v1, v2) := inp; let (res, isErr) := out
  IsBool isErr ∧
  (active = 1 →
    if opPtr.tag ≠ Tag.op then isErr = 1
    else if opPtr.hash = VestaFp.ofNat 0 then isErr = 0 ∧ res = ⟨Tag.cons, Lang.hashPair v1 v2⟩
    else if opPtr.hash = VestaFp.ofNat 1 then
      if v1.tag = Tag.num then isErr = 0 ∧ res = ⟨Tag.comm, Lang.poseidonCommHash v1.hash v2⟩ else isErr = 1
    else if opPtr.hash = VestaFp.ofNat 2 then isErr = 0 ∧ res = if v1 = v2 then tPtr else nilPtr
    else if opPtr.hash = VestaFp.ofNat 3 then
      if (v1.tag = Tag.num ∧ v2.tag = Tag.num) ∨ (v1.tag = Tag.u64 ∧ v2.tag = Tag.u64) then
        isErr = 0 ∧ res = if v1.hash = v2.hash then tPtr else nilPtr
      else isErr = 1
    else if opPtr.hash = VestaFp.ofNat 4 then
      if v1.tag = Tag.num ∧ v2.tag = Tag.num then isErr = 0 ∧ res = ⟨Tag.num, v1.hash + v2.hash⟩
      else if v1.tag = Tag.u64 ∧ v2.tag = Tag.u64 then isErr = 0 ∧ res = ⟨Tag.u64, VestaFp.ofNat ((v1.hash.toNat + v2.hash.toNat) % 2 ^ 64)⟩
      else isErr = 1
    else if opPtr.hash = VestaFp.ofNat 5 then
      if v1.tag = Tag.num ∧ v2.tag = Tag.num then isErr = 0 ∧ res = ⟨Tag.num, v1.hash - v2.hash⟩
      else if v1.tag = Tag.u64 ∧ v2.tag = Tag.u64 then isErr = 0 ∧ res = ⟨Tag.u64, VestaFp.ofNat ((v1.hash.toNat + 2 ^ 64 - v2.hash.toNat) % 2 ^ 64)⟩
      else isErr = 1
    else if opPtr.hash = VestaFp.ofNat 6 then
      if v1.tag = Tag.num ∧ v2.tag = Tag.num then isErr = 0 ∧ res = ⟨Tag.num, v1.hash * v2.hash⟩
      else if v1.tag = Tag.u64 ∧ v2.tag = Tag.u64 then isErr = 0 ∧ res = ⟨Tag.u64, VestaFp.ofNat ((v1.hash.toNat * v2.hash.toNat) % 2 ^ 64)⟩
      else isErr = 1
    else if opPtr.hash = VestaFp.ofNat 7 then
      if v1.tag = Tag.num ∧ v2.tag = Tag.num ∧ v2.hash ≠ 0 then isErr = 0 ∧ res = ⟨Tag.num, v1.hash / v2.hash⟩
      else if v1.tag = Tag.u64 ∧ v2.tag = Tag.u64 ∧ v2.hash ≠ 0 then isErr = 0 ∧ res = ⟨Tag.u64, VestaFp.ofNat (v1.hash.toNat / v2.hash.toNat)⟩
      else isErr = 1
    else if opPtr.hash = VestaFp.ofNat 8 then
      if v1.tag = Tag.u64 ∧ v2.tag = Tag.u64 ∧ v2.hash ≠ 0 then isErr = 0 ∧ res = ⟨Tag.u64, VestaFp.ofNat (v1.hash.toNat % v2.hash.toNat)⟩
      else isErr = 1
    else if opPtr.hash = VestaFp.ofNat 9 then
      if v1.tag = Tag.u64 ∧ v2.tag = Tag.u64 then isErr = 0 ∧ res = if v1.hash.toNat < v2.hash.toNat then tPtr else nilPtr else isErr = 1
    else if opPtr.hash = VestaFp.ofNat 10 then
      if v1.tag = Tag.u64 ∧ v2.tag = Tag.u64 then isErr = 0 ∧ res = if v1.hash.toNat ≤ v2.hash.toNat then tPtr else nilPtr else isErr = 1
    else if opPtr.hash = VestaFp.ofNat 11 then
      if v1.tag = Tag.u64 ∧ v2.tag = Tag.u64 then isErr = 0 ∧ res = if v2.hash.toNat < v1.hash.toNat then tPtr else nilPtr else isErr = 1
    else if opPtr.hash = VestaFp.ofNat 12 then
      if v1.tag = Tag.u64 ∧ v2.tag = Tag.u64 then isErr = 0 ∧ res = if v2.hash.toNat ≤ v1.hash.toNat then tPtr else nilPtr else isErr = 1
    else isErr = 1)

section StepOp2VM

open scoped VMWP

private structure Op2Sels where
  isOpTag : Lin VestaFp
  opValid : Lin VestaFp
  opCons : Lin VestaFp
  opHide : Lin VestaFp
  opEq : Lin VestaFp
  opNumEq : Lin VestaFp
  opAdd : Lin VestaFp
  opSub : Lin VestaFp
  opMul : Lin VestaFp
  opDiv : Lin VestaFp
  opMod : Lin VestaFp
  opLt : Lin VestaFp
  opLe : Lin VestaFp
  opGt : Lin VestaFp
  opGe : Lin VestaFp

private def Op2Sels.Wf (b : Bool) (n : Nat) (s : Op2Sels) : Prop :=
  s.isOpTag.wfBelow b n ∧ s.opValid.wfBelow b n ∧ s.opCons.wfBelow b n ∧ s.opHide.wfBelow b n ∧
  s.opEq.wfBelow b n ∧ s.opNumEq.wfBelow b n ∧ s.opAdd.wfBelow b n ∧ s.opSub.wfBelow b n ∧
  s.opMul.wfBelow b n ∧ s.opDiv.wfBelow b n ∧ s.opMod.wfBelow b n ∧ s.opLt.wfBelow b n ∧
  s.opLe.wfBelow b n ∧ s.opGt.wfBelow b n ∧ s.opGe.wfBelow b n

private def Op2Sels.Eval (env : Env VestaFp) (active : Lin VestaFp) (opPtr : Ptr (Lin VestaFp)) (s : Op2Sels) : Prop :=
  s.isOpTag.eval env = (if opPtr.tag.eval env = Tag.op then 1 else 0) ∧
  s.opValid.eval env = (if active.eval env = 1 ∧ s.isOpTag.eval env = 1 then 1 else 0) ∧
  s.opCons.eval env = (if opPtr.hash.eval env = VestaFp.ofNat 0 then 1 else 0) ∧
  s.opHide.eval env = (if opPtr.hash.eval env = VestaFp.ofNat 1 then 1 else 0) ∧
  s.opEq.eval env = (if opPtr.hash.eval env = VestaFp.ofNat 2 then 1 else 0) ∧
  s.opNumEq.eval env = (if opPtr.hash.eval env = VestaFp.ofNat 3 then 1 else 0) ∧
  s.opAdd.eval env = (if opPtr.hash.eval env = VestaFp.ofNat 4 then 1 else 0) ∧
  s.opSub.eval env = (if opPtr.hash.eval env = VestaFp.ofNat 5 then 1 else 0) ∧
  s.opMul.eval env = (if opPtr.hash.eval env = VestaFp.ofNat 6 then 1 else 0) ∧
  s.opDiv.eval env = (if opPtr.hash.eval env = VestaFp.ofNat 7 then 1 else 0) ∧
  s.opMod.eval env = (if opPtr.hash.eval env = VestaFp.ofNat 8 then 1 else 0) ∧
  s.opLt.eval env = (if opPtr.hash.eval env = VestaFp.ofNat 9 then 1 else 0) ∧
  s.opLe.eval env = (if opPtr.hash.eval env = VestaFp.ofNat 10 then 1 else 0) ∧
  s.opGt.eval env = (if opPtr.hash.eval env = VestaFp.ofNat 11 then 1 else 0) ∧
  s.opGe.eval env = (if opPtr.hash.eval env = VestaFp.ofNat 12 then 1 else 0)

private structure Op2Tags where
  v1IsNum : Lin VestaFp
  v2IsNum : Lin VestaFp
  v1IsU64 : Lin VestaFp
  v2IsU64 : Lin VestaFp
  bothNum : Lin VestaFp
  bothU64 : Lin VestaFp
  tagsEq : Lin VestaFp
  hashesEq : Lin VestaFp
  ptrsEq : Lin VestaFp
  v2HashIsZero : Lin VestaFp
  numOrU64Tag : Lin VestaFp
  consOrHideH : Lin VestaFp

private def Op2Tags.Wf (b : Bool) (n : Nat) (t : Op2Tags) : Prop :=
  t.v1IsNum.wfBelow b n ∧ t.v2IsNum.wfBelow b n ∧ t.v1IsU64.wfBelow b n ∧ t.v2IsU64.wfBelow b n ∧
  t.bothNum.wfBelow b n ∧ t.bothU64.wfBelow b n ∧ t.tagsEq.wfBelow b n ∧ t.hashesEq.wfBelow b n ∧
  t.ptrsEq.wfBelow b n ∧ t.v2HashIsZero.wfBelow b n ∧ t.numOrU64Tag.wfBelow b n ∧ t.consOrHideH.wfBelow b n

private def Op2Tags.Eval (env : Env VestaFp) (v1 v2 : Ptr (Lin VestaFp)) (s : Op2Sels) (t : Op2Tags) : Prop :=
  t.v1IsNum.eval env = (if v1.tag.eval env = Tag.num then 1 else 0) ∧
  t.v2IsNum.eval env = (if v2.tag.eval env = Tag.num then 1 else 0) ∧
  t.v1IsU64.eval env = (if v1.tag.eval env = Tag.u64 then 1 else 0) ∧
  t.v2IsU64.eval env = (if v2.tag.eval env = Tag.u64 then 1 else 0) ∧
  t.bothNum.eval env = (if t.v1IsNum.eval env = 1 ∧ t.v2IsNum.eval env = 1 then 1 else 0) ∧
  t.bothU64.eval env = (if t.v1IsU64.eval env = 1 ∧ t.v2IsU64.eval env = 1 then 1 else 0) ∧
  t.tagsEq.eval env = (if v1.tag.eval env = v2.tag.eval env then 1 else 0) ∧
  t.hashesEq.eval env = (if v1.hash.eval env = v2.hash.eval env then 1 else 0) ∧
  t.ptrsEq.eval env = (if t.tagsEq.eval env = 1 ∧ t.hashesEq.eval env = 1 then 1 else 0) ∧
  t.v2HashIsZero.eval env = (if v2.hash.eval env = 0 then 1 else 0) ∧
  t.numOrU64Tag.eval env = (if t.bothNum.eval env = 1 then Tag.num else Tag.u64) ∧
  (s.opCons.eval env = 1 → t.consOrHideH.eval env = Lang.hashPair (evalShape (In := Ptr) env v1) (evalShape (In := Ptr) env v2)) ∧
  (s.opCons.eval env = 0 → t.consOrHideH.eval env = Lang.poseidonCommHash (v1.hash.eval env) (evalShape (In := Ptr) env v2))

private structure Op2Arith1 where
  u64AddSel : Lin VestaFp
  activeU64Add : Lin VestaFp
  isSubCmp : Lin VestaFp
  subCmpU64 : Lin VestaFp
  activeU64SubCmp : Lin VestaFp
  subA : Lin VestaFp
  subB : Lin VestaFp
  numMulVal : Lin VestaFp
  u64MulSel : Lin VestaFp
  activeU64Mul : Lin VestaFp

private def Op2Arith1.Wf (b : Bool) (n : Nat) (a1 : Op2Arith1) : Prop :=
  a1.u64AddSel.wfBelow b n ∧ a1.activeU64Add.wfBelow b n ∧ a1.isSubCmp.wfBelow b n ∧
  a1.subCmpU64.wfBelow b n ∧ a1.activeU64SubCmp.wfBelow b n ∧ a1.subA.wfBelow b n ∧
  a1.subB.wfBelow b n ∧ a1.numMulVal.wfBelow b n ∧ a1.u64MulSel.wfBelow b n ∧ a1.activeU64Mul.wfBelow b n

private def Op2Arith1.Eval (env : Env VestaFp) (v1 v2 : Ptr (Lin VestaFp)) (s : Op2Sels) (t : Op2Tags) (a1 : Op2Arith1) : Prop :=
  a1.u64AddSel.eval env = (if s.opAdd.eval env = 1 ∧ t.bothU64.eval env = 1 then 1 else 0) ∧
  a1.activeU64Add.eval env = (if s.opValid.eval env = 1 ∧ a1.u64AddSel.eval env = 1 then 1 else 0) ∧
  a1.isSubCmp.eval env = s.opSub.eval env + s.opLt.eval env + s.opLe.eval env + s.opGt.eval env + s.opGe.eval env ∧
  a1.subCmpU64.eval env = (if a1.isSubCmp.eval env = 1 ∧ t.bothU64.eval env = 1 then 1 else 0) ∧
  a1.activeU64SubCmp.eval env = (if s.opValid.eval env = 1 ∧ a1.subCmpU64.eval env = 1 then 1 else 0) ∧
  (a1.subA.eval env, a1.subB.eval env) = (if s.opLe.eval env + s.opGt.eval env = 1 then (v2.hash.eval env, v1.hash.eval env) else (v1.hash.eval env, v2.hash.eval env)) ∧
  a1.numMulVal.eval env = v1.hash.eval env * v2.hash.eval env ∧
  a1.u64MulSel.eval env = (if s.opMul.eval env = 1 ∧ t.bothU64.eval env = 1 then 1 else 0) ∧
  a1.activeU64Mul.eval env = (if s.opValid.eval env = 1 ∧ a1.u64MulSel.eval env = 1 then 1 else 0)

private structure Op2Arith2 where
  bothNumNonZero : Lin VestaFp
  bothU64NonZero : Lin VestaFp
  numDivSel : Lin VestaFp
  activeNumDiv : Lin VestaFp
  numDivA : Lin VestaFp
  numDivB : Lin VestaFp
  numDivQ : Lin VestaFp
  u64DivModSel : Lin VestaFp
  activeU64DivMod : Lin VestaFp
  u64Lo : Lin VestaFp
  u64Hi : Lin VestaFp
  noBorrow : Lin VestaFp

private def Op2Arith2.Wf (b : Bool) (n : Nat) (a2 : Op2Arith2) : Prop :=
  a2.bothNumNonZero.wfBelow b n ∧ a2.bothU64NonZero.wfBelow b n ∧ a2.numDivSel.wfBelow b n ∧
  a2.activeNumDiv.wfBelow b n ∧ a2.numDivA.wfBelow b n ∧ a2.numDivB.wfBelow b n ∧
  a2.numDivQ.wfBelow b n ∧ a2.u64DivModSel.wfBelow b n ∧ a2.activeU64DivMod.wfBelow b n ∧
  a2.u64Lo.wfBelow b n ∧ a2.u64Hi.wfBelow b n ∧ a2.noBorrow.wfBelow b n

private def Op2Arith2.Eval (env : Env VestaFp) (v1 v2 : Ptr (Lin VestaFp))
    (s : Op2Sels) (t : Op2Tags) (a1 : Op2Arith1) (a2 : Op2Arith2) : Prop :=
  a2.bothNumNonZero.eval env = (if t.bothNum.eval env = 1 ∧ 1 - t.v2HashIsZero.eval env = 1 then 1 else 0) ∧
  a2.bothU64NonZero.eval env = (if t.bothU64.eval env = 1 ∧ 1 - t.v2HashIsZero.eval env = 1 then 1 else 0) ∧
  a2.numDivSel.eval env = (if s.opDiv.eval env = 1 ∧ a2.bothNumNonZero.eval env = 1 then 1 else 0) ∧
  a2.activeNumDiv.eval env = (if s.opValid.eval env = 1 ∧ a2.numDivSel.eval env = 1 then 1 else 0) ∧
  a2.numDivA.eval env = a2.activeNumDiv.eval env * v1.hash.eval env ∧
  a2.numDivB.eval env = (if a2.activeNumDiv.eval env = 1 then v2.hash.eval env else 1) ∧
  a2.numDivQ.eval env = a2.numDivA.eval env / a2.numDivB.eval env ∧
  a2.u64DivModSel.eval env = (if s.opDiv.eval env + s.opMod.eval env = 1 ∧ a2.bothU64NonZero.eval env = 1 then 1 else 0) ∧
  a2.activeU64DivMod.eval env = (if s.opValid.eval env = 1 ∧ a2.u64DivModSel.eval env = 1 then 1 else 0) ∧
  IsBool (a2.noBorrow.eval env) ∧
  (a1.activeU64Add.eval env = 1 → a2.u64Lo.eval env = VestaFp.ofNat (((v1.hash.eval env).toNat + (v2.hash.eval env).toNat) % 2 ^ 64)) ∧
  (a1.activeU64SubCmp.eval env = 1 → a2.u64Lo.eval env = VestaFp.ofNat (((a1.subA.eval env).toNat + 2 ^ 64 - (a1.subB.eval env).toNat) % 2 ^ 64) ∧
    a2.noBorrow.eval env = if (a1.subB.eval env).toNat ≤ (a1.subA.eval env).toNat then 1 else 0) ∧
  (a1.activeU64Mul.eval env = 1 → a2.u64Lo.eval env = VestaFp.ofNat (((v1.hash.eval env).toNat * (v2.hash.eval env).toNat) % 2 ^ 64)) ∧
  (a2.activeU64DivMod.eval env = 1 → a2.u64Lo.eval env = VestaFp.ofNat ((v1.hash.eval env).toNat / (v2.hash.eval env).toNat) ∧
    a2.u64Hi.eval env = VestaFp.ofNat ((v1.hash.eval env).toNat % (v2.hash.eval env).toNat))

private def stepOp2Tail (v1 v2 : Ptr (Lin VestaFp)) (s : Op2Sels) (t : Op2Tags) (a1 : Op2Arith1) (a2 : Op2Arith2) :
    Circuit VestaFp H (Ptr (Lin VestaFp) × Lin VestaFp) := do
  let bothNumOrU64 := t.bothNum + t.bothU64
  let consRes : Ptr (Lin VestaFp) := ⟨.const Tag.cons, t.consOrHideH⟩
  let hideRes : Ptr (Lin VestaFp) := ⟨.const Tag.comm, t.consOrHideH⟩
  let eqRes : Ptr (Lin VestaFp) := boolPtrLin t.ptrsEq
  let numEqRes : Ptr (Lin VestaFp) := boolPtrLin t.hashesEq
  let addHash ← select t.bothNum (v1.hash + v2.hash) a2.u64Lo
  let addRes : Ptr (Lin VestaFp) := ⟨t.numOrU64Tag, addHash⟩
  let subHash ← select t.bothNum (v1.hash - v2.hash) a2.u64Lo
  let subRes : Ptr (Lin VestaFp) := ⟨t.numOrU64Tag, subHash⟩
  let ltRes : Ptr (Lin VestaFp) := boolPtrLin (1 - a2.noBorrow)
  let leRes : Ptr (Lin VestaFp) := boolPtrLin a2.noBorrow
  let gtRes : Ptr (Lin VestaFp) := boolPtrLin (1 - a2.noBorrow)
  let geRes : Ptr (Lin VestaFp) := boolPtrLin a2.noBorrow
  let mulHash ← select t.bothNum a1.numMulVal a2.u64Lo
  let mulRes : Ptr (Lin VestaFp) := ⟨t.numOrU64Tag, mulHash⟩
  let divOk := a2.bothNumNonZero + a2.bothU64NonZero
  let divHash ← select t.bothNum a2.numDivQ a2.u64Lo
  let divRes : Ptr (Lin VestaFp) := ⟨t.numOrU64Tag, divHash⟩
  let modRes : Ptr (Lin VestaFp) := ⟨.const Tag.u64, a2.u64Hi⟩
  let okPerOp ← caseSelect [(s.opCons, 1), (s.opHide, t.v1IsNum), (s.opEq, 1), (s.opNumEq, bothNumOrU64),
    (s.opAdd, bothNumOrU64), (s.opSub, bothNumOrU64), (s.opMul, bothNumOrU64), (s.opDiv, divOk),
    (s.opMod, a2.bothU64NonZero), (s.opLt, t.bothU64), (s.opLe, t.bothU64), (s.opGt, t.bothU64), (s.opGe, t.bothU64)]
  let isOk ← boolAnd s.isOpTag okPerOp
  let resVal ← caseSelectPtr [(s.opCons, consRes), (s.opHide, hideRes), (s.opEq, eqRes), (s.opNumEq, numEqRes),
    (s.opAdd, addRes), (s.opSub, subRes), (s.opMul, mulRes), (s.opDiv, divRes), (s.opMod, modRes),
    (s.opLt, ltRes), (s.opLe, leRes), (s.opGt, gtRes), (s.opGe, geRes)]
  pure (resVal, 1 - isOk)

private def stepOp2Arith2 (v1 v2 : Ptr (Lin VestaFp)) (s : Op2Sels) (t : Op2Tags) (a1 : Op2Arith1) :
    Circuit VestaFp H (Ptr (Lin VestaFp) × Lin VestaFp) := do
  let v2HashNonZero := 1 - t.v2HashIsZero
  let bothNumNonZero ← boolAnd t.bothNum v2HashNonZero
  let bothU64NonZero ← boolAnd t.bothU64 v2HashNonZero
  let numDivSel ← boolAnd s.opDiv bothNumNonZero
  let activeNumDiv ← boolAnd s.opValid numDivSel
  let numDivA ← mul activeNumDiv v1.hash
  let numDivB ← select activeNumDiv v2.hash 1
  let numDivQ ← divUnchecked numDivA numDivB
  let u64DivModSel ← boolAnd (s.opDiv + s.opMod) bothU64NonZero
  let activeU64DivMod ← boolAnd s.opValid u64DivModSel
  let (u64Lo, u64Hi, noBorrow) ← u64ArithPool a1.activeU64Add a1.activeU64SubCmp a1.activeU64Mul activeU64DivMod
    v1.hash v2.hash a1.subA a1.subB
  stepOp2Tail v1 v2 s t a1 ⟨bothNumNonZero, bothU64NonZero, numDivSel, activeNumDiv, numDivA, numDivB, numDivQ,
    u64DivModSel, activeU64DivMod, u64Lo, u64Hi, noBorrow⟩

private def stepOp2Arith1 (v1 v2 : Ptr (Lin VestaFp)) (s : Op2Sels) (t : Op2Tags) :
    Circuit VestaFp H (Ptr (Lin VestaFp) × Lin VestaFp) := do
  let u64AddSel ← boolAnd s.opAdd t.bothU64; let activeU64Add ← boolAnd s.opValid u64AddSel
  let isSubCmp ← materialize (s.opSub + s.opLt + s.opLe + s.opGt + s.opGe) "isSubCmp"
  let subCmpU64 ← boolAnd isSubCmp t.bothU64; let activeU64SubCmp ← boolAnd s.opValid subCmpU64
  let swapAB := s.opLe + s.opGt; let (subA, subB) ← condSwap swapAB v1.hash v2.hash
  let numMulVal ← mul v1.hash v2.hash
  let u64MulSel ← boolAnd s.opMul t.bothU64; let activeU64Mul ← boolAnd s.opValid u64MulSel
  stepOp2Arith2 v1 v2 s t ⟨u64AddSel, activeU64Add, isSubCmp, subCmpU64, activeU64SubCmp, subA, subB, numMulVal, u64MulSel, activeU64Mul⟩

private def stepOp2Tags (v1 v2 : Ptr (Lin VestaFp)) (s : Op2Sels) :
    Circuit VestaFp H (Ptr (Lin VestaFp) × Lin VestaFp) := do
  let v1IsNum ← isEqual v1.tag (.const Tag.num); let v2IsNum ← isEqual v2.tag (.const Tag.num)
  let v1IsU64 ← isEqual v1.tag (.const Tag.u64); let v2IsU64 ← isEqual v2.tag (.const Tag.u64)
  let bothNum ← boolAnd v1IsNum v2IsNum; let bothU64 ← boolAnd v1IsU64 v2IsU64
  let tagsEq ← isEqual v1.tag v2.tag; let hashesEq ← isEqual v1.hash v2.hash
  let ptrsEq ← boolAnd tagsEq hashesEq; let v2HashIsZero ← isZero v2.hash
  let numOrU64Tag ← select bothNum (.const Tag.num) (.const Tag.u64)
  let consOrHideH ← condOp2Poseidon Lang.poseidonT5Params s.opCons v1 v2
  stepOp2Arith1 v1 v2 s ⟨v1IsNum, v2IsNum, v1IsU64, v2IsU64, bothNum, bothU64, tagsEq, hashesEq, ptrsEq, v2HashIsZero, numOrU64Tag, consOrHideH⟩

private theorem stepOp2_eq_split (active : Lin VestaFp) (opPtr v1 v2 : Ptr (Lin VestaFp)) :
    stepOp2 (H := H) active opPtr v1 v2 = scope "stepOp2" (do
      let isOpTag ← isEqual opPtr.tag (.const Tag.op); let opValid ← boolAnd active isOpTag
      let opCons ← isEqual opPtr.hash (.const (VestaFp.ofNat 0)); let opHide ← isEqual opPtr.hash (.const (VestaFp.ofNat 1))
      let opEq ← isEqual opPtr.hash (.const (VestaFp.ofNat 2)); let opNumEq ← isEqual opPtr.hash (.const (VestaFp.ofNat 3))
      let opAdd ← isEqual opPtr.hash (.const (VestaFp.ofNat 4)); let opSub ← isEqual opPtr.hash (.const (VestaFp.ofNat 5))
      let opMul ← isEqual opPtr.hash (.const (VestaFp.ofNat 6)); let opDiv ← isEqual opPtr.hash (.const (VestaFp.ofNat 7))
      let opMod ← isEqual opPtr.hash (.const (VestaFp.ofNat 8)); let opLt ← isEqual opPtr.hash (.const (VestaFp.ofNat 9))
      let opLe ← isEqual opPtr.hash (.const (VestaFp.ofNat 10)); let opGt ← isEqual opPtr.hash (.const (VestaFp.ofNat 11))
      let opGe ← isEqual opPtr.hash (.const (VestaFp.ofNat 12))
      stepOp2Tags v1 v2 ⟨isOpTag, opValid, opCons, opHide, opEq, opNumEq, opAdd, opSub, opMul, opDiv, opMod, opLt, opLe, opGt, opGe⟩) := by
  unfold stepOp2 stepOp2Tags stepOp2Arith1 stepOp2Arith2 stepOp2Tail; rfl

private theorem u64ArithPool_pre_of_op2 {env : Env VestaFp} {active : Lin VestaFp}
    {opPtr v1 v2 : Ptr (Lin VestaFp)} {s : Op2Sels} {t : Op2Tags} {a1 : Op2Arith1}
    {bothU64NonZero u64DivModSel activeU64DivMod : Lin VestaFp}
    (hpre : stepOp2PtrPre (active.eval env, evalShape (In := Ptr) env opPtr, evalShape (In := Ptr) env v1, evalShape (In := Ptr) env v2))
    (hs : s.Eval env active opPtr) (ht : t.Eval env v1 v2 s) (ha1 : a1.Eval env v1 v2 s t)
    (h1 : bothU64NonZero.eval env = if t.bothU64.eval env = 1 ∧ (1 - t.v2HashIsZero).eval env = 1 then 1 else 0)
    (h2 : u64DivModSel.eval env = if (s.opDiv + s.opMod).eval env = 1 ∧ bothU64NonZero.eval env = 1 then 1 else 0)
    (h3 : activeU64DivMod.eval env = if s.opValid.eval env = 1 ∧ u64DivModSel.eval env = 1 then 1 else 0) :
    (u64ArithPoolSpec (F := VestaFp) (H := H)).pre
      ((a1.activeU64Add.eval env, a1.activeU64SubCmp.eval env, a1.activeU64Mul.eval env, activeU64DivMod.eval env),
       (v1.hash.eval env, v2.hash.eval env, a1.subA.eval env, a1.subB.eval env)) := by
  obtain ⟨_, hopValid, _, _, _, _, hopAdd, hopSub, hopMul, hopDiv, hopMod, hopLt, hopLe, hopGt, hopGe⟩ := hs
  obtain ⟨_, _, hv1IsU64, hv2IsU64, _, hbothU64, _, _, _, hv2HashIsZero, _, _, _⟩ := ht
  obtain ⟨hu64AddSel, hactiveU64Add, hisSubCmp, hsubCmpU64, hactiveU64SubCmp, hsubAB, _, hu64MulSel, hactiveU64Mul⟩ := ha1
  simp only [Lin.eval_sub, Lin.eval_one, Lin.eval_add] at h1 h2
  simp only [u64ArithPoolSpec, IsBool, vestaFp_toNat_eq]
  dsimp only [stepOp2PtrPre, evalShape_ptr] at hpre
  have hact_of_valid : s.opValid.eval env = 1 → active.eval env = 1 := fun h => by
    by_contra hn; simp [hn] at hopValid; exact one_ne_zero (h.symm.trans hopValid)
  have h1a : a1.activeU64Add.eval env = 1 → active.eval env = 1 ∧ t.bothU64.eval env = 1 := fun h => by
    have hv : s.opValid.eval env = 1 := by by_contra hn; simp [hn] at hactiveU64Add; exact one_ne_zero (h.symm.trans hactiveU64Add)
    have hbu : t.bothU64.eval env = 1 := by by_contra hn; simp [hn] at hu64AddSel; simp [hu64AddSel] at hactiveU64Add; exact one_ne_zero (h.symm.trans hactiveU64Add)
    exact ⟨hact_of_valid hv, hbu⟩
  have h1s : a1.activeU64SubCmp.eval env = 1 → active.eval env = 1 ∧ t.bothU64.eval env = 1 := fun h => by
    have hv : s.opValid.eval env = 1 := by by_contra hn; simp [hn] at hactiveU64SubCmp; exact one_ne_zero (h.symm.trans hactiveU64SubCmp)
    have hbu : t.bothU64.eval env = 1 := by by_contra hn; simp [hn] at hsubCmpU64; simp [hsubCmpU64] at hactiveU64SubCmp; exact one_ne_zero (h.symm.trans hactiveU64SubCmp)
    exact ⟨hact_of_valid hv, hbu⟩
  have h1m : a1.activeU64Mul.eval env = 1 → active.eval env = 1 ∧ t.bothU64.eval env = 1 := fun h => by
    have hv : s.opValid.eval env = 1 := by by_contra hn; simp [hn] at hactiveU64Mul; exact one_ne_zero (h.symm.trans hactiveU64Mul)
    have hbu : t.bothU64.eval env = 1 := by by_contra hn; simp [hn] at hu64MulSel; simp [hu64MulSel] at hactiveU64Mul; exact one_ne_zero (h.symm.trans hactiveU64Mul)
    exact ⟨hact_of_valid hv, hbu⟩
  have h1d : activeU64DivMod.eval env = 1 → active.eval env = 1 ∧ t.bothU64.eval env = 1 ∧ v2.hash.eval env ≠ 0 := fun h => by
    have hv : s.opValid.eval env = 1 := by by_contra hn; simp [hn] at h3; exact one_ne_zero (h.symm.trans h3)
    have hdm : u64DivModSel.eval env = 1 := by by_contra hn; simp [hn] at h3; exact one_ne_zero (h.symm.trans h3)
    have hbnz : bothU64NonZero.eval env = 1 := by by_contra hn; simp [hn] at h2; exact one_ne_zero (hdm.symm.trans h2)
    have ⟨hbu, hz0⟩ : t.bothU64.eval env = 1 ∧ t.v2HashIsZero.eval env = 0 := by
      by_contra hn; simp [hn] at h1; exact one_ne_zero (hbnz.symm.trans h1)
    refine ⟨hact_of_valid hv, hbu, fun hz => ?_⟩
    simp [hz] at hv2HashIsZero; exact one_ne_zero (hv2HashIsZero.symm.trans hz0)
  have hbu_tags : t.bothU64.eval env = 1 → v1.tag.eval env = Tag.u64 ∧ v2.tag.eval env = Tag.u64 := fun h => by
    have ⟨h1u, h2u⟩ : t.v1IsU64.eval env = 1 ∧ t.v2IsU64.eval env = 1 := by
      by_contra hn; simp [hn] at hbothU64; exact one_ne_zero (h.symm.trans hbothU64)
    exact ⟨by by_contra hn; simp [hn] at hv1IsU64; exact one_ne_zero (h1u.symm.trans hv1IsU64),
           by by_contra hn; simp [hn] at hv2IsU64; exact one_ne_zero (h2u.symm.trans hv2IsU64)⟩
  have hu64_lt : active.eval env = 1 → t.bothU64.eval env = 1 → (v1.hash.eval env).toNat < 2 ^ 64 ∧ (v2.hash.eval env).toNat < 2 ^ 64 := fun ha h =>
    ⟨(hpre.2 ha).1 (hbu_tags h).1, (hpre.2 ha).2 (hbu_tags h).2⟩
  have hsub_lt : active.eval env = 1 → t.bothU64.eval env = 1 → (a1.subA.eval env).toNat < 2 ^ 64 ∧ (a1.subB.eval env).toNat < 2 ^ 64 := fun ha h => by
    obtain ⟨hl1, hl2⟩ := hu64_lt ha h
    split_ifs at hsubAB
    · rw [Prod.mk.injEq] at hsubAB; rw [hsubAB.1, hsubAB.2]; exact ⟨hl2, hl1⟩
    · rw [Prod.mk.injEq] at hsubAB; rw [hsubAB.1, hsubAB.2]; exact ⟨hl1, hl2⟩
  have hadd0 : s.opAdd.eval env = 0 → a1.activeU64Add.eval env = 0 := fun h => by simp [hactiveU64Add, hu64AddSel, h]
  have hsub0 : a1.isSubCmp.eval env = 0 → a1.activeU64SubCmp.eval env = 0 := fun h => by simp [hactiveU64SubCmp, hsubCmpU64, h]
  have hmul0 : s.opMul.eval env = 0 → a1.activeU64Mul.eval env = 0 := fun h => by simp [hactiveU64Mul, hu64MulSel, h]
  have hdiv0 : s.opDiv.eval env + s.opMod.eval env = 0 → activeU64DivMod.eval env = 0 := fun h => by simp [h3, h2, h]
  have hmut : a1.activeU64Add.eval env * a1.activeU64SubCmp.eval env = 0 ∧
      a1.activeU64Add.eval env * a1.activeU64Mul.eval env = 0 ∧
      a1.activeU64Add.eval env * activeU64DivMod.eval env = 0 ∧
      a1.activeU64SubCmp.eval env * a1.activeU64Mul.eval env = 0 ∧
      a1.activeU64SubCmp.eval env * activeU64DivMod.eval env = 0 ∧
      a1.activeU64Mul.eval env * activeU64DivMod.eval env = 0 := by
    by_cases h4 : opPtr.hash.eval env = VestaFp.ofNat 4
    · simp (discharger := decide) only [h4, opCode_eq_false, ite_true, ite_false] at hopAdd hopSub hopMul hopDiv hopMod hopLt hopLe hopGt hopGe
      simp only [hsub0 (by simp only [hisSubCmp, hopSub, hopLt, hopLe, hopGt, hopGe, add_zero]), hmul0 hopMul, hdiv0 (by simp only [hopDiv, hopMod, add_zero]), mul_zero, and_self]
    · by_cases h6 : opPtr.hash.eval env = VestaFp.ofNat 6
      · simp (discharger := decide) only [h6, opCode_eq_false, ite_true, ite_false] at hopAdd hopSub hopMul hopDiv hopMod hopLt hopLe hopGt hopGe
        simp only [hadd0 hopAdd, hsub0 (by simp only [hisSubCmp, hopSub, hopLt, hopLe, hopGt, hopGe, add_zero]), hdiv0 (by simp only [hopDiv, hopMod, add_zero]), mul_zero, zero_mul, and_self]
      · by_cases h78 : opPtr.hash.eval env = VestaFp.ofNat 7 ∨ opPtr.hash.eval env = VestaFp.ofNat 8
        · rcases h78 with h | h <;>
            (simp (discharger := decide) only [h, opCode_eq_false, ite_true, ite_false] at hopAdd hopSub hopMul hopDiv hopMod hopLt hopLe hopGt hopGe
             simp only [hadd0 hopAdd, hsub0 (by simp only [hisSubCmp, hopSub, hopLt, hopLe, hopGt, hopGe, add_zero]), hmul0 hopMul, mul_zero, zero_mul, and_self])
        · push Not at h78
          simp only [h4, h6, h78.1, h78.2, ite_false] at hopAdd hopMul hopDiv hopMod
          simp only [hadd0 hopAdd, hmul0 hopMul, hdiv0 (by simp only [hopDiv, hopMod, add_zero]), mul_zero, zero_mul, and_self]
  have hnb : ∀ {x y : VestaFp}, x * y = 0 → ¬(x = 1 ∧ y = 1) := fun hm ⟨hx, hy⟩ => by
    rw [hx, hy, one_mul] at hm; exact one_ne_zero hm
  refine ⟨isBool_of_eq_ite hactiveU64Add, isBool_of_eq_ite hactiveU64SubCmp, isBool_of_eq_ite hactiveU64Mul,
    isBool_of_eq_ite h3, hnb hmut.1, hnb hmut.2.1, hnb hmut.2.2.1, hnb hmut.2.2.2.1, hnb hmut.2.2.2.2.1, hnb hmut.2.2.2.2.2,
    fun h => let ⟨ha, hbu⟩ := h1a h; hu64_lt ha hbu,
    fun h => let ⟨ha, hbu⟩ := h1s h; hsub_lt ha hbu,
    fun h => let ⟨ha, hbu⟩ := h1m h; hu64_lt ha hbu,
    fun h => let ⟨ha, hbu, hnz⟩ := h1d h; ⟨(hu64_lt ha hbu).1, toNat_pos_of_ne_zero _ hnz, (hu64_lt ha hbu).2⟩⟩

private theorem opCode_cases13 (x : VestaFp) :
    x = VestaFp.ofNat 0 ∨ x = VestaFp.ofNat 1 ∨ x = VestaFp.ofNat 2 ∨ x = VestaFp.ofNat 3 ∨
    x = VestaFp.ofNat 4 ∨ x = VestaFp.ofNat 5 ∨ x = VestaFp.ofNat 6 ∨ x = VestaFp.ofNat 7 ∨
    x = VestaFp.ofNat 8 ∨ x = VestaFp.ofNat 9 ∨ x = VestaFp.ofNat 10 ∨ x = VestaFp.ofNat 11 ∨
    x = VestaFp.ofNat 12 ∨ (x ≠ VestaFp.ofNat 0 ∧ x ≠ VestaFp.ofNat 1 ∧ x ≠ VestaFp.ofNat 2 ∧
      x ≠ VestaFp.ofNat 3 ∧ x ≠ VestaFp.ofNat 4 ∧ x ≠ VestaFp.ofNat 5 ∧ x ≠ VestaFp.ofNat 6 ∧
      x ≠ VestaFp.ofNat 7 ∧ x ≠ VestaFp.ofNat 8 ∧ x ≠ VestaFp.ofNat 9 ∧ x ≠ VestaFp.ofNat 10 ∧
      x ≠ VestaFp.ofNat 11 ∧ x ≠ VestaFp.ofNat 12) := by
  by_cases h0 : x = VestaFp.ofNat 0; · exact Or.inl h0
  by_cases h1 : x = VestaFp.ofNat 1; · exact Or.inr (Or.inl h1)
  by_cases h2 : x = VestaFp.ofNat 2; · exact Or.inr (Or.inr (Or.inl h2))
  by_cases h3 : x = VestaFp.ofNat 3; · exact Or.inr (Or.inr (Or.inr (Or.inl h3)))
  by_cases h4 : x = VestaFp.ofNat 4; · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h4))))
  by_cases h5 : x = VestaFp.ofNat 5; · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h5)))))
  by_cases h6 : x = VestaFp.ofNat 6; · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h6))))))
  by_cases h7 : x = VestaFp.ofNat 7; · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h7)))))))
  by_cases h8 : x = VestaFp.ofNat 8; · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h8))))))))
  by_cases h9 : x = VestaFp.ofNat 9; · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h9)))))))))
  by_cases h10 : x = VestaFp.ofNat 10; · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h10))))))))))
  by_cases h11 : x = VestaFp.ofNat 11; · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h11)))))))))))
  by_cases h12 : x = VestaFp.ofNat 12; · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h12))))))))))))
  exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12⟩))))))))))))

private theorem stepOp2Ptr_post_aux {env : Env VestaFp} {active : Lin VestaFp}
    {opPtr v1 v2 : Ptr (Lin VestaFp)} {s : Op2Sels} {t : Op2Tags} {a1 : Op2Arith1} {a2 : Op2Arith2}
    {addHash subHash mulHash divHash okPerOp isOk : Lin VestaFp} {resVal : Ptr (Lin VestaFp)}
    (hs : s.Eval env active opPtr) (ht : t.Eval env v1 v2 s) (ha1 : a1.Eval env v1 v2 s t) (ha2 : a2.Eval env v1 v2 s t a1)
    (haddH : addHash.eval env = if t.bothNum.eval env = 1 then v1.hash.eval env + v2.hash.eval env else a2.u64Lo.eval env)
    (hsubH : subHash.eval env = if t.bothNum.eval env = 1 then v1.hash.eval env - v2.hash.eval env else a2.u64Lo.eval env)
    (hmulH : mulHash.eval env = if t.bothNum.eval env = 1 then a1.numMulVal.eval env else a2.u64Lo.eval env)
    (hdivH : divHash.eval env = if t.bothNum.eval env = 1 then a2.numDivQ.eval env else a2.u64Lo.eval env)
    (hok : okPerOp.eval env = weightedSum [
      (s.opCons.eval env, 1), (s.opHide.eval env, t.v1IsNum.eval env), (s.opEq.eval env, 1),
      (s.opNumEq.eval env, t.bothNum.eval env + t.bothU64.eval env), (s.opAdd.eval env, t.bothNum.eval env + t.bothU64.eval env),
      (s.opSub.eval env, t.bothNum.eval env + t.bothU64.eval env), (s.opMul.eval env, t.bothNum.eval env + t.bothU64.eval env),
      (s.opDiv.eval env, a2.bothNumNonZero.eval env + a2.bothU64NonZero.eval env), (s.opMod.eval env, a2.bothU64NonZero.eval env),
      (s.opLt.eval env, t.bothU64.eval env), (s.opLe.eval env, t.bothU64.eval env), (s.opGt.eval env, t.bothU64.eval env), (s.opGe.eval env, t.bothU64.eval env)])
    (hisOk : isOk.eval env = if s.isOpTag.eval env = 1 ∧ okPerOp.eval env = 1 then 1 else 0)
    (hres : evalShape (In := Ptr) env resVal = weightedSumPtr [
      (s.opCons.eval env, ⟨Tag.cons, t.consOrHideH.eval env⟩), (s.opHide.eval env, ⟨Tag.comm, t.consOrHideH.eval env⟩),
      (s.opEq.eval env, if t.ptrsEq.eval env = 1 then tPtr else nilPtr), (s.opNumEq.eval env, if t.hashesEq.eval env = 1 then tPtr else nilPtr),
      (s.opAdd.eval env, ⟨t.numOrU64Tag.eval env, addHash.eval env⟩), (s.opSub.eval env, ⟨t.numOrU64Tag.eval env, subHash.eval env⟩),
      (s.opMul.eval env, ⟨t.numOrU64Tag.eval env, mulHash.eval env⟩), (s.opDiv.eval env, ⟨t.numOrU64Tag.eval env, divHash.eval env⟩),
      (s.opMod.eval env, ⟨Tag.u64, a2.u64Hi.eval env⟩), (s.opLt.eval env, if 1 - a2.noBorrow.eval env = 1 then tPtr else nilPtr),
      (s.opLe.eval env, if a2.noBorrow.eval env = 1 then tPtr else nilPtr), (s.opGt.eval env, if 1 - a2.noBorrow.eval env = 1 then tPtr else nilPtr),
      (s.opGe.eval env, if a2.noBorrow.eval env = 1 then tPtr else nilPtr)]) :
    stepOp2PtrPost (active.eval env, evalShape (In := Ptr) env opPtr, evalShape (In := Ptr) env v1, evalShape (In := Ptr) env v2)
      (evalShape (In := Ptr) env resVal, 1 - isOk.eval env) := by
  obtain ⟨hisOpTag, hopValid, hopCons, hopHide, hopEq, hopNumEq, hopAdd, hopSub, hopMul, hopDiv, hopMod, hopLt, hopLe, hopGt, hopGe⟩ := hs
  obtain ⟨hv1IsNum, hv2IsNum, hv1IsU64, hv2IsU64, hbothNum, hbothU64, htagsEq, hhashesEq, hptrsEq, hv2HashIsZero, hnumOrU64Tag, hconsH, hhideH⟩ := ht
  obtain ⟨hu64AddSel, hactiveU64Add, hisSubCmp, hsubCmpU64, hactiveU64SubCmp, hsubAB, hnumMulVal, hu64MulSel, hactiveU64Mul⟩ := ha1
  obtain ⟨hbothNumNonZero, hbothU64NonZero, hnumDivSel, hactiveNumDiv, hnumDivA, hnumDivB, hnumDivQ, hu64DivModSel, hactiveU64DivMod, hnoBorrowB, hu64AddVal, hu64SubLt, hu64MulVal, hu64DivRem⟩ := ha2
  unfold stepOp2PtrPost; dsimp only [evalShape_ptr] at *
  have hbn_iff : t.bothNum.eval env = 1 ↔ v1.tag.eval env = Tag.num ∧ v2.tag.eval env = Tag.num := by
    by_cases h1 : v1.tag.eval env = Tag.num <;> by_cases h2 : v2.tag.eval env = Tag.num <;>
      simp only [hbothNum, hv1IsNum, hv2IsNum, h1, h2, ↓reduceIte, zero_ne_one, and_self, and_false, and_true]
  have hbu_iff : t.bothU64.eval env = 1 ↔ v1.tag.eval env = Tag.u64 ∧ v2.tag.eval env = Tag.u64 := by
    by_cases h1 : v1.tag.eval env = Tag.u64 <;> by_cases h2 : v2.tag.eval env = Tag.u64 <;>
      simp only [hbothU64, hv1IsU64, hv2IsU64, h1, h2, ↓reduceIte, zero_ne_one, and_self, and_false, and_true]
  have hbn_zero : ¬(v1.tag.eval env = Tag.num ∧ v2.tag.eval env = Tag.num) → t.bothNum.eval env = 0 := fun h =>
    (isBool_of_eq_ite hbothNum).resolve_right (fun h1 => h (hbn_iff.mp h1))
  have hbu_zero : ¬(v1.tag.eval env = Tag.u64 ∧ v2.tag.eval env = Tag.u64) → t.bothU64.eval env = 0 := fun h =>
    (isBool_of_eq_ite hbothU64).resolve_right (fun h1 => h (hbu_iff.mp h1))
  have hbnz_iff : a2.bothNumNonZero.eval env = 1 ↔ (v1.tag.eval env = Tag.num ∧ v2.tag.eval env = Tag.num) ∧ v2.hash.eval env ≠ 0 := by
    by_cases hbn : v1.tag.eval env = Tag.num ∧ v2.tag.eval env = Tag.num <;> by_cases hz : v2.hash.eval env = 0
    · simp only [hbothNumNonZero, hv2HashIsZero, hbn_iff.mpr hbn, hz, ↓reduceIte, sub_self, zero_ne_one, and_false, ne_eq, not_true_eq_false]
    · simp only [hbothNumNonZero, hv2HashIsZero, hbn_iff.mpr hbn, hz, ↓reduceIte, sub_zero, and_self, hbn, ne_eq, not_false_eq_true]
    · simp only [hbothNumNonZero, hbn_zero hbn, zero_ne_one, false_and, ↓reduceIte, hbn]
    · simp only [hbothNumNonZero, hbn_zero hbn, zero_ne_one, false_and, ↓reduceIte, hbn]
  have hbunz_iff : a2.bothU64NonZero.eval env = 1 ↔ (v1.tag.eval env = Tag.u64 ∧ v2.tag.eval env = Tag.u64) ∧ v2.hash.eval env ≠ 0 := by
    by_cases hbu : v1.tag.eval env = Tag.u64 ∧ v2.tag.eval env = Tag.u64 <;> by_cases hz : v2.hash.eval env = 0
    · simp only [hbothU64NonZero, hv2HashIsZero, hbu_iff.mpr hbu, hz, ↓reduceIte, sub_self, zero_ne_one, and_false, ne_eq, not_true_eq_false]
    · simp only [hbothU64NonZero, hv2HashIsZero, hbu_iff.mpr hbu, hz, ↓reduceIte, sub_zero, and_self, hbu, ne_eq, not_false_eq_true]
    · simp only [hbothU64NonZero, hbu_zero hbu, zero_ne_one, false_and, ↓reduceIte, hbu]
    · simp only [hbothU64NonZero, hbu_zero hbu, zero_ne_one, false_and, ↓reduceIte, hbu]
  have hbnz_zero : ¬((v1.tag.eval env = Tag.num ∧ v2.tag.eval env = Tag.num) ∧ v2.hash.eval env ≠ 0) → a2.bothNumNonZero.eval env = 0 := fun h =>
    (isBool_of_eq_ite hbothNumNonZero).resolve_right (fun h1 => h (hbnz_iff.mp h1))
  have hbunz_zero : ¬((v1.tag.eval env = Tag.u64 ∧ v2.tag.eval env = Tag.u64) ∧ v2.hash.eval env ≠ 0) → a2.bothU64NonZero.eval env = 0 := fun h =>
    (isBool_of_eq_ite hbothU64NonZero).resolve_right (fun h1 => h (hbunz_iff.mp h1))
  have hnu_disj : ¬((v1.tag.eval env = Tag.num ∧ v2.tag.eval env = Tag.num) ∧ (v1.tag.eval env = Tag.u64 ∧ v2.tag.eval env = Tag.u64)) := by
    rintro ⟨⟨h1, _⟩, ⟨h2, _⟩⟩; exact absurd (h1.symm.trans h2) tag_num_ne_u64
  refine ⟨isBool_one_sub (isBool_of_eq_ite hisOk), fun hact1 => ?_⟩
  by_cases htag : opPtr.tag.eval env = Tag.op
  · simp only [htag, hact1, ne_eq, not_true_eq_false, ↓reduceIte, true_and] at hisOpTag hopValid hisOk ⊢
    simp only [hisOpTag, ↓reduceIte, true_and] at hopValid hisOk
    have hok0_err : okPerOp.eval env = 0 → 1 - isOk.eval env = 1 := fun h => by
      simp only [hisOk, h, zero_ne_one, ↓reduceIte, sub_zero]
    have hok1_err : okPerOp.eval env = 1 → 1 - isOk.eval env = 0 := fun h => by
      simp only [hisOk, h, ↓reduceIte, sub_self]
    rcases opCode_cases13 (opPtr.hash.eval env) with h0 | h1 | h2 | h3 | h4 | h5 | h6 | h7 | h8 | h9 | h10 | h11 | h12 | hother
    · simp (discharger := decide) only [h0, opCode_eq_false, ↓reduceIte] at hopCons hopHide hopEq hopNumEq hopAdd hopSub hopMul hopDiv hopMod hopLt hopLe hopGt hopGe ⊢
      have hok' := ws_at hok ⟨0, by simp⟩ hopCons (fun i hi => by fin_cases i <;> first | exact absurd rfl hi | assumption)
      have hres' := wsp_at hres ⟨0, by simp⟩ hopCons (fun i hi => by fin_cases i <;> first | exact absurd rfl hi | assumption)
      simp only [Fin.getElem_fin, List.getElem_cons_zero] at hok' hres'
      exact ⟨hok1_err hok', by rw [hres', hconsH hopCons]⟩
    · simp (discharger := decide) only [h1, opCode_eq_false, ↓reduceIte] at hopCons hopHide hopEq hopNumEq hopAdd hopSub hopMul hopDiv hopMod hopLt hopLe hopGt hopGe ⊢
      have hok' := ws_at hok ⟨1, by simp⟩ hopHide (fun i hi => by fin_cases i <;> first | exact absurd rfl hi | assumption)
      have hres' := wsp_at hres ⟨1, by simp⟩ hopHide (fun i hi => by fin_cases i <;> first | exact absurd rfl hi | assumption)
      simp only [Fin.getElem_fin, List.getElem_cons_zero, List.getElem_cons_succ] at hok' hres'
      by_cases h1n : v1.tag.eval env = Tag.num
      · simp only [h1n, ↓reduceIte] at hv1IsNum ⊢; exact ⟨hok1_err (hok'.trans hv1IsNum), by rw [hres', hhideH hopCons]⟩
      · simp only [h1n, ↓reduceIte] at hv1IsNum ⊢; exact hok0_err (hok'.trans hv1IsNum)
    · simp (discharger := decide) only [h2, opCode_eq_false, ↓reduceIte] at hopCons hopHide hopEq hopNumEq hopAdd hopSub hopMul hopDiv hopMod hopLt hopLe hopGt hopGe ⊢
      have hok' := ws_at hok ⟨2, by simp⟩ hopEq (fun i hi => by fin_cases i <;> first | exact absurd rfl hi | assumption)
      have hres' := wsp_at hres ⟨2, by simp⟩ hopEq (fun i hi => by fin_cases i <;> first | exact absurd rfl hi | assumption)
      simp only [Fin.getElem_fin, List.getElem_cons_zero, List.getElem_cons_succ] at hok' hres'
      refine ⟨hok1_err hok', ?_⟩
      rw [hres', hptrsEq, htagsEq, hhashesEq]
      by_cases hpeq : (⟨v1.tag.eval env, v1.hash.eval env⟩ : Ptr VestaFp) = ⟨v2.tag.eval env, v2.hash.eval env⟩
      · obtain ⟨ht', hh'⟩ := Ptr.mk.inj hpeq; simp only [ht', hh', ↓reduceIte, and_self]
      · by_cases ht' : v1.tag.eval env = v2.tag.eval env
        · have hh' : v1.hash.eval env ≠ v2.hash.eval env := fun hh => hpeq (by rw [ht', hh])
          simp only [ht', hh', ↓reduceIte, zero_ne_one, and_false, Ptr.mk.injEq]
        · simp only [hpeq, ht', ↓reduceIte, zero_ne_one, false_and]
    · simp (discharger := decide) only [h3, opCode_eq_false, ↓reduceIte] at hopCons hopHide hopEq hopNumEq hopAdd hopSub hopMul hopDiv hopMod hopLt hopLe hopGt hopGe ⊢
      have hok' := ws_at hok ⟨3, by simp⟩ hopNumEq (fun i hi => by fin_cases i <;> first | exact absurd rfl hi | assumption)
      have hres' := wsp_at hres ⟨3, by simp⟩ hopNumEq (fun i hi => by fin_cases i <;> first | exact absurd rfl hi | assumption)
      simp only [Fin.getElem_fin, List.getElem_cons_zero, List.getElem_cons_succ] at hok' hres'
      by_cases hvalid : (v1.tag.eval env = Tag.num ∧ v2.tag.eval env = Tag.num) ∨ (v1.tag.eval env = Tag.u64 ∧ v2.tag.eval env = Tag.u64)
      · simp only [hvalid, ↓reduceIte]
        have hok1 : okPerOp.eval env = 1 := by
          rcases hvalid with h | h
          · rw [hok', hbn_iff.mpr h, hbu_zero (fun hu => hnu_disj ⟨h, hu⟩), add_zero]
          · rw [hok', hbu_iff.mpr h, hbn_zero (fun hn => hnu_disj ⟨hn, h⟩), zero_add]
        refine ⟨hok1_err hok1, ?_⟩
        rw [hres', hhashesEq]
        by_cases hh : v1.hash.eval env = v2.hash.eval env
        · simp only [hh, ↓reduceIte]
        · simp only [hh, ↓reduceIte, zero_ne_one]
      · have ⟨hn1, hn2⟩ := not_or.mp hvalid
        have hok0 : okPerOp.eval env = 0 := by rw [hok', hbn_zero hn1, hbu_zero hn2, add_zero]
        simp only [hvalid, ↓reduceIte]; exact hok0_err hok0
    · simp (discharger := decide) only [h4, opCode_eq_false, ↓reduceIte] at hopCons hopHide hopEq hopNumEq hopAdd hopSub hopMul hopDiv hopMod hopLt hopLe hopGt hopGe ⊢
      have hok' := ws_at hok ⟨4, by simp⟩ hopAdd (fun i hi => by fin_cases i <;> first | exact absurd rfl hi | assumption)
      have hres' := wsp_at hres ⟨4, by simp⟩ hopAdd (fun i hi => by fin_cases i <;> first | exact absurd rfl hi | assumption)
      simp only [Fin.getElem_fin, List.getElem_cons_zero, List.getElem_cons_succ] at hok' hres'
      by_cases hbn : v1.tag.eval env = Tag.num ∧ v2.tag.eval env = Tag.num
      · have h1' := hbn_iff.mpr hbn; have h0' := hbu_zero (fun hu => hnu_disj ⟨hbn, hu⟩)
        simp only [hbn]
        exact ⟨hok1_err (by rw [hok', h1', h0', add_zero]), by rw [hres', hnumOrU64Tag, haddH]; simp only [h1', ↓reduceIte]⟩
      · by_cases hbu : v1.tag.eval env = Tag.u64 ∧ v2.tag.eval env = Tag.u64
        · have h1' := hbu_iff.mpr hbu; have h0' := hbn_zero hbn
          have ha1' : a1.activeU64Add.eval env = 1 := by simp only [hactiveU64Add, hopValid, hu64AddSel, hopAdd, h1', and_self, ↓reduceIte]
          simp only [hbu]
          exact ⟨hok1_err (by rw [hok', h0', h1', zero_add]), by rw [hres', hnumOrU64Tag, haddH]; simp only [h0', zero_ne_one, ↓reduceIte, hu64AddVal ha1']⟩
        · simp only [hbn, hbu, ↓reduceIte]; exact hok0_err (by rw [hok', hbn_zero hbn, hbu_zero hbu, add_zero])
    · simp (discharger := decide) only [h5, opCode_eq_false, ↓reduceIte] at hopCons hopHide hopEq hopNumEq hopAdd hopSub hopMul hopDiv hopMod hopLt hopLe hopGt hopGe ⊢
      have hok' := ws_at hok ⟨5, by simp⟩ hopSub (fun i hi => by fin_cases i <;> first | exact absurd rfl hi | assumption)
      have hres' := wsp_at hres ⟨5, by simp⟩ hopSub (fun i hi => by fin_cases i <;> first | exact absurd rfl hi | assumption)
      simp only [Fin.getElem_fin, List.getElem_cons_zero, List.getElem_cons_succ] at hok' hres'
      by_cases hbn : v1.tag.eval env = Tag.num ∧ v2.tag.eval env = Tag.num
      · have h1' := hbn_iff.mpr hbn; have h0' := hbu_zero (fun hu => hnu_disj ⟨hbn, hu⟩)
        simp only [hbn]
        exact ⟨hok1_err (by rw [hok', h1', h0', add_zero]), by rw [hres', hnumOrU64Tag, hsubH]; simp only [h1', ↓reduceIte]⟩
      · by_cases hbu : v1.tag.eval env = Tag.u64 ∧ v2.tag.eval env = Tag.u64
        · have h1' := hbu_iff.mpr hbu; have h0' := hbn_zero hbn
          have hs1' : a1.activeU64SubCmp.eval env = 1 := by
            simp only [hactiveU64SubCmp, hopValid, hsubCmpU64, hisSubCmp, hopSub, hopLt, hopLe, hopGt, hopGe, h1', add_zero, and_self, ↓reduceIte]
          simp only [hopLe, hopGt, add_zero, zero_ne_one, ↓reduceIte, Prod.mk.injEq] at hsubAB
          have hsub := (hu64SubLt hs1').1; rw [hsubAB.1, hsubAB.2] at hsub
          simp only [hbu]
          exact ⟨hok1_err (by rw [hok', h0', h1', zero_add]), by rw [hres', hnumOrU64Tag, hsubH]; simp only [h0', zero_ne_one, ↓reduceIte, hsub]⟩
        · simp only [hbn, hbu, ↓reduceIte]; exact hok0_err (by rw [hok', hbn_zero hbn, hbu_zero hbu, add_zero])
    · simp (discharger := decide) only [h6, opCode_eq_false, ↓reduceIte] at hopCons hopHide hopEq hopNumEq hopAdd hopSub hopMul hopDiv hopMod hopLt hopLe hopGt hopGe ⊢
      have hok' := ws_at hok ⟨6, by simp⟩ hopMul (fun i hi => by fin_cases i <;> first | exact absurd rfl hi | assumption)
      have hres' := wsp_at hres ⟨6, by simp⟩ hopMul (fun i hi => by fin_cases i <;> first | exact absurd rfl hi | assumption)
      simp only [Fin.getElem_fin, List.getElem_cons_zero, List.getElem_cons_succ] at hok' hres'
      by_cases hbn : v1.tag.eval env = Tag.num ∧ v2.tag.eval env = Tag.num
      · have h1' := hbn_iff.mpr hbn; have h0' := hbu_zero (fun hu => hnu_disj ⟨hbn, hu⟩)
        simp only [hbn]
        exact ⟨hok1_err (by rw [hok', h1', h0', add_zero]), by rw [hres', hnumOrU64Tag, hmulH, hnumMulVal]; simp only [h1', ↓reduceIte]⟩
      · by_cases hbu : v1.tag.eval env = Tag.u64 ∧ v2.tag.eval env = Tag.u64
        · have h1' := hbu_iff.mpr hbu; have h0' := hbn_zero hbn
          have hm1' : a1.activeU64Mul.eval env = 1 := by simp only [hactiveU64Mul, hopValid, hu64MulSel, hopMul, h1', and_self, ↓reduceIte]
          simp only [hbu]
          exact ⟨hok1_err (by rw [hok', h0', h1', zero_add]), by rw [hres', hnumOrU64Tag, hmulH]; simp only [h0', zero_ne_one, ↓reduceIte, hu64MulVal hm1']⟩
        · simp only [hbn, hbu, ↓reduceIte]; exact hok0_err (by rw [hok', hbn_zero hbn, hbu_zero hbu, add_zero])
    · simp (discharger := decide) only [h7, opCode_eq_false, ↓reduceIte] at hopCons hopHide hopEq hopNumEq hopAdd hopSub hopMul hopDiv hopMod hopLt hopLe hopGt hopGe ⊢
      have hok' := ws_at hok ⟨7, by simp⟩ hopDiv (fun i hi => by fin_cases i <;> first | exact absurd rfl hi | assumption)
      have hres' := wsp_at hres ⟨7, by simp⟩ hopDiv (fun i hi => by fin_cases i <;> first | exact absurd rfl hi | assumption)
      simp only [Fin.getElem_fin, List.getElem_cons_zero, List.getElem_cons_succ] at hok' hres'
      by_cases hbn : (v1.tag.eval env = Tag.num ∧ v2.tag.eval env = Tag.num) ∧ v2.hash.eval env ≠ 0
      · have h1' := hbn_iff.mpr hbn.1; have hnz1 := hbnz_iff.mpr hbn; have hunz0 := hbunz_zero (fun hu => hnu_disj ⟨hbn.1, hu.1⟩)
        have hact : a2.activeNumDiv.eval env = 1 := by simp only [hactiveNumDiv, hopValid, hnumDivSel, hopDiv, hnz1, and_self, ↓reduceIte]
        have hq : a2.numDivQ.eval env = v1.hash.eval env / v2.hash.eval env := by
          rw [hact] at hnumDivA hnumDivB; simp only [↓reduceIte] at hnumDivA hnumDivB
          rw [hnumDivQ, hnumDivA, hnumDivB, one_mul]
        simp only [hbn.1, hbn.2]
        exact ⟨hok1_err (by rw [hok', hnz1, hunz0, add_zero]), by rw [hres', hnumOrU64Tag, hdivH]; simp only [h1', ↓reduceIte, hq]⟩
      · by_cases hbu : (v1.tag.eval env = Tag.u64 ∧ v2.tag.eval env = Tag.u64) ∧ v2.hash.eval env ≠ 0
        · have h0' := hbn_zero (fun hn => hnu_disj ⟨hn, hbu.1⟩); have hunz1 := hbunz_iff.mpr hbu; have hnz0 := hbnz_zero hbn
          have hd1 : a2.activeU64DivMod.eval env = 1 := by
            simp only [hactiveU64DivMod, hopValid, hu64DivModSel, hopDiv, hopMod, hunz1, add_zero, and_self, ↓reduceIte]
          simp only [hbu.1, hbu.2]
          exact ⟨hok1_err (by rw [hok', hnz0, hunz1, zero_add]), by rw [hres', hnumOrU64Tag, hdivH]; simp only [h0', zero_ne_one, ↓reduceIte, (hu64DivRem hd1).1]⟩
        · simp only [show ¬(v1.tag.eval env = Tag.num ∧ v2.tag.eval env = Tag.num ∧ v2.hash.eval env ≠ 0) from fun ⟨a, b, c⟩ => hbn ⟨⟨a, b⟩, c⟩,
            show ¬(v1.tag.eval env = Tag.u64 ∧ v2.tag.eval env = Tag.u64 ∧ v2.hash.eval env ≠ 0) from fun ⟨a, b, c⟩ => hbu ⟨⟨a, b⟩, c⟩, ↓reduceIte]
          exact hok0_err (by rw [hok', hbnz_zero hbn, hbunz_zero hbu, add_zero])
    · simp (discharger := decide) only [h8, opCode_eq_false, ↓reduceIte] at hopCons hopHide hopEq hopNumEq hopAdd hopSub hopMul hopDiv hopMod hopLt hopLe hopGt hopGe ⊢
      have hok' := ws_at hok ⟨8, by simp⟩ hopMod (fun i hi => by fin_cases i <;> first | exact absurd rfl hi | assumption)
      have hres' := wsp_at hres ⟨8, by simp⟩ hopMod (fun i hi => by fin_cases i <;> first | exact absurd rfl hi | assumption)
      simp only [Fin.getElem_fin, List.getElem_cons_zero, List.getElem_cons_succ] at hok' hres'
      by_cases hbu : (v1.tag.eval env = Tag.u64 ∧ v2.tag.eval env = Tag.u64) ∧ v2.hash.eval env ≠ 0
      · have hunz1 := hbunz_iff.mpr hbu
        have hd1 : a2.activeU64DivMod.eval env = 1 := by
          simp only [hactiveU64DivMod, hopValid, hu64DivModSel, hopDiv, hopMod, hunz1, zero_add, and_self, ↓reduceIte]
        simp only [hbu.1, hbu.2]
        exact ⟨hok1_err (hok'.trans hunz1), by rw [hres', (hu64DivRem hd1).2]⟩
      · simp only [show ¬(v1.tag.eval env = Tag.u64 ∧ v2.tag.eval env = Tag.u64 ∧ v2.hash.eval env ≠ 0) from fun ⟨a, b, c⟩ => hbu ⟨⟨a, b⟩, c⟩, ↓reduceIte]
        exact hok0_err (hok'.trans (hbunz_zero hbu))
    · simp (discharger := decide) only [h9, opCode_eq_false, ↓reduceIte] at hopCons hopHide hopEq hopNumEq hopAdd hopSub hopMul hopDiv hopMod hopLt hopLe hopGt hopGe ⊢
      have hok' := ws_at hok ⟨9, by simp⟩ hopLt (fun i hi => by fin_cases i <;> first | exact absurd rfl hi | assumption)
      have hres' := wsp_at hres ⟨9, by simp⟩ hopLt (fun i hi => by fin_cases i <;> first | exact absurd rfl hi | assumption)
      simp only [Fin.getElem_fin, List.getElem_cons_zero, List.getElem_cons_succ] at hok' hres'
      by_cases hbu : v1.tag.eval env = Tag.u64 ∧ v2.tag.eval env = Tag.u64
      · have h1' := hbu_iff.mpr hbu; simp only [hbu]
        have hs1' : a1.activeU64SubCmp.eval env = 1 := by
          simp only [hactiveU64SubCmp, hopValid, hsubCmpU64, hisSubCmp, hopSub, hopLt, hopLe, hopGt, hopGe, h1', add_zero, zero_add, and_self, ↓reduceIte]
        simp only [hopLe, hopGt, add_zero, zero_ne_one, ↓reduceIte, Prod.mk.injEq] at hsubAB
        have hlt := (hu64SubLt hs1').2; rw [hsubAB.1, hsubAB.2] at hlt
        refine ⟨hok1_err (hok'.trans h1'), ?_⟩
        rw [hres', hlt]
        by_cases hc : (v1.hash.eval env).toNat < (v2.hash.eval env).toNat
        · have hge : ¬((v2.hash.eval env).toNat ≤ (v1.hash.eval env).toNat) := by omega
          simp only [hc, hge, ↓reduceIte, sub_zero]
        · have hge : (v2.hash.eval env).toNat ≤ (v1.hash.eval env).toNat := by omega
          simp only [hc, hge, ↓reduceIte, sub_self, zero_ne_one]
      · simp only [hbu, ↓reduceIte]; exact hok0_err (hok'.trans (hbu_zero hbu))
    · simp (discharger := decide) only [h10, opCode_eq_false, ↓reduceIte] at hopCons hopHide hopEq hopNumEq hopAdd hopSub hopMul hopDiv hopMod hopLt hopLe hopGt hopGe ⊢
      have hok' := ws_at hok ⟨10, by simp⟩ hopLe (fun i hi => by fin_cases i <;> first | exact absurd rfl hi | assumption)
      have hres' := wsp_at hres ⟨10, by simp⟩ hopLe (fun i hi => by fin_cases i <;> first | exact absurd rfl hi | assumption)
      simp only [Fin.getElem_fin, List.getElem_cons_zero, List.getElem_cons_succ] at hok' hres'
      by_cases hbu : v1.tag.eval env = Tag.u64 ∧ v2.tag.eval env = Tag.u64
      · have h1' := hbu_iff.mpr hbu; simp only [hbu]
        have hs1' : a1.activeU64SubCmp.eval env = 1 := by
          simp only [hactiveU64SubCmp, hopValid, hsubCmpU64, hisSubCmp, hopSub, hopLt, hopLe, hopGt, hopGe, h1', add_zero, zero_add, and_self, ↓reduceIte]
        simp only [hopLe, hopGt, add_zero, ↓reduceIte, Prod.mk.injEq] at hsubAB
        have hlt := (hu64SubLt hs1').2; rw [hsubAB.1, hsubAB.2] at hlt
        refine ⟨hok1_err (hok'.trans h1'), ?_⟩
        rw [hres', hlt]
        by_cases hc : (v1.hash.eval env).toNat ≤ (v2.hash.eval env).toNat
        · simp only [hc, ↓reduceIte]
        · simp only [hc, ↓reduceIte, zero_ne_one]
      · simp only [hbu, ↓reduceIte]; exact hok0_err (hok'.trans (hbu_zero hbu))
    · simp (discharger := decide) only [h11, opCode_eq_false, ↓reduceIte] at hopCons hopHide hopEq hopNumEq hopAdd hopSub hopMul hopDiv hopMod hopLt hopLe hopGt hopGe ⊢
      have hok' := ws_at hok ⟨11, by simp⟩ hopGt (fun i hi => by fin_cases i <;> first | exact absurd rfl hi | assumption)
      have hres' := wsp_at hres ⟨11, by simp⟩ hopGt (fun i hi => by fin_cases i <;> first | exact absurd rfl hi | assumption)
      simp only [Fin.getElem_fin, List.getElem_cons_zero, List.getElem_cons_succ] at hok' hres'
      by_cases hbu : v1.tag.eval env = Tag.u64 ∧ v2.tag.eval env = Tag.u64
      · have h1' := hbu_iff.mpr hbu; simp only [hbu]
        have hs1' : a1.activeU64SubCmp.eval env = 1 := by
          simp only [hactiveU64SubCmp, hopValid, hsubCmpU64, hisSubCmp, hopSub, hopLt, hopLe, hopGt, hopGe, h1', add_zero, zero_add, and_self, ↓reduceIte]
        simp only [hopLe, hopGt, zero_add, ↓reduceIte, Prod.mk.injEq] at hsubAB
        have hlt := (hu64SubLt hs1').2; rw [hsubAB.1, hsubAB.2] at hlt
        refine ⟨hok1_err (hok'.trans h1'), ?_⟩
        rw [hres', hlt]
        by_cases hc : (v2.hash.eval env).toNat < (v1.hash.eval env).toNat
        · have hge : ¬((v1.hash.eval env).toNat ≤ (v2.hash.eval env).toNat) := by omega
          simp only [hc, hge, ↓reduceIte, sub_zero]
        · have hge : (v1.hash.eval env).toNat ≤ (v2.hash.eval env).toNat := by omega
          simp only [hc, hge, ↓reduceIte, sub_self, zero_ne_one]
      · simp only [hbu, ↓reduceIte]; exact hok0_err (hok'.trans (hbu_zero hbu))
    · simp (discharger := decide) only [h12, opCode_eq_false, ↓reduceIte] at hopCons hopHide hopEq hopNumEq hopAdd hopSub hopMul hopDiv hopMod hopLt hopLe hopGt hopGe ⊢
      have hok' := ws_at hok ⟨12, by simp⟩ hopGe (fun i hi => by fin_cases i <;> first | exact absurd rfl hi | assumption)
      have hres' := wsp_at hres ⟨12, by simp⟩ hopGe (fun i hi => by fin_cases i <;> first | exact absurd rfl hi | assumption)
      simp only [Fin.getElem_fin, List.getElem_cons_zero, List.getElem_cons_succ] at hok' hres'
      by_cases hbu : v1.tag.eval env = Tag.u64 ∧ v2.tag.eval env = Tag.u64
      · have h1' := hbu_iff.mpr hbu; simp only [hbu]
        have hs1' : a1.activeU64SubCmp.eval env = 1 := by
          simp only [hactiveU64SubCmp, hopValid, hsubCmpU64, hisSubCmp, hopSub, hopLt, hopLe, hopGt, hopGe, h1', add_zero, zero_add, and_self, ↓reduceIte]
        simp only [hopLe, hopGt, add_zero, zero_ne_one, ↓reduceIte, Prod.mk.injEq] at hsubAB
        have hlt := (hu64SubLt hs1').2; rw [hsubAB.1, hsubAB.2] at hlt
        refine ⟨hok1_err (hok'.trans h1'), ?_⟩
        rw [hres', hlt]
        by_cases hc : (v2.hash.eval env).toNat ≤ (v1.hash.eval env).toNat
        · simp only [hc, ↓reduceIte]
        · simp only [hc, ↓reduceIte, zero_ne_one]
      · simp only [hbu, ↓reduceIte]; exact hok0_err (hok'.trans (hbu_zero hbu))
    · obtain ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12⟩ := hother
      simp only [h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, ↓reduceIte] at hopCons hopHide hopEq hopNumEq hopAdd hopSub hopMul hopDiv hopMod hopLt hopLe hopGt hopGe ⊢
      have hok0 : okPerOp.eval env = 0 :=
        hok.trans (weightedSum_of_allZero _ (by simp only [List.mem_cons, List.not_mem_nil, or_false]; rintro p (rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl) <;> assumption))
      exact hok0_err hok0
  · simp only [htag, ne_eq, not_false_eq_true, ↓reduceIte] at hisOpTag ⊢
    simp only [hisOk, hisOpTag, zero_ne_one, false_and, ↓reduceIte, sub_zero]
private theorem stepOp2Tail_vmTriple (active : Lin VestaFp) (opPtr v1 v2 : Ptr (Lin VestaFp))
    (s : Op2Sels) (t : Op2Tags) (a1 : Op2Arith1) (a2 : Op2Arith2)
    (post : (Ptr (Lin VestaFp) × Lin VestaFp) → VMMode H → Nat → Prop) (eposts : Std.WP.EStackEnd) :
    Std.WP.Triple (stepOp2Tail (H := H) v1 v2 s t a1 a2)
      (fun mode n =>
        (match mode with
          | .sound env _ | .complete _ env => s.Eval env active opPtr ∧ t.Eval env v1 v2 s ∧ a1.Eval env v1 v2 s t ∧ a2.Eval env v1 v2 s t a1
          | .causal b' => AllWires.all (T := Ptr) (Lin.wfBelow b' n) v1 ∧ AllWires.all (T := Ptr) (Lin.wfBelow b' n) v2 ∧ s.Wf b' n ∧ t.Wf b' n ∧ a1.Wf b' n ∧ a2.Wf b' n) ∧
        ∀ out k, n ≤ k → (match mode with
          | .sound env _ | .complete _ env => stepOp2PtrPost (active.eval env, evalShape (In := Ptr) env opPtr, evalShape (In := Ptr) env v1, evalShape (In := Ptr) env v2) (evalShape (In := Both Ptr Single) env out)
          | .causal b' => AllWires.all (T := Both Ptr Single) (Lin.wfBelow b' k) out) → post out mode k)
      post eposts := by
  unfold stepOp2Tail
  sym =>
    vcgen
    all_goals tactic =>
      split_vmmode
      all_goals
        first
        | done | exact ⟨trivial, trivial⟩
        | (have hW := ‹((Lin.wfBelow _ _ v1.tag ∧ Lin.wfBelow _ _ v1.hash) ∧ (Lin.wfBelow _ _ v2.tag ∧ Lin.wfBelow _ _ v2.hash) ∧ s.Wf _ _ ∧ t.Wf _ _ ∧ a1.Wf _ _ ∧ a2.Wf _ _) ∧ _›
           obtain ⟨⟨⟨_, _⟩, ⟨_, _⟩, hsW, htW, ha1W, ha2W⟩, hcont⟩ := hW
           obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _⟩ := hsW
           obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _⟩ := htW
           obtain ⟨_, _, _, _, _, _, _, _, _, _⟩ := ha1W
           obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _⟩ := ha2W
           (try dsimp only [bothNumOrU64, consRes, hideRes, eqRes, numEqRes,
             addRes, subRes, ltRes, leRes, gtRes, geRes, mulRes, divOk, divRes, modRes] at *)
           first
           | (intro q hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
              rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
                (refine ⟨?_, ?_⟩ <;> first | solve_wfBelow_atom | exact allWires_boolPtrLin_wfBelow (by solve_wfBelow_atom)))
           | (apply hcont _ _ (by omega)
              obtain ⟨_, _⟩ := ‹Lin.wfBelow _ _ resVal.tag ∧ Lin.wfBelow _ _ resVal.hash›
              solve_wfBelow_atom)
           | solve_wfBelow_atom)
        | (have hT := ‹(s.Eval _ active opPtr ∧ t.Eval _ v1 v2 s ∧ a1.Eval _ v1 v2 s t ∧ a2.Eval _ v1 v2 s t a1) ∧ _›
           obtain ⟨⟨hs, ht, ha1, ha2⟩, hcont⟩ := hT
           have hisOpTagB := isBool_of_eq_ite hs.1
           have hbothNumB := isBool_of_eq_ite ht.2.2.2.2.1
           first
           | exact hbothNumB
           | ((first | refine ⟨hisOpTagB, ?_⟩ | refine ⟨⟨hisOpTagB, ?_⟩, trivial⟩)
              rw [‹Lin.eval _ okPerOp = weightedSum _›]
              obtain ⟨_, _, h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12⟩ := hs
              obtain ⟨hv1n, _, hv1u, _, hbn, hbu, _⟩ := ht
              obtain ⟨hbnz, hbunz, _⟩ := ha2
              simp only [List.map_cons, List.map_nil, bothNumOrU64, divOk, Lin.eval_add, Lin.eval_one,
                h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12]
              have hnd : ([VestaFp.ofNat 0, VestaFp.ofNat 1, VestaFp.ofNat 2, VestaFp.ofNat 3, VestaFp.ofNat 4,
                  VestaFp.ofNat 5, VestaFp.ofNat 6, VestaFp.ofNat 7, VestaFp.ofNat 8, VestaFp.ofNat 9,
                  VestaFp.ofNat 10, VestaFp.ofNat 11, VestaFp.ofNat 12]).Nodup := by
                simp (discharger := decide) only [List.nodup_cons, List.nodup_nil, List.mem_cons, List.not_mem_nil, or_false, opCode_eq_false, not_false_eq_true, and_self]
              exact isBool_weightedSum_nodup [(VestaFp.ofNat 0, _), (VestaFp.ofNat 1, _), (VestaFp.ofNat 2, _),
                (VestaFp.ofNat 3, _), (VestaFp.ofNat 4, _), (VestaFp.ofNat 5, _), (VestaFp.ofNat 6, _),
                (VestaFp.ofNat 7, _), (VestaFp.ofNat 8, _), (VestaFp.ofNat 9, _), (VestaFp.ofNat 10, _),
                (VestaFp.ofNat 11, _), (VestaFp.ofNat 12, _)] hnd
                (by have hdisjNU : ¬(t.bothNum.eval ‹Env VestaFp› = 1 ∧ t.bothU64.eval ‹Env VestaFp› = 1) := by
                      rintro ⟨h1', h2'⟩
                      have hn1 : t.v1IsNum.eval _ = 1 := (eq_of_ite_one hbn h1').1
                      have hu1 : t.v1IsU64.eval _ = 1 := (eq_of_ite_one hbu h2').1
                      exact tag_num_ne_u64 ((eq_of_ite_one hv1n hn1).symm.trans (eq_of_ite_one hv1u hu1))
                    have hdisjNZ : ¬(a2.bothNumNonZero.eval ‹Env VestaFp› = 1 ∧ a2.bothU64NonZero.eval ‹Env VestaFp› = 1) := by
                      rintro ⟨h1', h2'⟩
                      exact hdisjNU ⟨(eq_of_ite_one hbnz h1').1, (eq_of_ite_one hbunz h2').1⟩
                    have hNU := isBool_add_of_not_both (isBool_of_eq_ite hbn) (isBool_of_eq_ite hbu) hdisjNU
                    have hNZ := isBool_add_of_not_both (isBool_of_eq_ite hbnz) (isBool_of_eq_ite hbunz) hdisjNZ
                    intro p hp; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
                    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
                    · exact IsBool.one
                    · exact isBool_of_eq_ite hv1n
                    · exact IsBool.one
                    · exact hNU
                    · exact hNU
                    · exact hNU
                    · exact hNU
                    · exact hNZ
                    · exact isBool_of_eq_ite hbunz
                    · exact isBool_of_eq_ite hbu
                    · exact isBool_of_eq_ite hbu
                    · exact isBool_of_eq_ite hbu
                    · exact isBool_of_eq_ite hbu))
           | (have haddH := ‹Lin.eval _ addHash = _›; have hsubH := ‹Lin.eval _ subHash = _›
              have hmulH := ‹Lin.eval _ mulHash = _›; have hdivH := ‹Lin.eval _ divHash = _›
              have hok := ‹Lin.eval _ okPerOp = weightedSum _›; have hisOk := ‹Lin.eval _ isOk = _›
              have hres := ‹evalShape (In := Ptr) _ resVal = weightedSumPtr _›
              simp only [Lin.eval_add] at haddH; simp only [Lin.eval_sub] at hsubH
              simp only [List.map_cons, List.map_nil, bothNumOrU64, divOk, Lin.eval_add, Lin.eval_one] at hok
              have hptrsEqB := isBool_of_eq_ite ht.2.2.2.2.2.2.2.2.1
              have hhashesEqB := isBool_of_eq_ite ht.2.2.2.2.2.2.2.1
              have hnoBorrowB := ha2.2.2.2.2.2.2.2.2.2.1
              simp only [List.map_cons, List.map_nil, consRes, hideRes, eqRes, numEqRes, addRes, subRes,
                ltRes, leRes, gtRes, geRes, mulRes, divRes, modRes,
                eval_boolPtrLin_fields hptrsEqB, eval_boolPtrLin_fields hhashesEqB,
                eval_boolPtrLin_fields (isBool_one_sub_lin hnoBorrowB), eval_boolPtrLin_fields hnoBorrowB,
                Lin.eval_sub, Lin.eval_one, evalShape_ptr, Lin.eval_const] at hres
              apply hcont _ _ (by omega)
              simpa [evalShape_both, evalShape_single, Lin.eval_sub, Lin.eval_one] using
                stepOp2Ptr_post_aux hs ht ha1 ha2 haddH hsubH hmulH hdivH hok hisOk hres))

private theorem stepOp2Arith2_vmTriple (active : Lin VestaFp) (opPtr v1 v2 : Ptr (Lin VestaFp))
    (s : Op2Sels) (t : Op2Tags) (a1 : Op2Arith1)
    (post : (Ptr (Lin VestaFp) × Lin VestaFp) → VMMode H → Nat → Prop) (eposts : Std.WP.EStackEnd) :
    Std.WP.Triple (stepOp2Arith2 (H := H) v1 v2 s t a1)
      (fun mode n =>
        (match mode with
          | .sound env _ | .complete _ env => stepOp2PtrPre (active.eval env, evalShape (In := Ptr) env opPtr, evalShape (In := Ptr) env v1, evalShape (In := Ptr) env v2) ∧ s.Eval env active opPtr ∧ t.Eval env v1 v2 s ∧ a1.Eval env v1 v2 s t
          | .causal b' => AllWires.all (T := Ptr) (Lin.wfBelow b' n) v1 ∧ AllWires.all (T := Ptr) (Lin.wfBelow b' n) v2 ∧ s.Wf b' n ∧ t.Wf b' n ∧ a1.Wf b' n) ∧
        ∀ out k, n ≤ k → (match mode with
          | .sound env _ | .complete _ env => stepOp2PtrPost (active.eval env, evalShape (In := Ptr) env opPtr, evalShape (In := Ptr) env v1, evalShape (In := Ptr) env v2) (evalShape (In := Both Ptr Single) env out)
          | .causal b' => AllWires.all (T := Both Ptr Single) (Lin.wfBelow b' k) out) → post out mode k)
      post eposts := by
  unfold stepOp2Arith2
  sym =>
    vcgen [stepOp2Tail_vmTriple active opPtr v1 v2 s t a1]
    all_goals tactic =>
      split_vmmode
      all_goals
        first
        | done
        | (have hA := ‹_ ∧ ∀ out k, _ → _ → post out _ k›; apply hA.2 _ _ (by omega); assumption)
        | (have hW := ‹((Lin.wfBelow _ _ v1.tag ∧ Lin.wfBelow _ _ v1.hash) ∧ (Lin.wfBelow _ _ v2.tag ∧ Lin.wfBelow _ _ v2.hash) ∧ s.Wf _ _ ∧ t.Wf _ _ ∧ a1.Wf _ _) ∧ _›
           obtain ⟨hWf, _⟩ := hW
           dsimp only [Op2Sels.Wf, Op2Tags.Wf, Op2Arith1.Wf, Op2Arith2.Wf] at *
           (try dsimp only [v2HashNonZero] at *)
           destruct_wf; solve_wfBelow_atom)
        | (dsimp only [v2HashNonZero] at *
           have hT := ‹(stepOp2PtrPre _ ∧ s.Eval _ active opPtr ∧ t.Eval _ v1 v2 s ∧ a1.Eval _ v1 v2 s t) ∧ _›
           obtain ⟨⟨hpre, hs, ht, ha1⟩, _⟩ := hT
           have hopValidB := isBool_of_eq_ite hs.2.1
           have hopDivB := isBool_of_eq_ite hs.2.2.2.2.2.2.2.2.2.1
           have hopDivModB : IsBool ((s.opDiv + s.opMod).eval ‹Env VestaFp›) := by
             rw [Lin.eval_add]; exact isBool_add_ite_ne (op1_ne 7 8 (by decide) (by decide) (by decide)) hs.2.2.2.2.2.2.2.2.2.1 hs.2.2.2.2.2.2.2.2.2.2.1
           have hbothNumB := isBool_of_eq_ite ht.2.2.2.2.1
           have hbothU64B := isBool_of_eq_ite ht.2.2.2.2.2.1
           have hv2NZ_B := isBool_one_sub_lin (isBool_of_eq_ite ht.2.2.2.2.2.2.2.2.2.1)
           first
           | exact ⟨hbothNumB, hv2NZ_B⟩ | exact ⟨⟨hbothNumB, hv2NZ_B⟩, trivial⟩
           | exact ⟨hbothU64B, hv2NZ_B⟩ | exact ⟨⟨hbothU64B, hv2NZ_B⟩, trivial⟩
           | (have hB := isBool_of_eq_ite ‹Lin.eval _ bothNumNonZero = _›; first | exact ⟨hopDivB, hB⟩ | exact ⟨⟨hopDivB, hB⟩, trivial⟩)
           | (have hB := isBool_of_eq_ite ‹Lin.eval _ numDivSel = _›; first | exact ⟨hopValidB, hB⟩ | exact ⟨⟨hopValidB, hB⟩, trivial⟩)
           | exact isBool_of_eq_ite ‹Lin.eval _ activeNumDiv = _›
           | (have hBNe : numDivB.eval ‹Env VestaFp› ≠ 0 :=
                numDivB_ne_zero ht.2.2.2.2.2.2.2.2.2.1
                  (by simpa only [Lin.eval_sub, Lin.eval_one] using ‹Lin.eval _ bothNumNonZero = _›)
                  ‹Lin.eval _ numDivSel = _› ‹Lin.eval _ activeNumDiv = _›
                  (by simpa only [Lin.eval_one] using ‹Lin.eval _ numDivB = _›)
              first | exact hBNe | exact ⟨hBNe, trivial⟩)
           | (have hB := isBool_of_eq_ite ‹Lin.eval _ bothU64NonZero = _›; first | exact ⟨hopDivModB, hB⟩ | exact ⟨⟨hopDivModB, hB⟩, trivial⟩)
           | (have hB := isBool_of_eq_ite ‹Lin.eval _ u64DivModSel = _›; first | exact ⟨hopValidB, hB⟩ | exact ⟨⟨hopValidB, hB⟩, trivial⟩)
           | (have hP := u64ArithPool_pre_of_op2 (H := H) hpre hs ht ha1
                ‹Lin.eval _ bothU64NonZero = _› ‹Lin.eval _ u64DivModSel = _› ‹Lin.eval _ activeU64DivMod = _›
              first | exact hP | exact ⟨hP, trivial⟩)
           | (have hPool := ‹(u64ArithPoolSpec (F := VestaFp) (H := H)).post _ _›
              simp only [u64ArithPoolSpec, vestaFp_toNat_eq] at hPool
              obtain ⟨hnoBorrowB, hu64AddVal, hu64SubLt, hu64MulVal, hu64DivRem⟩ := hPool
              exact ⟨hs, ht, ha1,
                ⟨by simpa only [Lin.eval_sub, Lin.eval_one] using ‹Lin.eval _ bothNumNonZero = _›,
                 by simpa only [Lin.eval_sub, Lin.eval_one] using ‹Lin.eval _ bothU64NonZero = _›,
                 ‹Lin.eval _ numDivSel = _›, ‹Lin.eval _ activeNumDiv = _›, ‹Lin.eval _ numDivA = _›,
                 by simpa only [Lin.eval_one] using ‹Lin.eval _ numDivB = _›, ‹Lin.eval _ numDivQ = _›,
                 by simpa only [Lin.eval_add] using ‹Lin.eval _ u64DivModSel = _›, ‹Lin.eval _ activeU64DivMod = _›,
                 hnoBorrowB, hu64AddVal, hu64SubLt, hu64MulVal, hu64DivRem⟩⟩))

private theorem stepOp2Arith1_vmTriple (active : Lin VestaFp) (opPtr v1 v2 : Ptr (Lin VestaFp))
    (s : Op2Sels) (t : Op2Tags)
    (post : (Ptr (Lin VestaFp) × Lin VestaFp) → VMMode H → Nat → Prop) (eposts : Std.WP.EStackEnd) :
    Std.WP.Triple (stepOp2Arith1 (H := H) v1 v2 s t)
      (fun mode n =>
        (match mode with
          | .sound env _ | .complete _ env => stepOp2PtrPre (active.eval env, evalShape (In := Ptr) env opPtr, evalShape (In := Ptr) env v1, evalShape (In := Ptr) env v2) ∧ s.Eval env active opPtr ∧ t.Eval env v1 v2 s
          | .causal b' => AllWires.all (T := Ptr) (Lin.wfBelow b' n) v1 ∧ AllWires.all (T := Ptr) (Lin.wfBelow b' n) v2 ∧ s.Wf b' n ∧ t.Wf b' n) ∧
        ∀ out k, n ≤ k → (match mode with
          | .sound env _ | .complete _ env => stepOp2PtrPost (active.eval env, evalShape (In := Ptr) env opPtr, evalShape (In := Ptr) env v1, evalShape (In := Ptr) env v2) (evalShape (In := Both Ptr Single) env out)
          | .causal b' => AllWires.all (T := Both Ptr Single) (Lin.wfBelow b' k) out) → post out mode k)
      post eposts := by
  unfold stepOp2Arith1
  sym =>
    vcgen [stepOp2Arith2_vmTriple active opPtr v1 v2 s t]
    all_goals tactic =>
      split_vmmode
      all_goals
        first
        | done
        | (have hA := ‹_ ∧ ∀ out k, _ → _ → post out _ k›; apply hA.2 _ _ (by omega); assumption)
        | (have hW := ‹((Lin.wfBelow _ _ v1.tag ∧ Lin.wfBelow _ _ v1.hash) ∧ (Lin.wfBelow _ _ v2.tag ∧ Lin.wfBelow _ _ v2.hash) ∧ s.Wf _ _ ∧ t.Wf _ _) ∧ _›
           obtain ⟨hWf, _⟩ := hW
           dsimp only [Op2Sels.Wf, Op2Tags.Wf, Op2Arith1.Wf] at *
           (try dsimp only [swapAB] at *)
           destruct_wf; solve_wfBelow_atom)
        | ((try dsimp only [swapAB] at *)
           have hT := ‹(stepOp2PtrPre _ ∧ s.Eval _ active opPtr ∧ t.Eval _ v1 v2 s) ∧ _›
           obtain ⟨⟨hpre, hs, ht⟩, _⟩ := hT
           have hopValidB := isBool_of_eq_ite hs.2.1
           have hopAddB := isBool_of_eq_ite hs.2.2.2.2.2.2.1
           have hopMulB := isBool_of_eq_ite hs.2.2.2.2.2.2.2.2.1
           have hbothU64B := isBool_of_eq_ite ht.2.2.2.2.2.1
           have hswapB : IsBool ((s.opLe + s.opGt).eval ‹Env VestaFp›) := by
             rw [Lin.eval_add]; exact isBool_add_ite_ne (op1_ne 10 11 (by decide) (by decide) (by decide)) hs.2.2.2.2.2.2.2.2.2.2.2.2.1 hs.2.2.2.2.2.2.2.2.2.2.2.2.2.1
           first
           | exact ⟨hopAddB, hbothU64B⟩ | exact ⟨⟨hopAddB, hbothU64B⟩, trivial⟩
           | exact hswapB | exact ⟨hswapB, trivial⟩
           | exact ⟨hopMulB, hbothU64B⟩ | exact ⟨⟨hopMulB, hbothU64B⟩, trivial⟩
           | (have hB := isBool_of_eq_ite ‹Lin.eval _ u64AddSel = _›; first | exact ⟨hopValidB, hB⟩ | exact ⟨⟨hopValidB, hB⟩, trivial⟩)
           | (have hB : IsBool (isSubCmp.eval ‹Env VestaFp›) := by
                have his := ‹Lin.eval _ isSubCmp = _›; simp only [Lin.eval_add] at his; rw [his]
                have hnd5 : ([VestaFp.ofNat 5, VestaFp.ofNat 9, VestaFp.ofNat 10, VestaFp.ofNat 11, VestaFp.ofNat 12]).Nodup := by
                  simp (discharger := decide) only [List.nodup_cons, List.nodup_nil, List.mem_cons, List.not_mem_nil, or_false, opCode_eq_false, not_false_eq_true, and_self]
                exact isBool_add_ite5_ne hnd5 hs.2.2.2.2.2.2.2.1 hs.2.2.2.2.2.2.2.2.2.2.2.1
                  hs.2.2.2.2.2.2.2.2.2.2.2.2.1 hs.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2
              first | exact ⟨hB, hbothU64B⟩ | exact ⟨⟨hB, hbothU64B⟩, trivial⟩)
           | (have hB := isBool_of_eq_ite ‹Lin.eval _ subCmpU64 = _›; first | exact ⟨hopValidB, hB⟩ | exact ⟨⟨hopValidB, hB⟩, trivial⟩)
           | (have hB := isBool_of_eq_ite ‹Lin.eval _ u64MulSel = _›; first | exact ⟨hopValidB, hB⟩ | exact ⟨⟨hopValidB, hB⟩, trivial⟩)
           | exact ⟨hpre, hs, ht,
               ⟨‹Lin.eval _ u64AddSel = _›, ‹Lin.eval _ activeU64Add = _›,
                by simpa [Lin.eval_add] using ‹Lin.eval _ isSubCmp = _›,
                ‹Lin.eval _ subCmpU64 = _›, ‹Lin.eval _ activeU64SubCmp = _›,
                by simpa [Lin.eval_add] using ‹(Lin.eval _ _, Lin.eval _ _) = _›,
                ‹Lin.eval _ numMulVal = _›, ‹Lin.eval _ u64MulSel = _›, ‹Lin.eval _ activeU64Mul = _›⟩⟩)

private theorem stepOp2Tags_vmTriple (active : Lin VestaFp) (opPtr v1 v2 : Ptr (Lin VestaFp)) (s : Op2Sels)
    (post : (Ptr (Lin VestaFp) × Lin VestaFp) → VMMode H → Nat → Prop) (eposts : Std.WP.EStackEnd) :
    Std.WP.Triple (stepOp2Tags (H := H) v1 v2 s)
      (fun mode n =>
        (match mode with
          | .sound env _ | .complete _ env => stepOp2PtrPre (active.eval env, evalShape (In := Ptr) env opPtr, evalShape (In := Ptr) env v1, evalShape (In := Ptr) env v2) ∧ s.Eval env active opPtr
          | .causal b' => AllWires.all (T := Ptr) (Lin.wfBelow b' n) v1 ∧ AllWires.all (T := Ptr) (Lin.wfBelow b' n) v2 ∧ s.Wf b' n) ∧
        ∀ out k, n ≤ k → (match mode with
          | .sound env _ | .complete _ env => stepOp2PtrPost (active.eval env, evalShape (In := Ptr) env opPtr, evalShape (In := Ptr) env v1, evalShape (In := Ptr) env v2) (evalShape (In := Both Ptr Single) env out)
          | .causal b' => AllWires.all (T := Both Ptr Single) (Lin.wfBelow b' k) out) → post out mode k)
      post eposts := by
  unfold stepOp2Tags
  sym =>
    vcgen [stepOp2Arith1_vmTriple active opPtr v1 v2 s]
    all_goals tactic =>
      split_vmmode
      all_goals
        first
        | done | exact ⟨trivial, trivial⟩
        | (have hA := ‹_ ∧ ∀ out k, _ → _ → post out _ k›; apply hA.2 _ _ (by omega); assumption)
        | (have hW := ‹((Lin.wfBelow _ _ v1.tag ∧ Lin.wfBelow _ _ v1.hash) ∧ (Lin.wfBelow _ _ v2.tag ∧ Lin.wfBelow _ _ v2.hash) ∧ s.Wf _ _) ∧ _›
           obtain ⟨hWf, _⟩ := hW
           dsimp only [Op2Sels.Wf, Op2Tags.Wf] at *
           destruct_wf; solve_wfBelow_atom)
        | (have hT := ‹(stepOp2PtrPre _ ∧ s.Eval _ active opPtr) ∧ _›
           obtain ⟨⟨hpre, hs⟩, _⟩ := hT
           have hopConsB := isBool_of_eq_ite hs.2.2.1
           first
           | exact hopConsB | exact ⟨hopConsB, trivial⟩
           | exact isBool_of_eq_ite ‹Lin.eval _ bothNum = _›
           | (have h1B := isBool_of_eq_ite ‹Lin.eval _ v1IsNum = _›; have h2B := isBool_of_eq_ite ‹Lin.eval _ v2IsNum = _›; first | exact ⟨h1B, h2B⟩ | exact ⟨⟨h1B, h2B⟩, trivial⟩)
           | (have h1B := isBool_of_eq_ite ‹Lin.eval _ v1IsU64 = _›; have h2B := isBool_of_eq_ite ‹Lin.eval _ v2IsU64 = _›; first | exact ⟨h1B, h2B⟩ | exact ⟨⟨h1B, h2B⟩, trivial⟩)
           | (have h1B := isBool_of_eq_ite ‹Lin.eval _ tagsEq = _›; have h2B := isBool_of_eq_ite ‹Lin.eval _ hashesEq = _›; first | exact ⟨h1B, h2B⟩ | exact ⟨⟨h1B, h2B⟩, trivial⟩)
           | (have hP := ‹Lin.eval _ consOrHideH = if s.opCons.eval _ = 1 then _ else _›
              exact ⟨hpre, hs,
                ⟨by simpa [Lin.eval_const] using ‹Lin.eval _ v1IsNum = _›, by simpa [Lin.eval_const] using ‹Lin.eval _ v2IsNum = _›,
                 by simpa [Lin.eval_const] using ‹Lin.eval _ v1IsU64 = _›, by simpa [Lin.eval_const] using ‹Lin.eval _ v2IsU64 = _›,
                 ‹Lin.eval _ bothNum = _›, ‹Lin.eval _ bothU64 = _›, ‹Lin.eval _ tagsEq = _›, ‹Lin.eval _ hashesEq = _›,
                 ‹Lin.eval _ ptrsEq = _›, ‹Lin.eval _ v2HashIsZero = _›, by simpa [Lin.eval_const] using ‹Lin.eval _ numOrU64Tag = _›,
                 fun h1 => by simpa [evalShape_ptr, h1] using hP, fun h0 => by simpa [evalShape_ptr, h0] using hP⟩⟩))

@[scoped spec] theorem stepOp2_vmTriple (active : Lin VestaFp) (opPtr v1 v2 : Ptr (Lin VestaFp))
    (post : (Ptr (Lin VestaFp) × Lin VestaFp) → VMMode H → Nat → Prop) (eposts : Std.WP.EStackEnd) :
    Std.WP.Triple (stepOp2 (H := H) active opPtr v1 v2)
      (fun mode n =>
        (match mode with
          | .sound env _ | .complete _ env => stepOp2PtrPre (active.eval env, evalShape (In := Ptr) env opPtr, evalShape (In := Ptr) env v1, evalShape (In := Ptr) env v2)
          | .causal b' => active.wfBelow b' n ∧ AllWires.all (T := Ptr) (Lin.wfBelow b' n) opPtr ∧ AllWires.all (T := Ptr) (Lin.wfBelow b' n) v1 ∧ AllWires.all (T := Ptr) (Lin.wfBelow b' n) v2) ∧
        ∀ out k, n ≤ k → (match mode with
          | .sound env _ | .complete _ env => stepOp2PtrPost (active.eval env, evalShape (In := Ptr) env opPtr, evalShape (In := Ptr) env v1, evalShape (In := Ptr) env v2) (evalShape (In := Both Ptr Single) env out)
          | .causal b' => AllWires.all (T := Both Ptr Single) (Lin.wfBelow b' k) out) → post out mode k)
      post eposts := by
  rw [stepOp2_eq_split]
  sym =>
    vcgen [stepOp2Tags_vmTriple active opPtr v1 v2]
    all_goals tactic =>
      split_vmmode
      all_goals
        first
        | done | exact ⟨trivial, trivial⟩
        | (have hA := ‹_ ∧ ∀ out k, _ → _ → post out _ k›; apply hA.2 _ _ (by omega); assumption)
        | (have hW := ‹(Lin.wfBelow _ _ active ∧ (Lin.wfBelow _ _ opPtr.tag ∧ Lin.wfBelow _ _ opPtr.hash) ∧ (Lin.wfBelow _ _ v1.tag ∧ Lin.wfBelow _ _ v1.hash) ∧ (Lin.wfBelow _ _ v2.tag ∧ Lin.wfBelow _ _ v2.hash)) ∧ _›
           obtain ⟨hWf, _⟩ := hW
           (try dsimp only [Op2Sels.Wf] at *)
           destruct_wf; solve_wfBelow_atom)
        | (have h1B := isBool_of_eq_ite ‹Lin.eval _ isOpTag = _›
           have hpre := (‹stepOp2PtrPre _ ∧ _›).1
           first | exact ⟨hpre.1, h1B⟩ | exact ⟨⟨hpre.1, h1B⟩, trivial⟩)
        | (refine ⟨(‹stepOp2PtrPre _ ∧ _›).1, ?_⟩
           refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
             simp only [Lin.eval_const] at * <;> assumption)

end StepOp2VM

/-! ### Semantic `Lang.Val` Soundness for `stepOp2` -/

private def valIsNum : Val → Bool | .num _ => true | _ => false
private def valIsU64 : Val → Bool | .u64 _ => true | _ => false

private theorem encodeVal_tag_eq_num_iff (v : Val) : (encodeVal v).tag = Tag.num ↔ valIsNum v = true := by
  cases v <;> simp only [encodeVal, nilPtr, valIsNum, Bool.false_eq_true, iff_false] <;> exact tag_ne_of_toNat (by simp)

private theorem encodeVal_tag_eq_u64_iff (v : Val) : (encodeVal v).tag = Tag.u64 ↔ valIsU64 v = true := by
  cases v <;> simp only [encodeVal, nilPtr, valIsU64, Bool.false_eq_true, iff_false] <;> exact tag_ne_of_toNat (by simp)

theorem stepOp2_sound_of_ptrPost_exact {op : Op2} {val1 val2 : Val} {out : Ptr VestaFp × VestaFp}
    (hNoEq : op = .eq → val1 ≠ val2 → encodeVal val1 ≠ encodeVal val2)
    (hpost : stepOp2PtrPost (1, VM.op2Ptr op, encodeVal val1, encodeVal val2) out) :
    match evalOp2 op val1 val2 with
    | .ok v' => out.2 = 0 ∧ out.1 = encodeVal v' | .error => out.2 = 1 := by
  have h1 := hpost.2 rfl
  have hu64_ne0 : ∀ b : UInt64, b ≠ 0 → VestaFp.ofNat b.toNat ≠ 0 :=
    fun b hb h => hb (u64_ofNat_inj (h.trans Nat.cast_zero.symm))
  cases op <;> simp (discharger := decide) only [VM.op2Ptr, Op2.code, opCode_eq_false, ne_eq, not_true_eq_false, ite_true, ite_false] at h1
  · exact h1
  · simp only [encodeVal_tag_eq_num_iff] at h1
    cases val1 with
    | num s => simp only [evalOp2, encodeVal, Lang.commitHash, valIsNum, ite_true] at h1 ⊢; exact h1
    | _ => simp only [evalOp2, valIsNum, Bool.false_eq_true, ite_false] at h1 ⊢; exact h1
  · simp only [evalOp2, encodeVal_ofBool, boolPtr]; by_cases heq : val1 = val2 <;> simp [heq, hNoEq] at h1 ⊢ <;> exact h1
  · simp only [encodeVal_tag_eq_num_iff, encodeVal_tag_eq_u64_iff] at h1
    cases val1 with
    | num a => cases val2 with
      | num b => simp only [evalOp2, encodeVal, encodeVal_ofBool, boolPtr, valIsNum, beq_iff_eq, and_self, true_or, ite_true] at h1 ⊢; exact h1
      | _ => simp only [evalOp2, valIsNum, valIsU64, Bool.false_eq_true, and_false, false_and, or_self, ite_false] at h1 ⊢; exact h1
    | u64 a => cases val2 with
      | u64 b =>
        simp only [evalOp2, encodeVal, encodeVal_ofBool, boolPtr, valIsU64, beq_iff_eq, and_self, or_true, ite_true] at h1 ⊢
        simpa only [show (VestaFp.ofNat a.toNat = VestaFp.ofNat b.toNat) ↔ (a = b) from ⟨u64_ofNat_inj, fun h => by rw [h]⟩] using h1
      | _ => simp only [evalOp2, valIsNum, valIsU64, Bool.false_eq_true, and_false, false_and, or_self, ite_false] at h1 ⊢; exact h1
    | _ => simp only [evalOp2, valIsNum, valIsU64, Bool.false_eq_true, false_and, or_self, ite_false] at h1 ⊢; exact h1
  · simp only [encodeVal_tag_eq_num_iff, encodeVal_tag_eq_u64_iff] at h1
    cases val1 with
    | num a => cases val2 with
      | num b => simp only [evalOp2, encodeVal, valIsNum, and_self, ite_true] at h1 ⊢; exact h1
      | _ => simp only [evalOp2, valIsNum, valIsU64, Bool.false_eq_true, and_false, false_and, ite_false] at h1 ⊢; exact h1
    | u64 a => cases val2 with
      | u64 b => simp only [evalOp2, encodeVal, vestaFp_ofNat_toNat_u64, u64_add_toNat, valIsNum, valIsU64, Bool.false_eq_true, and_self, ite_true, ite_false] at h1 ⊢; exact h1
      | _ => simp only [evalOp2, valIsNum, valIsU64, Bool.false_eq_true, and_false, false_and, ite_false] at h1 ⊢; exact h1
    | _ => simp only [evalOp2, valIsNum, valIsU64, Bool.false_eq_true, false_and, ite_false] at h1 ⊢; exact h1
  · simp only [encodeVal_tag_eq_num_iff, encodeVal_tag_eq_u64_iff] at h1
    cases val1 with
    | num a => cases val2 with
      | num b => simp only [evalOp2, encodeVal, valIsNum, and_self, ite_true] at h1 ⊢; exact h1
      | _ => simp only [evalOp2, valIsNum, valIsU64, Bool.false_eq_true, and_false, false_and, ite_false] at h1 ⊢; exact h1
    | u64 a => cases val2 with
      | u64 b => simp only [evalOp2, encodeVal, vestaFp_ofNat_toNat_u64, u64_sub_toNat, valIsNum, valIsU64, Bool.false_eq_true, and_self, ite_true, ite_false] at h1 ⊢; exact h1
      | _ => simp only [evalOp2, valIsNum, valIsU64, Bool.false_eq_true, and_false, false_and, ite_false] at h1 ⊢; exact h1
    | _ => simp only [evalOp2, valIsNum, valIsU64, Bool.false_eq_true, false_and, ite_false] at h1 ⊢; exact h1
  · simp only [encodeVal_tag_eq_num_iff, encodeVal_tag_eq_u64_iff] at h1
    cases val1 with
    | num a => cases val2 with
      | num b => simp only [evalOp2, encodeVal, valIsNum, and_self, ite_true] at h1 ⊢; exact h1
      | _ => simp only [evalOp2, valIsNum, valIsU64, Bool.false_eq_true, and_false, false_and, ite_false] at h1 ⊢; exact h1
    | u64 a => cases val2 with
      | u64 b => simp only [evalOp2, encodeVal, vestaFp_ofNat_toNat_u64, u64_mul_toNat, valIsNum, valIsU64, Bool.false_eq_true, and_self, ite_true, ite_false] at h1 ⊢; exact h1
      | _ => simp only [evalOp2, valIsNum, valIsU64, Bool.false_eq_true, and_false, false_and, ite_false] at h1 ⊢; exact h1
    | _ => simp only [evalOp2, valIsNum, valIsU64, Bool.false_eq_true, false_and, ite_false] at h1 ⊢; exact h1
  · simp only [encodeVal_tag_eq_num_iff, encodeVal_tag_eq_u64_iff] at h1
    cases val1 with
    | num a => cases val2 with
      | num b =>
        simp only [evalOp2, encodeVal, valIsNum, valIsU64, Bool.false_eq_true, true_and, false_and, ite_false] at h1 ⊢
        by_cases hb : b = 0
        · subst hb; simp only [beq_self_eq_true, not_true_eq_false, ite_true, ite_false] at h1 ⊢; exact h1
        · simp only [beq_eq_false_iff_ne.mpr hb, Bool.false_eq_true, hb, not_false_eq_true, ite_true, ite_false] at h1 ⊢; exact h1
      | _ => simp only [evalOp2, valIsNum, valIsU64, Bool.false_eq_true, and_false, false_and, ite_false] at h1 ⊢; exact h1
    | u64 a => cases val2 with
      | u64 b =>
        simp only [evalOp2, encodeVal, valIsNum, valIsU64, Bool.false_eq_true, false_and, true_and, ite_false] at h1 ⊢
        by_cases hb : b = 0
        · subst hb; simp only [beq_self_eq_true, UInt64.toNat_zero, ite_true] at h1 ⊢; exact h1
        · simp only [beq_eq_false_iff_ne.mpr hb, Bool.false_eq_true, hu64_ne0 b hb, not_false_eq_true, vestaFp_ofNat_toNat_u64, ite_true, ite_false] at h1 ⊢; exact h1
      | _ => simp only [evalOp2, valIsNum, valIsU64, Bool.false_eq_true, and_false, false_and, ite_false] at h1 ⊢; exact h1
    | _ => simp only [evalOp2, valIsNum, valIsU64, Bool.false_eq_true, false_and, ite_false] at h1 ⊢; exact h1
  · simp only [encodeVal_tag_eq_u64_iff] at h1
    cases val1 with
    | u64 a => cases val2 with
      | u64 b =>
        simp only [evalOp2, encodeVal, valIsU64, true_and] at h1 ⊢
        by_cases hb : b = 0
        · subst hb; simp only [beq_self_eq_true, UInt64.toNat_zero, ite_true] at h1 ⊢; exact h1
        · simp only [beq_eq_false_iff_ne.mpr hb, Bool.false_eq_true, hu64_ne0 b hb, not_false_eq_true, vestaFp_ofNat_toNat_u64, ite_true, ite_false] at h1 ⊢; exact h1
      | _ => simp only [evalOp2, valIsU64, Bool.false_eq_true, and_false, false_and, ite_false] at h1 ⊢; exact h1
    | _ => simp only [evalOp2, valIsU64, Bool.false_eq_true, false_and, ite_false] at h1 ⊢; exact h1
  · simp only [encodeVal_tag_eq_u64_iff] at h1
    cases val1 with
    | u64 a => cases val2 with
      | u64 b => simp only [evalOp2, encodeVal, encodeVal_ofBool, boolPtr, valIsU64, vestaFp_ofNat_toNat_u64, UInt64.lt_iff_toNat_lt, decide_eq_true_eq, and_self, ite_true] at h1 ⊢; exact h1
      | _ => simp only [evalOp2, valIsU64, Bool.false_eq_true, and_false, ite_false] at h1 ⊢; exact h1
    | _ => simp only [evalOp2, valIsU64, Bool.false_eq_true, false_and, ite_false] at h1 ⊢; exact h1
  · simp only [encodeVal_tag_eq_u64_iff] at h1
    cases val1 with
    | u64 a => cases val2 with
      | u64 b => simp only [evalOp2, encodeVal, encodeVal_ofBool, boolPtr, valIsU64, vestaFp_ofNat_toNat_u64, UInt64.le_iff_toNat_le, decide_eq_true_eq, and_self, ite_true] at h1 ⊢; exact h1
      | _ => simp only [evalOp2, valIsU64, Bool.false_eq_true, and_false, ite_false] at h1 ⊢; exact h1
    | _ => simp only [evalOp2, valIsU64, Bool.false_eq_true, false_and, ite_false] at h1 ⊢; exact h1
  · simp only [encodeVal_tag_eq_u64_iff] at h1
    cases val1 with
    | u64 a => cases val2 with
      | u64 b => simp only [evalOp2, encodeVal, encodeVal_ofBool, boolPtr, valIsU64, vestaFp_ofNat_toNat_u64, UInt64.lt_iff_toNat_lt, decide_eq_true_eq, and_self, ite_true] at h1 ⊢; exact h1
      | _ => simp only [evalOp2, valIsU64, Bool.false_eq_true, and_false, ite_false] at h1 ⊢; exact h1
    | _ => simp only [evalOp2, valIsU64, Bool.false_eq_true, false_and, ite_false] at h1 ⊢; exact h1
  · simp only [encodeVal_tag_eq_u64_iff] at h1
    cases val1 with
    | u64 a => cases val2 with
      | u64 b => simp only [evalOp2, encodeVal, encodeVal_ofBool, boolPtr, valIsU64, vestaFp_ofNat_toNat_u64, UInt64.le_iff_toNat_le, decide_eq_true_eq, and_self, ite_true] at h1 ⊢; exact h1
      | _ => simp only [evalOp2, valIsU64, Bool.false_eq_true, and_false, ite_false] at h1 ⊢; exact h1
    | _ => simp only [evalOp2, valIsU64, Bool.false_eq_true, false_and, ite_false] at h1 ⊢; exact h1

theorem stepOp2_sound_of_ptrPost {op : Op2} {val1 val2 : Val} {out : Ptr VestaFp × VestaFp}
    (hw1 : Val.WellFormed val1) (hw2 : Val.WellFormed val2) (hs1 : Val.ShortSyms val1) (hs2 : Val.ShortSyms val2)
    (hpost : stepOp2PtrPost (1, VM.op2Ptr op, encodeVal val1, encodeVal val2) out) :
    match evalOp2 op val1 val2 with
    | .ok v' => (out.2 = 0 ∧ out.1 = encodeVal v') ∨ HasLane1Collision (valQueries val1 ++ valQueries val2)
    | .error => out.2 = 1 := by
  by_cases hNoEq : op = .eq → val1 ≠ val2 → encodeVal val1 ≠ encodeVal val2
  · have h := stepOp2_sound_of_ptrPost_exact hNoEq hpost
    cases he : evalOp2 op val1 val2 <;> simp only [he] at h ⊢
    · exact Or.inl h
    · exact h
  · push Not at hNoEq; obtain ⟨rfl, hne, henc⟩ := hNoEq
    rcases encodeVal_eq_imp_eq_or_collision hw1 hw2 hs1 hs2 henc with rfl | hcol
    · exact absurd rfl hne
    · simp only [evalOp2]; exact Or.inr hcol

end StepOp2

end LurkProofs.VM
