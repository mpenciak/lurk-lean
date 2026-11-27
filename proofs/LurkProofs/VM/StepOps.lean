module

public meta import Lean
public import Lurk.VM.StepCircuit
public import LurkProofs.VM.CircuitGadgets
public import LurkProofs.Causality.VMGadgets
public import LurkProofs.VM.Collision
public import LurkProofs.Causality.Mux
public import LurkProofs.Causality.Bool
public import LurkProofs.Causality.Basic
public import LurkProofs.PastaField

/-!
# Verification of Pointer/Mux Helpers and Built-in Operator Gadgets (`Lurk.VM.StepCircuit`)

Proves `Spec` soundness, completeness, and `GadgetCausal` for:
1. Constant/boolean pointer helpers (`constPtr`, `boolPtrLin`) and `StepOut` shape instances.
2. Pointer and `StepOut` multiplexer gadgets (`selectPtr`, `caseSelectPtr`, `caseSelectOneHotPtr`,
   `caseSelectOneHotStepOut`).
3. Unary built-in operator dispatcher (`stepOp1`): pointer-level `Spec` + `GadgetCausal`,
   honest output agreement with `evalPtrOp1`, and semantic `Lang.Val` soundness/completeness
   matching `evalOp1` (up to `HasLane1Collision` on explicit finite queries for `car`/`cdr` on
   `cons`, `AUD-27`).
4. Binary built-in operator dispatcher (`stepOp2`): pointer-level `Spec` + `GadgetCausal`,
   and semantic `Lang.Val` soundness/completeness matching `evalOp2` (up to `HasLane1Collision`
   on explicit finite value queries for `eq`, `AUD-27`).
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
    IsBool (if a = b then (1 : F) else 0) := by
  split_ifs <;> simp [IsBool]

theorem isBool_one_sub {F : Type} [FieldModel F] {x : F} (hx : IsBool x) :
    IsBool (1 - x) := by
  rcases hx with rfl | rfl <;> simp [IsBool]

theorem isBool_add_of_disjoint {F : Type} [FieldModel F] {x y : F}
    (hx : IsBool x) (hy : IsBool y) (hdisj : ¬ (x = 1 ∧ y = 1)) :
    IsBool (x + y) := by
  rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
  · exact Or.inl (by simp)
  · exact Or.inr (by simp)
  · exact Or.inr (by simp)
  · exact absurd ⟨rfl, rfl⟩ hdisj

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
  by_cases hP : P <;> by_cases hQ : Q
  · exact absurd ⟨hP, hQ⟩ hdisj
  · simp [hP, hQ]
  · simp [hP, hQ]
  · simp [hP, hQ]

theorem vestaFp_ofNat_ne_of_lt_100 {a b : Nat} (ha : a < 100) (hb : b < 100) (hne : a ≠ b) :
    VestaFp.ofNat a ≠ VestaFp.ofNat b :=
  vestaFp_ofNat_ne_of_lt (lt_trans ha hundred_lt_pasta_q) (lt_trans hb hundred_lt_pasta_q) hne

theorem tag_ne_of_toNat_ne {a b : VestaFp} (h : a.toNat ≠ b.toNat) : a ≠ b :=
  fun heq => h (congrArg VestaFp.toNat heq)

theorem vestaFp_ofNat_toNat_u64 (u : UInt64) : (VestaFp.ofNat u.toNat).toNat = u.toNat :=
  vestaFp_ofNat_toNat_of_lt (lt_trans u.toNat_lt_size pow64_lt_pasta_q)

theorem vestaFp_ofNat_u64_lt (u : UInt64) : (VestaFp.ofNat u.toNat).toNat < 2 ^ 64 := by
  rw [vestaFp_ofNat_toNat_u64]
  exact u.toNat_lt_size

theorem u64_ofNat_toNat_mod (n : Nat) : (UInt64.ofNat n).toNat = n % 2 ^ 64 :=
  UInt64.toNat_ofNat'

theorem u64_add_toNat (a b : UInt64) : (a + b).toNat = (a.toNat + b.toNat) % 2 ^ 64 :=
  UInt64.toNat_add a b

theorem u64_sub_toNat (a b : UInt64) : (a - b).toNat = (a.toNat + 2 ^ 64 - b.toNat) % 2 ^ 64 := by
  rw [UInt64.toNat_sub]
  have hb : b.toNat < 2 ^ 64 := b.toNat_lt_size
  congr 1
  omega

theorem u64_mul_toNat (a b : UInt64) : (a * b).toNat = (a.toNat * b.toNat) % 2 ^ 64 :=
  UInt64.toNat_mul a b

theorem u64_div_toNat (a b : UInt64) : (a / b).toNat = a.toNat / b.toNat :=
  UInt64.toNat_div a b

theorem u64_mod_toNat (a b : UInt64) : (a % b).toNat = a.toNat % b.toNat :=
  UInt64.toNat_mod a b

theorem encodeVal_ofBool (b : Bool) : encodeVal (Val.ofBool b) = boolPtr b := by
  cases b <;> rfl

theorem poseidonCommHash_eq_lang (s : VestaFp) (p : Ptr VestaFp) :
    LurkProofs.VM.poseidonCommHash Lang.poseidonT5Params s p = Lang.poseidonCommHash s p := rfl

theorem poseidonHashPtrs_eq_lang (a b : Ptr VestaFp) :
    poseidonHashPtrs Lang.poseidonT5Params a b = Lang.hashPair a b := rfl

end Helpers

/-! ## Explicit Circuit Poseidon Query Extractor (`AUD-27`)

Every width-5 Poseidon permutation in `Lurk.VM.StepCircuit` is emitted via
`poseidonPermCompactGadget Lang.poseidonT5Params state` (wrapped in `scope "poseidonPermCompact"`).
Its first round applies `sboxGadget .pow5` to `state[0] + rc0[0], ..., state[4] + rc0[4]` in
order (3 `Op.enforce` ops per lane, with the first `a`-wire equal to `state[j] + rc0[j]`).

`circuitPoseidonQueries env ops` scans `ops` choice-freely and extracts the 5-element input
vector at every `.enter "poseidonPermCompact"` whose capacity lane 0 is one of the 3 active
domain tags (`merkleArity4`, `lurkCommTag`, `lurkSymTag`). Because extraction only inspects the
first 13 `Op.enforce` ops after `.enter "poseidonPermCompact"`, membership is unconditionally
monotone under both left-append and right-append. -/

section CircuitPoseidonQueries

/-- Extract the left (`a`) linear combination from every `Op.enforce` in `ops`. -/
def enforceAs {H : Type} : List (Op VestaFp H) → List (Lin VestaFp)
  | [] => []
  | .enforce a _ _ _ :: rest => a :: enforceAs rest
  | _ :: rest => enforceAs rest

theorem enforceAs_append {H : Type} (xs ys : List (Op VestaFp H)) :
    enforceAs (xs ++ ys) = enforceAs xs ++ enforceAs ys := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    cases x <;> simp [enforceAs, ih]

/-- Recover the 5-element input vector of a `poseidonPermCompactGadget Lang.poseidonT5Params`
invocation from the ops immediately following `.enter "poseidonPermCompact"`, keeping only
inputs with an active Lurk domain tag in capacity lane 0. -/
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
    else
      none
  | _ => none

theorem extractPoseidon5At_activeTag {H : Type} {env : Env VestaFp}
    {ops : List (Op VestaFp H)} {v : Vector VestaFp 5}
    (h : extractPoseidon5At env ops = some v) : IsActiveDomainTag v[0] := by
  unfold extractPoseidon5At at h
  dsimp only at h
  split at h
  · split at h
    · rename_i htag
      cases h
      simp only [Bool.or_eq_true, beq_iff_eq] at htag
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
    unfold extractPoseidon5At at h
    dsimp only at h
    split at h
    · rename_i heq
      rw [heq]; rfl
    · cases h
  have hle : 13 ≤ (enforceAs ops1).length := by
    rw [List.length_take] at htake
    omega
  have htakeEq : (enforceAs (ops1 ++ ops2)).take 13 = (enforceAs ops1).take 13 := by
    rw [enforceAs_append, List.take_append_of_le_length hle]
  unfold extractPoseidon5At at h ⊢
  rw [htakeEq]
  exact h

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
    else
      circuitPoseidonQueries env rest
  | _ :: rest => circuitPoseidonQueries env rest

theorem allActiveDomainTags_circuitPoseidonQueries {H : Type} (env : Env VestaFp)
    (ops : List (Op VestaFp H)) :
    AllActiveDomainTags (circuitPoseidonQueries env ops) := by
  induction ops with
  | nil => exact allActiveDomainTags_nil
  | cons op rest ih =>
    cases op with
    | enter name =>
      simp only [circuitPoseidonQueries]
      split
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
    simp only [List.cons_append]
    cases op with
    | enter name =>
      simp only [circuitPoseidonQueries] at hq ⊢
      by_cases hname : (name == "poseidonPermCompact") = true
      · simp only [hname, ↓reduceIte] at hq ⊢
        cases hv : extractPoseidon5At env rest with
        | none =>
          rw [hv] at hq
          cases extractPoseidon5At env (rest ++ ops2) with
          | none => exact ih hq
          | some v' => exact List.mem_cons_of_mem v' (ih hq)
        | some v =>
          rw [hv] at hq
          rw [extractPoseidon5At_append_of_some hv]
          rcases List.mem_cons.mp hq with rfl | hq'
          · exact List.mem_cons_self ..
          · exact List.mem_cons_of_mem v (ih hq')
      · simp only [hname] at hq ⊢
        exact ih hq
    | _ => exact ih hq

theorem mem_circuitPoseidonQueries_append_right {H : Type} {env : Env VestaFp}
    {ops1 ops2 : List (Op VestaFp H)} {q : Vector VestaFp 5}
    (hq : q ∈ circuitPoseidonQueries env ops2) :
    q ∈ circuitPoseidonQueries env (ops1 ++ ops2) := by
  induction ops1 with
  | nil => exact hq
  | cons op rest ih =>
    simp only [List.cons_append]
    cases op with
    | enter name =>
      simp only [circuitPoseidonQueries]
      split
      · cases extractPoseidon5At env (rest ++ ops2) with
        | none => exact ih
        | some v => exact List.mem_cons_of_mem v ih
      · exact ih
    | _ => exact ih

theorem mem_circuitPoseidonQueries_scope {H : Type} {α : Type} {env : Env VestaFp}
    {name : String} {c : Circuit VestaFp H α} {n : Nat} {q : Vector VestaFp 5}
    (hq : q ∈ circuitPoseidonQueries env (c.ops n)) :
    q ∈ circuitPoseidonQueries env ((scope name c).ops n) := by
  rw [ops_scope]
  have h1 : q ∈ circuitPoseidonQueries env (c.ops n ++ [.exit]) :=
    mem_circuitPoseidonQueries_append_left hq
  have h2 : [.enter name] ++ (c.ops n ++ [.exit]) = .enter name :: (c.ops n ++ [.exit]) := rfl
  rw [← h2]
  exact mem_circuitPoseidonQueries_append_right h1

private theorem sboxGadget_pow5_enforceAs {H : Type} (x : Lin VestaFp) (n : Nat) :
    enforceAs ((sboxGadget (H := H) .pow5 x).ops n) = [x, .var (.aux n), .var (.aux (n + 1))] := by
  simp only [sboxGadget, square, mul, ops_scope, Circuit.ops_bind, ops_alloc,
    ops_enforce, Circuit.ops_pure, output_alloc, size_alloc, size_enforce, Circuit.output_bind,
    Circuit.output_pure, Circuit.size_bind, Circuit.size_pure, Nat.add_zero, List.cons_append,
    List.nil_append, List.append_nil, enforceAs]

private theorem fullRoundGadget_pow5_5_enforceAs {H : Type}
    (mds : Vector (Vector VestaFp 5) 5) (rc : Vector VestaFp 5)
    (state : Vector (Lin VestaFp) 5) (n : Nat) :
    ∃ b1 b2 b3 b4 b5 b6 b7 b8 b9 b10,
      enforceAs ((fullRoundGadget (H := H) .pow5 mds rc state).ops n) =
        [state[0] + .const rc[0], b1, b2,
         state[1] + .const rc[1], b3, b4,
         state[2] + .const rc[2], b5, b6,
         state[3] + .const rc[3], b7, b8,
         state[4] + .const rc[4], b9, b10] := by
  simp only [fullRoundGadget, mapVecCircuit, mapPrefixAux, addRoundConstantsLin,
    ops_scope, Circuit.ops_bind, Circuit.ops_pure, List.nil_append,
    List.append_nil, enforceAs_append, enforceAs, sboxGadget_pow5_enforceAs,
    Vector.getElem_ofFn, Fin.getElem_fin, List.cons_append]
  exact ⟨_, _, _, _, _, _, _, _, _, _, rfl⟩

/-- Every `poseidonPermCompactGadget Lang.poseidonT5Params state` call whose lane 0 evaluates to an
active Lurk domain tag appears in `circuitPoseidonQueries`. -/
theorem poseidonPermCompactGadget_query_mem {H : Type} (n : Nat) (env : Env VestaFp)
    (state : Vector (Lin VestaFp) 5)
    (htag : IsActiveDomainTag (state[0].eval env)) :
    #v[state[0].eval env, state[1].eval env, state[2].eval env, state[3].eval env, state[4].eval env] ∈
      circuitPoseidonQueries env ((poseidonPermCompactGadget (H := H) Lang.poseidonT5Params state).ops n) := by
  have hsbox : Lang.poseidonT5Params.sboxExp = .pow5 := rfl
  unfold poseidonPermCompactGadget
  rw [ops_scope]
  simp only [circuitPoseidonQueries, beq_self_eq_true, ↓reduceIte]
  -- Expand the outer bind so round 0 (`fullRoundGadget`) is at the front
  have hhead : ∃ tail,
      ((do
          let s1 ← fullRoundsLoopGadget (H := H) Lang.poseidonT5Params 0 Lang.poseidonT5Params.halfFullRounds
            (by omega) state
          let s2 ← partialRoundsCompactLoopGadget Lang.poseidonT5Params Lang.poseidonT5Params.halfFullRounds
            Lang.poseidonT5Params.partialRounds (by omega) s1
          fullRoundsLoopGadget Lang.poseidonT5Params
            (Lang.poseidonT5Params.halfFullRounds + Lang.poseidonT5Params.partialRounds)
            Lang.poseidonT5Params.halfFullRounds (by omega) s2).ops n ++ [.exit]) =
        (fullRoundGadget (H := H) .pow5 Lang.poseidonT5Params.mds
          Lang.poseidonT5Params.roundConstants[0] state).ops n ++ tail := by
    simp only [Circuit.ops_bind, List.append_assoc]
    have hloop : ∀ (k : Nat) (hk : 0 + (k + 1) ≤ 2 * Lang.poseidonT5Params.halfFullRounds + Lang.poseidonT5Params.partialRounds),
        ∃ rest,
          (fullRoundsLoopGadget (H := H) Lang.poseidonT5Params 0 (k + 1) hk state).ops n =
            (fullRoundGadget (H := H) Lang.poseidonT5Params.sboxExp Lang.poseidonT5Params.mds
              Lang.poseidonT5Params.roundConstants[0] state).ops n ++ rest := by
      intro k hk
      simp only [fullRoundsLoopGadget, Circuit.ops_bind]
      exact ⟨_, rfl⟩
    obtain ⟨rest, hrest⟩ := hloop 3 (by decide)
    have hrfEq : (fullRoundsLoopGadget (H := H) Lang.poseidonT5Params 0 Lang.poseidonT5Params.halfFullRounds
          (by omega) state).ops n =
        (fullRoundsLoopGadget (H := H) Lang.poseidonT5Params 0 4 (by decide) state).ops n := by
      congr 1
    rw [hrfEq, hrest, hsbox, List.append_assoc]
    exact ⟨_, rfl⟩
  obtain ⟨tail, htail⟩ := hhead
  rw [htail]
  have hextr : extractPoseidon5At env
      ((fullRoundGadget (H := H) .pow5 Lang.poseidonT5Params.mds
        Lang.poseidonT5Params.roundConstants[0] state).ops n) =
      some #v[state[0].eval env, state[1].eval env, state[2].eval env, state[3].eval env, state[4].eval env] := by
    obtain ⟨b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, he⟩ :=
      fullRoundGadget_pow5_5_enforceAs (H := H) Lang.poseidonT5Params.mds
        Lang.poseidonT5Params.roundConstants[0] state n
    unfold extractPoseidon5At
    rw [he]
    have htake : [state[0] + .const Lang.poseidonT5Params.roundConstants[0][0], b1, b2,
        state[1] + .const Lang.poseidonT5Params.roundConstants[0][1], b3, b4,
        state[2] + .const Lang.poseidonT5Params.roundConstants[0][2], b5, b6,
        state[3] + .const Lang.poseidonT5Params.roundConstants[0][3], b7, b8,
        state[4] + .const Lang.poseidonT5Params.roundConstants[0][4], b9, b10].take 13 =
      [state[0] + .const Lang.poseidonT5Params.roundConstants[0][0], b1, b2,
       state[1] + .const Lang.poseidonT5Params.roundConstants[0][1], b3, b4,
       state[2] + .const Lang.poseidonT5Params.roundConstants[0][2], b5, b6,
       state[3] + .const Lang.poseidonT5Params.roundConstants[0][3], b7, b8,
       state[4] + .const Lang.poseidonT5Params.roundConstants[0][4]] := rfl
    rw [htake]
    have htagBool :
        (state[0].eval env == ((DomainTag.merkleArity4 : Nat) : VestaFp) ||
         state[0].eval env == ((DomainTag.lurkCommTag : Nat) : VestaFp) ||
         state[0].eval env == ((DomainTag.lurkSymTag : Nat) : VestaFp)) = true := by
      rcases htag with h1 | h2 | h3
      · simp [h1]
      · simp [h2]
      · simp [h3]
    simp only [Lin.eval_add, Lin.eval_const, add_sub_cancel_right, htagBool, ↓reduceIte]
  rw [extractPoseidon5At_append_of_some hextr]
  exact List.mem_cons_self ..

end CircuitPoseidonQueries

/-! ## `StepOut` Shape Instances, `constPtr`, and `boolPtrLin` -/

section BasicPtrHelpers

instance : Shape StepOut where
  map f o := ⟨Shape.map f o.ctrl, Shape.map f o.env, Shape.map f o.cont, f o.isErr⟩

instance : AllWires StepOut where
  all P o :=
    AllWires.all (T := Ptr) P o.ctrl ∧
    AllWires.all (T := Ptr) P o.env ∧
    AllWires.all (T := Ptr) P o.cont ∧
    P o.isErr

instance : LawfulShape StepOut where
  all_mono h hs := ⟨⟨h _ hs.1.1, h _ hs.1.2⟩, ⟨h _ hs.2.1.1, h _ hs.2.1.2⟩,
    ⟨h _ hs.2.2.1.1, h _ hs.2.2.1.2⟩, h _ hs.2.2.2⟩
  all_and h1 h2 := ⟨⟨⟨h1.1.1, h2.1.1⟩, ⟨h1.1.2, h2.1.2⟩⟩,
    ⟨⟨h1.2.1.1, h2.2.1.1⟩, ⟨h1.2.1.2, h2.2.1.2⟩⟩,
    ⟨⟨h1.2.2.1.1, h2.2.2.1.1⟩, ⟨h1.2.2.1.2, h2.2.2.1.2⟩⟩,
    ⟨h1.2.2.2, h2.2.2.2⟩⟩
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
      ⟨evalShape (In := Ptr) env o.ctrl,
       evalShape (In := Ptr) env o.env,
       evalShape (In := Ptr) env o.cont,
       o.isErr.eval env⟩ := rfl

@[simp] theorem allWires_stepOut {α : Type} (P : α → Prop) (o : StepOut α) :
    AllWires.all (T := StepOut) P o ↔
      (P o.ctrl.tag ∧ P o.ctrl.hash) ∧
      (P o.env.tag ∧ P o.env.hash) ∧
      (P o.cont.tag ∧ P o.cont.hash) ∧
      P o.isErr := Iff.rfl

@[simp] theorem evalShape_constPtr (env : Env VestaFp) (p : Ptr VestaFp) :
    evalShape (In := Ptr) env (constPtr p) = p := by
  cases p
  simp [constPtr, evalShape_ptr]

@[simp] theorem allWires_constPtr (n : Nat) (p : Ptr VestaFp) :
    AllWires.all (T := Ptr) (Lin.auxBelow n) (constPtr p) := by
  simp [constPtr]

@[simp] theorem evalShape_nilPtrLin (env : Env VestaFp) :
    evalShape (In := Ptr) env nilPtrLin = nilPtr :=
  evalShape_constPtr env nilPtr

@[simp] theorem evalShape_tPtrLin (env : Env VestaFp) :
    evalShape (In := Ptr) env tPtrLin = tPtr :=
  evalShape_constPtr env tPtr

@[simp] theorem evalShape_envEmptyPtrLin (env : Env VestaFp) :
    evalShape (In := Ptr) env envEmptyPtrLin = envEmptyPtr :=
  evalShape_constPtr env envEmptyPtr

@[simp] theorem evalShape_terminalPtrLin (env : Env VestaFp) :
    evalShape (In := Ptr) env terminalPtrLin = terminalPtr :=
  evalShape_constPtr env terminalPtr

@[simp] theorem evalShape_errorContPtrLin (env : Env VestaFp) :
    evalShape (In := Ptr) env errorContPtrLin = errorContPtr :=
  evalShape_constPtr env errorContPtr

theorem evalShape_boolPtrLin (env : Env VestaFp) (b : Lin VestaFp)
    (hb : IsBool (b.eval env)) :
    evalShape (In := Ptr) env (boolPtrLin b) = if b.eval env = 1 then tPtr else nilPtr := by
  rcases hb with h0 | h1
  · simp [boolPtrLin, evalShape_ptr, nilPtr, Tag.nil, h0]
  · simp [boolPtrLin, evalShape_ptr, tPtr, h1]

theorem allWires_boolPtrLin {n : Nat} {b : Lin VestaFp} (hb : b.auxBelow n) :
    AllWires.all (T := Ptr) (Lin.auxBelow n) (boolPtrLin b) := by
  simp [boolPtrLin, hb]

@[simp] theorem allWires_constPtr_wfBelow (b : Bool) (n : Nat) (p : Ptr VestaFp) :
    AllWires.all (T := Ptr) (Lin.wfBelow b n) (constPtr p) := by
  simp [constPtr, Lin.wfBelow_const]

theorem allWires_boolPtrLin_wfBelow {b : Bool} {n : Nat} {x : Lin VestaFp} (hx : x.wfBelow b n) :
    AllWires.all (T := Ptr) (Lin.wfBelow b n) (boolPtrLin x) := by
  simp [boolPtrLin, Lin.wfBelow_scale, hx]

@[simp] theorem evalShape_errorStepOut (env : Env VestaFp) :
    evalShape (In := StepOut) env errorStepOut =
      ⟨nilPtr, envEmptyPtr, errorContPtr, 1⟩ := by
  simp [errorStepOut, evalShape_stepOut, nilPtrLin, envEmptyPtrLin, errorContPtrLin,
    constPtr, evalShape_ptr, nilPtr, envEmptyPtr, errorContPtr]

@[simp] theorem allWires_errorStepOut_wfBelow (b : Bool) (n : Nat) :
    AllWires.all (T := StepOut) (Lin.wfBelow b n) errorStepOut := by
  simp [errorStepOut, allWires_stepOut, nilPtrLin, envEmptyPtrLin, errorContPtrLin,
    constPtr, Lin.wfBelow_const, Lin.wfBelow_one]

end BasicPtrHelpers

/-! ## Pointer & `StepOut` Mux Gadgets (Single-Pass `RelocVerified`) -/

section PtrMuxGadgets

variable {H : Type}

/-! ### `selectPtr` -/

/-- Specification of `selectPtr`: under a boolean selector `cond`, returns `a` if `cond = 1`
and `b` if `cond = 0`. -/
def selectPtrSpec : Spec VestaFp H (Triple Single Ptr Ptr) Ptr where
  pre cab := IsBool cab.1
  post cab out := out = if cab.1 = 1 then cab.2.1 else cab.2.2

theorem selectPtr_relocVerified :
    (selectPtrSpec (H := H)).RelocVerified
      (fun cab => VM.selectPtr (H := H) cab.1 cab.2.1 cab.2.2) := by
  apply cwp_to_relocVerified
  intro ⟨cond, a, b⟩
  unfold VM.selectPtr
  sym =>
    vcgen
    all_goals tactic =>
      split_cmode
      all_goals
        try simp only [selectPtrSpec, IsBool] at *
        first | done | grind

theorem selectPtr_sound :
    (selectPtrSpec (H := H)).Sound (fun cab => VM.selectPtr (H := H) cab.1 cab.2.1 cab.2.2) :=
  selectPtr_relocVerified.sound

theorem selectPtr_complete :
    (selectPtrSpec (H := H)).Complete (fun cab => VM.selectPtr (H := H) cab.1 cab.2.1 cab.2.2) :=
  selectPtr_relocVerified.complete

theorem selectPtr_implements :
    (selectPtrSpec (H := H)).Implements (fun cab => VM.selectPtr (H := H) cab.1 cab.2.1 cab.2.2) :=
  selectPtr_relocVerified.implements

theorem selectPtr_causal :
    GadgetCausal (F := VestaFp) (H := H) (In := Triple Single Ptr Ptr) (Out := Ptr)
      (fun cab => VM.selectPtr (H := H) cab.1 cab.2.1 cab.2.2) :=
  selectPtr_relocVerified.causal

theorem selectPtr_verified :
    (selectPtrSpec (H := H)).Verified (fun cab => VM.selectPtr (H := H) cab.1 cab.2.1 cab.2.2) :=
  selectPtr_relocVerified.verified

/-! ### `weightedSumPtr`, `caseSelectPtr`, and `caseSelectOneHotPtr` -/

/-- Pure weighted sum over tagged pointers (componentwise `weightedSum` on `tag` and `hash`). -/
def weightedSumPtr (cases : List (VestaFp × Ptr VestaFp)) : Ptr VestaFp :=
  ⟨weightedSum (cases.map fun p => (p.1, p.2.tag)),
   weightedSum (cases.map fun p => (p.1, p.2.hash))⟩

theorem weightedSumPtr_of_allZero (cases : List (VestaFp × Ptr VestaFp))
    (hall : ∀ p ∈ cases, p.1 = 0) :
    weightedSumPtr cases = ⟨0, 0⟩ := by
  unfold weightedSumPtr
  congr 1
  · apply weightedSum_of_allZero
    intro q hq
    simp only [List.mem_map] at hq
    obtain ⟨p, hp, rfl⟩ := hq
    exact hall p hp
  · apply weightedSum_of_allZero
    intro q hq
    simp only [List.mem_map] at hq
    obtain ⟨p, hp, rfl⟩ := hq
    exact hall p hp

theorem weightedSumPtr_of_oneHot (cases : List (VestaFp × Ptr VestaFp))
    (j : Fin cases.length)
    (hj1 : cases[j].1 = 1)
    (hj0 : ∀ i : Fin cases.length, i ≠ j → cases[i].1 = 0) :
    weightedSumPtr cases = cases[j].2 := by
  unfold weightedSumPtr
  have htag := weightedSum_of_oneHot (cases.map fun p => (p.1, p.2.tag))
    ⟨j.val, by simp⟩
    (by simpa using hj1)
    (fun i hi => by
      have hi' : (⟨i.val, by simpa using i.isLt⟩ : Fin cases.length) ≠ j := by
        intro h; apply hi; exact Fin.ext (show i.val = j.val from congrArg Fin.val h)
      simpa using hj0 ⟨i.val, by simpa using i.isLt⟩ hi')
  have hhash := weightedSum_of_oneHot (cases.map fun p => (p.1, p.2.hash))
    ⟨j.val, by simp⟩
    (by simpa using hj1)
    (fun i hi => by
      have hi' : (⟨i.val, by simpa using i.isLt⟩ : Fin cases.length) ≠ j := by
        intro h; apply hi; exact Fin.ext (show i.val = j.val from congrArg Fin.val h)
      simpa using hj0 ⟨i.val, by simpa using i.isLt⟩ hi')
  simp only [Fin.getElem_fin, List.getElem_map] at htag hhash
  rw [htag, hhash]
  rfl

private theorem map_evalShape_ptrCase (env : Env VestaFp)
    (cases : List (Lin VestaFp × Ptr (Lin VestaFp))) :
    evalShape (In := ListOf (Both Single Ptr)) env cases =
      cases.map fun p => (p.1.eval env, ⟨p.2.tag.eval env, p.2.hash.eval env⟩) := rfl

private theorem map_tag_evalShape (env : Env VestaFp)
    (cases : List (Lin VestaFp × Ptr (Lin VestaFp))) :
    evalShape (In := ListOf Pair) env (cases.map fun p => (p.1, p.2.tag)) =
      (evalShape (In := ListOf (Both Single Ptr)) env cases).map fun p => (p.1, p.2.tag) := by
  simp [evalShape_listOf, map_evalShape_ptrCase, List.map_map, Function.comp_def]

private theorem map_hash_evalShape (env : Env VestaFp)
    (cases : List (Lin VestaFp × Ptr (Lin VestaFp))) :
    evalShape (In := ListOf Pair) env (cases.map fun p => (p.1, p.2.hash)) =
      (evalShape (In := ListOf (Both Single Ptr)) env cases).map fun p => (p.1, p.2.hash) := by
  simp [evalShape_listOf, map_evalShape_ptrCase, List.map_map, Function.comp_def]

/-- Specification of `caseSelectPtr`: unconditionally computes `weightedSumPtr cases`. -/
def caseSelectPtrSpec : Spec VestaFp H (ListOf (Both Single Ptr)) Ptr where
  post cases out := out = weightedSumPtr cases

theorem caseSelectPtr_relocVerified :
    (caseSelectPtrSpec (H := H)).RelocVerified (caseSelectPtr (H := H)) := by
  apply cwp_to_relocVerified
  intro cases
  unfold caseSelectPtr
  sym =>
    vcgen [(caseSelect_relocVerified (F := VestaFp) (H := H)).spec]
    all_goals tactic =>
      split_cmode
      all_goals
        try simp only [caseSelectPtrSpec, caseSelectSpec, weightedSumPtr,
          List.mem_map, List.map_map, Function.comp_def] at *
        first
        | done
        | exact ⟨trivial, trivial⟩
        | (intro q hq; rcases hq with ⟨p, hp, rfl⟩; grind)
        | grind

theorem caseSelectPtr_sound :
    (caseSelectPtrSpec (H := H)).Sound (caseSelectPtr (H := H)) :=
  caseSelectPtr_relocVerified.sound

theorem caseSelectPtr_complete :
    (caseSelectPtrSpec (H := H)).Complete (caseSelectPtr (H := H)) :=
  caseSelectPtr_relocVerified.complete

theorem caseSelectPtr_implements :
    (caseSelectPtrSpec (H := H)).Implements (caseSelectPtr (H := H)) :=
  caseSelectPtr_relocVerified.implements

theorem caseSelectPtr_causal :
    GadgetCausal (F := VestaFp) (H := H) (In := ListOf (Both Single Ptr)) (Out := Ptr)
      (caseSelectPtr (H := H)) :=
  caseSelectPtr_relocVerified.causal

theorem caseSelectPtr_verified :
    (caseSelectPtrSpec (H := H)).Verified (caseSelectPtr (H := H)) :=
  caseSelectPtr_relocVerified.verified

/-- Specification of `caseSelectOneHotPtr`: when `cases` is empty or its condition column sums
to `1`, computes `weightedSumPtr cases`. -/
def caseSelectOneHotPtrSpec : Spec VestaFp H (ListOf (Both Single Ptr)) Ptr where
  pre cases := cases = [] ∨ (cases.map Prod.fst).sum = 1
  post cases out := out = weightedSumPtr cases

theorem caseSelectOneHotPtr_relocVerified :
    (caseSelectOneHotPtrSpec (H := H)).RelocVerified (caseSelectOneHotPtr (H := H)) := by
  apply cwp_to_relocVerified
  intro cases
  unfold caseSelectOneHotPtr
  sym =>
    vcgen [(caseSelectOneHot_relocVerified (F := VestaFp) (H := H)).spec]
    all_goals tactic =>
      split_cmode
      all_goals
        try simp only [caseSelectOneHotPtrSpec, caseSelectOneHotSpec,
          weightedSumPtr, List.mem_map, List.map_map,
          Function.comp_def, List.map_eq_nil_iff, and_true] at *
        first
        | done
        | assumption
        | (intro q hq; rcases hq with ⟨p, hp, rfl⟩; grind)
        | grind

theorem caseSelectOneHotPtr_sound :
    (caseSelectOneHotPtrSpec (H := H)).Sound (caseSelectOneHotPtr (H := H)) :=
  caseSelectOneHotPtr_relocVerified.sound

theorem caseSelectOneHotPtr_complete :
    (caseSelectOneHotPtrSpec (H := H)).Complete (caseSelectOneHotPtr (H := H)) :=
  caseSelectOneHotPtr_relocVerified.complete

theorem caseSelectOneHotPtr_implements :
    (caseSelectOneHotPtrSpec (H := H)).Implements (caseSelectOneHotPtr (H := H)) :=
  caseSelectOneHotPtr_relocVerified.implements

theorem caseSelectOneHotPtr_causal :
    GadgetCausal (F := VestaFp) (H := H) (In := ListOf (Both Single Ptr)) (Out := Ptr)
      (caseSelectOneHotPtr (H := H)) :=
  caseSelectOneHotPtr_relocVerified.causal

theorem caseSelectOneHotPtr_verified :
    (caseSelectOneHotPtrSpec (H := H)).Verified (caseSelectOneHotPtr (H := H)) :=
  caseSelectOneHotPtr_relocVerified.verified

/-! ### `weightedSumStepOut` and `caseSelectOneHotStepOut` -/

/-- Pure weighted sum over `StepOut` records. -/
def weightedSumStepOut (cases : List (VestaFp × StepOut VestaFp)) : StepOut VestaFp :=
  ⟨weightedSumPtr (cases.map fun p => (p.1, p.2.ctrl)),
   weightedSumPtr (cases.map fun p => (p.1, p.2.env)),
   weightedSumPtr (cases.map fun p => (p.1, p.2.cont)),
   weightedSum (cases.map fun p => (p.1, p.2.isErr))⟩

theorem weightedSumStepOut_of_oneHot (cases : List (VestaFp × StepOut VestaFp))
    (j : Fin cases.length)
    (hj1 : cases[j].1 = 1)
    (hj0 : ∀ i : Fin cases.length, i ≠ j → cases[i].1 = 0) :
    weightedSumStepOut cases = cases[j].2 := by
  unfold weightedSumStepOut
  have hctrl := weightedSumPtr_of_oneHot (cases.map fun p => (p.1, p.2.ctrl))
    ⟨j.val, by simp⟩ (by simpa using hj1)
    (fun i hi => by
      have hi' : (⟨i.val, by simpa using i.isLt⟩ : Fin cases.length) ≠ j := by
        intro h; apply hi; exact Fin.ext (show i.val = j.val from congrArg Fin.val h)
      simpa using hj0 ⟨i.val, by simpa using i.isLt⟩ hi')
  have henv := weightedSumPtr_of_oneHot (cases.map fun p => (p.1, p.2.env))
    ⟨j.val, by simp⟩ (by simpa using hj1)
    (fun i hi => by
      have hi' : (⟨i.val, by simpa using i.isLt⟩ : Fin cases.length) ≠ j := by
        intro h; apply hi; exact Fin.ext (show i.val = j.val from congrArg Fin.val h)
      simpa using hj0 ⟨i.val, by simpa using i.isLt⟩ hi')
  have hcont := weightedSumPtr_of_oneHot (cases.map fun p => (p.1, p.2.cont))
    ⟨j.val, by simp⟩ (by simpa using hj1)
    (fun i hi => by
      have hi' : (⟨i.val, by simpa using i.isLt⟩ : Fin cases.length) ≠ j := by
        intro h; apply hi; exact Fin.ext (show i.val = j.val from congrArg Fin.val h)
      simpa using hj0 ⟨i.val, by simpa using i.isLt⟩ hi')
  have herr := weightedSum_of_oneHot (cases.map fun p => (p.1, p.2.isErr))
    ⟨j.val, by simp⟩ (by simpa using hj1)
    (fun i hi => by
      have hi' : (⟨i.val, by simpa using i.isLt⟩ : Fin cases.length) ≠ j := by
        intro h; apply hi; exact Fin.ext (show i.val = j.val from congrArg Fin.val h)
      simpa using hj0 ⟨i.val, by simpa using i.isLt⟩ hi')
  simp only [Fin.getElem_fin, List.getElem_map] at hctrl henv hcont herr
  rw [hctrl, henv, hcont, herr]
  rfl

private theorem map_evalShape_stepOutCase (env : Env VestaFp)
    (cases : List (Lin VestaFp × StepOut (Lin VestaFp))) :
    evalShape (In := ListOf (Both Single StepOut)) env cases =
      cases.map fun p => (p.1.eval env, evalShape (In := StepOut) env p.2) := rfl

private theorem map_ctrl_evalShape (env : Env VestaFp)
    (cases : List (Lin VestaFp × StepOut (Lin VestaFp))) :
    evalShape (In := ListOf (Both Single Ptr)) env (cases.map fun p => (p.1, p.2.ctrl)) =
      (evalShape (In := ListOf (Both Single StepOut)) env cases).map fun p => (p.1, p.2.ctrl) := by
  simp [map_evalShape_stepOutCase, List.map_map, Function.comp_def]

private theorem map_env_evalShape (env : Env VestaFp)
    (cases : List (Lin VestaFp × StepOut (Lin VestaFp))) :
    evalShape (In := ListOf (Both Single Ptr)) env (cases.map fun p => (p.1, p.2.env)) =
      (evalShape (In := ListOf (Both Single StepOut)) env cases).map fun p => (p.1, p.2.env) := by
  simp [map_evalShape_stepOutCase, List.map_map, Function.comp_def]

private theorem map_cont_evalShape (env : Env VestaFp)
    (cases : List (Lin VestaFp × StepOut (Lin VestaFp))) :
    evalShape (In := ListOf (Both Single Ptr)) env (cases.map fun p => (p.1, p.2.cont)) =
      (evalShape (In := ListOf (Both Single StepOut)) env cases).map fun p => (p.1, p.2.cont) := by
  simp [map_evalShape_stepOutCase, List.map_map, Function.comp_def]

private theorem map_isErr_evalShape (env : Env VestaFp)
    (cases : List (Lin VestaFp × StepOut (Lin VestaFp))) :
    evalShape (In := ListOf Pair) env (cases.map fun p => (p.1, p.2.isErr)) =
      (evalShape (In := ListOf (Both Single StepOut)) env cases).map fun p => (p.1, p.2.isErr) := by
  simp [evalShape_listOf, map_evalShape_stepOutCase, List.map_map, Function.comp_def]

/-- Specification of `caseSelectOneHotStepOut`: when `cases` is empty or its condition column
sums to `1`, computes `weightedSumStepOut cases`. -/
def caseSelectOneHotStepOutSpec : Spec VestaFp H (ListOf (Both Single StepOut)) StepOut where
  pre cases := cases = [] ∨ (cases.map Prod.fst).sum = 1
  post cases out := out = weightedSumStepOut cases

theorem caseSelectOneHotStepOut_relocVerified :
    (caseSelectOneHotStepOutSpec (H := H)).RelocVerified (caseSelectOneHotStepOut (H := H)) := by
  apply cwp_to_relocVerified
  intro cases
  unfold caseSelectOneHotStepOut
  sym =>
    vcgen [(caseSelectOneHot_relocVerified (F := VestaFp) (H := H)).spec,
           (caseSelectOneHotPtr_relocVerified (H := H)).spec]
    all_goals tactic =>
      split_cmode
      all_goals
        try simp only [caseSelectOneHotStepOutSpec, caseSelectOneHotPtrSpec,
          caseSelectOneHotSpec, weightedSumStepOut,
          List.mem_map, List.map_map, Function.comp_def, List.map_eq_nil_iff,
          and_true] at *
        first
        | done
        | assumption
        | (intro q hq; rcases hq with ⟨p, hp, rfl⟩; grind)
        | grind

theorem caseSelectOneHotStepOut_sound :
    (caseSelectOneHotStepOutSpec (H := H)).Sound (caseSelectOneHotStepOut (H := H)) :=
  caseSelectOneHotStepOut_relocVerified.sound

theorem caseSelectOneHotStepOut_complete :
    (caseSelectOneHotStepOutSpec (H := H)).Complete (caseSelectOneHotStepOut (H := H)) :=
  caseSelectOneHotStepOut_relocVerified.complete

theorem caseSelectOneHotStepOut_implements :
    (caseSelectOneHotStepOutSpec (H := H)).Implements (caseSelectOneHotStepOut (H := H)) :=
  caseSelectOneHotStepOut_relocVerified.implements

theorem caseSelectOneHotStepOut_causal :
    GadgetCausal (F := VestaFp) (H := H) (In := ListOf (Both Single StepOut)) (Out := StepOut)
      (caseSelectOneHotStepOut (H := H)) :=
  caseSelectOneHotStepOut_relocVerified.causal

theorem caseSelectOneHotStepOut_verified :
    (caseSelectOneHotStepOutSpec (H := H)).Verified (caseSelectOneHotStepOut (H := H)) :=
  caseSelectOneHotStepOut_relocVerified.verified

end PtrMuxGadgets

/-! ## Four-Mode Query-Logged `Std.WP` & Semantic `PoseidonPort` Coprocessor `@[spec]`s (`G2d`) -/

/-- Four-mode semantic domain for VM circuits (`G2d`), extending `CMode` with a constant
Poseidon query log `qs` in `.sound`:
- `sound env qs`: R1CS soundness assuming `QuerySub (circuitPoseidonQueries env (c.ops n)) qs`,
  so every semantic `PoseidonPort` coprocessor `@[spec]` emits `pairPermInput` / `commPermInput ∈ qs`
  directly without any syntactic `Op.enforce` gate-scraping downstream.
- `complete h env`: honest witness completeness (`Honest → ConstraintsHold ∧ post`), carrying
  exact honest advice outputs across all advice-backed openings.
- `causal false`: first-order wire causality (`OpsCausal`).
- `causal true`: relocation-safe wire causality (`OpsNoPub ∧ OpsAuxOnlyCausal`). -/
inductive VMMode (H : Type) where
  | sound (env : Env VestaFp) (qs : List (Vector VestaFp 5))
  | complete (h : H) (env : Env VestaFp)
  | causal (noPub : Bool)

/-- Forgetful projection from `VMMode` to `CMode` (dropping `qs`). -/
def VMMode.toCMode {H : Type} : VMMode H → CMode VestaFp H
  | .sound env _ => .sound env
  | .complete h env => .complete h env
  | .causal b => .causal b

/-- Four-mode query-logged weakest precondition for `Circuit VestaFp H α`. -/
def vmwp {H α : Type} (c : Circuit VestaFp H α)
    (post : α → VMMode H → Nat → Prop) (mode : VMMode H) (n : Nat) : Prop :=
  match mode with
  | .sound env qs =>
      ConstraintsHold env (c.ops n) →
      QuerySub (circuitPoseidonQueries env (c.ops n)) qs →
      post (c.output n) (.sound env qs) (n + c.size n)
  | .complete h env =>
      Honest h env n (c.ops n) →
      ConstraintsHold env (c.ops n) ∧
      post (c.output n) (.complete h env) (n + c.size n)
  | .causal false =>
      OpsCausal n (c.ops n) ∧
      post (c.output n) (.causal false) (n + c.size n)
  | .causal true =>
      Reloc.OpsNoPub (c.ops n) ∧
      Reloc.OpsAuxOnlyCausal n (c.ops n) ∧
      post (c.output n) (.causal true) (n + c.size n)

theorem vmwp_monotone {H α : Type} (c : Circuit VestaFp H α)
    {P Q : α → VMMode H → Nat → Prop} (hPQ : ∀ a m k, P a m k → Q a m k)
    (mode : VMMode H) (n : Nat) (h : vmwp c P mode n) : vmwp c Q mode n := by
  cases mode with
  | sound env qs =>
    intro hc hqs; exact hPQ _ _ _ (h hc hqs)
  | complete h' env =>
    intro hh; obtain ⟨hc, hp⟩ := h hh; exact ⟨hc, hPQ _ _ _ hp⟩
  | causal b =>
    cases b with
    | false => obtain ⟨hc, hp⟩ := h; exact ⟨hc, hPQ _ _ _ hp⟩
    | true => obtain ⟨hnp, hac, hp⟩ := h; exact ⟨hnp, hac, hPQ _ _ _ hp⟩

theorem vmwp_bind_le {H α β : Type} (c : Circuit VestaFp H α) (f : α → Circuit VestaFp H β)
    (post : β → VMMode H → Nat → Prop) (mode : VMMode H) (n : Nat)
    (hwp : vmwp c (fun a => vmwp (f a) post) mode n) :
    vmwp (c >>= f) post mode n := by
  cases mode with
  | sound env qs =>
    intro hc hqs
    rw [Circuit.ops_bind, constraintsHold_append] at hc
    have hqs1 : QuerySub (circuitPoseidonQueries env (c.ops n)) qs := fun q hq =>
      hqs q (by rw [Circuit.ops_bind]; exact mem_circuitPoseidonQueries_append_left hq)
    have hqs2 : QuerySub (circuitPoseidonQueries env ((f (c.output n)).ops (n + c.size n))) qs :=
      fun q hq => hqs q (by rw [Circuit.ops_bind]; exact mem_circuitPoseidonQueries_append_right hq)
    have hres := hwp hc.1 hqs1 hc.2 hqs2
    simpa [Circuit.output_bind, Circuit.size_bind, Nat.add_assoc] using hres
  | complete h env =>
    intro hh
    rw [Circuit.ops_bind, honest_append, Circuit.allocCount_ops] at hh
    obtain ⟨hc1, h2⟩ := hwp hh.1
    obtain ⟨hc2, hp⟩ := h2 hh.2
    refine ⟨by rw [Circuit.ops_bind, constraintsHold_append]; exact ⟨hc1, hc2⟩, ?_⟩
    simpa [Circuit.output_bind, Circuit.size_bind, Nat.add_assoc] using hp
  | causal b =>
    cases b with
    | false =>
      obtain ⟨hc1, hc2, hp⟩ := hwp
      refine ⟨by rw [Circuit.ops_bind, opsCausal_append, Circuit.allocCount_ops]; exact ⟨hc1, hc2⟩, ?_⟩
      simpa [Circuit.output_bind, Circuit.size_bind, Nat.add_assoc] using hp
    | true =>
      obtain ⟨hnp1, hac1, hnp2, hac2, hp⟩ := hwp
      refine ⟨by rw [Reloc.opsNoPub_bind]; exact ⟨hnp1, hnp2⟩,
              by rw [Reloc.opsAuxOnlyCausal_bind]; exact ⟨hac1, hac2⟩, ?_⟩
      simpa [Circuit.output_bind, Circuit.size_bind, Nat.add_assoc] using hp

private theorem cwp_mul_apply {H : Type} (a b : Lin VestaFp) (mode : CMode VestaFp H) (n : Nat)
    (hp : match mode with
      | .sound _ | .complete _ _ => True
      | .causal b' => a.wfBelow b' n ∧ b.wfBelow b' n) :
    cwp (mul (H := H) a b) (fun out cm m => match cm with
      | .sound env | .complete _ env => out.eval env = a.eval env * b.eval env
      | .causal b' => out.wfBelow b' m) mode n := by
  have h := (mul_spec (F := VestaFp) (H := H) a b
    (fun out cm m => match cm with
      | .sound env | .complete _ env => out.eval env = a.eval env * b.eval env
      | .causal b' => out.wfBelow b' m) Std.WP.EStackEnd.mk).1 mode n
  rw [wp_circuit_eq] at h
  exact h ⟨by cases mode <;> exact hp, fun _ _ _ hq => by cases mode <;> exact hq⟩

private theorem cwp_select_apply {H : Type} (cond a b : Lin VestaFp) (mode : CMode VestaFp H) (n : Nat)
    (hp : match mode with
      | .sound env | .complete _ env => IsBool (cond.eval env)
      | .causal b' => cond.wfBelow b' n ∧ a.wfBelow b' n ∧ b.wfBelow b' n) :
    cwp (select (H := H) cond a b) (fun out cm m => match cm with
      | .sound env | .complete _ env =>
          out.eval env = if cond.eval env = 1 then a.eval env else b.eval env
      | .causal b' => out.wfBelow b' m) mode n := by
  have h := (select_spec (F := VestaFp) (H := H) cond a b
    (fun out cm m => match cm with
      | .sound env | .complete _ env =>
          out.eval env = if cond.eval env = 1 then a.eval env else b.eval env
      | .causal b' => out.wfBelow b' m) Std.WP.EStackEnd.mk).1 mode n
  rw [wp_circuit_eq] at h
  exact h ⟨by cases mode <;> simpa [IsBool] using hp, fun _ _ _ hq => by cases mode <;> exact hq⟩

private theorem cwp_materialize_apply {H : Type} (a : Lin VestaFp) (label : String)
    (mode : CMode VestaFp H) (n : Nat)
    (hp : match mode with
      | .sound _ | .complete _ _ => True
      | .causal b' => a.wfBelow b' n) :
    cwp (materialize (H := H) a label) (fun out cm m => match cm with
      | .sound env | .complete _ env => out.eval env = a.eval env
      | .causal b' => out.wfBelow b' m) mode n := by
  have h := (materialize_spec (F := VestaFp) (H := H) a label
    (fun out cm m => match cm with
      | .sound env | .complete _ env => out.eval env = a.eval env
      | .causal b' => out.wfBelow b' m) Std.WP.EStackEnd.mk).1 mode n
  rw [wp_circuit_eq] at h
  exact h ⟨by cases mode <;> exact hp, fun _ _ _ hq => by cases mode <;> exact hq⟩

private theorem cwp_condAssertEq_apply {H : Type} (cond a b : Lin VestaFp) (label : String)
    (mode : CMode VestaFp H) (n : Nat)
    (hp : match mode with
      | .sound _ => True
      | .complete _ env => cond.eval env ≠ 0 → a.eval env = b.eval env
      | .causal b' => cond.wfBelow b' n ∧ a.wfBelow b' n ∧ b.wfBelow b' n) :
    cwp (condAssertEq (H := H) cond a b label) (fun _ cm _ => match cm with
      | .sound env | .complete _ env => cond.eval env ≠ 0 → a.eval env = b.eval env
      | .causal _ => True) mode n := by
  have h := (condAssertEq_spec (F := VestaFp) (H := H) cond a b label
    (fun _ cm _ => match cm with
      | .sound env | .complete _ env => cond.eval env ≠ 0 → a.eval env = b.eval env
      | .causal _ => True) Std.WP.EStackEnd.mk).1 mode n
  rw [wp_circuit_eq] at h
  exact h ⟨by
    cases mode with
    | sound _ => trivial
    | complete _ _ => exact hp
    | causal b' =>
      cases b' with
      | false => trivial
      | true => exact ⟨hp.1.1, hp.2.1.1, hp.2.2.1⟩,
    fun _ _ hq => by cases mode <;> exact hq⟩

private theorem cwp_allocN_apply {H : Type} (k : Nat) (gen : H → Env VestaFp → Vector VestaFp k)
    (mode : CMode VestaFp H) (n : Nat)
    (hp : match mode with
      | .sound _ | .complete _ _ => True
      | .causal b' => GenWf b' n gen) :
    cwp (allocN (H := H) k gen) (fun ws cm m => match cm with
      | .sound _ => True
      | .complete h env =>
          (∀ (i : Nat) (hi : i < k), ws[i].eval env = (gen h env)[i]) ∧
            evalShape (In := Vec k) env ws = gen h env
      | .causal b' => AllWires.all (T := Vec k) (Lin.wfBelow b' m) ws) mode n := by
  have h := (allocN_spec (F := VestaFp) (H := H) k gen
    (fun ws cm m => match cm with
      | .sound _ => True
      | .complete h env =>
          (∀ (i : Nat) (hi : i < k), ws[i].eval env = (gen h env)[i]) ∧
            evalShape (In := Vec k) env ws = gen h env
      | .causal b' => AllWires.all (T := Vec k) (Lin.wfBelow b' m) ws) Std.WP.EStackEnd.mk).1 mode n
  rw [wp_circuit_eq] at h
  exact h ⟨by cases mode <;> exact hp, fun _ _ _ hq => by cases mode <;> exact hq⟩

theorem vm_wfBelow_mono' {F : Type} {b : Bool} {n m : Nat} {l : Lin F}
    (hl : l.wfBelow b n) (hnm : n ≤ m) : l.wfBelow b m :=
  Lin.wfBelow_mono hnm hl

theorem vm_noPub_of_wfBelow {F : Type} {n : Nat} {l : Lin F} (hl : l.wfBelow true n) : l.noPub :=
  hl.1

macro "solve_wfBelow_atom" : tactic =>
  `(tactic|
    (try simp only [Lin.wfBelow_const, Lin.wfBelow_one, Lin.wfBelow_zero, Lin.wfBelow_add,
      Lin.wfBelow_sub, Lin.wfBelow_scale, Lin.noPub_const, Lin.noPub_one, Lin.noPub_zero,
      Lin.noPub_add, Lin.noPub_sub, Lin.noPub_scale, true_and, and_true]) <;>
    (repeat' (first
      | exact trivial
      | (change Lin.wfBelow _ _ _
         apply vm_wfBelow_mono'; assumption; omega)
      | (change Lin.noPub _
         apply vm_noPub_of_wfBelow; assumption)
      | apply And.intro)) <;> done)

/-- Case-split any `VMMode H` hypothesis in the local context into its 4 concrete modes
(`.sound env qs`, `.complete h env`, `.causal false`, `.causal true`). -/
syntax (name := splitVMModeTactic) "split_vmmode" : tactic

/-- Recursively destructure all local hypotheses that are nested conjunctions of
`Lin.wfBelow _ _ _` and `True`, leaving `∀` continuations and non-wf hypotheses untouched. -/
syntax (name := destructWfTactic) "destruct_wf" : tactic

meta section
open Lean Meta Elab Tactic in
@[tactic splitVMModeTactic]
def elabSplitVMModeTactic : Tactic := fun _ => do
  withMainContext do
    let mvarId ← getMainGoal
    let lctx ← getLCtx
    for decl in lctx do
      if decl.isImplementationDetail then continue
      let ty ← instantiateMVars decl.type
      if ty.getAppFn.constName? == some ``LurkProofs.VM.VMMode then
        let subgoals ← mvarId.cases decl.fvarId
        let mut out : List MVarId := []
        for sg in subgoals do
          if sg.ctorName == ``LurkProofs.VM.VMMode.causal && sg.fields.size > 0 then
            let bFVar := sg.fields[0]!.fvarId!
            let bSubgoals ← sg.mvarId.cases bFVar
            for bsg in bSubgoals do
              out := out ++ [bsg.mvarId]
          else
            out := out ++ [sg.mvarId]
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
      let lctx ← getLCtx
      for decl in lctx do
        if decl.isImplementationDetail then continue
        let ty ← instantiateMVars decl.type
        if ty.and?.isSome && isWfConjExpr ty then
          let subgoals ← mvarId.cases decl.fvarId
          replaceMainGoal (subgoals.toList.map (·.mvarId))
          return true
      return false
end

namespace VMWP

scoped instance (priority := high) instWPVMCircuit {H α : Type} :
    Std.WP.WP (Circuit VestaFp H α) α (VMMode H → Nat → Prop) Std.WP.EStackEnd where
  trans c := { apply := fun post _ => vmwp c post }
  trans_monotone c := fun _ _ _ _ _ hpost mode n h =>
    vmwp_monotone c (fun a m k hp => hpost a m k hp) mode n h

scoped instance (priority := high) instWPMonadVMCircuit {H : Type} :
    Std.WP.WPMonad (Circuit VestaFp H) (VMMode H → Nat → Prop) Std.WP.EStackEnd where
  toWP _ := instWPVMCircuit
  pure_le_wp_pure a post _ mode n hp := by
    cases mode with
    | sound env qs => intro _ _; simpa [vmwp] using hp
    | complete h env =>
      intro _
      refine ⟨by simp [Circuit.ops_pure], by simpa [vmwp] using hp⟩
    | causal b =>
      cases b with
      | false =>
        exact ⟨by simp [Circuit.ops_pure], by simpa [vmwp] using hp⟩
      | true =>
        exact ⟨Reloc.opsNoPub_pure n a, Reloc.opsAuxOnlyCausal_pure n a, by simpa [vmwp] using hp⟩
  bind_le_wp_bind c f post _ mode n hwp :=
    vmwp_bind_le c f post mode n hwp

theorem wp_vm_eq {H α : Type} (c : Circuit VestaFp H α)
    (post : α → VMMode H → Nat → Prop) (eposts : Std.WP.EStackEnd) :
    Std.WP.wp c post eposts = vmwp c post := rfl

@[scoped spec] theorem seqRight_vm_spec {H α β : Type}
    (c1 : Circuit VestaFp H α) (c2 : Circuit VestaFp H β)
    (post : β → VMMode H → Nat → Prop) (eposts : Std.WP.EStackEnd) :
    Std.WP.Triple (c1 *> c2)
      (Std.WP.wp (c1 >>= fun _ => c2) post eposts)
      post eposts := by
  constructor; intro mode n h; exact h

@[scoped spec] theorem scope_vm_spec {H α : Type} (name : String) (c : Circuit VestaFp H α)
    (post : α → VMMode H → Nat → Prop) (eposts : Std.WP.EStackEnd) :
    Std.WP.Triple (scope name c)
      (Std.WP.wp c post eposts)
      post eposts := by
  constructor
  intro mode n hpre
  rw [wp_vm_eq] at hpre ⊢
  cases mode with
  | sound env qs =>
    intro hc hqs
    rw [constraintsHold_scope] at hc
    have hqs' : QuerySub (circuitPoseidonQueries env (c.ops n)) qs := fun q hq =>
      hqs q (mem_circuitPoseidonQueries_scope hq)
    simpa [output_scope, size_scope] using hpre hc hqs'
  | complete h env =>
    intro hh
    rw [honest_scope] at hh
    obtain ⟨hc, hp⟩ := hpre hh
    exact ⟨by rw [constraintsHold_scope]; exact hc, by simpa [output_scope, size_scope] using hp⟩
  | causal b =>
    cases b with
    | false =>
      obtain ⟨hc, hp⟩ := hpre
      exact ⟨by rw [opsCausal_scope]; exact hc, by simpa [output_scope, size_scope] using hp⟩
    | true =>
      obtain ⟨hnp, hac, hp⟩ := hpre
      exact ⟨(Reloc.opsNoPub_scope (F := VestaFp) n name c).mpr hnp,
        (Reloc.opsAuxOnlyCausal_scope (F := VestaFp) n name c).mpr hac,
        by simpa [output_scope, size_scope] using hp⟩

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
  constructor
  intro mode n ⟨hpre, hcont⟩
  rw [wp_vm_eq]
  cases mode with
  | sound env qs =>
    intro hc _
    exact hcont ((g x).output n) (n + (g x).size n) (Nat.le_add_right n _)
      (hv.sound n env x hpre hc)
  | complete h env =>
    intro hh
    have hc := hv.complete n h env x hpre.1 hpre.2 hh
    have hpost := hv.sound n env x hpre.1 hc
    exact ⟨hc, hcont ((g x).output n) (n + (g x).size n) (Nat.le_add_right n _) hpost⟩
  | causal b =>
    cases b with
    | false =>
      have ⟨hc, hout⟩ := hv.causal n x (LawfulShape.all_wfBelow_false_iff.mp hpre)
      exact ⟨hc, hcont ((g x).output n) (n + (g x).size n) (Nat.le_add_right n _)
        (LawfulShape.all_wfBelow_false_iff.mpr hout)⟩
    | true =>
      exact ⟨hv.noPub_ops n x hpre, hv.auxOnlyCausal n x hpre,
        hcont ((g x).output n) (n + (g x).size n) (Nat.le_add_right n _)
          (hv.out_wfBelow n x hpre)⟩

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
          | .complete h env =>
              A.pre (evalShape env x) ∧ A.prop (evalShape env x) ∧ A.advice h (evalShape env x)
          | .causal b => AllWires.all (Lin.wfBelow b n) x) ∧
        ∀ m, n ≤ m →
          (match mode with
            | .sound env _ | .complete _ env => A.prop (evalShape env x)
            | .causal _ => True) →
          post () mode m)
      post eposts := by
  constructor
  intro mode n ⟨hpre, hcont⟩
  rw [wp_vm_eq]
  cases mode with
  | sound env qs =>
    intro hc _
    exact hcont (n + (g x).size n) (Nat.le_add_right n _) (hv.sound n env x hpre hc)
  | complete h env =>
    intro hh
    have hc := hv.complete n h env x hpre.1 hpre.2.1 hpre.2.2 hh
    have hprop := hv.sound n env x hpre.1 hc
    exact ⟨hc, hcont (n + (g x).size n) (Nat.le_add_right n _) hprop⟩
  | causal b =>
    cases b with
    | false =>
      exact ⟨(hv.causal n x (LawfulShape.all_wfBelow_false_iff.mp hpre)).1,
        hcont (n + (g x).size n) (Nat.le_add_right n _) trivial⟩
    | true =>
      exact ⟨hv.noPub_ops n x hpre, hv.auxOnlyCausal n x hpre,
        hcont (n + (g x).size n) (Nat.le_add_right n _) trivial⟩

/-- Lift any `cwp` implication into a `VMMode` `Std.WP.Triple`. -/
theorem vmTriple_of_cwp {H α : Type} {c : Circuit VestaFp H α}
    {P : CMode VestaFp H → Nat → Prop}
    {Q : α → CMode VestaFp H → Nat → Prop}
    (ht : ∀ mode n, P mode n → cwp c Q mode n)
    (post : α → VMMode H → Nat → Prop) (eposts : Std.WP.EStackEnd) :
    Std.WP.Triple c
      (fun mode n =>
        P mode.toCMode n ∧
        ∀ out m, n ≤ m → Q out mode.toCMode m → post out mode m)
      post eposts := by
  constructor
  intro mode n ⟨hpre, hcont⟩
  rw [wp_vm_eq]
  have hrun := ht mode.toCMode n hpre
  cases mode with
  | sound env qs =>
    intro hc _
    exact hcont (c.output n) (n + c.size n) (Nat.le_add_right n _) (hrun hc)
  | complete h env =>
    intro hh
    obtain ⟨hc, hq⟩ := hrun hh
    exact ⟨hc, hcont (c.output n) (n + c.size n) (Nat.le_add_right n _) hq⟩
  | causal b =>
    cases b with
    | false =>
      obtain ⟨hc, hq⟩ := hrun
      exact ⟨hc, hcont (c.output n) (n + c.size n) (Nat.le_add_right n _) hq⟩
    | true =>
      obtain ⟨hnp, hac, hq⟩ := hrun
      exact ⟨hnp, hac, hcont (c.output n) (n + c.size n) (Nat.le_add_right n _) hq⟩

/-! ### Lifted Core & VM Primitive `@[scoped spec]` Triples over `VMMode` -/

@[scoped spec] theorem mul_vmSpec {H : Type} (a b : Lin VestaFp)
    (post : Lin VestaFp → VMMode H → Nat → Prop) (eposts : Std.WP.EStackEnd) :
    Std.WP.Triple (mul (H := H) a b)
      (fun mode n =>
        (match mode with
          | .sound _ _ | .complete _ _ => True
          | .causal b' => a.wfBelow b' n ∧ b.wfBelow b' n) ∧
        ∀ out m, n ≤ m →
          (match mode with
            | .sound env _ | .complete _ env => out.eval env = a.eval env * b.eval env
            | .causal b' => out.wfBelow b' m) →
          post out mode m)
      post eposts := by
  have h := vmTriple_of_cwp (cwp_mul_apply (H := H) a b) post eposts
  constructor; intro mode n ⟨hp, hc⟩
  exact h.1 mode n ⟨by cases mode <;> exact hp,
    fun out m hle hq => hc out m hle (by cases mode <;> exact hq)⟩

@[scoped spec] theorem select_vmSpec {H : Type} (cond a b : Lin VestaFp)
    (post : Lin VestaFp → VMMode H → Nat → Prop) (eposts : Std.WP.EStackEnd) :
    Std.WP.Triple (select (H := H) cond a b)
      (fun mode n =>
        (match mode with
          | .sound env _ | .complete _ env => IsBool (cond.eval env)
          | .causal b' => cond.wfBelow b' n ∧ a.wfBelow b' n ∧ b.wfBelow b' n) ∧
        ∀ out m, n ≤ m →
          (match mode with
            | .sound env _ | .complete _ env =>
                out.eval env = if cond.eval env = 1 then a.eval env else b.eval env
            | .causal b' => out.wfBelow b' m) →
          post out mode m)
      post eposts := by
  have h := vmTriple_of_cwp (cwp_select_apply (H := H) cond a b) post eposts
  constructor; intro mode n ⟨hp, hc⟩
  exact h.1 mode n ⟨by cases mode <;> exact hp,
    fun out m hle hq => hc out m hle (by cases mode <;> exact hq)⟩

@[scoped spec] theorem materialize_vmSpec {H : Type} (a : Lin VestaFp) (label : String)
    (post : Lin VestaFp → VMMode H → Nat → Prop) (eposts : Std.WP.EStackEnd) :
    Std.WP.Triple (materialize (H := H) a label)
      (fun mode n =>
        (match mode with
          | .sound _ _ | .complete _ _ => True
          | .causal b' => a.wfBelow b' n) ∧
        ∀ out m, n ≤ m →
          (match mode with
            | .sound env _ | .complete _ env => out.eval env = a.eval env
            | .causal b' => out.wfBelow b' m) →
          post out mode m)
      post eposts := by
  have h := vmTriple_of_cwp (cwp_materialize_apply (H := H) a label) post eposts
  constructor; intro mode n ⟨hp, hc⟩
  exact h.1 mode n ⟨by cases mode <;> exact hp,
    fun out m hle hq => hc out m hle (by cases mode <;> exact hq)⟩

@[scoped spec] theorem condAssertEq_vmSpec {H : Type} (cond a b : Lin VestaFp) (label : String)
    (post : Unit → VMMode H → Nat → Prop) (eposts : Std.WP.EStackEnd) :
    Std.WP.Triple (condAssertEq (H := H) cond a b label)
      (fun mode n =>
        (match mode with
          | .sound _ _ => True
          | .complete _ env => cond.eval env ≠ 0 → a.eval env = b.eval env
          | .causal b' => cond.wfBelow b' n ∧ a.wfBelow b' n ∧ b.wfBelow b' n) ∧
        ∀ m, n ≤ m →
          (match mode with
            | .sound env _ | .complete _ env => cond.eval env ≠ 0 → a.eval env = b.eval env
            | .causal _ => True) →
          post () mode m)
      post eposts := by
  have h := vmTriple_of_cwp (cwp_condAssertEq_apply (H := H) cond a b label) post eposts
  constructor; intro mode n ⟨hp, hc⟩
  exact h.1 mode n ⟨by cases mode <;> exact hp,
    fun _ m hle hq => hc m hle (by cases mode <;> exact hq)⟩

@[scoped spec] theorem isEqual_vmSpec {H : Type} (a b : Lin VestaFp)
    (post : Lin VestaFp → VMMode H → Nat → Prop) (eposts : Std.WP.EStackEnd) :
    Std.WP.Triple (isEqual (H := H) a b)
      (fun mode n =>
        (match mode with
          | .sound _ _ => True
          | .complete _ _ => True ∧ True
          | .causal b' => a.wfBelow b' n ∧ b.wfBelow b' n) ∧
        ∀ out m, n ≤ m →
          (match mode with
            | .sound env _ | .complete _ env =>
                out.eval env = if a.eval env = b.eval env then 1 else 0
            | .causal b' => out.wfBelow b' m) →
          post out mode m)
      post eposts :=
  relocVerified_vmSpec (isEqual_relocVerified (F := VestaFp) (H := H)) (a, b) post eposts

@[scoped spec] theorem isZero_vmSpec {H : Type} (a : Lin VestaFp)
    (post : Lin VestaFp → VMMode H → Nat → Prop) (eposts : Std.WP.EStackEnd) :
    Std.WP.Triple (isZero (H := H) a)
      (fun mode n =>
        (match mode with
          | .sound _ _ => True
          | .complete _ _ => True ∧ True
          | .causal b' => a.wfBelow b' n) ∧
        ∀ out m, n ≤ m →
          (match mode with
            | .sound env _ | .complete _ env => out.eval env = if a.eval env = 0 then 1 else 0
            | .causal b' => out.wfBelow b' m) →
          post out mode m)
      post eposts :=
  relocVerified_vmSpec (isZero_relocVerified (F := VestaFp) (H := H)) a post eposts

@[scoped spec] theorem boolAnd_vmSpec {H : Type} (a b : Lin VestaFp)
    (post : Lin VestaFp → VMMode H → Nat → Prop) (eposts : Std.WP.EStackEnd) :
    Std.WP.Triple (boolAnd (H := H) a b)
      (fun mode n =>
        (match mode with
          | .sound env _ => IsBool (a.eval env) ∧ IsBool (b.eval env)
          | .complete _ env => (IsBool (a.eval env) ∧ IsBool (b.eval env)) ∧ True
          | .causal b' => a.wfBelow b' n ∧ b.wfBelow b' n) ∧
        ∀ out m, n ≤ m →
          (match mode with
            | .sound env _ | .complete _ env =>
                out.eval env = if a.eval env = 1 ∧ b.eval env = 1 then 1 else 0
            | .causal b' => out.wfBelow b' m) →
          post out mode m)
      post eposts :=
  relocVerified_vmSpec (boolAnd_relocVerified (F := VestaFp) (H := H)) (a, b) post eposts

@[scoped spec] theorem divUnchecked_vmSpec {H : Type} (a b : Lin VestaFp)
    (post : Lin VestaFp → VMMode H → Nat → Prop) (eposts : Std.WP.EStackEnd) :
    Std.WP.Triple (divUnchecked (H := H) a b)
      (fun mode n =>
        (match mode with
          | .sound env _ => b.eval env ≠ 0
          | .complete _ env => b.eval env ≠ 0 ∧ True
          | .causal b' => a.wfBelow b' n ∧ b.wfBelow b' n) ∧
        ∀ out m, n ≤ m →
          (match mode with
            | .sound env _ | .complete _ env => out.eval env = a.eval env / b.eval env
            | .causal b' => out.wfBelow b' m) →
          post out mode m)
      post eposts :=
  relocVerified_vmSpec (divUnchecked_relocVerified (F := VestaFp) (H := H)) (a, b) post eposts

@[scoped spec] theorem condSwap_vmSpec {H : Type} (cond a b : Lin VestaFp)
    (post : Lin VestaFp × Lin VestaFp → VMMode H → Nat → Prop) (eposts : Std.WP.EStackEnd) :
    Std.WP.Triple (condSwap (H := H) cond a b)
      (fun mode n =>
        (match mode with
          | .sound env _ => IsBool (cond.eval env)
          | .complete _ env => IsBool (cond.eval env) ∧ True
          | .causal b' => cond.wfBelow b' n ∧ a.wfBelow b' n ∧ b.wfBelow b' n) ∧
        ∀ out m, n ≤ m →
          (match mode with
            | .sound env _ | .complete _ env =>
                (out.1.eval env, out.2.eval env) =
                  if cond.eval env = 1 then (b.eval env, a.eval env) else (a.eval env, b.eval env)
            | .causal b' => out.1.wfBelow b' m ∧ out.2.wfBelow b' m) →
          post out mode m)
      post eposts :=
  relocVerified_vmSpec (condSwap_relocVerified (F := VestaFp) (H := H)) (cond, a, b) post eposts

@[scoped spec] theorem assertOneHotStrict_vmSpec {H : Type} (xs : List (Lin VestaFp))
    (post : Unit → VMMode H → Nat → Prop) (eposts : Std.WP.EStackEnd) :
    Std.WP.Triple (assertOneHotStrict (H := H) xs)
      (fun mode n =>
        (match mode with
          | .sound _ _ => True
          | .complete _ env =>
              (∀ x ∈ xs.map (Lin.eval env), IsBool x) ∧ (xs.map (Lin.eval env)).sum = 1 ∧
              xs.length ≤ FieldModel.modulus VestaFp
          | .causal b' => ∀ x ∈ xs, x.wfBelow b' n) ∧
        ∀ m, n ≤ m →
          (match mode with
            | .sound env _ | .complete _ env =>
                (∀ x ∈ xs.map (Lin.eval env), IsBool x) ∧ (xs.map (Lin.eval env)).sum = 1 ∧
                xs.length ≤ FieldModel.modulus VestaFp
            | .causal _ => True) →
          post () mode m)
      post eposts := by
  have h := assertRelocVerified_vmSpec (assertOneHotStrict_relocVerified (F := VestaFp) (H := H)) xs post eposts
  constructor; intro mode n ⟨hp, hc⟩
  exact h.1 mode n ⟨by
    cases mode with
    | sound env qs => trivial
    | complete h' env =>
      have hmap : evalShape (In := ListOf Single) env xs = xs.map (Lin.eval env) := rfl
      refine ⟨trivial, ?_, trivial⟩
      simpa [assertOneHotStrictSpec, hmap, List.length_map] using hp
    | causal b' => exact hp,
    fun m hle hq => hc m hle (by
      cases mode with
      | sound env qs =>
        have hmap : evalShape (In := ListOf Single) env xs = xs.map (Lin.eval env) := rfl
        simpa [assertOneHotStrictSpec, hmap, List.length_map] using hq
      | complete h' env =>
        have hmap : evalShape (In := ListOf Single) env xs = xs.map (Lin.eval env) := rfl
        simpa [assertOneHotStrictSpec, hmap, List.length_map] using hq
      | causal _ => trivial)⟩

@[scoped spec] theorem caseSelect_vmSpec {H : Type} (cases : List (Lin VestaFp × Lin VestaFp))
    (post : Lin VestaFp → VMMode H → Nat → Prop) (eposts : Std.WP.EStackEnd) :
    Std.WP.Triple (caseSelect (H := H) cases)
      (fun mode n =>
        (match mode with
          | .sound _ _ => True
          | .complete _ _ => True ∧ True
          | .causal b' => AllWires.all (T := ListOf Pair) (Lin.wfBelow b' n) cases) ∧
        ∀ out m, n ≤ m →
          (match mode with
            | .sound env _ | .complete _ env =>
                out.eval env = weightedSum (evalShape (In := ListOf Pair) env cases)
            | .causal b' => out.wfBelow b' m) →
          post out mode m)
      post eposts :=
  relocVerified_vmSpec (caseSelect_relocVerified (F := VestaFp) (H := H)) cases post eposts

@[scoped spec] theorem caseSelectOneHot_vmSpec {H : Type} (cases : List (Lin VestaFp × Lin VestaFp))
    (post : Lin VestaFp → VMMode H → Nat → Prop) (eposts : Std.WP.EStackEnd) :
    Std.WP.Triple (caseSelectOneHot (H := H) cases)
      (fun mode n =>
        (match mode with
          | .sound env _ =>
              (caseSelectOneHotSpec (F := VestaFp) (H := H)).pre
                (evalShape (In := ListOf Pair) env cases)
          | .complete _ env =>
              (caseSelectOneHotSpec (F := VestaFp) (H := H)).pre
                (evalShape (In := ListOf Pair) env cases) ∧ True
          | .causal b' => AllWires.all (T := ListOf Pair) (Lin.wfBelow b' n) cases) ∧
        ∀ out m, n ≤ m →
          (match mode with
            | .sound env _ | .complete _ env =>
                out.eval env = weightedSum (evalShape (In := ListOf Pair) env cases)
            | .causal b' => out.wfBelow b' m) →
          post out mode m)
      post eposts :=
  relocVerified_vmSpec (caseSelectOneHot_relocVerified (F := VestaFp) (H := H)) cases post eposts

@[scoped spec] theorem selectPtr_vmSpec {H : Type} (cond : Lin VestaFp) (a b : Ptr (Lin VestaFp))
    (post : Ptr (Lin VestaFp) → VMMode H → Nat → Prop) (eposts : Std.WP.EStackEnd) :
    Std.WP.Triple (VM.selectPtr (H := H) cond a b)
      (fun mode n =>
        (match mode with
          | .sound env _ => IsBool (cond.eval env)
          | .complete _ env => IsBool (cond.eval env) ∧ True
          | .causal b' =>
              cond.wfBelow b' n ∧
              AllWires.all (T := Ptr) (Lin.wfBelow b' n) a ∧
              AllWires.all (T := Ptr) (Lin.wfBelow b' n) b) ∧
        ∀ out m, n ≤ m →
          (match mode with
            | .sound env _ | .complete _ env =>
                evalShape (In := Ptr) env out =
                  if cond.eval env = 1 then evalShape (In := Ptr) env a
                  else evalShape (In := Ptr) env b
            | .causal b' => AllWires.all (T := Ptr) (Lin.wfBelow b' m) out) →
          post out mode m)
      post eposts :=
  relocVerified_vmSpec (selectPtr_relocVerified (H := H)) (cond, a, b) post eposts

@[scoped spec] theorem caseSelectPtr_vmSpec {H : Type}
    (cases : List (Lin VestaFp × Ptr (Lin VestaFp)))
    (post : Ptr (Lin VestaFp) → VMMode H → Nat → Prop) (eposts : Std.WP.EStackEnd) :
    Std.WP.Triple (caseSelectPtr (H := H) cases)
      (fun mode n =>
        (match mode with
          | .sound _ _ => True
          | .complete _ _ => True ∧ True
          | .causal b' => AllWires.all (T := ListOf (Both Single Ptr)) (Lin.wfBelow b' n) cases) ∧
        ∀ out m, n ≤ m →
          (match mode with
            | .sound env _ | .complete _ env =>
                evalShape (In := Ptr) env out =
                  weightedSumPtr (evalShape (In := ListOf (Both Single Ptr)) env cases)
            | .causal b' => AllWires.all (T := Ptr) (Lin.wfBelow b' m) out) →
          post out mode m)
      post eposts :=
  relocVerified_vmSpec (caseSelectPtr_relocVerified (H := H)) cases post eposts

@[scoped spec] theorem caseSelectOneHotPtr_vmSpec {H : Type}
    (cases : List (Lin VestaFp × Ptr (Lin VestaFp)))
    (post : Ptr (Lin VestaFp) → VMMode H → Nat → Prop) (eposts : Std.WP.EStackEnd) :
    Std.WP.Triple (caseSelectOneHotPtr (H := H) cases)
      (fun mode n =>
        (match mode with
          | .sound env _ =>
              (caseSelectOneHotPtrSpec (H := H)).pre
                (evalShape (In := ListOf (Both Single Ptr)) env cases)
          | .complete _ env =>
              (caseSelectOneHotPtrSpec (H := H)).pre
                (evalShape (In := ListOf (Both Single Ptr)) env cases) ∧ True
          | .causal b' => AllWires.all (T := ListOf (Both Single Ptr)) (Lin.wfBelow b' n) cases) ∧
        ∀ out m, n ≤ m →
          (match mode with
            | .sound env _ | .complete _ env =>
                evalShape (In := Ptr) env out =
                  weightedSumPtr (evalShape (In := ListOf (Both Single Ptr)) env cases)
            | .causal b' => AllWires.all (T := Ptr) (Lin.wfBelow b' m) out) →
          post out mode m)
      post eposts :=
  relocVerified_vmSpec (caseSelectOneHotPtr_relocVerified (H := H)) cases post eposts

@[scoped spec] theorem caseSelectOneHotStepOut_vmSpec {H : Type}
    (cases : List (Lin VestaFp × StepOut (Lin VestaFp)))
    (post : StepOut (Lin VestaFp) → VMMode H → Nat → Prop) (eposts : Std.WP.EStackEnd) :
    Std.WP.Triple (caseSelectOneHotStepOut (H := H) cases)
      (fun mode n =>
        (match mode with
          | .sound env _ =>
              (caseSelectOneHotStepOutSpec (H := H)).pre
                (evalShape (In := ListOf (Both Single StepOut)) env cases)
          | .complete _ env =>
              (caseSelectOneHotStepOutSpec (H := H)).pre
                (evalShape (In := ListOf (Both Single StepOut)) env cases) ∧ True
          | .causal b' => AllWires.all (T := ListOf (Both Single StepOut)) (Lin.wfBelow b' n) cases) ∧
        ∀ out m, n ≤ m →
          (match mode with
            | .sound env _ | .complete _ env =>
                evalShape (In := StepOut) env out =
                  weightedSumStepOut (evalShape (In := ListOf (Both Single StepOut)) env cases)
            | .causal b' => AllWires.all (T := StepOut) (Lin.wfBelow b' m) out) →
          post out mode m)
      post eposts :=
  relocVerified_vmSpec (caseSelectOneHotStepOut_relocVerified (H := H)) cases post eposts

@[scoped spec] theorem u64Truncate_vmSpec {H : Type} (active x : Lin VestaFp)
    (post : Lin VestaFp → VMMode H → Nat → Prop) (eposts : Std.WP.EStackEnd) :
    Std.WP.Triple (u64Truncate (H := H) active x 255)
      (fun mode n =>
        (match mode with
          | .sound env _ => IsBool (active.eval env)
          | .complete _ env => IsBool (active.eval env) ∧ True
          | .causal b' => active.wfBelow b' n ∧ x.wfBelow b' n) ∧
        ∀ out m, n ≤ m →
          (match mode with
            | .sound env _ | .complete _ env =>
                out.eval env =
                  if active.eval env = 1 then VestaFp.ofNat ((x.eval env).toNat % 2 ^ 64) else 0
            | .causal b' => out.wfBelow b' m) →
          post out mode m)
      post eposts :=
  relocVerified_vmSpec
    (u64Truncate_relocVerified (F := VestaFp) (H := H) 255 (by omega)
      vestaFp_mod_ge_64 vestaFp_mod_le_255) (active, x) post eposts

@[scoped spec] theorem u64ArithPool_vmSpec {H : Type}
    (actAdd actSub actMul actDiv a b subA subB : Lin VestaFp)
    (post : Lin VestaFp × Lin VestaFp × Lin VestaFp → VMMode H → Nat → Prop)
    (eposts : Std.WP.EStackEnd) :
    Std.WP.Triple (u64ArithPool (H := H) actAdd actSub actMul actDiv a b subA subB)
      (fun mode n =>
        (match mode with
          | .sound env _ =>
              (u64ArithPoolSpec (F := VestaFp) (H := H)).pre
                ((actAdd.eval env, actSub.eval env, actMul.eval env, actDiv.eval env),
                 (a.eval env, b.eval env, subA.eval env, subB.eval env))
          | .complete _ env =>
              (u64ArithPoolSpec (F := VestaFp) (H := H)).pre
                ((actAdd.eval env, actSub.eval env, actMul.eval env, actDiv.eval env),
                 (a.eval env, b.eval env, subA.eval env, subB.eval env)) ∧ True
          | .causal b' =>
              (actAdd.wfBelow b' n ∧ actSub.wfBelow b' n ∧ actMul.wfBelow b' n ∧ actDiv.wfBelow b' n) ∧
              (a.wfBelow b' n ∧ b.wfBelow b' n ∧ subA.wfBelow b' n ∧ subB.wfBelow b' n)) ∧
        ∀ out m, n ≤ m →
          (match mode with
            | .sound env _ | .complete _ env =>
                (u64ArithPoolSpec (F := VestaFp) (H := H)).post
                  ((actAdd.eval env, actSub.eval env, actMul.eval env, actDiv.eval env),
                   (a.eval env, b.eval env, subA.eval env, subB.eval env))
                  (out.1.eval env, out.2.1.eval env, out.2.2.eval env)
            | .causal b' =>
                out.1.wfBelow b' m ∧ out.2.1.wfBelow b' m ∧ out.2.2.wfBelow b' m) →
          post out mode m)
      post eposts :=
  relocVerified_vmSpec
    (u64ArithPool_relocVerified (F := VestaFp) (H := H) vestaFp_mod_ge_129)
    ((actAdd, actSub, actMul, actDiv), (a, b, subA, subB)) post eposts

@[scoped spec] theorem condAssertValTag_vmSpec {H : Type} (active tag : Lin VestaFp)
    (post : Unit → VMMode H → Nat → Prop) (eposts : Std.WP.EStackEnd) :
    Std.WP.Triple (condAssertValTag (H := H) active tag)
      (fun mode n =>
        (match mode with
          | .sound env _ => IsBool (active.eval env)
          | .complete _ env =>
              IsBool (active.eval env) ∧ (active.eval env = 1 → (tag.eval env).toNat < 8)
          | .causal b' => active.wfBelow b' n ∧ tag.wfBelow b' n) ∧
        ∀ m, n ≤ m →
          (match mode with
            | .sound env _ | .complete _ env => active.eval env = 1 → (tag.eval env).toNat < 8
            | .causal _ => True) →
          post () mode m)
      post eposts := by
  have h := relocVerified_vmSpec
    (condAssertValTag_relocVerified (F := VestaFp) (H := H) vestaFp_mod_ge_3)
    (active, tag) post eposts
  constructor; intro mode n ⟨hp, hc⟩
  exact h.1 mode n ⟨hp, fun _ m hle hq => hc m hle (by cases mode <;> exact hq)⟩

@[scoped spec] theorem condAssertNilCanon_vmSpec {H : Type}
    (active : Lin VestaFp) (p : Ptr (Lin VestaFp))
    (post : Unit → VMMode H → Nat → Prop) (eposts : Std.WP.EStackEnd) :
    Std.WP.Triple (condAssertNilCanon (H := H) active p)
      (fun mode n =>
        (match mode with
          | .sound env _ => IsBool (active.eval env)
          | .complete _ env =>
              IsBool (active.eval env) ∧
              (active.eval env = 1 → p.tag.eval env = 0 → p.hash.eval env = 0)
          | .causal b' => active.wfBelow b' n ∧ AllWires.all (T := Ptr) (Lin.wfBelow b' n) p) ∧
        ∀ m, n ≤ m →
          (match mode with
            | .sound env _ | .complete _ env =>
                active.eval env = 1 → p.tag.eval env = 0 → p.hash.eval env = 0
            | .causal _ => True) →
          post () mode m)
      post eposts := by
  have h := relocVerified_vmSpec
    (condAssertNilCanon_relocVerified (F := VestaFp) (H := H))
    (active, p) post eposts
  constructor; intro mode n ⟨hp, hc⟩
  exact h.1 mode n ⟨hp, fun _ m hle hq => hc m hle (by cases mode <;> exact hq)⟩

@[scoped spec] theorem condU64HashGate_vmSpec {H : Type}
    (active : Lin VestaFp) (u64Tag : VestaFp) (p : Ptr (Lin VestaFp))
    (post : Lin VestaFp → VMMode H → Nat → Prop) (eposts : Std.WP.EStackEnd) :
    Std.WP.Triple (condU64HashGate (H := H) active u64Tag p)
      (fun mode n =>
        (match mode with
          | .sound env _ => IsBool (active.eval env)
          | .complete _ env => IsBool (active.eval env) ∧ True
          | .causal b' => active.wfBelow b' n ∧ AllWires.all (T := Ptr) (Lin.wfBelow b' n) p) ∧
        ∀ out m, n ≤ m →
          (match mode with
            | .sound env _ | .complete _ env =>
                out.eval env =
                  if active.eval env = 1 ∧ p.tag.eval env = u64Tag then p.hash.eval env else 0
            | .causal b' => out.wfBelow b' m) →
          post out mode m)
      post eposts :=
  relocVerified_vmSpec
    (condU64HashGate_relocVerified (F := VestaFp) (H := H) u64Tag) (active, p) post eposts

@[scoped spec] theorem allocN_vmSpec {H : Type} (k : Nat) (gen : H → Env VestaFp → Vector VestaFp k)
    (post : Vector (Lin VestaFp) k → VMMode H → Nat → Prop) (eposts : Std.WP.EStackEnd) :
    Std.WP.Triple (allocN k gen)
      (fun mode n =>
        (match mode with
          | .sound _ _ | .complete _ _ => True
          | .causal b' => GenWf b' n gen) ∧
        ∀ ws m, n ≤ m →
          (match mode with
            | .sound _ _ => True
            | .complete h env =>
                (∀ (i : Nat) (hi : i < k), ws[i].eval env = (gen h env)[i]) ∧
                  evalShape (In := Vec k) env ws = gen h env
            | .causal b' => AllWires.all (T := Vec k) (Lin.wfBelow b' m) ws) →
          post ws mode m)
      post eposts := by
  have h := vmTriple_of_cwp (cwp_allocN_apply (H := H) k gen) post eposts
  constructor; intro mode n ⟨hp, hc⟩
  exact h.1 mode n ⟨by cases mode <;> exact hp,
    fun ws m hle hq => hc ws m hle (by cases mode <;> exact hq)⟩

/-! ### Semantic `PoseidonPort` Coprocessor `@[scoped spec]` Triples (`G2d`) -/

/-- Semantic `PoseidonPort` triple for `poseidonPermCompactGadget`: records the 5-lane input
directly into `qs` whenever lane 0 carries an active Lurk domain tag, isolating all `Op.enforce`
details behind a single coprocessor boundary. -/
@[scoped spec] theorem poseidonPermCompactGadget_vmSpec {H : Type}
    (state : Vector (Lin VestaFp) 5)
    (post : Vector (Lin VestaFp) 5 → VMMode H → Nat → Prop) (eposts : Std.WP.EStackEnd) :
    Std.WP.Triple (poseidonPermCompactGadget (H := H) Lang.poseidonT5Params state)
      (fun mode n =>
        (match mode with
          | .sound _ _ | .complete _ _ => True
          | .causal b' => AllWires.all (T := Vec 5) (Lin.wfBelow b' n) state) ∧
        ∀ out m, n ≤ m →
          (match mode with
            | .sound env qs =>
                evalShape (In := Vec 5) env out =
                  poseidonPerm Lang.poseidonT5Params (evalShape (In := Vec 5) env state) ∧
                (IsActiveDomainTag (state[0].eval env) →
                  #v[state[0].eval env, state[1].eval env, state[2].eval env,
                     state[3].eval env, state[4].eval env] ∈ qs)
            | .complete _ env =>
                evalShape (In := Vec 5) env out =
                  poseidonPerm Lang.poseidonT5Params (evalShape (In := Vec 5) env state)
            | .causal b' =>
                AllWires.all (T := Vec 5) (Lin.wfBelow b' m) out) →
          post out mode m)
      post eposts := by
  have hv := poseidonPermCompactGadget_relocVerified (F := VestaFp) (H := H) Lang.poseidonT5Params
  constructor; intro mode n ⟨hpre, hcont⟩; rw [wp_vm_eq]
  cases mode with
  | sound env qs =>
    intro hc hqs
    exact hcont _ _ (Nat.le_add_right n _)
      ⟨hv.sound n env state trivial hc,
       fun htag => hqs _ (poseidonPermCompactGadget_query_mem (H := H) n env state htag)⟩
  | complete h env =>
    intro hh
    have hc := hv.complete n h env state trivial trivial hh
    exact ⟨hc, hcont _ _ (Nat.le_add_right n _) (hv.sound n env state trivial hc)⟩
  | causal b' =>
    cases b' with
    | false =>
      have ⟨hc, hout⟩ := hv.causal n state (LawfulShape.all_wfBelow_false_iff.mp hpre)
      exact ⟨hc, hcont _ _ (Nat.le_add_right n _) (LawfulShape.all_wfBelow_false_iff.mpr hout)⟩
    | true =>
      exact ⟨hv.noPub_ops n state hpre, hv.auxOnlyCausal n state hpre,
        hcont _ _ (Nat.le_add_right n _) (hv.out_wfBelow n state hpre)⟩

@[scoped spec] theorem poseidonHashPtrsCompact_vmSpec {H : Type}
    (a b : Ptr (Lin VestaFp))
    (post : Lin VestaFp → VMMode H → Nat → Prop) (eposts : Std.WP.EStackEnd) :
    Std.WP.Triple (poseidonHashPtrsCompact (H := H) Lang.poseidonT5Params a b)
      (fun mode n =>
        (match mode with
          | .sound _ _ | .complete _ _ => True
          | .causal b' =>
              AllWires.all (T := Ptr) (Lin.wfBelow b' n) a ∧
              AllWires.all (T := Ptr) (Lin.wfBelow b' n) b) ∧
        ∀ out m, n ≤ m →
          (match mode with
            | .sound env qs =>
                out.eval env = Lang.hashPair (evalShape (In := Ptr) env a) (evalShape (In := Ptr) env b) ∧
                pairPermInput (evalShape (In := Ptr) env a) (evalShape (In := Ptr) env b) ∈ qs
            | .complete _ env =>
                out.eval env = Lang.hashPair (evalShape (In := Ptr) env a) (evalShape (In := Ptr) env b)
            | .causal b' => out.wfBelow b' m) →
          post out mode m)
      post eposts := by
  have hv := poseidonHashPtrsCompact_relocVerified (F := VestaFp) (H := H) Lang.poseidonT5Params
  constructor; intro mode n ⟨hpre, hcont⟩; rw [wp_vm_eq]
  cases mode with
  | sound env qs =>
    have hvm : vmwp (poseidonHashPtrsCompact (H := H) Lang.poseidonT5Params a b)
        (fun out cm m => match cm with
          | .sound env' qs' =>
              n ≤ m ∧
              out.eval env' = Lang.hashPair (evalShape (In := Ptr) env' a) (evalShape (In := Ptr) env' b) ∧
              pairPermInput (evalShape (In := Ptr) env' a) (evalShape (In := Ptr) env' b) ∈ qs'
          | _ => True) (.sound env qs) n := by
      have ht : Std.WP.Triple (poseidonHashPtrsCompact (H := H) Lang.poseidonT5Params a b)
          (fun cm k => cm = .sound env qs ∧ k = n)
          (fun out cm m => match cm with
            | .sound env' qs' =>
                n ≤ m ∧
                out.eval env' = Lang.hashPair (evalShape (In := Ptr) env' a) (evalShape (In := Ptr) env' b) ∧
                pairPermInput (evalShape (In := Ptr) env' a) (evalShape (In := Ptr) env' b) ∈ qs'
            | _ => True) Std.WP.EStackEnd.mk := by
        unfold poseidonHashPtrsCompact
        sym =>
          vcgen [scope_vm_spec, poseidonPermCompactGadget_vmSpec]
          all_goals tactic =>
            have hEq := (by assumption : _ = VMMode.sound env qs ∧ _ = n)
            rcases hEq with ⟨rfl, rfl⟩
            first
            | (dsimp only at *; done)
            | (dsimp only at *
               have hP := (by assumption : evalShape (In := Vec 5) env _ = _ ∧ _)
               refine ⟨by omega, ?_, ?_⟩
               · have h1 := congrArg (fun v : Vector VestaFp 5 => v[1]) hP.1
                 simpa [Lang.hashPair, poseidonHashPtrs, poseidonHash4, evalShape_vec, evalShape_ptr, Lin.eval_const] using h1
               · simpa [pairPermInput, evalShape_ptr, Lin.eval_const] using hP.2 (Or.inl (by simp)))
      exact ht.1 (.sound env qs) n ⟨rfl, rfl⟩
    intro hc hqs
    obtain ⟨hle, hev, hmem⟩ := hvm hc hqs
    exact hcont _ _ hle ⟨hev, hmem⟩
  | complete h env =>
    intro hh
    have hc := hv.complete n h env (a, b) trivial trivial hh
    exact ⟨hc, hcont _ _ (Nat.le_add_right n _) (hv.sound n env (a, b) trivial hc)⟩
  | causal b' =>
    cases b' with
    | false =>
      have ⟨hc, hout⟩ := hv.causal n (a, b) (LawfulShape.all_wfBelow_false_iff.mp hpre)
      exact ⟨hc, hcont _ _ (Nat.le_add_right n _) (LawfulShape.all_wfBelow_false_iff.mpr hout)⟩
    | true =>
      exact ⟨hv.noPub_ops n (a, b) hpre, hv.auxOnlyCausal n (a, b) hpre,
        hcont _ _ (Nat.le_add_right n _) (hv.out_wfBelow n (a, b) hpre)⟩

@[scoped spec] theorem poseidonCommHashCompact_vmSpec {H : Type}
    (secret : Lin VestaFp) (payload : Ptr (Lin VestaFp))
    (post : Lin VestaFp → VMMode H → Nat → Prop) (eposts : Std.WP.EStackEnd) :
    Std.WP.Triple (poseidonCommHashCompact (H := H) Lang.poseidonT5Params secret payload)
      (fun mode n =>
        (match mode with
          | .sound _ _ | .complete _ _ => True
          | .causal b' => secret.wfBelow b' n ∧ AllWires.all (T := Ptr) (Lin.wfBelow b' n) payload) ∧
        ∀ out m, n ≤ m →
          (match mode with
            | .sound env qs =>
                out.eval env = Lang.poseidonCommHash (secret.eval env) (evalShape (In := Ptr) env payload) ∧
                commPermInput (secret.eval env) (evalShape (In := Ptr) env payload) ∈ qs
            | .complete _ env =>
                out.eval env = Lang.poseidonCommHash (secret.eval env) (evalShape (In := Ptr) env payload)
            | .causal b' => out.wfBelow b' m) →
          post out mode m)
      post eposts := by
  have hv := poseidonCommHashCompact_relocVerified (F := VestaFp) (H := H) Lang.poseidonT5Params
  constructor; intro mode n ⟨hpre, hcont⟩; rw [wp_vm_eq]
  cases mode with
  | sound env qs =>
    have hvm : vmwp (poseidonCommHashCompact (H := H) Lang.poseidonT5Params secret payload)
        (fun out cm m => match cm with
          | .sound env' qs' =>
              n ≤ m ∧
              out.eval env' = Lang.poseidonCommHash (secret.eval env') (evalShape (In := Ptr) env' payload) ∧
              commPermInput (secret.eval env') (evalShape (In := Ptr) env' payload) ∈ qs'
          | _ => True) (.sound env qs) n := by
      have ht : Std.WP.Triple (poseidonCommHashCompact (H := H) Lang.poseidonT5Params secret payload)
          (fun cm k => cm = .sound env qs ∧ k = n)
          (fun out cm m => match cm with
            | .sound env' qs' =>
                n ≤ m ∧
                out.eval env' = Lang.poseidonCommHash (secret.eval env') (evalShape (In := Ptr) env' payload) ∧
                commPermInput (secret.eval env') (evalShape (In := Ptr) env' payload) ∈ qs'
            | _ => True) Std.WP.EStackEnd.mk := by
        unfold poseidonCommHashCompact
        sym =>
          vcgen [scope_vm_spec, poseidonPermCompactGadget_vmSpec]
          all_goals tactic =>
            have hEq := (by assumption : _ = VMMode.sound env qs ∧ _ = n)
            rcases hEq with ⟨rfl, rfl⟩
            first
            | (dsimp only at *; done)
            | (dsimp only at *
               have hP := (by assumption : evalShape (In := Vec 5) env _ = _ ∧ _)
               refine ⟨by omega, ?_, ?_⟩
               · have h1 := congrArg (fun v : Vector VestaFp 5 => v[1]) hP.1
                 simpa [Lang.poseidonCommHash, evalShape_vec, evalShape_ptr, Lin.eval_const, Lin.eval_zero] using h1
               · simpa [commPermInput, evalShape_ptr, Lin.eval_const, Lin.eval_zero] using hP.2 (Or.inr (Or.inl (by simp))))
      exact ht.1 (.sound env qs) n ⟨rfl, rfl⟩
    intro hc hqs
    obtain ⟨hle, hev, hmem⟩ := hvm hc hqs
    exact hcont _ _ hle ⟨hev, hmem⟩
  | complete h env =>
    intro hh
    have hc := hv.complete n h env (secret, payload) trivial trivial hh
    exact ⟨hc, hcont _ _ (Nat.le_add_right n _) (hv.sound n env (secret, payload) trivial hc)⟩
  | causal b' =>
    cases b' with
    | false =>
      have ⟨hc, hout⟩ := hv.causal n (secret, payload) (LawfulShape.all_wfBelow_false_iff.mp hpre)
      exact ⟨hc, hcont _ _ (Nat.le_add_right n _) (LawfulShape.all_wfBelow_false_iff.mpr hout)⟩
    | true =>
      exact ⟨hv.noPub_ops n (secret, payload) hpre, hv.auxOnlyCausal n (secret, payload) hpre,
        hcont _ _ (Nat.le_add_right n _) (hv.out_wfBelow n (secret, payload) hpre)⟩

@[scoped spec] theorem condUnconsPair_vmSpec {H : Type} (proj : H → Store)
    (active : Lin VestaFp) (expectedTag : VestaFp) (p : Ptr (Lin VestaFp))
    (post : Ptr (Lin VestaFp) × Ptr (Lin VestaFp) → VMMode H → Nat → Prop)
    (eposts : Std.WP.EStackEnd) :
    Std.WP.Triple (condUnconsPair (H := H) proj Lang.poseidonT5Params active expectedTag p)
      (fun mode n =>
        (match mode with
          | .sound _ _ => True
          | .complete h env =>
              active.eval env = 0 ∨
              (active.eval env = 1 ∧ p.tag.eval env = expectedTag ∧
                ∃ a b, (proj h).pairs[p.hash.eval env]? = some (a, b) ∧
                  Lang.hashPair a b = p.hash.eval env)
          | .causal b' => active.wfBelow b' n ∧ AllWires.all (T := Ptr) (Lin.wfBelow b' n) p) ∧
        ∀ out m, n ≤ m →
          (match mode with
            | .sound env qs =>
                (active.eval env = 1 →
                  p.tag.eval env = expectedTag ∧
                  Lang.hashPair (evalShape (In := Ptr) env out.1) (evalShape (In := Ptr) env out.2) =
                    p.hash.eval env) ∧
                pairPermInput (evalShape (In := Ptr) env out.1) (evalShape (In := Ptr) env out.2) ∈ qs
            | .complete h env =>
                (active.eval env = 1 →
                  p.tag.eval env = expectedTag ∧
                  Lang.hashPair (evalShape (In := Ptr) env out.1) (evalShape (In := Ptr) env out.2) =
                    p.hash.eval env) ∧
                (∀ a b, active.eval env = 1 →
                  (proj h).pairs[p.hash.eval env]? = some (a, b) →
                  evalShape (In := Ptr) env out.1 = a ∧ evalShape (In := Ptr) env out.2 = b)
            | .causal b' =>
                AllWires.all (T := Ptr) (Lin.wfBelow b' m) out.1 ∧
                AllWires.all (T := Ptr) (Lin.wfBelow b' m) out.2) →
          post out mode m)
      post eposts := by
  have hv := condUnconsPair_relocVerified (F := VestaFp) (H := H) proj Lang.poseidonT5Params expectedTag
  constructor; intro mode n ⟨hpre, hcont⟩; rw [wp_vm_eq]
  cases mode with
  | sound env qs =>
    have hvm : vmwp (condUnconsPair (H := H) proj Lang.poseidonT5Params active expectedTag p)
        (fun out cm m => match cm with
          | .sound env' qs' =>
              n ≤ m ∧
              (active.eval env' = 1 →
                p.tag.eval env' = expectedTag ∧
                Lang.hashPair (evalShape (In := Ptr) env' out.1) (evalShape (In := Ptr) env' out.2) =
                  p.hash.eval env') ∧
              pairPermInput (evalShape (In := Ptr) env' out.1) (evalShape (In := Ptr) env' out.2) ∈ qs'
          | _ => True) (.sound env qs) n := by
      have ht : Std.WP.Triple (condUnconsPair (H := H) proj Lang.poseidonT5Params active expectedTag p)
          (fun cm k => cm = .sound env qs ∧ k = n)
          (fun out cm m => match cm with
            | .sound env' qs' =>
                n ≤ m ∧
                (active.eval env' = 1 →
                  p.tag.eval env' = expectedTag ∧
                  Lang.hashPair (evalShape (In := Ptr) env' out.1) (evalShape (In := Ptr) env' out.2) =
                    p.hash.eval env') ∧
                pairPermInput (evalShape (In := Ptr) env' out.1) (evalShape (In := Ptr) env' out.2) ∈ qs'
            | _ => True) Std.WP.EStackEnd.mk := by
        unfold condUnconsPair
        sym =>
          vcgen [scope_vm_spec, seqRight_vm_spec, allocN_vmSpec, poseidonHashPtrsCompact_vmSpec, condAssertEq_vmSpec]
          all_goals tactic =>
            have hEq := (by assumption : _ = VMMode.sound env qs ∧ _ = n)
            rcases hEq with ⟨rfl, rfl⟩
            first
            | (dsimp only at *; done)
            | (dsimp only at *
               have hP := (by assumption : h.eval env = Lang.hashPair _ _ ∧ _)
               have hT := (by assumption : active.eval env ≠ 0 → p.tag.eval env = (Lin.const expectedTag).eval env)
               have hH := (by assumption : active.eval env ≠ 0 → h.eval env = p.hash.eval env)
               refine ⟨by omega, fun hact => ⟨?_, ?_⟩, hP.2⟩
               · simpa [Lin.eval_const] using hT (by rw [hact]; exact one_ne_zero)
               · rw [← hP.1]; exact hH (by rw [hact]; exact one_ne_zero))
      exact ht.1 (.sound env qs) n ⟨rfl, rfl⟩
    intro hc hqs
    obtain ⟨hle, hpost, hmem⟩ := hvm hc hqs
    exact hcont _ _ hle ⟨hpost, hmem⟩
  | complete h env =>
    intro hh
    have hc := hv.complete n h env (active, p) trivial hpre hh
    have hpost := hv.sound n env (active, p) trivial hc
    have hhon : ∀ a b, active.eval env = 1 → (proj h).pairs[p.hash.eval env]? = some (a, b) →
        evalShape (In := Ptr) env ((condUnconsPair proj Lang.poseidonT5Params active expectedTag p).output n).1 = a ∧
        evalShape (In := Ptr) env ((condUnconsPair proj Lang.poseidonT5Params active expectedTag p).output n).2 = b := by
      intro a b hact hpair
      have hOut := condUnconsPair_honest_output (F := VestaFp) (H := H) proj Lang.poseidonT5Params
        expectedTag n h env active p a b hact hpair hh
      exact ⟨congrArg Prod.fst hOut, congrArg Prod.snd hOut⟩
    exact ⟨hc, hcont _ _ (Nat.le_add_right n _) ⟨hpost, hhon⟩⟩
  | causal b' =>
    cases b' with
    | false =>
      have ⟨hc, hout⟩ := hv.causal n (active, p) (LawfulShape.all_wfBelow_false_iff.mp hpre)
      exact ⟨hc, hcont _ _ (Nat.le_add_right n _) (LawfulShape.all_wfBelow_false_iff.mpr hout)⟩
    | true =>
      exact ⟨hv.noPub_ops n (active, p) hpre, hv.auxOnlyCausal n (active, p) hpre,
        hcont _ _ (Nat.le_add_right n _) (hv.out_wfBelow n (active, p) hpre)⟩

@[scoped spec] theorem condUnconsHash_vmSpec {H : Type} (proj : H → Store)
    (active pHash : Lin VestaFp)
    (post : Ptr (Lin VestaFp) × Ptr (Lin VestaFp) → VMMode H → Nat → Prop)
    (eposts : Std.WP.EStackEnd) :
    Std.WP.Triple (condUnconsHash (H := H) proj Lang.poseidonT5Params active pHash)
      (fun mode n =>
        (match mode with
          | .sound _ _ => True
          | .complete h env =>
              active.eval env = 0 ∨
              (active.eval env = 1 ∧
                ∃ a b, (proj h).pairs[pHash.eval env]? = some (a, b) ∧
                  Lang.hashPair a b = pHash.eval env)
          | .causal b' => active.wfBelow b' n ∧ pHash.wfBelow b' n) ∧
        ∀ out m, n ≤ m →
          (match mode with
            | .sound env qs =>
                (active.eval env = 1 →
                  Lang.hashPair (evalShape (In := Ptr) env out.1) (evalShape (In := Ptr) env out.2) =
                    pHash.eval env) ∧
                pairPermInput (evalShape (In := Ptr) env out.1) (evalShape (In := Ptr) env out.2) ∈ qs
            | .complete h env =>
                (active.eval env = 1 →
                  Lang.hashPair (evalShape (In := Ptr) env out.1) (evalShape (In := Ptr) env out.2) =
                    pHash.eval env) ∧
                (∀ a b, active.eval env = 1 →
                  (proj h).pairs[pHash.eval env]? = some (a, b) →
                  evalShape (In := Ptr) env out.1 = a ∧ evalShape (In := Ptr) env out.2 = b)
            | .causal b' =>
                AllWires.all (T := Ptr) (Lin.wfBelow b' m) out.1 ∧
                AllWires.all (T := Ptr) (Lin.wfBelow b' m) out.2) →
          post out mode m)
      post eposts := by
  have hv := condUnconsHash_relocVerified (F := VestaFp) (H := H) proj Lang.poseidonT5Params
  constructor; intro mode n ⟨hpre, hcont⟩; rw [wp_vm_eq]
  cases mode with
  | sound env qs =>
    have hvm : vmwp (condUnconsHash (H := H) proj Lang.poseidonT5Params active pHash)
        (fun out cm m => match cm with
          | .sound env' qs' =>
              n ≤ m ∧
              (active.eval env' = 1 →
                Lang.hashPair (evalShape (In := Ptr) env' out.1) (evalShape (In := Ptr) env' out.2) =
                  pHash.eval env') ∧
              pairPermInput (evalShape (In := Ptr) env' out.1) (evalShape (In := Ptr) env' out.2) ∈ qs'
          | _ => True) (.sound env qs) n := by
      have ht : Std.WP.Triple (condUnconsHash (H := H) proj Lang.poseidonT5Params active pHash)
          (fun cm k => cm = .sound env qs ∧ k = n)
          (fun out cm m => match cm with
            | .sound env' qs' =>
                n ≤ m ∧
                (active.eval env' = 1 →
                  Lang.hashPair (evalShape (In := Ptr) env' out.1) (evalShape (In := Ptr) env' out.2) =
                    pHash.eval env') ∧
                pairPermInput (evalShape (In := Ptr) env' out.1) (evalShape (In := Ptr) env' out.2) ∈ qs'
            | _ => True) Std.WP.EStackEnd.mk := by
        unfold condUnconsHash
        sym =>
          vcgen [scope_vm_spec, seqRight_vm_spec, allocN_vmSpec, poseidonHashPtrsCompact_vmSpec, condAssertEq_vmSpec]
          all_goals tactic =>
            have hEq := (by assumption : _ = VMMode.sound env qs ∧ _ = n)
            rcases hEq with ⟨rfl, rfl⟩
            first
            | (dsimp only at *; done)
            | (dsimp only at *
               have hP := (by assumption : h.eval env = Lang.hashPair _ _ ∧ _)
               have hH := (by assumption : active.eval env ≠ 0 → h.eval env = pHash.eval env)
               refine ⟨by omega, fun hact => ?_, hP.2⟩
               rw [← hP.1]; exact hH (by rw [hact]; exact one_ne_zero))
      exact ht.1 (.sound env qs) n ⟨rfl, rfl⟩
    intro hc hqs
    obtain ⟨hle, hpost, hmem⟩ := hvm hc hqs
    exact hcont _ _ hle ⟨hpost, hmem⟩
  | complete h env =>
    intro hh
    have hc := hv.complete n h env (active, pHash) trivial hpre hh
    have hpost := hv.sound n env (active, pHash) trivial hc
    have hhon : ∀ a b, active.eval env = 1 → (proj h).pairs[pHash.eval env]? = some (a, b) →
        evalShape (In := Ptr) env ((condUnconsHash proj Lang.poseidonT5Params active pHash).output n).1 = a ∧
        evalShape (In := Ptr) env ((condUnconsHash proj Lang.poseidonT5Params active pHash).output n).2 = b := by
      intro a b hact hpair
      have hOut := condUnconsHash_honest_output (F := VestaFp) (H := H) proj Lang.poseidonT5Params
        n h env active pHash a b hact hpair hh
      exact ⟨congrArg Prod.fst hOut, congrArg Prod.snd hOut⟩
    exact ⟨hc, hcont _ _ (Nat.le_add_right n _) ⟨hpost, hhon⟩⟩
  | causal b' =>
    cases b' with
    | false =>
      have ⟨hc, hout⟩ := hv.causal n (active, pHash) (LawfulShape.all_wfBelow_false_iff.mp hpre)
      exact ⟨hc, hcont _ _ (Nat.le_add_right n _) (LawfulShape.all_wfBelow_false_iff.mpr hout)⟩
    | true =>
      exact ⟨hv.noPub_ops n (active, pHash) hpre, hv.auxOnlyCausal n (active, pHash) hpre,
        hcont _ _ (Nat.le_add_right n _) (hv.out_wfBelow n (active, pHash) hpre)⟩

@[scoped spec] theorem condOpenComm_vmSpec {H : Type} (proj : H → Store)
    (active digest : Lin VestaFp)
    (post : Lin VestaFp × Ptr (Lin VestaFp) → VMMode H → Nat → Prop)
    (eposts : Std.WP.EStackEnd) :
    Std.WP.Triple (condOpenComm (H := H) proj Lang.poseidonT5Params active digest)
      (fun mode n =>
        (match mode with
          | .sound _ _ => True
          | .complete h env =>
              active.eval env = 0 ∨
              (active.eval env = 1 ∧
                ∃ s p, (proj h).comms[digest.eval env]? = some (s, p) ∧
                  Lang.poseidonCommHash s p = digest.eval env)
          | .causal b' => active.wfBelow b' n ∧ digest.wfBelow b' n) ∧
        ∀ out m, n ≤ m →
          (match mode with
            | .sound env qs =>
                (active.eval env = 1 →
                  Lang.poseidonCommHash (out.1.eval env) (evalShape (In := Ptr) env out.2) =
                    digest.eval env) ∧
                commPermInput (out.1.eval env) (evalShape (In := Ptr) env out.2) ∈ qs
            | .complete h env =>
                (active.eval env = 1 →
                  Lang.poseidonCommHash (out.1.eval env) (evalShape (In := Ptr) env out.2) =
                    digest.eval env) ∧
                (∀ s p, active.eval env = 1 →
                  (proj h).comms[digest.eval env]? = some (s, p) →
                  out.1.eval env = s ∧ evalShape (In := Ptr) env out.2 = p)
            | .causal b' =>
                out.1.wfBelow b' m ∧ AllWires.all (T := Ptr) (Lin.wfBelow b' m) out.2) →
          post out mode m)
      post eposts := by
  have hv := condOpenComm_relocVerified (F := VestaFp) (H := H) proj Lang.poseidonT5Params
  constructor; intro mode n ⟨hpre, hcont⟩; rw [wp_vm_eq]
  cases mode with
  | sound env qs =>
    have hvm : vmwp (condOpenComm (H := H) proj Lang.poseidonT5Params active digest)
        (fun out cm m => match cm with
          | .sound env' qs' =>
              n ≤ m ∧
              (active.eval env' = 1 →
                Lang.poseidonCommHash (out.1.eval env') (evalShape (In := Ptr) env' out.2) =
                  digest.eval env') ∧
              commPermInput (out.1.eval env') (evalShape (In := Ptr) env' out.2) ∈ qs'
          | _ => True) (.sound env qs) n := by
      have ht : Std.WP.Triple (condOpenComm (H := H) proj Lang.poseidonT5Params active digest)
          (fun cm k => cm = .sound env qs ∧ k = n)
          (fun out cm m => match cm with
            | .sound env' qs' =>
                n ≤ m ∧
                (active.eval env' = 1 →
                  Lang.poseidonCommHash (out.1.eval env') (evalShape (In := Ptr) env' out.2) =
                    digest.eval env') ∧
                commPermInput (out.1.eval env') (evalShape (In := Ptr) env' out.2) ∈ qs'
            | _ => True) Std.WP.EStackEnd.mk := by
        unfold condOpenComm
        sym =>
          vcgen [scope_vm_spec, seqRight_vm_spec, allocN_vmSpec, poseidonCommHashCompact_vmSpec, condAssertEq_vmSpec]
          all_goals tactic =>
            have hEq := (by assumption : _ = VMMode.sound env qs ∧ _ = n)
            rcases hEq with ⟨rfl, rfl⟩
            first
            | (dsimp only at *; done)
            | (dsimp only at *
               have hP := (by assumption : h.eval env = Lang.poseidonCommHash _ _ ∧ _)
               have hH := (by assumption : active.eval env ≠ 0 → h.eval env = digest.eval env)
               refine ⟨by omega, fun hact => ?_, hP.2⟩
               rw [← hP.1]; exact hH (by rw [hact]; exact one_ne_zero))
      exact ht.1 (.sound env qs) n ⟨rfl, rfl⟩
    intro hc hqs
    obtain ⟨hle, hpost, hmem⟩ := hvm hc hqs
    exact hcont _ _ hle ⟨hpost, hmem⟩
  | complete h env =>
    intro hh
    have hc := hv.complete n h env (active, digest) trivial hpre hh
    have hpost := hv.sound n env (active, digest) trivial hc
    have hhon : ∀ s p, active.eval env = 1 → (proj h).comms[digest.eval env]? = some (s, p) →
        ((condOpenComm proj Lang.poseidonT5Params active digest).output n).1.eval env = s ∧
        evalShape (In := Ptr) env ((condOpenComm proj Lang.poseidonT5Params active digest).output n).2 = p := by
      intro s p hact hcomm
      have hOut := condOpenComm_honest_output (F := VestaFp) (H := H) proj Lang.poseidonT5Params
        n h env active digest s p hact hcomm hh
      exact ⟨congrArg Prod.fst hOut, congrArg Prod.snd hOut⟩
    exact ⟨hc, hcont _ _ (Nat.le_add_right n _) ⟨hpost, hhon⟩⟩
  | causal b' =>
    cases b' with
    | false =>
      have ⟨hc, hout⟩ := hv.causal n (active, digest) (LawfulShape.all_wfBelow_false_iff.mp hpre)
      exact ⟨hc, hcont _ _ (Nat.le_add_right n _) (LawfulShape.all_wfBelow_false_iff.mpr hout)⟩
    | true =>
      exact ⟨hv.noPub_ops n (active, digest) hpre, hv.auxOnlyCausal n (active, digest) hpre,
        hcont _ _ (Nat.le_add_right n _) (hv.out_wfBelow n (active, digest) hpre)⟩

@[scoped spec] theorem condUnconsOrHash_vmSpec {H : Type} (proj : H → Store)
    (activeUncons pHash : Lin VestaFp) (a b : Ptr (Lin VestaFp))
    (post : Ptr (Lin VestaFp) × Ptr (Lin VestaFp) × Lin VestaFp → VMMode H → Nat → Prop)
    (eposts : Std.WP.EStackEnd) :
    Std.WP.Triple (condUnconsOrHash (H := H) proj Lang.poseidonT5Params activeUncons pHash a b)
      (fun mode n =>
        (match mode with
          | .sound env _ => IsBool (activeUncons.eval env)
          | .complete h env =>
              IsBool (activeUncons.eval env) ∧
              (activeUncons.eval env = 0 ∨
                (activeUncons.eval env = 1 ∧
                  ∃ x y, (proj h).pairs[pHash.eval env]? = some (x, y) ∧
                    Lang.hashPair x y = pHash.eval env))
          | .causal b' =>
              activeUncons.wfBelow b' n ∧ pHash.wfBelow b' n ∧
              AllWires.all (T := Ptr) (Lin.wfBelow b' n) a ∧
              AllWires.all (T := Ptr) (Lin.wfBelow b' n) b) ∧
        ∀ out m, n ≤ m →
          (match mode with
            | .sound env qs =>
                (activeUncons.eval env = 1 →
                  Lang.hashPair (evalShape (In := Ptr) env out.1)
                    (evalShape (In := Ptr) env out.2.1) = pHash.eval env) ∧
                (activeUncons.eval env = 0 →
                  out.2.2.eval env =
                    Lang.hashPair (evalShape (In := Ptr) env a) (evalShape (In := Ptr) env b)) ∧
                (activeUncons.eval env = 1 →
                  pairPermInput (evalShape (In := Ptr) env out.1)
                    (evalShape (In := Ptr) env out.2.1) ∈ qs)
            | .complete h env =>
                (activeUncons.eval env = 1 →
                  Lang.hashPair (evalShape (In := Ptr) env out.1)
                    (evalShape (In := Ptr) env out.2.1) = pHash.eval env) ∧
                (activeUncons.eval env = 0 →
                  out.2.2.eval env =
                    Lang.hashPair (evalShape (In := Ptr) env a) (evalShape (In := Ptr) env b)) ∧
                (∀ x y, activeUncons.eval env = 1 →
                  (proj h).pairs[pHash.eval env]? = some (x, y) →
                  evalShape (In := Ptr) env out.1 = x ∧ evalShape (In := Ptr) env out.2.1 = y)
            | .causal b' =>
                AllWires.all (T := Ptr) (Lin.wfBelow b' m) out.1 ∧
                AllWires.all (T := Ptr) (Lin.wfBelow b' m) out.2.1 ∧
                out.2.2.wfBelow b' m) →
          post out mode m)
      post eposts := by
  have hv := condUnconsOrHash_relocVerified (F := VestaFp) (H := H) proj Lang.poseidonT5Params
  constructor; intro mode n ⟨hpre, hcont⟩; rw [wp_vm_eq]
  cases mode with
  | sound env qs =>
    have hvm : vmwp (condUnconsOrHash (H := H) proj Lang.poseidonT5Params activeUncons pHash a b)
        (fun out cm m => match cm with
          | .sound env' qs' =>
              n ≤ m ∧
              (activeUncons.eval env' = 1 →
                Lang.hashPair (evalShape (In := Ptr) env' out.1)
                  (evalShape (In := Ptr) env' out.2.1) = pHash.eval env') ∧
              (activeUncons.eval env' = 0 →
                out.2.2.eval env' =
                  Lang.hashPair (evalShape (In := Ptr) env' a) (evalShape (In := Ptr) env' b)) ∧
              (activeUncons.eval env' = 1 →
                pairPermInput (evalShape (In := Ptr) env' out.1)
                  (evalShape (In := Ptr) env' out.2.1) ∈ qs')
          | _ => True) (.sound env qs) n := by
      have ht : Std.WP.Triple (condUnconsOrHash (H := H) proj Lang.poseidonT5Params activeUncons pHash a b)
          (fun cm k => cm = .sound env qs ∧ k = n ∧ IsBool (activeUncons.eval env))
          (fun out cm m => match cm with
            | .sound env' qs' =>
                n ≤ m ∧
                (activeUncons.eval env' = 1 →
                  Lang.hashPair (evalShape (In := Ptr) env' out.1)
                    (evalShape (In := Ptr) env' out.2.1) = pHash.eval env') ∧
                (activeUncons.eval env' = 0 →
                  out.2.2.eval env' =
                    Lang.hashPair (evalShape (In := Ptr) env' a) (evalShape (In := Ptr) env' b)) ∧
                (activeUncons.eval env' = 1 →
                  pairPermInput (evalShape (In := Ptr) env' out.1)
                    (evalShape (In := Ptr) env' out.2.1) ∈ qs')
            | _ => True) Std.WP.EStackEnd.mk := by
        unfold condUnconsOrHash
        sym =>
          vcgen [scope_vm_spec, seqRight_vm_spec, allocN_vmSpec, select_vmSpec,
            poseidonHashPtrsCompact_vmSpec, condAssertEq_vmSpec]
          all_goals tactic =>
            have hEq := (by assumption : _ = VMMode.sound env qs ∧ _ = n ∧ IsBool (activeUncons.eval env))
            rcases hEq with ⟨rfl, rfl, hactB⟩
            first
            | (dsimp only at *; done)
            | (dsimp only at *
               first
               | exact hactB
               | (have hs1 := (by assumption : in1.eval env = _)
                  have hs2 := (by assumption : in2.eval env = _)
                  have hs3 := (by assumption : in3.eval env = _)
                  have hs4 := (by assumption : in4.eval env = _)
                  have hP := (by assumption : h.eval env = Lang.hashPair _ _ ∧ _)
                  have hH := (by assumption : activeUncons.eval env ≠ 0 → h.eval env = pHash.eval env)
                  refine ⟨by omega, fun hact1 => ?_, fun hact0 => ?_, fun hact1 => ?_⟩
                  · have heq := hH (by rw [hact1]; exact one_ne_zero)
                    simpa [evalShape_ptr, hs1, hs2, hs3, hs4, hact1] using hP.1.symm.trans heq
                  · simpa [evalShape_ptr, hs1, hs2, hs3, hs4, hact0, zero_ne_one] using hP.1
                  · simpa [pairPermInput, evalShape_ptr, hs1, hs2, hs3, hs4, hact1] using hP.2))
      exact ht.1 (.sound env qs) n ⟨rfl, rfl, hpre⟩
    intro hc hqs
    obtain ⟨hle, h1, h2, h3⟩ := hvm hc hqs
    exact hcont _ _ hle ⟨h1, h2, h3⟩
  | complete h env =>
    intro hh
    have hc := hv.complete n h env (activeUncons, pHash, a, b) hpre.1 hpre.2 hh
    have hp := hv.sound n env (activeUncons, pHash, a, b) hpre.1 hc
    have hhon : ∀ x y, activeUncons.eval env = 1 → (proj h).pairs[pHash.eval env]? = some (x, y) →
        evalShape (In := Ptr) env ((condUnconsOrHash proj Lang.poseidonT5Params activeUncons pHash a b).output n).1 = x ∧
        evalShape (In := Ptr) env ((condUnconsOrHash proj Lang.poseidonT5Params activeUncons pHash a b).output n).2.1 = y :=
      fun x y hact hpair =>
        condUnconsOrHash_honest_output (F := VestaFp) (H := H) proj Lang.poseidonT5Params
          n h env activeUncons pHash a b x y hact hpair hh
    exact ⟨hc, hcont _ _ (Nat.le_add_right n _) ⟨hp.1, hp.2, hhon⟩⟩
  | causal b' =>
    cases b' with
    | false =>
      have ⟨hc, hout⟩ := hv.causal n (activeUncons, pHash, a, b) (LawfulShape.all_wfBelow_false_iff.mp hpre)
      exact ⟨hc, hcont _ _ (Nat.le_add_right n _) (LawfulShape.all_wfBelow_false_iff.mpr hout)⟩
    | true =>
      exact ⟨hv.noPub_ops n (activeUncons, pHash, a, b) hpre,
        hv.auxOnlyCausal n (activeUncons, pHash, a, b) hpre,
        hcont _ _ (Nat.le_add_right n _) (hv.out_wfBelow n (activeUncons, pHash, a, b) hpre)⟩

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

private theorem condOp1PoseidonBody_sound_queries {H : Type}
    (env : Env VestaFp) (qs : List (Vector VestaFp 5)) (n : Nat)
    (isCarCdr opCommit actCons actComm : Lin VestaFp) (v : Ptr (Lin VestaFp))
    (w : Vector (Lin VestaFp) 4)
    (hComB : IsBool (opCommit.eval env))
    (hCons : actCons.eval env = 1 → isCarCdr.eval env = 1 ∧ opCommit.eval env = 0)
    (hComm : actComm.eval env = 1 → isCarCdr.eval env = 0 ∧ opCommit.eval env = 0) :
    vmwp (condOp1PoseidonBody (H := H) isCarCdr opCommit actCons actComm v w)
      (fun out cm _ => match cm with
        | .sound env' qs' =>
            (actCons.eval env' = 1 →
              pairPermInput (evalShape (In := Ptr) env' out.1)
                (evalShape (In := Ptr) env' out.2.1) ∈ qs') ∧
            (actComm.eval env' = 1 →
              commPermInput (out.2.2.2.1.eval env')
                (evalShape (In := Ptr) env' out.2.2.2.2) ∈ qs')
        | _ => True) (.sound env qs) n := by
  unfold condOp1PoseidonBody
  dsimp only
  refine vmwp_bind_le _ _ _ (.sound env qs) n ?_
  rw [← wp_vm_eq]
  refine (select_vmSpec _ _ _ _ Std.WP.EStackEnd.mk).1 (.sound env qs) n ⟨hComB, fun lane1 m1 _ hs1 => ?_⟩
  refine vmwp_bind_le _ _ _ (.sound env qs) m1 ?_
  rw [← wp_vm_eq]
  refine (select_vmSpec _ _ _ _ Std.WP.EStackEnd.mk).1 (.sound env qs) m1 ⟨hComB, fun lane2 m2 _ hs2 => ?_⟩
  refine vmwp_bind_le _ _ _ (.sound env qs) m2 ?_
  rw [← wp_vm_eq]
  refine (select_vmSpec _ _ _ _ Std.WP.EStackEnd.mk).1 (.sound env qs) m2 ⟨hComB, fun lane3 m3 _ hs3 => ?_⟩
  refine vmwp_bind_le _ _ _ (.sound env qs) m3 ?_
  rw [← wp_vm_eq]
  refine (mul_vmSpec _ _ _ Std.WP.EStackEnd.mk).1 (.sound env qs) m3 ⟨trivial, fun lane4 m4 _ hm4 => ?_⟩
  refine vmwp_bind_le _ _ _ (.sound env qs) m4 ?_
  rw [← wp_vm_eq]
  refine (poseidonPermCompactGadget_vmSpec _ _ Std.WP.EStackEnd.mk).1
    (.sound env qs) m4 ⟨trivial, fun out m5 _ hQ => ?_⟩
  rw [← wp_vm_eq]
  refine (seqRight_vm_spec _ _ _ Std.WP.EStackEnd.mk).1 (.sound env qs) m5 ?_
  rw [wp_vm_eq]
  refine vmwp_bind_le _ _ _ (.sound env qs) m5 ?_
  rw [← wp_vm_eq]
  refine (condAssertEq_vmSpec _ _ _ _ _ Std.WP.EStackEnd.mk).1
    (.sound env qs) m5 ⟨trivial, fun _ _ _ => ?_⟩
  intro _ _
  set lane0 : Lin VestaFp :=
    .const ((DomainTag.lurkCommTag : Nat) : VestaFp) +
    .scale ((DomainTag.merkleArity4 : Nat) : VestaFp) isCarCdr -
    .scale ((DomainTag.lurkCommTag : Nat) : VestaFp) isCarCdr
  dsimp only at hs1 hs2 hs3 hm4 hQ ⊢
  simp only [Circuit.output_pure]
  refine ⟨fun hactCons => ?_, fun hactComm => ?_⟩
  · obtain ⟨hcar1, hcom0⟩ := hCons hactCons
    have hl0 : lane0.eval env = ((DomainTag.merkleArity4 : Nat) : VestaFp) := by
      simp only [lane0, Lin.eval_sub, Lin.eval_add, Lin.eval_const, Lin.eval_scale, hcar1, mul_one]
      ring
    have hmem : #v[lane0.eval env, lane1.eval env, lane2.eval env, lane3.eval env, lane4.eval env] ∈ qs :=
      hQ.2 (Or.inl hl0)
    simp only [hcom0, zero_ne_one, ↓reduceIte] at hs1 hs2 hs3
    simp only [hcar1, one_mul] at hm4
    rw [hl0, hs1, hs2, hs3, hm4] at hmem
    simpa only [pairPermInput, evalShape_ptr] using hmem
  · obtain ⟨hcar0, hcom0⟩ := hComm hactComm
    have hl0 : lane0.eval env = ((DomainTag.lurkCommTag : Nat) : VestaFp) := by
      simp only [lane0, Lin.eval_sub, Lin.eval_add, Lin.eval_const, Lin.eval_scale, hcar0, mul_zero,
        add_zero, sub_zero]
    have hmem : #v[lane0.eval env, lane1.eval env, lane2.eval env, lane3.eval env, lane4.eval env] ∈ qs :=
      hQ.2 (Or.inr (Or.inl hl0))
    simp only [hcom0, zero_ne_one, ↓reduceIte] at hs1 hs2 hs3
    simp only [hcar0, zero_mul] at hm4
    rw [hl0, hs1, hs2, hs3, hm4] at hmem
    simpa only [commPermInput, evalShape_ptr] using hmem

private theorem condOp1Poseidon_sound_queries {H : Type} (proj : H → Store)
    (env : Env VestaFp) (qs : List (Vector VestaFp 5)) (n : Nat)
    (isCarCdr opCommit actCons actComm : Lin VestaFp) (v : Ptr (Lin VestaFp))
    (hComB : IsBool (opCommit.eval env))
    (hCons : actCons.eval env = 1 → isCarCdr.eval env = 1 ∧ opCommit.eval env = 0)
    (hComm : actComm.eval env = 1 → isCarCdr.eval env = 0 ∧ opCommit.eval env = 0) :
    vmwp (condOp1Poseidon (H := H) proj Lang.poseidonT5Params isCarCdr opCommit actCons actComm v)
      (fun out cm _ => match cm with
        | .sound env' qs' =>
            (actCons.eval env' = 1 →
              pairPermInput (evalShape (In := Ptr) env' out.1)
                (evalShape (In := Ptr) env' out.2.1) ∈ qs') ∧
            (actComm.eval env' = 1 →
              commPermInput (out.2.2.2.1.eval env')
                (evalShape (In := Ptr) env' out.2.2.2.2) ∈ qs')
        | _ => True) (.sound env qs) n := by
  unfold condOp1Poseidon
  rw [← wp_vm_eq]
  refine (scope_vm_spec _ _ _ Std.WP.EStackEnd.mk).1 (.sound env qs) n ?_
  rw [wp_vm_eq]
  refine vmwp_bind_le _ _ _ (.sound env qs) n ?_
  intro _ _
  exact condOp1PoseidonBody_sound_queries env qs _ isCarCdr opCommit actCons actComm v _ hComB hCons hComm

@[scoped spec] theorem condOp1Poseidon_vmSpec {H : Type} (proj : H → Store)
    (isCarCdr opCommit actCons actComm : Lin VestaFp) (v : Ptr (Lin VestaFp))
    (post : Ptr (Lin VestaFp) × Ptr (Lin VestaFp) × Lin VestaFp × Lin VestaFp × Ptr (Lin VestaFp) →
      VMMode H → Nat → Prop)
    (eposts : Std.WP.EStackEnd) :
    Std.WP.Triple (condOp1Poseidon (H := H) proj Lang.poseidonT5Params isCarCdr opCommit actCons actComm v)
      (fun mode n =>
        (match mode with
          | .sound env _ =>
              (condOp1PoseidonSpec (F := VestaFp) (H := H) proj Lang.poseidonT5Params).pre
                ((isCarCdr.eval env, opCommit.eval env, actCons.eval env, actComm.eval env),
                 evalShape (In := Ptr) env v)
          | .complete h env =>
              (condOp1PoseidonSpec (F := VestaFp) (H := H) proj Lang.poseidonT5Params).pre
                ((isCarCdr.eval env, opCommit.eval env, actCons.eval env, actComm.eval env),
                 evalShape (In := Ptr) env v) ∧
              (condOp1PoseidonSpec (F := VestaFp) (H := H) proj Lang.poseidonT5Params).advice h
                ((isCarCdr.eval env, opCommit.eval env, actCons.eval env, actComm.eval env),
                 evalShape (In := Ptr) env v)
          | .causal b' =>
              (isCarCdr.wfBelow b' n ∧ opCommit.wfBelow b' n ∧ actCons.wfBelow b' n ∧ actComm.wfBelow b' n) ∧
              AllWires.all (T := Ptr) (Lin.wfBelow b' n) v) ∧
        ∀ out m, n ≤ m →
          (match mode with
            | .sound env qs =>
                (actCons.eval env = 1 →
                  Lang.hashPair (evalShape (In := Ptr) env out.1)
                    (evalShape (In := Ptr) env out.2.1) = v.hash.eval env) ∧
                (opCommit.eval env = 1 →
                  out.2.2.1.eval env = Lang.poseidonCommHash 0 (evalShape (In := Ptr) env v)) ∧
                (actComm.eval env = 1 →
                  Lang.poseidonCommHash (out.2.2.2.1.eval env)
                    (evalShape (In := Ptr) env out.2.2.2.2) = v.hash.eval env) ∧
                (actCons.eval env = 1 →
                  pairPermInput (evalShape (In := Ptr) env out.1)
                    (evalShape (In := Ptr) env out.2.1) ∈ qs) ∧
                (actComm.eval env = 1 →
                  commPermInput (out.2.2.2.1.eval env)
                    (evalShape (In := Ptr) env out.2.2.2.2) ∈ qs)
            | .complete h env =>
                (actCons.eval env = 1 →
                  Lang.hashPair (evalShape (In := Ptr) env out.1)
                    (evalShape (In := Ptr) env out.2.1) = v.hash.eval env) ∧
                (opCommit.eval env = 1 →
                  out.2.2.1.eval env = Lang.poseidonCommHash 0 (evalShape (In := Ptr) env v)) ∧
                (actComm.eval env = 1 →
                  Lang.poseidonCommHash (out.2.2.2.1.eval env)
                    (evalShape (In := Ptr) env out.2.2.2.2) = v.hash.eval env) ∧
                (∀ a b, actCons.eval env = 1 → (proj h).pairs[v.hash.eval env]? = some (a, b) →
                  evalShape (In := Ptr) env out.1 = a ∧ evalShape (In := Ptr) env out.2.1 = b) ∧
                (∀ s p, actCons.eval env = 0 → actComm.eval env = 1 →
                  (proj h).comms[v.hash.eval env]? = some (s, p) →
                  out.2.2.2.1.eval env = s ∧ evalShape (In := Ptr) env out.2.2.2.2 = p)
            | .causal b' =>
                AllWires.all (T := Ptr) (Lin.wfBelow b' m) out.1 ∧
                AllWires.all (T := Ptr) (Lin.wfBelow b' m) out.2.1 ∧
                out.2.2.1.wfBelow b' m ∧ out.2.2.2.1.wfBelow b' m ∧
                AllWires.all (T := Ptr) (Lin.wfBelow b' m) out.2.2.2.2) →
          post out mode m)
      post eposts := by
  have hv := condOp1Poseidon_relocVerified (F := VestaFp) (H := H) proj Lang.poseidonT5Params
  constructor; intro mode n ⟨hpre, hcont⟩; rw [wp_vm_eq]
  cases mode with
  | sound env qs =>
    intro hc hqs
    have hp := hv.sound n env ((isCarCdr, opCommit, actCons, actComm), v) hpre hc
    dsimp only [condOp1PoseidonSpec] at hpre
    have ⟨hq1, hq2⟩ := condOp1Poseidon_sound_queries proj env qs n isCarCdr opCommit actCons actComm v
      hpre.2.1 hpre.2.2.2.2.1 hpre.2.2.2.2.2.1 hc hqs
    exact hcont _ _ (Nat.le_add_right n _) ⟨hp.1, hp.2.1, hp.2.2, hq1, hq2⟩
  | complete h env =>
    intro hh
    have hc := hv.complete n h env ((isCarCdr, opCommit, actCons, actComm), v) hpre.1 hpre.2 hh
    have hp := hv.sound n env ((isCarCdr, opCommit, actCons, actComm), v) hpre.1 hc
    exact ⟨hc, hcont _ _ (Nat.le_add_right n _)
      ⟨hp.1, hp.2.1, hp.2.2,
       fun a b hact hpair =>
         condOp1Poseidon_honest_cons (F := VestaFp) (H := H) proj Lang.poseidonT5Params
           n h env isCarCdr opCommit actCons actComm v a b hact hpair hh,
       fun s p hc0 hact hcomm =>
         condOp1Poseidon_honest_comm (F := VestaFp) (H := H) proj Lang.poseidonT5Params
           n h env isCarCdr opCommit actCons actComm v s p hc0 hact hcomm hh⟩⟩
  | causal b' =>
    cases b' with
    | false =>
      have ⟨hc, hout⟩ := hv.causal n ((isCarCdr, opCommit, actCons, actComm), v)
        (LawfulShape.all_wfBelow_false_iff.mp hpre)
      exact ⟨hc, hcont _ _ (Nat.le_add_right n _) (LawfulShape.all_wfBelow_false_iff.mpr hout)⟩
    | true =>
      exact ⟨hv.noPub_ops n ((isCarCdr, opCommit, actCons, actComm), v) hpre,
        hv.auxOnlyCausal n ((isCarCdr, opCommit, actCons, actComm), v) hpre,
        hcont _ _ (Nat.le_add_right n _) (hv.out_wfBelow n ((isCarCdr, opCommit, actCons, actComm), v) hpre)⟩

@[scoped spec] theorem condOp2Poseidon_vmSpec {H : Type}
    (opCons : Lin VestaFp) (v1 v2 : Ptr (Lin VestaFp))
    (post : Lin VestaFp → VMMode H → Nat → Prop) (eposts : Std.WP.EStackEnd) :
    Std.WP.Triple (condOp2Poseidon (H := H) Lang.poseidonT5Params opCons v1 v2)
      (fun mode n =>
        (match mode with
          | .sound env _ => IsBool (opCons.eval env)
          | .complete _ env => IsBool (opCons.eval env) ∧ True
          | .causal b' =>
              opCons.wfBelow b' n ∧
              AllWires.all (T := Ptr) (Lin.wfBelow b' n) v1 ∧
              AllWires.all (T := Ptr) (Lin.wfBelow b' n) v2) ∧
        ∀ out m, n ≤ m →
          (match mode with
            | .sound env _ | .complete _ env =>
                out.eval env =
                  if opCons.eval env = 1 then
                    Lang.hashPair (evalShape (In := Ptr) env v1) (evalShape (In := Ptr) env v2)
                  else
                    Lang.poseidonCommHash (v1.hash.eval env) (evalShape (In := Ptr) env v2)
            | .causal b' => out.wfBelow b' m) →
          post out mode m)
      post eposts :=
  relocVerified_vmSpec (condOp2Poseidon_relocVerified (F := VestaFp) (H := H) Lang.poseidonT5Params)
    (opCons, v1, v2) post eposts

end VMWP

/-! ## Unary Built-in Operator Dispatcher (`stepOp1`) -/

section StepOp1

variable {H : Type}

/-- Bridge from `Ptr.WellFormedVal` to the runtime `isWellFormedValPtr` boolean check. -/
theorem isWellFormedValPtr_of_wellFormedVal {p : Ptr VestaFp} (h : Ptr.WellFormedVal p) :
    isWellFormedValPtr p = true := by
  rcases p with ⟨pt, ph⟩
  unfold isWellFormedValPtr isValTag isCanonicalPtr
  simp only
  have ht : (pt == Tag.nil || pt == Tag.cons || pt == Tag.sym || pt == Tag.num ||
      pt == Tag.u64 || pt == Tag.comm || pt == Tag.closure ||
      pt == Tag.recClosure) = true := by
    rcases (tag_toNat_lt_8_iff pt).mp h.1 with
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
  have hc : (if pt == Tag.nil then ph == 0
      else if pt == Tag.u64 then decide (ph.toNat < 2 ^ 64)
      else true) = true := by
    by_cases hnil : pt = Tag.nil
    · simp only [hnil, beq_self_eq_true, ↓reduceIte, beq_iff_eq]
      exact h.2.1 hnil
    · by_cases hu64 : pt = Tag.u64
      · have hne : (Tag.u64 == Tag.nil) = false := by decide
        simp only [hu64, hne, Bool.false_eq_true, ↓reduceIte, beq_self_eq_true, decide_eq_true_eq]
        exact h.2.2 hu64
      · simp [hnil, hu64]
  simp only [ht, hc, Bool.and_self]

/-- Advice condition for `stepOp1`: when `active = 0`, no advice is required; when `active = 1`,
`proj h` must supply well-formed pair preimages for `car`/`cdr` on `Tag.cons` and well-formed
commitment preimages for `open_`/`secret` on `Tag.comm`/`Tag.num` (`AUD-26`). -/
def stepOp1PtrAdvice (proj : H → Store) (h : H)
    (inp : Triple Single Ptr Ptr VestaFp) : Prop :=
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

/-- Pointer-level postcondition of `stepOp1` (including `AUD-26` value-tag / canonical-nil
enforcement and pooled `secU64Hash` wire for `secret` payload). -/
def stepOp1PtrPost (inp : Triple Single Ptr Ptr VestaFp)
    (out : (Ptr VestaFp × VestaFp) × VestaFp) : Prop :=
  let (active, opPtr, v) := inp
  let ((res, isErr), secU64Hash) := out
  IsBool isErr ∧
  (active = 0 → secU64Hash = 0) ∧
  (active = 1 →
    if opPtr.tag ≠ Tag.op then isErr = 1 ∧ secU64Hash = 0
    else if opPtr.hash = VestaFp.ofNat 0 then
      if v.tag = Tag.cons then
        isErr = 0 ∧ (∃ b, Lang.hashPair res b = v.hash) ∧
        res.tag.toNat < 8 ∧ (res.tag = Tag.nil → res.hash = 0) ∧ secU64Hash = 0
      else if v.tag = Tag.nil then isErr = 0 ∧ res = nilPtr ∧ secU64Hash = 0
      else isErr = 1 ∧ secU64Hash = 0
    else if opPtr.hash = VestaFp.ofNat 1 then
      if v.tag = Tag.cons then
        isErr = 0 ∧ (∃ a, Lang.hashPair a res = v.hash) ∧
        res.tag.toNat < 8 ∧ (res.tag = Tag.nil → res.hash = 0) ∧ secU64Hash = 0
      else if v.tag = Tag.nil then isErr = 0 ∧ res = nilPtr ∧ secU64Hash = 0
      else isErr = 1 ∧ secU64Hash = 0
    else if opPtr.hash = VestaFp.ofNat 2 then
      isErr = 0 ∧ res = (if v.tag = Tag.cons then nilPtr else tPtr) ∧ secU64Hash = 0
    else if opPtr.hash = VestaFp.ofNat 3 then
      isErr = 0 ∧ res = ⟨Tag.comm, Lang.poseidonCommHash 0 v⟩ ∧ secU64Hash = 0
    else if opPtr.hash = VestaFp.ofNat 4 then
      if v.tag = Tag.comm ∨ v.tag = Tag.num then
        isErr = 0 ∧ (∃ sec, Lang.poseidonCommHash sec res = v.hash) ∧
        res.tag.toNat < 8 ∧ (res.tag = Tag.nil → res.hash = 0) ∧ secU64Hash = 0
      else isErr = 1 ∧ secU64Hash = 0
    else if opPtr.hash = VestaFp.ofNat 5 then
      if v.tag = Tag.comm ∨ v.tag = Tag.num then
        isErr = 0 ∧ ∃ sec payload, Lang.poseidonCommHash sec payload = v.hash ∧
          res = ⟨Tag.num, sec⟩ ∧ payload.tag.toNat < 8 ∧
          (payload.tag = Tag.nil → payload.hash = 0) ∧
          secU64Hash = (if payload.tag = Tag.u64 then payload.hash else 0)
      else isErr = 1 ∧ secU64Hash = 0
    else if opPtr.hash = VestaFp.ofNat 6 then
      if v.tag = Tag.num ∨ v.tag = Tag.u64 ∨ v.tag = Tag.comm then
        isErr = 0 ∧ res = ⟨Tag.num, v.hash⟩ ∧ secU64Hash = 0
      else isErr = 1 ∧ secU64Hash = 0
    else if opPtr.hash = VestaFp.ofNat 7 then
      if v.tag = Tag.num then
        isErr = 0 ∧ res = ⟨Tag.u64, VestaFp.ofNat (v.hash.toNat % 2 ^ 64)⟩ ∧ secU64Hash = 0
      else if v.tag = Tag.u64 then
        isErr = 0 ∧ res = ⟨Tag.u64, v.hash⟩ ∧ secU64Hash = 0
      else isErr = 1 ∧ secU64Hash = 0
    else if opPtr.hash = VestaFp.ofNat 8 then
      if v.tag = Tag.comm ∨ v.tag = Tag.num then
        isErr = 0 ∧ res = ⟨Tag.comm, v.hash⟩ ∧ secU64Hash = 0
      else isErr = 1 ∧ secU64Hash = 0
    else isErr = 1 ∧ secU64Hash = 0)

/-- Pointer-level postcondition of `stepOp1` refined with explicit Poseidon query membership in
`qs` (`AUD-27`). -/
def stepOp1PtrPostWithQueries (qs : List (Vector VestaFp 5))
    (inp : Triple Single Ptr Ptr VestaFp)
    (out : (Ptr VestaFp × VestaFp) × VestaFp) : Prop :=
  let (active, opPtr, v) := inp
  let ((res, isErr), secU64Hash) := out
  IsBool isErr ∧
  (active = 0 → secU64Hash = 0) ∧
  (active = 1 →
    if opPtr.tag ≠ Tag.op then isErr = 1 ∧ secU64Hash = 0
    else if opPtr.hash = VestaFp.ofNat 0 then
      if v.tag = Tag.cons then
        isErr = 0 ∧ (∃ b, Lang.hashPair res b = v.hash ∧ pairPermInput res b ∈ qs) ∧
        res.tag.toNat < 8 ∧ (res.tag = Tag.nil → res.hash = 0) ∧ secU64Hash = 0
      else if v.tag = Tag.nil then isErr = 0 ∧ res = nilPtr ∧ secU64Hash = 0
      else isErr = 1 ∧ secU64Hash = 0
    else if opPtr.hash = VestaFp.ofNat 1 then
      if v.tag = Tag.cons then
        isErr = 0 ∧ (∃ a, Lang.hashPair a res = v.hash ∧ pairPermInput a res ∈ qs) ∧
        res.tag.toNat < 8 ∧ (res.tag = Tag.nil → res.hash = 0) ∧ secU64Hash = 0
      else if v.tag = Tag.nil then isErr = 0 ∧ res = nilPtr ∧ secU64Hash = 0
      else isErr = 1 ∧ secU64Hash = 0
    else if opPtr.hash = VestaFp.ofNat 2 then
      isErr = 0 ∧ res = (if v.tag = Tag.cons then nilPtr else tPtr) ∧ secU64Hash = 0
    else if opPtr.hash = VestaFp.ofNat 3 then
      isErr = 0 ∧ res = ⟨Tag.comm, Lang.poseidonCommHash 0 v⟩ ∧ secU64Hash = 0
    else if opPtr.hash = VestaFp.ofNat 4 then
      if v.tag = Tag.comm ∨ v.tag = Tag.num then
        isErr = 0 ∧ (∃ sec, Lang.poseidonCommHash sec res = v.hash ∧ commPermInput sec res ∈ qs) ∧
        res.tag.toNat < 8 ∧ (res.tag = Tag.nil → res.hash = 0) ∧ secU64Hash = 0
      else isErr = 1 ∧ secU64Hash = 0
    else if opPtr.hash = VestaFp.ofNat 5 then
      if v.tag = Tag.comm ∨ v.tag = Tag.num then
        isErr = 0 ∧ ∃ sec payload, Lang.poseidonCommHash sec payload = v.hash ∧
          commPermInput sec payload ∈ qs ∧
          res = ⟨Tag.num, sec⟩ ∧ payload.tag.toNat < 8 ∧
          (payload.tag = Tag.nil → payload.hash = 0) ∧
          secU64Hash = (if payload.tag = Tag.u64 then payload.hash else 0)
      else isErr = 1 ∧ secU64Hash = 0
    else if opPtr.hash = VestaFp.ofNat 6 then
      if v.tag = Tag.num ∨ v.tag = Tag.u64 ∨ v.tag = Tag.comm then
        isErr = 0 ∧ res = ⟨Tag.num, v.hash⟩ ∧ secU64Hash = 0
      else isErr = 1 ∧ secU64Hash = 0
    else if opPtr.hash = VestaFp.ofNat 7 then
      if v.tag = Tag.num then
        isErr = 0 ∧ res = ⟨Tag.u64, VestaFp.ofNat (v.hash.toNat % 2 ^ 64)⟩ ∧ secU64Hash = 0
      else if v.tag = Tag.u64 then
        isErr = 0 ∧ res = ⟨Tag.u64, v.hash⟩ ∧ secU64Hash = 0
      else isErr = 1 ∧ secU64Hash = 0
    else if opPtr.hash = VestaFp.ofNat 8 then
      if v.tag = Tag.comm ∨ v.tag = Tag.num then
        isErr = 0 ∧ res = ⟨Tag.comm, v.hash⟩ ∧ secU64Hash = 0
      else isErr = 1 ∧ secU64Hash = 0
    else isErr = 1 ∧ secU64Hash = 0)

theorem stepOp1PtrPostWithQueries_toPost {qs : List (Vector VestaFp 5)}
    {inp : Triple Single Ptr Ptr VestaFp}
    {out : (Ptr VestaFp × VestaFp) × VestaFp}
    (h : stepOp1PtrPostWithQueries qs inp out) :
    stepOp1PtrPost inp out := by
  rcases inp with ⟨active, opPtr, v⟩
  rcases out with ⟨⟨res, isErr⟩, secU64Hash⟩
  unfold stepOp1PtrPostWithQueries at h
  unfold stepOp1PtrPost
  dsimp only at h ⊢
  refine ⟨h.1, h.2.1, fun hact => ?_⟩
  have h1 := h.2.2 hact
  by_cases htag : opPtr.tag = Tag.op
  · simp only [htag, ne_eq, not_true_eq_false, ↓reduceIte] at h1 ⊢
    by_cases h0 : opPtr.hash = VestaFp.ofNat 0
    · simp only [h0, ↓reduceIte] at h1 ⊢
      split_ifs at h1 ⊢
      · rcases h1 with ⟨a, ⟨b, hb, _⟩, c, d, e⟩; exact ⟨a, ⟨b, hb⟩, c, d, e⟩
      · exact h1
      · exact h1
    simp only [h0, ↓reduceIte] at h1 ⊢
    by_cases h1' : opPtr.hash = VestaFp.ofNat 1
    · simp only [h1', ↓reduceIte] at h1 ⊢
      split_ifs at h1 ⊢
      · rcases h1 with ⟨a, ⟨b, hb, _⟩, c, d, e⟩; exact ⟨a, ⟨b, hb⟩, c, d, e⟩
      · exact h1
      · exact h1
    simp only [h1', ↓reduceIte] at h1 ⊢
    by_cases h2 : opPtr.hash = VestaFp.ofNat 2
    · simp only [h2, ↓reduceIte] at h1 ⊢; exact h1
    simp only [h2, ↓reduceIte] at h1 ⊢
    by_cases h3 : opPtr.hash = VestaFp.ofNat 3
    · simp only [h3, ↓reduceIte] at h1 ⊢; exact h1
    simp only [h3, ↓reduceIte] at h1 ⊢
    by_cases h4 : opPtr.hash = VestaFp.ofNat 4
    · simp only [h4, ↓reduceIte] at h1 ⊢
      split_ifs at h1 ⊢
      · rcases h1 with ⟨a, ⟨sec, hs, _⟩, c, d, e⟩; exact ⟨a, ⟨sec, hs⟩, c, d, e⟩
      · exact h1
    simp only [h4, ↓reduceIte] at h1 ⊢
    by_cases h5 : opPtr.hash = VestaFp.ofNat 5
    · simp only [h5, ↓reduceIte] at h1 ⊢
      split_ifs at h1 ⊢
      · rcases h1 with ⟨a, sec, payload, hch, _, hres, hvt, hnc, hsu⟩
        exact ⟨a, sec, payload, hch, hres, hvt, hnc, hsu⟩
      · exact h1
    simp only [h5, ↓reduceIte] at h1 ⊢
    exact h1
  · simp only [htag, ne_eq, not_false_eq_true, ↓reduceIte] at h1 ⊢; exact h1

/-- Pointer-level specification of `stepOp1`. -/
def stepOp1PtrSpec (proj : H → Store) :
    Spec VestaFp H (Triple Single Ptr Ptr) (Both (Both Ptr Single) Single) where
  pre inp := IsBool inp.1
  advice h inp := stepOp1PtrAdvice proj h inp
  post inp out := stepOp1PtrPost inp out

private theorem op1_ne (i j : Nat) (hi : i < 13) (hj : j < 13) (hne : i ≠ j) :
    VestaFp.ofNat i ≠ VestaFp.ofNat j :=
  vestaFp_ofNat_ne_of_lt_100 (by omega) (by omega) hne

private theorem isBool_opSum2 (x : VestaFp) {i j : Nat} (hi : i < 13) (hj : j < 13) (hne : i ≠ j) :
    IsBool ((if x = VestaFp.ofNat i then (1 : VestaFp) else 0) +
            (if x = VestaFp.ofNat j then 1 else 0)) := by
  by_cases h1 : x = VestaFp.ofNat i
  · subst h1; simp [op1_ne i j hi hj hne, IsBool]
  · by_cases h2 : x = VestaFp.ofNat j
    · subst h2; simp [op1_ne j i hj hi hne.symm, IsBool]
    · simp [h1, h2, IsBool]

private theorem isBool_tagSum2 (x : VestaFp) {t1 t2 : VestaFp} (hne : t1 ≠ t2) :
    IsBool ((if x = t1 then (1 : VestaFp) else 0) + (if x = t2 then 1 else 0)) := by
  by_cases h1 : x = t1
  · subst h1; simp [hne, IsBool]
  · by_cases h2 : x = t2
    · subst h2; simp [hne.symm, IsBool]
    · simp [h1, h2, IsBool]

private theorem isBool_tagSum3 (x : VestaFp) {t1 t2 t3 : VestaFp}
    (h12 : t1 ≠ t2) (h13 : t1 ≠ t3) (h23 : t2 ≠ t3) :
    IsBool ((if x = t1 then (1 : VestaFp) else 0) +
            (if x = t2 then 1 else 0) + (if x = t3 then 1 else 0)) := by
  by_cases hx1 : x = t1
  · subst hx1; simp [h12, h13, IsBool]
  · by_cases hx2 : x = t2
    · subst hx2; simp [h12.symm, h23, IsBool]
    · by_cases hx3 : x = t3
      · subst hx3; simp [h13.symm, h23.symm, IsBool]
      · simp [hx1, hx2, hx3, IsBool]

private theorem tag_nil_ne_cons : Tag.nil ≠ Tag.cons :=
  tag_ne_of_toNat_ne (by simp)
private theorem tag_comm_ne_num : Tag.comm ≠ Tag.num :=
  tag_ne_of_toNat_ne (by simp)

private theorem isBool_of_eq_ite {a : VestaFp} {P : Prop} {d : Decidable P}
    (h : a = @ite _ P d 1 0) : IsBool a := by
  rw [h]; split_ifs <;> simp [IsBool]

private theorem isBool_one_sub_lin {env : Env VestaFp} {x : Lin VestaFp}
    (hx : IsBool (x.eval env)) : IsBool ((1 - x).eval env) := by
  rw [Lin.eval_sub, Lin.eval_one]; exact isBool_one_sub hx

private theorem isBool_opSum2_lin {env : Env VestaFp} {x y : Lin VestaFp} {h : VestaFp}
    {i j : Nat} (hi : i < 13) (hj : j < 13) (hij : i ≠ j)
    (hx : x.eval env = if h = VestaFp.ofNat i then 1 else 0)
    (hy : y.eval env = if h = VestaFp.ofNat j then 1 else 0) :
    IsBool ((x + y).eval env) := by
  rw [Lin.eval_add, hx, hy]; exact isBool_opSum2 h hi hj hij

private theorem isBool_tagSum2_lin {env : Env VestaFp} {x y : Lin VestaFp} {t t1 t2 : VestaFp}
    (hne : t1 ≠ t2)
    (hx : x.eval env = if t = t1 then 1 else 0)
    (hy : y.eval env = if t = t2 then 1 else 0) :
    IsBool ((x + y).eval env) := by
  rw [Lin.eval_add, hx, hy]; exact isBool_tagSum2 t hne

private theorem isBool_add_lin_of_disjoint {env : Env VestaFp} {x y : Lin VestaFp}
    (hx : IsBool (x.eval env)) (hy : IsBool (y.eval env))
    (hdisj : ¬ (x.eval env = 1 ∧ y.eval env = 1)) :
    IsBool ((x + y).eval env) := by
  rw [Lin.eval_add]; exact isBool_add_of_disjoint hx hy hdisj

private theorem eq_one_of_boolAnd_ite' {a : VestaFp} {P Q : Prop} {d : Decidable (P ∧ Q)}
    (h : a = @ite _ (P ∧ Q) d 1 0) (ha : a = 1) : P ∧ Q := by
  rw [h] at ha; split_ifs at ha with hp; exact hp; exact absurd ha zero_ne_one

private theorem eq_of_isEqual_ite' {a : VestaFp} {P : Prop} {d : Decidable P}
    (h : a = @ite _ P d 1 0) (ha : a = 1) : P := by
  rw [h] at ha; split_ifs at ha with hp; exact hp; exact absurd ha zero_ne_one

private theorem eq_or_of_add_ite {env : Env VestaFp} {x y : Lin VestaFp} {P Q : Prop}
    {dP : Decidable P} {dQ : Decidable Q}
    (hx : x.eval env = @ite _ P dP 1 0) (hy : y.eval env = @ite _ Q dQ 1 0)
    (h1 : (x + y).eval env = 1) : P ∨ Q := by
  rw [Lin.eval_add, hx, hy] at h1
  by_cases hp : P
  · exact Or.inl hp
  · by_cases hq : Q
    · exact Or.inr hq
    · simp [hp, hq] at h1

private theorem eval_boolPtrLin_fields {env : Env VestaFp} {b : Lin VestaFp}
    (hb : IsBool (b.eval env)) :
    ({ tag := (boolPtrLin b).tag.eval env, hash := (boolPtrLin b).hash.eval env } : Ptr VestaFp) =
      if b.eval env = 1 then tPtr else nilPtr :=
  evalShape_boolPtrLin env b hb

private theorem op1_disj_co {env : Env VestaFp} {opHash : VestaFp}
    {opCar opCdr opOpen opSecret carOrCdrCons activeConsUnpack openOrSecretValid activeOpenComm : Lin VestaFp}
    {a b c d : VestaFp}
    (hopCar : opCar.eval env = if opHash = VestaFp.ofNat 0 then 1 else 0)
    (hopCdr : opCdr.eval env = if opHash = VestaFp.ofNat 1 then 1 else 0)
    (hopOpen : opOpen.eval env = if opHash = VestaFp.ofNat 4 then 1 else 0)
    (hopSecret : opSecret.eval env = if opHash = VestaFp.ofNat 5 then 1 else 0)
    (hcarOrCdrCons : carOrCdrCons.eval env = if (opCar + opCdr).eval env = 1 ∧ a = 1 then 1 else 0)
    (hactiveConsUnpack : activeConsUnpack.eval env = if b = 1 ∧ carOrCdrCons.eval env = 1 then 1 else 0)
    (hopenOrSecretValid : openOrSecretValid.eval env = if (opOpen + opSecret).eval env = 1 ∧ c = 1 then 1 else 0)
    (hactiveOpenComm : activeOpenComm.eval env = if d = 1 ∧ openOrSecretValid.eval env = 1 then 1 else 0) :
    ¬ (activeConsUnpack.eval env = 1 ∧ activeOpenComm.eval env = 1) := by
  rintro ⟨hC, hO⟩
  have hc1 : (opCar + opCdr).eval env = 1 := by
    rw [hactiveConsUnpack] at hC; split_ifs at hC with h1
    · rw [hcarOrCdrCons] at h1; split_ifs at h1 with h2
      · exact h2.1
      · exact absurd h1.2 zero_ne_one
    · exact absurd hC zero_ne_one
  have ho1 : (opOpen + opSecret).eval env = 1 := by
    rw [hactiveOpenComm] at hO; split_ifs at hO with h1
    · rw [hopenOrSecretValid] at h1; split_ifs at h1 with h2
      · exact h2.1
      · exact absurd h1.2 zero_ne_one
    · exact absurd hO zero_ne_one
  simp only [Lin.eval_add, hopCar, hopCdr, hopOpen, hopSecret] at hc1 ho1
  by_cases h0 : opHash = VestaFp.ofNat 0
  · subst h0; simp [op1_ne 0 4 (by omega) (by omega) (by omega), op1_ne 0 5 (by omega) (by omega) (by omega)] at ho1
  by_cases h1 : opHash = VestaFp.ofNat 1
  · subst h1; simp [op1_ne 1 4 (by omega) (by omega) (by omega), op1_ne 1 5 (by omega) (by omega) (by omega)] at ho1
  simp [h0, h1] at hc1

private theorem condOp1Poseidon_pre_of_op1 {H : Type} {proj : H → Store} {env : Env VestaFp}
    {opHash : VestaFp} {v : Ptr (Lin VestaFp)}
    {opCar opCdr opCommit opOpen opSecret carOrCdrCons activeConsUnpack openOrSecretValid activeOpenComm : Lin VestaFp}
    {a b c d : VestaFp}
    (hopCar : opCar.eval env = if opHash = VestaFp.ofNat 0 then 1 else 0)
    (hopCdr : opCdr.eval env = if opHash = VestaFp.ofNat 1 then 1 else 0)
    (hopCommit : opCommit.eval env = if opHash = VestaFp.ofNat 3 then 1 else 0)
    (hopOpen : opOpen.eval env = if opHash = VestaFp.ofNat 4 then 1 else 0)
    (hopSecret : opSecret.eval env = if opHash = VestaFp.ofNat 5 then 1 else 0)
    (hcarCdrEq : carOrCdrCons.eval env = if (opCar + opCdr).eval env = 1 ∧ a = 1 then 1 else 0)
    (hactConsEq : activeConsUnpack.eval env = if b = 1 ∧ carOrCdrCons.eval env = 1 then 1 else 0)
    (hopenSecEq : openOrSecretValid.eval env = if (opOpen + opSecret).eval env = 1 ∧ c = 1 then 1 else 0)
    (hactOpenEq : activeOpenComm.eval env = if d = 1 ∧ openOrSecretValid.eval env = 1 then 1 else 0) :
    (condOp1PoseidonSpec (F := VestaFp) (H := H) proj Lang.poseidonT5Params).pre
      (((opCar + opCdr).eval env, opCommit.eval env, activeConsUnpack.eval env, activeOpenComm.eval env),
       evalShape (In := Ptr) env v) := by
  have hcarCdrB := isBool_opSum2_lin (by omega) (by omega) (by omega) hopCar hopCdr
  have hopCommitB := isBool_of_eq_ite hopCommit
  have hactConsB := isBool_of_eq_ite hactConsEq
  have hactOpenB := isBool_of_eq_ite hactOpenEq
  refine ⟨hcarCdrB, hopCommitB, hactConsB, hactOpenB, ?_, ?_, ?_⟩
  · intro h1
    rw [hactConsEq] at h1
    have h2 : b = 1 ∧ carOrCdrCons.eval env = 1 := by
      split_ifs at h1 with h; exact h; exact absurd h1 zero_ne_one
    rw [hcarCdrEq] at h2
    have h3 : (opCar + opCdr).eval env = 1 := by
      split_ifs at h2 with h; exact h.1; exact absurd h2.2 zero_ne_one
    refine ⟨h3, ?_⟩
    simp only [Lin.eval_add, hopCar, hopCdr] at h3
    rw [hopCommit]
    by_cases h0 : opHash = VestaFp.ofNat 0
    · subst h0; simp [op1_ne 0 3 (by omega) (by omega) (by omega)]
    by_cases h1' : opHash = VestaFp.ofNat 1
    · subst h1'; simp [op1_ne 1 3 (by omega) (by omega) (by omega)]
    simp [h0, h1'] at h3
  · intro h1
    rw [hactOpenEq] at h1
    have h2 : d = 1 ∧ openOrSecretValid.eval env = 1 := by
      split_ifs at h1 with h; exact h; exact absurd h1 zero_ne_one
    rw [hopenSecEq] at h2
    have h3 : (opOpen + opSecret).eval env = 1 := by
      split_ifs at h2 with h; exact h.1; exact absurd h2.2 zero_ne_one
    simp only [Lin.eval_add, hopOpen, hopSecret] at h3
    by_cases h4 : opHash = VestaFp.ofNat 4
    · subst h4
      refine ⟨by simp [Lin.eval_add, hopCar, hopCdr, op1_ne 4 0 (by omega) (by omega) (by omega),
          op1_ne 4 1 (by omega) (by omega) (by omega)],
        by simp [hopCommit, op1_ne 4 3 (by omega) (by omega) (by omega)]⟩
    by_cases h5 : opHash = VestaFp.ofNat 5
    · subst h5
      refine ⟨by simp [Lin.eval_add, hopCar, hopCdr, op1_ne 5 0 (by omega) (by omega) (by omega),
          op1_ne 5 1 (by omega) (by omega) (by omega)],
        by simp [hopCommit, op1_ne 5 3 (by omega) (by omega) (by omega)]⟩
    simp [h4, h5] at h3
  · intro h1
    rw [hopCommit] at h1
    have h3 : opHash = VestaFp.ofNat 3 := by
      split_ifs at h1 with h; exact h; exact absurd h1 zero_ne_one
    simp [Lin.eval_add, hopCar, hopCdr, h3,
      op1_ne 3 0 (by omega) (by omega) (by omega), op1_ne 3 1 (by omega) (by omega) (by omega)]
private theorem tag_num_ne_u64 : Tag.num ≠ Tag.u64 :=
  tag_ne_of_toNat_ne (by simp)
private theorem tag_num_ne_comm : Tag.num ≠ Tag.comm :=
  tag_ne_of_toNat_ne (by simp)
private theorem tag_u64_ne_comm : Tag.u64 ≠ Tag.comm :=
  tag_ne_of_toNat_ne (by simp)

private theorem isBool_weightedSum_op1 (h : VestaFp) (v0 v1 v2 v3 v4 v5 v6 v7 v8 : VestaFp)
    (hv0 : IsBool v0) (hv1 : IsBool v1) (hv2 : IsBool v2) (hv3 : IsBool v3) (hv4 : IsBool v4)
    (hv5 : IsBool v5) (hv6 : IsBool v6) (hv7 : IsBool v7) (hv8 : IsBool v8) :
    IsBool (weightedSum [
      (if h = VestaFp.ofNat 0 then 1 else 0, v0),
      (if h = VestaFp.ofNat 1 then 1 else 0, v1),
      (if h = VestaFp.ofNat 2 then 1 else 0, v2),
      (if h = VestaFp.ofNat 3 then 1 else 0, v3),
      (if h = VestaFp.ofNat 4 then 1 else 0, v4),
      (if h = VestaFp.ofNat 5 then 1 else 0, v5),
      (if h = VestaFp.ofNat 6 then 1 else 0, v6),
      (if h = VestaFp.ofNat 7 then 1 else 0, v7),
      (if h = VestaFp.ofNat 8 then 1 else 0, v8)
    ]) := by
  by_cases h0 : h = VestaFp.ofNat 0
  · subst h0; simp [weightedSum, op1_ne, hv0]
  by_cases h1 : h = VestaFp.ofNat 1
  · subst h1; simp [weightedSum, op1_ne, hv1]
  by_cases h2 : h = VestaFp.ofNat 2
  · subst h2; simp [weightedSum, op1_ne, hv2]
  by_cases h3 : h = VestaFp.ofNat 3
  · subst h3; simp [weightedSum, op1_ne, hv3]
  by_cases h4 : h = VestaFp.ofNat 4
  · subst h4; simp [weightedSum, op1_ne, hv4]
  by_cases h5 : h = VestaFp.ofNat 5
  · subst h5; simp [weightedSum, op1_ne, hv5]
  by_cases h6 : h = VestaFp.ofNat 6
  · subst h6; simp [weightedSum, op1_ne, hv6]
  by_cases h7 : h = VestaFp.ofNat 7
  · subst h7; simp [weightedSum, op1_ne, hv7]
  by_cases h8 : h = VestaFp.ofNat 8
  · subst h8; simp [weightedSum, op1_ne, hv8]
  simp [weightedSum, h0, h1, h2, h3, h4, h5, h6, h7, h8, IsBool]

private theorem eq_ite_of_eq_ite {α : Type} {P : Prop} {d1 d2 : Decidable P} {x a b : α}
    (h : x = @ite α P d1 a b) : x = @ite α P d2 a b := by
  cases d1 <;> cases d2 <;> simp_all

private theorem stepOp1Ptr_post_aux (active : VestaFp) (opPtr v : Ptr VestaFp)
    (isOpTag opValid opCar opCdr opAtom opCommit opOpen opSecret opNum opU64 opComm
      vIsNil vIsCons vIsNum vIsU64 vIsComm
      carOrCdrCons activeConsUnpack : VestaFp)
    (pair1 pair2 carRes cdrRes : Ptr VestaFp)
    (commitH openOrSecretValid activeOpenComm commSec : VestaFp)
    (commPayload : Ptr VestaFp)
    (u64Num activeTrunc truncHash u64Hash okPerOp isOk : VestaFp)
    (resVal op1AdvicePtr : Ptr VestaFp)
    (activeSecret secU64Hash : VestaFp)
    (hisOpTag : isOpTag = if opPtr.tag = Tag.op then 1 else 0)
    (hopValid : opValid = if active = 1 ∧ isOpTag = 1 then 1 else 0)
    (hopCar : opCar = if opPtr.hash = VestaFp.ofNat 0 then 1 else 0)
    (hopCdr : opCdr = if opPtr.hash = VestaFp.ofNat 1 then 1 else 0)
    (hopAtom : opAtom = if opPtr.hash = VestaFp.ofNat 2 then 1 else 0)
    (hopCommit : opCommit = if opPtr.hash = VestaFp.ofNat 3 then 1 else 0)
    (hopOpen : opOpen = if opPtr.hash = VestaFp.ofNat 4 then 1 else 0)
    (hopSecret : opSecret = if opPtr.hash = VestaFp.ofNat 5 then 1 else 0)
    (hopNum : opNum = if opPtr.hash = VestaFp.ofNat 6 then 1 else 0)
    (hopU64 : opU64 = if opPtr.hash = VestaFp.ofNat 7 then 1 else 0)
    (hopComm : opComm = if opPtr.hash = VestaFp.ofNat 8 then 1 else 0)
    (hvIsNil : vIsNil = if v.tag = Tag.nil then 1 else 0)
    (hvIsCons : vIsCons = if v.tag = Tag.cons then 1 else 0)
    (hvIsNum : vIsNum = if v.tag = Tag.num then 1 else 0)
    (hvIsU64 : vIsU64 = if v.tag = Tag.u64 then 1 else 0)
    (hvIsComm : vIsComm = if v.tag = Tag.comm then 1 else 0)
    (hcarOrCdrCons : carOrCdrCons = if opCar + opCdr = 1 ∧ vIsCons = 1 then 1 else 0)
    (hactiveConsUnpack : activeConsUnpack = if opValid = 1 ∧ carOrCdrCons = 1 then 1 else 0)
    (hpairRes : activeConsUnpack = 1 → Lang.hashPair pair1 pair2 = v.hash)
    (hcarRes : carRes = if vIsCons = 1 then pair1 else nilPtr)
    (hcdrRes : cdrRes = if vIsCons = 1 then pair2 else nilPtr)
    (hcommitH : opCommit = 1 → commitH = Lang.poseidonCommHash 0 v)
    (hopenOrSecretValid : openOrSecretValid = if opOpen + opSecret = 1 ∧ vIsComm + vIsNum = 1 then 1 else 0)
    (hactiveOpenComm : activeOpenComm = if opValid = 1 ∧ openOrSecretValid = 1 then 1 else 0)
    (hcommRes : activeOpenComm = 1 → Lang.poseidonCommHash commSec commPayload = v.hash)
    (hu64Num : u64Num = if opU64 = 1 ∧ vIsNum = 1 then 1 else 0)
    (hactiveTrunc : activeTrunc = if opValid = 1 ∧ u64Num = 1 then 1 else 0)
    (htruncHash : truncHash = if activeTrunc = 1 then VestaFp.ofNat (v.hash.toNat % 2 ^ 64) else 0)
    (hu64Hash : u64Hash = if vIsNum = 1 then truncHash else v.hash)
    (hokPerOp : okPerOp = weightedSum [
      (opCar, vIsNil + vIsCons), (opCdr, vIsNil + vIsCons), (opAtom, 1), (opCommit, 1),
      (opOpen, vIsComm + vIsNum), (opSecret, vIsComm + vIsNum),
      (opNum, vIsNum + vIsU64 + vIsComm), (opU64, vIsNum + vIsU64), (opComm, vIsComm + vIsNum)])
    (hisOk : isOk = if isOpTag = 1 ∧ okPerOp = 1 then 1 else 0)
    (hresVal : resVal = weightedSumPtr [
      (opCar, carRes), (opCdr, cdrRes),
      (opAtom, if 1 - vIsCons = 1 then tPtr else nilPtr),
      (opCommit, ⟨Tag.comm, commitH⟩), (opOpen, commPayload),
      (opSecret, ⟨Tag.num, commSec⟩), (opNum, ⟨Tag.num, v.hash⟩),
      (opU64, ⟨Tag.u64, u64Hash⟩), (opComm, ⟨Tag.comm, v.hash⟩)])
    (hop1AdvicePtr : op1AdvicePtr = if opSecret = 1 then commPayload else resVal)
    (hvalTag : activeConsUnpack + activeOpenComm = 1 → op1AdvicePtr.tag.toNat < 8)
    (hnilCanon : activeConsUnpack + activeOpenComm = 1 → op1AdvicePtr.tag = Tag.nil → op1AdvicePtr.hash = 0)
    (hactiveSecret : activeSecret = if activeOpenComm = 1 ∧ opSecret = 1 then 1 else 0)
    (hsecU64Hash : secU64Hash = if activeSecret = 1 ∧ commPayload.tag = Tag.u64 then commPayload.hash else 0)
    (hisOkB : IsBool isOk)
    (qs : List (Vector VestaFp 5))
    (hpairMem : activeConsUnpack = 1 → pairPermInput pair1 pair2 ∈ qs)
    (hcommMem : activeOpenComm = 1 → commPermInput commSec commPayload ∈ qs) :
    stepOp1PtrPostWithQueries qs (active, opPtr, v) ((resVal, 1 - isOk), secU64Hash) := by
  rcases opPtr with ⟨opTag, opHash⟩
  dsimp only at hisOpTag hopCar hopCdr hopAtom hopCommit hopOpen hopSecret hopNum hopU64 hopComm
  unfold stepOp1PtrPostWithQueries
  dsimp only
  have hsec0_of_not_sec : activeSecret = 0 → secU64Hash = 0 := fun h => by
    simp [hsecU64Hash, h]
  refine ⟨isBool_one_sub hisOkB, fun hact0 => ?_, fun hact1 => ?_⟩
  · have hv0 : opValid = 0 := by simp [hopValid, hact0]
    have ho0 : activeOpenComm = 0 := by simp [hactiveOpenComm, hv0]
    exact hsec0_of_not_sec (by simp [hactiveSecret, ho0])
  by_cases htag : opTag ≠ Tag.op
  · rw [ite_eq_left_of_eq_true _ _ (eq_true htag)]
    have h0 : isOpTag = 0 := by simp [hisOpTag, htag]
    have hok0 : isOk = 0 := by simp [hisOk, h0]
    have hv0 : opValid = 0 := by simp [hopValid, h0]
    have ho0 : activeOpenComm = 0 := by simp [hactiveOpenComm, hv0]
    exact ⟨by simp [hok0], hsec0_of_not_sec (by simp [hactiveSecret, ho0])⟩
  · rw [ite_eq_right_of_eq_false _ _ (eq_false htag)]
    push Not at htag
    have hisOpTag1 : isOpTag = 1 := by simp [hisOpTag, htag]
    have hopValid1 : opValid = 1 := by simp [hopValid, hact1, hisOpTag1]
    by_cases h0 : opHash = VestaFp.ofNat 0
    · subst h0
      simp only [↓reduceIte, op1_ne 0 1 (by omega) (by omega) (by omega),
        op1_ne 0 2 (by omega) (by omega) (by omega), op1_ne 0 3 (by omega) (by omega) (by omega),
        op1_ne 0 4 (by omega) (by omega) (by omega), op1_ne 0 5 (by omega) (by omega) (by omega),
        op1_ne 0 6 (by omega) (by omega) (by omega), op1_ne 0 7 (by omega) (by omega) (by omega),
        op1_ne 0 8 (by omega) (by omega) (by omega)] at hopCar hopCdr hopAtom hopCommit hopOpen hopSecret hopNum hopU64 hopComm ⊢
      have hsec0 : secU64Hash = 0 := hsec0_of_not_sec (by simp [hactiveSecret, hopSecret])
      have hok : okPerOp = vIsNil + vIsCons := by
        simp [hokPerOp, hopCar, hopCdr, hopAtom, hopCommit, hopOpen, hopSecret, hopNum, hopU64,
          hopComm, weightedSum]
      have hres : resVal = carRes := by
        rw [hresVal]; simp [weightedSumPtr, weightedSum, hopCar, hopCdr, hopAtom, hopCommit,
          hopOpen, hopSecret, hopNum, hopU64, hopComm]
      by_cases hcons : v.tag = Tag.cons
      · have hnil : v.tag ≠ Tag.nil := hcons ▸ tag_nil_ne_cons.symm
        have hvCons1 : vIsCons = 1 := by simp [hvIsCons, hcons]
        have hvNil0 : vIsNil = 0 := by simp [hvIsNil, hnil]
        have hactUnp : activeConsUnpack = 1 := by
          simp [hactiveConsUnpack, hopValid1, hcarOrCdrCons, hopCar, hopCdr, hvCons1]
        have hactO0 : activeOpenComm = 0 := by
          simp [hactiveOpenComm, hopenOrSecretValid, hopOpen, hopSecret]
        have hactAdv : activeConsUnpack + activeOpenComm = 1 := by simp [hactUnp, hactO0]
        have hadvEq : op1AdvicePtr = resVal := by simp [hop1AdvicePtr, hopSecret]
        have hpair := hpairRes hactUnp
        have hvt := hvalTag hactAdv
        have hnc := hnilCanon hactAdv
        rw [hadvEq] at hvt hnc
        simp only [hcons, ↓reduceIte, hisOk, hisOpTag1, hok, hvNil0, hvCons1, zero_add, and_self,
          sub_self, true_and, hsec0]
        refine ⟨?_, hvt, hnc, trivial⟩
        simp only [hres, hcarRes, hvCons1, ↓reduceIte]
        exact ⟨pair2, hpair, hpairMem hactUnp⟩
      · simp only [hcons, ↓reduceIte]
        have hvCons0 : vIsCons = 0 := by simp [hvIsCons, hcons]
        by_cases hnil : v.tag = Tag.nil
        · have hvNil1 : vIsNil = 1 := by simp [hvIsNil, hnil]
          simp only [hnil, ↓reduceIte, hisOk, hisOpTag1, hok, hvNil1, hvCons0, add_zero, and_self,
            sub_self, true_and, hsec0]
          simp [hres, hcarRes, hvCons0]
        · have hvNil0 : vIsNil = 0 := by simp [hvIsNil, hnil]
          simp [hnil, hisOk, hisOpTag1, hok, hvNil0, hvCons0, hsec0]
    · simp only [h0, ↓reduceIte]
      by_cases h1 : opHash = VestaFp.ofNat 1
      · subst h1
        simp only [↓reduceIte, op1_ne 1 0 (by omega) (by omega) (by omega),
          op1_ne 1 2 (by omega) (by omega) (by omega), op1_ne 1 3 (by omega) (by omega) (by omega),
          op1_ne 1 4 (by omega) (by omega) (by omega), op1_ne 1 5 (by omega) (by omega) (by omega),
          op1_ne 1 6 (by omega) (by omega) (by omega), op1_ne 1 7 (by omega) (by omega) (by omega),
          op1_ne 1 8 (by omega) (by omega) (by omega)] at hopCar hopCdr hopAtom hopCommit hopOpen hopSecret hopNum hopU64 hopComm ⊢
        have hsec0 : secU64Hash = 0 := hsec0_of_not_sec (by simp [hactiveSecret, hopSecret])
        have hok : okPerOp = vIsNil + vIsCons := by
          simp [hokPerOp, hopCar, hopCdr, hopAtom, hopCommit, hopOpen, hopSecret, hopNum, hopU64,
            hopComm, weightedSum]
        have hres : resVal = cdrRes := by
          rw [hresVal]; simp [weightedSumPtr, weightedSum, hopCar, hopCdr, hopAtom, hopCommit,
            hopOpen, hopSecret, hopNum, hopU64, hopComm]
        by_cases hcons : v.tag = Tag.cons
        · have hnil : v.tag ≠ Tag.nil := hcons ▸ tag_nil_ne_cons.symm
          have hvCons1 : vIsCons = 1 := by simp [hvIsCons, hcons]
          have hvNil0 : vIsNil = 0 := by simp [hvIsNil, hnil]
          have hactUnp : activeConsUnpack = 1 := by
            simp [hactiveConsUnpack, hopValid1, hcarOrCdrCons, hopCar, hopCdr, hvCons1]
          have hactO0 : activeOpenComm = 0 := by
            simp [hactiveOpenComm, hopenOrSecretValid, hopOpen, hopSecret]
          have hactAdv : activeConsUnpack + activeOpenComm = 1 := by simp [hactUnp, hactO0]
          have hadvEq : op1AdvicePtr = resVal := by simp [hop1AdvicePtr, hopSecret]
          have hpair := hpairRes hactUnp
          have hvt := hvalTag hactAdv
          have hnc := hnilCanon hactAdv
          rw [hadvEq] at hvt hnc
          simp only [hcons, ↓reduceIte, hisOk, hisOpTag1, hok, hvNil0, hvCons1, zero_add, and_self,
            sub_self, true_and, hsec0]
          refine ⟨?_, hvt, hnc, trivial⟩
          simp only [hres, hcdrRes, hvCons1, ↓reduceIte]
          exact ⟨pair1, hpair, hpairMem hactUnp⟩
        · simp only [hcons, ↓reduceIte]
          have hvCons0 : vIsCons = 0 := by simp [hvIsCons, hcons]
          by_cases hnil : v.tag = Tag.nil
          · have hvNil1 : vIsNil = 1 := by simp [hvIsNil, hnil]
            simp only [hnil, ↓reduceIte, hisOk, hisOpTag1, hok, hvNil1, hvCons0, add_zero, and_self,
              sub_self, true_and, hsec0]
            simp [hres, hcdrRes, hvCons0]
          · have hvNil0 : vIsNil = 0 := by simp [hvIsNil, hnil]
            simp [hnil, hisOk, hisOpTag1, hok, hvNil0, hvCons0, hsec0]
      · simp only [h1, ↓reduceIte]
        by_cases h2 : opHash = VestaFp.ofNat 2
        · subst h2
          simp only [↓reduceIte, op1_ne 2 0 (by omega) (by omega) (by omega),
            op1_ne 2 1 (by omega) (by omega) (by omega), op1_ne 2 3 (by omega) (by omega) (by omega),
            op1_ne 2 4 (by omega) (by omega) (by omega), op1_ne 2 5 (by omega) (by omega) (by omega),
            op1_ne 2 6 (by omega) (by omega) (by omega), op1_ne 2 7 (by omega) (by omega) (by omega),
            op1_ne 2 8 (by omega) (by omega) (by omega)] at hopCar hopCdr hopAtom hopCommit hopOpen hopSecret hopNum hopU64 hopComm ⊢
          have hsec0 : secU64Hash = 0 := hsec0_of_not_sec (by simp [hactiveSecret, hopSecret])
          have hok : okPerOp = 1 := by
            simp [hokPerOp, hopCar, hopCdr, hopAtom, hopCommit, hopOpen, hopSecret, hopNum, hopU64,
              hopComm, weightedSum]
          have hres : resVal = if 1 - vIsCons = 1 then tPtr else nilPtr := by
            rw [hresVal]; simp [weightedSumPtr, weightedSum, hopCar, hopCdr, hopAtom, hopCommit,
              hopOpen, hopSecret, hopNum, hopU64, hopComm]
          refine ⟨by simp [hisOk, hisOpTag1, hok], ?_, hsec0⟩
          rw [hres, hvIsCons]
          by_cases hc' : v.tag = Tag.cons <;> simp [hc']
        · simp only [h2, ↓reduceIte]
          by_cases h3 : opHash = VestaFp.ofNat 3
          · subst h3
            simp only [↓reduceIte, op1_ne 3 0 (by omega) (by omega) (by omega),
              op1_ne 3 1 (by omega) (by omega) (by omega), op1_ne 3 2 (by omega) (by omega) (by omega),
              op1_ne 3 4 (by omega) (by omega) (by omega), op1_ne 3 5 (by omega) (by omega) (by omega),
              op1_ne 3 6 (by omega) (by omega) (by omega), op1_ne 3 7 (by omega) (by omega) (by omega),
              op1_ne 3 8 (by omega) (by omega) (by omega)] at hopCar hopCdr hopAtom hopCommit hopOpen hopSecret hopNum hopU64 hopComm ⊢
            have hsec0 : secU64Hash = 0 := hsec0_of_not_sec (by simp [hactiveSecret, hopSecret])
            have hok : okPerOp = 1 := by
              simp [hokPerOp, hopCar, hopCdr, hopAtom, hopCommit, hopOpen, hopSecret, hopNum,
                hopU64, hopComm, weightedSum]
            refine ⟨by simp [hisOk, hisOpTag1, hok], ?_, hsec0⟩
            rw [hresVal]
            simp [weightedSumPtr, weightedSum, hopCar, hopCdr, hopAtom, hopCommit, hopOpen,
              hopSecret, hopNum, hopU64, hopComm, hcommitH hopCommit]
          · simp only [h3, ↓reduceIte]
            by_cases h4 : opHash = VestaFp.ofNat 4
            · subst h4
              simp only [↓reduceIte, op1_ne 4 0 (by omega) (by omega) (by omega),
                op1_ne 4 1 (by omega) (by omega) (by omega), op1_ne 4 2 (by omega) (by omega) (by omega),
                op1_ne 4 3 (by omega) (by omega) (by omega), op1_ne 4 5 (by omega) (by omega) (by omega),
                op1_ne 4 6 (by omega) (by omega) (by omega), op1_ne 4 7 (by omega) (by omega) (by omega),
                op1_ne 4 8 (by omega) (by omega) (by omega)] at hopCar hopCdr hopAtom hopCommit hopOpen hopSecret hopNum hopU64 hopComm ⊢
              have hsec0 : secU64Hash = 0 := hsec0_of_not_sec (by simp [hactiveSecret, hopSecret])
              have hok : okPerOp = vIsComm + vIsNum := by
                simp [hokPerOp, hopCar, hopCdr, hopAtom, hopCommit, hopOpen, hopSecret, hopNum,
                  hopU64, hopComm, weightedSum]
              have hres : resVal = commPayload := by
                rw [hresVal]; simp [weightedSumPtr, weightedSum, hopCar, hopCdr, hopAtom, hopCommit,
                  hopOpen, hopSecret, hopNum, hopU64, hopComm]
              by_cases hcn : v.tag = Tag.comm ∨ v.tag = Tag.num
              · have hcn1 : vIsComm + vIsNum = 1 := by
                  rcases hcn with hc' | hn'
                  · simp [hvIsComm, hvIsNum, hc', tag_comm_ne_num]
                  · simp [hvIsComm, hvIsNum, hn', tag_comm_ne_num.symm]
                have hactO : activeOpenComm = 1 := by
                  simp [hactiveOpenComm, hopValid1, hopenOrSecretValid, hopOpen, hopSecret, hcn1]
                have hactC0 : activeConsUnpack = 0 := by
                  simp [hactiveConsUnpack, hcarOrCdrCons, hopCar, hopCdr]
                have hactAdv : activeConsUnpack + activeOpenComm = 1 := by simp [hactC0, hactO]
                have hadvEq : op1AdvicePtr = resVal := by simp [hop1AdvicePtr, hopSecret]
                have hvt := hvalTag hactAdv
                have hnc := hnilCanon hactAdv
                rw [hadvEq] at hvt hnc
                simp only [hcn, ↓reduceIte, hisOk, hisOpTag1, hok, hcn1, and_self, sub_self, true_and, hsec0]
                refine ⟨?_, hvt, hnc, trivial⟩
                rw [hres]
                exact ⟨commSec, hcommRes hactO, hcommMem hactO⟩
              · push Not at hcn
                have hcn0 : vIsComm + vIsNum = 0 := by simp [hvIsComm, hvIsNum, hcn.1, hcn.2]
                simp [hcn.1, hcn.2, hisOk, hisOpTag1, hok, hcn0, hsec0]
            · simp only [h4, ↓reduceIte]
              by_cases h5 : opHash = VestaFp.ofNat 5
              · subst h5
                simp only [↓reduceIte, op1_ne 5 0 (by omega) (by omega) (by omega),
                  op1_ne 5 1 (by omega) (by omega) (by omega), op1_ne 5 2 (by omega) (by omega) (by omega),
                  op1_ne 5 3 (by omega) (by omega) (by omega), op1_ne 5 4 (by omega) (by omega) (by omega),
                  op1_ne 5 6 (by omega) (by omega) (by omega), op1_ne 5 7 (by omega) (by omega) (by omega),
                  op1_ne 5 8 (by omega) (by omega) (by omega)] at hopCar hopCdr hopAtom hopCommit hopOpen hopSecret hopNum hopU64 hopComm ⊢
                have hok : okPerOp = vIsComm + vIsNum := by
                  simp [hokPerOp, hopCar, hopCdr, hopAtom, hopCommit, hopOpen, hopSecret, hopNum,
                    hopU64, hopComm, weightedSum]
                have hres : resVal = ⟨Tag.num, commSec⟩ := by
                  rw [hresVal]; simp [weightedSumPtr, weightedSum, hopCar, hopCdr, hopAtom,
                    hopCommit, hopOpen, hopSecret, hopNum, hopU64, hopComm]
                by_cases hcn : v.tag = Tag.comm ∨ v.tag = Tag.num
                · have hcn1 : vIsComm + vIsNum = 1 := by
                    rcases hcn with hc' | hn'
                    · simp [hvIsComm, hvIsNum, hc', tag_comm_ne_num]
                    · simp [hvIsComm, hvIsNum, hn', tag_comm_ne_num.symm]
                  have hactO : activeOpenComm = 1 := by
                    simp [hactiveOpenComm, hopValid1, hopenOrSecretValid, hopOpen, hopSecret, hcn1]
                  have hactC0 : activeConsUnpack = 0 := by
                    simp [hactiveConsUnpack, hcarOrCdrCons, hopCar, hopCdr]
                  have hactAdv : activeConsUnpack + activeOpenComm = 1 := by simp [hactC0, hactO]
                  have hadvEq : op1AdvicePtr = commPayload := by simp [hop1AdvicePtr, hopSecret]
                  have hvt := hvalTag hactAdv
                  have hnc := hnilCanon hactAdv
                  rw [hadvEq] at hvt hnc
                  have hactSec1 : activeSecret = 1 := by simp [hactiveSecret, hactO, hopSecret]
                  simp only [hcn, ↓reduceIte, hisOk, hisOpTag1, hok, hcn1, and_self, sub_self,
                    true_and]
                  exact ⟨commSec, commPayload, hcommRes hactO, hcommMem hactO, hres, hvt, hnc,
                    by simp [hsecU64Hash, hactSec1]⟩
                · push Not at hcn
                  have hcn0 : vIsComm + vIsNum = 0 := by simp [hvIsComm, hvIsNum, hcn.1, hcn.2]
                  have hactO0 : activeOpenComm = 0 := by
                    simp [hactiveOpenComm, hopenOrSecretValid, hcn0]
                  have hsec0 : secU64Hash = 0 := hsec0_of_not_sec (by simp [hactiveSecret, hactO0])
                  simp [hcn.1, hcn.2, hisOk, hisOpTag1, hok, hcn0, hsec0]
              · simp only [h5, ↓reduceIte]
                have hsec0 : secU64Hash = 0 := hsec0_of_not_sec (by simp [hactiveSecret, hopSecret, h5])
                by_cases h6 : opHash = VestaFp.ofNat 6
                · subst h6
                  simp only [↓reduceIte, op1_ne 6 0 (by omega) (by omega) (by omega),
                    op1_ne 6 1 (by omega) (by omega) (by omega), op1_ne 6 2 (by omega) (by omega) (by omega),
                    op1_ne 6 3 (by omega) (by omega) (by omega), op1_ne 6 4 (by omega) (by omega) (by omega),
                    op1_ne 6 5 (by omega) (by omega) (by omega), op1_ne 6 7 (by omega) (by omega) (by omega),
                    op1_ne 6 8 (by omega) (by omega) (by omega)] at hopCar hopCdr hopAtom hopCommit hopOpen hopSecret hopNum hopU64 hopComm ⊢
                  have hok : okPerOp = vIsNum + vIsU64 + vIsComm := by
                    simp [hokPerOp, hopCar, hopCdr, hopAtom, hopCommit, hopOpen, hopSecret, hopNum,
                      hopU64, hopComm, weightedSum]
                  have hres : resVal = ⟨Tag.num, v.hash⟩ := by
                    rw [hresVal]; simp [weightedSumPtr, weightedSum, hopCar, hopCdr, hopAtom,
                      hopCommit, hopOpen, hopSecret, hopNum, hopU64, hopComm]
                  by_cases hty : v.tag = Tag.num ∨ v.tag = Tag.u64 ∨ v.tag = Tag.comm
                  · have hty1 : vIsNum + vIsU64 + vIsComm = 1 := by
                      rcases hty with ht | ht | ht
                      · simp [hvIsNum, hvIsU64, hvIsComm, ht, tag_num_ne_u64, tag_num_ne_comm]
                      · simp [hvIsNum, hvIsU64, hvIsComm, ht, tag_num_ne_u64.symm, tag_u64_ne_comm]
                      · simp [hvIsNum, hvIsU64, hvIsComm, ht, tag_num_ne_comm.symm, tag_u64_ne_comm.symm]
                    simp only [hty, ↓reduceIte, hisOk, hisOpTag1, hok, hty1, and_self, sub_self,
                      true_and, hsec0]
                    exact ⟨hres, trivial⟩
                  · push Not at hty
                    have hty0 : vIsNum + vIsU64 + vIsComm = 0 := by
                      simp [hvIsNum, hvIsU64, hvIsComm, hty.1, hty.2.1, hty.2.2]
                    simp [hty.1, hty.2.1, hty.2.2, hisOk, hisOpTag1, hok, hty0, hsec0]
                · simp only [h6, ↓reduceIte]
                  by_cases h7 : opHash = VestaFp.ofNat 7
                  · subst h7
                    simp only [↓reduceIte, op1_ne 7 0 (by omega) (by omega) (by omega),
                      op1_ne 7 1 (by omega) (by omega) (by omega), op1_ne 7 2 (by omega) (by omega) (by omega),
                      op1_ne 7 3 (by omega) (by omega) (by omega), op1_ne 7 4 (by omega) (by omega) (by omega),
                      op1_ne 7 5 (by omega) (by omega) (by omega), op1_ne 7 6 (by omega) (by omega) (by omega),
                      op1_ne 7 8 (by omega) (by omega) (by omega)] at hopCar hopCdr hopAtom hopCommit hopOpen hopSecret hopNum hopU64 hopComm ⊢
                    have hok : okPerOp = vIsNum + vIsU64 := by
                      simp [hokPerOp, hopCar, hopCdr, hopAtom, hopCommit, hopOpen, hopSecret,
                        hopNum, hopU64, hopComm, weightedSum]
                    have hres : resVal = ⟨Tag.u64, u64Hash⟩ := by
                      rw [hresVal]; simp [weightedSumPtr, weightedSum, hopCar, hopCdr, hopAtom,
                        hopCommit, hopOpen, hopSecret, hopNum, hopU64, hopComm]
                    by_cases hnum : v.tag = Tag.num
                    · have hvNum1 : vIsNum = 1 := by simp [hvIsNum, hnum]
                      have hvU64_0 : vIsU64 = 0 := by simp [hvIsU64, hnum, tag_num_ne_u64]
                      have hactT : activeTrunc = 1 := by
                        simp [hactiveTrunc, hopValid1, hu64Num, hopU64, hvNum1]
                      simp only [hnum, ↓reduceIte, hisOk, hisOpTag1, hok, hvNum1, hvU64_0,
                        add_zero, and_self, sub_self, true_and, hsec0]
                      simp [hres, hu64Hash, hvNum1, htruncHash, hactT]
                    · simp only [hnum, ↓reduceIte]
                      have hvNum0 : vIsNum = 0 := by simp [hvIsNum, hnum]
                      by_cases hu64t : v.tag = Tag.u64
                      · have hvU64_1 : vIsU64 = 1 := by simp [hvIsU64, hu64t]
                        simp only [hu64t, ↓reduceIte, hisOk, hisOpTag1, hok, hvNum0, hvU64_1,
                          zero_add, and_self, sub_self, true_and, hsec0]
                        simp [hres, hu64Hash, hvNum0]
                      · have hvU64_0 : vIsU64 = 0 := by simp [hvIsU64, hu64t]
                        simp [hu64t, hisOk, hisOpTag1, hok, hvNum0, hvU64_0, hsec0]
                  · simp only [h7, ↓reduceIte]
                    by_cases h8 : opHash = VestaFp.ofNat 8
                    · subst h8
                      simp only [↓reduceIte, op1_ne 8 0 (by omega) (by omega) (by omega),
                        op1_ne 8 1 (by omega) (by omega) (by omega), op1_ne 8 2 (by omega) (by omega) (by omega),
                        op1_ne 8 3 (by omega) (by omega) (by omega), op1_ne 8 4 (by omega) (by omega) (by omega),
                        op1_ne 8 5 (by omega) (by omega) (by omega), op1_ne 8 6 (by omega) (by omega) (by omega),
                        op1_ne 8 7 (by omega) (by omega) (by omega)] at hopCar hopCdr hopAtom hopCommit hopOpen hopSecret hopNum hopU64 hopComm ⊢
                      have hok : okPerOp = vIsComm + vIsNum := by
                        simp [hokPerOp, hopCar, hopCdr, hopAtom, hopCommit, hopOpen, hopSecret,
                          hopNum, hopU64, hopComm, weightedSum]
                      have hres : resVal = ⟨Tag.comm, v.hash⟩ := by
                        rw [hresVal]; simp [weightedSumPtr, weightedSum, hopCar, hopCdr, hopAtom,
                          hopCommit, hopOpen, hopSecret, hopNum, hopU64, hopComm]
                      by_cases hcn : v.tag = Tag.comm ∨ v.tag = Tag.num
                      · have hcn1 : vIsComm + vIsNum = 1 := by
                          rcases hcn with hc' | hn'
                          · simp [hvIsComm, hvIsNum, hc', tag_comm_ne_num]
                          · simp [hvIsComm, hvIsNum, hn', tag_comm_ne_num.symm]
                        simp only [hcn, ↓reduceIte, hisOk, hisOpTag1, hok, hcn1, and_self, sub_self,
                          true_and, hsec0]
                        exact ⟨hres, trivial⟩
                      · push Not at hcn
                        have hcn0 : vIsComm + vIsNum = 0 := by simp [hvIsComm, hvIsNum, hcn.1, hcn.2]
                        simp [hcn.1, hcn.2, hisOk, hisOpTag1, hok, hcn0, hsec0]
                    · simp only [h8, ↓reduceIte]
                      have hok0 : okPerOp = 0 := by
                        simp [hokPerOp, hopCar, hopCdr, hopAtom, hopCommit, hopOpen, hopSecret,
                          hopNum, hopU64, hopComm, h0, h1, h2, h3, h4, h5, h6, h7, h8, weightedSum]
                      simp [hisOk, hisOpTag1, hok0, hsec0]

/-- Honest advice output agreement for `stepOp1`, proved in the same single `VMMode` pass as
soundness, completeness, and causality. -/
def stepOp1HonestPost (store : Store) (active : VestaFp) (opPtr v : Ptr VestaFp)
    (out : (Ptr VestaFp × VestaFp) × VestaFp) : Prop :=
  active = 1 → opPtr.tag = Tag.op →
    (opPtr.hash = VestaFp.ofNat 0 → v.tag = Tag.cons →
      ∀ a b, store.pairs[v.hash]? = some (a, b) → out.1.1 = a) ∧
    (opPtr.hash = VestaFp.ofNat 1 → v.tag = Tag.cons →
      ∀ a b, store.pairs[v.hash]? = some (a, b) → out.1.1 = b) ∧
    (opPtr.hash = VestaFp.ofNat 4 → (v.tag = Tag.comm ∨ v.tag = Tag.num) →
      ∀ s p, store.comms[v.hash]? = some (s, p) → out.1.1 = p) ∧
    (opPtr.hash = VestaFp.ofNat 5 → (v.tag = Tag.comm ∨ v.tag = Tag.num) →
      ∀ s p, store.comms[v.hash]? = some (s, p) →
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

private def Op1Sels.Eval (env : Env VestaFp) (active : Lin VestaFp)
    (opPtr v : Ptr (Lin VestaFp)) (s : Op1Sels) : Prop :=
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

private def Op1Mid.Eval (env : Env VestaFp) (v : Ptr (Lin VestaFp))
    (s : Op1Sels) (m : Op1Mid) : Prop :=
  m.carOrCdrCons.eval env = (if (s.opCar + s.opCdr).eval env = 1 ∧ s.vIsCons.eval env = 1 then 1 else 0) ∧
  m.activeConsUnpack.eval env = (if s.opValid.eval env = 1 ∧ m.carOrCdrCons.eval env = 1 then 1 else 0) ∧
  m.openOrSecretValid.eval env = (if (s.opOpen + s.opSecret).eval env = 1 ∧ (s.vIsComm + s.vIsNum).eval env = 1 then 1 else 0) ∧
  m.activeOpenComm.eval env = (if s.opValid.eval env = 1 ∧ m.openOrSecretValid.eval env = 1 then 1 else 0) ∧
  (m.activeConsUnpack.eval env = 1 →
    Lang.hashPair (evalShape (In := Ptr) env m.carPtr) (evalShape (In := Ptr) env m.cdrPtr) = v.hash.eval env) ∧
  (s.opCommit.eval env = 1 → m.commitH.eval env = Lang.poseidonCommHash 0 (evalShape (In := Ptr) env v)) ∧
  (m.activeOpenComm.eval env = 1 →
    Lang.poseidonCommHash (m.commSec.eval env) (evalShape (In := Ptr) env m.commPayload) = v.hash.eval env) ∧
  evalShape (In := Ptr) env m.carRes = (if s.vIsCons.eval env = 1 then evalShape (In := Ptr) env m.carPtr else nilPtr) ∧
  evalShape (In := Ptr) env m.cdrRes = (if s.vIsCons.eval env = 1 then evalShape (In := Ptr) env m.cdrPtr else nilPtr) ∧
  m.u64Num.eval env = (if s.opU64.eval env = 1 ∧ s.vIsNum.eval env = 1 then 1 else 0) ∧
  m.activeTrunc.eval env = (if s.opValid.eval env = 1 ∧ m.u64Num.eval env = 1 then 1 else 0) ∧
  m.truncHash.eval env = (if m.activeTrunc.eval env = 1 then VestaFp.ofNat ((v.hash.eval env).toNat % 2 ^ 64) else 0) ∧
  m.u64Hash.eval env = (if s.vIsNum.eval env = 1 then m.truncHash.eval env else v.hash.eval env)

private def Op1Mid.Wf (b : Bool) (n : Nat) (m : Op1Mid) : Prop :=
  m.carOrCdrCons.wfBelow b n ∧ m.activeConsUnpack.wfBelow b n ∧
  m.openOrSecretValid.wfBelow b n ∧ m.activeOpenComm.wfBelow b n ∧
  AllWires.all (T := Ptr) (Lin.wfBelow b n) m.carPtr ∧
  AllWires.all (T := Ptr) (Lin.wfBelow b n) m.cdrPtr ∧
  m.commitH.wfBelow b n ∧ m.commSec.wfBelow b n ∧
  AllWires.all (T := Ptr) (Lin.wfBelow b n) m.commPayload ∧
  AllWires.all (T := Ptr) (Lin.wfBelow b n) m.carRes ∧
  AllWires.all (T := Ptr) (Lin.wfBelow b n) m.cdrRes ∧
  m.u64Num.wfBelow b n ∧ m.activeTrunc.wfBelow b n ∧
  m.truncHash.wfBelow b n ∧ m.u64Hash.wfBelow b n

private def stepOp1Tail (v : Ptr (Lin VestaFp)) (s : Op1Sels) (m : Op1Mid) :
    Circuit VestaFp H ((Ptr (Lin VestaFp) × Lin VestaFp) × Lin VestaFp) := do
  let vIsNilOrCons  := s.vIsNil + s.vIsCons
  let vIsCommOrNum  := s.vIsComm + s.vIsNum
  let vIsNumOrU64   := s.vIsNum + s.vIsU64
  let vIsNumU64Comm := s.vIsNum + s.vIsU64 + s.vIsComm
  let atomRes : Ptr (Lin VestaFp) := boolPtrLin (1 - s.vIsCons)
  let commitRes : Ptr (Lin VestaFp) := ⟨.const Tag.comm, m.commitH⟩
  let openRes : Ptr (Lin VestaFp) := m.commPayload
  let secretRes : Ptr (Lin VestaFp) := ⟨.const Tag.num, m.commSec⟩
  let numRes : Ptr (Lin VestaFp) := ⟨.const Tag.num, v.hash⟩
  let u64Res : Ptr (Lin VestaFp) := ⟨.const Tag.u64, m.u64Hash⟩
  let commRes : Ptr (Lin VestaFp) := ⟨.const Tag.comm, v.hash⟩
  let okPerOp ← caseSelect [
    (s.opCar, vIsNilOrCons), (s.opCdr, vIsNilOrCons), (s.opAtom, 1), (s.opCommit, 1),
    (s.opOpen, vIsCommOrNum), (s.opSecret, vIsCommOrNum),
    (s.opNum, vIsNumU64Comm), (s.opU64, vIsNumOrU64), (s.opComm, vIsCommOrNum)
  ]
  let isOk ← boolAnd s.isOpTag okPerOp
  let resVal ← caseSelectPtr [
    (s.opCar, m.carRes), (s.opCdr, m.cdrRes), (s.opAtom, atomRes), (s.opCommit, commitRes),
    (s.opOpen, openRes), (s.opSecret, secretRes), (s.opNum, numRes), (s.opU64, u64Res),
    (s.opComm, commRes)
  ]
  let activeOp1Advice := m.activeConsUnpack + m.activeOpenComm
  let op1AdvicePtr ← VM.selectPtr s.opSecret m.commPayload resVal
  condAssertValTag activeOp1Advice op1AdvicePtr.tag
  condAssertNilCanon activeOp1Advice op1AdvicePtr
  let activeSecret ← boolAnd m.activeOpenComm s.opSecret
  let secU64Hash ← condU64HashGate activeSecret Tag.u64 m.commPayload
  pure ((resVal, 1 - isOk), secU64Hash)

private def stepOp1Mid (proj : H → Store) (v : Ptr (Lin VestaFp)) (s : Op1Sels) :
    Circuit VestaFp H ((Ptr (Lin VestaFp) × Lin VestaFp) × Lin VestaFp) := do
  let params := Lang.poseidonT5Params
  let vIsCommOrNum := s.vIsComm + s.vIsNum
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
    carPtr, cdrPtr, commitH, commSec, commPayload, carRes, cdrRes,
    u64Num, activeTrunc, truncHash, u64Hash⟩

private theorem stepOp1_eq_split (proj : H → Store) (active : Lin VestaFp)
    (opPtr v : Ptr (Lin VestaFp)) :
    stepOp1 (H := H) proj active opPtr v = scope "stepOp1" (do
      let isOpTag ← isEqual opPtr.tag (.const Tag.op)
      let opValid ← boolAnd active isOpTag
      let opCar    ← isEqual opPtr.hash (.const (VestaFp.ofNat 0))
      let opCdr    ← isEqual opPtr.hash (.const (VestaFp.ofNat 1))
      let opAtom   ← isEqual opPtr.hash (.const (VestaFp.ofNat 2))
      let opCommit ← isEqual opPtr.hash (.const (VestaFp.ofNat 3))
      let opOpen   ← isEqual opPtr.hash (.const (VestaFp.ofNat 4))
      let opSecret ← isEqual opPtr.hash (.const (VestaFp.ofNat 5))
      let opNum    ← isEqual opPtr.hash (.const (VestaFp.ofNat 6))
      let opU64    ← isEqual opPtr.hash (.const (VestaFp.ofNat 7))
      let opComm   ← isEqual opPtr.hash (.const (VestaFp.ofNat 8))
      let vIsNil  ← isEqual v.tag (.const Tag.nil)
      let vIsCons ← isEqual v.tag (.const Tag.cons)
      let vIsNum  ← isEqual v.tag (.const Tag.num)
      let vIsU64  ← isEqual v.tag (.const Tag.u64)
      let vIsComm ← isEqual v.tag (.const Tag.comm)
      stepOp1Mid proj v ⟨isOpTag, opValid, opCar, opCdr, opAtom, opCommit, opOpen, opSecret,
        opNum, opU64, opComm, vIsNil, vIsCons, vIsNum, vIsU64, vIsComm⟩) := rfl

private theorem stepOp1_honest_aux (store : Store) (active : VestaFp) (opPtr v : Ptr VestaFp)
    (isOpTag opValid opCar opCdr opAtom opCommit opOpen opSecret opNum opU64 opComm
      _vIsNil vIsCons vIsNum _vIsU64 vIsComm
      carOrCdrCons activeConsUnpack openOrSecretValid activeOpenComm
      commitH commSec u64Hash activeSecret secU64Hash : VestaFp)
    (carPtr cdrPtr commPayload carRes cdrRes resVal : Ptr VestaFp)
    (hisOpTag : isOpTag = if opPtr.tag = Tag.op then 1 else 0)
    (hopValid : opValid = if active = 1 ∧ isOpTag = 1 then 1 else 0)
    (hopCar : opCar = if opPtr.hash = VestaFp.ofNat 0 then 1 else 0)
    (hopCdr : opCdr = if opPtr.hash = VestaFp.ofNat 1 then 1 else 0)
    (hopAtom : opAtom = if opPtr.hash = VestaFp.ofNat 2 then 1 else 0)
    (hopCommit : opCommit = if opPtr.hash = VestaFp.ofNat 3 then 1 else 0)
    (hopOpen : opOpen = if opPtr.hash = VestaFp.ofNat 4 then 1 else 0)
    (hopSecret : opSecret = if opPtr.hash = VestaFp.ofNat 5 then 1 else 0)
    (hopNum : opNum = if opPtr.hash = VestaFp.ofNat 6 then 1 else 0)
    (hopU64 : opU64 = if opPtr.hash = VestaFp.ofNat 7 then 1 else 0)
    (hopComm : opComm = if opPtr.hash = VestaFp.ofNat 8 then 1 else 0)
    (hvIsCons : vIsCons = if v.tag = Tag.cons then 1 else 0)
    (hvIsNum : vIsNum = if v.tag = Tag.num then 1 else 0)
    (hvIsComm : vIsComm = if v.tag = Tag.comm then 1 else 0)
    (hcarOrCdrCons : carOrCdrCons = if opCar + opCdr = 1 ∧ vIsCons = 1 then 1 else 0)
    (hactiveConsUnpack : activeConsUnpack = if opValid = 1 ∧ carOrCdrCons = 1 then 1 else 0)
    (hopenOrSecretValid : openOrSecretValid = if opOpen + opSecret = 1 ∧ vIsComm + vIsNum = 1 then 1 else 0)
    (hactiveOpenComm : activeOpenComm = if opValid = 1 ∧ openOrSecretValid = 1 then 1 else 0)
    (hcarRes : carRes = if vIsCons = 1 then carPtr else nilPtr)
    (hcdrRes : cdrRes = if vIsCons = 1 then cdrPtr else nilPtr)
    (hresVal : resVal = weightedSumPtr [
      (opCar, carRes), (opCdr, cdrRes),
      (opAtom, if 1 - vIsCons = 1 then tPtr else nilPtr),
      (opCommit, ⟨Tag.comm, commitH⟩), (opOpen, commPayload),
      (opSecret, ⟨Tag.num, commSec⟩), (opNum, ⟨Tag.num, v.hash⟩),
      (opU64, ⟨Tag.u64, u64Hash⟩), (opComm, ⟨Tag.comm, v.hash⟩)])
    (hactiveSecret : activeSecret = if activeOpenComm = 1 ∧ opSecret = 1 then 1 else 0)
    (hsecU64Hash : secU64Hash = if activeSecret = 1 ∧ commPayload.tag = Tag.u64 then commPayload.hash else 0)
    (hhonCons : ∀ a b, activeConsUnpack = 1 → store.pairs[v.hash]? = some (a, b) → carPtr = a ∧ cdrPtr = b)
    (hhonComm : ∀ s p, activeConsUnpack = 0 → activeOpenComm = 1 → store.comms[v.hash]? = some (s, p) →
      commSec = s ∧ commPayload = p)
    (isErr : VestaFp) :
    stepOp1HonestPost store active opPtr v ((resVal, isErr), secU64Hash) := by
  intro hact1 htag
  have hisOpTag1 : isOpTag = 1 := by simp [hisOpTag, htag]
  have hopValid1 : opValid = 1 := by simp [hopValid, hact1, hisOpTag1]
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro h0 hcons a b hpre'
    have hactUnp : activeConsUnpack = 1 := by
      simp [hactiveConsUnpack, hopValid1, hcarOrCdrCons, hopCar, hopCdr, h0,
        op1_ne 0 1 (by omega) (by omega) (by omega), hvIsCons, hcons]
    have hp1 := (hhonCons a b hactUnp hpre').1
    rw [hresVal]
    simp [weightedSumPtr, weightedSum, hopCar, hopCdr, hopAtom, hopCommit, hopOpen, hopSecret,
      hopNum, hopU64, hopComm, h0, op1_ne 0 1 (by omega) (by omega) (by omega),
      op1_ne 0 2 (by omega) (by omega) (by omega), op1_ne 0 3 (by omega) (by omega) (by omega),
      op1_ne 0 4 (by omega) (by omega) (by omega), op1_ne 0 5 (by omega) (by omega) (by omega),
      op1_ne 0 6 (by omega) (by omega) (by omega), op1_ne 0 7 (by omega) (by omega) (by omega),
      op1_ne 0 8 (by omega) (by omega) (by omega), hcarRes, hvIsCons, hcons, hp1]
  · intro h1' hcons a b hpre'
    have hactUnp : activeConsUnpack = 1 := by
      simp [hactiveConsUnpack, hopValid1, hcarOrCdrCons, hopCar, hopCdr, h1',
        op1_ne 1 0 (by omega) (by omega) (by omega), hvIsCons, hcons]
    have hp2 := (hhonCons a b hactUnp hpre').2
    rw [hresVal]
    simp [weightedSumPtr, weightedSum, hopCar, hopCdr, hopAtom, hopCommit, hopOpen, hopSecret,
      hopNum, hopU64, hopComm, h1', op1_ne 1 0 (by omega) (by omega) (by omega),
      op1_ne 1 2 (by omega) (by omega) (by omega), op1_ne 1 3 (by omega) (by omega) (by omega),
      op1_ne 1 4 (by omega) (by omega) (by omega), op1_ne 1 5 (by omega) (by omega) (by omega),
      op1_ne 1 6 (by omega) (by omega) (by omega), op1_ne 1 7 (by omega) (by omega) (by omega),
      op1_ne 1 8 (by omega) (by omega) (by omega), hcdrRes, hvIsCons, hcons, hp2]
  · intro h4 hcn s p hpre'
    have hcn1 : vIsComm + vIsNum = 1 := by
      rcases hcn with hc' | hn'
      · simp [hvIsComm, hvIsNum, hc', tag_comm_ne_num]
      · simp [hvIsComm, hvIsNum, hn', tag_comm_ne_num.symm]
    have hactO : activeOpenComm = 1 := by
      simp [hactiveOpenComm, hopValid1, hopenOrSecretValid, hopOpen, hopSecret, h4,
        op1_ne 4 5 (by omega) (by omega) (by omega), hcn1]
    have hactCons0 : activeConsUnpack = 0 := by
      simp [hactiveConsUnpack, hcarOrCdrCons, hopCar, hopCdr, h4,
        op1_ne 4 0 (by omega) (by omega) (by omega), op1_ne 4 1 (by omega) (by omega) (by omega)]
    have hp := (hhonComm s p hactCons0 hactO hpre').2
    rw [hresVal]
    simp [weightedSumPtr, weightedSum, hopCar, hopCdr, hopAtom, hopCommit, hopOpen, hopSecret,
      hopNum, hopU64, hopComm, h4, op1_ne 4 0 (by omega) (by omega) (by omega),
      op1_ne 4 1 (by omega) (by omega) (by omega), op1_ne 4 2 (by omega) (by omega) (by omega),
      op1_ne 4 3 (by omega) (by omega) (by omega), op1_ne 4 5 (by omega) (by omega) (by omega),
      op1_ne 4 6 (by omega) (by omega) (by omega), op1_ne 4 7 (by omega) (by omega) (by omega),
      op1_ne 4 8 (by omega) (by omega) (by omega), hp]
  · intro h5 hcn s p hpre'
    have hcn1 : vIsComm + vIsNum = 1 := by
      rcases hcn with hc' | hn'
      · simp [hvIsComm, hvIsNum, hc', tag_comm_ne_num]
      · simp [hvIsComm, hvIsNum, hn', tag_comm_ne_num.symm]
    have hactO : activeOpenComm = 1 := by
      simp [hactiveOpenComm, hopValid1, hopenOrSecretValid, hopOpen, hopSecret, h5,
        op1_ne 5 4 (by omega) (by omega) (by omega), hcn1]
    have hactCons0 : activeConsUnpack = 0 := by
      simp [hactiveConsUnpack, hcarOrCdrCons, hopCar, hopCdr, h5,
        op1_ne 5 0 (by omega) (by omega) (by omega), op1_ne 5 1 (by omega) (by omega) (by omega)]
    have ⟨hs, hp⟩ := hhonComm s p hactCons0 hactO hpre'
    have hactSec1 : activeSecret = 1 := by simp [hactiveSecret, hactO, hopSecret, h5]
    refine ⟨?_, ?_⟩
    · rw [hresVal]
      simp [weightedSumPtr, weightedSum, hopCar, hopCdr, hopAtom, hopCommit, hopOpen, hopSecret,
        hopNum, hopU64, hopComm, h5, op1_ne 5 0 (by omega) (by omega) (by omega),
        op1_ne 5 1 (by omega) (by omega) (by omega), op1_ne 5 2 (by omega) (by omega) (by omega),
        op1_ne 5 3 (by omega) (by omega) (by omega), op1_ne 5 4 (by omega) (by omega) (by omega),
        op1_ne 5 6 (by omega) (by omega) (by omega), op1_ne 5 7 (by omega) (by omega) (by omega),
        op1_ne 5 8 (by omega) (by omega) (by omega), hs]
    · simp [hsecU64Hash, hactSec1, hp]

section StepOp1VM

open scoped VMWP

private theorem op1Advice_wf_of_complete {proj : H → Store} {h : H} {env : Env VestaFp}
    {active : Lin VestaFp} {opPtr v : Ptr (Lin VestaFp)} {s : Op1Sels} {m : Op1Mid}
    {resVal op1AdvicePtr : Ptr (Lin VestaFp)}
    (hadv : stepOp1PtrAdvice proj h
      (active.eval env, evalShape (In := Ptr) env opPtr, evalShape (In := Ptr) env v))
    (hs : s.Eval env active opPtr v) (hm : m.Eval env v s)
    (hhonCons : ∀ a b, m.activeConsUnpack.eval env = 1 →
      (proj h).pairs[v.hash.eval env]? = some (a, b) →
      evalShape (In := Ptr) env m.carPtr = a ∧ evalShape (In := Ptr) env m.cdrPtr = b)
    (hhonComm : ∀ sec pay, m.activeConsUnpack.eval env = 0 → m.activeOpenComm.eval env = 1 →
      (proj h).comms[v.hash.eval env]? = some (sec, pay) →
      m.commSec.eval env = sec ∧ evalShape (In := Ptr) env m.commPayload = pay)
    (hresVal : evalShape (In := Ptr) env resVal =
      weightedSumPtr
        [(s.opCar.eval env, evalShape (In := Ptr) env m.carRes),
         (s.opCdr.eval env, evalShape (In := Ptr) env m.cdrRes),
         (s.opAtom.eval env, evalShape (In := Ptr) env (boolPtrLin (1 - s.vIsCons))),
         (s.opCommit.eval env, ⟨Tag.comm, m.commitH.eval env⟩),
         (s.opOpen.eval env, evalShape (In := Ptr) env m.commPayload),
         (s.opSecret.eval env, ⟨Tag.num, m.commSec.eval env⟩),
         (s.opNum.eval env, ⟨Tag.num, v.hash.eval env⟩),
         (s.opU64.eval env, ⟨Tag.u64, m.u64Hash.eval env⟩),
         (s.opComm.eval env, ⟨Tag.comm, v.hash.eval env⟩)])
    (hop1Adv : evalShape (In := Ptr) env op1AdvicePtr =
      if s.opSecret.eval env = 1 then evalShape (In := Ptr) env m.commPayload
      else evalShape (In := Ptr) env resVal)
    (hactAdv1 : (m.activeConsUnpack + m.activeOpenComm).eval env = 1) :
    Ptr.WellFormedVal (evalShape (In := Ptr) env op1AdvicePtr) := by
  obtain ⟨hisOpTag, hopValid, hopCar, hopCdr, hopAtom, hopCommit, hopOpen, hopSecret,
    hopNum, hopU64, hopComm, _, hvIsCons, hvIsNum, _, hvIsComm⟩ := hs
  obtain ⟨hcarOrCdrCons, hactiveConsUnpack, hopenOrSecretValid, hactiveOpenComm,
    _, _, _, hcarRes, hcdrRes, _, _, _, _⟩ := hm
  have hactConsB := isBool_of_eq_ite hactiveConsUnpack
  have hactOpenB := isBool_of_eq_ite hactiveOpenComm
  have hdisjCO := op1_disj_co hopCar hopCdr hopOpen hopSecret
    hcarOrCdrCons hactiveConsUnpack hopenOrSecretValid hactiveOpenComm
  rw [Lin.eval_add] at hactAdv1
  rcases (isBool_eq_one_add_of_disjoint hactConsB hactOpenB hdisjCO).mp hactAdv1 with hC1 | hO1
  · have h1 := eq_one_of_boolAnd_ite' hactiveConsUnpack hC1
    have h2 := eq_one_of_boolAnd_ite' hopValid h1.1
    have htagOp := eq_of_isEqual_ite' hisOpTag h2.2
    have h3 := eq_one_of_boolAnd_ite' hcarOrCdrCons h1.2
    have hvCons := eq_of_isEqual_ite' hvIsCons h3.2
    have hcarOrCdr := eq_or_of_add_ite hopCar hopCdr h3.1
    have hadv1 := hadv.resolve_left (by rw [h2.1]; exact one_ne_zero)
    obtain ⟨a0, b0, hpair, _, hwfA, hwfB⟩ := hadv1.2.1 htagOp hcarOrCdr hvCons
    have ⟨haEq, hbEq⟩ := hhonCons a0 b0 hC1 hpair
    rcases hcarOrCdr with h0 | h1'
    · have hsec0 : s.opSecret.eval env = 0 := by
        rw [hopSecret, h0]; simp [op1_ne 0 5 (by omega) (by omega) (by omega)]
      have hcr : evalShape (In := Ptr) env m.carRes = a0 := by
        rw [hcarRes, h3.2]; simp only [↓reduceIte]; exact haEq
      rw [hop1Adv]; simp only [hsec0, zero_ne_one, ↓reduceIte, hresVal]
      simp only [weightedSumPtr, weightedSum, List.map_cons, List.map_nil, List.sum_cons,
        List.sum_nil, hopCar, hopCdr, hopAtom, hopCommit, hopOpen, hopNum, hopU64,
        hopComm, h0, op1_ne 0 1 (by omega) (by omega) (by omega),
        op1_ne 0 2 (by omega) (by omega) (by omega), op1_ne 0 3 (by omega) (by omega) (by omega),
        op1_ne 0 4 (by omega) (by omega) (by omega),
        op1_ne 0 6 (by omega) (by omega) (by omega), op1_ne 0 7 (by omega) (by omega) (by omega),
        op1_ne 0 8 (by omega) (by omega) (by omega), ↓reduceIte, one_mul, zero_mul, add_zero, hcr]
      exact hwfA
    · have hsec0 : s.opSecret.eval env = 0 := by
        rw [hopSecret, h1']; simp [op1_ne 1 5 (by omega) (by omega) (by omega)]
      have hcr : evalShape (In := Ptr) env m.cdrRes = b0 := by
        rw [hcdrRes, h3.2]; simp only [↓reduceIte]; exact hbEq
      rw [hop1Adv]; simp only [hsec0, zero_ne_one, ↓reduceIte, hresVal]
      simp only [weightedSumPtr, weightedSum, List.map_cons, List.map_nil, List.sum_cons,
        List.sum_nil, hopCar, hopCdr, hopAtom, hopCommit, hopOpen, hopNum, hopU64,
        hopComm, h1', op1_ne 1 0 (by omega) (by omega) (by omega),
        op1_ne 1 2 (by omega) (by omega) (by omega), op1_ne 1 3 (by omega) (by omega) (by omega),
        op1_ne 1 4 (by omega) (by omega) (by omega),
        op1_ne 1 6 (by omega) (by omega) (by omega), op1_ne 1 7 (by omega) (by omega) (by omega),
        op1_ne 1 8 (by omega) (by omega) (by omega), ↓reduceIte, one_mul, zero_mul, add_zero,
        zero_add, hcr]
      exact hwfB
  · have hC0 := hactConsB.resolve_right fun h => hdisjCO ⟨h, hO1⟩
    have h1 := eq_one_of_boolAnd_ite' hactiveOpenComm hO1
    have h2 := eq_one_of_boolAnd_ite' hopValid h1.1
    have htagOp := eq_of_isEqual_ite' hisOpTag h2.2
    have h3 := eq_one_of_boolAnd_ite' hopenOrSecretValid h1.2
    have hvCN := eq_or_of_add_ite hvIsComm hvIsNum h3.2
    have hopOS := eq_or_of_add_ite hopOpen hopSecret h3.1
    have hadv1 := hadv.resolve_left (by rw [h2.1]; exact one_ne_zero)
    obtain ⟨s0, p0, hcomm, _, hwfP⟩ := hadv1.2.2 htagOp hopOS hvCN
    have ⟨_, hpEq⟩ := hhonComm s0 p0 hC0 hO1 hcomm
    rcases hopOS with h4 | h5
    · have hsec0 : s.opSecret.eval env = 0 := by
        rw [hopSecret, h4]; simp [op1_ne 4 5 (by omega) (by omega) (by omega)]
      rw [hop1Adv]; simp only [hsec0, zero_ne_one, ↓reduceIte, hresVal]
      simp only [weightedSumPtr, weightedSum, List.map_cons, List.map_nil, List.sum_cons,
        List.sum_nil, hopCar, hopCdr, hopAtom, hopCommit, hopOpen, hopNum, hopU64,
        hopComm, h4, op1_ne 4 0 (by omega) (by omega) (by omega),
        op1_ne 4 1 (by omega) (by omega) (by omega), op1_ne 4 2 (by omega) (by omega) (by omega),
        op1_ne 4 3 (by omega) (by omega) (by omega),
        op1_ne 4 6 (by omega) (by omega) (by omega), op1_ne 4 7 (by omega) (by omega) (by omega),
        op1_ne 4 8 (by omega) (by omega) (by omega), ↓reduceIte, one_mul, zero_mul, add_zero,
        zero_add, hpEq]
      exact hwfP
    · have hsec1 : s.opSecret.eval env = 1 := by rw [hopSecret, h5]; simp
      rw [hop1Adv]; simp only [hsec1, ↓reduceIte, hpEq]
      exact hwfP

private theorem stepOp1Tail_vmTriple (proj : H → Store) (active : Lin VestaFp)
    (opPtr v : Ptr (Lin VestaFp)) (s : Op1Sels) (m : Op1Mid)
    (post : ((Ptr (Lin VestaFp) × Lin VestaFp) × Lin VestaFp) → VMMode H → Nat → Prop)
    (eposts : Std.WP.EStackEnd) :
    Std.WP.Triple (stepOp1Tail (H := H) v s m)
      (fun mode n =>
        (match mode with
          | .sound env qs =>
              IsBool (active.eval env) ∧ s.Eval env active opPtr v ∧ m.Eval env v s ∧
              (m.activeConsUnpack.eval env = 1 →
                pairPermInput (evalShape (In := Ptr) env m.carPtr) (evalShape (In := Ptr) env m.cdrPtr) ∈ qs) ∧
              (m.activeOpenComm.eval env = 1 →
                commPermInput (m.commSec.eval env) (evalShape (In := Ptr) env m.commPayload) ∈ qs)
          | .complete h env =>
              IsBool (active.eval env) ∧
              stepOp1PtrAdvice proj h (active.eval env, evalShape (In := Ptr) env opPtr, evalShape (In := Ptr) env v) ∧
              s.Eval env active opPtr v ∧ m.Eval env v s ∧
              (∀ a b, m.activeConsUnpack.eval env = 1 → (proj h).pairs[v.hash.eval env]? = some (a, b) →
                evalShape (In := Ptr) env m.carPtr = a ∧ evalShape (In := Ptr) env m.cdrPtr = b) ∧
              (∀ sec pay, m.activeConsUnpack.eval env = 0 → m.activeOpenComm.eval env = 1 →
                (proj h).comms[v.hash.eval env]? = some (sec, pay) →
                m.commSec.eval env = sec ∧ evalShape (In := Ptr) env m.commPayload = pay)
          | .causal b' =>
              AllWires.all (T := Ptr) (Lin.wfBelow b' n) v ∧ s.Wf b' n ∧ m.Wf b' n) ∧
        ∀ out k, n ≤ k →
          (match mode with
            | .sound env qs =>
                stepOp1PtrPostWithQueries qs
                  (active.eval env, evalShape (In := Ptr) env opPtr, evalShape (In := Ptr) env v)
                  (evalShape (In := Both (Both Ptr Single) Single) env out)
            | .complete h env =>
                stepOp1PtrPost
                  (active.eval env, evalShape (In := Ptr) env opPtr, evalShape (In := Ptr) env v)
                  (evalShape (In := Both (Both Ptr Single) Single) env out) ∧
                stepOp1HonestPost (proj h) (active.eval env)
                  (evalShape (In := Ptr) env opPtr) (evalShape (In := Ptr) env v)
                  (evalShape (In := Both (Both Ptr Single) Single) env out)
            | .causal b' =>
                AllWires.all (T := Both (Both Ptr Single) Single) (Lin.wfBelow b' k) out) →
          post out mode k)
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
        | (have hA := (by assumption :
             ((Lin.wfBelow _ _ v.tag ∧ Lin.wfBelow _ _ v.hash) ∧ s.Wf _ _ ∧ m.Wf _ _) ∧ _)
           obtain ⟨⟨⟨_, _⟩, hsWf, hmWf⟩, hcont⟩ := hA
           obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _⟩ := hsWf
           obtain ⟨_, _, _, _, ⟨_, _⟩, ⟨_, _⟩, _, _, ⟨_, _⟩, ⟨_, _⟩, ⟨_, _⟩, _, _, _, _⟩ := hmWf
           try dsimp only [vIsNilOrCons, vIsCommOrNum, vIsNumOrU64, vIsNumU64Comm,
             atomRes, commitRes, openRes, secretRes, numRes, u64Res, commRes] at *
           try dsimp only [activeOp1Advice] at *
           destruct_wf
           first
           | (intro q hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
              rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
                refine ⟨?_, ?_⟩ <;>
                first
                | solve_wfBelow_atom
                | exact allWires_boolPtrLin_wfBelow (by solve_wfBelow_atom))
           | solve_wfBelow_atom
           | (apply hcont _ _ (by omega); solve_wfBelow_atom))
        | ((first
             | (have hA := (by assumption : (IsBool _ ∧ s.Eval _ _ _ _ ∧ m.Eval _ _ _ ∧ _) ∧ _)
                obtain ⟨⟨_, hEvalS, hEvalM, _⟩, _⟩ := hA)
             | (have hA := (by assumption : (IsBool _ ∧ stepOp1PtrAdvice _ _ _ ∧ s.Eval _ _ _ _ ∧ m.Eval _ _ _ ∧ _) ∧ _)
                obtain ⟨⟨_, _, hEvalS, hEvalM, _⟩, _⟩ := hA))
           obtain ⟨hisOpTag, hopValid, hopCar, hopCdr, hopAtom, hopCommit, hopOpen, hopSecret,
             hopNum, hopU64, hopComm, hvIsNil, hvIsCons, hvIsNum, hvIsU64, hvIsComm⟩ := hEvalS
           obtain ⟨hcarOrCdrCons, hactiveConsUnpack, hopenOrSecretValid, hactiveOpenComm,
             hpairRes, hcommitH, hcommRes, hcarRes, hcdrRes, hu64Num, hactiveTrunc,
             htruncHash, hu64Hash⟩ := hEvalM
           have hopCarB := isBool_of_eq_ite hopCar
           have hopSecretB := isBool_of_eq_ite hopSecret
           have hisOpTagB := isBool_of_eq_ite hisOpTag
           have hactConsB := isBool_of_eq_ite hactiveConsUnpack
           have hactOpenB := isBool_of_eq_ite hactiveOpenComm
           have hdisjCO := op1_disj_co hopCar hopCdr hopOpen hopSecret
             hcarOrCdrCons hactiveConsUnpack hopenOrSecretValid hactiveOpenComm
           have hactAdvB := isBool_add_lin_of_disjoint hactConsB hactOpenB hdisjCO
           first
           | exact ⟨hisOpTagB, by
               have hok := (by assumption : Lin.eval _ okPerOp = weightedSum _)
               rw [hok]
               simp only [List.map_cons, List.map_nil, vIsNilOrCons, vIsCommOrNum,
                 vIsNumOrU64, vIsNumU64Comm, Lin.eval_add, Lin.eval_one, hopCar, hopCdr,
                 hopAtom, hopCommit, hopOpen, hopSecret, hopNum, hopU64, hopComm,
                 hvIsNil, hvIsCons, hvIsNum, hvIsU64, hvIsComm]
               exact isBool_weightedSum_op1 _ _ _ _ _ _ _ _ _ _
                 (isBool_tagSum2 _ tag_nil_ne_cons) (isBool_tagSum2 _ tag_nil_ne_cons)
                 IsBool.one IsBool.one
                 (isBool_tagSum2 _ tag_comm_ne_num) (isBool_tagSum2 _ tag_comm_ne_num)
                 (isBool_tagSum3 _ tag_num_ne_u64 tag_num_ne_comm tag_u64_ne_comm)
                 (isBool_tagSum2 _ tag_num_ne_u64) (isBool_tagSum2 _ tag_comm_ne_num)⟩
           | exact ⟨⟨hisOpTagB, by
               have hok := (by assumption : Lin.eval _ okPerOp = weightedSum _)
               rw [hok]
               simp only [List.map_cons, List.map_nil, vIsNilOrCons, vIsCommOrNum,
                 vIsNumOrU64, vIsNumU64Comm, Lin.eval_add, Lin.eval_one, hopCar, hopCdr,
                 hopAtom, hopCommit, hopOpen, hopSecret, hopNum, hopU64, hopComm,
                 hvIsNil, hvIsCons, hvIsNum, hvIsU64, hvIsComm]
               exact isBool_weightedSum_op1 _ _ _ _ _ _ _ _ _ _
                 (isBool_tagSum2 _ tag_nil_ne_cons) (isBool_tagSum2 _ tag_nil_ne_cons)
                 IsBool.one IsBool.one
                 (isBool_tagSum2 _ tag_comm_ne_num) (isBool_tagSum2 _ tag_comm_ne_num)
                 (isBool_tagSum3 _ tag_num_ne_u64 tag_num_ne_comm tag_u64_ne_comm)
                 (isBool_tagSum2 _ tag_num_ne_u64) (isBool_tagSum2 _ tag_comm_ne_num)⟩, trivial⟩
           | exact hopSecretB
           | exact ⟨hopSecretB, trivial⟩
           | exact hactAdvB
           | exact ⟨hactOpenB, hopSecretB⟩
           | exact ⟨⟨hactOpenB, hopSecretB⟩, trivial⟩
           | (have hactSecB := isBool_of_eq_ite (by assumption : Lin.eval _ activeSecret = _)
              first | exact hactSecB | exact ⟨hactSecB, trivial⟩)
           | ((first
                | (refine ⟨hactAdvB, fun hactAdv1 => ?_⟩
                   apply (fun (hwf : Ptr.WellFormedVal (evalShape (In := Ptr) _ op1AdvicePtr)) => hwf.1))
                | (refine ⟨hactAdvB, fun hactAdv1 hnil => ?_⟩
                   apply (fun (hwf : Ptr.WellFormedVal (evalShape (In := Ptr) _ op1AdvicePtr)) =>
                     hwf.2.1 hnil)))
              have hA := (by assumption : (IsBool _ ∧ stepOp1PtrAdvice _ _ _ ∧ s.Eval _ _ _ _ ∧ m.Eval _ _ _ ∧ _ ∧ _) ∧ _)
              exact op1Advice_wf_of_complete hA.1.2.1 hA.1.2.2.1 hA.1.2.2.2.1
                hA.1.2.2.2.2.1 hA.1.2.2.2.2.2
                (by simpa [evalShape_ptr, List.map_cons, List.map_nil, atomRes, commitRes,
                      openRes, secretRes, numRes, u64Res, commRes, Lin.eval_const] using
                    (by assumption : evalShape (In := Ptr) _ resVal = weightedSumPtr _))
                (by assumption : evalShape (In := Ptr) _ op1AdvicePtr = _)
                hactAdv1)
           | (have hok := (by assumption : Lin.eval _ okPerOp = weightedSum _)
              have hisOk := (by assumption : Lin.eval _ isOk = _)
              have hresVal := (by assumption : evalShape (In := Ptr) _ resVal = weightedSumPtr _)
              have hop1Adv := (by assumption : evalShape (In := Ptr) _ op1AdvicePtr = _)
              have hvalTag := (by assumption : activeOp1Advice.eval _ = 1 → (op1AdvicePtr.tag.eval _).toNat < 8)
              have hnilCanon := (by assumption : activeOp1Advice.eval _ = 1 → op1AdvicePtr.tag.eval _ = 0 → op1AdvicePtr.hash.eval _ = 0)
              have hactSec := (by assumption : Lin.eval _ activeSecret = _)
              have hsecU64 := (by assumption : Lin.eval _ secU64Hash = _)
              have hisOkB := isBool_of_eq_ite hisOk
              have hvIsConsB := isBool_of_eq_ite hvIsCons
              simp only [Lin.eval_add] at hcarOrCdrCons hopenOrSecretValid hvalTag hnilCanon
              simp only [List.map_cons, List.map_nil, vIsNilOrCons, vIsCommOrNum, vIsNumOrU64,
                vIsNumU64Comm, Lin.eval_add, Lin.eval_one] at hok
              simp only [List.map_cons, List.map_nil, atomRes, commitRes, openRes, secretRes,
                numRes, u64Res, commRes, eval_boolPtrLin_fields (isBool_one_sub_lin hvIsConsB),
                Lin.eval_sub, Lin.eval_one, evalShape_ptr, Lin.eval_const] at hresVal
              first
              | (have hA := (by assumption :
                   (IsBool _ ∧ s.Eval _ _ _ _ ∧ m.Eval _ _ _ ∧ _ ∧ _) ∧ _)
                 obtain ⟨⟨_, _, _, hpairMem, hcommMem⟩, hcont⟩ := hA
                 apply hcont _ _ (by omega)
                 simpa [evalShape_both, evalShape_single, Lin.eval_sub, Lin.eval_one] using
                   stepOp1Ptr_post_aux (active.eval _) (evalShape (In := Ptr) _ opPtr) (evalShape (In := Ptr) _ v)
                     (s.isOpTag.eval _) (s.opValid.eval _) (s.opCar.eval _) (s.opCdr.eval _)
                     (s.opAtom.eval _) (s.opCommit.eval _) (s.opOpen.eval _) (s.opSecret.eval _)
                     (s.opNum.eval _) (s.opU64.eval _) (s.opComm.eval _)
                     (s.vIsNil.eval _) (s.vIsCons.eval _) (s.vIsNum.eval _) (s.vIsU64.eval _) (s.vIsComm.eval _)
                     (m.carOrCdrCons.eval _) (m.activeConsUnpack.eval _)
                     (evalShape (In := Ptr) _ m.carPtr) (evalShape (In := Ptr) _ m.cdrPtr)
                     (evalShape (In := Ptr) _ m.carRes) (evalShape (In := Ptr) _ m.cdrRes)
                     (m.commitH.eval _) (m.openOrSecretValid.eval _) (m.activeOpenComm.eval _) (m.commSec.eval _)
                     (evalShape (In := Ptr) _ m.commPayload)
                     (m.u64Num.eval _) (m.activeTrunc.eval _) (m.truncHash.eval _) (m.u64Hash.eval _)
                     (okPerOp.eval _) (isOk.eval _) (evalShape (In := Ptr) _ resVal)
                     (evalShape (In := Ptr) _ op1AdvicePtr) (activeSecret.eval _) (secU64Hash.eval _)
                     hisOpTag hopValid hopCar hopCdr hopAtom hopCommit hopOpen hopSecret hopNum hopU64 hopComm
                     hvIsNil hvIsCons hvIsNum hvIsU64 hvIsComm hcarOrCdrCons hactiveConsUnpack
                     hpairRes hcarRes hcdrRes hcommitH hopenOrSecretValid hactiveOpenComm hcommRes
                     hu64Num hactiveTrunc htruncHash hu64Hash hok hisOk hresVal hop1Adv hvalTag hnilCanon
                     hactSec hsecU64 hisOkB _ hpairMem hcommMem)
              | (have hA := (by assumption :
                   (IsBool _ ∧ stepOp1PtrAdvice _ _ _ ∧ s.Eval _ _ _ _ ∧ m.Eval _ _ _ ∧ _ ∧ _) ∧ _)
                 obtain ⟨⟨_, _, _, _, hhonCons, hhonComm⟩, hcont⟩ := hA
                 apply hcont _ _ (by omega)
                 have hpostQ := stepOp1Ptr_post_aux (active.eval _) (evalShape (In := Ptr) _ opPtr) (evalShape (In := Ptr) _ v)
                   (s.isOpTag.eval _) (s.opValid.eval _) (s.opCar.eval _) (s.opCdr.eval _)
                   (s.opAtom.eval _) (s.opCommit.eval _) (s.opOpen.eval _) (s.opSecret.eval _)
                   (s.opNum.eval _) (s.opU64.eval _) (s.opComm.eval _)
                   (s.vIsNil.eval _) (s.vIsCons.eval _) (s.vIsNum.eval _) (s.vIsU64.eval _) (s.vIsComm.eval _)
                   (m.carOrCdrCons.eval _) (m.activeConsUnpack.eval _)
                   (evalShape (In := Ptr) _ m.carPtr) (evalShape (In := Ptr) _ m.cdrPtr)
                   (evalShape (In := Ptr) _ m.carRes) (evalShape (In := Ptr) _ m.cdrRes)
                   (m.commitH.eval _) (m.openOrSecretValid.eval _) (m.activeOpenComm.eval _) (m.commSec.eval _)
                   (evalShape (In := Ptr) _ m.commPayload)
                   (m.u64Num.eval _) (m.activeTrunc.eval _) (m.truncHash.eval _) (m.u64Hash.eval _)
                   (okPerOp.eval _) (isOk.eval _) (evalShape (In := Ptr) _ resVal)
                   (evalShape (In := Ptr) _ op1AdvicePtr) (activeSecret.eval _) (secU64Hash.eval _)
                   hisOpTag hopValid hopCar hopCdr hopAtom hopCommit hopOpen hopSecret hopNum hopU64 hopComm
                   hvIsNil hvIsCons hvIsNum hvIsU64 hvIsComm hcarOrCdrCons hactiveConsUnpack
                   hpairRes hcarRes hcdrRes hcommitH hopenOrSecretValid hactiveOpenComm hcommRes
                   hu64Num hactiveTrunc htruncHash hu64Hash hok hisOk hresVal hop1Adv hvalTag hnilCanon
                   hactSec hsecU64 hisOkB
                   (qs := [_, _])
                   (fun _ => List.mem_cons_self ..)
                   (fun _ => List.mem_cons_of_mem _ (List.mem_cons_self ..))
                 refine ⟨by simpa [evalShape_both, evalShape_single, Lin.eval_sub, Lin.eval_one] using
                            stepOp1PtrPostWithQueries_toPost hpostQ,
                         by simpa [evalShape_both, evalShape_single, Lin.eval_sub, Lin.eval_one] using
                            stepOp1_honest_aux (proj _) (active.eval _)
                              (evalShape (In := Ptr) _ opPtr) (evalShape (In := Ptr) _ v)
                              (s.isOpTag.eval _) (s.opValid.eval _) (s.opCar.eval _) (s.opCdr.eval _)
                              (s.opAtom.eval _) (s.opCommit.eval _) (s.opOpen.eval _) (s.opSecret.eval _)
                              (s.opNum.eval _) (s.opU64.eval _) (s.opComm.eval _)
                              0 (s.vIsCons.eval _) (s.vIsNum.eval _) 0 (s.vIsComm.eval _)
                              (m.carOrCdrCons.eval _) (m.activeConsUnpack.eval _)
                              (m.openOrSecretValid.eval _) (m.activeOpenComm.eval _)
                              (m.commitH.eval _) (m.commSec.eval _) (m.u64Hash.eval _)
                              (activeSecret.eval _) (secU64Hash.eval _)
                              (evalShape (In := Ptr) _ m.carPtr) (evalShape (In := Ptr) _ m.cdrPtr)
                              (evalShape (In := Ptr) _ m.commPayload) (evalShape (In := Ptr) _ m.carRes)
                              (evalShape (In := Ptr) _ m.cdrRes) (evalShape (In := Ptr) _ resVal)
                              hisOpTag hopValid hopCar hopCdr hopAtom hopCommit hopOpen hopSecret hopNum hopU64 hopComm
                              hvIsCons hvIsNum hvIsComm hcarOrCdrCons hactiveConsUnpack
                              hopenOrSecretValid hactiveOpenComm hcarRes hcdrRes hresVal
                              hactSec hsecU64 hhonCons hhonComm _⟩)))

private theorem stepOp1Mid_vmTriple (proj : H → Store) (active : Lin VestaFp)
    (opPtr v : Ptr (Lin VestaFp)) (s : Op1Sels)
    (post : ((Ptr (Lin VestaFp) × Lin VestaFp) × Lin VestaFp) → VMMode H → Nat → Prop)
    (eposts : Std.WP.EStackEnd) :
    Std.WP.Triple (stepOp1Mid (H := H) proj v s)
      (fun mode n =>
        (match mode with
          | .sound env _ => IsBool (active.eval env) ∧ s.Eval env active opPtr v
          | .complete h env =>
              IsBool (active.eval env) ∧
              stepOp1PtrAdvice proj h (active.eval env, evalShape (In := Ptr) env opPtr, evalShape (In := Ptr) env v) ∧
              s.Eval env active opPtr v
          | .causal b' => AllWires.all (T := Ptr) (Lin.wfBelow b' n) v ∧ s.Wf b' n) ∧
        ∀ out k, n ≤ k →
          (match mode with
            | .sound env qs =>
                stepOp1PtrPostWithQueries qs
                  (active.eval env, evalShape (In := Ptr) env opPtr, evalShape (In := Ptr) env v)
                  (evalShape (In := Both (Both Ptr Single) Single) env out)
            | .complete h env =>
                stepOp1PtrPost
                  (active.eval env, evalShape (In := Ptr) env opPtr, evalShape (In := Ptr) env v)
                  (evalShape (In := Both (Both Ptr Single) Single) env out) ∧
                stepOp1HonestPost (proj h) (active.eval env)
                  (evalShape (In := Ptr) env opPtr) (evalShape (In := Ptr) env v)
                  (evalShape (In := Both (Both Ptr Single) Single) env out)
            | .causal b' =>
                AllWires.all (T := Both (Both Ptr Single) Single) (Lin.wfBelow b' k) out) →
          post out mode k)
      post eposts := by
  unfold stepOp1Mid
  sym =>
    vcgen [stepOp1Tail_vmTriple proj active opPtr v s]
    all_goals tactic =>
      split_vmmode
      all_goals
        first
        | done
        | (have hA := (by assumption : _ ∧ ∀ out k, _ → _ → post out _ k)
           apply hA.2 _ _ (by omega); assumption)
        | (have hA := (by assumption : ((Lin.wfBelow _ _ v.tag ∧ Lin.wfBelow _ _ v.hash) ∧ s.Wf _ _) ∧ _)
           obtain ⟨⟨⟨_, _⟩, hsWf⟩, _⟩ := hA
           obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _⟩ := hsWf
           dsimp only [vIsCommOrNum, Op1Sels.Wf, Op1Mid.Wf] at *
           destruct_wf
           solve_wfBelow_atom)
        | (try dsimp only [vIsCommOrNum] at *
           (first
             | (have hA := (by assumption : (IsBool _ ∧ s.Eval _ _ _ _) ∧ _)
                obtain ⟨⟨hactB, hEvalS⟩, _⟩ := hA)
             | (have hA := (by assumption : (IsBool _ ∧ stepOp1PtrAdvice _ _ _ ∧ s.Eval _ _ _ _) ∧ _)
                obtain ⟨⟨hactB, _, hEvalS⟩, _⟩ := hA))
           obtain ⟨hisOpTag, hopValid, hopCar, hopCdr, hopAtom, hopCommit, hopOpen, hopSecret,
             hopNum, hopU64, hopComm, hvIsNil, hvIsCons, hvIsNum, hvIsU64, hvIsComm⟩ := hEvalS
           have hopValidB := isBool_of_eq_ite hopValid
           have hcarCdrB := isBool_opSum2_lin (by omega) (by omega) (by omega) hopCar hopCdr
           have hopenSecB := isBool_opSum2_lin (by omega) (by omega) (by omega) hopOpen hopSecret
           have hvConsB := isBool_of_eq_ite hvIsCons
           have hvNumB := isBool_of_eq_ite hvIsNum
           have hvCommNumB := isBool_tagSum2_lin tag_comm_ne_num hvIsComm hvIsNum
           have hopCommitB := isBool_of_eq_ite hopCommit
           have hopU64B := isBool_of_eq_ite hopU64
           first
           | exact ⟨hcarCdrB, hvConsB⟩
           | exact ⟨⟨hcarCdrB, hvConsB⟩, trivial⟩
           | (have h1 := isBool_of_eq_ite (by assumption : Lin.eval _ carOrCdrCons = _)
              first | exact ⟨hopValidB, h1⟩ | exact ⟨⟨hopValidB, h1⟩, trivial⟩)
           | exact ⟨hopenSecB, hvCommNumB⟩
           | exact ⟨⟨hopenSecB, hvCommNumB⟩, trivial⟩
           | (have h1 := isBool_of_eq_ite (by assumption : Lin.eval _ openOrSecretValid = _)
              first | exact ⟨hopValidB, h1⟩ | exact ⟨⟨hopValidB, h1⟩, trivial⟩)
           | exact hvConsB
           | exact ⟨hvConsB, trivial⟩
           | exact ⟨hopU64B, hvNumB⟩
           | exact ⟨⟨hopU64B, hvNumB⟩, trivial⟩
           | (have h1 := isBool_of_eq_ite (by assumption : Lin.eval _ u64Num = _)
              first | exact ⟨hopValidB, h1⟩ | exact ⟨⟨hopValidB, h1⟩, trivial⟩)
           | (have h1 := isBool_of_eq_ite (by assumption : Lin.eval _ activeTrunc = _)
              first | exact h1 | exact ⟨h1, trivial⟩)
           | exact hvNumB
           | (have hposPre := condOp1Poseidon_pre_of_op1 (H := H) (proj := proj) (v := v)
                hopCar hopCdr hopCommit hopOpen hopSecret
                (by assumption : Lin.eval _ carOrCdrCons = _)
                (by assumption : Lin.eval _ activeConsUnpack = _)
                (by assumption : Lin.eval _ openOrSecretValid = _)
                (by assumption : Lin.eval _ activeOpenComm = _)
              first
              | exact hposPre
              | (refine ⟨hposPre, ?_, ?_⟩
                 · intro hC1
                   have hadv := (by assumption : (IsBool _ ∧ stepOp1PtrAdvice _ _ _ ∧ s.Eval _ _ _ _) ∧ _).1.2.1
                   have h1 := eq_one_of_boolAnd_ite' (by assumption : Lin.eval _ activeConsUnpack = _) hC1
                   have h2 := eq_one_of_boolAnd_ite' hopValid h1.1
                   have htagOp := eq_of_isEqual_ite' hisOpTag h2.2
                   have h3 := eq_one_of_boolAnd_ite' (by assumption : Lin.eval _ carOrCdrCons = _) h1.2
                   have hvCons := eq_of_isEqual_ite' hvIsCons h3.2
                   have hcarOrCdr := eq_or_of_add_ite hopCar hopCdr h3.1
                   obtain ⟨a0, b0, hp, hh, _, _⟩ :=
                     (hadv.resolve_left (by rw [h2.1]; exact one_ne_zero)).2.1 htagOp hcarOrCdr hvCons
                   exact ⟨a0, b0, hp, hh⟩
                 · intro hO1
                   have hadv := (by assumption : (IsBool _ ∧ stepOp1PtrAdvice _ _ _ ∧ s.Eval _ _ _ _) ∧ _).1.2.1
                   have h1 := eq_one_of_boolAnd_ite' (by assumption : Lin.eval _ activeOpenComm = _) hO1
                   have h2 := eq_one_of_boolAnd_ite' hopValid h1.1
                   have htagOp := eq_of_isEqual_ite' hisOpTag h2.2
                   have h3 := eq_one_of_boolAnd_ite' (by assumption : Lin.eval _ openOrSecretValid = _) h1.2
                   have hvCN := eq_or_of_add_ite hvIsComm hvIsNum h3.2
                   have hopOS := eq_or_of_add_ite hopOpen hopSecret h3.1
                   obtain ⟨s0, p0, hc, hh, _⟩ :=
                     (hadv.resolve_left (by rw [h2.1]; exact one_ne_zero)).2.2 htagOp hopOS hvCN
                   exact ⟨s0, p0, hc, hh⟩))
           | (have hEvalS : s.Eval _ active opPtr v :=
                ⟨hisOpTag, hopValid, hopCar, hopCdr, hopAtom, hopCommit, hopOpen, hopSecret,
                 hopNum, hopU64, hopComm, hvIsNil, hvIsCons, hvIsNum, hvIsU64, hvIsComm⟩
              have hP := (by assumption :
                (activeConsUnpack.eval _ = 1 → Lang.hashPair _ _ = _) ∧ _ ∧ _ ∧ _ ∧ _)
              obtain ⟨hp1, hp2, hp3, h4, h5⟩ := hP
              first
              | exact ⟨hactB, hEvalS,
                  ⟨‹Lin.eval _ carOrCdrCons = _›, ‹Lin.eval _ activeConsUnpack = _›,
                   ‹Lin.eval _ openOrSecretValid = _›, ‹Lin.eval _ activeOpenComm = _›,
                   hp1, hp2, hp3,
                   by simpa [evalShape_nilPtrLin] using ‹evalShape (In := Ptr) _ carRes = _›,
                   by simpa [evalShape_nilPtrLin] using ‹evalShape (In := Ptr) _ cdrRes = _›,
                   ‹Lin.eval _ u64Num = _›, ‹Lin.eval _ activeTrunc = _›,
                   ‹Lin.eval _ truncHash = _›, ‹Lin.eval _ u64Hash = _›⟩,
                  h4, h5⟩
              | (have hadv := (by assumption : (IsBool _ ∧ stepOp1PtrAdvice _ _ _ ∧ s.Eval _ _ _ _) ∧ _).1.2.1
                 exact ⟨hactB, hadv, hEvalS,
                   ⟨‹Lin.eval _ carOrCdrCons = _›, ‹Lin.eval _ activeConsUnpack = _›,
                    ‹Lin.eval _ openOrSecretValid = _›, ‹Lin.eval _ activeOpenComm = _›,
                    hp1, hp2, hp3,
                    by simpa [evalShape_nilPtrLin] using ‹evalShape (In := Ptr) _ carRes = _›,
                    by simpa [evalShape_nilPtrLin] using ‹evalShape (In := Ptr) _ cdrRes = _›,
                    ‹Lin.eval _ u64Num = _›, ‹Lin.eval _ activeTrunc = _›,
                    ‹Lin.eval _ truncHash = _›, ‹Lin.eval _ u64Hash = _›⟩,
                   h4, h5⟩)))

/-- Single-pass 4-mode `VMMode` specification of `stepOp1`: simultaneously proves query-logged
soundness, advice-backed completeness with exact honest openings, first-order causality, and
`.pub`-free relocation causality. -/
@[scoped spec] theorem stepOp1_vmTriple (proj : H → Store) (active : Lin VestaFp)
    (opPtr v : Ptr (Lin VestaFp))
    (post : ((Ptr (Lin VestaFp) × Lin VestaFp) × Lin VestaFp) → VMMode H → Nat → Prop)
    (eposts : Std.WP.EStackEnd) :
    Std.WP.Triple (stepOp1 (H := H) proj active opPtr v)
      (fun mode n =>
        (match mode with
          | .sound env _ => IsBool (active.eval env)
          | .complete h env =>
              IsBool (active.eval env) ∧
              stepOp1PtrAdvice proj h
                (active.eval env, evalShape (In := Ptr) env opPtr, evalShape (In := Ptr) env v)
          | .causal b' =>
              active.wfBelow b' n ∧
              AllWires.all (T := Ptr) (Lin.wfBelow b' n) opPtr ∧
              AllWires.all (T := Ptr) (Lin.wfBelow b' n) v) ∧
        ∀ out k, n ≤ k →
          (match mode with
            | .sound env qs =>
                stepOp1PtrPostWithQueries qs
                  (active.eval env, evalShape (In := Ptr) env opPtr, evalShape (In := Ptr) env v)
                  (evalShape (In := Both (Both Ptr Single) Single) env out)
            | .complete h env =>
                stepOp1PtrPost
                  (active.eval env, evalShape (In := Ptr) env opPtr, evalShape (In := Ptr) env v)
                  (evalShape (In := Both (Both Ptr Single) Single) env out) ∧
                stepOp1HonestPost (proj h) (active.eval env)
                  (evalShape (In := Ptr) env opPtr) (evalShape (In := Ptr) env v)
                  (evalShape (In := Both (Both Ptr Single) Single) env out)
            | .causal b' =>
                AllWires.all (T := Both (Both Ptr Single) Single) (Lin.wfBelow b' k) out) →
          post out mode k)
      post eposts := by
  rw [stepOp1_eq_split]
  sym =>
    vcgen [stepOp1Mid_vmTriple proj active opPtr v]
    all_goals tactic =>
      split_vmmode
      all_goals
        first
        | done
        | exact ⟨trivial, trivial⟩
        | (have hA := (by assumption : _ ∧ ∀ out k, _ → _ → post out _ k)
           apply hA.2 _ _ (by omega); assumption)
        | (have hA := (by assumption :
             (Lin.wfBelow _ _ active ∧ (Lin.wfBelow _ _ opPtr.tag ∧ Lin.wfBelow _ _ opPtr.hash) ∧
               (Lin.wfBelow _ _ v.tag ∧ Lin.wfBelow _ _ v.hash)) ∧ _)
           obtain ⟨⟨_, ⟨_, _⟩, ⟨_, _⟩⟩, _⟩ := hA
           try dsimp only [Op1Sels.Wf]
           solve_wfBelow_atom)
        | (have h1 := (by assumption : Lin.eval _ isOpTag = _)
           have h1B := isBool_of_eq_ite h1
           first
           | exact ⟨(by assumption : IsBool (active.eval _) ∧ _).1, h1B⟩
           | exact ⟨⟨(by assumption : (IsBool (active.eval _) ∧ _) ∧ _).1.1, h1B⟩, trivial⟩)
        | ((first
             | refine ⟨(by assumption : IsBool (active.eval _) ∧ _).1, ?_⟩
             | refine ⟨(by assumption : (IsBool (active.eval _) ∧ _) ∧ _).1.1,
                       (by assumption : (IsBool (active.eval _) ∧ _) ∧ _).1.2, ?_⟩)
           refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
             simp only [Lin.eval_const] at * <;> assumption)

theorem stepOp1Ptr_sound_queries (proj : H → Store) (n : Nat) (env : Env VestaFp)
    (inp : Triple Single Ptr Ptr (Lin VestaFp))
    (hpre : (stepOp1PtrSpec (H := H) proj).pre (evalShape (In := Triple Single Ptr Ptr) env inp))
    (hc : ConstraintsHold env ((stepOp1 (H := H) proj inp.1 inp.2.1 inp.2.2).ops n)) :
    stepOp1PtrPostWithQueries
      (circuitPoseidonQueries env ((stepOp1 (H := H) proj inp.1 inp.2.1 inp.2.2).ops n))
      (evalShape (In := Triple Single Ptr Ptr) env inp)
      (evalShape (In := Both (Both Ptr Single) Single) env
        ((stepOp1 (H := H) proj inp.1 inp.2.1 inp.2.2).output n)) := by
  rcases inp with ⟨active, opPtr, v⟩
  have h := (stepOp1_vmTriple proj active opPtr v
    (fun out mode _ => match mode with
      | .sound env qs =>
          stepOp1PtrPostWithQueries qs
            (active.eval env, evalShape (In := Ptr) env opPtr, evalShape (In := Ptr) env v)
            (evalShape (In := Both (Both Ptr Single) Single) env out)
      | _ => True) Std.WP.EStackEnd.mk).1
    (.sound env (circuitPoseidonQueries env ((stepOp1 proj active opPtr v).ops n))) n
    ⟨hpre, fun _ _ _ hp => hp⟩
  exact h hc (querySub_refl _)

theorem stepOp1Ptr_sound (proj : H → Store) :
    (stepOp1PtrSpec (H := H) proj).Sound
      (fun inp => stepOp1 (H := H) proj inp.1 inp.2.1 inp.2.2) :=
  fun n env inp hpre hc =>
    stepOp1PtrPostWithQueries_toPost (stepOp1Ptr_sound_queries proj n env inp hpre hc)

theorem stepOp1Ptr_complete (proj : H → Store) :
    (stepOp1PtrSpec (H := H) proj).Complete
      (fun inp => stepOp1 (H := H) proj inp.1 inp.2.1 inp.2.2) := by
  intro n h env ⟨active, opPtr, v⟩ hpre hadv hh
  have hrun := (stepOp1_vmTriple proj active opPtr v
    (fun _ _ _ => True) Std.WP.EStackEnd.mk).1 (.complete h env) n ⟨⟨hpre, hadv⟩, fun _ _ _ _ => trivial⟩
  exact (hrun hh).1

theorem stepOp1Ptr_implements (proj : H → Store) :
    (stepOp1PtrSpec (H := H) proj).Implements
      (fun inp => stepOp1 (H := H) proj inp.1 inp.2.1 inp.2.2) :=
  ⟨stepOp1Ptr_sound proj, stepOp1Ptr_complete proj⟩

theorem stepOp1_causal (proj : H → Store) :
    GadgetCausal (F := VestaFp) (H := H) (In := Triple Single Ptr Ptr)
      (Out := Both (Both Ptr Single) Single)
      (fun inp => stepOp1 (H := H) proj inp.1 inp.2.1 inp.2.2) := by
  intro n ⟨active, opPtr, v⟩ hin
  have hrun := (stepOp1_vmTriple proj active opPtr v
    (fun out mode m => match mode with
      | .causal b' => AllWires.all (T := Both (Both Ptr Single) Single) (Lin.wfBelow b' m) out
      | _ => True) Std.WP.EStackEnd.mk).1 (.causal false) n
    ⟨⟨⟨trivial, hin.1⟩,
      LawfulShape.all_wfBelow_false_iff.mpr hin.2.1,
      LawfulShape.all_wfBelow_false_iff.mpr hin.2.2⟩,
     fun _ _ _ hp => hp⟩
  exact ⟨hrun.1, LawfulShape.all_wfBelow_false_iff.mp hrun.2⟩

theorem stepOp1Ptr_verified (proj : H → Store) :
    (stepOp1PtrSpec (H := H) proj).Verified
      (fun inp => stepOp1 (H := H) proj inp.1 inp.2.1 inp.2.2) :=
  ⟨stepOp1Ptr_implements proj, stepOp1_causal proj⟩

/-! ### Semantic `Lang.Val` Soundness & Completeness for `stepOp1` -/

/-- Semantic soundness relation for `stepOp1` on `op : Op1` and `val : Val`, parameterized by
the explicit finite Poseidon query list `qs` (`AUD-27`). -/
def StepOp1SoundRel (qs : List (Vector VestaFp 5)) (op : Op1) (val : Val)
    (res : Ptr VestaFp) (isErr secU64Hash : VestaFp) : Prop :=
  match op with
  | .car =>
    match val with
    | .cons a _ => HasLane1Collision qs ∨ (isErr = 0 ∧ res = encodeVal a)
    | .nil => isErr = 0 ∧ res = nilPtr
    | _ => isErr = 1
  | .cdr =>
    match val with
    | .cons _ d => HasLane1Collision qs ∨ (isErr = 0 ∧ res = encodeVal d)
    | .nil => isErr = 0 ∧ res = nilPtr
    | _ => isErr = 1
  | .atom =>
    isErr = 0 ∧ res = match val with | .cons _ _ => nilPtr | _ => tPtr
  | .commit =>
    isErr = 0 ∧ res = ⟨Tag.comm, commitHash 0 val⟩
  | .open_ =>
    match val with
    | .comm h | .num h =>
      isErr = 0 ∧ (∃ sec, Lang.poseidonCommHash sec res = h ∧ commPermInput sec res ∈ qs) ∧
        res.tag.toNat < 8 ∧ (res.tag = Tag.nil → res.hash = 0) ∧ secU64Hash = 0
    | _ => isErr = 1
  | .secret =>
    match val with
    | .comm h | .num h =>
      isErr = 0 ∧ ∃ sec payload, Lang.poseidonCommHash sec payload = h ∧
        commPermInput sec payload ∈ qs ∧
        res = ⟨Tag.num, sec⟩ ∧
        payload.tag.toNat < 8 ∧ (payload.tag = Tag.nil → payload.hash = 0) ∧
        secU64Hash = (if payload.tag = Tag.u64 then payload.hash else 0)
    | _ => isErr = 1
  | .num | .u64 | .comm =>
    match evalOp1 (fun _ => none) op val with
    | .ok v' => isErr = 0 ∧ res = encodeVal v'
    | .typeError | .missingPreimage => isErr = 1

/-- Pure semantic soundness of `stepOp1` from a query-logged `stepOp1PtrPostWithQueries`
postcondition (`AUD-27`). -/
theorem stepOp1_sound_of_ptrPost {qs : List (Vector VestaFp 5)} {op : Op1} {val : Val}
    {out : (Ptr VestaFp × VestaFp) × VestaFp}
    (hpost : stepOp1PtrPostWithQueries qs (1, VM.op1Ptr op, encodeVal val) out)
    (hvalQs : QuerySub (valQueries val) qs) :
    StepOp1SoundRel qs op val out.1.1 out.1.2 out.2 := by
  have h1 := hpost.2.2 rfl
  cases op with
  | car =>
    simp only [VM.op1Ptr, Op1.code, ne_eq, not_true_eq_false, ↓reduceIte] at h1
    cases val with
    | cons a d =>
      simp only [encodeVal, ↓reduceIte] at h1
      obtain ⟨herr, ⟨b, hhash, hmem⟩, _, _, _⟩ := h1
      rcases hashPair_eq_imp_eq_or_collision hhash with ⟨ha, _⟩ | hcol
      · exact Or.inr ⟨herr, ha⟩
      · exact Or.inl (HasLane1Collision.of_two hmem (hvalQs _ (by simp [valQueries])) hcol)
    | nil =>
      split_ifs at h1 with hc' hn'
      · have := congrArg VestaFp.toNat hc'; simp [encodeVal, nilPtr] at this
      · exact ⟨h1.1, h1.2.1⟩
      · exact absurd rfl hn'
    | sym _ | num _ | u64 _ | comm _ | closure _ _ | recClosure _ _ =>
      split_ifs at h1 with hc' hn'
      · have := congrArg VestaFp.toNat hc'; simp [encodeVal] at this
      · have := congrArg VestaFp.toNat hn'; simp [encodeVal] at this
      · exact h1.1
  | cdr =>
    have h01 : VestaFp.ofNat 1 ≠ VestaFp.ofNat 0 := op1_ne 1 0 (by omega) (by omega) (by omega)
    simp only [VM.op1Ptr, Op1.code, ne_eq, not_true_eq_false, ↓reduceIte, h01] at h1
    cases val with
    | cons a d =>
      simp only [encodeVal, ↓reduceIte] at h1
      obtain ⟨herr, ⟨a', hhash, hmem⟩, _, _, _⟩ := h1
      rcases hashPair_eq_imp_eq_or_collision hhash with ⟨_, hd⟩ | hcol
      · exact Or.inr ⟨herr, hd⟩
      · exact Or.inl (HasLane1Collision.of_two hmem (hvalQs _ (by simp [valQueries])) hcol)
    | nil =>
      split_ifs at h1 with hc' hn'
      · have := congrArg VestaFp.toNat hc'; simp [encodeVal, nilPtr] at this
      · exact ⟨h1.1, h1.2.1⟩
      · exact absurd rfl hn'
    | sym _ | num _ | u64 _ | comm _ | closure _ _ | recClosure _ _ =>
      split_ifs at h1 with hc' hn'
      · have := congrArg VestaFp.toNat hc'; simp [encodeVal] at this
      · have := congrArg VestaFp.toNat hn'; simp [encodeVal] at this
      · exact h1.1
  | atom =>
    simp only [VM.op1Ptr, Op1.code, ne_eq, not_true_eq_false, ↓reduceIte,
      op1_ne 2 0 (by omega) (by omega) (by omega),
      op1_ne 2 1 (by omega) (by omega) (by omega)] at h1
    cases val with
    | cons a d =>
      simp only [encodeVal, ↓reduceIte] at h1
      exact ⟨h1.1, h1.2.1⟩
    | nil | sym _ | num _ | u64 _ | comm _ | closure _ _ | recClosure _ _ =>
      split_ifs at h1 with hc'
      · have := congrArg VestaFp.toNat hc'; simp [encodeVal, nilPtr] at this
      · exact ⟨h1.1, h1.2.1⟩
  | commit =>
    simp only [VM.op1Ptr, Op1.code, ne_eq, not_true_eq_false, ↓reduceIte,
      op1_ne 3 0 (by omega) (by omega) (by omega),
      op1_ne 3 1 (by omega) (by omega) (by omega),
      op1_ne 3 2 (by omega) (by omega) (by omega)] at h1
    exact ⟨h1.1, h1.2.1⟩
  | open_ =>
    simp only [VM.op1Ptr, Op1.code, ne_eq, not_true_eq_false, ↓reduceIte,
      op1_ne 4 0 (by omega) (by omega) (by omega),
      op1_ne 4 1 (by omega) (by omega) (by omega),
      op1_ne 4 2 (by omega) (by omega) (by omega),
      op1_ne 4 3 (by omega) (by omega) (by omega)] at h1
    cases val with
    | comm h | num h =>
      simp only [encodeVal, true_or, or_true, ↓reduceIte] at h1
      obtain ⟨herr, ⟨sec, hch, hmem⟩, hvt, hnc, hsu⟩ := h1
      exact ⟨herr, ⟨sec, hch, hmem⟩, hvt, hnc, hsu⟩
    | nil | cons _ _ | sym _ | u64 _ | closure _ _ | recClosure _ _ =>
      split_ifs at h1 with h'
      · rcases h' with hc' | hn'
        · have := congrArg VestaFp.toNat hc'; simp [encodeVal, nilPtr] at this
        · have := congrArg VestaFp.toNat hn'; simp [encodeVal, nilPtr] at this
      · exact h1.1
  | secret =>
    simp only [VM.op1Ptr, Op1.code, ne_eq, not_true_eq_false, ↓reduceIte,
      op1_ne 5 0 (by omega) (by omega) (by omega),
      op1_ne 5 1 (by omega) (by omega) (by omega),
      op1_ne 5 2 (by omega) (by omega) (by omega),
      op1_ne 5 3 (by omega) (by omega) (by omega),
      op1_ne 5 4 (by omega) (by omega) (by omega)] at h1
    cases val with
    | comm h | num h =>
      simp only [encodeVal, true_or, or_true, ↓reduceIte] at h1
      obtain ⟨herr, sec, payload, hch, hmem, hres, hvt, hnc, hsu⟩ := h1
      exact ⟨herr, sec, payload, hch, hmem, hres, hvt, hnc, hsu⟩
    | nil | cons _ _ | sym _ | u64 _ | closure _ _ | recClosure _ _ =>
      split_ifs at h1 with h'
      · rcases h' with hc' | hn'
        · have := congrArg VestaFp.toNat hc'; simp [encodeVal, nilPtr] at this
        · have := congrArg VestaFp.toNat hn'; simp [encodeVal, nilPtr] at this
      · exact h1.1
  | num =>
    simp only [VM.op1Ptr, Op1.code, ne_eq, not_true_eq_false, ↓reduceIte,
      op1_ne 6 0 (by omega) (by omega) (by omega),
      op1_ne 6 1 (by omega) (by omega) (by omega),
      op1_ne 6 2 (by omega) (by omega) (by omega),
      op1_ne 6 3 (by omega) (by omega) (by omega),
      op1_ne 6 4 (by omega) (by omega) (by omega),
      op1_ne 6 5 (by omega) (by omega) (by omega)] at h1
    cases val with
    | num x | u64 x | comm x =>
      simp only [encodeVal, true_or, or_true, ↓reduceIte] at h1
      exact ⟨h1.1, h1.2.1⟩
    | nil | cons _ _ | sym _ | closure _ _ | recClosure _ _ =>
      split_ifs at h1 with h'
      · rcases h' with ht | ht | ht <;>
        · have := congrArg VestaFp.toNat ht; simp [encodeVal, nilPtr] at this
      · exact h1.1
  | u64 =>
    simp only [VM.op1Ptr, Op1.code, ne_eq, not_true_eq_false, ↓reduceIte,
      op1_ne 7 0 (by omega) (by omega) (by omega),
      op1_ne 7 1 (by omega) (by omega) (by omega),
      op1_ne 7 2 (by omega) (by omega) (by omega),
      op1_ne 7 3 (by omega) (by omega) (by omega),
      op1_ne 7 4 (by omega) (by omega) (by omega),
      op1_ne 7 5 (by omega) (by omega) (by omega),
      op1_ne 7 6 (by omega) (by omega) (by omega)] at h1
    cases val with
    | num x =>
      simp only [encodeVal, ↓reduceIte] at h1
      simp only [StepOp1SoundRel, evalOp1, encodeVal, u64_ofNat_toNat_mod]
      exact ⟨h1.1, h1.2.1⟩
    | u64 u =>
      split_ifs at h1 with hn' hu'
      · have := congrArg VestaFp.toNat hn'; simp [encodeVal] at this
      · exact ⟨h1.1, h1.2.1⟩
      · exact absurd rfl hu'
    | nil | cons _ _ | sym _ | comm _ | closure _ _ | recClosure _ _ =>
      split_ifs at h1 with hn' hu'
      · have := congrArg VestaFp.toNat hn'; simp [encodeVal, nilPtr] at this
      · have := congrArg VestaFp.toNat hu'; simp [encodeVal, nilPtr] at this
      · exact h1.1
  | comm =>
    simp only [VM.op1Ptr, Op1.code, ne_eq, not_true_eq_false, ↓reduceIte,
      op1_ne 8 0 (by omega) (by omega) (by omega),
      op1_ne 8 1 (by omega) (by omega) (by omega),
      op1_ne 8 2 (by omega) (by omega) (by omega),
      op1_ne 8 3 (by omega) (by omega) (by omega),
      op1_ne 8 4 (by omega) (by omega) (by omega),
      op1_ne 8 5 (by omega) (by omega) (by omega),
      op1_ne 8 6 (by omega) (by omega) (by omega),
      op1_ne 8 7 (by omega) (by omega) (by omega)] at h1
    cases val with
    | comm h | num h =>
      simp only [encodeVal, true_or, or_true, ↓reduceIte] at h1
      exact ⟨h1.1, h1.2.1⟩
    | nil | cons _ _ | sym _ | u64 _ | closure _ _ | recClosure _ _ =>
      split_ifs at h1 with h'
      · rcases h' with hc' | hn'
        · have := congrArg VestaFp.toNat hc'; simp [encodeVal, nilPtr] at this
        · have := congrArg VestaFp.toNat hn'; simp [encodeVal, nilPtr] at this
      · exact h1.1

/-- Semantic soundness of `stepOp1`: when `active = 1`, `opPtr = VM.op1Ptr op`, and
`v = encodeVal val`, satisfied `stepOp1` constraints imply `StepOp1SoundRel` over the explicit
finite query list `valQueries val ++ circuitPoseidonQueries env ((stepOp1 ...).ops n)` (`AUD-27`). -/
theorem stepOp1_sound (proj : H → Store) (n : Nat) (env : Env VestaFp)
    (active : Lin VestaFp) (opPtr v : Ptr (Lin VestaFp))
    (op : Op1) (val : Val)
    (hact : active.eval env = 1)
    (hop : evalShape (In := Ptr) env opPtr = VM.op1Ptr op)
    (hv : evalShape (In := Ptr) env v = encodeVal val)
    (hc : ConstraintsHold env ((stepOp1 (H := H) proj active opPtr v).ops n)) :
    let out := evalShape (In := Both (Both Ptr Single) Single) env
      ((stepOp1 (H := H) proj active opPtr v).output n)
    StepOp1SoundRel
      (valQueries val ++ circuitPoseidonQueries env ((stepOp1 (H := H) proj active opPtr v).ops n))
      op val out.1.1 out.1.2 out.2 := by
  let qs := valQueries val ++ circuitPoseidonQueries env ((stepOp1 (H := H) proj active opPtr v).ops n)
  have h : stepOp1PtrPostWithQueries qs
      (active.eval env, evalShape (In := Ptr) env opPtr, evalShape (In := Ptr) env v)
      (evalShape (In := Both (Both Ptr Single) Single) env
        ((stepOp1 (H := H) proj active opPtr v).output n)) :=
    (stepOp1_vmTriple proj active opPtr v
      (fun out mode _ => match mode with
        | .sound env' qs' =>
            stepOp1PtrPostWithQueries qs'
              (active.eval env', evalShape (In := Ptr) env' opPtr, evalShape (In := Ptr) env' v)
              (evalShape (In := Both (Both Ptr Single) Single) env' out)
        | _ => True) Std.WP.EStackEnd.mk).1 (.sound env qs) n
      ⟨by dsimp only; rw [hact]; exact IsBool.one, fun _ _ _ hp => hp⟩
      hc (fun _ hq => List.mem_append_right _ hq)
  rw [hact, hop, hv] at h
  exact stepOp1_sound_of_ptrPost h (fun _ hq => List.mem_append_left _ hq)

/-- Inactive completeness of `stepOp1`: when `active = 0`, `stepOp1` ALWAYS satisfies its
constraints under an honest witness, for ANY `opPtr`, `v`, and `h`. -/
theorem stepOp1_complete_inactive (proj : H → Store) (n : Nat) (h : H) (env : Env VestaFp)
    (active : Lin VestaFp) (opPtr v : Ptr (Lin VestaFp))
    (hact : active.eval env = 0)
    (hh : Honest h env n ((stepOp1 (H := H) proj active opPtr v).ops n)) :
    ConstraintsHold env ((stepOp1 (H := H) proj active opPtr v).ops n) :=
  stepOp1Ptr_complete proj n h env (active, opPtr, v)
    (by simp [stepOp1PtrSpec, hact, IsBool])
    (Or.inl hact) hh

end StepOp1VM

private theorem stepOp1_complete_aux (store : Store) (opV vV : Ptr VestaFp)
    (out : (Ptr VestaFp × VestaFp) × VestaFp)
    (hpost : stepOp1PtrPost (1, opV, vV) out)
    (hadv : stepOp1PtrAdvice (fun s => s) store (1, opV, vV))
    (hhonest : opV.tag = Tag.op →
      (opV.hash = VestaFp.ofNat 0 → vV.tag = Tag.cons →
        ∀ a b, store.pairs[vV.hash]? = some (a, b) → out.1.1 = a) ∧
      (opV.hash = VestaFp.ofNat 1 → vV.tag = Tag.cons →
        ∀ a b, store.pairs[vV.hash]? = some (a, b) → out.1.1 = b) ∧
      (opV.hash = VestaFp.ofNat 4 → (vV.tag = Tag.comm ∨ vV.tag = Tag.num) →
        ∀ s p, store.comms[vV.hash]? = some (s, p) → out.1.1 = p) ∧
      (opV.hash = VestaFp.ofNat 5 → (vV.tag = Tag.comm ∨ vV.tag = Tag.num) →
        ∀ s p, store.comms[vV.hash]? = some (s, p) → out.1.1 = ⟨Tag.num, s⟩)) :
    match evalPtrOp1 store opV vV with
    | .ok (some (res', _)) => out.1.2 = 0 ∧ out.1.1 = res'
    | .ok none => out.1.2 = 1
    | .error _ => False := by
  have h1 := hpost.2.2 rfl
  by_cases htag : opV.tag = Tag.op
  · simp only [htag, ne_eq, not_true_eq_false, ↓reduceIte] at h1
    simp only [stepOp1PtrAdvice] at hadv
    have hadv1 := hadv.resolve_left one_ne_zero
    have hpairAdv := hadv1.2.1
    have hcommAdv := hadv1.2.2
    have ⟨hcarH, hcdrH, hopenH, hsecH⟩ := hhonest htag
    have hcast_eq : ∀ k : Nat, opV.hash.toNat = k → opV.hash = VestaFp.ofNat k := by
      intro k htn
      rw [← FieldModel.cast_toNat opV.hash, vestaFp_toNat_eq, htn]
      rfl
    by_cases hn0 : opV.hash.toNat = 0
    · unfold evalPtrOp1
      simp only [htag, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte, hn0]
      have h0 := hcast_eq 0 hn0
      simp only [h0, ↓reduceIte] at h1
      by_cases hnil : vV.tag = Tag.nil
      · simp only [hnil, beq_self_eq_true, ↓reduceIte]
        have h1' : out.1.2 = 0 ∧ out.1.1 = nilPtr ∧ out.2 = 0 := by
          simpa [hnil, tag_nil_ne_cons] using h1
        exact ⟨h1'.1, h1'.2.1⟩
      · simp only [beq_iff_eq, hnil, ↓reduceIte]
        by_cases hcons : vV.tag = Tag.cons
        · simp only [hcons, ↓reduceIte] at h1 ⊢
          obtain ⟨a, b, hpre', _, hwfA, _⟩ := hpairAdv htag (Or.inl h0) hcons
          simp only [unpair, checkWellFormedValPtr, isWellFormedValPtr_of_wellFormedVal hwfA,
            ↓reduceIte, hpre', bind, Except.bind]
          exact ⟨h1.1, hcarH h0 hcons a b hpre'⟩
        · simp [hcons, hnil] at h1 ⊢
          exact h1.1
    by_cases hn1 : opV.hash.toNat = 1
    · unfold evalPtrOp1
      simp only [htag, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte, hn1]
      have h1' := hcast_eq 1 hn1
      simp only [h1', op1_ne 1 0 (by omega) (by omega) (by omega), ↓reduceIte] at h1
      by_cases hnil : vV.tag = Tag.nil
      · simp only [hnil, beq_self_eq_true, ↓reduceIte]
        have h1'' : out.1.2 = 0 ∧ out.1.1 = nilPtr ∧ out.2 = 0 := by
          simpa [hnil, tag_nil_ne_cons] using h1
        exact ⟨h1''.1, h1''.2.1⟩
      · simp only [beq_iff_eq, hnil, ↓reduceIte]
        by_cases hcons : vV.tag = Tag.cons
        · simp only [hcons, ↓reduceIte] at h1 ⊢
          obtain ⟨a, b, hpre', _, _, hwfB⟩ := hpairAdv htag (Or.inr h1') hcons
          simp only [unpair, checkWellFormedValPtr, isWellFormedValPtr_of_wellFormedVal hwfB,
            ↓reduceIte, hpre', bind, Except.bind]
          exact ⟨h1.1, hcdrH h1' hcons a b hpre'⟩
        · simp [hcons, hnil] at h1 ⊢
          exact h1.1
    by_cases hn2 : opV.hash.toNat = 2
    · unfold evalPtrOp1
      simp only [htag, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte, hn2]
      have h2 := hcast_eq 2 hn2
      simp only [h2, op1_ne 2 0 (by omega) (by omega) (by omega),
        op1_ne 2 1 (by omega) (by omega) (by omega), ↓reduceIte] at h1
      by_cases hcons : vV.tag = Tag.cons <;> simp [hcons] at h1 ⊢ <;> exact ⟨h1.1, h1.2.1⟩
    by_cases hn3 : opV.hash.toNat = 3
    · unfold evalPtrOp1
      simp only [htag, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte, hn3]
      have h3 := hcast_eq 3 hn3
      simp only [h3, op1_ne 3 0 (by omega) (by omega) (by omega),
        op1_ne 3 1 (by omega) (by omega) (by omega),
        op1_ne 3 2 (by omega) (by omega) (by omega), ↓reduceIte] at h1
      simpa [Store.internComm] using ⟨h1.1, h1.2.1⟩
    by_cases hn4 : opV.hash.toNat = 4
    · unfold evalPtrOp1
      simp only [htag, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte, hn4]
      have h4 := hcast_eq 4 hn4
      simp only [h4, op1_ne 4 0 (by omega) (by omega) (by omega),
        op1_ne 4 1 (by omega) (by omega) (by omega),
        op1_ne 4 2 (by omega) (by omega) (by omega),
        op1_ne 4 3 (by omega) (by omega) (by omega), ↓reduceIte] at h1
      by_cases hcn : vV.tag = Tag.comm ∨ vV.tag = Tag.num
      · have hcnB : ((vV.tag == Tag.comm) || (vV.tag == Tag.num)) = true := by
          rcases hcn with h' | h' <;> simp [h']
        simp only [hcn, ↓reduceIte] at h1
        simp only [hcnB, ↓reduceIte]
        obtain ⟨s, p, hpre', _, hwfP⟩ := hcommAdv htag (Or.inl h4) hcn
        simp only [openComm, checkWellFormedValPtr, isWellFormedValPtr_of_wellFormedVal hwfP,
          ↓reduceIte, hpre', bind, Except.bind]
        exact ⟨h1.1, hopenH h4 hcn s p hpre'⟩
      · have hcnB : ((vV.tag == Tag.comm) || (vV.tag == Tag.num)) = false := by
          push Not at hcn; simp [hcn.1, hcn.2]
        simp only [hcn, ↓reduceIte] at h1
        simp only [hcnB, Bool.false_eq_true, ↓reduceIte]
        exact h1.1
    by_cases hn5 : opV.hash.toNat = 5
    · unfold evalPtrOp1
      simp only [htag, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte, hn5]
      have h5 := hcast_eq 5 hn5
      simp only [h5, op1_ne 5 0 (by omega) (by omega) (by omega),
        op1_ne 5 1 (by omega) (by omega) (by omega),
        op1_ne 5 2 (by omega) (by omega) (by omega),
        op1_ne 5 3 (by omega) (by omega) (by omega),
        op1_ne 5 4 (by omega) (by omega) (by omega), ↓reduceIte] at h1
      by_cases hcn : vV.tag = Tag.comm ∨ vV.tag = Tag.num
      · have hcnB : ((vV.tag == Tag.comm) || (vV.tag == Tag.num)) = true := by
          rcases hcn with h' | h' <;> simp [h']
        simp only [hcn, ↓reduceIte] at h1
        simp only [hcnB, ↓reduceIte]
        obtain ⟨s, p, hpre', _, hwfP⟩ := hcommAdv htag (Or.inr h5) hcn
        simp only [openComm, checkWellFormedValPtr, isWellFormedValPtr_of_wellFormedVal hwfP,
          ↓reduceIte, hpre', bind, Except.bind]
        exact ⟨h1.1, hsecH h5 hcn s p hpre'⟩
      · have hcnB : ((vV.tag == Tag.comm) || (vV.tag == Tag.num)) = false := by
          push Not at hcn; simp [hcn.1, hcn.2]
        simp only [hcn, ↓reduceIte] at h1
        simp only [hcnB, Bool.false_eq_true, ↓reduceIte]
        exact h1.1
    by_cases hn6 : opV.hash.toNat = 6
    · unfold evalPtrOp1
      simp only [htag, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte, hn6]
      have h6 := hcast_eq 6 hn6
      simp only [h6, op1_ne 6 0 (by omega) (by omega) (by omega),
        op1_ne 6 1 (by omega) (by omega) (by omega),
        op1_ne 6 2 (by omega) (by omega) (by omega),
        op1_ne 6 3 (by omega) (by omega) (by omega),
        op1_ne 6 4 (by omega) (by omega) (by omega),
        op1_ne 6 5 (by omega) (by omega) (by omega), ↓reduceIte] at h1
      by_cases hty : vV.tag = Tag.num ∨ vV.tag = Tag.u64 ∨ vV.tag = Tag.comm
      · have htyB : ((vV.tag == Tag.num) || (vV.tag == Tag.u64) ||
            (vV.tag == Tag.comm)) = true := by
          rcases hty with h' | h' | h' <;> simp [h']
        simp only [hty, ↓reduceIte] at h1
        simp only [htyB, ↓reduceIte]
        exact ⟨h1.1, h1.2.1⟩
      · have htyB : ((vV.tag == Tag.num) || (vV.tag == Tag.u64) ||
            (vV.tag == Tag.comm)) = false := by
          push Not at hty; simp [hty.1, hty.2.1, hty.2.2]
        simp only [hty, ↓reduceIte] at h1
        simp only [htyB, Bool.false_eq_true, ↓reduceIte]
        exact h1.1
    by_cases hn7 : opV.hash.toNat = 7
    · unfold evalPtrOp1
      simp only [htag, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte, hn7]
      have h7 := hcast_eq 7 hn7
      simp only [h7, op1_ne 7 0 (by omega) (by omega) (by omega),
        op1_ne 7 1 (by omega) (by omega) (by omega),
        op1_ne 7 2 (by omega) (by omega) (by omega),
        op1_ne 7 3 (by omega) (by omega) (by omega),
        op1_ne 7 4 (by omega) (by omega) (by omega),
        op1_ne 7 5 (by omega) (by omega) (by omega),
        op1_ne 7 6 (by omega) (by omega) (by omega), ↓reduceIte] at h1
      by_cases hu64 : vV.tag = Tag.u64
      · simp only [hu64, beq_self_eq_true, ↓reduceIte]
        have h1' : out.1.2 = 0 ∧ out.1.1 = ⟨Tag.u64, vV.hash⟩ ∧ out.2 = 0 := by
          simpa [hu64, tag_num_ne_u64.symm] using h1
        cases vV; simp only at hu64 h1' ⊢; subst hu64; exact ⟨h1'.1, h1'.2.1⟩
      · simp only [beq_iff_eq, hu64, ↓reduceIte]
        by_cases hnum : vV.tag = Tag.num
        · simp only [hnum, ↓reduceIte] at h1 ⊢
          simpa [u64_ofNat_toNat_mod] using ⟨h1.1, h1.2.1⟩
        · simp [hnum, hu64] at h1 ⊢
          exact h1.1
    by_cases hn8 : opV.hash.toNat = 8
    · unfold evalPtrOp1
      simp only [htag, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte, hn8]
      have h8 := hcast_eq 8 hn8
      simp only [h8, op1_ne 8 0 (by omega) (by omega) (by omega),
        op1_ne 8 1 (by omega) (by omega) (by omega),
        op1_ne 8 2 (by omega) (by omega) (by omega),
        op1_ne 8 3 (by omega) (by omega) (by omega),
        op1_ne 8 4 (by omega) (by omega) (by omega),
        op1_ne 8 5 (by omega) (by omega) (by omega),
        op1_ne 8 6 (by omega) (by omega) (by omega),
        op1_ne 8 7 (by omega) (by omega) (by omega), ↓reduceIte] at h1
      by_cases hcn : vV.tag = Tag.comm ∨ vV.tag = Tag.num
      · have hcnB : ((vV.tag == Tag.comm) || (vV.tag == Tag.num)) = true := by
          rcases hcn with h' | h' <;> simp [h']
        simp only [hcn, ↓reduceIte] at h1
        simp only [hcnB, ↓reduceIte]
        exact ⟨h1.1, h1.2.1⟩
      · have hcnB : ((vV.tag == Tag.comm) || (vV.tag == Tag.num)) = false := by
          push Not at hcn; simp [hcn.1, hcn.2]
        simp only [hcn, ↓reduceIte] at h1
        simp only [hcnB, Bool.false_eq_true, ↓reduceIte]
        exact h1.1
    · obtain ⟨k', hk⟩ : ∃ k', opV.hash.toNat = k' + 9 := ⟨opV.hash.toNat - 9, by omega⟩
      unfold evalPtrOp1
      simp only [htag, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte, hk]
      have hne : ∀ j : Nat, j < 9 → opV.hash ≠ VestaFp.ofNat j := by
        intro j hj heq
        have := congrArg VestaFp.toNat heq
        rw [hk, vestaFp_ofNat_toNat_of_lt (lt_trans (by omega : j < 100) hundred_lt_pasta_q)] at this
        omega
      simp only [hne 0 (by omega), hne 1 (by omega), hne 2 (by omega), hne 3 (by omega),
        hne 4 (by omega), hne 5 (by omega), hne 6 (by omega), hne 7 (by omega),
        hne 8 (by omega), ↓reduceIte] at h1
      exact h1.1
  · unfold evalPtrOp1
    simp only [bne_iff_ne, ne_eq, htag, not_false_eq_true, ↓reduceIte] at h1 ⊢
    exact h1.1

private theorem stepOp1_complete_sec_bound (store : Store) (opV vV : Ptr VestaFp)
    (out : (Ptr VestaFp × VestaFp) × VestaFp)
    (hpost : stepOp1PtrPost (1, opV, vV) out)
    (hadv : stepOp1PtrAdvice (fun s => s) store (1, opV, vV))
    (hhonest : opV.tag = Tag.op →
      opV.hash = VestaFp.ofNat 5 → (vV.tag = Tag.comm ∨ vV.tag = Tag.num) →
      ∀ s p, store.comms[vV.hash]? = some (s, p) →
        out.1.1 = ⟨Tag.num, s⟩ ∧ out.2 = (if p.tag = Tag.u64 then p.hash else 0)) :
    out.2.toNat < 2 ^ 64 ∧ (out.2 ≠ 0 → out.1.2 = 0 ∧ out.1.1.tag = Tag.num) := by
  have hzero : out.2 = 0 → out.2.toNat < 2 ^ 64 ∧ (out.2 ≠ 0 → out.1.2 = 0 ∧ out.1.1.tag = Tag.num) := by
    intro h0; rw [h0]; exact ⟨by decide, fun h => absurd rfl h⟩
  have h1 := hpost.2.2 rfl
  by_cases htag : opV.tag = Tag.op
  · simp only [htag, ne_eq, not_true_eq_false, ↓reduceIte] at h1
    by_cases h0 : opV.hash = VestaFp.ofNat 0
    · simp only [h0, ↓reduceIte] at h1; split_ifs at h1
      · exact hzero h1.2.2.2.2
      · exact hzero h1.2.2
      · exact hzero h1.2
    · simp only [h0, ↓reduceIte] at h1
      by_cases h1' : opV.hash = VestaFp.ofNat 1
      · simp only [h1', ↓reduceIte] at h1; split_ifs at h1
        · exact hzero h1.2.2.2.2
        · exact hzero h1.2.2
        · exact hzero h1.2
      · simp only [h1', ↓reduceIte] at h1
        by_cases h2 : opV.hash = VestaFp.ofNat 2
        · simp only [h2, ↓reduceIte] at h1; exact hzero h1.2.2
        · simp only [h2, ↓reduceIte] at h1
          by_cases h3 : opV.hash = VestaFp.ofNat 3
          · simp only [h3, ↓reduceIte] at h1; exact hzero h1.2.2
          · simp only [h3, ↓reduceIte] at h1
            by_cases h4 : opV.hash = VestaFp.ofNat 4
            · simp only [h4, ↓reduceIte] at h1; split_ifs at h1
              · exact hzero h1.2.2.2.2
              · exact hzero h1.2
            · simp only [h4, ↓reduceIte] at h1
              by_cases h5 : opV.hash = VestaFp.ofNat 5
              · simp only [h5, ↓reduceIte] at h1
                by_cases hcn : vV.tag = Tag.comm ∨ vV.tag = Tag.num
                · simp only [hcn, ↓reduceIte] at h1
                  have hadv1 := hadv.resolve_left one_ne_zero
                  obtain ⟨s, p, hpre', _, hwfP⟩ := hadv1.2.2 htag (Or.inr h5) hcn
                  obtain ⟨hres, hsec⟩ := hhonest htag h5 hcn s p hpre'
                  refine ⟨?_, fun _ => ⟨h1.1, by rw [hres]⟩⟩
                  rw [hsec]; split_ifs with hu
                  · exact hwfP.2.2 hu
                  · decide
                · simp only [hcn, ↓reduceIte] at h1; exact hzero h1.2
              · simp only [h5, ↓reduceIte] at h1
                by_cases h6 : opV.hash = VestaFp.ofNat 6
                · simp only [h6, ↓reduceIte] at h1; split_ifs at h1
                  · exact hzero h1.2.2
                  · exact hzero h1.2
                · simp only [h6, ↓reduceIte] at h1
                  by_cases h7 : opV.hash = VestaFp.ofNat 7
                  · simp only [h7, ↓reduceIte] at h1; split_ifs at h1
                    · exact hzero h1.2.2
                    · exact hzero h1.2.2
                    · exact hzero h1.2
                  · simp only [h7, ↓reduceIte] at h1
                    by_cases h8 : opV.hash = VestaFp.ofNat 8
                    · simp only [h8, ↓reduceIte] at h1; split_ifs at h1
                      · exact hzero h1.2.2
                      · exact hzero h1.2
                    · simp only [h8, ↓reduceIte] at h1; exact hzero h1.2
  · simp only [htag, ne_eq, not_false_eq_true, ↓reduceIte] at h1
    exact hzero h1.2

/-- Pure postcondition corollary of `stepOp1_vmTriple` in `.complete` mode: derives both the
pooled `secU64Hash` bound (`AUD-26`) and exact agreement with `evalPtrOp1` directly from
`stepOp1PtrPost`, `stepOp1PtrAdvice`, and `stepOp1HonestPost`. -/
theorem stepOp1_complete_of_post {store : Store} {active : VestaFp} {opV vV : Ptr VestaFp}
    {out : (Ptr VestaFp × VestaFp) × VestaFp}
    (hpre : IsBool active)
    (hpost : stepOp1PtrPost (active, opV, vV) out)
    (hadv : stepOp1PtrAdvice (fun s => s) store (active, opV, vV))
    (hhonest : stepOp1HonestPost store active opV vV out) :
    (out.2.toNat < 2 ^ 64 ∧ (out.2 ≠ 0 → out.1.2 = 0 ∧ out.1.1.tag = Tag.num)) ∧
    (active = 1 →
      match evalPtrOp1 store opV vV with
      | .ok (some (res', _)) => out.1.2 = 0 ∧ out.1.1 = res'
      | .ok none => out.1.2 = 1
      | .error _ => False) := by
  constructor
  · rcases hpre with rfl | rfl
    · have hsec0 : out.2 = 0 := hpost.2.1 rfl
      rw [hsec0]; exact ⟨by decide, fun h => absurd rfl h⟩
    · exact stepOp1_complete_sec_bound store opV vV out hpost hadv
        (fun htag => (hhonest rfl htag).2.2.2)
  · intro hact1
    subst hact1
    exact stepOp1_complete_aux store opV vV out hpost hadv
      (fun htag =>
        let hh' := hhonest rfl htag
        ⟨hh'.1, hh'.2.1, hh'.2.2.1, fun h5 hcn s p hpre' => (hh'.2.2.2 h5 hcn s p hpre').1⟩)

open scoped VMWP in
/-- Active completeness of `stepOp1` with exact output matching `evalPtrOp1` under an honest
witness, plus the pooled `secU64Hash` bound (`AUD-26`). -/
theorem stepOp1_complete (proj : H → Store) (n : Nat) (h : H) (env : Env VestaFp)
    (active : Lin VestaFp) (opPtr v : Ptr (Lin VestaFp))
    (hpre : IsBool (active.eval env))
    (hadv : stepOp1PtrAdvice proj h
      (active.eval env, evalShape (In := Ptr) env opPtr, evalShape (In := Ptr) env v))
    (hh : Honest h env n ((stepOp1 (H := H) proj active opPtr v).ops n)) :
    ConstraintsHold env ((stepOp1 (H := H) proj active opPtr v).ops n) ∧
    (let out := evalShape (In := Both (Both Ptr Single) Single) env
        ((stepOp1 (H := H) proj active opPtr v).output n)
     out.2.toNat < 2 ^ 64 ∧ (out.2 ≠ 0 → out.1.2 = 0 ∧ out.1.1.tag = Tag.num)) ∧
    (active.eval env = 1 →
      let out := evalShape (In := Both (Both Ptr Single) Single) env
        ((stepOp1 (H := H) proj active opPtr v).output n)
      match evalPtrOp1 (proj h) (evalShape (In := Ptr) env opPtr) (evalShape (In := Ptr) env v) with
      | .ok (some (res', _)) => out.1.2 = 0 ∧ out.1.1 = res'
      | .ok none => out.1.2 = 1
      | .error _ => False) := by
  have hrun := (stepOp1_vmTriple proj active opPtr v
    (fun out cm _ => match cm with
      | .complete h env =>
          stepOp1PtrPost (active.eval env, evalShape (In := Ptr) env opPtr, evalShape (In := Ptr) env v)
            (evalShape (In := Both (Both Ptr Single) Single) env out) ∧
          stepOp1HonestPost (proj h) (active.eval env)
            (evalShape (In := Ptr) env opPtr) (evalShape (In := Ptr) env v)
            (evalShape (In := Both (Both Ptr Single) Single) env out)
      | _ => True) Std.WP.EStackEnd.mk).1 (.complete h env) n
    ⟨⟨hpre, hadv⟩, fun _ _ _ hp => hp⟩
  obtain ⟨hc, hpost, hhon⟩ := hrun hh
  exact ⟨hc, stepOp1_complete_of_post hpre hpost (by simpa [stepOp1PtrAdvice] using hadv) hhon⟩

end StepOp1

/-! ## Binary Built-in Operator Dispatcher (`stepOp2`) -/

section StepOp2

variable {H : Type}

/-- Pointer-level precondition of `stepOp2`: `active` is boolean, and when `active = 1`, any
`Tag.u64` operand carries a canonical 64-bit value (`hash.toNat < 2 ^ 64`). -/
def stepOp2PtrPre (inp : Quad Single Ptr Ptr Ptr VestaFp) : Prop :=
  let (active, _, v1, v2) := inp
  IsBool active ∧
  (active = 1 →
    (v1.tag = Tag.u64 → v1.hash.toNat < 2 ^ 64) ∧
    (v2.tag = Tag.u64 → v2.hash.toNat < 2 ^ 64))

/-- Pointer-level postcondition of `stepOp2`. -/
def stepOp2PtrPost (inp : Quad Single Ptr Ptr Ptr VestaFp) (out : Ptr VestaFp × VestaFp) : Prop :=
  let (active, opPtr, v1, v2) := inp
  let (res, isErr) := out
  IsBool isErr ∧
  (active = 1 →
    if opPtr.tag ≠ Tag.op then isErr = 1
    else if opPtr.hash = VestaFp.ofNat 0 then
      isErr = 0 ∧ res = ⟨Tag.cons, Lang.hashPair v1 v2⟩
    else if opPtr.hash = VestaFp.ofNat 1 then
      if v1.tag = Tag.num then isErr = 0 ∧ res = ⟨Tag.comm, Lang.poseidonCommHash v1.hash v2⟩
      else isErr = 1
    else if opPtr.hash = VestaFp.ofNat 2 then
      isErr = 0 ∧ res = if v1 = v2 then tPtr else nilPtr
    else if opPtr.hash = VestaFp.ofNat 3 then
      if (v1.tag = Tag.num ∧ v2.tag = Tag.num) ∨ (v1.tag = Tag.u64 ∧ v2.tag = Tag.u64) then
        isErr = 0 ∧ res = if v1.hash = v2.hash then tPtr else nilPtr
      else isErr = 1
    else if opPtr.hash = VestaFp.ofNat 4 then
      if v1.tag = Tag.num ∧ v2.tag = Tag.num then
        isErr = 0 ∧ res = ⟨Tag.num, v1.hash + v2.hash⟩
      else if v1.tag = Tag.u64 ∧ v2.tag = Tag.u64 then
        isErr = 0 ∧ res = ⟨Tag.u64, VestaFp.ofNat ((v1.hash.toNat + v2.hash.toNat) % 2 ^ 64)⟩
      else isErr = 1
    else if opPtr.hash = VestaFp.ofNat 5 then
      if v1.tag = Tag.num ∧ v2.tag = Tag.num then
        isErr = 0 ∧ res = ⟨Tag.num, v1.hash - v2.hash⟩
      else if v1.tag = Tag.u64 ∧ v2.tag = Tag.u64 then
        isErr = 0 ∧ res = ⟨Tag.u64, VestaFp.ofNat ((v1.hash.toNat + 2 ^ 64 - v2.hash.toNat) % 2 ^ 64)⟩
      else isErr = 1
    else if opPtr.hash = VestaFp.ofNat 6 then
      if v1.tag = Tag.num ∧ v2.tag = Tag.num then
        isErr = 0 ∧ res = ⟨Tag.num, v1.hash * v2.hash⟩
      else if v1.tag = Tag.u64 ∧ v2.tag = Tag.u64 then
        isErr = 0 ∧ res = ⟨Tag.u64, VestaFp.ofNat ((v1.hash.toNat * v2.hash.toNat) % 2 ^ 64)⟩
      else isErr = 1
    else if opPtr.hash = VestaFp.ofNat 7 then
      if v1.tag = Tag.num ∧ v2.tag = Tag.num ∧ v2.hash ≠ 0 then
        isErr = 0 ∧ res = ⟨Tag.num, v1.hash / v2.hash⟩
      else if v1.tag = Tag.u64 ∧ v2.tag = Tag.u64 ∧ v2.hash ≠ 0 then
        isErr = 0 ∧ res = ⟨Tag.u64, VestaFp.ofNat (v1.hash.toNat / v2.hash.toNat)⟩
      else isErr = 1
    else if opPtr.hash = VestaFp.ofNat 8 then
      if v1.tag = Tag.u64 ∧ v2.tag = Tag.u64 ∧ v2.hash ≠ 0 then
        isErr = 0 ∧ res = ⟨Tag.u64, VestaFp.ofNat (v1.hash.toNat % v2.hash.toNat)⟩
      else isErr = 1
    else if opPtr.hash = VestaFp.ofNat 9 then
      if v1.tag = Tag.u64 ∧ v2.tag = Tag.u64 then
        isErr = 0 ∧ res = if v1.hash.toNat < v2.hash.toNat then tPtr else nilPtr
      else isErr = 1
    else if opPtr.hash = VestaFp.ofNat 10 then
      if v1.tag = Tag.u64 ∧ v2.tag = Tag.u64 then
        isErr = 0 ∧ res = if v1.hash.toNat ≤ v2.hash.toNat then tPtr else nilPtr
      else isErr = 1
    else if opPtr.hash = VestaFp.ofNat 11 then
      if v1.tag = Tag.u64 ∧ v2.tag = Tag.u64 then
        isErr = 0 ∧ res = if v2.hash.toNat < v1.hash.toNat then tPtr else nilPtr
      else isErr = 1
    else if opPtr.hash = VestaFp.ofNat 12 then
      if v1.tag = Tag.u64 ∧ v2.tag = Tag.u64 then
        isErr = 0 ∧ res = if v2.hash.toNat ≤ v1.hash.toNat then tPtr else nilPtr
      else isErr = 1
    else isErr = 1)

/-- Pointer-level specification of `stepOp2`. -/
def stepOp2PtrSpec :
    Spec VestaFp H (Quad Single Ptr Ptr Ptr) (Both Ptr Single) where
  pre inp := stepOp2PtrPre inp
  post inp out := stepOp2PtrPost inp out

private theorem isBool_opSum5 (x : VestaFp) :
    IsBool ((if x = VestaFp.ofNat 5 then (1 : VestaFp) else 0) +
            (if x = VestaFp.ofNat 9 then 1 else 0) +
            (if x = VestaFp.ofNat 10 then 1 else 0) +
            (if x = VestaFp.ofNat 11 then 1 else 0) +
            (if x = VestaFp.ofNat 12 then 1 else 0)) := by
  by_cases h5 : x = VestaFp.ofNat 5
  · subst h5; simp [op1_ne 5 9 (by omega) (by omega) (by omega),
      op1_ne 5 10 (by omega) (by omega) (by omega), op1_ne 5 11 (by omega) (by omega) (by omega),
      op1_ne 5 12 (by omega) (by omega) (by omega), IsBool]
  by_cases h9 : x = VestaFp.ofNat 9
  · subst h9; simp [op1_ne 9 5 (by omega) (by omega) (by omega),
      op1_ne 9 10 (by omega) (by omega) (by omega), op1_ne 9 11 (by omega) (by omega) (by omega),
      op1_ne 9 12 (by omega) (by omega) (by omega), IsBool]
  by_cases h10 : x = VestaFp.ofNat 10
  · subst h10; simp [op1_ne 10 5 (by omega) (by omega) (by omega),
      op1_ne 10 9 (by omega) (by omega) (by omega), op1_ne 10 11 (by omega) (by omega) (by omega),
      op1_ne 10 12 (by omega) (by omega) (by omega), IsBool]
  by_cases h11 : x = VestaFp.ofNat 11
  · subst h11; simp [op1_ne 11 5 (by omega) (by omega) (by omega),
      op1_ne 11 9 (by omega) (by omega) (by omega), op1_ne 11 10 (by omega) (by omega) (by omega),
      op1_ne 11 12 (by omega) (by omega) (by omega), IsBool]
  by_cases h12 : x = VestaFp.ofNat 12
  · subst h12; simp [op1_ne 12 5 (by omega) (by omega) (by omega),
      op1_ne 12 9 (by omega) (by omega) (by omega), op1_ne 12 10 (by omega) (by omega) (by omega),
      op1_ne 12 11 (by omega) (by omega) (by omega), IsBool]
  simp [h5, h9, h10, h11, h12, IsBool]

private theorem isBool_weightedSum_op2 (h : VestaFp)
    (v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 v12 : VestaFp)
    (hv0 : IsBool v0) (hv1 : IsBool v1) (hv2 : IsBool v2) (hv3 : IsBool v3) (hv4 : IsBool v4)
    (hv5 : IsBool v5) (hv6 : IsBool v6) (hv7 : IsBool v7) (hv8 : IsBool v8) (hv9 : IsBool v9)
    (hv10 : IsBool v10) (hv11 : IsBool v11) (hv12 : IsBool v12) :
    IsBool (weightedSum [
      (if h = VestaFp.ofNat 0 then 1 else 0, v0),
      (if h = VestaFp.ofNat 1 then 1 else 0, v1),
      (if h = VestaFp.ofNat 2 then 1 else 0, v2),
      (if h = VestaFp.ofNat 3 then 1 else 0, v3),
      (if h = VestaFp.ofNat 4 then 1 else 0, v4),
      (if h = VestaFp.ofNat 5 then 1 else 0, v5),
      (if h = VestaFp.ofNat 6 then 1 else 0, v6),
      (if h = VestaFp.ofNat 7 then 1 else 0, v7),
      (if h = VestaFp.ofNat 8 then 1 else 0, v8),
      (if h = VestaFp.ofNat 9 then 1 else 0, v9),
      (if h = VestaFp.ofNat 10 then 1 else 0, v10),
      (if h = VestaFp.ofNat 11 then 1 else 0, v11),
      (if h = VestaFp.ofNat 12 then 1 else 0, v12)
    ]) := by
  by_cases h0 : h = VestaFp.ofNat 0
  · subst h0; simp [weightedSum, op1_ne, hv0]
  by_cases h1 : h = VestaFp.ofNat 1
  · subst h1; simp [weightedSum, op1_ne, hv1]
  by_cases h2 : h = VestaFp.ofNat 2
  · subst h2; simp [weightedSum, op1_ne, hv2]
  by_cases h3 : h = VestaFp.ofNat 3
  · subst h3; simp [weightedSum, op1_ne, hv3]
  by_cases h4 : h = VestaFp.ofNat 4
  · subst h4; simp [weightedSum, op1_ne, hv4]
  by_cases h5 : h = VestaFp.ofNat 5
  · subst h5; simp [weightedSum, op1_ne, hv5]
  by_cases h6 : h = VestaFp.ofNat 6
  · subst h6; simp [weightedSum, op1_ne, hv6]
  by_cases h7 : h = VestaFp.ofNat 7
  · subst h7; simp [weightedSum, op1_ne, hv7]
  by_cases h8 : h = VestaFp.ofNat 8
  · subst h8; simp [weightedSum, op1_ne, hv8]
  by_cases h9 : h = VestaFp.ofNat 9
  · subst h9; simp [weightedSum, op1_ne, hv9]
  by_cases h10 : h = VestaFp.ofNat 10
  · subst h10; simp [weightedSum, op1_ne, hv10]
  by_cases h11 : h = VestaFp.ofNat 11
  · subst h11; simp [weightedSum, op1_ne, hv11]
  by_cases h12 : h = VestaFp.ofNat 12
  · subst h12; simp [weightedSum, op1_ne, hv12]
  simp [weightedSum, h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, IsBool]

private theorem eq_one_of_boolAnd_ite {a : VestaFp} {P Q : Prop} {d : Decidable (P ∧ Q)}
    (h : a = @ite _ (P ∧ Q) d 1 0) (ha : a = 1) : P ∧ Q := by
  rw [h] at ha; split_ifs at ha with hp; exact hp; exact absurd ha zero_ne_one

private theorem eq_of_isEqual_ite {a : VestaFp} {P : Prop} {d : Decidable P}
    (h : a = @ite _ P d 1 0) (ha : a = 1) : P := by
  rw [h] at ha; split_ifs at ha with hp; exact hp; exact absurd ha zero_ne_one

private theorem toNat_pos_of_ne_zero (x : VestaFp) (hx : x ≠ 0) : 0 < x.toNat := by
  by_contra h
  have h0 : x.toNat = 0 := by omega
  apply hx
  rw [← FieldModel.cast_toNat x, vestaFp_toNat_eq, h0]
  rfl

private theorem stepOp2Ptr_post_aux (active : VestaFp) (opPtr v1 v2 : Ptr VestaFp)
    (isOpTag opValid opCons opHide opEq opNumEq opAdd opSub opMul opDiv opMod
      opLt opLe opGt opGe
      v1IsNum v2IsNum v1IsU64 v2IsU64 bothNum bothU64
      tagsEq hashesEq ptrsEq v2HashIsZero numOrU64Tag
      consH hideH u64AddSel activeU64Add u64AddVal addHash
      isSubCmp subCmpU64 activeU64SubCmp subA subB u64SubVal noBorrow subHash
      numMulVal u64MulSel activeU64Mul u64MulVal mulHash
      bothNumNonZero bothU64NonZero numDivSel activeNumDiv numDivA numDivB numDivQ
      u64DivModSel activeU64DivMod u64Q u64R divHash
      okPerOp isOk : VestaFp)
    (resVal : Ptr VestaFp)
    (hisOpTag : isOpTag = if opPtr.tag = Tag.op then 1 else 0)
    (hopValid : opValid = if active = 1 ∧ isOpTag = 1 then 1 else 0)
    (hopCons : opCons = if opPtr.hash = VestaFp.ofNat 0 then 1 else 0)
    (hopHide : opHide = if opPtr.hash = VestaFp.ofNat 1 then 1 else 0)
    (hopEq : opEq = if opPtr.hash = VestaFp.ofNat 2 then 1 else 0)
    (hopNumEq : opNumEq = if opPtr.hash = VestaFp.ofNat 3 then 1 else 0)
    (hopAdd : opAdd = if opPtr.hash = VestaFp.ofNat 4 then 1 else 0)
    (hopSub : opSub = if opPtr.hash = VestaFp.ofNat 5 then 1 else 0)
    (hopMul : opMul = if opPtr.hash = VestaFp.ofNat 6 then 1 else 0)
    (hopDiv : opDiv = if opPtr.hash = VestaFp.ofNat 7 then 1 else 0)
    (hopMod : opMod = if opPtr.hash = VestaFp.ofNat 8 then 1 else 0)
    (hopLt : opLt = if opPtr.hash = VestaFp.ofNat 9 then 1 else 0)
    (hopLe : opLe = if opPtr.hash = VestaFp.ofNat 10 then 1 else 0)
    (hopGt : opGt = if opPtr.hash = VestaFp.ofNat 11 then 1 else 0)
    (hopGe : opGe = if opPtr.hash = VestaFp.ofNat 12 then 1 else 0)
    (hv1IsNum : v1IsNum = if v1.tag = Tag.num then 1 else 0)
    (hv2IsNum : v2IsNum = if v2.tag = Tag.num then 1 else 0)
    (hv1IsU64 : v1IsU64 = if v1.tag = Tag.u64 then 1 else 0)
    (hv2IsU64 : v2IsU64 = if v2.tag = Tag.u64 then 1 else 0)
    (hbothNum : bothNum = if v1IsNum = 1 ∧ v2IsNum = 1 then 1 else 0)
    (hbothU64 : bothU64 = if v1IsU64 = 1 ∧ v2IsU64 = 1 then 1 else 0)
    (htagsEq : tagsEq = if v1.tag = v2.tag then 1 else 0)
    (hhashesEq : hashesEq = if v1.hash = v2.hash then 1 else 0)
    (hptrsEq : ptrsEq = if tagsEq = 1 ∧ hashesEq = 1 then 1 else 0)
    (hv2HashIsZero : v2HashIsZero = if v2.hash = 0 then 1 else 0)
    (hnumOrU64Tag : numOrU64Tag = if bothNum = 1 then Tag.num else Tag.u64)
    (hconsH : opCons = 1 → consH = Lang.hashPair v1 v2)
    (hhideH : opCons = 0 → hideH = Lang.poseidonCommHash v1.hash v2)
    (hu64AddSel : u64AddSel = if opAdd = 1 ∧ bothU64 = 1 then 1 else 0)
    (hactiveU64Add : activeU64Add = if opValid = 1 ∧ u64AddSel = 1 then 1 else 0)
    (hu64AddVal : activeU64Add = 1 → u64AddVal = VestaFp.ofNat ((v1.hash.toNat + v2.hash.toNat) % 2 ^ 64))
    (haddHash : addHash = if bothNum = 1 then v1.hash + v2.hash else u64AddVal)
    (hisSubCmp : isSubCmp = opSub + opLt + opLe + opGt + opGe)
    (hsubCmpU64 : subCmpU64 = if isSubCmp = 1 ∧ bothU64 = 1 then 1 else 0)
    (hactiveU64SubCmp : activeU64SubCmp = if opValid = 1 ∧ subCmpU64 = 1 then 1 else 0)
    (hswap : (subA, subB) = if opLe + opGt = 1 then (v2.hash, v1.hash) else (v1.hash, v2.hash))
    (hu64SubLt : activeU64SubCmp = 1 →
      u64SubVal = VestaFp.ofNat ((subA.toNat + 2 ^ 64 - subB.toNat) % 2 ^ 64) ∧
      noBorrow = if subB.toNat ≤ subA.toNat then 1 else 0)
    (hsubHash : subHash = if bothNum = 1 then v1.hash - v2.hash else u64SubVal)
    (hnumMulVal : numMulVal = v1.hash * v2.hash)
    (hu64MulSel : u64MulSel = if opMul = 1 ∧ bothU64 = 1 then 1 else 0)
    (hactiveU64Mul : activeU64Mul = if opValid = 1 ∧ u64MulSel = 1 then 1 else 0)
    (hu64MulVal : activeU64Mul = 1 → u64MulVal = VestaFp.ofNat ((v1.hash.toNat * v2.hash.toNat) % 2 ^ 64))
    (hmulHash : mulHash = if bothNum = 1 then numMulVal else u64MulVal)
    (hbothNumNonZero : bothNumNonZero = if bothNum = 1 ∧ 1 - v2HashIsZero = 1 then 1 else 0)
    (hbothU64NonZero : bothU64NonZero = if bothU64 = 1 ∧ 1 - v2HashIsZero = 1 then 1 else 0)
    (hnumDivSel : numDivSel = if opDiv = 1 ∧ bothNumNonZero = 1 then 1 else 0)
    (hactiveNumDiv : activeNumDiv = if opValid = 1 ∧ numDivSel = 1 then 1 else 0)
    (hnumDivA : numDivA = activeNumDiv * v1.hash)
    (hnumDivB : numDivB = if activeNumDiv = 1 then v2.hash else 1)
    (hnumDivQ : numDivQ = numDivA / numDivB)
    (hu64DivModSel : u64DivModSel = if opDiv + opMod = 1 ∧ bothU64NonZero = 1 then 1 else 0)
    (hactiveU64DivMod : activeU64DivMod = if opValid = 1 ∧ u64DivModSel = 1 then 1 else 0)
    (hu64DivRem : activeU64DivMod = 1 →
      u64Q = VestaFp.ofNat (v1.hash.toNat / v2.hash.toNat) ∧
      u64R = VestaFp.ofNat (v1.hash.toNat % v2.hash.toNat))
    (hdivHash : divHash = if bothNum = 1 then numDivQ else u64Q)
    (hokPerOp : okPerOp = weightedSum [
      (opCons, 1), (opHide, v1IsNum), (opEq, 1), (opNumEq, bothNum + bothU64),
      (opAdd, bothNum + bothU64), (opSub, bothNum + bothU64), (opMul, bothNum + bothU64),
      (opDiv, bothNumNonZero + bothU64NonZero), (opMod, bothU64NonZero),
      (opLt, bothU64), (opLe, bothU64), (opGt, bothU64), (opGe, bothU64)])
    (hisOk : isOk = if isOpTag = 1 ∧ okPerOp = 1 then 1 else 0)
    (hresVal : resVal = weightedSumPtr [
      (opCons, ⟨Tag.cons, consH⟩),
      (opHide, ⟨Tag.comm, hideH⟩),
      (opEq, if ptrsEq = 1 then tPtr else nilPtr),
      (opNumEq, if hashesEq = 1 then tPtr else nilPtr),
      (opAdd, ⟨numOrU64Tag, addHash⟩),
      (opSub, ⟨numOrU64Tag, subHash⟩),
      (opMul, ⟨numOrU64Tag, mulHash⟩),
      (opDiv, ⟨numOrU64Tag, divHash⟩),
      (opMod, ⟨Tag.u64, u64R⟩),
      (opLt, if 1 - noBorrow = 1 then tPtr else nilPtr),
      (opLe, if noBorrow = 1 then tPtr else nilPtr),
      (opGt, if 1 - noBorrow = 1 then tPtr else nilPtr),
      (opGe, if noBorrow = 1 then tPtr else nilPtr)])
    (hisOkB : IsBool isOk) :
    stepOp2PtrPost (active, opPtr, v1, v2) (resVal, 1 - isOk) := by
  rcases opPtr with ⟨opTag, opHash⟩
  dsimp only at hisOpTag hopCons hopHide hopEq hopNumEq hopAdd hopSub hopMul hopDiv hopMod hopLt hopLe hopGt hopGe
  unfold stepOp2PtrPost
  dsimp only
  refine ⟨isBool_one_sub hisOkB, fun hact1 => ?_⟩
  by_cases htag : opTag ≠ Tag.op
  · rw [ite_eq_left_of_eq_true _ _ (eq_true htag)]
    have h0 : isOpTag = 0 := by simp [hisOpTag, htag]
    have hok0 : isOk = 0 := by simp [hisOk, h0]
    simp [hok0]
  · rw [ite_eq_right_of_eq_false _ _ (eq_false htag)]
    push Not at htag
    have hisOpTag1 : isOpTag = 1 := by simp [hisOpTag, htag]
    have hopValid1 : opValid = 1 := by simp [hopValid, hact1, hisOpTag1]
    have hbothNum_iff : bothNum = 1 ↔ (v1.tag = Tag.num ∧ v2.tag = Tag.num) := by
      rw [hbothNum, hv1IsNum, hv2IsNum]
      by_cases h1 : v1.tag = Tag.num <;> by_cases h2 : v2.tag = Tag.num <;> simp [h1, h2]
    have hbothU64_iff : bothU64 = 1 ↔ (v1.tag = Tag.u64 ∧ v2.tag = Tag.u64) := by
      rw [hbothU64, hv1IsU64, hv2IsU64]
      by_cases h1 : v1.tag = Tag.u64 <;> by_cases h2 : v2.tag = Tag.u64 <;> simp [h1, h2]
    have hbothNum_zero : bothNum = 0 ↔ ¬ (v1.tag = Tag.num ∧ v2.tag = Tag.num) := by
      rw [hbothNum, hv1IsNum, hv2IsNum]
      by_cases h1 : v1.tag = Tag.num <;> by_cases h2 : v2.tag = Tag.num <;> simp [h1, h2]
    have hbothU64_zero : bothU64 = 0 ↔ ¬ (v1.tag = Tag.u64 ∧ v2.tag = Tag.u64) := by
      rw [hbothU64, hv1IsU64, hv2IsU64]
      by_cases h1 : v1.tag = Tag.u64 <;> by_cases h2 : v2.tag = Tag.u64 <;> simp [h1, h2]
    have hdisjNU : ¬ (v1.tag = Tag.num ∧ v2.tag = Tag.num ∧ v1.tag = Tag.u64 ∧ v2.tag = Tag.u64) :=
      fun h => tag_num_ne_u64 (h.1.symm.trans h.2.2.1)
    by_cases h0 : opHash = VestaFp.ofNat 0
    · subst h0
      simp only [↓reduceIte, op1_ne 0 1 (by omega) (by omega) (by omega),
        op1_ne 0 2 (by omega) (by omega) (by omega), op1_ne 0 3 (by omega) (by omega) (by omega),
        op1_ne 0 4 (by omega) (by omega) (by omega), op1_ne 0 5 (by omega) (by omega) (by omega),
        op1_ne 0 6 (by omega) (by omega) (by omega), op1_ne 0 7 (by omega) (by omega) (by omega),
        op1_ne 0 8 (by omega) (by omega) (by omega), op1_ne 0 9 (by omega) (by omega) (by omega),
        op1_ne 0 10 (by omega) (by omega) (by omega), op1_ne 0 11 (by omega) (by omega) (by omega),
        op1_ne 0 12 (by omega) (by omega) (by omega)] at hopCons hopHide hopEq hopNumEq hopAdd hopSub hopMul hopDiv hopMod hopLt hopLe hopGt hopGe ⊢
      have hok : okPerOp = 1 := by
        simp [hokPerOp, hopCons, hopHide, hopEq, hopNumEq, hopAdd, hopSub, hopMul, hopDiv, hopMod,
          hopLt, hopLe, hopGt, hopGe, weightedSum]
      refine ⟨by simp [hisOk, hisOpTag1, hok], ?_⟩
      rw [hresVal]; simp [weightedSumPtr, weightedSum, hopCons, hopHide, hopEq, hopNumEq, hopAdd,
        hopSub, hopMul, hopDiv, hopMod, hopLt, hopLe, hopGt, hopGe, hconsH hopCons]
    simp only [h0, ↓reduceIte]
    by_cases h1 : opHash = VestaFp.ofNat 1
    · subst h1
      simp only [↓reduceIte, op1_ne 1 0 (by omega) (by omega) (by omega),
        op1_ne 1 2 (by omega) (by omega) (by omega), op1_ne 1 3 (by omega) (by omega) (by omega),
        op1_ne 1 4 (by omega) (by omega) (by omega), op1_ne 1 5 (by omega) (by omega) (by omega),
        op1_ne 1 6 (by omega) (by omega) (by omega), op1_ne 1 7 (by omega) (by omega) (by omega),
        op1_ne 1 8 (by omega) (by omega) (by omega), op1_ne 1 9 (by omega) (by omega) (by omega),
        op1_ne 1 10 (by omega) (by omega) (by omega), op1_ne 1 11 (by omega) (by omega) (by omega),
        op1_ne 1 12 (by omega) (by omega) (by omega)] at hopCons hopHide hopEq hopNumEq hopAdd hopSub hopMul hopDiv hopMod hopLt hopLe hopGt hopGe ⊢
      have hok : okPerOp = v1IsNum := by
        simp [hokPerOp, hopCons, hopHide, hopEq, hopNumEq, hopAdd, hopSub, hopMul, hopDiv, hopMod,
          hopLt, hopLe, hopGt, hopGe, weightedSum]
      by_cases hnum : v1.tag = Tag.num
      · simp only [hnum, ↓reduceIte, hisOk, hisOpTag1, hok, hv1IsNum, and_self, sub_self, true_and]
        rw [hresVal]; simp [weightedSumPtr, weightedSum, hopCons, hopHide, hopEq, hopNumEq, hopAdd,
          hopSub, hopMul, hopDiv, hopMod, hopLt, hopLe, hopGt, hopGe, hhideH hopCons]
      · simp [hnum, hisOk, hisOpTag1, hok, hv1IsNum]
    simp only [h1, ↓reduceIte]
    by_cases h2 : opHash = VestaFp.ofNat 2
    · subst h2
      simp only [↓reduceIte, op1_ne 2 0 (by omega) (by omega) (by omega),
        op1_ne 2 1 (by omega) (by omega) (by omega), op1_ne 2 3 (by omega) (by omega) (by omega),
        op1_ne 2 4 (by omega) (by omega) (by omega), op1_ne 2 5 (by omega) (by omega) (by omega),
        op1_ne 2 6 (by omega) (by omega) (by omega), op1_ne 2 7 (by omega) (by omega) (by omega),
        op1_ne 2 8 (by omega) (by omega) (by omega), op1_ne 2 9 (by omega) (by omega) (by omega),
        op1_ne 2 10 (by omega) (by omega) (by omega), op1_ne 2 11 (by omega) (by omega) (by omega),
        op1_ne 2 12 (by omega) (by omega) (by omega)] at hopCons hopHide hopEq hopNumEq hopAdd hopSub hopMul hopDiv hopMod hopLt hopLe hopGt hopGe ⊢
      have hok : okPerOp = 1 := by
        simp [hokPerOp, hopCons, hopHide, hopEq, hopNumEq, hopAdd, hopSub, hopMul, hopDiv, hopMod,
          hopLt, hopLe, hopGt, hopGe, weightedSum]
      have hres : resVal = if ptrsEq = 1 then tPtr else nilPtr := by
        rw [hresVal]; simp [weightedSumPtr, weightedSum, hopCons, hopHide, hopEq, hopNumEq, hopAdd,
          hopSub, hopMul, hopDiv, hopMod, hopLt, hopLe, hopGt, hopGe]
      refine ⟨by simp [hisOk, hisOpTag1, hok], ?_⟩
      rw [hres, hptrsEq, htagsEq, hhashesEq]
      rcases v1 with ⟨t1, h1⟩; rcases v2 with ⟨t2, h2⟩
      by_cases ht : t1 = t2 <;> by_cases hh : h1 = h2 <;> simp [ht, hh]
    simp only [h2, ↓reduceIte]
    by_cases h3 : opHash = VestaFp.ofNat 3
    · subst h3
      simp only [↓reduceIte, op1_ne 3 0 (by omega) (by omega) (by omega),
        op1_ne 3 1 (by omega) (by omega) (by omega), op1_ne 3 2 (by omega) (by omega) (by omega),
        op1_ne 3 4 (by omega) (by omega) (by omega), op1_ne 3 5 (by omega) (by omega) (by omega),
        op1_ne 3 6 (by omega) (by omega) (by omega), op1_ne 3 7 (by omega) (by omega) (by omega),
        op1_ne 3 8 (by omega) (by omega) (by omega), op1_ne 3 9 (by omega) (by omega) (by omega),
        op1_ne 3 10 (by omega) (by omega) (by omega), op1_ne 3 11 (by omega) (by omega) (by omega),
        op1_ne 3 12 (by omega) (by omega) (by omega)] at hopCons hopHide hopEq hopNumEq hopAdd hopSub hopMul hopDiv hopMod hopLt hopLe hopGt hopGe ⊢
      have hok : okPerOp = bothNum + bothU64 := by
        simp [hokPerOp, hopCons, hopHide, hopEq, hopNumEq, hopAdd, hopSub, hopMul, hopDiv, hopMod,
          hopLt, hopLe, hopGt, hopGe, weightedSum]
      have hres : resVal = if hashesEq = 1 then tPtr else nilPtr := by
        rw [hresVal]; simp [weightedSumPtr, weightedSum, hopCons, hopHide, hopEq, hopNumEq, hopAdd,
          hopSub, hopMul, hopDiv, hopMod, hopLt, hopLe, hopGt, hopGe]
      by_cases hty : (v1.tag = Tag.num ∧ v2.tag = Tag.num) ∨ (v1.tag = Tag.u64 ∧ v2.tag = Tag.u64)
      · have hok1 : bothNum + bothU64 = 1 := by
          rcases hty with hn | hu
          · rw [hbothNum_iff.mpr hn, hbothU64_zero.mpr (fun h => hdisjNU ⟨hn.1, hn.2, h.1, h.2⟩), add_zero]
          · rw [hbothNum_zero.mpr (fun h => hdisjNU ⟨h.1, h.2, hu.1, hu.2⟩), hbothU64_iff.mpr hu, zero_add]
        simp only [hty, ↓reduceIte, hisOk, hisOpTag1, hok, hok1, and_self, sub_self, true_and]
        rw [hres, hhashesEq]
        by_cases hh : v1.hash = v2.hash <;> simp [hh]
      · push Not at hty
        have hok0 : bothNum + bothU64 = 0 := by
          rw [hbothNum_zero.mpr (fun h => hty.1 h.1 h.2), hbothU64_zero.mpr (fun h => hty.2 h.1 h.2), add_zero]
        have hnot : ¬ ((v1.tag = Tag.num ∧ v2.tag = Tag.num) ∨ (v1.tag = Tag.u64 ∧ v2.tag = Tag.u64)) := by
          rintro (⟨a, b⟩ | ⟨a, b⟩); exact hty.1 a b; exact hty.2 a b
        simp [hnot, hisOk, hisOpTag1, hok, hok0]
    simp only [h3, ↓reduceIte]
    by_cases h4 : opHash = VestaFp.ofNat 4
    · subst h4
      simp only [↓reduceIte, op1_ne 4 0 (by omega) (by omega) (by omega),
        op1_ne 4 1 (by omega) (by omega) (by omega), op1_ne 4 2 (by omega) (by omega) (by omega),
        op1_ne 4 3 (by omega) (by omega) (by omega), op1_ne 4 5 (by omega) (by omega) (by omega),
        op1_ne 4 6 (by omega) (by omega) (by omega), op1_ne 4 7 (by omega) (by omega) (by omega),
        op1_ne 4 8 (by omega) (by omega) (by omega), op1_ne 4 9 (by omega) (by omega) (by omega),
        op1_ne 4 10 (by omega) (by omega) (by omega), op1_ne 4 11 (by omega) (by omega) (by omega),
        op1_ne 4 12 (by omega) (by omega) (by omega)] at hopCons hopHide hopEq hopNumEq hopAdd hopSub hopMul hopDiv hopMod hopLt hopLe hopGt hopGe ⊢
      have hok : okPerOp = bothNum + bothU64 := by
        simp [hokPerOp, hopCons, hopHide, hopEq, hopNumEq, hopAdd, hopSub, hopMul, hopDiv, hopMod,
          hopLt, hopLe, hopGt, hopGe, weightedSum]
      have hres : resVal = ⟨numOrU64Tag, addHash⟩ := by
        rw [hresVal]; simp [weightedSumPtr, weightedSum, hopCons, hopHide, hopEq, hopNumEq, hopAdd,
          hopSub, hopMul, hopDiv, hopMod, hopLt, hopLe, hopGt, hopGe]
      by_cases hnum : v1.tag = Tag.num ∧ v2.tag = Tag.num
      · have hbn1 := hbothNum_iff.mpr hnum
        have hbu0 := hbothU64_zero.mpr (fun h => hdisjNU ⟨hnum.1, hnum.2, h.1, h.2⟩)
        simp only [hnum, and_self, ↓reduceIte, hisOk, hisOpTag1, hok, hbn1, hbu0, add_zero, sub_self, true_and]
        simp [hres, hnumOrU64Tag, haddHash, hbn1]
      · simp only [hnum, ↓reduceIte]
        have hbn0 := hbothNum_zero.mpr hnum
        by_cases hu64 : v1.tag = Tag.u64 ∧ v2.tag = Tag.u64
        · have hbu1 := hbothU64_iff.mpr hu64
          have hactAdd : activeU64Add = 1 := by
            simp [hactiveU64Add, hopValid1, hu64AddSel, hopAdd, hbu1]
          simp only [hu64, and_self, ↓reduceIte, hisOk, hisOpTag1, hok, hbn0, hbu1, zero_add, sub_self, true_and]
          simp [hres, hnumOrU64Tag, haddHash, hbn0, hu64AddVal hactAdd]
        · have hbu0 := hbothU64_zero.mpr hu64
          simp [hu64, hisOk, hisOpTag1, hok, hbn0, hbu0]
    simp only [h4, ↓reduceIte]
    by_cases h5 : opHash = VestaFp.ofNat 5
    · subst h5
      simp only [↓reduceIte, op1_ne 5 0 (by omega) (by omega) (by omega),
        op1_ne 5 1 (by omega) (by omega) (by omega), op1_ne 5 2 (by omega) (by omega) (by omega),
        op1_ne 5 3 (by omega) (by omega) (by omega), op1_ne 5 4 (by omega) (by omega) (by omega),
        op1_ne 5 6 (by omega) (by omega) (by omega), op1_ne 5 7 (by omega) (by omega) (by omega),
        op1_ne 5 8 (by omega) (by omega) (by omega), op1_ne 5 9 (by omega) (by omega) (by omega),
        op1_ne 5 10 (by omega) (by omega) (by omega), op1_ne 5 11 (by omega) (by omega) (by omega),
        op1_ne 5 12 (by omega) (by omega) (by omega)] at hopCons hopHide hopEq hopNumEq hopAdd hopSub hopMul hopDiv hopMod hopLt hopLe hopGt hopGe ⊢
      have hok : okPerOp = bothNum + bothU64 := by
        simp [hokPerOp, hopCons, hopHide, hopEq, hopNumEq, hopAdd, hopSub, hopMul, hopDiv, hopMod,
          hopLt, hopLe, hopGt, hopGe, weightedSum]
      have hres : resVal = ⟨numOrU64Tag, subHash⟩ := by
        rw [hresVal]; simp [weightedSumPtr, weightedSum, hopCons, hopHide, hopEq, hopNumEq, hopAdd,
          hopSub, hopMul, hopDiv, hopMod, hopLt, hopLe, hopGt, hopGe]
      by_cases hnum : v1.tag = Tag.num ∧ v2.tag = Tag.num
      · have hbn1 := hbothNum_iff.mpr hnum
        have hbu0 := hbothU64_zero.mpr (fun h => hdisjNU ⟨hnum.1, hnum.2, h.1, h.2⟩)
        simp only [hnum, and_self, ↓reduceIte, hisOk, hisOpTag1, hok, hbn1, hbu0, add_zero, sub_self, true_and]
        simp [hres, hnumOrU64Tag, hsubHash, hbn1]
      · simp only [hnum, ↓reduceIte]
        have hbn0 := hbothNum_zero.mpr hnum
        by_cases hu64 : v1.tag = Tag.u64 ∧ v2.tag = Tag.u64
        · have hbu1 := hbothU64_iff.mpr hu64
          have hactSub : activeU64SubCmp = 1 := by
            simp [hactiveU64SubCmp, hopValid1, hsubCmpU64, hisSubCmp, hopSub, hopLt, hopLe, hopGt,
              hopGe, hbu1]
          have hsw : subA = v1.hash ∧ subB = v2.hash := by
            simp [hopLe, hopGt] at hswap; exact hswap
          have ⟨hsubV, _⟩ := hu64SubLt hactSub
          simp only [hu64, and_self, ↓reduceIte, hisOk, hisOpTag1, hok, hbn0, hbu1, zero_add, sub_self, true_and]
          simp [hres, hnumOrU64Tag, hsubHash, hbn0, hsubV, hsw.1, hsw.2]
        · have hbu0 := hbothU64_zero.mpr hu64
          simp [hu64, hisOk, hisOpTag1, hok, hbn0, hbu0]
    simp only [h5, ↓reduceIte]
    by_cases h6 : opHash = VestaFp.ofNat 6
    · subst h6
      simp only [↓reduceIte, op1_ne 6 0 (by omega) (by omega) (by omega),
        op1_ne 6 1 (by omega) (by omega) (by omega), op1_ne 6 2 (by omega) (by omega) (by omega),
        op1_ne 6 3 (by omega) (by omega) (by omega), op1_ne 6 4 (by omega) (by omega) (by omega),
        op1_ne 6 5 (by omega) (by omega) (by omega), op1_ne 6 7 (by omega) (by omega) (by omega),
        op1_ne 6 8 (by omega) (by omega) (by omega), op1_ne 6 9 (by omega) (by omega) (by omega),
        op1_ne 6 10 (by omega) (by omega) (by omega), op1_ne 6 11 (by omega) (by omega) (by omega),
        op1_ne 6 12 (by omega) (by omega) (by omega)] at hopCons hopHide hopEq hopNumEq hopAdd hopSub hopMul hopDiv hopMod hopLt hopLe hopGt hopGe ⊢
      have hok : okPerOp = bothNum + bothU64 := by
        simp [hokPerOp, hopCons, hopHide, hopEq, hopNumEq, hopAdd, hopSub, hopMul, hopDiv, hopMod,
          hopLt, hopLe, hopGt, hopGe, weightedSum]
      have hres : resVal = ⟨numOrU64Tag, mulHash⟩ := by
        rw [hresVal]; simp [weightedSumPtr, weightedSum, hopCons, hopHide, hopEq, hopNumEq, hopAdd,
          hopSub, hopMul, hopDiv, hopMod, hopLt, hopLe, hopGt, hopGe]
      by_cases hnum : v1.tag = Tag.num ∧ v2.tag = Tag.num
      · have hbn1 := hbothNum_iff.mpr hnum
        have hbu0 := hbothU64_zero.mpr (fun h => hdisjNU ⟨hnum.1, hnum.2, h.1, h.2⟩)
        simp only [hnum, and_self, ↓reduceIte, hisOk, hisOpTag1, hok, hbn1, hbu0, add_zero, sub_self, true_and]
        simp [hres, hnumOrU64Tag, hmulHash, hbn1, hnumMulVal]
      · simp only [hnum, ↓reduceIte]
        have hbn0 := hbothNum_zero.mpr hnum
        by_cases hu64 : v1.tag = Tag.u64 ∧ v2.tag = Tag.u64
        · have hbu1 := hbothU64_iff.mpr hu64
          have hactMul : activeU64Mul = 1 := by
            simp [hactiveU64Mul, hopValid1, hu64MulSel, hopMul, hbu1]
          simp only [hu64, and_self, ↓reduceIte, hisOk, hisOpTag1, hok, hbn0, hbu1, zero_add, sub_self, true_and]
          simp [hres, hnumOrU64Tag, hmulHash, hbn0, hu64MulVal hactMul]
        · have hbu0 := hbothU64_zero.mpr hu64
          simp [hu64, hisOk, hisOpTag1, hok, hbn0, hbu0]
    simp only [h6, ↓reduceIte]
    by_cases h7 : opHash = VestaFp.ofNat 7
    · subst h7
      simp only [↓reduceIte, op1_ne 7 0 (by omega) (by omega) (by omega),
        op1_ne 7 1 (by omega) (by omega) (by omega), op1_ne 7 2 (by omega) (by omega) (by omega),
        op1_ne 7 3 (by omega) (by omega) (by omega), op1_ne 7 4 (by omega) (by omega) (by omega),
        op1_ne 7 5 (by omega) (by omega) (by omega), op1_ne 7 6 (by omega) (by omega) (by omega),
        op1_ne 7 8 (by omega) (by omega) (by omega), op1_ne 7 9 (by omega) (by omega) (by omega),
        op1_ne 7 10 (by omega) (by omega) (by omega), op1_ne 7 11 (by omega) (by omega) (by omega),
        op1_ne 7 12 (by omega) (by omega) (by omega)] at hopCons hopHide hopEq hopNumEq hopAdd hopSub hopMul hopDiv hopMod hopLt hopLe hopGt hopGe ⊢
      have hok : okPerOp = bothNumNonZero + bothU64NonZero := by
        simp [hokPerOp, hopCons, hopHide, hopEq, hopNumEq, hopAdd, hopSub, hopMul, hopDiv, hopMod,
          hopLt, hopLe, hopGt, hopGe, weightedSum]
      have hres : resVal = ⟨numOrU64Tag, divHash⟩ := by
        rw [hresVal]; simp [weightedSumPtr, weightedSum, hopCons, hopHide, hopEq, hopNumEq, hopAdd,
          hopSub, hopMul, hopDiv, hopMod, hopLt, hopLe, hopGt, hopGe]
      by_cases hnum : v1.tag = Tag.num ∧ v2.tag = Tag.num ∧ v2.hash ≠ 0
      · have hbn1 := hbothNum_iff.mpr ⟨hnum.1, hnum.2.1⟩
        have hbu0 := hbothU64_zero.mpr (fun h => hdisjNU ⟨hnum.1, hnum.2.1, h.1, h.2⟩)
        have hz0 : v2HashIsZero = 0 := by simp [hv2HashIsZero, hnum.2.2]
        have hbnnz1 : bothNumNonZero = 1 := by simp [hbothNumNonZero, hbn1, hz0]
        have hbunz0 : bothU64NonZero = 0 := by simp [hbothU64NonZero, hbu0]
        have hactDiv : activeNumDiv = 1 := by
          simp [hactiveNumDiv, hopValid1, hnumDivSel, hopDiv, hbnnz1]
        simp only [hnum.1, hnum.2.1, hnum.2.2, ne_eq, not_false_eq_true, and_self, ↓reduceIte,
          hisOk, hisOpTag1, hok, hbnnz1, hbunz0, add_zero, sub_self, true_and]
        simp [hres, hnumOrU64Tag, hdivHash, hbn1, hnumDivQ, hnumDivA, hnumDivB, hactDiv]
      · simp only [hnum, ↓reduceIte]
        have hbnnz0 : bothNumNonZero = 0 := by
          rw [hbothNumNonZero, hv2HashIsZero]
          by_cases h1' : v1.tag = Tag.num ∧ v2.tag = Tag.num
          · have hhz : v2.hash = 0 := by
              by_contra hne; exact hnum ⟨h1'.1, h1'.2, hne⟩
            simp [hhz]
          · simp [hbothNum_zero.mpr h1']
        by_cases hu64 : v1.tag = Tag.u64 ∧ v2.tag = Tag.u64 ∧ v2.hash ≠ 0
        · have hbn0 := hbothNum_zero.mpr (fun h => hdisjNU ⟨h.1, h.2, hu64.1, hu64.2.1⟩)
          have hbu1 := hbothU64_iff.mpr ⟨hu64.1, hu64.2.1⟩
          have hz0 : v2HashIsZero = 0 := by simp [hv2HashIsZero, hu64.2.2]
          have hbunz1 : bothU64NonZero = 1 := by simp [hbothU64NonZero, hbu1, hz0]
          have hactDM : activeU64DivMod = 1 := by
            simp [hactiveU64DivMod, hopValid1, hu64DivModSel, hopDiv, hopMod, hbunz1]
          have ⟨hq, _⟩ := hu64DivRem hactDM
          simp only [hu64.1, hu64.2.1, hu64.2.2, ne_eq, not_false_eq_true, and_self, ↓reduceIte,
            hisOk, hisOpTag1, hok, hbnnz0, hbunz1, zero_add, sub_self, true_and]
          simp [hres, hnumOrU64Tag, hdivHash, hbn0, hq]
        · have hbunz0 : bothU64NonZero = 0 := by
            rw [hbothU64NonZero, hv2HashIsZero]
            by_cases h1' : v1.tag = Tag.u64 ∧ v2.tag = Tag.u64
            · have hhz : v2.hash = 0 := by
                by_contra hne; exact hu64 ⟨h1'.1, h1'.2, hne⟩
              simp [hhz]
            · simp [hbothU64_zero.mpr h1']
          simp [hu64, hisOk, hisOpTag1, hok, hbnnz0, hbunz0]
    simp only [h7, ↓reduceIte]
    by_cases h8 : opHash = VestaFp.ofNat 8
    · subst h8
      simp only [↓reduceIte, op1_ne 8 0 (by omega) (by omega) (by omega),
        op1_ne 8 1 (by omega) (by omega) (by omega), op1_ne 8 2 (by omega) (by omega) (by omega),
        op1_ne 8 3 (by omega) (by omega) (by omega), op1_ne 8 4 (by omega) (by omega) (by omega),
        op1_ne 8 5 (by omega) (by omega) (by omega), op1_ne 8 6 (by omega) (by omega) (by omega),
        op1_ne 8 7 (by omega) (by omega) (by omega), op1_ne 8 9 (by omega) (by omega) (by omega),
        op1_ne 8 10 (by omega) (by omega) (by omega), op1_ne 8 11 (by omega) (by omega) (by omega),
        op1_ne 8 12 (by omega) (by omega) (by omega)] at hopCons hopHide hopEq hopNumEq hopAdd hopSub hopMul hopDiv hopMod hopLt hopLe hopGt hopGe ⊢
      have hok : okPerOp = bothU64NonZero := by
        simp [hokPerOp, hopCons, hopHide, hopEq, hopNumEq, hopAdd, hopSub, hopMul, hopDiv, hopMod,
          hopLt, hopLe, hopGt, hopGe, weightedSum]
      have hres : resVal = ⟨Tag.u64, u64R⟩ := by
        rw [hresVal]; simp [weightedSumPtr, weightedSum, hopCons, hopHide, hopEq, hopNumEq, hopAdd,
          hopSub, hopMul, hopDiv, hopMod, hopLt, hopLe, hopGt, hopGe]
      by_cases hu64 : v1.tag = Tag.u64 ∧ v2.tag = Tag.u64 ∧ v2.hash ≠ 0
      · have hbu1 := hbothU64_iff.mpr ⟨hu64.1, hu64.2.1⟩
        have hz0 : v2HashIsZero = 0 := by simp [hv2HashIsZero, hu64.2.2]
        have hbunz1 : bothU64NonZero = 1 := by simp [hbothU64NonZero, hbu1, hz0]
        have hactDM : activeU64DivMod = 1 := by
          simp [hactiveU64DivMod, hopValid1, hu64DivModSel, hopDiv, hopMod, hbunz1]
        have ⟨_, hr⟩ := hu64DivRem hactDM
        simp only [hu64.1, hu64.2.1, hu64.2.2, ne_eq, not_false_eq_true, and_self, ↓reduceIte,
          hisOk, hisOpTag1, hok, hbunz1, sub_self, true_and]
        simp [hres, hr]
      · have hbunz0 : bothU64NonZero = 0 := by
          rw [hbothU64NonZero, hv2HashIsZero]
          by_cases h1' : v1.tag = Tag.u64 ∧ v2.tag = Tag.u64
          · have hhz : v2.hash = 0 := by
              by_contra hne; exact hu64 ⟨h1'.1, h1'.2, hne⟩
            simp [hhz]
          · simp [hbothU64_zero.mpr h1']
        simp [hu64, hisOk, hisOpTag1, hok, hbunz0]
    simp only [h8, ↓reduceIte]
    by_cases h9 : opHash = VestaFp.ofNat 9
    · subst h9
      simp only [↓reduceIte, op1_ne 9 0 (by omega) (by omega) (by omega),
        op1_ne 9 1 (by omega) (by omega) (by omega), op1_ne 9 2 (by omega) (by omega) (by omega),
        op1_ne 9 3 (by omega) (by omega) (by omega), op1_ne 9 4 (by omega) (by omega) (by omega),
        op1_ne 9 5 (by omega) (by omega) (by omega), op1_ne 9 6 (by omega) (by omega) (by omega),
        op1_ne 9 7 (by omega) (by omega) (by omega), op1_ne 9 8 (by omega) (by omega) (by omega),
        op1_ne 9 10 (by omega) (by omega) (by omega), op1_ne 9 11 (by omega) (by omega) (by omega),
        op1_ne 9 12 (by omega) (by omega) (by omega)] at hopCons hopHide hopEq hopNumEq hopAdd hopSub hopMul hopDiv hopMod hopLt hopLe hopGt hopGe ⊢
      have hok : okPerOp = bothU64 := by
        simp [hokPerOp, hopCons, hopHide, hopEq, hopNumEq, hopAdd, hopSub, hopMul, hopDiv, hopMod,
          hopLt, hopLe, hopGt, hopGe, weightedSum]
      have hres : resVal = if 1 - noBorrow = 1 then tPtr else nilPtr := by
        rw [hresVal]; simp [weightedSumPtr, weightedSum, hopCons, hopHide, hopEq, hopNumEq, hopAdd,
          hopSub, hopMul, hopDiv, hopMod, hopLt, hopLe, hopGt, hopGe]
      by_cases hu64 : v1.tag = Tag.u64 ∧ v2.tag = Tag.u64
      · have hbu1 := hbothU64_iff.mpr hu64
        have hactSub : activeU64SubCmp = 1 := by
          simp [hactiveU64SubCmp, hopValid1, hsubCmpU64, hisSubCmp, hopSub, hopLt, hopLe, hopGt,
            hopGe, hbu1]
        have hsw : subA = v1.hash ∧ subB = v2.hash := by simp [hopLe, hopGt] at hswap; exact hswap
        have ⟨_, hnb⟩ := hu64SubLt hactSub
        simp only [hu64, and_self, ↓reduceIte, hisOk, hisOpTag1, hok, hbu1, sub_self, true_and]
        rw [hres, hnb, hsw.1, hsw.2]
        by_cases hlt : v1.hash.toNat < v2.hash.toNat
        · have hnot : ¬ v2.hash.toNat ≤ v1.hash.toNat := by omega
          simp [hlt, hnot]
        · have hle : v2.hash.toNat ≤ v1.hash.toNat := by omega
          simp [hlt, hle]
      · simp [hu64, hisOk, hisOpTag1, hok, hbothU64_zero.mpr hu64]
    simp only [h9, ↓reduceIte]
    by_cases h10 : opHash = VestaFp.ofNat 10
    · subst h10
      simp only [↓reduceIte, op1_ne 10 0 (by omega) (by omega) (by omega),
        op1_ne 10 1 (by omega) (by omega) (by omega), op1_ne 10 2 (by omega) (by omega) (by omega),
        op1_ne 10 3 (by omega) (by omega) (by omega), op1_ne 10 4 (by omega) (by omega) (by omega),
        op1_ne 10 5 (by omega) (by omega) (by omega), op1_ne 10 6 (by omega) (by omega) (by omega),
        op1_ne 10 7 (by omega) (by omega) (by omega), op1_ne 10 8 (by omega) (by omega) (by omega),
        op1_ne 10 9 (by omega) (by omega) (by omega), op1_ne 10 11 (by omega) (by omega) (by omega),
        op1_ne 10 12 (by omega) (by omega) (by omega)] at hopCons hopHide hopEq hopNumEq hopAdd hopSub hopMul hopDiv hopMod hopLt hopLe hopGt hopGe ⊢
      have hok : okPerOp = bothU64 := by
        simp [hokPerOp, hopCons, hopHide, hopEq, hopNumEq, hopAdd, hopSub, hopMul, hopDiv, hopMod,
          hopLt, hopLe, hopGt, hopGe, weightedSum]
      have hres : resVal = if noBorrow = 1 then tPtr else nilPtr := by
        rw [hresVal]; simp [weightedSumPtr, weightedSum, hopCons, hopHide, hopEq, hopNumEq, hopAdd,
          hopSub, hopMul, hopDiv, hopMod, hopLt, hopLe, hopGt, hopGe]
      by_cases hu64 : v1.tag = Tag.u64 ∧ v2.tag = Tag.u64
      · have hbu1 := hbothU64_iff.mpr hu64
        have hactSub : activeU64SubCmp = 1 := by
          simp [hactiveU64SubCmp, hopValid1, hsubCmpU64, hisSubCmp, hopSub, hopLt, hopLe, hopGt,
            hopGe, hbu1]
        have hsw : subA = v2.hash ∧ subB = v1.hash := by simp [hopLe, hopGt] at hswap; exact hswap
        have ⟨_, hnb⟩ := hu64SubLt hactSub
        simp only [hu64, and_self, ↓reduceIte, hisOk, hisOpTag1, hok, hbu1, sub_self, true_and]
        rw [hres, hnb, hsw.1, hsw.2]
        by_cases hle : v1.hash.toNat ≤ v2.hash.toNat <;> simp [hle]
      · simp [hu64, hisOk, hisOpTag1, hok, hbothU64_zero.mpr hu64]
    simp only [h10, ↓reduceIte]
    by_cases h11 : opHash = VestaFp.ofNat 11
    · subst h11
      simp only [↓reduceIte, op1_ne 11 0 (by omega) (by omega) (by omega),
        op1_ne 11 1 (by omega) (by omega) (by omega), op1_ne 11 2 (by omega) (by omega) (by omega),
        op1_ne 11 3 (by omega) (by omega) (by omega), op1_ne 11 4 (by omega) (by omega) (by omega),
        op1_ne 11 5 (by omega) (by omega) (by omega), op1_ne 11 6 (by omega) (by omega) (by omega),
        op1_ne 11 7 (by omega) (by omega) (by omega), op1_ne 11 8 (by omega) (by omega) (by omega),
        op1_ne 11 9 (by omega) (by omega) (by omega), op1_ne 11 10 (by omega) (by omega) (by omega),
        op1_ne 11 12 (by omega) (by omega) (by omega)] at hopCons hopHide hopEq hopNumEq hopAdd hopSub hopMul hopDiv hopMod hopLt hopLe hopGt hopGe ⊢
      have hok : okPerOp = bothU64 := by
        simp [hokPerOp, hopCons, hopHide, hopEq, hopNumEq, hopAdd, hopSub, hopMul, hopDiv, hopMod,
          hopLt, hopLe, hopGt, hopGe, weightedSum]
      have hres : resVal = if 1 - noBorrow = 1 then tPtr else nilPtr := by
        rw [hresVal]; simp [weightedSumPtr, weightedSum, hopCons, hopHide, hopEq, hopNumEq, hopAdd,
          hopSub, hopMul, hopDiv, hopMod, hopLt, hopLe, hopGt, hopGe]
      by_cases hu64 : v1.tag = Tag.u64 ∧ v2.tag = Tag.u64
      · have hbu1 := hbothU64_iff.mpr hu64
        have hactSub : activeU64SubCmp = 1 := by
          simp [hactiveU64SubCmp, hopValid1, hsubCmpU64, hisSubCmp, hopSub, hopLt, hopLe, hopGt,
            hopGe, hbu1]
        have hsw : subA = v2.hash ∧ subB = v1.hash := by simp [hopLe, hopGt] at hswap; exact hswap
        have ⟨_, hnb⟩ := hu64SubLt hactSub
        simp only [hu64, and_self, ↓reduceIte, hisOk, hisOpTag1, hok, hbu1, sub_self, true_and]
        rw [hres, hnb, hsw.1, hsw.2]
        by_cases hgt : v2.hash.toNat < v1.hash.toNat
        · have hnot : ¬ v1.hash.toNat ≤ v2.hash.toNat := by omega
          simp [hgt, hnot]
        · have hle : v1.hash.toNat ≤ v2.hash.toNat := by omega
          simp [hgt, hle]
      · simp [hu64, hisOk, hisOpTag1, hok, hbothU64_zero.mpr hu64]
    simp only [h11, ↓reduceIte]
    by_cases h12 : opHash = VestaFp.ofNat 12
    · subst h12
      simp only [↓reduceIte, op1_ne 12 0 (by omega) (by omega) (by omega),
        op1_ne 12 1 (by omega) (by omega) (by omega), op1_ne 12 2 (by omega) (by omega) (by omega),
        op1_ne 12 3 (by omega) (by omega) (by omega), op1_ne 12 4 (by omega) (by omega) (by omega),
        op1_ne 12 5 (by omega) (by omega) (by omega), op1_ne 12 6 (by omega) (by omega) (by omega),
        op1_ne 12 7 (by omega) (by omega) (by omega), op1_ne 12 8 (by omega) (by omega) (by omega),
        op1_ne 12 9 (by omega) (by omega) (by omega), op1_ne 12 10 (by omega) (by omega) (by omega),
        op1_ne 12 11 (by omega) (by omega) (by omega)] at hopCons hopHide hopEq hopNumEq hopAdd hopSub hopMul hopDiv hopMod hopLt hopLe hopGt hopGe ⊢
      have hok : okPerOp = bothU64 := by
        simp [hokPerOp, hopCons, hopHide, hopEq, hopNumEq, hopAdd, hopSub, hopMul, hopDiv, hopMod,
          hopLt, hopLe, hopGt, hopGe, weightedSum]
      have hres : resVal = if noBorrow = 1 then tPtr else nilPtr := by
        rw [hresVal]; simp [weightedSumPtr, weightedSum, hopCons, hopHide, hopEq, hopNumEq, hopAdd,
          hopSub, hopMul, hopDiv, hopMod, hopLt, hopLe, hopGt, hopGe]
      by_cases hu64 : v1.tag = Tag.u64 ∧ v2.tag = Tag.u64
      · have hbu1 := hbothU64_iff.mpr hu64
        have hactSub : activeU64SubCmp = 1 := by
          simp [hactiveU64SubCmp, hopValid1, hsubCmpU64, hisSubCmp, hopSub, hopLt, hopLe, hopGt,
            hopGe, hbu1]
        have hsw : subA = v1.hash ∧ subB = v2.hash := by simp [hopLe, hopGt] at hswap; exact hswap
        have ⟨_, hnb⟩ := hu64SubLt hactSub
        simp only [hu64, and_self, ↓reduceIte, hisOk, hisOpTag1, hok, hbu1, sub_self, true_and]
        rw [hres, hnb, hsw.1, hsw.2]
        by_cases hge : v2.hash.toNat ≤ v1.hash.toNat <;> simp [hge]
      · simp [hu64, hisOk, hisOpTag1, hok, hbothU64_zero.mpr hu64]
    · simp only [h12, ↓reduceIte]
      have hok0 : okPerOp = 0 := by
        simp [hokPerOp, hopCons, hopHide, hopEq, hopNumEq, hopAdd, hopSub, hopMul, hopDiv, hopMod,
          hopLt, hopLe, hopGt, hopGe, h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12,
          weightedSum]
      simp [hisOk, hisOpTag1, hok0]

section StepOp2VM

open scoped VMWP

private theorem isBool_opSum5_lin {env : Env VestaFp}
    {x5 x9 x10 x11 x12 s : Lin VestaFp} {h : VestaFp}
    (hs : s.eval env = (x5 + x9 + x10 + x11 + x12).eval env)
    (h5 : x5.eval env = if h = VestaFp.ofNat 5 then 1 else 0)
    (h9 : x9.eval env = if h = VestaFp.ofNat 9 then 1 else 0)
    (h10 : x10.eval env = if h = VestaFp.ofNat 10 then 1 else 0)
    (h11 : x11.eval env = if h = VestaFp.ofNat 11 then 1 else 0)
    (h12 : x12.eval env = if h = VestaFp.ofNat 12 then 1 else 0) :
    IsBool (s.eval env) := by
  rw [hs]; simp only [Lin.eval_add, h5, h9, h10, h11, h12]; exact isBool_opSum5 h

private theorem op2_both_disj {env : Env VestaFp} {v1Tag : Lin VestaFp}
    {v1IsNum v1IsU64 bothNum bothU64 : Lin VestaFp} {a b : VestaFp}
    (hv1n : v1IsNum.eval env = if v1Tag.eval env = Tag.num then 1 else 0)
    (hv1u : v1IsU64.eval env = if v1Tag.eval env = Tag.u64 then 1 else 0)
    (hbn : bothNum.eval env = if v1IsNum.eval env = 1 ∧ a = 1 then 1 else 0)
    (hbu : bothU64.eval env = if v1IsU64.eval env = 1 ∧ b = 1 then 1 else 0) :
    ¬ (bothNum.eval env = 1 ∧ bothU64.eval env = 1) := by
  rintro ⟨hn, hu⟩
  exact tag_num_ne_u64
    ((eq_of_isEqual_ite hv1n (eq_one_of_boolAnd_ite hbn hn).1).symm.trans
     (eq_of_isEqual_ite hv1u (eq_one_of_boolAnd_ite hbu hu).1))

private theorem numDivB_ne_zero_of_op2 {env : Env VestaFp}
    {v2HashIsZero bothNumNonZero numDivSel activeNumDiv numDivB v2Hash : Lin VestaFp}
    {a b c : VestaFp}
    (hv2z : v2HashIsZero.eval env = if v2Hash.eval env = 0 then 1 else 0)
    (hbnz : bothNumNonZero.eval env = if a = 1 ∧ (1 - v2HashIsZero).eval env = 1 then 1 else 0)
    (hnds : numDivSel.eval env = if b = 1 ∧ bothNumNonZero.eval env = 1 then 1 else 0)
    (hand : activeNumDiv.eval env = if c = 1 ∧ numDivSel.eval env = 1 then 1 else 0)
    (hndb : numDivB.eval env = if activeNumDiv.eval env = 1 then v2Hash.eval env else (1 : Lin VestaFp).eval env) :
    numDivB.eval env ≠ 0 := by
  rw [hndb]; simp only [Lin.eval_one]
  split_ifs with h1'
  · intro hv2zero
    have hns := (eq_one_of_boolAnd_ite hand h1').2
    have hbn := (eq_one_of_boolAnd_ite hnds hns).2
    have hnz := (eq_one_of_boolAnd_ite hbnz hbn).2
    have hiz : v2HashIsZero.eval env = 1 := by rw [hv2z]; simp [hv2zero]
    simp only [Lin.eval_sub, Lin.eval_one, hiz, sub_self] at hnz
    exact zero_ne_one hnz
  · exact one_ne_zero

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
  s.isOpTag.wfBelow b n ∧ s.opValid.wfBelow b n ∧
  s.opCons.wfBelow b n ∧ s.opHide.wfBelow b n ∧ s.opEq.wfBelow b n ∧ s.opNumEq.wfBelow b n ∧
  s.opAdd.wfBelow b n ∧ s.opSub.wfBelow b n ∧ s.opMul.wfBelow b n ∧ s.opDiv.wfBelow b n ∧
  s.opMod.wfBelow b n ∧ s.opLt.wfBelow b n ∧ s.opLe.wfBelow b n ∧ s.opGt.wfBelow b n ∧
  s.opGe.wfBelow b n

private def Op2Sels.Eval (env : Env VestaFp) (active : Lin VestaFp) (opPtr : Ptr (Lin VestaFp))
    (s : Op2Sels) : Prop :=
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
  t.v1IsNum.wfBelow b n ∧ t.v2IsNum.wfBelow b n ∧
  t.v1IsU64.wfBelow b n ∧ t.v2IsU64.wfBelow b n ∧
  t.bothNum.wfBelow b n ∧ t.bothU64.wfBelow b n ∧
  t.tagsEq.wfBelow b n ∧ t.hashesEq.wfBelow b n ∧ t.ptrsEq.wfBelow b n ∧
  t.v2HashIsZero.wfBelow b n ∧ t.numOrU64Tag.wfBelow b n ∧ t.consOrHideH.wfBelow b n

private def Op2Tags.Eval (env : Env VestaFp) (v1 v2 : Ptr (Lin VestaFp))
    (s : Op2Sels) (t : Op2Tags) : Prop :=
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
  (s.opCons.eval env = 1 → t.consOrHideH.eval env =
    Lang.hashPair (evalShape (In := Ptr) env v1) (evalShape (In := Ptr) env v2)) ∧
  (s.opCons.eval env = 0 → t.consOrHideH.eval env =
    Lang.poseidonCommHash (v1.hash.eval env) (evalShape (In := Ptr) env v2))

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
  a1.u64AddSel.wfBelow b n ∧ a1.activeU64Add.wfBelow b n ∧
  a1.isSubCmp.wfBelow b n ∧ a1.subCmpU64.wfBelow b n ∧ a1.activeU64SubCmp.wfBelow b n ∧
  a1.subA.wfBelow b n ∧ a1.subB.wfBelow b n ∧ a1.numMulVal.wfBelow b n ∧
  a1.u64MulSel.wfBelow b n ∧ a1.activeU64Mul.wfBelow b n

private def Op2Arith1.Eval (env : Env VestaFp) (v1 v2 : Ptr (Lin VestaFp))
    (s : Op2Sels) (t : Op2Tags) (a1 : Op2Arith1) : Prop :=
  a1.u64AddSel.eval env = (if s.opAdd.eval env = 1 ∧ t.bothU64.eval env = 1 then 1 else 0) ∧
  a1.activeU64Add.eval env = (if s.opValid.eval env = 1 ∧ a1.u64AddSel.eval env = 1 then 1 else 0) ∧
  a1.isSubCmp.eval env =
    s.opSub.eval env + s.opLt.eval env + s.opLe.eval env + s.opGt.eval env + s.opGe.eval env ∧
  a1.subCmpU64.eval env = (if a1.isSubCmp.eval env = 1 ∧ t.bothU64.eval env = 1 then 1 else 0) ∧
  a1.activeU64SubCmp.eval env = (if s.opValid.eval env = 1 ∧ a1.subCmpU64.eval env = 1 then 1 else 0) ∧
  (a1.subA.eval env, a1.subB.eval env) =
    (if s.opLe.eval env + s.opGt.eval env = 1 then (v2.hash.eval env, v1.hash.eval env)
     else (v1.hash.eval env, v2.hash.eval env)) ∧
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
  a2.bothNumNonZero.wfBelow b n ∧ a2.bothU64NonZero.wfBelow b n ∧
  a2.numDivSel.wfBelow b n ∧ a2.activeNumDiv.wfBelow b n ∧
  a2.numDivA.wfBelow b n ∧ a2.numDivB.wfBelow b n ∧ a2.numDivQ.wfBelow b n ∧
  a2.u64DivModSel.wfBelow b n ∧ a2.activeU64DivMod.wfBelow b n ∧
  a2.u64Lo.wfBelow b n ∧ a2.u64Hi.wfBelow b n ∧ a2.noBorrow.wfBelow b n

private def Op2Arith2.Eval (env : Env VestaFp) (v1 v2 : Ptr (Lin VestaFp))
    (s : Op2Sels) (t : Op2Tags) (a1 : Op2Arith1) (a2 : Op2Arith2) : Prop :=
  a2.bothNumNonZero.eval env =
    (if t.bothNum.eval env = 1 ∧ 1 - t.v2HashIsZero.eval env = 1 then 1 else 0) ∧
  a2.bothU64NonZero.eval env =
    (if t.bothU64.eval env = 1 ∧ 1 - t.v2HashIsZero.eval env = 1 then 1 else 0) ∧
  a2.numDivSel.eval env = (if s.opDiv.eval env = 1 ∧ a2.bothNumNonZero.eval env = 1 then 1 else 0) ∧
  a2.activeNumDiv.eval env = (if s.opValid.eval env = 1 ∧ a2.numDivSel.eval env = 1 then 1 else 0) ∧
  a2.numDivA.eval env = a2.activeNumDiv.eval env * v1.hash.eval env ∧
  a2.numDivB.eval env = (if a2.activeNumDiv.eval env = 1 then v2.hash.eval env else 1) ∧
  a2.numDivQ.eval env = a2.numDivA.eval env / a2.numDivB.eval env ∧
  a2.u64DivModSel.eval env =
    (if s.opDiv.eval env + s.opMod.eval env = 1 ∧ a2.bothU64NonZero.eval env = 1 then 1 else 0) ∧
  a2.activeU64DivMod.eval env =
    (if s.opValid.eval env = 1 ∧ a2.u64DivModSel.eval env = 1 then 1 else 0) ∧
  IsBool (a2.noBorrow.eval env) ∧
  (a1.activeU64Add.eval env = 1 →
    a2.u64Lo.eval env = VestaFp.ofNat (((v1.hash.eval env).toNat + (v2.hash.eval env).toNat) % 2 ^ 64)) ∧
  (a1.activeU64SubCmp.eval env = 1 →
    a2.u64Lo.eval env = VestaFp.ofNat (((a1.subA.eval env).toNat + 2 ^ 64 - (a1.subB.eval env).toNat) % 2 ^ 64) ∧
    a2.noBorrow.eval env = if (a1.subB.eval env).toNat ≤ (a1.subA.eval env).toNat then 1 else 0) ∧
  (a1.activeU64Mul.eval env = 1 →
    a2.u64Lo.eval env = VestaFp.ofNat (((v1.hash.eval env).toNat * (v2.hash.eval env).toNat) % 2 ^ 64)) ∧
  (a2.activeU64DivMod.eval env = 1 →
    a2.u64Lo.eval env = VestaFp.ofNat ((v1.hash.eval env).toNat / (v2.hash.eval env).toNat) ∧
    a2.u64Hi.eval env = VestaFp.ofNat ((v1.hash.eval env).toNat % (v2.hash.eval env).toNat))

private def stepOp2Tail (v1 v2 : Ptr (Lin VestaFp))
    (s : Op2Sels) (t : Op2Tags) (a1 : Op2Arith1) (a2 : Op2Arith2) :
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
  let okPerOp ← caseSelect [
    (s.opCons, 1),
    (s.opHide, t.v1IsNum),
    (s.opEq, 1),
    (s.opNumEq, bothNumOrU64),
    (s.opAdd, bothNumOrU64),
    (s.opSub, bothNumOrU64),
    (s.opMul, bothNumOrU64),
    (s.opDiv, divOk),
    (s.opMod, a2.bothU64NonZero),
    (s.opLt, t.bothU64),
    (s.opLe, t.bothU64),
    (s.opGt, t.bothU64),
    (s.opGe, t.bothU64)
  ]
  let isOk ← boolAnd s.isOpTag okPerOp
  let resVal ← caseSelectPtr [
    (s.opCons, consRes),
    (s.opHide, hideRes),
    (s.opEq, eqRes),
    (s.opNumEq, numEqRes),
    (s.opAdd, addRes),
    (s.opSub, subRes),
    (s.opMul, mulRes),
    (s.opDiv, divRes),
    (s.opMod, modRes),
    (s.opLt, ltRes),
    (s.opLe, leRes),
    (s.opGt, gtRes),
    (s.opGe, geRes)
  ]
  pure (resVal, 1 - isOk)

private def stepOp2Arith2 (v1 v2 : Ptr (Lin VestaFp))
    (s : Op2Sels) (t : Op2Tags) (a1 : Op2Arith1) :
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
  let (u64Lo, u64Hi, noBorrow) ← u64ArithPool
    a1.activeU64Add a1.activeU64SubCmp a1.activeU64Mul activeU64DivMod
    v1.hash v2.hash a1.subA a1.subB
  stepOp2Tail v1 v2 s t a1
    ⟨bothNumNonZero, bothU64NonZero, numDivSel, activeNumDiv, numDivA, numDivB, numDivQ,
     u64DivModSel, activeU64DivMod, u64Lo, u64Hi, noBorrow⟩

private def stepOp2Arith1 (v1 v2 : Ptr (Lin VestaFp))
    (s : Op2Sels) (t : Op2Tags) :
    Circuit VestaFp H (Ptr (Lin VestaFp) × Lin VestaFp) := do
  let u64AddSel ← boolAnd s.opAdd t.bothU64
  let activeU64Add ← boolAnd s.opValid u64AddSel
  let isSubCmp ← materialize (s.opSub + s.opLt + s.opLe + s.opGt + s.opGe) "isSubCmp"
  let subCmpU64 ← boolAnd isSubCmp t.bothU64
  let activeU64SubCmp ← boolAnd s.opValid subCmpU64
  let swapAB := s.opLe + s.opGt
  let (subA, subB) ← condSwap swapAB v1.hash v2.hash
  let numMulVal ← mul v1.hash v2.hash
  let u64MulSel ← boolAnd s.opMul t.bothU64
  let activeU64Mul ← boolAnd s.opValid u64MulSel
  stepOp2Arith2 v1 v2 s t
    ⟨u64AddSel, activeU64Add, isSubCmp, subCmpU64, activeU64SubCmp,
     subA, subB, numMulVal, u64MulSel, activeU64Mul⟩

private def stepOp2Tags (v1 v2 : Ptr (Lin VestaFp)) (s : Op2Sels) :
    Circuit VestaFp H (Ptr (Lin VestaFp) × Lin VestaFp) := do
  let v1IsNum ← isEqual v1.tag (.const Tag.num)
  let v2IsNum ← isEqual v2.tag (.const Tag.num)
  let v1IsU64 ← isEqual v1.tag (.const Tag.u64)
  let v2IsU64 ← isEqual v2.tag (.const Tag.u64)
  let bothNum ← boolAnd v1IsNum v2IsNum
  let bothU64 ← boolAnd v1IsU64 v2IsU64
  let tagsEq ← isEqual v1.tag v2.tag
  let hashesEq ← isEqual v1.hash v2.hash
  let ptrsEq ← boolAnd tagsEq hashesEq
  let v2HashIsZero ← isZero v2.hash
  let numOrU64Tag ← select bothNum (.const Tag.num) (.const Tag.u64)
  let consOrHideH ← condOp2Poseidon Lang.poseidonT5Params s.opCons v1 v2
  stepOp2Arith1 v1 v2 s
    ⟨v1IsNum, v2IsNum, v1IsU64, v2IsU64, bothNum, bothU64,
     tagsEq, hashesEq, ptrsEq, v2HashIsZero, numOrU64Tag, consOrHideH⟩

private theorem stepOp2_eq_split (active : Lin VestaFp) (opPtr v1 v2 : Ptr (Lin VestaFp)) :
    stepOp2 (H := H) active opPtr v1 v2 = scope "stepOp2" (do
      let isOpTag ← isEqual opPtr.tag (.const Tag.op)
      let opValid ← boolAnd active isOpTag
      let opCons  ← isEqual opPtr.hash (.const (VestaFp.ofNat 0))
      let opHide  ← isEqual opPtr.hash (.const (VestaFp.ofNat 1))
      let opEq    ← isEqual opPtr.hash (.const (VestaFp.ofNat 2))
      let opNumEq ← isEqual opPtr.hash (.const (VestaFp.ofNat 3))
      let opAdd   ← isEqual opPtr.hash (.const (VestaFp.ofNat 4))
      let opSub   ← isEqual opPtr.hash (.const (VestaFp.ofNat 5))
      let opMul   ← isEqual opPtr.hash (.const (VestaFp.ofNat 6))
      let opDiv   ← isEqual opPtr.hash (.const (VestaFp.ofNat 7))
      let opMod   ← isEqual opPtr.hash (.const (VestaFp.ofNat 8))
      let opLt    ← isEqual opPtr.hash (.const (VestaFp.ofNat 9))
      let opLe    ← isEqual opPtr.hash (.const (VestaFp.ofNat 10))
      let opGt    ← isEqual opPtr.hash (.const (VestaFp.ofNat 11))
      let opGe    ← isEqual opPtr.hash (.const (VestaFp.ofNat 12))
      stepOp2Tags v1 v2
        ⟨isOpTag, opValid, opCons, opHide, opEq, opNumEq, opAdd, opSub, opMul,
         opDiv, opMod, opLt, opLe, opGt, opGe⟩) := rfl

private theorem u64ArithPool_pre_of_op2 {env : Env VestaFp} {active : Lin VestaFp}
    {opPtr v1 v2 : Ptr (Lin VestaFp)} {s : Op2Sels} {t : Op2Tags} {a1 : Op2Arith1}
    {bothU64NonZero u64DivModSel activeU64DivMod : Lin VestaFp}
    (hpre : stepOp2PtrPre
      (active.eval env, evalShape (In := Ptr) env opPtr, evalShape (In := Ptr) env v1,
       evalShape (In := Ptr) env v2))
    (hs : s.Eval env active opPtr) (ht : t.Eval env v1 v2 s) (ha1 : a1.Eval env v1 v2 s t)
    (hbothU64NonZero : bothU64NonZero.eval env =
      if t.bothU64.eval env = 1 ∧ (1 - t.v2HashIsZero).eval env = 1 then 1 else 0)
    (hu64DivModSel : u64DivModSel.eval env =
      if (s.opDiv + s.opMod).eval env = 1 ∧ bothU64NonZero.eval env = 1 then 1 else 0)
    (hactiveU64DivMod : activeU64DivMod.eval env =
      if s.opValid.eval env = 1 ∧ u64DivModSel.eval env = 1 then 1 else 0) :
    (u64ArithPoolSpec (F := VestaFp) (H := H)).pre
      ((a1.activeU64Add.eval env, a1.activeU64SubCmp.eval env, a1.activeU64Mul.eval env,
        activeU64DivMod.eval env),
       (v1.hash.eval env, v2.hash.eval env, a1.subA.eval env, a1.subB.eval env)) := by
  obtain ⟨_, hopValid, _, _, _, _, hopAdd, hopSub, hopMul, hopDiv, hopMod,
    hopLt, hopLe, hopGt, hopGe⟩ := hs
  obtain ⟨_, _, hv1IsU64, hv2IsU64, _, hbothU64, _, _, _, hv2HashIsZero, _, _, _⟩ := ht
  obtain ⟨hu64AddSel, hactiveU64Add, hisSubCmp, hsubCmpU64, hactiveU64SubCmp, hsubAB,
    _, hu64MulSel, hactiveU64Mul⟩ := ha1
  simp only [Lin.eval_sub, Lin.eval_one, Lin.eval_add] at hbothU64NonZero hu64DivModSel
  have hu64_bounds_of_active : ∀ (sel : VestaFp),
      (sel = 1 → active.eval env = 1 ∧ t.bothU64.eval env = 1) →
      sel = 1 → FieldModel.toNat (v1.hash.eval env) < 2 ^ 64 ∧ FieldModel.toNat (v2.hash.eval env) < 2 ^ 64 := by
    intro sel himp hs'
    have ⟨ha1', hbu1⟩ := himp hs'
    have ⟨h1u, h2u⟩ := eq_one_of_boolAnd_ite hbothU64 hbu1
    exact ⟨(hpre.2 ha1').1 (eq_of_isEqual_ite hv1IsU64 h1u),
      (hpre.2 ha1').2 (eq_of_isEqual_ite hv2IsU64 h2u)⟩
  have hA_op : a1.activeU64Add.eval env = 1 → opPtr.hash.eval env = VestaFp.ofNat 4 := fun h1 =>
    eq_of_isEqual_ite hopAdd (eq_one_of_boolAnd_ite hu64AddSel (eq_one_of_boolAnd_ite hactiveU64Add h1).2).1
  have hM_op : a1.activeU64Mul.eval env = 1 → opPtr.hash.eval env = VestaFp.ofNat 6 := fun h1 =>
    eq_of_isEqual_ite hopMul (eq_one_of_boolAnd_ite hu64MulSel (eq_one_of_boolAnd_ite hactiveU64Mul h1).2).1
  have hS_op : a1.activeU64SubCmp.eval env = 1 →
      opPtr.hash.eval env = VestaFp.ofNat 5 ∨ opPtr.hash.eval env = VestaFp.ofNat 9 ∨
      opPtr.hash.eval env = VestaFp.ofNat 10 ∨ opPtr.hash.eval env = VestaFp.ofNat 11 ∨
      opPtr.hash.eval env = VestaFp.ofNat 12 := by
    intro h1
    have hsc := (eq_one_of_boolAnd_ite hsubCmpU64 (eq_one_of_boolAnd_ite hactiveU64SubCmp h1).2).1
    rw [hisSubCmp, hopSub, hopLt, hopLe, hopGt, hopGe] at hsc
    by_cases h5 : opPtr.hash.eval env = VestaFp.ofNat 5; · exact Or.inl h5
    by_cases h9 : opPtr.hash.eval env = VestaFp.ofNat 9; · exact Or.inr (Or.inl h9)
    by_cases h10 : opPtr.hash.eval env = VestaFp.ofNat 10; · exact Or.inr (Or.inr (Or.inl h10))
    by_cases h11 : opPtr.hash.eval env = VestaFp.ofNat 11; · exact Or.inr (Or.inr (Or.inr (Or.inl h11)))
    by_cases h12 : opPtr.hash.eval env = VestaFp.ofNat 12; · exact Or.inr (Or.inr (Or.inr (Or.inr h12)))
    simp [h5, h9, h10, h11, h12] at hsc
  have hD_op : activeU64DivMod.eval env = 1 →
      opPtr.hash.eval env = VestaFp.ofNat 7 ∨ opPtr.hash.eval env = VestaFp.ofNat 8 := by
    intro h1
    have hdm := (eq_one_of_boolAnd_ite hu64DivModSel (eq_one_of_boolAnd_ite hactiveU64DivMod h1).2).1
    rw [hopDiv, hopMod] at hdm
    by_cases h7 : opPtr.hash.eval env = VestaFp.ofNat 7; · exact Or.inl h7
    by_cases h8 : opPtr.hash.eval env = VestaFp.ofNat 8; · exact Or.inr h8
    simp [h7, h8] at hdm
  refine ⟨by rw [hactiveU64Add]; split_ifs <;> simp [IsBool],
    by rw [hactiveU64SubCmp]; split_ifs <;> simp [IsBool],
    by rw [hactiveU64Mul]; split_ifs <;> simp [IsBool],
    by rw [hactiveU64DivMod]; split_ifs <;> simp [IsBool],
    fun ⟨hA, hS⟩ => by
      have h4 := hA_op hA
      rcases hS_op hS with h | h | h | h | h <;> exact op1_ne 4 _ (by omega) (by omega) (by omega) (h4.symm.trans h),
    fun ⟨hA, hM⟩ => op1_ne 4 6 (by omega) (by omega) (by omega) ((hA_op hA).symm.trans (hM_op hM)),
    fun ⟨hA, hD⟩ => by
      have h4 := hA_op hA
      rcases hD_op hD with h | h <;> exact op1_ne 4 _ (by omega) (by omega) (by omega) (h4.symm.trans h),
    fun ⟨hS, hM⟩ => by
      have h6 := hM_op hM
      rcases hS_op hS with h | h | h | h | h <;> exact op1_ne 6 _ (by omega) (by omega) (by omega) (h6.symm.trans h),
    fun ⟨hS, hD⟩ => by
      rcases hD_op hD with h7 | h8
      · rcases hS_op hS with h | h | h | h | h <;> exact op1_ne 7 _ (by omega) (by omega) (by omega) (h7.symm.trans h)
      · rcases hS_op hS with h | h | h | h | h <;> exact op1_ne 8 _ (by omega) (by omega) (by omega) (h8.symm.trans h),
    fun ⟨hM, hD⟩ => by
      have h6 := hM_op hM
      rcases hD_op hD with h | h <;> exact op1_ne 6 _ (by omega) (by omega) (by omega) (h6.symm.trans h),
    hu64_bounds_of_active _ (fun h1' => by
      have ⟨hv, hs'⟩ := eq_one_of_boolAnd_ite hactiveU64Add h1'
      exact ⟨(eq_one_of_boolAnd_ite hopValid hv).1, (eq_one_of_boolAnd_ite hu64AddSel hs').2⟩),
    fun h1' => by
      have ⟨hv1, hv2⟩ := hu64_bounds_of_active (a1.activeU64SubCmp.eval env) (fun h' => by
        have ⟨hv, hs'⟩ := eq_one_of_boolAnd_ite hactiveU64SubCmp h'
        exact ⟨(eq_one_of_boolAnd_ite hopValid hv).1, (eq_one_of_boolAnd_ite hsubCmpU64 hs').2⟩) h1'
      split_ifs at hsubAB with hsw
      · have ha : a1.subA.eval env = v2.hash.eval env := congrArg Prod.fst hsubAB
        have hb : a1.subB.eval env = v1.hash.eval env := congrArg Prod.snd hsubAB
        rw [ha, hb]; exact ⟨hv2, hv1⟩
      · have ha : a1.subA.eval env = v1.hash.eval env := congrArg Prod.fst hsubAB
        have hb : a1.subB.eval env = v2.hash.eval env := congrArg Prod.snd hsubAB
        rw [ha, hb]; exact ⟨hv1, hv2⟩,
    hu64_bounds_of_active _ (fun h1' => by
      have ⟨hv, hs'⟩ := eq_one_of_boolAnd_ite hactiveU64Mul h1'
      exact ⟨(eq_one_of_boolAnd_ite hopValid hv).1, (eq_one_of_boolAnd_ite hu64MulSel hs').2⟩),
    fun h1' => by
      have ⟨hv, hs'⟩ := eq_one_of_boolAnd_ite hactiveU64DivMod h1'
      have hnz := (eq_one_of_boolAnd_ite hu64DivModSel hs').2
      have ⟨hbu1, hz1⟩ := eq_one_of_boolAnd_ite hbothU64NonZero hnz
      have ⟨hv1, hv2⟩ := hu64_bounds_of_active (activeU64DivMod.eval env)
        (fun _ => ⟨(eq_one_of_boolAnd_ite hopValid hv).1, hbu1⟩) h1'
      have hv2ne : v2.hash.eval env ≠ 0 := by
        intro hz
        have hiz : t.v2HashIsZero.eval env = 1 := by rw [hv2HashIsZero]; simp [hz]
        rw [hiz, sub_self] at hz1
        exact zero_ne_one hz1
      exact ⟨hv1, toNat_pos_of_ne_zero _ hv2ne, hv2⟩⟩

private theorem stepOp2Tail_vmTriple (active : Lin VestaFp)
    (opPtr v1 v2 : Ptr (Lin VestaFp))
    (s : Op2Sels) (t : Op2Tags) (a1 : Op2Arith1) (a2 : Op2Arith2)
    (post : (Ptr (Lin VestaFp) × Lin VestaFp) → VMMode H → Nat → Prop)
    (eposts : Std.WP.EStackEnd) :
    Std.WP.Triple (stepOp2Tail (H := H) v1 v2 s t a1 a2)
      (fun mode n =>
        (match mode with
          | .sound env _ | .complete _ env =>
              s.Eval env active opPtr ∧ t.Eval env v1 v2 s ∧
              a1.Eval env v1 v2 s t ∧ a2.Eval env v1 v2 s t a1
          | .causal b' =>
              AllWires.all (T := Ptr) (Lin.wfBelow b' n) v1 ∧
              AllWires.all (T := Ptr) (Lin.wfBelow b' n) v2 ∧
              s.Wf b' n ∧ t.Wf b' n ∧ a1.Wf b' n ∧ a2.Wf b' n) ∧
        ∀ out k, n ≤ k →
          (match mode with
            | .sound env _ | .complete _ env =>
                stepOp2PtrPost
                  (active.eval env, evalShape (In := Ptr) env opPtr,
                   evalShape (In := Ptr) env v1, evalShape (In := Ptr) env v2)
                  (evalShape (In := Both Ptr Single) env out)
            | .causal b' =>
                AllWires.all (T := Both Ptr Single) (Lin.wfBelow b' k) out) →
          post out mode k)
      post eposts := by
  unfold stepOp2Tail
  sym =>
    vcgen
    all_goals tactic =>
      split_vmmode
      all_goals
        first
        | done
        | exact ⟨trivial, trivial⟩
        | (have hA := (by assumption :
             ((Lin.wfBelow _ _ v1.tag ∧ Lin.wfBelow _ _ v1.hash) ∧
              (Lin.wfBelow _ _ v2.tag ∧ Lin.wfBelow _ _ v2.hash) ∧
              s.Wf _ _ ∧ t.Wf _ _ ∧ a1.Wf _ _ ∧ a2.Wf _ _) ∧ _)
           obtain ⟨hWf, hcont⟩ := hA
           dsimp only [Op2Sels.Wf, Op2Tags.Wf, Op2Arith1.Wf, Op2Arith2.Wf] at hWf
           try dsimp only [bothNumOrU64, consRes, hideRes, eqRes, numEqRes] at *
           try dsimp only [addRes, subRes, ltRes, leRes, gtRes, geRes, mulRes, divOk, divRes, modRes] at *
           destruct_wf
           first
           | (intro q hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
              rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
                refine ⟨?_, ?_⟩ <;>
                first
                | solve_wfBelow_atom
                | exact allWires_boolPtrLin_wfBelow (by solve_wfBelow_atom))
           | solve_wfBelow_atom
           | (apply hcont _ _ (by omega); solve_wfBelow_atom))
        | (have hA := (by assumption :
             (s.Eval _ active opPtr ∧ t.Eval _ v1 v2 s ∧ a1.Eval _ v1 v2 s t ∧ a2.Eval _ v1 v2 s t a1) ∧ _)
           obtain ⟨⟨hs, ht, ha1, ha2⟩, hcont⟩ := hA
           obtain ⟨hisOpTag, hopValid, hopCons, hopHide, hopEq, hopNumEq, hopAdd, hopSub, hopMul,
             hopDiv, hopMod, hopLt, hopLe, hopGt, hopGe⟩ := hs
           obtain ⟨hv1IsNum, hv2IsNum, hv1IsU64, hv2IsU64, hbothNum, hbothU64, htagsEq, hhashesEq,
             hptrsEq, hv2HashIsZero, hnumOrU64Tag, hconsH, hhideH⟩ := ht
           obtain ⟨hu64AddSel, hactiveU64Add, hisSubCmp, hsubCmpU64, hactiveU64SubCmp, hsubAB,
             hnumMulVal, hu64MulSel, hactiveU64Mul⟩ := ha1
           obtain ⟨hbothNumNonZero, hbothU64NonZero, hnumDivSel, hactiveNumDiv, hnumDivA, hnumDivB,
             hnumDivQ, hu64DivModSel, hactiveU64DivMod, hnoBorrowB, hu64AddVal, hu64SubLt,
             hu64MulVal, hu64DivRem⟩ := ha2
           have hisOpTagB := isBool_of_eq_ite hisOpTag
           have hv1IsNumB := isBool_of_eq_ite hv1IsNum
           have hbothNumB := isBool_of_eq_ite hbothNum
           have hbothU64B := isBool_of_eq_ite hbothU64
           have hbothDisj := op2_both_disj hv1IsNum hv1IsU64 hbothNum hbothU64
           have hbothNU_B := isBool_add_of_disjoint hbothNumB hbothU64B hbothDisj
           have hbothNumNZ_B := isBool_of_eq_ite hbothNumNonZero
           have hbothU64NZ_B := isBool_of_eq_ite hbothU64NonZero
           have hdivOk_B := isBool_add_of_disjoint hbothNumNZ_B hbothU64NZ_B (fun ⟨h1', h2'⟩ =>
             hbothDisj ⟨(eq_one_of_boolAnd_ite hbothNumNonZero h1').1,
               (eq_one_of_boolAnd_ite hbothU64NonZero h2').1⟩)
           first
           | exact hbothNumB
           | ((first | refine ⟨hisOpTagB, ?_⟩ | refine ⟨⟨hisOpTagB, ?_⟩, trivial⟩)
              rw [(by assumption : Lin.eval _ okPerOp = weightedSum _)]
              simp only [List.map_cons, List.map_nil, bothNumOrU64, divOk, Lin.eval_add,
                Lin.eval_one, hopCons, hopHide, hopEq, hopNumEq, hopAdd, hopSub, hopMul,
                hopDiv, hopMod, hopLt, hopLe, hopGt, hopGe]
              exact isBool_weightedSum_op2 _ _ _ _ _ _ _ _ _ _ _ _ _ _
                IsBool.one hv1IsNumB IsBool.one hbothNU_B hbothNU_B hbothNU_B hbothNU_B
                hdivOk_B hbothU64NZ_B hbothU64B hbothU64B hbothU64B hbothU64B)
           | (have haddHash := (by assumption : Lin.eval _ addHash = _)
              have hsubHash := (by assumption : Lin.eval _ subHash = _)
              have hmulHash := (by assumption : Lin.eval _ mulHash = _)
              have hdivHash := (by assumption : Lin.eval _ divHash = _)
              have hok := (by assumption : Lin.eval _ okPerOp = weightedSum _)
              have hisOk := (by assumption : Lin.eval _ isOk = _)
              have hresVal := (by assumption : evalShape (In := Ptr) _ resVal = weightedSumPtr _)
              have hisOkB := isBool_of_eq_ite hisOk
              have hptrsEqB := isBool_of_eq_ite hptrsEq
              have hhashesEqB := isBool_of_eq_ite hhashesEq
              simp only [Lin.eval_add] at haddHash
              simp only [Lin.eval_sub] at hsubHash
              simp only [List.map_cons, List.map_nil, bothNumOrU64, divOk, Lin.eval_add,
                Lin.eval_one] at hok
              simp only [List.map_cons, List.map_nil, consRes, hideRes, eqRes, numEqRes, addRes,
                subRes, ltRes, leRes, gtRes, geRes, mulRes, divRes, modRes,
                eval_boolPtrLin_fields hptrsEqB, eval_boolPtrLin_fields hhashesEqB,
                eval_boolPtrLin_fields (isBool_one_sub_lin hnoBorrowB),
                eval_boolPtrLin_fields hnoBorrowB,
                Lin.eval_sub, Lin.eval_one, evalShape_ptr, Lin.eval_const] at hresVal
              apply hcont _ _ (by omega)
              simpa [evalShape_both, evalShape_single, Lin.eval_sub, Lin.eval_one] using
                stepOp2Ptr_post_aux (active.eval _) (evalShape (In := Ptr) _ opPtr)
                  (evalShape (In := Ptr) _ v1) (evalShape (In := Ptr) _ v2)
                  (s.isOpTag.eval _) (s.opValid.eval _) (s.opCons.eval _) (s.opHide.eval _)
                  (s.opEq.eval _) (s.opNumEq.eval _) (s.opAdd.eval _) (s.opSub.eval _)
                  (s.opMul.eval _) (s.opDiv.eval _) (s.opMod.eval _) (s.opLt.eval _)
                  (s.opLe.eval _) (s.opGt.eval _) (s.opGe.eval _)
                  (t.v1IsNum.eval _) (t.v2IsNum.eval _) (t.v1IsU64.eval _) (t.v2IsU64.eval _)
                  (t.bothNum.eval _) (t.bothU64.eval _) (t.tagsEq.eval _) (t.hashesEq.eval _)
                  (t.ptrsEq.eval _) (t.v2HashIsZero.eval _) (t.numOrU64Tag.eval _)
                  (t.consOrHideH.eval _) (t.consOrHideH.eval _)
                  (a1.u64AddSel.eval _) (a1.activeU64Add.eval _) (a2.u64Lo.eval _) (addHash.eval _)
                  (a1.isSubCmp.eval _) (a1.subCmpU64.eval _) (a1.activeU64SubCmp.eval _)
                  (a1.subA.eval _) (a1.subB.eval _) (a2.u64Lo.eval _) (a2.noBorrow.eval _) (subHash.eval _)
                  (a1.numMulVal.eval _) (a1.u64MulSel.eval _) (a1.activeU64Mul.eval _)
                  (a2.u64Lo.eval _) (mulHash.eval _)
                  (a2.bothNumNonZero.eval _) (a2.bothU64NonZero.eval _) (a2.numDivSel.eval _)
                  (a2.activeNumDiv.eval _) (a2.numDivA.eval _) (a2.numDivB.eval _) (a2.numDivQ.eval _)
                  (a2.u64DivModSel.eval _) (a2.activeU64DivMod.eval _) (a2.u64Lo.eval _) (a2.u64Hi.eval _)
                  (divHash.eval _) (okPerOp.eval _) (isOk.eval _) (evalShape (In := Ptr) _ resVal)
                  hisOpTag hopValid hopCons hopHide hopEq hopNumEq hopAdd hopSub hopMul hopDiv hopMod
                  hopLt hopLe hopGt hopGe hv1IsNum hv2IsNum hv1IsU64 hv2IsU64 hbothNum hbothU64
                  htagsEq hhashesEq hptrsEq hv2HashIsZero hnumOrU64Tag hconsH hhideH
                  hu64AddSel hactiveU64Add hu64AddVal haddHash hisSubCmp hsubCmpU64 hactiveU64SubCmp
                  hsubAB hu64SubLt hsubHash hnumMulVal hu64MulSel hactiveU64Mul hu64MulVal hmulHash
                  hbothNumNonZero hbothU64NonZero hnumDivSel hactiveNumDiv hnumDivA hnumDivB hnumDivQ
                  hu64DivModSel hactiveU64DivMod hu64DivRem hdivHash hok hisOk hresVal hisOkB))

private theorem stepOp2Arith2_vmTriple (active : Lin VestaFp)
    (opPtr v1 v2 : Ptr (Lin VestaFp))
    (s : Op2Sels) (t : Op2Tags) (a1 : Op2Arith1)
    (post : (Ptr (Lin VestaFp) × Lin VestaFp) → VMMode H → Nat → Prop)
    (eposts : Std.WP.EStackEnd) :
    Std.WP.Triple (stepOp2Arith2 (H := H) v1 v2 s t a1)
      (fun mode n =>
        (match mode with
          | .sound env _ | .complete _ env =>
              stepOp2PtrPre
                (active.eval env, evalShape (In := Ptr) env opPtr,
                 evalShape (In := Ptr) env v1, evalShape (In := Ptr) env v2) ∧
              s.Eval env active opPtr ∧ t.Eval env v1 v2 s ∧ a1.Eval env v1 v2 s t
          | .causal b' =>
              AllWires.all (T := Ptr) (Lin.wfBelow b' n) v1 ∧
              AllWires.all (T := Ptr) (Lin.wfBelow b' n) v2 ∧
              s.Wf b' n ∧ t.Wf b' n ∧ a1.Wf b' n) ∧
        ∀ out k, n ≤ k →
          (match mode with
            | .sound env _ | .complete _ env =>
                stepOp2PtrPost
                  (active.eval env, evalShape (In := Ptr) env opPtr,
                   evalShape (In := Ptr) env v1, evalShape (In := Ptr) env v2)
                  (evalShape (In := Both Ptr Single) env out)
            | .causal b' =>
                AllWires.all (T := Both Ptr Single) (Lin.wfBelow b' k) out) →
          post out mode k)
      post eposts := by
  unfold stepOp2Arith2
  sym =>
    vcgen [stepOp2Tail_vmTriple active opPtr v1 v2 s t a1]
    all_goals tactic =>
      split_vmmode
      all_goals
        first
        | done
        | (have hA := (by assumption : _ ∧ ∀ out k, _ → _ → post out _ k)
           apply hA.2 _ _ (by omega); assumption)
        | (have hA := (by assumption :
             ((Lin.wfBelow _ _ v1.tag ∧ Lin.wfBelow _ _ v1.hash) ∧
              (Lin.wfBelow _ _ v2.tag ∧ Lin.wfBelow _ _ v2.hash) ∧
              s.Wf _ _ ∧ t.Wf _ _ ∧ a1.Wf _ _) ∧ _)
           obtain ⟨hWf, _⟩ := hA
           dsimp only [Op2Sels.Wf, Op2Tags.Wf, Op2Arith1.Wf] at hWf
           try dsimp only [v2HashNonZero, Op2Arith2.Wf] at *
           destruct_wf
           solve_wfBelow_atom)
        | (dsimp only [v2HashNonZero] at *
           have hA := (by assumption :
             (stepOp2PtrPre _ ∧ s.Eval _ active opPtr ∧ t.Eval _ v1 v2 s ∧ a1.Eval _ v1 v2 s t) ∧ _)
           obtain ⟨⟨hpre, hs, ht, ha1⟩, _⟩ := hA
           have hopValidB := isBool_of_eq_ite hs.2.1
           have hopDivB := isBool_of_eq_ite hs.2.2.2.2.2.2.2.2.2.1
           have hopDivModB := isBool_opSum2_lin (by omega) (by omega) (by omega)
             hs.2.2.2.2.2.2.2.2.2.1 hs.2.2.2.2.2.2.2.2.2.2.1
           have hbothNumB := isBool_of_eq_ite ht.2.2.2.2.1
           have hbothU64B := isBool_of_eq_ite ht.2.2.2.2.2.1
           have hv2NZ_B := isBool_one_sub_lin (isBool_of_eq_ite ht.2.2.2.2.2.2.2.2.2.1)
           first
           | exact ⟨hbothNumB, hv2NZ_B⟩
           | exact ⟨⟨hbothNumB, hv2NZ_B⟩, trivial⟩
           | exact ⟨hbothU64B, hv2NZ_B⟩
           | exact ⟨⟨hbothU64B, hv2NZ_B⟩, trivial⟩
           | (have hB := isBool_of_eq_ite (by assumption : Lin.eval _ bothNumNonZero = _)
              first | exact ⟨hopDivB, hB⟩ | exact ⟨⟨hopDivB, hB⟩, trivial⟩)
           | (have hB := isBool_of_eq_ite (by assumption : Lin.eval _ numDivSel = _)
              first | exact ⟨hopValidB, hB⟩ | exact ⟨⟨hopValidB, hB⟩, trivial⟩)
           | (have hB := isBool_of_eq_ite (by assumption : Lin.eval _ activeNumDiv = _)
              exact hB)
           | (have hBNe := numDivB_ne_zero_of_op2 ht.2.2.2.2.2.2.2.2.2.1
                (by assumption : Lin.eval _ bothNumNonZero = _)
                (by assumption : Lin.eval _ numDivSel = _)
                (by assumption : Lin.eval _ activeNumDiv = _)
                (by assumption : Lin.eval _ numDivB = _)
              first | exact hBNe | exact ⟨hBNe, trivial⟩)
           | (have hB := isBool_of_eq_ite (by assumption : Lin.eval _ bothU64NonZero = _)
              first | exact ⟨hopDivModB, hB⟩ | exact ⟨⟨hopDivModB, hB⟩, trivial⟩)
           | (have hB := isBool_of_eq_ite (by assumption : Lin.eval _ u64DivModSel = _)
              first | exact ⟨hopValidB, hB⟩ | exact ⟨⟨hopValidB, hB⟩, trivial⟩)
           | (have hP := u64ArithPool_pre_of_op2 (H := H) hpre hs ht ha1
                (by assumption : Lin.eval _ bothU64NonZero = _)
                (by assumption : Lin.eval _ u64DivModSel = _)
                (by assumption : Lin.eval _ activeU64DivMod = _)
              first | exact hP | exact ⟨hP, trivial⟩)
           | (have hPool := (by assumption : (u64ArithPoolSpec (F := VestaFp) (H := H)).post _ _)
              simp only [u64ArithPoolSpec, vestaFp_toNat_eq] at hPool
              obtain ⟨hnoBorrowB, hu64AddVal, hu64SubLt, hu64MulVal, hu64DivRem⟩ := hPool
              exact ⟨hs, ht, ha1,
                ⟨by have h := (by assumption : Lin.eval _ bothNumNonZero = _)
                    rw [Lin.eval_sub, Lin.eval_one] at h; exact h,
                 by have h := (by assumption : Lin.eval _ bothU64NonZero = _)
                    rw [Lin.eval_sub, Lin.eval_one] at h; exact h,
                 (by assumption : Lin.eval _ numDivSel = _),
                 (by assumption : Lin.eval _ activeNumDiv = _),
                 (by assumption : Lin.eval _ numDivA = _),
                 by simpa [Lin.eval_one] using (by assumption : Lin.eval _ numDivB = _),
                 (by assumption : Lin.eval _ numDivQ = _),
                 by simpa [Lin.eval_add] using (by assumption : Lin.eval _ u64DivModSel = _),
                 (by assumption : Lin.eval _ activeU64DivMod = _),
                 hnoBorrowB, hu64AddVal, hu64SubLt, hu64MulVal, hu64DivRem⟩⟩))

private theorem stepOp2Arith1_vmTriple (active : Lin VestaFp)
    (opPtr v1 v2 : Ptr (Lin VestaFp))
    (s : Op2Sels) (t : Op2Tags)
    (post : (Ptr (Lin VestaFp) × Lin VestaFp) → VMMode H → Nat → Prop)
    (eposts : Std.WP.EStackEnd) :
    Std.WP.Triple (stepOp2Arith1 (H := H) v1 v2 s t)
      (fun mode n =>
        (match mode with
          | .sound env _ | .complete _ env =>
              stepOp2PtrPre
                (active.eval env, evalShape (In := Ptr) env opPtr,
                 evalShape (In := Ptr) env v1, evalShape (In := Ptr) env v2) ∧
              s.Eval env active opPtr ∧ t.Eval env v1 v2 s
          | .causal b' =>
              AllWires.all (T := Ptr) (Lin.wfBelow b' n) v1 ∧
              AllWires.all (T := Ptr) (Lin.wfBelow b' n) v2 ∧
              s.Wf b' n ∧ t.Wf b' n) ∧
        ∀ out k, n ≤ k →
          (match mode with
            | .sound env _ | .complete _ env =>
                stepOp2PtrPost
                  (active.eval env, evalShape (In := Ptr) env opPtr,
                   evalShape (In := Ptr) env v1, evalShape (In := Ptr) env v2)
                  (evalShape (In := Both Ptr Single) env out)
            | .causal b' =>
                AllWires.all (T := Both Ptr Single) (Lin.wfBelow b' k) out) →
          post out mode k)
      post eposts := by
  unfold stepOp2Arith1
  sym =>
    vcgen [stepOp2Arith2_vmTriple active opPtr v1 v2 s t]
    all_goals tactic =>
      split_vmmode
      all_goals
        first
        | done
        | (have hA := (by assumption : _ ∧ ∀ out k, _ → _ → post out _ k)
           apply hA.2 _ _ (by omega); assumption)
        | (have hA := (by assumption :
             ((Lin.wfBelow _ _ v1.tag ∧ Lin.wfBelow _ _ v1.hash) ∧
              (Lin.wfBelow _ _ v2.tag ∧ Lin.wfBelow _ _ v2.hash) ∧
              s.Wf _ _ ∧ t.Wf _ _) ∧ _)
           obtain ⟨hWf, _⟩ := hA
           dsimp only [Op2Sels.Wf, Op2Tags.Wf] at hWf
           try dsimp only [swapAB, Op2Arith1.Wf] at *
           destruct_wf
           solve_wfBelow_atom)
        | (try dsimp only [swapAB] at *
           have hA := (by assumption :
             (stepOp2PtrPre _ ∧ s.Eval _ active opPtr ∧ t.Eval _ v1 v2 s) ∧ _)
           obtain ⟨⟨hpre, hs, ht⟩, _⟩ := hA
           have hopValidB := isBool_of_eq_ite hs.2.1
           have hopAddB := isBool_of_eq_ite hs.2.2.2.2.2.2.1
           have hopMulB := isBool_of_eq_ite hs.2.2.2.2.2.2.2.2.1
           have hbothU64B := isBool_of_eq_ite ht.2.2.2.2.2.1
           have hswapB := isBool_opSum2_lin (by omega) (by omega) (by omega)
             hs.2.2.2.2.2.2.2.2.2.2.2.2.1 hs.2.2.2.2.2.2.2.2.2.2.2.2.2.1
           first
           | exact ⟨hopAddB, hbothU64B⟩
           | exact ⟨⟨hopAddB, hbothU64B⟩, trivial⟩
           | (have hB := isBool_of_eq_ite (by assumption : Lin.eval _ u64AddSel = _)
              first | exact ⟨hopValidB, hB⟩ | exact ⟨⟨hopValidB, hB⟩, trivial⟩)
           | (have hB := isBool_opSum5_lin (by assumption : Lin.eval _ isSubCmp = _)
                hs.2.2.2.2.2.2.2.1 hs.2.2.2.2.2.2.2.2.2.2.2.1
                hs.2.2.2.2.2.2.2.2.2.2.2.2.1 hs.2.2.2.2.2.2.2.2.2.2.2.2.2.1
                hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2
              first | exact ⟨hB, hbothU64B⟩ | exact ⟨⟨hB, hbothU64B⟩, trivial⟩)
           | (have hB := isBool_of_eq_ite (by assumption : Lin.eval _ subCmpU64 = _)
              first | exact ⟨hopValidB, hB⟩ | exact ⟨⟨hopValidB, hB⟩, trivial⟩)
           | exact hswapB
           | exact ⟨hswapB, trivial⟩
           | exact ⟨hopMulB, hbothU64B⟩
           | exact ⟨⟨hopMulB, hbothU64B⟩, trivial⟩
           | (have hB := isBool_of_eq_ite (by assumption : Lin.eval _ u64MulSel = _)
              first | exact ⟨hopValidB, hB⟩ | exact ⟨⟨hopValidB, hB⟩, trivial⟩)
           | exact ⟨hpre, hs, ht,
               ⟨(by assumption : Lin.eval _ u64AddSel = _),
                (by assumption : Lin.eval _ activeU64Add = _),
                by simpa [Lin.eval_add] using (by assumption : Lin.eval _ isSubCmp = _),
                (by assumption : Lin.eval _ subCmpU64 = _),
                (by assumption : Lin.eval _ activeU64SubCmp = _),
                by simpa [Lin.eval_add] using (by assumption : (Lin.eval _ _, Lin.eval _ _) = _),
                (by assumption : Lin.eval _ numMulVal = _),
                (by assumption : Lin.eval _ u64MulSel = _),
                (by assumption : Lin.eval _ activeU64Mul = _)⟩⟩)

private theorem stepOp2Tags_vmTriple (active : Lin VestaFp)
    (opPtr v1 v2 : Ptr (Lin VestaFp)) (s : Op2Sels)
    (post : (Ptr (Lin VestaFp) × Lin VestaFp) → VMMode H → Nat → Prop)
    (eposts : Std.WP.EStackEnd) :
    Std.WP.Triple (stepOp2Tags (H := H) v1 v2 s)
      (fun mode n =>
        (match mode with
          | .sound env _ | .complete _ env =>
              stepOp2PtrPre
                (active.eval env, evalShape (In := Ptr) env opPtr,
                 evalShape (In := Ptr) env v1, evalShape (In := Ptr) env v2) ∧
              s.Eval env active opPtr
          | .causal b' =>
              AllWires.all (T := Ptr) (Lin.wfBelow b' n) v1 ∧
              AllWires.all (T := Ptr) (Lin.wfBelow b' n) v2 ∧
              s.Wf b' n) ∧
        ∀ out k, n ≤ k →
          (match mode with
            | .sound env _ | .complete _ env =>
                stepOp2PtrPost
                  (active.eval env, evalShape (In := Ptr) env opPtr,
                   evalShape (In := Ptr) env v1, evalShape (In := Ptr) env v2)
                  (evalShape (In := Both Ptr Single) env out)
            | .causal b' =>
                AllWires.all (T := Both Ptr Single) (Lin.wfBelow b' k) out) →
          post out mode k)
      post eposts := by
  unfold stepOp2Tags
  sym =>
    vcgen [stepOp2Arith1_vmTriple active opPtr v1 v2 s]
    all_goals tactic =>
      split_vmmode
      all_goals
        first
        | done
        | exact ⟨trivial, trivial⟩
        | (have hA := (by assumption : _ ∧ ∀ out k, _ → _ → post out _ k)
           apply hA.2 _ _ (by omega); assumption)
        | (have hA := (by assumption :
             ((Lin.wfBelow _ _ v1.tag ∧ Lin.wfBelow _ _ v1.hash) ∧
              (Lin.wfBelow _ _ v2.tag ∧ Lin.wfBelow _ _ v2.hash) ∧
              s.Wf _ _) ∧ _)
           obtain ⟨hWf, _⟩ := hA
           dsimp only [Op2Sels.Wf] at hWf
           try dsimp only [Op2Tags.Wf] at *
           destruct_wf
           solve_wfBelow_atom)
        | (have hA := (by assumption : (stepOp2PtrPre _ ∧ s.Eval _ active opPtr) ∧ _)
           obtain ⟨⟨hpre, hs⟩, _⟩ := hA
           have hopConsB := isBool_of_eq_ite hs.2.2.1
           first
           | exact hopConsB
           | exact ⟨hopConsB, trivial⟩
           | (have h1B := isBool_of_eq_ite (by assumption : Lin.eval _ v1IsNum = _)
              have h2B := isBool_of_eq_ite (by assumption : Lin.eval _ v2IsNum = _)
              first | exact ⟨h1B, h2B⟩ | exact ⟨⟨h1B, h2B⟩, trivial⟩)
           | (have h1B := isBool_of_eq_ite (by assumption : Lin.eval _ v1IsU64 = _)
              have h2B := isBool_of_eq_ite (by assumption : Lin.eval _ v2IsU64 = _)
              first | exact ⟨h1B, h2B⟩ | exact ⟨⟨h1B, h2B⟩, trivial⟩)
           | (have h1B := isBool_of_eq_ite (by assumption : Lin.eval _ tagsEq = _)
              have h2B := isBool_of_eq_ite (by assumption : Lin.eval _ hashesEq = _)
              first | exact ⟨h1B, h2B⟩ | exact ⟨⟨h1B, h2B⟩, trivial⟩)
           | (have h1B := isBool_of_eq_ite (by assumption : Lin.eval _ bothNum = _)
              exact h1B)
           | (have hP := (by assumption : Lin.eval _ consOrHideH = if s.opCons.eval _ = 1 then _ else _)
              exact ⟨hpre, hs,
                ⟨by simpa [Lin.eval_const] using (by assumption : Lin.eval _ v1IsNum = _),
                 by simpa [Lin.eval_const] using (by assumption : Lin.eval _ v2IsNum = _),
                 by simpa [Lin.eval_const] using (by assumption : Lin.eval _ v1IsU64 = _),
                 by simpa [Lin.eval_const] using (by assumption : Lin.eval _ v2IsU64 = _),
                 (by assumption : Lin.eval _ bothNum = _),
                 (by assumption : Lin.eval _ bothU64 = _),
                 (by assumption : Lin.eval _ tagsEq = _),
                 (by assumption : Lin.eval _ hashesEq = _),
                 (by assumption : Lin.eval _ ptrsEq = _),
                 (by assumption : Lin.eval _ v2HashIsZero = _),
                 by simpa [Lin.eval_const] using (by assumption : Lin.eval _ numOrU64Tag = _),
                 fun h1 => by simpa [evalShape_ptr, h1] using hP,
                 fun h0 => by simpa [evalShape_ptr, h0] using hP⟩⟩))

/-- Single-pass 4-mode `VMMode` specification of `stepOp2`: simultaneously proves soundness,
completeness, first-order causality, and `.pub`-free relocation causality. -/
@[scoped spec] theorem stepOp2_vmTriple (active : Lin VestaFp)
    (opPtr v1 v2 : Ptr (Lin VestaFp))
    (post : (Ptr (Lin VestaFp) × Lin VestaFp) → VMMode H → Nat → Prop)
    (eposts : Std.WP.EStackEnd) :
    Std.WP.Triple (stepOp2 (H := H) active opPtr v1 v2)
      (fun mode n =>
        (match mode with
          | .sound env _ | .complete _ env =>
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
            | .sound env _ | .complete _ env =>
                stepOp2PtrPost
                  (active.eval env, evalShape (In := Ptr) env opPtr,
                   evalShape (In := Ptr) env v1, evalShape (In := Ptr) env v2)
                  (evalShape (In := Both Ptr Single) env out)
            | .causal b' =>
                AllWires.all (T := Both Ptr Single) (Lin.wfBelow b' k) out) →
          post out mode k)
      post eposts := by
  rw [stepOp2_eq_split]
  sym =>
    vcgen [stepOp2Tags_vmTriple active opPtr v1 v2]
    all_goals tactic =>
      split_vmmode
      all_goals
        first
        | done
        | exact ⟨trivial, trivial⟩
        | (have hA := (by assumption : _ ∧ ∀ out k, _ → _ → post out _ k)
           apply hA.2 _ _ (by omega); assumption)
        | (have hA := (by assumption :
             (Lin.wfBelow _ _ active ∧
              (Lin.wfBelow _ _ opPtr.tag ∧ Lin.wfBelow _ _ opPtr.hash) ∧
              (Lin.wfBelow _ _ v1.tag ∧ Lin.wfBelow _ _ v1.hash) ∧
              (Lin.wfBelow _ _ v2.tag ∧ Lin.wfBelow _ _ v2.hash)) ∧ _)
           obtain ⟨hWf, _⟩ := hA
           try dsimp only [Op2Sels.Wf] at *
           destruct_wf
           solve_wfBelow_atom)
        | (have h1 := (by assumption : Lin.eval _ isOpTag = _)
           have h1B := isBool_of_eq_ite h1
           have hpre := (by assumption : stepOp2PtrPre _ ∧ _).1
           first | exact ⟨hpre.1, h1B⟩ | exact ⟨⟨hpre.1, h1B⟩, trivial⟩)
        | (refine ⟨(by assumption : stepOp2PtrPre _ ∧ _).1, ?_⟩
           refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
             simp only [Lin.eval_const] at * <;> assumption)

theorem stepOp2Ptr_sound :
    (stepOp2PtrSpec (H := H)).Sound
      (fun inp => stepOp2 (H := H) inp.1 inp.2.1 inp.2.2.1 inp.2.2.2) := by
  intro n env ⟨active, opPtr, v1, v2⟩ hpre hc
  have h := (stepOp2_vmTriple (H := H) active opPtr v1 v2
    (fun out mode _ => match mode with
      | .sound env _ =>
          stepOp2PtrPost
            (active.eval env, evalShape (In := Ptr) env opPtr,
             evalShape (In := Ptr) env v1, evalShape (In := Ptr) env v2)
            (evalShape (In := Both Ptr Single) env out)
      | _ => True) Std.WP.EStackEnd.mk).1
    (.sound env (circuitPoseidonQueries env ((stepOp2 (H := H) active opPtr v1 v2).ops n))) n
    ⟨hpre, fun _ _ _ hp => hp⟩
  exact h hc (querySub_refl _)

theorem stepOp2Ptr_complete :
    (stepOp2PtrSpec (H := H)).Complete
      (fun inp => stepOp2 (H := H) inp.1 inp.2.1 inp.2.2.1 inp.2.2.2) := by
  intro n h env ⟨active, opPtr, v1, v2⟩ hpre _ hh
  exact ((stepOp2_vmTriple (H := H) active opPtr v1 v2
    (fun _ _ _ => True) Std.WP.EStackEnd.mk).1 (.complete h env) n
    ⟨hpre, fun _ _ _ _ => trivial⟩ hh).1

theorem stepOp2Ptr_implements :
    (stepOp2PtrSpec (H := H)).Implements
      (fun inp => stepOp2 (H := H) inp.1 inp.2.1 inp.2.2.1 inp.2.2.2) :=
  ⟨stepOp2Ptr_sound, stepOp2Ptr_complete⟩

theorem stepOp2_causal :
    GadgetCausal (F := VestaFp) (H := H) (In := Quad Single Ptr Ptr Ptr) (Out := Both Ptr Single)
      (fun inp => stepOp2 (H := H) inp.1 inp.2.1 inp.2.2.1 inp.2.2.2) := by
  intro n ⟨active, opPtr, v1, v2⟩ hin
  have hrun := (stepOp2_vmTriple (H := H) active opPtr v1 v2
    (fun out mode m => match mode with
      | .causal b' => AllWires.all (T := Both Ptr Single) (Lin.wfBelow b' m) out
      | _ => True) Std.WP.EStackEnd.mk).1 (.causal false) n
    ⟨⟨⟨trivial, hin.1⟩,
      LawfulShape.all_wfBelow_false_iff.mpr hin.2.1,
      LawfulShape.all_wfBelow_false_iff.mpr hin.2.2.1,
      LawfulShape.all_wfBelow_false_iff.mpr hin.2.2.2⟩,
     fun _ _ _ hp => hp⟩
  exact ⟨hrun.1, LawfulShape.all_wfBelow_false_iff.mp hrun.2⟩

theorem stepOp2Ptr_verified :
    (stepOp2PtrSpec (H := H)).Verified
      (fun inp => stepOp2 (H := H) inp.1 inp.2.1 inp.2.2.1 inp.2.2.2) :=
  ⟨stepOp2Ptr_implements, stepOp2_causal⟩

end StepOp2VM

/-! ### Semantic `Lang.Val` Soundness & Completeness for `stepOp2` -/

private theorem encodeVal_u64_bound (val : Val) :
    (encodeVal val).tag = Tag.u64 → (encodeVal val).hash.toNat < 2 ^ 64 := by
  intro htag
  cases val with
  | u64 u => exact vestaFp_ofNat_u64_lt u
  | nil | cons _ _ | sym _ | num _ | comm _ | closure _ _ | recClosure _ _ =>
    have := congrArg VestaFp.toNat htag
    simp [encodeVal, nilPtr] at this

private theorem encodeVal_tag_eq_num_iff (val : Val) :
    (encodeVal val).tag = Tag.num ↔ ∃ a, val = .num a := by
  cases val with
  | num a => exact ⟨fun _ => ⟨a, rfl⟩, fun _ => rfl⟩
  | nil | cons _ _ | sym _ | u64 _ | comm _ | closure _ _ | recClosure _ _ =>
    refine ⟨fun h => ?_, fun ⟨_, h⟩ => nomatch h⟩
    have := congrArg VestaFp.toNat h; simp [encodeVal, nilPtr] at this

private theorem encodeVal_tag_eq_u64_iff (val : Val) :
    (encodeVal val).tag = Tag.u64 ↔ ∃ a, val = .u64 a := by
  cases val with
  | u64 a => exact ⟨fun _ => ⟨a, rfl⟩, fun _ => rfl⟩
  | nil | cons _ _ | sym _ | num _ | comm _ | closure _ _ | recClosure _ _ =>
    refine ⟨fun h => ?_, fun ⟨_, h⟩ => nomatch h⟩
    have := congrArg VestaFp.toNat h; simp [encodeVal, nilPtr] at this

private theorem evalOp2_num_or_u64_err (op : Op2) (val1 val2 : Val)
    (h1 : ¬ ((encodeVal val1).tag = Tag.num ∧ (encodeVal val2).tag = Tag.num))
    (h2 : ¬ ((encodeVal val1).tag = Tag.u64 ∧ (encodeVal val2).tag = Tag.u64))
    (hop : op = .numEq ∨ op = .add ∨ op = .sub ∨ op = .mul ∨ op = .div) :
    evalOp2 op val1 val2 = .error := by
  cases val1 with
  | num _ =>
    cases val2 with
    | num _ => exact absurd ⟨rfl, rfl⟩ h1
    | nil | cons _ _ | sym _ | u64 _ | comm _ | closure _ _ | recClosure _ _ =>
      rcases hop with rfl | rfl | rfl | rfl | rfl <;> rfl
  | u64 _ =>
    cases val2 with
    | u64 _ => exact absurd ⟨rfl, rfl⟩ h2
    | nil | cons _ _ | sym _ | num _ | comm _ | closure _ _ | recClosure _ _ =>
      rcases hop with rfl | rfl | rfl | rfl | rfl <;> rfl
  | nil | cons _ _ | sym _ | comm _ | closure _ _ | recClosure _ _ =>
    rcases hop with rfl | rfl | rfl | rfl | rfl <;> rfl

private theorem evalOp2_u64_only_err (op : Op2) (val1 val2 : Val)
    (h2 : ¬ ((encodeVal val1).tag = Tag.u64 ∧ (encodeVal val2).tag = Tag.u64))
    (hop : op = .mod ∨ op = .lt ∨ op = .le ∨ op = .gt ∨ op = .ge) :
    evalOp2 op val1 val2 = .error := by
  cases val1 with
  | u64 _ =>
    cases val2 with
    | u64 _ => exact absurd ⟨rfl, rfl⟩ h2
    | nil | cons _ _ | sym _ | num _ | comm _ | closure _ _ | recClosure _ _ =>
      rcases hop with rfl | rfl | rfl | rfl | rfl <;> rfl
  | nil | cons _ _ | sym _ | num _ | comm _ | closure _ _ | recClosure _ _ =>
    rcases hop with rfl | rfl | rfl | rfl | rfl <;> rfl

private theorem stepOp2_sound_aux_div_ge (op : Op2) (val1 val2 : Val)
    (res : Ptr VestaFp) (isErr : VestaFp)
    (hpost : stepOp2PtrPost (1, VM.op2Ptr op, encodeVal val1, encodeVal val2) (res, isErr))
    (hop : op = .div ∨ op = .mod ∨ op = .lt ∨ op = .le ∨ op = .gt ∨ op = .ge) :
    match evalOp2 op val1 val2 with
    | .ok v' => isErr = 0 ∧ res = encodeVal v'
    | .error => isErr = 1 := by
  rcases hop with rfl | rfl | rfl | rfl | rfl | rfl
  all_goals
    unfold stepOp2PtrPost at hpost
    dsimp only at hpost
    have h1 := hpost.2 rfl
  · -- div
    simp only [VM.op2Ptr, Op2.code, ne_eq, not_true_eq_false, ↓reduceIte,
      op1_ne 7 0 (by omega) (by omega) (by omega), op1_ne 7 1 (by omega) (by omega) (by omega),
      op1_ne 7 2 (by omega) (by omega) (by omega), op1_ne 7 3 (by omega) (by omega) (by omega),
      op1_ne 7 4 (by omega) (by omega) (by omega), op1_ne 7 5 (by omega) (by omega) (by omega),
      op1_ne 7 6 (by omega) (by omega) (by omega)] at h1
    by_cases hn : (encodeVal val1).tag = Tag.num ∧ (encodeVal val2).tag = Tag.num
    · rcases (encodeVal_tag_eq_num_iff val1).mp hn.1 with ⟨a, rfl⟩
      rcases (encodeVal_tag_eq_num_iff val2).mp hn.2 with ⟨b, rfl⟩
      simp only [evalOp2]
      by_cases hb : b = 0
      · subst hb; simp [encodeVal, tag_num_ne_u64] at h1 ⊢; exact h1
      · simp only [beq_iff_eq, hb, ↓reduceIte]
        simp only [encodeVal, hb, not_false_eq_true, and_self, ↓reduceIte] at h1
        rw [div_eq_mul_inv] at h1
        exact h1
    · by_cases hu : (encodeVal val1).tag = Tag.u64 ∧ (encodeVal val2).tag = Tag.u64
      · rcases (encodeVal_tag_eq_u64_iff val1).mp hu.1 with ⟨a, rfl⟩
        rcases (encodeVal_tag_eq_u64_iff val2).mp hu.2 with ⟨b, rfl⟩
        simp only [evalOp2]
        by_cases hb : b = 0
        · subst hb
          simp [encodeVal, tag_num_ne_u64.symm] at h1 ⊢; exact h1
        · have hne : VestaFp.ofNat b.toNat ≠ 0 :=
            fun h => hb (u64_ofNat_inj (h.trans (rfl : (0 : VestaFp) = VestaFp.ofNat (0 : UInt64).toNat)))
          simp only [beq_iff_eq, hb, ↓reduceIte]
          simp only [encodeVal, tag_num_ne_u64.symm, hne, not_false_eq_true, and_self, ↓reduceIte] at h1
          rw [vestaFp_ofNat_toNat_u64, vestaFp_ofNat_toNat_u64, ← u64_div_toNat] at h1
          exact h1
      · rw [evalOp2_num_or_u64_err .div val1 val2 hn hu (Or.inr (Or.inr (Or.inr (Or.inr rfl))))]
        have hn' : ¬ ((encodeVal val1).tag = Tag.num ∧ (encodeVal val2).tag = Tag.num ∧ (encodeVal val2).hash ≠ 0) :=
          fun ⟨a, b, _⟩ => hn ⟨a, b⟩
        have hu' : ¬ ((encodeVal val1).tag = Tag.u64 ∧ (encodeVal val2).tag = Tag.u64 ∧ (encodeVal val2).hash ≠ 0) :=
          fun ⟨a, b, _⟩ => hu ⟨a, b⟩
        simp only [hn', hu', ↓reduceIte] at h1; exact h1
  · -- mod
    simp only [VM.op2Ptr, Op2.code, ne_eq, not_true_eq_false, ↓reduceIte,
      op1_ne 8 0 (by omega) (by omega) (by omega), op1_ne 8 1 (by omega) (by omega) (by omega),
      op1_ne 8 2 (by omega) (by omega) (by omega), op1_ne 8 3 (by omega) (by omega) (by omega),
      op1_ne 8 4 (by omega) (by omega) (by omega), op1_ne 8 5 (by omega) (by omega) (by omega),
      op1_ne 8 6 (by omega) (by omega) (by omega), op1_ne 8 7 (by omega) (by omega) (by omega)] at h1
    by_cases hu : (encodeVal val1).tag = Tag.u64 ∧ (encodeVal val2).tag = Tag.u64
    · rcases (encodeVal_tag_eq_u64_iff val1).mp hu.1 with ⟨a, rfl⟩
      rcases (encodeVal_tag_eq_u64_iff val2).mp hu.2 with ⟨b, rfl⟩
      simp only [evalOp2]
      by_cases hb : b = 0
      · subst hb
        simp [encodeVal] at h1 ⊢; exact h1
      · have hne : VestaFp.ofNat b.toNat ≠ 0 :=
          fun h => hb (u64_ofNat_inj (h.trans (rfl : (0 : VestaFp) = VestaFp.ofNat (0 : UInt64).toNat)))
        simp only [beq_iff_eq, hb, ↓reduceIte]
        simp only [encodeVal, hne, not_false_eq_true, and_self, ↓reduceIte] at h1
        rw [vestaFp_ofNat_toNat_u64, vestaFp_ofNat_toNat_u64, ← u64_mod_toNat] at h1
        exact h1
    · rw [evalOp2_u64_only_err .mod val1 val2 hu (Or.inl rfl)]
      have hu' : ¬ ((encodeVal val1).tag = Tag.u64 ∧ (encodeVal val2).tag = Tag.u64 ∧ (encodeVal val2).hash ≠ 0) :=
        fun ⟨a, b, _⟩ => hu ⟨a, b⟩
      simp only [hu', ↓reduceIte] at h1; exact h1
  · -- lt
    simp only [VM.op2Ptr, Op2.code, ne_eq, not_true_eq_false, ↓reduceIte,
      op1_ne 9 0 (by omega) (by omega) (by omega), op1_ne 9 1 (by omega) (by omega) (by omega),
      op1_ne 9 2 (by omega) (by omega) (by omega), op1_ne 9 3 (by omega) (by omega) (by omega),
      op1_ne 9 4 (by omega) (by omega) (by omega), op1_ne 9 5 (by omega) (by omega) (by omega),
      op1_ne 9 6 (by omega) (by omega) (by omega), op1_ne 9 7 (by omega) (by omega) (by omega),
      op1_ne 9 8 (by omega) (by omega) (by omega)] at h1
    by_cases hu : (encodeVal val1).tag = Tag.u64 ∧ (encodeVal val2).tag = Tag.u64
    · rcases (encodeVal_tag_eq_u64_iff val1).mp hu.1 with ⟨a, rfl⟩
      rcases (encodeVal_tag_eq_u64_iff val2).mp hu.2 with ⟨b, rfl⟩
      simp only [encodeVal, and_self, ↓reduceIte, vestaFp_ofNat_toNat_u64] at h1
      simp only [evalOp2, encodeVal_ofBool, boolPtr]
      by_cases hlt : a.toNat < b.toNat <;> simp [UInt64.lt_iff_toNat_lt, hlt] at h1 ⊢ <;> exact h1
    · rw [evalOp2_u64_only_err .lt val1 val2 hu (Or.inr (Or.inl rfl))]
      simp only [hu, ↓reduceIte] at h1; exact h1
  · -- le
    simp only [VM.op2Ptr, Op2.code, ne_eq, not_true_eq_false, ↓reduceIte,
      op1_ne 10 0 (by omega) (by omega) (by omega), op1_ne 10 1 (by omega) (by omega) (by omega),
      op1_ne 10 2 (by omega) (by omega) (by omega), op1_ne 10 3 (by omega) (by omega) (by omega),
      op1_ne 10 4 (by omega) (by omega) (by omega), op1_ne 10 5 (by omega) (by omega) (by omega),
      op1_ne 10 6 (by omega) (by omega) (by omega), op1_ne 10 7 (by omega) (by omega) (by omega),
      op1_ne 10 8 (by omega) (by omega) (by omega), op1_ne 10 9 (by omega) (by omega) (by omega)] at h1
    by_cases hu : (encodeVal val1).tag = Tag.u64 ∧ (encodeVal val2).tag = Tag.u64
    · rcases (encodeVal_tag_eq_u64_iff val1).mp hu.1 with ⟨a, rfl⟩
      rcases (encodeVal_tag_eq_u64_iff val2).mp hu.2 with ⟨b, rfl⟩
      simp only [encodeVal, and_self, ↓reduceIte, vestaFp_ofNat_toNat_u64] at h1
      simp only [evalOp2, encodeVal_ofBool, boolPtr]
      by_cases hle : a.toNat ≤ b.toNat <;> simp [UInt64.le_iff_toNat_le, hle] at h1 ⊢ <;> exact h1
    · rw [evalOp2_u64_only_err .le val1 val2 hu (Or.inr (Or.inr (Or.inl rfl)))]
      simp only [hu, ↓reduceIte] at h1; exact h1
  · -- gt
    simp only [VM.op2Ptr, Op2.code, ne_eq, not_true_eq_false, ↓reduceIte,
      op1_ne 11 0 (by omega) (by omega) (by omega), op1_ne 11 1 (by omega) (by omega) (by omega),
      op1_ne 11 2 (by omega) (by omega) (by omega), op1_ne 11 3 (by omega) (by omega) (by omega),
      op1_ne 11 4 (by omega) (by omega) (by omega), op1_ne 11 5 (by omega) (by omega) (by omega),
      op1_ne 11 6 (by omega) (by omega) (by omega), op1_ne 11 7 (by omega) (by omega) (by omega),
      op1_ne 11 8 (by omega) (by omega) (by omega), op1_ne 11 9 (by omega) (by omega) (by omega),
      op1_ne 11 10 (by omega) (by omega) (by omega)] at h1
    by_cases hu : (encodeVal val1).tag = Tag.u64 ∧ (encodeVal val2).tag = Tag.u64
    · rcases (encodeVal_tag_eq_u64_iff val1).mp hu.1 with ⟨a, rfl⟩
      rcases (encodeVal_tag_eq_u64_iff val2).mp hu.2 with ⟨b, rfl⟩
      simp only [encodeVal, and_self, ↓reduceIte, vestaFp_ofNat_toNat_u64] at h1
      simp only [evalOp2, encodeVal_ofBool, boolPtr]
      by_cases hgt : b.toNat < a.toNat <;> simp [UInt64.lt_iff_toNat_lt, hgt] at h1 ⊢ <;> exact h1
    · rw [evalOp2_u64_only_err .gt val1 val2 hu (Or.inr (Or.inr (Or.inr (Or.inl rfl))))]
      simp only [hu, ↓reduceIte] at h1; exact h1
  · -- ge
    simp only [VM.op2Ptr, Op2.code, ne_eq, not_true_eq_false, ↓reduceIte,
      op1_ne 12 0 (by omega) (by omega) (by omega), op1_ne 12 1 (by omega) (by omega) (by omega),
      op1_ne 12 2 (by omega) (by omega) (by omega), op1_ne 12 3 (by omega) (by omega) (by omega),
      op1_ne 12 4 (by omega) (by omega) (by omega), op1_ne 12 5 (by omega) (by omega) (by omega),
      op1_ne 12 6 (by omega) (by omega) (by omega), op1_ne 12 7 (by omega) (by omega) (by omega),
      op1_ne 12 8 (by omega) (by omega) (by omega), op1_ne 12 9 (by omega) (by omega) (by omega),
      op1_ne 12 10 (by omega) (by omega) (by omega), op1_ne 12 11 (by omega) (by omega) (by omega)] at h1
    by_cases hu : (encodeVal val1).tag = Tag.u64 ∧ (encodeVal val2).tag = Tag.u64
    · rcases (encodeVal_tag_eq_u64_iff val1).mp hu.1 with ⟨a, rfl⟩
      rcases (encodeVal_tag_eq_u64_iff val2).mp hu.2 with ⟨b, rfl⟩
      simp only [encodeVal, and_self, ↓reduceIte, vestaFp_ofNat_toNat_u64] at h1
      simp only [evalOp2, encodeVal_ofBool, boolPtr]
      by_cases hge : b.toNat ≤ a.toNat <;> simp [UInt64.le_iff_toNat_le, hge] at h1 ⊢ <;> exact h1
    · rw [evalOp2_u64_only_err .ge val1 val2 hu (Or.inr (Or.inr (Or.inr (Or.inr rfl))))]
      simp only [hu, ↓reduceIte] at h1; exact h1

private theorem stepOp2_sound_aux_exact (op : Op2) (val1 val2 : Val)
    (hNoEq : op = .eq → val1 ≠ val2 → encodeVal val1 ≠ encodeVal val2)
    (out : Ptr VestaFp × VestaFp)
    (hpost : stepOp2PtrPost (1, VM.op2Ptr op, encodeVal val1, encodeVal val2) out) :
    match evalOp2 op val1 val2 with
    | .ok v' => out.2 = 0 ∧ out.1 = encodeVal v'
    | .error => out.2 = 1 := by
  rcases out with ⟨res, isErr⟩
  cases op with
  | div => exact stepOp2_sound_aux_div_ge .div val1 val2 res isErr hpost (Or.inl rfl)
  | mod => exact stepOp2_sound_aux_div_ge .mod val1 val2 res isErr hpost (Or.inr (Or.inl rfl))
  | lt => exact stepOp2_sound_aux_div_ge .lt val1 val2 res isErr hpost (Or.inr (Or.inr (Or.inl rfl)))
  | le => exact stepOp2_sound_aux_div_ge .le val1 val2 res isErr hpost (Or.inr (Or.inr (Or.inr (Or.inl rfl))))
  | gt => exact stepOp2_sound_aux_div_ge .gt val1 val2 res isErr hpost (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))
  | ge => exact stepOp2_sound_aux_div_ge .ge val1 val2 res isErr hpost (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl)))))
  | cons =>
    unfold stepOp2PtrPost at hpost; dsimp only at hpost; have h1 := hpost.2 rfl
    simp only [VM.op2Ptr, Op2.code, ne_eq, not_true_eq_false, ↓reduceIte] at h1
    exact h1
  | hide =>
    unfold stepOp2PtrPost at hpost; dsimp only at hpost; have h1 := hpost.2 rfl
    simp only [VM.op2Ptr, Op2.code, ne_eq, not_true_eq_false, ↓reduceIte,
      op1_ne 1 0 (by omega) (by omega) (by omega)] at h1
    by_cases hn : (encodeVal val1).tag = Tag.num
    · rcases (encodeVal_tag_eq_num_iff val1).mp hn with ⟨sec, rfl⟩
      simp only [encodeVal, ↓reduceIte] at h1
      exact h1
    · simp only [hn, ↓reduceIte] at h1
      cases val1 with
      | num _ => exact absurd rfl hn
      | nil | cons _ _ | sym _ | u64 _ | comm _ | closure _ _ | recClosure _ _ => exact h1
  | eq =>
    unfold stepOp2PtrPost at hpost; dsimp only at hpost; have h1 := hpost.2 rfl
    simp only [VM.op2Ptr, Op2.code, ne_eq, not_true_eq_false, ↓reduceIte,
      op1_ne 2 0 (by omega) (by omega) (by omega),
      op1_ne 2 1 (by omega) (by omega) (by omega)] at h1
    simp only [evalOp2, encodeVal_ofBool, boolPtr]
    by_cases heq : val1 = val2
    · subst heq
      simp only [beq_self_eq_true, ↓reduceIte] at h1 ⊢
      exact h1
    · simp only [beq_iff_eq, heq, ↓reduceIte]
      have henc : encodeVal val1 ≠ encodeVal val2 := hNoEq rfl heq
      simp only [henc, ↓reduceIte] at h1
      exact h1
  | numEq =>
    unfold stepOp2PtrPost at hpost; dsimp only at hpost; have h1 := hpost.2 rfl
    simp only [VM.op2Ptr, Op2.code, ne_eq, not_true_eq_false, ↓reduceIte,
      op1_ne 3 0 (by omega) (by omega) (by omega), op1_ne 3 1 (by omega) (by omega) (by omega),
      op1_ne 3 2 (by omega) (by omega) (by omega)] at h1
    by_cases hn : (encodeVal val1).tag = Tag.num ∧ (encodeVal val2).tag = Tag.num
    · rcases (encodeVal_tag_eq_num_iff val1).mp hn.1 with ⟨a, rfl⟩
      rcases (encodeVal_tag_eq_num_iff val2).mp hn.2 with ⟨b, rfl⟩
      simp only [encodeVal, true_and, true_or, ↓reduceIte] at h1
      simp only [evalOp2, encodeVal_ofBool, boolPtr]
      by_cases heq : a = b <;> simp [heq] at h1 ⊢ <;> exact h1
    · by_cases hu : (encodeVal val1).tag = Tag.u64 ∧ (encodeVal val2).tag = Tag.u64
      · rcases (encodeVal_tag_eq_u64_iff val1).mp hu.1 with ⟨a, rfl⟩
        rcases (encodeVal_tag_eq_u64_iff val2).mp hu.2 with ⟨b, rfl⟩
        simp only [encodeVal, true_and, or_true, ↓reduceIte] at h1
        simp only [evalOp2, encodeVal_ofBool, boolPtr]
        by_cases heq : a = b
        · subst heq; simp at h1 ⊢; exact h1
        · have hne : VestaFp.ofNat a.toNat ≠ VestaFp.ofNat b.toNat := fun h => heq (u64_ofNat_inj h)
          simp [heq, hne] at h1 ⊢; exact h1
      · rw [evalOp2_num_or_u64_err .numEq val1 val2 hn hu (Or.inl rfl)]
        simp only [hn, hu, or_self, ↓reduceIte] at h1; exact h1
  | add =>
    unfold stepOp2PtrPost at hpost; dsimp only at hpost; have h1 := hpost.2 rfl
    simp only [VM.op2Ptr, Op2.code, ne_eq, not_true_eq_false, ↓reduceIte,
      op1_ne 4 0 (by omega) (by omega) (by omega), op1_ne 4 1 (by omega) (by omega) (by omega),
      op1_ne 4 2 (by omega) (by omega) (by omega), op1_ne 4 3 (by omega) (by omega) (by omega)] at h1
    by_cases hn : (encodeVal val1).tag = Tag.num ∧ (encodeVal val2).tag = Tag.num
    · rcases (encodeVal_tag_eq_num_iff val1).mp hn.1 with ⟨a, rfl⟩
      rcases (encodeVal_tag_eq_num_iff val2).mp hn.2 with ⟨b, rfl⟩
      simp only [encodeVal, and_self, ↓reduceIte] at h1; exact h1
    · by_cases hu : (encodeVal val1).tag = Tag.u64 ∧ (encodeVal val2).tag = Tag.u64
      · rcases (encodeVal_tag_eq_u64_iff val1).mp hu.1 with ⟨a, rfl⟩
        rcases (encodeVal_tag_eq_u64_iff val2).mp hu.2 with ⟨b, rfl⟩
        simp only [encodeVal, tag_num_ne_u64.symm, and_self, ↓reduceIte] at h1
        rw [vestaFp_ofNat_toNat_u64, vestaFp_ofNat_toNat_u64, ← u64_add_toNat] at h1
        exact h1
      · rw [evalOp2_num_or_u64_err .add val1 val2 hn hu (Or.inr (Or.inl rfl))]
        simp only [hn, hu, ↓reduceIte] at h1; exact h1
  | sub =>
    unfold stepOp2PtrPost at hpost; dsimp only at hpost; have h1 := hpost.2 rfl
    simp only [VM.op2Ptr, Op2.code, ne_eq, not_true_eq_false, ↓reduceIte,
      op1_ne 5 0 (by omega) (by omega) (by omega), op1_ne 5 1 (by omega) (by omega) (by omega),
      op1_ne 5 2 (by omega) (by omega) (by omega), op1_ne 5 3 (by omega) (by omega) (by omega),
      op1_ne 5 4 (by omega) (by omega) (by omega)] at h1
    by_cases hn : (encodeVal val1).tag = Tag.num ∧ (encodeVal val2).tag = Tag.num
    · rcases (encodeVal_tag_eq_num_iff val1).mp hn.1 with ⟨a, rfl⟩
      rcases (encodeVal_tag_eq_num_iff val2).mp hn.2 with ⟨b, rfl⟩
      simp only [encodeVal, and_self, ↓reduceIte] at h1; exact h1
    · by_cases hu : (encodeVal val1).tag = Tag.u64 ∧ (encodeVal val2).tag = Tag.u64
      · rcases (encodeVal_tag_eq_u64_iff val1).mp hu.1 with ⟨a, rfl⟩
        rcases (encodeVal_tag_eq_u64_iff val2).mp hu.2 with ⟨b, rfl⟩
        simp only [encodeVal, tag_num_ne_u64.symm, and_self, ↓reduceIte] at h1
        rw [vestaFp_ofNat_toNat_u64, vestaFp_ofNat_toNat_u64, ← u64_sub_toNat] at h1
        exact h1
      · rw [evalOp2_num_or_u64_err .sub val1 val2 hn hu (Or.inr (Or.inr (Or.inl rfl)))]
        simp only [hn, hu, ↓reduceIte] at h1; exact h1
  | mul =>
    unfold stepOp2PtrPost at hpost; dsimp only at hpost; have h1 := hpost.2 rfl
    simp only [VM.op2Ptr, Op2.code, ne_eq, not_true_eq_false, ↓reduceIte,
      op1_ne 6 0 (by omega) (by omega) (by omega), op1_ne 6 1 (by omega) (by omega) (by omega),
      op1_ne 6 2 (by omega) (by omega) (by omega), op1_ne 6 3 (by omega) (by omega) (by omega),
      op1_ne 6 4 (by omega) (by omega) (by omega), op1_ne 6 5 (by omega) (by omega) (by omega)] at h1
    by_cases hn : (encodeVal val1).tag = Tag.num ∧ (encodeVal val2).tag = Tag.num
    · rcases (encodeVal_tag_eq_num_iff val1).mp hn.1 with ⟨a, rfl⟩
      rcases (encodeVal_tag_eq_num_iff val2).mp hn.2 with ⟨b, rfl⟩
      simp only [encodeVal, and_self, ↓reduceIte] at h1; exact h1
    · by_cases hu : (encodeVal val1).tag = Tag.u64 ∧ (encodeVal val2).tag = Tag.u64
      · rcases (encodeVal_tag_eq_u64_iff val1).mp hu.1 with ⟨a, rfl⟩
        rcases (encodeVal_tag_eq_u64_iff val2).mp hu.2 with ⟨b, rfl⟩
        simp only [encodeVal, tag_num_ne_u64.symm, and_self, ↓reduceIte] at h1
        rw [vestaFp_ofNat_toNat_u64, vestaFp_ofNat_toNat_u64, ← u64_mul_toNat] at h1
        exact h1
      · rw [evalOp2_num_or_u64_err .mul val1 val2 hn hu (Or.inr (Or.inr (Or.inr (Or.inl rfl))))]
        simp only [hn, hu, ↓reduceIte] at h1; exact h1

/-- Pure exact semantic soundness of `stepOp2` from `stepOp2PtrPost` (`AUD-27`). -/
theorem stepOp2_sound_of_ptrPost_exact {op : Op2} {val1 val2 : Val}
    {out : Ptr VestaFp × VestaFp}
    (hNoEq : op = .eq → val1 ≠ val2 → encodeVal val1 ≠ encodeVal val2)
    (hpost : stepOp2PtrPost (1, VM.op2Ptr op, encodeVal val1, encodeVal val2) out) :
    match evalOp2 op val1 val2 with
    | .ok v' => out.2 = 0 ∧ out.1 = encodeVal v'
    | .error => out.2 = 1 :=
  stepOp2_sound_aux_exact op val1 val2 hNoEq out hpost

/-- Pure semantic soundness of `stepOp2` from `stepOp2PtrPost` with `eq` collision extraction
(`AUD-27`). -/
theorem stepOp2_sound_of_ptrPost {op : Op2} {val1 val2 : Val}
    {out : Ptr VestaFp × VestaFp}
    (hw1 : Val.WellFormed val1) (hw2 : Val.WellFormed val2)
    (hs1 : Val.ShortSyms val1) (hs2 : Val.ShortSyms val2)
    (hpost : stepOp2PtrPost (1, VM.op2Ptr op, encodeVal val1, encodeVal val2) out) :
    match evalOp2 op val1 val2 with
    | .ok v' => (out.2 = 0 ∧ out.1 = encodeVal v') ∨
        HasLane1Collision (valQueries val1 ++ valQueries val2)
    | .error => out.2 = 1 := by
  by_cases hNoEq : op = .eq → val1 ≠ val2 → encodeVal val1 ≠ encodeVal val2
  · have h := stepOp2_sound_of_ptrPost_exact hNoEq hpost
    cases he : evalOp2 op val1 val2 <;> simp only [he] at h ⊢
    · exact Or.inl h
    · exact h
  · push Not at hNoEq
    obtain ⟨rfl, hne, henc⟩ := hNoEq
    rcases encodeVal_eq_imp_eq_or_collision hw1 hw2 hs1 hs2 henc with rfl | hcol
    · exact absurd rfl hne
    · simp only [evalOp2]
      exact Or.inr hcol

/-- Exact semantic soundness of `stepOp2` when `op ≠ .eq` or `(val1, val2)` do not collide under
`encodeVal` (`AUD-27`). -/
theorem stepOp2_sound_exact (n : Nat) (env : Env VestaFp)
    (active : Lin VestaFp) (opPtr v1 v2 : Ptr (Lin VestaFp))
    (op : Op2) (val1 val2 : Val)
    (hNoEq : op = .eq → val1 ≠ val2 → encodeVal val1 ≠ encodeVal val2)
    (hact : active.eval env = 1)
    (hop : evalShape (In := Ptr) env opPtr = VM.op2Ptr op)
    (hv1 : evalShape (In := Ptr) env v1 = encodeVal val1)
    (hv2 : evalShape (In := Ptr) env v2 = encodeVal val2)
    (hc : ConstraintsHold env ((stepOp2 (H := H) active opPtr v1 v2).ops n)) :
    let out := evalShape (In := Both Ptr Single) env
      ((stepOp2 (H := H) active opPtr v1 v2).output n)
    match evalOp2 op val1 val2 with
    | .ok v' => out.2 = 0 ∧ out.1 = encodeVal v'
    | .error => out.2 = 1 := by
  have hpre : (stepOp2PtrSpec (H := H)).pre
      (evalShape (In := Quad Single Ptr Ptr Ptr) env (active, opPtr, v1, v2)) := by
    simp only [stepOp2PtrSpec, stepOp2PtrPre, evalShape_both, evalShape_single]
    refine ⟨by rw [hact]; exact IsBool.one, fun _ => ?_⟩
    rw [hv1, hv2]
    exact ⟨encodeVal_u64_bound val1, encodeVal_u64_bound val2⟩
  have hpost := stepOp2Ptr_sound n env (active, opPtr, v1, v2) hpre hc
  have hpost' : stepOp2PtrPost (1, VM.op2Ptr op, encodeVal val1, encodeVal val2)
      (evalShape (In := Both Ptr Single) env ((stepOp2 (H := H) active opPtr v1 v2).output n)) := by
    rw [← hact, ← hop, ← hv1, ← hv2]
    exact hpost
  exact stepOp2_sound_aux_exact op val1 val2 hNoEq _ hpost'

/-- Semantic soundness of `stepOp2`: when `active = 1`, `opPtr = VM.op2Ptr op`,
`v1 = encodeVal val1`, and `v2 = encodeVal val2` (with `WellFormed` and `ShortSyms`),
satisfied `stepOp2` constraints imply exact agreement with `evalOp2` (or a lane-1 Poseidon
collision among `valQueries val1 ++ valQueries val2` when `op = .eq`, `AUD-27`). -/
theorem stepOp2_sound (n : Nat) (env : Env VestaFp)
    (active : Lin VestaFp) (opPtr v1 v2 : Ptr (Lin VestaFp))
    (op : Op2) (val1 val2 : Val)
    (hw1 : Val.WellFormed val1) (hw2 : Val.WellFormed val2)
    (hs1 : Val.ShortSyms val1) (hs2 : Val.ShortSyms val2)
    (hact : active.eval env = 1)
    (hop : evalShape (In := Ptr) env opPtr = VM.op2Ptr op)
    (hv1 : evalShape (In := Ptr) env v1 = encodeVal val1)
    (hv2 : evalShape (In := Ptr) env v2 = encodeVal val2)
    (hc : ConstraintsHold env ((stepOp2 (H := H) active opPtr v1 v2).ops n)) :
    let out := evalShape (In := Both Ptr Single) env
      ((stepOp2 (H := H) active opPtr v1 v2).output n)
    match evalOp2 op val1 val2 with
    | .ok v' => (out.2 = 0 ∧ out.1 = encodeVal v') ∨
        HasLane1Collision (valQueries val1 ++ valQueries val2)
    | .error => out.2 = 1 := by
  by_cases hNoEq : op = .eq → val1 ≠ val2 → encodeVal val1 ≠ encodeVal val2
  · have h := stepOp2_sound_exact n env active opPtr v1 v2 op val1 val2 hNoEq hact hop hv1 hv2 hc
    cases he : evalOp2 op val1 val2 <;> simp only [he] at h ⊢
    · exact Or.inl h
    · exact h
  · push Not at hNoEq
    obtain ⟨rfl, hne, henc⟩ := hNoEq
    rcases encodeVal_eq_imp_eq_or_collision hw1 hw2 hs1 hs2 henc with rfl | hcol
    · exact absurd rfl hne
    · simp only [evalOp2]
      exact Or.inr hcol

/-- Inactive completeness of `stepOp2`: when `active = 0`, `stepOp2` ALWAYS satisfies its
constraints under an honest witness, for ANY `opPtr`, `v1`, `v2`. -/
theorem stepOp2_complete_inactive (n : Nat) (h : H) (env : Env VestaFp)
    (active : Lin VestaFp) (opPtr v1 v2 : Ptr (Lin VestaFp))
    (hact : active.eval env = 0)
    (hh : Honest h env n ((stepOp2 (H := H) active opPtr v1 v2).ops n)) :
    ConstraintsHold env ((stepOp2 (H := H) active opPtr v1 v2).ops n) :=
  stepOp2Ptr_complete n h env (active, opPtr, v1, v2)
    (by simp [stepOp2PtrSpec, stepOp2PtrPre, hact, IsBool])
    trivial hh

/-- Exact active completeness of `stepOp2` on encoded `Lang.Val` inputs: ALWAYS satisfies
constraints under an honest witness, and its output agrees exactly with `evalOp2` whenever
`op ≠ .eq` or `(val1, val2)` do not collide under `encodeVal` (`AUD-27`). -/
theorem stepOp2_complete_exact (n : Nat) (h : H) (env : Env VestaFp)
    (active : Lin VestaFp) (opPtr v1 v2 : Ptr (Lin VestaFp))
    (op : Op2) (val1 val2 : Val)
    (hNoEq : op = .eq → val1 ≠ val2 → encodeVal val1 ≠ encodeVal val2)
    (hact : active.eval env = 1)
    (hop : evalShape (In := Ptr) env opPtr = VM.op2Ptr op)
    (hv1 : evalShape (In := Ptr) env v1 = encodeVal val1)
    (hv2 : evalShape (In := Ptr) env v2 = encodeVal val2)
    (hh : Honest h env n ((stepOp2 (H := H) active opPtr v1 v2).ops n)) :
    ConstraintsHold env ((stepOp2 (H := H) active opPtr v1 v2).ops n) ∧
    (let out := evalShape (In := Both Ptr Single) env
        ((stepOp2 (H := H) active opPtr v1 v2).output n)
      match evalOp2 op val1 val2 with
      | .ok v' => out.2 = 0 ∧ out.1 = encodeVal v'
      | .error => out.2 = 1) := by
  have hpre : (stepOp2PtrSpec (H := H)).pre
      (evalShape (In := Quad Single Ptr Ptr Ptr) env (active, opPtr, v1, v2)) := by
    simp only [stepOp2PtrSpec, stepOp2PtrPre, evalShape_both, evalShape_single]
    refine ⟨by rw [hact]; exact IsBool.one, fun _ => ?_⟩
    rw [hv1, hv2]
    exact ⟨encodeVal_u64_bound val1, encodeVal_u64_bound val2⟩
  have hc := stepOp2Ptr_complete n h env (active, opPtr, v1, v2) hpre trivial hh
  exact ⟨hc, stepOp2_sound_exact n env active opPtr v1 v2 op val1 val2 hNoEq hact hop hv1 hv2 hc⟩

/-- Active completeness of `stepOp2` on encoded `Lang.Val` inputs: ALWAYS satisfies constraints
under an honest witness, and its output agrees with `evalOp2` (up to a lane-1 Poseidon collision
among `valQueries val1 ++ valQueries val2` when `op = .eq`, `AUD-27`). -/
theorem stepOp2_complete (n : Nat) (h : H) (env : Env VestaFp)
    (active : Lin VestaFp) (opPtr v1 v2 : Ptr (Lin VestaFp))
    (op : Op2) (val1 val2 : Val)
    (hw1 : Val.WellFormed val1) (hw2 : Val.WellFormed val2)
    (hs1 : Val.ShortSyms val1) (hs2 : Val.ShortSyms val2)
    (hact : active.eval env = 1)
    (hop : evalShape (In := Ptr) env opPtr = VM.op2Ptr op)
    (hv1 : evalShape (In := Ptr) env v1 = encodeVal val1)
    (hv2 : evalShape (In := Ptr) env v2 = encodeVal val2)
    (hh : Honest h env n ((stepOp2 (H := H) active opPtr v1 v2).ops n)) :
    ConstraintsHold env ((stepOp2 (H := H) active opPtr v1 v2).ops n) ∧
    (let out := evalShape (In := Both Ptr Single) env
        ((stepOp2 (H := H) active opPtr v1 v2).output n)
      match evalOp2 op val1 val2 with
      | .ok v' => (out.2 = 0 ∧ out.1 = encodeVal v') ∨
          HasLane1Collision (valQueries val1 ++ valQueries val2)
      | .error => out.2 = 1) := by
  have hpre : (stepOp2PtrSpec (H := H)).pre
      (evalShape (In := Quad Single Ptr Ptr Ptr) env (active, opPtr, v1, v2)) := by
    simp only [stepOp2PtrSpec, stepOp2PtrPre, evalShape_both, evalShape_single]
    refine ⟨by rw [hact]; exact IsBool.one, fun _ => ?_⟩
    rw [hv1, hv2]
    exact ⟨encodeVal_u64_bound val1, encodeVal_u64_bound val2⟩
  have hc := stepOp2Ptr_complete n h env (active, opPtr, v1, v2) hpre trivial hh
  exact ⟨hc, stepOp2_sound n env active opPtr v1 v2 op val1 val2 hw1 hw2 hs1 hs2 hact hop hv1 hv2 hc⟩

end StepOp2

end LurkProofs.VM
