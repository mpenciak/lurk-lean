module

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

@[expose] public section

namespace LurkProofs.VM

open Lurk Lurk.Lang Lurk.VM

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

/-- Step through `let out ← main x; f out` in an honest-output proof, providing both `S.post`
and the `Honest` witness for the prefix `main x`. -/
theorem bind_honest_step {F H : Type} [FieldModel F] {In Out : Type → Type}
    [Shape In] [Shape Out] {main : In (Lin F) → Circuit F H (Out (Lin F))}
    {S : Spec F H In Out}
    (hi : Implements main S)
    {β : Type} {f : Out (Lin F) → Circuit F H β} {P : β → Prop}
    {n : Nat} {h : H} {env : Env F} {x : In (Lin F)}
    (hh : Honest h env n ((main x >>= f).ops n))
    (hpre : S.pre (evalShape env x))
    (hadv : S.advice h (evalShape env x))
    (hcont : ∀ (out : Out (Lin F)) (m : Nat),
      out = (main x).output n →
      Honest h env n ((main x).ops n) →
      S.post (evalShape env x) (evalShape env out) →
      Honest h env m ((f out).ops m) →
      P ((f out).output m)) :
    P ((main x >>= f).output n) := by
  simp only [Circuit.ops_bind, honest_append, Circuit.allocCount_ops, Circuit.output_bind] at hh ⊢
  have hc1 := hi.complete n h env x hpre hadv hh.1
  have hpost := hi.sound n env x hpre hc1
  exact hcont ((main x).output n) (n + (main x).size n) rfl hh.1 hpost hh.2

/-- First-order causality bind step when the intermediate result is a `Ptr (Lin F)`. -/
theorem causal_bind_ptr {F H β : Type} {n : Nat} {c : Circuit F H (Ptr (Lin F))}
    {f : Ptr (Lin F) → Circuit F H β} {Q : Nat → β → Prop}
    (hc : OpsCausal n (c.ops n) ∧ AllWires.all (T := Ptr) (Lin.auxBelow (n + c.size n)) (c.output n))
    (hf : ∀ m (p : Ptr (Lin F)), n ≤ m → AllWires.all (T := Ptr) (Lin.auxBelow m) p →
      OpsCausal m ((f p).ops m) ∧ Q (m + (f p).size m) ((f p).output m)) :
    OpsCausal n ((Bind.bind c f).ops n) ∧
      Q (n + (Bind.bind c f).size n) ((Bind.bind c f).output n) :=
  causal_bind (P := fun m p => AllWires.all (T := Ptr) (Lin.auxBelow m) p) hc hf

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

theorem poseidonHashPtrsCompact_query_mem {H : Type} (n : Nat) (env : Env VestaFp)
    (a b : Ptr (Lin VestaFp)) :
    pairPermInput (evalShape (In := Ptr) env a) (evalShape (In := Ptr) env b) ∈
      circuitPoseidonQueries env ((poseidonHashPtrsCompact (H := H) Lang.poseidonT5Params a b).ops n) := by
  unfold poseidonHashPtrsCompact
  refine mem_circuitPoseidonQueries_scope ?_
  rw [Circuit.ops_bind]
  refine mem_circuitPoseidonQueries_append_left ?_
  simpa [pairPermInput, evalShape_ptr, Lin.eval_const] using
    poseidonPermCompactGadget_query_mem (H := H) n env
      #v[.const ((DomainTag.merkleArity4 : Nat) : VestaFp), a.tag, a.hash, b.tag, b.hash]
      (Or.inl (by simp))

theorem poseidonCommHashCompact_query_mem {H : Type} (n : Nat) (env : Env VestaFp)
    (secret : Lin VestaFp) (payload : Ptr (Lin VestaFp)) :
    commPermInput (secret.eval env) (evalShape (In := Ptr) env payload) ∈
      circuitPoseidonQueries env
        ((poseidonCommHashCompact (H := H) Lang.poseidonT5Params secret payload).ops n) := by
  unfold poseidonCommHashCompact
  refine mem_circuitPoseidonQueries_scope ?_
  rw [Circuit.ops_bind]
  refine mem_circuitPoseidonQueries_append_left ?_
  simpa [commPermInput, evalShape_ptr, Lin.eval_const, Lin.eval_zero] using
    poseidonPermCompactGadget_query_mem (H := H) n env
      #v[.const ((DomainTag.lurkCommTag : Nat) : VestaFp), secret, payload.tag, payload.hash, 0]
      (Or.inr (Or.inl (by simp)))

theorem condUnconsHash_query_mem {H : Type} (proj : H → Store) (n : Nat) (env : Env VestaFp)
    (active pHash : Lin VestaFp) :
    let out := evalShape (In := Both Ptr Ptr) env
      ((condUnconsHash (H := H) proj Lang.poseidonT5Params active pHash).output n)
    pairPermInput out.1 out.2 ∈
      circuitPoseidonQueries env
        ((condUnconsHash (H := H) proj Lang.poseidonT5Params active pHash).ops n) := by
  dsimp only [condUnconsHash]
  rw [output_scope]
  refine mem_circuitPoseidonQueries_scope ?_
  simp only [Circuit.ops_bind, Circuit.output_bind, Circuit.output_pure]
  refine mem_circuitPoseidonQueries_append_right ?_
  refine mem_circuitPoseidonQueries_append_left ?_
  exact poseidonHashPtrsCompact_query_mem (H := H) _ env _ _

theorem condUnconsPair_query_mem {H : Type} (proj : H → Store) (n : Nat) (env : Env VestaFp)
    (active : Lin VestaFp) (expectedTag : VestaFp) (p : Ptr (Lin VestaFp)) :
    let out := evalShape (In := Both Ptr Ptr) env
      ((condUnconsPair (H := H) proj Lang.poseidonT5Params active expectedTag p).output n)
    pairPermInput out.1 out.2 ∈
      circuitPoseidonQueries env
        ((condUnconsPair (H := H) proj Lang.poseidonT5Params active expectedTag p).ops n) := by
  dsimp only [condUnconsPair]
  rw [output_scope]
  refine mem_circuitPoseidonQueries_scope ?_
  simp only [Circuit.ops_bind, Circuit.output_bind, Circuit.output_pure]
  refine mem_circuitPoseidonQueries_append_right ?_
  refine mem_circuitPoseidonQueries_append_left ?_
  exact poseidonHashPtrsCompact_query_mem (H := H) _ env _ _

/-- Like `bind_sound_step`, while forwarding a query-inclusion witness `hqs` to the continuation. -/
theorem bind_sound_step_q {H : Type} {In Out : Type → Type} [Shape In] [Shape Out]
    {main : In (Lin VestaFp) → Circuit VestaFp H (Out (Lin VestaFp))}
    {S : Spec VestaFp H In Out}
    (hs : Sound main S)
    {β : Type} {f : Out (Lin VestaFp) → Circuit VestaFp H β} {P : β → Prop}
    {n : Nat} {env : Env VestaFp} {x : In (Lin VestaFp)}
    {qs : List (Vector VestaFp 5)}
    (hc : ConstraintsHold env ((main x >>= f).ops n))
    (hqs : ∀ q ∈ circuitPoseidonQueries env ((main x >>= f).ops n), q ∈ qs)
    (hpre : S.pre (evalShape env x))
    (hcont : ∀ (out : Out (Lin VestaFp)) (m : Nat),
      S.post (evalShape env x) (evalShape env out) →
      ConstraintsHold env ((f out).ops m) →
      (∀ q ∈ circuitPoseidonQueries env ((f out).ops m), q ∈ qs) →
      P ((f out).output m)) :
    P ((main x >>= f).output n) := by
  simp only [Circuit.ops_bind, constraintsHold_append, Circuit.output_bind] at hc hqs ⊢
  exact hcont _ _ (hs n env x hpre hc.1) hc.2
    (fun q hq => hqs q (mem_circuitPoseidonQueries_append_right hq))

/-- Like `bind_sound_step_q`, additionally passing `ConstraintsHold` and query-inclusion for the
prefix gadget `main x` itself. -/
theorem bind_sound_step_q_self {H : Type} {In Out : Type → Type} [Shape In] [Shape Out]
    {main : In (Lin VestaFp) → Circuit VestaFp H (Out (Lin VestaFp))}
    {S : Spec VestaFp H In Out}
    (hs : Sound main S)
    {β : Type} {f : Out (Lin VestaFp) → Circuit VestaFp H β} {P : β → Prop}
    {n : Nat} {env : Env VestaFp} {x : In (Lin VestaFp)}
    {qs : List (Vector VestaFp 5)}
    (hc : ConstraintsHold env ((main x >>= f).ops n))
    (hqs : ∀ q ∈ circuitPoseidonQueries env ((main x >>= f).ops n), q ∈ qs)
    (hpre : S.pre (evalShape env x))
    (hcont : ∀ (out : Out (Lin VestaFp)) (m : Nat),
      out = (main x).output n →
      ConstraintsHold env ((main x).ops n) →
      (∀ q ∈ circuitPoseidonQueries env ((main x).ops n), q ∈ qs) →
      S.post (evalShape env x) (evalShape env out) →
      ConstraintsHold env ((f out).ops m) →
      (∀ q ∈ circuitPoseidonQueries env ((f out).ops m), q ∈ qs) →
      P ((f out).output m)) :
    P ((main x >>= f).output n) := by
  simp only [Circuit.ops_bind, constraintsHold_append, Circuit.output_bind] at hc hqs ⊢
  exact hcont _ _ rfl hc.1
    (fun q hq => hqs q (mem_circuitPoseidonQueries_append_left hq))
    (hs n env x hpre hc.1) hc.2
    (fun q hq => hqs q (mem_circuitPoseidonQueries_append_right hq))

theorem condUnconsOrHash_query_mem {H : Type} (proj : H → Store) (n : Nat) (env : Env VestaFp)
    (activeUncons pHash : Lin VestaFp) (a b : Ptr (Lin VestaFp))
    (hact : activeUncons.eval env = 1)
    (hc : ConstraintsHold env
      ((condUnconsOrHash (H := H) proj Lang.poseidonT5Params activeUncons pHash a b).ops n)) :
    let out := evalShape (In := Both Ptr (Both Ptr Single)) env
      ((condUnconsOrHash (H := H) proj Lang.poseidonT5Params activeUncons pHash a b).output n)
    pairPermInput out.1 out.2.1 ∈
      circuitPoseidonQueries env
        ((condUnconsOrHash (H := H) proj Lang.poseidonT5Params activeUncons pHash a b).ops n) := by
  let qs := circuitPoseidonQueries env
    ((condUnconsOrHash (H := H) proj Lang.poseidonT5Params activeUncons pHash a b).ops n)
  have hqs0 : ∀ q ∈ circuitPoseidonQueries env
      ((condUnconsOrHash (H := H) proj Lang.poseidonT5Params activeUncons pHash a b).ops n), q ∈ qs :=
    fun _ h => h
  let P : Ptr (Lin VestaFp) × Ptr (Lin VestaFp) × Lin VestaFp → Prop := fun res =>
    let out := evalShape (In := Both Ptr (Both Ptr Single)) env res
    pairPermInput out.1 out.2.1 ∈ qs
  change P ((condUnconsOrHash (H := H) proj Lang.poseidonT5Params activeUncons pHash a b).output n)
  dsimp only [condUnconsOrHash] at hc hqs0 ⊢
  rw [output_scope]
  rw [constraintsHold_scope] at hc
  have hqs1 : ∀ q ∈ circuitPoseidonQueries env _, q ∈ qs :=
    fun q hq => hqs0 q (mem_circuitPoseidonQueries_scope hq)
  rw [Circuit.ops_bind, constraintsHold_append] at hc
  rw [Circuit.ops_bind] at hqs1
  rw [Circuit.output_bind]
  have hc' := hc.2
  have hqs' : ∀ q ∈ circuitPoseidonQueries env _, q ∈ qs :=
    fun q hq => hqs1 q (mem_circuitPoseidonQueries_append_right hq)
  generalize ((allocN 4 _).output n) = w at hc' hqs' ⊢
  generalize (n + (allocN 4 _).size n) = m at hc' hqs' ⊢
  have hactB : IsBool (activeUncons.eval env) := by rw [hact]; exact IsBool.one
  refine bind_sound_step_q (P := P) (x := (activeUncons, w[0], a.tag))
    (select_sound (F := VestaFp) (H := H)) hc' hqs'
    (by simpa [selectSpec] using hactB) fun in1 _ hs1 hc' hqs' => ?_
  refine bind_sound_step_q (P := P) (x := (activeUncons, w[1], a.hash))
    (select_sound (F := VestaFp) (H := H)) hc' hqs'
    (by simpa [selectSpec] using hactB) fun in2 _ hs2 hc' hqs' => ?_
  refine bind_sound_step_q (P := P) (x := (activeUncons, w[2], b.tag))
    (select_sound (F := VestaFp) (H := H)) hc' hqs'
    (by simpa [selectSpec] using hactB) fun in3 _ hs3 hc' hqs' => ?_
  refine bind_sound_step_q (P := P) (x := (activeUncons, w[3], b.hash))
    (select_sound (F := VestaFp) (H := H)) hc' hqs'
    (by simpa [selectSpec] using hactB) fun in4 m4 hs4 hc' hqs' => ?_
  simp only [selectSpec, evalShape_both, evalShape_single, hact, ↓reduceIte] at hs1 hs2 hs3 hs4
  rw [Circuit.ops_bind] at hqs'
  rw [Circuit.output_bind, Circuit.output_bind, Circuit.output_pure]
  dsimp only [P, evalShape_both, evalShape_ptr]
  have hmem := poseidonHashPtrsCompact_query_mem (H := H) m4 env ⟨in1, in2⟩ ⟨in3, in4⟩
  have hmem' := hqs' _ (mem_circuitPoseidonQueries_append_left hmem)
  change #v[((DomainTag.merkleArity4 : Nat) : VestaFp), (w[0]).eval env, (w[1]).eval env,
    (w[2]).eval env, (w[3]).eval env] ∈ qs
  simpa only [pairPermInput, evalShape_ptr, hs1, hs2, hs3, hs4] using hmem'

theorem condOp1Poseidon_query_mem {H : Type} (proj : H → Store) (n : Nat) (env : Env VestaFp)
    (isCarCdr opCommit activeConsUnpack activeOpenComm : Lin VestaFp) (v : Ptr (Lin VestaFp))
    (_hCarB : IsBool (isCarCdr.eval env)) (hComB : IsBool (opCommit.eval env))
    (hc : ConstraintsHold env
      ((condOp1Poseidon (H := H) proj Lang.poseidonT5Params isCarCdr opCommit activeConsUnpack
        activeOpenComm v).ops n)) :
    let out := evalShape (In := Both Ptr (Both Ptr (Both Single (Both Single Ptr)))) env
      ((condOp1Poseidon (H := H) proj Lang.poseidonT5Params isCarCdr opCommit activeConsUnpack
        activeOpenComm v).output n)
    (isCarCdr.eval env = 1 → opCommit.eval env = 0 →
      pairPermInput out.1 out.2.1 ∈
        circuitPoseidonQueries env
          ((condOp1Poseidon (H := H) proj Lang.poseidonT5Params isCarCdr opCommit activeConsUnpack
            activeOpenComm v).ops n)) ∧
    (isCarCdr.eval env = 0 → opCommit.eval env = 0 →
      commPermInput out.2.2.2.1 out.2.2.2.2 ∈
        circuitPoseidonQueries env
          ((condOp1Poseidon (H := H) proj Lang.poseidonT5Params isCarCdr opCommit activeConsUnpack
            activeOpenComm v).ops n)) := by
  let qs := circuitPoseidonQueries env
    ((condOp1Poseidon (H := H) proj Lang.poseidonT5Params isCarCdr opCommit activeConsUnpack
      activeOpenComm v).ops n)
  have hqs0 : ∀ q ∈ circuitPoseidonQueries env
      ((condOp1Poseidon (H := H) proj Lang.poseidonT5Params isCarCdr opCommit activeConsUnpack
        activeOpenComm v).ops n), q ∈ qs :=
    fun _ h => h
  let P : Ptr (Lin VestaFp) × Ptr (Lin VestaFp) × Lin VestaFp × Lin VestaFp × Ptr (Lin VestaFp) → Prop :=
    fun res =>
      let out := evalShape (In := Both Ptr (Both Ptr (Both Single (Both Single Ptr)))) env res
      (isCarCdr.eval env = 1 → opCommit.eval env = 0 → pairPermInput out.1 out.2.1 ∈ qs) ∧
      (isCarCdr.eval env = 0 → opCommit.eval env = 0 → commPermInput out.2.2.2.1 out.2.2.2.2 ∈ qs)
  change P ((condOp1Poseidon (H := H) proj Lang.poseidonT5Params isCarCdr opCommit activeConsUnpack
    activeOpenComm v).output n)
  dsimp only [condOp1Poseidon] at hc hqs0 ⊢
  rw [output_scope]
  rw [constraintsHold_scope] at hc
  have hqs1 : ∀ q ∈ circuitPoseidonQueries env _, q ∈ qs :=
    fun q hq => hqs0 q (mem_circuitPoseidonQueries_scope hq)
  rw [Circuit.ops_bind, constraintsHold_append] at hc
  rw [Circuit.ops_bind] at hqs1
  rw [Circuit.output_bind]
  have hc' := hc.2
  have hqs' : ∀ q ∈ circuitPoseidonQueries env _, q ∈ qs :=
    fun q hq => hqs1 q (mem_circuitPoseidonQueries_append_right hq)
  generalize ((allocN 4 _).output n) = w at hc' hqs' ⊢
  generalize (n + (allocN 4 _).size n) = m at hc' hqs' ⊢
  refine bind_sound_step_q (P := P) (x := (opCommit, 0, w[0]))
    (select_sound (F := VestaFp) (H := H)) hc' hqs'
    (by simpa [selectSpec] using hComB) fun lane1 _ hs1 hc' hqs' => ?_
  refine bind_sound_step_q (P := P) (x := (opCommit, v.tag, w[1]))
    (select_sound (F := VestaFp) (H := H)) hc' hqs'
    (by simpa [selectSpec] using hComB) fun lane2 _ hs2 hc' hqs' => ?_
  refine bind_sound_step_q (P := P) (x := (opCommit, v.hash, w[2]))
    (select_sound (F := VestaFp) (H := H)) hc' hqs'
    (by simpa [selectSpec] using hComB) fun lane3 _ hs3 hc' hqs' => ?_
  refine bind_sound_step_q (P := P) (x := (isCarCdr, w[3]))
    (mul_verified (F := VestaFp) (H := H)).sound hc' hqs'
    trivial fun lane4 m4 hm4 _ hqs' => ?_
  simp only [selectSpec, mulSpec, evalShape_both, evalShape_single, Lin.eval_zero] at hs1 hs2 hs3 hm4
  rw [Circuit.ops_bind] at hqs'
  rw [Circuit.output_bind, Circuit.output_bind, Circuit.output_pure]
  dsimp only [P, evalShape_both, evalShape_single, evalShape_ptr]
  let lane0 : Lin VestaFp :=
    .const ((DomainTag.lurkCommTag : Nat) : VestaFp) +
    .scale ((DomainTag.merkleArity4 : Nat) : VestaFp) isCarCdr -
    .scale ((DomainTag.lurkCommTag : Nat) : VestaFp) isCarCdr
  constructor
  · intro hcar1 hcom0
    have hl0 : lane0.eval env = ((DomainTag.merkleArity4 : Nat) : VestaFp) := by
      simp [lane0, Lin.eval_sub, Lin.eval_add, Lin.eval_const, Lin.eval_scale, hcar1]
    have hmem := poseidonPermCompactGadget_query_mem (H := H) m4 env
      #v[lane0, lane1, lane2, lane3, lane4] (Or.inl hl0)
    have hmem' : #v[lane0.eval env, lane1.eval env, lane2.eval env, lane3.eval env,
        lane4.eval env] ∈ qs :=
      hqs' _ (mem_circuitPoseidonQueries_append_left hmem)
    simp only [hcom0, zero_ne_one, ↓reduceIte] at hs1 hs2 hs3
    simp only [hcar1, one_mul] at hm4
    rw [hl0, hs1, hs2, hs3, hm4] at hmem'
    exact hmem'
  · intro hcar0 hcom0
    have hl0 : lane0.eval env = ((DomainTag.lurkCommTag : Nat) : VestaFp) := by
      simp [lane0, Lin.eval_sub, Lin.eval_add, Lin.eval_const, Lin.eval_scale, hcar0]
    have hmem := poseidonPermCompactGadget_query_mem (H := H) m4 env
      #v[lane0, lane1, lane2, lane3, lane4] (Or.inr (Or.inl hl0))
    have hmem' : #v[lane0.eval env, lane1.eval env, lane2.eval env, lane3.eval env,
        lane4.eval env] ∈ qs :=
      hqs' _ (mem_circuitPoseidonQueries_append_left hmem)
    simp only [hcom0, zero_ne_one, ↓reduceIte] at hs1 hs2 hs3
    simp only [hcar0, zero_mul] at hm4
    rw [hl0, hs1, hs2, hs3, hm4] at hmem'
    exact hmem'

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

theorem condUnconsHash_causal {F H UserH : Type} [PrimeField F] [HasConsPreimage UserH F]
    (proj : H → UserH) (params : PoseidonParams F 5) :
    GadgetCausal (F := F) (H := H) (In := Pair) (Out := Both Ptr Ptr)
      (fun ap => condUnconsHash proj params ap.1 ap.2) := by
  intro n ap hap
  simp only [condUnconsHash, allWires_both, allWires_single, allWires_ptr,
    opsCausal_scope, output_scope, size_scope] at hap ⊢
  have hgen : GenCausal n (fun h env =>
      if ap.1.eval env = 1 then
        match HasConsPreimage.consPreimage (proj h) (ap.2.eval env) with
        | some (a, b) => #v[a.tag, a.hash, b.tag, b.hash]
        | none => #v[(0 : F), 0, 0, 0]
      else
        #v[(0 : F), 0, 0, 0]) :=
    GenCausal.of_lin₂_map (fun h act ph =>
      if act = 1 then
        match HasConsPreimage.consPreimage (proj h) ph with
        | some (a, b) => #v[a.tag, a.hash, b.tag, b.hash]
        | none => #v[(0 : F), 0, 0, 0]
      else
        #v[(0 : F), 0, 0, 0]) hap.1 hap.2
  have hw : OpsCausal n ((allocN 4 fun h env =>
      if ap.1.eval env = 1 then
        match HasConsPreimage.consPreimage (proj h) (ap.2.eval env) with
        | some (a, b) => #v[a.tag, a.hash, b.tag, b.hash]
        | none => #v[(0 : F), 0, 0, 0]
      else
        #v[(0 : F), 0, 0, 0]).ops n) ∧
      ∀ (i : Nat) (hi : i < 4), ((allocN 4 fun h env =>
        if ap.1.eval env = 1 then
          match HasConsPreimage.consPreimage (proj h) (ap.2.eval env) with
          | some (a, b) => #v[a.tag, a.hash, b.tag, b.hash]
          | none => #v[(0 : F), 0, 0, 0]
        else
          #v[(0 : F), 0, 0, 0]).output n)[i].auxBelow
        (n + (allocN 4 fun h env =>
          if ap.1.eval env = 1 then
            match HasConsPreimage.consPreimage (proj h) (ap.2.eval env) with
            | some (a, b) => #v[a.tag, a.hash, b.tag, b.hash]
            | none => #v[(0 : F), 0, 0, 0]
          else
            #v[(0 : F), 0, 0, 0]).size n) := by
    refine ⟨by simpa using hgen, fun i hi => ?_⟩
    simp only [size_allocN, output_allocN, Vector.getElem_ofFn, Lin.auxBelow_var_aux]
    omega
  let Qout : Nat → Ptr (Lin F) × Ptr (Lin F) → Prop := fun m out =>
    (out.1.tag.auxBelow m ∧ out.1.hash.auxBelow m) ∧
      (out.2.tag.auxBelow m ∧ out.2.hash.auxBelow m)
  refine causal_bind_vec (Q := Qout) hw fun m1 w _ hw' => ?_
  let a : Ptr (Lin F) := ⟨w[0], w[1]⟩
  let b : Ptr (Lin F) := ⟨w[2], w[3]⟩
  have hab : AllWires.all (T := Both Ptr Ptr) (Lin.auxBelow m1) (a, b) :=
    ⟨⟨hw' 0 (by omega), hw' 1 (by omega)⟩, ⟨hw' 2 (by omega), hw' 3 (by omega)⟩⟩
  refine causal_bind_lin (Q := Qout)
    (poseidonHashPtrsCompact_causal (F := F) (H := H) params m1 (a, b) hab)
    fun m2 h hm12 _ => ?_
  refine causal_seq (Q := Qout) (by simp [condAssertEq]) fun m3 hm23 => ?_
  have hm13 : m1 ≤ m3 := Nat.le_trans hm12 hm23
  simpa [Qout, a, b] using And.intro
    ⟨(hw' 0 (by omega)).mono hm13, (hw' 1 (by omega)).mono hm13⟩
    ⟨(hw' 2 (by omega)).mono hm13, (hw' 3 (by omega)).mono hm13⟩

theorem condUnconsOrHash_causal {F H UserH : Type} [PrimeField F] [HasConsPreimage UserH F]
    (proj : H → UserH) (params : PoseidonParams F 5) :
    GadgetCausal (F := F) (H := H)
      (In := Both Single (Both Single (Both Ptr Ptr)))
      (Out := Both Ptr (Both Ptr Single))
      (fun inp => condUnconsOrHash proj params inp.1 inp.2.1 inp.2.2.1 inp.2.2.2) := by
  intro n ⟨activeUncons, pHash, a, b⟩ hinp
  simp only [condUnconsOrHash, allWires_both, allWires_single, allWires_ptr,
    opsCausal_scope, output_scope, size_scope] at hinp ⊢
  obtain ⟨hact, hph, ⟨hat, hah⟩, ⟨hbt, hbh⟩⟩ := hinp
  have hgen : GenCausal n (fun h env =>
      if activeUncons.eval env = 1 then
        match HasConsPreimage.consPreimage (proj h) (pHash.eval env) with
        | some (x, y) => #v[x.tag, x.hash, y.tag, y.hash]
        | none => #v[(0 : F), 0, 0, 0]
      else
        #v[(0 : F), 0, 0, 0]) :=
    GenCausal.of_lin₂_map (fun h act ph =>
      if act = 1 then
        match HasConsPreimage.consPreimage (proj h) ph with
        | some (x, y) => #v[x.tag, x.hash, y.tag, y.hash]
        | none => #v[(0 : F), 0, 0, 0]
      else
        #v[(0 : F), 0, 0, 0]) hact hph
  have hw : OpsCausal n ((allocN 4 fun h env =>
      if activeUncons.eval env = 1 then
        match HasConsPreimage.consPreimage (proj h) (pHash.eval env) with
        | some (x, y) => #v[x.tag, x.hash, y.tag, y.hash]
        | none => #v[(0 : F), 0, 0, 0]
      else
        #v[(0 : F), 0, 0, 0]).ops n) ∧
      ∀ (i : Nat) (hi : i < 4), ((allocN 4 fun h env =>
        if activeUncons.eval env = 1 then
          match HasConsPreimage.consPreimage (proj h) (pHash.eval env) with
          | some (x, y) => #v[x.tag, x.hash, y.tag, y.hash]
          | none => #v[(0 : F), 0, 0, 0]
        else
          #v[(0 : F), 0, 0, 0]).output n)[i].auxBelow
        (n + (allocN 4 fun h env =>
          if activeUncons.eval env = 1 then
            match HasConsPreimage.consPreimage (proj h) (pHash.eval env) with
            | some (x, y) => #v[x.tag, x.hash, y.tag, y.hash]
            | none => #v[(0 : F), 0, 0, 0]
          else
            #v[(0 : F), 0, 0, 0]).size n) := by
    refine ⟨by simpa using hgen, fun i hi => ?_⟩
    simp only [size_allocN, output_allocN, Vector.getElem_ofFn, Lin.auxBelow_var_aux]
    omega
  let Qout : Nat → Ptr (Lin F) × Ptr (Lin F) × Lin F → Prop := fun m out =>
    (out.1.tag.auxBelow m ∧ out.1.hash.auxBelow m) ∧
      (out.2.1.tag.auxBelow m ∧ out.2.1.hash.auxBelow m) ∧ out.2.2.auxBelow m
  refine causal_bind_vec (Q := Qout) hw fun m1 w hm1 hw' => ?_
  refine causal_bind_lin (Q := Qout)
    (select_causal (F := F) (H := H) m1 (activeUncons, w[0], a.tag)
      ⟨hact.mono hm1, hw' 0 (by omega), hat.mono hm1⟩) fun m2 in0 hm2 hin0 => ?_
  refine causal_bind_lin (Q := Qout)
    (select_causal (F := F) (H := H) m2 (activeUncons, w[1], a.hash)
      ⟨hact.mono (by omega), (hw' 1 (by omega)).mono (by omega), hah.mono (by omega)⟩) fun m3 in1 hm3 hin1 => ?_
  refine causal_bind_lin (Q := Qout)
    (select_causal (F := F) (H := H) m3 (activeUncons, w[2], b.tag)
      ⟨hact.mono (by omega), (hw' 2 (by omega)).mono (by omega), hbt.mono (by omega)⟩) fun m4 in2 hm4 hin2 => ?_
  refine causal_bind_lin (Q := Qout)
    (select_causal (F := F) (H := H) m4 (activeUncons, w[3], b.hash)
      ⟨hact.mono (by omega), (hw' 3 (by omega)).mono (by omega), hbh.mono (by omega)⟩) fun m5 in3 hm5 hin3 => ?_
  refine causal_bind_lin (Q := Qout)
    (poseidonHashPtrsCompact_causal (F := F) (H := H) params m5 (⟨in0, in1⟩, ⟨in2, in3⟩)
      ⟨⟨hin0.mono (by omega), hin1.mono (by omega)⟩, ⟨hin2.mono (by omega), hin3⟩⟩)
    fun m6 h hm6 hh => ?_
  refine causal_seq (Q := Qout) (by simp [condAssertEq]) fun m7 hm7 => ?_
  simpa [Qout] using And.intro
    ⟨(hw' 0 (by omega)).mono (by omega), (hw' 1 (by omega)).mono (by omega)⟩
    (And.intro ⟨(hw' 2 (by omega)).mono (by omega), (hw' 3 (by omega)).mono (by omega)⟩ (hh.mono hm7))

theorem condOp1Poseidon_causal {F H UserH : Type} [PrimeField F] [HasConsPreimage UserH F]
    [HasCommPreimage UserH F] (proj : H → UserH) (params : PoseidonParams F 5) :
    GadgetCausal (F := F) (H := H)
      (In := Both (Both Single (Triple Single Single Single)) Ptr)
      (Out := Both Ptr (Both Ptr (Triple Single Single Ptr)))
      (fun inp => condOp1Poseidon proj params inp.1.1 inp.1.2.1 inp.1.2.2.1 inp.1.2.2.2 inp.2) := by
  intro n ⟨⟨isCarCdr, opCommit, actCons, actComm⟩, v⟩ hinp
  simp only [condOp1Poseidon, allWires_both, allWires_single, allWires_ptr,
    opsCausal_scope, output_scope, size_scope] at hinp ⊢
  obtain ⟨⟨hcc, hoc, hac, haco⟩, ⟨hvt, hvh⟩⟩ := hinp
  have hgen : GenCausal n (fun h env =>
      if actCons.eval env = 1 then
        match HasConsPreimage.consPreimage (proj h) (v.hash.eval env) with
        | some (a, b) => #v[a.tag, a.hash, b.tag, b.hash]
        | none => #v[(0 : F), 0, 0, 0]
      else if actComm.eval env = 1 then
        match HasCommPreimage.commPreimage (proj h) (v.hash.eval env) with
        | some (s, p) => #v[s, p.tag, p.hash, 0]
        | none => #v[(0 : F), 0, 0, 0]
      else
        #v[(0 : F), 0, 0, 0]) :=
    GenCausal.of_lin₃_map (fun h ac ao vh =>
      if ac = 1 then
        match HasConsPreimage.consPreimage (proj h) vh with
        | some (a, b) => #v[a.tag, a.hash, b.tag, b.hash]
        | none => #v[(0 : F), 0, 0, 0]
      else if ao = 1 then
        match HasCommPreimage.commPreimage (proj h) vh with
        | some (s, p) => #v[s, p.tag, p.hash, 0]
        | none => #v[(0 : F), 0, 0, 0]
      else
        #v[(0 : F), 0, 0, 0]) hac haco hvh
  have hw : OpsCausal n ((allocN 4 fun h env =>
      if actCons.eval env = 1 then
        match HasConsPreimage.consPreimage (proj h) (v.hash.eval env) with
        | some (a, b) => #v[a.tag, a.hash, b.tag, b.hash]
        | none => #v[(0 : F), 0, 0, 0]
      else if actComm.eval env = 1 then
        match HasCommPreimage.commPreimage (proj h) (v.hash.eval env) with
        | some (s, p) => #v[s, p.tag, p.hash, 0]
        | none => #v[(0 : F), 0, 0, 0]
      else
        #v[(0 : F), 0, 0, 0]).ops n) ∧
      ∀ (i : Nat) (hi : i < 4), ((allocN 4 fun h env =>
        if actCons.eval env = 1 then
          match HasConsPreimage.consPreimage (proj h) (v.hash.eval env) with
          | some (a, b) => #v[a.tag, a.hash, b.tag, b.hash]
          | none => #v[(0 : F), 0, 0, 0]
        else if actComm.eval env = 1 then
          match HasCommPreimage.commPreimage (proj h) (v.hash.eval env) with
          | some (s, p) => #v[s, p.tag, p.hash, 0]
          | none => #v[(0 : F), 0, 0, 0]
        else
          #v[(0 : F), 0, 0, 0]).output n)[i].auxBelow
        (n + (allocN 4 fun h env =>
          if actCons.eval env = 1 then
            match HasConsPreimage.consPreimage (proj h) (v.hash.eval env) with
            | some (a, b) => #v[a.tag, a.hash, b.tag, b.hash]
            | none => #v[(0 : F), 0, 0, 0]
          else if actComm.eval env = 1 then
            match HasCommPreimage.commPreimage (proj h) (v.hash.eval env) with
            | some (s, p) => #v[s, p.tag, p.hash, 0]
            | none => #v[(0 : F), 0, 0, 0]
          else
            #v[(0 : F), 0, 0, 0]).size n) := by
    refine ⟨by simpa using hgen, fun i hi => ?_⟩
    simp only [size_allocN, output_allocN, Vector.getElem_ofFn, Lin.auxBelow_var_aux]
    omega
  let Qout : Nat → Ptr (Lin F) × Ptr (Lin F) × Lin F × Lin F × Ptr (Lin F) → Prop := fun m out =>
    (out.1.tag.auxBelow m ∧ out.1.hash.auxBelow m) ∧
      (out.2.1.tag.auxBelow m ∧ out.2.1.hash.auxBelow m) ∧
      out.2.2.1.auxBelow m ∧ out.2.2.2.1.auxBelow m ∧
      (out.2.2.2.2.tag.auxBelow m ∧ out.2.2.2.2.hash.auxBelow m)
  refine causal_bind_vec (Q := Qout) hw fun m1 w hm1 hw' => ?_
  refine causal_bind_lin (Q := Qout)
    (select_causal (F := F) (H := H) m1 (opCommit, 0, w[0])
      ⟨hoc.mono hm1, trivial, hw' 0 (by omega)⟩) fun m2 l1 hm2 hl1 => ?_
  refine causal_bind_lin (Q := Qout)
    (select_causal (F := F) (H := H) m2 (opCommit, v.tag, w[1])
      ⟨hoc.mono (by omega), hvt.mono (by omega), (hw' 1 (by omega)).mono (by omega)⟩) fun m3 l2 hm3 hl2 => ?_
  refine causal_bind_lin (Q := Qout)
    (select_causal (F := F) (H := H) m3 (opCommit, v.hash, w[2])
      ⟨hoc.mono (by omega), hvh.mono (by omega), (hw' 2 (by omega)).mono (by omega)⟩) fun m4 l3 hm4 hl3 => ?_
  refine causal_bind_lin (Q := Qout)
    (mul_causal (F := F) (H := H) m4 (isCarCdr, w[3])
      ⟨hcc.mono (by omega), (hw' 3 (by omega)).mono (by omega)⟩) fun m5 l4 hm5 hl4 => ?_
  have hst : AllWires.all (T := Vec 5) (Lin.auxBelow m5)
      #v[.const (DomainTag.lurkCommTag : F) +
         .scale (DomainTag.merkleArity4 : F) isCarCdr -
         .scale (DomainTag.lurkCommTag : F) isCarCdr, l1, l2, l3, l4] := by
    intro i hi
    match i with
    | 0 => exact ⟨⟨trivial, hcc.mono (by omega)⟩, hcc.mono (by omega)⟩
    | 1 => exact hl1.mono (by omega)
    | 2 => exact hl2.mono (by omega)
    | 3 => exact hl3.mono (by omega)
    | 4 => exact hl4
  refine causal_bind_vec (Q := Qout)
    (poseidonPermCompactGadget_causal (F := F) (H := H) params m5 _ hst) fun m6 out hm6 hout => ?_
  refine causal_seq (Q := Qout) (by simp [condAssertEq]) fun m7 hm7 => ?_
  simpa [Qout] using And.intro
    ⟨(hw' 0 (by omega)).mono (by omega), (hw' 1 (by omega)).mono (by omega)⟩
    (And.intro
      ⟨(hw' 2 (by omega)).mono (by omega), (hw' 3 (by omega)).mono (by omega)⟩
      ⟨(hout 1 (by omega)).mono hm7, (hw' 0 (by omega)).mono (by omega),
        (hw' 1 (by omega)).mono (by omega), (hw' 2 (by omega)).mono (by omega)⟩)

theorem condOp2Poseidon_causal {F H : Type} [PrimeField F] (params : PoseidonParams F 5) :
    GadgetCausal (F := F) (H := H)
      (In := Triple Single Ptr Ptr) (Out := Single)
      (fun inp => condOp2Poseidon params inp.1 inp.2.1 inp.2.2) := by
  intro n ⟨opCons, v1, v2⟩ hinp
  simp only [condOp2Poseidon, allWires_both, allWires_single, allWires_ptr,
    opsCausal_scope, output_scope, size_scope] at hinp ⊢
  obtain ⟨hoc, ⟨hv1t, hv1h⟩, ⟨hv2t, hv2h⟩⟩ := hinp
  let Qout : Nat → Lin F → Prop := fun m out => out.auxBelow m
  refine causal_bind_lin (Q := Qout)
    (select_causal (F := F) (H := H) n (opCons, v1.tag, v1.hash) ⟨hoc, hv1t, hv1h⟩) fun m1 l1 hm1 hl1 => ?_
  refine causal_bind_lin (Q := Qout)
    (select_causal (F := F) (H := H) m1 (opCons, v1.hash, v2.tag)
      ⟨hoc.mono hm1, hv1h.mono hm1, hv2t.mono hm1⟩) fun m2 l2 hm2 hl2 => ?_
  refine causal_bind_lin (Q := Qout)
    (select_causal (F := F) (H := H) m2 (opCons, v2.tag, v2.hash)
      ⟨hoc.mono (by omega), hv2t.mono (by omega), hv2h.mono (by omega)⟩) fun m3 l3 hm3 hl3 => ?_
  refine causal_bind_lin (Q := Qout)
    (mul_causal (F := F) (H := H) m3 (opCons, v2.hash)
      ⟨hoc.mono (by omega), hv2h.mono (by omega)⟩) fun m4 l4 hm4 hl4 => ?_
  have hst : AllWires.all (T := Vec 5) (Lin.auxBelow m4)
      #v[.const (DomainTag.lurkCommTag : F) +
         .scale (DomainTag.merkleArity4 : F) opCons -
         .scale (DomainTag.lurkCommTag : F) opCons, l1, l2, l3, l4] := by
    intro i hi
    match i with
    | 0 => exact ⟨⟨trivial, hoc.mono (by omega)⟩, hoc.mono (by omega)⟩
    | 1 => exact hl1.mono (by omega)
    | 2 => exact hl2.mono (by omega)
    | 3 => exact hl3.mono (by omega)
    | 4 => exact hl4
  refine causal_bind_vec (Q := Qout)
    (poseidonPermCompactGadget_causal (F := F) (H := H) params m4 _ hst) fun m5 out hm5 hout => ?_
  exact ⟨by simp, by simpa [Qout] using hout 1 (by omega)⟩

theorem u64ArithPool_causal {F H : Type} [PrimeField F] (hmod : 2 ^ 129 ≤ PrimeField.modulus F) :
    GadgetCausal (F := F) (H := H)
      (In := Both (Both Single (Triple Single Single Single)) (Both Single (Triple Single Single Single)))
      (Out := Triple Single Single Single)
      (fun inp => u64ArithPool inp.1.1 inp.1.2.1 inp.1.2.2.1 inp.1.2.2.2
        inp.2.1 inp.2.2.1 inp.2.2.2.1 inp.2.2.2.2) := by
  intro n ⟨⟨actAdd, actSub, actMul, actDiv⟩, ⟨a, b, subA, subB⟩⟩ hinp
  simp only [u64ArithPool, allWires_both, allWires_single,
    opsCausal_scope, output_scope, size_scope, decide_eq_true hmod, Lurk.guard_true] at hinp ⊢
  obtain ⟨⟨hA, hS, hM, hD⟩, ⟨ha, hb, hsA, hsB⟩⟩ := hinp
  let Qout : Nat → Lin F × Lin F × Lin F → Prop := fun m out =>
    out.1.auxBelow m ∧ out.2.1.auxBelow m ∧ out.2.2.auxBelow m
  refine causal_seq (Q := Qout) (by simp) fun m0 hm0 => ?_
  refine causal_bind_lin (Q := Qout)
    (mul_causal (F := F) (H := H) m0 (actAdd + actSub + actMul + actDiv, a)
      ⟨⟨⟨⟨hA.mono hm0, hS.mono hm0⟩, hM.mono hm0⟩, hD.mono hm0⟩, ha.mono hm0⟩)
    fun m1 aSafe hm1 haSafe => ?_
  refine causal_bind_lin (Q := Qout)
    (mul_causal (F := F) (H := H) m1 (actAdd + actSub + actMul + actDiv, b)
      ⟨⟨⟨⟨hA.mono (by omega), hS.mono (by omega)⟩, hM.mono (by omega)⟩, hD.mono (by omega)⟩, hb.mono (by omega)⟩)
    fun m2 bSafe0 hm2 hbSafe0 => ?_
  refine causal_bind_lin (Q := Qout)
    (mul_causal (F := F) (H := H) m2 (actSub, subA)
      ⟨hS.mono (by omega), hsA.mono (by omega)⟩)
    fun m3 subASafe hm3 hsubASafe => ?_
  refine causal_bind_lin (Q := Qout)
    (mul_causal (F := F) (H := H) m3 (actSub, subB)
      ⟨hS.mono (by omega), hsB.mono (by omega)⟩)
    fun m4 subBSafe hm4 hsubBSafe => ?_
  refine causal_bind_lin (Q := Qout)
    (select_causal (F := F) (H := H) m4 (actDiv, b, 1)
      ⟨hD.mono (by omega), hb.mono (by omega), trivial⟩)
    fun m5 bDivSafe hm5 hbDivSafe => ?_
  have hgen : GenCausal (H := H) m5 (fun (_ : H) env =>
      if actAdd.eval env = 1 then
        let s := PrimeField.toNat (aSafe.eval env) + PrimeField.toNat (bSafe0.eval env)
        #v[((s % 2 ^ 64 : Nat) : F), (0 : F), ((s / 2 ^ 64 : Nat) : F)]
      else if actSub.eval env = 1 then
        let d := PrimeField.toNat (subASafe.eval env) + 2 ^ 64 - PrimeField.toNat (subBSafe.eval env)
        #v[((d % 2 ^ 64 : Nat) : F), (0 : F), ((d / 2 ^ 64 : Nat) : F)]
      else if actMul.eval env = 1 then
        let p := PrimeField.toNat (aSafe.eval env) * PrimeField.toNat (bSafe0.eval env)
        #v[((p % 2 ^ 64 : Nat) : F), ((p / 2 ^ 64 : Nat) : F), (0 : F)]
      else if actDiv.eval env = 1 then
        let aN := PrimeField.toNat (aSafe.eval env)
        let bN := PrimeField.toNat (bDivSafe.eval env)
        if bN = 0 then #v[(0 : F), 0, 0]
        else #v[((aN / bN : Nat) : F), ((aN % bN : Nat) : F), (0 : F)]
      else #v[(0 : F), 0, 0]) := by
    intro h env₁ env₂ heq
    dsimp only
    rw [show actAdd.eval env₁ = actAdd.eval env₂ from GenCausal.of_lin (hA.mono (by omega)) h env₁ env₂ heq,
        show actSub.eval env₁ = actSub.eval env₂ from GenCausal.of_lin (hS.mono (by omega)) h env₁ env₂ heq,
        show actMul.eval env₁ = actMul.eval env₂ from GenCausal.of_lin (hM.mono (by omega)) h env₁ env₂ heq,
        show actDiv.eval env₁ = actDiv.eval env₂ from GenCausal.of_lin (hD.mono (by omega)) h env₁ env₂ heq,
        show aSafe.eval env₁ = aSafe.eval env₂ from GenCausal.of_lin (haSafe.mono (by omega)) h env₁ env₂ heq,
        show bSafe0.eval env₁ = bSafe0.eval env₂ from GenCausal.of_lin (hbSafe0.mono (by omega)) h env₁ env₂ heq,
        show subASafe.eval env₁ = subASafe.eval env₂ from GenCausal.of_lin (hsubASafe.mono (by omega)) h env₁ env₂ heq,
        show subBSafe.eval env₁ = subBSafe.eval env₂ from GenCausal.of_lin (hsubBSafe.mono (by omega)) h env₁ env₂ heq,
        show bDivSafe.eval env₁ = bDivSafe.eval env₂ from GenCausal.of_lin hbDivSafe h env₁ env₂ heq]
  refine causal_bind_vec (Q := Qout)
    (by
      refine ⟨by simpa using hgen, fun i hi => ?_⟩
      simp only [size_allocN, output_allocN, Vector.getElem_ofFn, Lin.auxBelow_var_aux]
      omega)
    fun m6 w hm6 hw' => ?_
  refine causal_bind_vec (Q := Qout) (toBits_causal (F := F) (H := H) 64 m6 w[0] (hw' 0 (by omega)))
    fun m7 _ hm7 _ => ?_
  refine causal_bind_vec (Q := Qout) (toBits_causal (F := F) (H := H) 64 m7 w[1] ((hw' 1 (by omega)).mono hm7))
    fun m8 _ hm8 _ => ?_
  refine causal_bind_lin (Q := Qout)
    (mul_causal (F := F) (H := H) m8 (actDiv, bDivSafe - (1 : Lin F) - w[1])
      ⟨hD.mono (by omega), ⟨⟨hbDivSafe.mono (by omega), trivial⟩, (hw' 1 (by omega)).mono (by omega)⟩⟩)
    fun m9 divDiff hm9 hdivDiff => ?_
  refine causal_bind_vec (Q := Qout) (toBits_causal (F := F) (H := H) 64 m9 divDiff hdivDiff)
    fun m10 _ hm10 _ => ?_
  refine causal_seq (Q := Qout) (by simp [assertBool]) fun m11 hm11 => ?_
  refine causal_seq (Q := Qout) (by simp [condAssertEq]) fun m12 hm12 => ?_
  refine causal_seq (Q := Qout) (by simp [condAssertEq]) fun m13 hm13 => ?_
  refine causal_bind_lin (Q := Qout)
    (mul_causal (F := F) (H := H) m13 (aSafe, bSafe0)
      ⟨haSafe.mono (by omega), hbSafe0.mono (by omega)⟩) fun m14 _ hm14 _ => ?_
  refine causal_seq (Q := Qout) (by simp [condAssertEq]) fun m15 hm15 => ?_
  refine causal_bind_lin (Q := Qout)
    (mul_causal (F := F) (H := H) m15 (w[0], bDivSafe)
      ⟨(hw' 0 (by omega)).mono (by omega), hbDivSafe.mono (by omega)⟩) fun m16 _ hm16 _ => ?_
  refine causal_seq (Q := Qout) (by simp [condAssertEq]) fun m17 hm17 => ?_
  exact ⟨by simp, by simpa [Qout] using
    ⟨(hw' 0 (by omega)).mono (by omega), (hw' 1 (by omega)).mono (by omega),
      (hw' 2 (by omega)).mono (by omega)⟩⟩

end BasicPtrHelpers

/-! ## Pointer & `StepOut` Mux Gadgets -/

section PtrMuxGadgets

variable {H : Type}

/-! ### `selectPtr` -/

/-- Specification of `selectPtr`: under a boolean selector `cond`, returns `a` if `cond = 1`
and `b` if `cond = 0`. -/
def selectPtrSpec : Spec VestaFp H (Triple Single Ptr Ptr) Ptr where
  pre cab := IsBool cab.1
  post cab out := out = if cab.1 = 1 then cab.2.1 else cab.2.2

theorem selectPtr_sound :
    (selectPtrSpec (H := H)).Sound (fun cab => VM.selectPtr (H := H) cab.1 cab.2.1 cab.2.2) := by
  intro n env ⟨cond, a, b⟩ hpre hc
  simp only [selectPtrSpec, evalShape_both, evalShape_single, evalShape_ptr] at hpre ⊢
  dsimp only [VM.selectPtr] at hc ⊢
  simp only [constraintsHold_scope, output_scope] at hc ⊢
  let P : Ptr (Lin VestaFp) → Prop := fun out =>
    (⟨out.tag.eval env, out.hash.eval env⟩ : Ptr VestaFp) =
      if cond.eval env = 1 then ⟨a.tag.eval env, a.hash.eval env⟩
      else ⟨b.tag.eval env, b.hash.eval env⟩
  refine bind_sound_step (P := P) (x := (cond, a.tag, b.tag))
    (select_sound (F := VestaFp) (H := H)) hc hpre fun tag _ htag hc => ?_
  refine bind_sound_step (P := P) (x := (cond, a.hash, b.hash))
    (select_sound (F := VestaFp) (H := H)) hc hpre fun hash _ hhash _ => ?_
  simp only [selectSpec, evalShape_both, evalShape_single] at htag hhash
  simp only [P, Circuit.output_pure, htag, hhash]
  split_ifs <;> rfl

theorem selectPtr_complete :
    (selectPtrSpec (H := H)).Complete (fun cab => VM.selectPtr (H := H) cab.1 cab.2.1 cab.2.2) := by
  intro n h env ⟨cond, a, b⟩ hpre _ hh
  simp only [selectPtrSpec, evalShape_both, evalShape_single] at hpre
  dsimp only [VM.selectPtr] at hh ⊢
  simp only [honest_scope, constraintsHold_scope] at hh ⊢
  refine bind_complete_step (x := (cond, a.tag, b.tag))
    (select_implements (F := VestaFp) (H := H)) hh hpre trivial fun tag _ _ hh => ?_
  refine bind_complete_step (x := (cond, a.hash, b.hash))
    (select_implements (F := VestaFp) (H := H)) hh hpre trivial fun hash _ _ _ => ?_
  simp

theorem selectPtr_implements :
    (selectPtrSpec (H := H)).Implements (fun cab => VM.selectPtr (H := H) cab.1 cab.2.1 cab.2.2) :=
  ⟨selectPtr_sound, selectPtr_complete⟩

theorem selectPtr_causal :
    GadgetCausal (F := VestaFp) (H := H) (In := Triple Single Ptr Ptr) (Out := Ptr)
      (fun cab => VM.selectPtr (H := H) cab.1 cab.2.1 cab.2.2) := by
  intro n ⟨cond, a, b⟩ hcab
  simp only [VM.selectPtr, allWires_both, allWires_single, allWires_ptr,
    opsCausal_scope, output_scope, size_scope] at hcab ⊢
  obtain ⟨hc, ⟨hat, hah⟩, ⟨hbt, hbh⟩⟩ := hcab
  let Q : Nat → Ptr (Lin VestaFp) → Prop := fun m p => p.tag.auxBelow m ∧ p.hash.auxBelow m
  refine causal_bind_lin (Q := Q)
    (select_causal (F := VestaFp) (H := H) n (cond, a.tag, b.tag) ⟨hc, hat, hbt⟩)
    fun m1 tag hm1 htag => ?_
  refine causal_bind_lin (Q := Q)
    (select_causal (F := VestaFp) (H := H) m1 (cond, a.hash, b.hash)
      ⟨hc.mono hm1, hah.mono hm1, hbh.mono hm1⟩)
    fun m2 hash hm2 hhash => ?_
  exact ⟨by simp, by simpa [Q] using ⟨htag.mono hm2, hhash⟩⟩

theorem selectPtr_verified :
    (selectPtrSpec (H := H)).Verified (fun cab => VM.selectPtr (H := H) cab.1 cab.2.1 cab.2.2) :=
  ⟨selectPtr_implements, selectPtr_causal⟩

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
    (cases.map fun p => (p.1, p.2.tag)).map (evalShape (In := Pair) env) =
      (evalShape (In := ListOf (Both Single Ptr)) env cases).map fun p => (p.1, p.2.tag) := by
  simp [map_evalShape_ptrCase, List.map_map, Function.comp_def]

private theorem map_hash_evalShape (env : Env VestaFp)
    (cases : List (Lin VestaFp × Ptr (Lin VestaFp))) :
    (cases.map fun p => (p.1, p.2.hash)).map (evalShape (In := Pair) env) =
      (evalShape (In := ListOf (Both Single Ptr)) env cases).map fun p => (p.1, p.2.hash) := by
  simp [map_evalShape_ptrCase, List.map_map, Function.comp_def]

/-- Specification of `caseSelectPtr`: unconditionally computes `weightedSumPtr cases`. -/
def caseSelectPtrSpec : Spec VestaFp H (ListOf (Both Single Ptr)) Ptr where
  post cases out := out = weightedSumPtr cases

theorem caseSelectPtr_sound :
    (caseSelectPtrSpec (H := H)).Sound (caseSelectPtr (H := H)) := by
  intro n env cases _ hc
  simp only [caseSelectPtrSpec]
  dsimp only [caseSelectPtr] at hc ⊢
  simp only [constraintsHold_scope, output_scope] at hc ⊢
  let P : Ptr (Lin VestaFp) → Prop := fun out =>
    evalShape (In := Ptr) env out =
      weightedSumPtr (evalShape (In := ListOf (Both Single Ptr)) env cases)
  refine bind_sound_step (P := P) (x := cases.map fun p => (p.1, p.2.tag))
    (caseSelect_implements (F := VestaFp) (H := H)).sound hc trivial fun tag _ htag hc => ?_
  refine bind_sound_step (P := P) (x := cases.map fun p => (p.1, p.2.hash))
    (caseSelect_implements (F := VestaFp) (H := H)).sound hc trivial fun hash _ hhash _ => ?_
  simp only [caseSelectSpec, evalShape_listOf, evalShape_single] at htag hhash
  rw [map_tag_evalShape] at htag
  rw [map_hash_evalShape] at hhash
  simp only [P, Circuit.output_pure, evalShape_ptr, weightedSumPtr, htag, hhash]

theorem caseSelectPtr_complete :
    (caseSelectPtrSpec (H := H)).Complete (caseSelectPtr (H := H)) := by
  intro n h env cases _ _ hh
  dsimp only [caseSelectPtr] at hh ⊢
  simp only [honest_scope, constraintsHold_scope] at hh ⊢
  refine bind_complete_step (x := cases.map fun p => (p.1, p.2.tag))
    (caseSelect_implements (F := VestaFp) (H := H)) hh trivial trivial fun _ _ _ hh => ?_
  refine bind_complete_step (x := cases.map fun p => (p.1, p.2.hash))
    (caseSelect_implements (F := VestaFp) (H := H)) hh trivial trivial fun _ _ _ _ => ?_
  simp

theorem caseSelectPtr_implements :
    (caseSelectPtrSpec (H := H)).Implements (caseSelectPtr (H := H)) :=
  ⟨caseSelectPtr_sound, caseSelectPtr_complete⟩

theorem caseSelectPtr_causal :
    GadgetCausal (F := VestaFp) (H := H) (In := ListOf (Both Single Ptr)) (Out := Ptr)
      (caseSelectPtr (H := H)) := by
  intro n cases hcases
  simp only [caseSelectPtr, allWires_listOf, allWires_both, allWires_single, allWires_ptr,
    opsCausal_scope, output_scope, size_scope] at hcases ⊢
  let Q : Nat → Ptr (Lin VestaFp) → Prop := fun m p => p.tag.auxBelow m ∧ p.hash.auxBelow m
  have htag_in : AllWires.all (T := ListOf Pair) (Lin.auxBelow n)
      (cases.map fun p => (p.1, p.2.tag)) := by
    intro q hq
    simp only [List.mem_map] at hq
    obtain ⟨p, hp, rfl⟩ := hq
    exact ⟨(hcases p hp).1, (hcases p hp).2.1⟩
  refine causal_bind_lin (Q := Q)
    (caseSelect_causal (F := VestaFp) (H := H) n _ htag_in) fun m1 tag hm1 htag => ?_
  have hhash_in : AllWires.all (T := ListOf Pair) (Lin.auxBelow m1)
      (cases.map fun p => (p.1, p.2.hash)) := by
    intro q hq
    simp only [List.mem_map] at hq
    obtain ⟨p, hp, rfl⟩ := hq
    exact ⟨(hcases p hp).1.mono hm1, (hcases p hp).2.2.mono hm1⟩
  refine causal_bind_lin (Q := Q)
    (caseSelect_causal (F := VestaFp) (H := H) m1 _ hhash_in) fun m2 hash hm2 hhash => ?_
  exact ⟨by simp, by simpa [Q] using ⟨htag.mono hm2, hhash⟩⟩

theorem caseSelectPtr_verified :
    (caseSelectPtrSpec (H := H)).Verified (caseSelectPtr (H := H)) :=
  ⟨caseSelectPtr_implements, caseSelectPtr_causal⟩

/-- Specification of `caseSelectOneHotPtr`: when `cases` is empty or its condition column sums
to `1`, computes `weightedSumPtr cases`. -/
def caseSelectOneHotPtrSpec : Spec VestaFp H (ListOf (Both Single Ptr)) Ptr where
  pre cases := cases = [] ∨ (cases.map Prod.fst).sum = 1
  post cases out := out = weightedSumPtr cases

theorem caseSelectOneHotPtr_sound :
    (caseSelectOneHotPtrSpec (H := H)).Sound (caseSelectOneHotPtr (H := H)) := by
  intro n env cases hpre hc
  simp only [caseSelectOneHotPtrSpec] at hpre ⊢
  dsimp only [caseSelectOneHotPtr] at hc ⊢
  simp only [constraintsHold_scope, output_scope] at hc ⊢
  have hpre_tag : (caseSelectOneHotSpec (F := VestaFp) (H := H)).pre
      (evalShape (In := ListOf Pair) env (cases.map fun p => (p.1, p.2.tag))) := by
    simp only [caseSelectOneHotSpec, evalShape_listOf]
    rw [map_tag_evalShape]
    rcases hpre with hemp | hsum
    · exact Or.inl (by rw [hemp]; rfl)
    · right
      simpa [List.map_map, Function.comp_def] using hsum
  have hpre_hash : (caseSelectOneHotSpec (F := VestaFp) (H := H)).pre
      (evalShape (In := ListOf Pair) env (cases.map fun p => (p.1, p.2.hash))) := by
    simp only [caseSelectOneHotSpec, evalShape_listOf]
    rw [map_hash_evalShape]
    rcases hpre with hemp | hsum
    · exact Or.inl (by rw [hemp]; rfl)
    · right
      simpa [List.map_map, Function.comp_def] using hsum
  let P : Ptr (Lin VestaFp) → Prop := fun out =>
    evalShape (In := Ptr) env out =
      weightedSumPtr (evalShape (In := ListOf (Both Single Ptr)) env cases)
  refine bind_sound_step (P := P) (x := cases.map fun p => (p.1, p.2.tag))
    (caseSelectOneHot_implements (F := VestaFp) (H := H)).sound hc hpre_tag fun tag _ htag hc => ?_
  refine bind_sound_step (P := P) (x := cases.map fun p => (p.1, p.2.hash))
    (caseSelectOneHot_implements (F := VestaFp) (H := H)).sound hc hpre_hash fun hash _ hhash _ => ?_
  simp only [caseSelectOneHotSpec, evalShape_listOf, evalShape_single] at htag hhash
  rw [map_tag_evalShape] at htag
  rw [map_hash_evalShape] at hhash
  simp only [P, Circuit.output_pure, evalShape_ptr, weightedSumPtr, htag, hhash]

theorem caseSelectOneHotPtr_complete :
    (caseSelectOneHotPtrSpec (H := H)).Complete (caseSelectOneHotPtr (H := H)) := by
  intro n h env cases hpre _ hh
  simp only [caseSelectOneHotPtrSpec] at hpre
  dsimp only [caseSelectOneHotPtr] at hh ⊢
  simp only [honest_scope, constraintsHold_scope] at hh ⊢
  have hpre_tag : (caseSelectOneHotSpec (F := VestaFp) (H := H)).pre
      (evalShape (In := ListOf Pair) env (cases.map fun p => (p.1, p.2.tag))) := by
    simp only [caseSelectOneHotSpec, evalShape_listOf]
    rw [map_tag_evalShape]
    rcases hpre with hemp | hsum
    · exact Or.inl (by rw [hemp]; rfl)
    · right; simpa [List.map_map, Function.comp_def] using hsum
  have hpre_hash : (caseSelectOneHotSpec (F := VestaFp) (H := H)).pre
      (evalShape (In := ListOf Pair) env (cases.map fun p => (p.1, p.2.hash))) := by
    simp only [caseSelectOneHotSpec, evalShape_listOf]
    rw [map_hash_evalShape]
    rcases hpre with hemp | hsum
    · exact Or.inl (by rw [hemp]; rfl)
    · right; simpa [List.map_map, Function.comp_def] using hsum
  refine bind_complete_step (x := cases.map fun p => (p.1, p.2.tag))
    (caseSelectOneHot_implements (F := VestaFp) (H := H)) hh hpre_tag trivial fun _ _ _ hh => ?_
  refine bind_complete_step (x := cases.map fun p => (p.1, p.2.hash))
    (caseSelectOneHot_implements (F := VestaFp) (H := H)) hh hpre_hash trivial fun _ _ _ _ => ?_
  simp

theorem caseSelectOneHotPtr_implements :
    (caseSelectOneHotPtrSpec (H := H)).Implements (caseSelectOneHotPtr (H := H)) :=
  ⟨caseSelectOneHotPtr_sound, caseSelectOneHotPtr_complete⟩

theorem caseSelectOneHotPtr_causal :
    GadgetCausal (F := VestaFp) (H := H) (In := ListOf (Both Single Ptr)) (Out := Ptr)
      (caseSelectOneHotPtr (H := H)) := by
  intro n cases hcases
  simp only [caseSelectOneHotPtr, allWires_listOf, allWires_both, allWires_single, allWires_ptr,
    opsCausal_scope, output_scope, size_scope] at hcases ⊢
  let Q : Nat → Ptr (Lin VestaFp) → Prop := fun m p => p.tag.auxBelow m ∧ p.hash.auxBelow m
  have htag_in : AllWires.all (T := ListOf Pair) (Lin.auxBelow n)
      (cases.map fun p => (p.1, p.2.tag)) := by
    intro q hq
    simp only [List.mem_map] at hq
    obtain ⟨p, hp, rfl⟩ := hq
    exact ⟨(hcases p hp).1, (hcases p hp).2.1⟩
  refine causal_bind_lin (Q := Q)
    (caseSelectOneHot_causal (F := VestaFp) (H := H) n _ htag_in) fun m1 tag hm1 htag => ?_
  have hhash_in : AllWires.all (T := ListOf Pair) (Lin.auxBelow m1)
      (cases.map fun p => (p.1, p.2.hash)) := by
    intro q hq
    simp only [List.mem_map] at hq
    obtain ⟨p, hp, rfl⟩ := hq
    exact ⟨(hcases p hp).1.mono hm1, (hcases p hp).2.2.mono hm1⟩
  refine causal_bind_lin (Q := Q)
    (caseSelectOneHot_causal (F := VestaFp) (H := H) m1 _ hhash_in) fun m2 hash hm2 hhash => ?_
  exact ⟨by simp, by simpa [Q] using ⟨htag.mono hm2, hhash⟩⟩

theorem caseSelectOneHotPtr_verified :
    (caseSelectOneHotPtrSpec (H := H)).Verified (caseSelectOneHotPtr (H := H)) :=
  ⟨caseSelectOneHotPtr_implements, caseSelectOneHotPtr_causal⟩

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

theorem caseSelectOneHotStepOut_sound :
    (caseSelectOneHotStepOutSpec (H := H)).Sound (caseSelectOneHotStepOut (H := H)) := by
  intro n env cases hpre hc
  simp only [caseSelectOneHotStepOutSpec] at hpre ⊢
  dsimp only [caseSelectOneHotStepOut] at hc ⊢
  simp only [constraintsHold_scope, output_scope] at hc ⊢
  have hpre_ctrl : (caseSelectOneHotPtrSpec (H := H)).pre
      (evalShape (In := ListOf (Both Single Ptr)) env (cases.map fun p => (p.1, p.2.ctrl))) := by
    simp only [caseSelectOneHotPtrSpec, map_ctrl_evalShape]
    rcases hpre with hemp | hsum
    · exact Or.inl (by rw [hemp]; rfl)
    · right; simpa [List.map_map, Function.comp_def] using hsum
  have hpre_env : (caseSelectOneHotPtrSpec (H := H)).pre
      (evalShape (In := ListOf (Both Single Ptr)) env (cases.map fun p => (p.1, p.2.env))) := by
    simp only [caseSelectOneHotPtrSpec, map_env_evalShape]
    rcases hpre with hemp | hsum
    · exact Or.inl (by rw [hemp]; rfl)
    · right; simpa [List.map_map, Function.comp_def] using hsum
  have hpre_cont : (caseSelectOneHotPtrSpec (H := H)).pre
      (evalShape (In := ListOf (Both Single Ptr)) env (cases.map fun p => (p.1, p.2.cont))) := by
    simp only [caseSelectOneHotPtrSpec, map_cont_evalShape]
    rcases hpre with hemp | hsum
    · exact Or.inl (by rw [hemp]; rfl)
    · right; simpa [List.map_map, Function.comp_def] using hsum
  have hpre_err : (caseSelectOneHotSpec (F := VestaFp) (H := H)).pre
      (evalShape (In := ListOf Pair) env (cases.map fun p => (p.1, p.2.isErr))) := by
    simp only [caseSelectOneHotSpec, map_isErr_evalShape]
    rcases hpre with hemp | hsum
    · exact Or.inl (by rw [hemp]; rfl)
    · right; simpa [List.map_map, Function.comp_def] using hsum
  let P : StepOut (Lin VestaFp) → Prop := fun out =>
    evalShape (In := StepOut) env out =
      weightedSumStepOut (evalShape (In := ListOf (Both Single StepOut)) env cases)
  refine bind_sound_step (P := P) (x := cases.map fun p => (p.1, p.2.ctrl))
    (caseSelectOneHotPtr_sound (H := H)) hc hpre_ctrl fun ctrl _ hctrl hc => ?_
  refine bind_sound_step (P := P) (x := cases.map fun p => (p.1, p.2.env))
    (caseSelectOneHotPtr_sound (H := H)) hc hpre_env fun env' _ henv hc => ?_
  refine bind_sound_step (P := P) (x := cases.map fun p => (p.1, p.2.cont))
    (caseSelectOneHotPtr_sound (H := H)) hc hpre_cont fun cont _ hcont hc => ?_
  refine bind_sound_step (P := P) (x := cases.map fun p => (p.1, p.2.isErr))
    (caseSelectOneHot_implements (F := VestaFp) (H := H)).sound hc hpre_err fun isErr _ herr _ => ?_
  simp only [caseSelectOneHotPtrSpec, caseSelectOneHotSpec, evalShape_single] at hctrl henv hcont herr
  rw [map_ctrl_evalShape] at hctrl
  rw [map_env_evalShape] at henv
  rw [map_cont_evalShape] at hcont
  rw [map_isErr_evalShape] at herr
  simp only [P, Circuit.output_pure, evalShape_stepOut, weightedSumStepOut, hctrl, henv, hcont, herr]

theorem caseSelectOneHotStepOut_complete :
    (caseSelectOneHotStepOutSpec (H := H)).Complete (caseSelectOneHotStepOut (H := H)) := by
  intro n h env cases hpre _ hh
  simp only [caseSelectOneHotStepOutSpec] at hpre
  dsimp only [caseSelectOneHotStepOut] at hh ⊢
  simp only [honest_scope, constraintsHold_scope] at hh ⊢
  have hpre_ctrl : (caseSelectOneHotPtrSpec (H := H)).pre
      (evalShape (In := ListOf (Both Single Ptr)) env (cases.map fun p => (p.1, p.2.ctrl))) := by
    simp only [caseSelectOneHotPtrSpec, map_ctrl_evalShape]
    rcases hpre with hemp | hsum
    · exact Or.inl (by rw [hemp]; rfl)
    · right; simpa [List.map_map, Function.comp_def] using hsum
  have hpre_env : (caseSelectOneHotPtrSpec (H := H)).pre
      (evalShape (In := ListOf (Both Single Ptr)) env (cases.map fun p => (p.1, p.2.env))) := by
    simp only [caseSelectOneHotPtrSpec, map_env_evalShape]
    rcases hpre with hemp | hsum
    · exact Or.inl (by rw [hemp]; rfl)
    · right; simpa [List.map_map, Function.comp_def] using hsum
  have hpre_cont : (caseSelectOneHotPtrSpec (H := H)).pre
      (evalShape (In := ListOf (Both Single Ptr)) env (cases.map fun p => (p.1, p.2.cont))) := by
    simp only [caseSelectOneHotPtrSpec, map_cont_evalShape]
    rcases hpre with hemp | hsum
    · exact Or.inl (by rw [hemp]; rfl)
    · right; simpa [List.map_map, Function.comp_def] using hsum
  have hpre_err : (caseSelectOneHotSpec (F := VestaFp) (H := H)).pre
      (evalShape (In := ListOf Pair) env (cases.map fun p => (p.1, p.2.isErr))) := by
    simp only [caseSelectOneHotSpec, map_isErr_evalShape]
    rcases hpre with hemp | hsum
    · exact Or.inl (by rw [hemp]; rfl)
    · right; simpa [List.map_map, Function.comp_def] using hsum
  refine bind_complete_step (x := cases.map fun p => (p.1, p.2.ctrl))
    (caseSelectOneHotPtr_implements (H := H)) hh hpre_ctrl trivial fun _ _ _ hh => ?_
  refine bind_complete_step (x := cases.map fun p => (p.1, p.2.env))
    (caseSelectOneHotPtr_implements (H := H)) hh hpre_env trivial fun _ _ _ hh => ?_
  refine bind_complete_step (x := cases.map fun p => (p.1, p.2.cont))
    (caseSelectOneHotPtr_implements (H := H)) hh hpre_cont trivial fun _ _ _ hh => ?_
  refine bind_complete_step (x := cases.map fun p => (p.1, p.2.isErr))
    (caseSelectOneHot_implements (F := VestaFp) (H := H)) hh hpre_err trivial fun _ _ _ _ => ?_
  simp

theorem caseSelectOneHotStepOut_implements :
    (caseSelectOneHotStepOutSpec (H := H)).Implements (caseSelectOneHotStepOut (H := H)) :=
  ⟨caseSelectOneHotStepOut_sound, caseSelectOneHotStepOut_complete⟩

theorem caseSelectOneHotStepOut_causal :
    GadgetCausal (F := VestaFp) (H := H) (In := ListOf (Both Single StepOut)) (Out := StepOut)
      (caseSelectOneHotStepOut (H := H)) := by
  intro n cases hcases
  simp only [caseSelectOneHotStepOut, allWires_listOf, allWires_both, allWires_single,
    allWires_stepOut, opsCausal_scope, output_scope, size_scope] at hcases ⊢
  let Q : Nat → StepOut (Lin VestaFp) → Prop := fun m o =>
    AllWires.all (T := StepOut) (Lin.auxBelow m) o
  have hctrl_in : AllWires.all (T := ListOf (Both Single Ptr)) (Lin.auxBelow n)
      (cases.map fun p => (p.1, p.2.ctrl)) := by
    intro q hq
    simp only [List.mem_map] at hq
    obtain ⟨p, hp, rfl⟩ := hq
    exact ⟨(hcases p hp).1, (hcases p hp).2.1⟩
  refine causal_bind_ptr (Q := Q)
    (caseSelectOneHotPtr_causal (H := H) n _ hctrl_in) fun m1 ctrl hm1 hctrl => ?_
  have henv_in : AllWires.all (T := ListOf (Both Single Ptr)) (Lin.auxBelow m1)
      (cases.map fun p => (p.1, p.2.env)) := by
    intro q hq
    simp only [List.mem_map] at hq
    obtain ⟨p, hp, rfl⟩ := hq
    exact ⟨(hcases p hp).1.mono hm1,
      (hcases p hp).2.2.1.1.mono hm1, (hcases p hp).2.2.1.2.mono hm1⟩
  refine causal_bind_ptr (Q := Q)
    (caseSelectOneHotPtr_causal (H := H) m1 _ henv_in) fun m2 env' hm2 henv => ?_
  have hcont_in : AllWires.all (T := ListOf (Both Single Ptr)) (Lin.auxBelow m2)
      (cases.map fun p => (p.1, p.2.cont)) := by
    intro q hq
    simp only [List.mem_map] at hq
    obtain ⟨p, hp, rfl⟩ := hq
    have hm12 : n ≤ m2 := Nat.le_trans hm1 hm2
    exact ⟨(hcases p hp).1.mono hm12,
      (hcases p hp).2.2.2.1.1.mono hm12, (hcases p hp).2.2.2.1.2.mono hm12⟩
  refine causal_bind_ptr (Q := Q)
    (caseSelectOneHotPtr_causal (H := H) m2 _ hcont_in) fun m3 cont hm3 hcont => ?_
  have herr_in : AllWires.all (T := ListOf Pair) (Lin.auxBelow m3)
      (cases.map fun p => (p.1, p.2.isErr)) := by
    intro q hq
    simp only [List.mem_map] at hq
    obtain ⟨p, hp, rfl⟩ := hq
    have hm13 : n ≤ m3 := Nat.le_trans hm1 (Nat.le_trans hm2 hm3)
    exact ⟨(hcases p hp).1.mono hm13, (hcases p hp).2.2.2.2.mono hm13⟩
  refine causal_bind_lin (Q := Q)
    (caseSelectOneHot_causal (F := VestaFp) (H := H) m3 _ herr_in) fun m4 isErr hm4 herr => ?_
  have hm14 : m1 ≤ m4 := Nat.le_trans hm2 (Nat.le_trans hm3 hm4)
  have hm24 : m2 ≤ m4 := Nat.le_trans hm3 hm4
  exact ⟨by simp, by
    simpa [Q] using ⟨⟨hctrl.1.mono hm14, hctrl.2.mono hm14⟩,
      ⟨henv.1.mono hm24, henv.2.mono hm24⟩,
      ⟨hcont.1.mono hm4, hcont.2.mono hm4⟩, herr⟩⟩

theorem caseSelectOneHotStepOut_verified :
    (caseSelectOneHotStepOutSpec (H := H)).Verified (caseSelectOneHotStepOut (H := H)) :=
  ⟨caseSelectOneHotStepOut_implements, caseSelectOneHotStepOut_causal⟩

end PtrMuxGadgets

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
  let qs := circuitPoseidonQueries env ((stepOp1 (H := H) proj active opPtr v).ops n)
  have hqs0 : ∀ q ∈ circuitPoseidonQueries env ((stepOp1 (H := H) proj active opPtr v).ops n), q ∈ qs :=
    fun _ h => h
  simp only [stepOp1PtrSpec, evalShape_both, evalShape_single, evalShape_ptr] at hpre ⊢
  dsimp only [stepOp1] at hc hqs0 ⊢
  simp only [constraintsHold_scope, output_scope] at hc ⊢
  let P : (Ptr (Lin VestaFp) × Lin VestaFp) × Lin VestaFp → Prop := fun out =>
    stepOp1PtrPostWithQueries qs (active.eval env, ⟨opPtr.tag.eval env, opPtr.hash.eval env⟩,
      ⟨v.tag.eval env, v.hash.eval env⟩)
      ((⟨out.1.1.tag.eval env, out.1.1.hash.eval env⟩, out.1.2.eval env), out.2.eval env)
  have hisEq := (isEqual_verified (F := VestaFp) (H := H)).sound
  have hAnd := boolAnd_sound (F := VestaFp) (H := H)
  refine bind_sound_step_q (P := P) (x := (opPtr.tag, .const Tag.op)) hisEq hc
    (fun q hq => hqs0 q (mem_circuitPoseidonQueries_scope hq)) trivial
    fun isOpTag _ hisOpTag hc hqs => ?_
  simp only [isEqualSpec, evalShape_both, evalShape_single, Lin.eval_const] at hisOpTag
  have hisOpTagB : IsBool (isOpTag.eval env) := by rw [hisOpTag]; split_ifs <;> simp [IsBool]
  refine bind_sound_step_q (P := P) (x := (active, isOpTag)) hAnd hc hqs ⟨hpre, hisOpTagB⟩
    fun opValid _ hopValid hc hqs => ?_
  simp only [boolAndSpec, evalShape_both, evalShape_single] at hopValid
  have hopValidB : IsBool (opValid.eval env) := by rw [hopValid]; split_ifs <;> simp [IsBool]
  -- 9 op selectors
  refine bind_sound_step_q (P := P) (x := (opPtr.hash, .const (VestaFp.ofNat 0))) hisEq hc hqs trivial fun opCar _ hopCar hc hqs => ?_
  refine bind_sound_step_q (P := P) (x := (opPtr.hash, .const (VestaFp.ofNat 1))) hisEq hc hqs trivial fun opCdr _ hopCdr hc hqs => ?_
  refine bind_sound_step_q (P := P) (x := (opPtr.hash, .const (VestaFp.ofNat 2))) hisEq hc hqs trivial fun opAtom _ hopAtom hc hqs => ?_
  refine bind_sound_step_q (P := P) (x := (opPtr.hash, .const (VestaFp.ofNat 3))) hisEq hc hqs trivial fun opCommit _ hopCommit hc hqs => ?_
  refine bind_sound_step_q (P := P) (x := (opPtr.hash, .const (VestaFp.ofNat 4))) hisEq hc hqs trivial fun opOpen _ hopOpen hc hqs => ?_
  refine bind_sound_step_q (P := P) (x := (opPtr.hash, .const (VestaFp.ofNat 5))) hisEq hc hqs trivial fun opSecret _ hopSecret hc hqs => ?_
  refine bind_sound_step_q (P := P) (x := (opPtr.hash, .const (VestaFp.ofNat 6))) hisEq hc hqs trivial fun opNum _ hopNum hc hqs => ?_
  refine bind_sound_step_q (P := P) (x := (opPtr.hash, .const (VestaFp.ofNat 7))) hisEq hc hqs trivial fun opU64 _ hopU64 hc hqs => ?_
  refine bind_sound_step_q (P := P) (x := (opPtr.hash, .const (VestaFp.ofNat 8))) hisEq hc hqs trivial fun opComm _ hopComm hc hqs => ?_
  -- 5 value tag selectors
  refine bind_sound_step_q (P := P) (x := (v.tag, .const Tag.nil)) hisEq hc hqs trivial fun vIsNil _ hvIsNil hc hqs => ?_
  refine bind_sound_step_q (P := P) (x := (v.tag, .const Tag.cons)) hisEq hc hqs trivial fun vIsCons _ hvIsCons hc hqs => ?_
  refine bind_sound_step_q (P := P) (x := (v.tag, .const Tag.num)) hisEq hc hqs trivial fun vIsNum _ hvIsNum hc hqs => ?_
  refine bind_sound_step_q (P := P) (x := (v.tag, .const Tag.u64)) hisEq hc hqs trivial fun vIsU64 _ hvIsU64 hc hqs => ?_
  refine bind_sound_step_q (P := P) (x := (v.tag, .const Tag.comm)) hisEq hc hqs trivial fun vIsComm _ hvIsComm hc hqs => ?_
  simp only [isEqualSpec, evalShape_both, evalShape_single, Lin.eval_const] at hopCar hopCdr hopAtom hopCommit hopOpen hopSecret hopNum hopU64 hopComm hvIsNil hvIsCons hvIsNum hvIsU64 hvIsComm
  have hvIsConsB : IsBool (vIsCons.eval env) := by rw [hvIsCons]; split_ifs <;> simp [IsBool]
  have hvIsNumB : IsBool (vIsNum.eval env) := by rw [hvIsNum]; split_ifs <;> simp [IsBool]
  have hopU64B : IsBool (opU64.eval env) := by rw [hopU64]; split_ifs <;> simp [IsBool]
  have hCarCdrB : IsBool ((opCar + opCdr).eval env) := by
    rw [Lin.eval_add, hopCar, hopCdr]
    exact isBool_opSum2 _ (by omega) (by omega) (by omega)
  have hOpenSecB : IsBool ((opOpen + opSecret).eval env) := by
    rw [Lin.eval_add, hopOpen, hopSecret]
    exact isBool_opSum2 _ (by omega) (by omega) (by omega)
  have hvCommNumB : IsBool ((vIsComm + vIsNum).eval env) := by
    rw [Lin.eval_add, hvIsComm, hvIsNum]
    exact isBool_tagSum2 _ tag_comm_ne_num
  -- car / cdr / commit / open / secret (shared 1-permutation Poseidon pool)
  refine bind_sound_step_q (P := P) (x := (opCar + opCdr, vIsCons)) hAnd hc hqs ⟨hCarCdrB, hvIsConsB⟩
    fun carOrCdrCons _ hcarOrCdrCons hc hqs => ?_
  simp only [boolAndSpec, evalShape_both, evalShape_single] at hcarOrCdrCons
  have hcarOrCdrConsB : IsBool (carOrCdrCons.eval env) := by rw [hcarOrCdrCons]; split_ifs <;> simp [IsBool]
  refine bind_sound_step_q (P := P) (x := (opValid, carOrCdrCons)) hAnd hc hqs ⟨hopValidB, hcarOrCdrConsB⟩
    fun activeConsUnpack _ hactiveConsUnpack hc hqs => ?_
  simp only [boolAndSpec, evalShape_both, evalShape_single] at hactiveConsUnpack
  refine bind_sound_step_q (P := P) (x := (opOpen + opSecret, vIsComm + vIsNum)) hAnd hc hqs
    ⟨hOpenSecB, hvCommNumB⟩ fun openOrSecretValid _ hopenOrSecretValid hc hqs => ?_
  simp only [boolAndSpec, evalShape_both, evalShape_single] at hopenOrSecretValid
  have hopenOrSecretValidB : IsBool (openOrSecretValid.eval env) := by
    rw [hopenOrSecretValid]; split_ifs <;> simp [IsBool]
  refine bind_sound_step_q (P := P) (x := (opValid, openOrSecretValid)) hAnd hc hqs
    ⟨hopValidB, hopenOrSecretValidB⟩ fun activeOpenComm _ hactiveOpenComm hc hqs => ?_
  simp only [boolAndSpec, evalShape_both, evalShape_single] at hactiveOpenComm
  have hopCommitB : IsBool (opCommit.eval env) := by rw [hopCommit]; split_ifs <;> simp [IsBool]
  have hOp1PosPre : (condOp1PoseidonSpec (F := VestaFp) (H := H) proj Lang.poseidonT5Params).pre
      (evalShape (In := Both (Both Single (Triple Single Single Single)) Ptr) env
        ((opCar + opCdr, opCommit, activeConsUnpack, activeOpenComm), v)) := by
    simp only [condOp1PoseidonSpec, evalShape_both, evalShape_single, evalShape_ptr]
    have hactConsB : IsBool (activeConsUnpack.eval env) := by rw [hactiveConsUnpack]; split_ifs <;> simp [IsBool]
    have hactCommB : IsBool (activeOpenComm.eval env) := by rw [hactiveOpenComm]; split_ifs <;> simp [IsBool]
    have hband : ∀ {x a b : VestaFp} {d : Decidable (a = 1 ∧ b = 1)},
        x = (@ite _ (a = 1 ∧ b = 1) d 1 0) → x = 1 → a = 1 ∧ b = 1 := by
      intro x a b d h h1; rw [h] at h1; split_ifs at h1 with hc; exact hc; exact absurd h1 zero_ne_one
    refine ⟨hCarCdrB, hopCommitB, hactConsB, hactCommB, ?_, ?_, ?_⟩
    · intro h1
      have ⟨_, hcc⟩ := hband hactiveConsUnpack h1
      have ⟨hsum1, _⟩ := hband hcarOrCdrCons hcc
      refine ⟨hsum1, ?_⟩
      rw [Lin.eval_add, hopCar, hopCdr] at hsum1
      by_cases h0' : opPtr.hash.eval env = VestaFp.ofNat 0
      · simp [hopCommit, h0', op1_ne 0 3 (by omega) (by omega) (by omega)]
      · by_cases h1' : opPtr.hash.eval env = VestaFp.ofNat 1
        · simp [hopCommit, h1', op1_ne 1 3 (by omega) (by omega) (by omega)]
        · simp [h0', h1'] at hsum1
    · intro h1
      have ⟨_, hos⟩ := hband hactiveOpenComm h1
      have ⟨hsum1, _⟩ := hband hopenOrSecretValid hos
      rw [Lin.eval_add, hopOpen, hopSecret] at hsum1
      by_cases h4' : opPtr.hash.eval env = VestaFp.ofNat 4
      · simp [Lin.eval_add, hopCar, hopCdr, hopCommit, h4',
          op1_ne 4 0 (by omega) (by omega) (by omega), op1_ne 4 1 (by omega) (by omega) (by omega),
          op1_ne 4 3 (by omega) (by omega) (by omega)]
      · by_cases h5' : opPtr.hash.eval env = VestaFp.ofNat 5
        · simp [Lin.eval_add, hopCar, hopCdr, hopCommit, h5',
            op1_ne 5 0 (by omega) (by omega) (by omega), op1_ne 5 1 (by omega) (by omega) (by omega),
            op1_ne 5 3 (by omega) (by omega) (by omega)]
        · simp [h4', h5'] at hsum1
    · intro h1
      have h3' : opPtr.hash.eval env = VestaFp.ofNat 3 := by
        rw [hopCommit] at h1; split_ifs at h1 with hc; exact hc; exact absurd h1 zero_ne_one
      simp [Lin.eval_add, hopCar, hopCdr, h3',
        op1_ne 3 0 (by omega) (by omega) (by omega), op1_ne 3 1 (by omega) (by omega) (by omega)]
  refine bind_sound_step_q_self (P := P)
    (x := ((opCar + opCdr, opCommit, activeConsUnpack, activeOpenComm), v))
    (condOp1Poseidon_sound (F := VestaFp) (H := H) proj Lang.poseidonT5Params) hc hqs hOp1PosPre
    fun op1Pos _ hop1PosEq hcPool hqsPool hop1Pos hc _ => ?_
  have hPoolQ := condOp1Poseidon_query_mem proj _ env (opCar + opCdr) opCommit activeConsUnpack
    activeOpenComm v hCarCdrB hopCommitB hcPool
  rw [← hop1PosEq] at hPoolQ
  simp only [evalShape_both, evalShape_single, evalShape_ptr] at hPoolQ
  have hOp1PosPre' := hOp1PosPre
  simp only [condOp1PoseidonSpec, evalShape_both, evalShape_single, evalShape_ptr] at hOp1PosPre'
  have hpairMem : activeConsUnpack.eval env = 1 →
      pairPermInput ⟨op1Pos.1.tag.eval env, op1Pos.1.hash.eval env⟩
        ⟨op1Pos.2.1.tag.eval env, op1Pos.2.1.hash.eval env⟩ ∈ qs := fun h1 =>
    let ⟨hc1, hcom0⟩ := hOp1PosPre'.2.2.2.2.1 h1
    hqsPool _ (hPoolQ.1 hc1 hcom0)
  have hcommMem : activeOpenComm.eval env = 1 →
      commPermInput (op1Pos.2.2.2.1.eval env)
        ⟨op1Pos.2.2.2.2.tag.eval env, op1Pos.2.2.2.2.hash.eval env⟩ ∈ qs := fun h1 =>
    let ⟨hc0, hcom0⟩ := hOp1PosPre'.2.2.2.2.2.1 h1
    hqsPool _ (hPoolQ.2 hc0 hcom0)
  simp only [condOp1PoseidonSpec, evalShape_both, evalShape_single, evalShape_ptr,
    poseidonHashPtrs_eq_lang, poseidonCommHash_eq_lang] at hop1Pos
  obtain ⟨hpairRes, hcommitH, hcommRes⟩ := hop1Pos
  refine bind_sound_step (P := P) (x := (vIsCons, op1Pos.1, nilPtrLin)) (selectPtr_sound (H := H))
    hc hvIsConsB fun carRes _ hcarRes hc => ?_
  refine bind_sound_step (P := P) (x := (vIsCons, op1Pos.2.1, nilPtrLin)) (selectPtr_sound (H := H))
    hc hvIsConsB fun cdrRes _ hcdrRes hc => ?_
  simp only [selectPtrSpec, evalShape_both, evalShape_single, evalShape_ptr]
    at hcarRes hcdrRes
  -- u64 truncate
  refine bind_sound_step (P := P) (x := (opU64, vIsNum)) hAnd hc ⟨hopU64B, hvIsNumB⟩
    fun u64Num _ hu64Num hc => ?_
  simp only [boolAndSpec, evalShape_both, evalShape_single] at hu64Num
  have hu64NumB : IsBool (u64Num.eval env) := by rw [hu64Num]; split_ifs <;> simp [IsBool]
  refine bind_sound_step (P := P) (x := (opValid, u64Num)) hAnd hc ⟨hopValidB, hu64NumB⟩
    fun activeTrunc _ hactiveTrunc hc => ?_
  simp only [boolAndSpec, evalShape_both, evalShape_single] at hactiveTrunc
  have hactiveTruncB : IsBool (activeTrunc.eval env) := by rw [hactiveTrunc]; split_ifs <;> simp [IsBool]
  refine bind_sound_step (P := P) (x := (activeTrunc, v.hash))
    (u64Truncate_sound (F := VestaFp) (H := H) 255 vestaFp_mod_le_255) hc hactiveTruncB
    fun truncHash _ htruncHash hc => ?_
  simp only [u64TruncateSpec, evalShape_both, evalShape_single, vestaFp_toNat_eq] at htruncHash
  refine bind_sound_step (P := P) (x := (vIsNum, truncHash, v.hash))
    (select_sound (F := VestaFp) (H := H)) hc hvIsNumB fun u64Hash _ hu64Hash hc => ?_
  simp only [selectSpec, evalShape_both, evalShape_single] at hu64Hash
  -- okPerOp, isOk, resVal
  refine bind_sound_step (P := P)
    (caseSelect_implements (F := VestaFp) (H := H)).sound hc trivial fun okPerOp _ hokPerOp hc => ?_
  simp only [caseSelectSpec, evalShape, Shape.map, List.map_cons, List.map_nil,
    Lin.eval_add, Lin.eval_one] at hokPerOp
  have hokPerOpB : IsBool (okPerOp.eval env) := by
    rw [hokPerOp, hopCar, hopCdr, hopAtom, hopCommit, hopOpen, hopSecret, hopNum, hopU64, hopComm,
      hvIsNil, hvIsCons, hvIsNum, hvIsU64, hvIsComm]
    exact isBool_weightedSum_op1 _ _ _ _ _ _ _ _ _ _
      (isBool_tagSum2 _ tag_nil_ne_cons)
      (isBool_tagSum2 _ tag_nil_ne_cons)
      IsBool.one IsBool.one
      (isBool_tagSum2 _ tag_comm_ne_num)
      (isBool_tagSum2 _ tag_comm_ne_num)
      (isBool_tagSum3 _ tag_num_ne_u64 tag_num_ne_comm tag_u64_ne_comm)
      (isBool_tagSum2 _ tag_num_ne_u64)
      (isBool_tagSum2 _ tag_comm_ne_num)
  refine bind_sound_step (P := P) (x := (isOpTag, okPerOp)) hAnd hc ⟨hisOpTagB, hokPerOpB⟩
    fun isOk _ hisOk hc => ?_
  simp only [boolAndSpec, evalShape_both, evalShape_single] at hisOk
  have hisOkB : IsBool (isOk.eval env) := by rw [hisOk]; split_ifs <;> simp [IsBool]
  refine bind_sound_step (P := P) (caseSelectPtr_sound (H := H)) hc trivial
    fun resVal _ hresVal hc => ?_
  simp only [caseSelectPtrSpec, evalShape, Shape.map, List.map_cons, List.map_nil,
    Lin.eval_const] at hresVal
  -- AUD-26 value well-formedness tail
  have hopSecB : IsBool (opSecret.eval env) := by rw [hopSecret]; split_ifs <;> simp [IsBool]
  have hactConsB : IsBool (activeConsUnpack.eval env) := by rw [hactiveConsUnpack]; split_ifs <;> simp [IsBool]
  have hactOpenB : IsBool (activeOpenComm.eval env) := by rw [hactiveOpenComm]; split_ifs <;> simp [IsBool]
  have hactDisj : ¬ (activeConsUnpack.eval env = 1 ∧ activeOpenComm.eval env = 1) := by
    intro ⟨hc1, ho1⟩
    have hband : ∀ {x a b : VestaFp} {d : Decidable (a = 1 ∧ b = 1)},
        x = (@ite _ (a = 1 ∧ b = 1) d 1 0) → x = 1 → a = 1 ∧ b = 1 := by
      intro x a b d h h1; rw [h] at h1; split_ifs at h1 with hc'; exact hc'; exact absurd h1 zero_ne_one
    have ⟨_, hcc⟩ := hband hactiveConsUnpack hc1
    have ⟨hsum1, _⟩ := hband hcarOrCdrCons hcc
    have ⟨_, hos⟩ := hband hactiveOpenComm ho1
    have ⟨hsum2, _⟩ := hband hopenOrSecretValid hos
    rw [Lin.eval_add, hopCar, hopCdr] at hsum1
    rw [Lin.eval_add, hopOpen, hopSecret] at hsum2
    by_cases h0' : opPtr.hash.eval env = VestaFp.ofNat 0
    · simp [h0', op1_ne 0 4 (by omega) (by omega) (by omega), op1_ne 0 5 (by omega) (by omega) (by omega)] at hsum2
    · by_cases h1' : opPtr.hash.eval env = VestaFp.ofNat 1
      · simp [h1', op1_ne 1 4 (by omega) (by omega) (by omega), op1_ne 1 5 (by omega) (by omega) (by omega)] at hsum2
      · simp [h0', h1'] at hsum1
  have hactAdvB : IsBool ((activeConsUnpack + activeOpenComm).eval env) := by
    rw [Lin.eval_add]; exact isBool_add_of_disjoint hactConsB hactOpenB hactDisj
  refine bind_sound_step (P := P) (x := (opSecret, op1Pos.2.2.2.2, resVal))
    (selectPtr_sound (H := H)) hc hopSecB fun op1AdvicePtr _ hop1AdvicePtr hc => ?_
  simp only [selectPtrSpec, evalShape_both, evalShape_single, evalShape_ptr] at hop1AdvicePtr
  refine bind_sound_step (P := P) (x := (activeConsUnpack + activeOpenComm, op1AdvicePtr.tag))
    (condAssertValTag_sound (F := VestaFp) (H := H) vestaFp_mod_ge_3) hc hactAdvB
    fun _ _ hvalTag hc => ?_
  simp only [condAssertValTagSpec, evalShape_both, evalShape_single, Lin.eval_add,
    vestaFp_toNat_eq] at hvalTag
  refine bind_sound_step (P := P) (x := (activeConsUnpack + activeOpenComm, op1AdvicePtr))
    (condAssertNilCanon_sound (F := VestaFp) (H := H)) hc hactAdvB
    fun _ _ hnilCanon hc => ?_
  simp only [condAssertNilCanonSpec, evalShape_both, evalShape_single, evalShape_ptr,
    Lin.eval_add] at hnilCanon
  refine bind_sound_step (P := P) (x := (activeOpenComm, opSecret)) hAnd hc ⟨hactOpenB, hopSecB⟩
    fun activeSecret _ hactiveSecret hc => ?_
  simp only [boolAndSpec, evalShape_both, evalShape_single] at hactiveSecret
  have hactSecB : IsBool (activeSecret.eval env) := by rw [hactiveSecret]; split_ifs <;> simp [IsBool]
  refine bind_sound_step (P := P) (x := (activeSecret, op1Pos.2.2.2.2))
    (condU64HashGate_sound (F := VestaFp) (H := H) Tag.u64) hc hactSecB
    fun secU64Hash _ hsecU64Hash _ => ?_
  simp only [condU64HashGateSpec, evalShape_both, evalShape_single, evalShape_ptr] at hsecU64Hash
  simp only [P, Circuit.output_pure, Lin.eval_sub, Lin.eval_one]
  exact stepOp1Ptr_post_aux (active.eval env) ⟨opPtr.tag.eval env, opPtr.hash.eval env⟩
    ⟨v.tag.eval env, v.hash.eval env⟩
    (isOpTag.eval env) (opValid.eval env)
    (opCar.eval env) (opCdr.eval env) (opAtom.eval env) (opCommit.eval env)
    (opOpen.eval env) (opSecret.eval env) (opNum.eval env) (opU64.eval env) (opComm.eval env)
    (vIsNil.eval env) (vIsCons.eval env) (vIsNum.eval env) (vIsU64.eval env) (vIsComm.eval env)
    (carOrCdrCons.eval env) (activeConsUnpack.eval env)
    ⟨op1Pos.1.tag.eval env, op1Pos.1.hash.eval env⟩
    ⟨op1Pos.2.1.tag.eval env, op1Pos.2.1.hash.eval env⟩
    ⟨carRes.tag.eval env, carRes.hash.eval env⟩
    ⟨cdrRes.tag.eval env, cdrRes.hash.eval env⟩
    (op1Pos.2.2.1.eval env)
    (openOrSecretValid.eval env) (activeOpenComm.eval env)
    (op1Pos.2.2.2.1.eval env) ⟨op1Pos.2.2.2.2.tag.eval env, op1Pos.2.2.2.2.hash.eval env⟩
    (u64Num.eval env) (activeTrunc.eval env) (truncHash.eval env) (u64Hash.eval env)
    (okPerOp.eval env) (isOk.eval env)
    ⟨resVal.tag.eval env, resVal.hash.eval env⟩
    ⟨op1AdvicePtr.tag.eval env, op1AdvicePtr.hash.eval env⟩
    (activeSecret.eval env) (secU64Hash.eval env)
    (eq_ite_of_eq_ite hisOpTag) (eq_ite_of_eq_ite hopValid)
    (eq_ite_of_eq_ite hopCar) (eq_ite_of_eq_ite hopCdr) (eq_ite_of_eq_ite hopAtom)
    (eq_ite_of_eq_ite hopCommit) (eq_ite_of_eq_ite hopOpen) (eq_ite_of_eq_ite hopSecret)
    (eq_ite_of_eq_ite hopNum) (eq_ite_of_eq_ite hopU64) (eq_ite_of_eq_ite hopComm)
    (eq_ite_of_eq_ite hvIsNil) (eq_ite_of_eq_ite hvIsCons) (eq_ite_of_eq_ite hvIsNum)
    (eq_ite_of_eq_ite hvIsU64) (eq_ite_of_eq_ite hvIsComm)
    (by rw [Lin.eval_add] at hcarOrCdrCons; exact eq_ite_of_eq_ite hcarOrCdrCons)
    (eq_ite_of_eq_ite hactiveConsUnpack)
    hpairRes
    (eq_ite_of_eq_ite hcarRes) (eq_ite_of_eq_ite hcdrRes) hcommitH
    (by rw [Lin.eval_add, Lin.eval_add] at hopenOrSecretValid; exact eq_ite_of_eq_ite hopenOrSecretValid)
    (eq_ite_of_eq_ite hactiveOpenComm) hcommRes
    (eq_ite_of_eq_ite hu64Num) (eq_ite_of_eq_ite hactiveTrunc)
    (eq_ite_of_eq_ite htruncHash) (eq_ite_of_eq_ite hu64Hash)
    hokPerOp (eq_ite_of_eq_ite hisOk)
    (by
      have hbt := evalShape_boolPtrLin env (1 - vIsCons) (by
        simp only [Lin.eval_sub, Lin.eval_one]; exact isBool_one_sub hvIsConsB)
      simp only [evalShape_ptr, Lin.eval_sub, Lin.eval_one] at hbt
      rw [hbt] at hresVal
      exact hresVal)
    (eq_ite_of_eq_ite hop1AdvicePtr)
    hvalTag
    (fun hact hnil => hnilCanon hact hnil)
    (eq_ite_of_eq_ite hactiveSecret)
    (eq_ite_of_eq_ite hsecU64Hash)
    hisOkB
    qs hpairMem hcommMem

theorem stepOp1Ptr_sound (proj : H → Store) :
    (stepOp1PtrSpec (H := H) proj).Sound
      (fun inp => stepOp1 (H := H) proj inp.1 inp.2.1 inp.2.2) :=
  fun n env inp hpre hc => stepOp1PtrPostWithQueries_toPost (stepOp1Ptr_sound_queries proj n env inp hpre hc)

theorem stepOp1Ptr_complete (proj : H → Store) :
    (stepOp1PtrSpec (H := H) proj).Complete
      (fun inp => stepOp1 (H := H) proj inp.1 inp.2.1 inp.2.2) := by
  intro n h env ⟨active, opPtr, v⟩ hpre hadv hh
  simp only [stepOp1PtrSpec, stepOp1PtrAdvice, evalShape_both, evalShape_single, evalShape_ptr]
    at hpre hadv
  dsimp only [stepOp1] at hh ⊢
  simp only [honest_scope, constraintsHold_scope] at hh ⊢
  have hisEq := (isEqual_verified (F := VestaFp) (H := H)).implements
  have hAnd := boolAnd_implements (F := VestaFp) (H := H)
  refine bind_complete_step (x := (opPtr.tag, .const Tag.op)) hisEq hh trivial trivial
    fun isOpTag _ hisOpTag hh => ?_
  simp only [isEqualSpec, evalShape_both, evalShape_single, Lin.eval_const] at hisOpTag
  have hisOpTagB : IsBool (isOpTag.eval env) := by rw [hisOpTag]; split_ifs <;> simp [IsBool]
  refine bind_complete_step (x := (active, isOpTag)) hAnd hh ⟨hpre, hisOpTagB⟩ trivial
    fun opValid _ hopValid hh => ?_
  simp only [boolAndSpec, evalShape_both, evalShape_single] at hopValid
  have hopValidB : IsBool (opValid.eval env) := by rw [hopValid]; split_ifs <;> simp [IsBool]
  refine bind_complete_step (x := (opPtr.hash, .const (VestaFp.ofNat 0))) hisEq hh trivial trivial fun opCar _ hopCar hh => ?_
  refine bind_complete_step (x := (opPtr.hash, .const (VestaFp.ofNat 1))) hisEq hh trivial trivial fun opCdr _ hopCdr hh => ?_
  refine bind_complete_step (x := (opPtr.hash, .const (VestaFp.ofNat 2))) hisEq hh trivial trivial fun opAtom _ hopAtom hh => ?_
  refine bind_complete_step (x := (opPtr.hash, .const (VestaFp.ofNat 3))) hisEq hh trivial trivial fun opCommit _ hopCommit hh => ?_
  refine bind_complete_step (x := (opPtr.hash, .const (VestaFp.ofNat 4))) hisEq hh trivial trivial fun opOpen _ hopOpen hh => ?_
  refine bind_complete_step (x := (opPtr.hash, .const (VestaFp.ofNat 5))) hisEq hh trivial trivial fun opSecret _ hopSecret hh => ?_
  refine bind_complete_step (x := (opPtr.hash, .const (VestaFp.ofNat 6))) hisEq hh trivial trivial fun opNum _ hopNum hh => ?_
  refine bind_complete_step (x := (opPtr.hash, .const (VestaFp.ofNat 7))) hisEq hh trivial trivial fun opU64 _ hopU64 hh => ?_
  refine bind_complete_step (x := (opPtr.hash, .const (VestaFp.ofNat 8))) hisEq hh trivial trivial fun opComm _ hopComm hh => ?_
  refine bind_complete_step (x := (v.tag, .const Tag.nil)) hisEq hh trivial trivial fun vIsNil _ hvIsNil hh => ?_
  refine bind_complete_step (x := (v.tag, .const Tag.cons)) hisEq hh trivial trivial fun vIsCons _ hvIsCons hh => ?_
  refine bind_complete_step (x := (v.tag, .const Tag.num)) hisEq hh trivial trivial fun vIsNum _ hvIsNum hh => ?_
  refine bind_complete_step (x := (v.tag, .const Tag.u64)) hisEq hh trivial trivial fun vIsU64 _ hvIsU64 hh => ?_
  refine bind_complete_step (x := (v.tag, .const Tag.comm)) hisEq hh trivial trivial fun vIsComm _ hvIsComm hh => ?_
  simp only [isEqualSpec, evalShape_both, evalShape_single, Lin.eval_const] at hopCar hopCdr hopAtom hopCommit hopOpen hopSecret hopNum hopU64 hopComm hvIsNil hvIsCons hvIsNum hvIsU64 hvIsComm
  have hvIsConsB : IsBool (vIsCons.eval env) := by rw [hvIsCons]; split_ifs <;> simp [IsBool]
  have hvIsNumB : IsBool (vIsNum.eval env) := by rw [hvIsNum]; split_ifs <;> simp [IsBool]
  have hopU64B : IsBool (opU64.eval env) := by rw [hopU64]; split_ifs <;> simp [IsBool]
  have hCarCdrB : IsBool ((opCar + opCdr).eval env) := by
    rw [Lin.eval_add, hopCar, hopCdr]
    exact isBool_opSum2 _ (by omega) (by omega) (by omega)
  have hOpenSecB : IsBool ((opOpen + opSecret).eval env) := by
    rw [Lin.eval_add, hopOpen, hopSecret]
    exact isBool_opSum2 _ (by omega) (by omega) (by omega)
  have hvCommNumB : IsBool ((vIsComm + vIsNum).eval env) := by
    rw [Lin.eval_add, hvIsComm, hvIsNum]
    exact isBool_tagSum2 _ tag_comm_ne_num
  refine bind_complete_step (x := (opCar + opCdr, vIsCons)) hAnd hh ⟨hCarCdrB, hvIsConsB⟩ trivial
    fun carOrCdrCons _ hcarOrCdrCons hh => ?_
  simp only [boolAndSpec, evalShape_both, evalShape_single] at hcarOrCdrCons
  have hcarOrCdrConsB : IsBool (carOrCdrCons.eval env) := by rw [hcarOrCdrCons]; split_ifs <;> simp [IsBool]
  refine bind_complete_step (x := (opValid, carOrCdrCons)) hAnd hh ⟨hopValidB, hcarOrCdrConsB⟩
    trivial fun activeConsUnpack _ hactiveConsUnpack hh => ?_
  simp only [boolAndSpec, evalShape_both, evalShape_single] at hactiveConsUnpack
  have hconsAdv : (condUnconsPairSpec (F := VestaFp) (H := H) proj Lang.poseidonT5Params Tag.cons).advice h
      (evalShape (In := Both Single Ptr) env (activeConsUnpack, v)) := by
    simp only [condUnconsPairSpec, evalShape_both, evalShape_single, evalShape_ptr]
    by_cases hact : activeConsUnpack.eval env = 1
    · right
      have ⟨hopV1, hcc1⟩ : opValid.eval env = 1 ∧ carOrCdrCons.eval env = 1 := by
        rw [hactiveConsUnpack] at hact
        split_ifs at hact with hc'
        · exact hc'
        · exact absurd hact zero_ne_one
      have ⟨hact1, htag1⟩ : active.eval env = 1 ∧ isOpTag.eval env = 1 := by
        rw [hopValid] at hopV1
        split_ifs at hopV1 with hc'
        · exact hc'
        · exact absurd hopV1 zero_ne_one
      have htagEq : opPtr.tag.eval env = Tag.op := by
        rw [hisOpTag] at htag1; split_ifs at htag1 with h'; exact h'; exact absurd htag1 zero_ne_one
      have ⟨hsum1, hvcons1⟩ : (opCar + opCdr).eval env = 1 ∧ vIsCons.eval env = 1 := by
        rw [hcarOrCdrCons] at hcc1
        split_ifs at hcc1 with hc'
        · exact hc'
        · exact absurd hcc1 zero_ne_one
      have hvtag : v.tag.eval env = Tag.cons := by
        rw [hvIsCons] at hvcons1; split_ifs at hvcons1 with h'; exact h'; exact absurd hvcons1 zero_ne_one
      have hcc_or : opPtr.hash.eval env = VestaFp.ofNat 0 ∨ opPtr.hash.eval env = VestaFp.ofNat 1 := by
        rw [Lin.eval_add, hopCar, hopCdr] at hsum1
        by_cases h0' : opPtr.hash.eval env = VestaFp.ofNat 0
        · exact Or.inl h0'
        · by_cases h1' : opPtr.hash.eval env = VestaFp.ofNat 1
          · exact Or.inr h1'
          · simp [h0', h1'] at hsum1
      rcases hadv with h0' | ⟨_, hpairAdv, _⟩
      · exact absurd (h0'.symm.trans hact1) zero_ne_one
      · obtain ⟨a, b, hpre', hhash', _, _⟩ := hpairAdv htagEq hcc_or hvtag
        exact ⟨hact, hvtag, a, b, hpre', hhash'⟩
    · left
      rw [hactiveConsUnpack] at hact ⊢
      split_ifs at hact ⊢
      · exact absurd rfl hact
      · rfl
  refine bind_complete_step (x := (opOpen + opSecret, vIsComm + vIsNum)) hAnd hh
    ⟨hOpenSecB, hvCommNumB⟩ trivial fun openOrSecretValid _ hopenOrSecretValid hh => ?_
  simp only [boolAndSpec, evalShape_both, evalShape_single] at hopenOrSecretValid
  have hopenOrSecretValidB : IsBool (openOrSecretValid.eval env) := by
    rw [hopenOrSecretValid]; split_ifs <;> simp [IsBool]
  refine bind_complete_step (x := (opValid, openOrSecretValid)) hAnd hh
    ⟨hopValidB, hopenOrSecretValidB⟩ trivial fun activeOpenComm _ hactiveOpenComm hh => ?_
  simp only [boolAndSpec, evalShape_both, evalShape_single] at hactiveOpenComm
  have hOp1PosPre : (condOp1PoseidonSpec (F := VestaFp) (H := H) proj Lang.poseidonT5Params).pre
      (evalShape (In := Both (Both Single (Triple Single Single Single)) Ptr) env
        ((opCar + opCdr, opCommit, activeConsUnpack, activeOpenComm), v)) := by
    simp only [condOp1PoseidonSpec, evalShape_both, evalShape_single, evalShape_ptr]
    have hopCommitB : IsBool (opCommit.eval env) := by rw [hopCommit]; split_ifs <;> simp [IsBool]
    have hactConsB : IsBool (activeConsUnpack.eval env) := by rw [hactiveConsUnpack]; split_ifs <;> simp [IsBool]
    have hactCommB : IsBool (activeOpenComm.eval env) := by rw [hactiveOpenComm]; split_ifs <;> simp [IsBool]
    have hband : ∀ {x a b : VestaFp} {d : Decidable (a = 1 ∧ b = 1)},
        x = (@ite _ (a = 1 ∧ b = 1) d 1 0) → x = 1 → a = 1 ∧ b = 1 := by
      intro x a b d h h1; rw [h] at h1; split_ifs at h1 with hc; exact hc; exact absurd h1 zero_ne_one
    refine ⟨hCarCdrB, hopCommitB, hactConsB, hactCommB, ?_, ?_, ?_⟩
    · intro h1
      have ⟨_, hcc⟩ := hband hactiveConsUnpack h1
      have ⟨hsum1, _⟩ := hband hcarOrCdrCons hcc
      refine ⟨hsum1, ?_⟩
      rw [Lin.eval_add, hopCar, hopCdr] at hsum1
      by_cases h0' : opPtr.hash.eval env = VestaFp.ofNat 0
      · simp [hopCommit, h0', op1_ne 0 3 (by omega) (by omega) (by omega)]
      · by_cases h1' : opPtr.hash.eval env = VestaFp.ofNat 1
        · simp [hopCommit, h1', op1_ne 1 3 (by omega) (by omega) (by omega)]
        · simp [h0', h1'] at hsum1
    · intro h1
      have ⟨_, hos⟩ := hband hactiveOpenComm h1
      have ⟨hsum1, _⟩ := hband hopenOrSecretValid hos
      rw [Lin.eval_add, hopOpen, hopSecret] at hsum1
      by_cases h4' : opPtr.hash.eval env = VestaFp.ofNat 4
      · simp [Lin.eval_add, hopCar, hopCdr, hopCommit, h4',
          op1_ne 4 0 (by omega) (by omega) (by omega), op1_ne 4 1 (by omega) (by omega) (by omega),
          op1_ne 4 3 (by omega) (by omega) (by omega)]
      · by_cases h5' : opPtr.hash.eval env = VestaFp.ofNat 5
        · simp [Lin.eval_add, hopCar, hopCdr, hopCommit, h5',
            op1_ne 5 0 (by omega) (by omega) (by omega), op1_ne 5 1 (by omega) (by omega) (by omega),
            op1_ne 5 3 (by omega) (by omega) (by omega)]
        · simp [h4', h5'] at hsum1
    · intro h1
      have h3' : opPtr.hash.eval env = VestaFp.ofNat 3 := by
        rw [hopCommit] at h1; split_ifs at h1 with hc; exact hc; exact absurd h1 zero_ne_one
      simp [Lin.eval_add, hopCar, hopCdr, h3',
        op1_ne 3 0 (by omega) (by omega) (by omega), op1_ne 3 1 (by omega) (by omega) (by omega)]
  have hOp1PosAdv : (condOp1PoseidonSpec (F := VestaFp) (H := H) proj Lang.poseidonT5Params).advice h
      (evalShape (In := Both (Both Single (Triple Single Single Single)) Ptr) env
        ((opCar + opCdr, opCommit, activeConsUnpack, activeOpenComm), v)) := by
    simp only [condOp1PoseidonSpec, evalShape_both, evalShape_single, evalShape_ptr]
    have hband : ∀ {x a b : VestaFp} {d : Decidable (a = 1 ∧ b = 1)},
        x = (@ite _ (a = 1 ∧ b = 1) d 1 0) → x = 1 → a = 1 ∧ b = 1 := by
      intro x a b d h h1; rw [h] at h1; split_ifs at h1 with hc; exact hc; exact absurd h1 zero_ne_one
    refine ⟨fun hact => ?_, fun hact => ?_⟩
    · simp only [condUnconsPairSpec, evalShape_both, evalShape_single, evalShape_ptr] at hconsAdv
      rcases hconsAdv with h0 | ⟨_, _, a, b, hpre', hhash'⟩
      · exact absurd (h0.symm.trans hact) zero_ne_one
      · exact ⟨a, b, hpre', hhash'⟩
    · have ⟨hopV1, hos1⟩ := hband hactiveOpenComm hact
      have ⟨hact1, htag1⟩ := hband hopValid hopV1
      have htagEq : opPtr.tag.eval env = Tag.op := by
        rw [hisOpTag] at htag1; split_ifs at htag1 with hc; exact hc; exact absurd htag1 zero_ne_one
      have ⟨hsum1, hvcn1⟩ := hband hopenOrSecretValid hos1
      have hos_or : opPtr.hash.eval env = VestaFp.ofNat 4 ∨ opPtr.hash.eval env = VestaFp.ofNat 5 := by
        rw [Lin.eval_add, hopOpen, hopSecret] at hsum1
        by_cases h4' : opPtr.hash.eval env = VestaFp.ofNat 4
        · exact Or.inl h4'
        · by_cases h5' : opPtr.hash.eval env = VestaFp.ofNat 5
          · exact Or.inr h5'
          · simp [h4', h5'] at hsum1
      have hcn_or : v.tag.eval env = Tag.comm ∨ v.tag.eval env = Tag.num := by
        rw [Lin.eval_add, hvIsComm, hvIsNum] at hvcn1
        by_cases hc' : v.tag.eval env = Tag.comm
        · exact Or.inl hc'
        · by_cases hn' : v.tag.eval env = Tag.num
          · exact Or.inr hn'
          · simp [hc', hn'] at hvcn1
      rcases hadv with h0' | ⟨_, _, hcommAdv'⟩
      · exact absurd (h0'.symm.trans hact1) zero_ne_one
      · obtain ⟨s, p, hpre', hhash', _⟩ := hcommAdv' htagEq hos_or hcn_or
        exact ⟨s, p, hpre', hhash'⟩
  -- Use bind_honest_step / manual split on condOp1Poseidon so we retain `hhOp1Pos` for honest output
  rw [Circuit.honest_bind_eq] at hh
  have hcOp1Pos := (condOp1Poseidon_implements (F := VestaFp) (H := H) proj Lang.poseidonT5Params).complete
    _ h env ((opCar + opCdr, opCommit, activeConsUnpack, activeOpenComm), v) hOp1PosPre hOp1PosAdv hh.1
  rw [Circuit.constraintsHold_bind_eq]
  refine ⟨hcOp1Pos, ?_⟩
  set op1Pos := (condOp1Poseidon (H := H) proj Lang.poseidonT5Params (opCar + opCdr) opCommit
    activeConsUnpack activeOpenComm v).output _
  have hhOp1Pos := hh.1
  have hh := hh.2
  refine bind_complete_step (x := (vIsCons, op1Pos.1, nilPtrLin)) (selectPtr_implements (H := H))
    hh hvIsConsB trivial fun carRes _ hcarRes hh => ?_
  refine bind_complete_step (x := (vIsCons, op1Pos.2.1, nilPtrLin)) (selectPtr_implements (H := H))
    hh hvIsConsB trivial fun cdrRes _ hcdrRes hh => ?_
  simp only [selectPtrSpec, evalShape_both, evalShape_single, evalShape_ptr] at hcarRes hcdrRes
  refine bind_complete_step (x := (opU64, vIsNum)) hAnd hh ⟨hopU64B, hvIsNumB⟩ trivial
    fun u64Num _ hu64Num hh => ?_
  simp only [boolAndSpec, evalShape_both, evalShape_single] at hu64Num
  have hu64NumB : IsBool (u64Num.eval env) := by rw [hu64Num]; split_ifs <;> simp [IsBool]
  refine bind_complete_step (x := (opValid, u64Num)) hAnd hh ⟨hopValidB, hu64NumB⟩ trivial
    fun activeTrunc _ hactiveTrunc hh => ?_
  simp only [boolAndSpec, evalShape_both, evalShape_single] at hactiveTrunc
  have hactiveTruncB : IsBool (activeTrunc.eval env) := by rw [hactiveTrunc]; split_ifs <;> simp [IsBool]
  refine bind_complete_step (x := (activeTrunc, v.hash))
    (u64Truncate_implements (F := VestaFp) (H := H) 255 (by omega) vestaFp_mod_ge_64 vestaFp_mod_le_255)
    hh hactiveTruncB trivial fun _ _ _ hh => ?_
  refine bind_complete_step (x := (vIsNum, _, v.hash))
    (select_implements (F := VestaFp) (H := H)) hh hvIsNumB trivial fun _ _ _ hh => ?_
  refine bind_complete_step
    (caseSelect_implements (F := VestaFp) (H := H)) hh trivial trivial fun okPerOp _ hokPerOp hh => ?_
  simp only [caseSelectSpec, evalShape, Shape.map, List.map_cons, List.map_nil,
    Lin.eval_add, Lin.eval_one] at hokPerOp
  have hokPerOpB : IsBool (okPerOp.eval env) := by
    rw [hokPerOp, hopCar, hopCdr, hopAtom, hopCommit, hopOpen, hopSecret, hopNum, hopU64, hopComm,
      hvIsNil, hvIsCons, hvIsNum, hvIsU64, hvIsComm]
    exact isBool_weightedSum_op1 _ _ _ _ _ _ _ _ _ _
      (isBool_tagSum2 _ tag_nil_ne_cons)
      (isBool_tagSum2 _ tag_nil_ne_cons)
      IsBool.one IsBool.one
      (isBool_tagSum2 _ tag_comm_ne_num)
      (isBool_tagSum2 _ tag_comm_ne_num)
      (isBool_tagSum3 _ tag_num_ne_u64 tag_num_ne_comm tag_u64_ne_comm)
      (isBool_tagSum2 _ tag_num_ne_u64)
      (isBool_tagSum2 _ tag_comm_ne_num)
  refine bind_complete_step (x := (isOpTag, okPerOp)) hAnd hh ⟨hisOpTagB, hokPerOpB⟩ trivial
    fun _ _ _ hh => ?_
  refine bind_complete_step (caseSelectPtr_implements (H := H)) hh trivial trivial fun resVal _ hresVal hh => ?_
  simp only [caseSelectPtrSpec, evalShape, Shape.map, List.map_cons, List.map_nil,
    Lin.eval_const] at hresVal
  have hopSecB : IsBool (opSecret.eval env) := by rw [hopSecret]; split_ifs <;> simp [IsBool]
  have hactConsB : IsBool (activeConsUnpack.eval env) := by rw [hactiveConsUnpack]; split_ifs <;> simp [IsBool]
  have hactOpenB : IsBool (activeOpenComm.eval env) := by rw [hactiveOpenComm]; split_ifs <;> simp [IsBool]
  have hband : ∀ {x a b : VestaFp} {d : Decidable (a = 1 ∧ b = 1)},
      x = (@ite _ (a = 1 ∧ b = 1) d 1 0) → x = 1 → a = 1 ∧ b = 1 := by
    intro x a b d h h1; rw [h] at h1; split_ifs at h1 with hc'; exact hc'; exact absurd h1 zero_ne_one
  have hactDisj : ¬ (activeConsUnpack.eval env = 1 ∧ activeOpenComm.eval env = 1) := by
    intro ⟨hc1, ho1⟩
    have ⟨_, hcc⟩ := hband hactiveConsUnpack hc1
    have ⟨hsum1, _⟩ := hband hcarOrCdrCons hcc
    have ⟨_, hos⟩ := hband hactiveOpenComm ho1
    have ⟨hsum2, _⟩ := hband hopenOrSecretValid hos
    rw [Lin.eval_add, hopCar, hopCdr] at hsum1
    rw [Lin.eval_add, hopOpen, hopSecret] at hsum2
    by_cases h0' : opPtr.hash.eval env = VestaFp.ofNat 0
    · simp [h0', op1_ne 0 4 (by omega) (by omega) (by omega), op1_ne 0 5 (by omega) (by omega) (by omega)] at hsum2
    · by_cases h1' : opPtr.hash.eval env = VestaFp.ofNat 1
      · simp [h1', op1_ne 1 4 (by omega) (by omega) (by omega), op1_ne 1 5 (by omega) (by omega) (by omega)] at hsum2
      · simp [h0', h1'] at hsum1
  have hactAdvB : IsBool ((activeConsUnpack + activeOpenComm).eval env) := by
    rw [Lin.eval_add]; exact isBool_add_of_disjoint hactConsB hactOpenB hactDisj
  refine bind_complete_step (x := (opSecret, op1Pos.2.2.2.2, resVal))
    (selectPtr_implements (H := H)) hh hopSecB trivial fun op1AdvicePtr _ hop1AdvicePtr hh => ?_
  simp only [selectPtrSpec, evalShape_both, evalShape_single, evalShape_ptr] at hop1AdvicePtr
  have hadvWF : (activeConsUnpack + activeOpenComm).eval env = 1 →
      Ptr.WellFormedVal ⟨op1AdvicePtr.tag.eval env, op1AdvicePtr.hash.eval env⟩ := by
    intro hsum1
    rw [Lin.eval_add] at hsum1
    rcases (isBool_eq_one_add_of_disjoint hactConsB hactOpenB hactDisj).mp hsum1 with hc1 | ho1
    · have ⟨hopV1, hcc1⟩ := hband hactiveConsUnpack hc1
      have ⟨hact1, htag1⟩ := hband hopValid hopV1
      have htagEq : opPtr.tag.eval env = Tag.op := by
        rw [hisOpTag] at htag1; split_ifs at htag1 with h'; exact h'; exact absurd htag1 zero_ne_one
      have ⟨hcarcdr1, hvcons1⟩ := hband hcarOrCdrCons hcc1
      have hvtag : v.tag.eval env = Tag.cons := by
        rw [hvIsCons] at hvcons1; split_ifs at hvcons1 with h'; exact h'; exact absurd hvcons1 zero_ne_one
      rw [Lin.eval_add, hopCar, hopCdr] at hcarcdr1
      rcases hadv with h0' | ⟨_, hpairAdv, _⟩
      · exact absurd (h0'.symm.trans hact1) zero_ne_one
      · by_cases h0' : opPtr.hash.eval env = VestaFp.ofNat 0
        · obtain ⟨a, b, hpre', _, hwfA, _⟩ := hpairAdv htagEq (Or.inl h0') hvtag
          have hout := condOp1Poseidon_honest_cons (F := VestaFp) (H := H) proj Lang.poseidonT5Params
            _ h env (opCar + opCdr) opCommit activeConsUnpack activeOpenComm v a b hc1 hpre' hhOp1Pos
          dsimp only [evalShape_ptr] at hout
          have hopSec0 : opSecret.eval env = 0 := by
            simp [hopSecret, h0', op1_ne 0 5 (by omega) (by omega) (by omega)]
          have hresEq : (⟨resVal.tag.eval env, resVal.hash.eval env⟩ : Ptr VestaFp) = a := by
            rw [hresVal]
            simp only [weightedSumPtr, weightedSum, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
              hopCar, hopCdr, hopAtom, hopCommit, hopOpen, hopSecret, hopNum, hopU64, hopComm, h0',
              op1_ne 0 1 (by omega) (by omega) (by omega), op1_ne 0 2 (by omega) (by omega) (by omega),
              op1_ne 0 3 (by omega) (by omega) (by omega), op1_ne 0 4 (by omega) (by omega) (by omega),
              op1_ne 0 5 (by omega) (by omega) (by omega), op1_ne 0 6 (by omega) (by omega) (by omega),
              op1_ne 0 7 (by omega) (by omega) (by omega), op1_ne 0 8 (by omega) (by omega) (by omega),
              ↓reduceIte, one_mul, zero_mul, add_zero]
            rw [hcarRes, hvcons1]; simp only [↓reduceIte]; exact hout.1
          rw [hop1AdvicePtr, hopSec0]; simp only [zero_ne_one, ↓reduceIte, hresEq]; exact hwfA
        · by_cases h1' : opPtr.hash.eval env = VestaFp.ofNat 1
          · obtain ⟨a, b, hpre', _, _, hwfB⟩ := hpairAdv htagEq (Or.inr h1') hvtag
            have hout := condOp1Poseidon_honest_cons (F := VestaFp) (H := H) proj Lang.poseidonT5Params
              _ h env (opCar + opCdr) opCommit activeConsUnpack activeOpenComm v a b hc1 hpre' hhOp1Pos
            dsimp only [evalShape_ptr] at hout
            have hopSec0 : opSecret.eval env = 0 := by
              simp [hopSecret, h1', op1_ne 1 5 (by omega) (by omega) (by omega)]
            have hresEq : (⟨resVal.tag.eval env, resVal.hash.eval env⟩ : Ptr VestaFp) = b := by
              rw [hresVal]
              simp only [weightedSumPtr, weightedSum, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
                hopCar, hopCdr, hopAtom, hopCommit, hopOpen, hopSecret, hopNum, hopU64, hopComm, h1',
                op1_ne 1 0 (by omega) (by omega) (by omega), op1_ne 1 2 (by omega) (by omega) (by omega),
                op1_ne 1 3 (by omega) (by omega) (by omega), op1_ne 1 4 (by omega) (by omega) (by omega),
                op1_ne 1 5 (by omega) (by omega) (by omega), op1_ne 1 6 (by omega) (by omega) (by omega),
                op1_ne 1 7 (by omega) (by omega) (by omega), op1_ne 1 8 (by omega) (by omega) (by omega),
                ↓reduceIte, one_mul, zero_mul, add_zero, zero_add]
              rw [hcdrRes, hvcons1]; simp only [↓reduceIte]; exact hout.2
            rw [hop1AdvicePtr, hopSec0]; simp only [zero_ne_one, ↓reduceIte, hresEq]; exact hwfB
          · simp [h0', h1'] at hcarcdr1
    · have ⟨hopV1, hos1⟩ := hband hactiveOpenComm ho1
      have ⟨hact1, htag1⟩ := hband hopValid hopV1
      have htagEq : opPtr.tag.eval env = Tag.op := by
        rw [hisOpTag] at htag1; split_ifs at htag1 with h'; exact h'; exact absurd htag1 zero_ne_one
      have ⟨hopensec1, hvcn1⟩ := hband hopenOrSecretValid hos1
      have hcn_or : v.tag.eval env = Tag.comm ∨ v.tag.eval env = Tag.num := by
        rw [Lin.eval_add, hvIsComm, hvIsNum] at hvcn1
        by_cases hc' : v.tag.eval env = Tag.comm
        · exact Or.inl hc'
        · by_cases hn' : v.tag.eval env = Tag.num
          · exact Or.inr hn'
          · simp [hc', hn'] at hvcn1
      have hc0 : activeConsUnpack.eval env = 0 := hactConsB.resolve_right (fun h => hactDisj ⟨h, ho1⟩)
      rw [Lin.eval_add, hopOpen, hopSecret] at hopensec1
      rcases hadv with h0' | ⟨_, _, hcommAdv'⟩
      · exact absurd (h0'.symm.trans hact1) zero_ne_one
      · by_cases h4' : opPtr.hash.eval env = VestaFp.ofNat 4
        · obtain ⟨s, p, hpre', _, hwfP⟩ := hcommAdv' htagEq (Or.inl h4') hcn_or
          have hout := condOp1Poseidon_honest_comm (F := VestaFp) (H := H) proj Lang.poseidonT5Params
            _ h env (opCar + opCdr) opCommit activeConsUnpack activeOpenComm v s p hc0 ho1 hpre' hhOp1Pos
          dsimp only [evalShape_ptr] at hout
          have hopSec0 : opSecret.eval env = 0 := by
            simp [hopSecret, h4', op1_ne 4 5 (by omega) (by omega) (by omega)]
          have hresEq : (⟨resVal.tag.eval env, resVal.hash.eval env⟩ : Ptr VestaFp) = p := by
            rw [hresVal]
            simp only [weightedSumPtr, weightedSum, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
              hopCar, hopCdr, hopAtom, hopCommit, hopOpen, hopSecret, hopNum, hopU64, hopComm, h4',
              op1_ne 4 0 (by omega) (by omega) (by omega), op1_ne 4 1 (by omega) (by omega) (by omega),
              op1_ne 4 2 (by omega) (by omega) (by omega), op1_ne 4 3 (by omega) (by omega) (by omega),
              op1_ne 4 5 (by omega) (by omega) (by omega), op1_ne 4 6 (by omega) (by omega) (by omega),
              op1_ne 4 7 (by omega) (by omega) (by omega), op1_ne 4 8 (by omega) (by omega) (by omega),
              ↓reduceIte, one_mul, zero_mul, add_zero, zero_add]
            exact hout.2
          rw [hop1AdvicePtr, hopSec0]; simp only [zero_ne_one, ↓reduceIte, hresEq]; exact hwfP
        · by_cases h5' : opPtr.hash.eval env = VestaFp.ofNat 5
          · obtain ⟨s, p, hpre', _, hwfP⟩ := hcommAdv' htagEq (Or.inr h5') hcn_or
            have hout := condOp1Poseidon_honest_comm (F := VestaFp) (H := H) proj Lang.poseidonT5Params
              _ h env (opCar + opCdr) opCommit activeConsUnpack activeOpenComm v s p hc0 ho1 hpre' hhOp1Pos
            dsimp only [evalShape_ptr] at hout
            have hopSec1 : opSecret.eval env = 1 := by simp [hopSecret, h5']
            rw [hop1AdvicePtr, hopSec1]; simp only [↓reduceIte]; rw [hout.2]; exact hwfP
          · simp [h4', h5'] at hopensec1
  refine bind_complete_step (x := (activeConsUnpack + activeOpenComm, op1AdvicePtr.tag))
    (condAssertValTag_implements (F := VestaFp) (H := H) vestaFp_mod_ge_3) hh hactAdvB
    (fun h1 => (hadvWF h1).1) fun _ _ _ hh => ?_
  refine bind_complete_step (x := (activeConsUnpack + activeOpenComm, op1AdvicePtr))
    (condAssertNilCanon_implements (F := VestaFp) (H := H)) hh hactAdvB
    (fun h1 hnil => (hadvWF h1).2.1 hnil) fun _ _ _ hh => ?_
  refine bind_complete_step (x := (activeOpenComm, opSecret)) hAnd hh ⟨hactOpenB, hopSecB⟩ trivial
    fun activeSecret _ hactiveSecret hh => ?_
  simp only [boolAndSpec, evalShape_both, evalShape_single] at hactiveSecret
  have hactSecB : IsBool (activeSecret.eval env) := by rw [hactiveSecret]; split_ifs <;> simp [IsBool]
  refine bind_complete_step (x := (activeSecret, op1Pos.2.2.2.2))
    (condU64HashGate_implements (F := VestaFp) (H := H) Tag.u64) hh hactSecB trivial
    fun _ _ _ _ => ?_
  simp

theorem stepOp1Ptr_implements (proj : H → Store) :
    (stepOp1PtrSpec (H := H) proj).Implements
      (fun inp => stepOp1 (H := H) proj inp.1 inp.2.1 inp.2.2) :=
  ⟨stepOp1Ptr_sound proj, stepOp1Ptr_complete proj⟩

theorem stepOp1_causal (proj : H → Store) :
    GadgetCausal (F := VestaFp) (H := H) (In := Triple Single Ptr Ptr)
      (Out := Both (Both Ptr Single) Single)
      (fun inp => stepOp1 (H := H) proj inp.1 inp.2.1 inp.2.2) := by
  intro n ⟨active, opPtr, v⟩ hinp
  simp only [stepOp1, allWires_both, allWires_single, allWires_ptr,
    opsCausal_scope, output_scope, size_scope] at hinp ⊢
  obtain ⟨hact, ⟨hopT, hopH⟩, ⟨hvT, hvH⟩⟩ := hinp
  let Q : Nat → (Ptr (Lin VestaFp) × Lin VestaFp) × Lin VestaFp → Prop := fun m out =>
    ((out.1.1.tag.auxBelow m ∧ out.1.1.hash.auxBelow m) ∧ out.1.2.auxBelow m) ∧
      out.2.auxBelow m
  have hisEq := isEqual_causal (F := VestaFp) (H := H)
  have hAnd := boolAnd_causal (F := VestaFp) (H := H)
  refine causal_bind_lin (Q := Q) (hisEq n (opPtr.tag, .const Tag.op) ⟨hopT, trivial⟩)
    fun m0 isOpTag h0 hisOpTag => ?_
  refine causal_bind_lin (Q := Q) (hAnd m0 (active, isOpTag) ⟨hact.mono h0, hisOpTag⟩)
    fun m1 opValid h1 hopValid => ?_
  have h01 : n ≤ m1 := Nat.le_trans h0 h1
  refine causal_bind_lin (Q := Q) (hisEq m1 (opPtr.hash, .const (VestaFp.ofNat 0)) ⟨hopH.mono h01, trivial⟩)
    fun m2 opCar h2 hopCar => ?_
  have h02 : n ≤ m2 := Nat.le_trans h01 h2
  refine causal_bind_lin (Q := Q) (hisEq m2 (opPtr.hash, .const (VestaFp.ofNat 1)) ⟨hopH.mono h02, trivial⟩)
    fun m3 opCdr h3 hopCdr => ?_
  have h03 : n ≤ m3 := Nat.le_trans h02 h3
  refine causal_bind_lin (Q := Q) (hisEq m3 (opPtr.hash, .const (VestaFp.ofNat 2)) ⟨hopH.mono h03, trivial⟩)
    fun m4 opAtom h4 hopAtom => ?_
  have h04 : n ≤ m4 := Nat.le_trans h03 h4
  refine causal_bind_lin (Q := Q) (hisEq m4 (opPtr.hash, .const (VestaFp.ofNat 3)) ⟨hopH.mono h04, trivial⟩)
    fun m5 opCommit h5 hopCommit => ?_
  have h05 : n ≤ m5 := Nat.le_trans h04 h5
  refine causal_bind_lin (Q := Q) (hisEq m5 (opPtr.hash, .const (VestaFp.ofNat 4)) ⟨hopH.mono h05, trivial⟩)
    fun m6 opOpen h6 hopOpen => ?_
  have h06 : n ≤ m6 := Nat.le_trans h05 h6
  refine causal_bind_lin (Q := Q) (hisEq m6 (opPtr.hash, .const (VestaFp.ofNat 5)) ⟨hopH.mono h06, trivial⟩)
    fun m7 opSecret h7 hopSecret => ?_
  have h07 : n ≤ m7 := Nat.le_trans h06 h7
  refine causal_bind_lin (Q := Q) (hisEq m7 (opPtr.hash, .const (VestaFp.ofNat 6)) ⟨hopH.mono h07, trivial⟩)
    fun m8 opNum h8 hopNum => ?_
  have h08 : n ≤ m8 := Nat.le_trans h07 h8
  refine causal_bind_lin (Q := Q) (hisEq m8 (opPtr.hash, .const (VestaFp.ofNat 7)) ⟨hopH.mono h08, trivial⟩)
    fun m9 opU64 h9 hopU64 => ?_
  have h09 : n ≤ m9 := Nat.le_trans h08 h9
  refine causal_bind_lin (Q := Q) (hisEq m9 (opPtr.hash, .const (VestaFp.ofNat 8)) ⟨hopH.mono h09, trivial⟩)
    fun m10 opComm h10 hopComm => ?_
  have h0_10 : n ≤ m10 := Nat.le_trans h09 h10
  refine causal_bind_lin (Q := Q) (hisEq m10 (v.tag, .const Tag.nil) ⟨hvT.mono h0_10, trivial⟩)
    fun m11 vIsNil h11 hvIsNil => ?_
  have h0_11 : n ≤ m11 := Nat.le_trans h0_10 h11
  refine causal_bind_lin (Q := Q) (hisEq m11 (v.tag, .const Tag.cons) ⟨hvT.mono h0_11, trivial⟩)
    fun m12 vIsCons h12 hvIsCons => ?_
  have h0_12 : n ≤ m12 := Nat.le_trans h0_11 h12
  refine causal_bind_lin (Q := Q) (hisEq m12 (v.tag, .const Tag.num) ⟨hvT.mono h0_12, trivial⟩)
    fun m13 vIsNum h13 hvIsNum => ?_
  have h0_13 : n ≤ m13 := Nat.le_trans h0_12 h13
  refine causal_bind_lin (Q := Q) (hisEq m13 (v.tag, .const Tag.u64) ⟨hvT.mono h0_13, trivial⟩)
    fun m14 vIsU64 h14 hvIsU64 => ?_
  have h0_14 : n ≤ m14 := Nat.le_trans h0_13 h14
  refine causal_bind_lin (Q := Q) (hisEq m14 (v.tag, .const Tag.comm) ⟨hvT.mono h0_14, trivial⟩)
    fun m15 vIsComm h15 hvIsComm => ?_
  have hm2_15 : m2 ≤ m15 := by omega
  have hm3_15 : m3 ≤ m15 := by omega
  have hm12_15 : m12 ≤ m15 := by omega
  refine causal_bind_lin (Q := Q)
    (hAnd m15 (opCar + opCdr, vIsCons) ⟨⟨hopCar.mono hm2_15, hopCdr.mono hm3_15⟩, hvIsCons.mono hm12_15⟩)
    fun m16 carOrCdrCons h16 hcarOrCdrCons => ?_
  refine causal_bind_lin (Q := Q)
    (hAnd m16 (opValid, carOrCdrCons) ⟨hopValid.mono (by omega), hcarOrCdrCons⟩)
    fun m17 activeConsUnpack h17 hactiveConsUnpack => ?_
  refine causal_bind_lin (Q := Q)
    (hAnd m17 (opOpen + opSecret, vIsComm + vIsNum)
      ⟨⟨hopOpen.mono (by omega), hopSecret.mono (by omega)⟩,
       ⟨hvIsComm.mono (by omega), hvIsNum.mono (by omega)⟩⟩)
    fun m18 openOrSecretValid h18 hopenOrSecretValid => ?_
  refine causal_bind_lin (Q := Q)
    (hAnd m18 (opValid, openOrSecretValid) ⟨hopValid.mono (by omega), hopenOrSecretValid⟩)
    fun m19 activeOpenComm h19 hactiveOpenComm => ?_
  refine causal_bind (P := fun m (p : Ptr (Lin VestaFp) × Ptr (Lin VestaFp) × Lin VestaFp × Lin VestaFp × Ptr (Lin VestaFp)) =>
      AllWires.all (T := Both Ptr (Both Ptr (Triple Single Single Ptr))) (Lin.auxBelow m) p) (Q := Q)
    (condOp1Poseidon_causal (F := VestaFp) (H := H) proj Lang.poseidonT5Params m19
      ((opCar + opCdr, opCommit, activeConsUnpack, activeOpenComm), v)
      ⟨⟨⟨hopCar.mono (by omega), hopCdr.mono (by omega)⟩, hopCommit.mono (by omega),
        hactiveConsUnpack.mono (by omega), hactiveOpenComm⟩,
       hvT.mono (by omega), hvH.mono (by omega)⟩)
    fun m20 op1Pos h20 hop1Pos => ?_
  refine causal_bind_ptr (Q := Q)
    (selectPtr_causal (H := H) m20 (vIsCons, op1Pos.1, nilPtrLin)
      ⟨hvIsCons.mono (by omega), hop1Pos.1, allWires_constPtr m20 nilPtr⟩)
    fun m21 carRes h21 hcarRes => ?_
  refine causal_bind_ptr (Q := Q)
    (selectPtr_causal (H := H) m21 (vIsCons, op1Pos.2.1, nilPtrLin)
      ⟨hvIsCons.mono (by omega), ⟨hop1Pos.2.1.1.mono h21, hop1Pos.2.1.2.mono h21⟩,
       allWires_constPtr m21 nilPtr⟩)
    fun m22 cdrRes h22 hcdrRes => ?_
  have hcommitH : op1Pos.2.2.1.auxBelow m22 := hop1Pos.2.2.1.mono (by omega)
  have hcommRes : AllWires.all (T := Both Single Ptr) (Lin.auxBelow m22) (op1Pos.2.2.2.1, op1Pos.2.2.2.2) :=
    ⟨hop1Pos.2.2.2.1.mono (by omega), hop1Pos.2.2.2.2.1.mono (by omega), hop1Pos.2.2.2.2.2.mono (by omega)⟩
  refine causal_bind_lin (Q := Q)
    (hAnd m22 (opU64, vIsNum) ⟨hopU64.mono (by omega), hvIsNum.mono (by omega)⟩)
    fun m25 u64Num h25 hu64Num => ?_
  refine causal_bind_lin (Q := Q)
    (hAnd m25 (opValid, u64Num) ⟨hopValid.mono (by omega), hu64Num⟩)
    fun m26 activeTrunc h26 hactiveTrunc => ?_
  refine causal_bind_lin (Q := Q)
    (u64Truncate_causal (F := VestaFp) (H := H) 255 m26 (activeTrunc, v.hash)
      ⟨hactiveTrunc, hvH.mono (by omega)⟩)
    fun m27 truncHash h27 htruncHash => ?_
  refine causal_bind_lin (Q := Q)
    (select_causal (F := VestaFp) (H := H) m27 (vIsNum, truncHash, v.hash)
      ⟨hvIsNum.mono (by omega), htruncHash, hvH.mono (by omega)⟩)
    fun m28 u64Hash h28 hu64Hash => ?_
  refine causal_bind_lin (Q := Q) (caseSelect_causal (F := VestaFp) (H := H) m28 _ (by
    intro p hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact ⟨hopCar.mono (by omega), hvIsNil.mono (by omega), hvIsCons.mono (by omega)⟩
    · exact ⟨hopCdr.mono (by omega), hvIsNil.mono (by omega), hvIsCons.mono (by omega)⟩
    · exact ⟨hopAtom.mono (by omega), trivial⟩
    · exact ⟨hopCommit.mono (by omega), trivial⟩
    · exact ⟨hopOpen.mono (by omega), hvIsComm.mono (by omega), hvIsNum.mono (by omega)⟩
    · exact ⟨hopSecret.mono (by omega), hvIsComm.mono (by omega), hvIsNum.mono (by omega)⟩
    · exact ⟨hopNum.mono (by omega), ⟨hvIsNum.mono (by omega), hvIsU64.mono (by omega)⟩, hvIsComm.mono (by omega)⟩
    · exact ⟨hopU64.mono (by omega), hvIsNum.mono (by omega), hvIsU64.mono (by omega)⟩
    · exact ⟨hopComm.mono (by omega), hvIsComm.mono (by omega), hvIsNum.mono (by omega)⟩))
    fun m29 okPerOp h29 hokPerOp => ?_
  refine causal_bind_lin (Q := Q)
    (hAnd m29 (isOpTag, okPerOp) ⟨hisOpTag.mono (by omega), hokPerOp⟩)
    fun m30 isOk h30 hisOk => ?_
  refine causal_bind_ptr (Q := Q) (caseSelectPtr_causal (H := H) m30 _ (by
    intro p hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact ⟨hopCar.mono (by omega), hcarRes.1.mono (by omega), hcarRes.2.mono (by omega)⟩
    · exact ⟨hopCdr.mono (by omega), hcdrRes.1.mono (by omega), hcdrRes.2.mono (by omega)⟩
    · exact ⟨hopAtom.mono (by omega), allWires_boolPtrLin (by simpa using hvIsCons.mono (by omega))⟩
    · exact ⟨hopCommit.mono (by omega), trivial, hcommitH.mono (by omega)⟩
    · exact ⟨hopOpen.mono (by omega), hcommRes.2.1.mono (by omega), hcommRes.2.2.mono (by omega)⟩
    · exact ⟨hopSecret.mono (by omega), trivial, hcommRes.1.mono (by omega)⟩
    · exact ⟨hopNum.mono (by omega), trivial, hvH.mono (by omega)⟩
    · exact ⟨hopU64.mono (by omega), trivial, hu64Hash.mono (by omega)⟩
    · exact ⟨hopComm.mono (by omega), trivial, hvH.mono (by omega)⟩))
    fun m31 resVal h31 hresVal => ?_
  refine causal_bind_ptr (Q := Q)
    (selectPtr_causal (H := H) m31 (opSecret, op1Pos.2.2.2.2, resVal)
      ⟨hopSecret.mono (by omega), ⟨hcommRes.2.1.mono (by omega), hcommRes.2.2.mono (by omega)⟩, hresVal⟩)
    fun m32 op1AdvicePtr h32 hop1AdvicePtr => ?_
  refine causal_bind (P := fun _ _ => True) (Q := Q)
    (condAssertValTag_causal (F := VestaFp) (H := H) m32
      (activeConsUnpack + activeOpenComm, op1AdvicePtr.tag)
      ⟨⟨hactiveConsUnpack.mono (by omega), hactiveOpenComm.mono (by omega)⟩, hop1AdvicePtr.1⟩)
    fun m33 _ h33 _ => ?_
  refine causal_bind (P := fun _ _ => True) (Q := Q)
    (condAssertNilCanon_causal (F := VestaFp) (H := H) m33
      (activeConsUnpack + activeOpenComm, op1AdvicePtr)
      ⟨⟨hactiveConsUnpack.mono (by omega), hactiveOpenComm.mono (by omega)⟩,
       ⟨hop1AdvicePtr.1.mono h33, hop1AdvicePtr.2.mono h33⟩⟩)
    fun m34 _ h34 _ => ?_
  refine causal_bind_lin (Q := Q)
    (hAnd m34 (activeOpenComm, opSecret) ⟨hactiveOpenComm.mono (by omega), hopSecret.mono (by omega)⟩)
    fun m35 activeSecret h35 hactiveSecret => ?_
  refine causal_bind_lin (Q := Q)
    (condU64HashGate_causal (F := VestaFp) (H := H) Tag.u64 m35 (activeSecret, op1Pos.2.2.2.2)
      ⟨hactiveSecret, ⟨hcommRes.2.1.mono (by omega), hcommRes.2.2.mono (by omega)⟩⟩)
    fun m36 secU64Hash h36 hsecU64Hash => ?_
  exact ⟨by simp, by simpa [Q] using ⟨⟨⟨hresVal.1.mono (by omega), hresVal.2.mono (by omega)⟩,
    hisOk.mono (by omega)⟩, hsecU64Hash⟩⟩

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
  have hpost := stepOp1Ptr_sound_queries proj n env (active, opPtr, v)
    (by simp [stepOp1PtrSpec, hact, IsBool]) hc
  simp only [evalShape_both, evalShape_single] at hpost
  rw [hact, hop, hv] at hpost
  have h1 := hpost.2.2 rfl
  dsimp only at h1 ⊢
  cases op with
  | car =>
    simp only [VM.op1Ptr, Op1.code, ne_eq, not_true_eq_false, ↓reduceIte] at h1
    cases val with
    | cons a d =>
      simp only [encodeVal, ↓reduceIte] at h1
      obtain ⟨herr, ⟨b, hhash, hmem⟩, _, _, _⟩ := h1
      rcases hashPair_eq_imp_eq_or_collision hhash with ⟨ha, _⟩ | hcol
      · exact Or.inr ⟨herr, ha⟩
      · refine Or.inl (HasLane1Collision.of_two ?_ ?_ hcol)
        · exact List.mem_append_right _ hmem
        · exact List.mem_append_left _ (by simp [valQueries])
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
      · refine Or.inl (HasLane1Collision.of_two ?_ ?_ hcol)
        · exact List.mem_append_right _ hmem
        · exact List.mem_append_left _ (by simp [valQueries])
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
      exact ⟨herr, ⟨sec, hch, List.mem_append_right _ hmem⟩, hvt, hnc, hsu⟩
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
      exact ⟨herr, sec, payload, hch, List.mem_append_right _ hmem, hres, hvt, hnc, hsu⟩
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

private theorem stepOp1_honest_openings (proj : H → Store) (n : Nat) (h : H) (env : Env VestaFp)
    (active : Lin VestaFp) (opPtr v : Ptr (Lin VestaFp))
    (hpre : IsBool (active.eval env))
    (hact1 : active.eval env = 1)
    (hadv : stepOp1PtrAdvice proj h
      (active.eval env, evalShape (In := Ptr) env opPtr, evalShape (In := Ptr) env v))
    (hh : Honest h env n ((stepOp1 (H := H) proj active opPtr v).ops n)) :
    let out := evalShape (In := Both (Both Ptr Single) Single) env
      ((stepOp1 (H := H) proj active opPtr v).output n)
    opPtr.tag.eval env = Tag.op →
      (opPtr.hash.eval env = VestaFp.ofNat 0 → v.tag.eval env = Tag.cons →
        ∀ a b, (proj h).pairs[v.hash.eval env]? = some (a, b) → out.1.1 = a) ∧
      (opPtr.hash.eval env = VestaFp.ofNat 1 → v.tag.eval env = Tag.cons →
        ∀ a b, (proj h).pairs[v.hash.eval env]? = some (a, b) → out.1.1 = b) ∧
      (opPtr.hash.eval env = VestaFp.ofNat 4 →
        (v.tag.eval env = Tag.comm ∨ v.tag.eval env = Tag.num) →
        ∀ s p, (proj h).comms[v.hash.eval env]? = some (s, p) → out.1.1 = p) ∧
      (opPtr.hash.eval env = VestaFp.ofNat 5 →
        (v.tag.eval env = Tag.comm ∨ v.tag.eval env = Tag.num) →
        ∀ s p, (proj h).comms[v.hash.eval env]? = some (s, p) →
          out.1.1 = ⟨Tag.num, s⟩ ∧ out.2 = (if p.tag = Tag.u64 then p.hash else 0)) := by
  dsimp only [stepOp1] at hh ⊢
  simp only [honest_scope, output_scope] at hh ⊢
  let P : (Ptr (Lin VestaFp) × Lin VestaFp) × Lin VestaFp → Prop := fun out =>
    opPtr.tag.eval env = Tag.op →
      (opPtr.hash.eval env = VestaFp.ofNat 0 → v.tag.eval env = Tag.cons →
        ∀ a b, (proj h).pairs[v.hash.eval env]? = some (a, b) →
          evalShape (In := Ptr) env out.1.1 = a) ∧
      (opPtr.hash.eval env = VestaFp.ofNat 1 → v.tag.eval env = Tag.cons →
        ∀ a b, (proj h).pairs[v.hash.eval env]? = some (a, b) →
          evalShape (In := Ptr) env out.1.1 = b) ∧
      (opPtr.hash.eval env = VestaFp.ofNat 4 →
        (v.tag.eval env = Tag.comm ∨ v.tag.eval env = Tag.num) →
        ∀ s p, (proj h).comms[v.hash.eval env]? = some (s, p) →
          evalShape (In := Ptr) env out.1.1 = p) ∧
      (opPtr.hash.eval env = VestaFp.ofNat 5 →
        (v.tag.eval env = Tag.comm ∨ v.tag.eval env = Tag.num) →
        ∀ s p, (proj h).comms[v.hash.eval env]? = some (s, p) →
          evalShape (In := Ptr) env out.1.1 = ⟨Tag.num, s⟩ ∧
          out.2.eval env = (if p.tag = Tag.u64 then p.hash else 0))
  change P _
  have hisEq := (isEqual_verified (F := VestaFp) (H := H)).implements
  have hAnd := boolAnd_implements (F := VestaFp) (H := H)
  refine bind_honest_step (P := P) (x := (opPtr.tag, .const Tag.op)) hisEq hh trivial trivial
    fun isOpTag _ _ _ hisOpTag hh => ?_
  simp only [isEqualSpec, evalShape_both, evalShape_single, Lin.eval_const] at hisOpTag
  have hisOpTagB : IsBool (isOpTag.eval env) := by rw [hisOpTag]; split_ifs <;> simp [IsBool]
  refine bind_honest_step (P := P) (x := (active, isOpTag)) hAnd hh ⟨hpre, hisOpTagB⟩ trivial
    fun opValid _ _ _ hopValid hh => ?_
  simp only [boolAndSpec, evalShape_both, evalShape_single] at hopValid
  have hopValidB : IsBool (opValid.eval env) := by rw [hopValid]; split_ifs <;> simp [IsBool]
  refine bind_honest_step (P := P) (x := (opPtr.hash, .const (VestaFp.ofNat 0))) hisEq hh trivial trivial fun opCar _ _ _ hopCar hh => ?_
  refine bind_honest_step (P := P) (x := (opPtr.hash, .const (VestaFp.ofNat 1))) hisEq hh trivial trivial fun opCdr _ _ _ hopCdr hh => ?_
  refine bind_honest_step (P := P) (x := (opPtr.hash, .const (VestaFp.ofNat 2))) hisEq hh trivial trivial fun opAtom _ _ _ hopAtom hh => ?_
  refine bind_honest_step (P := P) (x := (opPtr.hash, .const (VestaFp.ofNat 3))) hisEq hh trivial trivial fun opCommit _ _ _ hopCommit hh => ?_
  refine bind_honest_step (P := P) (x := (opPtr.hash, .const (VestaFp.ofNat 4))) hisEq hh trivial trivial fun opOpen _ _ _ hopOpen hh => ?_
  refine bind_honest_step (P := P) (x := (opPtr.hash, .const (VestaFp.ofNat 5))) hisEq hh trivial trivial fun opSecret _ _ _ hopSecret hh => ?_
  refine bind_honest_step (P := P) (x := (opPtr.hash, .const (VestaFp.ofNat 6))) hisEq hh trivial trivial fun opNum _ _ _ hopNum hh => ?_
  refine bind_honest_step (P := P) (x := (opPtr.hash, .const (VestaFp.ofNat 7))) hisEq hh trivial trivial fun opU64 _ _ _ hopU64 hh => ?_
  refine bind_honest_step (P := P) (x := (opPtr.hash, .const (VestaFp.ofNat 8))) hisEq hh trivial trivial fun opComm _ _ _ hopComm hh => ?_
  refine bind_honest_step (P := P) (x := (v.tag, .const Tag.nil)) hisEq hh trivial trivial fun vIsNil _ _ _ hvIsNil hh => ?_
  refine bind_honest_step (P := P) (x := (v.tag, .const Tag.cons)) hisEq hh trivial trivial fun vIsCons _ _ _ hvIsCons hh => ?_
  refine bind_honest_step (P := P) (x := (v.tag, .const Tag.num)) hisEq hh trivial trivial fun vIsNum _ _ _ hvIsNum hh => ?_
  refine bind_honest_step (P := P) (x := (v.tag, .const Tag.u64)) hisEq hh trivial trivial fun vIsU64 _ _ _ hvIsU64 hh => ?_
  refine bind_honest_step (P := P) (x := (v.tag, .const Tag.comm)) hisEq hh trivial trivial fun vIsComm _ _ _ hvIsComm hh => ?_
  simp only [isEqualSpec, evalShape_both, evalShape_single, Lin.eval_const] at hopCar hopCdr hopAtom hopCommit hopOpen hopSecret hopNum hopU64 hopComm hvIsNil hvIsCons hvIsNum hvIsU64 hvIsComm
  have hvIsConsB : IsBool (vIsCons.eval env) := by rw [hvIsCons]; split_ifs <;> simp [IsBool]
  have hvIsNumB : IsBool (vIsNum.eval env) := by rw [hvIsNum]; split_ifs <;> simp [IsBool]
  have hopU64B : IsBool (opU64.eval env) := by rw [hopU64]; split_ifs <;> simp [IsBool]
  have hCarCdrB : IsBool ((opCar + opCdr).eval env) := by
    rw [Lin.eval_add, hopCar, hopCdr]
    exact isBool_opSum2 _ (by omega) (by omega) (by omega)
  have hOpenSecB : IsBool ((opOpen + opSecret).eval env) := by
    rw [Lin.eval_add, hopOpen, hopSecret]
    exact isBool_opSum2 _ (by omega) (by omega) (by omega)
  have hvCommNumB : IsBool ((vIsComm + vIsNum).eval env) := by
    rw [Lin.eval_add, hvIsComm, hvIsNum]
    exact isBool_tagSum2 _ tag_comm_ne_num
  refine bind_honest_step (P := P) (x := (opCar + opCdr, vIsCons)) hAnd hh ⟨hCarCdrB, hvIsConsB⟩ trivial
    fun carOrCdrCons _ _ _ hcarOrCdrCons hh => ?_
  simp only [boolAndSpec, evalShape_both, evalShape_single] at hcarOrCdrCons
  have hcarOrCdrConsB : IsBool (carOrCdrCons.eval env) := by rw [hcarOrCdrCons]; split_ifs <;> simp [IsBool]
  refine bind_honest_step (P := P) (x := (opValid, carOrCdrCons)) hAnd hh ⟨hopValidB, hcarOrCdrConsB⟩
    trivial fun activeConsUnpack _ _ _ hactiveConsUnpack hh => ?_
  simp only [boolAndSpec, evalShape_both, evalShape_single] at hactiveConsUnpack
  have hconsAdv : (condUnconsPairSpec (F := VestaFp) (H := H) proj Lang.poseidonT5Params Tag.cons).advice h
      (evalShape (In := Both Single Ptr) env (activeConsUnpack, v)) := by
    simp only [condUnconsPairSpec, evalShape_both, evalShape_single, evalShape_ptr]
    by_cases hact : activeConsUnpack.eval env = 1
    · right
      have ⟨hopV1, hcc1⟩ : opValid.eval env = 1 ∧ carOrCdrCons.eval env = 1 := by
        rw [hactiveConsUnpack] at hact; split_ifs at hact with h'; exact h'; exact absurd hact zero_ne_one
      have ⟨_, htag1⟩ : active.eval env = 1 ∧ isOpTag.eval env = 1 := by
        rw [hopValid] at hopV1; split_ifs at hopV1 with h'; exact h'; exact absurd hopV1 zero_ne_one
      have htagEq : opPtr.tag.eval env = Tag.op := by
        rw [hisOpTag] at htag1; split_ifs at htag1 with h'; exact h'; exact absurd htag1 zero_ne_one
      have ⟨hsum1, hvcons1⟩ : (opCar + opCdr).eval env = 1 ∧ vIsCons.eval env = 1 := by
        rw [hcarOrCdrCons] at hcc1; split_ifs at hcc1 with h'; exact h'; exact absurd hcc1 zero_ne_one
      have hvtag : v.tag.eval env = Tag.cons := by
        rw [hvIsCons] at hvcons1; split_ifs at hvcons1 with h'; exact h'; exact absurd hvcons1 zero_ne_one
      have hcc_or : opPtr.hash.eval env = VestaFp.ofNat 0 ∨ opPtr.hash.eval env = VestaFp.ofNat 1 := by
        rw [Lin.eval_add, hopCar, hopCdr] at hsum1
        by_cases h0' : opPtr.hash.eval env = VestaFp.ofNat 0
        · exact Or.inl h0'
        · by_cases h1' : opPtr.hash.eval env = VestaFp.ofNat 1
          · exact Or.inr h1'
          · simp [h0', h1'] at hsum1
      rcases hadv with h0' | ⟨_, hpairAdv, _⟩
      · exact absurd (h0'.symm.trans hact1) zero_ne_one
      · obtain ⟨a, b, hpre', hhash', _, _⟩ := hpairAdv htagEq hcc_or hvtag
        exact ⟨hact, hvtag, a, b, hpre', hhash'⟩
    · left
      rw [hactiveConsUnpack] at hact ⊢; split_ifs at hact ⊢; exact absurd rfl hact; rfl
  refine bind_honest_step (P := P) (x := (opOpen + opSecret, vIsComm + vIsNum)) hAnd hh
    ⟨hOpenSecB, hvCommNumB⟩ trivial fun openOrSecretValid _ _ _ hopenOrSecretValid hh => ?_
  simp only [boolAndSpec, evalShape_both, evalShape_single] at hopenOrSecretValid
  have hopenOrSecretValidB : IsBool (openOrSecretValid.eval env) := by
    rw [hopenOrSecretValid]; split_ifs <;> simp [IsBool]
  refine bind_honest_step (P := P) (x := (opValid, openOrSecretValid)) hAnd hh
    ⟨hopValidB, hopenOrSecretValidB⟩ trivial fun activeOpenComm _ _ _ hactiveOpenComm hh => ?_
  simp only [boolAndSpec, evalShape_both, evalShape_single] at hactiveOpenComm
  have hOp1PosPre : (condOp1PoseidonSpec (F := VestaFp) (H := H) proj Lang.poseidonT5Params).pre
      (evalShape (In := Both (Both Single (Triple Single Single Single)) Ptr) env
        ((opCar + opCdr, opCommit, activeConsUnpack, activeOpenComm), v)) := by
    simp only [condOp1PoseidonSpec, evalShape_both, evalShape_single, evalShape_ptr]
    have hopCommitB : IsBool (opCommit.eval env) := by rw [hopCommit]; split_ifs <;> simp [IsBool]
    have hactConsB : IsBool (activeConsUnpack.eval env) := by rw [hactiveConsUnpack]; split_ifs <;> simp [IsBool]
    have hactCommB : IsBool (activeOpenComm.eval env) := by rw [hactiveOpenComm]; split_ifs <;> simp [IsBool]
    have hband : ∀ {x a b : VestaFp} {d : Decidable (a = 1 ∧ b = 1)},
        x = (@ite _ (a = 1 ∧ b = 1) d 1 0) → x = 1 → a = 1 ∧ b = 1 := by
      intro x a b d h h1; rw [h] at h1; split_ifs at h1 with hc; exact hc; exact absurd h1 zero_ne_one
    refine ⟨hCarCdrB, hopCommitB, hactConsB, hactCommB, ?_, ?_, ?_⟩
    · intro h1
      have ⟨_, hcc⟩ := hband hactiveConsUnpack h1
      have ⟨hsum1, _⟩ := hband hcarOrCdrCons hcc
      refine ⟨hsum1, ?_⟩
      rw [Lin.eval_add, hopCar, hopCdr] at hsum1
      by_cases h0' : opPtr.hash.eval env = VestaFp.ofNat 0
      · simp [hopCommit, h0', op1_ne 0 3 (by omega) (by omega) (by omega)]
      · by_cases h1' : opPtr.hash.eval env = VestaFp.ofNat 1
        · simp [hopCommit, h1', op1_ne 1 3 (by omega) (by omega) (by omega)]
        · simp [h0', h1'] at hsum1
    · intro h1
      have ⟨_, hos⟩ := hband hactiveOpenComm h1
      have ⟨hsum1, _⟩ := hband hopenOrSecretValid hos
      rw [Lin.eval_add, hopOpen, hopSecret] at hsum1
      by_cases h4' : opPtr.hash.eval env = VestaFp.ofNat 4
      · simp [Lin.eval_add, hopCar, hopCdr, hopCommit, h4',
          op1_ne 4 0 (by omega) (by omega) (by omega), op1_ne 4 1 (by omega) (by omega) (by omega),
          op1_ne 4 3 (by omega) (by omega) (by omega)]
      · by_cases h5' : opPtr.hash.eval env = VestaFp.ofNat 5
        · simp [Lin.eval_add, hopCar, hopCdr, hopCommit, h5',
            op1_ne 5 0 (by omega) (by omega) (by omega), op1_ne 5 1 (by omega) (by omega) (by omega),
            op1_ne 5 3 (by omega) (by omega) (by omega)]
        · simp [h4', h5'] at hsum1
    · intro h1
      have h3' : opPtr.hash.eval env = VestaFp.ofNat 3 := by
        rw [hopCommit] at h1; split_ifs at h1 with hc; exact hc; exact absurd h1 zero_ne_one
      simp [Lin.eval_add, hopCar, hopCdr, h3',
        op1_ne 3 0 (by omega) (by omega) (by omega), op1_ne 3 1 (by omega) (by omega) (by omega)]
  have hOp1PosAdv : (condOp1PoseidonSpec (F := VestaFp) (H := H) proj Lang.poseidonT5Params).advice h
      (evalShape (In := Both (Both Single (Triple Single Single Single)) Ptr) env
        ((opCar + opCdr, opCommit, activeConsUnpack, activeOpenComm), v)) := by
    simp only [condOp1PoseidonSpec, evalShape_both, evalShape_single, evalShape_ptr]
    have hband : ∀ {x a b : VestaFp} {d : Decidable (a = 1 ∧ b = 1)},
        x = (@ite _ (a = 1 ∧ b = 1) d 1 0) → x = 1 → a = 1 ∧ b = 1 := by
      intro x a b d h h1; rw [h] at h1; split_ifs at h1 with hc; exact hc; exact absurd h1 zero_ne_one
    refine ⟨fun hact => ?_, fun hact => ?_⟩
    · simp only [condUnconsPairSpec, evalShape_both, evalShape_single, evalShape_ptr] at hconsAdv
      rcases hconsAdv with h0 | ⟨_, _, a, b, hpre', hhash'⟩
      · exact absurd (h0.symm.trans hact) zero_ne_one
      · exact ⟨a, b, hpre', hhash'⟩
    · have ⟨hopV1, hos1⟩ := hband hactiveOpenComm hact
      have ⟨_, htag1⟩ := hband hopValid hopV1
      have htagEq : opPtr.tag.eval env = Tag.op := by
        rw [hisOpTag] at htag1; split_ifs at htag1 with hc; exact hc; exact absurd htag1 zero_ne_one
      have ⟨hsum1, hvcn1⟩ := hband hopenOrSecretValid hos1
      have hos_or : opPtr.hash.eval env = VestaFp.ofNat 4 ∨ opPtr.hash.eval env = VestaFp.ofNat 5 := by
        rw [Lin.eval_add, hopOpen, hopSecret] at hsum1
        by_cases h4' : opPtr.hash.eval env = VestaFp.ofNat 4
        · exact Or.inl h4'
        · by_cases h5' : opPtr.hash.eval env = VestaFp.ofNat 5
          · exact Or.inr h5'
          · simp [h4', h5'] at hsum1
      have hcn_or : v.tag.eval env = Tag.comm ∨ v.tag.eval env = Tag.num := by
        rw [Lin.eval_add, hvIsComm, hvIsNum] at hvcn1
        by_cases hc' : v.tag.eval env = Tag.comm
        · exact Or.inl hc'
        · by_cases hn' : v.tag.eval env = Tag.num
          · exact Or.inr hn'
          · simp [hc', hn'] at hvcn1
      rcases hadv with h0' | ⟨_, _, hcommAdv'⟩
      · exact absurd (h0'.symm.trans hact1) zero_ne_one
      · obtain ⟨s, p, hpre', hhash', _⟩ := hcommAdv' htagEq hos_or hcn_or
        exact ⟨s, p, hpre', hhash'⟩
  refine bind_honest_step (P := P)
    (x := ((opCar + opCdr, opCommit, activeConsUnpack, activeOpenComm), v))
    (condOp1Poseidon_implements (F := VestaFp) (H := H) proj Lang.poseidonT5Params)
    hh hOp1PosPre hOp1PosAdv fun op1Pos _ hop1PosEq hhOp1Pos _ hh => ?_
  refine bind_honest_step (P := P) (x := (vIsCons, op1Pos.1, nilPtrLin)) (selectPtr_implements (H := H))
    hh hvIsConsB trivial fun carRes _ _ _ hcarRes hh => ?_
  refine bind_honest_step (P := P) (x := (vIsCons, op1Pos.2.1, nilPtrLin)) (selectPtr_implements (H := H))
    hh hvIsConsB trivial fun cdrRes _ _ _ hcdrRes hh => ?_
  simp only [selectPtrSpec, evalShape_both, evalShape_single, evalShape_ptr]
    at hcarRes hcdrRes
  refine bind_honest_step (P := P) (x := (opU64, vIsNum)) hAnd hh ⟨hopU64B, hvIsNumB⟩ trivial
    fun u64Num _ _ _ hu64Num hh => ?_
  simp only [boolAndSpec, evalShape_both, evalShape_single] at hu64Num
  have hu64NumB : IsBool (u64Num.eval env) := by rw [hu64Num]; split_ifs <;> simp [IsBool]
  refine bind_honest_step (P := P) (x := (opValid, u64Num)) hAnd hh ⟨hopValidB, hu64NumB⟩ trivial
    fun activeTrunc _ _ _ hactiveTrunc hh => ?_
  simp only [boolAndSpec, evalShape_both, evalShape_single] at hactiveTrunc
  have hactiveTruncB : IsBool (activeTrunc.eval env) := by rw [hactiveTrunc]; split_ifs <;> simp [IsBool]
  refine bind_honest_step (P := P) (x := (activeTrunc, v.hash))
    (u64Truncate_implements (F := VestaFp) (H := H) 255 (by omega) vestaFp_mod_ge_64 vestaFp_mod_le_255)
    hh hactiveTruncB trivial fun _ _ _ _ _ hh => ?_
  refine bind_honest_step (P := P) (x := (vIsNum, _, v.hash))
    (select_implements (F := VestaFp) (H := H)) hh hvIsNumB trivial fun _ _ _ _ _ hh => ?_
  refine bind_honest_step
    (caseSelect_implements (F := VestaFp) (H := H)) hh trivial trivial fun okPerOp _ _ _ hokPerOp hh => ?_
  simp only [caseSelectSpec, evalShape, Shape.map, List.map_cons, List.map_nil,
    Lin.eval_add, Lin.eval_one] at hokPerOp
  have hokPerOpB : IsBool (okPerOp.eval env) := by
    rw [hokPerOp, hopCar, hopCdr, hopAtom, hopCommit, hopOpen, hopSecret, hopNum, hopU64, hopComm,
      hvIsNil, hvIsCons, hvIsNum, hvIsU64, hvIsComm]
    exact isBool_weightedSum_op1 _ _ _ _ _ _ _ _ _ _
      (isBool_tagSum2 _ tag_nil_ne_cons)
      (isBool_tagSum2 _ tag_nil_ne_cons)
      IsBool.one IsBool.one
      (isBool_tagSum2 _ tag_comm_ne_num)
      (isBool_tagSum2 _ tag_comm_ne_num)
      (isBool_tagSum3 _ tag_num_ne_u64 tag_num_ne_comm tag_u64_ne_comm)
      (isBool_tagSum2 _ tag_num_ne_u64)
      (isBool_tagSum2 _ tag_comm_ne_num)
  refine bind_honest_step (P := P) (x := (isOpTag, okPerOp)) hAnd hh ⟨hisOpTagB, hokPerOpB⟩ trivial
    fun _ _ _ _ _ hh => ?_
  refine bind_honest_step (P := P) (caseSelectPtr_implements (H := H)) hh trivial trivial
    fun resVal _ _ _ hresVal hh => ?_
  simp only [caseSelectPtrSpec, evalShape, Shape.map, List.map_cons, List.map_nil,
    Lin.eval_const] at hresVal
  -- Skip selectPtr, condAssertValTag, condAssertNilCanon, then step through activeSecret & secU64Hash
  rw [Circuit.honest_bind_eq] at hh; rw [Circuit.output_bind_eq]; have hh := hh.2
  rw [Circuit.honest_bind_eq] at hh; rw [Circuit.output_bind_eq]; have hh := hh.2
  rw [Circuit.honest_bind_eq] at hh; rw [Circuit.output_bind_eq]; have hh := hh.2
  have hactOpenB : IsBool (activeOpenComm.eval env) := by rw [hactiveOpenComm]; split_ifs <;> simp [IsBool]
  have hopSecB : IsBool (opSecret.eval env) := by rw [hopSecret]; split_ifs <;> simp [IsBool]
  refine bind_honest_step (P := P) (x := (activeOpenComm, opSecret)) hAnd hh ⟨hactOpenB, hopSecB⟩ trivial
    fun activeSecret _ _ _ hactiveSecret hh => ?_
  simp only [boolAndSpec, evalShape_both, evalShape_single] at hactiveSecret
  have hactSecB : IsBool (activeSecret.eval env) := by rw [hactiveSecret]; split_ifs <;> simp [IsBool]
  refine bind_honest_step (P := P) (x := (activeSecret, op1Pos.2.2.2.2))
    (condU64HashGate_implements (F := VestaFp) (H := H) Tag.u64) hh hactSecB trivial
    fun secU64Hash _ _ _ hsecU64Hash _ => ?_
  simp only [condU64HashGateSpec, evalShape_both, evalShape_single, evalShape_ptr] at hsecU64Hash
  simp only [Circuit.output_pure, P, evalShape_ptr]
  intro htag
  have hisOpTag1 : isOpTag.eval env = 1 := by simp [hisOpTag, htag]
  have hopValid1 : opValid.eval env = 1 := by simp [hopValid, hact1, hisOpTag1]
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro h0 hcons a b hpre'
    have hactUnp : activeConsUnpack.eval env = 1 := by
      simp [hactiveConsUnpack, hopValid1, hcarOrCdrCons, Lin.eval_add, hopCar, hopCdr, h0,
        op1_ne 0 1 (by omega) (by omega) (by omega), hvIsCons, hcons]
    have hout := condOp1Poseidon_honest_cons (F := VestaFp) (H := H) proj Lang.poseidonT5Params
      _ h env (opCar + opCdr) opCommit activeConsUnpack activeOpenComm v a b hactUnp hpre' hhOp1Pos
    dsimp only at hout
    rw [← hop1PosEq] at hout
    have hpair1 : (⟨op1Pos.1.tag.eval env, op1Pos.1.hash.eval env⟩ : Ptr VestaFp) = a := hout.1
    rw [hresVal]
    simp only [weightedSumPtr, weightedSum, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
      hopCar, hopCdr, hopAtom, hopCommit, hopOpen, hopSecret, hopNum, hopU64, hopComm, h0,
      op1_ne 0 1 (by omega) (by omega) (by omega), op1_ne 0 2 (by omega) (by omega) (by omega),
      op1_ne 0 3 (by omega) (by omega) (by omega), op1_ne 0 4 (by omega) (by omega) (by omega),
      op1_ne 0 5 (by omega) (by omega) (by omega), op1_ne 0 6 (by omega) (by omega) (by omega),
      op1_ne 0 7 (by omega) (by omega) (by omega), op1_ne 0 8 (by omega) (by omega) (by omega),
      ↓reduceIte, one_mul, zero_mul, add_zero]
    simp [hcarRes, hvIsCons, hcons, hpair1]
  · intro h1' hcons a b hpre'
    have hactUnp : activeConsUnpack.eval env = 1 := by
      simp [hactiveConsUnpack, hopValid1, hcarOrCdrCons, Lin.eval_add, hopCar, hopCdr, h1',
        op1_ne 1 0 (by omega) (by omega) (by omega), hvIsCons, hcons]
    have hout := condOp1Poseidon_honest_cons (F := VestaFp) (H := H) proj Lang.poseidonT5Params
      _ h env (opCar + opCdr) opCommit activeConsUnpack activeOpenComm v a b hactUnp hpre' hhOp1Pos
    dsimp only at hout
    rw [← hop1PosEq] at hout
    have hpair2 : (⟨op1Pos.2.1.tag.eval env, op1Pos.2.1.hash.eval env⟩ : Ptr VestaFp) = b := hout.2
    rw [hresVal]
    simp only [weightedSumPtr, weightedSum, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
      hopCar, hopCdr, hopAtom, hopCommit, hopOpen, hopSecret, hopNum, hopU64, hopComm, h1',
      op1_ne 1 0 (by omega) (by omega) (by omega), op1_ne 1 2 (by omega) (by omega) (by omega),
      op1_ne 1 3 (by omega) (by omega) (by omega), op1_ne 1 4 (by omega) (by omega) (by omega),
      op1_ne 1 5 (by omega) (by omega) (by omega), op1_ne 1 6 (by omega) (by omega) (by omega),
      op1_ne 1 7 (by omega) (by omega) (by omega), op1_ne 1 8 (by omega) (by omega) (by omega),
      ↓reduceIte, one_mul, zero_mul, add_zero, zero_add]
    simp [hcdrRes, hvIsCons, hcons, hpair2]
  · intro h4 hcn s p hpre'
    have hcn1 : vIsComm.eval env + vIsNum.eval env = 1 := by
      rcases hcn with hc' | hn'
      · simp [hvIsComm, hvIsNum, hc', tag_comm_ne_num]
      · simp [hvIsComm, hvIsNum, hn', tag_comm_ne_num.symm]
    have hactO : activeOpenComm.eval env = 1 := by
      simp [hactiveOpenComm, hopValid1, hopenOrSecretValid, Lin.eval_add, hopOpen, hopSecret, h4,
        op1_ne 4 5 (by omega) (by omega) (by omega), hcn1]
    have hactCons0 : activeConsUnpack.eval env = 0 := by
      simp [hactiveConsUnpack, hcarOrCdrCons, Lin.eval_add, hopCar, hopCdr, h4,
        op1_ne 4 0 (by omega) (by omega) (by omega), op1_ne 4 1 (by omega) (by omega) (by omega)]
    have hout := condOp1Poseidon_honest_comm (F := VestaFp) (H := H) proj Lang.poseidonT5Params
      _ h env (opCar + opCdr) opCommit activeConsUnpack activeOpenComm v s p hactCons0 hactO hpre' hhOp1Pos
    dsimp only at hout
    rw [← hop1PosEq] at hout
    have hp : (⟨op1Pos.2.2.2.2.tag.eval env, op1Pos.2.2.2.2.hash.eval env⟩ : Ptr VestaFp) = p := hout.2
    rw [hresVal]
    simp only [weightedSumPtr, weightedSum, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
      hopCar, hopCdr, hopAtom, hopCommit, hopOpen, hopSecret, hopNum, hopU64, hopComm, h4,
      op1_ne 4 0 (by omega) (by omega) (by omega), op1_ne 4 1 (by omega) (by omega) (by omega),
      op1_ne 4 2 (by omega) (by omega) (by omega), op1_ne 4 3 (by omega) (by omega) (by omega),
      op1_ne 4 5 (by omega) (by omega) (by omega), op1_ne 4 6 (by omega) (by omega) (by omega),
      op1_ne 4 7 (by omega) (by omega) (by omega), op1_ne 4 8 (by omega) (by omega) (by omega),
      ↓reduceIte, one_mul, zero_mul, add_zero, zero_add]
    exact hp
  · intro h5 hcn s p hpre'
    have hcn1 : vIsComm.eval env + vIsNum.eval env = 1 := by
      rcases hcn with hc' | hn'
      · simp [hvIsComm, hvIsNum, hc', tag_comm_ne_num]
      · simp [hvIsComm, hvIsNum, hn', tag_comm_ne_num.symm]
    have hactO : activeOpenComm.eval env = 1 := by
      simp [hactiveOpenComm, hopValid1, hopenOrSecretValid, Lin.eval_add, hopOpen, hopSecret, h5,
        op1_ne 5 4 (by omega) (by omega) (by omega), hcn1]
    have hactCons0 : activeConsUnpack.eval env = 0 := by
      simp [hactiveConsUnpack, hcarOrCdrCons, Lin.eval_add, hopCar, hopCdr, h5,
        op1_ne 5 0 (by omega) (by omega) (by omega), op1_ne 5 1 (by omega) (by omega) (by omega)]
    have hout := condOp1Poseidon_honest_comm (F := VestaFp) (H := H) proj Lang.poseidonT5Params
      _ h env (opCar + opCdr) opCommit activeConsUnpack activeOpenComm v s p hactCons0 hactO hpre' hhOp1Pos
    dsimp only at hout
    rw [← hop1PosEq] at hout
    have hs : op1Pos.2.2.2.1.eval env = s := hout.1
    have hp : (⟨op1Pos.2.2.2.2.tag.eval env, op1Pos.2.2.2.2.hash.eval env⟩ : Ptr VestaFp) = p := hout.2
    have hactSec1 : activeSecret.eval env = 1 := by simp [hactiveSecret, hactO, hopSecret, h5]
    refine ⟨?_, ?_⟩
    · rw [hresVal]
      simp only [weightedSumPtr, weightedSum, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
        hopCar, hopCdr, hopAtom, hopCommit, hopOpen, hopSecret, hopNum, hopU64, hopComm, h5,
        op1_ne 5 0 (by omega) (by omega) (by omega), op1_ne 5 1 (by omega) (by omega) (by omega),
        op1_ne 5 2 (by omega) (by omega) (by omega), op1_ne 5 3 (by omega) (by omega) (by omega),
        op1_ne 5 4 (by omega) (by omega) (by omega), op1_ne 5 6 (by omega) (by omega) (by omega),
        op1_ne 5 7 (by omega) (by omega) (by omega), op1_ne 5 8 (by omega) (by omega) (by omega),
        ↓reduceIte, one_mul, zero_mul, add_zero, zero_add, hs]
    · have hpT : op1Pos.2.2.2.2.tag.eval env = p.tag := congrArg Ptr.tag hp
      have hpH : op1Pos.2.2.2.2.hash.eval env = p.hash := congrArg Ptr.hash hp
      simp [hsecU64Hash, hactSec1, hpT, hpH]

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
  have hc := stepOp1Ptr_complete proj n h env (active, opPtr, v) hpre hadv hh
  have hpost := stepOp1Ptr_sound proj n env (active, opPtr, v) hpre hc
  refine ⟨hc, ?_, fun hact1 => ?_⟩
  · rcases hpre with h0 | h1
    · have hsec0 : (evalShape (In := Both (Both Ptr Single) Single) env
          ((stepOp1 (H := H) proj active opPtr v).output n)).2 = 0 := hpost.2.1 h0
      dsimp only; rw [hsec0]; exact ⟨by decide, fun h => absurd rfl h⟩
    · have hhonest := stepOp1_honest_openings proj n h env active opPtr v (Or.inr h1) h1 hadv hh
      refine stepOp1_complete_sec_bound (proj h) (evalShape (In := Ptr) env opPtr)
        (evalShape (In := Ptr) env v)
        (evalShape (In := Both (Both Ptr Single) Single) env ((stepOp1 (H := H) proj active opPtr v).output n))
        (by rw [← h1]; exact hpost)
        (by simpa [stepOp1PtrAdvice, h1] using hadv)
        (fun htag => by simpa [evalShape_ptr] using (hhonest htag).2.2.2)
  · have hhonest := stepOp1_honest_openings proj n h env active opPtr v hpre hact1 hadv hh
    refine stepOp1_complete_aux (proj h) (evalShape (In := Ptr) env opPtr)
      (evalShape (In := Ptr) env v)
      (evalShape (In := Both (Both Ptr Single) Single) env ((stepOp1 (H := H) proj active opPtr v).output n))
      (by rw [← hact1]; exact hpost)
      (by simpa [stepOp1PtrAdvice, hact1] using hadv)
      (fun htag => by
        have hh' := hhonest htag
        exact ⟨hh'.1, hh'.2.1, hh'.2.2.1, fun h5 hcn s p hpre' => (hh'.2.2.2 h5 hcn s p hpre').1⟩)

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

theorem stepOp2Ptr_sound :
    (stepOp2PtrSpec (H := H)).Sound
      (fun inp => stepOp2 (H := H) inp.1 inp.2.1 inp.2.2.1 inp.2.2.2) := by
  intro n env ⟨active, opPtr, v1, v2⟩ hpre hc
  simp only [stepOp2PtrSpec, stepOp2PtrPre, evalShape_both, evalShape_single, evalShape_ptr] at hpre ⊢
  dsimp only [stepOp2] at hc ⊢
  simp only [constraintsHold_scope, output_scope] at hc ⊢
  let P : Ptr (Lin VestaFp) × Lin VestaFp → Prop := fun out =>
    stepOp2PtrPost (active.eval env, ⟨opPtr.tag.eval env, opPtr.hash.eval env⟩,
      ⟨v1.tag.eval env, v1.hash.eval env⟩, ⟨v2.tag.eval env, v2.hash.eval env⟩)
      (⟨out.1.tag.eval env, out.1.hash.eval env⟩, out.2.eval env)
  have hisEq := (isEqual_verified (F := VestaFp) (H := H)).sound
  have hAnd := boolAnd_sound (F := VestaFp) (H := H)
  refine bind_sound_step (P := P) (x := (opPtr.tag, .const Tag.op)) hisEq hc trivial
    fun isOpTag _ hisOpTag hc => ?_
  simp only [isEqualSpec, evalShape_both, evalShape_single, Lin.eval_const] at hisOpTag
  have hisOpTagB : IsBool (isOpTag.eval env) := by rw [hisOpTag]; split_ifs <;> simp [IsBool]
  refine bind_sound_step (P := P) (x := (active, isOpTag)) hAnd hc ⟨hpre.1, hisOpTagB⟩
    fun opValid _ hopValid hc => ?_
  simp only [boolAndSpec, evalShape_both, evalShape_single] at hopValid
  have hopValidB : IsBool (opValid.eval env) := by rw [hopValid]; split_ifs <;> simp [IsBool]
  -- 13 op selectors
  refine bind_sound_step (P := P) (x := (opPtr.hash, .const (VestaFp.ofNat 0))) hisEq hc trivial fun opCons _ hopCons hc => ?_
  refine bind_sound_step (P := P) (x := (opPtr.hash, .const (VestaFp.ofNat 1))) hisEq hc trivial fun opHide _ hopHide hc => ?_
  refine bind_sound_step (P := P) (x := (opPtr.hash, .const (VestaFp.ofNat 2))) hisEq hc trivial fun opEq _ hopEq hc => ?_
  refine bind_sound_step (P := P) (x := (opPtr.hash, .const (VestaFp.ofNat 3))) hisEq hc trivial fun opNumEq _ hopNumEq hc => ?_
  refine bind_sound_step (P := P) (x := (opPtr.hash, .const (VestaFp.ofNat 4))) hisEq hc trivial fun opAdd _ hopAdd hc => ?_
  refine bind_sound_step (P := P) (x := (opPtr.hash, .const (VestaFp.ofNat 5))) hisEq hc trivial fun opSub _ hopSub hc => ?_
  refine bind_sound_step (P := P) (x := (opPtr.hash, .const (VestaFp.ofNat 6))) hisEq hc trivial fun opMul _ hopMul hc => ?_
  refine bind_sound_step (P := P) (x := (opPtr.hash, .const (VestaFp.ofNat 7))) hisEq hc trivial fun opDiv _ hopDiv hc => ?_
  refine bind_sound_step (P := P) (x := (opPtr.hash, .const (VestaFp.ofNat 8))) hisEq hc trivial fun opMod _ hopMod hc => ?_
  refine bind_sound_step (P := P) (x := (opPtr.hash, .const (VestaFp.ofNat 9))) hisEq hc trivial fun opLt _ hopLt hc => ?_
  refine bind_sound_step (P := P) (x := (opPtr.hash, .const (VestaFp.ofNat 10))) hisEq hc trivial fun opLe _ hopLe hc => ?_
  refine bind_sound_step (P := P) (x := (opPtr.hash, .const (VestaFp.ofNat 11))) hisEq hc trivial fun opGt _ hopGt hc => ?_
  refine bind_sound_step (P := P) (x := (opPtr.hash, .const (VestaFp.ofNat 12))) hisEq hc trivial fun opGe _ hopGe hc => ?_
  -- operand tags and equalities
  refine bind_sound_step (P := P) (x := (v1.tag, .const Tag.num)) hisEq hc trivial fun v1IsNum _ hv1IsNum hc => ?_
  refine bind_sound_step (P := P) (x := (v2.tag, .const Tag.num)) hisEq hc trivial fun v2IsNum _ hv2IsNum hc => ?_
  refine bind_sound_step (P := P) (x := (v1.tag, .const Tag.u64)) hisEq hc trivial fun v1IsU64 _ hv1IsU64 hc => ?_
  refine bind_sound_step (P := P) (x := (v2.tag, .const Tag.u64)) hisEq hc trivial fun v2IsU64 _ hv2IsU64 hc => ?_
  simp only [isEqualSpec, evalShape_both, evalShape_single, Lin.eval_const] at hopCons hopHide hopEq hopNumEq hopAdd hopSub hopMul hopDiv hopMod hopLt hopLe hopGt hopGe hv1IsNum hv2IsNum hv1IsU64 hv2IsU64
  have hv1IsNumB : IsBool (v1IsNum.eval env) := by rw [hv1IsNum]; split_ifs <;> simp [IsBool]
  have hv2IsNumB : IsBool (v2IsNum.eval env) := by rw [hv2IsNum]; split_ifs <;> simp [IsBool]
  have hv1IsU64B : IsBool (v1IsU64.eval env) := by rw [hv1IsU64]; split_ifs <;> simp [IsBool]
  have hv2IsU64B : IsBool (v2IsU64.eval env) := by rw [hv2IsU64]; split_ifs <;> simp [IsBool]
  refine bind_sound_step (P := P) (x := (v1IsNum, v2IsNum)) hAnd hc ⟨hv1IsNumB, hv2IsNumB⟩
    fun bothNum _ hbothNum hc => ?_
  refine bind_sound_step (P := P) (x := (v1IsU64, v2IsU64)) hAnd hc ⟨hv1IsU64B, hv2IsU64B⟩
    fun bothU64 _ hbothU64 hc => ?_
  simp only [boolAndSpec, evalShape_both, evalShape_single] at hbothNum hbothU64
  have hbothNumB : IsBool (bothNum.eval env) := by rw [hbothNum]; split_ifs <;> simp [IsBool]
  have hbothU64B : IsBool (bothU64.eval env) := by rw [hbothU64]; split_ifs <;> simp [IsBool]
  have hbothDisj : ¬ (bothNum.eval env = 1 ∧ bothU64.eval env = 1) := by
    rintro ⟨hn, hu⟩
    have hv1n : v1.tag.eval env = Tag.num := by
      rw [hbothNum] at hn; split_ifs at hn with h'
      · have h1' := h'.1; rw [hv1IsNum] at h1'; split_ifs at h1' with ht; exact ht; exact absurd h1' zero_ne_one
      · exact absurd hn zero_ne_one
    have hv1u : v1.tag.eval env = Tag.u64 := by
      rw [hbothU64] at hu; split_ifs at hu with h'
      · have h1' := h'.1; rw [hv1IsU64] at h1'; split_ifs at h1' with ht; exact ht; exact absurd h1' zero_ne_one
      · exact absurd hu zero_ne_one
    exact tag_num_ne_u64 (hv1n.symm.trans hv1u)
  refine bind_sound_step (P := P) (x := (v1.tag, v2.tag)) hisEq hc trivial fun tagsEq _ htagsEq hc => ?_
  refine bind_sound_step (P := P) (x := (v1.hash, v2.hash)) hisEq hc trivial fun hashesEq _ hhashesEq hc => ?_
  simp only [isEqualSpec, evalShape_both, evalShape_single] at htagsEq hhashesEq
  have htagsEqB : IsBool (tagsEq.eval env) := by rw [htagsEq]; split_ifs <;> simp [IsBool]
  have hhashesEqB : IsBool (hashesEq.eval env) := by rw [hhashesEq]; split_ifs <;> simp [IsBool]
  refine bind_sound_step (P := P) (x := (tagsEq, hashesEq)) hAnd hc ⟨htagsEqB, hhashesEqB⟩
    fun ptrsEq _ hptrsEq hc => ?_
  simp only [boolAndSpec, evalShape_both, evalShape_single] at hptrsEq
  have hptrsEqB : IsBool (ptrsEq.eval env) := by rw [hptrsEq]; split_ifs <;> simp [IsBool]
  refine bind_sound_step (P := P) (x := v2.hash) (isZero_sound (F := VestaFp) (H := H)) hc trivial
    fun v2HashIsZero _ hv2HashIsZero hc => ?_
  simp only [isZeroSpec, evalShape_single] at hv2HashIsZero
  have hv2HashIsZeroB : IsBool (v2HashIsZero.eval env) := by rw [hv2HashIsZero]; split_ifs <;> simp [IsBool]
  refine bind_sound_step (P := P) (x := (bothNum, .const Tag.num, .const Tag.u64))
    (select_sound (F := VestaFp) (H := H)) hc hbothNumB fun numOrU64Tag _ hnumOrU64Tag hc => ?_
  simp only [selectSpec, evalShape_both, evalShape_single, Lin.eval_const] at hnumOrU64Tag
  -- cons / hide (shared 1-permutation Poseidon pool)
  have hopConsB : IsBool (opCons.eval env) := by rw [hopCons]; split_ifs <;> simp [IsBool]
  refine bind_sound_step (P := P) (x := (opCons, v1, v2))
    (condOp2Poseidon_sound (F := VestaFp) (H := H) Lang.poseidonT5Params) hc hopConsB
    fun consOrHideH _ hconsOrHideH hc => ?_
  simp only [condOp2PoseidonSpec, evalShape_both, evalShape_ptr, evalShape_single,
    poseidonHashPtrs_eq_lang, poseidonCommHash_eq_lang] at hconsOrHideH
  -- U64 arithmetic selectors and non-pooled num ops
  have hopAddB : IsBool (opAdd.eval env) := by rw [hopAdd]; split_ifs <;> simp [IsBool]
  refine bind_sound_step (P := P) (x := (opAdd, bothU64)) hAnd hc ⟨hopAddB, hbothU64B⟩
    fun u64AddSel _ hu64AddSel hc => ?_
  simp only [boolAndSpec, evalShape_both, evalShape_single] at hu64AddSel
  have hu64AddSelB : IsBool (u64AddSel.eval env) := by rw [hu64AddSel]; split_ifs <;> simp [IsBool]
  refine bind_sound_step (P := P) (x := (opValid, u64AddSel)) hAnd hc ⟨hopValidB, hu64AddSelB⟩
    fun activeU64Add _ hactiveU64Add hc => ?_
  simp only [boolAndSpec, evalShape_both, evalShape_single] at hactiveU64Add
  refine bind_sound_step (P := P) (x := opSub + opLt + opLe + opGt + opGe)
    (materialize_sound (F := VestaFp) (H := H) "isSubCmp") hc trivial
    fun isSubCmp _ hisSubCmp hc => ?_
  simp only [materializeSpec, evalShape_single, Lin.eval_add] at hisSubCmp
  have hisSubCmpB : IsBool (isSubCmp.eval env) := by
    rw [hisSubCmp, hopSub, hopLt, hopLe, hopGt, hopGe]; exact isBool_opSum5 _
  refine bind_sound_step (P := P) (x := (isSubCmp, bothU64)) hAnd hc ⟨hisSubCmpB, hbothU64B⟩
    fun subCmpU64 _ hsubCmpU64 hc => ?_
  simp only [boolAndSpec, evalShape_both, evalShape_single] at hsubCmpU64
  have hsubCmpU64B : IsBool (subCmpU64.eval env) := by rw [hsubCmpU64]; split_ifs <;> simp [IsBool]
  refine bind_sound_step (P := P) (x := (opValid, subCmpU64)) hAnd hc ⟨hopValidB, hsubCmpU64B⟩
    fun activeU64SubCmp _ hactiveU64SubCmp hc => ?_
  simp only [boolAndSpec, evalShape_both, evalShape_single] at hactiveU64SubCmp
  have hswapB : IsBool ((opLe + opGt).eval env) := by
    rw [Lin.eval_add, hopLe, hopGt]; exact isBool_opSum2 _ (by omega) (by omega) (by omega)
  refine bind_sound_step (P := P) (x := (opLe + opGt, v1.hash, v2.hash))
    (condSwap_sound (F := VestaFp) (H := H)) hc hswapB fun subAB _ hsubAB hc => ?_
  simp only [condSwapSpec, evalShape_both, evalShape_single, Lin.eval_add] at hsubAB
  refine bind_sound_step (P := P) (x := (v1.hash, v2.hash))
    (mul_sound (F := VestaFp) (H := H)) hc trivial fun numMulVal _ hnumMulVal hc => ?_
  simp only [mulSpec, evalShape_both, evalShape_single] at hnumMulVal
  have hopMulB : IsBool (opMul.eval env) := by rw [hopMul]; split_ifs <;> simp [IsBool]
  refine bind_sound_step (P := P) (x := (opMul, bothU64)) hAnd hc ⟨hopMulB, hbothU64B⟩
    fun u64MulSel _ hu64MulSel hc => ?_
  simp only [boolAndSpec, evalShape_both, evalShape_single] at hu64MulSel
  have hu64MulSelB : IsBool (u64MulSel.eval env) := by rw [hu64MulSel]; split_ifs <;> simp [IsBool]
  refine bind_sound_step (P := P) (x := (opValid, u64MulSel)) hAnd hc ⟨hopValidB, hu64MulSelB⟩
    fun activeU64Mul _ hactiveU64Mul hc => ?_
  simp only [boolAndSpec, evalShape_both, evalShape_single] at hactiveU64Mul
  have hv2NZ_B : IsBool ((1 - v2HashIsZero).eval env) := by
    simp only [Lin.eval_sub, Lin.eval_one]; exact isBool_one_sub hv2HashIsZeroB
  refine bind_sound_step (P := P) (x := (bothNum, 1 - v2HashIsZero)) hAnd hc ⟨hbothNumB, hv2NZ_B⟩
    fun bothNumNonZero _ hbothNumNonZero hc => ?_
  refine bind_sound_step (P := P) (x := (bothU64, 1 - v2HashIsZero)) hAnd hc ⟨hbothU64B, hv2NZ_B⟩
    fun bothU64NonZero _ hbothU64NonZero hc => ?_
  simp only [boolAndSpec, evalShape_both, evalShape_single, Lin.eval_sub, Lin.eval_one]
    at hbothNumNonZero hbothU64NonZero
  have hbothNumNZ_B : IsBool (bothNumNonZero.eval env) := by
    rw [hbothNumNonZero]; split_ifs <;> simp [IsBool]
  have hbothU64NZ_B : IsBool (bothU64NonZero.eval env) := by
    rw [hbothU64NonZero]; split_ifs <;> simp [IsBool]
  have hopDivB : IsBool (opDiv.eval env) := by rw [hopDiv]; split_ifs <;> simp [IsBool]
  refine bind_sound_step (P := P) (x := (opDiv, bothNumNonZero)) hAnd hc ⟨hopDivB, hbothNumNZ_B⟩
    fun numDivSel _ hnumDivSel hc => ?_
  simp only [boolAndSpec, evalShape_both, evalShape_single] at hnumDivSel
  have hnumDivSelB : IsBool (numDivSel.eval env) := by rw [hnumDivSel]; split_ifs <;> simp [IsBool]
  refine bind_sound_step (P := P) (x := (opValid, numDivSel)) hAnd hc ⟨hopValidB, hnumDivSelB⟩
    fun activeNumDiv _ hactiveNumDiv hc => ?_
  simp only [boolAndSpec, evalShape_both, evalShape_single] at hactiveNumDiv
  have hactiveNumDivB : IsBool (activeNumDiv.eval env) := by
    rw [hactiveNumDiv]; split_ifs <;> simp [IsBool]
  refine bind_sound_step (P := P) (x := (activeNumDiv, v1.hash))
    (mul_sound (F := VestaFp) (H := H)) hc trivial fun numDivA _ hnumDivA hc => ?_
  simp only [mulSpec, evalShape_both, evalShape_single] at hnumDivA
  refine bind_sound_step (P := P) (x := (activeNumDiv, v2.hash, (1 : Lin VestaFp)))
    (select_sound (F := VestaFp) (H := H)) hc hactiveNumDivB fun numDivB _ hnumDivB hc => ?_
  simp only [selectSpec, evalShape_both, evalShape_single, Lin.eval_one] at hnumDivB
  have hnumDivB_ne : numDivB.eval env ≠ 0 := by
    rw [hnumDivB]
    split_ifs with h1'
    · have hs := (eq_one_of_boolAnd_ite hactiveNumDiv h1').2
      have hnz := (eq_one_of_boolAnd_ite hnumDivSel hs).2
      have hz1 := (eq_one_of_boolAnd_ite hbothNumNonZero hnz).2
      intro hz
      have hiz : v2HashIsZero.eval env = 1 := by rw [hv2HashIsZero]; simp [hz]
      rw [hiz, sub_self] at hz1
      exact zero_ne_one hz1
    · exact one_ne_zero
  refine bind_sound_step (P := P) (x := (numDivA, numDivB))
    (divUnchecked_sound (F := VestaFp) (H := H)) hc hnumDivB_ne fun numDivQ _ hnumDivQ hc => ?_
  simp only [divUncheckedSpec, evalShape_both, evalShape_single] at hnumDivQ
  have hopDivModB : IsBool ((opDiv + opMod).eval env) := by
    rw [Lin.eval_add, hopDiv, hopMod]; exact isBool_opSum2 _ (by omega) (by omega) (by omega)
  refine bind_sound_step (P := P) (x := (opDiv + opMod, bothU64NonZero)) hAnd hc
    ⟨hopDivModB, hbothU64NZ_B⟩ fun u64DivModSel _ hu64DivModSel hc => ?_
  simp only [boolAndSpec, evalShape_both, evalShape_single, Lin.eval_add] at hu64DivModSel
  have hu64DivModSelB : IsBool (u64DivModSel.eval env) := by
    rw [hu64DivModSel]; split_ifs <;> simp [IsBool]
  refine bind_sound_step (P := P) (x := (opValid, u64DivModSel)) hAnd hc ⟨hopValidB, hu64DivModSelB⟩
    fun activeU64DivMod _ hactiveU64DivMod hc => ?_
  simp only [boolAndSpec, evalShape_both, evalShape_single] at hactiveU64DivMod
  have hu64_bounds_of_active : ∀ (sel : VestaFp),
      (sel = 1 → active.eval env = 1 ∧ bothU64.eval env = 1) →
      sel = 1 → FieldModel.toNat (v1.hash.eval env) < 2 ^ 64 ∧ FieldModel.toNat (v2.hash.eval env) < 2 ^ 64 := by
    intro sel himp hs
    have ⟨ha1, hbu1⟩ := himp hs
    have ⟨h1u, h2u⟩ := eq_one_of_boolAnd_ite hbothU64 hbu1
    exact ⟨(hpre.2 ha1).1 (eq_of_isEqual_ite hv1IsU64 h1u),
      (hpre.2 ha1).2 (eq_of_isEqual_ite hv2IsU64 h2u)⟩
  have hPoolPre : (u64ArithPoolSpec (F := VestaFp) (H := H)).pre
      (evalShape (In := Both (Both Single (Triple Single Single Single)) (Both Single (Triple Single Single Single))) env
        ((activeU64Add, activeU64SubCmp, activeU64Mul, activeU64DivMod),
         (v1.hash, v2.hash, subAB.1, subAB.2))) := by
    simp only [u64ArithPoolSpec, evalShape_both, evalShape_single]
    have hA_op : activeU64Add.eval env = 1 → opPtr.hash.eval env = VestaFp.ofNat 4 := fun h1 =>
      eq_of_isEqual_ite hopAdd (eq_one_of_boolAnd_ite hu64AddSel (eq_one_of_boolAnd_ite hactiveU64Add h1).2).1
    have hM_op : activeU64Mul.eval env = 1 → opPtr.hash.eval env = VestaFp.ofNat 6 := fun h1 =>
      eq_of_isEqual_ite hopMul (eq_one_of_boolAnd_ite hu64MulSel (eq_one_of_boolAnd_ite hactiveU64Mul h1).2).1
    have hS_op : activeU64SubCmp.eval env = 1 →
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
        have ⟨hv, hs⟩ := eq_one_of_boolAnd_ite hactiveU64Add h1'
        exact ⟨(eq_one_of_boolAnd_ite hopValid hv).1, (eq_one_of_boolAnd_ite hu64AddSel hs).2⟩),
      fun h1' => by
        have ⟨hv1, hv2⟩ := hu64_bounds_of_active (activeU64SubCmp.eval env) (fun h' => by
          have ⟨hv, hs⟩ := eq_one_of_boolAnd_ite hactiveU64SubCmp h'
          exact ⟨(eq_one_of_boolAnd_ite hopValid hv).1, (eq_one_of_boolAnd_ite hsubCmpU64 hs).2⟩) h1'
        split_ifs at hsubAB with hsw
        · have ha : subAB.1.eval env = v2.hash.eval env := congrArg Prod.fst hsubAB
          have hb : subAB.2.eval env = v1.hash.eval env := congrArg Prod.snd hsubAB
          rw [ha, hb]; exact ⟨hv2, hv1⟩
        · have ha : subAB.1.eval env = v1.hash.eval env := congrArg Prod.fst hsubAB
          have hb : subAB.2.eval env = v2.hash.eval env := congrArg Prod.snd hsubAB
          rw [ha, hb]; exact ⟨hv1, hv2⟩,
      hu64_bounds_of_active _ (fun h1' => by
        have ⟨hv, hs⟩ := eq_one_of_boolAnd_ite hactiveU64Mul h1'
        exact ⟨(eq_one_of_boolAnd_ite hopValid hv).1, (eq_one_of_boolAnd_ite hu64MulSel hs).2⟩),
      fun h1' => by
        have ⟨hv, hs⟩ := eq_one_of_boolAnd_ite hactiveU64DivMod h1'
        have hnz := (eq_one_of_boolAnd_ite hu64DivModSel hs).2
        have ⟨hbu1, hz1⟩ := eq_one_of_boolAnd_ite hbothU64NonZero hnz
        have ⟨hv1, hv2⟩ := hu64_bounds_of_active (activeU64DivMod.eval env)
          (fun _ => ⟨(eq_one_of_boolAnd_ite hopValid hv).1, hbu1⟩) h1'
        have hv2ne : v2.hash.eval env ≠ 0 := by
          intro hz
          have hiz : v2HashIsZero.eval env = 1 := by rw [hv2HashIsZero]; simp [hz]
          rw [hiz, sub_self] at hz1
          exact zero_ne_one hz1
        exact ⟨hv1, toNat_pos_of_ne_zero _ hv2ne, hv2⟩⟩
  refine bind_sound_step (P := P)
    (x := ((activeU64Add, activeU64SubCmp, activeU64Mul, activeU64DivMod),
           (v1.hash, v2.hash, subAB.1, subAB.2)))
    (u64ArithPool_sound (F := VestaFp) (H := H)) hc hPoolPre
    fun u64Pool _ hu64Pool hc => ?_
  simp only [u64ArithPoolSpec, evalShape_both, evalShape_single, vestaFp_toNat_eq] at hu64Pool
  obtain ⟨hnoBorrowB, hu64AddVal, hu64SubLt, hu64MulVal, hu64DivRem⟩ := hu64Pool
  refine bind_sound_step (P := P) (x := (bothNum, v1.hash + v2.hash, u64Pool.1))
    (select_sound (F := VestaFp) (H := H)) hc hbothNumB fun addHash _ haddHash hc => ?_
  simp only [selectSpec, evalShape_both, evalShape_single, Lin.eval_add] at haddHash
  refine bind_sound_step (P := P) (x := (bothNum, v1.hash - v2.hash, u64Pool.1))
    (select_sound (F := VestaFp) (H := H)) hc hbothNumB fun subHash _ hsubHash hc => ?_
  simp only [selectSpec, evalShape_both, evalShape_single, Lin.eval_sub] at hsubHash
  refine bind_sound_step (P := P) (x := (bothNum, numMulVal, u64Pool.1))
    (select_sound (F := VestaFp) (H := H)) hc hbothNumB fun mulHash _ hmulHash hc => ?_
  simp only [selectSpec, evalShape_both, evalShape_single] at hmulHash
  refine bind_sound_step (P := P) (x := (bothNum, numDivQ, u64Pool.1))
    (select_sound (F := VestaFp) (H := H)) hc hbothNumB fun divHash _ hdivHash hc => ?_
  simp only [selectSpec, evalShape_both, evalShape_single] at hdivHash
  -- okPerOp, isOk, resVal
  refine bind_sound_step (P := P)
    (caseSelect_implements (F := VestaFp) (H := H)).sound hc trivial fun okPerOp _ hokPerOp hc => ?_
  simp only [caseSelectSpec, evalShape, Shape.map, List.map_cons, List.map_nil,
    Lin.eval_add, Lin.eval_one] at hokPerOp
  have hbothNU_B : IsBool (bothNum.eval env + bothU64.eval env) :=
    isBool_add_of_disjoint hbothNumB hbothU64B hbothDisj
  have hdivOk_B : IsBool (bothNumNonZero.eval env + bothU64NonZero.eval env) := by
    refine isBool_add_of_disjoint hbothNumNZ_B hbothU64NZ_B ?_
    rintro ⟨h1', h2'⟩
    exact hbothDisj ⟨(eq_one_of_boolAnd_ite hbothNumNonZero h1').1,
      (eq_one_of_boolAnd_ite hbothU64NonZero h2').1⟩
  have hokPerOpB : IsBool (okPerOp.eval env) := by
    rw [hokPerOp, hopCons, hopHide, hopEq, hopNumEq, hopAdd, hopSub, hopMul, hopDiv, hopMod,
      hopLt, hopLe, hopGt, hopGe]
    exact isBool_weightedSum_op2 _ _ _ _ _ _ _ _ _ _ _ _ _ _
      IsBool.one hv1IsNumB IsBool.one hbothNU_B hbothNU_B hbothNU_B hbothNU_B
      hdivOk_B hbothU64NZ_B hbothU64B hbothU64B hbothU64B hbothU64B
  refine bind_sound_step (P := P) (x := (isOpTag, okPerOp)) hAnd hc ⟨hisOpTagB, hokPerOpB⟩
    fun isOk _ hisOk hc => ?_
  simp only [boolAndSpec, evalShape_both, evalShape_single] at hisOk
  have hisOkB : IsBool (isOk.eval env) := by rw [hisOk]; split_ifs <;> simp [IsBool]
  refine bind_sound_step (P := P) (caseSelectPtr_sound (H := H)) hc trivial
    fun resVal _ hresVal _ => ?_
  simp only [caseSelectPtrSpec, evalShape, Shape.map, List.map_cons, List.map_nil,
    Lin.eval_const] at hresVal
  simp only [P, Circuit.output_pure, Lin.eval_sub, Lin.eval_one]
  exact stepOp2Ptr_post_aux (active.eval env) ⟨opPtr.tag.eval env, opPtr.hash.eval env⟩
    ⟨v1.tag.eval env, v1.hash.eval env⟩ ⟨v2.tag.eval env, v2.hash.eval env⟩
    (isOpTag.eval env) (opValid.eval env)
    (opCons.eval env) (opHide.eval env) (opEq.eval env) (opNumEq.eval env) (opAdd.eval env)
    (opSub.eval env) (opMul.eval env) (opDiv.eval env) (opMod.eval env)
    (opLt.eval env) (opLe.eval env) (opGt.eval env) (opGe.eval env)
    (v1IsNum.eval env) (v2IsNum.eval env) (v1IsU64.eval env) (v2IsU64.eval env)
    (bothNum.eval env) (bothU64.eval env)
    (tagsEq.eval env) (hashesEq.eval env) (ptrsEq.eval env) (v2HashIsZero.eval env)
    (numOrU64Tag.eval env) (consOrHideH.eval env) (consOrHideH.eval env)
    (u64AddSel.eval env) (activeU64Add.eval env) (u64Pool.1.eval env) (addHash.eval env)
    (isSubCmp.eval env) (subCmpU64.eval env) (activeU64SubCmp.eval env)
    (subAB.1.eval env) (subAB.2.eval env) (u64Pool.1.eval env) (u64Pool.2.2.eval env) (subHash.eval env)
    (numMulVal.eval env) (u64MulSel.eval env) (activeU64Mul.eval env) (u64Pool.1.eval env) (mulHash.eval env)
    (bothNumNonZero.eval env) (bothU64NonZero.eval env) (numDivSel.eval env) (activeNumDiv.eval env)
    (numDivA.eval env) (numDivB.eval env) (numDivQ.eval env)
    (u64DivModSel.eval env) (activeU64DivMod.eval env) (u64Pool.1.eval env) (u64Pool.2.1.eval env) (divHash.eval env)
    (okPerOp.eval env) (isOk.eval env) ⟨resVal.tag.eval env, resVal.hash.eval env⟩
    (eq_ite_of_eq_ite hisOpTag) (eq_ite_of_eq_ite hopValid)
    (eq_ite_of_eq_ite hopCons) (eq_ite_of_eq_ite hopHide) (eq_ite_of_eq_ite hopEq)
    (eq_ite_of_eq_ite hopNumEq) (eq_ite_of_eq_ite hopAdd) (eq_ite_of_eq_ite hopSub)
    (eq_ite_of_eq_ite hopMul) (eq_ite_of_eq_ite hopDiv) (eq_ite_of_eq_ite hopMod)
    (eq_ite_of_eq_ite hopLt) (eq_ite_of_eq_ite hopLe) (eq_ite_of_eq_ite hopGt) (eq_ite_of_eq_ite hopGe)
    (eq_ite_of_eq_ite hv1IsNum) (eq_ite_of_eq_ite hv2IsNum)
    (eq_ite_of_eq_ite hv1IsU64) (eq_ite_of_eq_ite hv2IsU64)
    (eq_ite_of_eq_ite hbothNum) (eq_ite_of_eq_ite hbothU64)
    (eq_ite_of_eq_ite htagsEq) (eq_ite_of_eq_ite hhashesEq) (eq_ite_of_eq_ite hptrsEq)
    (eq_ite_of_eq_ite hv2HashIsZero) (eq_ite_of_eq_ite hnumOrU64Tag)
    (fun h1 => by simp [hconsOrHideH, h1])
    (fun h0 => by simp [hconsOrHideH, h0])
    (eq_ite_of_eq_ite hu64AddSel) (eq_ite_of_eq_ite hactiveU64Add)
    hu64AddVal (eq_ite_of_eq_ite haddHash)
    hisSubCmp (eq_ite_of_eq_ite hsubCmpU64) (eq_ite_of_eq_ite hactiveU64SubCmp)
    (eq_ite_of_eq_ite hsubAB)
    (fun h1' => ⟨(hu64SubLt h1').1, eq_ite_of_eq_ite (hu64SubLt h1').2⟩)
    (eq_ite_of_eq_ite hsubHash)
    hnumMulVal (eq_ite_of_eq_ite hu64MulSel) (eq_ite_of_eq_ite hactiveU64Mul)
    hu64MulVal (eq_ite_of_eq_ite hmulHash)
    (eq_ite_of_eq_ite hbothNumNonZero) (eq_ite_of_eq_ite hbothU64NonZero)
    (eq_ite_of_eq_ite hnumDivSel) (eq_ite_of_eq_ite hactiveNumDiv)
    hnumDivA (eq_ite_of_eq_ite hnumDivB) hnumDivQ
    (eq_ite_of_eq_ite hu64DivModSel) (eq_ite_of_eq_ite hactiveU64DivMod)
    hu64DivRem
    (eq_ite_of_eq_ite hdivHash)
    hokPerOp (eq_ite_of_eq_ite hisOk)
    (by
      have hbp1 := evalShape_boolPtrLin env ptrsEq hptrsEqB
      have hbp2 := evalShape_boolPtrLin env hashesEq hhashesEqB
      have hbp3 := evalShape_boolPtrLin env (1 - u64Pool.2.2) (by
        simp only [Lin.eval_sub, Lin.eval_one]; exact isBool_one_sub hnoBorrowB)
      have hbp4 := evalShape_boolPtrLin env u64Pool.2.2 hnoBorrowB
      simp only [evalShape_ptr, Lin.eval_sub, Lin.eval_one] at hbp1 hbp2 hbp3 hbp4
      rw [hbp1, hbp2, hbp3, hbp4] at hresVal
      exact hresVal)
    hisOkB

theorem stepOp2Ptr_complete :
    (stepOp2PtrSpec (H := H)).Complete
      (fun inp => stepOp2 (H := H) inp.1 inp.2.1 inp.2.2.1 inp.2.2.2) := by
  intro n h env ⟨active, opPtr, v1, v2⟩ hpre _ hh
  simp only [stepOp2PtrSpec, stepOp2PtrPre, evalShape_both, evalShape_single, evalShape_ptr] at hpre
  dsimp only [stepOp2] at hh ⊢
  simp only [honest_scope, constraintsHold_scope] at hh ⊢
  have hisEq := (isEqual_verified (F := VestaFp) (H := H)).implements
  have hAnd := boolAnd_implements (F := VestaFp) (H := H)
  refine bind_complete_step (x := (opPtr.tag, .const Tag.op)) hisEq hh trivial trivial
    fun isOpTag _ hisOpTag hh => ?_
  simp only [isEqualSpec, evalShape_both, evalShape_single, Lin.eval_const] at hisOpTag
  have hisOpTagB : IsBool (isOpTag.eval env) := by rw [hisOpTag]; split_ifs <;> simp [IsBool]
  refine bind_complete_step (x := (active, isOpTag)) hAnd hh ⟨hpre.1, hisOpTagB⟩ trivial
    fun opValid _ hopValid hh => ?_
  simp only [boolAndSpec, evalShape_both, evalShape_single] at hopValid
  have hopValidB : IsBool (opValid.eval env) := by rw [hopValid]; split_ifs <;> simp [IsBool]
  refine bind_complete_step (x := (opPtr.hash, .const (VestaFp.ofNat 0))) hisEq hh trivial trivial fun opCons _ hopCons hh => ?_
  refine bind_complete_step (x := (opPtr.hash, .const (VestaFp.ofNat 1))) hisEq hh trivial trivial fun opHide _ hopHide hh => ?_
  refine bind_complete_step (x := (opPtr.hash, .const (VestaFp.ofNat 2))) hisEq hh trivial trivial fun opEq _ hopEq hh => ?_
  refine bind_complete_step (x := (opPtr.hash, .const (VestaFp.ofNat 3))) hisEq hh trivial trivial fun opNumEq _ hopNumEq hh => ?_
  refine bind_complete_step (x := (opPtr.hash, .const (VestaFp.ofNat 4))) hisEq hh trivial trivial fun opAdd _ hopAdd hh => ?_
  refine bind_complete_step (x := (opPtr.hash, .const (VestaFp.ofNat 5))) hisEq hh trivial trivial fun opSub _ hopSub hh => ?_
  refine bind_complete_step (x := (opPtr.hash, .const (VestaFp.ofNat 6))) hisEq hh trivial trivial fun opMul _ hopMul hh => ?_
  refine bind_complete_step (x := (opPtr.hash, .const (VestaFp.ofNat 7))) hisEq hh trivial trivial fun opDiv _ hopDiv hh => ?_
  refine bind_complete_step (x := (opPtr.hash, .const (VestaFp.ofNat 8))) hisEq hh trivial trivial fun opMod _ hopMod hh => ?_
  refine bind_complete_step (x := (opPtr.hash, .const (VestaFp.ofNat 9))) hisEq hh trivial trivial fun opLt _ hopLt hh => ?_
  refine bind_complete_step (x := (opPtr.hash, .const (VestaFp.ofNat 10))) hisEq hh trivial trivial fun opLe _ hopLe hh => ?_
  refine bind_complete_step (x := (opPtr.hash, .const (VestaFp.ofNat 11))) hisEq hh trivial trivial fun opGt _ hopGt hh => ?_
  refine bind_complete_step (x := (opPtr.hash, .const (VestaFp.ofNat 12))) hisEq hh trivial trivial fun opGe _ hopGe hh => ?_
  refine bind_complete_step (x := (v1.tag, .const Tag.num)) hisEq hh trivial trivial fun v1IsNum _ hv1IsNum hh => ?_
  refine bind_complete_step (x := (v2.tag, .const Tag.num)) hisEq hh trivial trivial fun v2IsNum _ hv2IsNum hh => ?_
  refine bind_complete_step (x := (v1.tag, .const Tag.u64)) hisEq hh trivial trivial fun v1IsU64 _ hv1IsU64 hh => ?_
  refine bind_complete_step (x := (v2.tag, .const Tag.u64)) hisEq hh trivial trivial fun v2IsU64 _ hv2IsU64 hh => ?_
  simp only [isEqualSpec, evalShape_both, evalShape_single, Lin.eval_const] at hopCons hopHide hopEq hopNumEq hopAdd hopSub hopMul hopDiv hopMod hopLt hopLe hopGt hopGe hv1IsNum hv2IsNum hv1IsU64 hv2IsU64
  have hv1IsNumB : IsBool (v1IsNum.eval env) := by rw [hv1IsNum]; split_ifs <;> simp [IsBool]
  have hv2IsNumB : IsBool (v2IsNum.eval env) := by rw [hv2IsNum]; split_ifs <;> simp [IsBool]
  have hv1IsU64B : IsBool (v1IsU64.eval env) := by rw [hv1IsU64]; split_ifs <;> simp [IsBool]
  have hv2IsU64B : IsBool (v2IsU64.eval env) := by rw [hv2IsU64]; split_ifs <;> simp [IsBool]
  refine bind_complete_step (x := (v1IsNum, v2IsNum)) hAnd hh ⟨hv1IsNumB, hv2IsNumB⟩ trivial
    fun bothNum _ hbothNum hh => ?_
  refine bind_complete_step (x := (v1IsU64, v2IsU64)) hAnd hh ⟨hv1IsU64B, hv2IsU64B⟩ trivial
    fun bothU64 _ hbothU64 hh => ?_
  simp only [boolAndSpec, evalShape_both, evalShape_single] at hbothNum hbothU64
  have hbothNumB : IsBool (bothNum.eval env) := by rw [hbothNum]; split_ifs <;> simp [IsBool]
  have hbothU64B : IsBool (bothU64.eval env) := by rw [hbothU64]; split_ifs <;> simp [IsBool]
  have hbothDisj : ¬ (bothNum.eval env = 1 ∧ bothU64.eval env = 1) := by
    rintro ⟨hn, hu⟩
    have hv1n : v1.tag.eval env = Tag.num := by
      rw [hbothNum] at hn; split_ifs at hn with h'
      · have h1' := h'.1; rw [hv1IsNum] at h1'; split_ifs at h1' with ht; exact ht; exact absurd h1' zero_ne_one
      · exact absurd hn zero_ne_one
    have hv1u : v1.tag.eval env = Tag.u64 := by
      rw [hbothU64] at hu; split_ifs at hu with h'
      · have h1' := h'.1; rw [hv1IsU64] at h1'; split_ifs at h1' with ht; exact ht; exact absurd h1' zero_ne_one
      · exact absurd hu zero_ne_one
    exact tag_num_ne_u64 (hv1n.symm.trans hv1u)
  refine bind_complete_step (x := (v1.tag, v2.tag)) hisEq hh trivial trivial fun tagsEq _ htagsEq hh => ?_
  refine bind_complete_step (x := (v1.hash, v2.hash)) hisEq hh trivial trivial fun hashesEq _ hhashesEq hh => ?_
  simp only [isEqualSpec, evalShape_both, evalShape_single] at htagsEq hhashesEq
  have htagsEqB : IsBool (tagsEq.eval env) := by rw [htagsEq]; split_ifs <;> simp [IsBool]
  have hhashesEqB : IsBool (hashesEq.eval env) := by rw [hhashesEq]; split_ifs <;> simp [IsBool]
  refine bind_complete_step (x := (tagsEq, hashesEq)) hAnd hh ⟨htagsEqB, hhashesEqB⟩ trivial
    fun _ _ _ hh => ?_
  refine bind_complete_step (x := v2.hash) (isZero_implements (F := VestaFp) (H := H)) hh trivial
    trivial fun v2HashIsZero _ hv2HashIsZero hh => ?_
  simp only [isZeroSpec, evalShape_single] at hv2HashIsZero
  have hv2HashIsZeroB : IsBool (v2HashIsZero.eval env) := by rw [hv2HashIsZero]; split_ifs <;> simp [IsBool]
  refine bind_complete_step (x := (bothNum, .const Tag.num, .const Tag.u64))
    (select_implements (F := VestaFp) (H := H)) hh hbothNumB trivial fun _ _ _ hh => ?_
  have hopConsB : IsBool (opCons.eval env) := by rw [hopCons]; split_ifs <;> simp [IsBool]
  refine bind_complete_step (x := (opCons, v1, v2))
    (condOp2Poseidon_implements (F := VestaFp) (H := H) Lang.poseidonT5Params) hh hopConsB
    trivial fun _ _ _ hh => ?_
  have hu64_bounds_of_active : ∀ (sel : VestaFp),
      (sel = 1 → active.eval env = 1 ∧ bothU64.eval env = 1) →
      sel = 1 → FieldModel.toNat (v1.hash.eval env) < 2 ^ 64 ∧ FieldModel.toNat (v2.hash.eval env) < 2 ^ 64 := by
    intro sel himp hs
    have ⟨ha1, hbu1⟩ := himp hs
    have ⟨h1u, h2u⟩ := eq_one_of_boolAnd_ite hbothU64 hbu1
    exact ⟨(hpre.2 ha1).1 (eq_of_isEqual_ite hv1IsU64 h1u),
      (hpre.2 ha1).2 (eq_of_isEqual_ite hv2IsU64 h2u)⟩
  have hopAddB : IsBool (opAdd.eval env) := by rw [hopAdd]; split_ifs <;> simp [IsBool]
  refine bind_complete_step (x := (opAdd, bothU64)) hAnd hh ⟨hopAddB, hbothU64B⟩ trivial
    fun u64AddSel _ hu64AddSel hh => ?_
  simp only [boolAndSpec, evalShape_both, evalShape_single] at hu64AddSel
  have hu64AddSelB : IsBool (u64AddSel.eval env) := by rw [hu64AddSel]; split_ifs <;> simp [IsBool]
  refine bind_complete_step (x := (opValid, u64AddSel)) hAnd hh ⟨hopValidB, hu64AddSelB⟩ trivial
    fun activeU64Add _ hactiveU64Add hh => ?_
  simp only [boolAndSpec, evalShape_both, evalShape_single] at hactiveU64Add
  refine bind_complete_step (x := opSub + opLt + opLe + opGt + opGe)
    (materialize_implements (F := VestaFp) (H := H) "isSubCmp") hh trivial trivial
    fun isSubCmp _ hisSubCmp hh => ?_
  simp only [materializeSpec, evalShape_single, Lin.eval_add] at hisSubCmp
  have hisSubCmpB : IsBool (isSubCmp.eval env) := by
    rw [hisSubCmp, hopSub, hopLt, hopLe, hopGt, hopGe]; exact isBool_opSum5 _
  refine bind_complete_step (x := (isSubCmp, bothU64)) hAnd hh ⟨hisSubCmpB, hbothU64B⟩ trivial
    fun subCmpU64 _ hsubCmpU64 hh => ?_
  simp only [boolAndSpec, evalShape_both, evalShape_single] at hsubCmpU64
  have hsubCmpU64B : IsBool (subCmpU64.eval env) := by rw [hsubCmpU64]; split_ifs <;> simp [IsBool]
  refine bind_complete_step (x := (opValid, subCmpU64)) hAnd hh ⟨hopValidB, hsubCmpU64B⟩ trivial
    fun activeU64SubCmp _ hactiveU64SubCmp hh => ?_
  simp only [boolAndSpec, evalShape_both, evalShape_single] at hactiveU64SubCmp
  have hswapB : IsBool ((opLe + opGt).eval env) := by
    rw [Lin.eval_add, hopLe, hopGt]; exact isBool_opSum2 _ (by omega) (by omega) (by omega)
  refine bind_complete_step (x := (opLe + opGt, v1.hash, v2.hash))
    (condSwap_implements (F := VestaFp) (H := H)) hh hswapB trivial fun subAB _ hsubAB hh => ?_
  simp only [condSwapSpec, evalShape_both, evalShape_single, Lin.eval_add] at hsubAB
  refine bind_complete_step (x := (v1.hash, v2.hash))
    (mul_implements (F := VestaFp) (H := H)) hh trivial trivial fun numMulVal _ _ hh => ?_
  have hopMulB : IsBool (opMul.eval env) := by rw [hopMul]; split_ifs <;> simp [IsBool]
  refine bind_complete_step (x := (opMul, bothU64)) hAnd hh ⟨hopMulB, hbothU64B⟩ trivial
    fun u64MulSel _ hu64MulSel hh => ?_
  simp only [boolAndSpec, evalShape_both, evalShape_single] at hu64MulSel
  have hu64MulSelB : IsBool (u64MulSel.eval env) := by rw [hu64MulSel]; split_ifs <;> simp [IsBool]
  refine bind_complete_step (x := (opValid, u64MulSel)) hAnd hh ⟨hopValidB, hu64MulSelB⟩ trivial
    fun activeU64Mul _ hactiveU64Mul hh => ?_
  simp only [boolAndSpec, evalShape_both, evalShape_single] at hactiveU64Mul
  have hv2NZ_B : IsBool ((1 - v2HashIsZero).eval env) := by
    simp only [Lin.eval_sub, Lin.eval_one]; exact isBool_one_sub hv2HashIsZeroB
  refine bind_complete_step (x := (bothNum, 1 - v2HashIsZero)) hAnd hh ⟨hbothNumB, hv2NZ_B⟩ trivial
    fun bothNumNonZero _ hbothNumNonZero hh => ?_
  refine bind_complete_step (x := (bothU64, 1 - v2HashIsZero)) hAnd hh ⟨hbothU64B, hv2NZ_B⟩ trivial
    fun bothU64NonZero _ hbothU64NonZero hh => ?_
  simp only [boolAndSpec, evalShape_both, evalShape_single, Lin.eval_sub, Lin.eval_one]
    at hbothNumNonZero hbothU64NonZero
  have hbothNumNZ_B : IsBool (bothNumNonZero.eval env) := by
    rw [hbothNumNonZero]; split_ifs <;> simp [IsBool]
  have hbothU64NZ_B : IsBool (bothU64NonZero.eval env) := by
    rw [hbothU64NonZero]; split_ifs <;> simp [IsBool]
  have hopDivB : IsBool (opDiv.eval env) := by rw [hopDiv]; split_ifs <;> simp [IsBool]
  refine bind_complete_step (x := (opDiv, bothNumNonZero)) hAnd hh ⟨hopDivB, hbothNumNZ_B⟩ trivial
    fun numDivSel _ hnumDivSel hh => ?_
  simp only [boolAndSpec, evalShape_both, evalShape_single] at hnumDivSel
  have hnumDivSelB : IsBool (numDivSel.eval env) := by rw [hnumDivSel]; split_ifs <;> simp [IsBool]
  refine bind_complete_step (x := (opValid, numDivSel)) hAnd hh ⟨hopValidB, hnumDivSelB⟩ trivial
    fun activeNumDiv _ hactiveNumDiv hh => ?_
  simp only [boolAndSpec, evalShape_both, evalShape_single] at hactiveNumDiv
  have hactiveNumDivB : IsBool (activeNumDiv.eval env) := by
    rw [hactiveNumDiv]; split_ifs <;> simp [IsBool]
  refine bind_complete_step (x := (activeNumDiv, v1.hash))
    (mul_implements (F := VestaFp) (H := H)) hh trivial trivial fun numDivA _ _ hh => ?_
  refine bind_complete_step (x := (activeNumDiv, v2.hash, (1 : Lin VestaFp)))
    (select_implements (F := VestaFp) (H := H)) hh hactiveNumDivB trivial fun numDivB _ hnumDivB hh => ?_
  simp only [selectSpec, evalShape_both, evalShape_single, Lin.eval_one] at hnumDivB
  have hnumDivB_ne : numDivB.eval env ≠ 0 := by
    rw [hnumDivB]
    split_ifs with h1'
    · have hs := (eq_one_of_boolAnd_ite hactiveNumDiv h1').2
      have hnz := (eq_one_of_boolAnd_ite hnumDivSel hs).2
      have hz1 := (eq_one_of_boolAnd_ite hbothNumNonZero hnz).2
      intro hz
      have hiz : v2HashIsZero.eval env = 1 := by rw [hv2HashIsZero]; simp [hz]
      rw [hiz, sub_self] at hz1
      exact zero_ne_one hz1
    · exact one_ne_zero
  refine bind_complete_step (x := (numDivA, numDivB))
    (divUnchecked_implements (F := VestaFp) (H := H)) hh hnumDivB_ne trivial fun numDivQ _ _ hh => ?_
  have hopDivModB : IsBool ((opDiv + opMod).eval env) := by
    rw [Lin.eval_add, hopDiv, hopMod]; exact isBool_opSum2 _ (by omega) (by omega) (by omega)
  refine bind_complete_step (x := (opDiv + opMod, bothU64NonZero)) hAnd hh
    ⟨hopDivModB, hbothU64NZ_B⟩ trivial fun u64DivModSel _ hu64DivModSel hh => ?_
  simp only [boolAndSpec, evalShape_both, evalShape_single, Lin.eval_add] at hu64DivModSel
  have hu64DivModSelB : IsBool (u64DivModSel.eval env) := by
    rw [hu64DivModSel]; split_ifs <;> simp [IsBool]
  refine bind_complete_step (x := (opValid, u64DivModSel)) hAnd hh ⟨hopValidB, hu64DivModSelB⟩
    trivial fun activeU64DivMod _ hactiveU64DivMod hh => ?_
  simp only [boolAndSpec, evalShape_both, evalShape_single] at hactiveU64DivMod
  have hPoolPre : (u64ArithPoolSpec (F := VestaFp) (H := H)).pre
      (evalShape (In := Both (Both Single (Triple Single Single Single)) (Both Single (Triple Single Single Single))) env
        ((activeU64Add, activeU64SubCmp, activeU64Mul, activeU64DivMod),
         (v1.hash, v2.hash, subAB.1, subAB.2))) := by
    simp only [u64ArithPoolSpec, evalShape_both, evalShape_single]
    have hA_op : activeU64Add.eval env = 1 → opPtr.hash.eval env = VestaFp.ofNat 4 := fun h1 =>
      eq_of_isEqual_ite hopAdd (eq_one_of_boolAnd_ite hu64AddSel (eq_one_of_boolAnd_ite hactiveU64Add h1).2).1
    have hM_op : activeU64Mul.eval env = 1 → opPtr.hash.eval env = VestaFp.ofNat 6 := fun h1 =>
      eq_of_isEqual_ite hopMul (eq_one_of_boolAnd_ite hu64MulSel (eq_one_of_boolAnd_ite hactiveU64Mul h1).2).1
    have hS_op : activeU64SubCmp.eval env = 1 →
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
        have ⟨hv, hs⟩ := eq_one_of_boolAnd_ite hactiveU64Add h1'
        exact ⟨(eq_one_of_boolAnd_ite hopValid hv).1, (eq_one_of_boolAnd_ite hu64AddSel hs).2⟩),
      fun h1' => by
        have ⟨hv1, hv2⟩ := hu64_bounds_of_active (activeU64SubCmp.eval env) (fun h' => by
          have ⟨hv, hs⟩ := eq_one_of_boolAnd_ite hactiveU64SubCmp h'
          exact ⟨(eq_one_of_boolAnd_ite hopValid hv).1, (eq_one_of_boolAnd_ite hsubCmpU64 hs).2⟩) h1'
        split_ifs at hsubAB with hsw
        · have ha : subAB.1.eval env = v2.hash.eval env := congrArg Prod.fst hsubAB
          have hb : subAB.2.eval env = v1.hash.eval env := congrArg Prod.snd hsubAB
          rw [ha, hb]; exact ⟨hv2, hv1⟩
        · have ha : subAB.1.eval env = v1.hash.eval env := congrArg Prod.fst hsubAB
          have hb : subAB.2.eval env = v2.hash.eval env := congrArg Prod.snd hsubAB
          rw [ha, hb]; exact ⟨hv1, hv2⟩,
      hu64_bounds_of_active _ (fun h1' => by
        have ⟨hv, hs⟩ := eq_one_of_boolAnd_ite hactiveU64Mul h1'
        exact ⟨(eq_one_of_boolAnd_ite hopValid hv).1, (eq_one_of_boolAnd_ite hu64MulSel hs).2⟩),
      fun h1' => by
        have ⟨hv, hs⟩ := eq_one_of_boolAnd_ite hactiveU64DivMod h1'
        have hnz := (eq_one_of_boolAnd_ite hu64DivModSel hs).2
        have ⟨hbu1, hz1⟩ := eq_one_of_boolAnd_ite hbothU64NonZero hnz
        have ⟨hv1, hv2⟩ := hu64_bounds_of_active (activeU64DivMod.eval env)
          (fun _ => ⟨(eq_one_of_boolAnd_ite hopValid hv).1, hbu1⟩) h1'
        have hv2ne : v2.hash.eval env ≠ 0 := by
          intro hz
          have hiz : v2HashIsZero.eval env = 1 := by rw [hv2HashIsZero]; simp [hz]
          rw [hiz, sub_self] at hz1
          exact zero_ne_one hz1
        exact ⟨hv1, toNat_pos_of_ne_zero _ hv2ne, hv2⟩⟩
  refine bind_complete_step
    (x := ((activeU64Add, activeU64SubCmp, activeU64Mul, activeU64DivMod),
           (v1.hash, v2.hash, subAB.1, subAB.2)))
    (u64ArithPool_implements (F := VestaFp) (H := H) vestaFp_mod_ge_129) hh hPoolPre trivial
    fun u64Pool _ _ hh => ?_
  refine bind_complete_step (x := (bothNum, v1.hash + v2.hash, u64Pool.1))
    (select_implements (F := VestaFp) (H := H)) hh hbothNumB trivial fun _ _ _ hh => ?_
  refine bind_complete_step (x := (bothNum, v1.hash - v2.hash, u64Pool.1))
    (select_implements (F := VestaFp) (H := H)) hh hbothNumB trivial fun _ _ _ hh => ?_
  refine bind_complete_step (x := (bothNum, numMulVal, u64Pool.1))
    (select_implements (F := VestaFp) (H := H)) hh hbothNumB trivial fun _ _ _ hh => ?_
  refine bind_complete_step (x := (bothNum, numDivQ, u64Pool.1))
    (select_implements (F := VestaFp) (H := H)) hh hbothNumB trivial fun _ _ _ hh => ?_
  -- okPerOp, isOk, resVal
  refine bind_complete_step
    (caseSelect_implements (F := VestaFp) (H := H)) hh trivial trivial fun okPerOp _ hokPerOp hh => ?_
  simp only [caseSelectSpec, evalShape, Shape.map, List.map_cons, List.map_nil,
    Lin.eval_add, Lin.eval_one] at hokPerOp
  have hbothNU_B : IsBool (bothNum.eval env + bothU64.eval env) :=
    isBool_add_of_disjoint hbothNumB hbothU64B hbothDisj
  have hdivOk_B : IsBool (bothNumNonZero.eval env + bothU64NonZero.eval env) := by
    refine isBool_add_of_disjoint hbothNumNZ_B hbothU64NZ_B ?_
    rintro ⟨h1', h2'⟩
    exact hbothDisj ⟨(eq_one_of_boolAnd_ite hbothNumNonZero h1').1,
      (eq_one_of_boolAnd_ite hbothU64NonZero h2').1⟩
  have hokPerOpB : IsBool (okPerOp.eval env) := by
    rw [hokPerOp, hopCons, hopHide, hopEq, hopNumEq, hopAdd, hopSub, hopMul, hopDiv, hopMod,
      hopLt, hopLe, hopGt, hopGe]
    exact isBool_weightedSum_op2 _ _ _ _ _ _ _ _ _ _ _ _ _ _
      IsBool.one hv1IsNumB IsBool.one hbothNU_B hbothNU_B hbothNU_B hbothNU_B
      hdivOk_B hbothU64NZ_B hbothU64B hbothU64B hbothU64B hbothU64B
  refine bind_complete_step (x := (isOpTag, okPerOp)) hAnd hh ⟨hisOpTagB, hokPerOpB⟩ trivial
    fun _ _ _ hh => ?_
  refine bind_complete_step (caseSelectPtr_implements (H := H)) hh trivial trivial fun _ _ _ _ => ?_
  simp

theorem stepOp2Ptr_implements :
    (stepOp2PtrSpec (H := H)).Implements
      (fun inp => stepOp2 (H := H) inp.1 inp.2.1 inp.2.2.1 inp.2.2.2) :=
  ⟨stepOp2Ptr_sound, stepOp2Ptr_complete⟩

theorem stepOp2_causal :
    GadgetCausal (F := VestaFp) (H := H) (In := Quad Single Ptr Ptr Ptr) (Out := Both Ptr Single)
      (fun inp => stepOp2 (H := H) inp.1 inp.2.1 inp.2.2.1 inp.2.2.2) := by
  intro n ⟨active, opPtr, v1, v2⟩ hinp
  simp only [stepOp2, allWires_both, allWires_single, allWires_ptr,
    opsCausal_scope, output_scope, size_scope] at hinp ⊢
  obtain ⟨hact, ⟨hopT, hopH⟩, ⟨hv1T, hv1H⟩, ⟨hv2T, hv2H⟩⟩ := hinp
  let Q : Nat → Ptr (Lin VestaFp) × Lin VestaFp → Prop := fun m out =>
    (out.1.tag.auxBelow m ∧ out.1.hash.auxBelow m) ∧ out.2.auxBelow m
  have hisEq := isEqual_causal (F := VestaFp) (H := H)
  have hAnd := boolAnd_causal (F := VestaFp) (H := H)
  refine causal_bind_lin (Q := Q) (hisEq n (opPtr.tag, .const Tag.op) ⟨hopT, trivial⟩)
    fun m0 isOpTag h0 hisOpTag => ?_
  refine causal_bind_lin (Q := Q) (hAnd m0 (active, isOpTag) ⟨hact.mono h0, hisOpTag⟩)
    fun m1 opValid h1 hopValid => ?_
  refine causal_bind_lin (Q := Q) (hisEq m1 (opPtr.hash, .const (VestaFp.ofNat 0)) ⟨hopH.mono (by omega), trivial⟩) fun m2 opCons h2 hopCons => ?_
  refine causal_bind_lin (Q := Q) (hisEq m2 (opPtr.hash, .const (VestaFp.ofNat 1)) ⟨hopH.mono (by omega), trivial⟩) fun m3 opHide h3 hopHide => ?_
  refine causal_bind_lin (Q := Q) (hisEq m3 (opPtr.hash, .const (VestaFp.ofNat 2)) ⟨hopH.mono (by omega), trivial⟩) fun m4 opEq h4 hopEq => ?_
  refine causal_bind_lin (Q := Q) (hisEq m4 (opPtr.hash, .const (VestaFp.ofNat 3)) ⟨hopH.mono (by omega), trivial⟩) fun m5 opNumEq h5 hopNumEq => ?_
  refine causal_bind_lin (Q := Q) (hisEq m5 (opPtr.hash, .const (VestaFp.ofNat 4)) ⟨hopH.mono (by omega), trivial⟩) fun m6 opAdd h6 hopAdd => ?_
  refine causal_bind_lin (Q := Q) (hisEq m6 (opPtr.hash, .const (VestaFp.ofNat 5)) ⟨hopH.mono (by omega), trivial⟩) fun m7 opSub h7 hopSub => ?_
  refine causal_bind_lin (Q := Q) (hisEq m7 (opPtr.hash, .const (VestaFp.ofNat 6)) ⟨hopH.mono (by omega), trivial⟩) fun m8 opMul h8 hopMul => ?_
  refine causal_bind_lin (Q := Q) (hisEq m8 (opPtr.hash, .const (VestaFp.ofNat 7)) ⟨hopH.mono (by omega), trivial⟩) fun m9 opDiv h9 hopDiv => ?_
  refine causal_bind_lin (Q := Q) (hisEq m9 (opPtr.hash, .const (VestaFp.ofNat 8)) ⟨hopH.mono (by omega), trivial⟩) fun m10 opMod h10 hopMod => ?_
  refine causal_bind_lin (Q := Q) (hisEq m10 (opPtr.hash, .const (VestaFp.ofNat 9)) ⟨hopH.mono (by omega), trivial⟩) fun m11 opLt h11 hopLt => ?_
  refine causal_bind_lin (Q := Q) (hisEq m11 (opPtr.hash, .const (VestaFp.ofNat 10)) ⟨hopH.mono (by omega), trivial⟩) fun m12 opLe h12 hopLe => ?_
  refine causal_bind_lin (Q := Q) (hisEq m12 (opPtr.hash, .const (VestaFp.ofNat 11)) ⟨hopH.mono (by omega), trivial⟩) fun m13 opGt h13 hopGt => ?_
  refine causal_bind_lin (Q := Q) (hisEq m13 (opPtr.hash, .const (VestaFp.ofNat 12)) ⟨hopH.mono (by omega), trivial⟩) fun m14 opGe h14 hopGe => ?_
  refine causal_bind_lin (Q := Q) (hisEq m14 (v1.tag, .const Tag.num) ⟨hv1T.mono (by omega), trivial⟩) fun m15 v1IsNum h15 hv1IsNum => ?_
  refine causal_bind_lin (Q := Q) (hisEq m15 (v2.tag, .const Tag.num) ⟨hv2T.mono (by omega), trivial⟩) fun m16 v2IsNum h16 hv2IsNum => ?_
  refine causal_bind_lin (Q := Q) (hisEq m16 (v1.tag, .const Tag.u64) ⟨hv1T.mono (by omega), trivial⟩) fun m17 v1IsU64 h17 hv1IsU64 => ?_
  refine causal_bind_lin (Q := Q) (hisEq m17 (v2.tag, .const Tag.u64) ⟨hv2T.mono (by omega), trivial⟩) fun m18 v2IsU64 h18 hv2IsU64 => ?_
  refine causal_bind_lin (Q := Q) (hAnd m18 (v1IsNum, v2IsNum) ⟨hv1IsNum.mono (by omega), hv2IsNum.mono (by omega)⟩) fun m19 bothNum h19 hbothNum => ?_
  refine causal_bind_lin (Q := Q) (hAnd m19 (v1IsU64, v2IsU64) ⟨hv1IsU64.mono (by omega), hv2IsU64.mono (by omega)⟩) fun m20 bothU64 h20 hbothU64 => ?_
  refine causal_bind_lin (Q := Q) (hisEq m20 (v1.tag, v2.tag) ⟨hv1T.mono (by omega), hv2T.mono (by omega)⟩) fun m21 tagsEq h21 htagsEq => ?_
  refine causal_bind_lin (Q := Q) (hisEq m21 (v1.hash, v2.hash) ⟨hv1H.mono (by omega), hv2H.mono (by omega)⟩) fun m22 hashesEq h22 hhashesEq => ?_
  refine causal_bind_lin (Q := Q) (hAnd m22 (tagsEq, hashesEq) ⟨htagsEq.mono (by omega), hhashesEq⟩) fun m23 ptrsEq h23 hptrsEq => ?_
  refine causal_bind_lin (Q := Q) (isZero_causal (F := VestaFp) (H := H) m23 v2.hash (hv2H.mono (by omega))) fun m24 v2HashIsZero h24 hv2HashIsZero => ?_
  refine causal_bind_lin (Q := Q) (select_causal (F := VestaFp) (H := H) m24 (bothNum, .const Tag.num, .const Tag.u64) ⟨hbothNum.mono (by omega), trivial, trivial⟩) fun m25 numOrU64Tag h25 hnumOrU64Tag => ?_
  refine causal_bind_lin (Q := Q) (condOp2Poseidon_causal (F := VestaFp) (H := H) Lang.poseidonT5Params m25 (opCons, v1, v2) ⟨hopCons.mono (by omega), ⟨hv1T.mono (by omega), hv1H.mono (by omega)⟩, ⟨hv2T.mono (by omega), hv2H.mono (by omega)⟩⟩) fun m26 consOrHideH h26 hconsOrHideH => ?_
  refine causal_bind_lin (Q := Q) (hAnd m26 (opAdd, bothU64) ⟨hopAdd.mono (by omega), hbothU64.mono (by omega)⟩) fun m27 u64AddSel h27 hu64AddSel => ?_
  refine causal_bind_lin (Q := Q) (hAnd m27 (opValid, u64AddSel) ⟨hopValid.mono (by omega), hu64AddSel⟩) fun m28 activeU64Add h28 hactiveU64Add => ?_
  refine causal_bind_lin (Q := Q) (materialize_causal (F := VestaFp) (H := H) "isSubCmp" m28 (opSub + opLt + opLe + opGt + opGe) ⟨⟨⟨⟨hopSub.mono (by omega), hopLt.mono (by omega)⟩, hopLe.mono (by omega)⟩, hopGt.mono (by omega)⟩, hopGe.mono (by omega)⟩) fun m29 isSubCmp h29 hisSubCmp => ?_
  refine causal_bind_lin (Q := Q) (hAnd m29 (isSubCmp, bothU64) ⟨hisSubCmp, hbothU64.mono (by omega)⟩) fun m30 subCmpU64 h30 hsubCmpU64 => ?_
  refine causal_bind_lin (Q := Q) (hAnd m30 (opValid, subCmpU64) ⟨hopValid.mono (by omega), hsubCmpU64⟩) fun m31 activeU64SubCmp h31 hactiveU64SubCmp => ?_
  refine causal_bind (P := fun m (p : Lin VestaFp × Lin VestaFp) => p.1.auxBelow m ∧ p.2.auxBelow m) (Q := Q)
    (condSwap_causal (F := VestaFp) (H := H) m31 (opLe + opGt, v1.hash, v2.hash) ⟨⟨hopLe.mono (by omega), hopGt.mono (by omega)⟩, hv1H.mono (by omega), hv2H.mono (by omega)⟩)
    fun m32 subAB h32 hsubAB => ?_
  refine causal_bind_lin (Q := Q) (mul_causal (F := VestaFp) (H := H) m32 (v1.hash, v2.hash) ⟨hv1H.mono (by omega), hv2H.mono (by omega)⟩) fun m33 numMulVal h33 hnumMulVal => ?_
  refine causal_bind_lin (Q := Q) (hAnd m33 (opMul, bothU64) ⟨hopMul.mono (by omega), hbothU64.mono (by omega)⟩) fun m34 u64MulSel h34 hu64MulSel => ?_
  refine causal_bind_lin (Q := Q) (hAnd m34 (opValid, u64MulSel) ⟨hopValid.mono (by omega), hu64MulSel⟩) fun m35 activeU64Mul h35 hactiveU64Mul => ?_
  refine causal_bind_lin (Q := Q) (hAnd m35 (bothNum, 1 - v2HashIsZero) ⟨hbothNum.mono (by omega), by simpa using hv2HashIsZero.mono (by omega)⟩) fun m36 bothNumNonZero h36 hbothNumNonZero => ?_
  refine causal_bind_lin (Q := Q) (hAnd m36 (bothU64, 1 - v2HashIsZero) ⟨hbothU64.mono (by omega), by simpa using hv2HashIsZero.mono (by omega)⟩) fun m37 bothU64NonZero h37 hbothU64NonZero => ?_
  refine causal_bind_lin (Q := Q) (hAnd m37 (opDiv, bothNumNonZero) ⟨hopDiv.mono (by omega), hbothNumNonZero.mono (by omega)⟩) fun m38 numDivSel h38 hnumDivSel => ?_
  refine causal_bind_lin (Q := Q) (hAnd m38 (opValid, numDivSel) ⟨hopValid.mono (by omega), hnumDivSel⟩) fun m39 activeNumDiv h39 hactiveNumDiv => ?_
  refine causal_bind_lin (Q := Q) (mul_causal (F := VestaFp) (H := H) m39 (activeNumDiv, v1.hash) ⟨hactiveNumDiv, hv1H.mono (by omega)⟩) fun m40 numDivA h40 hnumDivA => ?_
  refine causal_bind_lin (Q := Q) (select_causal (F := VestaFp) (H := H) m40 (activeNumDiv, v2.hash, 1) ⟨hactiveNumDiv.mono (by omega), hv2H.mono (by omega), trivial⟩) fun m41 numDivB h41 hnumDivB => ?_
  refine causal_bind_lin (Q := Q) (divUnchecked_causal (F := VestaFp) (H := H) m41 (numDivA, numDivB) ⟨hnumDivA.mono (by omega), hnumDivB⟩) fun m42 numDivQ h42 hnumDivQ => ?_
  refine causal_bind_lin (Q := Q) (hAnd m42 (opDiv + opMod, bothU64NonZero) ⟨⟨hopDiv.mono (by omega), hopMod.mono (by omega)⟩, hbothU64NonZero.mono (by omega)⟩) fun m43 u64DivModSel h43 hu64DivModSel => ?_
  refine causal_bind_lin (Q := Q) (hAnd m43 (opValid, u64DivModSel) ⟨hopValid.mono (by omega), hu64DivModSel⟩) fun m44 activeU64DivMod h44 hactiveU64DivMod => ?_
  refine causal_bind (P := fun m (p : Lin VestaFp × Lin VestaFp × Lin VestaFp) => p.1.auxBelow m ∧ p.2.1.auxBelow m ∧ p.2.2.auxBelow m) (Q := Q)
    (u64ArithPool_causal (F := VestaFp) (H := H) vestaFp_mod_ge_129 m44
      ((activeU64Add, activeU64SubCmp, activeU64Mul, activeU64DivMod),
       (v1.hash, v2.hash, subAB.1, subAB.2))
      ⟨⟨hactiveU64Add.mono (by omega), hactiveU64SubCmp.mono (by omega), hactiveU64Mul.mono (by omega), hactiveU64DivMod⟩,
       ⟨hv1H.mono (by omega), hv2H.mono (by omega), hsubAB.1.mono (by omega), hsubAB.2.mono (by omega)⟩⟩)
    fun m45 u64Pool h45 hu64Pool => ?_
  refine causal_bind_lin (Q := Q) (select_causal (F := VestaFp) (H := H) m45 (bothNum, v1.hash + v2.hash, u64Pool.1) ⟨hbothNum.mono (by omega), ⟨hv1H.mono (by omega), hv2H.mono (by omega)⟩, hu64Pool.1⟩) fun m46 addHash h46 haddHash => ?_
  refine causal_bind_lin (Q := Q) (select_causal (F := VestaFp) (H := H) m46 (bothNum, v1.hash - v2.hash, u64Pool.1) ⟨hbothNum.mono (by omega), ⟨hv1H.mono (by omega), hv2H.mono (by omega)⟩, hu64Pool.1.mono (by omega)⟩) fun m47 subHash h47 hsubHash => ?_
  refine causal_bind_lin (Q := Q) (select_causal (F := VestaFp) (H := H) m47 (bothNum, numMulVal, u64Pool.1) ⟨hbothNum.mono (by omega), hnumMulVal.mono (by omega), hu64Pool.1.mono (by omega)⟩) fun m48 mulHash h48 hmulHash => ?_
  refine causal_bind_lin (Q := Q) (select_causal (F := VestaFp) (H := H) m48 (bothNum, numDivQ, u64Pool.1) ⟨hbothNum.mono (by omega), hnumDivQ.mono (by omega), hu64Pool.1.mono (by omega)⟩) fun m53 divHash h53 hdivHash => ?_
  have hconsH : consOrHideH.auxBelow m53 := hconsOrHideH.mono (by omega)
  have hhideH : consOrHideH.auxBelow m53 := hconsOrHideH.mono (by omega)
  have hu64QR : u64Pool.1.auxBelow m53 ∧ u64Pool.2.1.auxBelow m53 := ⟨hu64Pool.1.mono (by omega), hu64Pool.2.1.mono (by omega)⟩
  have hsubRes : u64Pool.1.auxBelow m53 ∧ u64Pool.2.2.auxBelow m53 := ⟨hu64Pool.1.mono (by omega), hu64Pool.2.2.mono (by omega)⟩
  refine causal_bind_lin (Q := Q) (caseSelect_causal (F := VestaFp) (H := H) m53 _ (by
    intro p hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact ⟨hopCons.mono (by omega), trivial⟩
    · exact ⟨hopHide.mono (by omega), hv1IsNum.mono (by omega)⟩
    · exact ⟨hopEq.mono (by omega), trivial⟩
    · exact ⟨hopNumEq.mono (by omega), hbothNum.mono (by omega), hbothU64.mono (by omega)⟩
    · exact ⟨hopAdd.mono (by omega), hbothNum.mono (by omega), hbothU64.mono (by omega)⟩
    · exact ⟨hopSub.mono (by omega), hbothNum.mono (by omega), hbothU64.mono (by omega)⟩
    · exact ⟨hopMul.mono (by omega), hbothNum.mono (by omega), hbothU64.mono (by omega)⟩
    · exact ⟨hopDiv.mono (by omega), hbothNumNonZero.mono (by omega), hbothU64NonZero.mono (by omega)⟩
    · exact ⟨hopMod.mono (by omega), hbothU64NonZero.mono (by omega)⟩
    · exact ⟨hopLt.mono (by omega), hbothU64.mono (by omega)⟩
    · exact ⟨hopLe.mono (by omega), hbothU64.mono (by omega)⟩
    · exact ⟨hopGt.mono (by omega), hbothU64.mono (by omega)⟩
    · exact ⟨hopGe.mono (by omega), hbothU64.mono (by omega)⟩))
    fun m54 okPerOp h54 hokPerOp => ?_
  refine causal_bind_lin (Q := Q) (hAnd m54 (isOpTag, okPerOp) ⟨hisOpTag.mono (by omega), hokPerOp⟩)
    fun m55 isOk h55 hisOk => ?_
  refine causal_bind_ptr (Q := Q) (caseSelectPtr_causal (H := H) m55 _ (by
    intro p hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact ⟨hopCons.mono (by omega), trivial, hconsH.mono (by omega)⟩
    · exact ⟨hopHide.mono (by omega), trivial, hhideH.mono (by omega)⟩
    · exact ⟨hopEq.mono (by omega), allWires_boolPtrLin (hptrsEq.mono (by omega))⟩
    · exact ⟨hopNumEq.mono (by omega), allWires_boolPtrLin (hhashesEq.mono (by omega))⟩
    · exact ⟨hopAdd.mono (by omega), hnumOrU64Tag.mono (by omega), haddHash.mono (by omega)⟩
    · exact ⟨hopSub.mono (by omega), hnumOrU64Tag.mono (by omega), hsubHash.mono (by omega)⟩
    · exact ⟨hopMul.mono (by omega), hnumOrU64Tag.mono (by omega), hmulHash.mono (by omega)⟩
    · exact ⟨hopDiv.mono (by omega), hnumOrU64Tag.mono (by omega), hdivHash.mono (by omega)⟩
    · exact ⟨hopMod.mono (by omega), trivial, hu64QR.2.mono (by omega)⟩
    · exact ⟨hopLt.mono (by omega), allWires_boolPtrLin (by simpa using hsubRes.2.mono (by omega))⟩
    · exact ⟨hopLe.mono (by omega), allWires_boolPtrLin (hsubRes.2.mono (by omega))⟩
    · exact ⟨hopGt.mono (by omega), allWires_boolPtrLin (by simpa using hsubRes.2.mono (by omega))⟩
    · exact ⟨hopGe.mono (by omega), allWires_boolPtrLin (hsubRes.2.mono (by omega))⟩))
    fun m56 resVal h56 hresVal => ?_
  exact ⟨by simp, by simpa [Q] using ⟨⟨hresVal.1, hresVal.2⟩, hisOk.mono h56⟩⟩

theorem stepOp2Ptr_verified :
    (stepOp2PtrSpec (H := H)).Verified
      (fun inp => stepOp2 (H := H) inp.1 inp.2.1 inp.2.2.1 inp.2.2.2) :=
  ⟨stepOp2Ptr_implements, stepOp2_causal⟩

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
