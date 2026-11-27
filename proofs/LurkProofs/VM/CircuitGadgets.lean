module

public import Lurk.VM.CircuitGadgets
public import LurkProofs.Field
public import LurkProofs.Compiler
public import LurkProofs.Tactics
public import LurkProofs.Gadgets.Basic
public import LurkProofs.Gadgets.Bool
public import LurkProofs.Gadgets.Bits
public import LurkProofs.Gadgets.Mux
public import LurkProofs.Gadgets.Poseidon
public import LurkProofs.Gadgets.NovaAugmented
public import LurkProofs.Causality.Basic
public import LurkProofs.Causality.Bool
public import LurkProofs.Causality.Bits
public import LurkProofs.Causality.Mux
public import LurkProofs.Causality.Poseidon

/-!
# Single-Pass 4-Mode Verification of Pointer-VM Circuit Gadgets (`Lurk.VM.CircuitGadgets`)

Proves `Spec.RelocVerified` (and 1-line `.verified`, `.implements`, `.sound`, `.complete`,
`.causal` projections) in a single `Std.WP` + `vcgen` pass (`D85`) for every gadget in
`Lurk/VM/CircuitGadgets.lean`:

1. **Compacted width-5 Poseidon hashes**: `poseidonHashPtrsCompact`, `poseidonCommHashCompact`.
2. **Conditional advice-backed openings**: `condUnconsPair`, `condUnconsHash`, `condOpenComm`.
3. **Zero-gated `U64` arithmetic & truncation**: `u64Add`, `u64SubLt`, `u64Mul`, `u64DivRem`,
   `u64Truncate`.
4. **Pooled Poseidon & `U64` gadgets (`D72`)**: `condUnconsOrHash`, `condOp1Poseidon`,
   `condOp2Poseidon`, `u64ArithPool`.
5. **Conditional value well-formedness (`AUD-26`)**: `condAssertValTag`, `condAssertNilCanon`,
   `condU64HashGate`.
-/

set_option experimental.vcgen true

@[expose] public section

namespace LurkProofs.VM

open Lurk Lurk.VM
open scoped Std.WP

/-! ## Native Commitment Hash Definition -/

/-- Native width-5 Poseidon commitment hash of `(secret, payload)` using `DomainTag.lurkCommTag`
in capacity lane 0, `[secret, payload.tag, payload.hash, 0]` in rate lanes 1..4, and returning
lane 1. -/
def poseidonCommHash {F : Type} [PrimeField F] (params : PoseidonParams F 5)
    (secret : F) (payload : Ptr F) : F :=
  (poseidonPerm params #v[((DomainTag.lurkCommTag : Nat) : F), secret, payload.tag, payload.hash, 0])[1]

/-! ## Bit, Arithmetic & `Lin.wfBelow` Helpers -/

section Helpers

variable {F : Type} [FieldModel F]

private theorem vector_getElem_take_eq {α : Type} {k n : Nat} (v : Vector α n)
    (i : Nat) (hi : i < min k n) :
    (v.take k)[i] = v[i]'(Nat.lt_of_lt_of_le hi (Nat.min_le_right k n)) := by
  cases v; simp [Vector.take_eq_extract, Vector.extract]

private theorem vector_map_take {α β : Type} {k n : Nat} (f : α → β) (v : Vector α n) :
    (v.take k).map f = (v.map f).take k := by
  ext i hi
  rw [Vector.getElem_map, vector_getElem_take_eq, vector_getElem_take_eq, Vector.getElem_map]

private theorem vector_getElem_fin_take {α : Type} {k n : Nat} (v : Vector α n)
    (i : Fin (min k n)) :
    (v.take k)[i] = v[(⟨i.val, Nat.lt_of_lt_of_le i.isLt (Nat.min_le_right k n)⟩ : Fin n)] :=
  vector_getElem_take_eq v i.val i.isLt

omit [FieldModel F] in
private theorem vector_take_wfBelow {k n : Nat} {b : Bool} {m : Nat} {v : Vector (Lin F) n}
    (hv : AllWires.all (T := Vec n) (Lin.wfBelow b m) v) :
    AllWires.all (T := Vec (min k n)) (Lin.wfBelow b m) (v.take k) := by
  intro i hi
  rw [vector_getElem_take_eq]
  exact hv i (Nat.lt_of_lt_of_le hi (Nat.min_le_right k n))

private theorem vector_getD_wfBelow {n : Nat} {b : Bool} {m : Nat} (v : Vector (Lin F) n)
    (hv : AllWires.all (T := Vec n) (Lin.wfBelow b m) v) (i : Nat) :
    (v.getD i 0).wfBelow b m := by
  by_cases hi : i < n
  · simp only [Vector.getD, Array.getD, Vector.size_toArray, hi, ↓reduceDIte]
    exact hv i hi
  · simp only [Vector.getD, Array.getD, Vector.size_toArray, hi, ↓reduceDIte, Lin.wfBelow_zero]

private theorem bitsToNat_take {k n : Nat} (hk : k ≤ n) (x : Nat) (bits : Vector F n)
    (hbits : ∀ i : Fin n, bits[i] = if x.testBit i.val then 1 else 0) :
    bitsToNat (bits.take k) = x % 2 ^ k := by
  have htake : ∀ i (hi : i < min k n),
      (bits.take k)[i] = if x.testBit i then 1 else 0 := by
    intro i hi
    rw [vector_getElem_take_eq bits i hi]
    exact hbits ⟨i, Nat.lt_of_lt_of_le hi (Nat.min_le_right k n)⟩
  simpa [bitsToNat, Nat.min_eq_left hk] using
    bitsPrefixNat_of_testBit x (bits.take k) htake (min k n) (Nat.le_refl _)

private theorem diff_pow2_toNat (k : Nat) (hk : 2 ^ (k + 1) ≤ FieldModel.modulus F)
    {x y : F} (hx : FieldModel.toNat x < 2 ^ k) (hy : FieldModel.toNat y < 2 ^ k) :
    FieldModel.toNat (x + pow2 k - y) = FieldModel.toNat x + 2 ^ k - FieldModel.toNat y ∧
    FieldModel.toNat x + 2 ^ k - FieldModel.toNat y < 2 ^ (k + 1) := by
  set D := FieldModel.toNat x + 2 ^ k - FieldModel.toNat y
  have hD_lt : D < 2 ^ (k + 1) := by rw [Nat.pow_succ]; omega
  have hD_add : D + FieldModel.toNat y = FieldModel.toNat x + 2 ^ k := by omega
  have hcast : ((D : Nat) : F) = x + pow2 k - y := by
    have h1 : ((D + FieldModel.toNat y : Nat) : F) = ((FieldModel.toNat x + 2 ^ k : Nat) : F) :=
      congrArg (Nat.cast (R := F)) hD_add
    simp only [Nat.cast_add, FieldModel.cast_toNat] at h1
    change ((D : Nat) : F) + y = x + pow2 k at h1
    linear_combination h1
  exact ⟨by rw [← hcast, FieldModel.toNat_natCast_of_lt (Nat.lt_of_lt_of_le hD_lt hk)], hD_lt⟩

private theorem testBit_top_of_diff (k : Nat) {a b : Nat} (ha : a < 2 ^ k) (hb : b < 2 ^ k) :
    (a + 2 ^ k - b).testBit k = decide (b ≤ a) := by
  rw [Nat.testBit_eq_decide_div_mod_eq]
  have hpos : 0 < 2 ^ k := Nat.two_pow_pos k
  set D := a + 2 ^ k - b
  by_cases hle : b ≤ a
  · have h1 : 1 ≤ D / 2 ^ k := (Nat.le_div_iff_mul_le hpos).mpr (by omega)
    have h2 : D / 2 ^ k < 2 := (Nat.div_lt_iff_lt_mul hpos).mpr (by omega)
    have hdiv1 : D / 2 ^ k = 1 := by omega
    simp [hle, hdiv1]
  · simp [hle, Nat.div_eq_of_lt (by omega : D < 2 ^ k)]

private theorem two_pow_64_le_129 : (2 : Nat) ^ 64 ≤ 2 ^ 129 :=
  Nat.pow_le_pow_right (by omega) (by omega)

private theorem lin_varPred_noPub {F' : Type} :
    ∀ (l : Lin F'),
      l.noPub ↔ Lin.varPred (fun v => match v with | .pub _ => False | .aux _ => True) l
  | .const _ => Iff.rfl
  | .var (.pub _) => Iff.rfl
  | .var (.aux _) => Iff.rfl
  | .add a b => by
    simp only [Lin.noPub, Lin.varPred, lin_varPred_noPub a, lin_varPred_noPub b]
  | .sub a b => by
    simp only [Lin.noPub, Lin.varPred, lin_varPred_noPub a, lin_varPred_noPub b]
  | .neg a => lin_varPred_noPub a
  | .scale _ a => lin_varPred_noPub a

/-- `Lin.noPub` preserved under `Lin.compact` (via Wave 1 `Lin.varPred_compact`). -/
theorem lin_noPub_compact {F' : Type} [PrimeField F'] {l : Lin F'} (h : l.noPub) :
    l.compact.noPub :=
  (lin_varPred_noPub l.compact).mpr
    (Lin.varPred_compact (P := fun v => match v with | .pub _ => False | .aux _ => True)
      ((lin_varPred_noPub l).mp h))

/-- `Lin.wfBelow` preserved under `Lin.compact`. -/
theorem lin_wfBelow_compact {F' : Type} [PrimeField F'] {b : Bool} {n : Nat} {l : Lin F'}
    (h : l.wfBelow b n) : l.compact.wfBelow b n := by
  cases b with
  | false => exact ⟨trivial, Lin.auxBelow_compact n h.2⟩
  | true => exact ⟨lin_noPub_compact h.1, Lin.auxBelow_compact n h.2⟩

/-- `Lin.wfBelow` preserved under `Lin.sum`. -/
theorem lin_wfBelow_sum {F' : Type} [Zero F'] {b : Bool} {n : Nat} {xs : List (Lin F')}
    (h : ∀ x ∈ xs, x.wfBelow b n) : (Lin.sum xs).wfBelow b n := by
  induction xs with
  | nil => simp [Lin.sum]
  | cons x xs ih =>
    simp only [Lin.sum, Lin.wfBelow_add]
    exact ⟨h x (List.mem_cons_self ..), ih fun y hy => h y (List.mem_cons_of_mem x hy)⟩

omit [FieldModel F] in
theorem vec5_wfBelow {b : Bool} {n : Nat} {x0 x1 x2 x3 x4 : Lin F}
    (h0 : x0.wfBelow b n) (h1 : x1.wfBelow b n) (h2 : x2.wfBelow b n)
    (h3 : x3.wfBelow b n) (h4 : x4.wfBelow b n) :
    AllWires.all (T := Vec 5) (Lin.wfBelow b n) #v[x0, x1, x2, x3, x4] := by
  intro i hi
  match i with
  | 0 => exact h0
  | 1 => exact h1
  | 2 => exact h2
  | 3 => exact h3
  | 4 => exact h4

@[simp, grind =] theorem vector_map_vec5 {α β : Type} (f : α → β) (x0 x1 x2 x3 x4 : α) :
    Vector.map f #v[x0, x1, x2, x3, x4] = #v[f x0, f x1, f x2, f x3, f x4] := by
  ext i hi
  rw [Vector.getElem_map]
  match i with
  | 0 | 1 | 2 | 3 | 4 => rfl

theorem genWf_eval_eq_false {F' : Type} [PrimeField F'] {k : Nat} {l : Lin F'}
    (hl : l.wfBelow false k) {e₁ e₂ : Env F'} (hagree : Env.AgreeBelow k e₁ e₂) :
    l.eval e₁ = l.eval e₂ :=
  GenCausal.of_lin (H := Unit) hl.2 () e₁ e₂ hagree

theorem genWf_eval_eq_true {F' : Type} [PrimeField F'] {k : Nat} {l : Lin F'}
    (hl : l.wfBelow true k) {e₁ e₂ : Env F'} (hagree : Reloc.AgreeAuxBelow k e₁ e₂) :
    l.eval e₁ = l.eval e₂ :=
  Reloc.lin_eval_eq_of_agreeAuxBelow hagree hl.1 hl.2

end Helpers

private theorem wfBelow_mono' {F : Type} [FieldModel F] {b : Bool} {n m : Nat} {l : Lin F}
    (hl : Lin.wfBelow b n l) (hnm : n ≤ m) : Lin.wfBelow b m l :=
  Lin.wfBelow_mono hnm hl

private theorem wfBelow_vec_elem {F : Type} [FieldModel F] {b : Bool} {n m k i : Nat}
    {v : Vector (Lin F) k} {hi : i < k}
    (hv : ∀ j (hj : j < k), Lin.wfBelow b n v[j]) (hnm : n ≤ m) :
    Lin.wfBelow b m v[i] :=
  Lin.wfBelow_mono hnm (hv i hi)

private theorem noPub_of_wfBelow {F : Type} [FieldModel F] {n : Nat} {l : Lin F}
    (hl : Lin.wfBelow true n l) : l.noPub := hl.1

private theorem noPub_vec_elem {F : Type} [FieldModel F] {n k i : Nat}
    {v : Vector (Lin F) k} {hi : i < k}
    (hv : ∀ j (hj : j < k), Lin.wfBelow true n v[j]) : v[i].noPub := (hv i hi).1

local macro "solve_wfBelow_atom" : tactic =>
  `(tactic|
    (try simp only [Lin.wfBelow_const, Lin.wfBelow_one, Lin.wfBelow_zero, Lin.wfBelow_add,
      Lin.wfBelow_sub, Lin.wfBelow_scale, Lin.noPub_const, Lin.noPub_one, Lin.noPub_zero,
      Lin.noPub_add, Lin.noPub_sub, Lin.noPub_scale, true_and, and_true]) <;>
    (repeat (first
      | exact trivial
      | (change Lin.wfBelow _ _ _
         first
         | (apply wfBelow_vec_elem; assumption; omega)
         | (apply wfBelow_mono'; assumption; omega))
      | (change Lin.noPub _
         first
         | (apply noPub_vec_elem; assumption)
         | (apply noPub_of_wfBelow; assumption))
      | apply And.intro)) <;> done)

local macro "solve_genWf" : tactic =>
  `(tactic| intro _h _e₁ _e₂ _hagree <;> dsimp only <;>
    (repeat (first
      | rw [genWf_eval_eq_false (by first | solve_wfBelow_atom | grind (splits := 0)) _hagree]
      | rw [genWf_eval_eq_true (by first | solve_wfBelow_atom | grind (splits := 0)) _hagree])) <;> rfl)

local macro "solve_wfBelow" : tactic =>
  `(tactic| (try dsimp only at *) <;>
    (repeat (first | apply And.intro)) <;>
    all_goals (change Lin.wfBelow _ _ _ <;> solve_wfBelow_atom))

/-! ## Local `@[spec]` Wrapper for `fromBits` -/

section FromBitsSpec

variable {F H : Type} [FieldModel F]

@[spec] theorem fromBits_spec {k : Nat} (bits : Vector (Lin F) k)
    (post : Lin F → CMode F H → Nat → Prop) (eposts : Std.WP.EStackEnd) :
    Std.WP.Triple (fromBits (H := H) bits)
      (fun mode n =>
        (match mode with
          | .sound env => (fromBitsSpec (F := F) (H := H) k).pre (evalShape (In := Vec k) env bits)
          | .complete h env =>
              (fromBitsSpec (F := F) (H := H) k).pre (evalShape (In := Vec k) env bits) ∧
              (fromBitsSpec (F := F) (H := H) k).advice h (evalShape (In := Vec k) env bits)
          | .causal b => AllWires.all (T := Vec k) (Lin.wfBelow b n) bits) ∧
        ∀ out m, n ≤ m →
          (match mode with
            | .sound env | .complete _ env =>
                (fromBitsSpec (F := F) (H := H) k).post (evalShape (In := Vec k) env bits)
                  (out.eval env)
            | .causal b => out.wfBelow b m) →
          post out mode m)
      post eposts :=
  (fromBits_relocVerified k).spec bits post eposts

end FromBitsSpec

/-! ## Compacted Poseidon Hash Gadgets (Single-Pass `RelocVerified`) -/

section PoseidonProofs

variable {F H : Type} [FieldModel F]

/-- Specification of `poseidonHashPtrsCompact`: exact agreement with native `poseidonHashPtrs`. -/
def poseidonHashPtrsCompactSpec (params : PoseidonParams F 5) :
    Spec F H (Both Ptr Ptr) Single where
  post ab out := out = poseidonHashPtrs params ab.1 ab.2

theorem poseidonHashPtrsCompact_relocVerified (params : PoseidonParams F 5) :
    (poseidonHashPtrsCompactSpec (F := F) (H := H) params).RelocVerified
      (fun ab => poseidonHashPtrsCompact (H := H) params ab.1 ab.2) := by
  apply cwp_to_relocVerified
  intro ⟨a, b⟩
  unfold poseidonHashPtrsCompact
  sym =>
    vcgen
    all_goals tactic =>
      split_cmode
      all_goals
        first
        | (apply vec5_wfBelow <;> grind)
        | grind
        | (simp only [poseidonHashPtrsCompactSpec, poseidonHashPtrs, poseidonHash4] at *
           have hout1 := congrArg (fun vec : Vector F 5 => vec[1]) ‹_ = poseidonPerm params _›
           simp only [Vector.getElem_map] at hout1
           grind)

@[spec] theorem poseidonHashPtrsCompact_spec (params : PoseidonParams F 5)
    (a b : Ptr (Lin F))
    (post : Lin F → CMode F H → Nat → Prop) (eposts : Std.WP.EStackEnd) :
    Std.WP.Triple (poseidonHashPtrsCompact (H := H) params a b)
      (fun mode n =>
        (match mode with
          | .sound _ => True
          | .complete _ _ => True ∧ True
          | .causal b' =>
              AllWires.all (T := Ptr) (Lin.wfBelow b' n) a ∧
              AllWires.all (T := Ptr) (Lin.wfBelow b' n) b) ∧
        ∀ out m, n ≤ m →
          (match mode with
            | .sound env | .complete _ env =>
                out.eval env =
                  poseidonHashPtrs params (evalShape (In := Ptr) env a) (evalShape (In := Ptr) env b)
            | .causal b' => out.wfBelow b' m) →
          post out mode m)
      post eposts :=
  (poseidonHashPtrsCompact_relocVerified params).spec (a, b) post eposts

theorem poseidonHashPtrsCompact_verified (params : PoseidonParams F 5) :
    (poseidonHashPtrsCompactSpec (F := F) (H := H) params).Verified
      (fun ab => poseidonHashPtrsCompact (H := H) params ab.1 ab.2) :=
  (poseidonHashPtrsCompact_relocVerified params).verified

theorem poseidonHashPtrsCompact_implements (params : PoseidonParams F 5) :
    (poseidonHashPtrsCompactSpec (F := F) (H := H) params).Implements
      (fun ab => poseidonHashPtrsCompact (H := H) params ab.1 ab.2) :=
  (poseidonHashPtrsCompact_relocVerified params).implements

theorem poseidonHashPtrsCompact_sound (params : PoseidonParams F 5) :
    (poseidonHashPtrsCompactSpec (F := F) (H := H) params).Sound
      (fun ab => poseidonHashPtrsCompact (H := H) params ab.1 ab.2) :=
  (poseidonHashPtrsCompact_relocVerified params).sound

theorem poseidonHashPtrsCompact_complete (params : PoseidonParams F 5) :
    (poseidonHashPtrsCompactSpec (F := F) (H := H) params).Complete
      (fun ab => poseidonHashPtrsCompact (H := H) params ab.1 ab.2) :=
  (poseidonHashPtrsCompact_relocVerified params).complete

theorem poseidonHashPtrsCompact_causal (params : PoseidonParams F 5) :
    GadgetCausal (F := F) (H := H) (In := Both Ptr Ptr) (Out := Single)
      (fun ab => poseidonHashPtrsCompact (H := H) params ab.1 ab.2) :=
  (poseidonHashPtrsCompact_relocVerified params).causal

/-- Specification of `poseidonCommHashCompact`: exact agreement with native `poseidonCommHash`. -/
def poseidonCommHashCompactSpec (params : PoseidonParams F 5) :
    Spec F H (Both Single Ptr) Single where
  post sp out := out = poseidonCommHash params sp.1 sp.2

theorem poseidonCommHashCompact_relocVerified (params : PoseidonParams F 5) :
    (poseidonCommHashCompactSpec (F := F) (H := H) params).RelocVerified
      (fun sp => poseidonCommHashCompact (H := H) params sp.1 sp.2) := by
  apply cwp_to_relocVerified
  intro ⟨secret, payload⟩
  unfold poseidonCommHashCompact
  sym =>
    vcgen
    all_goals tactic =>
      split_cmode
      all_goals
        first
        | (apply vec5_wfBelow <;> grind)
        | grind
        | (simp only [poseidonCommHashCompactSpec, poseidonCommHash] at *
           have hout1 := congrArg (fun vec : Vector F 5 => vec[1]) ‹_ = poseidonPerm params _›
           simp only [Vector.getElem_map] at hout1
           grind)

@[spec] theorem poseidonCommHashCompact_spec (params : PoseidonParams F 5)
    (secret : Lin F) (payload : Ptr (Lin F))
    (post : Lin F → CMode F H → Nat → Prop) (eposts : Std.WP.EStackEnd) :
    Std.WP.Triple (poseidonCommHashCompact (H := H) params secret payload)
      (fun mode n =>
        (match mode with
          | .sound _ => True
          | .complete _ _ => True ∧ True
          | .causal b' =>
              secret.wfBelow b' n ∧ AllWires.all (T := Ptr) (Lin.wfBelow b' n) payload) ∧
        ∀ out m, n ≤ m →
          (match mode with
            | .sound env | .complete _ env =>
                out.eval env =
                  poseidonCommHash params (secret.eval env) (evalShape (In := Ptr) env payload)
            | .causal b' => out.wfBelow b' m) →
          post out mode m)
      post eposts :=
  (poseidonCommHashCompact_relocVerified params).spec (secret, payload) post eposts

theorem poseidonCommHashCompact_verified (params : PoseidonParams F 5) :
    (poseidonCommHashCompactSpec (F := F) (H := H) params).Verified
      (fun sp => poseidonCommHashCompact (H := H) params sp.1 sp.2) :=
  (poseidonCommHashCompact_relocVerified params).verified

theorem poseidonCommHashCompact_implements (params : PoseidonParams F 5) :
    (poseidonCommHashCompactSpec (F := F) (H := H) params).Implements
      (fun sp => poseidonCommHashCompact (H := H) params sp.1 sp.2) :=
  (poseidonCommHashCompact_relocVerified params).implements

theorem poseidonCommHashCompact_sound (params : PoseidonParams F 5) :
    (poseidonCommHashCompactSpec (F := F) (H := H) params).Sound
      (fun sp => poseidonCommHashCompact (H := H) params sp.1 sp.2) :=
  (poseidonCommHashCompact_relocVerified params).sound

theorem poseidonCommHashCompact_complete (params : PoseidonParams F 5) :
    (poseidonCommHashCompactSpec (F := F) (H := H) params).Complete
      (fun sp => poseidonCommHashCompact (H := H) params sp.1 sp.2) :=
  (poseidonCommHashCompact_relocVerified params).complete

theorem poseidonCommHashCompact_causal (params : PoseidonParams F 5) :
    GadgetCausal (F := F) (H := H) (In := Both Single Ptr) (Out := Single)
      (fun sp => poseidonCommHashCompact (H := H) params sp.1 sp.2) :=
  (poseidonCommHashCompact_relocVerified params).causal

end PoseidonProofs

/-! ## Conditional Advice-Backed Opening Gadgets (Single-Pass `RelocVerified`) -/

section CondOpenProofs

variable {F H : Type} [FieldModel F]

/-- Specification of `condUnconsPair`. -/
def condUnconsPairSpec {UserH : Type} [HasConsPreimage UserH F] (proj : H → UserH)
    (params : PoseidonParams F 5) (expectedTag : F) :
    Spec F H (Both Single Ptr) (Both Ptr Ptr) where
  advice h ap :=
    ap.1 = 0 ∨
    (ap.1 = 1 ∧ ap.2.tag = expectedTag ∧
      ∃ a b, HasConsPreimage.consPreimage (proj h) ap.2.hash = some (a, b) ∧
        poseidonHashPtrs params a b = ap.2.hash)
  post ap out :=
    ap.1 = 1 → ap.2.tag = expectedTag ∧ poseidonHashPtrs params out.1 out.2 = ap.2.hash

theorem condUnconsPair_relocVerified {UserH : Type} [HasConsPreimage UserH F] (proj : H → UserH)
    (params : PoseidonParams F 5) (expectedTag : F) :
    (condUnconsPairSpec (F := F) (H := H) proj params expectedTag).RelocVerified
      (fun ap => condUnconsPair (H := H) proj params ap.1 expectedTag ap.2) := by
  apply cwp_to_relocVerified
  intro ⟨active, p⟩
  unfold condUnconsPair
  sym =>
    vcgen
    all_goals tactic =>
      split_cmode
      all_goals
        try simp only [condUnconsPairSpec, true_and, and_true] at *
        first
        | done
        | solve_genWf
        | grind
        | (intro hne
           obtain ⟨hGen, _⟩ := ‹(∀ i (hi : i < 4), _) ∧ _›
           rcases ‹_ ∨ _› with h0 | ⟨h1, htag, a0, b0, hpre, hhash⟩
           · exact absurd h0 hne
           · cases a0; cases b0
             have h0' := hGen 0 (by omega)
             have h1' := hGen 1 (by omega)
             have h2' := hGen 2 (by omega)
             have h3' := hGen 3 (by omega)
             simp only [h1, hpre, ↓reduceIte, Vector.getElem_mk, List.getElem_toArray,
               List.getElem_cons_zero, List.getElem_cons_succ] at h0' h1' h2' h3'
             dsimp only [a, b, evalShape_ptr] at *
             grind)

theorem condUnconsPair_verified {UserH : Type} [HasConsPreimage UserH F] (proj : H → UserH)
    (params : PoseidonParams F 5) (expectedTag : F) :
    (condUnconsPairSpec (F := F) (H := H) proj params expectedTag).Verified
      (fun ap => condUnconsPair (H := H) proj params ap.1 expectedTag ap.2) :=
  (condUnconsPair_relocVerified proj params expectedTag).verified

theorem condUnconsPair_implements {UserH : Type} [HasConsPreimage UserH F] (proj : H → UserH)
    (params : PoseidonParams F 5) (expectedTag : F) :
    (condUnconsPairSpec (F := F) (H := H) proj params expectedTag).Implements
      (fun ap => condUnconsPair (H := H) proj params ap.1 expectedTag ap.2) :=
  (condUnconsPair_relocVerified proj params expectedTag).implements

theorem condUnconsPair_sound {UserH : Type} [HasConsPreimage UserH F] (proj : H → UserH)
    (params : PoseidonParams F 5) (expectedTag : F) :
    (condUnconsPairSpec (F := F) (H := H) proj params expectedTag).Sound
      (fun ap => condUnconsPair (H := H) proj params ap.1 expectedTag ap.2) :=
  (condUnconsPair_relocVerified proj params expectedTag).sound

theorem condUnconsPair_complete {UserH : Type} [HasConsPreimage UserH F] (proj : H → UserH)
    (params : PoseidonParams F 5) (expectedTag : F) :
    (condUnconsPairSpec (F := F) (H := H) proj params expectedTag).Complete
      (fun ap => condUnconsPair (H := H) proj params ap.1 expectedTag ap.2) :=
  (condUnconsPair_relocVerified proj params expectedTag).complete

theorem condUnconsPair_causal {UserH : Type} [HasConsPreimage UserH F] (proj : H → UserH)
    (params : PoseidonParams F 5) (expectedTag : F) :
    GadgetCausal (F := F) (H := H) (In := Both Single Ptr) (Out := Both Ptr Ptr)
      (fun ap => condUnconsPair (H := H) proj params ap.1 expectedTag ap.2) :=
  (condUnconsPair_relocVerified proj params expectedTag).causal

theorem condUnconsPair_honest_output {UserH : Type} [HasConsPreimage UserH F] (proj : H → UserH)
    (params : PoseidonParams F 5) (expectedTag : F) (n : Nat) (h : H) (env : Env F)
    (active : Lin F) (p : Ptr (Lin F)) (a b : Ptr F)
    (hact : active.eval env = 1)
    (hpre : HasConsPreimage.consPreimage (proj h) (p.hash.eval env) = some (a, b))
    (hh : Honest h env n ((condUnconsPair (H := H) proj params active expectedTag p).ops n)) :
    evalShape (In := Both Ptr Ptr) env
      ((condUnconsPair (H := H) proj params active expectedTag p).output n) = (a, b) := by
  circuit_simp [condUnconsPair] at hh ⊢
  obtain ⟨hgen, _, _, _⟩ := hh
  have h0' : env.aux n = a.tag := by simpa [hact, hpre] using hgen 0 (by omega)
  have h1' : env.aux (n + 1) = a.hash := by simpa [hact, hpre] using hgen 1 (by omega)
  have h2' : env.aux (n + 2) = b.tag := by simpa [hact, hpre] using hgen 2 (by omega)
  have h3' : env.aux (n + 3) = b.hash := by simpa [hact, hpre] using hgen 3 (by omega)
  cases a; cases b; simp [evalShape_ptr, h0', h1', h2', h3']

/-- Specification of `condUnconsHash`. -/
def condUnconsHashSpec {UserH : Type} [HasConsPreimage UserH F] (proj : H → UserH)
    (params : PoseidonParams F 5) :
    Spec F H Pair (Both Ptr Ptr) where
  advice h ap :=
    ap.1 = 0 ∨
    (ap.1 = 1 ∧
      ∃ a b, HasConsPreimage.consPreimage (proj h) ap.2 = some (a, b) ∧
        poseidonHashPtrs params a b = ap.2)
  post ap out :=
    ap.1 = 1 → poseidonHashPtrs params out.1 out.2 = ap.2

theorem condUnconsHash_relocVerified {UserH : Type} [HasConsPreimage UserH F] (proj : H → UserH)
    (params : PoseidonParams F 5) :
    (condUnconsHashSpec (F := F) (H := H) proj params).RelocVerified
      (fun ap => condUnconsHash (H := H) proj params ap.1 ap.2) := by
  apply cwp_to_relocVerified
  intro ⟨active, pHash⟩
  unfold condUnconsHash
  sym =>
    vcgen
    all_goals tactic =>
      split_cmode
      all_goals
        try simp only [condUnconsHashSpec, true_and, and_true] at *
        first
        | done
        | solve_genWf
        | grind
        | (intro hne
           obtain ⟨hGen, _⟩ := ‹(∀ i (hi : i < 4), _) ∧ _›
           rcases ‹_ ∨ _› with h0 | ⟨h1, a0, b0, hpre, hhash⟩
           · exact absurd h0 hne
           · cases a0; cases b0
             have h0' := hGen 0 (by omega)
             have h1' := hGen 1 (by omega)
             have h2' := hGen 2 (by omega)
             have h3' := hGen 3 (by omega)
             simp only [h1, hpre, ↓reduceIte, Vector.getElem_mk, List.getElem_toArray,
               List.getElem_cons_zero, List.getElem_cons_succ] at h0' h1' h2' h3'
             dsimp only [a, b, evalShape_ptr] at *
             grind)

theorem condUnconsHash_verified {UserH : Type} [HasConsPreimage UserH F] (proj : H → UserH)
    (params : PoseidonParams F 5) :
    (condUnconsHashSpec (F := F) (H := H) proj params).Verified
      (fun ap => condUnconsHash (H := H) proj params ap.1 ap.2) :=
  (condUnconsHash_relocVerified proj params).verified

theorem condUnconsHash_implements {UserH : Type} [HasConsPreimage UserH F] (proj : H → UserH)
    (params : PoseidonParams F 5) :
    (condUnconsHashSpec (F := F) (H := H) proj params).Implements
      (fun ap => condUnconsHash (H := H) proj params ap.1 ap.2) :=
  (condUnconsHash_relocVerified proj params).implements

theorem condUnconsHash_sound {UserH : Type} [HasConsPreimage UserH F] (proj : H → UserH)
    (params : PoseidonParams F 5) :
    (condUnconsHashSpec (F := F) (H := H) proj params).Sound
      (fun ap => condUnconsHash (H := H) proj params ap.1 ap.2) :=
  (condUnconsHash_relocVerified proj params).sound

theorem condUnconsHash_complete {UserH : Type} [HasConsPreimage UserH F] (proj : H → UserH)
    (params : PoseidonParams F 5) :
    (condUnconsHashSpec (F := F) (H := H) proj params).Complete
      (fun ap => condUnconsHash (H := H) proj params ap.1 ap.2) :=
  (condUnconsHash_relocVerified proj params).complete

theorem condUnconsHash_causal {UserH : Type} [HasConsPreimage UserH F] (proj : H → UserH)
    (params : PoseidonParams F 5) :
    GadgetCausal (F := F) (H := H) (In := Pair) (Out := Both Ptr Ptr)
      (fun ap => condUnconsHash (H := H) proj params ap.1 ap.2) :=
  (condUnconsHash_relocVerified proj params).causal

theorem condUnconsHash_honest_output {UserH : Type} [HasConsPreimage UserH F] (proj : H → UserH)
    (params : PoseidonParams F 5) (n : Nat) (h : H) (env : Env F)
    (active pHash : Lin F) (a b : Ptr F)
    (hact : active.eval env = 1)
    (hpre : HasConsPreimage.consPreimage (proj h) (pHash.eval env) = some (a, b))
    (hh : Honest h env n ((condUnconsHash (H := H) proj params active pHash).ops n)) :
    evalShape (In := Both Ptr Ptr) env
      ((condUnconsHash (H := H) proj params active pHash).output n) = (a, b) := by
  circuit_simp [condUnconsHash] at hh ⊢
  obtain ⟨hgen, _, _⟩ := hh
  have h0' : env.aux n = a.tag := by simpa [hact, hpre] using hgen 0 (by omega)
  have h1' : env.aux (n + 1) = a.hash := by simpa [hact, hpre] using hgen 1 (by omega)
  have h2' : env.aux (n + 2) = b.tag := by simpa [hact, hpre] using hgen 2 (by omega)
  have h3' : env.aux (n + 3) = b.hash := by simpa [hact, hpre] using hgen 3 (by omega)
  cases a; cases b; simp [evalShape_ptr, h0', h1', h2', h3']

/-- Specification of `condOpenComm`. -/
def condOpenCommSpec {UserH : Type} [HasCommPreimage UserH F] (proj : H → UserH)
    (params : PoseidonParams F 5) :
    Spec F H Pair (Both Single Ptr) where
  advice h ad :=
    ad.1 = 0 ∨
    (ad.1 = 1 ∧
      ∃ secret payload, HasCommPreimage.commPreimage (proj h) ad.2 = some (secret, payload) ∧
        poseidonCommHash params secret payload = ad.2)
  post ad out :=
    ad.1 = 1 → poseidonCommHash params out.1 out.2 = ad.2

theorem condOpenComm_relocVerified {UserH : Type} [HasCommPreimage UserH F] (proj : H → UserH)
    (params : PoseidonParams F 5) :
    (condOpenCommSpec (F := F) (H := H) proj params).RelocVerified
      (fun ad => condOpenComm (H := H) proj params ad.1 ad.2) := by
  apply cwp_to_relocVerified
  intro ⟨active, digest⟩
  unfold condOpenComm
  sym =>
    vcgen
    all_goals tactic =>
      split_cmode
      all_goals
        try simp only [condOpenCommSpec, true_and, and_true] at *
        first
        | done
        | solve_genWf
        | grind
        | (intro hne
           obtain ⟨hGen, _⟩ := ‹(∀ i (hi : i < 3), _) ∧ _›
           rcases ‹_ ∨ _› with h0 | ⟨h1, sec0, pay0, hpre, hhash⟩
           · exact absurd h0 hne
           · cases pay0
             have h0' := hGen 0 (by omega)
             have h1' := hGen 1 (by omega)
             have h2' := hGen 2 (by omega)
             simp only [h1, hpre, ↓reduceIte, Vector.getElem_mk, List.getElem_toArray,
               List.getElem_cons_zero, List.getElem_cons_succ] at h0' h1' h2'
             dsimp only [payload, evalShape_ptr] at *
             grind)

theorem condOpenComm_verified {UserH : Type} [HasCommPreimage UserH F] (proj : H → UserH)
    (params : PoseidonParams F 5) :
    (condOpenCommSpec (F := F) (H := H) proj params).Verified
      (fun ad => condOpenComm (H := H) proj params ad.1 ad.2) :=
  (condOpenComm_relocVerified proj params).verified

theorem condOpenComm_implements {UserH : Type} [HasCommPreimage UserH F] (proj : H → UserH)
    (params : PoseidonParams F 5) :
    (condOpenCommSpec (F := F) (H := H) proj params).Implements
      (fun ad => condOpenComm (H := H) proj params ad.1 ad.2) :=
  (condOpenComm_relocVerified proj params).implements

theorem condOpenComm_sound {UserH : Type} [HasCommPreimage UserH F] (proj : H → UserH)
    (params : PoseidonParams F 5) :
    (condOpenCommSpec (F := F) (H := H) proj params).Sound
      (fun ad => condOpenComm (H := H) proj params ad.1 ad.2) :=
  (condOpenComm_relocVerified proj params).sound

theorem condOpenComm_complete {UserH : Type} [HasCommPreimage UserH F] (proj : H → UserH)
    (params : PoseidonParams F 5) :
    (condOpenCommSpec (F := F) (H := H) proj params).Complete
      (fun ad => condOpenComm (H := H) proj params ad.1 ad.2) :=
  (condOpenComm_relocVerified proj params).complete

theorem condOpenComm_causal {UserH : Type} [HasCommPreimage UserH F] (proj : H → UserH)
    (params : PoseidonParams F 5) :
    GadgetCausal (F := F) (H := H) (In := Pair) (Out := Both Single Ptr)
      (fun ad => condOpenComm (H := H) proj params ad.1 ad.2) :=
  (condOpenComm_relocVerified proj params).causal

theorem condOpenComm_honest_output {UserH : Type} [HasCommPreimage UserH F] (proj : H → UserH)
    (params : PoseidonParams F 5) (n : Nat) (h : H) (env : Env F)
    (active digest : Lin F) (secret : F) (payload : Ptr F)
    (hact : active.eval env = 1)
    (hpre : HasCommPreimage.commPreimage (proj h) (digest.eval env) = some (secret, payload))
    (hh : Honest h env n ((condOpenComm (H := H) proj params active digest).ops n)) :
    evalShape (In := Both Single Ptr) env
      ((condOpenComm (H := H) proj params active digest).output n) = (secret, payload) := by
  circuit_simp [condOpenComm] at hh ⊢
  obtain ⟨hgen, _, _⟩ := hh
  have h0' : env.aux n = secret := by simpa [hact, hpre] using hgen 0 (by omega)
  have h1' : env.aux (n + 1) = payload.tag := by simpa [hact, hpre] using hgen 1 (by omega)
  have h2' : env.aux (n + 2) = payload.hash := by simpa [hact, hpre] using hgen 2 (by omega)
  exact Prod.ext h0' (Ptr.ext h1' h2')

end CondOpenProofs

/-! ## Zero-Gated `U64` Arithmetic and Truncation Gadgets (Single-Pass `RelocVerified`) -/

section U64Proofs

variable {F H : Type} [FieldModel F]

/-- Specification of `u64Add`. -/
def u64AddSpec : Spec F H (Triple Single Single Single) Single where
  pre cab := IsBool cab.1 ∧
    (cab.1 = 1 → FieldModel.toNat cab.2.1 < 2 ^ 64 ∧ FieldModel.toNat cab.2.2 < 2 ^ 64)
  post cab out :=
    out = if cab.1 = 1 then
      (((FieldModel.toNat cab.2.1 + FieldModel.toNat cab.2.2) % 2 ^ 64 : Nat) : F)
    else 0

theorem u64Add_relocVerified (hmod : 2 ^ 65 ≤ FieldModel.modulus F) :
    (u64AddSpec (F := F) (H := H)).RelocVerified
      (fun cab => u64Add (H := H) cab.1 cab.2.1 cab.2.2) := by
  apply cwp_to_relocVerified
  intro ⟨active, a, b⟩
  unfold u64Add
  sym =>
    vcgen [(toBits_relocVerified_canonical 65 hmod).spec]
    all_goals tactic =>
      split_cmode
      all_goals
        try simp only [u64AddSpec, toBitsCanonicalSpec, fromBitsSpec, true_and, and_true] at *
        first
        | done
        | exact vector_take_wfBelow ‹_›
        | grind
        | (intro i
           have h := (‹(∀ i : Fin _, IsBool _) ∧ _ ∧ _ ∧ _›).1 ⟨i.val, by omega⟩
           simpa only [Fin.getElem_fin, Vector.getElem_map, vector_getElem_take_eq] using h)
        | (have hfb := ‹_ = ((bitsToNat _ : Nat) : F)›
           obtain ⟨hB, hImp⟩ := ‹IsBool (active.eval _) ∧ _›
           obtain ⟨_, _, _, hbitEq⟩ := ‹(∀ i : Fin 65, IsBool _) ∧ _ ∧ _ ∧ _›
           rw [hfb, vector_map_take, bitsToNat_take (by omega) _ _ hbitEq]
           rcases hB with h0 | h1
           · simp [*]
           · have ⟨ha, hb⟩ := hImp h1
             simp only [*, one_mul, ↓reduceIte, Lin.eval_add]
             rw [FieldModel.toNat_add_of_lt (Nat.lt_of_lt_of_le (by omega) hmod)])

theorem u64Add_verified (hmod : 2 ^ 65 ≤ FieldModel.modulus F) :
    (u64AddSpec (F := F) (H := H)).Verified (fun cab => u64Add (H := H) cab.1 cab.2.1 cab.2.2) :=
  (u64Add_relocVerified hmod).verified

theorem u64Add_implements (hmod : 2 ^ 65 ≤ FieldModel.modulus F) :
    (u64AddSpec (F := F) (H := H)).Implements (fun cab => u64Add (H := H) cab.1 cab.2.1 cab.2.2) :=
  (u64Add_relocVerified hmod).implements

theorem u64Add_sound (hmod : 2 ^ 65 ≤ FieldModel.modulus F) :
    (u64AddSpec (F := F) (H := H)).Sound (fun cab => u64Add (H := H) cab.1 cab.2.1 cab.2.2) :=
  (u64Add_relocVerified hmod).sound

theorem u64Add_complete (hmod : 2 ^ 65 ≤ FieldModel.modulus F) :
    (u64AddSpec (F := F) (H := H)).Complete (fun cab => u64Add (H := H) cab.1 cab.2.1 cab.2.2) :=
  (u64Add_relocVerified hmod).complete

theorem u64Add_causal (hmod : 2 ^ 65 ≤ FieldModel.modulus F) :
    GadgetCausal (F := F) (H := H) (In := Triple Single Single Single) (Out := Single)
      (fun cab => u64Add (H := H) cab.1 cab.2.1 cab.2.2) :=
  (u64Add_relocVerified hmod).causal

/-- Specification of `u64SubLt`. -/
def u64SubLtSpec : Spec F H (Triple Single Single Single) Pair where
  pre cab := IsBool cab.1 ∧
    (cab.1 = 1 → FieldModel.toNat cab.2.1 < 2 ^ 64 ∧ FieldModel.toNat cab.2.2 < 2 ^ 64)
  post cab out :=
    if cab.1 = 1 then
      out.1 = (((FieldModel.toNat cab.2.1 + 2 ^ 64 - FieldModel.toNat cab.2.2) % 2 ^ 64 : Nat) : F) ∧
      out.2 = (if FieldModel.toNat cab.2.2 ≤ FieldModel.toNat cab.2.1 then 1 else 0)
    else
      out = (0, 1)

theorem u64SubLt_relocVerified (hmod : 2 ^ 65 ≤ FieldModel.modulus F) :
    (u64SubLtSpec (F := F) (H := H)).RelocVerified
      (fun cab => u64SubLt (H := H) cab.1 cab.2.1 cab.2.2) := by
  apply cwp_to_relocVerified
  intro ⟨active, a, b⟩
  unfold u64SubLt
  sym =>
    vcgen [(toBits_relocVerified_canonical 65 hmod).spec]
    all_goals tactic =>
      split_cmode
      all_goals
        try simp only [u64SubLtSpec, toBitsCanonicalSpec, fromBitsSpec, true_and, and_true] at *
        first
        | done
        | exact vector_take_wfBelow ‹_›
        | grind
        | (intro i
           have h := (‹(∀ i : Fin _, IsBool _) ∧ _ ∧ _ ∧ _›).1 ⟨i.val, by omega⟩
           simpa only [Fin.getElem_fin, Vector.getElem_map, vector_getElem_take_eq] using h)
        | (obtain ⟨hB, hImp⟩ := ‹IsBool (active.eval _) ∧ _›
           simp only [Lin.eval_sub, Lin.eval_add, Lin.eval_const]
           rw [‹Lin.eval _ a' = _›, ‹Lin.eval _ b' = _›]
           rcases hB with h0 | h1
           · simp only [h0, zero_mul]
             have hdiff := diff_pow2_toNat (F := F) 64 hmod (x := 0) (y := 0) (by simp) (by simp)
             rw [hdiff.1]; exact hdiff.2
           · have ⟨ha, hb⟩ := hImp h1
             simp only [h1, one_mul]
             have hdiff := diff_pow2_toNat 64 hmod ha hb
             rw [hdiff.1]; exact hdiff.2)
        | (obtain ⟨hB, hImp⟩ := ‹IsBool (active.eval _) ∧ _›
           obtain ⟨_, _, _, hbitEq⟩ := ‹(∀ i : Fin 65, IsBool _) ∧ _ ∧ _ ∧ _›
           have hfb := ‹_ = ((bitsToNat _ : Nat) : F)›
           have htop := hbitEq ⟨64, by omega⟩
           simp only [Fin.getElem_fin, Vector.getElem_map] at htop
           rcases hB with h0 | h1
           · have h0d : FieldModel.toNat ((0 : F) + pow2 64 - 0) = 2 ^ 64 := by
               have := (diff_pow2_toNat (F := F) 64 hmod (x := 0) (y := 0) (by simp) (by simp)).1
               simpa using this
             rw [hfb, vector_map_take, bitsToNat_take (by omega) _ _ hbitEq]
             have ht64 : (2 ^ 64 : Nat).testBit 64 = true := by decide
             have ha' := ‹Lin.eval _ a' = _›
             have hb' := ‹Lin.eval _ b' = _›
             simp only [Lin.eval_sub, Lin.eval_add, Lin.eval_const, ha', hb', h0, zero_mul, h0d,
               ht64, ↓reduceIte] at htop
             simp only [Lin.eval_sub, Lin.eval_add, Lin.eval_const, *, zero_mul, zero_ne_one,
               ↓reduceIte, Nat.mod_self, Nat.cast_zero]
           · have ⟨ha, hb⟩ := hImp h1
             have hd := (diff_pow2_toNat (F := F) 64 hmod ha hb).1
             have ha' := ‹Lin.eval _ a' = _›
             have hb' := ‹Lin.eval _ b' = _›
             simp only [h1, ↓reduceIte]
             refine ⟨?_, ?_⟩
             · rw [hfb, vector_map_take, bitsToNat_take (by omega) _ _ hbitEq]
               simp only [Lin.eval_sub, Lin.eval_add, Lin.eval_const, *, one_mul]
             · simp only [Lin.eval_sub, Lin.eval_add, Lin.eval_const, ha', hb', h1, one_mul,
                 hd] at htop
               rw [htop, testBit_top_of_diff 64 ha hb]
               simp only [decide_eq_true_eq])

theorem u64SubLt_verified (hmod : 2 ^ 65 ≤ FieldModel.modulus F) :
    (u64SubLtSpec (F := F) (H := H)).Verified (fun cab => u64SubLt (H := H) cab.1 cab.2.1 cab.2.2) :=
  (u64SubLt_relocVerified hmod).verified

theorem u64SubLt_implements (hmod : 2 ^ 65 ≤ FieldModel.modulus F) :
    (u64SubLtSpec (F := F) (H := H)).Implements (fun cab => u64SubLt (H := H) cab.1 cab.2.1 cab.2.2) :=
  (u64SubLt_relocVerified hmod).implements

theorem u64SubLt_sound (hmod : 2 ^ 65 ≤ FieldModel.modulus F) :
    (u64SubLtSpec (F := F) (H := H)).Sound (fun cab => u64SubLt (H := H) cab.1 cab.2.1 cab.2.2) :=
  (u64SubLt_relocVerified hmod).sound

theorem u64SubLt_complete (hmod : 2 ^ 65 ≤ FieldModel.modulus F) :
    (u64SubLtSpec (F := F) (H := H)).Complete (fun cab => u64SubLt (H := H) cab.1 cab.2.1 cab.2.2) :=
  (u64SubLt_relocVerified hmod).complete

theorem u64SubLt_causal (hmod : 2 ^ 65 ≤ FieldModel.modulus F) :
    GadgetCausal (F := F) (H := H) (In := Triple Single Single Single) (Out := Pair)
      (fun cab => u64SubLt (H := H) cab.1 cab.2.1 cab.2.2) :=
  (u64SubLt_relocVerified hmod).causal

/-- Specification of `u64Mul`. -/
def u64MulSpec : Spec F H (Triple Single Single Single) Single where
  pre cab := IsBool cab.1 ∧
    (cab.1 = 1 → FieldModel.toNat cab.2.1 < 2 ^ 64 ∧ FieldModel.toNat cab.2.2 < 2 ^ 64)
  post cab out :=
    out = if cab.1 = 1 then
      (((FieldModel.toNat cab.2.1 * FieldModel.toNat cab.2.2) % 2 ^ 64 : Nat) : F)
    else 0

theorem u64Mul_relocVerified (hmod : 2 ^ 128 ≤ FieldModel.modulus F) :
    (u64MulSpec (F := F) (H := H)).RelocVerified
      (fun cab => u64Mul (H := H) cab.1 cab.2.1 cab.2.2) := by
  apply cwp_to_relocVerified
  intro ⟨active, a, b⟩
  unfold u64Mul
  sym =>
    vcgen [(toBits_relocVerified_canonical 128 hmod).spec]
    all_goals tactic =>
      split_cmode
      all_goals
        try simp only [u64MulSpec, toBitsCanonicalSpec, fromBitsSpec, true_and, and_true] at *
        first
        | done
        | exact vector_take_wfBelow ‹_›
        | grind
        | (intro i
           have h := (‹(∀ i : Fin _, IsBool _) ∧ _ ∧ _ ∧ _›).1 ⟨i.val, by omega⟩
           simpa only [Fin.getElem_fin, Vector.getElem_map, vector_getElem_take_eq] using h)
        | (obtain ⟨hB, hImp⟩ := ‹IsBool (active.eval _) ∧ _›
           rw [‹Lin.eval _ prod = _›, ‹Lin.eval _ a' = _›, ‹Lin.eval _ b' = _›]
           rcases hB with h0 | h1
           · simp [h0]
           · have ⟨ha, hb⟩ := hImp h1
             have hmul := Nat.mul_lt_mul_of_lt_of_lt ha hb
             rw [← Nat.pow_add] at hmul
             simp only [h1, one_mul]
             rw [FieldModel.toNat_mul_of_lt (Nat.lt_of_lt_of_le hmul hmod)]
             exact hmul)
        | (obtain ⟨hB, hImp⟩ := ‹IsBool (active.eval _) ∧ _›
           have hfb := ‹_ = ((bitsToNat _ : Nat) : F)›
           obtain ⟨_, _, _, hbitEq⟩ := ‹(∀ i : Fin 128, IsBool _) ∧ _ ∧ _ ∧ _›
           rw [hfb, vector_map_take, bitsToNat_take (by omega) _ _ hbitEq]
           rcases hB with h0 | h1
           · simp [*]
           · have ⟨ha, hb⟩ := hImp h1
             have hmul := Nat.mul_lt_mul_of_lt_of_lt ha hb
             rw [← Nat.pow_add] at hmul
             simp only [*, one_mul, ↓reduceIte]
             rw [FieldModel.toNat_mul_of_lt (Nat.lt_of_lt_of_le hmul hmod)])

theorem u64Mul_verified (hmod : 2 ^ 128 ≤ FieldModel.modulus F) :
    (u64MulSpec (F := F) (H := H)).Verified (fun cab => u64Mul (H := H) cab.1 cab.2.1 cab.2.2) :=
  (u64Mul_relocVerified hmod).verified

theorem u64Mul_implements (hmod : 2 ^ 128 ≤ FieldModel.modulus F) :
    (u64MulSpec (F := F) (H := H)).Implements (fun cab => u64Mul (H := H) cab.1 cab.2.1 cab.2.2) :=
  (u64Mul_relocVerified hmod).implements

theorem u64Mul_sound (hmod : 2 ^ 128 ≤ FieldModel.modulus F) :
    (u64MulSpec (F := F) (H := H)).Sound (fun cab => u64Mul (H := H) cab.1 cab.2.1 cab.2.2) :=
  (u64Mul_relocVerified hmod).sound

theorem u64Mul_complete (hmod : 2 ^ 128 ≤ FieldModel.modulus F) :
    (u64MulSpec (F := F) (H := H)).Complete (fun cab => u64Mul (H := H) cab.1 cab.2.1 cab.2.2) :=
  (u64Mul_relocVerified hmod).complete

theorem u64Mul_causal (hmod : 2 ^ 128 ≤ FieldModel.modulus F) :
    GadgetCausal (F := F) (H := H) (In := Triple Single Single Single) (Out := Single)
      (fun cab => u64Mul (H := H) cab.1 cab.2.1 cab.2.2) :=
  (u64Mul_relocVerified hmod).causal

/-- Specification of `u64DivRem`. -/
def u64DivRemSpec : Spec F H (Triple Single Single Single) Pair where
  pre cab := IsBool cab.1 ∧
    (cab.1 = 1 → FieldModel.toNat cab.2.1 < 2 ^ 64 ∧
      0 < FieldModel.toNat cab.2.2 ∧ FieldModel.toNat cab.2.2 < 2 ^ 64)
  post cab out :=
    if cab.1 = 1 then
      out.1 = (((FieldModel.toNat cab.2.1 / FieldModel.toNat cab.2.2 : Nat) : F)) ∧
      out.2 = (((FieldModel.toNat cab.2.1 % FieldModel.toNat cab.2.2 : Nat) : F))
    else
      out = (0, 0)

/-- Shared arithmetic uniqueness for Euclidean division modulo a prime `p ≥ 2^129`. -/
private theorem u64DivRem_arith_unique (hmod : 2 ^ 129 ≤ FieldModel.modulus F)
    {a b q r : F}
    (hbPos : 0 < FieldModel.toNat b) (hbLt : FieldModel.toNat b < 2 ^ 64)
    (hqLt : FieldModel.toNat q < 2 ^ 64) (hrLt : FieldModel.toNat r < 2 ^ 64)
    (hdiffLt : FieldModel.toNat (b - 1 - r) < 2 ^ 64)
    (heq : q * b + r = a) :
    q = (((FieldModel.toNat a / FieldModel.toNat b : Nat) : F)) ∧
    r = (((FieldModel.toNat a % FieldModel.toNat b : Nat) : F)) := by
  have hmod64 : 2 ^ 64 ≤ FieldModel.modulus F := Nat.le_trans two_pow_64_le_129 hmod
  have hrLtB : FieldModel.toNat r < FieldModel.toNat b := by
    by_contra hge
    have hle : FieldModel.toNat b ≤ FieldModel.toNat r := Nat.le_of_not_lt hge
    have hdiff_eq : b - 1 - r = (((FieldModel.modulus F + FieldModel.toNat b - 1 - FieldModel.toNat r : Nat) : F)) := by
      have hnat : (FieldModel.modulus F + FieldModel.toNat b - 1 - FieldModel.toNat r) + 1 + FieldModel.toNat r =
          FieldModel.modulus F + FieldModel.toNat b := by omega
      have hcast := congrArg (Nat.cast (R := F)) hnat
      have hmod0 : ((FieldModel.modulus F : Nat) : F) = 0 :=
        FieldModel.natCast_eq_zero_iff.mpr (Nat.dvd_refl _)
      simp only [Nat.cast_add, Nat.cast_one, FieldModel.cast_toNat, hmod0, zero_add] at hcast
      linear_combination -hcast
    have hvalLt : FieldModel.modulus F + FieldModel.toNat b - 1 - FieldModel.toNat r < FieldModel.modulus F := by omega
    rw [hdiff_eq, FieldModel.toNat_natCast_of_lt hvalLt] at hdiffLt
    omega
  have hqbLt : FieldModel.toNat q * FieldModel.toNat b < 2 ^ 128 := by
    simpa [← Nat.pow_add] using Nat.mul_lt_mul_of_lt_of_lt hqLt hbLt
  have hsumLt : FieldModel.toNat q * FieldModel.toNat b + FieldModel.toNat r < FieldModel.modulus F := by
    have : 2 ^ 128 + 2 ^ 64 ≤ 2 ^ 129 := by omega
    omega
  have hnatEq : FieldModel.toNat q * FieldModel.toNat b + FieldModel.toNat r = FieldModel.toNat a := by
    rw [← heq, FieldModel.toNat_add_of_lt (by rw [FieldModel.toNat_mul_of_lt (by omega)]; exact hsumLt),
      FieldModel.toNat_mul_of_lt (by omega)]
  have hqEq : FieldModel.toNat q = FieldModel.toNat a / FieldModel.toNat b := by
    rw [← hnatEq, Nat.add_comm, Nat.mul_comm, Nat.add_mul_div_left _ _ hbPos,
      Nat.div_eq_of_lt hrLtB, Nat.zero_add]
  have hrEq : FieldModel.toNat r = FieldModel.toNat a % FieldModel.toNat b := by
    rw [← hnatEq, Nat.add_comm, Nat.mul_comm, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hrLtB]
  exact ⟨by rw [← hqEq, FieldModel.cast_toNat], by rw [← hrEq, FieldModel.cast_toNat]⟩

private theorem divRem_diff_sub_eq {a b : F} (hbPos : 0 < FieldModel.toNat b) :
    b - 1 - (((FieldModel.toNat a % FieldModel.toNat b : Nat) : F)) =
      (((FieldModel.toNat b - 1 - FieldModel.toNat a % FieldModel.toNat b : Nat) : F)) := by
  have hlt : FieldModel.toNat a % FieldModel.toNat b < FieldModel.toNat b := Nat.mod_lt _ hbPos
  have hnat : (FieldModel.toNat b - 1 - FieldModel.toNat a % FieldModel.toNat b) +
      1 + FieldModel.toNat a % FieldModel.toNat b = FieldModel.toNat b := by omega
  have hcast := congrArg (Nat.cast (R := F)) hnat
  simp only [Nat.cast_add, Nat.cast_one, FieldModel.cast_toNat] at hcast
  linear_combination -hcast

private theorem divRem_mul_add_mod {a b : F} :
    (((FieldModel.toNat a / FieldModel.toNat b : Nat) : F)) * b +
      (((FieldModel.toNat a % FieldModel.toNat b : Nat) : F)) = a := by
  have hdiv := Nat.div_add_mod (FieldModel.toNat a) (FieldModel.toNat b)
  have hcast := congrArg (Nat.cast (R := F)) hdiv
  simp only [Nat.cast_add, Nat.cast_mul, FieldModel.cast_toNat] at hcast
  linear_combination hcast

private theorem u64_add_div_mod_cast {a b : F} :
    (((FieldModel.toNat a + FieldModel.toNat b) % 2 ^ 64 : Nat) : F) +
      pow2 64 * (((FieldModel.toNat a + FieldModel.toNat b) / 2 ^ 64 : Nat) : F) = a + b := by
  have hdm := Nat.div_add_mod (FieldModel.toNat a + FieldModel.toNat b) (2 ^ 64)
  have hcast := congrArg (Nat.cast (R := F)) hdm
  simp only [Nat.cast_add, Nat.cast_mul, FieldModel.cast_toNat] at hcast
  change _ + ((2 ^ 64 : Nat) : F) * _ = _
  linear_combination hcast

private theorem u64_sub_div_mod_cast {a b : F} (hb : FieldModel.toNat b < 2 ^ 64) :
    (((FieldModel.toNat a + 2 ^ 64 - FieldModel.toNat b) % 2 ^ 64 : Nat) : F) +
      pow2 64 * (((FieldModel.toNat a + 2 ^ 64 - FieldModel.toNat b) / 2 ^ 64 : Nat) : F) =
      a + pow2 64 - b := by
  set d := FieldModel.toNat a + 2 ^ 64 - FieldModel.toNat b
  have hdm := Nat.div_add_mod d (2 ^ 64)
  have hdadd : d + FieldModel.toNat b = FieldModel.toNat a + 2 ^ 64 := by omega
  have hcast1 := congrArg (Nat.cast (R := F)) hdm
  have hcast2 := congrArg (Nat.cast (R := F)) hdadd
  simp only [Nat.cast_add, Nat.cast_mul, FieldModel.cast_toNat] at hcast1 hcast2
  change _ + ((2 ^ 64 : Nat) : F) * _ = _ + ((2 ^ 64 : Nat) : F) - _
  linear_combination hcast1 + hcast2

private theorem u64_mul_div_mod_cast {a b : F} :
    (((FieldModel.toNat a * FieldModel.toNat b) % 2 ^ 64 : Nat) : F) +
      pow2 64 * (((FieldModel.toNat a * FieldModel.toNat b) / 2 ^ 64 : Nat) : F) = a * b := by
  have hdm := Nat.div_add_mod (FieldModel.toNat a * FieldModel.toNat b) (2 ^ 64)
  have hcast := congrArg (Nat.cast (R := F)) hdm
  simp only [Nat.cast_add, Nat.cast_mul, FieldModel.cast_toNat] at hcast
  change _ + ((2 ^ 64 : Nat) : F) * _ = _
  linear_combination hcast

theorem u64DivRem_relocVerified (hmod : 2 ^ 129 ≤ FieldModel.modulus F) :
    (u64DivRemSpec (F := F) (H := H)).RelocVerified
      (fun cab => u64DivRem (H := H) cab.1 cab.2.1 cab.2.2) := by
  have hmod64 : 2 ^ 64 ≤ FieldModel.modulus F := Nat.le_trans two_pow_64_le_129 hmod
  apply cwp_to_relocVerified
  intro ⟨active, a, b⟩
  unfold u64DivRem
  sym =>
    vcgen [(toBits_relocVerified_canonical 64 hmod64).spec]
    all_goals tactic =>
      split_cmode
      all_goals
        try dsimp only [q, r] at *
        try simp only [u64DivRemSpec, toBitsCanonicalSpec, FieldModel.primeField_modulus,
          FieldModel.primeField_toNat, decide_eq_true_eq, true_and, and_true] at *
        first
        | done
        | exact hmod
        | solve_genWf
        | (obtain ⟨_, _, _⟩ := ‹Lin.wfBelow _ _ active ∧ Lin.wfBelow _ _ a ∧ Lin.wfBelow _ _ b›
           solve_wfBelow_atom)
        | (exact (‹IsBool (active.eval _) ∧ _›).1)
        | (obtain ⟨hGen, _⟩ := ‹(∀ i (hi : i < 2), _) ∧ _›
           obtain ⟨hB, hImp⟩ := ‹IsBool (active.eval _) ∧ _›
           have haS := ‹Lin.eval _ aSafe = _›
           have hbS := ‹Lin.eval _ bSafe = _›
           have h0' := hGen 0 (by omega)
           have h1' := hGen 1 (by omega)
           rcases hB with h0 | h1
           · simp only [haS, hbS, h0, zero_mul, zero_ne_one, ↓reduceIte, FieldModel.toNat_zero,
               FieldModel.toNat_one, Nat.zero_div, Nat.zero_mod, Nat.cast_zero, Nat.one_ne_zero,
               Vector.getElem_mk, List.getElem_toArray, List.getElem_cons_zero,
               List.getElem_cons_succ, Lin.eval_one] at h0' h1'
             first
             | (rw [h0']; simp)
             | (rw [h1']; simp)
             | (simp only [Lin.eval_sub, Lin.eval_one, hbS, h0, zero_ne_one, ↓reduceIte, h1',
                  sub_self, FieldModel.toNat_zero]; exact Nat.two_pow_pos 64)
             | (have hqb := ‹Lin.eval _ qb = _›
                simp only [Lin.eval_add, hqb, haS, hbS, h0, zero_mul, zero_ne_one, ↓reduceIte,
                  h0', h1', add_zero])
           · have ⟨haLt, hbPos, hbLt⟩ := hImp h1
             have hbNe := Nat.ne_of_gt hbPos
             simp only [haS, hbS, h1, one_mul, ↓reduceIte, hbNe, Vector.getElem_mk,
               List.getElem_toArray, List.getElem_cons_zero, List.getElem_cons_succ] at h0' h1'
             have hqLt := fun d => Nat.lt_of_le_of_lt (Nat.div_le_self _ d) haLt
             have hrLt := fun m => Nat.lt_trans (Nat.mod_lt m hbPos) hbLt
             first
             | (rw [h0', FieldModel.toNat_natCast_of_lt (Nat.lt_of_lt_of_le (hqLt _) hmod64)]; exact hqLt _)
             | (rw [h1', FieldModel.toNat_natCast_of_lt (Nat.lt_of_lt_of_le (hrLt _) hmod64)]; exact hrLt _)
             | (simp only [Lin.eval_sub, Lin.eval_one, hbS, h1, ↓reduceIte]
                rw [h1', divRem_diff_sub_eq hbPos, FieldModel.toNat_natCast_of_lt] <;>
                  [omega; exact Nat.lt_of_lt_of_le (by omega) hmod64])
             | (have hqb := ‹Lin.eval _ qb = _›
                simp only [Lin.eval_add, hqb, haS, hbS, h1, one_mul, ↓reduceIte]
                rw [h0', h1']; exact divRem_mul_add_mod))
        | (obtain ⟨hB, hImp⟩ := ‹IsBool (active.eval _) ∧ _›
           have hqLt : FieldModel.toNat (qr[0].eval _) < 2 ^ 64 :=
             (‹_ ∧ FieldModel.toNat (qr[0].eval _) < 2 ^ 64 ∧ _›).2.1
           have hrLt : FieldModel.toNat (qr[1].eval _) < 2 ^ 64 :=
             (‹_ ∧ FieldModel.toNat (qr[1].eval _) < 2 ^ 64 ∧ _›).2.1
           have hdLt0 :=
             (‹_ ∧ FieldModel.toNat ((bSafe - (1 : Lin F) - qr[1]).eval _) < 2 ^ 64 ∧ _›).2.1
           have heq0 : (qb + qr[1]).eval _ = aSafe.eval _ := ‹(qb + qr[1]).eval _ = aSafe.eval _›
           have haS := ‹Lin.eval _ aSafe = _›
           have hbS := ‹Lin.eval _ bSafe = _›
           have hqb := ‹Lin.eval _ qb = _›
           rcases hB with h0 | h1
           · simp only [Lin.eval_sub, Lin.eval_one, hbS, h0, zero_ne_one, ↓reduceIte] at hdLt0
             simp only [Lin.eval_add, hqb, haS, hbS, Lin.eval_one, h0, zero_mul, zero_ne_one,
               ↓reduceIte] at heq0
             have ⟨hq, hr⟩ := u64DivRem_arith_unique hmod (a := 0) (b := 1)
               (by simp) (by simp) hqLt hrLt hdLt0 heq0
             simp only [h0, zero_ne_one, ↓reduceIte, FieldModel.toNat_zero, FieldModel.toNat_one,
               Nat.zero_div, Nat.zero_mod, Nat.cast_zero] at hq hr ⊢
             exact Prod.ext hq hr
           · have ⟨haLt, hbPos, hbLt⟩ := hImp h1
             simp only [Lin.eval_sub, Lin.eval_one, hbS, h1, ↓reduceIte] at hdLt0
             simp only [Lin.eval_add, hqb, haS, hbS, h1, one_mul, ↓reduceIte] at heq0
             simp only [h1, ↓reduceIte]
             exact u64DivRem_arith_unique hmod hbPos hbLt hqLt hrLt hdLt0 heq0)

theorem u64DivRem_verified (hmod : 2 ^ 129 ≤ FieldModel.modulus F) :
    (u64DivRemSpec (F := F) (H := H)).Verified (fun cab => u64DivRem (H := H) cab.1 cab.2.1 cab.2.2) :=
  (u64DivRem_relocVerified hmod).verified

theorem u64DivRem_implements (hmod : 2 ^ 129 ≤ FieldModel.modulus F) :
    (u64DivRemSpec (F := F) (H := H)).Implements (fun cab => u64DivRem (H := H) cab.1 cab.2.1 cab.2.2) :=
  (u64DivRem_relocVerified hmod).implements

theorem u64DivRem_sound :
    (u64DivRemSpec (F := F) (H := H)).Sound (fun cab => u64DivRem (H := H) cab.1 cab.2.1 cab.2.2) := by
  intro n env ⟨active, a, b⟩ hpre hc
  by_cases hmod : 2 ^ 129 ≤ FieldModel.modulus F
  · exact (u64DivRem_relocVerified hmod).sound n env ⟨active, a, b⟩ hpre hc
  · dsimp only [u64DivRem] at hc
    simp only [constraintsHold_scope, FieldModel.primeField_modulus, decide_eq_false hmod,
      guard_false, Circuit.constraintsHold_bind_eq, ops_fail, constraintsHold_fail, false_and] at hc

theorem u64DivRem_complete (hmod : 2 ^ 129 ≤ FieldModel.modulus F) :
    (u64DivRemSpec (F := F) (H := H)).Complete (fun cab => u64DivRem (H := H) cab.1 cab.2.1 cab.2.2) :=
  (u64DivRem_relocVerified hmod).complete

theorem u64DivRem_causal (hmod : 2 ^ 129 ≤ FieldModel.modulus F) :
    GadgetCausal (F := F) (H := H) (In := Triple Single Single Single) (Out := Pair)
      (fun cab => u64DivRem (H := H) cab.1 cab.2.1 cab.2.2) :=
  (u64DivRem_relocVerified hmod).causal

/-- Specification of `u64Truncate`. -/
def u64TruncateSpec : Spec F H Pair Single where
  pre ax := IsBool ax.1
  post ax out :=
    out = if ax.1 = 1 then (((FieldModel.toNat ax.2 % 2 ^ 64 : Nat) : F)) else 0

theorem u64Truncate_relocVerified (fullBits : Nat := 255)
    (h64 : 64 ≤ fullBits)
    (hmod64 : 2 ^ 64 ≤ FieldModel.modulus F)
    (hfull : FieldModel.modulus F ≤ 2 ^ fullBits) :
    (u64TruncateSpec (F := F) (H := H)).RelocVerified
      (fun ax => u64Truncate (H := H) ax.1 ax.2 fullBits) := by
  apply cwp_to_relocVerified
  intro ⟨active, x⟩
  unfold u64Truncate
  sym =>
    vcgen [(toBitsCanonical_relocVerified fullBits hfull).spec]
    all_goals tactic =>
      split_cmode
      all_goals
        try simp only [u64TruncateSpec, toBitsStrictModulusSpec, fromBitsSpec,
          FieldModel.primeField_modulus, Bool.and_eq_true, decide_eq_true_eq, and_true] at *
        first
        | done
        | exact ⟨h64, hmod64⟩
        | exact vector_take_wfBelow ‹_›
        | grind
        | (intro i
           have h := (‹(∀ i : Fin fullBits, IsBool _) ∧ _ ∧ _ ∧ _›).1 ⟨i.val, by omega⟩
           simpa only [Fin.getElem_fin, Vector.getElem_map, vector_getElem_take_eq] using h)
        | (have hfb := ‹_ = ((bitsToNat _ : Nat) : F)›
           obtain ⟨_, _, _, hbitEq⟩ := ‹(∀ i : Fin fullBits, IsBool _) ∧ _ ∧ _ ∧ _›
           rw [hfb, vector_map_take, bitsToNat_take h64 _ _ hbitEq]
           rcases ‹IsBool (active.eval _)› with h0 | h1
           · simp [*]
           · simp [*])

theorem u64Truncate_verified (fullBits : Nat := 255)
    (h64 : 64 ≤ fullBits) (hmod64 : 2 ^ 64 ≤ FieldModel.modulus F)
    (hfull : FieldModel.modulus F ≤ 2 ^ fullBits) :
    (u64TruncateSpec (F := F) (H := H)).Verified
      (fun ax => u64Truncate (H := H) ax.1 ax.2 fullBits) :=
  (u64Truncate_relocVerified fullBits h64 hmod64 hfull).verified

theorem u64Truncate_implements (fullBits : Nat := 255)
    (h64 : 64 ≤ fullBits) (hmod64 : 2 ^ 64 ≤ FieldModel.modulus F)
    (hfull : FieldModel.modulus F ≤ 2 ^ fullBits) :
    (u64TruncateSpec (F := F) (H := H)).Implements
      (fun ax => u64Truncate (H := H) ax.1 ax.2 fullBits) :=
  (u64Truncate_relocVerified fullBits h64 hmod64 hfull).implements

theorem u64Truncate_sound (fullBits : Nat := 255) (hfull : FieldModel.modulus F ≤ 2 ^ fullBits) :
    (u64TruncateSpec (F := F) (H := H)).Sound
      (fun ax => u64Truncate (H := H) ax.1 ax.2 fullBits) := by
  intro n env ⟨active, x⟩ hpre hc
  by_cases hg : 64 ≤ fullBits ∧ 2 ^ 64 ≤ FieldModel.modulus F
  · exact (u64Truncate_relocVerified fullBits hg.1 hg.2 hfull).sound n env ⟨active, x⟩ hpre hc
  · have hgb : (decide (64 ≤ fullBits) && decide (2 ^ 64 ≤ FieldModel.modulus F)) = false := by
      cases h1 : decide (64 ≤ fullBits) <;> cases h2 : decide (2 ^ 64 ≤ FieldModel.modulus F) <;>
        first | rfl | exact absurd ⟨of_decide_eq_true h1, of_decide_eq_true h2⟩ hg
    dsimp only [u64Truncate] at hc
    simp only [constraintsHold_scope, FieldModel.primeField_modulus, hgb, guard_false,
      Circuit.constraintsHold_bind_eq, ops_fail, constraintsHold_fail, false_and] at hc

theorem u64Truncate_complete (fullBits : Nat := 255)
    (h64 : 64 ≤ fullBits) (hmod64 : 2 ^ 64 ≤ FieldModel.modulus F)
    (hfull : FieldModel.modulus F ≤ 2 ^ fullBits) :
    (u64TruncateSpec (F := F) (H := H)).Complete
      (fun ax => u64Truncate (H := H) ax.1 ax.2 fullBits) :=
  (u64Truncate_relocVerified fullBits h64 hmod64 hfull).complete

theorem u64Truncate_causal (fullBits : Nat := 255)
    (h64 : 64 ≤ fullBits) (hmod64 : 2 ^ 64 ≤ FieldModel.modulus F)
    (hfull : FieldModel.modulus F ≤ 2 ^ fullBits) :
    GadgetCausal (F := F) (H := H) (In := Pair) (Out := Single)
      (fun ax => u64Truncate (H := H) ax.1 ax.2 fullBits) :=
  (u64Truncate_relocVerified fullBits h64 hmod64 hfull).causal

end U64Proofs

/-! ## Pooled Poseidon & `U64` Gadgets (`D72`, Single-Pass `RelocVerified`) -/

section PooledProofs

variable {F H : Type} [FieldModel F]

/-- Specification of `condUnconsOrHash`. -/
def condUnconsOrHashSpec {UserH : Type} [HasConsPreimage UserH F] (proj : H → UserH)
    (params : PoseidonParams F 5) :
    Spec F H (Quad Single Single Ptr Ptr) (Triple Ptr Ptr Single) where
  pre inp := IsBool inp.1
  advice h inp :=
    inp.1 = 0 ∨
    (inp.1 = 1 ∧
      ∃ x y, HasConsPreimage.consPreimage (proj h) inp.2.1 = some (x, y) ∧
        poseidonHashPtrs params x y = inp.2.1)
  post inp out :=
    (inp.1 = 1 → poseidonHashPtrs params out.1 out.2.1 = inp.2.1) ∧
    (inp.1 = 0 → out.2.2 = poseidonHashPtrs params inp.2.2.1 inp.2.2.2)

theorem condUnconsOrHash_relocVerified {UserH : Type} [HasConsPreimage UserH F] (proj : H → UserH)
    (params : PoseidonParams F 5) :
    (condUnconsOrHashSpec (F := F) (H := H) proj params).RelocVerified
      (fun inp => condUnconsOrHash (H := H) proj params inp.1 inp.2.1 inp.2.2.1 inp.2.2.2) := by
  apply cwp_to_relocVerified
  intro ⟨activeUncons, pHash, a, b⟩
  unfold condUnconsOrHash
  sym =>
    vcgen
    all_goals tactic =>
      split_cmode
      all_goals
        try simp only [condUnconsOrHashSpec, IsBool, and_true] at *
        first
        | done
        | solve_genWf
        | solve_wfBelow
        | grind
        | (intro hne
           obtain ⟨hGen, _⟩ := ‹(∀ i (hi : i < 4), _) ∧ _›
           obtain ⟨_, hAdv⟩ := ‹IsBool (activeUncons.eval _) ∧ (_ ∨ _)›
           rcases hAdv with h0 | ⟨h1, x0, y0, hpre, hhash⟩
           · exact absurd h0 hne
           · cases x0; cases y0
             have h0' := hGen 0 (by omega)
             have h1' := hGen 1 (by omega)
             have h2' := hGen 2 (by omega)
             have h3' := hGen 3 (by omega)
             simp only [h1, hpre, ↓reduceIte, Vector.getElem_mk, List.getElem_toArray,
               List.getElem_cons_zero, List.getElem_cons_succ] at h0' h1' h2' h3'
             grind)

theorem condUnconsOrHash_verified {UserH : Type} [HasConsPreimage UserH F] (proj : H → UserH)
    (params : PoseidonParams F 5) :
    (condUnconsOrHashSpec (F := F) (H := H) proj params).Verified
      (fun inp => condUnconsOrHash (H := H) proj params inp.1 inp.2.1 inp.2.2.1 inp.2.2.2) :=
  (condUnconsOrHash_relocVerified proj params).verified

theorem condUnconsOrHash_implements {UserH : Type} [HasConsPreimage UserH F] (proj : H → UserH)
    (params : PoseidonParams F 5) :
    (condUnconsOrHashSpec (F := F) (H := H) proj params).Implements
      (fun inp => condUnconsOrHash (H := H) proj params inp.1 inp.2.1 inp.2.2.1 inp.2.2.2) :=
  (condUnconsOrHash_relocVerified proj params).implements

theorem condUnconsOrHash_sound {UserH : Type} [HasConsPreimage UserH F] (proj : H → UserH)
    (params : PoseidonParams F 5) :
    (condUnconsOrHashSpec (F := F) (H := H) proj params).Sound
      (fun inp => condUnconsOrHash (H := H) proj params inp.1 inp.2.1 inp.2.2.1 inp.2.2.2) :=
  (condUnconsOrHash_relocVerified proj params).sound

theorem condUnconsOrHash_complete {UserH : Type} [HasConsPreimage UserH F] (proj : H → UserH)
    (params : PoseidonParams F 5) :
    (condUnconsOrHashSpec (F := F) (H := H) proj params).Complete
      (fun inp => condUnconsOrHash (H := H) proj params inp.1 inp.2.1 inp.2.2.1 inp.2.2.2) :=
  (condUnconsOrHash_relocVerified proj params).complete

theorem condUnconsOrHash_causal {UserH : Type} [HasConsPreimage UserH F] (proj : H → UserH)
    (params : PoseidonParams F 5) :
    GadgetCausal (F := F) (H := H) (In := Quad Single Single Ptr Ptr) (Out := Triple Ptr Ptr Single)
      (fun inp => condUnconsOrHash (H := H) proj params inp.1 inp.2.1 inp.2.2.1 inp.2.2.2) :=
  (condUnconsOrHash_relocVerified proj params).causal

theorem condUnconsOrHash_honest_output {UserH : Type} [HasConsPreimage UserH F] (proj : H → UserH)
    (params : PoseidonParams F 5) (n : Nat) (h : H) (env : Env F)
    (activeUncons pHash : Lin F) (a b : Ptr (Lin F)) (x y : Ptr F)
    (hact : activeUncons.eval env = 1)
    (hpre : HasConsPreimage.consPreimage (proj h) (pHash.eval env) = some (x, y))
    (hh : Honest h env n ((condUnconsOrHash (H := H) proj params activeUncons pHash a b).ops n)) :
    evalShape (In := Ptr) env ((condUnconsOrHash (H := H) proj params activeUncons pHash a b).output n).1 = x ∧
    evalShape (In := Ptr) env ((condUnconsOrHash (H := H) proj params activeUncons pHash a b).output n).2.1 = y := by
  circuit_simp [condUnconsOrHash] at hh ⊢
  obtain ⟨hgen, _, _, _, _, _, _⟩ := hh
  have h0' : env.aux n = x.tag := by simpa [hact, hpre] using hgen 0 (by omega)
  have h1' : env.aux (n + 1) = x.hash := by simpa [hact, hpre] using hgen 1 (by omega)
  have h2' : env.aux (n + 2) = y.tag := by simpa [hact, hpre] using hgen 2 (by omega)
  have h3' : env.aux (n + 3) = y.hash := by simpa [hact, hpre] using hgen 3 (by omega)
  cases x; cases y; simp [evalShape_ptr, h0', h1', h2', h3']

/-- Specification of `condOp1Poseidon`. -/
def condOp1PoseidonSpec {UserH : Type} [HasConsPreimage UserH F] [HasCommPreimage UserH F]
    (proj : H → UserH) (params : PoseidonParams F 5) :
    Spec F H (Both (Quad Single Single Single Single) Ptr)
      (Both Ptr (Both Ptr (Triple Single Single Ptr))) where
  pre inp :=
    let ((isCarCdr, opCommit, actCons, actComm), _) := inp
    IsBool isCarCdr ∧ IsBool opCommit ∧ IsBool actCons ∧ IsBool actComm ∧
    (actCons = 1 → isCarCdr = 1 ∧ opCommit = 0) ∧
    (actComm = 1 → isCarCdr = 0 ∧ opCommit = 0) ∧
    (opCommit = 1 → isCarCdr = 0)
  advice h inp :=
    let ((_, _, actCons, actComm), v) := inp
    (actCons = 1 → ∃ a b, HasConsPreimage.consPreimage (proj h) v.hash = some (a, b) ∧
      poseidonHashPtrs params a b = v.hash) ∧
    (actComm = 1 → ∃ s p, HasCommPreimage.commPreimage (proj h) v.hash = some (s, p) ∧
      poseidonCommHash params s p = v.hash)
  post inp out :=
    let ((_, opCommit, actCons, actComm), v) := inp
    let (carPtr, cdrPtr, commitH, commSec, commPayload) := out
    (actCons = 1 → poseidonHashPtrs params carPtr cdrPtr = v.hash) ∧
    (opCommit = 1 → commitH = poseidonCommHash params 0 v) ∧
    (actComm = 1 → poseidonCommHash params commSec commPayload = v.hash)

theorem condOp1Poseidon_relocVerified {UserH : Type} [HasConsPreimage UserH F]
    [HasCommPreimage UserH F] (proj : H → UserH) (params : PoseidonParams F 5) :
    (condOp1PoseidonSpec (F := F) (H := H) proj params).RelocVerified
      (fun inp => condOp1Poseidon (H := H) proj params inp.1.1 inp.1.2.1 inp.1.2.2.1 inp.1.2.2.2 inp.2) := by
  apply cwp_to_relocVerified
  intro ⟨⟨isCarCdr, opCommit, actCons, actComm⟩, v⟩
  unfold condOp1Poseidon
  dsimp only
  sym =>
    vcgen
    all_goals tactic =>
      split_cmode
      all_goals
        try simp only [condOp1PoseidonSpec,
          poseidonHashPtrs, poseidonHash4, poseidonCommHash, IsBool] at *
        first
        | done
        | solve_genWf
        | (apply vec5_wfBelow <;>
            (obtain ⟨⟨_, _, _, _⟩, _, _⟩ :=
              ‹(Lin.wfBelow _ _ isCarCdr ∧ Lin.wfBelow _ _ opCommit ∧
                Lin.wfBelow _ _ actCons ∧ Lin.wfBelow _ _ actComm) ∧
                Lin.wfBelow _ _ v.tag ∧ Lin.wfBelow _ _ v.hash›
             solve_wfBelow_atom))
        | ((repeat (first
             | (obtain ⟨⟨_, _, _, _⟩, _, _⟩ :=
                  ‹(Lin.wfBelow _ _ isCarCdr ∧ Lin.wfBelow _ _ opCommit ∧
                    Lin.wfBelow _ _ actCons ∧ Lin.wfBelow _ _ actComm) ∧
                    Lin.wfBelow _ _ v.tag ∧ Lin.wfBelow _ _ v.hash›
                solve_wfBelow_atom)
             | apply And.intro)); done)
        | grind (splits := 0)
        | (intro hne
           obtain ⟨hGen, _⟩ := ‹(∀ i (hi : i < 4), _) ∧ _›
           obtain ⟨hPre, hConsAdv, hCommAdv⟩ := ‹((isCarCdr.eval _ = 0 ∨ isCarCdr.eval _ = 1) ∧ _) ∧ _›
           have h0' := hGen 0 (by omega)
           have h1' := hGen 1 (by omega)
           have h2' := hGen 2 (by omega)
           have h3' := hGen 3 (by omega)
           have hout1 := congrArg (fun vec : Vector F 5 => vec[1]) ‹_ = poseidonPerm params _›
           simp only [Vector.getElem_map, vector_map_vec5] at hout1
           simp only [Lin.eval_sub, Lin.eval_add, Lin.eval_const, Lin.eval_scale] at hout1
           rcases hPre.2.2.1 with hc0 | hc1
           · rcases hPre.2.2.2.1 with hm0 | hm1
             · simp [Lin.eval_add, hc0, hm0] at hne
             · obtain ⟨s0, p0, hpre, hhash⟩ := hCommAdv hm1
               cases p0
               simp only [hc0, zero_ne_one, hm1, hpre, ↓reduceIte, Vector.getElem_mk,
                 List.getElem_toArray, List.getElem_cons_zero, List.getElem_cons_succ] at h0' h1' h2' h3'
               grind
           · obtain ⟨a0, b0, hpre, hhash⟩ := hConsAdv hc1
             cases a0; cases b0
             simp only [hc1, hpre, ↓reduceIte, Vector.getElem_mk, List.getElem_toArray,
               List.getElem_cons_zero, List.getElem_cons_succ] at h0' h1' h2' h3'
             grind)
        | (have hout1 := congrArg (fun vec : Vector F 5 => vec[1]) ‹_ = poseidonPerm params _›
           simp only [Vector.getElem_map, vector_map_vec5] at hout1
           simp only [Lin.eval_sub, Lin.eval_add, Lin.eval_const, Lin.eval_scale] at hout1
           refine ⟨?_, ?_, ?_⟩ <;> (intro _; grind))

theorem condOp1Poseidon_verified {UserH : Type} [HasConsPreimage UserH F]
    [HasCommPreimage UserH F] (proj : H → UserH) (params : PoseidonParams F 5) :
    (condOp1PoseidonSpec (F := F) (H := H) proj params).Verified
      (fun inp => condOp1Poseidon (H := H) proj params inp.1.1 inp.1.2.1 inp.1.2.2.1 inp.1.2.2.2 inp.2) :=
  (condOp1Poseidon_relocVerified proj params).verified

theorem condOp1Poseidon_implements {UserH : Type} [HasConsPreimage UserH F]
    [HasCommPreimage UserH F] (proj : H → UserH) (params : PoseidonParams F 5) :
    (condOp1PoseidonSpec (F := F) (H := H) proj params).Implements
      (fun inp => condOp1Poseidon (H := H) proj params inp.1.1 inp.1.2.1 inp.1.2.2.1 inp.1.2.2.2 inp.2) :=
  (condOp1Poseidon_relocVerified proj params).implements

theorem condOp1Poseidon_sound {UserH : Type} [HasConsPreimage UserH F]
    [HasCommPreimage UserH F] (proj : H → UserH) (params : PoseidonParams F 5) :
    (condOp1PoseidonSpec (F := F) (H := H) proj params).Sound
      (fun inp => condOp1Poseidon (H := H) proj params inp.1.1 inp.1.2.1 inp.1.2.2.1 inp.1.2.2.2 inp.2) :=
  (condOp1Poseidon_relocVerified proj params).sound

theorem condOp1Poseidon_complete {UserH : Type} [HasConsPreimage UserH F]
    [HasCommPreimage UserH F] (proj : H → UserH) (params : PoseidonParams F 5) :
    (condOp1PoseidonSpec (F := F) (H := H) proj params).Complete
      (fun inp => condOp1Poseidon (H := H) proj params inp.1.1 inp.1.2.1 inp.1.2.2.1 inp.1.2.2.2 inp.2) :=
  (condOp1Poseidon_relocVerified proj params).complete

theorem condOp1Poseidon_causal {UserH : Type} [HasConsPreimage UserH F]
    [HasCommPreimage UserH F] (proj : H → UserH) (params : PoseidonParams F 5) :
    GadgetCausal (F := F) (H := H) (In := Both (Quad Single Single Single Single) Ptr)
      (Out := Both Ptr (Both Ptr (Triple Single Single Ptr)))
      (fun inp => condOp1Poseidon (H := H) proj params inp.1.1 inp.1.2.1 inp.1.2.2.1 inp.1.2.2.2 inp.2) :=
  (condOp1Poseidon_relocVerified proj params).causal

theorem condOp1Poseidon_honest_cons {UserH : Type} [HasConsPreimage UserH F]
    [HasCommPreimage UserH F] (proj : H → UserH) (params : PoseidonParams F 5)
    (n : Nat) (h : H) (env : Env F)
    (isCarCdr opCommit actCons actComm : Lin F) (v : Ptr (Lin F)) (a b : Ptr F)
    (hact : actCons.eval env = 1)
    (hpre : HasConsPreimage.consPreimage (proj h) (v.hash.eval env) = some (a, b))
    (hh : Honest h env n ((condOp1Poseidon (H := H) proj params isCarCdr opCommit actCons actComm v).ops n)) :
    evalShape (In := Ptr) env ((condOp1Poseidon (H := H) proj params isCarCdr opCommit actCons actComm v).output n).1 = a ∧
    evalShape (In := Ptr) env ((condOp1Poseidon (H := H) proj params isCarCdr opCommit actCons actComm v).output n).2.1 = b := by
  circuit_simp [condOp1Poseidon] at hh ⊢
  obtain ⟨hgen, _, _, _, _, _, _⟩ := hh
  have h0' : env.aux n = a.tag := by simpa [hact, hpre] using hgen 0 (by omega)
  have h1' : env.aux (n + 1) = a.hash := by simpa [hact, hpre] using hgen 1 (by omega)
  have h2' : env.aux (n + 2) = b.tag := by simpa [hact, hpre] using hgen 2 (by omega)
  have h3' : env.aux (n + 3) = b.hash := by simpa [hact, hpre] using hgen 3 (by omega)
  cases a; cases b; simp [evalShape_ptr, h0', h1', h2', h3']

theorem condOp1Poseidon_honest_comm {UserH : Type} [HasConsPreimage UserH F]
    [HasCommPreimage UserH F] (proj : H → UserH) (params : PoseidonParams F 5)
    (n : Nat) (h : H) (env : Env F)
    (isCarCdr opCommit actCons actComm : Lin F) (v : Ptr (Lin F)) (s : F) (p : Ptr F)
    (hcons0 : actCons.eval env = 0) (hact : actComm.eval env = 1)
    (hpre : HasCommPreimage.commPreimage (proj h) (v.hash.eval env) = some (s, p))
    (hh : Honest h env n ((condOp1Poseidon (H := H) proj params isCarCdr opCommit actCons actComm v).ops n)) :
    ((condOp1Poseidon (H := H) proj params isCarCdr opCommit actCons actComm v).output n).2.2.2.1.eval env = s ∧
    evalShape (In := Ptr) env ((condOp1Poseidon (H := H) proj params isCarCdr opCommit actCons actComm v).output n).2.2.2.2 = p := by
  circuit_simp [condOp1Poseidon] at hh ⊢
  obtain ⟨hgen, _, _, _, _, _, _⟩ := hh
  have h0' : env.aux n = s := by simpa [hcons0, hact, hpre] using hgen 0 (by omega)
  have h1' : env.aux (n + 1) = p.tag := by simpa [hcons0, hact, hpre] using hgen 1 (by omega)
  have h2' : env.aux (n + 2) = p.hash := by simpa [hcons0, hact, hpre] using hgen 2 (by omega)
  cases p; simp [evalShape_ptr, h0', h1', h2']

/-- Specification of `condOp2Poseidon`. -/
def condOp2PoseidonSpec (params : PoseidonParams F 5) :
    Spec F H (Triple Single Ptr Ptr) Single where
  pre inp := IsBool inp.1
  post inp out :=
    out = if inp.1 = 1 then poseidonHashPtrs params inp.2.1 inp.2.2
      else poseidonCommHash params inp.2.1.hash inp.2.2

theorem condOp2Poseidon_relocVerified (params : PoseidonParams F 5) :
    (condOp2PoseidonSpec (F := F) (H := H) params).RelocVerified
      (fun inp => condOp2Poseidon (H := H) params inp.1 inp.2.1 inp.2.2) := by
  apply cwp_to_relocVerified
  intro ⟨opCons, v1, v2⟩
  unfold condOp2Poseidon
  sym =>
    vcgen
    all_goals tactic =>
      split_cmode
      all_goals
        try simp only [condOp2PoseidonSpec,
          poseidonHashPtrs, poseidonHash4, poseidonCommHash, IsBool] at *
        first
        | done
        | (apply vec5_wfBelow
           · dsimp only [lane0, Lin.wfBelow]; simp only [Lin.noPub_sub, Lin.noPub_add, Lin.noPub_const,
               Lin.noPub_scale, Lin.auxBelow_sub, Lin.auxBelow_add, Lin.auxBelow_const,
               Lin.auxBelow_scale]; grind (splits := 0)
           · grind (splits := 0)
           · grind (splits := 0)
           · grind (splits := 0)
           · grind (splits := 0))
        | grind (splits := 0)
        | (have hout1 := congrArg (fun vec : Vector F 5 => vec[1]) ‹_ = poseidonPerm params _›
           simp only [Vector.getElem_map] at hout1
           grind)

theorem condOp2Poseidon_verified (params : PoseidonParams F 5) :
    (condOp2PoseidonSpec (F := F) (H := H) params).Verified
      (fun inp => condOp2Poseidon (H := H) params inp.1 inp.2.1 inp.2.2) :=
  (condOp2Poseidon_relocVerified params).verified

theorem condOp2Poseidon_implements (params : PoseidonParams F 5) :
    (condOp2PoseidonSpec (F := F) (H := H) params).Implements
      (fun inp => condOp2Poseidon (H := H) params inp.1 inp.2.1 inp.2.2) :=
  (condOp2Poseidon_relocVerified params).implements

theorem condOp2Poseidon_sound (params : PoseidonParams F 5) :
    (condOp2PoseidonSpec (F := F) (H := H) params).Sound
      (fun inp => condOp2Poseidon (H := H) params inp.1 inp.2.1 inp.2.2) :=
  (condOp2Poseidon_relocVerified params).sound

theorem condOp2Poseidon_complete (params : PoseidonParams F 5) :
    (condOp2PoseidonSpec (F := F) (H := H) params).Complete
      (fun inp => condOp2Poseidon (H := H) params inp.1 inp.2.1 inp.2.2) :=
  (condOp2Poseidon_relocVerified params).complete

theorem condOp2Poseidon_causal (params : PoseidonParams F 5) :
    GadgetCausal (F := F) (H := H) (In := Triple Single Ptr Ptr) (Out := Single)
      (fun inp => condOp2Poseidon (H := H) params inp.1 inp.2.1 inp.2.2) :=
  (condOp2Poseidon_relocVerified params).causal

/-- Specification of `u64ArithPool`. -/
def u64ArithPoolSpec :
    Spec F H (Both (Quad Single Single Single Single) (Quad Single Single Single Single))
      (Triple Single Single Single) where
  pre inp :=
    let ((actAdd, actSub, actMul, actDiv), (a, b, subA, subB)) := inp
    IsBool actAdd ∧ IsBool actSub ∧ IsBool actMul ∧ IsBool actDiv ∧
    ¬ (actAdd = 1 ∧ actSub = 1) ∧ ¬ (actAdd = 1 ∧ actMul = 1) ∧ ¬ (actAdd = 1 ∧ actDiv = 1) ∧
    ¬ (actSub = 1 ∧ actMul = 1) ∧ ¬ (actSub = 1 ∧ actDiv = 1) ∧ ¬ (actMul = 1 ∧ actDiv = 1) ∧
    (actAdd = 1 → FieldModel.toNat a < 2 ^ 64 ∧ FieldModel.toNat b < 2 ^ 64) ∧
    (actSub = 1 → FieldModel.toNat subA < 2 ^ 64 ∧ FieldModel.toNat subB < 2 ^ 64) ∧
    (actMul = 1 → FieldModel.toNat a < 2 ^ 64 ∧ FieldModel.toNat b < 2 ^ 64) ∧
    (actDiv = 1 → FieldModel.toNat a < 2 ^ 64 ∧ 0 < FieldModel.toNat b ∧ FieldModel.toNat b < 2 ^ 64)
  post inp out :=
    let ((actAdd, actSub, actMul, actDiv), (a, b, subA, subB)) := inp
    let (lo, hi, topBit) := out
    IsBool topBit ∧
    (actAdd = 1 → lo = (((FieldModel.toNat a + FieldModel.toNat b) % 2 ^ 64 : Nat) : F)) ∧
    (actSub = 1 →
      lo = (((FieldModel.toNat subA + 2 ^ 64 - FieldModel.toNat subB) % 2 ^ 64 : Nat) : F) ∧
      topBit = if FieldModel.toNat subB ≤ FieldModel.toNat subA then 1 else 0) ∧
    (actMul = 1 → lo = (((FieldModel.toNat a * FieldModel.toNat b) % 2 ^ 64 : Nat) : F)) ∧
    (actDiv = 1 →
      lo = (((FieldModel.toNat a / FieldModel.toNat b : Nat) : F)) ∧
      hi = (((FieldModel.toNat a % FieldModel.toNat b : Nat) : F)))

/-- Shared arithmetic uniqueness for 64-bit limb+carry equations modulo `p ≥ 2^129`. -/
private theorem u64_limb_carry_unique (hmod : 2 ^ 129 ≤ FieldModel.modulus F)
    {lo hi : F} {val : Nat}
    (hlo : FieldModel.toNat lo < 2 ^ 64) (hhi : FieldModel.toNat hi < 2 ^ 64)
    (hval : val < 2 ^ 128)
    (heq : lo + pow2 64 * hi = ((val : Nat) : F)) :
    lo = (((val % 2 ^ 64 : Nat) : F)) ∧ hi = (((val / 2 ^ 64 : Nat) : F)) := by
  have hsumLt : FieldModel.toNat lo + 2 ^ 64 * FieldModel.toNat hi < FieldModel.modulus F := by
    have : 2 ^ 64 + 2 ^ 64 * 2 ^ 64 ≤ 2 ^ 129 := by omega
    have hmul : 2 ^ 64 * FieldModel.toNat hi < 2 ^ 64 * 2 ^ 64 := Nat.mul_lt_mul_of_pos_left hhi (by omega)
    omega
  have hp2 : FieldModel.toNat (pow2 64 : F) = 2 ^ 64 :=
    FieldModel.toNat_natCast_of_lt (by omega)
  have hmulLt : FieldModel.toNat (pow2 64 : F) * FieldModel.toNat hi < FieldModel.modulus F := by
    rw [hp2]; omega
  have hnat : FieldModel.toNat lo + 2 ^ 64 * FieldModel.toNat hi = val := by
    have h1 := congrArg FieldModel.toNat heq
    rw [FieldModel.toNat_add_of_lt (by rw [FieldModel.toNat_mul_of_lt hmulLt, hp2]; exact hsumLt),
      FieldModel.toNat_mul_of_lt hmulLt, hp2,
      FieldModel.toNat_natCast_of_lt (by omega)] at h1
    exact h1
  have hloEq : FieldModel.toNat lo = val % 2 ^ 64 := by
    rw [← hnat, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hlo]
  have hhiEq : FieldModel.toNat hi = val / 2 ^ 64 := by
    rw [← hnat, Nat.add_mul_div_left _ _ (by omega), Nat.div_eq_of_lt hlo, Nat.zero_add]
  exact ⟨by rw [← hloEq, FieldModel.cast_toNat], by rw [← hhiEq, FieldModel.cast_toNat]⟩

private theorem isBool_div_pow64 {x : Nat} (hx : x < 2 ^ 65) :
    IsBool (((x / 2 ^ 64 : Nat) : F)) := by
  have hle : x / 2 ^ 64 ≤ 1 := by omega
  rcases (by omega : x / 2 ^ 64 = 0 ∨ x / 2 ^ 64 = 1) with h | h <;> (rw [h]; simp [IsBool])

private theorem u64ArithPool_witness_facts (hmod : 2 ^ 129 ≤ FieldModel.modulus F)
    {actAdd actSub actMul actDiv a b subA subB lo hi topBit : F}
    (hpre : (u64ArithPoolSpec (F := F) (H := H)).pre
      ((actAdd, actSub, actMul, actDiv), (a, b, subA, subB)))
    (hw : let aS := (actAdd + actSub + actMul + actDiv) * a
          let bS0 := (actAdd + actSub + actMul + actDiv) * b
          let sAS := actSub * subA
          let sBS := actSub * subB
          let bDS := if actDiv = 1 then b else 1
          let aN := FieldModel.toNat aS
          let bN := FieldModel.toNat bS0
          let v : Vector F 3 :=
            if actAdd = 1 then
              #v[(((aN + bN) % 2 ^ 64 : Nat) : F), 0, (((aN + bN) / 2 ^ 64 : Nat) : F)]
            else if actSub = 1 then
              let d := FieldModel.toNat sAS + 2 ^ 64 - FieldModel.toNat sBS
              #v[((d % 2 ^ 64 : Nat) : F), 0, ((d / 2 ^ 64 : Nat) : F)]
            else if actMul = 1 then
              #v[(((aN * bN) % 2 ^ 64 : Nat) : F), (((aN * bN) / 2 ^ 64 : Nat) : F), 0]
            else if actDiv = 1 then
              if FieldModel.toNat bDS = 0 then #v[0, 0, 0]
              else #v[((aN / FieldModel.toNat bDS : Nat) : F), ((aN % FieldModel.toNat bDS : Nat) : F), 0]
            else #v[0, 0, 0]
          lo = v[0] ∧ hi = v[1] ∧ topBit = v[2]) :
    FieldModel.toNat lo < 2 ^ 64 ∧
    FieldModel.toNat hi < 2 ^ 64 ∧
    FieldModel.toNat (actDiv * ((if actDiv = 1 then b else 1) - 1 - hi)) < 2 ^ 64 ∧
    IsBool topBit ∧
    (actAdd ≠ 0 → lo + pow2 64 * topBit =
      (actAdd + actSub + actMul + actDiv) * a + (actAdd + actSub + actMul + actDiv) * b) ∧
    (actSub ≠ 0 → lo + pow2 64 * topBit = actSub * subA + pow2 64 - actSub * subB) ∧
    (actMul ≠ 0 → lo + pow2 64 * hi =
      ((actAdd + actSub + actMul + actDiv) * a) * ((actAdd + actSub + actMul + actDiv) * b)) ∧
    (actDiv ≠ 0 → lo * (if actDiv = 1 then b else 1) + hi =
      (actAdd + actSub + actMul + actDiv) * a) := by
  have hmod64 : 2 ^ 64 ≤ FieldModel.modulus F := Nat.le_trans two_pow_64_le_129 hmod
  obtain ⟨hAddB, hSubB, hMulB, hDivB, hdAS, hdAM, hdAD, hdSM, hdSD, hdMD,
    hAddIn, hSubIn, hMulIn, hDivIn⟩ := hpre
  obtain ⟨h0', h1', h2'⟩ := hw
  rcases hAddB with hA0 | hA1
  · rcases hSubB with hS0 | hS1
    · rcases hMulB with hM0 | hM1
      · rcases hDivB with hD0 | hD1
        · simp only [hA0, hS0, hM0, hD0, zero_ne_one, ↓reduceIte, Vector.getElem_mk,
            List.getElem_toArray, List.getElem_cons_zero, List.getElem_cons_succ] at h0' h1' h2'
          refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
          · rw [h0']; simp
          · rw [h1']; simp
          · simp [hD0]
          · rw [h2']; simp [IsBool]
          · intro h; exact absurd hA0 h
          · intro h; exact absurd hS0 h
          · intro h; exact absurd hM0 h
          · intro h; exact absurd hD0 h
        · have ⟨haLt, hbPos, hbLt⟩ := hDivIn hD1
          have hbNe := Nat.ne_of_gt hbPos
          simp only [hA0, hS0, hM0, hD1, add_zero, zero_add, one_mul, zero_ne_one, ↓reduceIte,
            hbNe, Vector.getElem_mk, List.getElem_toArray, List.getElem_cons_zero,
            List.getElem_cons_succ] at h0' h1' h2'
          have hqLt := Nat.lt_of_le_of_lt (Nat.div_le_self _ (FieldModel.toNat b)) haLt
          have hrLt := Nat.lt_trans (Nat.mod_lt (FieldModel.toNat a) hbPos) hbLt
          refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
          · rw [h0', FieldModel.toNat_natCast_of_lt (Nat.lt_of_lt_of_le hqLt hmod64)]; exact hqLt
          · rw [h1', FieldModel.toNat_natCast_of_lt (Nat.lt_of_lt_of_le hrLt hmod64)]; exact hrLt
          · simp only [hD1, ↓reduceIte, one_mul]
            rw [h1', divRem_diff_sub_eq hbPos, FieldModel.toNat_natCast_of_lt] <;>
              [omega; exact Nat.lt_of_lt_of_le (by omega) hmod64]
          · rw [h2']; simp [IsBool]
          · intro h; exact absurd hA0 h
          · intro h; exact absurd hS0 h
          · intro h; exact absurd hM0 h
          · intro _; simp only [hA0, hS0, hM0, hD1, add_zero, zero_add, one_mul, ↓reduceIte]
            rw [h0', h1']; exact divRem_mul_add_mod
      · have hD0 := hDivB.resolve_right fun h => hdMD ⟨hM1, h⟩
        have ⟨haLt, hbLt⟩ := hMulIn hM1
        simp only [hA0, hS0, hM1, hD0, add_zero, zero_add, one_mul, zero_ne_one, ↓reduceIte,
          Vector.getElem_mk, List.getElem_toArray, List.getElem_cons_zero,
          List.getElem_cons_succ] at h0' h1' h2'
        have hhiLt := (Nat.div_lt_iff_lt_mul (by omega : 0 < 2 ^ 64)).mpr
          (Nat.mul_lt_mul_of_lt_of_lt haLt hbLt)
        refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
        · rw [h0', FieldModel.toNat_natCast_of_lt] <;>
            [exact Nat.mod_lt _ (by omega); exact Nat.lt_of_lt_of_le (Nat.mod_lt _ (by omega)) hmod64]
        · rw [h1', FieldModel.toNat_natCast_of_lt (Nat.lt_of_lt_of_le hhiLt hmod64)]; exact hhiLt
        · simp [hD0]
        · rw [h2']; simp [IsBool]
        · intro h; exact absurd hA0 h
        · intro h; exact absurd hS0 h
        · intro _; simp only [hA0, hS0, hM1, hD0, add_zero, zero_add, one_mul]
          rw [h0', h1']; exact u64_mul_div_mod_cast
        · intro h; exact absurd hD0 h
    · have hM0 := hMulB.resolve_right fun h => hdSM ⟨hS1, h⟩
      have hD0 := hDivB.resolve_right fun h => hdSD ⟨hS1, h⟩
      have ⟨hsALt, hsBLt⟩ := hSubIn hS1
      simp only [hA0, hS1, one_mul, zero_ne_one, ↓reduceIte,
        Vector.getElem_mk, List.getElem_toArray, List.getElem_cons_zero,
        List.getElem_cons_succ] at h0' h1' h2'
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · rw [h0', FieldModel.toNat_natCast_of_lt] <;>
          [exact Nat.mod_lt _ (by omega); exact Nat.lt_of_lt_of_le (Nat.mod_lt _ (by omega)) hmod64]
      · rw [h1']; simp
      · simp [hD0]
      · rw [h2']; exact isBool_div_pow64 (by omega)
      · intro h; exact absurd hA0 h
      · intro _; simp only [hS1, one_mul]; rw [h0', h2']; exact u64_sub_div_mod_cast hsBLt
      · intro h; exact absurd hM0 h
      · intro h; exact absurd hD0 h
  · have hS0 := hSubB.resolve_right fun h => hdAS ⟨hA1, h⟩
    have hM0 := hMulB.resolve_right fun h => hdAM ⟨hA1, h⟩
    have hD0 := hDivB.resolve_right fun h => hdAD ⟨hA1, h⟩
    have ⟨haLt, hbLt⟩ := hAddIn hA1
    simp only [hA1, hS0, hM0, hD0, add_zero, one_mul, ↓reduceIte,
      Vector.getElem_mk, List.getElem_toArray, List.getElem_cons_zero,
      List.getElem_cons_succ] at h0' h1' h2'
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [h0', FieldModel.toNat_natCast_of_lt] <;>
        [exact Nat.mod_lt _ (by omega); exact Nat.lt_of_lt_of_le (Nat.mod_lt _ (by omega)) hmod64]
    · rw [h1']; simp
    · simp [hD0]
    · rw [h2']; exact isBool_div_pow64 (by omega)
    · intro _; simp only [hA1, hS0, hM0, hD0, add_zero, one_mul]
      rw [h0', h2']; exact u64_add_div_mod_cast
    · intro h; exact absurd hS0 h
    · intro h; exact absurd hM0 h
    · intro h; exact absurd hD0 h

private theorem u64ArithPool_sound_post (hmod : 2 ^ 129 ≤ FieldModel.modulus F)
    {actAdd actSub actMul actDiv a b subA subB lo hi topBit : F}
    (hpre : (u64ArithPoolSpec (F := F) (H := H)).pre
      ((actAdd, actSub, actMul, actDiv), (a, b, subA, subB)))
    (hloLt : FieldModel.toNat lo < 2 ^ 64)
    (hhiLt : FieldModel.toNat hi < 2 ^ 64)
    (hdiffDivLt : FieldModel.toNat (actDiv * ((if actDiv = 1 then b else 1) - 1 - hi)) < 2 ^ 64)
    (htopB : IsBool topBit)
    (hadd : actAdd ≠ 0 → lo + pow2 64 * topBit =
      (actAdd + actSub + actMul + actDiv) * a + (actAdd + actSub + actMul + actDiv) * b)
    (hsub : actSub ≠ 0 → lo + pow2 64 * topBit = actSub * subA + pow2 64 - actSub * subB)
    (hmul : actMul ≠ 0 → lo + pow2 64 * hi =
      ((actAdd + actSub + actMul + actDiv) * a) * ((actAdd + actSub + actMul + actDiv) * b))
    (hdiv : actDiv ≠ 0 → lo * (if actDiv = 1 then b else 1) + hi =
      (actAdd + actSub + actMul + actDiv) * a) :
    (u64ArithPoolSpec (F := F) (H := H)).post
      ((actAdd, actSub, actMul, actDiv), (a, b, subA, subB)) (lo, hi, topBit) := by
  obtain ⟨hAddB, hSubB, hMulB, hDivB, hdAS, hdAM, hdAD, hdSM, hdSD, hdMD,
    hAddIn, hSubIn, hMulIn, hDivIn⟩ := hpre
  have htopLt : FieldModel.toNat topBit < 2 ^ 64 := by
    rcases htopB with h0 | h1
    · simp [h0]
    · simp [h1]
  refine ⟨htopB, ?_, ?_, ?_, ?_⟩
  · intro hA1
    have hS0 := hSubB.resolve_right fun h => hdAS ⟨hA1, h⟩
    have hM0 := hMulB.resolve_right fun h => hdAM ⟨hA1, h⟩
    have hD0 := hDivB.resolve_right fun h => hdAD ⟨hA1, h⟩
    have ⟨haLt, hbLt⟩ := hAddIn hA1
    have heq : lo + pow2 64 * topBit = (((FieldModel.toNat a + FieldModel.toNat b : Nat) : F)) := by
      have h1 := hadd (by rw [hA1]; exact one_ne_zero)
      simp only [hA1, hS0, hM0, hD0, add_zero, one_mul, Nat.cast_add, FieldModel.cast_toNat] at h1 ⊢
      exact h1
    exact (u64_limb_carry_unique hmod hloLt htopLt (by omega) heq).1
  · intro hS1
    have hA0 := hAddB.resolve_right fun h => hdAS ⟨h, hS1⟩
    have hM0 := hMulB.resolve_right fun h => hdSM ⟨hS1, h⟩
    have hD0 := hDivB.resolve_right fun h => hdSD ⟨hS1, h⟩
    have ⟨hsALt, hsBLt⟩ := hSubIn hS1
    set d := FieldModel.toNat subA + 2 ^ 64 - FieldModel.toNat subB
    have hdCast : ((d : Nat) : F) = subA + pow2 64 - subB := by
      have hnat : d + FieldModel.toNat subB = FieldModel.toNat subA + 2 ^ 64 := by omega
      have hcast := congrArg (Nat.cast (R := F)) hnat
      simp only [Nat.cast_add, FieldModel.cast_toNat] at hcast
      change ((d : Nat) : F) + subB = subA + pow2 64 at hcast
      linear_combination hcast
    have heq : lo + pow2 64 * topBit = ((d : Nat) : F) := by
      have h1 := hsub (by rw [hS1]; exact one_ne_zero)
      simp only [hS1, one_mul] at h1
      rw [hdCast]; exact h1
    have ⟨hloEq, htopEq⟩ := u64_limb_carry_unique hmod hloLt htopLt (by omega) heq
    refine ⟨hloEq, ?_⟩
    rw [htopEq]
    by_cases hle : FieldModel.toNat subB ≤ FieldModel.toNat subA
    · have : d / 2 ^ 64 = 1 := by
        have h1 : 1 ≤ d / 2 ^ 64 := (Nat.le_div_iff_mul_le (by omega)).mpr (by omega)
        have h2 : d / 2 ^ 64 < 2 := (Nat.div_lt_iff_lt_mul (by omega)).mpr (by omega)
        omega
      rw [this]; simp [hle]
    · rw [Nat.div_eq_of_lt (by omega : d < 2 ^ 64)]; simp [hle]
  · intro hM1
    have hA0 := hAddB.resolve_right fun h => hdAM ⟨h, hM1⟩
    have hS0 := hSubB.resolve_right fun h => hdSM ⟨h, hM1⟩
    have hD0 := hDivB.resolve_right fun h => hdMD ⟨hM1, h⟩
    have ⟨haLt, hbLt⟩ := hMulIn hM1
    have hpLt : FieldModel.toNat a * FieldModel.toNat b < 2 ^ 128 := by
      simpa [← Nat.pow_add] using Nat.mul_lt_mul_of_lt_of_lt haLt hbLt
    have heq : lo + pow2 64 * hi = (((FieldModel.toNat a * FieldModel.toNat b : Nat) : F)) := by
      have h1 := hmul (by rw [hM1]; exact one_ne_zero)
      simp only [hA0, hS0, hM1, hD0, zero_add, add_zero, one_mul, Nat.cast_mul,
        FieldModel.cast_toNat] at h1 ⊢
      exact h1
    exact (u64_limb_carry_unique hmod hloLt hhiLt hpLt heq).1
  · intro hD1
    have hA0 := hAddB.resolve_right fun h => hdAD ⟨h, hD1⟩
    have hS0 := hSubB.resolve_right fun h => hdSD ⟨h, hD1⟩
    have hM0 := hMulB.resolve_right fun h => hdMD ⟨h, hD1⟩
    have ⟨haLt, hbPos, hbLt⟩ := hDivIn hD1
    have hdiffLt : FieldModel.toNat (b - 1 - hi) < 2 ^ 64 := by
      simpa [hD1, ↓reduceIte, one_mul] using hdiffDivLt
    have hdivEq : lo * b + hi = a := by
      have h1 := hdiv (by rw [hD1]; exact one_ne_zero)
      simp only [hA0, hS0, hM0, hD1, zero_add, add_zero, one_mul, ↓reduceIte] at h1
      exact h1
    exact u64DivRem_arith_unique hmod hbPos hbLt hloLt hhiLt hdiffLt hdivEq

private def u64ArithPoolTail
    (actAdd actSub actMul actDiv aSafe bSafe0 subASafe subBSafe bDivSafe : Lin F)
    (w : Vector (Lin F) 3) : Circuit F H (Lin F × Lin F × Lin F) := do
  let lo := w[0]
  let hi := w[1]
  let topBit := w[2]
  let _ ← toBits 64 lo
  let _ ← toBits 64 hi
  let diffDiv ← mul actDiv (bDivSafe - 1 - hi)
  let _ ← toBits 64 diffDiv
  assertBool topBit "u64ArithPool topBit"
  condAssertEq actAdd (lo + .scale (pow2 64) topBit) (aSafe + bSafe0) "u64ArithPool add"
  condAssertEq actSub (lo + .scale (pow2 64) topBit)
    (subASafe + .const (pow2 64) - subBSafe) "u64ArithPool subCmp"
  let prod ← mul aSafe bSafe0
  condAssertEq actMul (lo + .scale (pow2 64) hi) prod "u64ArithPool mul"
  let qb ← mul lo bDivSafe
  condAssertEq actDiv (qb + hi) aSafe "u64ArithPool divMod"
  pure (lo, hi, topBit)

private theorem u64ArithPool_tail_triple (hmod : 2 ^ 129 ≤ FieldModel.modulus F)
    (actAdd actSub actMul actDiv a b subA subB aSafe bSafe0 subASafe subBSafe bDivSafe : Lin F)
    (w : Vector (Lin F) 3)
    (post : (Lin F × Lin F × Lin F) → CMode F H → Nat → Prop) (eposts : Std.WP.EStackEnd) :
    Std.WP.Triple (Prog := Circuit F H (Lin F × Lin F × Lin F))
      (u64ArithPoolTail actAdd actSub actMul actDiv aSafe bSafe0 subASafe subBSafe bDivSafe w)
      (fun (mode : CMode F H) (n : Nat) =>
        (match mode with
        | .sound env =>
            (u64ArithPoolSpec (F := F) (H := H)).pre
              ((actAdd.eval env, actSub.eval env, actMul.eval env, actDiv.eval env),
               (a.eval env, b.eval env, subA.eval env, subB.eval env)) ∧
            aSafe.eval env = (actAdd + actSub + actMul + actDiv).eval env * a.eval env ∧
            bSafe0.eval env = (actAdd + actSub + actMul + actDiv).eval env * b.eval env ∧
            subASafe.eval env = actSub.eval env * subA.eval env ∧
            subBSafe.eval env = actSub.eval env * subB.eval env ∧
            bDivSafe.eval env = (if actDiv.eval env = 1 then b.eval env else (1 : Lin F).eval env)
        | .complete _ env =>
            (u64ArithPoolSpec (F := F) (H := H)).pre
              ((actAdd.eval env, actSub.eval env, actMul.eval env, actDiv.eval env),
               (a.eval env, b.eval env, subA.eval env, subB.eval env)) ∧
            aSafe.eval env = (actAdd + actSub + actMul + actDiv).eval env * a.eval env ∧
            bSafe0.eval env = (actAdd + actSub + actMul + actDiv).eval env * b.eval env ∧
            subASafe.eval env = actSub.eval env * subA.eval env ∧
            subBSafe.eval env = actSub.eval env * subB.eval env ∧
            bDivSafe.eval env = (if actDiv.eval env = 1 then b.eval env else (1 : Lin F).eval env) ∧
            FieldModel.toNat (w[0].eval env) < 2 ^ 64 ∧
            FieldModel.toNat (w[1].eval env) < 2 ^ 64 ∧
            FieldModel.toNat (actDiv.eval env * ((if actDiv.eval env = 1 then b.eval env else (1 : F)) - (1 : F) - w[1].eval env)) < 2 ^ 64 ∧
            IsBool (w[2].eval env) ∧
            (actAdd.eval env ≠ 0 → w[0].eval env + pow2 64 * w[2].eval env =
              (actAdd.eval env + actSub.eval env + actMul.eval env + actDiv.eval env) * a.eval env +
              (actAdd.eval env + actSub.eval env + actMul.eval env + actDiv.eval env) * b.eval env) ∧
            (actSub.eval env ≠ 0 → w[0].eval env + pow2 64 * w[2].eval env =
              actSub.eval env * subA.eval env + pow2 64 - actSub.eval env * subB.eval env) ∧
            (actMul.eval env ≠ 0 → w[0].eval env + pow2 64 * w[1].eval env =
              ((actAdd.eval env + actSub.eval env + actMul.eval env + actDiv.eval env) * a.eval env) *
              ((actAdd.eval env + actSub.eval env + actMul.eval env + actDiv.eval env) * b.eval env)) ∧
            (actDiv.eval env ≠ 0 → w[0].eval env * (if actDiv.eval env = 1 then b.eval env else 1) + w[1].eval env =
              (actAdd.eval env + actSub.eval env + actMul.eval env + actDiv.eval env) * a.eval env)
        | .causal b' =>
            Lin.wfBelow b' n actAdd ∧ Lin.wfBelow b' n actSub ∧
            Lin.wfBelow b' n actMul ∧ Lin.wfBelow b' n actDiv ∧
            Lin.wfBelow b' n aSafe ∧ Lin.wfBelow b' n bSafe0 ∧
            Lin.wfBelow b' n subASafe ∧ Lin.wfBelow b' n subBSafe ∧
            Lin.wfBelow b' n bDivSafe ∧
            ∀ i (hi : i < 3), Lin.wfBelow b' n w[i]) ∧
        ∀ out m, n ≤ m →
          (match mode with
          | .sound env | .complete _ env =>
              (u64ArithPoolSpec (F := F) (H := H)).post
                ((actAdd.eval env, actSub.eval env, actMul.eval env, actDiv.eval env),
                 (a.eval env, b.eval env, subA.eval env, subB.eval env))
                (evalShape (In := Triple Single Single Single) env out)
          | .causal b' =>
              AllWires.all (T := Triple Single Single Single) (Lin.wfBelow b' m) out) →
          post out mode m)
      post eposts := by
  have hmod64 : 2 ^ 64 ≤ FieldModel.modulus F := Nat.le_trans two_pow_64_le_129 hmod
  unfold u64ArithPoolTail
  dsimp only
  sym =>
    vcgen [(toBits_relocVerified_canonical 64 hmod64).spec]
    all_goals tactic =>
      split_cmode
      all_goals
        try simp only [toBitsCanonicalSpec, true_and] at *
        first
        | done
        | (obtain ⟨⟨_, _, _, _, _, _, _, _, _, _⟩, _⟩ :=
             ‹(Lin.wfBelow _ _ actAdd ∧ Lin.wfBelow _ _ actSub ∧
              Lin.wfBelow _ _ actMul ∧ Lin.wfBelow _ _ actDiv ∧
              Lin.wfBelow _ _ aSafe ∧ Lin.wfBelow _ _ bSafe0 ∧
              Lin.wfBelow _ _ subASafe ∧ Lin.wfBelow _ _ subBSafe ∧
              Lin.wfBelow _ _ bDivSafe ∧ _) ∧ _›
           solve_wfBelow_atom)
        | (obtain ⟨⟨_, haS, hbS0, hsAS, hsBS, hbDS, h1, h2, h3, h4, h5, h6, h7, h8⟩, _⟩ :=
             ‹((u64ArithPoolSpec (F := F) (H := H)).pre _ ∧ _) ∧ _›
           first
           | exact h1
           | exact h2
           | (have hdd := ‹Lin.eval _ diffDiv = _›
              simp only [hdd, Lin.eval_sub, hbDS, Lin.eval_one]; exact h3)
           | exact h4
           | (intro hne; simp only [Lin.eval_add, Lin.eval_scale, haS, hbS0]; exact h5 hne)
           | (intro hne; simp only [Lin.eval_add, Lin.eval_sub, Lin.eval_const, Lin.eval_scale,
                hsAS, hsBS]; exact h6 hne)
           | (intro hne; have hprod := ‹Lin.eval _ prod = _›
              simp only [Lin.eval_add, Lin.eval_scale, hprod, haS, hbS0]; exact h7 hne)
           | (intro hne; have hqb := ‹Lin.eval _ qb = _›
              simp only [Lin.eval_add, hqb, haS, hbDS, Lin.eval_one]; exact h8 hne))
        | (obtain ⟨hwf, hcont⟩ :=
             ‹(Lin.wfBelow _ _ actAdd ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _) ∧ _›
           apply hcont (w[0], w[1], w[2]) _ (by omega)
           obtain ⟨_, _, _, _, _, _, _, _, _, _⟩ := hwf
           refine ⟨?_, ?_, ?_⟩ <;> solve_wfBelow_atom)
        | (obtain ⟨⟨hpre, haS, hbS0, hsAS, hsBS, hbDS, _⟩, hcont⟩ :=
             ‹((u64ArithPoolSpec (F := F) (H := H)).pre _ ∧ _) ∧ _›
           have hdd := ‹Lin.eval _ diffDiv = _›
           have hprod := ‹Lin.eval _ prod = _›
           have hqb := ‹Lin.eval _ qb = _›
           have hloLt := (‹_ ∧ FieldModel.toNat (w[0].eval _) < 2 ^ 64 ∧ _›).2.1
           have hhiLt := (‹_ ∧ FieldModel.toNat (w[1].eval _) < 2 ^ 64 ∧ _›).2.1
           have hdiffLt := (‹_ ∧ FieldModel.toNat (diffDiv.eval _) < 2 ^ 64 ∧ _›).2.1
           have htopB := ‹IsBool (w[2].eval _)›
           have hadd := ‹¬actAdd.eval _ = 0 → _›
           have hsub := ‹¬actSub.eval _ = 0 → _›
           have hmul := ‹¬actMul.eval _ = 0 → _›
           have hdiv := ‹¬actDiv.eval _ = 0 → _›
           simp only [hdd, Lin.eval_sub, Lin.eval_one, hbDS] at hdiffLt
           simp only [Lin.eval_add, Lin.eval_scale, haS, hbS0] at hadd
           simp only [Lin.eval_add, Lin.eval_sub, Lin.eval_const, Lin.eval_scale, hsAS, hsBS] at hsub
           simp only [Lin.eval_add, Lin.eval_scale, hprod, haS, hbS0] at hmul
           simp only [Lin.eval_add, hqb, haS, hbDS, Lin.eval_one] at hdiv
           exact hcont (w[0], w[1], w[2]) _ (by omega)
             (u64ArithPool_sound_post (H := H) hmod hpre hloLt hhiLt hdiffLt htopB hadd hsub hmul hdiv))
        | (obtain ⟨⟨hpre, haS, hbS0, hsAS, hsBS, hbDS⟩, hcont⟩ :=
             ‹((u64ArithPoolSpec (F := F) (H := H)).pre _ ∧ _) ∧ _›
           have hdd := ‹Lin.eval _ diffDiv = _›
           have hprod := ‹Lin.eval _ prod = _›
           have hqb := ‹Lin.eval _ qb = _›
           have hloLt := (‹_ ∧ FieldModel.toNat (w[0].eval _) < 2 ^ 64 ∧ _›).2.1
           have hhiLt := (‹_ ∧ FieldModel.toNat (w[1].eval _) < 2 ^ 64 ∧ _›).2.1
           have hdiffLt := (‹_ ∧ FieldModel.toNat (diffDiv.eval _) < 2 ^ 64 ∧ _›).2.1
           have htopB := ‹IsBool (w[2].eval _)›
           have hadd := ‹¬actAdd.eval _ = 0 → _›
           have hsub := ‹¬actSub.eval _ = 0 → _›
           have hmul := ‹¬actMul.eval _ = 0 → _›
           have hdiv := ‹¬actDiv.eval _ = 0 → _›
           simp only [hdd, Lin.eval_sub, Lin.eval_one, hbDS] at hdiffLt
           simp only [Lin.eval_add, Lin.eval_scale, haS, hbS0] at hadd
           simp only [Lin.eval_add, Lin.eval_sub, Lin.eval_const, Lin.eval_scale, hsAS, hsBS] at hsub
           simp only [Lin.eval_add, Lin.eval_scale, hprod, haS, hbS0] at hmul
           simp only [Lin.eval_add, hqb, haS, hbDS, Lin.eval_one] at hdiv
           exact hcont (w[0], w[1], w[2]) _ (by omega)
             (u64ArithPool_sound_post (H := H) hmod hpre hloLt hhiLt hdiffLt htopB hadd hsub hmul hdiv))

private def u64ArithPoolGen
    (actAdd actSub actMul actDiv aSafe bSafe0 subASafe subBSafe bDivSafe : F) : Vector F 3 :=
  let aN := PrimeField.toNat aSafe
  let bN := PrimeField.toNat bSafe0
  if actAdd = 1 then
    #v[(((aN + bN) % 2 ^ 64 : Nat) : F), 0, (((aN + bN) / 2 ^ 64 : Nat) : F)]
  else if actSub = 1 then
    let sA := PrimeField.toNat subASafe
    let sB := PrimeField.toNat subBSafe
    let d := sA + 2 ^ 64 - sB
    #v[((d % 2 ^ 64 : Nat) : F), 0, ((d / 2 ^ 64 : Nat) : F)]
  else if actMul = 1 then
    let p := aN * bN
    #v[((p % 2 ^ 64 : Nat) : F), ((p / 2 ^ 64 : Nat) : F), 0]
  else if actDiv = 1 then
    let bD := PrimeField.toNat bDivSafe
    if bD = 0 then #v[0, 0, 0]
    else #v[((aN / bD : Nat) : F), ((aN % bD : Nat) : F), 0]
  else
    #v[0, 0, 0]

private theorem u64ArithPoolGen_congr
    {a1 a2 s1 s2 m1 m2 d1 d2 x1 x2 y1 y2 u1 u2 v1 v2 b1 b2 : F}
    (ha : a1 = a2) (hs : s1 = s2) (hm : m1 = m2) (hd : d1 = d2)
    (hx : x1 = x2) (hy : y1 = y2) (hu : u1 = u2) (hv : v1 = v2) (hb : b1 = b2) :
    u64ArithPoolGen a1 s1 m1 d1 x1 y1 u1 v1 b1 =
    u64ArithPoolGen a2 s2 m2 d2 x2 y2 u2 v2 b2 := by
  subst ha hs hm hd hx hy hu hv hb; rfl

private theorem u64ArithPool_witness_facts_gen (hmod : 2 ^ 129 ≤ FieldModel.modulus F)
    {actAdd actSub actMul actDiv a b subA subB aSafe bSafe0 subASafe subBSafe bDivSafe w0 w1 w2 : F}
    (hpre : (u64ArithPoolSpec (F := F) (H := H)).pre
      ((actAdd, actSub, actMul, actDiv), (a, b, subA, subB)))
    (haS : aSafe = (actAdd + actSub + actMul + actDiv) * a)
    (hbS0 : bSafe0 = (actAdd + actSub + actMul + actDiv) * b)
    (hsAS : subASafe = actSub * subA)
    (hsBS : subBSafe = actSub * subB)
    (hbDS : bDivSafe = if actDiv = 1 then b else 1)
    (h0 : w0 = (u64ArithPoolGen actAdd actSub actMul actDiv aSafe bSafe0 subASafe subBSafe bDivSafe)[0])
    (h1 : w1 = (u64ArithPoolGen actAdd actSub actMul actDiv aSafe bSafe0 subASafe subBSafe bDivSafe)[1])
    (h2 : w2 = (u64ArithPoolGen actAdd actSub actMul actDiv aSafe bSafe0 subASafe subBSafe bDivSafe)[2]) :
    FieldModel.toNat w0 < 2 ^ 64 ∧
    FieldModel.toNat w1 < 2 ^ 64 ∧
    FieldModel.toNat (actDiv * ((if actDiv = 1 then b else 1) - 1 - w1)) < 2 ^ 64 ∧
    IsBool w2 ∧
    (actAdd ≠ 0 → w0 + pow2 64 * w2 =
      (actAdd + actSub + actMul + actDiv) * a + (actAdd + actSub + actMul + actDiv) * b) ∧
    (actSub ≠ 0 → w0 + pow2 64 * w2 = actSub * subA + pow2 64 - actSub * subB) ∧
    (actMul ≠ 0 → w0 + pow2 64 * w1 =
      ((actAdd + actSub + actMul + actDiv) * a) * ((actAdd + actSub + actMul + actDiv) * b)) ∧
    (actDiv ≠ 0 → w0 * (if actDiv = 1 then b else 1) + w1 = (actAdd + actSub + actMul + actDiv) * a) := by
  subst haS hbS0 hsAS hsBS hbDS
  unfold u64ArithPoolGen at h0 h1 h2
  simp only [FieldModel.primeField_toNat] at h0 h1 h2
  exact u64ArithPool_witness_facts (H := H) hmod hpre ⟨h0, h1, h2⟩

private theorem u64ArithPool_eq_split
    (actAdd actSub actMul actDiv a b subA subB : Lin F) :
    u64ArithPool (H := H) actAdd actSub actMul actDiv a b subA subB =
    scope "u64ArithPool" (do
      Lurk.guard (2 ^ 129 ≤ PrimeField.modulus F)
        s!"u64ArithPool: 2^129 exceeds field modulus {PrimeField.modulus F}"
      let activeAny := actAdd + actSub + actMul + actDiv
      let aSafe ← mul activeAny a
      let bSafe0 ← mul activeAny b
      let subASafe ← mul actSub subA
      let subBSafe ← mul actSub subB
      let bDivSafe ← select actDiv b 1
      let w ← allocN 3 fun _ env =>
        u64ArithPoolGen (actAdd.eval env) (actSub.eval env) (actMul.eval env) (actDiv.eval env)
          (aSafe.eval env) (bSafe0.eval env) (subASafe.eval env) (subBSafe.eval env)
          (bDivSafe.eval env)
      u64ArithPoolTail actAdd actSub actMul actDiv aSafe bSafe0 subASafe subBSafe bDivSafe w) := rfl

theorem u64ArithPool_relocVerified (hmod : 2 ^ 129 ≤ FieldModel.modulus F) :
    (u64ArithPoolSpec (F := F) (H := H)).RelocVerified
      (fun inp => u64ArithPool (H := H) inp.1.1 inp.1.2.1 inp.1.2.2.1 inp.1.2.2.2
        inp.2.1 inp.2.2.1 inp.2.2.2.1 inp.2.2.2.2) := by
  apply cwp_to_relocVerified
  intro ⟨⟨actAdd, actSub, actMul, actDiv⟩, ⟨a, b, subA, subB⟩⟩
  dsimp only
  rw [u64ArithPool_eq_split]
  sym =>
    vcgen [u64ArithPool_tail_triple hmod actAdd actSub actMul actDiv a b subA subB]
    case vc1 =>
      tactic =>
        split_cmode
        simp only [FieldModel.primeField_modulus, decide_eq_true_eq]
        exact hmod
    case vc2 | vc3 | vc4 | vc5 =>
      tactic =>
        split_cmode
        · obtain ⟨⟨_, _, _, _⟩, _, _, _, _⟩ :=
            ‹(Lin.wfBelow _ _ actAdd ∧ _) ∧ _›
          try dsimp only [activeAny]
          refine ⟨?_, ?_⟩ <;> solve_wfBelow_atom
        · obtain ⟨⟨_, _, _, _⟩, _, _, _, _⟩ :=
            ‹(Lin.wfBelow _ _ actAdd ∧ _) ∧ _›
          try dsimp only [activeAny]
          refine ⟨?_, ?_⟩ <;> solve_wfBelow_atom
    case vc6 =>
      tactic =>
        split_cmode
        · exact (‹(u64ArithPoolSpec (F := F) (H := H)).pre _› : _).2.2.2.1
        · exact (‹(u64ArithPoolSpec (F := F) (H := H)).pre _ ∧ _›).1.2.2.2.1
        · obtain ⟨⟨_, _, _, _⟩, _, _, _, _⟩ :=
            ‹(Lin.wfBelow _ _ actAdd ∧ _) ∧ _›
          refine ⟨?_, ?_, ?_⟩ <;> solve_wfBelow_atom
        · obtain ⟨⟨_, _, _, _⟩, _, _, _, _⟩ :=
            ‹(Lin.wfBelow _ _ actAdd ∧ _) ∧ _›
          refine ⟨?_, ?_, ?_⟩ <;> solve_wfBelow_atom
    case vc7 =>
      tactic =>
        split_cmode
        · intro _h _e₁ _e₂ _hagree
          obtain ⟨⟨_, _, _, _⟩, _, _, _, _⟩ :=
            ‹(Lin.wfBelow _ _ actAdd ∧ _) ∧ _›
          have heq : ∀ l : Lin F, l.wfBelow false _ → l.eval _e₁ = l.eval _e₂ :=
            fun l hl => genWf_eval_eq_false hl _hagree
          exact u64ArithPoolGen_congr
            (heq actAdd (by solve_wfBelow_atom)) (heq actSub (by solve_wfBelow_atom))
            (heq actMul (by solve_wfBelow_atom)) (heq actDiv (by solve_wfBelow_atom))
            (heq aSafe (by solve_wfBelow_atom)) (heq bSafe0 (by solve_wfBelow_atom))
            (heq subASafe (by solve_wfBelow_atom)) (heq subBSafe (by solve_wfBelow_atom))
            (heq bDivSafe (by solve_wfBelow_atom))
        · intro _h _e₁ _e₂ _hagree
          obtain ⟨⟨_, _, _, _⟩, _, _, _, _⟩ :=
            ‹(Lin.wfBelow _ _ actAdd ∧ _) ∧ _›
          have heq : ∀ l : Lin F, l.wfBelow true _ → l.eval _e₁ = l.eval _e₂ :=
            fun l hl => genWf_eval_eq_true hl _hagree
          exact u64ArithPoolGen_congr
            (heq actAdd (by solve_wfBelow_atom)) (heq actSub (by solve_wfBelow_atom))
            (heq actMul (by solve_wfBelow_atom)) (heq actDiv (by solve_wfBelow_atom))
            (heq aSafe (by solve_wfBelow_atom)) (heq bSafe0 (by solve_wfBelow_atom))
            (heq subASafe (by solve_wfBelow_atom)) (heq subBSafe (by solve_wfBelow_atom))
            (heq bDivSafe (by solve_wfBelow_atom))
    case vc8 =>
      tactic =>
        split_cmode
        · exact ⟨‹(u64ArithPoolSpec (F := F) (H := H)).pre _›,
            ‹Lin.eval _ aSafe = _›, ‹Lin.eval _ bSafe0 = _›,
            ‹Lin.eval _ subASafe = _›, ‹Lin.eval _ subBSafe = _›, ‹Lin.eval _ bDivSafe = _›⟩
        · have hpre := (‹(u64ArithPoolSpec (F := F) (H := H)).pre _ ∧ _›).1
          obtain ⟨hGen, _⟩ := ‹(∀ i (hi : i < 3), _) ∧ _›
          have haS := ‹Lin.eval _ aSafe = _›
          have hbS0 := ‹Lin.eval _ bSafe0 = _›
          have hsAS := ‹Lin.eval _ subASafe = _›
          have hsBS := ‹Lin.eval _ subBSafe = _›
          have hbDS := ‹Lin.eval _ bDivSafe = _›
          have haS' := haS
          simp only [activeAny, Lin.eval_add] at haS'
          have hbS0' := hbS0
          simp only [activeAny, Lin.eval_add] at hbS0'
          have hbDS' := hbDS
          simp only [Lin.eval_one] at hbDS'
          have hwf := u64ArithPool_witness_facts_gen (H := H) hmod hpre
            haS' hbS0' hsAS hsBS hbDS' (hGen 0 (by omega)) (hGen 1 (by omega)) (hGen 2 (by omega))
          exact ⟨hpre, haS, hbS0, hsAS, hsBS, hbDS, hwf⟩
        · obtain ⟨⟨_, _, _, _⟩, _, _, _, _⟩ :=
            ‹(Lin.wfBelow _ _ actAdd ∧ _) ∧ _›
          refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
          · solve_wfBelow_atom
          · solve_wfBelow_atom
          · solve_wfBelow_atom
          · solve_wfBelow_atom
          · solve_wfBelow_atom
          · solve_wfBelow_atom
          · solve_wfBelow_atom
          · solve_wfBelow_atom
          · solve_wfBelow_atom
          · assumption
        · obtain ⟨⟨_, _, _, _⟩, _, _, _, _⟩ :=
            ‹(Lin.wfBelow _ _ actAdd ∧ _) ∧ _›
          refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
          · solve_wfBelow_atom
          · solve_wfBelow_atom
          · solve_wfBelow_atom
          · solve_wfBelow_atom
          · solve_wfBelow_atom
          · solve_wfBelow_atom
          · solve_wfBelow_atom
          · solve_wfBelow_atom
          · solve_wfBelow_atom
          · assumption
    case vc9 =>
      tactic =>
        split_cmode <;> assumption

theorem u64ArithPool_verified (hmod : 2 ^ 129 ≤ FieldModel.modulus F) :
    (u64ArithPoolSpec (F := F) (H := H)).Verified
      (fun inp => u64ArithPool (H := H) inp.1.1 inp.1.2.1 inp.1.2.2.1 inp.1.2.2.2
        inp.2.1 inp.2.2.1 inp.2.2.2.1 inp.2.2.2.2) :=
  (u64ArithPool_relocVerified hmod).verified

theorem u64ArithPool_implements (hmod : 2 ^ 129 ≤ FieldModel.modulus F) :
    (u64ArithPoolSpec (F := F) (H := H)).Implements
      (fun inp => u64ArithPool (H := H) inp.1.1 inp.1.2.1 inp.1.2.2.1 inp.1.2.2.2
        inp.2.1 inp.2.2.1 inp.2.2.2.1 inp.2.2.2.2) :=
  (u64ArithPool_relocVerified hmod).implements

theorem u64ArithPool_sound :
    (u64ArithPoolSpec (F := F) (H := H)).Sound
      (fun inp => u64ArithPool (H := H) inp.1.1 inp.1.2.1 inp.1.2.2.1 inp.1.2.2.2
        inp.2.1 inp.2.2.1 inp.2.2.2.1 inp.2.2.2.2) := by
  intro n env inp hpre hc
  by_cases hmod : 2 ^ 129 ≤ FieldModel.modulus F
  · exact (u64ArithPool_relocVerified hmod).sound n env inp hpre hc
  · dsimp only [u64ArithPool] at hc
    simp only [constraintsHold_scope, FieldModel.primeField_modulus, decide_eq_false hmod,
      guard_false, Circuit.constraintsHold_bind_eq, ops_fail, constraintsHold_fail, false_and] at hc

theorem u64ArithPool_complete (hmod : 2 ^ 129 ≤ FieldModel.modulus F) :
    (u64ArithPoolSpec (F := F) (H := H)).Complete
      (fun inp => u64ArithPool (H := H) inp.1.1 inp.1.2.1 inp.1.2.2.1 inp.1.2.2.2
        inp.2.1 inp.2.2.1 inp.2.2.2.1 inp.2.2.2.2) :=
  (u64ArithPool_relocVerified hmod).complete

theorem u64ArithPool_causal (hmod : 2 ^ 129 ≤ FieldModel.modulus F) :
    GadgetCausal (F := F) (H := H)
      (In := Both (Quad Single Single Single Single) (Quad Single Single Single Single))
      (Out := Triple Single Single Single)
      (fun inp => u64ArithPool (H := H) inp.1.1 inp.1.2.1 inp.1.2.2.1 inp.1.2.2.2
        inp.2.1 inp.2.2.1 inp.2.2.2.1 inp.2.2.2.2) :=
  (u64ArithPool_relocVerified hmod).causal

end PooledProofs

/-! ## Conditional Value Well-Formedness Gadgets (`AUD-26`, Single-Pass `RelocVerified`) -/

section ValWellFormedProofs

variable {F H : Type} [FieldModel F]

/-- Specification of `condAssertValTag`: when `active = 1`, enforces `toNat tag < 8`. -/
def condAssertValTagSpec : Spec F H Pair UnitShape where
  pre at_ := IsBool at_.1
  advice _ at_ := at_.1 = 1 → FieldModel.toNat at_.2 < 8
  post at_ _ := at_.1 = 1 → FieldModel.toNat at_.2 < 8

theorem condAssertValTag_relocVerified (hmod : 2 ^ 3 ≤ FieldModel.modulus F) :
    (condAssertValTagSpec (F := F) (H := H)).RelocVerified
      (fun at_ => condAssertValTag (H := H) at_.1 at_.2) := by
  apply cwp_to_relocVerified
  intro ⟨active, tag⟩
  unfold condAssertValTag
  sym =>
    vcgen [(toBits_relocVerified_canonical 3 hmod).spec]
    all_goals tactic =>
      split_cmode
      all_goals
        first
        | (simp only [FieldModel.primeField_modulus, decide_eq_true_eq]; exact hmod)
        | (try simp only [condAssertValTagSpec, toBitsCanonicalSpec, FieldModel.primeField_modulus,
             decide_eq_true_eq, true_and] at *
           first
           | done
           | grind (splits := 0)
           | (obtain ⟨hB, hImp⟩ := ‹IsBool (active.eval _) ∧ _›
              rcases hB with h0 | h1
              · simp [*]
              · have hlt := hImp h1
                simp only [*, one_mul]; exact hlt))

theorem condAssertValTag_verified (hmod : 2 ^ 3 ≤ FieldModel.modulus F) :
    (condAssertValTagSpec (F := F) (H := H)).Verified
      (fun at_ => condAssertValTag (H := H) at_.1 at_.2) :=
  (condAssertValTag_relocVerified hmod).verified

theorem condAssertValTag_implements (hmod : 2 ^ 3 ≤ FieldModel.modulus F) :
    (condAssertValTagSpec (F := F) (H := H)).Implements
      (fun at_ => condAssertValTag (H := H) at_.1 at_.2) :=
  (condAssertValTag_relocVerified hmod).implements

theorem condAssertValTag_sound (hmod : 2 ^ 3 ≤ FieldModel.modulus F) :
    (condAssertValTagSpec (F := F) (H := H)).Sound
      (fun at_ => condAssertValTag (H := H) at_.1 at_.2) :=
  (condAssertValTag_relocVerified hmod).sound

theorem condAssertValTag_complete (hmod : 2 ^ 3 ≤ FieldModel.modulus F) :
    (condAssertValTagSpec (F := F) (H := H)).Complete
      (fun at_ => condAssertValTag (H := H) at_.1 at_.2) :=
  (condAssertValTag_relocVerified hmod).complete

theorem condAssertValTag_causal (hmod : 2 ^ 3 ≤ FieldModel.modulus F) :
    GadgetCausal (F := F) (H := H) (In := Pair) (Out := UnitShape)
      (fun at_ => condAssertValTag (H := H) at_.1 at_.2) :=
  (condAssertValTag_relocVerified hmod).causal

/-- Specification of `condAssertNilCanon`: when `active = 1` and `p.tag = 0`, enforces
`p.hash = 0`. -/
def condAssertNilCanonSpec : Spec F H (Both Single Ptr) UnitShape where
  pre ap := IsBool ap.1
  advice _ ap := ap.1 = 1 → ap.2.tag = 0 → ap.2.hash = 0
  post ap _ := ap.1 = 1 → ap.2.tag = 0 → ap.2.hash = 0

theorem condAssertNilCanon_relocVerified :
    (condAssertNilCanonSpec (F := F) (H := H)).RelocVerified
      (fun ap => condAssertNilCanon (H := H) ap.1 ap.2) := by
  apply cwp_to_relocVerified
  intro ⟨active, p⟩
  unfold condAssertNilCanon
  sym =>
    vcgen
    all_goals tactic =>
      split_cmode
      all_goals
        try simp only [condAssertNilCanonSpec, IsBool] at *
        first | done | grind

theorem condAssertNilCanon_verified :
    (condAssertNilCanonSpec (F := F) (H := H)).Verified
      (fun ap => condAssertNilCanon (H := H) ap.1 ap.2) :=
  condAssertNilCanon_relocVerified.verified

theorem condAssertNilCanon_implements :
    (condAssertNilCanonSpec (F := F) (H := H)).Implements
      (fun ap => condAssertNilCanon (H := H) ap.1 ap.2) :=
  condAssertNilCanon_relocVerified.implements

theorem condAssertNilCanon_sound :
    (condAssertNilCanonSpec (F := F) (H := H)).Sound
      (fun ap => condAssertNilCanon (H := H) ap.1 ap.2) :=
  condAssertNilCanon_relocVerified.sound

theorem condAssertNilCanon_complete :
    (condAssertNilCanonSpec (F := F) (H := H)).Complete
      (fun ap => condAssertNilCanon (H := H) ap.1 ap.2) :=
  condAssertNilCanon_relocVerified.complete

theorem condAssertNilCanon_causal :
    GadgetCausal (F := F) (H := H) (In := Both Single Ptr) (Out := UnitShape)
      (fun ap => condAssertNilCanon (H := H) ap.1 ap.2) :=
  condAssertNilCanon_relocVerified.causal

/-- Specification of `condU64HashGate`: returns `p.hash` when `active = 1 ∧ p.tag = u64Tag`,
and `0` otherwise. -/
def condU64HashGateSpec (u64Tag : F) : Spec F H (Both Single Ptr) Single where
  pre ap := IsBool ap.1
  post ap out := out = if ap.1 = 1 ∧ ap.2.tag = u64Tag then ap.2.hash else 0

theorem condU64HashGate_relocVerified (u64Tag : F) :
    (condU64HashGateSpec (F := F) (H := H) u64Tag).RelocVerified
      (fun ap => condU64HashGate (H := H) ap.1 u64Tag ap.2) := by
  apply cwp_to_relocVerified
  intro ⟨active, p⟩
  unfold condU64HashGate
  sym =>
    vcgen
    all_goals tactic =>
      split_cmode
      all_goals
        try simp only [condU64HashGateSpec, IsBool] at *
        first | done | grind

theorem condU64HashGate_verified (u64Tag : F) :
    (condU64HashGateSpec (F := F) (H := H) u64Tag).Verified
      (fun ap => condU64HashGate (H := H) ap.1 u64Tag ap.2) :=
  (condU64HashGate_relocVerified u64Tag).verified

theorem condU64HashGate_implements (u64Tag : F) :
    (condU64HashGateSpec (F := F) (H := H) u64Tag).Implements
      (fun ap => condU64HashGate (H := H) ap.1 u64Tag ap.2) :=
  (condU64HashGate_relocVerified u64Tag).implements

theorem condU64HashGate_sound (u64Tag : F) :
    (condU64HashGateSpec (F := F) (H := H) u64Tag).Sound
      (fun ap => condU64HashGate (H := H) ap.1 u64Tag ap.2) :=
  (condU64HashGate_relocVerified u64Tag).sound

theorem condU64HashGate_complete (u64Tag : F) :
    (condU64HashGateSpec (F := F) (H := H) u64Tag).Complete
      (fun ap => condU64HashGate (H := H) ap.1 u64Tag ap.2) :=
  (condU64HashGate_relocVerified u64Tag).complete

theorem condU64HashGate_causal (u64Tag : F) :
    GadgetCausal (F := F) (H := H) (In := Both Single Ptr) (Out := Single)
      (fun ap => condU64HashGate (H := H) ap.1 u64Tag ap.2) :=
  (condU64HashGate_relocVerified u64Tag).causal

end ValWellFormedProofs

end LurkProofs.VM
