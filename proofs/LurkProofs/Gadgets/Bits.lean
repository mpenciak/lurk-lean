module

public import LurkProofs.Tactics
public import LurkProofs.Gadgets.Basic
public import LurkProofs.Gadgets.Bool
public import Lurk.Gadgets.Bits

/-!
# Single-pass 4-mode verification of bit decomposition and comparison gadgets

Verifies all gadgets in `Lurk/Gadgets/Bits.lean` via single-pass `Std.WP.Triple` / `RelocVerified`:
`fromBits`, `assertVecBool`, `toBitsUnchecked`, `toBits`, `lessThanConst`, `assertLessThanConst`,
`toBitsStrict`, `toBitsCanonical`, `lessThanUnchecked`, `lessThanChecked`, `lessThanConstFast`,
`assertLessThanConstFast`, `toBitsStrictFast`, and `toBitsCanonicalFast`.
-/

set_option experimental.vcgen true
@[expose] public section
namespace Lurk
open scoped Std.WP

attribute [lurk_circuit] evalShape_vec evalShape_vecOf evalShape_unit

variable {F H : Type} [FieldModel F]

/-! ## Binary arithmetic helpers on `Nat` and `Vector F k` -/

private theorem vector_getD_eq_getElem {α : Type} {k : Nat} (v : Vector α k) (i : Nat)
    (hi : i < k) (d : α) : v.getD i d = v[i] := by simp [Vector.getD, hi]
private theorem vector_map_getD {α β : Type} {k : Nat} (f : α → β) (v : Vector α k) (i : Nat)
    (hi : i < k) (d₁ : α) (d₂ : β) : (v.map f).getD i d₂ = f (v.getD i d₁) := by simp [Vector.getD, hi]
private theorem vec_getD_wfBelow {k : Nat} {noPub : Bool} {n : Nat} {bits : Vector (Lin F) k}
    (hb : ∀ (i : Nat) (hi : i < k), bits[i].wfBelow noPub n) (m : Nat) : (bits.getD m 0).wfBelow noPub n := by
  by_cases hm : m < k
  · rw [vector_getD_eq_getElem bits m hm 0]; exact hb m hm
  · simp [Vector.getD, Array.getD, hm]
private theorem fromBitsPrefix_wfBelow {k : Nat} {noPub : Bool} {n : Nat} {bits : Vector (Lin F) k}
    (hb : ∀ (i : Nat) (hi : i < k), bits[i].wfBelow noPub n) : ∀ m, (fromBitsPrefix bits m).wfBelow noPub n
  | 0 => by simp [fromBitsPrefix]
  | m + 1 => by simp only [fromBitsPrefix]; have := fromBitsPrefix_wfBelow hb m; have := vec_getD_wfBelow hb m; grind
private theorem sumBitsRange_wfBelow {k : Nat} {noPub : Bool} {n : Nat}
    (bits : Vector (Lin F) k) (start : Nat) (hb : ∀ (i : Nat) (hi : i < k), bits[i].wfBelow noPub n) :
    ∀ len, (sumBitsRange bits start len).wfBelow noPub n
  | 0 => by simp [sumBitsRange]
  | j + 1 => by simp only [sumBitsRange]; have := sumBitsRange_wfBelow bits start hb j; have := vec_getD_wfBelow hb (start + j); grind
private theorem evalShape_vec_eq_map_eval {k : Nat} (env : Env F) (bits : Vector (Lin F) k) :
    evalShape (In := Vec k) env bits = bits.map (Lin.eval env) := rfl

private theorem guard_reloc {In Out : Type → Type} [Shape In] [Shape Out]
    [AllWires In] [AllWires Out] [LawfulShape In] [LawfulShape Out]
    {S : Spec F H In Out} {g : In (Lin F) → Circuit F H (Out (Lin F))}
    {p : Bool} (hp : p = true) (msg : String) (hg : S.RelocVerified g) :
    S.RelocVerified (fun x => do guard p msg; g x) := by
  have hs := hg.spec
  apply cwp_to_relocVerified; intro x
  sym =>
    vcgen [hs]
    · tactic => clear hs; split_cmode; case complete => exact hp
    · tactic =>
        clear hs; split_cmode
        case sound | complete => grind
        case causal.false | causal.true => rename_i hle hpre _; exact LawfulShape.all_wfBelow_mono hle hpre
    · tactic => clear hs; split_cmode; all_goals exact ‹_›

theorem bitsPrefixNat_lt {k : Nat} (bits : Vector F k) : ∀ m, bitsPrefixNat bits m < 2 ^ m
  | 0 => by simp [bitsPrefixNat]
  | m + 1 => by have := bitsPrefixNat_lt bits m; simp only [bitsPrefixNat, Nat.pow_succ]; split_ifs <;> omega
theorem bitsToNat_lt {k : Nat} (bits : Vector F k) : bitsToNat bits < 2 ^ k := bitsPrefixNat_lt bits k

private theorem mod_pow2_succ (n m : Nat) :
    n % 2 ^ (m + 1) = n % 2 ^ m + (if n.testBit m then 1 else 0) * 2 ^ m := by
  rw [Nat.pow_succ, Nat.mod_mul, Nat.testBit_eq_decide_div_mod_eq]
  rcases (by omega : (n / 2 ^ m) % 2 = 0 ∨ (n / 2 ^ m) % 2 = 1) with h | h <;> simp [h]

theorem bitsPrefixNat_testBit {k : Nat} (bits : Vector F k) :
    ∀ m i, i < m → (bitsPrefixNat bits m).testBit i = decide (bits.getD i 0 = 1)
  | 0, _, hi => absurd hi (Nat.not_lt_zero _)
  | m + 1, i, hi => by
      have hN := bitsPrefixNat_lt bits m; simp only [bitsPrefixNat]
      by_cases him : i < m
      · rw [Nat.testBit_eq_decide_div_mod_eq, ← bitsPrefixNat_testBit bits m i him, Nat.testBit_eq_decide_div_mod_eq]
        have hm : 2 ^ m = 2 ^ i * (2 * 2 ^ (m - i - 1)) := by rw [← Nat.pow_succ', ← Nat.pow_add]; congr 1; omega
        set b := if bits.getD m 0 = 1 then 1 else 0
        rw [hm, show b * (2 ^ i * (2 * 2 ^ (m - i - 1))) = (b * (2 * 2 ^ (m - i - 1))) * 2 ^ i by ring,
          Nat.add_mul_div_right _ _ (Nat.two_pow_pos i), show b * (2 * 2 ^ (m - i - 1)) = 2 * (b * 2 ^ (m - i - 1)) by ring, Nat.add_mul_mod_self_left]
      · obtain rfl : i = m := by omega
        rw [Nat.testBit_eq_decide_div_mod_eq, Nat.add_mul_div_right _ _ (Nat.two_pow_pos i), Nat.div_eq_of_lt hN, Nat.zero_add]
        by_cases hb : bits.getD i 0 = 1 <;> simp [hb]

theorem bitsToNat_testBit {k : Nat} (bits : Vector F k) (i : Fin k) :
    (bitsToNat bits).testBit i.val = decide (bits[i] = 1) := by
  simpa [bitsToNat, vector_getD_eq_getElem bits i.val i.isLt 0] using bitsPrefixNat_testBit bits k i.val i.isLt
theorem bitsPrefixNat_of_testBit {k : Nat} (n : Nat) (bits : Vector F k)
    (hbits : ∀ i (hi : i < k), bits[i] = if n.testBit i then 1 else 0) :
    ∀ m, m ≤ k → bitsPrefixNat bits m = n % 2 ^ m
  | 0, _ => by simp [bitsPrefixNat, Nat.mod_one]
  | m + 1, hm => by
      simp only [bitsPrefixNat, bitsPrefixNat_of_testBit n bits hbits m (Nat.le_of_succ_le hm)]
      rw [vector_getD_eq_getElem bits m hm 0, hbits m hm, mod_pow2_succ]; cases n.testBit m <;> simp
theorem bitsToNat_of_testBit {k : Nat} (n : Nat) (hn : n < 2 ^ k) (bits : Vector F k)
    (hbits : ∀ i (hi : i < k), bits[i] = if n.testBit i then 1 else 0) : bitsToNat bits = n := by
  rw [bitsToNat, bitsPrefixNat_of_testBit n bits hbits k (Nat.le_refl k), Nat.mod_eq_of_lt hn]
theorem bits_eq_testBit_of_bitsToNat {k : Nat} (bits : Vector F k)
    (hbool : ∀ i : Fin k, IsBool bits[i]) (i : Fin k) :
    bits[i] = if (bitsToNat bits).testBit i.val then 1 else 0 := by
  rw [bitsToNat_testBit bits i]; rcases hbool i with h | h <;> simp [h]

/-! ## `fromBits` and `assertVecBool` -/

theorem fromBitsPrefix_eval {k : Nat} (env : Env F) (bits : Vector (Lin F) k) :
    ∀ m, m ≤ k → (∀ i, i < m → IsBool ((bits.getD i 0).eval env)) →
      (fromBitsPrefix bits m).eval env = ((bitsPrefixNat (bits.map (Lin.eval env)) m : Nat) : F)
  | 0, _, _ => by simp [fromBitsPrefix, bitsPrefixNat]
  | m + 1, hm, hbool => by
      have ih := fromBitsPrefix_eval env bits m (Nat.le_of_succ_le hm) (fun i hi => hbool i (Nat.lt_succ_of_lt hi))
      simp only [fromBitsPrefix, bitsPrefixNat, Lin.eval_add, Lin.eval_scale, ih, pow2,
        vector_map_getD (Lin.eval env) bits m hm 0 0]
      rcases hbool m (Nat.lt_succ_self m) with h | h <;> simp [h]

theorem fromBitsLin_eval {k : Nat} (env : Env F) (bits : Vector (Lin F) k)
    (hbool : ∀ i : Fin k, IsBool (bits[i].eval env)) :
    (fromBitsLin bits).eval env = ((bitsToNat (bits.map (Lin.eval env)) : Nat) : F) :=
  fromBitsPrefix_eval env bits k (Nat.le_refl k) fun i hi => by
    rw [vector_getD_eq_getElem bits i hi 0]; exact hbool ⟨i, hi⟩

/-- Linear recomposition of a boolean `k`-bit vector produces the field cast of `bitsToNat`. -/
def fromBitsSpec (k : Nat) : Spec F H (Vec k) Single where
  pre bits := ∀ i : Fin k, IsBool bits[i]
  post bits out := out = ((bitsToNat bits : Nat) : F)

theorem fromBits_relocVerified (k : Nat) :
    (fromBitsSpec (F := F) (H := H) k).RelocVerified (fromBits (F := F) (H := H) (k := k)) := by
  apply cwp_to_relocVerified; intro bits; unfold fromBits fromBitsSpec
  sym =>
    vcgen
    · tactic =>
        split_cmode
        case sound => rename_i hpre; exact fromBitsLin_eval _ bits (fun i => by simpa [evalShape_single] using hpre i)
        case complete => rename_i hpre; exact fromBitsLin_eval _ bits (fun i => by simpa [evalShape_single] using hpre.1 i)
        case causal.false | causal.true => exact fromBitsPrefix_wfBelow ‹_› k

/-- Specification of `assertVecBool`: every entry of `bits` is boolean (`0` or `1`). -/
def assertVecBoolSpec (k : Nat) : AssertSpec F H (Vec k) where
  prop bits := ∀ i : Fin k, IsBool bits[i]

@[simp] theorem size_assertVecBool {k : Nat} (bits : Vector (Lin F) k) (n : Nat) :
    (assertVecBool (H := H) bits).size n = 0 := by
  circuit_simp [assertVecBool]; exact Circuit.size_forVec_of_zero fun b _ m => by simp [assertBool]

theorem assertVecBool_relocVerified (k : Nat) :
    (assertVecBoolSpec (F := F) (H := H) k).RelocVerified (assertVecBool (H := H) (k := k)) := by
  apply cwp_to_assert_relocVerified; intro bits; unfold assertVecBool assertVecBoolSpec
  let Inv : Nat → CMode F H → Nat → Prop := fun i mode m => match mode with
    | .sound env => ∀ (j : Nat) (hj : j < i) (hjk : j < k), IsBool (bits[j].eval env)
    | .complete _ env => ∀ j : Fin k, IsBool (bits[j].eval env)
    | .causal noPub => ∀ (j : Nat) (hj : j < k), bits[j].wfBelow noPub m
  have hloop := forVec_spec bits (fun b => assertBool (H := H) b "bit is boolean") Inv
    (fun _ mode _ => match mode with | .sound env | .complete _ env => ∀ i : Fin k, IsBool ((bits.map (Lin.eval env))[i]) | .causal _ => True)
    Std.WP.EStackEnd.mk
    (fun i hi => by
      sym =>
        vcgen
        · tactic =>
            split_cmode
            case complete => rename_i hinv; simpa [Inv, IsBool] using hinv ⟨i, hi⟩
            case causal.true => rename_i hinv; exact (hinv i hi).1
        · tactic =>
            split_cmode
            case sound => rename_i hinv hb; exact fun j hj hjk => if hji : j < i then hinv j hji hjk else (show j = i by omega) ▸ hb
            case complete => rename_i hinv _; exact hinv
            case causal.false | causal.true => rename_i hle hinv _; exact fun j hj => (hinv j hj).mono hle)
    (fun mode _ hinv => by
      cases mode with
      | sound _ => exact fun i => by simpa using hinv i.1 i.2 i.2
      | complete _ _ => exact fun i => by simpa using hinv i
      | causal _ => trivial)
  sym =>
    vcgen [hloop]
    · tactic =>
        split_cmode
        case sound => intro j hj; omega
        case complete => rename_i hpre; intro i; simpa [evalShape_vec_eq_map_eval] using hpre.2.1 i
        case causal.false | causal.true => exact ‹_›
    · tactic => split_cmode; all_goals assumption

@[spec] theorem assertVecBool_spec {k : Nat} (bits : Vector (Lin F) k)
    (post : Unit → CMode F H → Nat → Prop) (eposts : Std.WP.EStackEnd) :
    Std.WP.Triple (assertVecBool (H := H) bits)
      (fun mode n =>
        (match mode with | .sound _ => True | .complete _ env => ∀ i : Fin k, IsBool (bits[i].eval env) | .causal noPub => ∀ (i : Nat) (hi : i < k), bits[i].wfBelow noPub n) ∧
        ∀ m, n ≤ m → (match mode with | .sound env | .complete _ env => ∀ i : Fin k, IsBool (bits[i].eval env) | .causal _ => True) → post () mode m)
      post eposts := by
  refine Std.WP.Triple.intro (Std.WP.Triple.entails_wp_of_pre ((assertVecBool_relocVerified k).spec bits post eposts) ?_)
  intro mode n ⟨hpre, hcont⟩; cases mode with
  | sound _ => exact ⟨trivial, fun m hnm hp => hcont m hnm fun i => by simpa [assertVecBoolSpec, evalShape_single] using hp i⟩
  | complete _ _ => exact ⟨⟨trivial, fun i => by simpa [assertVecBoolSpec, evalShape_single] using hpre i, trivial⟩, fun m hnm hp => hcont m hnm fun i => by simpa [assertVecBoolSpec, evalShape_single] using hp i⟩
  | causal _ => exact ⟨hpre, hcont⟩

/-! ## `toBitsUnchecked` and `toBits` -/

/-- General (modular) spec of `toBitsUnchecked k` / `toBits k`. -/
def toBitsSpec (k : Nat) : Spec F H Single (Vec k) where
  advice _ x := FieldModel.toNat x < 2 ^ k
  post x bits := (∀ i : Fin k, IsBool bits[i]) ∧ ((bitsToNat bits : Nat) : F) = x

private theorem toBitsUnchecked_triple (k : Nat) (x : Lin F)
    (post : Vector (Lin F) k → CMode F H → Nat → Prop) (eposts : Std.WP.EStackEnd) :
    Std.WP.Triple (toBitsUnchecked (H := H) k x)
      (fun mode n =>
        (match mode with | .sound _ => True | .complete _ env => FieldModel.toNat (x.eval env) < 2 ^ k | .causal noPub => x.wfBelow noPub n) ∧
        ∀ (bits : Vector (Lin F) k) (m : Nat), n ≤ m →
          (match mode with
            | .sound env => (∀ i : Fin k, IsBool (bits[i].eval env)) ∧ ((bitsToNat (bits.map (Lin.eval env)) : Nat) : F) = x.eval env
            | .complete _ env => (∀ i : Fin k, IsBool (bits[i].eval env)) ∧
                ((bitsToNat (bits.map (Lin.eval env)) : Nat) : F) = x.eval env ∧
                bitsToNat (bits.map (Lin.eval env)) = FieldModel.toNat (x.eval env)
            | .causal noPub => ∀ (i : Nat) (hi : i < k), bits[i].wfBelow noPub m) →
          post bits mode m)
      post eposts := by
  unfold toBitsUnchecked
  sym =>
    vcgen
    · tactic =>
        split_cmode
        case causal.false | causal.true =>
          rename_i hpre; exact GenWf.of_lin_map (fun _ v => Vector.ofFn fun i : Fin k => if (FieldModel.toNat v).testBit i then 1 else 0) hpre.1
    · tactic =>
        split_cmode
        case complete =>
          rename_i env _ hgen; intro i
          have hv := hgen.1 i.1 i.2; simp only [Vector.getElem_ofFn] at hv; simpa [hv] using IsBool.ite ((FieldModel.toNat (x.eval env)).testBit i.1)
        case causal.false | causal.true => exact ‹_›
    · tactic =>
        split_cmode
        case complete =>
          rename_i env hpre hgen hbool
          rw [fromBitsLin_eval env bits hbool,
            bitsToNat_of_testBit (FieldModel.toNat (x.eval env)) hpre.1 (bits.map (Lin.eval env)) (fun i hi => by simpa [Vector.getElem_map] using hgen.1 i hi)]
          exact FieldModel.cast_toNat _
        case causal.true =>
          rename_i n0 bits m1 h1 m2 h2 hpre hbits _
          exact ⟨(fromBitsPrefix_wfBelow (fun i hi => (hbits i hi).mono h2) k).1, (hpre.1.mono (Nat.le_trans h1 h2)).1⟩
    · tactic =>
        split_cmode
        case sound => rename_i bits _ _ _ _ _ _ env hpre _ hbool hrecomp; exact hpre.2 bits _ (by omega) ⟨hbool, by simpa [fromBitsLin_eval env bits hbool] using hrecomp⟩
        case complete =>
          rename_i bits _ _ _ _ _ _ h env hpre hgen hbool hrecomp
          exact hpre.2 bits _ (by omega) ⟨hbool, by simpa [fromBitsLin_eval env bits hbool] using hrecomp,
            bitsToNat_of_testBit (FieldModel.toNat (x.eval env)) hpre.1 (bits.map (Lin.eval env)) (fun i hi => by simpa [Vector.getElem_map] using hgen.1 i hi)⟩
        case causal.false | causal.true => rename_i hpre hbits _ _; exact hpre.2 _ _ (by omega) (fun i hi => (hbits i hi).mono (by omega))

theorem toBitsUnchecked_relocVerified (k : Nat) :
    (toBitsSpec (F := F) (H := H) k).RelocVerified (Out := Vec k) (toBitsUnchecked (F := F) (H := H) k) := by
  have ht := toBitsUnchecked_triple (F := F) (H := H) k
  apply cwp_to_relocVerified; intro x; unfold toBitsSpec
  sym =>
    vcgen [ht]
    · tactic =>
        clear ht; split_cmode
        case complete => rename_i hpre; exact hpre.2
        case causal.false | causal.true => exact ‹_›
    · tactic =>
        clear ht; split_cmode
        case sound => rename_i hbits; simpa [evalShape_vec_eq_map_eval] using hbits
        case complete => rename_i hbits; simpa [evalShape_vec_eq_map_eval] using ⟨hbits.1, hbits.2.1⟩
        case causal.false | causal.true => exact ‹_›

theorem toBits_relocVerified (k : Nat) (hk : 2 ^ k ≤ FieldModel.modulus F) :
    (toBitsSpec (F := F) (H := H) k).RelocVerified (Out := Vec k) (toBits (F := F) (H := H) k) :=
  guard_reloc (p := decide (2 ^ k ≤ PrimeField.modulus F)) (decide_eq_true (by rwa [FieldModel.primeField_modulus])) _
    (toBitsUnchecked_relocVerified k)

theorem toBits_causal (k : Nat) : GadgetCausal (F := F) (H := H) (In := Single) (Out := Vec k) (toBits k) := by
  intro n x hx; simp only [toBits, opsCausal_bind_guard, output_bind_guard, size_bind_guard]
  exact (toBitsUnchecked_relocVerified k).causal n x hx

/-- Canonical bit-decomposition spec for `toBits k` when `2 ^ k ≤ p`. -/
def toBitsCanonicalSpec (k : Nat) : Spec F H Single (Vec k) where
  advice _ x := FieldModel.toNat x < 2 ^ k
  post x bits :=
    (∀ i : Fin k, IsBool bits[i]) ∧ FieldModel.toNat x < 2 ^ k ∧
    bitsToNat bits = FieldModel.toNat x ∧
    (∀ i : Fin k, bits[i] = if (FieldModel.toNat x).testBit i.val then 1 else 0)

theorem toBits_relocVerified_canonical (k : Nat) (hk : 2 ^ k ≤ FieldModel.modulus F) :
    (toBitsCanonicalSpec (F := F) (H := H) k).RelocVerified (Out := Vec k) (toBits (F := F) (H := H) k) := by
  have hv := toBits_relocVerified (F := F) (H := H) k hk
  refine ⟨⟨⟨fun n env x _ hc => ?_, hv.complete⟩, hv.causal⟩, hv.noPub_ops, hv.auxOnlyCausal, hv.out_wfBelow⟩
  obtain ⟨hbool, hcast⟩ := hv.sound n env x trivial hc
  have hlt := bitsToNat_lt (evalShape (In := Vec k) env ((toBits (H := H) k x).output n))
  have hnat : bitsToNat (evalShape (In := Vec k) env ((toBits (H := H) k x).output n)) =
      FieldModel.toNat (evalShape (In := Single) env x) := by
    rw [← hcast, FieldModel.toNat_natCast_of_lt (Nat.lt_of_lt_of_le hlt hk)]
  exact ⟨hbool, hnat ▸ hlt, hnat, fun i => by rw [← hnat]; exact bits_eq_testBit_of_bitsToNat _ hbool i⟩

/-! ## `lessThanConst`, `assertLessThanConst`, `toBitsStrict`, `toBitsCanonical` -/

private theorem bitsPrefixNat_lt_succ_iff {k : Nat} (bits : Vector F k) (bound m : Nat) :
    bitsPrefixNat bits (m + 1) < bound % 2 ^ (m + 1) ↔
      if bound.testBit m then bits.getD m 0 ≠ 1 ∨ bitsPrefixNat bits m < bound % 2 ^ m
      else bits.getD m 0 ≠ 1 ∧ bitsPrefixNat bits m < bound % 2 ^ m := by
  have hx := bitsPrefixNat_lt bits m; have hbm := Nat.mod_lt bound (Nat.two_pow_pos m)
  rw [bitsPrefixNat, mod_pow2_succ bound m]
  cases bound.testBit m <;> by_cases hb : bits.getD m 0 = 1 <;> simp [hb] <;> omega

private theorem step_false_none {k : Nat} (bound : Nat) (bits : Vector (Lin F) k) (env : Env F) (m : Nat)
    (htb : bound.testBit m = false) (hprev : ¬ (bitsPrefixNat (bits.map (Lin.eval env)) m < bound % 2 ^ m)) :
    ¬ (bitsPrefixNat (bits.map (Lin.eval env)) (m + 1) < bound % 2 ^ (m + 1)) := by
  rw [bitsPrefixNat_lt_succ_iff, htb]; simp [hprev]

private theorem step_true_none {k : Nat} (bound : Nat) (bits : Vector (Lin F) k) (env : Env F)
    (m : Nat) (hm : m + 1 ≤ k) (htb : bound.testBit m = true) (hbm : IsBool ((bits.getD m 0).eval env))
    (hprev : ¬ (bitsPrefixNat (bits.map (Lin.eval env)) m < bound % 2 ^ m)) :
    (1 - bits.getD m 0).eval env =
      if bitsPrefixNat (bits.map (Lin.eval env)) (m + 1) < bound % 2 ^ (m + 1) then 1 else 0 := by
  have hbit := vector_map_getD (Lin.eval env) bits m hm 0 0
  simp only [bitsPrefixNat_lt_succ_iff, htb, ↓reduceIte, hprev, or_false]
  rcases hbm with h | h <;> simp [hbit, h]

private theorem step_some {k : Nat} (bound : Nat) (bits : Vector (Lin F) k) (env : Env F)
    (m : Nat) (hm : m + 1 ≤ k) (hbm : IsBool ((bits.getD m 0).eval env)) {w r : Lin F}
    (hprev : w.eval env = if bitsPrefixNat (bits.map (Lin.eval env)) m < bound % 2 ^ m then 1 else 0)
    (hr : r.eval env = if (if bound.testBit m then (1 - bits.getD m 0).eval env = 1 ∨ w.eval env = 1
        else (1 - bits.getD m 0).eval env = 1 ∧ w.eval env = 1) then 1 else 0) :
    r.eval env = if bitsPrefixNat (bits.map (Lin.eval env)) (m + 1) < bound % 2 ^ (m + 1) then 1 else 0 := by
  have hbit := vector_map_getD (Lin.eval env) bits m hm 0 0
  rw [hr]; simp only [bitsPrefixNat_lt_succ_iff]
  cases bound.testBit m <;> rcases hbm with h | h <;>
    by_cases hlt : bitsPrefixNat (bits.map (Lin.eval env)) m < bound % 2 ^ m <;> simp [hbit, hprev, h, hlt]

private abbrev LtOptPre {k : Nat} (bits : Vector (Lin F) k) (m : Nat) : CMode F H → Nat → Prop
  | .sound env, _ | .complete _ env, _ => ∀ i, i < m → IsBool ((bits.getD i 0).eval env)
  | .causal noPub, n => ∀ (i : Nat) (hi : i < k), bits[i].wfBelow noPub n

private abbrev LtOptPost {k : Nat} (bound : Nat) (bits : Vector (Lin F) k) (m : Nat) (res : Option (Lin F)) : CMode F H → Nat → Prop
  | .sound env, _ | .complete _ env, _ =>
      match res with
      | none => ¬ (bitsPrefixNat (bits.map (Lin.eval env)) m < bound % 2 ^ m)
      | some w => w.eval env = if bitsPrefixNat (bits.map (Lin.eval env)) m < bound % 2 ^ m then 1 else 0
  | .causal noPub, s => ∀ w, res = some w → w.wfBelow noPub s

/-- Shared single-bit step triple used by both `lessThanConstAux` and `lessThanConstFastAux`. -/
private theorem lessThanBitStep_triple {k : Nat} (bound : Nat) (bits : Vector (Lin F) k)
    (m : Nat) (hm : m + 1 ≤ k) {prevC : Circuit F H (Option (Lin F))}
    (hprevC : ∀ post eposts, Std.WP.Triple prevC
      (fun mode n => LtOptPre bits m mode n ∧ ∀ res s, n ≤ s → LtOptPost bound bits m res mode s → post res mode s)
      post eposts)
    (post : Option (Lin F) → CMode F H → Nat → Prop) (eposts : Std.WP.EStackEnd) :
    Std.WP.Triple (do
      let prev ← prevC; let b := bits.getD m 0
      if bound.testBit m then match prev with | none => pure (some (1 - b)) | some w => do let r ← boolOr (1 - b) w; pure (some r)
      else match prev with | none => pure none | some w => do let r ← boolAnd (1 - b) w; pure (some r))
      (fun mode n => LtOptPre bits (m + 1) mode n ∧ ∀ res s, n ≤ s → LtOptPost bound bits (m + 1) res mode s → post res mode s)
      post eposts := by
  cases htb : bound.testBit m <;> simp only [Bool.false_eq_true, ↓reduceIte]
  all_goals
    sym =>
      vcgen [hprevC]
      · tactic =>
          clear hprevC; split_cmode
          case sound | complete => rename_i hpre; exact fun i hi => hpre.1 i (Nat.lt_succ_of_lt hi)
          case causal.false | causal.true => rename_i hpre; exact hpre.1
      · tactic =>
          clear hprevC; split_cmode <;> subst_vars
          case sound | complete =>
            rename_i hpre hprev
            first | exact hpre.2 none _ ‹_› (step_false_none bound bits _ m htb hprev)
                  | exact hpre.2 _ _ ‹_› (step_true_none bound bits _ m hm htb (hpre.1 m (Nat.lt_succ_self m)) hprev)
          case causal.false | causal.true =>
            rename_i hle hpre _
            exact hpre.2 _ _ hle (fun _ h => by first | (cases h; done) | (cases h; have := (vec_getD_wfBelow hpre.1 m).mono hle; grind))
      · tactic =>
          clear hprevC; split_cmode <;> subst_vars
          case sound | complete => rename_i hpre hprev; have := hpre.1 m (Nat.lt_succ_self m); grind
          case causal.false | causal.true => rename_i hle _ hpre hprev; have := (vec_getD_wfBelow hpre.1 m).mono hle; grind
      · tactic =>
          clear hprevC; split_cmode <;> subst_vars
          case sound | complete =>
            rename_i hpre hr hprev
            exact hpre.2 _ _ (by omega) (step_some bound bits _ m hm (hpre.1 m (Nat.lt_succ_self m)) hprev (by simpa [htb] using hr))
          case causal.false | causal.true => rename_i hpre hr _; exact hpre.2 _ _ (by omega) (fun _ h => by cases h; exact hr)

private theorem lessThanConstAux_triple {k : Nat} (bound : Nat) (bits : Vector (Lin F) k) :
    ∀ m, m ≤ k → ∀ post eposts, Std.WP.Triple (lessThanConstAux (H := H) bound bits m)
      (fun mode n => LtOptPre bits m mode n ∧ ∀ res s, n ≤ s → LtOptPost bound bits m res mode s → post res mode s)
      post eposts
  | 0, _, post, eposts => by
      unfold lessThanConstAux
      sym =>
        vcgen
        · tactic =>
            split_cmode
            case sound | complete => rename_i hpre; exact hpre.2 none _ (Nat.le_refl _) (by simp [bitsPrefixNat, Nat.mod_one])
            case causal.false | causal.true => rename_i hpre; exact hpre.2 none _ (Nat.le_refl _) (fun _ h => by cases h)
  | m + 1, hm, post, eposts =>
      lessThanBitStep_triple bound bits m hm (lessThanConstAux_triple bound bits m (Nat.le_of_succ_le hm)) post eposts

/-- Spec of `lessThanConst k bound`: on a boolean `k`-bit vector, returns `1` iff `bitsToNat bits < bound`. -/
def lessThanConstSpec (k bound : Nat) : Spec F H (Vec k) Single where
  pre bits := ∀ i : Fin k, IsBool bits[i]
  post bits out := out = if bitsToNat bits < bound then 1 else 0

private theorem lessThanConst_reloc_of_aux (scopeName : String) (k bound : Nat)
    (aux : Vector (Lin F) k → Circuit F H (Option (Lin F)))
    (haux : ∀ bits post eposts, Std.WP.Triple (aux bits)
      (fun mode n => LtOptPre bits k mode n ∧ ∀ res s, n ≤ s → LtOptPost bound bits k res mode s → post res mode s)
      post eposts) :
    (lessThanConstSpec (F := F) (H := H) k bound).RelocVerified
      (fun bits => scope scopeName do if 2 ^ k ≤ bound then pure 1 else match ← aux bits with | none => pure 0 | some w => pure w) := by
  apply cwp_to_relocVerified; intro bits; unfold lessThanConstSpec
  by_cases hge : 2 ^ k ≤ bound
  · simp only [hge, ↓reduceIte]
    sym =>
      vcgen
      · tactic =>
          split_cmode
          case sound | complete => simp [Nat.lt_of_lt_of_le (bitsToNat_lt _) hge]
          case causal.false | causal.true => grind
  · simp only [hge, ↓reduceIte]
    have hmod : bound % 2 ^ k = bound := Nat.mod_eq_of_lt (Nat.lt_of_not_ge hge); have haux' := haux bits
    sym =>
      vcgen [haux']
      · tactic =>
          clear haux haux'; split_cmode
          case sound => rename_i hpre; exact fun i hi => by rw [vector_getD_eq_getElem bits i hi 0]; simpa [evalShape_vec_eq_map_eval] using hpre ⟨i, hi⟩
          case complete => rename_i hpre; exact fun i hi => by rw [vector_getD_eq_getElem bits i hi 0]; simpa [evalShape_vec_eq_map_eval] using hpre.1 ⟨i, hi⟩
          case causal.false | causal.true => exact ‹_›
      · tactic =>
          clear haux haux'; split_cmode <;> subst_vars
          case sound | complete => rename_i hres; rw [hmod] at hres; simp [bitsToNat, hres]
          case causal.false | causal.true => grind
      · tactic =>
          clear haux haux'; split_cmode <;> subst_vars
          case sound | complete => rename_i hres; rwa [hmod] at hres
          case causal.false | causal.true => rename_i hres; exact hres _ rfl

theorem lessThanConst_relocVerified (k bound : Nat) :
    (lessThanConstSpec (F := F) (H := H) k bound).RelocVerified (lessThanConst (F := F) (H := H) k bound) :=
  lessThanConst_reloc_of_aux "lessThanConst" k bound (fun bits => lessThanConstAux bound bits k)
    (fun bits => lessThanConstAux_triple bound bits k (Nat.le_refl k))
theorem lessThanConst_causal (k bound : Nat) :
    GadgetCausal (F := F) (H := H) (In := Vec k) (Out := Single) (lessThanConst k bound) :=
  (lessThanConst_relocVerified k bound).causal

@[spec] theorem lessThanConst_spec (k bound : Nat) (bits : Vector (Lin F) k)
    (post : Lin F → CMode F H → Nat → Prop) (eposts : Std.WP.EStackEnd) :
    Std.WP.Triple (lessThanConst (H := H) k bound bits)
      (fun mode n =>
        (match mode with | .sound env | .complete _ env => ∀ i : Fin k, IsBool (bits[i].eval env) | .causal noPub => ∀ (i : Nat) (hi : i < k), bits[i].wfBelow noPub n) ∧
        ∀ (r : Lin F) (m : Nat), n ≤ m →
          (match mode with | .sound env | .complete _ env => r.eval env = if bitsToNat (bits.map (Lin.eval env)) < bound then 1 else 0 | .causal noPub => r.wfBelow noPub m) → post r mode m)
      post eposts := by
  refine Std.WP.Triple.intro (Std.WP.Triple.entails_wp_of_pre ((lessThanConst_relocVerified k bound).spec bits post eposts) ?_)
  intro mode n ⟨hpre, hcont⟩; cases mode with
  | sound _ => exact ⟨by simpa [lessThanConstSpec, evalShape_vec_eq_map_eval] using hpre, by simpa [lessThanConstSpec, evalShape_vec_eq_map_eval] using hcont⟩
  | complete _ _ => exact ⟨⟨by simpa [lessThanConstSpec, evalShape_vec_eq_map_eval] using hpre, trivial⟩, by simpa [lessThanConstSpec, evalShape_vec_eq_map_eval] using hcont⟩
  | causal _ => exact ⟨hpre, hcont⟩

/-- Spec of `assertLessThanConst k bound`: on a boolean `k`-bit vector, enforces `bitsToNat bits < bound`. -/
def assertLessThanConstSpec (k bound : Nat) : AssertSpec F H (Vec k) where
  pre bits := ∀ i : Fin k, IsBool bits[i]
  prop bits := bitsToNat bits < bound
private theorem assertLessThanConst_reloc_of_lt (scopeName : String) (k bound : Nat)
    (lt : Vector (Lin F) k → Circuit F H (Lin F)) (hlt : (lessThanConstSpec (F := F) (H := H) k bound).RelocVerified lt) :
    (assertLessThanConstSpec (F := F) (H := H) k bound).RelocVerified
      (fun bits => scope scopeName do let r ← lt bits; assertEq r 1 "bits < bound") := by
  have hltS := hlt.spec; apply cwp_to_assert_relocVerified; intro bits; unfold assertLessThanConstSpec
  sym =>
    vcgen [hltS]
    · tactic =>
        clear hltS; split_cmode
        case sound | causal.false | causal.true => exact ‹_›
        case complete => rename_i hpre; exact ⟨hpre.1, trivial⟩
    · tactic =>
        clear hltS; split_cmode
        case complete => rename_i hpre hr; simp only [lessThanConstSpec] at hr; rw [hr]; exact ite_eq_left hpre.2.1
        case causal.true => grind
    · tactic =>
        clear hltS; split_cmode
        case sound => rename_i hr heq; simp only [lessThanConstSpec] at hr; by_contra hnot; simp only [hnot, ↓reduceIte] at hr; exact zero_ne_one (hr.symm.trans heq)
        case complete => rename_i hpre _ _; exact hpre.2.1
theorem assertLessThanConst_relocVerified (k bound : Nat) :
    (assertLessThanConstSpec (F := F) (H := H) k bound).RelocVerified (assertLessThanConst (F := F) (H := H) k bound) :=
  assertLessThanConst_reloc_of_lt "assertLessThanConst" k bound _ (lessThanConst_relocVerified k bound)

/-- General spec of `toBitsStrict k bound` when `bound ≤ FieldModel.modulus F`. -/
def toBitsStrictSpec (k bound : Nat) : Spec F H Single (Vec k) where
  advice _ x := FieldModel.toNat x < bound ∧ FieldModel.toNat x < 2 ^ k
  post x bits := (∀ i : Fin k, IsBool bits[i]) ∧ bitsToNat bits < bound ∧ bitsToNat bits = FieldModel.toNat x ∧
    (∀ i : Fin k, bits[i] = if (FieldModel.toNat x).testBit i.val then 1 else 0)
private theorem toBitsStrict_post_of_lt {k bound : Nat} (hbound : bound ≤ FieldModel.modulus F)
    {x : F} {bits : Vector F k} (hbool : ∀ i : Fin k, IsBool bits[i])
    (hcast : ((bitsToNat bits : Nat) : F) = x) (hlt : bitsToNat bits < bound) :
    (∀ i : Fin k, IsBool bits[i]) ∧ bitsToNat bits < bound ∧ bitsToNat bits = FieldModel.toNat x ∧
    (∀ i : Fin k, bits[i] = if (FieldModel.toNat x).testBit i.val then 1 else 0) := by
  have hnat : bitsToNat bits = FieldModel.toNat x := by rw [← hcast, FieldModel.toNat_natCast_of_lt (Nat.lt_of_lt_of_le hlt hbound)]
  exact ⟨hbool, hlt, hnat, fun i => by rw [← hnat]; exact bits_eq_testBit_of_bitsToNat bits hbool i⟩
private theorem toBitsStrict_reloc_of_assert (scopeName msg : String) (k bound : Nat)
    (hbound : bound ≤ FieldModel.modulus F) (assertLt : Vector (Lin F) k → Circuit F H Unit)
    (hass : (assertLessThanConstSpec (F := F) (H := H) k bound).RelocVerified assertLt) :
    (toBitsStrictSpec (F := F) (H := H) k bound).RelocVerified (Out := Vec k)
      (fun x => scope scopeName do guard (bound ≤ PrimeField.modulus F) msg; let bits ← toBitsUnchecked k x; assertLt bits; pure bits) := by
  have htb := toBitsUnchecked_triple (F := F) (H := H) k; have haS := hass.spec
  apply cwp_to_relocVerified; intro x; unfold toBitsStrictSpec
  sym =>
    vcgen [htb, haS]
    · tactic => clear htb haS; split_cmode; case complete => exact decide_eq_true hbound
    · tactic =>
        clear htb haS; split_cmode
        case complete => rename_i hpre _; exact hpre.2.2
        case causal.false | causal.true => rename_i hle hpre _; exact hpre.mono hle
    · tactic =>
        clear htb haS; split_cmode
        case sound => rename_i hbits; simpa [assertLessThanConstSpec, evalShape_vec_eq_map_eval] using hbits.1
        case complete => rename_i hpre _ hbits; exact ⟨by simpa [assertLessThanConstSpec, evalShape_vec_eq_map_eval] using hbits.1, by simpa [assertLessThanConstSpec, evalShape_vec_eq_map_eval, hbits.2.2] using hpre.2.1, trivial⟩
        case causal.false | causal.true => exact ‹_›
    · tactic =>
        clear htb haS; split_cmode
        case sound => rename_i hbits hlt; simp only [assertLessThanConstSpec] at hlt; simpa [evalShape_vec_eq_map_eval] using toBitsStrict_post_of_lt hbound (by simpa using hbits.1) hbits.2 hlt
        case complete => rename_i hbits hlt; simp only [assertLessThanConstSpec] at hlt; simpa [evalShape_vec_eq_map_eval] using toBitsStrict_post_of_lt hbound (by simpa using hbits.1) hbits.2.1 hlt
        case causal.false | causal.true => rename_i hle _ _ hbits _; exact fun i hi => (hbits i hi).mono hle

private theorem toBitsStrict_causal_of (scopeName msg : String) (k bound : Nat)
    (assertLt : Vector (Lin F) k → Circuit F H Unit)
    (hass : GadgetCausal (F := F) (H := H) (In := Vec k) (Out := UnitShape) assertLt) :
    GadgetCausal (F := F) (H := H) (In := Single) (Out := Vec k)
      (fun x => scope scopeName do guard (bound ≤ PrimeField.modulus F) msg; let bits ← toBitsUnchecked k x; assertLt bits; pure bits) := by
  intro n x hx
  simp only [allWires_single, allWires_vecOf, opsCausal_scope, output_scope, size_scope,
    opsCausal_bind_guard, output_bind_guard, size_bind_guard] at hx ⊢
  refine causal_bind_vec (Q := fun m (v : Vector (Lin F) k) => ∀ (i : Nat) (hi : i < k), v[i].auxBelow m)
    ((toBitsUnchecked_relocVerified k).causal n x hx) fun m bits _ hbits =>
    causal_seq (Q := fun m' (v : Vector (Lin F) k) => ∀ (i : Nat) (hi : i < k), v[i].auxBelow m')
      (hass m bits hbits).1 fun m' hmm' => by simpa using fun i hi => (hbits i hi).mono hmm'

theorem toBitsStrict_relocVerified (k bound : Nat) (hbound : bound ≤ FieldModel.modulus F) :
    (toBitsStrictSpec (F := F) (H := H) k bound).RelocVerified (Out := Vec k) (toBitsStrict (F := F) (H := H) k bound) :=
  toBitsStrict_reloc_of_assert "toBitsStrict" _ k bound hbound _ (assertLessThanConst_relocVerified k bound)
theorem toBitsStrict_causal (k bound : Nat) :
    GadgetCausal (F := F) (H := H) (In := Single) (Out := Vec k) (toBitsStrict k bound) :=
  toBitsStrict_causal_of "toBitsStrict" _ k bound _ (assertLessThanConst_relocVerified k bound).causal

/-- Full-width modulus spec for `toBitsStrict k p` and `toBitsCanonical k` when `p ≤ 2 ^ k`. -/
def toBitsStrictModulusSpec (k : Nat) : Spec F H Single (Vec k) where
  post x bits :=
    (∀ i : Fin k, IsBool bits[i]) ∧ bitsToNat bits < FieldModel.modulus F ∧
    bitsToNat bits = FieldModel.toNat x ∧
    (∀ i : Fin k, bits[i] = if (FieldModel.toNat x).testBit i.val then 1 else 0)

private theorem toBitsStrict_modulus_of {k : Nat} (hk : FieldModel.modulus F ≤ 2 ^ k)
    {g : Lin F → Circuit F H (Vector (Lin F) k)}
    (hv : (toBitsStrictSpec (F := F) (H := H) k (FieldModel.modulus F)).RelocVerified (Out := Vec k) g) :
    (toBitsStrictModulusSpec (F := F) (H := H) k).RelocVerified (Out := Vec k) g :=
  ⟨⟨⟨hv.sound, fun n h env x _ _ hh =>
    have hlt_p := FieldModel.toNat_lt (x.eval env)
    hv.complete n h env x trivial ⟨hlt_p, Nat.lt_of_lt_of_le hlt_p hk⟩ hh⟩, hv.causal⟩,
    hv.noPub_ops, hv.auxOnlyCausal, hv.out_wfBelow⟩

theorem toBitsStrict_relocVerified_modulus (k : Nat) (hk : FieldModel.modulus F ≤ 2 ^ k) :
    (toBitsStrictModulusSpec (F := F) (H := H) k).RelocVerified (Out := Vec k)
      (toBitsStrict (F := F) (H := H) k (FieldModel.modulus F)) :=
  toBitsStrict_modulus_of hk (toBitsStrict_relocVerified k (FieldModel.modulus F) (Nat.le_refl _))
theorem toBitsStrict_implements_modulus (k : Nat) (hk : FieldModel.modulus F ≤ 2 ^ k) :
    Implements (Out := Vec k) (toBitsStrict (F := F) (H := H) k (FieldModel.modulus F)) (toBitsStrictModulusSpec k) :=
  (toBitsStrict_relocVerified_modulus k hk).implements
theorem toBitsCanonical_relocVerified (k : Nat) (hk : FieldModel.modulus F ≤ 2 ^ k) :
    (toBitsStrictModulusSpec (F := F) (H := H) k).RelocVerified (Out := Vec k) (toBitsCanonical (F := F) (H := H) k) := by
  have hv := toBitsStrict_relocVerified_modulus (F := F) (H := H) k hk
  rw [← FieldModel.primeField_modulus (F := F)] at hv
  exact guard_reloc (p := decide (PrimeField.modulus F ≤ 2 ^ k)) (decide_eq_true (by rwa [FieldModel.primeField_modulus])) _ hv

/-! ## `lessThanUnchecked` and `lessThanChecked` -/

/-- Spec of `lessThanUnchecked k`: on two `k`-bit field elements, returns `1` iff `toNat x < toNat y`. -/
def lessThanUncheckedSpec (k : Nat) : Spec F H (Both Single Single) Single where
  pre xy := FieldModel.toNat xy.1 < 2 ^ k ∧ FieldModel.toNat xy.2 < 2 ^ k
  post xy out := out = if FieldModel.toNat xy.1 < FieldModel.toNat xy.2 then 1 else 0

private theorem lessThanUnchecked_diff_toNat (k : Nat) (hk : 2 ^ (k + 1) ≤ FieldModel.modulus F)
    {x y : F} (hx : FieldModel.toNat x < 2 ^ k) (hy : FieldModel.toNat y < 2 ^ k) :
    FieldModel.toNat (x + pow2 k - y) = FieldModel.toNat x + 2 ^ k - FieldModel.toNat y ∧
    FieldModel.toNat x + 2 ^ k - FieldModel.toNat y < 2 ^ (k + 1) := by
  set D := FieldModel.toNat x + 2 ^ k - FieldModel.toNat y
  have hD_lt : D < 2 ^ (k + 1) := by rw [Nat.pow_succ]; omega
  have hcast : ((D : Nat) : F) = x + pow2 k - y := by
    have h1 := congrArg (Nat.cast (R := F)) (show D + FieldModel.toNat y = FieldModel.toNat x + 2 ^ k by omega)
    simp only [Nat.cast_add, FieldModel.cast_toNat] at h1
    change ((D : Nat) : F) + y = x + pow2 k at h1; linear_combination h1
  exact ⟨by rw [← hcast, FieldModel.toNat_natCast_of_lt (Nat.lt_of_lt_of_le hD_lt hk)], hD_lt⟩

private theorem lessThanUnchecked_bitk_eq (k : Nat) (hk : 2 ^ (k + 1) ≤ FieldModel.modulus F)
    {x y b : F} (hx : FieldModel.toNat x < 2 ^ k) (hy : FieldModel.toNat y < 2 ^ k)
    (hb : b = if (FieldModel.toNat (x + pow2 k - y)).testBit k then 1 else 0) :
    1 - b = if FieldModel.toNat x < FieldModel.toNat y then 1 else 0 := by
  obtain ⟨hD_toNat, hD_lt⟩ := lessThanUnchecked_diff_toNat k hk hx hy
  rw [hb, hD_toNat, Nat.testBit_eq_decide_div_mod_eq]
  have hpos := Nat.two_pow_pos k; set D := FieldModel.toNat x + 2 ^ k - FieldModel.toNat y
  by_cases hlt : FieldModel.toNat x < FieldModel.toNat y
  · simp [hlt, Nat.div_eq_of_lt (show D < 2 ^ k by omega)]
  · have hD_ub : D < 2 * 2 ^ k := by rw [Nat.pow_succ] at hD_lt; omega
    have hdiv1 : D / 2 ^ k = 1 := by
      have := (Nat.le_div_iff_mul_le hpos).mpr (show 1 * 2 ^ k ≤ D by omega)
      have := (Nat.div_lt_iff_lt_mul hpos).mpr (show D < 2 * 2 ^ k by omega); omega
    simp [hlt, hdiv1]
theorem lessThanUnchecked_relocVerified (k : Nat) (hk : 2 ^ (k + 1) ≤ FieldModel.modulus F) :
    (lessThanUncheckedSpec (F := F) (H := H) k).RelocVerified
      (fun (xy : Both Single Single (Lin F)) => lessThanUnchecked (H := H) k xy.1 xy.2) := by
  have htb := (toBits_relocVerified_canonical (F := F) (H := H) (k + 1) hk).spec
  apply cwp_to_relocVerified; intro xy; unfold lessThanUnchecked lessThanUncheckedSpec
  sym =>
    vcgen [htb]
    · tactic => clear htb; split_cmode; case complete => exact decide_eq_true hk
    · tactic =>
        clear htb; split_cmode
        case sound => trivial
        case complete =>
          rename_i hpre _; obtain ⟨hD_toNat, hD_lt⟩ := lessThanUnchecked_diff_toNat k hk hpre.1.1 hpre.1.2
          exact ⟨trivial, by simpa [toBitsCanonicalSpec, Lin.eval_add, Lin.eval_sub, Lin.eval_const, hD_toNat] using hD_lt⟩
        case causal.false | causal.true => grind
    · tactic =>
        clear htb; split_cmode
        case sound => rename_i _ hpre _ hbits; have hbk := hbits.2.2.2 ⟨k, Nat.lt_succ_self k⟩; simp only [Lin.eval_add, Lin.eval_sub, Lin.eval_const] at hbk; simpa [Lin.eval_sub, Lin.eval_one] using lessThanUnchecked_bitk_eq k hk hpre.1 hpre.2 hbk
        case complete => rename_i _ hpre _ hbits; have hbk := hbits.2.2.2 ⟨k, Nat.lt_succ_self k⟩; simp only [Lin.eval_add, Lin.eval_sub, Lin.eval_const] at hbk; simpa [Lin.eval_sub, Lin.eval_one] using lessThanUnchecked_bitk_eq k hk hpre.1.1 hpre.1.2 hbk
        case causal.false | causal.true => grind

/-- Spec of `lessThanChecked k`: unconditionally enforces `toNat x < 2 ^ k` and `toNat y < 2 ^ k`. -/
def lessThanCheckedSpec (k : Nat) : Spec F H (Both Single Single) Single where
  pre _ := True
  advice _ xy := FieldModel.toNat xy.1 < 2 ^ k ∧ FieldModel.toNat xy.2 < 2 ^ k
  post xy out :=
    FieldModel.toNat xy.1 < 2 ^ k ∧ FieldModel.toNat xy.2 < 2 ^ k ∧
    out = if FieldModel.toNat xy.1 < FieldModel.toNat xy.2 then 1 else 0

theorem lessThanChecked_relocVerified (k : Nat) (hk : 2 ^ (k + 1) ≤ FieldModel.modulus F) :
    (lessThanCheckedSpec (F := F) (H := H) k).RelocVerified
      (fun (xy : Both Single Single (Lin F)) => lessThanChecked (H := H) k xy.1 xy.2) := by
  have hk_le : 2 ^ k ≤ FieldModel.modulus F := Nat.le_trans (Nat.pow_le_pow_right (by omega) (Nat.le_succ k)) hk
  have htb := (toBits_relocVerified_canonical (F := F) (H := H) k hk_le).spec
  have hlt (a b : Lin F) (post : Lin F → CMode F H → Nat → Prop) (eposts : Std.WP.EStackEnd) :
      Std.WP.Triple (lessThanUnchecked (H := H) k a b) _ post eposts :=
    (lessThanUnchecked_relocVerified (F := F) (H := H) k hk).spec (a, b) post eposts
  apply cwp_to_relocVerified; intro xy
  unfold lessThanUncheckedSpec at hlt; unfold lessThanChecked lessThanCheckedSpec
  sym =>
    vcgen [htb, hlt]
    all_goals tactic =>
      clear htb hlt; split_cmode
      all_goals try exact decide_eq_true hk
      all_goals grind [toBitsCanonicalSpec]

/-! ## `lessThanConstFast`, `assertLessThanConstFast`, `toBitsStrictFast`, `toBitsCanonicalFast` -/

section LessThanConstFast
variable {F H : Type} [FieldModel F]

private theorem natCast_eq_zero_iff_of_lt {a : Nat} (ha : a < FieldModel.modulus F) :
    ((a : Nat) : F) = 0 ↔ a = 0 :=
  ⟨fun h => by have h1 := congrArg FieldModel.toNat h; rwa [FieldModel.toNat_natCast_of_lt ha, FieldModel.toNat_zero] at h1,
   by rintro rfl; simp⟩
private theorem constBitRunLen_le (bound : Nat) (bit : Bool) : ∀ m, constBitRunLen bound bit m ≤ m
  | 0 => by simp [constBitRunLen]
  | m + 1 => by simp only [constBitRunLen]; split; have := constBitRunLen_le bound bit m; omega; omega
private theorem constBitRunLen_testBit (bound : Nat) (bit : Bool) :
    ∀ m i, m - constBitRunLen bound bit m ≤ i → i < m → bound.testBit i = bit
  | 0, _, _, hi => absurd hi (Nat.not_lt_zero _)
  | m + 1, i, hlo, hhi => by
      simp only [constBitRunLen] at hlo; split at hlo
      · rename_i hEq
        by_cases him : i = m
        · exact him ▸ beq_iff_eq.mp hEq
        · have := constBitRunLen_le bound bit m; exact constBitRunLen_testBit bound bit m i (by omega) (by omega)
      · omega
private def countBitsRange {k : Nat} (bits : Vector F k) (start : Nat) : Nat → Nat
  | 0 => 0
  | j + 1 => countBitsRange bits start j + (if bits.getD (start + j) 0 = 1 then 1 else 0)
private theorem countBitsRange_le {k : Nat} (bits : Vector F k) (start : Nat) : ∀ len, countBitsRange bits start len ≤ len
  | 0 => by simp [countBitsRange]
  | j + 1 => by have := countBitsRange_le bits start j; simp only [countBitsRange]; split <;> omega
private theorem countBitsRange_eq_zero_iff {k : Nat} (bits : Vector F k) (start : Nat) :
    ∀ len, countBitsRange bits start len = 0 ↔ ∀ j, j < len → bits.getD (start + j) 0 ≠ 1
  | 0 => by simp [countBitsRange]
  | j + 1 => by
      have ih := countBitsRange_eq_zero_iff bits start j; simp only [countBitsRange]
      refine ⟨fun h i hi => if hij : i = j then hij ▸ fun heq => by simp [heq] at h else ih.mp (by omega) i (by omega),
        fun h => by simp [ih.mpr fun i hi => h i (Nat.lt_succ_of_lt hi), h j (Nat.lt_succ_self j)]⟩
private theorem countBitsRange_eq_len_iff {k : Nat} (bits : Vector F k) (start : Nat) :
    ∀ len, countBitsRange bits start len = len ↔ ∀ j, j < len → bits.getD (start + j) 0 = 1
  | 0 => by simp [countBitsRange]
  | j + 1 => by
      have ih := countBitsRange_eq_len_iff bits start j; have hle := countBitsRange_le bits start j
      simp only [countBitsRange]
      refine ⟨fun h i hi => ?_, fun h => by simp [ih.mpr fun i hi => h i (Nat.lt_succ_of_lt hi), h j (Nat.lt_succ_self j)]⟩
      have hb : bits.getD (start + j) 0 = 1 := by by_contra hne; simp [hne] at h; omega
      by_cases hij : i = j
      · exact hij ▸ hb
      · exact ih.mp (by simp [hb] at h; omega) i (by omega)
private theorem eval_sumBitsRange {k : Nat} (bits : Vector (Lin F) k) (env : Env F) (start : Nat) :
    ∀ len, start + len ≤ k → (∀ i, i < start + len → IsBool ((bits.getD i 0).eval env)) →
      (sumBitsRange bits start len).eval env = ((countBitsRange (bits.map (Lin.eval env)) start len : Nat) : F)
  | 0, _, _ => by simp [sumBitsRange, countBitsRange]
  | j + 1, hle, hbool => by
      have ih := eval_sumBitsRange bits env start j (by omega) (fun i hi => hbool i (by omega))
      simp only [sumBitsRange, countBitsRange, Lin.eval_add, Nat.cast_add, ih,
        vector_map_getD (Lin.eval env) bits (start + j) (by omega) 0 0]
      rcases hbool (start + j) (by omega) with h | h <;> simp [h]

private theorem lt_mod_pow2_run_false {k : Nat} (bits : Vector F k) (bound start : Nat) :
    ∀ len, (∀ j, j < len → bound.testBit (start + j) = false) →
      (bitsPrefixNat bits (start + len) < bound % 2 ^ (start + len) ↔
        (∀ j, j < len → bits.getD (start + j) 0 ≠ 1) ∧ bitsPrefixNat bits start < bound % 2 ^ start)
  | 0, _ => by simp
  | j + 1, hzero => by
      have ih := lt_mod_pow2_run_false bits bound start j (fun i hi => hzero i (Nat.lt_succ_of_lt hi))
      rw [← Nat.add_assoc, bitsPrefixNat_lt_succ_iff, hzero j (Nat.lt_succ_self j)]; simp only [Bool.false_eq_true, ↓reduceIte, ih]
      exact ⟨fun ⟨hb, hall, hlt⟩ => ⟨fun i hi => if hij : i = j then hij ▸ hb else hall i (by omega), hlt⟩,
        fun ⟨hall, hlt⟩ => ⟨hall j (Nat.lt_succ_self j), fun i hi => hall i (Nat.lt_succ_of_lt hi), hlt⟩⟩

private theorem lt_mod_pow2_run_true {k : Nat} (bits : Vector F k) (bound start : Nat) :
    ∀ len, (∀ j, j < len → bound.testBit (start + j) = true) →
      (bitsPrefixNat bits (start + len) < bound % 2 ^ (start + len) ↔
        (∃ j, j < len ∧ bits.getD (start + j) 0 ≠ 1) ∨ bitsPrefixNat bits start < bound % 2 ^ start)
  | 0, _ => by simp
  | j + 1, hone => by
      have ih := lt_mod_pow2_run_true bits bound start j (fun i hi => hone i (Nat.lt_succ_of_lt hi))
      rw [← Nat.add_assoc, bitsPrefixNat_lt_succ_iff, hone j (Nat.lt_succ_self j)]; simp only [↓reduceIte, ih]
      exact ⟨fun h => by rcases h with hb | ⟨i, hi, hne⟩ | hlt; exact Or.inl ⟨j, Nat.lt_succ_self j, hb⟩; exact Or.inl ⟨i, Nat.lt_succ_of_lt hi, hne⟩; exact Or.inr hlt,
        fun h => by rcases h with ⟨i, hi, hne⟩ | hlt; exact if hij : i = j then Or.inl (hij ▸ hne) else Or.inr (Or.inl ⟨i, by omega, hne⟩); exact Or.inr (Or.inr hlt)⟩

private theorem run_true_eval {k : Nat} (bound : Nat) (bits : Vector (Lin F) k) (env : Env F)
    (m r : Nat) (hm : m + 1 ≤ k) (hr_le : r ≤ m + 1) (hrun_mod : r + 1 < FieldModel.modulus F)
    (hr_eq : r = constBitRunLen bound true (m + 1)) (hbool : ∀ i, i < m + 1 → IsBool ((bits.getD i 0).eval env))
    (prev : Option (Lin F))
    (hprev : match prev with
      | none => ¬ (bitsPrefixNat (bits.map (Lin.eval env)) (m + 1 - r) < bound % 2 ^ (m + 1 - r))
      | some w => w.eval env = if bitsPrefixNat (bits.map (Lin.eval env)) (m + 1 - r) < bound % 2 ^ (m + 1 - r) then 1 else 0)
    {z : F} (hz : z = if (match prev with
      | none => (Lin.compact (Lin.const (r : F) - Lin.compact (sumBitsRange bits (m + 1 - r) r))).eval env
      | some w => (Lin.compact (Lin.compact (Lin.const (r : F) - Lin.compact (sumBitsRange bits (m + 1 - r) r)) + w)).eval env) = 0 then 1 else 0) :
    1 - z = if bitsPrefixNat (bits.map (Lin.eval env)) (m + 1) < bound % 2 ^ (m + 1) then 1 else 0 := by
  set start := m + 1 - r
  have hsum := eval_sumBitsRange bits env start r (by omega) (fun i hi => hbool i (by omega))
  set cnt := countBitsRange (bits.map (Lin.eval env)) start r
  have hcnt_le := countBitsRange_le (bits.map (Lin.eval env)) start r
  have hlt_iff := lt_mod_pow2_run_true (bits.map (Lin.eval env)) bound start r
    (fun j hj => constBitRunLen_testBit bound true (m + 1) (start + j) (by omega) (by omega))
  rw [show start + r = m + 1 by omega] at hlt_iff
  have hex_iff : r - cnt = 0 ↔ ¬ ∃ j, j < r ∧ (bits.map (Lin.eval env)).getD (start + j) 0 ≠ 1 := by
    rw [show r - cnt = 0 ↔ cnt = r by omega, countBitsRange_eq_len_iff]; push Not; rfl
  have hinv_eval : ((r : F) - (cnt : F)) = ((r - cnt : Nat) : F) := (Nat.cast_sub hcnt_le).symm
  cases prev with
  | none =>
      simp only [Lin.eval_compact, Lin.eval_sub, Lin.eval_const, hsum, hinv_eval] at hz; rw [hz]
      have h0 : (((r - cnt : Nat) : F) = 0) ↔ ¬ (bitsPrefixNat (bits.map (Lin.eval env)) (m + 1) < bound % 2 ^ (m + 1)) := by
        rw [natCast_eq_zero_iff_of_lt (by omega), hex_iff, hlt_iff]; simp [hprev]
      by_cases h : bitsPrefixNat (bits.map (Lin.eval env)) (m + 1) < bound % 2 ^ (m + 1) <;> simp [h, h0]
  | some w =>
      have hw_bool : IsBool (w.eval env) := hprev ▸ IsBool.ite _
      simp only [Lin.eval_compact, Lin.eval_add, Lin.eval_sub, Lin.eval_const, hsum, hinv_eval] at hz; rw [hz]
      set wn := if w.eval env = 1 then 1 else 0
      have hwn_eval : w.eval env = (wn : F) := by rcases hw_bool with hw | hw <;> simp [wn, hw]
      have hwn_le : wn ≤ 1 := by simp [wn]; split <;> omega
      have h0 : (((r - cnt : Nat) : F) + w.eval env = 0) ↔ ¬ (bitsPrefixNat (bits.map (Lin.eval env)) (m + 1) < bound % 2 ^ (m + 1)) := by
        rw [hwn_eval, ← Nat.cast_add, natCast_eq_zero_iff_of_lt (by omega), Nat.add_eq_zero_iff, hex_iff, hlt_iff, not_or]
        exact and_congr_right fun _ => by by_cases hlt : bitsPrefixNat (bits.map (Lin.eval env)) start < bound % 2 ^ start <;> simp [wn, hprev, hlt]
      by_cases h : bitsPrefixNat (bits.map (Lin.eval env)) (m + 1) < bound % 2 ^ (m + 1) <;> simp [h, h0]

private theorem run_false_none_eval {k : Nat} (bound : Nat) (bits : Vector (Lin F) k) (env : Env F)
    (m r : Nat) (hr_le : r ≤ m + 1) (hr_eq : r = constBitRunLen bound false (m + 1))
    (hprev : ¬ (bitsPrefixNat (bits.map (Lin.eval env)) (m + 1 - r) < bound % 2 ^ (m + 1 - r))) :
    ¬ (bitsPrefixNat (bits.map (Lin.eval env)) (m + 1) < bound % 2 ^ (m + 1)) := by
  have hlt_iff := lt_mod_pow2_run_false (bits.map (Lin.eval env)) bound (m + 1 - r) r
    (fun j hj => constBitRunLen_testBit bound false (m + 1) (m + 1 - r + j) (by omega) (by omega))
  rw [show m + 1 - r + r = m + 1 by omega] at hlt_iff
  exact fun hlt => hprev (hlt_iff.mp hlt).2

private theorem run_false_some_eval {k : Nat} (bound : Nat) (bits : Vector (Lin F) k) (env : Env F)
    (m r : Nat) (hm : m + 1 ≤ k) (hr_le : r ≤ m + 1) (hrun_mod : r + 1 < FieldModel.modulus F)
    (hr_eq : r = constBitRunLen bound false (m + 1)) (hbool : ∀ i, i < m + 1 → IsBool ((bits.getD i 0).eval env))
    {w : Lin F} (hprev : w.eval env = if bitsPrefixNat (bits.map (Lin.eval env)) (m + 1 - r) < bound % 2 ^ (m + 1 - r) then 1 else 0)
    {z : F} (hz : z = if (Lin.compact (Lin.compact (sumBitsRange bits (m + 1 - r) r) + (1 - w))).eval env = 0 then 1 else 0) :
    z = if bitsPrefixNat (bits.map (Lin.eval env)) (m + 1) < bound % 2 ^ (m + 1) then 1 else 0 := by
  set start := m + 1 - r
  have hsum := eval_sumBitsRange bits env start r (by omega) (fun i hi => hbool i (by omega))
  set cnt := countBitsRange (bits.map (Lin.eval env)) start r
  have hcnt_le := countBitsRange_le (bits.map (Lin.eval env)) start r
  have hlt_iff := lt_mod_pow2_run_false (bits.map (Lin.eval env)) bound start r
    (fun j hj => constBitRunLen_testBit bound false (m + 1) (start + j) (by omega) (by omega))
  rw [show start + r = m + 1 by omega] at hlt_iff
  have hw_bool : IsBool (w.eval env) := hprev ▸ IsBool.ite _
  simp only [Lin.eval_compact, Lin.eval_add, Lin.eval_sub, Lin.eval_one, hsum] at hz; rw [hz]
  set wn := if w.eval env = 1 then 0 else 1
  have hwn_eval : (1 : F) - w.eval env = (wn : F) := by rcases hw_bool with hw | hw <;> simp [wn, hw]
  have hwn_le : wn ≤ 1 := by simp [wn]; split <;> omega
  have hcond : ((cnt : F) + (1 - w.eval env) = 0) ↔ bitsPrefixNat (bits.map (Lin.eval env)) (m + 1) < bound % 2 ^ (m + 1) := by
    rw [hwn_eval, ← Nat.cast_add, natCast_eq_zero_iff_of_lt (by omega), Nat.add_eq_zero_iff, countBitsRange_eq_zero_iff, hlt_iff]
    exact and_congr_right fun _ => by by_cases hlt : bitsPrefixNat (bits.map (Lin.eval env)) start < bound % 2 ^ start <;> simp [wn, hprev, hlt]
  by_cases h : bitsPrefixNat (bits.map (Lin.eval env)) (m + 1) < bound % 2 ^ (m + 1) <;> simp [h, hcond]

private theorem lessThanConstFastAux_triple {k : Nat} (bound : Nat) (bits : Vector (Lin F) k) :
    ∀ m, m ≤ k → ∀ post eposts, Std.WP.Triple (lessThanConstFastAux (H := H) bound bits m)
      (fun mode n => LtOptPre bits m mode n ∧ ∀ res s, n ≤ s → LtOptPost bound bits m res mode s → post res mode s)
      post eposts := by
  intro m; induction m using Nat.strong_induction_on with
  | ind m ih_strong =>
    cases m with
    | zero =>
        intro _ post eposts; unfold lessThanConstFastAux
        sym =>
          vcgen
          · tactic =>
              split_cmode
              case sound | complete => rename_i hpre; exact hpre.2 none _ (Nat.le_refl _) (by simp [bitsPrefixNat, Nat.mod_one])
              case causal.false | causal.true => rename_i hpre; exact hpre.2 none _ (Nat.le_refl _) (fun _ h => by cases h)
    | succ m =>
        intro hm post eposts
        set bit := bound.testBit m; set r := constBitRunLen bound bit (m + 1)
        have hr_le := constBitRunLen_le bound bit (m + 1)
        by_cases hrun : 3 ≤ r ∧ r + 1 < PrimeField.modulus F
        · have hih := ih_strong (m + 1 - r) (by omega) (by omega)
          rw [lessThanConstFastAux, dite_eq_left (show 3 ≤ constBitRunLen bound (bound.testBit m) (m + 1) ∧
            constBitRunLen bound (bound.testBit m) (m + 1) + 1 < PrimeField.modulus F from hrun)]
          by_cases htb : bound.testBit m = true
          · have hr_eq : constBitRunLen bound true (m + 1) = r := by simp [r, bit, htb]
            simp only [htb, hr_eq, ↓reduceIte]
            sym =>
              vcgen [hih]
              · tactic =>
                  clear hih; split_cmode
                  case sound | complete => rename_i hpre; exact fun i hi => hpre.1 i (by omega)
                  case causal.false | causal.true => rename_i hpre; exact hpre.1
              · tactic => clear hih; split_cmode <;> subst_vars; case causal.false | causal.true => rename_i hle hpre _; have := sumBitsRange_wfBelow bits (m + 1 - r) (fun i hi => (hpre.1 i hi).mono hle) r; grind
              · tactic =>
                  clear hih; split_cmode <;> subst_vars
                  case sound | complete => rename_i hpre hprev hz; exact hpre.2 _ _ (by omega) (by simpa [Lin.eval_sub, Lin.eval_one] using run_true_eval bound bits _ m r hm hr_le hrun.2 hr_eq.symm hpre.1 none hprev hz)
                  case causal.false | causal.true => rename_i hpre hz _; exact hpre.2 _ _ (by omega) (fun _ h => by cases h; grind)
              · tactic => clear hih; split_cmode <;> subst_vars; case causal.false | causal.true => rename_i hle _ hpre hprev; have := sumBitsRange_wfBelow bits (m + 1 - r) (fun i hi => (hpre.1 i hi).mono hle) r; have := hprev _ rfl; grind
              · tactic =>
                  clear hih; split_cmode <;> subst_vars
                  case sound | complete => rename_i hpre hprev hz; exact hpre.2 _ _ (by omega) (by simpa [Lin.eval_sub, Lin.eval_one] using run_true_eval bound bits _ m r hm hr_le hrun.2 hr_eq.symm hpre.1 (some _) hprev hz)
                  case causal.false | causal.true => rename_i hpre hz _; exact hpre.2 _ _ (by omega) (fun _ h => by cases h; grind)
          · have htb_f := Bool.eq_false_iff.mpr htb; have hr_eq : constBitRunLen bound false (m + 1) = r := by simp [r, bit, htb_f]
            simp only [htb_f, hr_eq, Bool.false_eq_true, ↓reduceIte]
            sym =>
              vcgen [hih]
              · tactic =>
                  clear hih; split_cmode
                  case sound | complete => rename_i hpre; exact fun i hi => hpre.1 i (by omega)
                  case causal.false | causal.true => rename_i hpre; exact hpre.1
              · tactic =>
                  clear hih; split_cmode <;> subst_vars
                  case sound | complete => rename_i hpre hprev; exact hpre.2 none _ ‹_› (run_false_none_eval bound bits _ m r hr_le hr_eq.symm hprev)
                  case causal.false | causal.true => rename_i hpre _; exact hpre.2 none _ ‹_› (fun _ h => by cases h)
              · tactic => clear hih; split_cmode <;> subst_vars; case causal.false | causal.true => rename_i hle _ hpre hprev; have := sumBitsRange_wfBelow bits (m + 1 - r) (fun i hi => (hpre.1 i hi).mono hle) r; have := hprev _ rfl; grind
              · tactic =>
                  clear hih; split_cmode <;> subst_vars
                  case sound | complete => rename_i hpre hz hprev; exact hpre.2 _ _ (by omega) (run_false_some_eval bound bits _ m r hm hr_le hrun.2 hr_eq.symm hpre.1 hprev hz)
                  case causal.false | causal.true => rename_i hpre hz _; exact hpre.2 _ _ (by omega) (fun _ h => by cases h; exact hz)
        · rw [lessThanConstFastAux, dite_eq_right (show ¬ (3 ≤ constBitRunLen bound (bound.testBit m) (m + 1) ∧
            constBitRunLen bound (bound.testBit m) (m + 1) + 1 < PrimeField.modulus F) from hrun)]
          exact lessThanBitStep_triple bound bits m hm (ih_strong m (Nat.lt_succ_self m) (Nat.le_of_succ_le hm)) post eposts

theorem lessThanConstFast_relocVerified (k bound : Nat) :
    (lessThanConstSpec (F := F) (H := H) k bound).RelocVerified (lessThanConstFast (F := F) (H := H) k bound) :=
  lessThanConst_reloc_of_aux "lessThanConstFast" k bound (fun bits => lessThanConstFastAux bound bits k)
    (fun bits => lessThanConstFastAux_triple bound bits k (Nat.le_refl k))
theorem assertLessThanConstFast_relocVerified (k bound : Nat) :
    (assertLessThanConstSpec (F := F) (H := H) k bound).RelocVerified (assertLessThanConstFast (F := F) (H := H) k bound) :=
  assertLessThanConst_reloc_of_lt "assertLessThanConstFast" k bound _ (lessThanConstFast_relocVerified k bound)
theorem assertLessThanConstFast_causal (k bound : Nat) :
    GadgetCausal (F := F) (H := H) (In := Vec k) (Out := UnitShape) (assertLessThanConstFast k bound) :=
  (assertLessThanConstFast_relocVerified k bound).causal
theorem toBitsStrictFast_relocVerified (k bound : Nat) (hbound : bound ≤ FieldModel.modulus F) :
    (toBitsStrictSpec (F := F) (H := H) k bound).RelocVerified (Out := Vec k) (toBitsStrictFast (F := F) (H := H) k bound) :=
  toBitsStrict_reloc_of_assert "toBitsStrictFast" _ k bound hbound _ (assertLessThanConstFast_relocVerified k bound)
theorem toBitsStrictFast_relocVerified_modulus (k : Nat) (hk : FieldModel.modulus F ≤ 2 ^ k) :
    (toBitsStrictModulusSpec (F := F) (H := H) k).RelocVerified (Out := Vec k)
      (toBitsStrictFast (F := F) (H := H) k (FieldModel.modulus F)) :=
  toBitsStrict_modulus_of hk (toBitsStrictFast_relocVerified k (FieldModel.modulus F) (Nat.le_refl _))
theorem toBitsCanonicalFast_relocVerified (k : Nat) (hk : FieldModel.modulus F ≤ 2 ^ k) :
    (toBitsStrictModulusSpec (F := F) (H := H) k).RelocVerified (Out := Vec k) (toBitsCanonicalFast (F := F) (H := H) k) := by
  have hv := toBitsStrictFast_relocVerified_modulus (F := F) (H := H) k hk
  rw [← FieldModel.primeField_modulus (F := F)] at hv
  exact guard_reloc (p := decide (PrimeField.modulus F ≤ 2 ^ k)) (decide_eq_true (by rwa [FieldModel.primeField_modulus])) _ hv
theorem toBitsCanonicalFast_causal (k : Nat) :
    GadgetCausal (F := F) (H := H) (In := Single) (Out := Vec k) (toBitsCanonicalFast k) := by
  intro n x hx; simp only [toBitsCanonicalFast, opsCausal_bind_guard, output_bind_guard, size_bind_guard]
  exact toBitsStrict_causal_of "toBitsStrictFast" _ k (PrimeField.modulus F) _
    (assertLessThanConstFast_causal k (PrimeField.modulus F)) n x hx

end LessThanConstFast
end Lurk
