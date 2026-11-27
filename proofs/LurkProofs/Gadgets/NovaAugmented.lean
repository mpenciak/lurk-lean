module

public import LurkProofs.Field
public import LurkProofs.Tactics
public import LurkProofs.Shape
public import LurkProofs.CircuitWP
public import LurkProofs.Tactics.Sym
public import LurkProofs.Gadgets.Basic
public import LurkProofs.Gadgets.Bits
public import LurkProofs.Gadgets.Curve
public import LurkProofs.Gadgets.NonNative
public import LurkProofs.Gadgets.Poseidon
public import LurkProofs.Gadgets.Transcript
public import LurkProofs.Gadgets.NovaFold
public import Lurk.Nova.AugmentedGadgets

/-!
# Single-Pass Verification of Reusable Helper Gadgets for Nova Augmented Step Circuits

Proves single-pass 4-mode `RelocVerified` (and projects `Verified`, `Implements`, `Sound`,
`Complete`, and `GadgetCausal`) for every reusable helper gadget in
`Lurk/Nova/AugmentedGadgets.lean` (decisions D12, D16, D18, D31, D33, D52, D85, D86):

1. **Default running instance** (`defaultCycleRelaxedInstance` / `defaultCycleRelaxedInstanceLin`)
   and `AllWires` `@[simp]` lemmas for `IVCStateHashInput` and `IVCHashOut`.
2. **Conditional equality assertions** (`AssertSpec`, `prop := c = 0 ∨ a = b`):
   `condAssertEq`, `condAssertVecEq`, `condAssertLimbsEq`, `condAssertCurvePointEq`,
   `condAssertCycleRelaxedEq`.
3. **Unconditional structural equality assertions** (`AssertSpec`, `prop := a = b`):
   `assertVecEq`, `assertCurvePointEq`, `assertCycleRelaxedEq`.
4. **Conditional selectors** (`Spec`, `pre := IsBool cond`, `post := out = if cond = 1 then a else b`):
   `selectVec` (via `selectShape_spec`), `selectLimbs`, `selectCycleRelaxedWith`,
   `selectCycleRelaxed`.
5. **250-bit cross-field IVC state hash & limbs bridge**:
   - `ivcStateHashFullGadgetWith` (automated SAFE `IOPattern` stepping via `vcgen` + `grind`),
   - `ivcStateHashGadgetWith` / `ivcStateHashCompact`,
   - `assertNativeMatchesLimbsWith` / `assertNativeMatchesLimbs`.
-/

set_option experimental.vcgen true

@[expose] public section

open scoped Std.WP

namespace Lurk

/-! ## `AllWires` Lemmas and Default-Instance Laws -/

section ShapeHelpers

@[simp] theorem allWires_ivcStateHashInput {stateArity ioArity k : Nat} {α : Type}
    (P : α → Prop) (inp : IVCStateHashInput stateArity ioArity k α) :
    AllWires.all (T := IVCStateHashInput stateArity ioArity k) P inp ↔
      P inp.ppDigest ∧
      P inp.i ∧
      (∀ (j : Nat) (hj : j < stateArity), P inp.z0[j]) ∧
      (∀ (j : Nat) (hj : j < stateArity), P inp.zi[j]) ∧
      AllWires.all P inp.U ∧
      P inp.r := Iff.rfl

@[simp] theorem allWires_ivcHashOut {k : Nat} {α : Type} (P : α → Prop) (out : IVCHashOut k α) :
    AllWires.all (T := IVCHashOut k) P out ↔ P out.hNative ∧ AllWires.all P out.hLimbs :=
  Iff.rfl

/-- `defaultCycleRelaxedInstanceLin` contains only constant wires, so every wire satisfies
`Lin.wfBelow b n` for any `b` and `n`. -/
theorem defaultCycleRelaxedInstanceLin_wfBelow {F : Type} [PrimeField F]
    (arity k : Nat) (b : Bool) (n : Nat) :
    AllWires.all (T := CycleRelaxedR1CSInstance arity k) (Lin.wfBelow b n)
      (defaultCycleRelaxedInstanceLin (F := F) arity k) := by
  simp only [allWires_cycleRelaxedR1CS, allWires_curvePoint, allWires_limbs,
    defaultCycleRelaxedInstanceLin, CurvePoint.infLin, Vector.getElem_replicate]
  exact ⟨⟨(Lin.wfBelow_const _ _ _).mpr trivial, (Lin.wfBelow_const _ _ _).mpr trivial,
          (Lin.wfBelow_const _ _ _).mpr trivial⟩,
         ⟨(Lin.wfBelow_const _ _ _).mpr trivial, (Lin.wfBelow_const _ _ _).mpr trivial,
          (Lin.wfBelow_const _ _ _).mpr trivial⟩,
         (Lin.wfBelow_zero _ _).mpr trivial,
         fun _ _ _ _ => (Lin.wfBelow_zero _ _).mpr trivial⟩

/-- `defaultCycleRelaxedInstanceLin` contains only constant wires, so every wire satisfies
`Lin.auxBelow n` for any `n`. -/
theorem defaultCycleRelaxedInstanceLin_auxBelow {F : Type} [PrimeField F] (arity k n : Nat) :
    AllWires.all (T := CycleRelaxedR1CSInstance arity k) (Lin.auxBelow n)
      (defaultCycleRelaxedInstanceLin (F := F) arity k) :=
  LawfulShape.all_mono (fun _ h => (Lin.wfBelow_false _ _).mp h)
    (defaultCycleRelaxedInstanceLin_wfBelow (F := F) arity k false n)

end ShapeHelpers

section NativeLaws

variable {F : Type} [FieldModel F]

/-- Convenience elimination for conditional equality assertions: when `c = 1`, `c = 0 ∨ a = b`
yields `a = b`. -/
theorem eq_of_cond_one {α : Type} {c : F} {a b : α} (h : c = 0 ∨ a = b) (hc : c = 1) :
    a = b :=
  h.resolve_left (hc ▸ one_ne_zero)

/-- Both commitments of `defaultCycleRelaxedInstance` are canonical infinity, hence on any curve
`y² = x³ + b`. -/
theorem onCurve_defaultCycleRelaxedInstance (b : F) (arity k : Nat) :
    onCurve b (defaultCycleRelaxedInstance (F := F) arity k).commW ∧
    onCurve b (defaultCycleRelaxedInstance (F := F) arity k).commE :=
  ⟨onCurve_inf b, onCurve_inf b⟩

/-- Every public-input limb vector of `defaultCycleRelaxedInstance` is `w`-bounded. -/
theorem limbsBounded_defaultCycleRelaxedInstance (w arity k : Nat) :
    ∀ j (hj : j < arity), limbsBounded w (defaultCycleRelaxedInstance (F := F) arity k).x[j] := by
  intro j hj i hi
  simp [defaultCycleRelaxedInstance, FieldModel.primeField_toNat, Nat.two_pow_pos w]

private theorem limbsToNatAux_replicate_zero (w k : Nat) :
    ∀ (m : Nat) (hm : m ≤ k),
      limbsToNatAux w (Vector.replicate k (0 : F)) m hm = 0
  | 0, _ => rfl
  | m + 1, hm => by
    simp [limbsToNatAux, FieldModel.primeField_toNat,
      limbsToNatAux_replicate_zero w k m (Nat.le_of_succ_le hm)]

/-- Every public-input limb vector of `defaultCycleRelaxedInstance` evaluates to `0`. -/
theorem limbsToNat_defaultCycleRelaxedInstance (w arity k : Nat) :
    ∀ j (hj : j < arity),
      limbsToNat w (defaultCycleRelaxedInstance (F := F) arity k).x[j] = 0 := by
  intro j hj
  simp only [defaultCycleRelaxedInstance, Vector.getElem_replicate, limbsToNat]
  exact limbsToNatAux_replicate_zero w k k (Nat.le_refl k)

/-- Native invariants of `ivcStateHashWith`: when `hashBits ≤ k * w`, `2 ^ hashBits ≤ modulus F`,
and `2 ^ w ≤ modulus F`, the output limbs are `w`-bounded and represent the exact same `< 2 ^ hashBits`
integer as `hNative`. -/
theorem ivcStateHashWith_props {stateArity ioArity k rate : Nat} (hr : 0 < rate)
    (perm : Vector F (rate + 1) → Vector F (rate + 1)) (w hashBits : Nat)
    (hkw : hashBits ≤ k * w)
    (hhb : 2 ^ hashBits ≤ FieldModel.modulus F)
    (hw : 2 ^ w ≤ FieldModel.modulus F)
    (inp : IVCStateHashInput stateArity ioArity k F) :
    let out := ivcStateHashWith hr perm w hashBits inp
    limbsBounded w out.hLimbs ∧
    limbsToNat w out.hLimbs = FieldModel.toNat out.hNative ∧
    FieldModel.toNat out.hNative < 2 ^ hashBits ∧
    FieldModel.toNat out.hNative =
      FieldModel.toNat (ivcStateHashFullWith hr perm inp) % 2 ^ hashBits := by
  intro out
  set hTrunc := FieldModel.toNat (ivcStateHashFullWith hr perm inp) % 2 ^ hashBits with hhTrunc
  have hlt_hb : hTrunc < 2 ^ hashBits := Nat.mod_lt _ (Nat.two_pow_pos hashBits)
  have hlt_mod : hTrunc < FieldModel.modulus F := Nat.lt_of_lt_of_le hlt_hb hhb
  have hpow_le : 2 ^ hashBits ≤ (2 ^ w) ^ k := by
    rw [← Nat.pow_mul, Nat.mul_comm w k]
    exact Nat.pow_le_pow_right (by omega) hkw
  have hlt_kw : hTrunc < (2 ^ w) ^ k := Nat.lt_of_lt_of_le hlt_hb hpow_le
  have hnat_native : FieldModel.toNat out.hNative = hTrunc := by
    change FieldModel.toNat ((hTrunc : Nat) : F) = hTrunc
    exact FieldModel.toNat_natCast_of_lt hlt_mod
  have hbd : limbsBounded w out.hLimbs := by
    change limbsBounded w (natToLimbs k w hTrunc)
    exact limbsBounded_natToLimbs hw hTrunc
  have hlimbs_nat : limbsToNat w out.hLimbs = hTrunc := by
    change limbsToNat w (natToLimbs k w hTrunc) = hTrunc
    exact limbsToNat_natToLimbs hw hlt_kw
  exact ⟨hbd, hlimbs_nat.trans hnat_native.symm, hnat_native ▸ hlt_hb, hnat_native⟩

end NativeLaws

/-! ## Generic `forVec` Equality-Assertion Helpers -/

section GenericForVec

variable {F H : Type} [FieldModel F]

@[grind =] private theorem map_evalShape_single {m : Nat} (env : Env F) (v : Vector (Lin F) m) :
    v.map (evalShape (In := Single) env) = v.map (fun x => Lin.eval env x) := rfl

@[grind =] private theorem map_evalShape_limbs {m k : Nat} (env : Env F)
    (v : Vector (Limbs k (Lin F)) m) :
    v.map (evalShape (In := Limbs k) env) =
      v.map (fun x => { limbs := Vector.map (Lin.eval env) x.limbs }) := rfl

/-- Generic single-pass `Std.WP.Triple` for a `Circuit.forVec` loop applying a verified
conditional equality assertion element-by-element across two length-`m` vectors of `S`-values. -/
private theorem forVec_condAssert_triple {S : Type → Type} [Shape S] [AllWires S] [LawfulShape S]
    {m : Nat} (cond : Lin F) {g : S (Lin F) → S (Lin F) → Circuit F H Unit}
    (hg : ∀ x y (post : Unit → CMode F H → Nat → Prop) (eposts : Std.WP.EStackEnd),
      Std.WP.Triple (g x y)
        (fun mode n =>
          (match mode with
            | .sound _ => True
            | .complete _ env => cond.eval env = 0 ∨ evalShape env x = evalShape env y
            | .causal b =>
                cond.wfBelow b n ∧ AllWires.all (Lin.wfBelow b n) x ∧
                AllWires.all (Lin.wfBelow b n) y) ∧
          ∀ k, n ≤ k →
            (match mode with
              | .sound env | .complete _ env =>
                  cond.eval env = 0 ∨ evalShape env x = evalShape env y
              | .causal _ => True) →
            post () mode k)
        post eposts)
    (a b : Vector (S (Lin F)) m)
    (post : Unit → CMode F H → Nat → Prop) (eposts : Std.WP.EStackEnd) :
    Std.WP.Triple
      (Circuit.forVec (Vector.ofFn fun i : Fin m => (a[i], b[i])) fun pq => g pq.1 pq.2)
      (fun mode n =>
        (match mode with
          | .sound _ => True
          | .complete _ env =>
              cond.eval env = 0 ∨ a.map (evalShape env) = b.map (evalShape env)
          | .causal noPub =>
              cond.wfBelow noPub n ∧
              (∀ i (hi : i < m), AllWires.all (Lin.wfBelow noPub n) a[i]) ∧
              (∀ i (hi : i < m), AllWires.all (Lin.wfBelow noPub n) b[i])) ∧
        ∀ k, n ≤ k →
          (match mode with
            | .sound env | .complete _ env =>
                cond.eval env = 0 ∨ a.map (evalShape env) = b.map (evalShape env)
            | .causal _ => True) →
          post () mode k)
      post eposts := by
  constructor
  intro mode n ⟨hpre, hcont⟩
  let xs : Vector (S (Lin F) × S (Lin F)) m := Vector.ofFn fun i : Fin m => (a[i], b[i])
  let Inv : Nat → CMode F H → Nat → Prop := fun i mode' s =>
    mode' = mode ∧ n ≤ s ∧
    match mode with
    | .sound env | .complete _ env =>
        ∀ j (hj : j < i) (hjm : j < m),
          cond.eval env = 0 ∨ evalShape env a[j] = evalShape env b[j]
    | .causal _ => True
  have hloop := forVec_spec xs (fun pq => g pq.1 pq.2) Inv post eposts
    (fun i hi => by
      have hget : xs[i] = (a[i], b[i]) := by simp [xs]
      rw [hget]
      refine Std.WP.Triple.intro (Std.WP.Triple.entails_wp_of_pre (hg a[i] b[i] _ eposts) ?_)
      intro mode' s hinv
      rcases hinv with ⟨rfl, hns, hdone⟩
      refine ⟨?_, fun s' hss' hstep => ⟨rfl, Nat.le_trans hns hss', ?_⟩⟩
      · cases mode' with
        | sound _ => trivial
        | complete _ env =>
            rcases hpre with h0 | heq
            · exact Or.inl h0
            · right
              have hv := congrArg (fun v : Vector (S F) m => v[i]) heq
              simpa [Vector.getElem_map] using hv
        | causal noPub =>
            exact ⟨hpre.1.mono hns,
              LawfulShape.all_wfBelow_mono hns (hpre.2.1 i hi),
              LawfulShape.all_wfBelow_mono hns (hpre.2.2 i hi)⟩
      · cases mode' with
        | sound env | complete _ env =>
            intro j hj hjm
            by_cases hji : j < i
            · exact hdone j hji hjm
            · have hjeq : j = i := by omega
              subst hjeq; exact hstep
        | causal _ => trivial)
    (fun mode' s hinv => by
      rcases hinv with ⟨rfl, hns, hdone⟩
      apply hcont s hns
      cases mode' with
      | sound env | complete _ env =>
          by_cases h0 : cond.eval env = 0
          · exact Or.inl h0
          · right; ext i hi
            simpa [Vector.getElem_map] using (hdone i hi hi).resolve_left h0
      | causal _ => trivial)
  exact hloop.le_wp mode n ⟨rfl, Nat.le_refl n, by cases mode <;> simp⟩

/-- Generic single-pass `Std.WP.Triple` for a `Circuit.forVec` loop applying a verified
unconditional equality assertion element-by-element across two length-`m` vectors of `S`-values. -/
private theorem forVec_assert_triple {S : Type → Type} [Shape S] [AllWires S] [LawfulShape S]
    {m : Nat} {g : S (Lin F) → S (Lin F) → Circuit F H Unit}
    (hg : ∀ x y (post : Unit → CMode F H → Nat → Prop) (eposts : Std.WP.EStackEnd),
      Std.WP.Triple (g x y)
        (fun mode n =>
          (match mode with
            | .sound _ => True
            | .complete _ env => evalShape env x = evalShape env y
            | .causal b =>
                AllWires.all (Lin.wfBelow b n) x ∧ AllWires.all (Lin.wfBelow b n) y) ∧
          ∀ k, n ≤ k →
            (match mode with
              | .sound env | .complete _ env => evalShape env x = evalShape env y
              | .causal _ => True) →
            post () mode k)
        post eposts)
    (a b : Vector (S (Lin F)) m)
    (post : Unit → CMode F H → Nat → Prop) (eposts : Std.WP.EStackEnd) :
    Std.WP.Triple
      (Circuit.forVec (Vector.ofFn fun i : Fin m => (a[i], b[i])) fun pq => g pq.1 pq.2)
      (fun mode n =>
        (match mode with
          | .sound _ => True
          | .complete _ env => a.map (evalShape env) = b.map (evalShape env)
          | .causal noPub =>
              (∀ i (hi : i < m), AllWires.all (Lin.wfBelow noPub n) a[i]) ∧
              (∀ i (hi : i < m), AllWires.all (Lin.wfBelow noPub n) b[i])) ∧
        ∀ k, n ≤ k →
          (match mode with
            | .sound env | .complete _ env => a.map (evalShape env) = b.map (evalShape env)
            | .causal _ => True) →
          post () mode k)
      post eposts := by
  have hc := forVec_condAssert_triple (S := S) 1 (g := g)
    (fun x y p ep => Std.WP.Triple.intro (Std.WP.Triple.entails_wp_of_pre (hg x y p ep) fun mode n ⟨hpre, hcont⟩ => by
      cases mode with
      | sound env => exact ⟨trivial, fun k hnk h => hcont k hnk (Or.inr h)⟩
      | complete h env => exact ⟨hpre.resolve_left (by simp [Lin.eval_one]), fun k hnk heq => hcont k hnk (Or.inr heq)⟩
      | causal b => exact ⟨hpre.2, hcont⟩))
    a b post eposts
  refine Std.WP.Triple.intro (Std.WP.Triple.entails_wp_of_pre hc fun mode n ⟨hpre, hcont⟩ => ?_)
  cases mode with
  | sound env => exact ⟨trivial, fun k hnk h => hcont k hnk (h.resolve_left (by simp [Lin.eval_one]))⟩
  | complete h env => exact ⟨Or.inr hpre, fun k hnk h => hcont k hnk (h.resolve_left (by simp [Lin.eval_one]))⟩
  | causal noPub => exact ⟨⟨(Lin.wfBelow_one _ _).mpr trivial, hpre⟩, hcont⟩

end GenericForVec

/-! ## Conditional Equality Assertions -/

section CondAssertProofs

variable {F H : Type} [FieldModel F]

/-- `AssertSpec` for `condAssertEq`: enforces `cond = 0 ∨ a = b`.
In particular, whenever `cond = 1` (or `cond ≠ 0`), `a = b` holds; completeness holds whenever
`cond = 0 ∨ a = b`. -/
def condAssertEqSpec : AssertSpec F H (Triple Single Single Single) where
  prop cab := cab.1 = 0 ∨ cab.2.1 = cab.2.2

@[simp, lurk_circuit] theorem size_condAssertEq (cond a b : Lin F) (label : String := "") (n : Nat) :
    (condAssertEq (H := H) cond a b label).size n = 0 := by
  simp [condAssertEq]

theorem condAssertEq_relocVerified (label : String := "") :
    (condAssertEqSpec (F := F) (H := H)).RelocVerified
      (fun cab => condAssertEq (H := H) cab.1 cab.2.1 cab.2.2 label) := by
  apply cwp_to_assert_relocVerified
  intro cab
  dsimp only [condAssertEqSpec]
  vcgen
  all_goals split_cmode <;> grind

theorem condAssertEq_sound (label : String := "") :
    (condAssertEqSpec (F := F) (H := H)).Sound
      (fun cab => condAssertEq (H := H) cab.1 cab.2.1 cab.2.2 label) :=
  (condAssertEq_relocVerified label).sound

theorem condAssertEq_complete (label : String := "") :
    (condAssertEqSpec (F := F) (H := H)).Complete
      (fun cab => condAssertEq (H := H) cab.1 cab.2.1 cab.2.2 label) :=
  (condAssertEq_relocVerified label).complete

/-- `AssertSpec` for `condAssertVecEq`: enforces `cond = 0 ∨ a = b` on length-`m` vectors. -/
def condAssertVecEqSpec {m : Nat} : AssertSpec F H (Triple Single (Vec m) (Vec m)) where
  prop cab := cab.1 = 0 ∨ cab.2.1 = cab.2.2

@[simp, lurk_circuit] theorem size_condAssertVecEq {m : Nat} (cond : Lin F) (a b : Vector (Lin F) m) (n : Nat) :
    (condAssertVecEq (H := H) cond a b).size n = 0 := by
  circuit_simp [condAssertVecEq]
  exact Circuit.size_forVec_of_zero fun _ _ _ => by simp [condAssertEq]

theorem condAssertVecEq_relocVerified {m : Nat} :
    (condAssertVecEqSpec (F := F) (H := H) (m := m)).RelocVerified
      (fun cab => condAssertVecEq (H := H) cab.1 cab.2.1 cab.2.2) := by
  apply cwp_to_assert_relocVerified
  intro cab
  unfold condAssertVecEq condAssertVecEqSpec
  have hLoop := forVec_condAssert_triple (F := F) (H := H) (S := Single) cab.1
    (g := fun x y => condAssertEq cab.1 x y "conditional vector element equality")
    (fun x y post eposts => by
      have ht := (condAssertEq_relocVerified (F := F) (H := H)
        "conditional vector element equality").spec (cab.1, (x, y)) post eposts
      refine Std.WP.Triple.intro (Std.WP.Triple.entails_wp_of_pre ht ?_)
      intro mode n ⟨hp, hc⟩
      refine ⟨?_, fun k hnk hq => hc k hnk ?_⟩
      · cases mode with
        | sound _ => trivial
        | complete _ _ => exact ⟨trivial, hp, trivial⟩
        | causal _ => exact hp
      · cases mode with
        | sound _ | complete _ _ => exact hq
        | causal _ => trivial)
    cab.2.1 cab.2.2
  vcgen [hLoop]
  all_goals clear hLoop; split_cmode <;> grind

theorem condAssertVecEq_sound {m : Nat} :
    (condAssertVecEqSpec (F := F) (H := H) (m := m)).Sound
      (fun cab => condAssertVecEq (H := H) cab.1 cab.2.1 cab.2.2) :=
  condAssertVecEq_relocVerified.sound

theorem condAssertVecEq_complete {m : Nat} :
    (condAssertVecEqSpec (F := F) (H := H) (m := m)).Complete
      (fun cab => condAssertVecEq (H := H) cab.1 cab.2.1 cab.2.2) :=
  condAssertVecEq_relocVerified.complete

theorem condAssertVecEq_causal {m : Nat} :
    GadgetCausal (F := F) (H := H) (In := Triple Single (Vec m) (Vec m)) (Out := UnitShape)
      (fun cab => condAssertVecEq cab.1 cab.2.1 cab.2.2) :=
  condAssertVecEq_relocVerified.causal

/-- `AssertSpec` for `condAssertLimbsEq`: enforces `cond = 0 ∨ a = b` on `Limbs k`. -/
def condAssertLimbsEqSpec {k : Nat} : AssertSpec F H (Triple Single (Limbs k) (Limbs k)) where
  prop cab := cab.1 = 0 ∨ cab.2.1 = cab.2.2

@[simp, lurk_circuit] theorem size_condAssertLimbsEq {k : Nat} (cond : Lin F) (a b : Limbs k (Lin F)) (n : Nat) :
    (condAssertLimbsEq (H := H) cond a b).size n = 0 := by
  simp [condAssertLimbsEq]

theorem condAssertLimbsEq_relocVerified {k : Nat} :
    (condAssertLimbsEqSpec (F := F) (H := H) (k := k)).RelocVerified
      (fun cab => condAssertLimbsEq (H := H) cab.1 cab.2.1 cab.2.2) := by
  apply cwp_to_assert_relocVerified
  intro cab
  unfold condAssertLimbsEq condAssertLimbsEqSpec
  have hVec (c : Lin F) (a b : Vector (Lin F) k)
      (post : Unit → CMode F H → Nat → Prop) (eposts : Std.WP.EStackEnd) :
      Std.WP.Triple (condAssertVecEq c a b) _ post eposts :=
    (condAssertVecEq_relocVerified (F := F) (H := H) (m := k)).spec (c, (a, b)) post eposts
  vcgen [hVec]
  all_goals clear hVec; split_cmode
  all_goals try dsimp only [condAssertVecEqSpec] at *
  all_goals grind

theorem condAssertLimbsEq_sound {k : Nat} :
    (condAssertLimbsEqSpec (F := F) (H := H) (k := k)).Sound
      (fun cab => condAssertLimbsEq (H := H) cab.1 cab.2.1 cab.2.2) :=
  condAssertLimbsEq_relocVerified.sound

theorem condAssertLimbsEq_complete {k : Nat} :
    (condAssertLimbsEqSpec (F := F) (H := H) (k := k)).Complete
      (fun cab => condAssertLimbsEq (H := H) cab.1 cab.2.1 cab.2.2) :=
  condAssertLimbsEq_relocVerified.complete

theorem condAssertLimbsEq_causal {k : Nat} :
    GadgetCausal (F := F) (H := H) (In := Triple Single (Limbs k) (Limbs k)) (Out := UnitShape)
      (fun cab => condAssertLimbsEq cab.1 cab.2.1 cab.2.2) :=
  condAssertLimbsEq_relocVerified.causal

/-- `AssertSpec` for `condAssertCurvePointEq`: enforces `cond = 0 ∨ p = q` on `CurvePoint`. -/
def condAssertCurvePointEqSpec : AssertSpec F H (Triple Single CurvePoint CurvePoint) where
  prop cpq := cpq.1 = 0 ∨ cpq.2.1 = cpq.2.2

@[simp, lurk_circuit] theorem size_condAssertCurvePointEq (cond : Lin F) (p q : CurvePoint (Lin F)) (n : Nat) :
    (condAssertCurvePointEq (H := H) cond p q).size n = 0 := by
  simp [condAssertCurvePointEq, condAssertEq]

theorem condAssertCurvePointEq_relocVerified :
    (condAssertCurvePointEqSpec (F := F) (H := H)).RelocVerified
      (fun cpq => condAssertCurvePointEq (H := H) cpq.1 cpq.2.1 cpq.2.2) := by
  apply cwp_to_assert_relocVerified
  intro cpq
  unfold condAssertCurvePointEq condAssertCurvePointEqSpec
  vcgen
  all_goals split_cmode <;> grind

/-- `AssertSpec` for `condAssertCycleRelaxedEq`: enforces `cond = 0 ∨ u1 = u2` on
`CycleRelaxedR1CSInstance arity k`. -/
def condAssertCycleRelaxedEqSpec {arity k : Nat} :
    AssertSpec F H
      (Triple Single (CycleRelaxedR1CSInstance arity k) (CycleRelaxedR1CSInstance arity k)) where
  prop cuu := cuu.1 = 0 ∨ cuu.2.1 = cuu.2.2

@[simp, lurk_circuit] theorem size_condAssertCycleRelaxedEq {arity k : Nat} (cond : Lin F)
    (u1 u2 : CycleRelaxedR1CSInstance arity k (Lin F)) (n : Nat) :
    (condAssertCycleRelaxedEq (H := H) cond u1 u2).size n = 0 := by
  circuit_simp [condAssertCycleRelaxedEq]
  exact Circuit.size_forVec_of_zero fun _ _ _ => by simp

theorem condAssertCycleRelaxedEq_relocVerified {arity k : Nat} :
    (condAssertCycleRelaxedEqSpec (F := F) (H := H) (arity := arity) (k := k)).RelocVerified
      (fun cuu => condAssertCycleRelaxedEq (H := H) cuu.1 cuu.2.1 cuu.2.2) := by
  apply cwp_to_assert_relocVerified
  intro cuu
  unfold condAssertCycleRelaxedEq condAssertCycleRelaxedEqSpec
  have hPt (c : Lin F) (p q : CurvePoint (Lin F))
      (post : Unit → CMode F H → Nat → Prop) (eposts : Std.WP.EStackEnd) :
      Std.WP.Triple (condAssertCurvePointEq c p q) _ post eposts :=
    (condAssertCurvePointEq_relocVerified (F := F) (H := H)).spec (c, (p, q)) post eposts
  have hLoop := forVec_condAssert_triple (F := F) (H := H) (S := Limbs k) cuu.1
    (g := fun x y => condAssertLimbsEq cuu.1 x y)
    (fun x y post eposts => by
      have ht := (condAssertLimbsEq_relocVerified (F := F) (H := H) (k := k)).spec (cuu.1, (x, y)) post eposts
      refine Std.WP.Triple.intro (Std.WP.Triple.entails_wp_of_pre ht ?_)
      intro mode n ⟨hp, hc⟩
      refine ⟨?_, fun s hns hq => hc s hns ?_⟩
      · cases mode with
        | sound _ => trivial
        | complete _ _ => exact ⟨trivial, hp, trivial⟩
        | causal _ => exact hp
      · cases mode with
        | sound _ | complete _ _ => exact hq
        | causal _ => trivial)
    cuu.2.1.x cuu.2.2.x
  vcgen [hPt, hLoop]
  all_goals clear hPt hLoop; split_cmode
  all_goals try dsimp only [condAssertCurvePointEqSpec] at *
  all_goals grind [evalShape_limbs]

theorem condAssertCycleRelaxedEq_sound {arity k : Nat} :
    (condAssertCycleRelaxedEqSpec (F := F) (H := H) (arity := arity) (k := k)).Sound
      (fun cuu => condAssertCycleRelaxedEq (H := H) cuu.1 cuu.2.1 cuu.2.2) :=
  condAssertCycleRelaxedEq_relocVerified.sound

theorem condAssertCycleRelaxedEq_complete {arity k : Nat} :
    (condAssertCycleRelaxedEqSpec (F := F) (H := H) (arity := arity) (k := k)).Complete
      (fun cuu => condAssertCycleRelaxedEq (H := H) cuu.1 cuu.2.1 cuu.2.2) :=
  condAssertCycleRelaxedEq_relocVerified.complete

theorem condAssertCycleRelaxedEq_causal {arity k : Nat} :
    GadgetCausal (F := F) (H := H)
      (In := Triple Single (CycleRelaxedR1CSInstance arity k) (CycleRelaxedR1CSInstance arity k))
      (Out := UnitShape)
      (fun cuu => condAssertCycleRelaxedEq cuu.1 cuu.2.1 cuu.2.2) :=
  condAssertCycleRelaxedEq_relocVerified.causal

end CondAssertProofs

/-! ## Unconditional Structural Equality Assertions -/

section UncondAssertProofs

variable {F H : Type} [FieldModel F]

/-- `AssertSpec` for `assertVecEq`: enforces element-wise equality `a = b` on length-`m` vectors. -/
def assertVecEqSpec {m : Nat} : AssertSpec F H (Both (Vec m) (Vec m)) where
  prop ab := ab.1 = ab.2

@[simp, lurk_circuit] theorem size_assertVecEq {m : Nat} (a b : Vector (Lin F) m) (n : Nat) :
    (assertVecEq (H := H) a b).size n = 0 := by
  circuit_simp [assertVecEq]
  exact Circuit.size_forVec_of_zero fun _ _ _ => by simp [assertEq]

theorem assertVecEq_relocVerified {m : Nat} :
    (assertVecEqSpec (F := F) (H := H) (m := m)).RelocVerified
      (fun ab => assertVecEq (H := H) ab.1 ab.2) := by
  apply cwp_to_assert_relocVerified
  intro ab
  unfold assertVecEq assertVecEqSpec
  have hLoop := forVec_assert_triple (F := F) (H := H) (S := Single)
    (g := fun x y => assertEq x y "vector element equality")
    (fun x y post eposts => by
      have ht := (assertEq_relocVerified (F := F) (H := H)
        "vector element equality").spec (x, y) post eposts
      refine Std.WP.Triple.intro (Std.WP.Triple.entails_wp_of_pre ht ?_)
      intro mode n ⟨hp, hc⟩
      refine ⟨?_, fun k hnk hq => hc k hnk ?_⟩
      · cases mode with
        | sound _ => trivial
        | complete _ _ => exact ⟨trivial, hp, trivial⟩
        | causal _ => exact hp
      · cases mode with
        | sound _ | complete _ _ => exact hq
        | causal _ => trivial)
    ab.1 ab.2
  vcgen [hLoop]
  all_goals clear hLoop; split_cmode <;> grind

/-- `AssertSpec` for `assertCurvePointEq`: enforces coordinate-wise equality `p = q`. -/
def assertCurvePointEqSpec : AssertSpec F H (Both CurvePoint CurvePoint) where
  prop pq := pq.1 = pq.2

@[simp, lurk_circuit] theorem size_assertCurvePointEq (p q : CurvePoint (Lin F)) (n : Nat) :
    (assertCurvePointEq (H := H) p q).size n = 0 := by
  simp [assertCurvePointEq, assertEq]

theorem assertCurvePointEq_relocVerified :
    (assertCurvePointEqSpec (F := F) (H := H)).RelocVerified
      (fun pq => assertCurvePointEq (H := H) pq.1 pq.2) := by
  apply cwp_to_assert_relocVerified
  intro pq
  unfold assertCurvePointEq assertCurvePointEqSpec
  vcgen
  all_goals split_cmode <;> grind

/-- `AssertSpec` for `assertCycleRelaxedEq`: enforces structural equality `u1 = u2` on
`CycleRelaxedR1CSInstance arity k`. -/
def assertCycleRelaxedEqSpec {arity k : Nat} :
    AssertSpec F H
      (Both (CycleRelaxedR1CSInstance arity k) (CycleRelaxedR1CSInstance arity k)) where
  prop uu := uu.1 = uu.2

@[simp, lurk_circuit] theorem size_assertCycleRelaxedEq {arity k : Nat}
    (u1 u2 : CycleRelaxedR1CSInstance arity k (Lin F)) (n : Nat) :
    (assertCycleRelaxedEq (H := H) u1 u2).size n = 0 := by
  circuit_simp [assertCycleRelaxedEq, assertEq]
  exact Circuit.size_forVec_of_zero fun _ _ _ => by
    circuit_simp [assertLimbsEq]
    exact Circuit.size_forVec_of_zero fun _ _ _ => by simp [assertEq]

theorem assertCycleRelaxedEq_relocVerified {arity k : Nat} :
    (assertCycleRelaxedEqSpec (F := F) (H := H) (arity := arity) (k := k)).RelocVerified
      (fun uu => assertCycleRelaxedEq (H := H) uu.1 uu.2) := by
  apply cwp_to_assert_relocVerified
  intro uu
  unfold assertCycleRelaxedEq assertCycleRelaxedEqSpec
  have hPt (p q : CurvePoint (Lin F))
      (post : Unit → CMode F H → Nat → Prop) (eposts : Std.WP.EStackEnd) :
      Std.WP.Triple (assertCurvePointEq p q) _ post eposts :=
    (assertCurvePointEq_relocVerified (F := F) (H := H)).spec (p, q) post eposts
  have hLoop := forVec_assert_triple (F := F) (H := H) (S := Limbs k)
    (g := fun x y => assertLimbsEq x y)
    (fun x y post eposts => by
      have ht := (assertLimbsEq_relocVerified (F := F) (H := H) (k := k)).spec (x, y) post eposts
      refine Std.WP.Triple.intro (Std.WP.Triple.entails_wp_of_pre ht ?_)
      intro mode n ⟨hp, hc⟩
      refine ⟨?_, fun s hns hq => hc s hns ?_⟩
      · cases mode with
        | sound _ => trivial
        | complete _ _ => exact ⟨trivial, hp, trivial⟩
        | causal _ => exact hp
      · cases mode with
        | sound _ | complete _ _ => exact hq
        | causal _ => trivial)
    uu.1.x uu.2.x
  vcgen [hPt, hLoop]
  all_goals clear hPt hLoop; split_cmode
  all_goals try dsimp only [assertCurvePointEqSpec] at *
  all_goals grind [evalShape_limbs]

end UncondAssertProofs

/-! ## Conditional Selectors -/

section SelectorProofs

variable {F H : Type} [FieldModel F]

/-- Specification of `selectVec`: under `IsBool cond`, selects vector `a` for `cond = 1` and `b`
for `cond = 0`. -/
def selectVecSpec {m : Nat} : Spec F H (Triple Single (Vec m) (Vec m)) (Vec m) where
  pre cab := IsBool cab.1
  post cab out := out = if cab.1 = 1 then cab.2.1 else cab.2.2

theorem selectVec_relocVerified {m : Nat} :
    (selectVecSpec (F := F) (H := H) (m := m)).RelocVerified
      (fun cab => selectVec (H := H) cab.1 cab.2.1 cab.2.2) := by
  apply cwp_to_relocVerified
  intro cab
  change Std.WP.Triple (scope "selectVec" (selectShape (S := Vec m) cab.1 cab.2.1 cab.2.2)) _ _ _
  dsimp only [selectVecSpec]
  have hSel := selectShape_spec (F := F) (H := H) (S := Vec m) cab.1 cab.2.1 cab.2.2
  vcgen [hSel]
  all_goals clear hSel; split_cmode <;> grind

/-- Specification of `selectLimbs`: under `IsBool cond`, selects `a` for `cond = 1` and `b` for
`cond = 0`. -/
def selectLimbsSpec {k : Nat} : Spec F H (Triple Single (Limbs k) (Limbs k)) (Limbs k) where
  pre cab := IsBool cab.1
  post cab out := out = if cab.1 = 1 then cab.2.1 else cab.2.2

theorem selectLimbs_relocVerified {k : Nat} :
    (selectLimbsSpec (F := F) (H := H) (k := k)).RelocVerified
      (fun cab => selectLimbs (H := H) cab.1 cab.2.1 cab.2.2) := by
  apply cwp_to_relocVerified
  intro cab
  unfold selectLimbs selectLimbsSpec
  have hVec (c : Lin F) (a b : Vector (Lin F) k)
      (post : Vector (Lin F) k → CMode F H → Nat → Prop) (eposts : Std.WP.EStackEnd) :
      Std.WP.Triple (selectVec c a b) _ post eposts :=
    (selectVec_relocVerified (F := F) (H := H) (m := k)).spec (c, (a, b)) post eposts
  vcgen [hVec]
  all_goals clear hVec; split_cmode
  all_goals try dsimp only [selectVecSpec] at *
  all_goals grind

/-- Specification of `selectCycleRelaxedWith` / `selectCycleRelaxed`: under `IsBool cond`, selects
`a` for `cond = 1` and `b` for `cond = 0`. -/
def selectCycleRelaxedSpec {arity k : Nat} :
    Spec F H
      (Triple Single (CycleRelaxedR1CSInstance arity k) (CycleRelaxedR1CSInstance arity k))
      (CycleRelaxedR1CSInstance arity k) where
  pre cab := IsBool cab.1
  post cab out := out = if cab.1 = 1 then cab.2.1 else cab.2.2

theorem selectCycleRelaxedWith_relocVerified {arity k : Nat}
    {selectPt' : Both Single (Both CurvePoint CurvePoint) (Lin F) →
      Circuit F H (CurvePoint (Lin F))}
    {selectLimbs' : Both Single (Both (Limbs k) (Limbs k)) (Lin F) →
      Circuit F H (Limbs k (Lin F))}
    (hpt : (selectPointSpec (F := F) (H := H)).RelocVerified selectPt')
    (hlimbs : (selectLimbsSpec (F := F) (H := H) (k := k)).RelocVerified selectLimbs') :
    (selectCycleRelaxedSpec (F := F) (H := H) (arity := arity) (k := k)).RelocVerified
      (fun cab => selectCycleRelaxedWith selectPt' selectLimbs' cab.1 cab.2.1 cab.2.2) := by
  apply cwp_to_relocVerified
  intro cab
  unfold selectCycleRelaxedWith selectCycleRelaxedSpec
  have hPt := hpt.spec
  have hMap (post : Vector (Limbs k (Lin F)) arity → CMode F H → Nat → Prop)
      (eposts : Std.WP.EStackEnd) :
      Std.WP.Triple
        (Circuit.mapVec (Vector.ofFn fun j : Fin arity => (cab.2.1.x[j], cab.2.2.x[j]))
          fun pq => selectLimbs' (cab.1, pq))
        (fun mode n =>
          (match mode with
            | .sound env | .complete _ env => IsBool (cab.1.eval env)
            | .causal noPub =>
                cab.1.wfBelow noPub n ∧
                (∀ j (hj : j < arity), AllWires.all (Lin.wfBelow noPub n) cab.2.1.x[j]) ∧
                (∀ j (hj : j < arity), AllWires.all (Lin.wfBelow noPub n) cab.2.2.x[j])) ∧
          ∀ (out : Vector (Limbs k (Lin F)) arity) (m : Nat), n ≤ m →
            (match mode with
              | .sound env | .complete _ env =>
                  out.map (evalShape env) =
                    if cab.1.eval env = 1 then cab.2.1.x.map (evalShape env)
                    else cab.2.2.x.map (evalShape env)
              | .causal noPub =>
                  ∀ j (hj : j < arity), AllWires.all (Lin.wfBelow noPub m) out[j]) →
            post out mode m)
        post eposts := by
    constructor
    intro mode n ⟨hpre, hcont⟩
    let xs : Vector (Limbs k (Lin F) × Limbs k (Lin F)) arity :=
      Vector.ofFn fun j : Fin arity => (cab.2.1.x[j], cab.2.2.x[j])
    let Inv : Nat → List (Limbs k (Lin F)) → CMode F H → Nat → Prop := fun i acc mode' s =>
      mode' = mode ∧ n ≤ s ∧ acc.length = i ∧
      match mode with
      | .sound env | .complete _ env =>
          ∀ j (hj : j < i) (hja : j < arity) (hjacc : j < acc.length),
            evalShape env acc[j] =
              if cab.1.eval env = 1 then evalShape env cab.2.1.x[j]
              else evalShape env cab.2.2.x[j]
      | .causal noPub =>
          ∀ j (hj : j < acc.length), AllWires.all (Lin.wfBelow noPub s) acc[j]
    have hloop := mapVec_spec xs (fun pq => selectLimbs' (cab.1, pq)) Inv post eposts
      (fun i hi acc hlen => by
        have hget : xs[i] = (cab.2.1.x[i], cab.2.2.x[i]) := by simp [xs]
        rw [hget]
        refine Std.WP.Triple.intro
          (Std.WP.Triple.entails_wp_of_pre (hlimbs.spec (cab.1, (cab.2.1.x[i], cab.2.2.x[i])) _ eposts) ?_)
        intro mode' s hinv
        rcases hinv with ⟨rfl, hns, haccLen, hdone⟩
        refine ⟨?_, fun y s' hss' hy => ⟨rfl, Nat.le_trans hns hss', by simp [haccLen], ?_⟩⟩
        · cases mode' with
          | sound _ => exact hpre
          | complete _ _ => exact ⟨hpre, trivial⟩
          | causal noPub =>
              exact ⟨hpre.1.mono hns,
                LawfulShape.all_wfBelow_mono hns (hpre.2.1 i hi),
                LawfulShape.all_wfBelow_mono hns (hpre.2.2 i hi)⟩
        · cases mode' with
          | sound env | complete _ env =>
              intro j hj hja hjacc
              by_cases hji : j < i
              · have h0 : j < acc.length := by omega
                rw [List.getElem_append_left h0]
                exact hdone j hji hja h0
              · have hjeq : j = i := by omega
                subst hjeq
                rw [List.getElem_append_right (by omega)]
                simpa [haccLen, selectLimbsSpec] using hy
          | causal noPub =>
              intro j hj
              by_cases hji : j < acc.length
              · rw [List.getElem_append_left hji]
                exact LawfulShape.all_wfBelow_mono hss' (hdone j hji)
              · have hjeq : j = acc.length := by simp at hj; omega
                subst hjeq
                rw [List.getElem_append_right (Nat.le_refl _)]
                simpa using hy)
      (fun ys mode' s hinv => by
        rcases hinv with ⟨rfl, hns, _, hdone⟩
        apply hcont ys s hns
        cases mode' with
        | sound env | complete _ env =>
            ext j hj
            have h1 := hdone j hj hj (by simp [hj])
            have hget : ys.toList[j]'(by simp [hj]) = ys[j] := by simp
            rw [hget] at h1
            split_ifs with hc1
            · simp only [hc1, ↓reduceIte] at h1
              simpa only [Vector.getElem_map] using h1
            · simp only [hc1, ↓reduceIte] at h1
              simpa only [Vector.getElem_map] using h1
        | causal noPub =>
            intro j hj
            have hget : ys.toList[j]'(by simp [hj]) = ys[j] := by simp
            exact hget ▸ hdone j (by simp [hj]))
    exact hloop.le_wp mode n ⟨rfl, Nat.le_refl n, rfl, by cases mode <;> simp⟩
  vcgen [hPt, hMap]
  all_goals clear hPt hMap; split_cmode
  all_goals dsimp only [selectPointSpec] at *
  all_goals grind

theorem selectCycleRelaxed_relocVerified {arity k : Nat} :
    (selectCycleRelaxedSpec (F := F) (H := H) (arity := arity) (k := k)).RelocVerified
      (fun cab => selectCycleRelaxed (H := H) cab.1 cab.2.1 cab.2.2) :=
  selectCycleRelaxedWith_relocVerified selectPointIn_relocVerified selectLimbs_relocVerified

theorem selectCycleRelaxed_implements {arity k : Nat} :
    (selectCycleRelaxedSpec (F := F) (H := H) (arity := arity) (k := k)).Implements
      (fun cab => selectCycleRelaxed (H := H) cab.1 cab.2.1 cab.2.2) :=
  selectCycleRelaxed_relocVerified.implements

theorem selectCycleRelaxed_causal {arity k : Nat} :
    GadgetCausal (F := F) (H := H)
      (In := Triple Single (CycleRelaxedR1CSInstance arity k) (CycleRelaxedR1CSInstance arity k))
      (Out := CycleRelaxedR1CSInstance arity k)
      (fun cab => selectCycleRelaxed cab.1 cab.2.1 cab.2.2) :=
  selectCycleRelaxed_relocVerified.causal

end SelectorProofs

/-! ## 250-bit Cross-Field IVC State Hash and Limbs Bridge -/

section IVCHashProofs

variable {F H : Type} [FieldModel F]

omit [FieldModel F] in
@[grind =] private theorem transcriptState_map_remaining' {rate : Nat} {α β : Type}
    (f : α → β) (st : TranscriptState rate α) :
    (st.map f).remaining = st.remaining := rfl

omit [FieldModel F] in
@[grind =] private theorem length_limbsVecFlat' {arity k : Nat} {α : Type}
    (xs : Vector (Limbs k α) arity) :
    (limbsVecFlat xs).length = arity * k := by
  simp [limbsVecFlat]

@[grind =] private theorem map_eval_limbsVecFlat' {arity k : Nat} (env : Env F)
    (xs : Vector (Limbs k (Lin F)) arity) :
    List.map (Lin.eval env) (limbsVecFlat xs) =
    limbsVecFlat (Vector.map (fun x => { limbs := Vector.map (Lin.eval env) x.limbs }) xs) :=
  eval_limbsVecFlat env xs

@[grind =] private theorem map_initPatternLin' {rate : Nat} (env : Env F)
    (pat : DomainTag.IOPattern) (domSep : UInt32) :
    TranscriptState.map (Lin.eval env)
      (Transcript.initPatternLin (F := F) (rate := rate) pat domSep) =
    Transcript.initPattern (F := F) (rate := rate) pat domSep :=
  Transcript.eval_initPatternLin env pat domSep

@[grind .] private theorem initPatternLin_wfBelow' {rate : Nat} (b : Bool) (n : Nat)
    (pat : DomainTag.IOPattern) (domSep : UInt32) (i : Nat) (hi : i < rate + 1) :
    Lin.wfBelow b n (Transcript.initPatternLin (F := F) (rate := rate) pat domSep).state[i] := by
  simp only [Transcript.initPatternLin, Vector.getElem_ofFn]
  split_ifs <;> exact (Lin.wfBelow_const _ _ _).mpr trivial

omit [FieldModel F] in
private theorem mem_limbsVecFlat_exists' {arity k : Nat} {α : Type}
    {xs : Vector (Limbs k α) arity} {w : α} (hw : w ∈ limbsVecFlat xs) :
    ∃ (j : Nat) (hj : j < arity) (i : Nat) (hi : i < k), w = xs[j].limbs[i] := by
  simp only [limbsVecFlat, List.mem_flatMap] at hw
  obtain ⟨l, hl, hwl⟩ := hw
  rw [List.mem_iff_getElem] at hl
  obtain ⟨j, hj, rfl⟩ := hl
  have hja : j < arity := by simpa using hj
  have hlj : xs.toList[j] = xs[j] := by simp
  rw [hlj] at hwl
  rw [List.mem_iff_getElem] at hwl
  obtain ⟨i, hi, rfl⟩ := hwl
  exact ⟨j, hja, i, by simpa using hi, rfl⟩

omit [FieldModel F] in
private theorem mem_vecToList_exists {m : Nat} {α : Type}
    {v : Vector α m} {w : α} (hw : w ∈ v.toList) :
    ∃ (j : Nat) (hj : j < m), w = v[j] := by
  rw [List.mem_iff_getElem] at hw
  obtain ⟨j, hj, rfl⟩ := hw
  exact ⟨j, by simpa using hj, by simp⟩

private theorem fromBitsPrefix_wfBelow' {k : Nat} {b : Bool} {n : Nat}
    {bits : Vector (Lin F) k} (hb : ∀ i (hi : i < k), bits[i].wfBelow b n) :
    ∀ (m : Nat), m ≤ k → (fromBitsPrefix bits m).wfBelow b n
  | 0, _ => by simp [fromBitsPrefix]
  | m + 1, hm => by
      simp only [fromBitsPrefix]
      rw [Lin.wfBelow_add, Lin.wfBelow_scale]
      refine ⟨fromBitsPrefix_wfBelow' hb m (Nat.le_of_succ_le hm), ?_⟩
      have hmlt : m < k := by omega
      have hget : bits.getD m 0 = bits[m] := by simp [Vector.getD, hmlt]
      rw [hget]
      exact hb m hmlt

private theorem fromBitsLin_wfBelow' {k : Nat} {b : Bool} {n : Nat}
    {bits : Vector (Lin F) k} (hb : ∀ i (hi : i < k), bits[i].wfBelow b n) :
    (fromBitsLin bits).wfBelow b n :=
  fromBitsPrefix_wfBelow' hb k (Nat.le_refl k)

/-- Specification of `ivcStateHashFullGadgetWith`: unconditionally computes the exact full-field
SAFE pattern-bound transcript digest `ivcStateHashFullWith`. -/
def ivcStateHashFullSpec {stateArity ioArity k rate : Nat} (hr : 0 < rate)
    (nativePerm : Vector F (rate + 1) → Vector F (rate + 1)) :
    Spec F H (IVCStateHashInput stateArity ioArity k) Single where
  post inp out := out = ivcStateHashFullWith hr nativePerm inp

theorem ivcStateHashFullGadgetWith_relocVerified {stateArity ioArity k rate : Nat} (hr : 0 < rate)
    {nativePerm : Vector F (rate + 1) → Vector F (rate + 1)}
    {perm' : Vector (Lin F) (rate + 1) → Circuit F H (Vector (Lin F) (rate + 1))}
    (hperm : (Transcript.permSpec (F := F) (H := H) nativePerm).RelocVerified perm') :
    (ivcStateHashFullSpec (F := F) (H := H) (stateArity := stateArity) (ioArity := ioArity)
        (k := k) hr nativePerm).RelocVerified
      (ivcStateHashFullGadgetWith hr perm') := by
  apply cwp_to_relocVerified
  intro inp
  unfold ivcStateHashFullGadgetWith ivcStateHashFullSpec
  have hFld (st : TranscriptState rate (Lin F)) (x : Lin F)
      (post : TranscriptState rate (Lin F) → CMode F H → Nat → Prop) (eposts : Std.WP.EStackEnd) :
      Std.WP.Triple (Transcript.absorbFieldGadgetWith hr perm' st x) _ post eposts :=
    (Transcript.absorbFieldGadgetWith_relocVerified hr hperm).spec (st, x) post eposts
  have hPt (st : TranscriptState rate (Lin F)) (p : CurvePoint (Lin F))
      (post : TranscriptState rate (Lin F) → CMode F H → Nat → Prop) (eposts : Std.WP.EStackEnd) :
      Std.WP.Triple (Transcript.absorbPointGadgetWith hr perm' st p) _ post eposts :=
    (Transcript.absorbPointGadgetWith_relocVerified hr hperm).spec (st, p) post eposts
  have hFlds (st : TranscriptState rate (Lin F)) (xs : List (Lin F))
      (post : TranscriptState rate (Lin F) → CMode F H → Nat → Prop) (eposts : Std.WP.EStackEnd) :
      Std.WP.Triple (Transcript.absorbFieldsGadgetWith hr perm' st xs) _ post eposts :=
    (Transcript.absorbFieldsGadgetWith_relocVerified hr hperm).spec (st, xs) post eposts
  have hSq := (Transcript.squeezeFieldGadgetWith_relocVerified hr hperm).spec
  have hr0 : (Transcript.initPatternLin (F := F) (rate := rate)
      (DomainTag.novaIVCStateIOPattern (ivcStateHashAbsorbCount stateArity ioArity k))
      DomainTag.novaIVCStateDomainSep).remaining =
      DomainTag.IOPattern.mkAbsorb (10 + 2 * stateArity + ioArity * k)
        (DomainTag.IOPattern.mkSqueeze 1 []) := by
    change DomainTag.IOPattern.normalize [.absorb (10 + 2 * stateArity + ioArity * k), .squeeze 1] =
      DomainTag.IOPattern.mkAbsorb (10 + 2 * stateArity + ioArity * k) [.squeeze 1]
    rw [DomainTag.IOPattern.normalize_absorb_squeeze (by omega) (by omega)]
    simp [DomainTag.IOPattern.mkAbsorb]
  vcgen [hFld, hPt, hFlds, hSq]
  all_goals
    clear hFld hPt hFlds hSq
    split_cmode
  all_goals first
    | trivial
    | (rename_i hsq; exact hsq.1)
    | (try dsimp only [Transcript.absorbFieldSpec, Transcript.absorbPointSpec,
        Transcript.absorbFieldsSpec, Transcript.squeezeFieldSpec] at *
       grind (ematch := 45) (gen := 50) [Option.isSome_some, ivcStateHashFullWith,
         List.length_map, Vector.length_toList, Vector.toList_map,
         mem_limbsVecFlat_exists', mem_vecToList_exists])

theorem ivcStateHashFullGadgetWith_causal {stateArity ioArity k rate : Nat} (hr : 0 < rate)
    {nativePerm : Vector F (rate + 1) → Vector F (rate + 1)}
    {perm' : Vector (Lin F) (rate + 1) → Circuit F H (Vector (Lin F) (rate + 1))}
    (hperm : (Transcript.permSpec (F := F) (H := H) nativePerm).RelocVerified perm') :
    GadgetCausal (In := IVCStateHashInput stateArity ioArity k) (Out := Single)
      (ivcStateHashFullGadgetWith hr perm') :=
  (ivcStateHashFullGadgetWith_relocVerified hr hperm).causal

/-- Specification of `ivcStateHashGadgetWith` / `ivcStateHashCompact`:
unconditionally guarantees that BOTH `out.hNative` and `out.hLimbs` match the truncated low
`hashBits` of the SAFE Poseidon transcript hash `ivcStateHashWith`, with `limbsBounded w out.hLimbs`
and `limbsToNat w out.hLimbs = FieldModel.toNat out.hNative < 2 ^ hashBits`. -/
def ivcStateHashSpec {stateArity ioArity k rate : Nat} (hr : 0 < rate)
    (nativePerm : Vector F (rate + 1) → Vector F (rate + 1)) (w hashBits : Nat) :
    Spec F H (IVCStateHashInput stateArity ioArity k) (IVCHashOut k) where
  post inp out :=
    out = ivcStateHashWith hr nativePerm w hashBits inp ∧
    limbsBounded w out.hLimbs ∧
    limbsToNat w out.hLimbs = FieldModel.toNat out.hNative ∧
    FieldModel.toNat out.hNative < 2 ^ hashBits ∧
    FieldModel.toNat out.hNative =
      FieldModel.toNat (ivcStateHashFullWith hr nativePerm inp) % 2 ^ hashBits

theorem ivcStateHashGadgetWith_relocVerified {stateArity ioArity k rate : Nat} (hr : 0 < rate)
    (w fullBits hashBits : Nat) (hle : hashBits ≤ fullBits)
    (hkw : hashBits ≤ k * w)
    (hhb : 2 ^ hashBits ≤ FieldModel.modulus F)
    (hw : 2 ^ w ≤ FieldModel.modulus F)
    {nativePerm : Vector F (rate + 1) → Vector F (rate + 1)}
    {perm' : Vector (Lin F) (rate + 1) → Circuit F H (Vector (Lin F) (rate + 1))}
    {toBitsStrict' : Lin F → Circuit F H (Vector (Lin F) fullBits)}
    {limbsOfBits' : Vector (Lin F) (k * w) → Circuit F H (Limbs k (Lin F))}
    (hperm : (Transcript.permSpec (F := F) (H := H) nativePerm).RelocVerified perm')
    (hbits : (toBitsStrictModulusSpec (F := F) (H := H) fullBits).RelocVerified
      (Out := Vec fullBits) toBitsStrict')
    (hlimbs : (limbsOfBitsSpec (F := F) (H := H) k w).RelocVerified limbsOfBits') :
    (ivcStateHashSpec (F := F) (H := H) (stateArity := stateArity) (ioArity := ioArity)
        (k := k) hr nativePerm w hashBits).RelocVerified
      (ivcStateHashGadgetWith hr w fullBits hashBits hle perm' toBitsStrict' limbsOfBits') := by
  apply cwp_to_relocVerified
  intro inp
  unfold ivcStateHashGadgetWith ivcStateHashSpec
  have hFullS := (ivcStateHashFullGadgetWith_relocVerified (stateArity := stateArity)
    (ioArity := ioArity) (k := k) hr hperm).spec
  have hBitsS := hbits.spec
  have hMatS := (materialize_relocVerified (F := F) (H := H) "ivc state hash native").spec
  have hLimbsS := hlimbs.spec
  have hguard : (hashBits ≤ k * w && 2 ^ hashBits ≤ PrimeField.modulus F &&
      2 ^ w ≤ PrimeField.modulus F) = true := by
    simp [hkw, hhb, hw]
  sym =>
    vcgen [hFullS, hBitsS, hMatS, hLimbsS]
    · tactic => clear hFullS hBitsS hMatS hLimbsS; split_cmode; exact hguard
    · tactic =>
        clear hFullS hBitsS hMatS hLimbsS; split_cmode
        case sound | complete => trivial
        case causal.false | causal.true =>
          rename_i hpre _
          exact LawfulShape.all_wfBelow_mono (S := IVCStateHashInput stateArity ioArity k) (by omega) hpre
    · tactic => clear hFullS hBitsS hMatS hLimbsS; split_cmode <;> trivial
    · tactic =>
        clear hFullS hBitsS hMatS hLimbsS; split_cmode
        case sound | complete => trivial
        case causal.false | causal.true =>
          rename_i hAll
          apply fromBitsLin_wfBelow'
          intro i hi
          simpa [hBits, Vector.getElem_ofFn] using hAll i (Nat.lt_of_lt_of_le hi hle)
    · tactic =>
        clear hFullS hBitsS hMatS hLimbsS; split_cmode
        case sound =>
          rename_i _ _ hAll _
          dsimp only [toBitsStrictModulusSpec] at hAll
          intro i
          simp only [padded, hBits, Vector.getElem_map, Fin.getElem_fin, Vector.getElem_ofFn]
          split_ifs with hlt
          · simpa [Vector.getElem_map] using hAll.1 ⟨i.val, Nat.lt_of_lt_of_le hlt hle⟩
          · exact Or.inl (Lin.eval_zero _)
        case complete =>
          rename_i _ _ hAll _
          dsimp only [toBitsStrictModulusSpec] at hAll
          refine ⟨?_, trivial⟩
          intro i
          simp only [padded, hBits, Vector.getElem_map, Fin.getElem_fin, Vector.getElem_ofFn]
          split_ifs with hlt
          · simpa [Vector.getElem_map] using hAll.1 ⟨i.val, Nat.lt_of_lt_of_le hlt hle⟩
          · exact Or.inl (Lin.eval_zero _)
        case causal.false | causal.true =>
          rename_i _ _ hAll _
          intro i hi
          simp only [padded, hBits, Vector.getElem_ofFn]
          split_ifs with hlt
          · exact (hAll i (Nat.lt_of_lt_of_le hlt hle)).mono (by omega)
          · exact (Lin.wfBelow_zero _ _).mpr trivial
    · tactic =>
        clear hFullS hBitsS hMatS hLimbsS; split_cmode
        case sound | complete =>
          rename_i _ _ hHFull hAll hMat hL
          dsimp only [ivcStateHashFullSpec, toBitsStrictModulusSpec, materializeSpec,
            limbsOfBitsSpec] at hHFull hAll hMat hL
          obtain ⟨hAllBool, _, _, hAllTestBit⟩ := hAll
          let env := ‹Env F›
          have hhBitsTest : ∀ i (hi : i < hashBits), (hBits.map (Lin.eval env))[i] =
              if (PrimeField.toNat (ivcStateHashFullWith hr nativePerm
                (evalShape (In := IVCStateHashInput stateArity ioArity k) env inp))).testBit i
              then 1 else 0 := by
            intro i hi
            have hti := hAllTestBit ⟨i, Nat.lt_of_lt_of_le hi hle⟩
            simp only [hBits, Vector.getElem_map, Vector.getElem_ofFn, Fin.getElem_fin] at hti ⊢
            rw [hti, hHFull, FieldModel.primeField_toNat]; rfl
          have hnatBits : bitsToNat (hBits.map (Lin.eval env)) =
              PrimeField.toNat (ivcStateHashFullWith hr nativePerm
                (evalShape (In := IVCStateHashInput stateArity ioArity k) env inp)) % 2 ^ hashBits :=
            bitsPrefixNat_of_testBit _ (hBits.map (Lin.eval env)) hhBitsTest hashBits (Nat.le_refl _)
          have hhNativeEq : hNative.eval env =
              ((PrimeField.toNat (ivcStateHashFullWith hr nativePerm
                (evalShape (In := IVCStateHashInput stateArity ioArity k) env inp)) % 2 ^ hashBits : Nat) : F) := by
            rw [hMat, fromBitsLin_eval env hBits (fun i => by
              simpa [hBits] using hAllBool ⟨i.val, Nat.lt_of_lt_of_le i.isLt hle⟩), hnatBits]
          have hpadMap : padded.map (Lin.eval env) =
              Vector.ofFn fun i : Fin (k * w) =>
                if h : i.val < hashBits then (hBits.map (Lin.eval env))[i.val] else 0 := by
            ext i hi; by_cases hlt : i < hashBits <;> simp [padded, hlt]
          have hnatPad : bitsToNat (padded.map (Lin.eval env)) =
              PrimeField.toNat (ivcStateHashFullWith hr nativePerm
                (evalShape (In := IVCStateHashInput stateArity ioArity k) env inp)) % 2 ^ hashBits := by
            rw [hpadMap, bitsToNat_zeroPad hkw (hBits.map (Lin.eval env)), hnatBits]
          have hOutEq : (IVCHashOut.mk (hNative.eval env)
              (Limbs.mk (hLimbs.limbs.map (Lin.eval env)))) =
              ivcStateHashWith hr nativePerm w hashBits
                (evalShape (In := IVCStateHashInput stateArity ioArity k) env inp) :=
            IVCHashOut.ext hhNativeEq (hL.2.2.trans (by rw [hnatPad]; rfl))
          have hProps := ivcStateHashWith_props hr nativePerm w hashBits hkw hhb hw
            (evalShape (In := IVCStateHashInput stateArity ioArity k) env inp)
          refine ⟨hOutEq, ?_⟩
          rw [← hOutEq] at hProps
          exact hProps
        case causal.false | causal.true =>
          rename_i _ _ _ hNat hL
          exact ⟨hNat.mono (by omega), hL⟩

/-- Unconditional causality of `ivcStateHashGadgetWith` (no parameter-bound hypotheses needed). -/
theorem ivcStateHashGadgetWith_causal {stateArity ioArity k rate : Nat} (hr : 0 < rate)
    (w fullBits hashBits : Nat) (hle : hashBits ≤ fullBits)
    {nativePerm : Vector F (rate + 1) → Vector F (rate + 1)}
    {perm' : Vector (Lin F) (rate + 1) → Circuit F H (Vector (Lin F) (rate + 1))}
    {toBitsStrict' : Lin F → Circuit F H (Vector (Lin F) fullBits)}
    {limbsOfBits' : Vector (Lin F) (k * w) → Circuit F H (Limbs k (Lin F))}
    (hperm : (Transcript.permSpec (F := F) (H := H) nativePerm).RelocVerified perm')
    (hbits : GadgetCausal (In := Single) (Out := Vec fullBits) toBitsStrict')
    (hlimbs : GadgetCausal (In := Vec (k * w)) (Out := Limbs k) limbsOfBits') :
    GadgetCausal (In := IVCStateHashInput stateArity ioArity k) (Out := IVCHashOut k)
      (ivcStateHashGadgetWith hr w fullBits hashBits hle perm' toBitsStrict' limbsOfBits') := by
  let Sfalse : Spec F H (IVCStateHashInput stateArity ioArity k) (IVCHashOut k) :=
    { pre _ := False, post _ _ := True }
  have htriv : Sfalse.Verified (ivcStateHashGadgetWith hr w fullBits hashBits hle perm' toBitsStrict' limbsOfBits') := by
    have hVbits : (Spec.mk (F := F) (H := H) (In := Single) (Out := Vec fullBits)
        (fun _ => False) (fun _ _ => True) (fun _ _ => True)).Verified toBitsStrict' :=
      ⟨⟨fun _ _ _ h _ => h.elim, fun _ _ _ _ h _ _ => h.elim⟩, hbits⟩
    have hVlimbs : (Spec.mk (F := F) (H := H) (In := Vec (k * w)) (Out := Limbs k)
        (fun _ => False) (fun _ _ => True) (fun _ _ => True)).Verified limbsOfBits' :=
      ⟨⟨fun _ _ _ h _ => h.elim, fun _ _ _ _ h _ _ => h.elim⟩, hlimbs⟩
    have hVfull : (Spec.mk (F := F) (H := H) (In := IVCStateHashInput stateArity ioArity k) (Out := Single)
        (fun _ => False) (fun _ _ => True) (fun _ _ => True)).Verified
        (ivcStateHashFullGadgetWith hr perm') :=
      ⟨⟨fun _ _ _ h _ => h.elim, fun _ _ _ _ h _ _ => h.elim⟩,
        ivcStateHashFullGadgetWith_causal hr hperm⟩
    apply cwp_to_verified
    intro inp
    unfold ivcStateHashGadgetWith Sfalse
    have hFullS := hVfull.spec
    have hBitsS := hVbits.spec
    have hMatS := (materialize_relocVerified (F := F) (H := H) "ivc state hash native").spec
    have hLimbsS := hVlimbs.spec
    sym =>
      vcgen [hFullS, hBitsS, hMatS, hLimbsS]
      · tactic => clear hFullS hBitsS hMatS hLimbsS; split_cmode; grind
      · tactic =>
          clear hFullS hBitsS hMatS hLimbsS; split_cmode
          case complete => grind
          case causal.true => rename_i h _; cases h.1
          case causal.false =>
            rename_i h _
            exact ⟨rfl, LawfulShape.all_mono (S := IVCStateHashInput stateArity ioArity k)
              (P := Lin.auxBelow _) (fun _ hx => hx.mono (by omega)) h.2⟩
      · tactic => clear hFullS hBitsS hMatS hLimbsS; split_cmode <;> grind
      · tactic =>
          clear hFullS hBitsS hMatS hLimbsS; split_cmode
          case complete => grind
          case causal.true => rename_i h _ _ _; cases h.1
          case causal.false =>
            rename_i _ _ _ hAll
            apply fromBitsLin_wfBelow'
            intro i hi
            simpa [hBits, Vector.getElem_ofFn, Lin.wfBelow_false] using hAll.2 i (Nat.lt_of_lt_of_le hi hle)
      · tactic =>
          clear hFullS hBitsS hMatS hLimbsS; split_cmode
          case complete => grind
          case causal.true => rename_i h _ _ _ _; cases h.1
          case causal.false =>
            rename_i _ _ _ hAll _
            refine ⟨rfl, fun i hi => ?_⟩
            simp only [padded, hBits, Vector.getElem_ofFn]
            split_ifs with hlt
            · exact (hAll.2 i (Nat.lt_of_lt_of_le hlt hle)).mono (by omega)
            · trivial
      · tactic =>
          clear hFullS hBitsS hMatS hLimbsS; split_cmode
          case causal.true => rename_i h _ _ _ _ _; cases h.1
          case causal.false =>
            rename_i _ _ _ _ hNat hL
            exact ⟨rfl, (Lin.wfBelow_false _ _).mp (hNat.mono (by omega)), hL.2⟩
  exact htriv.causal

/-- Concrete single-pass `RelocVerified` theorem for `ivcStateHashCompact` (`k = 4, w = 64,
fullBits = 255, hashBits = 250`): requires `2 ^ 250 ≤ modulus F ≤ 2 ^ 255`. -/
theorem ivcStateHashCompact_relocVerified {stateArity ioArity rate : Nat} (hr : 0 < rate)
    (params : PoseidonParams F (rate + 1))
    (hFull : FieldModel.modulus F ≤ 2 ^ 255)
    (h250 : 2 ^ novaHashBits ≤ FieldModel.modulus F) :
    (ivcStateHashSpec (F := F) (H := H) (stateArity := stateArity) (ioArity := ioArity)
        (k := 4) hr (poseidonPerm params) 64 novaHashBits).RelocVerified
      (ivcStateHashCompact (F := F) (H := H) hr params) := by
  have h64 : 2 ^ 64 ≤ FieldModel.modulus F :=
    Nat.le_trans (Nat.pow_le_pow_right (by omega) (by decide : 64 ≤ novaHashBits)) h250
  exact ivcStateHashGadgetWith_relocVerified hr 64 255 novaHashBits (by decide) (by decide) h250 h64
    (poseidonPermCompactGadget_relocVerified params)
    (toBitsCanonicalFast_relocVerified 255 hFull)
    (limbsOfBits_relocVerified 4 64 h64)

theorem ivcStateHashCompact_verified {stateArity ioArity rate : Nat} (hr : 0 < rate)
    (params : PoseidonParams F (rate + 1))
    (hFull : FieldModel.modulus F ≤ 2 ^ 255)
    (h250 : 2 ^ novaHashBits ≤ FieldModel.modulus F) :
    (ivcStateHashSpec (F := F) (H := H) (stateArity := stateArity) (ioArity := ioArity)
        (k := 4) hr (poseidonPerm params) 64 novaHashBits).Verified
      (ivcStateHashCompact (F := F) (H := H) hr params) :=
  (ivcStateHashCompact_relocVerified hr params hFull h250).verified

theorem ivcStateHashCompact_causal {stateArity ioArity rate : Nat} (hr : 0 < rate)
    (params : PoseidonParams F (rate + 1)) :
    GadgetCausal (F := F) (H := H) (In := IVCStateHashInput stateArity ioArity 4)
      (Out := IVCHashOut 4)
      (ivcStateHashCompact hr params) :=
  ivcStateHashGadgetWith_causal hr 64 255 novaHashBits (by decide)
    (poseidonPermCompactGadget_relocVerified params)
    (toBitsCanonicalFast_causal 255)
    (limbsOfBits_causal 4 64)

/-! ### `assertNativeMatchesLimbsWith` and `assertNativeMatchesLimbs` -/

/-- `AssertSpec` for `assertNativeMatchesLimbsWith` / `assertNativeMatchesLimbs`:
enforces that `x` is a `hashBits`-bit integer (`toNat x < 2 ^ hashBits`), `l` has `w`-bounded limbs,
and `limbsToNat w l = toNat x` (equivalently `l = natToLimbs k w (toNat x)`). -/
def assertNativeMatchesLimbsSpec (w hashBits : Nat) {k : Nat} :
    AssertSpec F H (Both Single (Limbs k)) where
  prop xl :=
    FieldModel.toNat xl.1 < 2 ^ hashBits ∧
    limbsBounded w xl.2 ∧
    limbsToNat w xl.2 = FieldModel.toNat xl.1

theorem assertNativeMatchesLimbsWith_relocVerified (w hashBits : Nat) {k : Nat}
    (hkw : hashBits ≤ k * w)
    (hhb : 2 ^ hashBits ≤ FieldModel.modulus F)
    (hw : 2 ^ w ≤ FieldModel.modulus F)
    {toBits' : Lin F → Circuit F H (Vector (Lin F) hashBits)}
    {limbsOfBits' : Vector (Lin F) (k * w) → Circuit F H (Limbs k (Lin F))}
    (htb : (toBitsSpec (F := F) (H := H) hashBits).RelocVerified (Out := Vec hashBits) toBits')
    (hlob : (limbsOfBitsSpec (F := F) (H := H) k w).RelocVerified limbsOfBits') :
    (assertNativeMatchesLimbsSpec (F := F) (H := H) (k := k) w hashBits).RelocVerified
      (assertNativeMatchesLimbsWith w hashBits toBits' limbsOfBits') := by
  apply cwp_to_assert_relocVerified
  intro xl
  unfold assertNativeMatchesLimbsWith assertNativeMatchesLimbsSpec
  have htbS := htb.spec
  have hlobS := hlob.spec
  have hEq (a b : Limbs k (Lin F))
      (post : Unit → CMode F H → Nat → Prop) (eposts : Std.WP.EStackEnd) :
      Std.WP.Triple (assertLimbsEq a b) _ post eposts :=
    (assertLimbsEq_relocVerified (F := F) (H := H) (k := k)).spec (a, b) post eposts
  have hguard : (hashBits ≤ k * w && 2 ^ hashBits ≤ PrimeField.modulus F &&
      2 ^ w ≤ PrimeField.modulus F) = true := by
    simp [hkw, hhb, hw]
  sym =>
    vcgen [htbS, hlobS, hEq]
    · tactic => clear htbS hlobS hEq; split_cmode; exact hguard
    · tactic =>
        clear htbS hlobS hEq; split_cmode
        case sound => trivial
        case complete => rename_i hpre _; exact ⟨trivial, hpre.2.1.1⟩
        case causal.false | causal.true => rename_i hpre _; exact hpre.1.mono (by omega)
    · tactic =>
        clear htbS hlobS hEq; split_cmode
        case sound =>
          rename_i _ _ hBits
          dsimp only [toBitsSpec] at hBits
          intro i
          simp only [padded, Vector.getElem_map, Fin.getElem_fin, Vector.getElem_ofFn]
          split_ifs with hlt
          · simpa [Vector.getElem_map] using hBits.1 ⟨i.val, hlt⟩
          · exact Or.inl (Lin.eval_zero _)
        case complete =>
          rename_i _ _ hBits
          dsimp only [toBitsSpec] at hBits
          refine ⟨?_, trivial⟩
          intro i
          simp only [padded, Vector.getElem_map, Fin.getElem_fin, Vector.getElem_ofFn]
          split_ifs with hlt
          · simpa [Vector.getElem_map] using hBits.1 ⟨i.val, hlt⟩
          · exact Or.inl (Lin.eval_zero _)
        case causal.false | causal.true =>
          rename_i _ _ hBits
          intro i hi
          simp only [padded, Vector.getElem_ofFn]
          split_ifs with hlt
          · exact hBits i hlt
          · exact (Lin.wfBelow_zero _ _).mpr trivial
    · tactic =>
        clear htbS hlobS hEq; split_cmode
        case sound => trivial
        case complete =>
          rename_i hpre _ hBits hL
          dsimp only [toBitsSpec, limbsOfBitsSpec, assertLimbsEqSpec] at hBits hL ⊢
          obtain ⟨_, hRecomp⟩ := hBits
          let env := ‹Env F›
          have hlt_hb : bitsToNat (bits.map (Lin.eval env)) < 2 ^ hashBits := bitsToNat_lt _
          have htoNat_x : FieldModel.toNat (xl.1.eval env) = bitsToNat (bits.map (Lin.eval env)) := by
            rw [← hRecomp]
            exact FieldModel.toNat_natCast_of_lt (Nat.lt_of_lt_of_le hlt_hb hhb)
          have hpadMap : padded.map (Lin.eval env) =
              Vector.ofFn fun i : Fin (k * w) =>
                if h : i.val < hashBits then (bits.map (Lin.eval env))[i.val] else 0 := by
            ext i hi; by_cases hlt : i < hashBits <;> simp [padded, hlt]
          have hnatPad : bitsToNat (padded.map (Lin.eval env)) = FieldModel.toNat (xl.1.eval env) := by
            rw [hpadMap, bitsToNat_zeroPad hkw (bits.map (Lin.eval env)), htoNat_x]
          refine ⟨trivial, ?_, trivial⟩
          rw [hL.2.2, hnatPad, limbs_eq_natToLimbs hpre.2.1.2.1, hpre.2.1.2.2]
        case causal.false | causal.true =>
          rename_i hpre _ _ hL
          exact ⟨hL, fun i hi => (hpre.2 i hi).mono (by omega)⟩
    · tactic =>
        clear htbS hlobS hEq; split_cmode
        case sound | complete =>
          rename_i _ _ hBits hL hEqR
          dsimp only [toBitsSpec, limbsOfBitsSpec, assertLimbsEqSpec] at hBits hL hEqR
          obtain ⟨_, hRecomp⟩ := hBits
          let env := ‹Env F›
          have hlt_hb : bitsToNat (bits.map (Lin.eval env)) < 2 ^ hashBits := bitsToNat_lt _
          have htoNat_x : FieldModel.toNat (xl.1.eval env) = bitsToNat (bits.map (Lin.eval env)) := by
            rw [← hRecomp]
            exact FieldModel.toNat_natCast_of_lt (Nat.lt_of_lt_of_le hlt_hb hhb)
          have hpadMap : padded.map (Lin.eval env) =
              Vector.ofFn fun i : Fin (k * w) =>
                if h : i.val < hashBits then (bits.map (Lin.eval env))[i.val] else 0 := by
            ext i hi; by_cases hlt : i < hashBits <;> simp [padded, hlt]
          have hnatPad : bitsToNat (padded.map (Lin.eval env)) = FieldModel.toNat (xl.1.eval env) := by
            rw [hpadMap, bitsToNat_zeroPad hkw (bits.map (Lin.eval env)), htoNat_x]
          refine ⟨htoNat_x ▸ hlt_hb, ?_, ?_⟩
          · rw [← hEqR]; exact hL.1
          · rw [← hEqR, hL.2.1, hnatPad]

theorem assertNativeMatchesLimbsWith_causal (w hashBits : Nat) {k : Nat}
    {toBits' : Lin F → Circuit F H (Vector (Lin F) hashBits)}
    {limbsOfBits' : Vector (Lin F) (k * w) → Circuit F H (Limbs k (Lin F))}
    (htb : GadgetCausal (In := Single) (Out := Vec hashBits) toBits')
    (hlob : GadgetCausal (In := Vec (k * w)) (Out := Limbs k) limbsOfBits') :
    GadgetCausal (In := Both Single (Limbs k)) (Out := UnitShape)
      (assertNativeMatchesLimbsWith w hashBits toBits' limbsOfBits') := by
  let Sfalse : Spec F H (Both Single (Limbs k)) UnitShape := { pre _ := False, post _ _ := True }
  have htriv : Sfalse.Verified (assertNativeMatchesLimbsWith w hashBits toBits' limbsOfBits') := by
    have hVtb : (Spec.mk (F := F) (H := H) (In := Single) (Out := Vec hashBits)
        (fun _ => False) (fun _ _ => True) (fun _ _ => True)).Verified toBits' :=
      ⟨⟨fun _ _ _ h _ => h.elim, fun _ _ _ _ h _ _ => h.elim⟩, htb⟩
    have hVlob : (Spec.mk (F := F) (H := H) (In := Vec (k * w)) (Out := Limbs k)
        (fun _ => False) (fun _ _ => True) (fun _ _ => True)).Verified limbsOfBits' :=
      ⟨⟨fun _ _ _ h _ => h.elim, fun _ _ _ _ h _ _ => h.elim⟩, hlob⟩
    apply cwp_to_verified
    intro xl
    unfold assertNativeMatchesLimbsWith Sfalse
    have htbS := hVtb.spec
    have hlobS := hVlob.spec
    have hEq (a b : Limbs k (Lin F))
        (post : Unit → CMode F H → Nat → Prop) (eposts : Std.WP.EStackEnd) :
        Std.WP.Triple (assertLimbsEq a b) _ post eposts :=
      (assertLimbsEq_relocVerified (F := F) (H := H) (k := k)).spec (a, b) post eposts
    sym =>
      vcgen [htbS, hlobS, hEq]
      · tactic => clear htbS hlobS hEq; split_cmode; grind
      · tactic =>
          clear htbS hlobS hEq; split_cmode
          case complete => grind
          case causal.true => rename_i h _; cases h.1
          case causal.false => rename_i h _; exact ⟨rfl, h.2.1.mono (by omega)⟩
      · tactic =>
          clear htbS hlobS hEq; split_cmode
          case complete => grind
          case causal.true => rename_i h _ _; cases h.1
          case causal.false =>
            rename_i _ _ hBits
            refine ⟨rfl, fun i hi => ?_⟩
            simp only [padded, Vector.getElem_ofFn]
            split_ifs with hlt
            · exact hBits.2 i hlt
            · trivial
      · tactic =>
          clear htbS hlobS hEq; split_cmode
          case complete => grind
          case causal.true => rename_i h _ _ _; cases h.1
          case causal.false =>
            rename_i hpre _ _ hL
            exact ⟨fun i hi => (Lin.wfBelow_false _ _).mpr (hL.2 i hi),
              fun i hi => (Lin.wfBelow_false _ _).mpr ((hpre.2.2 i hi).mono (by omega))⟩
      · tactic =>
          clear htbS hlobS hEq; split_cmode
          case causal.true => rename_i h _ _ _ _; cases h.1
          case causal.false => exact ⟨rfl, trivial⟩
  exact htriv.causal

theorem assertNativeMatchesLimbs_relocVerified (w hashBits : Nat) {k : Nat}
    (hkw : hashBits ≤ k * w)
    (hhb : 2 ^ hashBits ≤ FieldModel.modulus F)
    (hw : 2 ^ w ≤ FieldModel.modulus F) :
    (assertNativeMatchesLimbsSpec (F := F) (H := H) (k := k) w hashBits).RelocVerified
      (fun xl => assertNativeMatchesLimbs (H := H) w hashBits xl.1 xl.2) :=
  assertNativeMatchesLimbsWith_relocVerified w hashBits hkw hhb hw
    (toBits_relocVerified hashBits hhb) (limbsOfBits_relocVerified k w hw)

theorem assertNativeMatchesLimbs_verified (w hashBits : Nat) {k : Nat}
    (hkw : hashBits ≤ k * w)
    (hhb : 2 ^ hashBits ≤ FieldModel.modulus F)
    (hw : 2 ^ w ≤ FieldModel.modulus F) :
    (assertNativeMatchesLimbsSpec (F := F) (H := H) (k := k) w hashBits).Verified
      (fun xl => assertNativeMatchesLimbs (H := H) w hashBits xl.1 xl.2) :=
  (assertNativeMatchesLimbs_relocVerified w hashBits hkw hhb hw).verified

theorem assertNativeMatchesLimbs_causal (w hashBits : Nat) {k : Nat} :
    GadgetCausal (F := F) (H := H) (In := Both Single (Limbs k)) (Out := UnitShape)
      (fun xl => assertNativeMatchesLimbs w hashBits xl.1 xl.2) :=
  assertNativeMatchesLimbsWith_causal w hashBits (toBits_causal hashBits) (limbsOfBits_causal k w)

end IVCHashProofs

end Lurk
