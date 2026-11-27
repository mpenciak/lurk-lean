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

/-! # Verification of Reusable Helper Gadgets for Nova Augmented Step Circuits -/

set_option experimental.vcgen true
@[expose] public section
open scoped Std.WP
namespace Lurk

/-! ## `AllWires` Lemmas and Default-Instance Laws -/

section ShapeHelpers
@[simp] theorem allWires_ivcStateHashInput {stateArity ioArity k : Nat} {α : Type}
    (P : α → Prop) (inp : IVCStateHashInput stateArity ioArity k α) :
    AllWires.all (T := IVCStateHashInput stateArity ioArity k) P inp ↔
      P inp.ppDigest ∧ P inp.i ∧ (∀ (j : Nat) (hj : j < stateArity), P inp.z0[j]) ∧
      (∀ (j : Nat) (hj : j < stateArity), P inp.zi[j]) ∧ AllWires.all P inp.U ∧ P inp.r := Iff.rfl
@[simp] theorem allWires_ivcHashOut {k : Nat} {α : Type} (P : α → Prop) (out : IVCHashOut k α) :
    AllWires.all (T := IVCHashOut k) P out ↔ P out.hNative ∧ AllWires.all P out.hLimbs := Iff.rfl
theorem defaultCycleRelaxedInstanceLin_wfBelow {F : Type} [PrimeField F] (arity k : Nat) (b : Bool) (n : Nat) :
    AllWires.all (T := CycleRelaxedR1CSInstance arity k) (Lin.wfBelow b n)
      (defaultCycleRelaxedInstanceLin (F := F) arity k) := by
  simp [allWires_cycleRelaxedR1CS, allWires_curvePoint, allWires_limbs, defaultCycleRelaxedInstanceLin, CurvePoint.infLin]
theorem defaultCycleRelaxedInstanceLin_auxBelow {F : Type} [PrimeField F] (arity k n : Nat) :
    AllWires.all (T := CycleRelaxedR1CSInstance arity k) (Lin.auxBelow n)
      (defaultCycleRelaxedInstanceLin (F := F) arity k) :=
  LawfulShape.all_mono (fun _ h => (Lin.wfBelow_false _ _).mp h) (defaultCycleRelaxedInstanceLin_wfBelow (F := F) arity k false n)
end ShapeHelpers

section NativeLaws
variable {F : Type} [FieldModel F]
theorem eq_of_cond_one {α : Type} {c : F} {a b : α} (h : c = 0 ∨ a = b) (hc : c = 1) : a = b := h.resolve_left (hc ▸ one_ne_zero)
theorem onCurve_defaultCycleRelaxedInstance (b : F) (arity k : Nat) :
    onCurve b (defaultCycleRelaxedInstance (F := F) arity k).commW ∧
    onCurve b (defaultCycleRelaxedInstance (F := F) arity k).commE := ⟨onCurve_inf b, onCurve_inf b⟩
theorem limbsBounded_defaultCycleRelaxedInstance (w arity k : Nat) :
    ∀ j (hj : j < arity), limbsBounded w (defaultCycleRelaxedInstance (F := F) arity k).x[j] := fun j hj i hi => by
  simp [defaultCycleRelaxedInstance, FieldModel.primeField_toNat, Nat.two_pow_pos w]
private theorem limbsToNatAux_replicate_zero (w k : Nat) :
    ∀ (m : Nat) (hm : m ≤ k), limbsToNatAux w (Vector.replicate k (0 : F)) m hm = 0
  | 0, _ => rfl
  | m + 1, hm => by simp [limbsToNatAux, FieldModel.primeField_toNat, limbsToNatAux_replicate_zero w k m (by omega)]
theorem limbsToNat_defaultCycleRelaxedInstance (w arity k : Nat) :
    ∀ j (hj : j < arity), limbsToNat w (defaultCycleRelaxedInstance (F := F) arity k).x[j] = 0 := fun j hj => by
  simpa [defaultCycleRelaxedInstance, limbsToNat] using limbsToNatAux_replicate_zero (F := F) w k k (Nat.le_refl k)
theorem ivcStateHashWith_props {stateArity ioArity k rate : Nat} (hr : 0 < rate)
    (perm : Vector F (rate + 1) → Vector F (rate + 1)) (w hashBits : Nat)
    (hkw : hashBits ≤ k * w) (hhb : 2 ^ hashBits ≤ FieldModel.modulus F)
    (hw : 2 ^ w ≤ FieldModel.modulus F) (inp : IVCStateHashInput stateArity ioArity k F) :
    let out := ivcStateHashWith hr perm w hashBits inp
    limbsBounded w out.hLimbs ∧ limbsToNat w out.hLimbs = FieldModel.toNat out.hNative ∧
    FieldModel.toNat out.hNative < 2 ^ hashBits ∧
    FieldModel.toNat out.hNative = FieldModel.toNat (ivcStateHashFullWith hr perm inp) % 2 ^ hashBits := by
  intro out
  set hTrunc := FieldModel.toNat (ivcStateHashFullWith hr perm inp) % 2 ^ hashBits
  have hlt_hb : hTrunc < 2 ^ hashBits := Nat.mod_lt _ (Nat.two_pow_pos hashBits)
  have hpow_le : 2 ^ hashBits ≤ (2 ^ w) ^ k := by rw [← Nat.pow_mul, Nat.mul_comm w k]; exact Nat.pow_le_pow_right (by omega) hkw
  have hnat : FieldModel.toNat out.hNative = hTrunc := FieldModel.toNat_natCast_of_lt (Nat.lt_of_lt_of_le hlt_hb hhb)
  have hlimbs : limbsToNat w out.hLimbs = hTrunc := limbsToNat_natToLimbs hw (Nat.lt_of_lt_of_le hlt_hb hpow_le)
  exact ⟨limbsBounded_natToLimbs hw hTrunc, hlimbs.trans hnat.symm, hnat ▸ hlt_hb, hnat⟩
end NativeLaws

/-! ## Generic `forVec` Equality-Assertion Helpers -/

section GenericForVec
variable {F H : Type} [FieldModel F]

@[grind =] private theorem map_evalShape_single {m : Nat} (env : Env F) (v : Vector (Lin F) m) :
    v.map (evalShape (In := Single) env) = v.map (fun x => Lin.eval env x) := rfl

@[grind =] private theorem map_evalShape_limbs {m k : Nat} (env : Env F) (v : Vector (Limbs k (Lin F)) m) :
    v.map (evalShape (In := Limbs k) env) = v.map (fun x => { limbs := Vector.map (Lin.eval env) x.limbs }) := rfl

private theorem forVec_condAssert_triple {S : Type → Type} [Shape S] [AllWires S] [LawfulShape S]
    {m : Nat} (cond : Lin F) {g : S (Lin F) → S (Lin F) → Circuit F H Unit}
    (hg : ∀ x y (post : Unit → CMode F H → Nat → Prop) (eposts : Std.WP.EStackEnd),
      Std.WP.Triple (g x y)
        (fun mode n => (match mode with
          | .sound _ => True | .complete _ env => cond.eval env = 0 ∨ evalShape env x = evalShape env y
          | .causal b => cond.wfBelow b n ∧ AllWires.all (Lin.wfBelow b n) x ∧ AllWires.all (Lin.wfBelow b n) y) ∧
          ∀ k, n ≤ k → (match mode with
            | .sound env | .complete _ env => cond.eval env = 0 ∨ evalShape env x = evalShape env y
            | .causal _ => True) → post () mode k) post eposts)
    (a b : Vector (S (Lin F)) m) (post : Unit → CMode F H → Nat → Prop) (eposts : Std.WP.EStackEnd) :
    Std.WP.Triple (Circuit.forVec (Vector.ofFn fun i : Fin m => (a[i], b[i])) fun pq => g pq.1 pq.2)
      (fun mode n => (match mode with
          | .sound _ => True | .complete _ env => cond.eval env = 0 ∨ a.map (evalShape env) = b.map (evalShape env)
          | .causal noPub => cond.wfBelow noPub n ∧
              (∀ i (hi : i < m), AllWires.all (Lin.wfBelow noPub n) a[i]) ∧
              (∀ i (hi : i < m), AllWires.all (Lin.wfBelow noPub n) b[i])) ∧
        ∀ k, n ≤ k → (match mode with
          | .sound env | .complete _ env => cond.eval env = 0 ∨ a.map (evalShape env) = b.map (evalShape env)
          | .causal _ => True) → post () mode k) post eposts := by
  constructor; intro mode n ⟨hpre, hcont⟩
  let xs := Vector.ofFn fun i : Fin m => (a[i], b[i])
  let Inv : Nat → CMode F H → Nat → Prop := fun i mode' s => mode' = mode ∧ n ≤ s ∧ match mode with
    | .sound env | .complete _ env => ∀ j (hj : j < i) (hjm : j < m), cond.eval env = 0 ∨ evalShape env a[j] = evalShape env b[j]
    | .causal _ => True
  have hloop := forVec_spec xs (fun pq => g pq.1 pq.2) Inv post eposts
    (fun i hi => by
      have hget : xs[i] = (a[i], b[i]) := by simp [xs]
      rw [hget]
      exact Std.WP.Triple.intro (Std.WP.Triple.entails_wp_of_pre (hg a[i] b[i] (fun _ => Inv (i + 1)) eposts)
        (fun mode' s hinv => by
          rcases hinv with ⟨rfl, hns, hdone⟩
          refine ⟨?_, fun s' hss' hstep => ⟨rfl, Nat.le_trans hns hss', ?_⟩⟩
          · cases mode' with
            | sound _ => trivial
            | complete _ env =>
                rcases hpre with h0 | heq
                · exact Or.inl h0
                · right; simpa [Vector.getElem_map] using congrArg (fun v : Vector (S F) m => v[i]) heq
            | causal _ => exact ⟨hpre.1.mono hns, LawfulShape.all_wfBelow_mono hns (hpre.2.1 i hi), LawfulShape.all_wfBelow_mono hns (hpre.2.2 i hi)⟩
          · cases mode' with
            | sound _ | complete _ _ =>
                intro j hj hjm; by_cases hji : j < i
                · exact hdone j hji hjm
                · have : j = i := by omega
                  subst this; exact hstep
            | causal _ => trivial)))
    (fun mode' s hinv => by
      rcases hinv with ⟨rfl, hns, hdone⟩
      exact hcont s hns (by
        cases mode' with
        | sound env | complete _ env =>
            by_cases h0 : cond.eval env = 0
            · exact Or.inl h0
            · right; ext i hi; simpa [Vector.getElem_map] using (hdone i hi hi).resolve_left h0
        | causal _ => trivial))
  exact hloop.le_wp mode n ⟨rfl, Nat.le_refl n, by cases mode <;> simp⟩

private theorem condAssert_step {S : Type → Type} [Shape S] [AllWires S] [LawfulShape S]
    (cond : Lin F) {g : Lin F → S (Lin F) → S (Lin F) → Circuit F H Unit}
    (hg : ({ prop := fun (cab : Triple Single S S F) => cab.1 = 0 ∨ cab.2.1 = cab.2.2 } :
      AssertSpec F H (Triple Single S S)).RelocVerified (fun cab => g cab.1 cab.2.1 cab.2.2))
    (x y : S (Lin F)) (p : Unit → CMode F H → Nat → Prop) (ep : Std.WP.EStackEnd) :
    Std.WP.Triple (g cond x y) (fun mode n => (match mode with
      | .sound _ => True | .complete _ env => cond.eval env = 0 ∨ evalShape env x = evalShape env y
      | .causal b => cond.wfBelow b n ∧ AllWires.all (Lin.wfBelow b n) x ∧ AllWires.all (Lin.wfBelow b n) y) ∧
      ∀ k, n ≤ k → (match mode with
        | .sound env | .complete _ env => cond.eval env = 0 ∨ evalShape env x = evalShape env y
        | .causal _ => True) → p () mode k) p ep :=
  Std.WP.Triple.intro (Std.WP.Triple.entails_wp_of_pre (hg.spec (cond, (x, y)) p ep) fun mode n ⟨hp, hc⟩ =>
    ⟨by cases mode with | sound _ => trivial | complete _ _ => exact ⟨trivial, hp, trivial⟩ | causal _ => exact hp,
     fun k hnk hq => hc k hnk (by cases mode <;> exact hq)⟩)

private theorem forVec_assert_of_rv {S : Type → Type} [Shape S] [AllWires S] [LawfulShape S]
    {m : Nat} {g : S (Lin F) → S (Lin F) → Circuit F H Unit}
    (hg : ({ prop := fun (ab : Both S S F) => ab.1 = ab.2 } : AssertSpec F H (Both S S)).RelocVerified (fun ab => g ab.1 ab.2))
    (a b : Vector (S (Lin F)) m) (post : Unit → CMode F H → Nat → Prop) (eposts : Std.WP.EStackEnd) :
    Std.WP.Triple (Circuit.forVec (Vector.ofFn fun i : Fin m => (a[i], b[i])) fun pq => g pq.1 pq.2)
      (fun mode n => (match mode with
          | .sound _ => True | .complete _ env => a.map (evalShape env) = b.map (evalShape env)
          | .causal noPub => (∀ i (hi : i < m), AllWires.all (Lin.wfBelow noPub n) a[i]) ∧
              (∀ i (hi : i < m), AllWires.all (Lin.wfBelow noPub n) b[i])) ∧
        ∀ k, n ≤ k → (match mode with
          | .sound env | .complete _ env => a.map (evalShape env) = b.map (evalShape env)
          | .causal _ => True) → post () mode k) post eposts := by
  have hc := forVec_condAssert_triple (S := S) 1 (g := g)
    (fun x y p ep => Std.WP.Triple.intro (Std.WP.Triple.entails_wp_of_pre (hg.spec (x, y) p ep) fun mode n ⟨hp, hc⟩ =>
      ⟨by cases mode with
          | sound _ => trivial | complete _ _ => exact ⟨trivial, hp.resolve_left (by simp [Lin.eval_one]), trivial⟩
          | causal _ => exact hp.2,
       fun k hnk hq => hc k hnk (by cases mode with | sound _ | complete _ _ => exact Or.inr hq | causal _ => trivial)⟩)) a b post eposts
  refine Std.WP.Triple.intro (Std.WP.Triple.entails_wp_of_pre hc fun mode n ⟨hpre, hcont⟩ => ?_)
  cases mode with
  | sound _ => exact ⟨trivial, fun k hnk h => hcont k hnk (h.resolve_left (by simp [Lin.eval_one]))⟩
  | complete _ _ => exact ⟨Or.inr hpre, fun k hnk h => hcont k hnk (h.resolve_left (by simp [Lin.eval_one]))⟩
  | causal _ => exact ⟨⟨(Lin.wfBelow_one _ _).mpr trivial, hpre⟩, hcont⟩

end GenericForVec

/-! ## Conditional and Unconditional Structural Equality Assertions -/

section AssertProofs
variable {F H : Type} [FieldModel F]

def condAssertEqSpec : AssertSpec F H (Triple Single Single Single) where prop cab := cab.1 = 0 ∨ cab.2.1 = cab.2.2
@[simp, lurk_circuit] theorem size_condAssertEq (cond a b : Lin F) (label : String := "") (n : Nat) :
    (condAssertEq (H := H) cond a b label).size n = 0 := by simp [condAssertEq]
theorem condAssertEq_relocVerified (label : String := "") :
    (condAssertEqSpec (F := F) (H := H)).RelocVerified (fun cab => condAssertEq (H := H) cab.1 cab.2.1 cab.2.2 label) := by
  apply cwp_to_assert_relocVerified; intro cab; dsimp only [condAssertEqSpec]; vcgen; all_goals split_cmode <;> grind

def condAssertVecEqSpec {m : Nat} : AssertSpec F H (Triple Single (Vec m) (Vec m)) where prop cab := cab.1 = 0 ∨ cab.2.1 = cab.2.2
@[simp, lurk_circuit] theorem size_condAssertVecEq {m : Nat} (cond : Lin F) (a b : Vector (Lin F) m) (n : Nat) :
    (condAssertVecEq (H := H) cond a b).size n = 0 := by
  circuit_simp [condAssertVecEq]; exact Circuit.size_forVec_of_zero fun _ _ _ => by simp [condAssertEq]
theorem condAssertVecEq_relocVerified {m : Nat} :
    (condAssertVecEqSpec (F := F) (H := H) (m := m)).RelocVerified (fun cab => condAssertVecEq (H := H) cab.1 cab.2.1 cab.2.2) := by
  apply cwp_to_assert_relocVerified; intro cab; unfold condAssertVecEq condAssertVecEqSpec
  have hLoop := forVec_condAssert_triple (F := F) (H := H) (S := Single) cab.1
    (condAssert_step (S := Single) cab.1 (g := fun c x y => condAssertEq c x y "conditional vector element equality") (condAssertEq_relocVerified _)) cab.2.1 cab.2.2
  vcgen [hLoop]; all_goals clear hLoop; split_cmode <;> grind

def condAssertLimbsEqSpec {k : Nat} : AssertSpec F H (Triple Single (Limbs k) (Limbs k)) where prop cab := cab.1 = 0 ∨ cab.2.1 = cab.2.2
@[simp, lurk_circuit] theorem size_condAssertLimbsEq {k : Nat} (cond : Lin F) (a b : Limbs k (Lin F)) (n : Nat) :
    (condAssertLimbsEq (H := H) cond a b).size n = 0 := by simp [condAssertLimbsEq]
theorem condAssertLimbsEq_relocVerified {k : Nat} :
    (condAssertLimbsEqSpec (F := F) (H := H) (k := k)).RelocVerified (fun cab => condAssertLimbsEq (H := H) cab.1 cab.2.1 cab.2.2) := by
  apply cwp_to_assert_relocVerified; intro cab; unfold condAssertLimbsEq condAssertLimbsEqSpec
  have hVec (c : Lin F) (a b : Vector (Lin F) k) p e : Std.WP.Triple (condAssertVecEq c a b) _ p e :=
    (condAssertVecEq_relocVerified (F := F) (H := H) (m := k)).spec (c, (a, b)) p e
  vcgen [hVec]; all_goals clear hVec; split_cmode
  all_goals try dsimp only [AssertSpec.toSpec, condAssertVecEqSpec] at *
  all_goals grind [Lin.wfBelow_mono]

def condAssertCurvePointEqSpec : AssertSpec F H (Triple Single CurvePoint CurvePoint) where prop cpq := cpq.1 = 0 ∨ cpq.2.1 = cpq.2.2
@[simp, lurk_circuit] theorem size_condAssertCurvePointEq (cond : Lin F) (p q : CurvePoint (Lin F)) (n : Nat) :
    (condAssertCurvePointEq (H := H) cond p q).size n = 0 := by simp [condAssertCurvePointEq, condAssertEq]
theorem condAssertCurvePointEq_relocVerified :
    (condAssertCurvePointEqSpec (F := F) (H := H)).RelocVerified (fun cpq => condAssertCurvePointEq (H := H) cpq.1 cpq.2.1 cpq.2.2) := by
  apply cwp_to_assert_relocVerified; intro cpq; unfold condAssertCurvePointEq condAssertCurvePointEqSpec
  vcgen; all_goals split_cmode <;> grind

def condAssertCycleRelaxedEqSpec {arity k : Nat} :
    AssertSpec F H (Triple Single (CycleRelaxedR1CSInstance arity k) (CycleRelaxedR1CSInstance arity k)) where prop cuu := cuu.1 = 0 ∨ cuu.2.1 = cuu.2.2
@[simp, lurk_circuit] theorem size_condAssertCycleRelaxedEq {arity k : Nat} (cond : Lin F)
    (u1 u2 : CycleRelaxedR1CSInstance arity k (Lin F)) (n : Nat) :
    (condAssertCycleRelaxedEq (H := H) cond u1 u2).size n = 0 := by
  circuit_simp [condAssertCycleRelaxedEq]; exact Circuit.size_forVec_of_zero fun _ _ _ => by simp
theorem condAssertCycleRelaxedEq_relocVerified {arity k : Nat} :
    (condAssertCycleRelaxedEqSpec (F := F) (H := H) (arity := arity) (k := k)).RelocVerified
      (fun cuu => condAssertCycleRelaxedEq (H := H) cuu.1 cuu.2.1 cuu.2.2) := by
  apply cwp_to_assert_relocVerified; intro cuu; unfold condAssertCycleRelaxedEq condAssertCycleRelaxedEqSpec
  have hPt (c : Lin F) (p q : CurvePoint (Lin F)) p' e : Std.WP.Triple (condAssertCurvePointEq c p q) _ p' e :=
    (condAssertCurvePointEq_relocVerified (F := F) (H := H)).spec (c, (p, q)) p' e
  have hLoop := forVec_condAssert_triple (F := F) (H := H) (S := Limbs k) cuu.1
    (condAssert_step (S := Limbs k) cuu.1 (g := condAssertLimbsEq) condAssertLimbsEq_relocVerified) cuu.2.1.x cuu.2.2.x
  vcgen [hPt, hLoop]; all_goals clear hPt hLoop; split_cmode
  all_goals try dsimp only [AssertSpec.toSpec, condAssertCurvePointEqSpec] at *
  all_goals grind [evalShape_limbs, Lin.wfBelow_mono]

def assertVecEqSpec {m : Nat} : AssertSpec F H (Both (Vec m) (Vec m)) where prop ab := ab.1 = ab.2
@[simp, lurk_circuit] theorem size_assertVecEq {m : Nat} (a b : Vector (Lin F) m) (n : Nat) :
    (assertVecEq (H := H) a b).size n = 0 := by
  circuit_simp [assertVecEq]; exact Circuit.size_forVec_of_zero fun _ _ _ => by simp [assertEq]
theorem assertVecEq_relocVerified {m : Nat} :
    (assertVecEqSpec (F := F) (H := H) (m := m)).RelocVerified (fun ab => assertVecEq (H := H) ab.1 ab.2) := by
  apply cwp_to_assert_relocVerified; intro ab; unfold assertVecEq assertVecEqSpec
  have hLoop := forVec_assert_of_rv (F := F) (H := H) (S := Single) (g := fun x y => assertEq x y "vector element equality")
    (assertEq_relocVerified _) ab.1 ab.2
  vcgen [hLoop]; all_goals clear hLoop; split_cmode <;> grind

def assertCurvePointEqSpec : AssertSpec F H (Both CurvePoint CurvePoint) where prop pq := pq.1 = pq.2
@[simp, lurk_circuit] theorem size_assertCurvePointEq (p q : CurvePoint (Lin F)) (n : Nat) :
    (assertCurvePointEq (H := H) p q).size n = 0 := by simp [assertCurvePointEq, assertEq]
theorem assertCurvePointEq_relocVerified :
    (assertCurvePointEqSpec (F := F) (H := H)).RelocVerified (fun pq => assertCurvePointEq (H := H) pq.1 pq.2) := by
  apply cwp_to_assert_relocVerified; intro pq; unfold assertCurvePointEq assertCurvePointEqSpec
  vcgen; all_goals split_cmode <;> grind

def assertCycleRelaxedEqSpec {arity k : Nat} :
    AssertSpec F H (Both (CycleRelaxedR1CSInstance arity k) (CycleRelaxedR1CSInstance arity k)) where prop uu := uu.1 = uu.2
@[simp, lurk_circuit] theorem size_assertCycleRelaxedEq {arity k : Nat}
    (u1 u2 : CycleRelaxedR1CSInstance arity k (Lin F)) (n : Nat) :
    (assertCycleRelaxedEq (H := H) u1 u2).size n = 0 := by
  circuit_simp [assertCycleRelaxedEq, assertEq]
  exact Circuit.size_forVec_of_zero fun _ _ _ => by circuit_simp [assertLimbsEq]; exact Circuit.size_forVec_of_zero fun _ _ _ => by simp [assertEq]
theorem assertCycleRelaxedEq_relocVerified {arity k : Nat} :
    (assertCycleRelaxedEqSpec (F := F) (H := H) (arity := arity) (k := k)).RelocVerified
      (fun uu => assertCycleRelaxedEq (H := H) uu.1 uu.2) := by
  apply cwp_to_assert_relocVerified; intro uu; unfold assertCycleRelaxedEq assertCycleRelaxedEqSpec
  have hPt (p q : CurvePoint (Lin F)) p' e : Std.WP.Triple (assertCurvePointEq p q) _ p' e :=
    (assertCurvePointEq_relocVerified (F := F) (H := H)).spec (p, q) p' e
  have hLoop := forVec_assert_of_rv (F := F) (H := H) (S := Limbs k) (g := assertLimbsEq)
    assertLimbsEq_relocVerified uu.1.x uu.2.x
  vcgen [hPt, hLoop]; all_goals clear hPt hLoop; split_cmode
  all_goals try dsimp only [AssertSpec.toSpec, assertCurvePointEqSpec] at *
  all_goals grind [evalShape_limbs, Lin.wfBelow_mono]

end AssertProofs

/-! ## Conditional Selectors -/

section SelectorProofs
variable {F H : Type} [FieldModel F]

def selectVecSpec {m : Nat} : Spec F H (Triple Single (Vec m) (Vec m)) (Vec m) where
  pre cab := IsBool cab.1; post cab out := out = if cab.1 = 1 then cab.2.1 else cab.2.2
theorem selectVec_relocVerified {m : Nat} :
    (selectVecSpec (F := F) (H := H) (m := m)).RelocVerified (fun cab => selectVec (H := H) cab.1 cab.2.1 cab.2.2) := by
  apply cwp_to_relocVerified; intro cab
  change Std.WP.Triple (scope "selectVec" (selectShape (S := Vec m) cab.1 cab.2.1 cab.2.2)) _ _ _
  dsimp only [selectVecSpec]; have hSel := selectShape_spec (F := F) (H := H) (S := Vec m) cab.1 cab.2.1 cab.2.2
  vcgen [hSel]; all_goals clear hSel; split_cmode <;> grind

def selectLimbsSpec {k : Nat} : Spec F H (Triple Single (Limbs k) (Limbs k)) (Limbs k) where
  pre cab := IsBool cab.1; post cab out := out = if cab.1 = 1 then cab.2.1 else cab.2.2
theorem selectLimbs_relocVerified {k : Nat} :
    (selectLimbsSpec (F := F) (H := H) (k := k)).RelocVerified (fun cab => selectLimbs (H := H) cab.1 cab.2.1 cab.2.2) := by
  apply cwp_to_relocVerified; intro cab; unfold selectLimbs selectLimbsSpec
  have hVec (c : Lin F) (a b : Vector (Lin F) k) p e : Std.WP.Triple (selectVec c a b) _ p e :=
    (selectVec_relocVerified (F := F) (H := H) (m := k)).spec (c, (a, b)) p e
  vcgen [hVec]; all_goals clear hVec; split_cmode
  all_goals try dsimp only [selectVecSpec] at *
  all_goals grind [Lin.wfBelow_mono]

def selectCycleRelaxedSpec {arity k : Nat} :
    Spec F H (Triple Single (CycleRelaxedR1CSInstance arity k) (CycleRelaxedR1CSInstance arity k))
      (CycleRelaxedR1CSInstance arity k) where
  pre cab := IsBool cab.1; post cab out := out = if cab.1 = 1 then cab.2.1 else cab.2.2

theorem selectCycleRelaxedWith_relocVerified {arity k : Nat} {selectPt' selectLimbs'}
    (hpt : (selectPointSpec (F := F) (H := H)).RelocVerified selectPt')
    (hlimbs : (selectLimbsSpec (F := F) (H := H) (k := k)).RelocVerified selectLimbs') :
    (selectCycleRelaxedSpec (F := F) (H := H) (arity := arity) (k := k)).RelocVerified
      (fun cab => selectCycleRelaxedWith selectPt' selectLimbs' cab.1 cab.2.1 cab.2.2) := by
  apply cwp_to_relocVerified; intro cab; unfold selectCycleRelaxedWith selectCycleRelaxedSpec
  have hPt := hpt.spec
  have hMap (post : Vector (Limbs k (Lin F)) arity → CMode F H → Nat → Prop) (eposts : Std.WP.EStackEnd) :
      Std.WP.Triple (Circuit.mapVec (Vector.ofFn fun j : Fin arity => (cab.2.1.x[j], cab.2.2.x[j])) fun pq => selectLimbs' (cab.1, pq))
        (fun mode n => (match mode with
          | .sound env | .complete _ env => IsBool (cab.1.eval env)
          | .causal noPub => cab.1.wfBelow noPub n ∧
              (∀ j (hj : j < arity), AllWires.all (Lin.wfBelow noPub n) cab.2.1.x[j]) ∧
              (∀ j (hj : j < arity), AllWires.all (Lin.wfBelow noPub n) cab.2.2.x[j])) ∧
          ∀ (out : Vector (Limbs k (Lin F)) arity) (m : Nat), n ≤ m → (match mode with
            | .sound env | .complete _ env => out.map (evalShape env) = if cab.1.eval env = 1 then cab.2.1.x.map (evalShape env) else cab.2.2.x.map (evalShape env)
            | .causal noPub => ∀ j (hj : j < arity), AllWires.all (Lin.wfBelow noPub m) out[j]) → post out mode m) post eposts := by
    constructor; intro mode n ⟨hpre, hcont⟩
    let xs := Vector.ofFn fun j : Fin arity => (cab.2.1.x[j], cab.2.2.x[j])
    let Inv : Nat → List (Limbs k (Lin F)) → CMode F H → Nat → Prop := fun i acc mode' s =>
      mode' = mode ∧ n ≤ s ∧ acc.length = i ∧ match mode with
      | .sound env | .complete _ env => ∀ j (hj : j < i) (hja : j < arity) (hjacc : j < acc.length),
          evalShape env acc[j] = if cab.1.eval env = 1 then evalShape env cab.2.1.x[j] else evalShape env cab.2.2.x[j]
      | .causal noPub => ∀ j (hj : j < acc.length), AllWires.all (Lin.wfBelow noPub s) acc[j]
    have hloop := mapVec_spec xs (fun pq => selectLimbs' (cab.1, pq)) Inv post eposts
      (fun i hi acc hlen => by
        have hget : xs[i] = (cab.2.1.x[i], cab.2.2.x[i]) := by simp [xs]
        rw [hget]
        exact Std.WP.Triple.intro (Std.WP.Triple.entails_wp_of_pre
          (hlimbs.spec (cab.1, (cab.2.1.x[i], cab.2.2.x[i])) (fun y => Inv (i + 1) (acc ++ [y])) eposts)
          (fun mode' s hinv => by
            rcases hinv with ⟨rfl, hns, haccLen, hdone⟩
            refine ⟨?_, fun y s' hss' hy => ⟨rfl, Nat.le_trans hns hss', by simp [haccLen], ?_⟩⟩
            · cases mode' with
              | sound _ => exact hpre | complete _ _ => exact ⟨hpre, trivial⟩
              | causal _ => exact ⟨hpre.1.mono hns, LawfulShape.all_wfBelow_mono hns (hpre.2.1 i hi), LawfulShape.all_wfBelow_mono hns (hpre.2.2 i hi)⟩
            · cases mode' with
              | sound env | complete _ env =>
                  intro j hj hja hjacc; by_cases hji : j < i
                  · rw [List.getElem_append_left (by omega)]; exact hdone j hji hja (by omega)
                  · have : j = i := by omega
                    subst this; rw [List.getElem_append_right (by omega)]; simpa [haccLen, selectLimbsSpec] using hy
              | causal _ =>
                  intro j hj; by_cases hji : j < acc.length
                  · rw [List.getElem_append_left hji]; exact LawfulShape.all_wfBelow_mono hss' (hdone j hji)
                  · have hjeq : j = acc.length := by simp at hj; omega
                    subst hjeq; rw [List.getElem_append_right (Nat.le_refl _)]; simpa using hy)))
      (fun ys mode' s hinv => by
        rcases hinv with ⟨rfl, hns, _, hdone⟩; refine hcont ys s hns ?_
        cases mode' with
        | sound env | complete _ env =>
            ext j hj; have h1 := hdone j hj hj (by simp [hj])
            have hget : ys.toList[j]'(by simp [hj]) = ys[j] := by simp
            rw [hget] at h1
            split_ifs with hc1 <;> (simp only [hc1, ↓reduceIte] at h1; simpa only [Vector.getElem_map] using h1)
        | causal _ => intro j hj; exact (by simp : ys.toList[j]'(by simp [hj]) = ys[j]) ▸ hdone j (by simp [hj]))
    exact hloop.le_wp mode n ⟨rfl, Nat.le_refl n, rfl, by cases mode <;> simp⟩
  vcgen [hPt, hMap]; all_goals clear hPt hMap; split_cmode
  all_goals dsimp only [selectPointSpec] at *
  all_goals grind [Lin.wfBelow_mono]

theorem selectCycleRelaxed_relocVerified {arity k : Nat} :
    (selectCycleRelaxedSpec (F := F) (H := H) (arity := arity) (k := k)).RelocVerified
      (fun cab => selectCycleRelaxed (H := H) cab.1 cab.2.1 cab.2.2) :=
  selectCycleRelaxedWith_relocVerified selectPointIn_relocVerified selectLimbs_relocVerified

end SelectorProofs

/-! ## 250-bit Cross-Field IVC State Hash and Limbs Bridge -/

section IVCHashProofs
variable {F H : Type} [FieldModel F]

omit [FieldModel F] in
@[grind =] private theorem transcriptState_map_remaining' {rate : Nat} {α β : Type}
    (f : α → β) (st : TranscriptState rate α) : (st.map f).remaining = st.remaining := rfl
omit [FieldModel F] in
@[grind =] private theorem length_limbsVecFlat' {arity k : Nat} {α : Type}
    (xs : Vector (Limbs k α) arity) : (limbsVecFlat xs).length = arity * k := by simp [limbsVecFlat]
@[grind =] private theorem map_eval_limbsVecFlat' {arity k : Nat} (env : Env F) (xs : Vector (Limbs k (Lin F)) arity) :
    List.map (Lin.eval env) (limbsVecFlat xs) =
    limbsVecFlat (Vector.map (fun x => { limbs := Vector.map (Lin.eval env) x.limbs }) xs) := eval_limbsVecFlat env xs
@[grind =] private theorem map_initPatternLin' {rate : Nat} (env : Env F) (pat : DomainTag.IOPattern) (domSep : UInt32) :
    TranscriptState.map (Lin.eval env) (Transcript.initPatternLin (F := F) (rate := rate) pat domSep) =
    Transcript.initPattern (F := F) (rate := rate) pat domSep := Transcript.eval_initPatternLin env pat domSep
@[grind .] private theorem initPatternLin_wfBelow' {rate : Nat} (b : Bool) (n : Nat)
    (pat : DomainTag.IOPattern) (domSep : UInt32) (i : Nat) (hi : i < rate + 1) :
    Lin.wfBelow b n (Transcript.initPatternLin (F := F) (rate := rate) pat domSep).state[i] := by
  simp only [Transcript.initPatternLin, Vector.getElem_ofFn]; split_ifs <;> exact (Lin.wfBelow_const _ _ _).mpr trivial

omit [FieldModel F] in
private theorem mem_limbsVecFlat_exists' {arity k : Nat} {α : Type} {xs : Vector (Limbs k α) arity}
    {w : α} (hw : w ∈ limbsVecFlat xs) : ∃ (j : Nat) (hj : j < arity) (i : Nat) (hi : i < k), w = xs[j].limbs[i] := by
  simp only [limbsVecFlat, List.mem_flatMap] at hw; obtain ⟨l, hl, hwl⟩ := hw
  rw [List.mem_iff_getElem] at hl; obtain ⟨j, hj, rfl⟩ := hl
  have hja : j < arity := by simpa using hj
  have hlj : xs.toList[j] = xs[j] := by simp
  rw [hlj, List.mem_iff_getElem] at hwl; obtain ⟨i, hi, rfl⟩ := hwl
  exact ⟨j, hja, i, by simpa using hi, rfl⟩

omit [FieldModel F] in
private theorem mem_vecToList_exists {m : Nat} {α : Type} {v : Vector α m} {w : α} (hw : w ∈ v.toList) :
    ∃ (j : Nat) (hj : j < m), w = v[j] := by
  rw [List.mem_iff_getElem] at hw; obtain ⟨j, hj, rfl⟩ := hw; exact ⟨j, by simpa using hj, by simp⟩

private theorem fromBitsPrefix_wfBelow' {k : Nat} {b : Bool} {n : Nat} {bits : Vector (Lin F) k}
    (hb : ∀ i (hi : i < k), bits[i].wfBelow b n) : ∀ (m : Nat), m ≤ k → (fromBitsPrefix bits m).wfBelow b n
  | 0, _ => by simp [fromBitsPrefix]
  | m + 1, hm => by
      simp only [fromBitsPrefix, Lin.wfBelow_add, Lin.wfBelow_scale]
      exact ⟨fromBitsPrefix_wfBelow' hb m (by omega), by simpa [Vector.getD, show m < k by omega] using hb m (by omega)⟩

private theorem fromBitsLin_wfBelow' {k : Nat} {b : Bool} {n : Nat} {bits : Vector (Lin F) k}
    (hb : ∀ i (hi : i < k), bits[i].wfBelow b n) : (fromBitsLin bits).wfBelow b n := fromBitsPrefix_wfBelow' hb k (Nat.le_refl k)

private theorem zeroPad_bits_isBool' {m n : Nat} (env : Env F) {bits : Vector (Lin F) m}
    (hb : ∀ i : Fin m, IsBool (bits.map (Lin.eval env))[i]) :
    ∀ i : Fin n, IsBool ((Vector.ofFn fun j : Fin n => if h : j.val < m then bits[j.val] else (0 : Lin F)).map (Lin.eval env))[i] := fun i => by
  simp only [Vector.getElem_map, Fin.getElem_fin, Vector.getElem_ofFn]; split_ifs with hlt
  · simpa [Vector.getElem_map] using hb ⟨i.val, hlt⟩
  · exact Or.inl (Lin.eval_zero env)

private theorem zeroPad_bits_nat' {m n : Nat} (hle : m ≤ n) (env : Env F) (bits : Vector (Lin F) m) :
    bitsToNat ((Vector.ofFn fun j : Fin n => if h : j.val < m then bits[j.val] else (0 : Lin F)).map (Lin.eval env)) =
    bitsToNat (bits.map (Lin.eval env)) := by
  have hmap : (Vector.ofFn fun j : Fin n => if h : j.val < m then bits[j.val] else (0 : Lin F)).map (Lin.eval env) =
      Vector.ofFn fun j : Fin n => if h : j.val < m then (bits.map (Lin.eval env))[j.val] else 0 := by
    ext i hi; by_cases hlt : i < m <;> simp [hlt]
  rw [hmap, bitsToNat_zeroPad hle]

def ivcStateHashFullSpec {stateArity ioArity k rate : Nat} (hr : 0 < rate)
    (nativePerm : Vector F (rate + 1) → Vector F (rate + 1)) :
    Spec F H (IVCStateHashInput stateArity ioArity k) Single where
  post inp out := out = ivcStateHashFullWith hr nativePerm inp

theorem ivcStateHashFullGadgetWith_relocVerified {stateArity ioArity k rate : Nat} (hr : 0 < rate)
    {nativePerm perm'} (hperm : (Transcript.permSpec (F := F) (H := H) nativePerm).RelocVerified perm') :
    (ivcStateHashFullSpec (F := F) (H := H) (stateArity := stateArity) (ioArity := ioArity)
        (k := k) hr nativePerm).RelocVerified (ivcStateHashFullGadgetWith hr perm') := by
  apply cwp_to_relocVerified; intro inp; unfold ivcStateHashFullGadgetWith ivcStateHashFullSpec
  have hFld (st : TranscriptState rate (Lin F)) (x : Lin F) p e : Std.WP.Triple (Transcript.absorbFieldGadgetWith hr perm' st x) _ p e :=
    (Transcript.absorbFieldGadgetWith_relocVerified hr hperm).spec (st, x) p e
  have hPt (st : TranscriptState rate (Lin F)) (pt : CurvePoint (Lin F)) p e : Std.WP.Triple (Transcript.absorbPointGadgetWith hr perm' st pt) _ p e :=
    (Transcript.absorbPointGadgetWith_relocVerified hr hperm).spec (st, pt) p e
  have hFlds (st : TranscriptState rate (Lin F)) (xs : List (Lin F)) p e : Std.WP.Triple (Transcript.absorbFieldsGadgetWith hr perm' st xs) _ p e :=
    (Transcript.absorbFieldsGadgetWith_relocVerified hr hperm).spec (st, xs) p e
  have hSq := (Transcript.squeezeFieldGadgetWith_relocVerified hr hperm).spec
  have hr0 : (Transcript.initPatternLin (F := F) (rate := rate)
      (DomainTag.novaIVCStateIOPattern (ivcStateHashAbsorbCount stateArity ioArity k))
      DomainTag.novaIVCStateDomainSep).remaining =
      DomainTag.IOPattern.mkAbsorb (10 + 2 * stateArity + ioArity * k) (DomainTag.IOPattern.mkSqueeze 1 []) := by
    change DomainTag.IOPattern.normalize [.absorb (10 + 2 * stateArity + ioArity * k), .squeeze 1] =
      DomainTag.IOPattern.mkAbsorb (10 + 2 * stateArity + ioArity * k) [.squeeze 1]
    rw [DomainTag.IOPattern.normalize_absorb_squeeze (by omega) (by omega)]; simp [DomainTag.IOPattern.mkAbsorb]
  vcgen [hFld, hPt, hFlds, hSq]
  all_goals clear hFld hPt hFlds hSq; split_cmode
  all_goals first
    | trivial | (rename_i hsq; exact hsq.1)
    | (try dsimp only [Transcript.absorbFieldSpec, Transcript.absorbPointSpec, Transcript.absorbFieldsSpec, Transcript.squeezeFieldSpec] at *
       grind (ematch := 45) (gen := 50) [Option.isSome_some, ivcStateHashFullWith, List.length_map,
         Vector.length_toList, Vector.toList_map, mem_limbsVecFlat_exists', mem_vecToList_exists])

def ivcStateHashSpec {stateArity ioArity k rate : Nat} (hr : 0 < rate)
    (nativePerm : Vector F (rate + 1) → Vector F (rate + 1)) (w hashBits : Nat) :
    Spec F H (IVCStateHashInput stateArity ioArity k) (IVCHashOut k) where
  post inp out := out = ivcStateHashWith hr nativePerm w hashBits inp ∧
    limbsBounded w out.hLimbs ∧ limbsToNat w out.hLimbs = FieldModel.toNat out.hNative ∧
    FieldModel.toNat out.hNative < 2 ^ hashBits ∧
    FieldModel.toNat out.hNative = FieldModel.toNat (ivcStateHashFullWith hr nativePerm inp) % 2 ^ hashBits

theorem ivcStateHashGadgetWith_relocVerified {stateArity ioArity k rate : Nat} (hr : 0 < rate)
    (w fullBits hashBits : Nat) (hle : hashBits ≤ fullBits) (hkw : hashBits ≤ k * w)
    (hhb : 2 ^ hashBits ≤ FieldModel.modulus F) (hw : 2 ^ w ≤ FieldModel.modulus F)
    {nativePerm perm' toBitsStrict' limbsOfBits'}
    (hperm : (Transcript.permSpec (F := F) (H := H) nativePerm).RelocVerified perm')
    (hbits : (toBitsStrictModulusSpec (F := F) (H := H) fullBits).RelocVerified (Out := Vec fullBits) toBitsStrict')
    (hlimbs : (limbsOfBitsSpec (F := F) (H := H) k w).RelocVerified limbsOfBits') :
    (ivcStateHashSpec (F := F) (H := H) (stateArity := stateArity) (ioArity := ioArity)
        (k := k) hr nativePerm w hashBits).RelocVerified
      (ivcStateHashGadgetWith hr w fullBits hashBits hle perm' toBitsStrict' limbsOfBits') := by
  apply cwp_to_relocVerified; intro inp; unfold ivcStateHashGadgetWith ivcStateHashSpec
  have hFullS := (ivcStateHashFullGadgetWith_relocVerified (stateArity := stateArity) (ioArity := ioArity) (k := k) hr hperm).spec
  have hBitsS := hbits.spec; have hLimbsS := hlimbs.spec
  have hMatS := (materialize_relocVerified (F := F) (H := H) "ivc state hash native").spec
  have hguard : (hashBits ≤ k * w && 2 ^ hashBits ≤ PrimeField.modulus F && 2 ^ w ≤ PrimeField.modulus F) = true := by
    simp [hkw, hhb, hw]
  vcgen [hFullS, hBitsS, hMatS, hLimbsS]
  all_goals clear hFullS hBitsS hMatS hLimbsS; split_cmode
  all_goals try dsimp only [toBitsStrictModulusSpec]
  all_goals dsimp only [ivcStateHashFullSpec, materializeSpec, limbsOfBitsSpec] at *
  all_goals try exact hguard
  all_goals try grind [Lin.wfBelow_mono]
  all_goals try (apply fromBitsLin_wfBelow'; intro i hi; grind [Lin.wfBelow_mono])
  all_goals
    let env : Env F := ‹Env F›
    have hAll : (toBitsStrictModulusSpec (F := F) (H := H) fullBits).post (hFull.eval env) (hAllBits.map (Lin.eval env)) := ‹_›
    have hbool : ∀ i : Fin hashBits, IsBool (hBits.map (Lin.eval env))[i] := fun i => by
      simpa [hBits, Vector.getElem_map] using hAll.1 ⟨i.val, Nat.lt_of_lt_of_le i.isLt hle⟩
    try (have hpb := zeroPad_bits_isBool' (n := k * w) env hbool; first | exact hpb | exact ⟨hpb, trivial⟩)
  all_goals
    have hHFull : hFull.eval env = ivcStateHashFullWith hr nativePerm
        (evalShape (In := IVCStateHashInput stateArity ioArity k) env inp) := ‹_›
    have hMat : hNative.eval env = (fromBitsLin hBits).eval env := ‹_›
    rename_i hL
    let hFullVal := ivcStateHashFullWith hr nativePerm (evalShape (In := IVCStateHashInput stateArity ioArity k) env inp)
    have htest : ∀ i (hi : i < hashBits), (hBits.map (Lin.eval env))[i] =
        if (FieldModel.toNat hFullVal).testBit i then 1 else 0 := fun i hi => by
      have hti := hAll.2.2.2 ⟨i, Nat.lt_of_lt_of_le hi hle⟩
      simp only [hBits, Vector.getElem_map, Vector.getElem_ofFn, Fin.getElem_fin] at hti ⊢
      rw [hti, hHFull]
    have hnatBits : bitsToNat (hBits.map (Lin.eval env)) = FieldModel.toNat hFullVal % 2 ^ hashBits :=
      bitsPrefixNat_of_testBit (FieldModel.toNat hFullVal) (hBits.map (Lin.eval env)) htest hashBits (Nat.le_refl _)
    have hhNativeEq : hNative.eval env = ((PrimeField.toNat hFullVal % 2 ^ hashBits : Nat) : F) := by
      rw [hMat, fromBitsLin_eval env hBits (fun i => by simpa [Vector.getElem_map] using hbool i), hnatBits, FieldModel.primeField_toNat]
    have hnatPad : bitsToNat (Vector.map (fun x => Lin.eval env x) padded) = PrimeField.toNat hFullVal % 2 ^ hashBits := by
      rw [FieldModel.primeField_toNat]; exact (zeroPad_bits_nat' hkw env hBits).trans hnatBits
    have hOutEq : IVCHashOut.mk (hNative.eval env) (Limbs.mk (hLimbs.limbs.map (Lin.eval env))) =
        ivcStateHashWith hr nativePerm w hashBits (evalShape (In := IVCStateHashInput stateArity ioArity k) env inp) :=
      IVCHashOut.ext hhNativeEq (hL.2.2.trans (by rw [hnatPad]; rfl))
    have hProps := ivcStateHashWith_props hr nativePerm w hashBits hkw hhb hw
      (evalShape (In := IVCStateHashInput stateArity ioArity k) env inp)
    exact ⟨hOutEq, by rw [← hOutEq] at hProps; exact hProps⟩

theorem ivcStateHashCompact_relocVerified {stateArity ioArity rate : Nat} (hr : 0 < rate)
    (params : PoseidonParams F (rate + 1)) (hFull : FieldModel.modulus F ≤ 2 ^ 255)
    (h250 : 2 ^ novaHashBits ≤ FieldModel.modulus F) :
    (ivcStateHashSpec (F := F) (H := H) (stateArity := stateArity) (ioArity := ioArity)
        (k := 4) hr (poseidonPerm params) 64 novaHashBits).RelocVerified
      (ivcStateHashCompact (F := F) (H := H) hr params) :=
  have h64 : 2 ^ 64 ≤ FieldModel.modulus F :=
    Nat.le_trans (Nat.pow_le_pow_right (by omega) (by decide : 64 ≤ novaHashBits)) h250
  ivcStateHashGadgetWith_relocVerified hr 64 255 novaHashBits (by decide) (by decide) h250 h64
    (poseidonPermCompactGadget_relocVerified params) (toBitsCanonicalFast_relocVerified 255 hFull)
    (limbsOfBits_relocVerified 4 64 h64)

def assertNativeMatchesLimbsSpec (w hashBits : Nat) {k : Nat} : AssertSpec F H (Both Single (Limbs k)) where
  prop xl := FieldModel.toNat xl.1 < 2 ^ hashBits ∧ limbsBounded w xl.2 ∧ limbsToNat w xl.2 = FieldModel.toNat xl.1

theorem assertNativeMatchesLimbsWith_relocVerified (w hashBits : Nat) {k : Nat}
    (hkw : hashBits ≤ k * w) (hhb : 2 ^ hashBits ≤ FieldModel.modulus F) (hw : 2 ^ w ≤ FieldModel.modulus F)
    {toBits' limbsOfBits'}
    (htb : (toBitsSpec (F := F) (H := H) hashBits).RelocVerified (Out := Vec hashBits) toBits')
    (hlob : (limbsOfBitsSpec (F := F) (H := H) k w).RelocVerified limbsOfBits') :
    (assertNativeMatchesLimbsSpec (F := F) (H := H) (k := k) w hashBits).RelocVerified
      (assertNativeMatchesLimbsWith w hashBits toBits' limbsOfBits') := by
  apply cwp_to_assert_relocVerified; intro xl; unfold assertNativeMatchesLimbsWith assertNativeMatchesLimbsSpec
  have htbS := htb.spec; have hlobS := hlob.spec
  have hEq (a b : Limbs k (Lin F)) p e : Std.WP.Triple (assertLimbsEq a b) _ p e :=
    (assertLimbsEq_relocVerified (F := F) (H := H) (k := k)).spec (a, b) p e
  have hguard : (hashBits ≤ k * w && 2 ^ hashBits ≤ PrimeField.modulus F && 2 ^ w ≤ PrimeField.modulus F) = true := by
    simp [hkw, hhb, hw]
  vcgen [htbS, hlobS, hEq]
  all_goals clear htbS hlobS hEq; split_cmode
  all_goals dsimp only [toBitsSpec, limbsOfBitsSpec, assertLimbsEqSpec] at *
  all_goals try exact hguard
  all_goals try grind [Lin.wfBelow_mono]
  all_goals
    have hBits : (∀ i : Fin hashBits, IsBool (bits.map (Lin.eval ‹Env F›))[i]) ∧
        ((bitsToNat (bits.map (Lin.eval ‹Env F›)) : Nat) : F) = xl.1.eval ‹Env F› := ‹_›
    try (have hpb := zeroPad_bits_isBool' (n := k * w) ‹Env F› hBits.1; first | exact hpb | exact ⟨hpb, trivial⟩)
  all_goals
    have hlt_hb : bitsToNat (bits.map (Lin.eval ‹Env F›)) < 2 ^ hashBits := bitsToNat_lt _
    have htoNat : FieldModel.toNat (xl.1.eval ‹Env F›) = bitsToNat (bits.map (Lin.eval ‹Env F›)) :=
      hBits.2 ▸ FieldModel.toNat_natCast_of_lt (Nat.lt_of_lt_of_le hlt_hb hhb)
    have hnatPad : bitsToNat (Vector.map (fun x => Lin.eval ‹Env F› x) padded) = FieldModel.toNat (xl.1.eval ‹Env F›) :=
      (zeroPad_bits_nat' hkw ‹Env F› bits).trans htoNat.symm
    first
    | (rename_i hpre _ _ hL; exact ⟨trivial, by rw [hL.2.2, hnatPad, limbs_eq_natToLimbs hpre.2.1.2.1, hpre.2.1.2.2], trivial⟩)
    | (rename_i _ _ _ hL hEqR; exact ⟨htoNat ▸ hlt_hb, hEqR ▸ hL.1, by rw [← hEqR, hL.2.1, hnatPad]⟩)

theorem assertNativeMatchesLimbs_relocVerified (w hashBits : Nat) {k : Nat}
    (hkw : hashBits ≤ k * w) (hhb : 2 ^ hashBits ≤ FieldModel.modulus F) (hw : 2 ^ w ≤ FieldModel.modulus F) :
    (assertNativeMatchesLimbsSpec (F := F) (H := H) (k := k) w hashBits).RelocVerified
      (fun xl => assertNativeMatchesLimbs (H := H) w hashBits xl.1 xl.2) :=
  assertNativeMatchesLimbsWith_relocVerified w hashBits hkw hhb hw
    (toBits_relocVerified hashBits hhb) (limbsOfBits_relocVerified k w hw)

end IVCHashProofs

end Lurk
