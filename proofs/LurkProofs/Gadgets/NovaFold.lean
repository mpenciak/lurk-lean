module

public import LurkProofs.Field
public import LurkProofs.Tactics
public import LurkProofs.Shape
public import LurkProofs.CircuitWP
public import LurkProofs.Tactics.Sym
public import LurkProofs.Gadgets.Basic
public import LurkProofs.Gadgets.Bits
public import LurkProofs.Gadgets.Curve
public import LurkProofs.Gadgets.CurveGroup
public import LurkProofs.Gadgets.NonNative
public import LurkProofs.Gadgets.Poseidon
public import LurkProofs.Gadgets.Transcript
public import LurkProofs.ReferenceField
public import Lurk.Gadgets.NovaFold

set_option experimental.vcgen true

/-!
# Single-Pass Verification of the Nova Relaxed R1CS Folding Verifier Gadgets

Single-pass 4-mode `RelocVerified` and end-to-end `Fp p` R1CS theorems for all 16 gadgets in
`Lurk/Gadgets/NovaFold.lean` (single-field and cycle-aware NIFS).
-/

@[expose] public section

namespace Lurk
open scoped Std.WP

@[ext] theorem RelaxedR1CSInstance.ext {α : Type} {a b : RelaxedR1CSInstance α}
    (hW : a.commW = b.commW) (hE : a.commE = b.commE) (hu : a.u = b.u) (hx : a.x = b.x) :
    a = b := by cases a; cases b; simp_all

@[ext] theorem CycleRelaxedR1CSInstance.ext {arity k : Nat} {α : Type}
    {a b : CycleRelaxedR1CSInstance arity k α}
    (hW : a.commW = b.commW) (hE : a.commE = b.commE) (hu : a.u = b.u) (hx : a.x = b.x) :
    a = b := by cases a; cases b; simp_all

section NativeLaws
variable {F : Type} [FieldModel F]

theorem onCurve_novaFold {b : F} {k : Nat} {inp : NovaFoldInput k F} (h : novaFoldOnCurve b inp) :
    onCurve b (novaFold inp).commW ∧ onCurve b (novaFold inp).commE :=
  ⟨onCurve_pointAdd h.1 (onCurve_scalarMulBits h.2.2.1), onCurve_pointAdd h.2.1 (onCurve_scalarMulBits h.2.2.2)⟩

theorem novaFold_relaxed_r1cs_row {az1 bz1 cz1 e1 u1 az2 bz2 cz2 t r : F}
    (h1 : az1 * bz1 = u1 * cz1 + e1) (h2 : az2 * bz2 = cz2)
    (ht : t = az1 * bz2 + az2 * bz1 - u1 * cz2 - cz1) :
    (az1 + r * az2) * (bz1 + r * bz2) = (u1 + r) * (cz1 + r * cz2) + (e1 + r * t) := by
  linear_combination h1 + r ^ 2 * h2 - r * ht

theorem onCurve_novaNIFSVerifyWith {b : F} {rate : Nat} (hr : 0 < rate)
    (perm : Vector F (rate + 1) → Vector F (rate + 1)) (challBits : Nat)
    {inp : NovaNIFSInput F} (h : novaNIFSOnCurve b inp) :
    onCurve b (novaNIFSVerifyWith hr perm challBits inp).commW ∧
    onCurve b (novaNIFSVerifyWith hr perm challBits inp).commE :=
  onCurve_novaFold (b := b) (k := challBits) ⟨h.1, h.2.1, h.2.2.1, h.2.2.2⟩

theorem onCurve_cycleNovaFold {b : F} {arity k chBits : Nat} (w : Nat) (mLimbs : Limbs k F)
    {inp : CycleNovaFoldInput arity k chBits F} (h : cycleNovaFoldOnCurve b inp) :
    onCurve b (cycleNovaFold w mLimbs inp).commW ∧ onCurve b (cycleNovaFold w mLimbs inp).commE :=
  ⟨onCurve_pointAdd h.1 (onCurve_scalarMulBits h.2.2.1), onCurve_pointAdd h.2.1 (onCurve_scalarMulBits h.2.2.2)⟩

theorem toNat_cast_bitsToNat {k : Nat} (bits : Vector F k) (hk : 2 ^ k ≤ FieldModel.modulus F) :
    FieldModel.toNat ((bitsToNat bits : Nat) : F) = bitsToNat bits :=
  FieldModel.toNat_natCast_of_lt (Nat.lt_of_lt_of_le (bitsToNat_lt bits) hk)

def cycleNovaFoldPointsValid {arity k chBits : Nat} (inp : CycleNovaFoldInput arity k chBits F) : Prop :=
  IsBool inp.running.commW.isInf ∧ IsBool inp.running.commE.isInf ∧
  IsBool inp.fresh.commW.isInf ∧ IsBool inp.commT.isInf

def cycleNovaFoldChallengeValid {arity k chBits : Nat} (inp : CycleNovaFoldInput arity k chBits F) : Prop :=
  (∀ i (hi : i < chBits), IsBool inp.rBits[i]) ∧ inp.r = ((bitsToNat inp.rBits : Nat) : F)

theorem cycleNovaFold_u_noWrap {arity k chBits : Nat} (w : Nat) (mLimbs : Limbs k F)
    {inp : CycleNovaFoldInput arity k chBits F} (hch : cycleNovaFoldChallengeValid inp)
    (hnw : cycleNovaFoldNoWrap w mLimbs inp) :
    FieldModel.toNat (cycleNovaFold w mLimbs inp).u = FieldModel.toNat inp.running.u + FieldModel.toNat inp.r ∧
      FieldModel.toNat inp.r < 2 ^ chBits ∧ FieldModel.toNat (cycleNovaFold w mLimbs inp).u < limbsToNat w mLimbs := by
  simp only [cycleNovaFoldNoWrap, FieldModel.primeField_toNat, FieldModel.primeField_modulus] at hnw
  have hr : FieldModel.toNat inp.r = bitsToNat inp.rBits := hch.2 ▸ toNat_cast_bitsToNat inp.rBits (by omega)
  have hrlt : FieldModel.toNat inp.r < 2 ^ chBits := hr ▸ bitsToNat_lt inp.rBits
  have hcast : ((FieldModel.toNat inp.running.u + FieldModel.toNat inp.r : Nat) : F) = inp.running.u + inp.r := by
    simp [FieldModel.cast_toNat]
  have hu : FieldModel.toNat (cycleNovaFold w mLimbs inp).u = FieldModel.toNat inp.running.u + FieldModel.toNat inp.r := by
    change FieldModel.toNat (inp.running.u + inp.r) = _; rw [← hcast, FieldModel.toNat_natCast_of_lt (by omega)]
  exact ⟨hu, hrlt, by omega⟩

theorem eval_limbsVecFlat {arity k : Nat} (env : Env F) (xs : Vector (Limbs k (Lin F)) arity) :
    (limbsVecFlat xs).map (Lin.eval env) = limbsVecFlat (xs.map (evalShape (In := Limbs k) env)) := by
  simp [limbsVecFlat, List.map_flatMap, List.flatMap_map, Vector.toList_map, evalShape_limbs]

theorem evalShape_listOfSingle (env : Env F) (l : ListOf Single (Lin F)) :
    evalShape (In := ListOf Single) env l = l.map (Lin.eval env) := rfl

theorem onCurve_cycleNovaNIFSVerifyWith {b : F} {arity k rate : Nat} (hr : 0 < rate)
    (perm : Vector F (rate + 1) → Vector F (rate + 1)) (w : Nat) (mLimbs : Limbs k F)
    (challBits : Nat) {inp : CycleNovaNIFSInput arity k F} (h : cycleNovaNIFSOnCurve b inp) :
    onCurve b (cycleNovaNIFSVerifyWith hr perm w mLimbs challBits inp).commW ∧
    onCurve b (cycleNovaNIFSVerifyWith hr perm w mLimbs challBits inp).commE :=
  onCurve_cycleNovaFold (b := b) w mLimbs (arity := arity) (chBits := challBits)
    (inp := ⟨inp.running, inp.fresh, inp.commT, _, _, _⟩) ⟨h.1, h.2.1, h.2.2.1, h.2.2.2⟩

theorem cycleNovaNIFSVerifyWith_u_noWrap {arity k rate : Nat} (hr : 0 < rate)
    (perm : Vector F (rate + 1) → Vector F (rate + 1)) (w : Nat) (mLimbs : Limbs k F)
    (challBits : Nat) (inp : CycleNovaNIFSInput arity k F)
    (hnw : FieldModel.toNat inp.running.u + 2 ^ challBits < FieldModel.modulus F ∧
      FieldModel.toNat inp.running.u + 2 ^ challBits < limbsToNat w mLimbs) :
    FieldModel.toNat (cycleNovaNIFSVerifyWith hr perm w mLimbs challBits inp).u =
        FieldModel.toNat inp.running.u + FieldModel.toNat (cycleNovaNIFSChallengeWith hr perm inp) % 2 ^ challBits ∧
      FieldModel.toNat (cycleNovaNIFSVerifyWith hr perm w mLimbs challBits inp).u < limbsToNat w mLimbs := by
  set rNat := FieldModel.toNat (cycleNovaNIFSChallengeWith hr perm inp)
  set rBits : Vector F challBits := Vector.ofFn fun i : Fin challBits => if rNat.testBit i.val then 1 else 0
  have hbool : ∀ i (hi : i < challBits), IsBool rBits[i] := fun i hi => by
    simp only [rBits, IsBool, Vector.getElem_ofFn]; split_ifs <;> simp
  have hnat : bitsToNat rBits = rNat % 2 ^ challBits :=
    bitsPrefixNat_of_testBit rNat rBits (fun i hi => by simp [rBits]) challBits (Nat.le_refl _)
  have hfold := cycleNovaFold_u_noWrap w mLimbs (arity := arity) (chBits := challBits)
    (inp := ⟨inp.running, inp.fresh, inp.commT, ((bitsToNat rBits : Nat) : F), rBits,
      natToLimbs k w (rNat % 2 ^ challBits)⟩) ⟨hbool, rfl⟩ (by simpa [cycleNovaFoldNoWrap] using hnw)
  have hr' : FieldModel.toNat ((bitsToNat rBits : Nat) : F) = rNat % 2 ^ challBits := by
    rw [toNat_cast_bitsToNat rBits (by omega), hnat]
  exact ⟨by simpa [cycleNovaNIFSVerifyWith, hr'] using hfold.1, hfold.2.2⟩

private theorem cycleNovaNIFSVerifyWith_x_canonical {arity k rate : Nat} (hr : 0 < rate)
    (perm : Vector F (rate + 1) → Vector F (rate + 1)) (w : Nat) (mLimbs : Limbs k F)
    (challBits : Nat) (hw : 2 ^ w ≤ FieldModel.modulus F) (hmBd : limbsBounded w mLimbs)
    (hmPos : 0 < limbsToNat w mLimbs) (inp : CycleNovaNIFSInput arity k F) :
    ∀ j (hj : j < arity),
      limbsBounded w (cycleNovaNIFSVerifyWith hr perm w mLimbs challBits inp).x[j] ∧
      limbsToNat w (cycleNovaNIFSVerifyWith hr perm w mLimbs challBits inp).x[j] < limbsToNat w mLimbs := fun j hj => by
  simp only [cycleNovaNIFSVerifyWith, cycleNovaFold, Vector.getElem_ofFn, Fin.getElem_fin, FieldModel.primeField_toNat]
  exact ⟨limbsBounded_natToLimbs hw _, by
    rw [limbsToNat_natToLimbs hw (Nat.lt_trans (Nat.mod_lt _ hmPos) (limbsToNat_lt hmBd))]; exact Nat.mod_lt _ hmPos⟩

end NativeLaws

section GadgetProofs
variable {F H : Type} [FieldModel F]

private theorem RelocVerified.weaken {In Out : Type → Type} [Shape In] [Shape Out] [AllWires In] [AllWires Out]
    {S₁ S₂ : Spec F H In Out} {g : In (Lin F) → Circuit F H (Out (Lin F))} (h : S₁.RelocVerified g)
    (hpre : ∀ x, S₂.pre x → S₁.pre x) (hadv : ∀ a x, S₂.pre x → S₂.advice a x → S₁.advice a x)
    (hpost : ∀ x y, S₂.pre x → S₁.post x y → S₂.post x y) : S₂.RelocVerified g :=
  ⟨⟨⟨fun n env x hp hc => hpost _ _ hp (h.sound n env x (hpre _ hp) hc),
     fun n a env x hp ha hh => h.complete n a env x (hpre _ hp) (hadv a _ hp ha) hh⟩,
    h.causal⟩, h.noPub_ops, h.auxOnlyCausal, h.out_wfBelow⟩

private theorem fromBitsPrefix_wfBelow {k : Nat} {b : Bool} {n : Nat} {bits : Vector (Lin F) k}
    (hb : ∀ i (hi : i < k), bits[i].wfBelow b n) : ∀ (m : Nat), m ≤ k → (fromBitsPrefix bits m).wfBelow b n
  | 0, _ => by simp [fromBitsPrefix]
  | m + 1, hm => by
      simp only [fromBitsPrefix, Lin.wfBelow_add, Lin.wfBelow_scale]
      exact ⟨fromBitsPrefix_wfBelow hb m (by omega), by simpa [Vector.getD, show m < k by omega] using hb m (by omega)⟩

private theorem fromBitsLin_wfBelow {k : Nat} {b : Bool} {n : Nat} {bits : Vector (Lin F) k}
    (hb : ∀ i (hi : i < k), bits[i].wfBelow b n) : (fromBitsLin bits).wfBelow b n :=
  fromBitsPrefix_wfBelow hb k (Nat.le_refl k)

omit [FieldModel F] in
private theorem mem_limbsVecFlat_exists {arity k : Nat} {α : Type} {xs : Vector (Limbs k α) arity}
    {w : α} (hw : w ∈ limbsVecFlat xs) :
    ∃ (j : Nat) (hj : j < arity) (i : Nat) (hi : i < k), w = xs[j].limbs[i] := by
  simp only [limbsVecFlat, List.mem_flatMap] at hw; obtain ⟨l, hl, hwl⟩ := hw
  rw [List.mem_iff_getElem] at hl; obtain ⟨j, hj, rfl⟩ := hl
  have hja : j < arity := by simpa using hj
  have hlj : xs.toList[j] = xs[j] := by simp
  rw [hlj, List.mem_iff_getElem] at hwl; obtain ⟨i, hi, rfl⟩ := hwl
  exact ⟨j, hja, i, by simpa using hi, rfl⟩

omit [FieldModel F] in
@[grind =] private theorem transcriptState_map_remaining {rate : Nat} {α β : Type}
    (f : α → β) (st : TranscriptState rate α) : (st.map f).remaining = st.remaining := rfl

@[grind =] private theorem map_eval_limbsVecFlat {arity k : Nat} (env : Env F) (xs : Vector (Limbs k (Lin F)) arity) :
    List.map (Lin.eval env) (limbsVecFlat xs) =
    limbsVecFlat (Vector.map (fun x => { limbs := Vector.map (Lin.eval env) x.limbs }) xs) := eval_limbsVecFlat env xs

omit [FieldModel F] in
@[grind =] private theorem length_limbsVecFlat {arity k : Nat} {α : Type} (xs : Vector (Limbs k α) arity) :
    (limbsVecFlat xs).length = arity * k := by simp [limbsVecFlat]

@[grind =] private theorem map_initPatternLin {rate : Nat} (env : Env F) (pat : DomainTag.IOPattern) (domSep : UInt32) :
    TranscriptState.map (Lin.eval env) (Transcript.initPatternLin (F := F) (rate := rate) pat domSep) =
    Transcript.initPattern (F := F) (rate := rate) pat domSep := Transcript.eval_initPatternLin env pat domSep

@[grind .] private theorem initPatternLin_wfBelow {rate : Nat} (b : Bool) (n : Nat) (pat : DomainTag.IOPattern)
    (domSep : UInt32) (i : Nat) (hi : i < rate + 1) :
    Lin.wfBelow b n (Transcript.initPatternLin (F := F) (rate := rate) pat domSep).state[i] := by
  simp only [Transcript.initPatternLin, Vector.getElem_ofFn]; split_ifs <;> exact (Lin.wfBelow_const _ _ _).mpr trivial

private theorem prefixBits_props {fullBits challBits : Nat} (hle : challBits ≤ fullBits) (env : Env F)
    {x : F} {rAll : Vector (Lin F) fullBits}
    (hBits : (toBitsStrictModulusSpec (F := F) (H := H) fullBits).post x (rAll.map (Lin.eval env))) :
    let rBits : Vector (Lin F) challBits := Vector.ofFn fun i : Fin challBits => rAll[i.val]'(Nat.lt_of_lt_of_le i.isLt hle)
    (∀ i (hi : i < challBits), IsBool (rBits.map (Lin.eval env))[i]) ∧
    rBits.map (Lin.eval env) = (Vector.ofFn fun i : Fin challBits => if (PrimeField.toNat x).testBit i.val then 1 else 0) ∧
    (fromBitsLin rBits).eval env = ((bitsToNat (rBits.map (Lin.eval env)) : Nat) : F) ∧
    bitsToNat (rBits.map (Lin.eval env)) = PrimeField.toNat x % 2 ^ challBits := by
  intro rBits
  have hbool : ∀ i (hi : i < challBits), IsBool (rBits.map (Lin.eval env))[i] := fun i hi => by
    simpa [rBits, Vector.getElem_map] using hBits.1 ⟨i, Nat.lt_of_lt_of_le hi hle⟩
  have htest : ∀ i (hi : i < challBits), (rBits.map (Lin.eval env))[i] = if (PrimeField.toNat x).testBit i then 1 else 0 := fun i hi => by
    simpa [rBits, Vector.getElem_map, FieldModel.primeField_toNat] using hBits.2.2.2 ⟨i, Nat.lt_of_lt_of_le hi hle⟩
  exact ⟨hbool, by ext i hi; simp [htest i hi],
    fromBitsLin_eval env rBits fun i => by simpa [Vector.getElem_map] using hbool i.val i.isLt,
    bitsPrefixNat_of_testBit _ (rBits.map (Lin.eval env)) htest challBits (Nat.le_refl _)⟩

private theorem zeroPadBits_isBool {challBits n : Nat} (env : Env F) {rBits : Vector (Lin F) challBits}
    (hb : ∀ i (hi : i < challBits), IsBool (rBits.map (Lin.eval env))[i]) :
    ∀ i : Fin n, IsBool ((Vector.ofFn fun j : Fin n => if h : j.val < challBits then rBits[j.val] else (0 : Lin F)).map (Lin.eval env))[i] := fun i => by
  simp only [Vector.getElem_map, Fin.getElem_fin, Vector.getElem_ofFn]; split_ifs with hlt
  · simpa [Vector.getElem_map] using hb i.val hlt
  · exact Or.inl (Lin.eval_zero env)

private theorem zeroPadBits_bitsToNat {challBits n : Nat} (hle : challBits ≤ n) (env : Env F) (rBits : Vector (Lin F) challBits) :
    bitsToNat ((Vector.ofFn fun j : Fin n => if h : j.val < challBits then rBits[j.val] else (0 : Lin F)).map (Lin.eval env)) =
    bitsToNat (rBits.map (Lin.eval env)) := by
  have hmap : (Vector.ofFn fun j : Fin n => if h : j.val < challBits then rBits[j.val] else (0 : Lin F)).map (Lin.eval env) =
      Vector.ofFn fun j : Fin n => if h : j.val < challBits then (rBits.map (Lin.eval env))[j.val] else 0 := by
    ext i hi; by_cases hlt : i < challBits <;> simp [hlt]
  rw [hmap, bitsToNat_zeroPad hle]

private theorem forVec_uncondAssert_triple {S : Type → Type} [Shape S] [AllWires S] [LawfulShape S]
    {m : Nat} {P : S F → Prop} {g : S (Lin F) → Circuit F H Unit}
    (hg : ({ prop := P } : AssertSpec F H S).RelocVerified g) (xs : Vector (S (Lin F)) m)
    (post : Unit → CMode F H → Nat → Prop) (eposts : Std.WP.EStackEnd) :
    Std.WP.Triple (Circuit.forVec xs g)
      (fun mode n =>
        (match mode with
          | .sound _ => True | .complete _ env => ∀ j (hj : j < m), P (evalShape env xs[j])
          | .causal b => ∀ j (hj : j < m), AllWires.all (Lin.wfBelow b n) xs[j]) ∧
        ∀ k, n ≤ k → (match mode with
          | .sound env | .complete _ env => ∀ j (hj : j < m), P (evalShape env xs[j])
          | .causal _ => True) → post () mode k) post eposts := by
  constructor; intro mode n ⟨hpre, hcont⟩
  let Inv : Nat → CMode F H → Nat → Prop := fun i mode' s => mode' = mode ∧ n ≤ s ∧ match mode with
    | .sound env | .complete _ env => ∀ j (hj : j < i) (hjm : j < m), P (evalShape env xs[j])
    | .causal _ => True
  have hloop := forVec_spec xs g Inv post eposts
    (fun i hi => Std.WP.Triple.intro (Std.WP.Triple.entails_wp_of_pre (hg.spec xs[i] (fun _ => Inv (i + 1)) eposts)
      (fun mode' s hinv => by
        rcases hinv with ⟨rfl, hns, hdone⟩
        exact ⟨by cases mode' with
          | sound _ => trivial | complete _ _ => exact ⟨trivial, hpre i hi, trivial⟩
          | causal _ => exact LawfulShape.all_wfBelow_mono hns (hpre i hi),
          fun s' hss' hstep => ⟨rfl, Nat.le_trans hns hss', by cases mode' with
            | sound _ | complete _ _ =>
                intro j hj hjm; by_cases hji : j < i
                · exact hdone j hji hjm
                · have : j = i := by omega
                  subst this; exact hstep
            | causal _ => trivial⟩⟩)))
    (fun mode' s hinv => by
      rcases hinv with ⟨rfl, hns, hdone⟩
      exact hcont s hns (by cases mode' <;> first | exact fun j hj => hdone j hj hj | trivial))
  exact hloop.le_wp mode n ⟨rfl, Nat.le_refl n, by cases mode <;> simp⟩

/-! ## Single-Field Nova NIFS Verifier Gadgets -/

def novaFoldPointsValid {k : Nat} (inp : NovaFoldInput k F) : Prop :=
  IsBool inp.running.commW.isInf ∧ IsBool inp.running.commE.isInf ∧
  IsBool inp.fresh.commW.isInf ∧ IsBool inp.commT.isInf

def novaFoldChallengeValid {k : Nat} (inp : NovaFoldInput k F) : Prop :=
  (∀ i (hi : i < k), IsBool inp.rBits[i]) ∧ inp.r = ((bitsToNat inp.rBits : Nat) : F)

def novaFoldSpec {k : Nat} : Spec F H (NovaFoldInput k) RelaxedR1CSInstance where
  pre inp := novaFoldPointsValid inp ∧ novaFoldChallengeValid inp
  post inp out := out = novaFold inp

theorem novaFoldWith_relocVerified {k : Nat} {scalarMul' add'}
    (hsm : (scalarMulBitsSpec (F := F) (H := H) (k := k)).RelocVerified scalarMul')
    (hadd : (pointAddSpec (F := F) (H := H)).RelocVerified add') :
    (novaFoldSpec (F := F) (H := H) (k := k)).RelocVerified (novaFoldWith (k := k) scalarMul' add') := by
  apply cwp_to_relocVerified; intro inp; unfold novaFoldWith novaFoldSpec
  have hsmS := hsm.spec; have haddS := hadd.spec
  vcgen [hsmS, haddS]
  all_goals clear hsmS haddS; split_cmode
  all_goals
    dsimp only [novaFoldPointsValid, novaFoldChallengeValid, scalarMulBitsSpec, pointAddSpec, novaFold] at *
    grind [isInf_bool_scalarMulBits, Lin.wfBelow_mono, RelaxedR1CSInstance.ext]

theorem novaFoldGadget_relocVerified {k : Nat} :
    (novaFoldSpec (F := F) (H := H) (k := k)).RelocVerified (novaFoldGadget (F := F) (H := H) (k := k)) :=
  novaFoldWith_relocVerified scalarMulBitsGadget_relocVerified pointAddGadget_relocVerified

def novaFoldStrictSpec {k : Nat} : Spec F H (NovaFoldInput k) RelaxedR1CSInstance where
  pre inp := novaFoldPointsValid inp
  advice _ inp := novaFoldChallengeValid inp
  post inp out := novaFoldChallengeValid inp ∧ out = novaFold inp

theorem novaFoldStrictWith_relocVerified {k : Nat} {scalarMul' add'}
    (hsm : (scalarMulBitsSpec (F := F) (H := H) (k := k)).RelocVerified scalarMul')
    (hadd : (pointAddSpec (F := F) (H := H)).RelocVerified add') :
    (novaFoldStrictSpec (F := F) (H := H) (k := k)).RelocVerified (novaFoldStrictWith (k := k) scalarMul' add') := by
  apply cwp_to_relocVerified; intro inp; unfold novaFoldStrictWith novaFoldStrictSpec
  have hfold := (novaFoldWith_relocVerified hsm hadd).spec
  vcgen [hfold]
  all_goals clear hfold; split_cmode
  all_goals try dsimp only [novaFoldSpec, novaFoldPointsValid, novaFoldChallengeValid] at *
  all_goals try grind [Lin.wfBelow_mono]
  all_goals try
    have hfin : ∀ i : Fin k, IsBool (inp.rBits[i].eval ‹Env F›) := ‹_›
    have hf : ∀ i (hi : i < k), IsBool (inp.rBits.map (Lin.eval ‹Env F›))[i] := fun i hi => by simpa using hfin ⟨i, hi⟩
    have := fromBitsLin_eval ‹Env F› inp.rBits hfin
    grind
  let m : Nat := ‹Nat›
  have hb : ∀ i (hi : i < k), inp.rBits[i].wfBelow true m := by grind
  exact ⟨by simpa [Lin.wfBelow] using (fromBitsLin_wfBelow (b := true) hb).1, by grind⟩

theorem novaFoldStrictGadget_relocVerified {k : Nat} :
    (novaFoldStrictSpec (F := F) (H := H) (k := k)).RelocVerified (novaFoldStrictGadget (F := F) (H := H) (k := k)) :=
  novaFoldStrictWith_relocVerified scalarMulBitsGadget_relocVerified pointAddGadget_relocVerified

def novaNIFSChallengeSpec {rate : Nat} (hr : 0 < rate)
    (nativePerm : Vector F (rate + 1) → Vector F (rate + 1)) : Spec F H NovaNIFSInput Single where
  pre _ := True
  post inp out := out = novaNIFSChallengeWith hr nativePerm inp

theorem novaNIFSChallengeGadgetWith_relocVerified {rate : Nat} (hr : 0 < rate) {nativePerm perm'}
    (hperm : (Transcript.permSpec (F := F) (H := H) nativePerm).RelocVerified perm') :
    (novaNIFSChallengeSpec (F := F) (H := H) hr nativePerm).RelocVerified (novaNIFSChallengeGadgetWith hr perm') := by
  apply cwp_to_relocVerified; intro inp; unfold novaNIFSChallengeGadgetWith novaNIFSChallengeSpec
  have hFld (st : TranscriptState rate (Lin F)) (x : Lin F) p e : Std.WP.Triple (Transcript.absorbFieldGadgetWith hr perm' st x) _ p e :=
    (Transcript.absorbFieldGadgetWith_relocVerified hr hperm).spec (st, x) p e
  have hPt (st : TranscriptState rate (Lin F)) (pt : CurvePoint (Lin F)) p e : Std.WP.Triple (Transcript.absorbPointGadgetWith hr perm' st pt) _ p e :=
    (Transcript.absorbPointGadgetWith_relocVerified hr hperm).spec (st, pt) p e
  have hSq := (Transcript.squeezeFieldGadgetWith_relocVerified hr hperm).spec
  have hr0 : (Transcript.initPatternLin (F := F) (rate := rate) DomainTag.novaNIFSIOPattern
      DomainTag.novaNIFSDomainSep).remaining = DomainTag.IOPattern.mkAbsorb 16 (DomainTag.IOPattern.mkSqueeze 1 []) := rfl
  vcgen [hFld, hPt, hSq]
  all_goals clear hFld hPt hSq; split_cmode
  all_goals first
    | trivial | (rename_i hsq; exact hsq.1)
    | (try dsimp only [Transcript.absorbFieldSpec, Transcript.absorbPointSpec, Transcript.squeezeFieldSpec] at *
       grind (ematch := 35) (gen := 40) [Option.isSome_some, novaNIFSChallengeWith])

def novaNIFSPointsValid (inp : NovaNIFSInput F) : Prop :=
  IsBool inp.running.commW.isInf ∧ IsBool inp.running.commE.isInf ∧
  IsBool inp.fresh.commW.isInf ∧ IsBool inp.commT.isInf

def novaNIFSVerifySpec {rate : Nat} (hr : 0 < rate)
    (nativePerm : Vector F (rate + 1) → Vector F (rate + 1)) (challBits : Nat) :
    Spec F H NovaNIFSInput RelaxedR1CSInstance where
  pre inp := novaNIFSPointsValid inp
  post inp out := out = novaNIFSVerifyWith hr nativePerm challBits inp

theorem novaNIFSVerifyGadgetWith_relocVerified {rate : Nat} (hr : 0 < rate)
    (fullBits challBits : Nat) (hle : challBits ≤ fullBits) {nativePerm perm' toBitsStrict' scalarMul' add'}
    (hperm : (Transcript.permSpec (F := F) (H := H) nativePerm).RelocVerified perm')
    (hbits : (toBitsStrictModulusSpec (F := F) (H := H) fullBits).RelocVerified (Out := Vec fullBits) toBitsStrict')
    (hsm : (scalarMulBitsSpec (F := F) (H := H) (k := challBits)).RelocVerified scalarMul')
    (hadd : (pointAddSpec (F := F) (H := H)).RelocVerified add') :
    (novaNIFSVerifySpec (F := F) (H := H) hr nativePerm challBits).RelocVerified
      (novaNIFSVerifyGadgetWith hr fullBits challBits hle perm' toBitsStrict' scalarMul' add') := by
  apply cwp_to_relocVerified; intro inp; unfold novaNIFSVerifyGadgetWith novaNIFSVerifySpec
  have hCh := (novaNIFSChallengeGadgetWith_relocVerified hr hperm).spec
  have hBitsS := hbits.spec; have hFold := (novaFoldWith_relocVerified hsm hadd).spec
  vcgen [hCh, hBitsS, hFold]
  all_goals clear hCh hBitsS hFold; split_cmode
  all_goals try dsimp only [toBitsStrictModulusSpec]
  all_goals try dsimp only [novaNIFSChallengeSpec, novaFoldSpec, novaFoldPointsValid,
    novaFoldChallengeValid, novaNIFSPointsValid, novaNIFSVerifyWith, materializeSpec] at *
  all_goals try grind [Lin.wfBelow_mono]
  all_goals try (apply fromBitsLin_wfBelow; intro i hi; grind [Lin.wfBelow_mono])
  all_goals
    have hBits : (toBitsStrictModulusSpec (F := F) (H := H) fullBits).post (rFull.eval ‹Env F›) (rAllBits.map (Lin.eval ‹Env F›)) := ‹_›
    have hP := prefixBits_props (H := H) hle ‹Env F› hBits
    grind [FieldModel.primeField_toNat]

theorem novaNIFSVerifyCompact_relocVerified {rate : Nat} (hr : 0 < rate)
    (params : PoseidonParams F (rate + 1)) (fullBits challBits : Nat) (hle : challBits ≤ fullBits)
    (hmod : FieldModel.modulus F ≤ 2 ^ fullBits) :
    (novaNIFSVerifySpec (F := F) (H := H) hr (poseidonPerm params) challBits).RelocVerified
      (novaNIFSVerifyCompact (F := F) (H := H) hr params fullBits challBits hle) :=
  novaNIFSVerifyGadgetWith_relocVerified hr fullBits challBits hle
    (poseidonPermCompactGadget_relocVerified params) (toBitsCanonical_relocVerified fullBits hmod)
    scalarMulBitsGadget_relocVerified pointAddGadget_relocVerified

def novaNIFSVerifyCheckedSpec {rate : Nat} (hr : 0 < rate)
    (nativePerm : Vector F (rate + 1) → Vector F (rate + 1)) (b : F) (challBits : Nat) :
    Spec F H NovaNIFSInput RelaxedR1CSInstance where
  pre inp := onCurve b inp.running.commW ∧ onCurve b inp.running.commE
  advice _ inp := onCurve b inp.fresh.commW ∧ onCurve b inp.commT
  post inp out := (onCurve b inp.fresh.commW ∧ onCurve b inp.commT) ∧
    out = novaNIFSVerifyWith hr nativePerm challBits inp ∧ onCurve b out.commW ∧ onCurve b out.commE

theorem novaNIFSVerifyCheckedWith_relocVerified {rate : Nat} (hr : 0 < rate) (b : F)
    (fullBits challBits : Nat) (hle : challBits ≤ fullBits)
    {nativePerm assertOnCurve' perm' toBitsStrict' scalarMul' add'}
    (hoc : (assertOnCurveSpec (F := F) (H := H) b).RelocVerified assertOnCurve')
    (hperm : (Transcript.permSpec (F := F) (H := H) nativePerm).RelocVerified perm')
    (hbits : (toBitsStrictModulusSpec (F := F) (H := H) fullBits).RelocVerified (Out := Vec fullBits) toBitsStrict')
    (hsm : (scalarMulBitsSpec (F := F) (H := H) (k := challBits)).RelocVerified scalarMul')
    (hadd : (pointAddSpec (F := F) (H := H)).RelocVerified add') :
    (novaNIFSVerifyCheckedSpec (F := F) (H := H) hr nativePerm b challBits).RelocVerified
      (novaNIFSVerifyCheckedWith hr fullBits challBits hle assertOnCurve' perm' toBitsStrict' scalarMul' add') := by
  apply cwp_to_relocVerified; intro inp; unfold novaNIFSVerifyCheckedWith novaNIFSVerifyCheckedSpec
  have hocS := hoc.spec
  have hVer := (novaNIFSVerifyGadgetWith_relocVerified hr fullBits challBits hle hperm hbits hsm hadd).spec
  vcgen [hocS, hVer]
  all_goals clear hocS hVer; split_cmode
  all_goals dsimp only [assertOnCurveSpec, novaNIFSVerifySpec, novaNIFSPointsValid] at *
  all_goals try grind [onCurve, Lin.wfBelow_mono]
  all_goals
    have hoc' := onCurve_novaNIFSVerifyWith (b := b) hr nativePerm challBits
      (inp := evalShape (In := NovaNIFSInput) ‹Env F› inp) (by dsimp only [evalShape, Shape.map, novaNIFSOnCurve]; grind)
    dsimp only [evalShape, Shape.map] at hoc'; grind

theorem novaNIFSVerifyCheckedCompact_relocVerified {rate : Nat} (hr : 0 < rate)
    (params : PoseidonParams F (rate + 1)) (b : F) (fullBits challBits : Nat)
    (hle : challBits ≤ fullBits) (hmod : FieldModel.modulus F ≤ 2 ^ fullBits) :
    (novaNIFSVerifyCheckedSpec (F := F) (H := H) hr (poseidonPerm params) b challBits).RelocVerified
      (novaNIFSVerifyCheckedCompact (F := F) (H := H) hr params b fullBits challBits hle) :=
  novaNIFSVerifyCheckedWith_relocVerified hr b fullBits challBits hle
    (assertOnCurve_relocVerified b) (poseidonPermCompactGadget_relocVerified params)
    (toBitsCanonical_relocVerified fullBits hmod) scalarMulBitsGadget_relocVerified pointAddGadget_relocVerified

/-! ## Cycle-Aware Nova Folding Verifier (D17, AUD-1) -/

def cycleMulAddAdvice (w : Nat) {k : Nat} (mLimbs : Limbs k F) (x₁ r x₂ : Limbs k F) : Prop :=
  (limbsToNat w r * limbsToNat w x₂) / limbsToNat w mLimbs < (2 ^ w) ^ k ∧
  limbsToNat w x₁ + (limbsToNat w r * limbsToNat w x₂) % limbsToNat w mLimbs < 2 * limbsToNat w mLimbs

def cycleFoldXSpec {arity k : Nat} (w : Nat) (mLimbs : Limbs k F) :
    Spec F H (Triple (VecOf (Limbs k) arity) (Limbs k) (VecOf (Limbs k) arity)) (VecOf (Limbs k) arity) where
  pre inp := (∀ j (hj : j < arity), limbsBounded w inp.1[j]) ∧ limbsBounded w inp.2.1 ∧
    (∀ j (hj : j < arity), limbsBounded w inp.2.2[j])
  advice _ inp := ∀ j (hj : j < arity), cycleMulAddAdvice w mLimbs inp.1[j] inp.2.1 inp.2.2[j]
  post inp out := out = Vector.ofFn fun j : Fin arity =>
    natToLimbs k w ((limbsToNat w inp.1[j] + limbsToNat w inp.2.1 * limbsToNat w inp.2.2[j]) % limbsToNat w mLimbs)

theorem cycleFoldXWith_relocVerified {arity k w : Nat} {mLimbs : Limbs k F} {mulAddMod'}
    (hmul : (limbsMulAddModSpec (F := F) (H := H) w mLimbs).RelocVerified mulAddMod') :
    (cycleFoldXSpec (F := F) (H := H) (arity := arity) w mLimbs).RelocVerified (cycleFoldXWith (arity := arity) mulAddMod') := by
  apply cwp_to_relocVerified; intro inp; unfold cycleFoldXWith cycleFoldXSpec
  refine Std.WP.Triple.intro (Std.WP.Triple.entails_wp_of_pre (scope_spec _ _ _ _) fun mode n hpre => ?_)
  let xs : Vector (Triple (Limbs k) (Limbs k) (Limbs k) (Lin F)) arity := Vector.ofFn fun j : Fin arity => (inp.1[j], (inp.2.1, inp.2.2[j]))
  let elem (env : Env F) (j : Nat) (hj : j < arity) : Limbs k F :=
    natToLimbs k w ((limbsToNat w (evalShape env inp.1[j]) +
      limbsToNat w (evalShape env inp.2.1) * limbsToNat w (evalShape env inp.2.2[j])) % limbsToNat w mLimbs)
  let Inv : Nat → List (Limbs k (Lin F)) → CMode F H → Nat → Prop := fun idx acc mode' m =>
    mode' = mode ∧ n ≤ m ∧ acc.length = idx ∧ match mode with
    | .sound env | .complete _ env => ∀ (j : Nat) (hj : j < acc.length) (hja : j < arity), evalShape env acc[j] = elem env j hja
    | .causal noPub => ∀ (j : Nat) (hj : j < acc.length), AllWires.all (Lin.wfBelow noPub m) acc[j]
  have hmap := mapVec_spec xs mulAddMod' Inv
    (fun ys mode' m => match mode' with
      | .sound env | .complete _ env => evalShape (In := VecOf (Limbs k) arity) env ys = Vector.ofFn fun j : Fin arity => elem env j.1 j.2
      | .causal noPub => AllWires.all (T := VecOf (Limbs k) arity) (Lin.wfBelow noPub m) ys) ()
    (fun i hi acc hlen => Std.WP.Triple.intro (Std.WP.Triple.entails_wp_of_pre
      (hmul.spec xs[i] (fun y => Inv (i + 1) (acc ++ [y])) ()) (fun mode' m hinv => by
      rcases hinv with ⟨rfl, hnm, haccLen, hprev⟩
      exact ⟨by cases mode' with
        | sound _ => simp only [evalShape_both, evalShape_vecOf, Vector.getElem_map] at hpre
                     simpa [xs, limbsMulAddModSpec, evalShape_both, evalShape_limbs] using ⟨hpre.1 i hi, hpre.2.1, hpre.2.2 i hi⟩
        | complete _ _ => simp only [evalShape_both, evalShape_vecOf, Vector.getElem_map] at hpre
                          simpa [xs, limbsMulAddModSpec, cycleMulAddAdvice, evalShape_both, evalShape_limbs] using
                            ⟨⟨hpre.1.1 i hi, hpre.1.2.1, hpre.1.2.2 i hi⟩, hpre.2 i hi⟩
        | causal _ =>
            have hinp := LawfulShape.all_wfBelow_mono (S := Triple (VecOf (Limbs k) arity) (Limbs k) (VecOf (Limbs k) arity)) hnm hpre
            simpa [xs, allWires_both] using ⟨hinp.1 i hi, hinp.2.1, hinp.2.2 i hi⟩,
       fun y m' hmm' hy => ⟨rfl, Nat.le_trans hnm hmm', by simp [haccLen], by cases mode' with
        | sound env | complete _ env =>
            intro j hj hja; by_cases hji : j < acc.length
            · rw [List.getElem_append_left hji]; exact hprev j hji hja
            · have : j = i := by simp at hj; omega
              subst this; rw [List.getElem_append_right (by omega)]
              simp only [haccLen, Nat.sub_self, List.getElem_cons_zero]
              simpa [xs, limbsMulAddModSpec, evalShape_both, elem] using (limbs_eq_natToLimbs hy.1).trans (congrArg (natToLimbs k w) hy.2)
        | causal _ =>
            intro j hj; by_cases hji : j < acc.length
            · rw [List.getElem_append_left hji]; exact LawfulShape.all_wfBelow_mono hmm' (hprev j hji)
            · have hjeq : j = acc.length := by simp at hj; omega
              rw [List.getElem_append_right (by omega)]; simpa [hjeq] using hy⟩⟩)))
    (fun ys mode' m hinv => by
      rcases hinv with ⟨rfl, _, _, hdone⟩
      cases mode' with
      | sound env | complete _ env =>
          ext j hj; have h := hdone j (by simpa using hj) hj
          simpa [evalShape_vecOf, Vector.getElem_map, Vector.getElem_toList] using h
      | causal _ => intro j hj; have h := hdone j (by simpa using hj); simpa [Vector.getElem_toList] using h)
  have hwp := hmap.le_wp mode n ⟨rfl, Nat.le_refl n, rfl, by cases mode <;> simp⟩
  rw [wp_circuit_eq] at hwp ⊢
  exact cwp_monotone _ (fun ys mode' m hys => by cases mode' with
    | sound _ | complete _ _ => simpa [evalShape_both, evalShape_vecOf, Vector.getElem_map, elem] using hys
    | causal _ => exact hys) mode n hwp

def cycleNovaFoldSpec {arity k chBits : Nat} (w : Nat) (mLimbs : Limbs k F) :
    Spec F H (CycleNovaFoldInput arity k chBits) (CycleRelaxedR1CSInstance arity k) where
  pre inp := cycleNovaFoldPointsValid inp ∧ cycleNovaFoldChallengeValid inp ∧ limbsBounded w inp.rLimbs ∧
    ∀ j (hj : j < arity), limbsBounded w inp.running.x[j] ∧ limbsBounded w inp.fresh.x[j]
  advice _ inp := ∀ j (hj : j < arity), cycleMulAddAdvice w mLimbs inp.running.x[j] inp.rLimbs inp.fresh.x[j]
  post inp out := out = cycleNovaFold w mLimbs inp ∧
    (cycleNovaFoldNoWrap w mLimbs inp →
      FieldModel.toNat out.u = FieldModel.toNat inp.running.u + FieldModel.toNat inp.r ∧
      FieldModel.toNat inp.r < 2 ^ chBits ∧ FieldModel.toNat out.u < limbsToNat w mLimbs)

private def scalarMulSpecPred (P : CurvePoint F → Prop) {k : Nat} : Spec F H (ScalarMulInput k) CurvePoint where
  pre inp := P inp.point ∧ ∀ i (hi : i < k), IsBool inp.bits[i]
  post inp out := out = scalarMulBits inp.point inp.bits

private def cycleNovaFoldSpecPred (P : CurvePoint F → Prop) {arity k chBits : Nat} (w : Nat) (mLimbs : Limbs k F) :
    Spec F H (CycleNovaFoldInput arity k chBits) (CycleRelaxedR1CSInstance arity k) :=
  { cycleNovaFoldSpec w mLimbs with
    pre inp := cycleNovaFoldPointsValid inp ∧ P inp.fresh.commW ∧ P inp.commT ∧
      cycleNovaFoldChallengeValid inp ∧ limbsBounded w inp.rLimbs ∧
      ∀ j (hj : j < arity), limbsBounded w inp.running.x[j] ∧ limbsBounded w inp.fresh.x[j] }

private theorem cycleNovaFoldWith_relocVerified_pred {P : CurvePoint F → Prop} {arity k chBits w : Nat}
    {mLimbs : Limbs k F} {scalarMul' add' mulAddMod'}
    (hsm : (scalarMulSpecPred (F := F) (H := H) P (k := chBits)).RelocVerified scalarMul')
    (hadd : (pointAddSpec (F := F) (H := H)).RelocVerified add')
    (hmul : (limbsMulAddModSpec (F := F) (H := H) w mLimbs).RelocVerified mulAddMod') :
    (cycleNovaFoldSpecPred (F := F) (H := H) P (arity := arity) (chBits := chBits) w mLimbs).RelocVerified
      (cycleNovaFoldWith (arity := arity) scalarMul' add' mulAddMod') := by
  apply cwp_to_relocVerified; intro inp; unfold cycleNovaFoldWith cycleNovaFoldSpecPred cycleNovaFoldSpec
  have hsmS := hsm.spec; have haddS := hadd.spec
  have hfoldX := (cycleFoldXWith_relocVerified (arity := arity) hmul).spec
  vcgen [hsmS, haddS, hfoldX]
  all_goals clear hsmS haddS hfoldX; split_cmode
  all_goals dsimp only [cycleNovaFoldPointsValid, cycleNovaFoldChallengeValid, scalarMulSpecPred, pointAddSpec, cycleFoldXSpec] at *
  all_goals try grind [isInf_bool_scalarMulBits, Lin.wfBelow_mono]
  all_goals
    have hchal : cycleNovaFoldChallengeValid (evalShape (In := CycleNovaFoldInput arity k chBits) ‹Env F› inp) := by
      dsimp only [evalShape, Shape.map, cycleNovaFoldChallengeValid]; grind
    have hnw := cycleNovaFold_u_noWrap w mLimbs hchal
    refine ⟨by apply CycleRelaxedR1CSInstance.ext <;> grind [cycleNovaFold],
      fun h => by simpa [cycleNovaFold, cycleNovaFoldNoWrap] using hnw (by simpa [cycleNovaFoldNoWrap] using h)⟩

theorem cycleNovaFoldWith_relocVerified {arity k chBits w : Nat} {mLimbs : Limbs k F} {scalarMul' add' mulAddMod'}
    (hsm : (scalarMulBitsSpec (F := F) (H := H) (k := chBits)).RelocVerified scalarMul')
    (hadd : (pointAddSpec (F := F) (H := H)).RelocVerified add')
    (hmul : (limbsMulAddModSpec (F := F) (H := H) w mLimbs).RelocVerified mulAddMod') :
    (cycleNovaFoldSpec (F := F) (H := H) (arity := arity) (chBits := chBits) w mLimbs).RelocVerified
      (cycleNovaFoldWith (arity := arity) scalarMul' add' mulAddMod') :=
  (cycleNovaFoldWith_relocVerified_pred (P := fun p => IsBool p.isInf) hsm hadd hmul).weaken
    (fun _ h => ⟨h.1, h.1.2.2.1, h.1.2.2.2, h.2⟩) (fun _ _ _ ha => ha) (fun _ _ _ hp => hp)

def cycleNovaNIFSChallengeSpec {arity k rate : Nat} (hr : 0 < rate)
    (nativePerm : Vector F (rate + 1) → Vector F (rate + 1)) : Spec F H (CycleNovaNIFSInput arity k) Single where
  pre _ := True
  post inp out := out = cycleNovaNIFSChallengeWith hr nativePerm inp

theorem cycleNovaNIFSChallengeGadgetWith_relocVerified {arity k rate : Nat} (hr : 0 < rate) {nativePerm perm'}
    (hperm : (Transcript.permSpec (F := F) (H := H) nativePerm).RelocVerified perm') :
    (cycleNovaNIFSChallengeSpec (F := F) (H := H) (arity := arity) (k := k) hr nativePerm).RelocVerified
      (cycleNovaNIFSChallengeGadgetWith (arity := arity) (k := k) hr perm') := by
  apply cwp_to_relocVerified; intro inp; unfold cycleNovaNIFSChallengeGadgetWith cycleNovaNIFSChallengeSpec
  have hFld (st : TranscriptState rate (Lin F)) (x : Lin F) p e : Std.WP.Triple (Transcript.absorbFieldGadgetWith hr perm' st x) _ p e :=
    (Transcript.absorbFieldGadgetWith_relocVerified hr hperm).spec (st, x) p e
  have hPt (st : TranscriptState rate (Lin F)) (pt : CurvePoint (Lin F)) p e : Std.WP.Triple (Transcript.absorbPointGadgetWith hr perm' st pt) _ p e :=
    (Transcript.absorbPointGadgetWith_relocVerified hr hperm).spec (st, pt) p e
  have hFlds (st : TranscriptState rate (Lin F)) (xs : List (Lin F)) p e : Std.WP.Triple (Transcript.absorbFieldsGadgetWith hr perm' st xs) _ p e :=
    (Transcript.absorbFieldsGadgetWith_relocVerified hr hperm).spec (st, xs) p e
  have hSq := (Transcript.squeezeFieldGadgetWith_relocVerified hr hperm).spec
  have hr0 : (Transcript.initPatternLin (F := F) (rate := rate)
      (DomainTag.novaCycleNIFSIOPattern (14 + 2 * arity * k)) DomainTag.novaCycleNIFSDomainSep).remaining =
      DomainTag.IOPattern.mkAbsorb (14 + 2 * arity * k) (DomainTag.IOPattern.mkSqueeze 1 []) := by
    change DomainTag.IOPattern.normalize [.absorb (14 + 2 * arity * k), .squeeze 1] =
      DomainTag.IOPattern.mkAbsorb (14 + 2 * arity * k) [.squeeze 1]
    rw [DomainTag.IOPattern.normalize_absorb_squeeze (by omega) (by omega)]; simp [DomainTag.IOPattern.mkAbsorb]
  vcgen [hFld, hPt, hFlds, hSq]
  all_goals clear hFld hPt hFlds hSq; split_cmode
  all_goals first
    | trivial | (rename_i hsq; exact hsq.1)
    | (try dsimp only [Transcript.absorbFieldSpec, Transcript.absorbPointSpec,
        Transcript.absorbFieldsSpec, Transcript.squeezeFieldSpec] at *
       grind (ematch := 40) (gen := 45) [Option.isSome_some, cycleNovaNIFSChallengeWith, List.length_map, mem_limbsVecFlat_exists])

def cycleNovaNIFSPointsValid {arity k : Nat} (inp : CycleNovaNIFSInput arity k F) : Prop :=
  IsBool inp.running.commW.isInf ∧ IsBool inp.running.commE.isInf ∧
  IsBool inp.fresh.commW.isInf ∧ IsBool inp.commT.isInf

def cycleNovaNIFSVerifySpec {arity k rate : Nat} (hr : 0 < rate)
    (nativePerm : Vector F (rate + 1) → Vector F (rate + 1)) (w : Nat) (mLimbs : Limbs k F)
    (challBits : Nat) : Spec F H (CycleNovaNIFSInput arity k) (CycleRelaxedR1CSInstance arity k) where
  pre inp := cycleNovaNIFSPointsValid inp ∧
    ∀ j (hj : j < arity), limbsBounded w inp.running.x[j] ∧ limbsBounded w inp.fresh.x[j]
  advice _ inp := ∀ j (hj : j < arity), limbsToNat w inp.running.x[j] < limbsToNat w mLimbs
  post inp out :=
    out = cycleNovaNIFSVerifyWith hr nativePerm w mLimbs challBits inp ∧
    (∀ j (hj : j < arity), limbsBounded w out.x[j] ∧ limbsToNat w out.x[j] < limbsToNat w mLimbs) ∧
    (FieldModel.toNat inp.running.u + 2 ^ challBits < FieldModel.modulus F ∧
      FieldModel.toNat inp.running.u + 2 ^ challBits < limbsToNat w mLimbs →
        FieldModel.toNat out.u = FieldModel.toNat inp.running.u +
            FieldModel.toNat (cycleNovaNIFSChallengeWith hr nativePerm inp) % 2 ^ challBits ∧
        FieldModel.toNat out.u < limbsToNat w mLimbs)

private def cycleNovaNIFSVerifySpecPred (P : CurvePoint F → Prop) {arity k rate : Nat} (hr : 0 < rate)
    (nativePerm : Vector F (rate + 1) → Vector F (rate + 1)) (w : Nat) (mLimbs : Limbs k F)
    (challBits : Nat) : Spec F H (CycleNovaNIFSInput arity k) (CycleRelaxedR1CSInstance arity k) :=
  { cycleNovaNIFSVerifySpec hr nativePerm w mLimbs challBits with
    pre inp := cycleNovaNIFSPointsValid inp ∧ P inp.fresh.commW ∧ P inp.commT ∧
      ∀ j (hj : j < arity), limbsBounded w inp.running.x[j] ∧ limbsBounded w inp.fresh.x[j] }

private theorem cycleNovaNIFSVerifyGadgetWith_relocVerified_pred {P : CurvePoint F → Prop}
    {arity k rate : Nat} (hr : 0 < rate) (w : Nat) (mLimbs : Limbs k F) (fullBits challBits : Nat)
    (hle : challBits ≤ fullBits) (hw : 2 ^ w ≤ FieldModel.modulus F) (hmBd : limbsBounded w mLimbs)
    (hch : challBits ≤ k * w) (hchm : 2 ^ challBits ≤ limbsToNat w mLimbs)
    {nativePerm perm' toBitsStrict' limbsOfBits' scalarMul' add' mulAddMod'}
    (hperm : (Transcript.permSpec (F := F) (H := H) nativePerm).RelocVerified perm')
    (hbits : (toBitsStrictModulusSpec (F := F) (H := H) fullBits).RelocVerified (Out := Vec fullBits) toBitsStrict')
    (hlimbs : (limbsOfBitsSpec (F := F) (H := H) k w).RelocVerified limbsOfBits')
    (hsm : (scalarMulSpecPred (F := F) (H := H) P (k := challBits)).RelocVerified scalarMul')
    (hadd : (pointAddSpec (F := F) (H := H)).RelocVerified add')
    (hmul : (limbsMulAddModSpec (F := F) (H := H) w mLimbs).RelocVerified mulAddMod') :
    (cycleNovaNIFSVerifySpecPred (F := F) (H := H) P (arity := arity) hr nativePerm w mLimbs challBits).RelocVerified
      (cycleNovaNIFSVerifyGadgetWith (arity := arity) hr w mLimbs fullBits challBits hle
        perm' toBitsStrict' limbsOfBits' scalarMul' add' mulAddMod') := by
  apply cwp_to_relocVerified; intro inp
  unfold cycleNovaNIFSVerifyGadgetWith cycleNovaNIFSVerifySpecPred cycleNovaNIFSVerifySpec
  have hmPos : 0 < limbsToNat w mLimbs := Nat.lt_of_lt_of_le (Nat.two_pow_pos _) hchm
  have hguard : (challBits ≤ k * w && 2 ^ challBits ≤ limbsToNat w mLimbs &&
      2 ^ w ≤ PrimeField.modulus F && limbsBoundedBool w mLimbs) = true := by
    simp [hch, hchm, hw, limbsBoundedBool_eq_true.mpr hmBd]
  have hCh := (cycleNovaNIFSChallengeGadgetWith_relocVerified (arity := arity) (k := k) hr hperm).spec
  have hBitsS := hbits.spec; have hLimbsS := hlimbs.spec
  have hFold := (cycleNovaFoldWith_relocVerified_pred (P := P) (arity := arity) hsm hadd hmul).spec
  vcgen [hCh, hBitsS, hLimbsS, hFold]
  all_goals clear hCh hBitsS hLimbsS hFold; split_cmode
  all_goals try dsimp only [toBitsStrictModulusSpec]
  all_goals dsimp only [cycleNovaNIFSChallengeSpec, materializeSpec, limbsOfBitsSpec, cycleNovaFoldSpecPred,
    cycleNovaFoldSpec, cycleNovaFoldPointsValid, cycleNovaFoldChallengeValid, cycleNovaNIFSPointsValid] at *
  all_goals try exact hguard
  all_goals try grind [Lin.wfBelow_mono]
  all_goals try (apply fromBitsLin_wfBelow; intro i hi; grind [Lin.wfBelow_mono])
  all_goals
    have hBits : (toBitsStrictModulusSpec (F := F) (H := H) fullBits).post (rFull.eval ‹Env F›) (rAllBits.map (Lin.eval ‹Env F›)) := ‹_›
    have hP := prefixBits_props (H := H) hle ‹Env F› hBits
    try (have hpb := zeroPadBits_isBool (n := k * w) ‹Env F› hP.1; first | exact hpb | exact ⟨hpb, trivial⟩)
  all_goals have hpad := zeroPadBits_bitsToNat hch ‹Env F› rBits; try grind
  case vc6.complete =>
    rename_i hpre _ hChEq _ hMat hLimbs
    refine ⟨by grind, fun j hj => ?_⟩
    have hrlt : limbsToNat w (evalShape (In := Limbs k) ‹Env F› rLimbs) < limbsToNat w mLimbs := by
      rw [evalShape_limbs, hLimbs.2.1, hpad, hP.2.2.2]; exact Nat.lt_of_lt_of_le (Nat.mod_lt _ (Nat.two_pow_pos _)) hchm
    simpa [cycleMulAddAdvice, limbsMulAddModSpec, evalShape_limbs] using
      limbsMulAddMod_advice_of_lt (H := H) ‹H› hmPos (by simpa [Vector.getElem_map] using hpre.2 j hj) hrlt
        (by simpa [Vector.getElem_map] using (hpre.1.2.2.2 j hj).2)
  case vc7.sound | vc7.complete =>
    rename_i _ _ hChEq _ hMat hLimbs hOut
    have hCan := cycleNovaNIFSVerifyWith_x_canonical hr nativePerm w mLimbs challBits hw hmBd hmPos (evalShape (In := CycleNovaNIFSInput arity k) ‹Env F› inp)
    have hNW := cycleNovaNIFSVerifyWith_u_noWrap hr nativePerm w mLimbs challBits (evalShape (In := CycleNovaNIFSInput arity k) ‹Env F› inp)
    rw [hChEq] at hP
    have hOutEq : evalShape (In := CycleRelaxedR1CSInstance arity k) ‹Env F› ‹CycleRelaxedR1CSInstance arity k (Lin F)› =
        cycleNovaNIFSVerifyWith hr nativePerm w mLimbs challBits (evalShape (In := CycleNovaNIFSInput arity k) ‹Env F› inp) := by
      refine hOut.1.trans ?_
      have hrLo : rLo.eval ‹Env F› = ((bitsToNat (rBits.map (Lin.eval ‹Env F›)) : Nat) : F) := hMat.trans hP.2.2.1
      have hrVec : rBits.map (Lin.eval ‹Env F›) = Vector.ofFn fun i : Fin challBits =>
          if (PrimeField.toNat (cycleNovaNIFSChallengeWith hr nativePerm (evalShape (In := CycleNovaNIFSInput arity k) ‹Env F› inp))).testBit i.val then 1 else 0 := hP.2.1
      have hpad' : bitsToNat (Vector.map (fun x => Lin.eval ‹Env F› x) padded) =
          PrimeField.toNat (cycleNovaNIFSChallengeWith hr nativePerm (evalShape (In := CycleNovaNIFSInput arity k) ‹Env F› inp)) % 2 ^ challBits := hpad.trans hP.2.2.2
      simp only [cycleNovaNIFSVerifyWith, evalShape_cycleNovaNIFSInput, evalShape_cycleRelaxedR1CS,
        evalShape_cycleR1CS, evalShape_curvePoint, hrLo, hrVec, hLimbs.2.2, hpad']; rfl
    refine ⟨hOutEq, fun j hj => by simpa only [← hOutEq, evalShape_cycleRelaxedR1CS, evalShape_limbs, Vector.getElem_map] using hCan j hj,
      fun hnw => by
        have huEq : Lin.eval ‹Env F› ‹CycleRelaxedR1CSInstance arity k (Lin F)›.u =
            (cycleNovaNIFSVerifyWith hr nativePerm w mLimbs challBits (evalShape (In := CycleNovaNIFSInput arity k) ‹Env F› inp)).u :=
          congrArg CycleRelaxedR1CSInstance.u hOutEq
        rw [huEq]; exact hNW (by simpa only [evalShape_cycleNovaNIFSInput, evalShape_cycleRelaxedR1CS] using hnw)⟩

theorem cycleNovaNIFSVerifyGadgetWith_relocVerified {arity k rate : Nat} (hr : 0 < rate)
    (w : Nat) (mLimbs : Limbs k F) (fullBits challBits : Nat) (hle : challBits ≤ fullBits)
    (hw : 2 ^ w ≤ FieldModel.modulus F) (hmBd : limbsBounded w mLimbs)
    (hch : challBits ≤ k * w) (hchm : 2 ^ challBits ≤ limbsToNat w mLimbs)
    {nativePerm perm' toBitsStrict' limbsOfBits' scalarMul' add' mulAddMod'}
    (hperm : (Transcript.permSpec (F := F) (H := H) nativePerm).RelocVerified perm')
    (hbits : (toBitsStrictModulusSpec (F := F) (H := H) fullBits).RelocVerified (Out := Vec fullBits) toBitsStrict')
    (hlimbs : (limbsOfBitsSpec (F := F) (H := H) k w).RelocVerified limbsOfBits')
    (hsm : (scalarMulBitsSpec (F := F) (H := H) (k := challBits)).RelocVerified scalarMul')
    (hadd : (pointAddSpec (F := F) (H := H)).RelocVerified add')
    (hmul : (limbsMulAddModSpec (F := F) (H := H) w mLimbs).RelocVerified mulAddMod') :
    (cycleNovaNIFSVerifySpec (F := F) (H := H) (arity := arity) hr nativePerm w mLimbs challBits).RelocVerified
      (cycleNovaNIFSVerifyGadgetWith (arity := arity) hr w mLimbs fullBits challBits hle
        perm' toBitsStrict' limbsOfBits' scalarMul' add' mulAddMod') :=
  (cycleNovaNIFSVerifyGadgetWith_relocVerified_pred (P := fun p => IsBool p.isInf)
    hr w mLimbs fullBits challBits hle hw hmBd hch hchm hperm hbits hlimbs hsm hadd hmul).weaken
    (fun _ h => ⟨h.1, h.1.2.2.1, h.1.2.2.2, h.2⟩) (fun _ _ _ ha => ha) (fun _ _ _ hp => hp)

theorem cycleNovaNIFSVerifyCompact_relocVerified {arity k rate : Nat} (hr : 0 < rate)
    (params : PoseidonParams F (rate + 1)) (w cw : Nat) (mLimbs : Limbs k F)
    (fullBits challBits : Nat) (hle : challBits ≤ fullBits)
    (hw1 : 1 ≤ w) (hcw : k * 2 ^ w ≤ 2 ^ cw) (hmod : 2 ^ (w + cw) ≤ FieldModel.modulus F)
    (hmBd : limbsBounded w mLimbs) (hmPos : 0 < limbsToNat w mLimbs)
    (hAddMod : 2 ^ (w + 1) ≤ FieldModel.modulus F) (hFull : FieldModel.modulus F ≤ 2 ^ fullBits)
    (hch : challBits ≤ k * w) (hchm : 2 ^ challBits ≤ limbsToNat w mLimbs) :
    (cycleNovaNIFSVerifySpec (F := F) (H := H) (arity := arity) hr (poseidonPerm params) w mLimbs challBits).RelocVerified
      (cycleNovaNIFSVerifyCompact (arity := arity) (F := F) (H := H) hr params w cw mLimbs fullBits challBits hle) :=
  have hw : 2 ^ w ≤ FieldModel.modulus F := Nat.le_trans (Nat.pow_le_pow_right (by omega) (Nat.le_succ w)) hAddMod
  cycleNovaNIFSVerifyGadgetWith_relocVerified hr w mLimbs fullBits challBits hle hw hmBd hch hchm
    (poseidonPermCompactGadget_relocVerified params) (toBitsCanonicalFast_relocVerified fullBits hFull)
    (limbsOfBits_relocVerified k w hw) scalarMulBitsGadget_relocVerified pointAddGadget_relocVerified
    (limbsMulAddModFast_relocVerified hw1 hcw hmod hmBd hmPos hAddMod)

def cycleNovaNIFSVerifyCheckedSpec {arity k rate : Nat} (hr : 0 < rate)
    (nativePerm : Vector F (rate + 1) → Vector F (rate + 1)) (b : F) (w : Nat)
    (mLimbs : Limbs k F) (challBits : Nat) :
    Spec F H (CycleNovaNIFSInput arity k) (CycleRelaxedR1CSInstance arity k) where
  pre inp := onCurve b inp.running.commW ∧ onCurve b inp.running.commE ∧
    ∀ j (hj : j < arity), limbsBounded w inp.running.x[j]
  advice _ inp := (onCurve b inp.fresh.commW ∧ onCurve b inp.commT) ∧
    (∀ j (hj : j < arity), limbsBounded w inp.fresh.x[j] ∧ limbsToNat w inp.fresh.x[j] < limbsToNat w mLimbs) ∧
    (∀ j (hj : j < arity), limbsToNat w inp.running.x[j] < limbsToNat w mLimbs)
  post inp out := (onCurve b inp.fresh.commW ∧ onCurve b inp.commT) ∧
    (∀ j (hj : j < arity), limbsBounded w inp.fresh.x[j] ∧ limbsToNat w inp.fresh.x[j] < limbsToNat w mLimbs) ∧
    out = cycleNovaNIFSVerifyWith hr nativePerm w mLimbs challBits inp ∧
    onCurve b out.commW ∧ onCurve b out.commE ∧
    (∀ j (hj : j < arity), limbsBounded w out.x[j] ∧ limbsToNat w out.x[j] < limbsToNat w mLimbs) ∧
    (FieldModel.toNat inp.running.u + 2 ^ challBits < FieldModel.modulus F ∧
      FieldModel.toNat inp.running.u + 2 ^ challBits < limbsToNat w mLimbs →
        FieldModel.toNat out.u = FieldModel.toNat inp.running.u +
            FieldModel.toNat (cycleNovaNIFSChallengeWith hr nativePerm inp) % 2 ^ challBits ∧
        FieldModel.toNat out.u < limbsToNat w mLimbs)

private theorem cycleNovaNIFSVerifyCheckedWith_relocVerified_pred {P : CurvePoint F → Prop}
    {arity k rate : Nat} (hr : 0 < rate) (b : F) (hP : ∀ p, onCurve b p → P p) (w : Nat)
    (mLimbs : Limbs k F) (fullBits challBits : Nat) (hle : challBits ≤ fullBits)
    (hw : 2 ^ w ≤ FieldModel.modulus F) (hmBd : limbsBounded w mLimbs)
    (hch : challBits ≤ k * w) (hchm : 2 ^ challBits ≤ limbsToNat w mLimbs)
    {nativePerm assertOnCurve' assertCanon' perm' toBitsStrict' limbsOfBits' scalarMul' add' mulAddMod'}
    (hoc : (assertOnCurveSpec (F := F) (H := H) b).RelocVerified assertOnCurve')
    (hcanon : (assertLimbsCanonicalSpec (F := F) (H := H) w mLimbs).RelocVerified assertCanon')
    (hperm : (Transcript.permSpec (F := F) (H := H) nativePerm).RelocVerified perm')
    (hbits : (toBitsStrictModulusSpec (F := F) (H := H) fullBits).RelocVerified (Out := Vec fullBits) toBitsStrict')
    (hlimbs : (limbsOfBitsSpec (F := F) (H := H) k w).RelocVerified limbsOfBits')
    (hsm : (scalarMulSpecPred (F := F) (H := H) P (k := challBits)).RelocVerified scalarMul')
    (hadd : (pointAddSpec (F := F) (H := H)).RelocVerified add')
    (hmul : (limbsMulAddModSpec (F := F) (H := H) w mLimbs).RelocVerified mulAddMod') :
    (cycleNovaNIFSVerifyCheckedSpec (F := F) (H := H) (arity := arity) hr nativePerm b w mLimbs challBits).RelocVerified
      (cycleNovaNIFSVerifyCheckedWith (arity := arity) hr w mLimbs fullBits challBits hle
        assertOnCurve' assertCanon' perm' toBitsStrict' limbsOfBits' scalarMul' add' mulAddMod') := by
  apply cwp_to_relocVerified; intro inp; unfold cycleNovaNIFSVerifyCheckedWith cycleNovaNIFSVerifyCheckedSpec
  have hocS := hoc.spec
  have hVer := (cycleNovaNIFSVerifyGadgetWith_relocVerified_pred (P := P) (arity := arity)
    hr w mLimbs fullBits challBits hle hw hmBd hch hchm hperm hbits hlimbs hsm hadd hmul).spec
  have hFor := forVec_uncondAssert_triple (S := Limbs k) hcanon inp.fresh.x
  vcgen [hocS, hFor, hVer]
  all_goals clear hocS hFor hVer; split_cmode
  all_goals dsimp only [assertOnCurveSpec, assertLimbsCanonicalSpec, cycleNovaNIFSVerifySpecPred,
    cycleNovaNIFSVerifySpec, cycleNovaNIFSPointsValid] at *
  all_goals try grind [onCurve, Lin.wfBelow_mono]
  all_goals
    have hoc' := onCurve_cycleNovaNIFSVerifyWith (b := b) hr nativePerm w mLimbs challBits
      (inp := evalShape (In := CycleNovaNIFSInput arity k) ‹Env F› inp)
      (by dsimp only [evalShape, Shape.map, cycleNovaNIFSOnCurve]; grind)
    dsimp only [evalShape, Shape.map] at hoc'; grind

theorem cycleNovaNIFSVerifyCheckedWith_relocVerified {arity k rate : Nat} (hr : 0 < rate) (b : F)
    (w : Nat) (mLimbs : Limbs k F) (fullBits challBits : Nat) (hle : challBits ≤ fullBits)
    (hw : 2 ^ w ≤ FieldModel.modulus F) (hmBd : limbsBounded w mLimbs)
    (hch : challBits ≤ k * w) (hchm : 2 ^ challBits ≤ limbsToNat w mLimbs)
    {nativePerm assertOnCurve' assertCanon' perm' toBitsStrict' limbsOfBits' scalarMul' add' mulAddMod'}
    (hoc : (assertOnCurveSpec (F := F) (H := H) b).RelocVerified assertOnCurve')
    (hcanon : (assertLimbsCanonicalSpec (F := F) (H := H) w mLimbs).RelocVerified assertCanon')
    (hperm : (Transcript.permSpec (F := F) (H := H) nativePerm).RelocVerified perm')
    (hbits : (toBitsStrictModulusSpec (F := F) (H := H) fullBits).RelocVerified (Out := Vec fullBits) toBitsStrict')
    (hlimbs : (limbsOfBitsSpec (F := F) (H := H) k w).RelocVerified limbsOfBits')
    (hsm : (scalarMulBitsSpec (F := F) (H := H) (k := challBits)).RelocVerified scalarMul')
    (hadd : (pointAddSpec (F := F) (H := H)).RelocVerified add')
    (hmul : (limbsMulAddModSpec (F := F) (H := H) w mLimbs).RelocVerified mulAddMod') :
    (cycleNovaNIFSVerifyCheckedSpec (F := F) (H := H) (arity := arity) hr nativePerm b w mLimbs challBits).RelocVerified
      (cycleNovaNIFSVerifyCheckedWith (arity := arity) hr w mLimbs fullBits challBits hle
        assertOnCurve' assertCanon' perm' toBitsStrict' limbsOfBits' scalarMul' add' mulAddMod') :=
  cycleNovaNIFSVerifyCheckedWith_relocVerified_pred (P := fun p => IsBool p.isInf)
    hr b (fun _ hp => hp.1) w mLimbs fullBits challBits hle hw hmBd hch hchm
    hoc hcanon hperm hbits hlimbs hsm hadd hmul

theorem cycleNovaNIFSVerifyCheckedCompact_relocVerified {arity k rate : Nat} (hr : 0 < rate)
    (params : PoseidonParams F (rate + 1)) (b : F) (w cw : Nat) (mLimbs : Limbs k F)
    (fullBits challBits : Nat) (hle : challBits ≤ fullBits)
    (hw1 : 1 ≤ w) (hcw : k * 2 ^ w ≤ 2 ^ cw) (hmod : 2 ^ (w + cw) ≤ FieldModel.modulus F)
    (hmBd : limbsBounded w mLimbs) (hmPos : 0 < limbsToNat w mLimbs)
    (hAddMod : 2 ^ (w + 1) ≤ FieldModel.modulus F) (hFull : FieldModel.modulus F ≤ 2 ^ fullBits)
    (hch : challBits ≤ k * w) (hchm : 2 ^ challBits ≤ limbsToNat w mLimbs) :
    (cycleNovaNIFSVerifyCheckedSpec (F := F) (H := H) (arity := arity) hr (poseidonPerm params)
        b w mLimbs challBits).RelocVerified
      (cycleNovaNIFSVerifyCheckedCompact (arity := arity) (F := F) (H := H) hr params b w cw
        mLimbs fullBits challBits hle) := by
  have hw : 2 ^ w ≤ FieldModel.modulus F := Nat.le_trans (Nat.pow_le_pow_right (by omega) (Nat.le_succ w)) hAddMod
  have h3 : 3 < FieldModel.modulus F :=
    Nat.lt_of_lt_of_le (by omega) (Nat.le_trans (Nat.pow_le_pow_right (by omega) (by omega : 2 ≤ w + 1)) hAddMod)
  have run {P : CurvePoint F → Prop} (hP : ∀ p, onCurve b p → P p) {sm}
      (hsm : (scalarMulSpecPred (F := F) (H := H) P (k := challBits)).RelocVerified sm) :=
    cycleNovaNIFSVerifyCheckedWith_relocVerified_pred (arity := arity) hr b hP w mLimbs fullBits
      challBits hle hw hmBd hch hchm (assertOnCurve_relocVerified b)
      (assertLimbsCanonicalFast_relocVerified hw hmBd) (poseidonPermCompactGadget_relocVerified params)
      (toBitsCanonicalFast_relocVerified fullBits hFull) (limbsOfBits_relocVerified k w hw)
      hsm pointAddGadget_relocVerified (limbsMulAddModFast_relocVerified hw1 hcw hmod hmBd hmPos hAddMod)
  by_cases hb0 : b = 0
  · convert run (P := fun p => IsBool p.isInf) (fun _ hp => hp.1) scalarMulBitsGadget_relocVerified using 1
    funext inp; simp [cycleNovaNIFSVerifyCheckedCompact, hb0]
  · convert run (P := onCurve b) (fun _ hp => hp)
      ((scalarMulBitsFast_relocVerified h3 hb0).weaken
        (fun _ h => ⟨h.1, fun j => h.2 j.val j.isLt⟩) (fun _ _ _ ha => ha) (fun _ _ _ hp => hp)) using 1
    funext inp; simp [cycleNovaNIFSVerifyCheckedCompact, hb0, h3, FieldModel.primeField_modulus]

end GadgetProofs

/-! ## End-to-end compiled `R1CS.isSat` theorems on runtime `Fp p` -/

section EndToEndFp
variable {p : Nat} [Fact (Nat.Prime p)] [Fact (2 < p)] {H : Type}

omit [Fact (2 < p)] in
private theorem agreeBelow_zero (pub aux₁ aux₂ : Array (Fp p)) :
    Env.AgreeBelow 0 (Env.ofArrays pub aux₁) (Env.ofArrays pub aux₂) :=
  ⟨fun _ => rfl, fun _ hi => absurd hi (Nat.not_lt_zero _)⟩

theorem novaNIFSVerifyCheckedCompact_fp_endToEnd_sound {rate : Nat} (hr : 0 < rate)
    (params : PoseidonParams (Fp p) (rate + 1)) (b : Fp p) (fullBits challBits : Nat)
    (hle : challBits ≤ fullBits) (hmod : p ≤ 2 ^ fullBits)
    {numPub : Nat} (inp : NovaNIFSInput (Lin (Fp p))) (c : Compiled (Fp p) H)
    (hcomp : (novaNIFSVerifyCheckedCompact (F := Fp p) (H := H) hr params b fullBits challBits hle inp).compile numPub = .ok c)
    {aux pub : Array (Fp p)} (haux : aux.size = c.shape.numAux) (hpub : pub.size = numPub)
    (hpre : (novaNIFSVerifyCheckedSpec (F := Fp p) (H := H) hr (poseidonPerm params) b challBits).pre
      (evalShape (In := NovaNIFSInput) (Env.ofArrays pub aux) inp))
    (hsat : c.shape.isSat (R1CS.assemble aux pub) = true) :
    (novaNIFSVerifyCheckedSpec (F := Fp p) (H := H) hr (poseidonPerm params) b challBits).post
      (evalShape (In := NovaNIFSInput) (Env.ofArrays pub aux) inp)
      (evalShape (In := RelaxedR1CSInstance) (Env.ofArrays pub aux)
        ((novaNIFSVerifyCheckedCompact (F := Fp p) (H := H) hr params b fullBits challBits hle inp).output 0)) :=
  (novaNIFSVerifyCheckedCompact_relocVerified (F := Fp p) (H := H) hr params b
    fullBits challBits hle hmod).verified.compile_sound_isSat hcomp haux hpub hpre hsat

theorem novaNIFSVerifyCheckedCompact_fp_endToEnd_complete {rate : Nat} (hr : 0 < rate)
    (params : PoseidonParams (Fp p) (rate + 1)) (b : Fp p) (fullBits challBits : Nat)
    (hle : challBits ≤ fullBits) (hmod : p ≤ 2 ^ fullBits)
    {numPub : Nat} (inp : NovaNIFSInput (Lin (Fp p))) (c : Compiled (Fp p) H)
    (hcomp : (novaNIFSVerifyCheckedCompact (F := Fp p) (H := H) hr params b fullBits challBits hle inp).compile numPub = .ok c)
    (hinp : AllWires.all (Lin.auxBelow 0) inp) (h : H) (pub : Array (Fp p)) (hpub : pub.size = numPub)
    (hpre : (novaNIFSVerifyCheckedSpec (F := Fp p) (H := H) hr (poseidonPerm params) b challBits).pre
      (evalShape (In := NovaNIFSInput) (Env.ofArrays pub #[]) inp))
    (hadv : (novaNIFSVerifyCheckedSpec (F := Fp p) (H := H) hr (poseidonPerm params) b challBits).advice h
      (evalShape (In := NovaNIFSInput) (Env.ofArrays pub #[]) inp)) : c.isSat h pub = true := by
  have heq := LawfulShape.evalShape_eq_of_agreeBelow (agreeBelow_zero pub (c.witgen h pub) #[]) hinp
  exact (novaNIFSVerifyCheckedCompact_relocVerified (F := Fp p) (H := H) hr params b
    fullBits challBits hle hmod).verified.compile_complete_isSat hcomp hinp hpub (heq ▸ hpre) (heq ▸ hadv)

theorem cycleNovaNIFSVerifyCheckedCompact_fp_endToEnd_sound {arity k rate : Nat} (hr : 0 < rate)
    (params : PoseidonParams (Fp p) (rate + 1)) (b : Fp p) (w cw : Nat) (mLimbs : Limbs k (Fp p))
    (fullBits challBits : Nat) (hle : challBits ≤ fullBits) (hw1 : 1 ≤ w)
    (hcw : k * 2 ^ w ≤ 2 ^ cw) (hmod : 2 ^ (w + cw) ≤ p) (hmBd : limbsBounded w mLimbs)
    (hmPos : 0 < limbsToNat w mLimbs) (hAddMod : 2 ^ (w + 1) ≤ p) (hFull : p ≤ 2 ^ fullBits)
    (hch : challBits ≤ k * w) (hchm : 2 ^ challBits ≤ limbsToNat w mLimbs)
    {numPub : Nat} (inp : CycleNovaNIFSInput arity k (Lin (Fp p))) (c : Compiled (Fp p) H)
    (hcomp : (cycleNovaNIFSVerifyCheckedCompact (arity := arity) (F := Fp p) (H := H) hr params b
      w cw mLimbs fullBits challBits hle inp).compile numPub = .ok c)
    {aux pub : Array (Fp p)} (haux : aux.size = c.shape.numAux) (hpub : pub.size = numPub)
    (hpre : (cycleNovaNIFSVerifyCheckedSpec (F := Fp p) (H := H) (arity := arity) hr (poseidonPerm params) b w mLimbs challBits).pre
      (evalShape (In := CycleNovaNIFSInput arity k) (Env.ofArrays pub aux) inp))
    (hsat : c.shape.isSat (R1CS.assemble aux pub) = true) :
    (cycleNovaNIFSVerifyCheckedSpec (F := Fp p) (H := H) (arity := arity) hr (poseidonPerm params) b w mLimbs challBits).post
      (evalShape (In := CycleNovaNIFSInput arity k) (Env.ofArrays pub aux) inp)
      (evalShape (In := CycleRelaxedR1CSInstance arity k) (Env.ofArrays pub aux)
        ((cycleNovaNIFSVerifyCheckedCompact (arity := arity) (F := Fp p) (H := H) hr params b w cw mLimbs fullBits challBits hle inp).output 0)) :=
  (cycleNovaNIFSVerifyCheckedCompact_relocVerified (F := Fp p) (H := H) hr params b w cw mLimbs
    fullBits challBits hle hw1 hcw hmod hmBd hmPos hAddMod hFull hch hchm).verified.compile_sound_isSat
    hcomp haux hpub hpre hsat

theorem cycleNovaNIFSVerifyCheckedCompact_fp_endToEnd_complete {arity k rate : Nat} (hr : 0 < rate)
    (params : PoseidonParams (Fp p) (rate + 1)) (b : Fp p) (w cw : Nat) (mLimbs : Limbs k (Fp p))
    (fullBits challBits : Nat) (hle : challBits ≤ fullBits) (hw1 : 1 ≤ w)
    (hcw : k * 2 ^ w ≤ 2 ^ cw) (hmod : 2 ^ (w + cw) ≤ p) (hmBd : limbsBounded w mLimbs)
    (hmPos : 0 < limbsToNat w mLimbs) (hAddMod : 2 ^ (w + 1) ≤ p) (hFull : p ≤ 2 ^ fullBits)
    (hch : challBits ≤ k * w) (hchm : 2 ^ challBits ≤ limbsToNat w mLimbs)
    {numPub : Nat} (inp : CycleNovaNIFSInput arity k (Lin (Fp p))) (c : Compiled (Fp p) H)
    (hcomp : (cycleNovaNIFSVerifyCheckedCompact (arity := arity) (F := Fp p) (H := H) hr params b
      w cw mLimbs fullBits challBits hle inp).compile numPub = .ok c)
    (hinp : AllWires.all (Lin.auxBelow 0) inp) (h : H) (pub : Array (Fp p)) (hpub : pub.size = numPub)
    (hpre : (cycleNovaNIFSVerifyCheckedSpec (F := Fp p) (H := H) (arity := arity) hr (poseidonPerm params) b w mLimbs challBits).pre
      (evalShape (In := CycleNovaNIFSInput arity k) (Env.ofArrays pub #[]) inp))
    (hadv : (cycleNovaNIFSVerifyCheckedSpec (F := Fp p) (H := H) (arity := arity) hr (poseidonPerm params) b w mLimbs challBits).advice h
      (evalShape (In := CycleNovaNIFSInput arity k) (Env.ofArrays pub #[]) inp)) : c.isSat h pub = true := by
  have heq := LawfulShape.evalShape_eq_of_agreeBelow (agreeBelow_zero pub (c.witgen h pub) #[]) hinp
  exact (cycleNovaNIFSVerifyCheckedCompact_relocVerified (F := Fp p) (H := H) hr params b w cw mLimbs
    fullBits challBits hle hw1 hcw hmod hmBd hmPos hAddMod hFull hch hchm).verified.compile_complete_isSat
    hcomp hinp hpub (heq ▸ hpre) (heq ▸ hadv)

end EndToEndFp

end Lurk
