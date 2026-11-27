module

public import LurkProofs.Field
public import LurkProofs.Tactics
public import LurkProofs.Gadgets.Poseidon
public import Lurk.Gadgets.Transcript

/-!
# Verification of Poseidon-Sponge Fiat-Shamir Transcript Gadgets

Single-pass 4-mode `RelocVerified` verification for every operation in `Lurk.Gadgets.Transcript`,
plus domain `@[grind =]` SAFE `IOPattern` stepping rules and Poseidon-backed corollaries.
-/

set_option experimental.vcgen true
@[expose] public section
open scoped Std.WP
namespace Lurk

/-! ## Domain `@[grind =]` SAFE `IOPattern` stepping rules (§4.2) -/

namespace DomainTag
/-- Prepend `.squeeze a` to `rest` when `a > 0`, or return `rest` unchanged when `a = 0`. -/
def IOPattern.mkSqueeze (a : Nat) (rest : IOPattern) : IOPattern :=
  if a = 0 then rest else .squeeze a :: rest
@[simp, grind =] theorem IOPattern.mkAbsorb_zero (rest : IOPattern) : IOPattern.mkAbsorb 0 rest = rest := rfl
@[simp, grind =] theorem IOPattern.mkSqueeze_zero (rest : IOPattern) : IOPattern.mkSqueeze 0 rest = rest := rfl
@[grind =] theorem IOPattern.mkAbsorb_pos {a : Nat} (ha : 0 < a) (rest : IOPattern) :
    IOPattern.mkAbsorb a rest = .absorb a :: rest := by simp [IOPattern.mkAbsorb, show a ≠ 0 by omega]
@[grind =] theorem IOPattern.mkSqueeze_pos {a : Nat} (ha : 0 < a) (rest : IOPattern) :
    IOPattern.mkSqueeze a rest = .squeeze a :: rest := by simp [IOPattern.mkSqueeze, show a ≠ 0 by omega]
attribute [grind =] IOPattern.stepAbsorbN_zero IOPattern.stepSqueezeN_zero
  IOPattern.stepAbsorb_mkAbsorb IOPattern.stepAbsorbN_mkAbsorb
@[grind =] theorem IOPattern.stepSqueeze_mkSqueeze {a : Nat} {rest : IOPattern} (ha : 0 < a) :
    IOPattern.stepSqueeze (IOPattern.mkSqueeze a rest) = some (IOPattern.mkSqueeze (a - 1) rest) := by
  have ha0 : a ≠ 0 := by omega
  simp only [IOPattern.mkSqueeze, ha0, ↓reduceIte, IOPattern.stepSqueeze, beq_false_of_ne ha0, Bool.false_eq_true]
  by_cases ha1 : a = 1
  · subst ha1; simp
  · simp [beq_false_of_ne ha1, show a - 1 ≠ 0 by omega]
@[grind =] theorem IOPattern.stepSqueezeN_mkSqueeze {m a : Nat} {rest : IOPattern} (hle : m ≤ a) :
    IOPattern.stepSqueezeN m (IOPattern.mkSqueeze a rest) = some (IOPattern.mkSqueeze (a - m) rest) := by
  induction m generalizing a with
  | zero => simp
  | succ m ih =>
      simp only [IOPattern.stepSqueezeN, IOPattern.stepSqueeze_mkSqueeze (show 0 < a by omega),
        ih (a := a - 1) (by omega)]
      congr 2; omega
end DomainTag

namespace Transcript

attribute [grind =] initPattern_remaining absorbFieldWith_remaining absorbFieldsWith_remaining
  absorbPointWith_remaining absorbLimbsWith_remaining absorbPtrWith_remaining
  squeezeFieldWith_remaining squeezeFieldsWith_remaining

variable {F H : Type} [FieldModel F]

/-- Alias for `Lurk.permSpec`: generic specification for any width-`t` permutation gadget matching
`nativePerm`. -/
abbrev permSpec {t : Nat} (nativePerm : Vector F t → Vector F t) : Spec F H (Vec t) (Vec t) :=
  Lurk.permSpec nativePerm

/-! ## Zero-constraint helpers (`initPatternLin`, `addLaneLin`) -/

@[simp] theorem eval_initPatternLin {rate : Nat} (env : Env F) (pat : DomainTag.IOPattern) (domainSep : UInt32 := 0) :
    evalShape (In := TranscriptState rate) env (initPatternLin (F := F) (rate := rate) pat domainSep) =
      initPattern (rate := rate) pat domainSep := by
  refine TranscriptState.ext ?_ rfl rfl rfl
  ext i hi; by_cases hi0 : i = 0 <;> simp [initPatternLin, initPattern, hi0]
omit [FieldModel F] in
@[simp] theorem initPatternLin_wfBelow [PrimeField F] {rate : Nat} {noPub : Bool} (n : Nat)
    (pat : DomainTag.IOPattern) (domainSep : UInt32 := 0) :
    AllWires.all (Lin.wfBelow noPub n) (initPatternLin (F := F) (rate := rate) pat domainSep) :=
  fun i hi => by simp only [initPatternLin, Vector.getElem_ofFn]; split_ifs <;> simp
omit [FieldModel F] in
@[simp] theorem initPatternLin_auxBelow [PrimeField F] {rate : Nat} (n : Nat)
    (pat : DomainTag.IOPattern) (domainSep : UInt32 := 0) :
    AllWires.all (Lin.auxBelow n) (initPatternLin (F := F) (rate := rate) pat domainSep) :=
  fun i hi => by simp only [initPatternLin, Vector.getElem_ofFn]; split_ifs <;> trivial
theorem eval_addLaneLin {rate : Nat} (env : Env F) (v : Vector (Lin F) (rate + 1)) (idx : Nat) (x : Lin F) :
    (addLaneLin v idx x).map (Lin.eval env) = addLane (v.map (Lin.eval env)) idx (x.eval env) := by
  ext i hi; by_cases hidx : i = idx <;> simp [addLaneLin, addLane, hidx]
omit [FieldModel F] in
theorem addLaneLin_wfBelow {rate n : Nat} {noPub : Bool} {v : Vector (Lin F) (rate + 1)} {idx : Nat} {x : Lin F}
    (hv : ∀ (i : Nat) (hi : i < rate + 1), v[i].wfBelow noPub n) (hx : x.wfBelow noPub n) :
    ∀ (i : Nat) (hi : i < rate + 1), (addLaneLin v idx x)[i].wfBelow noPub n := by
  intro i hi; simp only [addLaneLin, Vector.getElem_ofFn]
  split_ifs
  · exact (Lin.wfBelow_add ..).mpr ⟨hv i hi, hx⟩
  · exact hv i hi

/-! ## `initPatternGadget` and `finishGadget` -/

/-- Specification for `initPatternGadget`: initializes a SAFE pattern-bound transcript. -/
def initPatternSpec (rate : Nat) (pat : DomainTag.IOPattern) (domainSep : UInt32 := 0) :
    Spec F H UnitShape (TranscriptState rate) where
  post _ out := out = initPattern (rate := rate) pat domainSep
theorem initPatternGadget_relocVerified {rate : Nat} (pat : DomainTag.IOPattern)
    (hpat : pat.valid = true) (domainSep : UInt32 := 0) :
    (initPatternSpec (F := F) (H := H) rate pat domainSep).RelocVerified
      (fun _ => initPatternGadget (F := F) (H := H) pat domainSep) := by
  apply cwp_to_relocVerified; intro _; unfold initPatternGadget initPatternSpec
  sym =>
    vcgen
    · tactic => split_cmode; exact hpat
    · tactic =>
        split_cmode
        case sound | complete => exact eval_initPatternLin (F := F) (rate := rate) _ pat domainSep
        case causal.false | causal.true => exact initPatternLin_wfBelow _ pat domainSep

/-- Specification for `finishGadget`: asserts every op in the SAFE `IOPattern` was consumed (AUD-36). -/
def finishSpec {rate : Nat} : AssertSpec F H (TranscriptState rate) where
  prop st := st.remaining.isEmpty = true
theorem finishGadget_relocVerified {rate : Nat} :
    (finishSpec (F := F) (H := H) (rate := rate)).RelocVerified (finishGadget (F := F) (H := H) (rate := rate)) := by
  apply cwp_to_assert_relocVerified; intro st; unfold finishGadget finishSpec
  sym => vcgen; all_goals tactic => split_cmode; all_goals grind [TranscriptState.map]

/-! ## Absorption (`absorbField*`, `absorbFields*`, `absorbPoint*`, `absorbLimbs*`, `absorbPtr*`) -/

/-- Specification for `absorbFieldGadgetWith`: exact agreement with native `absorbFieldWith`,
with completeness requiring the declared SAFE `IOPattern` to expect an `absorb` (AUD-36). -/
def absorbFieldSpec {rate : Nat} (hr : 0 < rate)
    (nativePerm : Vector F (rate + 1) → Vector F (rate + 1)) :
    Spec F H (Both (TranscriptState rate) Single) (TranscriptState rate) where
  advice _ stx := stx.1.remaining.stepAbsorb.isSome = true
  post stx out := out = absorbFieldWith hr nativePerm stx.1 stx.2

theorem absorbFieldGadgetWith_relocVerified {rate : Nat} (hr : 0 < rate)
    {nativePerm : Vector F (rate + 1) → Vector F (rate + 1)}
    {perm : Vector (Lin F) (rate + 1) → Circuit F H (Vector (Lin F) (rate + 1))}
    (hperm : (permSpec (F := F) (H := H) nativePerm).RelocVerified perm) :
    (absorbFieldSpec (F := F) (H := H) hr nativePerm).RelocVerified
      (fun stx => absorbFieldGadgetWith hr perm stx.1 stx.2) := by
  have hpS := hperm.spec
  apply cwp_to_relocVerified; intro ⟨st, x⟩; unfold absorbFieldGadgetWith absorbFieldSpec; dsimp only
  by_cases hcond : (st.squeezing || decide (rate ≤ st.pos)) = true
  · simp only [hcond, ↓reduceIte]
    sym =>
      vcgen [hpS]
      · tactic => clear hpS; split_cmode; rename_i hpre; exact hpre.2
      · tactic =>
          clear hpS; split_cmode
          case sound | complete => grind [Lurk.permSpec]
          case causal.false | causal.true => rename_i hpre _; exact fun i hi => (hpre.1 i hi).mono (by omega)
      · tactic =>
          clear hpS; split_cmode
          case sound | complete =>
            rename_i _ _ hs'; dsimp only [TranscriptState.map]; simp only [absorbFieldWith, hcond, ↓reduceIte]
            simp only [Lurk.permSpec] at hs'; exact TranscriptState.ext (by rw [eval_addLaneLin, hs']) rfl rfl rfl
          case causal.false | causal.true => rename_i hpre _ hs'; exact addLaneLin_wfBelow hs' (hpre.2.mono (by omega))
  · have hcondF := Bool.eq_false_iff.mpr hcond; simp only [hcondF, Bool.false_eq_true, ↓reduceIte]
    sym =>
      vcgen
      · tactic => clear hpS; split_cmode; rename_i hpre; exact hpre.2
      · tactic =>
          clear hpS; split_cmode
          case sound | complete =>
            dsimp only [TranscriptState.map]; simp only [absorbFieldWith, hcondF, Bool.false_eq_true, ↓reduceIte]
            exact TranscriptState.ext (eval_addLaneLin _ st.state (st.pos + 1) x) rfl rfl rfl
          case causal.false | causal.true =>
            rename_i hpre _; exact addLaneLin_wfBelow (fun i hi => (hpre.1 i hi).mono (by omega)) (hpre.2.mono (by omega))

/-- Specification for `absorbFieldsGadgetWith`: exact agreement with native `absorbFieldsWith` (AUD-36). -/
def absorbFieldsSpec {rate : Nat} (hr : 0 < rate) (nativePerm : Vector F (rate + 1) → Vector F (rate + 1)) :
    Spec F H (Both (TranscriptState rate) (ListOf Single)) (TranscriptState rate) where
  advice _ stxs := (stxs.1.remaining.stepAbsorbN stxs.2.length).isSome = true
  post stxs out := out = absorbFieldsWith hr nativePerm stxs.1 stxs.2

theorem absorbFieldsGadgetWith_relocVerified {rate : Nat} (hr : 0 < rate)
    {nativePerm : Vector F (rate + 1) → Vector F (rate + 1)}
    {perm : Vector (Lin F) (rate + 1) → Circuit F H (Vector (Lin F) (rate + 1))}
    (hperm : (permSpec (F := F) (H := H) nativePerm).RelocVerified perm) :
    (absorbFieldsSpec (F := F) (H := H) hr nativePerm).RelocVerified
      (fun stxs => absorbFieldsGadgetWith hr perm stxs.1 stxs.2) := by
  have h1 := (absorbFieldGadgetWith_relocVerified hr hperm).spec
  apply cwp_to_relocVerified; intro ⟨st, xs⟩
  induction xs generalizing st with
  | nil =>
      unfold absorbFieldsGadgetWith absorbFieldsSpec
      sym => vcgen; · tactic => clear h1; split_cmode; all_goals grind [absorbFieldsWith]
  | cons x xs ih =>
      refine Std.WP.Triple.intro fun mode n hpre => ?_
      rw [wp_circuit_eq]; unfold absorbFieldsGadgetWith
      refine cwp_bind_le _ _ _ mode n ?_
      rw [← wp_circuit_eq]; refine (h1 (st, x) _ Std.WP.EStackEnd.mk).le_wp mode n ?_
      cases mode with
      | sound env =>
          refine ⟨trivial, fun st1 m _ hst1 => ?_⟩
          have hih := (ih st1).le_wp (.sound env) m trivial; rw [wp_circuit_eq] at hih
          intro hc; have hout := hih hc
          simp only [absorbFieldsSpec, absorbFieldSpec, evalShape, Shape.map, List.map_cons, absorbFieldsWith] at hst1 hout ⊢
          rw [hout, hst1]
      | complete h env =>
          have hrem : (st.remaining.stepAbsorbN (xs.length + 1)).isSome = true := by
            simpa [absorbFieldsSpec, evalShape, Shape.map, TranscriptState.map] using hpre.2
          simp only [DomainTag.IOPattern.stepAbsorbN] at hrem
          cases hstep : st.remaining.stepAbsorb with
          | none => simp [hstep] at hrem
          | some rem' =>
              simp only [hstep] at hrem
              refine ⟨⟨trivial, by simp [absorbFieldSpec, evalShape, Shape.map, TranscriptState.map, hstep]⟩, fun st1 m _ hst1 => ?_⟩
              have hrem1 : st1.remaining = rem' := by
                simpa [absorbFieldSpec, evalShape, Shape.map, TranscriptState.map, absorbFieldWith_remaining, hstep] using congrArg TranscriptState.remaining hst1
              have hih := (ih st1).le_wp (.complete h env) m ⟨trivial, by simpa [absorbFieldsSpec, evalShape, Shape.map, TranscriptState.map, hrem1] using hrem⟩
              rw [wp_circuit_eq] at hih; intro hh; obtain ⟨hc, hout⟩ := hih hh; refine ⟨hc, ?_⟩
              simp only [absorbFieldsSpec, absorbFieldSpec, evalShape, Shape.map, List.map_cons, absorbFieldsWith] at hst1 hout ⊢
              rw [hout, hst1]
      | causal b =>
          refine ⟨⟨hpre.1, hpre.2 x (List.mem_cons_self ..)⟩, fun st1 m hnm hst1 => ?_⟩
          have hih := (ih st1).le_wp (.causal b) m ⟨hst1, fun y hy => (hpre.2 y (List.mem_cons_of_mem _ hy)).mono hnm⟩
          rw [wp_circuit_eq] at hih; cases b <;> exact hih

private theorem absorbOfList_reloc {rate : Nat} (hr : 0 < rate) (scopeName : String)
    {nativePerm : Vector F (rate + 1) → Vector F (rate + 1)}
    {perm : Vector (Lin F) (rate + 1) → Circuit F H (Vector (Lin F) (rate + 1))}
    (hperm : (permSpec (F := F) (H := H) nativePerm).RelocVerified perm)
    {T : Type → Type} [Shape T] [AllWires T] [LawfulShape T] (len : Nat) (toL : ∀ {α}, T α → List α)
    (hlen : ∀ {α} (v : T α), (toL v).length = len)
    (hmap : ∀ (env : Env F) (v : T (Lin F)), (toL v).map (Lin.eval env) = toL (evalShape env v))
    (hwf : ∀ (b : Bool) (n : Nat) (v : T (Lin F)), AllWires.all (Lin.wfBelow b n) v → ∀ w ∈ toL v, w.wfBelow b n) :
    (Spec.mk (F := F) (H := H) (In := Both (TranscriptState rate) T) (Out := TranscriptState rate)
      (fun _ => True) (fun _ stv => (stv.1.remaining.stepAbsorbN len).isSome = true)
      (fun stv out => out = absorbFieldsWith hr nativePerm stv.1 (toL stv.2))).RelocVerified
      (fun stv => scope scopeName (absorbFieldsGadgetWith hr perm stv.1 (toL stv.2))) := by
  have habs := (absorbFieldsGadgetWith_relocVerified hr hperm).spec
  apply cwp_to_relocVerified; intro ⟨st, v⟩; dsimp only
  have hs := habs (st, toL v); dsimp only at hs
  sym =>
    vcgen [hs]
    · tactic =>
        clear habs hs; split_cmode
        case sound => trivial
        case complete => rename_i hpre; refine ⟨trivial, ?_⟩; simpa [absorbFieldsSpec, hlen] using hpre.2
        case causal.false | causal.true => rename_i hpre; exact ⟨hpre.1, hwf _ _ v hpre.2⟩
    · tactic =>
        clear habs hs; split_cmode
        case sound | complete => rename_i hres; simpa [absorbFieldsSpec, evalShape, Shape.map, hmap] using hres
        case causal.false | causal.true => exact ‹_›

/-- Specification for `absorbPointGadgetWith`: exact agreement with native `absorbPointWith` (AUD-36). -/
def absorbPointSpec {rate : Nat} (hr : 0 < rate) (nativePerm : Vector F (rate + 1) → Vector F (rate + 1)) :
    Spec F H (Both (TranscriptState rate) CurvePoint) (TranscriptState rate) where
  advice _ stp := (stp.1.remaining.stepAbsorbN 3).isSome = true
  post stp out := out = absorbPointWith hr nativePerm stp.1 stp.2
theorem absorbPointGadgetWith_relocVerified {rate : Nat} (hr : 0 < rate)
    {nativePerm : Vector F (rate + 1) → Vector F (rate + 1)}
    {perm : Vector (Lin F) (rate + 1) → Circuit F H (Vector (Lin F) (rate + 1))}
    (hperm : (permSpec (F := F) (H := H) nativePerm).RelocVerified perm) :
    (absorbPointSpec (F := F) (H := H) hr nativePerm).RelocVerified (fun stp => absorbPointGadgetWith hr perm stp.1 stp.2) :=
  absorbOfList_reloc hr "transcriptAbsorbPoint" hperm (T := CurvePoint) 3 (fun p => [p.x, p.y, p.isInf])
    (fun _ => rfl) (fun _ _ => rfl) (fun _ _ _ h w hw => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
      rcases hw with rfl | rfl | rfl; exact h.1; exact h.2.1; exact h.2.2)

/-- Specification for `absorbLimbsGadgetWith`: exact agreement with native `absorbLimbsWith` (AUD-36). -/
def absorbLimbsSpec {rate k : Nat} (hr : 0 < rate) (nativePerm : Vector F (rate + 1) → Vector F (rate + 1)) :
    Spec F H (Both (TranscriptState rate) (Limbs k)) (TranscriptState rate) where
  advice _ stx := (stx.1.remaining.stepAbsorbN k).isSome = true
  post stx out := out = absorbLimbsWith hr nativePerm stx.1 stx.2
theorem absorbLimbsGadgetWith_relocVerified {rate k : Nat} (hr : 0 < rate)
    {nativePerm : Vector F (rate + 1) → Vector F (rate + 1)}
    {perm : Vector (Lin F) (rate + 1) → Circuit F H (Vector (Lin F) (rate + 1))}
    (hperm : (permSpec (F := F) (H := H) nativePerm).RelocVerified perm) :
    (absorbLimbsSpec (F := F) (H := H) (k := k) hr nativePerm).RelocVerified (fun stx => absorbLimbsGadgetWith hr perm stx.1 stx.2) :=
  absorbOfList_reloc hr "transcriptAbsorbLimbs" hperm (T := Limbs k) k (fun x => x.limbs.toList)
    (fun _ => by simp) (fun _ _ => by simp [evalShape, Shape.map, Vector.toList_map])
    (fun _ _ _ h w hw => by obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hw; simpa using h i (by simpa using hi))

/-- Specification for `absorbPtrGadgetWith`: exact agreement with native `absorbPtrWith` (AUD-36). -/
def absorbPtrSpec {rate : Nat} (hr : 0 < rate) (nativePerm : Vector F (rate + 1) → Vector F (rate + 1)) :
    Spec F H (Both (TranscriptState rate) Ptr) (TranscriptState rate) where
  advice _ stp := (stp.1.remaining.stepAbsorbN 2).isSome = true
  post stp out := out = absorbPtrWith hr nativePerm stp.1 stp.2
theorem absorbPtrGadgetWith_relocVerified {rate : Nat} (hr : 0 < rate)
    {nativePerm : Vector F (rate + 1) → Vector F (rate + 1)}
    {perm : Vector (Lin F) (rate + 1) → Circuit F H (Vector (Lin F) (rate + 1))}
    (hperm : (permSpec (F := F) (H := H) nativePerm).RelocVerified perm) :
    (absorbPtrSpec (F := F) (H := H) hr nativePerm).RelocVerified (fun stp => absorbPtrGadgetWith hr perm stp.1 stp.2) :=
  absorbOfList_reloc hr "transcriptAbsorbPtr" hperm (T := Ptr) 2 (fun p => [p.tag, p.hash])
    (fun _ => rfl) (fun _ _ => rfl) (fun _ _ _ h w hw => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
      rcases hw with rfl | rfl; exact h.1; exact h.2)

/-! ## Squeezing challenges (`squeezeFieldGadgetWith`, `squeezeFieldsGadgetWith`) -/

/-- Specification for `squeezeFieldGadgetWith`: exact agreement with native `squeezeFieldWith` (AUD-36). -/
def squeezeFieldSpec {rate : Nat} (hr : 0 < rate) (nativePerm : Vector F (rate + 1) → Vector F (rate + 1)) :
    Spec F H (TranscriptState rate) (Both Single (TranscriptState rate)) where
  advice _ st := st.remaining.stepSqueeze.isSome = true
  post st out := out = squeezeFieldWith hr nativePerm st
theorem squeezeFieldGadgetWith_relocVerified {rate : Nat} (hr : 0 < rate)
    {nativePerm : Vector F (rate + 1) → Vector F (rate + 1)}
    {perm : Vector (Lin F) (rate + 1) → Circuit F H (Vector (Lin F) (rate + 1))}
    (hperm : (permSpec (F := F) (H := H) nativePerm).RelocVerified perm) :
    (squeezeFieldSpec (F := F) (H := H) hr nativePerm).RelocVerified (squeezeFieldGadgetWith hr perm) := by
  have hpS := hperm.spec
  apply cwp_to_relocVerified; intro st; unfold squeezeFieldGadgetWith squeezeFieldSpec
  by_cases hcond : (!st.squeezing || decide (rate ≤ st.pos)) = true
  · simp only [hcond, ↓reduceDIte]
    sym =>
      vcgen [hpS]
      · tactic => clear hpS; split_cmode; rename_i hpre; exact hpre.2
      · tactic =>
          clear hpS; split_cmode
          case sound | complete => grind [Lurk.permSpec]
          case causal.false | causal.true => rename_i hpre _; exact fun i hi => (hpre i hi).mono (by omega)
      · tactic =>
          clear hpS; split_cmode
          case sound | complete =>
            rename_i _ _ hs'; dsimp only [TranscriptState.map]; simp only [squeezeFieldWith, hcond, ↓reduceDIte]
            simp only [Lurk.permSpec] at hs'
            exact Prod.ext (by simpa using congrArg (fun v : Vector F (rate + 1) => v[1]'(by omega)) hs')
              (TranscriptState.ext hs' rfl rfl rfl)
          case causal.false | causal.true => rename_i _ _ hs'; exact ⟨hs' 1 (by omega), hs'⟩
  · have hcondF := Bool.eq_false_iff.mpr hcond
    have hlt : st.pos + 1 < rate + 1 := by
      simp only [Bool.or_eq_false_iff, Bool.not_eq_false', decide_eq_false_iff_not, Nat.not_le] at hcondF; omega
    simp only [hcondF, Bool.false_eq_true, ↓reduceDIte]
    sym =>
      vcgen
      · tactic => clear hpS; split_cmode; rename_i hpre; exact hpre.2
      · tactic =>
          clear hpS; split_cmode
          case sound | complete =>
            dsimp only [TranscriptState.map]; simp only [squeezeFieldWith, hcondF, Bool.false_eq_true, ↓reduceDIte]
            exact Prod.ext (by simp) (TranscriptState.ext rfl rfl rfl rfl)
          case causal.false | causal.true =>
            rename_i hpre _; exact ⟨(hpre (st.pos + 1) hlt).mono (by omega), fun i hi => (hpre i hi).mono (by omega)⟩

/-- Specification for `squeezeFieldsGadgetWith`: exact agreement with native `squeezeFieldsWith` (AUD-36). -/
def squeezeFieldsSpec {rate : Nat} (hr : 0 < rate) (nativePerm : Vector F (rate + 1) → Vector F (rate + 1)) (k : Nat) :
    Spec F H (TranscriptState rate) (Both (fun α => Vector α k) (TranscriptState rate)) where
  advice _ st := (st.remaining.stepSqueezeN k).isSome = true
  post st out := out = squeezeFieldsWith hr nativePerm k st
theorem squeezeFieldsGadgetWith_relocVerified {rate : Nat} (hr : 0 < rate)
    {nativePerm : Vector F (rate + 1) → Vector F (rate + 1)}
    {perm : Vector (Lin F) (rate + 1) → Circuit F H (Vector (Lin F) (rate + 1))}
    (hperm : (permSpec (F := F) (H := H) nativePerm).RelocVerified perm) (k : Nat) :
    (squeezeFieldsSpec (F := F) (H := H) hr nativePerm k).RelocVerified
      (Out := Both (fun α => Vector α k) (TranscriptState rate)) (squeezeFieldsGadgetWith hr perm k) := by
  have h1 := (squeezeFieldGadgetWith_relocVerified hr hperm).spec
  apply cwp_to_relocVerified; intro st
  induction k generalizing st with
  | zero =>
      unfold squeezeFieldsGadgetWith squeezeFieldsSpec
      sym =>
        vcgen
        · tactic =>
            clear h1; split_cmode
            case sound | complete => exact Prod.ext (by ext i hi; omega) rfl
            case causal.false | causal.true => exact ⟨fun i hi => by omega, ‹_›⟩
  | succ k ih =>
      refine Std.WP.Triple.intro fun mode n hpre => ?_
      rw [wp_circuit_eq]; unfold squeezeFieldsGadgetWith
      refine cwp_bind_le _ _ _ mode n ?_
      rw [← wp_circuit_eq]; refine (h1 st _ Std.WP.EStackEnd.mk).le_wp mode n ?_
      have combineEval (env : Env F) (r1 : Lin F × TranscriptState rate (Lin F)) (r2 : Vector (Lin F) k × TranscriptState rate (Lin F))
          (h1r : (r1.1.eval env, evalShape (In := TranscriptState rate) env r1.2) = squeezeFieldWith hr nativePerm (evalShape (In := TranscriptState rate) env st))
          (hrec : (r2.1.map (Lin.eval env), evalShape (In := TranscriptState rate) env r2.2) = squeezeFieldsWith hr nativePerm k (evalShape (In := TranscriptState rate) env r1.2)) :
          ((Vector.ofFn fun i : Fin (k + 1) => if h : i.val = 0 then r1.1 else r2.1[i.val - 1]'(by omega)).map (Lin.eval env),
            evalShape (In := TranscriptState rate) env r2.2) = squeezeFieldsWith hr nativePerm (k + 1) (evalShape (In := TranscriptState rate) env st) := by
        have h1_fst := congrArg Prod.fst h1r; have h1_snd := congrArg Prod.snd h1r
        dsimp only at h1_fst h1_snd; rw [h1_snd] at hrec
        have hrec_fst := congrArg Prod.fst hrec; have hrec_snd := congrArg Prod.snd hrec
        simp only [squeezeFieldsWith]; refine Prod.ext ?_ hrec_snd
        ext i hi; by_cases hi0 : i = 0
        · subst hi0; simpa using h1_fst
        · simp only [Vector.getElem_map, Vector.getElem_ofFn, hi0, ↓reduceDIte]
          simpa using congrArg (fun v : Vector F k => v[i - 1]'(by omega)) hrec_fst
      cases mode with
      | sound env =>
          refine ⟨trivial, fun r1 m _ hr1 => cwp_bind_le _ _ _ (.sound env) m ?_⟩
          have hih := (ih r1.2).le_wp (.sound env) m trivial; rw [wp_circuit_eq] at hih
          intro hc; have hrec := hih hc; dsimp only; rw [cwp_pure_eq]; exact combineEval env r1 _ hr1 hrec
      | complete h env =>
          have hrem : (st.remaining.stepSqueezeN (k + 1)).isSome = true := hpre.2
          simp only [DomainTag.IOPattern.stepSqueezeN] at hrem
          cases hstep : st.remaining.stepSqueeze with
          | none => simp [hstep] at hrem
          | some rem' =>
              simp only [hstep] at hrem
              refine ⟨⟨trivial, by simp [squeezeFieldSpec, evalShape, Shape.map, TranscriptState.map, hstep]⟩,
                fun r1 m _ hr1 => cwp_bind_le _ _ _ (.complete h env) m ?_⟩
              have hrem1 : r1.2.remaining = rem' := by
                simpa [squeezeFieldSpec, evalShape, Shape.map, TranscriptState.map, squeezeFieldWith_remaining, hstep] using congrArg (fun p => p.2.remaining) hr1
              have hih := (ih r1.2).le_wp (.complete h env) m ⟨trivial, by simpa [squeezeFieldsSpec, evalShape, Shape.map, TranscriptState.map, hrem1] using hrem⟩
              rw [wp_circuit_eq] at hih; intro hh; obtain ⟨hc, hrec⟩ := hih hh; refine ⟨hc, ?_⟩
              dsimp only; rw [cwp_pure_eq]; exact combineEval env r1 _ hr1 hrec
      | causal b =>
          refine ⟨hpre, fun r1 m _ hr1 => cwp_bind_le _ _ _ (.causal b) m ?_⟩
          have hih := (ih r1.2).le_wp (.causal b) m hr1.2; rw [wp_circuit_eq] at hih
          have hwfOut (m2 : Nat) (h12 : m ≤ m2) (r2 : Vector (Lin F) k × TranscriptState rate (Lin F))
              (h2 : (∀ (i : Nat) (hi : i < k), r2.1[i].wfBelow b m2) ∧ AllWires.all (Lin.wfBelow b m2) r2.2) :
              (∀ (i : Nat) (hi : i < k + 1), (Vector.ofFn fun j : Fin (k + 1) =>
                if h : j.val = 0 then r1.1 else r2.1[j.val - 1]'(by omega))[i].wfBelow b m2) ∧
                AllWires.all (Lin.wfBelow b m2) r2.2 :=
            ⟨fun i hi => by
              simp only [Vector.getElem_ofFn]; split_ifs
              · exact hr1.1.mono h12
              · exact h2.1 (i - 1) (by omega), h2.2⟩
          cases b with
          | false => obtain ⟨hc, hrec⟩ := hih; refine ⟨hc, ?_⟩; dsimp only; rw [cwp_pure_eq]; exact hwfOut _ (Nat.le_add_right m _) _ hrec
          | true => obtain ⟨hnp, hc, hrec⟩ := hih; refine ⟨hnp, hc, ?_⟩; dsimp only; rw [cwp_pure_eq]; exact hwfOut _ (Nat.le_add_right m _) _ hrec

/-! ## Concrete Poseidon-backed Transcript Corollaries (D12) -/

theorem absorbFieldGadget_relocVerified {rate : Nat} (hr : 0 < rate) (params : PoseidonParams F (rate + 1)) (materializePeriod : Nat := 1) :
    (absorbFieldSpec (F := F) (H := H) hr (poseidonPerm params)).RelocVerified
      (fun stx => absorbFieldGadget (F := F) (H := H) hr params stx.1 stx.2 materializePeriod) :=
  absorbFieldGadgetWith_relocVerified hr (poseidonPermGadget_relocVerified params materializePeriod)
theorem absorbFieldsGadget_relocVerified {rate : Nat} (hr : 0 < rate) (params : PoseidonParams F (rate + 1)) (materializePeriod : Nat := 1) :
    (absorbFieldsSpec (F := F) (H := H) hr (poseidonPerm params)).RelocVerified
      (fun stxs => absorbFieldsGadget (F := F) (H := H) hr params stxs.1 stxs.2 materializePeriod) :=
  absorbFieldsGadgetWith_relocVerified hr (poseidonPermGadget_relocVerified params materializePeriod)
theorem absorbPointGadget_relocVerified {rate : Nat} (hr : 0 < rate) (params : PoseidonParams F (rate + 1)) (materializePeriod : Nat := 1) :
    (absorbPointSpec (F := F) (H := H) hr (poseidonPerm params)).RelocVerified
      (fun stp => absorbPointGadget (F := F) (H := H) hr params stp.1 stp.2 materializePeriod) :=
  absorbPointGadgetWith_relocVerified hr (poseidonPermGadget_relocVerified params materializePeriod)
theorem absorbPtrGadget_relocVerified {rate : Nat} (hr : 0 < rate) (params : PoseidonParams F (rate + 1)) (materializePeriod : Nat := 1) :
    (absorbPtrSpec (F := F) (H := H) hr (poseidonPerm params)).RelocVerified
      (fun stp => absorbPtrGadget (F := F) (H := H) hr params stp.1 stp.2 materializePeriod) :=
  absorbPtrGadgetWith_relocVerified hr (poseidonPermGadget_relocVerified params materializePeriod)
theorem absorbLimbsGadget_relocVerified {rate k : Nat} (hr : 0 < rate) (params : PoseidonParams F (rate + 1)) (materializePeriod : Nat := 1) :
    (absorbLimbsSpec (F := F) (H := H) (k := k) hr (poseidonPerm params)).RelocVerified
      (fun stx => absorbLimbsGadget (F := F) (H := H) hr params stx.1 stx.2 materializePeriod) :=
  absorbLimbsGadgetWith_relocVerified hr (poseidonPermGadget_relocVerified params materializePeriod)
theorem squeezeFieldGadget_relocVerified {rate : Nat} (hr : 0 < rate) (params : PoseidonParams F (rate + 1)) (materializePeriod : Nat := 1) :
    (squeezeFieldSpec (F := F) (H := H) hr (poseidonPerm params)).RelocVerified
      (fun st => squeezeFieldGadget (F := F) (H := H) hr params st materializePeriod) :=
  squeezeFieldGadgetWith_relocVerified hr (poseidonPermGadget_relocVerified params materializePeriod)
theorem squeezeFieldsGadget_relocVerified {rate : Nat} (hr : 0 < rate) (params : PoseidonParams F (rate + 1)) (k : Nat) (materializePeriod : Nat := 1) :
    (squeezeFieldsSpec (F := F) (H := H) hr (poseidonPerm params) k).RelocVerified
      (Out := Both (Vec k) (TranscriptState rate))
      (fun st => squeezeFieldsGadget (F := F) (H := H) hr params k st materializePeriod) :=
  squeezeFieldsGadgetWith_relocVerified hr (poseidonPermGadget_relocVerified params materializePeriod) k

end Transcript
end Lurk
