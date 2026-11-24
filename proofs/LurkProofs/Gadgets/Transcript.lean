module

public import LurkProofs.Field
public import LurkProofs.Tactics
public import LurkProofs.Gadgets.Poseidon
public import Lurk.Gadgets.Transcript

/-!
# Verification of Poseidon-Sponge Fiat-Shamir Transcript Gadgets

Proves `Spec`, `Sound`, `Complete`, and `Implements` for every operation in
`Lurk.Gadgets.Transcript`:
* `initPatternLin`, `addLaneLin` (0 constraints);
* `absorbFieldGadgetWith` / `absorbFieldsGadgetWith`;
* `absorbPointGadgetWith` (for Nova `CurvePoint (Lin F)` commitments);
* `absorbPtrGadgetWith` (for Lurk `Ptr (Lin F)` values);
* `squeezeFieldGadgetWith` / `squeezeFieldsGadgetWith`.

Every `*With` theorem is proved compositionally against an arbitrary permutation gadget `perm`
implementing `permSpec nativePerm` (defined in `LurkProofs.Gadgets.Poseidon`, docs/decisions.md D12),
with concrete Poseidon corollaries instantiated via `poseidonPermGadget_implements`.
-/

@[expose] public section

namespace Lurk

namespace Transcript

variable {F H : Type} [FieldModel F]

/-- Alias for `Lurk.permSpec`: generic specification for any width-`t` permutation gadget matching
`nativePerm`. -/
abbrev permSpec {t : Nat} (nativePerm : Vector F t → Vector F t) :
    Spec F H (Vec t) (Vec t) :=
  Lurk.permSpec nativePerm

/-! ## Zero-constraint helpers (`initPatternLin`, `addLaneLin`) -/

@[simp] theorem eval_initPatternLin {rate : Nat} (env : Env F)
    (pat : DomainTag.IOPattern) (domainSep : UInt32 := 0) :
    evalShape (In := TranscriptState rate) env
        (initPatternLin (F := F) (rate := rate) pat domainSep) =
      initPattern (rate := rate) pat domainSep := by
  refine TranscriptState.ext ?_ rfl rfl rfl
  simp only [initPatternLin, initPattern]
  ext i hi
  by_cases hi0 : i = 0 <;> simp [hi0]

/-- Specification for `initPatternGadget`: initializes a SAFE pattern-bound transcript matching
native `initPattern pat domainSep`. -/
def initPatternSpec (rate : Nat) (pat : DomainTag.IOPattern) (domainSep : UInt32 := 0) :
    Spec F H UnitShape (TranscriptState rate) where
  post _ out := out = initPattern (rate := rate) pat domainSep

theorem initPatternGadget_valid_of_constraintsHold {rate : Nat} (pat : DomainTag.IOPattern)
    (domainSep : UInt32 := 0) (n : Nat) (env : Env F)
    (hc : ConstraintsHold env ((initPatternGadget (F := F) (H := H) (rate := rate) pat domainSep).ops n)) :
    pat.valid = true := by
  by_cases hg : pat.valid = true
  · exact hg
  · have hgF : pat.valid = false := Bool.eq_false_iff.mpr hg
    simp only [initPatternGadget, hgF, guard_false] at hc
    circuit_simp at hc

theorem initPatternGadget_sound {rate : Nat} (pat : DomainTag.IOPattern)
    (domainSep : UInt32 := 0) :
    Sound (In := UnitShape) (Out := TranscriptState rate)
      (fun _ => initPatternGadget (F := F) (H := H) pat domainSep)
      (initPatternSpec rate pat domainSep) := by
  intro n env _ _ hc
  have hg := initPatternGadget_valid_of_constraintsHold (F := F) (H := H) (rate := rate)
    pat domainSep n env hc
  simpa [initPatternSpec, initPatternGadget, hg, guard_true] using
    eval_initPatternLin (F := F) (rate := rate) env pat domainSep

theorem initPatternGadget_complete {rate : Nat} (pat : DomainTag.IOPattern)
    (hpat : pat.valid = true) (domainSep : UInt32 := 0) :
    Complete (In := UnitShape) (Out := TranscriptState rate)
      (fun _ => initPatternGadget (F := F) (H := H) pat domainSep)
      (initPatternSpec rate pat domainSep) := by
  intro n h env _ _ _ _
  circuit_simp [initPatternGadget, hpat]

theorem initPatternGadget_implements {rate : Nat} (pat : DomainTag.IOPattern)
    (hpat : pat.valid = true) (domainSep : UInt32 := 0) :
    Implements (In := UnitShape) (Out := TranscriptState rate)
      (fun _ => initPatternGadget (F := F) (H := H) pat domainSep)
      (initPatternSpec rate pat domainSep) :=
  ⟨initPatternGadget_sound pat domainSep, initPatternGadget_complete pat hpat domainSep⟩

/-- Specification for `finishGadget`: asserts that every operation in the transcript's declared
SAFE `IOPattern` has been consumed (`st.remaining.isEmpty = true`, AUD-36). -/
def finishSpec {rate : Nat} : AssertSpec F H (TranscriptState rate) where
  prop st := st.remaining.isEmpty = true

theorem finishGadget_sound {rate : Nat} :
    AssertSpec.Sound (finishSpec (F := F) (H := H) (rate := rate))
      (finishGadget (F := F) (H := H) (rate := rate)) := by
  intro n env st _ hc
  by_cases hg : st.remaining.isEmpty = true
  · simpa [finishSpec] using hg
  · have hgF : st.remaining.isEmpty = false := Bool.eq_false_iff.mpr hg
    simp only [finishGadget, constraintsHold_scope, hgF, guard_false] at hc
    circuit_simp at hc

theorem finishGadget_complete {rate : Nat} :
    AssertSpec.Complete (finishSpec (F := F) (H := H) (rate := rate))
      (finishGadget (F := F) (H := H) (rate := rate)) := by
  intro n h env st _ hprop _ _
  have hg : st.remaining.isEmpty = true := by simpa [finishSpec] using hprop
  circuit_simp [finishGadget, hg]

theorem finishGadget_implements {rate : Nat} :
    AssertSpec.Implements (finishSpec (F := F) (H := H) (rate := rate))
      (finishGadget (F := F) (H := H) (rate := rate)) :=
  ⟨finishGadget_sound, finishGadget_complete⟩

theorem eval_addLaneLin {rate : Nat} (env : Env F)
    (v : Vector (Lin F) (rate + 1)) (idx : Nat) (x : Lin F) :
    (addLaneLin v idx x).map (Lin.eval env) = addLane (v.map (Lin.eval env)) idx (x.eval env) := by
  ext i hi
  by_cases hidx : i = idx <;> simp [addLaneLin, addLane, hidx]

/-! ## Single-element absorption (`absorbFieldGadgetWith`) -/

omit [FieldModel F] in
theorem output_absorbFieldGadgetWith_remaining [PrimeField F] {rate : Nat} (hr : 0 < rate)
    (perm : Vector (Lin F) (rate + 1) → Circuit F H (Vector (Lin F) (rate + 1)))
    (st : TranscriptState rate (Lin F)) (x : Lin F) (n : Nat) :
    ((absorbFieldGadgetWith hr perm st x).output n).remaining =
      st.remaining.stepAbsorb.getD [] := by
  dsimp only [absorbFieldGadgetWith]
  cases st.remaining.stepAbsorb.isSome <;>
    circuit_simp <;>
    split_ifs <;> simp

/-- Specification for `absorbFieldGadgetWith`: exact agreement with native `absorbFieldWith`,
with completeness requiring the declared SAFE `IOPattern` to expect an `absorb` (AUD-36). -/
def absorbFieldSpec {rate : Nat} (hr : 0 < rate)
    (nativePerm : Vector F (rate + 1) → Vector F (rate + 1)) :
    Spec F H (Both (TranscriptState rate) Single) (TranscriptState rate) where
  advice _ stx := stx.1.remaining.stepAbsorb.isSome = true
  post stx out := out = absorbFieldWith hr nativePerm stx.1 stx.2

theorem absorbFieldGadgetWith_stepAbsorb_of_constraintsHold {rate : Nat} (hr : 0 < rate)
    (perm : Vector (Lin F) (rate + 1) → Circuit F H (Vector (Lin F) (rate + 1)))
    (st : TranscriptState rate (Lin F)) (x : Lin F) (n : Nat) (env : Env F)
    (hc : ConstraintsHold env ((absorbFieldGadgetWith hr perm st x).ops n)) :
    st.remaining.stepAbsorb.isSome = true := by
  by_cases hrem : st.remaining.stepAbsorb.isSome = true
  · exact hrem
  · have hremF : st.remaining.stepAbsorb.isSome = false := Bool.eq_false_iff.mpr hrem
    dsimp only [absorbFieldGadgetWith] at hc
    simp only [constraintsHold_scope, hremF, guard_false] at hc
    circuit_simp at hc

theorem absorbFieldGadgetWith_sound {rate : Nat} (hr : 0 < rate)
    {nativePerm : Vector F (rate + 1) → Vector F (rate + 1)}
    {perm : Vector (Lin F) (rate + 1) → Circuit F H (Vector (Lin F) (rate + 1))}
    (hs : Sound (In := fun α => Vector α (rate + 1)) (Out := fun α => Vector α (rate + 1))
      perm (permSpec nativePerm)) :
    Sound (In := Both (TranscriptState rate) Single) (Out := TranscriptState rate)
      (fun stx => absorbFieldGadgetWith hr perm stx.1 stx.2)
      (absorbFieldSpec hr nativePerm) := by
  intro n env ⟨st, x⟩ _ hc
  have hrem := absorbFieldGadgetWith_stepAbsorb_of_constraintsHold hr perm st x n env hc
  by_cases hcond : (st.squeezing || decide (rate ≤ st.pos)) = true
  · simp only [absorbFieldGadgetWith, hrem, guard_true, hcond, ↓reduceIte] at hc
    circuit_simp at hc
    have hperm := hs n env st.state trivial hc
    simp only [permSpec, evalShape_vec] at hperm
    simp only [absorbFieldSpec, absorbFieldWith, absorbFieldGadgetWith, evalShape_both,
      evalShape_transcriptState, evalShape_single, hrem, guard_true, hcond, ↓reduceIte]
    circuit_simp
    refine TranscriptState.ext ?_ rfl rfl rfl
    rw [eval_addLaneLin, hperm]
  · have hcondF : (st.squeezing || decide (rate ≤ st.pos)) = false :=
      Bool.eq_false_iff.mpr hcond
    simp only [absorbFieldSpec, absorbFieldWith, absorbFieldGadgetWith, evalShape_both,
      evalShape_transcriptState, evalShape_single, hrem, guard_true, hcondF, Bool.false_eq_true,
      ↓reduceIte]
    circuit_simp
    refine TranscriptState.ext ?_ rfl rfl rfl
    rw [eval_addLaneLin]

theorem absorbFieldGadgetWith_complete {rate : Nat} (hr : 0 < rate)
    {nativePerm : Vector F (rate + 1) → Vector F (rate + 1)}
    {perm : Vector (Lin F) (rate + 1) → Circuit F H (Vector (Lin F) (rate + 1))}
    (hc : Complete (In := fun α => Vector α (rate + 1)) (Out := fun α => Vector α (rate + 1))
      perm (permSpec nativePerm)) :
    Complete (In := Both (TranscriptState rate) Single) (Out := TranscriptState rate)
      (fun stx => absorbFieldGadgetWith hr perm stx.1 stx.2)
      (absorbFieldSpec hr nativePerm) := by
  intro n h env ⟨st, x⟩ _ hadv hh
  have hrem : st.remaining.stepAbsorb.isSome = true := by
    simpa [absorbFieldSpec] using hadv
  by_cases hcond : (st.squeezing || decide (rate ≤ st.pos)) = true
  · simp only [absorbFieldGadgetWith, hrem, guard_true, hcond, ↓reduceIte] at hh ⊢
    circuit_simp at hh ⊢
    exact hc n h env st.state trivial trivial hh
  · have hcondF : (st.squeezing || decide (rate ≤ st.pos)) = false :=
      Bool.eq_false_iff.mpr hcond
    simp only [absorbFieldGadgetWith, hrem, guard_true, hcondF, Bool.false_eq_true, ↓reduceIte]
    circuit_simp

theorem absorbFieldGadgetWith_implements {rate : Nat} (hr : 0 < rate)
    {nativePerm : Vector F (rate + 1) → Vector F (rate + 1)}
    {perm : Vector (Lin F) (rate + 1) → Circuit F H (Vector (Lin F) (rate + 1))}
    (hi : Implements (In := fun α => Vector α (rate + 1)) (Out := fun α => Vector α (rate + 1))
      perm (permSpec nativePerm)) :
    Implements (In := Both (TranscriptState rate) Single) (Out := TranscriptState rate)
      (fun stx => absorbFieldGadgetWith hr perm stx.1 stx.2)
      (absorbFieldSpec hr nativePerm) :=
  ⟨absorbFieldGadgetWith_sound hr hi.sound, absorbFieldGadgetWith_complete hr hi.complete⟩

/-! ## Multi-element absorption (`absorbFieldsGadgetWith`) -/

theorem absorbFieldsGadgetWith_sound {rate : Nat} (hr : 0 < rate)
    {nativePerm : Vector F (rate + 1) → Vector F (rate + 1)}
    {perm : Vector (Lin F) (rate + 1) → Circuit F H (Vector (Lin F) (rate + 1))}
    (hs : Sound (In := fun α => Vector α (rate + 1)) (Out := fun α => Vector α (rate + 1))
      perm (permSpec nativePerm)) :
    ∀ (xs : List (Lin F)) (st : TranscriptState rate (Lin F)) (n : Nat) (env : Env F),
      ConstraintsHold env ((absorbFieldsGadgetWith hr perm st xs).ops n) →
      evalShape (In := TranscriptState rate) env
          ((absorbFieldsGadgetWith hr perm st xs).output n) =
        absorbFieldsWith hr nativePerm
          (evalShape (In := TranscriptState rate) env st) (xs.map (Lin.eval env))
  | [], st, _, _, _ => by
      simp [absorbFieldsGadgetWith, absorbFieldsWith]
  | x :: xs, st, n, env, hc => by
      circuit_simp [absorbFieldsGadgetWith] at hc
      obtain ⟨h1C, hrestC⟩ := hc
      have h1 := absorbFieldGadgetWith_sound hr hs n env (st, x) trivial h1C
      simp only [absorbFieldSpec, evalShape_both, evalShape_single] at h1
      have hrest := absorbFieldsGadgetWith_sound hr hs xs _
        (n + (absorbFieldGadgetWith hr perm st x).size n) env hrestC
      simp only [absorbFieldsGadgetWith, absorbFieldsWith, List.map_cons]
      circuit_simp
      rw [hrest, h1]

theorem absorbFieldsGadgetWith_complete {rate : Nat} (hr : 0 < rate)
    {nativePerm : Vector F (rate + 1) → Vector F (rate + 1)}
    {perm : Vector (Lin F) (rate + 1) → Circuit F H (Vector (Lin F) (rate + 1))}
    (hc : Complete (In := fun α => Vector α (rate + 1)) (Out := fun α => Vector α (rate + 1))
      perm (permSpec nativePerm)) :
    ∀ (xs : List (Lin F)) (st : TranscriptState rate (Lin F)) (n : Nat) (h : H) (env : Env F),
      (st.remaining.stepAbsorbN xs.length).isSome = true →
      Honest h env n ((absorbFieldsGadgetWith hr perm st xs).ops n) →
      ConstraintsHold env ((absorbFieldsGadgetWith hr perm st xs).ops n)
  | [], _, _, _, _, _, _ => by circuit_simp [absorbFieldsGadgetWith]
  | x :: xs, st, n, h, env, hrem, hh => by
      simp only [List.length_cons, DomainTag.IOPattern.stepAbsorbN] at hrem
      cases hstep : st.remaining.stepAbsorb with
      | none => simp [hstep] at hrem
      | some rem' =>
          simp only [hstep] at hrem
          have hstepSome : st.remaining.stepAbsorb.isSome = true := by simp [hstep]
          circuit_simp [absorbFieldsGadgetWith] at hh ⊢
          obtain ⟨h1H, hrestH⟩ := hh
          have hremOut : ((absorbFieldGadgetWith hr perm st x).output n).remaining = rem' := by
            rw [output_absorbFieldGadgetWith_remaining, hstep]; rfl
          exact ⟨absorbFieldGadgetWith_complete hr hc n h env (st, x) trivial
              (by simpa [absorbFieldSpec] using hstepSome) h1H,
            absorbFieldsGadgetWith_complete hr hc xs _ _ h env (by simpa [hremOut] using hrem) hrestH⟩

/-- Specification for `absorbFieldsGadgetWith`: exact agreement with native `absorbFieldsWith`,
with completeness requiring the declared SAFE `IOPattern` to allow `xs.length` absorbs (AUD-36). -/
def absorbFieldsSpec {rate : Nat} (hr : 0 < rate)
    (nativePerm : Vector F (rate + 1) → Vector F (rate + 1)) :
    Spec F H (Both (TranscriptState rate) (ListOf Single)) (TranscriptState rate) where
  advice _ stxs := (stxs.1.remaining.stepAbsorbN stxs.2.length).isSome = true
  post stxs out := out = absorbFieldsWith hr nativePerm stxs.1 stxs.2

theorem absorbFieldsGadgetWith_soundSpec {rate : Nat} (hr : 0 < rate)
    {nativePerm : Vector F (rate + 1) → Vector F (rate + 1)}
    {perm : Vector (Lin F) (rate + 1) → Circuit F H (Vector (Lin F) (rate + 1))}
    (hs : Sound (In := fun α => Vector α (rate + 1)) (Out := fun α => Vector α (rate + 1))
      perm (permSpec nativePerm)) :
    Sound (In := Both (TranscriptState rate) (ListOf Single)) (Out := TranscriptState rate)
      (fun stxs => absorbFieldsGadgetWith hr perm stxs.1 stxs.2)
      (absorbFieldsSpec hr nativePerm) := by
  intro n env ⟨st, xs⟩ _ hc
  have h := absorbFieldsGadgetWith_sound hr hs xs st n env hc
  simpa [absorbFieldsSpec, evalShape, Shape.map] using h

theorem absorbFieldsGadgetWith_completeSpec {rate : Nat} (hr : 0 < rate)
    {nativePerm : Vector F (rate + 1) → Vector F (rate + 1)}
    {perm : Vector (Lin F) (rate + 1) → Circuit F H (Vector (Lin F) (rate + 1))}
    (hc : Complete (In := fun α => Vector α (rate + 1)) (Out := fun α => Vector α (rate + 1))
      perm (permSpec nativePerm)) :
    Complete (In := Both (TranscriptState rate) (ListOf Single)) (Out := TranscriptState rate)
      (fun stxs => absorbFieldsGadgetWith hr perm stxs.1 stxs.2)
      (absorbFieldsSpec hr nativePerm) := by
  intro n h env ⟨st, xs⟩ _ hadv hh
  have hrem : (st.remaining.stepAbsorbN xs.length).isSome = true := by
    simpa [absorbFieldsSpec, evalShape, Shape.map, TranscriptState.map] using hadv
  exact absorbFieldsGadgetWith_complete hr hc xs st n h env hrem hh

theorem absorbFieldsGadgetWith_implements {rate : Nat} (hr : 0 < rate)
    {nativePerm : Vector F (rate + 1) → Vector F (rate + 1)}
    {perm : Vector (Lin F) (rate + 1) → Circuit F H (Vector (Lin F) (rate + 1))}
    (hi : Implements (In := fun α => Vector α (rate + 1)) (Out := fun α => Vector α (rate + 1))
      perm (permSpec nativePerm)) :
    Implements (In := Both (TranscriptState rate) (ListOf Single)) (Out := TranscriptState rate)
      (fun stxs => absorbFieldsGadgetWith hr perm stxs.1 stxs.2)
      (absorbFieldsSpec hr nativePerm) :=
  ⟨absorbFieldsGadgetWith_soundSpec hr hi.sound, absorbFieldsGadgetWith_completeSpec hr hi.complete⟩

/-! ## Curve-point and pointer absorption (`absorbPointGadgetWith`, `absorbPtrGadgetWith`) -/

/-- Specification for `absorbPointGadgetWith`: exact agreement with native `absorbPointWith`,
with completeness requiring 3 remaining absorbs in the declared SAFE `IOPattern` (AUD-36). -/
def absorbPointSpec {rate : Nat} (hr : 0 < rate)
    (nativePerm : Vector F (rate + 1) → Vector F (rate + 1)) :
    Spec F H (Both (TranscriptState rate) CurvePoint) (TranscriptState rate) where
  advice _ stp := (stp.1.remaining.stepAbsorbN 3).isSome = true
  post stp out := out = absorbPointWith hr nativePerm stp.1 stp.2

theorem absorbPointGadgetWith_sound {rate : Nat} (hr : 0 < rate)
    {nativePerm : Vector F (rate + 1) → Vector F (rate + 1)}
    {perm : Vector (Lin F) (rate + 1) → Circuit F H (Vector (Lin F) (rate + 1))}
    (hs : Sound (In := fun α => Vector α (rate + 1)) (Out := fun α => Vector α (rate + 1))
      perm (permSpec nativePerm)) :
    Sound (In := Both (TranscriptState rate) CurvePoint) (Out := TranscriptState rate)
      (fun stp => absorbPointGadgetWith hr perm stp.1 stp.2)
      (absorbPointSpec hr nativePerm) := by
  intro n env ⟨st, p⟩ _ hc
  circuit_simp [absorbPointGadgetWith] at hc
  have h := absorbFieldsGadgetWith_sound hr hs [p.x, p.y, p.isInf] st n env hc
  simpa [absorbPointSpec, absorbPointWith, absorbPointGadgetWith] using h

theorem absorbPointGadgetWith_complete {rate : Nat} (hr : 0 < rate)
    {nativePerm : Vector F (rate + 1) → Vector F (rate + 1)}
    {perm : Vector (Lin F) (rate + 1) → Circuit F H (Vector (Lin F) (rate + 1))}
    (hc : Complete (In := fun α => Vector α (rate + 1)) (Out := fun α => Vector α (rate + 1))
      perm (permSpec nativePerm)) :
    Complete (In := Both (TranscriptState rate) CurvePoint) (Out := TranscriptState rate)
      (fun stp => absorbPointGadgetWith hr perm stp.1 stp.2)
      (absorbPointSpec hr nativePerm) := by
  intro n h env ⟨st, p⟩ _ hadv hh
  circuit_simp [absorbPointGadgetWith] at hh ⊢
  have hrem : (st.remaining.stepAbsorbN 3).isSome = true := by
    simpa [absorbPointSpec] using hadv
  exact absorbFieldsGadgetWith_complete hr hc [p.x, p.y, p.isInf] st n h env hrem hh

theorem absorbPointGadgetWith_implements {rate : Nat} (hr : 0 < rate)
    {nativePerm : Vector F (rate + 1) → Vector F (rate + 1)}
    {perm : Vector (Lin F) (rate + 1) → Circuit F H (Vector (Lin F) (rate + 1))}
    (hi : Implements (In := fun α => Vector α (rate + 1)) (Out := fun α => Vector α (rate + 1))
      perm (permSpec nativePerm)) :
    Implements (In := Both (TranscriptState rate) CurvePoint) (Out := TranscriptState rate)
      (fun stp => absorbPointGadgetWith hr perm stp.1 stp.2)
      (absorbPointSpec hr nativePerm) :=
  ⟨absorbPointGadgetWith_sound hr hi.sound, absorbPointGadgetWith_complete hr hi.complete⟩

/-- Specification for `absorbLimbsGadgetWith`: exact agreement with native `absorbLimbsWith`,
with completeness requiring `k` remaining absorbs in the declared SAFE `IOPattern` (AUD-36). -/
def absorbLimbsSpec {rate k : Nat} (hr : 0 < rate)
    (nativePerm : Vector F (rate + 1) → Vector F (rate + 1)) :
    Spec F H (Both (TranscriptState rate) (Limbs k)) (TranscriptState rate) where
  advice _ stx := (stx.1.remaining.stepAbsorbN k).isSome = true
  post stx out := out = absorbLimbsWith hr nativePerm stx.1 stx.2

theorem absorbLimbsGadgetWith_sound {rate k : Nat} (hr : 0 < rate)
    {nativePerm : Vector F (rate + 1) → Vector F (rate + 1)}
    {perm : Vector (Lin F) (rate + 1) → Circuit F H (Vector (Lin F) (rate + 1))}
    (hs : Sound (In := fun α => Vector α (rate + 1)) (Out := fun α => Vector α (rate + 1))
      perm (permSpec nativePerm)) :
    Sound (In := Both (TranscriptState rate) (Limbs k)) (Out := TranscriptState rate)
      (fun stx => absorbLimbsGadgetWith hr perm stx.1 stx.2)
      (absorbLimbsSpec hr nativePerm) := by
  intro n env ⟨st, x⟩ _ hc
  circuit_simp [absorbLimbsGadgetWith] at hc
  have h := absorbFieldsGadgetWith_sound hr hs x.limbs.toList st n env hc
  simpa [absorbLimbsSpec, absorbLimbsWith, absorbLimbsGadgetWith, Vector.toList_map] using h

theorem absorbLimbsGadgetWith_complete {rate k : Nat} (hr : 0 < rate)
    {nativePerm : Vector F (rate + 1) → Vector F (rate + 1)}
    {perm : Vector (Lin F) (rate + 1) → Circuit F H (Vector (Lin F) (rate + 1))}
    (hc : Complete (In := fun α => Vector α (rate + 1)) (Out := fun α => Vector α (rate + 1))
      perm (permSpec nativePerm)) :
    Complete (In := Both (TranscriptState rate) (Limbs k)) (Out := TranscriptState rate)
      (fun stx => absorbLimbsGadgetWith hr perm stx.1 stx.2)
      (absorbLimbsSpec hr nativePerm) := by
  intro n h env ⟨st, x⟩ _ hadv hh
  circuit_simp [absorbLimbsGadgetWith] at hh ⊢
  have hrem : (st.remaining.stepAbsorbN x.limbs.toList.length).isSome = true := by
    simpa [absorbLimbsSpec] using hadv
  exact absorbFieldsGadgetWith_complete hr hc x.limbs.toList st n h env hrem hh

theorem absorbLimbsGadgetWith_implements {rate k : Nat} (hr : 0 < rate)
    {nativePerm : Vector F (rate + 1) → Vector F (rate + 1)}
    {perm : Vector (Lin F) (rate + 1) → Circuit F H (Vector (Lin F) (rate + 1))}
    (hi : Implements (In := fun α => Vector α (rate + 1)) (Out := fun α => Vector α (rate + 1))
      perm (permSpec nativePerm)) :
    Implements (In := Both (TranscriptState rate) (Limbs k)) (Out := TranscriptState rate)
      (fun stx => absorbLimbsGadgetWith hr perm stx.1 stx.2)
      (absorbLimbsSpec hr nativePerm) :=
  ⟨absorbLimbsGadgetWith_sound hr hi.sound, absorbLimbsGadgetWith_complete hr hi.complete⟩

/-- Specification for `absorbPtrGadgetWith`: exact agreement with native `absorbPtrWith`,
with completeness requiring 2 remaining absorbs in the declared SAFE `IOPattern` (AUD-36). -/
def absorbPtrSpec {rate : Nat} (hr : 0 < rate)
    (nativePerm : Vector F (rate + 1) → Vector F (rate + 1)) :
    Spec F H (Both (TranscriptState rate) Ptr) (TranscriptState rate) where
  advice _ stp := (stp.1.remaining.stepAbsorbN 2).isSome = true
  post stp out := out = absorbPtrWith hr nativePerm stp.1 stp.2

theorem absorbPtrGadgetWith_sound {rate : Nat} (hr : 0 < rate)
    {nativePerm : Vector F (rate + 1) → Vector F (rate + 1)}
    {perm : Vector (Lin F) (rate + 1) → Circuit F H (Vector (Lin F) (rate + 1))}
    (hs : Sound (In := fun α => Vector α (rate + 1)) (Out := fun α => Vector α (rate + 1))
      perm (permSpec nativePerm)) :
    Sound (In := Both (TranscriptState rate) Ptr) (Out := TranscriptState rate)
      (fun stp => absorbPtrGadgetWith hr perm stp.1 stp.2)
      (absorbPtrSpec hr nativePerm) := by
  intro n env ⟨st, p⟩ _ hc
  circuit_simp [absorbPtrGadgetWith] at hc
  have h := absorbFieldsGadgetWith_sound hr hs [p.tag, p.hash] st n env hc
  simpa [absorbPtrSpec, absorbPtrWith, absorbPtrGadgetWith] using h

theorem absorbPtrGadgetWith_complete {rate : Nat} (hr : 0 < rate)
    {nativePerm : Vector F (rate + 1) → Vector F (rate + 1)}
    {perm : Vector (Lin F) (rate + 1) → Circuit F H (Vector (Lin F) (rate + 1))}
    (hc : Complete (In := fun α => Vector α (rate + 1)) (Out := fun α => Vector α (rate + 1))
      perm (permSpec nativePerm)) :
    Complete (In := Both (TranscriptState rate) Ptr) (Out := TranscriptState rate)
      (fun stp => absorbPtrGadgetWith hr perm stp.1 stp.2)
      (absorbPtrSpec hr nativePerm) := by
  intro n h env ⟨st, p⟩ _ hadv hh
  circuit_simp [absorbPtrGadgetWith] at hh ⊢
  have hrem : (st.remaining.stepAbsorbN 2).isSome = true := by
    simpa [absorbPtrSpec] using hadv
  exact absorbFieldsGadgetWith_complete hr hc [p.tag, p.hash] st n h env hrem hh

theorem absorbPtrGadgetWith_implements {rate : Nat} (hr : 0 < rate)
    {nativePerm : Vector F (rate + 1) → Vector F (rate + 1)}
    {perm : Vector (Lin F) (rate + 1) → Circuit F H (Vector (Lin F) (rate + 1))}
    (hi : Implements (In := fun α => Vector α (rate + 1)) (Out := fun α => Vector α (rate + 1))
      perm (permSpec nativePerm)) :
    Implements (In := Both (TranscriptState rate) Ptr) (Out := TranscriptState rate)
      (fun stp => absorbPtrGadgetWith hr perm stp.1 stp.2)
      (absorbPtrSpec hr nativePerm) :=
  ⟨absorbPtrGadgetWith_sound hr hi.sound, absorbPtrGadgetWith_complete hr hi.complete⟩

/-! ## Squeezing challenges (`squeezeFieldGadgetWith`, `squeezeFieldsGadgetWith`) -/

omit [FieldModel F] in
theorem output_squeezeFieldGadgetWith_remaining [PrimeField F] {rate : Nat} (hr : 0 < rate)
    (perm : Vector (Lin F) (rate + 1) → Circuit F H (Vector (Lin F) (rate + 1)))
    (st : TranscriptState rate (Lin F)) (n : Nat) :
    ((squeezeFieldGadgetWith hr perm st).output n).2.remaining =
      st.remaining.stepSqueeze.getD [] := by
  dsimp only [squeezeFieldGadgetWith]
  cases st.remaining.stepSqueeze.isSome <;>
    circuit_simp <;>
    split_ifs <;> simp

/-- Specification for `squeezeFieldGadgetWith`: exact agreement with native `squeezeFieldWith`,
with completeness requiring the declared SAFE `IOPattern` to expect a `squeeze` (AUD-36). -/
def squeezeFieldSpec {rate : Nat} (hr : 0 < rate)
    (nativePerm : Vector F (rate + 1) → Vector F (rate + 1)) :
    Spec F H (TranscriptState rate) (Both Single (TranscriptState rate)) where
  advice _ st := st.remaining.stepSqueeze.isSome = true
  post st out := out = squeezeFieldWith hr nativePerm st

theorem squeezeFieldGadgetWith_stepSqueeze_of_constraintsHold {rate : Nat} (hr : 0 < rate)
    (perm : Vector (Lin F) (rate + 1) → Circuit F H (Vector (Lin F) (rate + 1)))
    (st : TranscriptState rate (Lin F)) (n : Nat) (env : Env F)
    (hc : ConstraintsHold env ((squeezeFieldGadgetWith hr perm st).ops n)) :
    st.remaining.stepSqueeze.isSome = true := by
  by_cases hrem : st.remaining.stepSqueeze.isSome = true
  · exact hrem
  · have hremF : st.remaining.stepSqueeze.isSome = false := Bool.eq_false_iff.mpr hrem
    dsimp only [squeezeFieldGadgetWith] at hc
    simp only [constraintsHold_scope, hremF, guard_false] at hc
    circuit_simp at hc

theorem squeezeFieldGadgetWith_sound {rate : Nat} (hr : 0 < rate)
    {nativePerm : Vector F (rate + 1) → Vector F (rate + 1)}
    {perm : Vector (Lin F) (rate + 1) → Circuit F H (Vector (Lin F) (rate + 1))}
    (hs : Sound (In := fun α => Vector α (rate + 1)) (Out := fun α => Vector α (rate + 1))
      perm (permSpec nativePerm)) :
    Sound (In := TranscriptState rate) (Out := Both Single (TranscriptState rate))
      (squeezeFieldGadgetWith hr perm)
      (squeezeFieldSpec hr nativePerm) := by
  intro n env st _ hc
  have hrem := squeezeFieldGadgetWith_stepSqueeze_of_constraintsHold hr perm st n env hc
  by_cases hcond : (!st.squeezing || decide (rate ≤ st.pos)) = true
  · simp only [squeezeFieldGadgetWith, hrem, guard_true, hcond, ↓reduceDIte] at hc
    circuit_simp at hc
    have hperm := hs n env st.state trivial hc
    simp only [permSpec, evalShape_vec] at hperm
    simp only [squeezeFieldSpec, squeezeFieldWith, squeezeFieldGadgetWith, evalShape_both,
      evalShape_transcriptState, evalShape_single, hrem, guard_true, hcond, ↓reduceDIte]
    circuit_simp
    have h1 := congrArg (fun v : Vector F (rate + 1) => v[1]'(by omega)) hperm
    simp only [Vector.getElem_map] at h1
    exact Prod.ext h1 (TranscriptState.ext hperm rfl rfl rfl)
  · have hcondF : (!st.squeezing || decide (rate ≤ st.pos)) = false :=
      Bool.eq_false_iff.mpr hcond
    simp only [squeezeFieldSpec, squeezeFieldWith, squeezeFieldGadgetWith, evalShape_both,
      evalShape_transcriptState, evalShape_single, hrem, guard_true, hcondF, Bool.false_eq_true,
      ↓reduceDIte]
    circuit_simp
    exact Prod.ext (by simp) (TranscriptState.ext rfl rfl rfl rfl)

theorem squeezeFieldGadgetWith_complete {rate : Nat} (hr : 0 < rate)
    {nativePerm : Vector F (rate + 1) → Vector F (rate + 1)}
    {perm : Vector (Lin F) (rate + 1) → Circuit F H (Vector (Lin F) (rate + 1))}
    (hc : Complete (In := fun α => Vector α (rate + 1)) (Out := fun α => Vector α (rate + 1))
      perm (permSpec nativePerm)) :
    Complete (In := TranscriptState rate) (Out := Both Single (TranscriptState rate))
      (squeezeFieldGadgetWith hr perm)
      (squeezeFieldSpec hr nativePerm) := by
  intro n h env st _ hadv hh
  have hrem : st.remaining.stepSqueeze.isSome = true := by
    simpa [squeezeFieldSpec] using hadv
  by_cases hcond : (!st.squeezing || decide (rate ≤ st.pos)) = true
  · simp only [squeezeFieldGadgetWith, hrem, guard_true, hcond, ↓reduceDIte] at hh ⊢
    circuit_simp at hh ⊢
    exact hc n h env st.state trivial trivial hh
  · have hcondF : (!st.squeezing || decide (rate ≤ st.pos)) = false :=
      Bool.eq_false_iff.mpr hcond
    simp only [squeezeFieldGadgetWith, hrem, guard_true, hcondF, Bool.false_eq_true, ↓reduceDIte]
    circuit_simp

theorem squeezeFieldGadgetWith_implements {rate : Nat} (hr : 0 < rate)
    {nativePerm : Vector F (rate + 1) → Vector F (rate + 1)}
    {perm : Vector (Lin F) (rate + 1) → Circuit F H (Vector (Lin F) (rate + 1))}
    (hi : Implements (In := fun α => Vector α (rate + 1)) (Out := fun α => Vector α (rate + 1))
      perm (permSpec nativePerm)) :
    Implements (In := TranscriptState rate) (Out := Both Single (TranscriptState rate))
      (squeezeFieldGadgetWith hr perm)
      (squeezeFieldSpec hr nativePerm) :=
  ⟨squeezeFieldGadgetWith_sound hr hi.sound, squeezeFieldGadgetWith_complete hr hi.complete⟩

/-- Specification for `squeezeFieldsGadgetWith`: exact agreement with native `squeezeFieldsWith`,
with completeness requiring `k` remaining squeezes in the declared SAFE `IOPattern` (AUD-36). -/
def squeezeFieldsSpec {rate : Nat} (hr : 0 < rate)
    (nativePerm : Vector F (rate + 1) → Vector F (rate + 1)) (k : Nat) :
    Spec F H (TranscriptState rate) (Both (fun α => Vector α k) (TranscriptState rate)) where
  advice _ st := (st.remaining.stepSqueezeN k).isSome = true
  post st out := out = squeezeFieldsWith hr nativePerm k st

theorem squeezeFieldsGadgetWith_sound {rate : Nat} (hr : 0 < rate)
    {nativePerm : Vector F (rate + 1) → Vector F (rate + 1)}
    {perm : Vector (Lin F) (rate + 1) → Circuit F H (Vector (Lin F) (rate + 1))}
    (hs : Sound (In := fun α => Vector α (rate + 1)) (Out := fun α => Vector α (rate + 1))
      perm (permSpec nativePerm)) :
    ∀ (k : Nat),
      Sound (In := TranscriptState rate) (Out := Both (fun α => Vector α k) (TranscriptState rate))
        (squeezeFieldsGadgetWith hr perm k) (squeezeFieldsSpec hr nativePerm k)
  | 0 => by
      intro n env st _ _
      simp only [squeezeFieldsSpec, squeezeFieldsWith, squeezeFieldsGadgetWith,
        Circuit.output_pure, evalShape_transcriptState]
      refine Prod.ext ?_ rfl
      ext i hi; omega
  | k + 1 => by
      intro n env st _ hc
      circuit_simp [squeezeFieldsGadgetWith] at hc
      obtain ⟨h1C, hrestC⟩ := hc
      have h1 := squeezeFieldGadgetWith_sound hr hs n env st trivial h1C
      simp only [squeezeFieldSpec, evalShape_both, evalShape_single] at h1
      have hrest := squeezeFieldsGadgetWith_sound hr hs k
        (n + (squeezeFieldGadgetWith hr perm st).size n) env
        ((squeezeFieldGadgetWith hr perm st).output n).2 trivial hrestC
      simp only [squeezeFieldsSpec, evalShape_both, evalShape_vec] at hrest
      simp only [squeezeFieldsSpec, squeezeFieldsWith, squeezeFieldsGadgetWith, evalShape_both,
        evalShape_vec]
      circuit_simp
      have h1_fst : (((squeezeFieldGadgetWith hr perm st).output n).1).eval env =
          (squeezeFieldWith hr nativePerm (evalShape (In := TranscriptState rate) env st)).1 :=
        congrArg Prod.fst h1
      have h1_snd : evalShape (In := TranscriptState rate) env
          (((squeezeFieldGadgetWith hr perm st).output n).2) =
          (squeezeFieldWith hr nativePerm (evalShape (In := TranscriptState rate) env st)).2 :=
        congrArg Prod.snd h1
      rw [h1_snd] at hrest
      have hrest_fst := congrArg Prod.fst hrest
      have hrest_snd := congrArg Prod.snd hrest
      refine Prod.ext ?_ hrest_snd
      ext i hi
      by_cases hi0 : i = 0
      · subst hi0; simp [h1_fst]
      · simp only [Vector.getElem_map, Vector.getElem_ofFn, hi0, ↓reduceDIte]
        have hi' := congrArg (fun v : Vector F k => v[i - 1]'(by omega)) hrest_fst
        simpa using hi'

theorem squeezeFieldsGadgetWith_complete {rate : Nat} (hr : 0 < rate)
    {nativePerm : Vector F (rate + 1) → Vector F (rate + 1)}
    {perm : Vector (Lin F) (rate + 1) → Circuit F H (Vector (Lin F) (rate + 1))}
    (hc : Complete (In := fun α => Vector α (rate + 1)) (Out := fun α => Vector α (rate + 1))
      perm (permSpec nativePerm)) :
    ∀ (k : Nat),
      Complete (In := TranscriptState rate)
        (Out := Both (fun α => Vector α k) (TranscriptState rate))
        (squeezeFieldsGadgetWith hr perm k) (squeezeFieldsSpec hr nativePerm k)
  | 0 => by
      intro n h env st _ _ _
      circuit_simp [squeezeFieldsGadgetWith]
  | k + 1 => by
      intro n h env st _ hadv hh
      have hrem : (st.remaining.stepSqueezeN (k + 1)).isSome = true := by
        simpa [squeezeFieldsSpec] using hadv
      simp only [DomainTag.IOPattern.stepSqueezeN] at hrem
      cases hstep : st.remaining.stepSqueeze with
      | none => simp [hstep] at hrem
      | some rem' =>
          simp only [hstep] at hrem
          have hstepSome : st.remaining.stepSqueeze.isSome = true := by simp [hstep]
          circuit_simp [squeezeFieldsGadgetWith] at hh ⊢
          obtain ⟨h1H, hrestH⟩ := hh
          have hremOut : ((squeezeFieldGadgetWith hr perm st).output n).2.remaining = rem' := by
            rw [output_squeezeFieldGadgetWith_remaining, hstep]; rfl
          exact ⟨squeezeFieldGadgetWith_complete hr hc n h env st trivial
              (by simpa [squeezeFieldSpec] using hstepSome) h1H,
            squeezeFieldsGadgetWith_complete hr hc k _ h env _ trivial
              (by simpa [squeezeFieldsSpec, hremOut] using hrem) hrestH⟩

theorem squeezeFieldsGadgetWith_implements {rate : Nat} (hr : 0 < rate)
    {nativePerm : Vector F (rate + 1) → Vector F (rate + 1)}
    {perm : Vector (Lin F) (rate + 1) → Circuit F H (Vector (Lin F) (rate + 1))}
    (hi : Implements (In := fun α => Vector α (rate + 1)) (Out := fun α => Vector α (rate + 1))
      perm (permSpec nativePerm)) (k : Nat) :
    Implements (In := TranscriptState rate)
      (Out := Both (fun α => Vector α k) (TranscriptState rate))
      (squeezeFieldsGadgetWith hr perm k) (squeezeFieldsSpec hr nativePerm k) :=
  ⟨squeezeFieldsGadgetWith_sound hr hi.sound k, squeezeFieldsGadgetWith_complete hr hi.complete k⟩

/-! ## Concrete Poseidon-backed Transcript Corollaries (D12) -/

private theorem poseidonPerm_implements_permSpec {t : Nat} (params : PoseidonParams F t)
    (materializePeriod : Nat := 1) :
    Implements (In := fun α => Vector α t) (Out := fun α => Vector α t)
      (fun s => poseidonPermGadget (F := F) (H := H) params s materializePeriod)
      (permSpec (poseidonPerm params)) :=
  ⟨poseidonPermGadget_sound params materializePeriod,
   poseidonPermGadget_complete params materializePeriod⟩

theorem absorbFieldGadget_implements {rate : Nat} (hr : 0 < rate)
    (params : PoseidonParams F (rate + 1)) (materializePeriod : Nat := 1) :
    Implements (In := Both (TranscriptState rate) Single) (Out := TranscriptState rate)
      (fun stx => absorbFieldGadget (F := F) (H := H) hr params stx.1 stx.2 materializePeriod)
      (absorbFieldSpec hr (poseidonPerm params)) :=
  absorbFieldGadgetWith_implements hr (poseidonPerm_implements_permSpec params materializePeriod)

theorem absorbFieldsGadget_sound {rate : Nat} (hr : 0 < rate)
    (params : PoseidonParams F (rate + 1)) (xs : List (Lin F))
    (st : TranscriptState rate (Lin F)) (materializePeriod : Nat := 1)
    (n : Nat) (env : Env F)
    (hc : ConstraintsHold env
      ((absorbFieldsGadget (H := H) hr params st xs materializePeriod).ops n)) :
    evalShape (In := TranscriptState rate) env
        ((absorbFieldsGadget (H := H) hr params st xs materializePeriod).output n) =
      absorbFields hr params
        (evalShape (In := TranscriptState rate) env st) (xs.map (Lin.eval env)) :=
  absorbFieldsGadgetWith_sound hr
    (poseidonPerm_implements_permSpec (F := F) (H := H) params materializePeriod).sound
    xs st n env hc

theorem absorbFieldsGadget_complete {rate : Nat} (hr : 0 < rate)
    (params : PoseidonParams F (rate + 1)) (xs : List (Lin F))
    (st : TranscriptState rate (Lin F)) (materializePeriod : Nat := 1)
    (n : Nat) (h : H) (env : Env F)
    (hrem : (st.remaining.stepAbsorbN xs.length).isSome = true)
    (hh : Honest h env n
      ((absorbFieldsGadget (H := H) hr params st xs materializePeriod).ops n)) :
    ConstraintsHold env
      ((absorbFieldsGadget (H := H) hr params st xs materializePeriod).ops n) :=
  absorbFieldsGadgetWith_complete hr
    (poseidonPerm_implements_permSpec (F := F) (H := H) params materializePeriod).complete
    xs st n h env hrem hh

theorem absorbPointGadget_implements {rate : Nat} (hr : 0 < rate)
    (params : PoseidonParams F (rate + 1)) (materializePeriod : Nat := 1) :
    Implements (In := Both (TranscriptState rate) CurvePoint) (Out := TranscriptState rate)
      (fun stp => absorbPointGadget (F := F) (H := H) hr params stp.1 stp.2 materializePeriod)
      (absorbPointSpec hr (poseidonPerm params)) :=
  absorbPointGadgetWith_implements hr (poseidonPerm_implements_permSpec params materializePeriod)

theorem absorbPtrGadget_implements {rate : Nat} (hr : 0 < rate)
    (params : PoseidonParams F (rate + 1)) (materializePeriod : Nat := 1) :
    Implements (In := Both (TranscriptState rate) Ptr) (Out := TranscriptState rate)
      (fun stp => absorbPtrGadget (F := F) (H := H) hr params stp.1 stp.2 materializePeriod)
      (absorbPtrSpec hr (poseidonPerm params)) :=
  absorbPtrGadgetWith_implements hr (poseidonPerm_implements_permSpec params materializePeriod)

theorem absorbLimbsGadget_implements {rate k : Nat} (hr : 0 < rate)
    (params : PoseidonParams F (rate + 1)) (materializePeriod : Nat := 1) :
    Implements (In := Both (TranscriptState rate) (Limbs k)) (Out := TranscriptState rate)
      (fun stx => absorbLimbsGadget (F := F) (H := H) hr params stx.1 stx.2 materializePeriod)
      (absorbLimbsSpec hr (poseidonPerm params)) :=
  absorbLimbsGadgetWith_implements hr (poseidonPerm_implements_permSpec params materializePeriod)

theorem squeezeFieldGadget_implements {rate : Nat} (hr : 0 < rate)
    (params : PoseidonParams F (rate + 1)) (materializePeriod : Nat := 1) :
    Implements (In := TranscriptState rate) (Out := Both Single (TranscriptState rate))
      (fun st => squeezeFieldGadget (F := F) (H := H) hr params st materializePeriod)
      (squeezeFieldSpec hr (poseidonPerm params)) :=
  squeezeFieldGadgetWith_implements hr (poseidonPerm_implements_permSpec params materializePeriod)

theorem squeezeFieldsGadget_implements {rate : Nat} (hr : 0 < rate)
    (params : PoseidonParams F (rate + 1)) (k : Nat) (materializePeriod : Nat := 1) :
    Implements (In := TranscriptState rate)
      (Out := Both (fun α => Vector α k) (TranscriptState rate))
      (fun st => squeezeFieldsGadget (F := F) (H := H) hr params k st materializePeriod)
      (squeezeFieldsSpec hr (poseidonPerm params) k) :=
  squeezeFieldsGadgetWith_implements hr
    (poseidonPerm_implements_permSpec params materializePeriod) k

end Transcript

end Lurk
