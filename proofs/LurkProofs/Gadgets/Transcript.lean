module

public import LurkProofs.Field
public import LurkProofs.Tactics
public import LurkProofs.Gadgets.Poseidon
public import Lurk.Gadgets.Transcript

/-!
# Verification of Poseidon-Sponge Fiat-Shamir Transcript Gadgets

Proves `Spec`, `Sound`, `Complete`, and `Implements` for every operation in
`Lurk.Gadgets.Transcript`:
* `initLin`, `addLaneLin` (0 constraints);
* `absorbFieldGadgetWith` / `absorbFieldsGadgetWith`;
* `absorbPointGadgetWith` (for Nova `CurvePoint (Lin F)` commitments);
* `absorbPtrGadgetWith` (for Lurk `Ptr (Lin F)` values);
* `squeezeFieldGadgetWith` / `squeezeFieldsGadgetWith`.

Every `*With` theorem is proved compositionally against an arbitrary permutation gadget `perm`
implementing `permSpec nativePerm` (docs/decisions.md, D12), with concrete Poseidon corollaries
instantiated via `poseidonPermGadget_implements`.
-/

@[expose] public section

namespace Lurk

namespace Transcript

variable {F H : Type} [FieldModel F]

/-- Generic specification for any width-`t` permutation gadget matching `nativePerm`. -/
def permSpec {t : Nat} (nativePerm : Vector F t → Vector F t) :
    Spec F H (fun α => Vector α t) (fun α => Vector α t) where
  post s out := out = nativePerm s

/-! ## Zero-constraint helpers (`initLin`, `addLaneLin`) -/

theorem eval_initLin {rate : Nat} (env : Env F) (domainTag : F := 0) :
    evalShape (In := TranscriptState rate) env (initLin (F := F) (rate := rate) domainTag) =
      init (rate := rate) domainTag := by
  refine TranscriptState.ext ?_ rfl rfl
  simp only [initLin, init]
  ext i hi
  by_cases hi0 : i = 0 <;> simp [hi0]

@[simp] theorem eval_initPatternLin {rate : Nat} (env : Env F)
    (pat : DomainTag.IOPattern) (domainSep : UInt32 := 0) :
    evalShape (In := TranscriptState rate) env
        (initPatternLin (F := F) (rate := rate) pat domainSep) =
      initPattern (rate := rate) pat domainSep :=
  eval_initLin env ((DomainTag.ioPatternTag pat domainSep : Nat) : F)

/-- Specification for `initPatternGadget`: initializes a SAFE pattern-bound transcript matching
native `initPattern pat domainSep`. -/
def initPatternSpec (rate : Nat) (pat : DomainTag.IOPattern) (domainSep : UInt32 := 0) :
    Spec F H UnitShape (TranscriptState rate) where
  post _ out := out = initPattern (rate := rate) pat domainSep

theorem initPatternGadget_sound {rate : Nat} (pat : DomainTag.IOPattern)
    (domainSep : UInt32 := 0) :
    Sound (In := UnitShape) (Out := TranscriptState rate)
      (fun _ => initPatternGadget (F := F) (H := H) pat domainSep)
      (initPatternSpec rate pat domainSep) := by
  intro n env _ _ _
  simpa [initPatternSpec, initPatternGadget] using
    eval_initPatternLin (F := F) (rate := rate) env pat domainSep

theorem initPatternGadget_complete {rate : Nat} (pat : DomainTag.IOPattern)
    (domainSep : UInt32 := 0) :
    Complete (In := UnitShape) (Out := TranscriptState rate)
      (fun _ => initPatternGadget (F := F) (H := H) pat domainSep)
      (initPatternSpec rate pat domainSep) := by
  intro n h env _ _ _ _
  circuit_simp [initPatternGadget]

theorem initPatternGadget_implements {rate : Nat} (pat : DomainTag.IOPattern)
    (domainSep : UInt32 := 0) :
    Implements (In := UnitShape) (Out := TranscriptState rate)
      (fun _ => initPatternGadget (F := F) (H := H) pat domainSep)
      (initPatternSpec rate pat domainSep) :=
  ⟨initPatternGadget_sound pat domainSep, initPatternGadget_complete pat domainSep⟩

theorem eval_addLaneLin {rate : Nat} (env : Env F)
    (v : Vector (Lin F) (rate + 1)) (idx : Nat) (x : Lin F) :
    (addLaneLin v idx x).map (Lin.eval env) = addLane (v.map (Lin.eval env)) idx (x.eval env) := by
  ext i hi
  by_cases hidx : i = idx <;> simp [addLaneLin, addLane, hidx]

/-! ## Single-element absorption (`absorbFieldGadgetWith`) -/

/-- Specification for `absorbFieldGadgetWith`: exact agreement with native `absorbFieldWith`. -/
def absorbFieldSpec {rate : Nat} (hr : 0 < rate)
    (nativePerm : Vector F (rate + 1) → Vector F (rate + 1)) :
    Spec F H (Both (TranscriptState rate) Single) (TranscriptState rate) where
  post stx out := out = absorbFieldWith hr nativePerm stx.1 stx.2

theorem absorbFieldGadgetWith_sound {rate : Nat} (hr : 0 < rate)
    {nativePerm : Vector F (rate + 1) → Vector F (rate + 1)}
    {perm : Vector (Lin F) (rate + 1) → Circuit F H (Vector (Lin F) (rate + 1))}
    (hs : Sound (In := fun α => Vector α (rate + 1)) (Out := fun α => Vector α (rate + 1))
      perm (permSpec nativePerm)) :
    Sound (In := Both (TranscriptState rate) Single) (Out := TranscriptState rate)
      (fun stx => absorbFieldGadgetWith hr perm stx.1 stx.2)
      (absorbFieldSpec hr nativePerm) := by
  intro n env ⟨st, x⟩ _ hc
  by_cases hcond : (st.squeezing || decide (rate ≤ st.pos)) = true
  · simp only [absorbFieldGadgetWith, hcond, ↓reduceIte] at hc
    circuit_simp at hc
    have hperm := hs n env st.state trivial hc
    simp only [permSpec, evalShape_vec] at hperm
    simp only [absorbFieldSpec, absorbFieldWith, absorbFieldGadgetWith, evalShape_both,
      evalShape_transcriptState, evalShape_single, hcond, ↓reduceIte]
    circuit_simp
    refine TranscriptState.ext ?_ rfl rfl
    rw [eval_addLaneLin, hperm]
  · have hcondF : (st.squeezing || decide (rate ≤ st.pos)) = false :=
      Bool.eq_false_iff.mpr hcond
    simp only [absorbFieldSpec, absorbFieldWith, absorbFieldGadgetWith, evalShape_both,
      evalShape_transcriptState, evalShape_single, hcondF, Bool.false_eq_true, ↓reduceIte]
    circuit_simp
    refine TranscriptState.ext ?_ rfl rfl
    rw [eval_addLaneLin]

theorem absorbFieldGadgetWith_complete {rate : Nat} (hr : 0 < rate)
    {nativePerm : Vector F (rate + 1) → Vector F (rate + 1)}
    {perm : Vector (Lin F) (rate + 1) → Circuit F H (Vector (Lin F) (rate + 1))}
    (hc : Complete (In := fun α => Vector α (rate + 1)) (Out := fun α => Vector α (rate + 1))
      perm (permSpec nativePerm)) :
    Complete (In := Both (TranscriptState rate) Single) (Out := TranscriptState rate)
      (fun stx => absorbFieldGadgetWith hr perm stx.1 stx.2)
      (absorbFieldSpec hr nativePerm) := by
  intro n h env ⟨st, x⟩ _ _ hh
  by_cases hcond : (st.squeezing || decide (rate ≤ st.pos)) = true
  · simp only [absorbFieldGadgetWith, hcond, ↓reduceIte] at hh ⊢
    circuit_simp at hh ⊢
    exact hc n h env st.state trivial trivial hh
  · have hcondF : (st.squeezing || decide (rate ≤ st.pos)) = false :=
      Bool.eq_false_iff.mpr hcond
    simp only [absorbFieldGadgetWith, hcondF, Bool.false_eq_true, ↓reduceIte]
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
      Honest h env n ((absorbFieldsGadgetWith hr perm st xs).ops n) →
      ConstraintsHold env ((absorbFieldsGadgetWith hr perm st xs).ops n)
  | [], _, _, _, _, _ => by circuit_simp [absorbFieldsGadgetWith]
  | x :: xs, st, n, h, env, hh => by
      circuit_simp [absorbFieldsGadgetWith] at hh ⊢
      obtain ⟨h1H, hrestH⟩ := hh
      exact ⟨absorbFieldGadgetWith_complete hr hc n h env (st, x) trivial trivial h1H,
        absorbFieldsGadgetWith_complete hr hc xs _ _ h env hrestH⟩

/-- Specification for `absorbFieldsGadgetWith`: exact agreement with native `absorbFieldsWith`. -/
def absorbFieldsSpec {rate : Nat} (hr : 0 < rate)
    (nativePerm : Vector F (rate + 1) → Vector F (rate + 1)) :
    Spec F H (Both (TranscriptState rate) (ListOf Single)) (TranscriptState rate) where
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
  intro n h env ⟨st, xs⟩ _ _ hh
  exact absorbFieldsGadgetWith_complete hr hc xs st n h env hh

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

/-- Specification for `absorbPointGadgetWith`: exact agreement with native `absorbPointWith`. -/
def absorbPointSpec {rate : Nat} (hr : 0 < rate)
    (nativePerm : Vector F (rate + 1) → Vector F (rate + 1)) :
    Spec F H (Both (TranscriptState rate) CurvePoint) (TranscriptState rate) where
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
  intro n h env ⟨st, p⟩ _ _ hh
  circuit_simp [absorbPointGadgetWith] at hh ⊢
  exact absorbFieldsGadgetWith_complete hr hc [p.x, p.y, p.isInf] st n h env hh

theorem absorbPointGadgetWith_implements {rate : Nat} (hr : 0 < rate)
    {nativePerm : Vector F (rate + 1) → Vector F (rate + 1)}
    {perm : Vector (Lin F) (rate + 1) → Circuit F H (Vector (Lin F) (rate + 1))}
    (hi : Implements (In := fun α => Vector α (rate + 1)) (Out := fun α => Vector α (rate + 1))
      perm (permSpec nativePerm)) :
    Implements (In := Both (TranscriptState rate) CurvePoint) (Out := TranscriptState rate)
      (fun stp => absorbPointGadgetWith hr perm stp.1 stp.2)
      (absorbPointSpec hr nativePerm) :=
  ⟨absorbPointGadgetWith_sound hr hi.sound, absorbPointGadgetWith_complete hr hi.complete⟩

/-- Specification for `absorbLimbsGadgetWith`: exact agreement with native `absorbLimbsWith`. -/
def absorbLimbsSpec {rate k : Nat} (hr : 0 < rate)
    (nativePerm : Vector F (rate + 1) → Vector F (rate + 1)) :
    Spec F H (Both (TranscriptState rate) (Limbs k)) (TranscriptState rate) where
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
  intro n h env ⟨st, x⟩ _ _ hh
  circuit_simp [absorbLimbsGadgetWith] at hh ⊢
  exact absorbFieldsGadgetWith_complete hr hc x.limbs.toList st n h env hh

theorem absorbLimbsGadgetWith_implements {rate k : Nat} (hr : 0 < rate)
    {nativePerm : Vector F (rate + 1) → Vector F (rate + 1)}
    {perm : Vector (Lin F) (rate + 1) → Circuit F H (Vector (Lin F) (rate + 1))}
    (hi : Implements (In := fun α => Vector α (rate + 1)) (Out := fun α => Vector α (rate + 1))
      perm (permSpec nativePerm)) :
    Implements (In := Both (TranscriptState rate) (Limbs k)) (Out := TranscriptState rate)
      (fun stx => absorbLimbsGadgetWith hr perm stx.1 stx.2)
      (absorbLimbsSpec hr nativePerm) :=
  ⟨absorbLimbsGadgetWith_sound hr hi.sound, absorbLimbsGadgetWith_complete hr hi.complete⟩

/-- Specification for `absorbPtrGadgetWith`: exact agreement with native `absorbPtrWith`. -/
def absorbPtrSpec {rate : Nat} (hr : 0 < rate)
    (nativePerm : Vector F (rate + 1) → Vector F (rate + 1)) :
    Spec F H (Both (TranscriptState rate) Ptr) (TranscriptState rate) where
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
  intro n h env ⟨st, p⟩ _ _ hh
  circuit_simp [absorbPtrGadgetWith] at hh ⊢
  exact absorbFieldsGadgetWith_complete hr hc [p.tag, p.hash] st n h env hh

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

/-- Specification for `squeezeFieldGadgetWith`: exact agreement with native `squeezeFieldWith`. -/
def squeezeFieldSpec {rate : Nat} (hr : 0 < rate)
    (nativePerm : Vector F (rate + 1) → Vector F (rate + 1)) :
    Spec F H (TranscriptState rate) (Both Single (TranscriptState rate)) where
  post st out := out = squeezeFieldWith hr nativePerm st

theorem squeezeFieldGadgetWith_sound {rate : Nat} (hr : 0 < rate)
    {nativePerm : Vector F (rate + 1) → Vector F (rate + 1)}
    {perm : Vector (Lin F) (rate + 1) → Circuit F H (Vector (Lin F) (rate + 1))}
    (hs : Sound (In := fun α => Vector α (rate + 1)) (Out := fun α => Vector α (rate + 1))
      perm (permSpec nativePerm)) :
    Sound (In := TranscriptState rate) (Out := Both Single (TranscriptState rate))
      (squeezeFieldGadgetWith hr perm)
      (squeezeFieldSpec hr nativePerm) := by
  intro n env st _ hc
  by_cases hcond : (!st.squeezing || decide (rate ≤ st.pos)) = true
  · simp only [squeezeFieldGadgetWith, hcond, ↓reduceDIte] at hc
    circuit_simp at hc
    have hperm := hs n env st.state trivial hc
    simp only [permSpec, evalShape_vec] at hperm
    simp only [squeezeFieldSpec, squeezeFieldWith, squeezeFieldGadgetWith, evalShape_both,
      evalShape_transcriptState, evalShape_single, hcond, ↓reduceDIte]
    circuit_simp
    have h1 := congrArg (fun v : Vector F (rate + 1) => v[1]'(by omega)) hperm
    simp only [Vector.getElem_map] at h1
    exact Prod.ext h1 (TranscriptState.ext hperm rfl rfl)
  · have hcondF : (!st.squeezing || decide (rate ≤ st.pos)) = false :=
      Bool.eq_false_iff.mpr hcond
    simp only [squeezeFieldSpec, squeezeFieldWith, squeezeFieldGadgetWith, evalShape_both,
      evalShape_transcriptState, evalShape_single, hcondF, Bool.false_eq_true, ↓reduceDIte]
    circuit_simp
    exact Prod.ext (by simp) (TranscriptState.ext rfl rfl rfl)

theorem squeezeFieldGadgetWith_complete {rate : Nat} (hr : 0 < rate)
    {nativePerm : Vector F (rate + 1) → Vector F (rate + 1)}
    {perm : Vector (Lin F) (rate + 1) → Circuit F H (Vector (Lin F) (rate + 1))}
    (hc : Complete (In := fun α => Vector α (rate + 1)) (Out := fun α => Vector α (rate + 1))
      perm (permSpec nativePerm)) :
    Complete (In := TranscriptState rate) (Out := Both Single (TranscriptState rate))
      (squeezeFieldGadgetWith hr perm)
      (squeezeFieldSpec hr nativePerm) := by
  intro n h env st _ _ hh
  by_cases hcond : (!st.squeezing || decide (rate ≤ st.pos)) = true
  · simp only [squeezeFieldGadgetWith, hcond, ↓reduceDIte] at hh ⊢
    circuit_simp at hh ⊢
    exact hc n h env st.state trivial trivial hh
  · have hcondF : (!st.squeezing || decide (rate ≤ st.pos)) = false :=
      Bool.eq_false_iff.mpr hcond
    simp only [squeezeFieldGadgetWith, hcondF, Bool.false_eq_true, ↓reduceDIte]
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

/-- Specification for `squeezeFieldsGadgetWith`: exact agreement with native `squeezeFieldsWith`. -/
def squeezeFieldsSpec {rate : Nat} (hr : 0 < rate)
    (nativePerm : Vector F (rate + 1) → Vector F (rate + 1)) (k : Nat) :
    Spec F H (TranscriptState rate) (Both (fun α => Vector α k) (TranscriptState rate)) where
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
      intro n h env st _ _ hh
      circuit_simp [squeezeFieldsGadgetWith] at hh ⊢
      obtain ⟨h1H, hrestH⟩ := hh
      exact ⟨squeezeFieldGadgetWith_complete hr hc n h env st trivial trivial h1H,
        squeezeFieldsGadgetWith_complete hr hc k _ h env _ trivial trivial hrestH⟩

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
    (hh : Honest h env n
      ((absorbFieldsGadget (H := H) hr params st xs materializePeriod).ops n)) :
    ConstraintsHold env
      ((absorbFieldsGadget (H := H) hr params st xs materializePeriod).ops n) :=
  absorbFieldsGadgetWith_complete hr
    (poseidonPerm_implements_permSpec (F := F) (H := H) params materializePeriod).complete
    xs st n h env hh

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
