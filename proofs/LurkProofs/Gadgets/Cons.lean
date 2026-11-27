module

public import LurkProofs.Field
public import LurkProofs.Tactics
public import LurkProofs.Gadgets.IsEqual
public import LurkProofs.Gadgets.Bool
public import Lurk.Circuit.Spec
public import Lurk.Gadgets.Cons

/-!
# Single-pass 4-mode verification of Lurk pointer and cons-cell gadgets

Proves single-pass `RelocVerified` (D85) for:
* `assertTag` and `assertPtrEq`;
* `isPtrEqualWith` / `isPtrEqual` and `selectPtr`;
* `toyHashGadget`;
* `consWith`, `unconsUnchecked`, `uncons`, `carUnchecked`, `carChecked` (compositional over any
  `ptrHashSpec`-verified hash gadget, D12);
* Concrete `toyHash`-backed corollaries (`unconsUncheckedToy`, `unconsCheckedToy`,
  `carUncheckedToy`, `cdrUncheckedToy`).
-/

set_option experimental.vcgen true

@[expose] public section

namespace Lurk

open scoped Std.WP

variable {F H : Type} [FieldModel F]

/-! ## Pointer tag assertion and equality -/

/-- Specification for `assertTag`: unconditionally enforces `p.tag = expectedTag`. -/
def assertTagSpec (expectedTag : F) : AssertSpec F H Ptr where
  prop p := p.tag = expectedTag

theorem assertTag_relocVerified (expectedTag : F) (label : String := "pointer tag") :
    (assertTagSpec (F := F) (H := H) expectedTag).RelocVerified
      (fun p => assertTag (H := H) p expectedTag label) := by
  apply cwp_to_assert_relocVerified
  intro p
  unfold assertTag assertTagSpec
  circuit_verify

/-- Specification for `assertPtrEq`: unconditionally enforces pointer equality `p = q`. -/
def assertPtrEqSpec : AssertSpec F H (Both Ptr Ptr) where
  prop pq := pq.1 = pq.2

theorem assertPtrEq_relocVerified (label : String := "") :
    (assertPtrEqSpec (F := F) (H := H)).RelocVerified
      (fun pq => assertPtrEq (H := H) pq.1 pq.2 label) := by
  apply cwp_to_assert_relocVerified
  intro pq
  unfold assertPtrEq assertPtrEqSpec
  sym =>
    vcgen
    all_goals tactic =>
      split_cmode
      all_goals grind

/-! ## Boolean pointer equality (`isPtrEqualWith`, `isPtrEqual`) -/

/-- Specification for `isPtrEqualWith` / `isPtrEqual`: returns `1` iff `p = q`, else `0`. -/
def isPtrEqualSpec : Spec F H (Both Ptr Ptr) Single where
  post pq b := b = if pq.1 = pq.2 then 1 else 0

theorem isPtrEqualWith_relocVerified {isEq : Lin F × Lin F → Circuit F H (Lin F)}
    (heq : (isEqualSpec (F := F) (H := H)).RelocVerified isEq) :
    (isPtrEqualSpec (F := F) (H := H)).RelocVerified (isPtrEqualWith isEq) := by
  have hspec := heq.spec
  apply cwp_to_relocVerified
  intro pq
  unfold isEqualSpec at hspec
  unfold isPtrEqualWith isPtrEqualSpec
  circuit_verify [hspec]

theorem isPtrEqual_relocVerified :
    (isPtrEqualSpec (F := F) (H := H)).RelocVerified
      (fun pq => isPtrEqual (F := F) (H := H) pq.1 pq.2) :=
  isPtrEqualWith_relocVerified isEqual_relocVerified

/-! ## Conditional pointer selection -/

/-- Specification for `selectPtr`: given a boolean `cond` and pointers `(a, b)`,
returns `a` when `cond = 1` and `b` when `cond = 0`. -/
def selectPtrSpec : Spec F H (Both Single (Both Ptr Ptr)) Ptr where
  pre x := IsBool x.1
  post x r := r = if x.1 = 1 then x.2.1 else x.2.2

theorem selectPtr_relocVerified :
    (selectPtrSpec (F := F) (H := H)).RelocVerified
      (fun x => selectPtr (F := F) (H := H) x.1 x.2.1 x.2.2) := by
  apply cwp_to_relocVerified
  intro x
  unfold selectPtr selectPtrSpec
  circuit_verify

theorem selectPtr_verified :
    (selectPtrSpec (F := F) (H := H)).Verified
      (fun x => selectPtr (F := F) (H := H) x.1 x.2.1 x.2.2) :=
  selectPtr_relocVerified.verified
theorem selectPtr_implements :
    Implements (In := Both Single (Both Ptr Ptr)) (Out := Ptr)
      (fun x => selectPtr (F := F) (H := H) x.1 x.2.1 x.2.2) selectPtrSpec :=
  selectPtr_relocVerified.implements
theorem selectPtr_sound :
    Sound (In := Both Single (Both Ptr Ptr)) (Out := Ptr)
      (fun x => selectPtr (F := F) (H := H) x.1 x.2.1 x.2.2) selectPtrSpec :=
  selectPtr_relocVerified.sound
theorem selectPtr_complete :
    Complete (In := Both Single (Both Ptr Ptr)) (Out := Ptr)
      (fun x => selectPtr (F := F) (H := H) x.1 x.2.1 x.2.2) selectPtrSpec :=
  selectPtr_relocVerified.complete
theorem selectPtr_causal :
    GadgetCausal (F := F) (H := H) (In := Triple Single Ptr Ptr) (Out := Ptr)
      (fun x => selectPtr x.1 x.2.1 x.2.2) :=
  selectPtr_relocVerified.causal

/-! ## Generic specification for a two-pointer hash gadget & `toyHashGadget` -/

/-- Specification of any hash gadget taking a pair of pointers `(car, cdr)` and returning
`nativeHash (car, cdr)`. -/
def ptrHashSpec (nativeHash : Ptr F × Ptr F → F) : Spec F H (Both Ptr Ptr) Single where
  post cd out := out = nativeHash cd

/-- Specification for `toyHashGadget`: exact agreement with `toyHash`. -/
def toyHashSpec : Spec F H (Both Ptr Ptr) Single :=
  ptrHashSpec (fun cd => toyHash cd.1 cd.2)

theorem toyHashGadget_relocVerified :
    (toyHashSpec (F := F) (H := H)).RelocVerified
      (fun cd => toyHashGadget (F := F) (H := H) cd.1 cd.2) := by
  apply cwp_to_relocVerified
  intro cd
  unfold toyHashGadget toyHashSpec ptrHashSpec toyHash
  sym =>
    vcgen
    all_goals tactic =>
      split_cmode
      all_goals grind

/-! ## Compositional verification of `consWith`, `unconsUnchecked`, `uncons`, `carUnchecked`, `carChecked` -/

/-- Specification for `consWith`: produces pointer `⟨consTag, nativeHash (car, cdr)⟩`. -/
def consSpec (nativeHash : Ptr F × Ptr F → F) : Spec F H (Both Ptr Ptr) Ptr where
  post cd p := p = ⟨consTag, nativeHash cd⟩

theorem consWith_relocVerified {nativeHash : Ptr F × Ptr F → F}
    {hashPair : Ptr (Lin F) × Ptr (Lin F) → Circuit F H (Lin F)}
    (hv : (ptrHashSpec (F := F) (H := H) nativeHash).RelocVerified hashPair) :
    (consSpec (F := F) (H := H) nativeHash).RelocVerified (consWith hashPair) := by
  have hspec := hv.spec
  apply cwp_to_relocVerified
  intro cd
  unfold ptrHashSpec at hspec
  unfold consWith consSpec
  circuit_verify [hspec]

/-- Specification for `unconsUnchecked`: returns `(car, cdr)` whose `nativeHash` equals `p.hash`. -/
def unconsSpec [HasConsPreimage H F] (nativeHash : Ptr F × Ptr F → F) :
    Spec F H Ptr (Both Ptr Ptr) where
  advice h p :=
    ∃ car cdr, HasConsPreimage.consPreimage h p.hash = some (car, cdr) ∧
      nativeHash (car, cdr) = p.hash
  post p cd := nativeHash cd = p.hash

theorem unconsUnchecked_relocVerified [HasConsPreimage H F] {nativeHash : Ptr F × Ptr F → F}
    {hashPair : Ptr (Lin F) × Ptr (Lin F) → Circuit F H (Lin F)}
    (hv : (ptrHashSpec (F := F) (H := H) nativeHash).RelocVerified hashPair) :
    (unconsSpec (F := F) (H := H) nativeHash).RelocVerified (unconsUnchecked hashPair) := by
  have hspec := hv.spec
  apply cwp_to_relocVerified
  intro p
  unfold ptrHashSpec at hspec
  unfold unconsUnchecked unconsSpec
  sym =>
    vcgen [hspec]
    all_goals tactic =>
      split_cmode
      all_goals
        first
          | grind
          | (rcases ‹_ ∧ ∃ car cdr, _› with ⟨_, carV, cdrV, hlook, hval⟩
             have h0 := ‹(∀ i (hi : i < 4), _) ∧ _›.1 0 (by omega)
             have h1 := ‹(∀ i (hi : i < 4), _) ∧ _›.1 1 (by omega)
             have h2 := ‹(∀ i (hi : i < 4), _) ∧ _›.1 2 (by omega)
             have h3 := ‹(∀ i (hi : i < 4), _) ∧ _›.1 3 (by omega)
             simp only [hlook, Vector.getElem_mk, List.getElem_toArray, List.getElem_cons_zero,
               List.getElem_cons_succ] at h0 h1 h2 h3
             cases carV; cases cdrV
             grind)

/-- Specification for tag-checked `uncons`. -/
def unconsCheckedSpec [HasConsPreimage H F] (nativeHash : Ptr F × Ptr F → F) :
    Spec F H Ptr (Both Ptr Ptr) where
  advice h p :=
    p.tag = consTag ∧
    ∃ car cdr, HasConsPreimage.consPreimage h p.hash = some (car, cdr) ∧
      nativeHash (car, cdr) = p.hash
  post p cd := p.tag = consTag ∧ nativeHash cd = p.hash

theorem uncons_relocVerified [HasConsPreimage H F] {nativeHash : Ptr F × Ptr F → F}
    {hashPair : Ptr (Lin F) × Ptr (Lin F) → Circuit F H (Lin F)}
    (hv : (ptrHashSpec (F := F) (H := H) nativeHash).RelocVerified hashPair) :
    (unconsCheckedSpec (F := F) (H := H) nativeHash).RelocVerified (uncons hashPair) := by
  have hspec := (unconsUnchecked_relocVerified hv).spec
  apply cwp_to_relocVerified
  intro p
  unfold unconsSpec at hspec
  unfold uncons unconsCheckedSpec
  circuit_verify [hspec]

/-! ## `carUnchecked`, `carChecked`, and `toyHash` corollaries -/

/-- Specification for `carUnchecked`. -/
def carSpec [HasConsPreimage H F] (nativeHash : Ptr F × Ptr F → F) : Spec F H Ptr Ptr where
  advice h p :=
    ∃ car cdr, HasConsPreimage.consPreimage h p.hash = some (car, cdr) ∧
      nativeHash (car, cdr) = p.hash
  post p a := ∃ d, nativeHash (a, d) = p.hash

theorem carUnchecked_relocVerified [HasConsPreimage H F] {nativeHash : Ptr F × Ptr F → F}
    {hashPair : Ptr (Lin F) × Ptr (Lin F) → Circuit F H (Lin F)}
    (hv : (ptrHashSpec (F := F) (H := H) nativeHash).RelocVerified hashPair) :
    (carSpec (F := F) (H := H) nativeHash).RelocVerified (carUnchecked hashPair) := by
  have hspec := (unconsUnchecked_relocVerified hv).spec
  apply cwp_to_relocVerified
  intro p
  unfold unconsSpec at hspec
  unfold carUnchecked carSpec
  circuit_verify [hspec]

/-- Specification for `carChecked`. -/
def carCheckedSpec [HasConsPreimage H F] (nativeHash : Ptr F × Ptr F → F) : Spec F H Ptr Ptr where
  advice h p :=
    p.tag = consTag ∧
    ∃ car cdr, HasConsPreimage.consPreimage h p.hash = some (car, cdr) ∧
      nativeHash (car, cdr) = p.hash
  post p a := p.tag = consTag ∧ ∃ d, nativeHash (a, d) = p.hash

theorem carChecked_relocVerified [HasConsPreimage H F] {nativeHash : Ptr F × Ptr F → F}
    {hashPair : Ptr (Lin F) × Ptr (Lin F) → Circuit F H (Lin F)}
    (hv : (ptrHashSpec (F := F) (H := H) nativeHash).RelocVerified hashPair) :
    (carCheckedSpec (F := F) (H := H) nativeHash).RelocVerified (carChecked hashPair) := by
  have hspec := (uncons_relocVerified hv).spec
  apply cwp_to_relocVerified
  intro p
  unfold unconsCheckedSpec at hspec
  unfold carChecked carCheckedSpec
  circuit_verify [hspec]

/-! ## Concrete test-only `toyHash`-backed corollaries -/

theorem unconsUncheckedToy_relocVerified [HasConsPreimage H F] :
    (unconsSpec (F := F) (H := H) (fun cd => toyHash cd.1 cd.2)).RelocVerified
      (unconsUncheckedToy (F := F) (H := H)) :=
  unconsUnchecked_relocVerified toyHashGadget_relocVerified
theorem unconsCheckedToy_relocVerified [HasConsPreimage H F] :
    (unconsCheckedSpec (F := F) (H := H) (fun cd => toyHash cd.1 cd.2)).RelocVerified
      (unconsCheckedToy (F := F) (H := H)) :=
  uncons_relocVerified toyHashGadget_relocVerified
theorem carUncheckedToy_relocVerified [HasConsPreimage H F] :
    (carSpec (F := F) (H := H) (fun cd => toyHash cd.1 cd.2)).RelocVerified
      (carUncheckedToy (F := F) (H := H)) :=
  carUnchecked_relocVerified toyHashGadget_relocVerified
/-- Specification for `cdrUncheckedToy`. -/
def cdrSpec [HasConsPreimage H F] (nativeHash : Ptr F × Ptr F → F) : Spec F H Ptr Ptr where
  advice h p :=
    ∃ car cdr, HasConsPreimage.consPreimage h p.hash = some (car, cdr) ∧
      nativeHash (car, cdr) = p.hash
  post p d := ∃ a, nativeHash (a, d) = p.hash

theorem cdrUncheckedToy_relocVerified [HasConsPreimage H F] :
    (cdrSpec (F := F) (H := H) (fun cd => toyHash cd.1 cd.2)).RelocVerified
      (cdrUncheckedToy (F := F) (H := H)) := by
  have hspec := (unconsUncheckedToy_relocVerified (F := F) (H := H)).spec
  apply cwp_to_relocVerified
  intro p
  unfold unconsSpec at hspec
  unfold cdrUncheckedToy cdrSpec
  circuit_verify [hspec]

end Lurk
