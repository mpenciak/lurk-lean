module

public import LurkProofs.Causality.Helpers
public import LurkProofs.Causality.Basic
public import LurkProofs.Causality.Bool
public import LurkProofs.Gadgets.Cons

/-!
# Witness causality and `Verified` bundles for pointer & cons gadgets (`Lurk/Gadgets/Cons.lean`)

Proves `GadgetCausal` and `Verified` / `AssertSpec.Verified` for:
`assertTag`, `assertPtrEq`, `isPtrEqualWith`, `isPtrEqual`, `selectPtr`, `toyHashGadget`,
`consWith`, `uncons`, `unconsUnchecked`, `carChecked`, `carUnchecked`, `unconsUncheckedToy`,
`unconsCheckedToy`, `carUncheckedToy`, and `cdrUncheckedToy`.
-/

@[expose] public section

namespace Lurk

/-! ## Causality (`GadgetCausal`) -/

section Causality

variable {F H : Type} [PrimeField F]

theorem assertTag_causal (expectedTag : F) (label : String := "pointer tag") :
    GadgetCausal (F := F) (H := H) (In := Ptr) (Out := UnitShape)
      (fun p => assertTag p expectedTag label) := by
  intro n p _
  simp [assertTag, assertEq]

theorem assertPtrEq_causal (label : String := "") :
    GadgetCausal (F := F) (H := H) (In := Both Ptr Ptr) (Out := UnitShape)
      (fun pq => assertPtrEq pq.1 pq.2 label) := by
  intro n pq _
  simp [assertPtrEq, assertEq]

theorem isPtrEqualWith_causal {isEq : Lin F × Lin F → Circuit F H (Lin F)}
    (heq : GadgetCausal (In := Pair) (Out := Single) isEq) :
    GadgetCausal (In := Both Ptr Ptr) (Out := Single) (isPtrEqualWith isEq) := by
  intro n pq hpq
  simp only [isPtrEqualWith, allWires_both, allWires_ptr, allWires_single, opsCausal_scope,
    output_scope, size_scope] at hpq ⊢
  have h1 := heq n (pq.1.tag, pq.2.tag) ⟨hpq.1.1, hpq.2.1⟩
  refine causal_bind_lin (Q := fun m (r : Lin F) => r.auxBelow m) h1 fun m1 tagEq hnm1 htag => ?_
  have h2 := heq m1 (pq.1.hash, pq.2.hash) ⟨hpq.1.2.mono hnm1, hpq.2.2.mono hnm1⟩
  refine causal_bind_lin (Q := fun m (r : Lin F) => r.auxBelow m) h2 fun m2 hashEq hm12 hhash => ?_
  exact boolAnd_causal m2 (tagEq, hashEq) ⟨htag.mono hm12, hhash⟩

theorem isPtrEqual_causal :
    GadgetCausal (F := F) (H := H) (In := Both Ptr Ptr) (Out := Single)
      (fun pq => isPtrEqual pq.1 pq.2) :=
  isPtrEqualWith_causal isEqual_causal

theorem selectPtr_causal :
    GadgetCausal (F := F) (H := H) (In := Triple Single Ptr Ptr) (Out := Ptr)
      (fun x => selectPtr x.1 x.2.1 x.2.2) := by
  intro n x hx
  simp only [selectPtr, allWires_both, allWires_single, allWires_ptr, opsCausal_scope,
    output_scope, size_scope] at hx ⊢
  have h1 := select_causal (F := F) (H := H) n (x.1, x.2.1.tag, x.2.2.tag)
    ⟨hx.1, hx.2.1.1, hx.2.2.1⟩
  refine causal_bind_lin (Q := fun m (p : Ptr (Lin F)) => p.tag.auxBelow m ∧ p.hash.auxBelow m)
    h1 fun m1 tag hnm1 htag => ?_
  have h2 := select_causal (F := F) (H := H) m1 (x.1, x.2.1.hash, x.2.2.hash)
    ⟨hx.1.mono hnm1, hx.2.1.2.mono hnm1, hx.2.2.2.mono hnm1⟩
  refine causal_bind_lin (Q := fun m (p : Ptr (Lin F)) => p.tag.auxBelow m ∧ p.hash.auxBelow m)
    h2 fun m2 hash hm12 hhash => ?_
  simpa using ⟨htag.mono hm12, hhash⟩

theorem toyHashGadget_causal :
    GadgetCausal (F := F) (H := H) (In := Both Ptr Ptr) (Out := Single)
      (fun cd => toyHashGadget cd.1 cd.2) := by
  intro n cd hcd
  simp only [toyHashGadget, allWires_both, allWires_ptr, allWires_single, opsCausal_scope,
    output_scope, size_scope] at hcd ⊢
  have hs : (cd.1.tag + .scale ((2 : Nat) : F) cd.1.hash + .scale ((3 : Nat) : F) cd.2.tag +
      .scale ((5 : Nat) : F) cd.2.hash + .const ((7 : Nat) : F)).auxBelow n :=
    ⟨⟨⟨⟨hcd.1.1, hcd.1.2⟩, hcd.2.1⟩, hcd.2.2⟩, trivial⟩
  have h1 := square_causal (F := F) (H := H) n _ hs
  refine causal_bind_lin (Q := fun m (r : Lin F) => r.auxBelow m) h1 fun m1 s2 hnm1 hs2 => ?_
  have h2 := square_causal (F := F) (H := H) m1 s2 hs2
  refine causal_bind_lin (Q := fun m (r : Lin F) => r.auxBelow m) h2 fun m2 s4 hm12 hs4 => ?_
  exact mul_causal m2 (s4, _) ⟨hs4, hs.mono (Nat.le_trans hnm1 hm12)⟩

theorem consWith_causal {hashPair : Ptr (Lin F) × Ptr (Lin F) → Circuit F H (Lin F)}
    (hh : GadgetCausal (In := Both Ptr Ptr) (Out := Single) hashPair) :
    GadgetCausal (In := Both Ptr Ptr) (Out := Ptr) (consWith hashPair) := by
  intro n cd hcd
  simp only [consWith, allWires_both, allWires_ptr, opsCausal_scope, output_scope,
    size_scope] at hcd ⊢
  have h1 := hh n cd hcd
  refine causal_bind_lin (Q := fun m (p : Ptr (Lin F)) => p.tag.auxBelow m ∧ p.hash.auxBelow m)
    h1 fun m hash _ hhash => ?_
  simpa using hhash

theorem unconsUnchecked_causal [HasConsPreimage H F]
    {hashPair : Ptr (Lin F) × Ptr (Lin F) → Circuit F H (Lin F)}
    (hh : GadgetCausal (In := Both Ptr Ptr) (Out := Single) hashPair) :
    GadgetCausal (In := Ptr) (Out := Both Ptr Ptr) (unconsUnchecked hashPair) := by
  intro n p hp
  simp only [unconsUnchecked, allWires_ptr, allWires_both, opsCausal_scope, output_scope,
    size_scope] at hp ⊢
  have hgen : GenCausal n (fun h env =>
      match HasConsPreimage.consPreimage (H := H) (F := F) h (p.hash.eval env) with
      | some (car, cdr) => #v[car.tag, car.hash, cdr.tag, cdr.hash]
      | none => #v[(0 : F), 0, 0, 0]) :=
    GenCausal.of_lin_map (fun h v =>
      match HasConsPreimage.consPreimage (H := H) (F := F) h v with
      | some (car, cdr) => #v[car.tag, car.hash, cdr.tag, cdr.hash]
      | none => #v[(0 : F), 0, 0, 0]) hp.2
  have hw : OpsCausal n ((allocN 4 fun h env =>
      match HasConsPreimage.consPreimage (H := H) (F := F) h (p.hash.eval env) with
      | some (car, cdr) => #v[car.tag, car.hash, cdr.tag, cdr.hash]
      | none => #v[(0 : F), 0, 0, 0]).ops n) ∧
      ∀ (i : Nat) (hi : i < 4), ((allocN 4 fun h env =>
        match HasConsPreimage.consPreimage (H := H) (F := F) h (p.hash.eval env) with
        | some (car, cdr) => #v[car.tag, car.hash, cdr.tag, cdr.hash]
        | none => #v[(0 : F), 0, 0, 0]).output n)[i].auxBelow
          (n + (allocN 4 fun h env =>
            match HasConsPreimage.consPreimage (H := H) (F := F) h (p.hash.eval env) with
            | some (car, cdr) => #v[car.tag, car.hash, cdr.tag, cdr.hash]
            | none => #v[(0 : F), 0, 0, 0]).size n) := by
    refine ⟨by simpa using hgen, fun i hi => ?_⟩
    simp only [size_allocN, output_allocN, Vector.getElem_ofFn, Lin.auxBelow_var_aux]
    omega
  let Qout : Nat → Ptr (Lin F) × Ptr (Lin F) → Prop := fun m out =>
    (out.1.tag.auxBelow m ∧ out.1.hash.auxBelow m) ∧
      (out.2.tag.auxBelow m ∧ out.2.hash.auxBelow m)
  refine causal_bind_vec (Q := Qout) hw fun m1 w _ hw' => ?_
  let car : Ptr (Lin F) := ⟨w[0], w[1]⟩
  let cdr : Ptr (Lin F) := ⟨w[2], w[3]⟩
  have hcd : AllWires.all (T := Both Ptr Ptr) (Lin.auxBelow m1) (car, cdr) :=
    ⟨⟨hw' 0 (by omega), hw' 1 (by omega)⟩, ⟨hw' 2 (by omega), hw' 3 (by omega)⟩⟩
  have hhash := hh m1 (car, cdr) hcd
  refine causal_bind_lin (Q := Qout) hhash fun m2 hash hm12 _ => ?_
  refine causal_seq (Q := Qout) (by simp [assertEq]) fun m3 hm23 => ?_
  have hm13 : m1 ≤ m3 := Nat.le_trans hm12 hm23
  simpa using And.intro
    ⟨(hw' 0 (by omega)).mono hm13, (hw' 1 (by omega)).mono hm13⟩
    ⟨(hw' 2 (by omega)).mono hm13, (hw' 3 (by omega)).mono hm13⟩

theorem uncons_causal [HasConsPreimage H F]
    {hashPair : Ptr (Lin F) × Ptr (Lin F) → Circuit F H (Lin F)}
    (hh : GadgetCausal (In := Both Ptr Ptr) (Out := Single) hashPair) :
    GadgetCausal (In := Ptr) (Out := Both Ptr Ptr) (uncons hashPair) := by
  intro n p hp
  simp only [uncons, opsCausal_scope, output_scope, size_scope,
    opsCausal_bind, Circuit.output_bind, Circuit.size_bind, assertEq,
    opsCausal_enforce_circuit, size_enforce, true_and, Nat.add_zero, Nat.zero_add]
  exact unconsUnchecked_causal hh n p hp

theorem carUnchecked_causal [HasConsPreimage H F]
    {hashPair : Ptr (Lin F) × Ptr (Lin F) → Circuit F H (Lin F)}
    (hh : GadgetCausal (In := Both Ptr Ptr) (Out := Single) hashPair) :
    GadgetCausal (In := Ptr) (Out := Ptr) (carUnchecked hashPair) := by
  intro n p hp
  simp only [carUnchecked, allWires_ptr] at hp ⊢
  have hu := unconsUnchecked_causal hh n p hp
  refine causal_bind
    (P := fun m (cd : Ptr (Lin F) × Ptr (Lin F)) =>
      (cd.1.tag.auxBelow m ∧ cd.1.hash.auxBelow m) ∧
        (cd.2.tag.auxBelow m ∧ cd.2.hash.auxBelow m))
    (Q := fun m (out : Ptr (Lin F)) => out.tag.auxBelow m ∧ out.hash.auxBelow m)
    hu fun m cd _ hcd => ?_
  simpa using hcd.1

theorem carChecked_causal [HasConsPreimage H F]
    {hashPair : Ptr (Lin F) × Ptr (Lin F) → Circuit F H (Lin F)}
    (hh : GadgetCausal (In := Both Ptr Ptr) (Out := Single) hashPair) :
    GadgetCausal (In := Ptr) (Out := Ptr) (carChecked hashPair) := by
  intro n p hp
  simp only [carChecked, allWires_ptr] at hp ⊢
  have hu := uncons_causal hh n p hp
  refine causal_bind
    (P := fun m (cd : Ptr (Lin F) × Ptr (Lin F)) =>
      (cd.1.tag.auxBelow m ∧ cd.1.hash.auxBelow m) ∧
        (cd.2.tag.auxBelow m ∧ cd.2.hash.auxBelow m))
    (Q := fun m (out : Ptr (Lin F)) => out.tag.auxBelow m ∧ out.hash.auxBelow m)
    hu fun m cd _ hcd => ?_
  simpa using hcd.1

theorem unconsUncheckedToy_causal [HasConsPreimage H F] :
    GadgetCausal (F := F) (H := H) (In := Ptr) (Out := Both Ptr Ptr) unconsUncheckedToy :=
  fun n p hp => unconsUnchecked_causal toyHashGadget_causal n p hp

theorem unconsCheckedToy_causal [HasConsPreimage H F] :
    GadgetCausal (F := F) (H := H) (In := Ptr) (Out := Both Ptr Ptr) unconsCheckedToy :=
  fun n p hp => uncons_causal toyHashGadget_causal n p hp

theorem carUncheckedToy_causal [HasConsPreimage H F] :
    GadgetCausal (F := F) (H := H) (In := Ptr) (Out := Ptr) carUncheckedToy :=
  fun n p hp => carUnchecked_causal toyHashGadget_causal n p hp

theorem cdrUncheckedToy_causal [HasConsPreimage H F] :
    GadgetCausal (F := F) (H := H) (In := Ptr) (Out := Ptr) cdrUncheckedToy := by
  intro n p hp
  simp only [cdrUncheckedToy, allWires_ptr] at hp ⊢
  have hu := unconsUncheckedToy_causal (F := F) (H := H) n p hp
  refine causal_bind
    (P := fun m (cd : Ptr (Lin F) × Ptr (Lin F)) =>
      (cd.1.tag.auxBelow m ∧ cd.1.hash.auxBelow m) ∧
        (cd.2.tag.auxBelow m ∧ cd.2.hash.auxBelow m))
    (Q := fun m (out : Ptr (Lin F)) => out.tag.auxBelow m ∧ out.hash.auxBelow m)
    hu fun m cd _ hcd => ?_
  simpa using hcd.2

end Causality

/-! ## Bundled verification (`Verified` / `AssertSpec.Verified`) -/

section Verified

variable {F H : Type} [FieldModel F]

theorem assertTag_verified (expectedTag : F) (label : String := "pointer tag") :
    (assertTagSpec (F := F) (H := H) expectedTag).Verified
      (fun p => assertTag (H := H) p expectedTag label) :=
  ⟨assertTag_implements expectedTag label, assertTag_causal expectedTag label⟩

theorem assertPtrEq_verified (label : String := "") :
    (assertPtrEqSpec (F := F) (H := H)).Verified
      (fun pq => assertPtrEq (H := H) pq.1 pq.2 label) :=
  ⟨assertPtrEq_implements label, assertPtrEq_causal label⟩

theorem isPtrEqualWith_verified {isEq : Lin F × Lin F → Circuit F H (Lin F)}
    (hi : (isEqualSpec (F := F) (H := H)).Verified isEq) :
    (isPtrEqualSpec (F := F) (H := H)).Verified (isPtrEqualWith isEq) :=
  ⟨isPtrEqualWith_implements hi.implements, isPtrEqualWith_causal hi.causal⟩

theorem isPtrEqual_verified :
    (isPtrEqualSpec (F := F) (H := H)).Verified
      (fun pq => isPtrEqual (F := F) (H := H) pq.1 pq.2) :=
  ⟨isPtrEqual_implements, isPtrEqual_causal⟩

theorem selectPtr_verified :
    (selectPtrSpec (F := F) (H := H)).Verified
      (fun x => selectPtr (F := F) (H := H) x.1 x.2.1 x.2.2) :=
  ⟨selectPtr_implements, selectPtr_causal⟩

theorem toyHashGadget_verified :
    (toyHashSpec (F := F) (H := H)).Verified
      (fun cd => toyHashGadget (F := F) (H := H) cd.1 cd.2) :=
  ⟨toyHashGadget_implements, toyHashGadget_causal⟩

theorem consWith_verified {nativeHash : Ptr F × Ptr F → F}
    {hashPair : Ptr (Lin F) × Ptr (Lin F) → Circuit F H (Lin F)}
    (hv : (ptrHashSpec (F := F) (H := H) nativeHash).Verified hashPair) :
    (consSpec (F := F) (H := H) nativeHash).Verified (consWith hashPair) :=
  ⟨consWith_implements hv.implements, consWith_causal hv.causal⟩

theorem unconsUnchecked_verified [HasConsPreimage H F] {nativeHash : Ptr F × Ptr F → F}
    {hashPair : Ptr (Lin F) × Ptr (Lin F) → Circuit F H (Lin F)}
    (hv : (ptrHashSpec (F := F) (H := H) nativeHash).Verified hashPair) :
    (unconsSpec (F := F) (H := H) nativeHash).Verified (unconsUnchecked hashPair) :=
  ⟨unconsUnchecked_implements hv.implements, unconsUnchecked_causal hv.causal⟩

theorem uncons_verified [HasConsPreimage H F] {nativeHash : Ptr F × Ptr F → F}
    {hashPair : Ptr (Lin F) × Ptr (Lin F) → Circuit F H (Lin F)}
    (hv : (ptrHashSpec (F := F) (H := H) nativeHash).Verified hashPair) :
    (unconsCheckedSpec (F := F) (H := H) nativeHash).Verified (uncons hashPair) :=
  ⟨uncons_implements hv.implements, uncons_causal hv.causal⟩

theorem carUnchecked_verified [HasConsPreimage H F] {nativeHash : Ptr F × Ptr F → F}
    {hashPair : Ptr (Lin F) × Ptr (Lin F) → Circuit F H (Lin F)}
    (hv : (ptrHashSpec (F := F) (H := H) nativeHash).Verified hashPair) :
    (carSpec (F := F) (H := H) nativeHash).Verified (carUnchecked hashPair) :=
  ⟨carUnchecked_implements hv.implements, carUnchecked_causal hv.causal⟩

theorem carChecked_verified [HasConsPreimage H F] {nativeHash : Ptr F × Ptr F → F}
    {hashPair : Ptr (Lin F) × Ptr (Lin F) → Circuit F H (Lin F)}
    (hv : (ptrHashSpec (F := F) (H := H) nativeHash).Verified hashPair) :
    (carCheckedSpec (F := F) (H := H) nativeHash).Verified (carChecked hashPair) :=
  ⟨carChecked_implements hv.implements, carChecked_causal hv.causal⟩

theorem unconsUncheckedToy_verified [HasConsPreimage H F] :
    (unconsSpec (F := F) (H := H) (fun cd => toyHash cd.1 cd.2)).Verified
      (unconsUncheckedToy (F := F) (H := H)) :=
  ⟨unconsUncheckedToy_implements, unconsUncheckedToy_causal⟩

theorem unconsCheckedToy_verified [HasConsPreimage H F] :
    (unconsCheckedSpec (F := F) (H := H) (fun cd => toyHash cd.1 cd.2)).Verified
      (unconsCheckedToy (F := F) (H := H)) :=
  ⟨unconsCheckedToy_implements, unconsCheckedToy_causal⟩

theorem carUncheckedToy_verified [HasConsPreimage H F] :
    (carSpec (F := F) (H := H) (fun cd => toyHash cd.1 cd.2)).Verified
      (carUncheckedToy (F := F) (H := H)) :=
  ⟨carUncheckedToy_implements, carUncheckedToy_causal⟩

theorem cdrUncheckedToy_verified [HasConsPreimage H F] :
    (cdrSpec (F := F) (H := H) (fun cd => toyHash cd.1 cd.2)).Verified
      (cdrUncheckedToy (F := F) (H := H)) :=
  ⟨cdrUncheckedToy_implements, cdrUncheckedToy_causal⟩

end Verified

end Lurk
