module

public import LurkProofs.Field
public import LurkProofs.Tactics
public import LurkProofs.Gadgets.IsEqual
public import LurkProofs.Gadgets.Bool
public import Lurk.Circuit.Spec
public import Lurk.Gadgets.Cons

/-!
# Verification of Lurk pointer and cons-cell gadgets

Proves soundness and completeness for:
* `assertTag` and `assertPtrEq` (via non-vacuous `AssertSpec`s);
* `isPtrEqual` / `isPtrEqualWith` and `selectPtr` (boolean pointer equality and selection);
* `toyHashGadget` (exact agreement with `toyHash`);
* `consWith`, `uncons`, `unconsUnchecked`, `carChecked`, `carUnchecked` — parameterized
  compositionally (docs/decisions.md, D12) over any hash gadget implementing `ptrHashSpec`;
* Concrete `toyHash`-backed corollaries for `unconsUncheckedToy`, `unconsCheckedToy`,
  `carUncheckedToy`, and `cdrUncheckedToy`.

For tag-checked gadgets (`uncons`, `carChecked`, `unconsCheckedToy`), `p.tag = consTag`
lives in `advice` (completeness-only) and `post` rather than `pre`, so `Implements.sound` itself
requires NO precondition on `p.tag` against any prover (AUD-11).
-/

@[expose] public section

namespace Lurk

variable {F H : Type} [FieldModel F]

/-! ## Pointer tag assertion and equality -/

/-- Specification for `assertTag`: unconditionally enforces `p.tag = expectedTag` in `Sound`, and
assumes `p.tag = expectedTag` in `Complete` (AUD-12). -/
def assertTagSpec (expectedTag : F) : AssertSpec F H Ptr where
  prop p := p.tag = expectedTag

/-- Unconditional soundness of `assertTag`: satisfied constraints force `p.tag = expectedTag`. -/
theorem assertTag_sound (expectedTag : F) (label : String := "pointer tag") :
    (assertTagSpec (F := F) (H := H) expectedTag).Sound
      (fun p => assertTag (H := H) p expectedTag label) := by
  intro n env p _ hc
  circuit_simp [assertTag, assertEq] at hc
  exact sub_eq_zero.mp (by simpa using hc)

/-- Completeness of `assertTag`: a pointer with `p.tag = expectedTag` satisfies the constraint. -/
theorem assertTag_complete (expectedTag : F) (label : String := "pointer tag") :
    (assertTagSpec (F := F) (H := H) expectedTag).Complete
      (fun p => assertTag (H := H) p expectedTag label) := by
  intro n h env p _ hprop _ _
  simp only [assertTagSpec, evalShape_ptr] at hprop
  circuit_simp [assertTag, assertEq, hprop]
  ring

theorem assertTag_implements (expectedTag : F) (label : String := "pointer tag") :
    (assertTagSpec (F := F) (H := H) expectedTag).Implements
      (fun p => assertTag (H := H) p expectedTag label) :=
  ⟨assertTag_sound expectedTag label, assertTag_complete expectedTag label⟩

/-- Specification for `assertPtrEq`: unconditionally enforces pointer equality `p = q` in `Sound`,
and assumes `p = q` in `Complete` (AUD-12). -/
def assertPtrEqSpec : AssertSpec F H (Both Ptr Ptr) where
  prop pq := pq.1 = pq.2

/-- Unconditional soundness of `assertPtrEq`: satisfied constraints force equal tags and hashes. -/
theorem assertPtrEq_sound (label : String := "") :
    (assertPtrEqSpec (F := F) (H := H)).Sound
      (fun pq => assertPtrEq (H := H) pq.1 pq.2 label) := by
  intro n env pq _ hc
  simp [assertPtrEq, assertEq] at hc
  obtain ⟨htag, hhash⟩ := hc
  simp only [assertPtrEqSpec, evalShape_both, evalShape_ptr]
  ext
  · exact sub_eq_zero.mp htag
  · exact sub_eq_zero.mp hhash

/-- Completeness of `assertPtrEq`: equal pointer values satisfy the constraints. -/
theorem assertPtrEq_complete (label : String := "") :
    (assertPtrEqSpec (F := F) (H := H)).Complete
      (fun pq => assertPtrEq (H := H) pq.1 pq.2 label) := by
  intro n h env pq _ hprop _ _
  simp only [assertPtrEqSpec, evalShape_both, evalShape_ptr, Ptr.mk.injEq] at hprop
  obtain ⟨htag, hhash⟩ := hprop
  simp [assertPtrEq, assertEq, htag, hhash]

theorem assertPtrEq_implements (label : String := "") :
    (assertPtrEqSpec (F := F) (H := H)).Implements
      (fun pq => assertPtrEq (H := H) pq.1 pq.2 label) :=
  ⟨assertPtrEq_sound label, assertPtrEq_complete label⟩

/-- Specification for `isPtrEqualWith` / `isPtrEqual`: returns `1` iff `p = q`, else `0`. -/
def isPtrEqualSpec : Spec F H (Both Ptr Ptr) Single where
  post pq b := b = if pq.1 = pq.2 then 1 else 0

theorem isPtrEqualWith_sound {isEq : Lin F × Lin F → Circuit F H (Lin F)}
    (hs : Sound (In := Both Single Single) (Out := Single) isEq isEqualSpec) :
    Sound (In := Both Ptr Ptr) (Out := Single) (isPtrEqualWith isEq) isPtrEqualSpec := by
  intro n env ⟨p, q⟩ _ hc
  circuit_simp [isPtrEqualWith] at hc
  obtain ⟨htagC, hhashC, handC⟩ := hc
  let tagW := (isEq (p.tag, q.tag)).output n
  let n1 := n + (isEq (p.tag, q.tag)).size n
  let hashW := (isEq (p.hash, q.hash)).output n1
  let n2 := n1 + (isEq (p.hash, q.hash)).size n1
  have htag := hs n env (p.tag, q.tag) trivial htagC
  have hhash := hs n1 env (p.hash, q.hash) trivial hhashC
  simp only [isEqualSpec, evalShape_both, evalShape_single] at htag hhash
  have htagBool : IsBool (tagW.eval env) := by
    simp only [IsBool, tagW, htag]; split_ifs <;> simp
  have hhashBool : IsBool (hashW.eval env) := by
    simp only [IsBool, hashW, hhash]; split_ifs <;> simp
  have hand := boolAnd_sound (F := F) (H := H) n2 env (tagW, hashW) ⟨htagBool, hhashBool⟩ handC
  simp only [boolAndSpec, evalShape_both, evalShape_single] at hand
  simp only [isPtrEqualSpec, evalShape_both, evalShape_single, evalShape_ptr, isPtrEqualWith]
  circuit_simp
  rw [show ((boolAnd tagW hashW).output n2).eval env =
      (if tagW.eval env = 1 ∧ hashW.eval env = 1 then 1 else 0) from hand]
  simp only [tagW, hashW, htag, hhash, Ptr.mk.injEq]
  by_cases h1 : p.tag.eval env = q.tag.eval env <;>
    by_cases h2 : p.hash.eval env = q.hash.eval env <;>
    simp [h1, h2]

theorem isPtrEqualWith_complete {isEq : Lin F × Lin F → Circuit F H (Lin F)}
    (hi : Implements (In := Both Single Single) (Out := Single) isEq isEqualSpec) :
    Complete (In := Both Ptr Ptr) (Out := Single) (isPtrEqualWith isEq) isPtrEqualSpec := by
  intro n h env ⟨p, q⟩ _ _ hh
  circuit_simp [isPtrEqualWith] at hh ⊢
  obtain ⟨htagH, hhashH, handH⟩ := hh
  have htagC := hi.complete n h env (p.tag, q.tag) trivial trivial htagH
  have htag := hi.sound n env (p.tag, q.tag) trivial htagC
  let n1 := n + (isEq (p.tag, q.tag)).size n
  have hhashC := hi.complete n1 h env (p.hash, q.hash) trivial trivial hhashH
  have hhash := hi.sound n1 env (p.hash, q.hash) trivial hhashC
  simp only [isEqualSpec, evalShape_both, evalShape_single] at htag hhash
  have htagBool : IsBool (((isEq (p.tag, q.tag)).output n).eval env) := by
    simp only [IsBool, htag]; split_ifs <;> simp
  have hhashBool : IsBool (((isEq (p.hash, q.hash)).output n1).eval env) := by
    simp only [IsBool, hhash]; split_ifs <;> simp
  exact ⟨htagC, hhashC,
    boolAnd_complete (F := F) (H := H) _ h env (_, _) ⟨htagBool, hhashBool⟩ trivial handH⟩

theorem isPtrEqualWith_implements {isEq : Lin F × Lin F → Circuit F H (Lin F)}
    (hi : Implements (In := Both Single Single) (Out := Single) isEq isEqualSpec) :
    Implements (In := Both Ptr Ptr) (Out := Single) (isPtrEqualWith isEq) isPtrEqualSpec :=
  ⟨isPtrEqualWith_sound hi.sound, isPtrEqualWith_complete hi⟩

theorem isPtrEqual_implements :
    Implements (In := Both Ptr Ptr) (Out := Single)
      (fun pq => isPtrEqual (F := F) (H := H) pq.1 pq.2) isPtrEqualSpec := by
  have heq : Implements (In := Both Single Single) (Out := Single)
      (fun xy => isEqual (F := F) (H := H) xy.1 xy.2) isEqualSpec := by
    have hi := isEqualWith_implements (F := F) (H := H) isZero_implements
    exact ⟨fun n env xy => hi.sound n env xy, fun n h env xy => hi.complete n h env xy⟩
  exact isPtrEqualWith_implements heq

/-! ## Conditional pointer selection -/

/-- Specification for `selectPtr`: given a boolean `cond` and pointers `(a, b)`,
returns `b` when `cond = 0` and `a` when `cond = 1`. -/
def selectPtrSpec : Spec F H (Both Single (Both Ptr Ptr)) Ptr where
  pre x := x.1 = 0 ∨ x.1 = 1
  post x r := r = if x.1 = 0 then x.2.2 else x.2.1

theorem selectPtr_sound :
    Sound (In := Both Single (Both Ptr Ptr)) (Out := Ptr)
      (fun x => selectPtr (F := F) (H := H) x.1 x.2.1 x.2.2) selectPtrSpec := by
  intro n env ⟨cond, a, b⟩ hpre hc
  simp [selectPtrSpec] at hpre
  simp [selectPtr, select] at hc
  simp [selectPtrSpec, selectPtr, select]
  obtain ⟨htag, hhash⟩ := hc
  rcases hpre with h0 | h1
  · simp only [h0, ↓reduceIte]
    rw [h0, zero_mul] at htag hhash
    ext
    · exact sub_eq_zero.mp htag.symm
    · exact sub_eq_zero.mp hhash.symm
  · have hne : cond.eval env ≠ 0 := by rw [h1]; exact one_ne_zero
    simp only [hne, ↓reduceIte]
    rw [h1, one_mul] at htag hhash
    ext
    · linear_combination -htag
    · linear_combination -hhash

theorem selectPtr_complete :
    Complete (In := Both Single (Both Ptr Ptr)) (Out := Ptr)
      (fun x => selectPtr (F := F) (H := H) x.1 x.2.1 x.2.2) selectPtrSpec := by
  intro n h env ⟨cond, a, b⟩ hpre _ hh
  simp [selectPtrSpec] at hpre
  simp [selectPtr, select] at hh ⊢
  obtain ⟨htag, hhash⟩ := hh
  rw [htag, hhash]
  rcases hpre with h0 | h1
  · simp [h0]
  · simp [h1]

theorem selectPtr_implements :
    Implements (In := Both Single (Both Ptr Ptr)) (Out := Ptr)
      (fun x => selectPtr (F := F) (H := H) x.1 x.2.1 x.2.2) selectPtrSpec :=
  ⟨selectPtr_sound, selectPtr_complete⟩

/-! ## Generic specification for a two-pointer hash gadget -/

/-- Specification of any hash gadget taking a pair of pointers `(car, cdr)` and returning
`nativeHash (car, cdr)`. -/
def ptrHashSpec (nativeHash : Ptr F × Ptr F → F) : Spec F H (Both Ptr Ptr) Single where
  post cd out := out = nativeHash cd

/-! ## Stand-in `toyHashGadget` verification -/

/-- Specification for `toyHashGadget`: exact agreement with `toyHash`. -/
def toyHashSpec : Spec F H (Both Ptr Ptr) Single :=
  ptrHashSpec (fun cd => toyHash cd.1 cd.2)

theorem toyHashGadget_sound :
    Sound (In := Both Ptr Ptr) (Out := Single)
      (fun cd => toyHashGadget (F := F) (H := H) cd.1 cd.2) toyHashSpec := by
  intro n env ⟨a, d⟩ _ hc
  simp [toyHashGadget, square, mul] at hc
  simp [toyHashSpec, ptrHashSpec, toyHash, toyHashGadget, square, mul]
  obtain ⟨h1, h2, h3⟩ := hc
  rw [← h3, ← h2, ← h1]

theorem toyHashGadget_complete :
    Complete (In := Both Ptr Ptr) (Out := Single)
      (fun cd => toyHashGadget (F := F) (H := H) cd.1 cd.2) toyHashSpec := by
  intro n h env ⟨a, d⟩ _ _ hh
  simp [toyHashGadget, square, mul] at hh ⊢
  obtain ⟨h1, h2, h3⟩ := hh
  exact ⟨h1.symm, h2.symm, h3.symm⟩

theorem toyHashGadget_implements :
    Implements (In := Both Ptr Ptr) (Out := Single)
      (fun cd => toyHashGadget (F := F) (H := H) cd.1 cd.2) toyHashSpec :=
  ⟨toyHashGadget_sound, toyHashGadget_complete⟩

/-! ## Compositional verification of `consWith` -/

/-- Specification for `consWith`: produces pointer `⟨consTag, nativeHash (car, cdr)⟩`. -/
def consSpec (nativeHash : Ptr F × Ptr F → F) : Spec F H (Both Ptr Ptr) Ptr where
  post cd p := p = ⟨consTag, nativeHash cd⟩

theorem consWith_sound {nativeHash : Ptr F × Ptr F → F}
    {hashPair : Ptr (Lin F) × Ptr (Lin F) → Circuit F H (Lin F)}
    (hs : Sound (In := Both Ptr Ptr) (Out := Single) hashPair (ptrHashSpec nativeHash)) :
    Sound (In := Both Ptr Ptr) (Out := Ptr) (consWith hashPair) (consSpec nativeHash) := by
  intro n env cd _ hc
  simp [consWith] at hc
  have hhash := hs n env cd trivial hc
  simp [ptrHashSpec] at hhash
  simp [consSpec, consWith, hhash]

theorem consWith_complete {nativeHash : Ptr F × Ptr F → F}
    {hashPair : Ptr (Lin F) × Ptr (Lin F) → Circuit F H (Lin F)}
    (hc : Complete (In := Both Ptr Ptr) (Out := Single) hashPair (ptrHashSpec nativeHash)) :
    Complete (In := Both Ptr Ptr) (Out := Ptr) (consWith hashPair) (consSpec nativeHash) := by
  intro n h env cd _ _ hh
  simp [consWith] at hh ⊢
  exact hc n h env cd trivial trivial hh

theorem consWith_implements {nativeHash : Ptr F × Ptr F → F}
    {hashPair : Ptr (Lin F) × Ptr (Lin F) → Circuit F H (Lin F)}
    (hi : Implements (In := Both Ptr Ptr) (Out := Single) hashPair (ptrHashSpec nativeHash)) :
    Implements (In := Both Ptr Ptr) (Out := Ptr) (consWith hashPair) (consSpec nativeHash) :=
  ⟨consWith_sound hi.sound, consWith_complete hi.complete⟩

/-! ## Compositional verification of `unconsUnchecked` and `uncons` -/

/-- Specification for `unconsUnchecked` (kept under `unconsSpec` in Wave 1 for `Poseidon.lean`
compatibility): returns `(car, cdr)` whose `nativeHash` equals `p.hash`. Advice guarantees that
`HasConsPreimage.consPreimage h p.hash` returns a valid preimage; note that `advice` is used ONLY
for completeness, never for soundness. -/
def unconsSpec [HasConsPreimage H F] (nativeHash : Ptr F × Ptr F → F) :
    Spec F H Ptr (Both Ptr Ptr) where
  advice h p :=
    ∃ car cdr, HasConsPreimage.consPreimage h p.hash = some (car, cdr) ∧
      nativeHash (car, cdr) = p.hash
  post p cd := nativeHash cd = p.hash

theorem unconsUnchecked_sound [HasConsPreimage H F] {nativeHash : Ptr F × Ptr F → F}
    {hashPair : Ptr (Lin F) × Ptr (Lin F) → Circuit F H (Lin F)}
    (hs : Sound (In := Both Ptr Ptr) (Out := Single) hashPair (ptrHashSpec nativeHash)) :
    Sound (In := Ptr) (Out := Both Ptr Ptr)
      (unconsUnchecked hashPair) (unconsSpec nativeHash) := by
  intro n env p _ hc
  simp [unconsUnchecked, assertEq] at hc
  obtain ⟨hhashC, heq⟩ := hc
  let carW : Ptr (Lin F) := ⟨.var (.aux n), .var (.aux (n + 1))⟩
  let cdrW : Ptr (Lin F) := ⟨.var (.aux (n + 2)), .var (.aux (n + 3))⟩
  have hhash := hs (n + 4) env (carW, cdrW) trivial hhashC
  simp [ptrHashSpec, carW, cdrW] at hhash
  have heq' : ((hashPair (carW, cdrW)).output (n + 4)).eval env = p.hash.eval env :=
    sub_eq_zero.mp heq
  simp [unconsSpec, unconsUnchecked]
  rw [← hhash, heq']

theorem unconsUnchecked_complete [HasConsPreimage H F] {nativeHash : Ptr F × Ptr F → F}
    {hashPair : Ptr (Lin F) × Ptr (Lin F) → Circuit F H (Lin F)}
    (hi : Implements (In := Both Ptr Ptr) (Out := Single) hashPair (ptrHashSpec nativeHash)) :
    Complete (In := Ptr) (Out := Both Ptr Ptr)
      (unconsUnchecked hashPair) (unconsSpec nativeHash) := by
  intro n h env p _ hadv hh
  simp [unconsSpec] at hadv
  obtain ⟨carV, cdrV, hlookup, hvalid⟩ := hadv
  simp [unconsUnchecked, assertEq] at hh ⊢
  obtain ⟨halloc, hhashH⟩ := hh
  let carW : Ptr (Lin F) := ⟨.var (.aux n), .var (.aux (n + 1))⟩
  let cdrW : Ptr (Lin F) := ⟨.var (.aux (n + 2)), .var (.aux (n + 3))⟩
  have hhashC : ConstraintsHold env ((hashPair (carW, cdrW)).ops (n + 4)) :=
    hi.complete (n + 4) h env (carW, cdrW) trivial trivial hhashH
  have hhashOut := hi.sound (n + 4) env (carW, cdrW) trivial hhashC
  simp [ptrHashSpec, carW, cdrW] at hhashOut
  have h0 : env.aux n = carV.tag := by
    have := halloc 0 (by omega)
    simpa [hlookup] using this
  have h1 : env.aux (n + 1) = carV.hash := by
    have := halloc 1 (by omega)
    simpa [hlookup] using this
  have h2 : env.aux (n + 2) = cdrV.tag := by
    have := halloc 2 (by omega)
    simpa [hlookup] using this
  have h3 : env.aux (n + 3) = cdrV.hash := by
    have := halloc 3 (by omega)
    simpa [hlookup] using this
  refine ⟨hhashC, ?_⟩
  rw [hhashOut, h0, h1, h2, h3, hvalid, sub_self]

theorem unconsUnchecked_implements [HasConsPreimage H F] {nativeHash : Ptr F × Ptr F → F}
    {hashPair : Ptr (Lin F) × Ptr (Lin F) → Circuit F H (Lin F)}
    (hi : Implements (In := Both Ptr Ptr) (Out := Single) hashPair (ptrHashSpec nativeHash)) :
    Implements (In := Ptr) (Out := Both Ptr Ptr)
      (unconsUnchecked hashPair) (unconsSpec nativeHash) :=
  ⟨unconsUnchecked_sound hi.sound, unconsUnchecked_complete hi⟩

/-- Temporary Wave 1 compatibility alias for `Poseidon.lean` (removed in Wave 3). -/
theorem unconsWith_implements [HasConsPreimage H F] {nativeHash : Ptr F × Ptr F → F}
    {hashPair : Ptr (Lin F) × Ptr (Lin F) → Circuit F H (Lin F)}
    (hi : Implements (In := Both Ptr Ptr) (Out := Single) hashPair (ptrHashSpec nativeHash)) :
    Implements (In := Ptr) (Out := Both Ptr Ptr) (unconsWith hashPair) (unconsSpec nativeHash) :=
  unconsUnchecked_implements hi

/-- Specification for tag-checked `uncons` (kept under `unconsCheckedSpec` in Wave 1 for
`Poseidon.lean` compatibility): `advice` requires `p.tag = consTag` and a valid preimage
(completeness only), while `Sound` holds unconditionally (`pre := True`) and guarantees
`p.tag = consTag ∧ nativeHash (car, cdr) = p.hash` (AUD-11). -/
def unconsCheckedSpec [HasConsPreimage H F] (nativeHash : Ptr F × Ptr F → F) :
    Spec F H Ptr (Both Ptr Ptr) where
  advice h p :=
    p.tag = consTag ∧
    ∃ car cdr, HasConsPreimage.consPreimage h p.hash = some (car, cdr) ∧
      nativeHash (car, cdr) = p.hash
  post p cd := p.tag = consTag ∧ nativeHash cd = p.hash

theorem uncons_sound [HasConsPreimage H F] {nativeHash : Ptr F × Ptr F → F}
    {hashPair : Ptr (Lin F) × Ptr (Lin F) → Circuit F H (Lin F)}
    (hs : Sound (In := Both Ptr Ptr) (Out := Single) hashPair (ptrHashSpec nativeHash)) :
    Sound (In := Ptr) (Out := Both Ptr Ptr) (uncons hashPair) (unconsCheckedSpec nativeHash) := by
  intro n env p _ hc
  simp [uncons, assertEq] at hc
  obtain ⟨htag, huncons⟩ := hc
  have hpost := unconsUnchecked_sound hs n env p trivial huncons
  simp [unconsSpec] at hpost
  refine ⟨sub_eq_zero.mp htag, ?_⟩
  simpa [uncons, assertEq] using hpost

theorem uncons_complete [HasConsPreimage H F] {nativeHash : Ptr F × Ptr F → F}
    {hashPair : Ptr (Lin F) × Ptr (Lin F) → Circuit F H (Lin F)}
    (hi : Implements (In := Both Ptr Ptr) (Out := Single) hashPair (ptrHashSpec nativeHash)) :
    Complete (In := Ptr) (Out := Both Ptr Ptr) (uncons hashPair) (unconsCheckedSpec nativeHash) := by
  intro n h env p _ hadv hh
  simp [unconsCheckedSpec] at hadv
  obtain ⟨htag, hadv'⟩ := hadv
  simp [uncons, assertEq] at hh ⊢
  refine ⟨sub_eq_zero.mpr htag, ?_⟩
  exact unconsUnchecked_complete hi n h env p trivial hadv' hh

theorem uncons_implements [HasConsPreimage H F] {nativeHash : Ptr F × Ptr F → F}
    {hashPair : Ptr (Lin F) × Ptr (Lin F) → Circuit F H (Lin F)}
    (hi : Implements (In := Both Ptr Ptr) (Out := Single) hashPair (ptrHashSpec nativeHash)) :
    Implements (In := Ptr) (Out := Both Ptr Ptr)
      (uncons hashPair) (unconsCheckedSpec nativeHash) :=
  ⟨uncons_sound hi.sound, uncons_complete hi⟩

/-- Temporary Wave 1 compatibility corollary for `Poseidon.lean`: 1-line specialization of
`uncons_sound` (removed in Wave 3). -/
theorem unconsCheckedWith_sound_uncond [HasConsPreimage H F] {nativeHash : Ptr F × Ptr F → F}
    {hashPair : Ptr (Lin F) × Ptr (Lin F) → Circuit F H (Lin F)}
    (hs : Sound (In := Both Ptr Ptr) (Out := Single) hashPair (ptrHashSpec nativeHash))
    (n : Nat) (env : Env F) (p : Ptr (Lin F))
    (hc : ConstraintsHold env ((unconsCheckedWith hashPair p).ops n)) :
    (evalShape (In := Ptr) env p).tag = consTag ∧
      nativeHash (evalShape (In := Both Ptr Ptr) env ((unconsCheckedWith hashPair p).output n)) =
        (evalShape (In := Ptr) env p).hash :=
  uncons_sound hs n env p trivial hc

/-- Temporary Wave 1 compatibility alias for `Poseidon.lean` (removed in Wave 3). -/
theorem unconsCheckedWith_implements [HasConsPreimage H F] {nativeHash : Ptr F × Ptr F → F}
    {hashPair : Ptr (Lin F) × Ptr (Lin F) → Circuit F H (Lin F)}
    (hi : Implements (In := Both Ptr Ptr) (Out := Single) hashPair (ptrHashSpec nativeHash)) :
    Implements (In := Ptr) (Out := Both Ptr Ptr)
      (unconsCheckedWith hashPair) (unconsCheckedSpec nativeHash) :=
  uncons_implements hi

/-! ## Compositional verification of `carUnchecked` and `carChecked` -/

/-- Specification for `carUnchecked`: returns a pointer `a` such that some `d` hashes with `a` to
`p.hash`. -/
def carSpec [HasConsPreimage H F] (nativeHash : Ptr F × Ptr F → F) : Spec F H Ptr Ptr where
  advice h p :=
    ∃ car cdr, HasConsPreimage.consPreimage h p.hash = some (car, cdr) ∧
      nativeHash (car, cdr) = p.hash
  post p a := ∃ d, nativeHash (a, d) = p.hash

theorem carUnchecked_sound [HasConsPreimage H F] {nativeHash : Ptr F × Ptr F → F}
    {hashPair : Ptr (Lin F) × Ptr (Lin F) → Circuit F H (Lin F)}
    (hs : Sound (In := Both Ptr Ptr) (Out := Single) hashPair (ptrHashSpec nativeHash)) :
    Sound (In := Ptr) (Out := Ptr) (carUnchecked hashPair) (carSpec nativeHash) := by
  intro n env p _ hc
  simp [carUnchecked] at hc
  have hpost := unconsUnchecked_sound hs n env p trivial hc
  simp [unconsSpec] at hpost
  refine ⟨evalShape (In := Ptr) env ((unconsUnchecked hashPair p).output n).2, ?_⟩
  simpa [carUnchecked] using hpost

theorem carUnchecked_complete [HasConsPreimage H F] {nativeHash : Ptr F × Ptr F → F}
    {hashPair : Ptr (Lin F) × Ptr (Lin F) → Circuit F H (Lin F)}
    (hi : Implements (In := Both Ptr Ptr) (Out := Single) hashPair (ptrHashSpec nativeHash)) :
    Complete (In := Ptr) (Out := Ptr) (carUnchecked hashPair) (carSpec nativeHash) := by
  intro n h env p _ hadv hh
  simp [carUnchecked] at hh ⊢
  exact unconsUnchecked_complete hi n h env p trivial hadv hh

theorem carUnchecked_implements [HasConsPreimage H F] {nativeHash : Ptr F × Ptr F → F}
    {hashPair : Ptr (Lin F) × Ptr (Lin F) → Circuit F H (Lin F)}
    (hi : Implements (In := Both Ptr Ptr) (Out := Single) hashPair (ptrHashSpec nativeHash)) :
    Implements (In := Ptr) (Out := Ptr) (carUnchecked hashPair) (carSpec nativeHash) :=
  ⟨carUnchecked_sound hi.sound, carUnchecked_complete hi⟩

/-- Specification for `carChecked`: `advice` requires `p.tag = consTag` and a valid preimage
(completeness only), while `Sound` holds unconditionally (`pre := True`) and guarantees
`p.tag = consTag` and a valid `car` (AUD-11). -/
def carCheckedSpec [HasConsPreimage H F] (nativeHash : Ptr F × Ptr F → F) : Spec F H Ptr Ptr where
  advice h p :=
    p.tag = consTag ∧
    ∃ car cdr, HasConsPreimage.consPreimage h p.hash = some (car, cdr) ∧
      nativeHash (car, cdr) = p.hash
  post p a := p.tag = consTag ∧ ∃ d, nativeHash (a, d) = p.hash

theorem carChecked_sound [HasConsPreimage H F] {nativeHash : Ptr F × Ptr F → F}
    {hashPair : Ptr (Lin F) × Ptr (Lin F) → Circuit F H (Lin F)}
    (hs : Sound (In := Both Ptr Ptr) (Out := Single) hashPair (ptrHashSpec nativeHash)) :
    Sound (In := Ptr) (Out := Ptr) (carChecked hashPair) (carCheckedSpec nativeHash) := by
  intro n env p _ hc
  simp [carChecked] at hc
  have hpost := uncons_sound hs n env p trivial hc
  simp [unconsCheckedSpec] at hpost
  refine ⟨hpost.1, evalShape (In := Ptr) env ((uncons hashPair p).output n).2, ?_⟩
  simpa [carChecked] using hpost.2

theorem carChecked_complete [HasConsPreimage H F] {nativeHash : Ptr F × Ptr F → F}
    {hashPair : Ptr (Lin F) × Ptr (Lin F) → Circuit F H (Lin F)}
    (hi : Implements (In := Both Ptr Ptr) (Out := Single) hashPair (ptrHashSpec nativeHash)) :
    Complete (In := Ptr) (Out := Ptr) (carChecked hashPair) (carCheckedSpec nativeHash) := by
  intro n h env p _ hadv hh
  simp [carCheckedSpec] at hadv
  simp [carChecked] at hh ⊢
  exact uncons_complete hi n h env p trivial hadv hh

theorem carChecked_implements [HasConsPreimage H F] {nativeHash : Ptr F × Ptr F → F}
    {hashPair : Ptr (Lin F) × Ptr (Lin F) → Circuit F H (Lin F)}
    (hi : Implements (In := Both Ptr Ptr) (Out := Single) hashPair (ptrHashSpec nativeHash)) :
    Implements (In := Ptr) (Out := Ptr) (carChecked hashPair) (carCheckedSpec nativeHash) :=
  ⟨carChecked_sound hi.sound, carChecked_complete hi⟩

/-! ## Concrete test-only `toyHash`-backed corollaries -/

theorem unconsUncheckedToy_implements [HasConsPreimage H F] :
    Implements (In := Ptr) (Out := Both Ptr Ptr)
      (unconsUncheckedToy (F := F) (H := H))
      (unconsSpec (H := H) (fun cd => toyHash cd.1 cd.2)) := by
  have hi := unconsUnchecked_implements (F := F) (H := H) toyHashGadget_implements
  exact ⟨fun n env p => hi.sound n env p, fun n h env p => hi.complete n h env p⟩

theorem unconsCheckedToy_implements [HasConsPreimage H F] :
    Implements (In := Ptr) (Out := Both Ptr Ptr)
      (unconsCheckedToy (F := F) (H := H))
      (unconsCheckedSpec (H := H) (fun cd => toyHash cd.1 cd.2)) := by
  have hi := uncons_implements (F := F) (H := H) toyHashGadget_implements
  exact ⟨fun n env p => hi.sound n env p, fun n h env p => hi.complete n h env p⟩

theorem carUncheckedToy_implements [HasConsPreimage H F] :
    Implements (In := Ptr) (Out := Ptr)
      (carUncheckedToy (F := F) (H := H)) (carSpec (H := H) (fun cd => toyHash cd.1 cd.2)) := by
  have hi := carUnchecked_implements (F := F) (H := H) toyHashGadget_implements
  exact ⟨fun n env p => hi.sound n env p, fun n h env p => hi.complete n h env p⟩

/-- Specification for `cdrUncheckedToy`: returns a pointer `d` such that some `a` hashes with
`d` to `p.hash`. -/
def cdrSpec [HasConsPreimage H F] (nativeHash : Ptr F × Ptr F → F) : Spec F H Ptr Ptr where
  advice h p :=
    ∃ car cdr, HasConsPreimage.consPreimage h p.hash = some (car, cdr) ∧
      nativeHash (car, cdr) = p.hash
  post p d := ∃ a, nativeHash (a, d) = p.hash

theorem cdrUncheckedToy_implements [HasConsPreimage H F] :
    Implements (In := Ptr) (Out := Ptr)
      (cdrUncheckedToy (F := F) (H := H)) (cdrSpec (H := H) (fun cd => toyHash cd.1 cd.2)) := by
  refine ⟨?_, ?_⟩
  · intro n env p _ hc
    simp [cdrUncheckedToy] at hc
    have hpost := (unconsUncheckedToy_implements (F := F) (H := H)).sound n env p trivial hc
    simp [unconsSpec] at hpost
    refine ⟨evalShape (In := Ptr) env ((unconsUncheckedToy (F := F) (H := H) p).output n).1, ?_⟩
    simpa [cdrUncheckedToy] using hpost
  · intro n h env p _ hadv hh
    simp [cdrUncheckedToy] at hh ⊢
    exact (unconsUncheckedToy_implements (F := F) (H := H)).complete n h env p trivial hadv hh

end Lurk
