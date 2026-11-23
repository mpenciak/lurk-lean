module

public import LurkProofs.Field
public import LurkProofs.Witness
public import LurkProofs.Compiler
public import LurkProofs.Causality.Helpers
public import Lurk.Circuit.PubInput
public import Lurk.Gadgets.PubInput

/-!
# Verification of tracked public-input allocation (`PubShape` and `PubCircuit`)

Proves:
1. **`LawfulPubShape`**: certifies that `PubShape` instances have consistent width, exact
   `encodePub` size, `evalShape (Env.ofArrays pub aux) (pubWires offset) = decodePub pub offset`,
   slice round-trip `decodePub_of_slice` (yielding `evalShape (Env.ofArrays (encodePub v) aux)
   (pubWires 0) = v` and `decodePub (encodePub v) 0 = v`), causality (`AllWires.all (Lin.auxBelow 0)`),
   and `Lin.inRange` bounds for `offset + pubWidth ≤ numPub`.
2. **`LawfulPubShape` instances** for all core shapes (`Single`, `UnitShape`, `Both`, `VecOf` /
   `Vec`) and gadget shapes (`Ptr`, `CurvePoint`, `Limbs`, `R1CSInstance`, `RelaxedR1CSInstance`,
   `CycleR1CSInstance`, `CycleRelaxedR1CSInstance`).
3. **End-to-end `compileWithPubShape` theorems**:
   - `Verified.compilePub_sound_isSat` / `Verified.compilePub_sound_isSat_raw`
   - `Verified.compilePub_complete_isSat`
   - `AssertSpec.Verified.compilePub_sound_isSat` / `AssertSpec.Verified.compilePub_sound_isSat_raw`
   - `AssertSpec.Verified.compilePub_complete_isSat`
4. **`PubCircuit.compile` bridge to `compileOps`**: structural spec, witness honesty, `R1CS.isSat`
   equivalence, soundness/completeness theorems, and compositional `ConstraintsHold`/`Honest`/
   `OpsCausal` lemmas for `PubCircuit` primitives.
-/

@[expose] public section

namespace Lurk

/-! ## Array slice helpers -/

section ArrayHelpers

private theorem getD_of_lt {α : Type} (a : Array α) (i : Nat) (d : α) (hi : i < a.size) :
    a.getD i d = a[i] := by
  simp [Array.getD, hi]

private theorem getD_append_left {α : Type} (a b : Array α) {i : Nat} (d : α) (hi : i < a.size) :
    (a ++ b).getD i d = a.getD i d := by
  have hi' : i < (a ++ b).size := by simp; omega
  rw [getD_of_lt _ _ _ hi', getD_of_lt _ _ _ hi, Array.getElem_append_left hi]

private theorem getD_append_right {α : Type} (a b : Array α) {j : Nat} (d : α) (hj : j < b.size) :
    (a ++ b).getD (a.size + j) d = b.getD j d := by
  have hj' : a.size + j < (a ++ b).size := by simp; omega
  rw [getD_of_lt _ _ _ hj', getD_of_lt _ _ _ hj, Array.getElem_append_right (Nat.le_add_right _ _)]
  simp

private theorem getD_append_right_zero {α : Type} (a b : Array α) (d : α) (hb : 0 < b.size) :
    (a ++ b).getD a.size d = b.getD 0 d := by
  simpa using getD_append_right a b (j := 0) d hb

private theorem foldl_append_size {α β : Type} (f : α → Array β) (w : Nat)
    (xs : List α) (init : Array β) (hf : ∀ x ∈ xs, (f x).size = w) :
    (xs.foldl (fun acc x => acc ++ f x) init).size = init.size + xs.length * w := by
  induction xs generalizing init with
  | nil => simp
  | cons x xs ih =>
      simp only [List.foldl_cons, List.length_cons]
      have hx : (f x).size = w := hf x (List.mem_cons_self ..)
      have hxs : ∀ y ∈ xs, (f y).size = w := fun y hy => hf y (List.mem_cons_of_mem _ hy)
      rw [ih (init ++ f x) hxs, Array.size_append, hx, Nat.succ_mul]
      omega

private theorem foldl_append_getD_lt {α β : Type} (f : α → Array β) (d : β)
    (xs : List α) (init : Array β) {j : Nat} (hj : j < init.size) :
    (xs.foldl (fun acc x => acc ++ f x) init).getD j d = init.getD j d := by
  induction xs generalizing init with
  | nil => rfl
  | cons x xs ih =>
      simp only [List.foldl_cons]
      have hj' : j < (init ++ f x).size := by simp; omega
      rw [ih (init ++ f x) hj', getD_append_left init (f x) d hj]

private theorem foldl_append_getD {α β : Type} (f : α → Array β) (w : Nat) (d : β)
    (xs : List α) (init : Array β) (hf : ∀ x ∈ xs, (f x).size = w)
    {i j : Nat} (hi : i < xs.length) (hj : j < w) :
    (xs.foldl (fun acc x => acc ++ f x) init).getD (init.size + i * w + j) d =
      (f xs[i]).getD j d := by
  induction xs generalizing init i with
  | nil => cases hi
  | cons x xs ih =>
      simp only [List.foldl_cons]
      have hx : (f x).size = w := hf x (List.mem_cons_self ..)
      have hxs : ∀ y ∈ xs, (f y).size = w := fun y hy => hf y (List.mem_cons_of_mem _ hy)
      cases i with
      | zero =>
          simp only [Nat.zero_mul, Nat.add_zero, List.getElem_cons_zero]
          have hlt : init.size + j < (init ++ f x).size := by simp [hx]; omega
          rw [foldl_append_getD_lt f d xs (init ++ f x) hlt,
            getD_append_right init (f x) d (hx ▸ hj)]
      | succ i' =>
          have hi' : i' < xs.length := Nat.lt_of_succ_lt_succ hi
          have hidx : init.size + (i' + 1) * w + j = (init ++ f x).size + i' * w + j := by
            simp only [Array.size_append, hx, Nat.succ_mul]
            omega
          rw [hidx]
          simpa using ih (init ++ f x) hxs hi'

end ArrayHelpers

/-! ## `LawfulPubShape` typeclass and derived properties -/

/-- Laws certifying that a `PubShape T` instance has consistent width, exact `encodePub` length,
agreement between wire evaluation and `decodePub`, slice round-trip, causality (`auxBelow 0`),
and `Lin.inRange` bounds. -/
class LawfulPubShape (T : Type → Type) [PubShape T] [AllWires T] : Prop where
  encodePub_size : ∀ {F : Type} (v : T F),
    (PubShape.encodePub (T := T) v).size = PubShape.pubWidth (T := T)
  evalShape_pubWires_eq_decodePub : ∀ {F : Type} [PrimeField F] (pub aux : Array F) (offset : Nat),
    evalShape (In := T) (Env.ofArrays pub aux) (PubShape.pubWires (T := T) offset) =
      PubShape.decodePub (T := T) pub offset
  decodePub_of_slice : ∀ {F : Type} [Zero F] (v : T F) (arr : Array F) (offset : Nat),
    (∀ i, i < PubShape.pubWidth (T := T) →
      arr.getD (offset + i) 0 = (PubShape.encodePub (T := T) v).getD i 0) →
    PubShape.decodePub (T := T) arr offset = v
  pubWires_auxBelow : ∀ {F : Type} (offset : Nat),
    AllWires.all (T := T) (Lin.auxBelow 0) (PubShape.pubWires (T := T) (F := F) offset)
  pubWires_inRange : ∀ {F : Type} (offset numPub numAux : Nat),
    offset + PubShape.pubWidth (T := T) ≤ numPub →
    AllWires.all (T := T) (fun l : Lin F => l.inRange numPub numAux = true)
      (PubShape.pubWires (T := T) offset)

section DerivedLaws

variable {T : Type → Type} [PubShape T] [AllWires T] [LawfulPubShape T]

/-- `decodePub` at offset `0` inverts `encodePub`. -/
@[simp] theorem LawfulPubShape.decodePub_encodePub {F : Type} [Zero F] (v : T F) :
    PubShape.decodePub (T := T) (PubShape.encodePub (T := T) v) 0 = v := by
  apply LawfulPubShape.decodePub_of_slice v (PubShape.encodePub (T := T) v) 0
  intro i _
  simp

/-- Evaluating `pubWires 0` under `Env.ofArrays (encodePub v) aux` recovers `v` for any `aux`. -/
@[simp] theorem LawfulPubShape.evalShape_pubWires_encodePub {F : Type} [PrimeField F]
    (v : T F) (aux : Array F) :
    evalShape (In := T) (Env.ofArrays (PubShape.encodePub (T := T) v) aux)
      (PubShape.pubWires (T := T) 0) = v := by
  rw [LawfulPubShape.evalShape_pubWires_eq_decodePub, LawfulPubShape.decodePub_encodePub]

/-- Evaluating `pubWires offset` under any array `pub` containing `encodePub v` at `offset`
recovers `v`. -/
theorem LawfulPubShape.evalShape_pubWires_slice {F : Type} [PrimeField F]
    (v : T F) (pub aux : Array F) (offset : Nat)
    (hslice : ∀ i, i < PubShape.pubWidth (T := T) →
      pub.getD (offset + i) 0 = (PubShape.encodePub (T := T) v).getD i 0) :
    evalShape (In := T) (Env.ofArrays pub aux) (PubShape.pubWires (T := T) offset) = v := by
  rw [LawfulPubShape.evalShape_pubWires_eq_decodePub]
  exact LawfulPubShape.decodePub_of_slice v pub offset hslice

end DerivedLaws

/-! ## Core `LawfulPubShape` instances -/

instance : LawfulPubShape Single where
  encodePub_size _ := rfl
  evalShape_pubWires_eq_decodePub _ _ _ := rfl
  decodePub_of_slice v arr offset hslice := by
    have h0 := hslice 0 (by simp)
    simpa using h0
  pubWires_auxBelow _ := trivial
  pubWires_inRange offset numPub _ hle := by
    simp only [allWires_single, pubWires_single, Lin.inRange, decide_eq_true_eq]
    simp only [pubWidth_single] at hle
    omega

instance : LawfulPubShape UnitShape where
  encodePub_size _ := rfl
  evalShape_pubWires_eq_decodePub _ _ _ := rfl
  decodePub_of_slice v _ _ _ := by
    cases v
    rfl
  pubWires_auxBelow _ := trivial
  pubWires_inRange _ _ _ _ := trivial

instance {S T : Type → Type} [PubShape S] [PubShape T] [AllWires S] [AllWires T]
    [LawfulPubShape S] [LawfulPubShape T] : LawfulPubShape (Both S T) where
  encodePub_size xy := by
    simp only [encodePub_both, Array.size_append, pubWidth_both,
      LawfulPubShape.encodePub_size (T := S), LawfulPubShape.encodePub_size (T := T)]
  evalShape_pubWires_eq_decodePub pub aux offset := by
    simp only [pubWires_both, evalShape_both, decodePub_both,
      LawfulPubShape.evalShape_pubWires_eq_decodePub]
  decodePub_of_slice xy arr offset hslice := by
    rcases xy with ⟨x, y⟩
    simp only [decodePub_both, Prod.mk.injEq]
    have hxsz : (PubShape.encodePub (T := S) x).size = PubShape.pubWidth (T := S) :=
      LawfulPubShape.encodePub_size x
    have hysz : (PubShape.encodePub (T := T) y).size = PubShape.pubWidth (T := T) :=
      LawfulPubShape.encodePub_size y
    constructor
    · apply LawfulPubShape.decodePub_of_slice x arr offset
      intro i hi
      have h := hslice i (by simp only [pubWidth_both]; omega)
      simp only [encodePub_both] at h
      rw [h, getD_append_left _ _ 0 (hxsz ▸ hi)]
    · apply LawfulPubShape.decodePub_of_slice y arr (offset + PubShape.pubWidth (T := S))
      intro j hj
      have h := hslice (PubShape.pubWidth (T := S) + j) (by simp only [pubWidth_both]; omega)
      simp only [encodePub_both] at h
      have hidx : offset + PubShape.pubWidth (T := S) + j =
          offset + (PubShape.pubWidth (T := S) + j) := by omega
      rw [hidx, h, ← hxsz, getD_append_right _ _ 0 (hysz ▸ hj)]
  pubWires_auxBelow offset :=
    ⟨LawfulPubShape.pubWires_auxBelow (T := S) offset,
     LawfulPubShape.pubWires_auxBelow (T := T) (offset + PubShape.pubWidth (T := S))⟩
  pubWires_inRange offset numPub numAux hle := by
    simp only [pubWidth_both] at hle
    refine ⟨LawfulPubShape.pubWires_inRange (T := S) offset numPub numAux (by omega),
            LawfulPubShape.pubWires_inRange (T := T) (offset + PubShape.pubWidth (T := S))
              numPub numAux (by omega)⟩

instance {S : Type → Type} [PubShape S] [AllWires S] [LawfulPubShape S] {k : Nat} :
    LawfulPubShape (VecOf S k) where
  encodePub_size v := by
    simp only [encodePub_vecOf, pubWidth_vecOf]
    rw [← Array.foldl_toList]
    rw [foldl_append_size (PubShape.encodePub (T := S)) (PubShape.pubWidth (T := S))
      v.toArray.toList _ (fun x _ => LawfulPubShape.encodePub_size x)]
    simp
  evalShape_pubWires_eq_decodePub pub aux offset := by
    ext i hi
    simp only [pubWires_vecOf, evalShape_vecOf, decodePub_vecOf, Vector.getElem_map,
      Vector.getElem_ofFn, LawfulPubShape.evalShape_pubWires_eq_decodePub]
  decodePub_of_slice v arr offset hslice := by
    ext i hi
    simp only [decodePub_vecOf, Vector.getElem_ofFn]
    apply LawfulPubShape.decodePub_of_slice v[i] arr (offset + i * PubShape.pubWidth (T := S))
    intro j hj
    have hbound : i * PubShape.pubWidth (T := S) + j < k * PubShape.pubWidth (T := S) := by
      have h1 : (i + 1) * PubShape.pubWidth (T := S) ≤ k * PubShape.pubWidth (T := S) :=
        Nat.mul_le_mul_right _ hi
      rw [Nat.succ_mul] at h1
      omega
    have h := hslice (i * PubShape.pubWidth (T := S) + j) (by simpa [pubWidth_vecOf] using hbound)
    have hidx : offset + i * PubShape.pubWidth (T := S) + j =
        offset + (i * PubShape.pubWidth (T := S) + j) := by omega
    rw [hidx, h]
    simp only [encodePub_vecOf]
    rw [← Array.foldl_toList]
    have hlen : i < v.toArray.toList.length := by simp [hi]
    have hfold := foldl_append_getD (PubShape.encodePub (T := S)) (PubShape.pubWidth (T := S)) 0
      v.toArray.toList (Array.emptyWithCapacity (k * PubShape.pubWidth (T := S)))
      (fun x _ => LawfulPubShape.encodePub_size x) hlen hj
    simpa using hfold
  pubWires_auxBelow offset := by
    intro i hi
    simp only [pubWires_vecOf, Vector.getElem_ofFn]
    exact LawfulPubShape.pubWires_auxBelow (T := S) (offset + i * PubShape.pubWidth (T := S))
  pubWires_inRange offset numPub numAux hle := by
    intro i hi
    simp only [pubWires_vecOf, Vector.getElem_ofFn]
    simp only [pubWidth_vecOf] at hle
    apply LawfulPubShape.pubWires_inRange (T := S)
    have h1 : (i + 1) * PubShape.pubWidth (T := S) ≤ k * PubShape.pubWidth (T := S) :=
      Nat.mul_le_mul_right _ hi
    rw [Nat.succ_mul] at h1
    omega

/-! ## Gadget `LawfulPubShape` instances -/

instance : LawfulPubShape Ptr where
  encodePub_size _ := rfl
  evalShape_pubWires_eq_decodePub _ _ _ := rfl
  decodePub_of_slice p arr offset hslice := by
    cases p with
    | mk tag hash =>
      have h0 := hslice 0 (by simp)
      have h1 := hslice 1 (by simp)
      simp only [decodePub_ptr, Ptr.mk.injEq]
      exact ⟨by simpa using h0, by simpa using h1⟩
  pubWires_auxBelow _ := ⟨trivial, trivial⟩
  pubWires_inRange offset numPub _ hle := by
    simp only [allWires_ptr, pubWires_ptr, Lin.inRange, decide_eq_true_eq]
    simp only [pubWidth_ptr] at hle
    omega

instance : LawfulPubShape CurvePoint where
  encodePub_size _ := rfl
  evalShape_pubWires_eq_decodePub _ _ _ := rfl
  decodePub_of_slice p arr offset hslice := by
    cases p with
    | mk x y isInf =>
      have h0 := hslice 0 (by simp)
      have h1 := hslice 1 (by simp)
      have h2 := hslice 2 (by simp)
      simp only [decodePub_curvePoint, CurvePoint.mk.injEq]
      exact ⟨by simpa using h0, by simpa using h1, by simpa using h2⟩
  pubWires_auxBelow _ := ⟨trivial, trivial, trivial⟩
  pubWires_inRange offset numPub _ hle := by
    simp only [allWires_curvePoint, pubWires_curvePoint, Lin.inRange, decide_eq_true_eq]
    simp only [pubWidth_curvePoint] at hle
    omega

instance {k : Nat} : LawfulPubShape (Limbs k) where
  encodePub_size l := by simp
  evalShape_pubWires_eq_decodePub pub aux offset := by
    simp only [pubWires_limbs, evalShape_limbs, decodePub_limbs, Limbs.mk.injEq]
    ext i hi
    simp [Env.ofArrays]
  decodePub_of_slice l arr offset hslice := by
    cases l with
    | mk limbs =>
      simp only [decodePub_limbs, Limbs.mk.injEq]
      ext i hi
      have h := hslice i (by simpa using hi)
      simp only [Vector.getElem_ofFn, encodePub_limbs] at h ⊢
      rw [h, getD_of_lt _ _ _ (by simp [hi])]
      rfl
  pubWires_auxBelow offset := by
    intro i hi
    simp
  pubWires_inRange offset numPub _ hle := by
    intro i hi
    simp only [pubWires_limbs, Vector.getElem_ofFn, Lin.inRange, decide_eq_true_eq]
    simp only [pubWidth_limbs] at hle
    omega

instance : LawfulPubShape R1CSInstance where
  encodePub_size inst := by
    simp [encodePub_r1csInstance, pubWidth_r1csInstance]
  evalShape_pubWires_eq_decodePub pub aux offset := by
    simp [pubWires_r1csInstance, decodePub_r1csInstance, evalShape_r1cs, Env.ofArrays]
  decodePub_of_slice inst arr offset hslice := by
    cases inst with
    | mk commW x =>
      simp only [decodePub_r1csInstance, R1CSInstance.mk.injEq]
      constructor
      · apply LawfulPubShape.decodePub_of_slice commW arr offset
        intro i hi
        have h := hslice i (by simp only [pubWidth_r1csInstance, pubWidth_curvePoint] at hi ⊢; omega)
        simp only [encodePub_r1csInstance] at h
        rw [h, getD_append_left _ _ 0 (by simp only [LawfulPubShape.encodePub_size]; exact hi)]
      · have h3 := hslice 3 (by simp)
        simp only [encodePub_r1csInstance] at h3
        have hsz : (PubShape.encodePub (T := CurvePoint) commW).size = 3 :=
          LawfulPubShape.encodePub_size commW
        rw [h3, ← hsz, getD_append_right_zero _ _ 0 (by simp)]
        simp
  pubWires_auxBelow offset :=
    ⟨LawfulPubShape.pubWires_auxBelow (T := CurvePoint) offset, trivial⟩
  pubWires_inRange offset numPub numAux hle := by
    simp only [pubWidth_r1csInstance] at hle
    refine ⟨LawfulPubShape.pubWires_inRange (T := CurvePoint) offset numPub numAux (by simp; omega),
      ?_⟩
    simp only [pubWires_r1csInstance, Lin.inRange, decide_eq_true_eq]
    omega

instance : LawfulPubShape RelaxedR1CSInstance where
  encodePub_size inst := by
    simp [encodePub_relaxedR1CSInstance, pubWidth_relaxedR1CSInstance]
  evalShape_pubWires_eq_decodePub pub aux offset := by
    simp [pubWires_relaxedR1CSInstance, decodePub_relaxedR1CSInstance, evalShape_relaxedR1CS,
      Env.ofArrays]
  decodePub_of_slice inst arr offset hslice := by
    cases inst with
    | mk commW commE u x =>
      simp only [decodePub_relaxedR1CSInstance, RelaxedR1CSInstance.mk.injEq]
      have hw : (PubShape.encodePub (T := CurvePoint) commW).size = 3 :=
        LawfulPubShape.encodePub_size commW
      have he : (PubShape.encodePub (T := CurvePoint) commE).size = 3 :=
        LawfulPubShape.encodePub_size commE
      refine ⟨?_, ?_, ?_, ?_⟩
      · apply LawfulPubShape.decodePub_of_slice commW arr offset
        intro i hi
        simp only [pubWidth_curvePoint] at hi
        have h := hslice i (by simp only [pubWidth_relaxedR1CSInstance]; omega)
        simp only [encodePub_relaxedR1CSInstance] at h
        rw [h, getD_append_left _ _ 0 (by simp; omega),
          getD_append_left _ _ 0 (by omega)]
      · apply LawfulPubShape.decodePub_of_slice commE arr (offset + 3)
        intro j hj
        simp only [pubWidth_curvePoint] at hj
        have h := hslice (3 + j) (by simp only [pubWidth_relaxedR1CSInstance]; omega)
        simp only [encodePub_relaxedR1CSInstance] at h
        have hidx : offset + 3 + j = offset + (3 + j) := by omega
        rw [hidx, h, getD_append_left _ _ 0 (by simp; omega),
          ← hw, getD_append_right _ _ 0 (by omega)]
      · have h6 := hslice 6 (by simp)
        simp only [encodePub_relaxedR1CSInstance] at h6
        have hsz : (PubShape.encodePub (T := CurvePoint) commW ++
            PubShape.encodePub (T := CurvePoint) commE).size = 6 := by simp
        rw [h6, ← hsz, getD_append_right_zero _ _ 0 (by simp)]
        simp
      · have h7 := hslice 7 (by simp)
        simp only [encodePub_relaxedR1CSInstance] at h7
        have hsz : (PubShape.encodePub (T := CurvePoint) commW ++
            PubShape.encodePub (T := CurvePoint) commE).size = 6 := by simp
        have h7' : (7 : Nat) = (PubShape.encodePub (T := CurvePoint) commW ++
            PubShape.encodePub (T := CurvePoint) commE).size + 1 := by omega
        rw [h7, h7', getD_append_right _ _ 0 (by simp)]
        simp
  pubWires_auxBelow offset :=
    ⟨LawfulPubShape.pubWires_auxBelow (T := CurvePoint) offset,
     LawfulPubShape.pubWires_auxBelow (T := CurvePoint) (offset + 3),
     trivial, trivial⟩
  pubWires_inRange offset numPub numAux hle := by
    simp only [pubWidth_relaxedR1CSInstance] at hle
    refine ⟨LawfulPubShape.pubWires_inRange (T := CurvePoint) offset numPub numAux (by simp; omega),
      LawfulPubShape.pubWires_inRange (T := CurvePoint) (offset + 3) numPub numAux (by simp; omega),
      ?_, ?_⟩
    · simp only [pubWires_relaxedR1CSInstance, Lin.inRange, decide_eq_true_eq]; omega
    · simp only [pubWires_relaxedR1CSInstance, Lin.inRange, decide_eq_true_eq]; omega

instance {arity k : Nat} : LawfulPubShape (CycleR1CSInstance arity k) where
  encodePub_size inst := by
    simp only [encodePub_cycleR1CSInstance, Array.size_append, pubWidth_cycleR1CSInstance,
      LawfulPubShape.encodePub_size (T := CurvePoint),
      LawfulPubShape.encodePub_size (T := VecOf (Limbs k) arity),
      pubWidth_curvePoint, pubWidth_vecOf, pubWidth_limbs]
  evalShape_pubWires_eq_decodePub pub aux offset := by
    simp only [pubWires_cycleR1CSInstance, evalShape_cycleR1CS, decodePub_cycleR1CSInstance,
      LawfulPubShape.evalShape_pubWires_eq_decodePub (T := CurvePoint)]
    congr 1
    exact LawfulPubShape.evalShape_pubWires_eq_decodePub (T := VecOf (Limbs k) arity)
      pub aux (offset + 3)
  decodePub_of_slice inst arr offset hslice := by
    cases inst with
    | mk commW x =>
      simp only [decodePub_cycleR1CSInstance, CycleR1CSInstance.mk.injEq]
      have hw : (PubShape.encodePub (T := CurvePoint) commW).size = 3 :=
        LawfulPubShape.encodePub_size commW
      have hx : (PubShape.encodePub (T := VecOf (Limbs k) arity) x).size = arity * k :=
        LawfulPubShape.encodePub_size (T := VecOf (Limbs k) arity) x
      constructor
      · apply LawfulPubShape.decodePub_of_slice commW arr offset
        intro i hi
        simp only [pubWidth_curvePoint] at hi
        have h := hslice i (by simp only [pubWidth_cycleR1CSInstance]; omega)
        simp only [encodePub_cycleR1CSInstance] at h
        rw [h, getD_append_left _ _ 0 (by omega)]
      · apply LawfulPubShape.decodePub_of_slice (T := VecOf (Limbs k) arity) x arr (offset + 3)
        intro j hj
        simp only [pubWidth_vecOf, pubWidth_limbs] at hj
        have h := hslice (3 + j) (by simp only [pubWidth_cycleR1CSInstance]; omega)
        simp only [encodePub_cycleR1CSInstance] at h
        have hidx : offset + 3 + j = offset + (3 + j) := by omega
        rw [hidx, h, ← hw, getD_append_right _ _ 0 (by omega)]
  pubWires_auxBelow offset :=
    ⟨LawfulPubShape.pubWires_auxBelow (T := CurvePoint) offset,
     LawfulPubShape.pubWires_auxBelow (T := VecOf (Limbs k) arity) (offset + 3)⟩
  pubWires_inRange offset numPub numAux hle := by
    simp only [pubWidth_cycleR1CSInstance] at hle
    exact ⟨LawfulPubShape.pubWires_inRange (T := CurvePoint) offset numPub numAux (by simp; omega),
      LawfulPubShape.pubWires_inRange (T := VecOf (Limbs k) arity) (offset + 3) numPub numAux
        (by simp; omega)⟩

instance {arity k : Nat} : LawfulPubShape (CycleRelaxedR1CSInstance arity k) where
  encodePub_size inst := by
    simp only [encodePub_cycleRelaxedR1CSInstance, Array.size_append,
      pubWidth_cycleRelaxedR1CSInstance,
      LawfulPubShape.encodePub_size (T := CurvePoint),
      LawfulPubShape.encodePub_size (T := VecOf (Limbs k) arity),
      pubWidth_curvePoint, pubWidth_vecOf, pubWidth_limbs, Array.size_singleton]
  evalShape_pubWires_eq_decodePub pub aux offset := by
    simp only [pubWires_cycleRelaxedR1CSInstance, evalShape_cycleRelaxedR1CS,
      decodePub_cycleRelaxedR1CSInstance,
      LawfulPubShape.evalShape_pubWires_eq_decodePub (T := CurvePoint)]
    refine congrArg _ ?_
    exact LawfulPubShape.evalShape_pubWires_eq_decodePub (T := VecOf (Limbs k) arity)
      pub aux (offset + 7)
  decodePub_of_slice inst arr offset hslice := by
    cases inst with
    | mk commW commE u x =>
      simp only [decodePub_cycleRelaxedR1CSInstance, CycleRelaxedR1CSInstance.mk.injEq]
      have hw : (PubShape.encodePub (T := CurvePoint) commW).size = 3 :=
        LawfulPubShape.encodePub_size commW
      have he : (PubShape.encodePub (T := CurvePoint) commE).size = 3 :=
        LawfulPubShape.encodePub_size commE
      have hx : (PubShape.encodePub (T := VecOf (Limbs k) arity) x).size = arity * k :=
        LawfulPubShape.encodePub_size (T := VecOf (Limbs k) arity) x
      have hpre7 : (PubShape.encodePub (T := CurvePoint) commW ++
          PubShape.encodePub (T := CurvePoint) commE ++ #[u]).size = 7 := by
        simp
      have hpre6 : (PubShape.encodePub (T := CurvePoint) commW ++
          PubShape.encodePub (T := CurvePoint) commE).size = 6 := by
        simp
      refine ⟨?_, ?_, ?_, ?_⟩
      · apply LawfulPubShape.decodePub_of_slice commW arr offset
        intro i hi
        simp only [pubWidth_curvePoint] at hi
        have h := hslice i (by simp only [pubWidth_cycleRelaxedR1CSInstance]; omega)
        simp only [encodePub_cycleRelaxedR1CSInstance] at h
        rw [h, getD_append_left _ _ 0 (by omega), getD_append_left _ _ 0 (by omega),
          getD_append_left _ _ 0 (by omega)]
      · apply LawfulPubShape.decodePub_of_slice commE arr (offset + 3)
        intro j hj
        simp only [pubWidth_curvePoint] at hj
        have h := hslice (3 + j) (by simp only [pubWidth_cycleRelaxedR1CSInstance]; omega)
        simp only [encodePub_cycleRelaxedR1CSInstance] at h
        have hidx : offset + 3 + j = offset + (3 + j) := by omega
        rw [hidx, h, getD_append_left _ _ 0 (by omega), getD_append_left _ _ 0 (by omega),
          ← hw, getD_append_right _ _ 0 (by omega)]
      · have h6 := hslice 6 (by simp only [pubWidth_cycleRelaxedR1CSInstance]; omega)
        simp only [encodePub_cycleRelaxedR1CSInstance] at h6
        rw [h6, getD_append_left _ _ 0 (by omega), ← hpre6, getD_append_right_zero _ _ 0 (by simp)]
        simp
      · apply LawfulPubShape.decodePub_of_slice (T := VecOf (Limbs k) arity) x arr (offset + 7)
        intro j hj
        simp only [pubWidth_vecOf, pubWidth_limbs] at hj
        have h := hslice (7 + j) (by simp only [pubWidth_cycleRelaxedR1CSInstance]; omega)
        simp only [encodePub_cycleRelaxedR1CSInstance] at h
        have hidx : offset + 7 + j = offset + (7 + j) := by omega
        rw [hidx, h, ← hpre7, getD_append_right _ _ 0 (by omega)]
  pubWires_auxBelow offset :=
    ⟨LawfulPubShape.pubWires_auxBelow (T := CurvePoint) offset,
     LawfulPubShape.pubWires_auxBelow (T := CurvePoint) (offset + 3),
     trivial,
     LawfulPubShape.pubWires_auxBelow (T := VecOf (Limbs k) arity) (offset + 7)⟩
  pubWires_inRange offset numPub numAux hle := by
    simp only [pubWidth_cycleRelaxedR1CSInstance] at hle
    refine ⟨LawfulPubShape.pubWires_inRange (T := CurvePoint) offset numPub numAux (by simp; omega),
      LawfulPubShape.pubWires_inRange (T := CurvePoint) (offset + 3) numPub numAux (by simp; omega),
      ?_,
      LawfulPubShape.pubWires_inRange (T := VecOf (Limbs k) arity) (offset + 7) numPub numAux
        (by simp; omega)⟩
    simp only [pubWires_cycleRelaxedR1CSInstance, Lin.inRange, decide_eq_true_eq]
    omega

/-! ## End-to-end `compileWithPubShape` soundness and completeness -/

section CompileWithPubShape

variable {F H : Type} [FieldModel F]

/-- **End-to-end Soundness via `compileWithPubShape`**: lifts any `Verified` gadget compiled with
`compileWithPubShape` directly from `R1CS.isSat` on `encodePub x` to `S.post x`. -/
theorem Verified.compilePub_sound_isSat {In Out : Type → Type}
    [PubShape In] [Shape Out] [AllWires In] [AllWires Out] [LawfulPubShape In]
    {main : In (Lin F) → Circuit F H (Out (Lin F))} {S : Spec F H In Out}
    (hv : Verified main S) {c : Compiled F H}
    (hcomp : compileWithPubShape main = .ok c)
    {aux : Array F} {x : In F}
    (haux : aux.size = c.shape.numAux)
    (hpre : S.pre x)
    (hsat : c.shape.isSat (R1CS.assemble aux (PubShape.encodePub (T := In) x)) = true) :
    S.post x (evalShape (Env.ofArrays (PubShape.encodePub (T := In) x) aux)
      ((main (PubShape.pubWires (T := In) 0)).output 0)) := by
  have heval : evalShape (In := In) (Env.ofArrays (PubShape.encodePub (T := In) x) aux)
      (PubShape.pubWires (T := In) 0) = x :=
    LawfulPubShape.evalShape_pubWires_encodePub x aux
  have hpub : (PubShape.encodePub (T := In) x).size = PubShape.pubWidth (T := In) :=
    LawfulPubShape.encodePub_size x
  have hres := hv.compile_sound_isSat hcomp haux hpub (heval.symm ▸ hpre) hsat
  rwa [heval] at hres

/-- **End-to-end Soundness via `compileWithPubShape` on an arbitrary public-input array**:
for any `pub : Array F` of matching length `PubShape.pubWidth (T := In)`, R1CS satisfaction
implies `S.post (PubShape.decodePub pub 0) ...`. -/
theorem Verified.compilePub_sound_isSat_raw {In Out : Type → Type}
    [PubShape In] [Shape Out] [AllWires In] [AllWires Out] [LawfulPubShape In]
    {main : In (Lin F) → Circuit F H (Out (Lin F))} {S : Spec F H In Out}
    (hv : Verified main S) {c : Compiled F H}
    (hcomp : compileWithPubShape main = .ok c)
    {aux pub : Array F}
    (haux : aux.size = c.shape.numAux)
    (hpub : pub.size = PubShape.pubWidth (T := In))
    (hpre : S.pre (PubShape.decodePub (T := In) pub 0))
    (hsat : c.shape.isSat (R1CS.assemble aux pub) = true) :
    S.post (PubShape.decodePub (T := In) pub 0)
      (evalShape (Env.ofArrays pub aux) ((main (PubShape.pubWires (T := In) 0)).output 0)) := by
  have heval : evalShape (In := In) (Env.ofArrays pub aux) (PubShape.pubWires (T := In) 0) =
      PubShape.decodePub (T := In) pub 0 :=
    LawfulPubShape.evalShape_pubWires_eq_decodePub pub aux 0
  have hres := hv.compile_sound_isSat hcomp haux hpub (heval.symm ▸ hpre) hsat
  rwa [heval] at hres

/-- **End-to-end Completeness via `compileWithPubShape`**: lifts any `Verified` gadget compiled
with `compileWithPubShape` directly to `c.isSat h (encodePub x) = true`, discharging both causality
and public-input length automatically via `LawfulPubShape`. -/
theorem Verified.compilePub_complete_isSat {In Out : Type → Type}
    [PubShape In] [Shape Out] [AllWires In] [AllWires Out] [LawfulPubShape In]
    {main : In (Lin F) → Circuit F H (Out (Lin F))} {S : Spec F H In Out}
    (hv : Verified main S) {c : Compiled F H}
    (hcomp : compileWithPubShape main = .ok c)
    {h : H} {x : In F}
    (hpre : S.pre x)
    (hadv : S.advice h x) :
    c.isSat h (PubShape.encodePub (T := In) x) = true := by
  have heval : evalShape (In := In)
      (Env.ofArrays (PubShape.encodePub (T := In) x)
        (c.witgen h (PubShape.encodePub (T := In) x)))
      (PubShape.pubWires (T := In) 0) = x :=
    LawfulPubShape.evalShape_pubWires_encodePub x _
  exact hv.compile_complete_isSat hcomp
    (LawfulPubShape.pubWires_auxBelow (T := In) 0)
    (LawfulPubShape.encodePub_size x)
    (heval.symm ▸ hpre)
    (heval.symm ▸ hadv)

/-- **End-to-end Soundness via `compileWithPubShape` for `AssertSpec.Verified`**: lifts any
verified assertion gadget from `R1CS.isSat` on `encodePub x` directly to `A.prop x`. -/
theorem AssertSpec.Verified.compilePub_sound_isSat {In : Type → Type}
    [PubShape In] [AllWires In] [LawfulPubShape In]
    {main : In (Lin F) → Circuit F H Unit} {A : AssertSpec F H In}
    (hv : A.Verified main) {c : Compiled F H}
    (hcomp : compileWithPubShape main = .ok c)
    {aux : Array F} {x : In F}
    (haux : aux.size = c.shape.numAux)
    (hpre : A.pre x)
    (hsat : c.shape.isSat (R1CS.assemble aux (PubShape.encodePub (T := In) x)) = true) :
    A.prop x := by
  have heval : evalShape (In := In) (Env.ofArrays (PubShape.encodePub (T := In) x) aux)
      (PubShape.pubWires (T := In) 0) = x :=
    LawfulPubShape.evalShape_pubWires_encodePub x aux
  have hpub : (PubShape.encodePub (T := In) x).size = PubShape.pubWidth (T := In) :=
    LawfulPubShape.encodePub_size x
  have hres := hv.compile_sound_isSat hcomp haux hpub (heval.symm ▸ hpre) hsat
  rwa [heval] at hres

/-- **End-to-end Soundness via `compileWithPubShape` for `AssertSpec.Verified` on an arbitrary
public-input array `pub`**. -/
theorem AssertSpec.Verified.compilePub_sound_isSat_raw {In : Type → Type}
    [PubShape In] [AllWires In] [LawfulPubShape In]
    {main : In (Lin F) → Circuit F H Unit} {A : AssertSpec F H In}
    (hv : A.Verified main) {c : Compiled F H}
    (hcomp : compileWithPubShape main = .ok c)
    {aux pub : Array F}
    (haux : aux.size = c.shape.numAux)
    (hpub : pub.size = PubShape.pubWidth (T := In))
    (hpre : A.pre (PubShape.decodePub (T := In) pub 0))
    (hsat : c.shape.isSat (R1CS.assemble aux pub) = true) :
    A.prop (PubShape.decodePub (T := In) pub 0) := by
  have heval : evalShape (In := In) (Env.ofArrays pub aux) (PubShape.pubWires (T := In) 0) =
      PubShape.decodePub (T := In) pub 0 :=
    LawfulPubShape.evalShape_pubWires_eq_decodePub pub aux 0
  have hres := hv.compile_sound_isSat hcomp haux hpub (heval.symm ▸ hpre) hsat
  rwa [heval] at hres

/-- **End-to-end Completeness via `compileWithPubShape` for `AssertSpec.Verified`**: lifts any
verified assertion gadget directly to `c.isSat h (encodePub x) = true`. -/
theorem AssertSpec.Verified.compilePub_complete_isSat {In : Type → Type}
    [PubShape In] [AllWires In] [LawfulPubShape In]
    {main : In (Lin F) → Circuit F H Unit} {A : AssertSpec F H In}
    (hv : A.Verified main) {c : Compiled F H}
    (hcomp : compileWithPubShape main = .ok c)
    {h : H} {x : In F}
    (hpre : A.pre x)
    (hprop : A.prop x)
    (hadv : A.advice h x) :
    c.isSat h (PubShape.encodePub (T := In) x) = true := by
  have heval : evalShape (In := In)
      (Env.ofArrays (PubShape.encodePub (T := In) x)
        (c.witgen h (PubShape.encodePub (T := In) x)))
      (PubShape.pubWires (T := In) 0) = x :=
    LawfulPubShape.evalShape_pubWires_encodePub x _
  exact hv.compile_complete_isSat hcomp
    (LawfulPubShape.pubWires_auxBelow (T := In) 0)
    (LawfulPubShape.encodePub_size x)
    (heval.symm ▸ hpre)
    (heval.symm ▸ hprop)
    (heval.symm ▸ hadv)

end CompileWithPubShape

/-! ## `PubCircuit.compile` bridge to `compileOps` and compositional lemmas -/

section PubCircuitBridge

variable {F H α β : Type}

section Compositional

@[simp] theorem ops_pubCircuit_run_pure (a : α) (p n : Nat) :
    ((Pure.pure a : PubCircuit F H α).run p).ops n = [] := by
  simp

@[simp] theorem ops_pubCircuit_run_bind (c : PubCircuit F H α) (f : α → PubCircuit F H β)
    (p n : Nat) :
    ((c >>= f).run p).ops n =
      (c.run p).ops n ++
        ((f ((c.run p).output n).1).run ((c.run p).output n).2).ops (n + (c.run p).size n) := by
  simp

@[simp] theorem ops_pubCircuit_run_lift (c : Circuit F H α) (p n : Nat) :
    ((PubCircuit.lift c).run p).ops n = c.ops n := by
  simp

@[simp] theorem ops_pubCircuit_run_allocPub (p n : Nat) :
    ((allocPub (F := F) (H := H)).run p).ops n = [] := by
  simp

@[simp] theorem ops_pubCircuit_run_allocPubVec (k p n : Nat) :
    ((allocPubVec (F := F) (H := H) k).run p).ops n = [] := by
  simp

@[simp] theorem ops_pubCircuit_run_allocPubShape (T : Type → Type) [PubShape T] (p n : Nat) :
    ((allocPubShape (F := F) (H := H) T).run p).ops n = [] := by
  simp

@[simp] theorem output_pubCircuit_run_pure (a : α) (p n : Nat) :
    ((Pure.pure a : PubCircuit F H α).run p).output n = (a, p) := by
  simp

@[simp] theorem output_pubCircuit_run_bind (c : PubCircuit F H α) (f : α → PubCircuit F H β)
    (p n : Nat) :
    ((c >>= f).run p).output n =
      ((f ((c.run p).output n).1).run ((c.run p).output n).2).output (n + (c.run p).size n) := by
  simp

@[simp] theorem output_pubCircuit_run_lift (c : Circuit F H α) (p n : Nat) :
    ((PubCircuit.lift c).run p).output n = (c.output n, p) := by
  simp

@[simp] theorem output_pubCircuit_run_scope (name : String) (c : PubCircuit F H α) (p n : Nat) :
    ((PubCircuit.scope name c).run p).output n = (c.run p).output n := by
  simp

@[simp] theorem output_pubCircuit_run_allocPub (p n : Nat) :
    ((allocPub (F := F) (H := H)).run p).output n = (.var (.pub p), p + 1) := by
  simp

@[simp] theorem output_pubCircuit_run_allocPubVec (k p n : Nat) :
    ((allocPubVec (F := F) (H := H) k).run p).output n =
      (Vector.ofFn (fun i : Fin k => .var (.pub (p + i.1))), p + k) := by
  simp

@[simp] theorem output_pubCircuit_run_allocPubShape (T : Type → Type) [PubShape T] (p n : Nat) :
    ((allocPubShape (F := F) (H := H) T).run p).output n =
      (PubShape.pubWires (T := T) p, p + PubShape.pubWidth (T := T)) := by
  simp

@[simp] theorem size_pubCircuit_run_pure (a : α) (p n : Nat) :
    ((Pure.pure a : PubCircuit F H α).run p).size n = 0 := by
  simp

@[simp] theorem size_pubCircuit_run_bind (c : PubCircuit F H α) (f : α → PubCircuit F H β)
    (p n : Nat) :
    ((c >>= f).run p).size n =
      (c.run p).size n +
        ((f ((c.run p).output n).1).run ((c.run p).output n).2).size (n + (c.run p).size n) := by
  simp

@[simp] theorem size_pubCircuit_run_lift (c : Circuit F H α) (p n : Nat) :
    ((PubCircuit.lift c).run p).size n = c.size n := by
  simp

@[simp] theorem size_pubCircuit_run_scope (name : String) (c : PubCircuit F H α) (p n : Nat) :
    ((PubCircuit.scope name c).run p).size n = (c.run p).size n := by
  simp

@[simp] theorem size_pubCircuit_run_allocPub (p n : Nat) :
    ((allocPub (F := F) (H := H)).run p).size n = 0 := by
  simp

@[simp] theorem size_pubCircuit_run_allocPubVec (k p n : Nat) :
    ((allocPubVec (F := F) (H := H) k).run p).size n = 0 := by
  simp

@[simp] theorem size_pubCircuit_run_allocPubShape (T : Type → Type) [PubShape T] (p n : Nat) :
    ((allocPubShape (F := F) (H := H) T).run p).size n = 0 := by
  simp

@[simp] theorem opsCausal_pubCircuit_run_pure (a : α) (p n : Nat) :
    OpsCausal n (((Pure.pure a : PubCircuit F H α).run p).ops n) := by
  simp

@[simp] theorem opsCausal_pubCircuit_run_bind (c : PubCircuit F H α) (f : α → PubCircuit F H β)
    (p n : Nat) :
    OpsCausal n (((c >>= f).run p).ops n) ↔
      OpsCausal n ((c.run p).ops n) ∧
        OpsCausal (n + (c.run p).size n)
          (((f ((c.run p).output n).1).run ((c.run p).output n).2).ops (n + (c.run p).size n)) := by
  simp [Circuit.size]

@[simp] theorem opsCausal_pubCircuit_run_lift (c : Circuit F H α) (p n : Nat) :
    OpsCausal n (((PubCircuit.lift c).run p).ops n) ↔ OpsCausal n (c.ops n) := by
  simp

@[simp] theorem opsCausal_pubCircuit_run_scope (name : String) (c : PubCircuit F H α) (p n : Nat) :
    OpsCausal n (((PubCircuit.scope name c).run p).ops n) ↔ OpsCausal n ((c.run p).ops n) := by
  simp

@[simp] theorem opsCausal_allocPub (p n : Nat) :
    OpsCausal n (((allocPub (F := F) (H := H)).run p).ops n) := by
  simp

@[simp] theorem opsCausal_allocPubVec (k p n : Nat) :
    OpsCausal n (((allocPubVec (F := F) (H := H) k).run p).ops n) := by
  simp

@[simp] theorem opsCausal_allocPubShape (T : Type → Type) [PubShape T] (p n : Nat) :
    OpsCausal n (((allocPubShape (F := F) (H := H) T).run p).ops n) := by
  simp

@[simp] theorem opsCausal_exposePub [PrimeField F] (x : Lin F) (label : String) (p n : Nat) :
    OpsCausal n (((exposePub (H := H) x label).run p).ops n) := by
  simp

@[simp] theorem output_exposePub [PrimeField F] (x : Lin F) (label : String) (p n : Nat) :
    ((exposePub (H := H) x label).run p).output n = (.var (.pub p), p + 1) := by
  simp

@[simp] theorem size_exposePub [PrimeField F] (x : Lin F) (label : String) (p n : Nat) :
    ((exposePub (H := H) x label).run p).size n = 0 := by
  simp

@[simp] theorem constraintsHold_pubCircuit_run_bind [PrimeField F] (env : Env F)
    (c : PubCircuit F H α) (f : α → PubCircuit F H β) (p n : Nat) :
    ConstraintsHold env (((c >>= f).run p).ops n) ↔
      ConstraintsHold env ((c.run p).ops n) ∧
        ConstraintsHold env
          (((f ((c.run p).output n).1).run ((c.run p).output n).2).ops (n + (c.run p).size n)) := by
  simp

@[simp] theorem constraintsHold_pubCircuit_run_lift [PrimeField F] (env : Env F)
    (c : Circuit F H α) (p n : Nat) :
    ConstraintsHold env (((PubCircuit.lift c).run p).ops n) ↔ ConstraintsHold env (c.ops n) := by
  simp

@[simp] theorem constraintsHold_pubCircuit_run_scope [PrimeField F] (env : Env F)
    (name : String) (c : PubCircuit F H α) (p n : Nat) :
    ConstraintsHold env (((PubCircuit.scope name c).run p).ops n) ↔
      ConstraintsHold env ((c.run p).ops n) := by
  simp

@[simp] theorem honest_pubCircuit_run_bind (h : H) (env : Env F)
    (c : PubCircuit F H α) (f : α → PubCircuit F H β) (p n : Nat) :
    Honest h env n (((c >>= f).run p).ops n) ↔
      Honest h env n ((c.run p).ops n) ∧
        Honest h env (n + (c.run p).size n)
          (((f ((c.run p).output n).1).run ((c.run p).output n).2).ops (n + (c.run p).size n)) := by
  simp [Circuit.size]

@[simp] theorem honest_pubCircuit_run_lift (h : H) (env : Env F)
    (c : Circuit F H α) (p n : Nat) :
    Honest h env n (((PubCircuit.lift c).run p).ops n) ↔ Honest h env n (c.ops n) := by
  simp

@[simp] theorem honest_pubCircuit_run_scope (h : H) (env : Env F)
    (name : String) (c : PubCircuit F H α) (p n : Nat) :
    Honest h env n (((PubCircuit.scope name c).run p).ops n) ↔
      Honest h env n ((c.run p).ops n) := by
  simp

@[simp] theorem constraintsHold_exposePub [PrimeField F] (env : Env F) (x : Lin F)
    (label : String) (p n : Nat) :
    ConstraintsHold env (((exposePub (H := H) x label).run p).ops n) ↔
      (x.eval env - env.pub p) * 1 = 0 := by
  simp [Lin.eval]

@[simp] theorem honest_exposePub [PrimeField F] (h : H) (env : Env F) (x : Lin F)
    (label : String) (p n : Nat) :
    Honest h env n (((exposePub (H := H) x label).run p).ops n) := by
  simp

end Compositional

section Bridge

variable [FieldModel F]

/-- Structural specification of `PubCircuit.compile`, bridging directly to `compileOps`. -/
theorem PubCircuit.compile_spec {pc : PubCircuit F H α} {c : Compiled F H}
    (hcomp : pc.compile = .ok c) :
    c.shape.numPub = pc.numPub ∧
    c.shape.numAux = allocCount (pc.ops 0) ∧
    c.witness.toList = extractWitness (pc.ops 0) ∧
    c.shape.a.toList =
      (extractConstraints (pc.ops 0)).map (fun t => t.1.toRow (allocCount (pc.ops 0))) ∧
    c.shape.b.toList =
      (extractConstraints (pc.ops 0)).map (fun t => t.2.1.toRow (allocCount (pc.ops 0))) ∧
    c.shape.c.toList =
      (extractConstraints (pc.ops 0)).map (fun t => t.2.2.toRow (allocCount (pc.ops 0))) ∧
    (∀ t ∈ extractConstraints (pc.ops 0),
      t.1.inRange pc.numPub (allocCount (pc.ops 0)) = true ∧
      t.2.1.inRange pc.numPub (allocCount (pc.ops 0)) = true ∧
      t.2.2.inRange pc.numPub (allocCount (pc.ops 0)) = true) ∧
    NoFail (pc.ops 0) :=
  compileOps_spec (PubCircuit.compile_eq pc ▸ hcomp)

/-- When `pc.compile = .ok c`, `c.witgen h pub` returns an auxiliary vector of exact size
`c.shape.numAux`. -/
theorem PubCircuit.compile_witgen_size {pc : PubCircuit F H α} {c : Compiled F H}
    (hcomp : pc.compile = .ok c) (h : H) (pub : Array F) :
    (c.witgen h pub).size = c.shape.numAux :=
  compileOps_witgen_size (PubCircuit.compile_eq pc ▸ hcomp) h pub

/-- When `pc.compile = .ok c` and `pc.ops 0` is causally ordered, `c.witgen h pub` produces an
`Honest` assignment for `pc.ops 0`. -/
theorem PubCircuit.compile_witgen_honest {pc : PubCircuit F H α} {c : Compiled F H}
    (hcomp : pc.compile = .ok c) (hcausal : OpsCausal 0 (pc.ops 0))
    (h : H) (pub : Array F) :
    Honest h (Env.ofArrays pub (c.witgen h pub)) 0 (pc.ops 0) :=
  compileOps_witgen_honest (PubCircuit.compile_eq pc ▸ hcomp) hcausal h pub

/-- `R1CS.isSat` equivalence for `PubCircuit.compile`: an assembled variable vector of matching
dimensions satisfies the compiled R1CS iff `Env.ofArrays pub aux` satisfies `ConstraintsHold` on
`pc.ops 0`. -/
theorem PubCircuit.compile_isSat_iff_constraintsHold {pc : PubCircuit F H α} {c : Compiled F H}
    (hcomp : pc.compile = .ok c) {aux pub : Array F}
    (haux : aux.size = c.shape.numAux) (hpub : pub.size = pc.numPub) :
    c.shape.isSat (R1CS.assemble aux pub) = true ↔
      ConstraintsHold (Env.ofArrays pub aux) (pc.ops 0) :=
  compileOps_isSat_iff_constraintsHold (PubCircuit.compile_eq pc ▸ hcomp) haux hpub

/-- Soundness bridge for `PubCircuit.compile`: any property implied by `ConstraintsHold` on
`pc.ops 0` holds for every satisfying assignment `(aux, pub)` of the compiled R1CS. -/
theorem PubCircuit.compile_sound_isSat {pc : PubCircuit F H α} {c : Compiled F H}
    (hcomp : pc.compile = .ok c) {aux pub : Array F}
    (haux : aux.size = c.shape.numAux) (hpub : pub.size = pc.numPub)
    (hsat : c.shape.isSat (R1CS.assemble aux pub) = true)
    {P : Env F → Prop}
    (hsound : ∀ env, ConstraintsHold env (pc.ops 0) → P env) :
    P (Env.ofArrays pub aux) :=
  hsound (Env.ofArrays pub aux) ((PubCircuit.compile_isSat_iff_constraintsHold hcomp haux hpub).mp hsat)

/-- Completeness bridge for `PubCircuit.compile`: if `pc.ops 0` is causally ordered and honesty
implies `ConstraintsHold`, then `c.isSat h pub = true` for any `pub` of length `pc.numPub`. -/
theorem PubCircuit.compile_complete_isSat {pc : PubCircuit F H α} {c : Compiled F H}
    (hcomp : pc.compile = .ok c) (hcausal : OpsCausal 0 (pc.ops 0))
    {h : H} {pub : Array F} (hpub : pub.size = pc.numPub)
    (hcomplete : Honest h (Env.ofArrays pub (c.witgen h pub)) 0 (pc.ops 0) →
      ConstraintsHold (Env.ofArrays pub (c.witgen h pub)) (pc.ops 0)) :
    c.isSat h pub = true := by
  unfold Compiled.isSat Compiled.assignment
  have haux : (c.witgen h pub).size = c.shape.numAux := PubCircuit.compile_witgen_size hcomp h pub
  rw [PubCircuit.compile_isSat_iff_constraintsHold hcomp haux hpub]
  exact hcomplete (PubCircuit.compile_witgen_honest hcomp hcausal h pub)

end Bridge

end PubCircuitBridge

end Lurk
