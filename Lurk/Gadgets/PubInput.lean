module

public import Lurk.Circuit.PubInput
public import Lurk.Gadgets.Cons
public import Lurk.Gadgets.Curve
public import Lurk.Gadgets.NonNative
public import Lurk.Gadgets.NovaFold

/-!
# `PubShape` instances for gadget wire containers

Provides `PubShape` instances (D36, D51) for structured gadget types defined in `Lurk/Gadgets/`:
- `Ptr` (width 2: `tag`, `hash`)
- `CurvePoint` (width 3: `x`, `y`, `isInf`)
- `Limbs k` (width `k`: little-endian limbs `0..k-1`)
- `R1CSInstance` (width 4: `commW`, `x`)
- `RelaxedR1CSInstance` (width 8: `commW`, `commE`, `u`, `x`)
- `CycleR1CSInstance arity k` (width `3 + arity * k`: `commW`, `x`)
- `CycleRelaxedR1CSInstance arity k` (width `7 + arity * k`: `commW`, `commE`, `u`, `x`)

Kept separate from `Lurk/Circuit/PubInput.lean` so `Lurk/Circuit/` remains strictly free of
`Lurk/Gadgets/` imports. Corresponding `LawfulPubShape` proofs live in
`proofs/LurkProofs/PublicInput.lean`.
-/

@[expose] public section

namespace Lurk

/-! ## `Ptr` -/

instance : PubShape Ptr where
  pubWidth := 2
  pubWires offset := ⟨.var (.pub offset), .var (.pub (offset + 1))⟩
  encodePub p := #[p.tag, p.hash]
  decodePub arr offset := ⟨arr.getD offset 0, arr.getD (offset + 1) 0⟩

@[simp] theorem pubWidth_ptr : PubShape.pubWidth (T := Ptr) = 2 := rfl
@[simp] theorem pubWires_ptr {F : Type} (offset : Nat) :
    PubShape.pubWires (T := Ptr) (F := F) offset =
      ⟨.var (.pub offset), .var (.pub (offset + 1))⟩ := rfl
@[simp] theorem encodePub_ptr {F : Type} (p : Ptr F) :
    PubShape.encodePub (T := Ptr) p = #[p.tag, p.hash] := rfl
@[simp] theorem decodePub_ptr {F : Type} [Zero F] (arr : Array F) (offset : Nat) :
    PubShape.decodePub (T := Ptr) arr offset = ⟨arr.getD offset 0, arr.getD (offset + 1) 0⟩ := rfl

/-! ## `CurvePoint` -/

instance : PubShape CurvePoint where
  pubWidth := 3
  pubWires offset := ⟨.var (.pub offset), .var (.pub (offset + 1)), .var (.pub (offset + 2))⟩
  encodePub p := #[p.x, p.y, p.isInf]
  decodePub arr offset := ⟨arr.getD offset 0, arr.getD (offset + 1) 0, arr.getD (offset + 2) 0⟩

@[simp] theorem pubWidth_curvePoint : PubShape.pubWidth (T := CurvePoint) = 3 := rfl
@[simp] theorem pubWires_curvePoint {F : Type} (offset : Nat) :
    PubShape.pubWires (T := CurvePoint) (F := F) offset =
      ⟨.var (.pub offset), .var (.pub (offset + 1)), .var (.pub (offset + 2))⟩ := rfl
@[simp] theorem encodePub_curvePoint {F : Type} (p : CurvePoint F) :
    PubShape.encodePub (T := CurvePoint) p = #[p.x, p.y, p.isInf] := rfl
@[simp] theorem decodePub_curvePoint {F : Type} [Zero F] (arr : Array F) (offset : Nat) :
    PubShape.decodePub (T := CurvePoint) arr offset =
      ⟨arr.getD offset 0, arr.getD (offset + 1) 0, arr.getD (offset + 2) 0⟩ := rfl

/-! ## `Limbs k` -/

instance {k : Nat} : PubShape (Limbs k) where
  pubWidth := k
  pubWires offset := ⟨Vector.ofFn fun i : Fin k => .var (.pub (offset + i.1))⟩
  encodePub l := l.limbs.toArray
  decodePub arr offset := ⟨Vector.ofFn fun i : Fin k => arr.getD (offset + i.1) 0⟩

@[simp] theorem pubWidth_limbs {k : Nat} : PubShape.pubWidth (T := Limbs k) = k := rfl
@[simp] theorem pubWires_limbs {F : Type} {k : Nat} (offset : Nat) :
    PubShape.pubWires (T := Limbs k) (F := F) offset =
      ⟨Vector.ofFn fun i : Fin k => .var (.pub (offset + i.1))⟩ := rfl
@[simp] theorem encodePub_limbs {F : Type} {k : Nat} (l : Limbs k F) :
    PubShape.encodePub (T := Limbs k) l = l.limbs.toArray := rfl
@[simp] theorem decodePub_limbs {F : Type} [Zero F] {k : Nat} (arr : Array F) (offset : Nat) :
    PubShape.decodePub (T := Limbs k) arr offset =
      ⟨Vector.ofFn fun i : Fin k => arr.getD (offset + i.1) 0⟩ := rfl

/-! ## Single-field Nova instances (`R1CSInstance`, `RelaxedR1CSInstance`) -/

instance : PubShape R1CSInstance where
  pubWidth := 4
  pubWires offset :=
    ⟨PubShape.pubWires (T := CurvePoint) offset, .var (.pub (offset + 3))⟩
  encodePub inst :=
    PubShape.encodePub (T := CurvePoint) inst.commW ++ #[inst.x]
  decodePub arr offset :=
    ⟨PubShape.decodePub (T := CurvePoint) arr offset, arr.getD (offset + 3) 0⟩

@[simp] theorem pubWidth_r1csInstance : PubShape.pubWidth (T := R1CSInstance) = 4 := rfl
@[simp] theorem pubWires_r1csInstance {F : Type} (offset : Nat) :
    PubShape.pubWires (T := R1CSInstance) (F := F) offset =
      ⟨PubShape.pubWires (T := CurvePoint) offset, .var (.pub (offset + 3))⟩ := rfl
@[simp] theorem encodePub_r1csInstance {F : Type} (inst : R1CSInstance F) :
    PubShape.encodePub (T := R1CSInstance) inst =
      PubShape.encodePub (T := CurvePoint) inst.commW ++ #[inst.x] := rfl
@[simp] theorem decodePub_r1csInstance {F : Type} [Zero F] (arr : Array F) (offset : Nat) :
    PubShape.decodePub (T := R1CSInstance) arr offset =
      ⟨PubShape.decodePub (T := CurvePoint) arr offset, arr.getD (offset + 3) 0⟩ := rfl

instance : PubShape RelaxedR1CSInstance where
  pubWidth := 8
  pubWires offset :=
    ⟨PubShape.pubWires (T := CurvePoint) offset,
     PubShape.pubWires (T := CurvePoint) (offset + 3),
     .var (.pub (offset + 6)),
     .var (.pub (offset + 7))⟩
  encodePub inst :=
    PubShape.encodePub (T := CurvePoint) inst.commW ++
      PubShape.encodePub (T := CurvePoint) inst.commE ++ #[inst.u, inst.x]
  decodePub arr offset :=
    ⟨PubShape.decodePub (T := CurvePoint) arr offset,
     PubShape.decodePub (T := CurvePoint) arr (offset + 3),
     arr.getD (offset + 6) 0,
     arr.getD (offset + 7) 0⟩

@[simp] theorem pubWidth_relaxedR1CSInstance :
    PubShape.pubWidth (T := RelaxedR1CSInstance) = 8 := rfl
@[simp] theorem pubWires_relaxedR1CSInstance {F : Type} (offset : Nat) :
    PubShape.pubWires (T := RelaxedR1CSInstance) (F := F) offset =
      ⟨PubShape.pubWires (T := CurvePoint) offset,
       PubShape.pubWires (T := CurvePoint) (offset + 3),
       .var (.pub (offset + 6)),
       .var (.pub (offset + 7))⟩ := rfl
@[simp] theorem encodePub_relaxedR1CSInstance {F : Type} (inst : RelaxedR1CSInstance F) :
    PubShape.encodePub (T := RelaxedR1CSInstance) inst =
      PubShape.encodePub (T := CurvePoint) inst.commW ++
        PubShape.encodePub (T := CurvePoint) inst.commE ++ #[inst.u, inst.x] := rfl
@[simp] theorem decodePub_relaxedR1CSInstance {F : Type} [Zero F] (arr : Array F) (offset : Nat) :
    PubShape.decodePub (T := RelaxedR1CSInstance) arr offset =
      ⟨PubShape.decodePub (T := CurvePoint) arr offset,
       PubShape.decodePub (T := CurvePoint) arr (offset + 3),
       arr.getD (offset + 6) 0,
       arr.getD (offset + 7) 0⟩ := rfl

/-! ## Cycle-aware Nova instances (`CycleR1CSInstance`, `CycleRelaxedR1CSInstance`) -/

instance {arity k : Nat} : PubShape (CycleR1CSInstance arity k) where
  pubWidth := 3 + arity * k
  pubWires offset :=
    ⟨PubShape.pubWires (T := CurvePoint) offset,
     PubShape.pubWires (T := VecOf (Limbs k) arity) (offset + 3)⟩
  encodePub inst :=
    PubShape.encodePub (T := CurvePoint) inst.commW ++
      PubShape.encodePub (T := VecOf (Limbs k) arity) inst.x
  decodePub arr offset :=
    ⟨PubShape.decodePub (T := CurvePoint) arr offset,
     PubShape.decodePub (T := VecOf (Limbs k) arity) arr (offset + 3)⟩

@[simp] theorem pubWidth_cycleR1CSInstance {arity k : Nat} :
    PubShape.pubWidth (T := CycleR1CSInstance arity k) = 3 + arity * k := rfl
@[simp] theorem pubWires_cycleR1CSInstance {F : Type} {arity k : Nat} (offset : Nat) :
    PubShape.pubWires (T := CycleR1CSInstance arity k) (F := F) offset =
      ⟨PubShape.pubWires (T := CurvePoint) offset,
       PubShape.pubWires (T := VecOf (Limbs k) arity) (offset + 3)⟩ := rfl
@[simp] theorem encodePub_cycleR1CSInstance {F : Type} {arity k : Nat}
    (inst : CycleR1CSInstance arity k F) :
    PubShape.encodePub (T := CycleR1CSInstance arity k) inst =
      PubShape.encodePub (T := CurvePoint) inst.commW ++
        PubShape.encodePub (T := VecOf (Limbs k) arity) inst.x := rfl
@[simp] theorem decodePub_cycleR1CSInstance {F : Type} [Zero F] {arity k : Nat}
    (arr : Array F) (offset : Nat) :
    PubShape.decodePub (T := CycleR1CSInstance arity k) arr offset =
      ⟨PubShape.decodePub (T := CurvePoint) arr offset,
       PubShape.decodePub (T := VecOf (Limbs k) arity) arr (offset + 3)⟩ := rfl

instance {arity k : Nat} : PubShape (CycleRelaxedR1CSInstance arity k) where
  pubWidth := 7 + arity * k
  pubWires offset :=
    ⟨PubShape.pubWires (T := CurvePoint) offset,
     PubShape.pubWires (T := CurvePoint) (offset + 3),
     .var (.pub (offset + 6)),
     PubShape.pubWires (T := VecOf (Limbs k) arity) (offset + 7)⟩
  encodePub inst :=
    PubShape.encodePub (T := CurvePoint) inst.commW ++
      PubShape.encodePub (T := CurvePoint) inst.commE ++
      #[inst.u] ++
      PubShape.encodePub (T := VecOf (Limbs k) arity) inst.x
  decodePub arr offset :=
    ⟨PubShape.decodePub (T := CurvePoint) arr offset,
     PubShape.decodePub (T := CurvePoint) arr (offset + 3),
     arr.getD (offset + 6) 0,
     PubShape.decodePub (T := VecOf (Limbs k) arity) arr (offset + 7)⟩

@[simp] theorem pubWidth_cycleRelaxedR1CSInstance {arity k : Nat} :
    PubShape.pubWidth (T := CycleRelaxedR1CSInstance arity k) = 7 + arity * k := rfl
@[simp] theorem pubWires_cycleRelaxedR1CSInstance {F : Type} {arity k : Nat} (offset : Nat) :
    PubShape.pubWires (T := CycleRelaxedR1CSInstance arity k) (F := F) offset =
      ⟨PubShape.pubWires (T := CurvePoint) offset,
       PubShape.pubWires (T := CurvePoint) (offset + 3),
       .var (.pub (offset + 6)),
       PubShape.pubWires (T := VecOf (Limbs k) arity) (offset + 7)⟩ := rfl
@[simp] theorem encodePub_cycleRelaxedR1CSInstance {F : Type} {arity k : Nat}
    (inst : CycleRelaxedR1CSInstance arity k F) :
    PubShape.encodePub (T := CycleRelaxedR1CSInstance arity k) inst =
      PubShape.encodePub (T := CurvePoint) inst.commW ++
        PubShape.encodePub (T := CurvePoint) inst.commE ++
        #[inst.u] ++
        PubShape.encodePub (T := VecOf (Limbs k) arity) inst.x := rfl
@[simp] theorem decodePub_cycleRelaxedR1CSInstance {F : Type} [Zero F] {arity k : Nat}
    (arr : Array F) (offset : Nat) :
    PubShape.decodePub (T := CycleRelaxedR1CSInstance arity k) arr offset =
      ⟨PubShape.decodePub (T := CurvePoint) arr offset,
       PubShape.decodePub (T := CurvePoint) arr (offset + 3),
       arr.getD (offset + 6) 0,
       PubShape.decodePub (T := VecOf (Limbs k) arity) arr (offset + 7)⟩ := rfl

end Lurk
