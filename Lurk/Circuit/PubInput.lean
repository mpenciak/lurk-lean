module

public import Lurk.Circuit.Compile
public import Lurk.Circuit.Spec

/-!
# Tracked public-input allocation and structured public-input layouts (D36, D51)

Replaces ad-hoc raw `pubInput i` indices and separate `numPub` arguments to `Circuit.compile` with
two complementary, type-safe mechanisms that keep public-input indices and `numPub` consistent by
construction:

1. **`PubShape T`** (extending `Shape T`): associates a fixed public-input width `pubWidth`, wire
   generator `pubWires offset`, serializer `encodePub`, and deserializer `decodePub` with any
   fixed-width wire container (`Single`, `UnitShape`, `Both`/`Pair`/`Triple`/`Quad`, `VecOf`/`Vec`,
   plus gadget shapes in `Lurk.Gadgets.PubInput`). Any gadget `main : In (Lin F) → Circuit F H α`
   with `[PubShape In]` compiles directly via `compileWithPubShape main` with automatic
   `numPub := PubShape.pubWidth (T := In)` and `PubShape.pubWires 0`.
2. **`PubCircuit F H α`**: a stateful builder monad over `Circuit F H` that allocates public inputs
   sequentially (`allocPub`, `allocPubVec`, `allocPubShape`, `exposePub`), automatically lifts
   ordinary `Circuit F H` actions via `MonadLift`, tracks `numPub` automatically, and compiles via
   `PubCircuit.compile` without ever taking a separate `numPub` or raw index.

Low-level `pubInput` and `Circuit.compile numPub` remain intact for backwards compatibility with
existing gadget theorems and tests. Formal soundness, completeness, and `LawfulPubShape` proofs live
in `proofs/LurkProofs/PublicInput.lean`.
-/

@[expose] public section

namespace Lurk

/-! ## Structured public-input shapes (`PubShape`) -/

/-- A fixed-width wire container that can be laid out contiguously in the public-input vector.

`pubWires offset` assigns public-input variables `offset, offset + 1, …, offset + pubWidth - 1`
in the same order that `encodePub` serializes field elements and `decodePub` deserializes them. -/
class PubShape (T : Type → Type) extends Shape T where
  /-- Number of field-element public inputs occupied by a value of shape `T`. -/
  pubWidth : Nat
  /-- Construct the public-input wires starting at public-input index `offset`. -/
  pubWires : {F : Type} → (offset : Nat) → T (Lin F)
  /-- Serialize a value of shape `T F` into an array of exactly `pubWidth` field elements. -/
  encodePub : {F : Type} → T F → Array F
  /-- Deserialize a value of shape `T F` from `arr` starting at `offset` (out-of-bounds reads `0`). -/
  decodePub : {F : Type} → [Zero F] → Array F → Nat → T F

/-! ### Core `PubShape` instances -/

instance : PubShape Single where
  pubWidth := 1
  pubWires offset := .var (.pub offset)
  encodePub x := #[x]
  decodePub arr offset := arr.getD offset 0

instance : PubShape UnitShape where
  pubWidth := 0
  pubWires _ := ()
  encodePub _ := #[]
  decodePub _ _ := ()

instance {S T : Type → Type} [PubShape S] [PubShape T] : PubShape (Both S T) where
  pubWidth := PubShape.pubWidth (T := S) + PubShape.pubWidth (T := T)
  pubWires offset :=
    (PubShape.pubWires (T := S) offset,
     PubShape.pubWires (T := T) (offset + PubShape.pubWidth (T := S)))
  encodePub xy := PubShape.encodePub (T := S) xy.1 ++ PubShape.encodePub (T := T) xy.2
  decodePub arr offset :=
    (PubShape.decodePub (T := S) arr offset,
     PubShape.decodePub (T := T) arr (offset + PubShape.pubWidth (T := S)))

instance {S : Type → Type} [PubShape S] {k : Nat} : PubShape (VecOf S k) where
  pubWidth := k * PubShape.pubWidth (T := S)
  pubWires offset :=
    Vector.ofFn fun i : Fin k =>
      PubShape.pubWires (T := S) (offset + i.1 * PubShape.pubWidth (T := S))
  encodePub v :=
    v.toArray.foldl (init := Array.emptyWithCapacity (k * PubShape.pubWidth (T := S)))
      fun acc elem => acc ++ PubShape.encodePub (T := S) elem
  decodePub arr offset :=
    Vector.ofFn fun i : Fin k =>
      PubShape.decodePub (T := S) arr (offset + i.1 * PubShape.pubWidth (T := S))

section PubShapeLemmas

variable {F : Type} {S T : Type → Type}

@[simp] theorem pubWidth_single : PubShape.pubWidth (T := Single) = 1 := rfl
@[simp] theorem pubWires_single (offset : Nat) :
    PubShape.pubWires (T := Single) (F := F) offset = .var (.pub offset) := rfl
@[simp] theorem encodePub_single (x : F) :
    PubShape.encodePub (T := Single) x = #[x] := rfl
@[simp] theorem decodePub_single [Zero F] (arr : Array F) (offset : Nat) :
    PubShape.decodePub (T := Single) arr offset = arr.getD offset 0 := rfl

@[simp] theorem pubWidth_unitShape : PubShape.pubWidth (T := UnitShape) = 0 := rfl
@[simp] theorem pubWires_unitShape (offset : Nat) :
    PubShape.pubWires (T := UnitShape) (F := F) offset = () := rfl
@[simp] theorem encodePub_unitShape (u : UnitShape F) :
    PubShape.encodePub (T := UnitShape) u = #[] := rfl
@[simp] theorem decodePub_unitShape [Zero F] (arr : Array F) (offset : Nat) :
    PubShape.decodePub (T := UnitShape) arr offset = () := rfl

@[simp] theorem pubWidth_both [PubShape S] [PubShape T] :
    PubShape.pubWidth (T := Both S T) =
      PubShape.pubWidth (T := S) + PubShape.pubWidth (T := T) := rfl
@[simp] theorem pubWires_both [PubShape S] [PubShape T] (offset : Nat) :
    PubShape.pubWires (T := Both S T) (F := F) offset =
      (PubShape.pubWires (T := S) offset,
       PubShape.pubWires (T := T) (offset + PubShape.pubWidth (T := S))) := rfl
@[simp] theorem encodePub_both [PubShape S] [PubShape T] (xy : Both S T F) :
    PubShape.encodePub (T := Both S T) xy =
      PubShape.encodePub (T := S) xy.1 ++ PubShape.encodePub (T := T) xy.2 := rfl
@[simp] theorem decodePub_both [PubShape S] [PubShape T] [Zero F] (arr : Array F) (offset : Nat) :
    PubShape.decodePub (T := Both S T) arr offset =
      (PubShape.decodePub (T := S) arr offset,
       PubShape.decodePub (T := T) arr (offset + PubShape.pubWidth (T := S))) := rfl

@[simp] theorem pubWidth_vecOf [PubShape S] {k : Nat} :
    PubShape.pubWidth (T := VecOf S k) = k * PubShape.pubWidth (T := S) := rfl
@[simp] theorem pubWires_vecOf [PubShape S] {k : Nat} (offset : Nat) :
    PubShape.pubWires (T := VecOf S k) (F := F) offset =
      Vector.ofFn (fun i : Fin k =>
        PubShape.pubWires (T := S) (offset + i.1 * PubShape.pubWidth (T := S))) := rfl
@[simp] theorem encodePub_vecOf [PubShape S] {k : Nat} (v : VecOf S k F) :
    PubShape.encodePub (T := VecOf S k) v =
      v.toArray.foldl (init := Array.emptyWithCapacity (k * PubShape.pubWidth (T := S)))
        (fun acc elem => acc ++ PubShape.encodePub (T := S) elem) := rfl
@[simp] theorem decodePub_vecOf [PubShape S] [Zero F] {k : Nat} (arr : Array F) (offset : Nat) :
    PubShape.decodePub (T := VecOf S k) arr offset =
      Vector.ofFn (fun i : Fin k =>
        PubShape.decodePub (T := S) arr (offset + i.1 * PubShape.pubWidth (T := S))) := rfl

@[simp] theorem pubWidth_vec {k : Nat} :
    PubShape.pubWidth (T := Vec k) = k := Nat.mul_one k

@[simp] theorem pubWires_vec_get {k : Nat} (offset : Nat) (i : Nat) (hi : i < k) :
    (PubShape.pubWires (T := Vec k) (F := F) offset)[i] = .var (.pub (offset + i)) := by
  simp

@[simp] theorem decodePub_vec_get [Zero F] {k : Nat} (arr : Array F) (offset : Nat)
    (i : Nat) (hi : i < k) :
    (PubShape.decodePub (T := Vec k) arr offset)[i] = arr.getD (offset + i) 0 := by
  simp

end PubShapeLemmas

/-! ## Tracked public-input builder (`PubCircuit`) -/

/-- A circuit builder that sequentially allocates public-input indices alongside auxiliary variables.

`run p` takes the next free public-input index `p` and builds a `Circuit` returning both the result
`α` and the updated public-input count. Ordinary `Circuit F H` gadgets lift automatically via
`MonadLift`, so top-level circuits never touch raw `pubInput i` indices or pass `numPub` manually. -/
structure PubCircuit (F H α : Type) where
  run : Nat → Circuit F H (α × Nat)

namespace PubCircuit

variable {F H α β : Type}

protected def pure (a : α) : PubCircuit F H α where
  run p := Pure.pure (a, p)

protected def bind (c : PubCircuit F H α) (f : α → PubCircuit F H β) : PubCircuit F H β where
  run p := c.run p >>= fun r => (f r.1).run r.2

instance : Monad (PubCircuit F H) where
  pure := PubCircuit.pure
  bind := PubCircuit.bind

/-- Lift an ordinary `Circuit F H α` into `PubCircuit F H α` without allocating public inputs. -/
def lift (c : Circuit F H α) : PubCircuit F H α where
  run p := c >>= fun a => Pure.pure (a, p)

instance : MonadLift (Circuit F H) (PubCircuit F H) where
  monadLift := PubCircuit.lift

/-- Run a `PubCircuit` inside a named scope (D11). -/
def scope (name : String) (c : PubCircuit F H α) : PubCircuit F H α where
  run p := Lurk.scope name (c.run p)

/-- The operation list of a `PubCircuit` starting at auxiliary index `n` and public index `0`. -/
def ops (c : PubCircuit F H α) (n : Nat := 0) : List (Op F H) :=
  (c.run 0).ops n

/-- The output value of a `PubCircuit` starting at auxiliary index `n` and public index `0`. -/
def output (c : PubCircuit F H α) (n : Nat := 0) : α :=
  ((c.run 0).output n).1

/-- The total number of public inputs allocated by a `PubCircuit`. -/
def numPub (c : PubCircuit F H α) : Nat :=
  ((c.run 0).output 0).2

/-- The number of auxiliary variables allocated by a `PubCircuit` starting at index `n`. -/
def size (c : PubCircuit F H α) (n : Nat := 0) : Nat :=
  (c.run 0).size n

/-- Forget the tracked public-input count and view a `PubCircuit` as a plain `Circuit`. -/
def toCircuit (c : PubCircuit F H α) : Circuit F H α :=
  Prod.fst <$> c.run 0

/-- Compile a `PubCircuit` in a single builder pass, automatically passing its tracked `numPub`. -/
def compile [PrimeField F] (c : PubCircuit F H α) : Except String (Compiled F H) :=
  let ((_, nPub), ops) := (c.run 0).build 0
  compileOps nPub ops

section Lemmas

@[ext] theorem ext {c₁ c₂ : PubCircuit F H α} (h : ∀ p, c₁.run p = c₂.run p) : c₁ = c₂ := by
  cases c₁; cases c₂
  simp only [PubCircuit.mk.injEq]
  exact funext h

@[simp] theorem run_pure (a : α) (p : Nat) :
    (Pure.pure a : PubCircuit F H α).run p = Pure.pure (a, p) := rfl

@[simp] theorem run_bind (c : PubCircuit F H α) (f : α → PubCircuit F H β) (p : Nat) :
    (c >>= f).run p = (c.run p >>= fun r => (f r.1).run r.2) := rfl

@[simp] theorem run_lift (c : Circuit F H α) (p : Nat) :
    (PubCircuit.lift c).run p = (c >>= fun a => Pure.pure (a, p)) := rfl

@[simp] theorem run_monadLift (c : Circuit F H α) (p : Nat) :
    (monadLift c : PubCircuit F H α).run p = (c >>= fun a => Pure.pure (a, p)) := rfl

@[simp] theorem run_scope (name : String) (c : PubCircuit F H α) (p : Nat) :
    (PubCircuit.scope name c).run p = Lurk.scope name (c.run p) := rfl

@[simp] theorem run_map (f : α → β) (c : PubCircuit F H α) (p : Nat) :
    (f <$> c).run p = (c.run p >>= fun r => Pure.pure (f r.1, r.2)) := rfl

@[simp] theorem run_seqRight (c : PubCircuit F H α) (d : PubCircuit F H β) (p : Nat) :
    (c *> d).run p = (c.run p >>= fun r => d.run r.2) := rfl

instance : LawfulMonad (PubCircuit F H) :=
  LawfulMonad.mk' (PubCircuit F H)
    (id_map := fun c => by
      apply PubCircuit.ext; intro p
      apply Circuit.ext; intro n
      simp)
    (pure_bind := fun a f => by
      apply PubCircuit.ext; intro p
      apply Circuit.ext; intro n
      simp)
    (bind_assoc := fun c f g => by
      apply PubCircuit.ext; intro p
      apply Circuit.ext; intro n
      simp [Nat.add_assoc])

@[simp] theorem compile_eq [PrimeField F] (c : PubCircuit F H α) :
    c.compile = compileOps c.numPub (c.ops 0) := by
  simp [compile, numPub, ops]

@[simp] theorem ops_toCircuit (c : PubCircuit F H α) (n : Nat) :
    c.toCircuit.ops n = c.ops n := by
  simp [toCircuit, ops]

@[simp] theorem output_toCircuit (c : PubCircuit F H α) (n : Nat) :
    c.toCircuit.output n = c.output n := by
  simp [toCircuit, output]

@[simp] theorem size_toCircuit (c : PubCircuit F H α) (n : Nat) :
    c.toCircuit.size n = c.size n := by
  simp [toCircuit, size]

@[simp] theorem numPub_scope (name : String) (c : PubCircuit F H α) :
    (PubCircuit.scope name c).numPub = c.numPub := by
  simp [numPub]

@[simp] theorem ops_scope (name : String) (c : PubCircuit F H α) (n : Nat) :
    (PubCircuit.scope name c).ops n = .enter name :: (c.ops n ++ [.exit]) := by
  simp [ops]

@[simp] theorem output_scope (name : String) (c : PubCircuit F H α) (n : Nat) :
    (PubCircuit.scope name c).output n = c.output n := by
  simp [output]

end Lemmas

end PubCircuit

/-! ### Public-input allocation primitives -/

section AllocPub

variable {F H : Type}

/-- Allocate one fresh public-input wire and increment the tracked public-input count by `1`. -/
def allocPub : PubCircuit F H (Lin F) where
  run p := Pure.pure (.var (.pub p), p + 1)

/-- Allocate `k` consecutive public-input wires and increment the tracked count by `k`. -/
def allocPubVec (k : Nat) : PubCircuit F H (Vector (Lin F) k) where
  run p := Pure.pure (Vector.ofFn (fun i : Fin k => .var (.pub (p + i.1))), p + k)

/-- Allocate a structured public input of shape `T` and increment the tracked count by
`PubShape.pubWidth (T := T)`. -/
def allocPubShape (T : Type → Type) [PubShape T] : PubCircuit F H (T (Lin F)) where
  run p := Pure.pure (PubShape.pubWires (T := T) p, p + PubShape.pubWidth (T := T))

/-- Allocate one fresh public-input wire and constrain it to equal `x` (`(x - pub) * 1 = 0`).
Returns the newly allocated public wire. -/
def exposePub [PrimeField F] (x : Lin F) (label : String := "public output") :
    PubCircuit F H (Lin F) := do
  let pubWire ← allocPub
  PubCircuit.lift (enforce (x - pubWire) 1 0 label)
  pure pubWire

@[simp] theorem run_allocPub (p : Nat) :
    (allocPub (F := F) (H := H)).run p = Pure.pure (.var (.pub p), p + 1) := rfl

@[simp] theorem run_allocPubVec (k p : Nat) :
    (allocPubVec (F := F) (H := H) k).run p =
      Pure.pure (Vector.ofFn (fun i : Fin k => .var (.pub (p + i.1))), p + k) := rfl

@[simp] theorem run_allocPubShape (T : Type → Type) [PubShape T] (p : Nat) :
    (allocPubShape (F := F) (H := H) T).run p =
      Pure.pure (PubShape.pubWires (T := T) p, p + PubShape.pubWidth (T := T)) := rfl

@[simp] theorem run_exposePub [PrimeField F] (x : Lin F) (label : String) (p : Nat) :
    (exposePub (H := H) x label).run p =
      (enforce (x - .var (.pub p)) 1 0 label >>= fun _ => Pure.pure (.var (.pub p), p + 1)) := by
  apply Circuit.ext; intro n
  simp [exposePub]

end AllocPub

/-! ## Compiling `PubShape`-indexed gadgets directly -/

section CompilePub

variable {F H : Type}

/-- Lift a gadget `main : In (Lin F) → Circuit F H α` into a `PubCircuit` by allocating its entire
input shape `In` as public inputs starting at index `0`. -/
def PubCircuit.ofGadget {In : Type → Type} [PubShape In] {α : Type}
    (main : In (Lin F) → Circuit F H α) : PubCircuit F H α := do
  let x ← allocPubShape In
  PubCircuit.lift (main x)

/-- Compile any gadget `main : In (Lin F) → Circuit F H α` whose input has a `PubShape` instance,
automatically wiring `PubShape.pubWires (T := In) 0` and `numPub := PubShape.pubWidth (T := In)`. -/
def compileWithPubShape [PrimeField F] {In : Type → Type} [PubShape In] {α : Type}
    (main : In (Lin F) → Circuit F H α) : Except String (Compiled F H) :=
  (main (PubShape.pubWires (T := In) 0)).compile (PubShape.pubWidth (T := In))

@[simp] theorem PubCircuit.numPub_ofGadget {In : Type → Type} [PubShape In] {α : Type}
    (main : In (Lin F) → Circuit F H α) :
    (PubCircuit.ofGadget main).numPub = PubShape.pubWidth (T := In) := by
  simp [PubCircuit.ofGadget, PubCircuit.numPub]

@[simp] theorem PubCircuit.ops_ofGadget {In : Type → Type} [PubShape In] {α : Type}
    (main : In (Lin F) → Circuit F H α) (n : Nat) :
    (PubCircuit.ofGadget main).ops n = (main (PubShape.pubWires (T := In) 0)).ops n := by
  simp [PubCircuit.ofGadget, PubCircuit.ops]

@[simp] theorem PubCircuit.output_ofGadget {In : Type → Type} [PubShape In] {α : Type}
    (main : In (Lin F) → Circuit F H α) (n : Nat) :
    (PubCircuit.ofGadget main).output n = (main (PubShape.pubWires (T := In) 0)).output n := by
  simp [PubCircuit.ofGadget, PubCircuit.output]

@[simp] theorem PubCircuit.compile_ofGadget [PrimeField F] {In : Type → Type} [PubShape In]
    {α : Type} (main : In (Lin F) → Circuit F H α) :
    (PubCircuit.ofGadget main).compile = compileWithPubShape main := by
  simp [PubCircuit.compile_eq, compileWithPubShape, Circuit.compile]

/-! ### Structured public-input helpers on `Compiled` -/

/-- Run `Compiled.witgen` on a structured public input `x : In F`. -/
def Compiled.witgenPub [PrimeField F] {In : Type → Type} [PubShape In]
    (c : Compiled F H) (h : H) (x : In F) : Array F :=
  c.witgen h (PubShape.encodePub (T := In) x)

/-- Run `Compiled.assignment` on a structured public input `x : In F`. -/
def Compiled.assignmentPub [PrimeField F] {In : Type → Type} [PubShape In]
    (c : Compiled F H) (h : H) (x : In F) : Array F :=
  c.assignment h (PubShape.encodePub (T := In) x)

/-- Run `Compiled.isSat` on a structured public input `x : In F`. -/
def Compiled.isSatPub [PrimeField F] {In : Type → Type} [PubShape In]
    (c : Compiled F H) (h : H) (x : In F) : Bool :=
  c.isSat h (PubShape.encodePub (T := In) x)

end CompilePub

end Lurk
