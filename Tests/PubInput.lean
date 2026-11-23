module

public import Lurk
public import Std.Data.HashMap

/-!
# Tests for tracked public-input allocation (`PubShape` and `PubCircuit`, D36 / D51)

Covers:
- `PubShape` width, wire indices, `encodePub`/`decodePub` round-trips (at offset 0 and non-zero
  offsets), and `evalShape` agreement for all core shapes (`Single`, `UnitShape`, `Both`, `Pair`,
  `Triple`, `Quad`, `VecOf`, `Vec`) and gadget shapes (`Ptr`, `CurvePoint`, `Limbs`, `R1CSInstance`,
  `RelaxedR1CSInstance`, `CycleR1CSInstance`, `CycleRelaxedR1CSInstance`).
- `PubCircuit` sequential allocation (`allocPub`, `allocPubVec`, `allocPubShape`, `exposePub`),
  automatic `MonadLift` of ordinary `Circuit` gadgets, `PubCircuit.scope`, `PubCircuit.ofGadget`,
  and automatic `numPub` tracking in `PubCircuit.compile`.
- `compileWithPubShape` with both value-returning and assertion gadgets, plus `Compiled.witgenPub`,
  `Compiled.assignmentPub`, `Compiled.isSatPub`, and forged-witness rejection.
- Migrated top-level circuits (`partialMixPub`, `unconsPub`) showing zero raw `pubInput` indices
  and zero separate `numPub` arguments.
-/

public section

namespace Tests.PubInput

open Lurk

private abbrev F := Pasta.PallasScalar
private def f (n : Nat) : F := (n : F)

private abbrev Store := Std.HashMap Nat (Ptr F × Ptr F)

private instance : HasConsPreimage Store F where
  consPreimage store hash := store[PrimeField.toNat hash]?

private def Store.cons (store : Store) (car cdr : Ptr F) : Ptr F × Store :=
  let hash := toyHash car cdr
  (⟨consTag, hash⟩, store.insert (PrimeField.toNat hash) (car, cdr))

private def expect (failed : IO.Ref Nat) (name : String) (ok : Bool) : IO Unit := do
  if ok then
    IO.println s!"ok    [pubinput] {name}"
  else
    failed.modify (· + 1)
    IO.println s!"FAIL  [pubinput] {name}"

private def expectOk {α : Type} (label : String) : Except String α → IO α
  | .ok a => pure a
  | .error e => throw (IO.userError s!"{label} failed: {e}")

/-- Round-trip check for a `PubShape` at offset `0` and inside a padded array at a non-zero offset,
together with `encodePub` width and `evalShape (Env.ofArrays (encodePub v) #[]) (pubWires 0)`. -/
private def checkPubShapeRoundTrip {T : Type → Type} [PubShape T] [DecidableEq (T F)]
    (v : T F) (expectedWidth : Nat) : Bool :=
  let enc := PubShape.encodePub (T := T) v
  let w := PubShape.pubWidth (T := T)
  let padPrefix : Array F := #[f 777, f 888, f 999]
  let padSuffix : Array F := #[f 555]
  let padded := padPrefix ++ enc ++ padSuffix
  w == expectedWidth &&
    enc.size == expectedWidth &&
    PubShape.decodePub (T := T) enc 0 == v &&
    PubShape.decodePub (T := T) padded padPrefix.size == v &&
    evalShape (In := T) (Env.ofArrays enc #[]) (PubShape.pubWires (T := T) 0) == v &&
    evalShape (In := T) (Env.ofArrays padded #[]) (PubShape.pubWires (T := T) padPrefix.size) == v

/-! ## Migrated top-level circuits (zero `pubInput`, zero explicit `numPub`) -/

/-- Three-lane linear-mixing circuit written with `PubCircuit`: allocates 3 input wires and 3
output wires sequentially without raw indices or an explicit `numPub`. -/
private def partialMixPub (rounds : Nat) : PubCircuit F Unit (Vector (Lin F) 3) :=
  PubCircuit.scope "partialMixPub" do
    let ins ← allocPubVec 3
    let outs ← PubCircuit.lift do
      let mut s0 := ins[0]
      let mut s1 := ins[1]
      let mut s2 := ins[2]
      for _ in List.range rounds do
        let t0 ← square s0
        let n0 := t0 + Lin.scale (f 2) s1 + Lin.scale (f 3) s2 + ((5 : Nat) : Lin F)
        let n1 := Lin.scale (f 2) t0 + Lin.scale (f 3) s1 + Lin.scale (f 5) s2 + ((7 : Nat) : Lin F)
        let n2 := Lin.scale (f 3) t0 + Lin.scale (f 5) s1 + Lin.scale (f 7) s2 + ((11 : Nat) : Lin F)
        s0 := n0.compact
        s1 := n1.compact
        s2 := n2.compact
      pure #v[s0, s1, s2]
    let _ ← exposePub outs[0] "out0"
    let _ ← exposePub outs[1] "out1"
    let _ ← exposePub outs[2] "out2"
    pure outs

private def partialMixNative (rounds : Nat) (x0 x1 x2 : F) : F × F × F := Id.run do
  let mut s0 := x0
  let mut s1 := x1
  let mut s2 := x2
  for _ in List.range rounds do
    let t0 := s0 * s0
    let n0 := t0 + f 2 * s1 + f 3 * s2 + f 5
    let n1 := f 2 * t0 + f 3 * s1 + f 5 * s2 + f 7
    let n2 := f 3 * t0 + f 5 * s1 + f 7 * s2 + f 11
    s0 := n0; s1 := n1; s2 := n2
  return (s0, s1, s2)

/-- Top-level `uncons` verifier circuit using `PubCircuit` and `allocPubShape Ptr`. -/
private def unconsPub : PubCircuit F Store Unit :=
  PubCircuit.scope "unconsPub" do
    let cell ← allocPubShape Ptr
    let expectedCar ← allocPubShape Ptr
    let expectedCdr ← allocPubShape Ptr
    PubCircuit.lift do
      let (a, d) ← uncons (H := Store) (fun cd => toyHashGadget cd.1 cd.2) cell
      assertPtrEq a expectedCar "car"
      assertPtrEq d expectedCdr "cdr"

/-- Run all tracked public-input unit tests; returns the number of failed checks. -/
def run : IO Nat := do
  let failed ← IO.mkRef 0
  let expect := expect failed

  -- 1. Core PubShape round-trips and widths.
  expect "PubShape Single round-trip (width 1)"
    (checkPubShapeRoundTrip (T := Single) (f 42) 1)
  expect "PubShape UnitShape round-trip (width 0)"
    (checkPubShapeRoundTrip (T := UnitShape) () 0)
  expect "PubShape Pair round-trip (width 2)"
    (checkPubShapeRoundTrip (T := Pair) (f 10, f 20) 2)
  expect "PubShape Triple round-trip (width 4)"
    (checkPubShapeRoundTrip (T := Triple Single Ptr Single) (f 1, ⟨f 2, f 3⟩, f 4) 4)
  expect "PubShape Quad round-trip (width 4)"
    (checkPubShapeRoundTrip (T := Quad Single Single Single Single) (f 1, f 2, f 3, f 4) 4)
  expect "PubShape Vec 4 round-trip (width 4)"
    (checkPubShapeRoundTrip (T := Vec 4) #v[f 11, f 22, f 33, f 44] 4)
  expect "PubShape VecOf Ptr 3 round-trip (width 6)"
    (checkPubShapeRoundTrip (T := VecOf Ptr 3) #v[⟨f 1, f 2⟩, ⟨f 3, f 4⟩, ⟨f 5, f 6⟩] 6)

  -- 2. Gadget PubShape round-trips and widths.
  expect "PubShape Ptr round-trip (width 2)"
    (checkPubShapeRoundTrip (T := Ptr) ⟨f 1, f 99⟩ 2)
  let pt1 : CurvePoint F := ⟨f 1, f 2, 0⟩
  let pt2 : CurvePoint F := CurvePoint.inf
  expect "PubShape CurvePoint round-trip (width 3)"
    (checkPubShapeRoundTrip (T := CurvePoint) pt1 3)
  let limbs1 : Limbs 4 F := ⟨#v[f 10, f 20, f 30, f 40]⟩
  let limbs2 : Limbs 4 F := ⟨#v[f 50, f 60, f 70, f 80]⟩
  expect "PubShape Limbs 4 round-trip (width 4)"
    (checkPubShapeRoundTrip (T := Limbs 4) limbs1 4)
  let r1csInst : R1CSInstance F := ⟨pt1, f 123⟩
  expect "PubShape R1CSInstance round-trip (width 4)"
    (checkPubShapeRoundTrip (T := R1CSInstance) r1csInst 4)
  let relInst : RelaxedR1CSInstance F := ⟨pt1, pt2, f 7, f 123⟩
  expect "PubShape RelaxedR1CSInstance round-trip (width 8)"
    (checkPubShapeRoundTrip (T := RelaxedR1CSInstance) relInst 8)
  let cycInst : CycleR1CSInstance 2 4 F := ⟨pt1, #v[limbs1, limbs2]⟩
  expect "PubShape CycleR1CSInstance 2 4 round-trip (width 11)"
    (checkPubShapeRoundTrip (T := CycleR1CSInstance 2 4) cycInst 11)
  let cycRelInst : CycleRelaxedR1CSInstance 2 4 F := ⟨pt1, pt2, f 9, #v[limbs1, limbs2]⟩
  expect "PubShape CycleRelaxedR1CSInstance 2 4 round-trip (width 15)"
    (checkPubShapeRoundTrip (T := CycleRelaxedR1CSInstance 2 4) cycRelInst 15)

  -- 3. compileWithPubShape on value-returning gadgets.
  let mulC ← expectOk "compileWithPubShape mul"
    (compileWithPubShape (F := F) (H := Unit) (In := Pair) fun (x, y) => mul x y)
  expect "compileWithPubShape mul: numPub=2, numAux=1, numConstraints=1"
    (mulC.numPub == 2 && mulC.numAux == 1 && mulC.numConstraints == 1)
  expect "compileWithPubShape mul: isSatPub accepts (6, 7)"
    (mulC.isSatPub (In := Pair) () (f 6, f 7))
  expect "compileWithPubShape mul: witgenPub produces 42"
    (mulC.witgenPub (In := Pair) () (f 6, f 7) == #[f 42])
  expect "compileWithPubShape mul: rejects forged aux witness"
    (!mulC.shape.isSat (R1CS.assemble #[f 43] (PubShape.encodePub (T := Pair) (f 6, f 7))))
  expect "compileWithPubShape mul: rejects wrong-length pub array"
    (!mulC.isSat () #[f 6])

  let selC ← expectOk "compileWithPubShape select"
    (compileWithPubShape (F := F) (H := Unit) (In := Triple Single Single Single)
      fun (c, a, b) => select c a b)
  expect "compileWithPubShape select: numPub=3, isSatPub on (1, 10, 20)"
    (selC.numPub == 3 && selC.isSatPub (In := Triple Single Single Single) () (1, f 10, f 20))
  expect "compileWithPubShape select: witgenPub selects a=10 when cond=1"
    (selC.witgenPub (In := Triple Single Single Single) () (1, f 10, f 20) == #[f 10])
  expect "compileWithPubShape select: witgenPub selects b=20 when cond=0"
    (selC.witgenPub (In := Triple Single Single Single) () (0, f 10, f 20) == #[f 20])

  -- 4. compileWithPubShape on assertion gadgets (Pair, Ptr, CurvePoint, Limbs).
  let eqC ← expectOk "compileWithPubShape assertEq"
    (compileWithPubShape (F := F) (H := Unit) (In := Pair) fun (x, y) => assertEq x y)
  expect "compileWithPubShape assertEq: accepts equal pair"
    (eqC.isSatPub (In := Pair) () (f 7, f 7))
  expect "compileWithPubShape assertEq: rejects unequal pair"
    (!eqC.isSatPub (In := Pair) () (f 7, f 8))

  let ptrEqC ← expectOk "compileWithPubShape assertPtrEq"
    (compileWithPubShape (F := F) (H := Unit) (In := Both Ptr Ptr)
      fun (p, q) => assertPtrEq p q)
  expect "compileWithPubShape assertPtrEq: numPub=4, accepts equal pointers"
    (ptrEqC.numPub == 4 &&
      ptrEqC.isSatPub (In := Both Ptr Ptr) () (⟨f 1, f 55⟩, ⟨f 1, f 55⟩))
  expect "compileWithPubShape assertPtrEq: rejects mismatched pointers"
    (!ptrEqC.isSatPub (In := Both Ptr Ptr) () (⟨f 1, f 55⟩, ⟨f 1, f 56⟩))

  let onCurveC ← expectOk "compileWithPubShape assertOnCurve"
    (compileWithPubShape (F := F) (H := Unit) (In := CurvePoint)
      fun p => assertOnCurve pastaB p)
  expect "compileWithPubShape assertOnCurve: numPub=3, accepts infinity"
    (onCurveC.numPub == 3 && onCurveC.isSatPub (In := CurvePoint) () CurvePoint.inf)
  expect "compileWithPubShape assertOnCurve: rejects off-curve (1, 1, 0)"
    (!onCurveC.isSatPub (In := CurvePoint) () ⟨1, 1, 0⟩)

  let limbsEqC ← expectOk "compileWithPubShape assertLimbsEq"
    (compileWithPubShape (F := F) (H := Unit) (In := Both (Limbs 4) (Limbs 4))
      fun (a, b) => assertLimbsEq a b)
  expect "compileWithPubShape assertLimbsEq: numPub=8, accepts equal limbs"
    (limbsEqC.numPub == 8 && limbsEqC.isSatPub (In := Both (Limbs 4) (Limbs 4)) () (limbs1, limbs1))
  expect "compileWithPubShape assertLimbsEq: rejects unequal limbs"
    (!limbsEqC.isSatPub (In := Both (Limbs 4) (Limbs 4)) () (limbs1, limbs2))

  -- 5. PubCircuit.ofGadget matches compileWithPubShape.
  let ofGadgetC ← expectOk "PubCircuit.ofGadget mul"
    (PubCircuit.ofGadget (F := F) (H := Unit) (In := Pair) fun (x, y) => mul x y).compile
  expect "PubCircuit.ofGadget: matches compileWithPubShape dimensions and satisfaction"
    (ofGadgetC.numPub == mulC.numPub && ofGadgetC.numAux == mulC.numAux &&
      ofGadgetC.numConstraints == mulC.numConstraints &&
      ofGadgetC.isSatPub (In := Pair) () (f 6, f 7))

  -- 6. PubCircuit sequential allocation: allocPub, allocPubVec, allocPubShape, exposePub.
  let seqPC : PubCircuit F Unit (Lin F) := PubCircuit.scope "seqAlloc" do
    let a ← allocPub                      -- pub 0
    let vec ← allocPubVec 2               -- pub 1, 2
    let p ← allocPubShape Ptr             -- pub 3, 4
    let ab ← PubCircuit.lift (mul a vec[0])
    let sum := ab + vec[1] + p.tag + p.hash
    exposePub sum "total"                 -- pub 5
  expect "PubCircuit sequential: tracked numPub == 6" (seqPC.numPub == 6)
  let seqC ← expectOk "PubCircuit sequential" seqPC.compile
  expect "PubCircuit sequential: compiled numPub == 6, numAux == 1, numConstraints == 2"
    (seqC.numPub == 6 && seqC.numAux == 1 && seqC.numConstraints == 2)
  -- a=3, vec=[4, 5], ptr=(6, 7) => 3*4 + 5 + 6 + 7 = 30
  expect "PubCircuit sequential: satisfied for 3*4 + 5 + 6 + 7 = 30"
    (seqC.isSat () #[f 3, f 4, f 5, f 6, f 7, f 30])
  expect "PubCircuit sequential: rejects wrong total (31)"
    (!seqC.isSat () #[f 3, f 4, f 5, f 6, f 7, f 31])
  expect "PubCircuit sequential: rejects truncated public array"
    (!seqC.isSat () #[f 3, f 4, f 5, f 6, f 7])

  -- 7. Migrated top-level circuit tests (zero raw pubInput, zero explicit numPub).
  let mixC ← expectOk "partialMixPub 12" (partialMixPub 12).compile
  let (m0, m1, m2) := partialMixNative 12 (f 1) (f 2) (f 3)
  expect "partialMixPub: numPub=6, numConstraints=15, zero blowup warnings"
    (mixC.numPub == 6 && mixC.numConstraints == 15 && mixC.blowupWarnings.isEmpty)
  expect "partialMixPub: satisfied on 12-round native output"
    (mixC.check () #[f 1, f 2, f 3, m0, m1, m2]).isEmpty
  expect "partialMixPub: rejects wrong output lane"
    (!(mixC.check () #[f 1, f 2, f 3, m0 + 1, m1, m2]).isEmpty)

  let unconsC ← expectOk "unconsPub" unconsPub.compile
  let (cell, store) := (∅ : Store).cons ⟨f 2, f 17⟩ ⟨f 3, f 200⟩
  let validPub := PubShape.encodePub (T := Triple Ptr Ptr Ptr) (cell, ⟨f 2, f 17⟩, ⟨f 3, f 200⟩)
  let badTagPub :=
    PubShape.encodePub (T := Triple Ptr Ptr Ptr) (⟨f 99, cell.hash⟩, ⟨f 2, f 17⟩, ⟨f 3, f 200⟩)
  expect "unconsPub: numPub=6, valid cons cell accepted"
    (unconsC.numPub == 6 && (unconsC.check store validPub).isEmpty)
  expect "unconsPub: wrong tag rejected with named failure"
    ((unconsC.check store badTagPub).map (·.info.toString) ==
      #["circuit/unconsPub/uncons#0 (pointer tag = consTag)"])
  expect "unconsPub: zero blowup warnings" unconsC.blowupWarnings.isEmpty

  failed.get

end Tests.PubInput
