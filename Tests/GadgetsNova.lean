import Lurk.Field.Reference
import Lurk.Circuit.Check
import Lurk.Gadgets.Basic
import Lurk.Gadgets.Curve

/-!
# Runtime tests for Nova verifier gadgets (Curve, NovaFold, NonNative)

Exercises in-circuit Pasta elliptic curve arithmetic on both Pallas (`y² = x³ + 5` over `𝔽_p`,
`Pasta.VestaScalar`) and Vesta (`y² = x³ + 5` over `𝔽_q`, `Pasta.PallasScalar`), including
all edge cases (infinity, doubling, negation, 2-torsion, forged witnesses), `scalarMulBits`,
and `Compiled.report` constraint / `linNodes` metrics.
-/

namespace Tests.GadgetsNova

open Lurk

private def expect (failed : IO.Ref Nat) (name : String) (ok : Bool) : IO Unit := do
  if ok then
    IO.println s!"ok    {name}"
  else
    failed.modify (· + 1)
    IO.println s!"FAIL  {name}"

private def compile! {F H α : Type} [PrimeField F] (numPub : Nat) (c : Circuit F H α) :
    IO (Compiled F H) :=
  match c.compile numPub with
  | .ok compiled => pure compiled
  | .error e => throw (IO.userError s!"compilation failed: {e}")

private def pubPoint {F : Type} [PrimeField F] (offset : Nat) : CurvePoint (Lin F) :=
  ⟨pubInput offset, pubInput (offset + 1), pubInput (offset + 2)⟩

private def assertPointEq {F H : Type} [PrimeField F]
    (a b : CurvePoint (Lin F)) : Circuit F H Unit := do
  assertEq a.x b.x "point.x"
  assertEq a.y b.y "point.y"
  assertEq a.isInf b.isInf "point.isInf"

private def pointArr {F : Type} (p : CurvePoint F) : Array F :=
  #[p.x, p.y, p.isInf]

private def natToBits {F : Type} [PrimeField F] (k n : Nat) : Vector F k :=
  Vector.ofFn fun i : Fin k => if n.testBit i then 1 else 0

private def runCurveFieldTests {F : Type} [PrimeField F] (fieldName : String)
    (failed : IO.Ref Nat) : IO Unit := do
  let expect := expect failed
  let b : F := pastaB
  -- Standard Pasta generator G = (-1, 2): (-1)³ + 5 = 4 = 2².
  let g : CurvePoint F := ⟨-(1 : F), ((2 : Nat) : F), 0⟩
  let g2 := pointDouble g
  let g3 := pointAdd g2 g
  let g4 := pointDouble g2
  let g5 := pointAdd g2 g3
  let gNeg := pointNeg g
  let inf : CurvePoint F := CurvePoint.inf
  let twoTorsion : CurvePoint F := ⟨1, 0, 0⟩

  expect s!"{fieldName}: G = (-1, 2) is on curve" (isOnCurve b g)
  expect s!"{fieldName}: 2G is on curve" (isOnCurve b g2)
  expect s!"{fieldName}: 3G is on curve" (isOnCurve b g3)
  expect s!"{fieldName}: 5G is on curve and commutative (2G+3G = 3G+2G)"
    (isOnCurve b g5 && g5 == pointAdd g3 g2)
  expect s!"{fieldName}: G + (-G) = O natively" (pointAdd g gNeg == inf)
  expect s!"{fieldName}: G + G = 2G natively" (pointAdd g g == g2)

  -- assertOnCurve (5 constraints, 3 allocs)
  let onCurveC ← compile! (F := F) (H := Unit) 3 (assertOnCurve b (pubPoint 0))
  expect s!"{fieldName}: assertOnCurve shape (5c, 3a)"
    (onCurveC.shape.numConstraints == 5 && onCurveC.shape.numAux == 3)
  expect s!"{fieldName}: assertOnCurve accepts G" (onCurveC.check () (pointArr g)).isEmpty
  expect s!"{fieldName}: assertOnCurve accepts 2G" (onCurveC.check () (pointArr g2)).isEmpty
  expect s!"{fieldName}: assertOnCurve accepts O" (onCurveC.check () (pointArr inf)).isEmpty
  expect s!"{fieldName}: assertOnCurve rejects off-curve (1, 1, 0)"
    (!(onCurveC.check () #[1, 1, 0]).isEmpty)
  expect s!"{fieldName}: assertOnCurve rejects non-boolean isInf = 2"
    (!(onCurveC.check () #[-(1 : F), ((2 : Nat) : F), ((2 : Nat) : F)]).isEmpty)
  expect s!"{fieldName}: assertOnCurve forged off-curve witness rejected"
    (!onCurveC.shape.isSat (R1CS.assemble #[1, 1, 1] #[1, 1, 0]))

  -- selectPoint (3 constraints, 3 allocs)
  let selPtC ← compile! (F := F) (H := Unit) 10 (do
    let r ← selectPoint (pubInput 0) (pubPoint 1) (pubPoint 4)
    assertPointEq r (pubPoint 7))
  expect s!"{fieldName}: selectPoint shape (3 gadget + 3 eq = 6c, 3a)"
    (selPtC.shape.numConstraints == 6 && selPtC.shape.numAux == 3)
  expect s!"{fieldName}: selectPoint cond=1 picks G"
    (selPtC.check () (#[1] ++ pointArr g ++ pointArr g2 ++ pointArr g)).isEmpty
  expect s!"{fieldName}: selectPoint cond=0 picks 2G"
    (selPtC.check () (#[0] ++ pointArr g ++ pointArr g2 ++ pointArr g2)).isEmpty
  expect s!"{fieldName}: selectPoint rejects wrong output"
    (!(selPtC.check () (#[1] ++ pointArr g ++ pointArr g2 ++ pointArr g2)).isEmpty)

  -- pointDoubleGadget (9 constraints, 9 allocs)
  let dblC ← compile! (F := F) (H := Unit) 6 (do
    let r ← pointDoubleGadget (pubPoint 0)
    assertPointEq r (pubPoint 3))
  expect s!"{fieldName}: pointDouble shape (9 gadget + 3 eq = 12c, 9a)"
    (dblC.shape.numConstraints == 12 && dblC.shape.numAux == 9)
  expect s!"{fieldName}: pointDouble(G) = 2G"
    (dblC.check () (pointArr g ++ pointArr g2)).isEmpty
  expect s!"{fieldName}: pointDouble(2G) = 4G"
    (dblC.check () (pointArr g2 ++ pointArr g4)).isEmpty
  expect s!"{fieldName}: pointDouble(O) = O"
    (dblC.check () (pointArr inf ++ pointArr inf)).isEmpty
  expect s!"{fieldName}: pointDouble(2-torsion (1, 0, 0)) = O"
    (dblC.check () (pointArr twoTorsion ++ pointArr inf)).isEmpty
  expect s!"{fieldName}: pointDouble rejects forged wrong output"
    (!(dblC.check () (pointArr g ++ pointArr g3)).isEmpty)

  -- pointAddGadget (19 constraints, 19 allocs)
  let addC ← compile! (F := F) (H := Unit) 9 (do
    let r ← pointAddGadget (pubPoint 0, pubPoint 3)
    assertPointEq r (pubPoint 6))
  expect s!"{fieldName}: pointAdd shape (19 gadget + 3 eq = 22c, 19a)"
    (addC.shape.numConstraints == 22 && addC.shape.numAux == 19)
  expect s!"{fieldName}: pointAdd(G, 2G) = 3G (distinct x)"
    (addC.check () (pointArr g ++ pointArr g2 ++ pointArr g3)).isEmpty
  expect s!"{fieldName}: pointAdd(G, G) = 2G (doubling branch)"
    (addC.check () (pointArr g ++ pointArr g ++ pointArr g2)).isEmpty
  expect s!"{fieldName}: pointAdd(G, -G) = O (negation branch)"
    (addC.check () (pointArr g ++ pointArr gNeg ++ pointArr inf)).isEmpty
  expect s!"{fieldName}: pointAdd(O, G) = G"
    (addC.check () (pointArr inf ++ pointArr g ++ pointArr g)).isEmpty
  expect s!"{fieldName}: pointAdd(G, O) = G"
    (addC.check () (pointArr g ++ pointArr inf ++ pointArr g)).isEmpty
  expect s!"{fieldName}: pointAdd(O, O) = O"
    (addC.check () (pointArr inf ++ pointArr inf ++ pointArr inf)).isEmpty
  expect s!"{fieldName}: pointAdd(2-torsion, 2-torsion) = O"
    (addC.check () (pointArr twoTorsion ++ pointArr twoTorsion ++ pointArr inf)).isEmpty
  expect s!"{fieldName}: pointAdd(2G, 3G) = 5G"
    (addC.check () (pointArr g2 ++ pointArr g3 ++ pointArr g5)).isEmpty
  expect s!"{fieldName}: pointAdd rejects wrong sum"
    (!(addC.check () (pointArr g ++ pointArr g2 ++ pointArr g4)).isEmpty)

  -- scalarMulBitsGadget (k = 4: 31 * 4 = 124 constraints, 124 allocs)
  let mul4C ← compile! (F := F) (H := Unit) 10 (do
    let p := pubPoint 0
    let bits : Vector (Lin F) 4 := Vector.ofFn fun i : Fin 4 => pubInput (3 + i.val)
    let r ← scalarMulBitsGadget ⟨p, bits⟩
    assertPointEq r (pubPoint 7))
  expect s!"{fieldName}: scalarMulBits(4) shape (124 gadget + 3 eq = 127c, 124a)"
    (mul4C.shape.numConstraints == 127 && mul4C.shape.numAux == 124)
  for (s, expected) in [(0, inf), (1, g), (2, g2), (3, g3), (4, g4), (5, g5)] do
    let bits := natToBits (F := F) 4 s
    expect s!"{fieldName}: [{s}]G matches native"
      (scalarMulBits g bits == expected &&
       (mul4C.check () (pointArr g ++ bits.toArray ++ pointArr expected)).isEmpty)
  -- [13]G = 8G + 4G + G
  let g8 := pointDouble g4
  let g13 := pointAdd (pointAdd g8 g4) g
  let bits13 := natToBits (F := F) 4 13
  expect s!"{fieldName}: [13]G = 8G + 4G + G"
    (scalarMulBits g bits13 == g13 &&
     (mul4C.check () (pointArr g ++ bits13.toArray ++ pointArr g13)).isEmpty)
  expect s!"{fieldName}: [13]O = O"
    ((mul4C.check () (pointArr inf ++ bits13.toArray ++ pointArr inf)).isEmpty)

  -- scalarMulBitsGadget (k = 8)
  let mul8C ← compile! (F := F) (H := Unit) 14 (do
    let p := pubPoint 0
    let bits : Vector (Lin F) 8 := Vector.ofFn fun i : Fin 8 => pubInput (3 + i.val)
    let r ← scalarMulBitsGadget ⟨p, bits⟩
    assertPointEq r (pubPoint 11))
  let bitsA5 := natToBits (F := F) 8 0xA5
  let gA5 := scalarMulBits g bitsA5
  expect s!"{fieldName}: [0xA5]G is on curve and satisfies circuit"
    (isOnCurve b gA5 &&
     (mul8C.check () (pointArr g ++ bitsA5.toArray ++ pointArr gA5)).isEmpty)

/-- Run all Nova verifier gadget tests; returns the number of failed checks. -/
def run : IO Nat := do
  let failed ← IO.mkRef 0
  let expect := expect failed

  -- Pallas curve is y² = x³ + 5 over 𝔽_p (`Pasta.VestaScalar`).
  runCurveFieldTests (F := Pasta.VestaScalar) "Pallas (𝔽_p)" failed
  -- Vesta curve is y² = x³ + 5 over 𝔽_q (`Pasta.PallasScalar`).
  runCurveFieldTests (F := Pasta.PallasScalar) "Vesta (𝔽_q)" failed

  -- Size / linNodes report for curve suite + 255-bit scalarMulBits scaling check.
  let curveSuiteC ← compile! (F := Pasta.VestaScalar) (H := Unit) 10 (scope "curveSuite" do
    let p1 := pubPoint 0
    let p2 := pubPoint 3
    assertOnCurve pastaB p1
    let _ ← selectPoint (pubInput 6) p1 p2
    let _ ← pointDoubleGadget p1
    let _ ← pointAddGadget (p1, p2)
    pure ())
  IO.println ""
  IO.println curveSuiteC.report
  IO.println ""

  let mul255C ← compile! (F := Pasta.VestaScalar) (H := Unit) 258 (do
    let p := pubPoint 0
    let bits : Vector (Lin Pasta.VestaScalar) 255 :=
      Vector.ofFn fun i : Fin 255 => pubInput (3 + i.val)
    let _ ← scalarMulBitsGadget ⟨p, bits⟩
    pure ())
  expect "scalarMulBits(255): 31*255 = 7905 constraints, 7905 allocs"
    (mul255C.shape.numConstraints == 7905 && mul255C.shape.numAux == 7905)
  let totalStats := mul255C.scopes.total
  let totalNnz := totalStats.nnzA + totalStats.nnzB + totalStats.nnzC
  IO.println s!"scalarMulBits(255): constraints={totalStats.constraints}, allocs={totalStats.allocs}, \
    nnz=({totalStats.nnzA}, {totalStats.nnzB}, {totalStats.nnzC}) [total {totalNnz}], \
    linNodes={totalStats.linNodes}"
  -- Verify linear scaling (no exponential Lin tree blow-up): linNodes / nnz < 3.
  expect "scalarMulBits(255): no Lin blow-up (linNodes < 3 * nnz)"
    (totalStats.linNodes < 3 * totalNnz)

  failed.get

end Tests.GadgetsNova
