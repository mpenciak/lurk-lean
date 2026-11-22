import Lurk.Field.Reference
import Lurk.Circuit.Check
import Lurk.Gadgets.Basic
import Lurk.Gadgets.Curve
import Lurk.Gadgets.NovaFold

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

private def relaxedArr {F : Type} (inst : RelaxedR1CSInstance F) : Array F :=
  pointArr inst.commW ++ pointArr inst.commE ++ #[inst.u, inst.x]

private def pubRelaxed {F : Type} [PrimeField F] (offset : Nat) : RelaxedR1CSInstance (Lin F) :=
  ⟨pubPoint offset, pubPoint (offset + 3), pubInput (offset + 6), pubInput (offset + 7)⟩

private def assertRelaxedEq {F H : Type} [PrimeField F]
    (a b : RelaxedR1CSInstance (Lin F)) : Circuit F H Unit := do
  assertPointEq a.commW b.commW
  assertPointEq a.commE b.commE
  assertEq a.u b.u "relaxed.u"
  assertEq a.x b.x "relaxed.x"

private def runNovaFoldTests {F : Type} [PrimeField F] (fieldName : String)
    (failed : IO.Ref Nat) : IO Unit := do
  let expect := expect failed
  let b : F := pastaB
  let g : CurvePoint F := ⟨-(1 : F), ((2 : Nat) : F), 0⟩
  let g2 := pointDouble g
  let g3 := pointAdd g2 g
  let g5 := pointAdd g2 g3
  let inf : CurvePoint F := CurvePoint.inf

  -- Layout of public inputs for k = 8:
  -- running (8: commW[3], commE[3], u, x) | fresh (4: commW[3], x) | commT (3) | r (1) | rBits (8) | expected (8)
  -- Total = 32 public inputs.
  let mkFoldPub (inp : NovaFoldInput 8 F) (out : RelaxedR1CSInstance F) : Array F :=
    relaxedArr inp.running ++ pointArr inp.fresh.commW ++ #[inp.fresh.x] ++
    pointArr inp.commT ++ #[inp.r] ++ inp.rBits.toArray ++ relaxedArr out

  let mkFoldCircuit (strict : Bool) : Circuit F Unit Unit := do
    let running := pubRelaxed 0
    let fresh : R1CSInstance (Lin F) := ⟨pubPoint 8, pubInput 11⟩
    let commT := pubPoint 12
    let r := pubInput 15
    let rBits : Vector (Lin F) 8 := Vector.ofFn fun i : Fin 8 => pubInput (16 + i.val)
    let inp : NovaFoldInput 8 (Lin F) := ⟨running, fresh, commT, r, rBits⟩
    let out ← if strict then novaFoldStrictGadget inp else novaFoldGadget inp
    assertRelaxedEq out (pubRelaxed 24)

  let foldC ← compile! (F := F) (H := Unit) 32 (mkFoldCircuit false)
  let strictC ← compile! (F := F) (H := Unit) 32 (mkFoldCircuit true)
  -- novaFoldGadget(8): 62*8 + 39 = 535 gadget + 8 assertEq = 543c, 535a.
  expect s!"{fieldName}: novaFold(8) shape (535 gadget + 8 eq = 543c, 535a)"
    (foldC.shape.numConstraints == 543 && foldC.shape.numAux == 535)
  -- novaFoldStrictGadget(8): 63*8 + 40 = 544 gadget + 8 assertEq = 552c, 535a.
  expect s!"{fieldName}: novaFoldStrict(8) shape (544 gadget + 8 eq = 552c, 535a)"
    (strictC.shape.numConstraints == 552 && strictC.shape.numAux == 535)

  -- Non-trivial fold: running = (2G, 3G, u=7, x=11), fresh = (G, x=13), commT = 5G, r = 0x2D (45).
  let rNat := 45
  let inp1 : NovaFoldInput 8 F :=
    ⟨⟨g2, g3, ((7 : Nat) : F), ((11 : Nat) : F)⟩,
     ⟨g, ((13 : Nat) : F)⟩,
     g5,
     ((rNat : Nat) : F),
     natToBits 8 rNat⟩
  let out1 := novaFold inp1
  expect s!"{fieldName}: novaFold output commitments are on curve"
    (isOnCurve b out1.commW && isOnCurve b out1.commE)
  expect s!"{fieldName}: novaFold(8) satisfies non-trivial fold"
    (foldC.check () (mkFoldPub inp1 out1)).isEmpty
  expect s!"{fieldName}: novaFoldStrict(8) satisfies non-trivial fold"
    (strictC.check () (mkFoldPub inp1 out1)).isEmpty

  -- Base-case fold from running infinity (O, O, u=0, x=0) with r = 1.
  let inpBase : NovaFoldInput 8 F :=
    ⟨⟨inf, inf, 0, 0⟩, ⟨g, ((99 : Nat) : F)⟩, g2, 1, natToBits 8 1⟩
  let outBase := novaFold inpBase
  expect s!"{fieldName}: novaFoldStrict(8) base case (O, O, 0, 0) + 1*(G, 99)"
    (outBase.commW == g && outBase.commE == g2 && outBase.u == 1 && outBase.x == ((99 : Nat) : F) &&
     (strictC.check () (mkFoldPub inpBase outBase)).isEmpty)

  -- Zero-challenge fold (r = 0) leaves running instance unchanged.
  let inpZero : NovaFoldInput 8 F :=
    ⟨⟨g2, g3, ((7 : Nat) : F), ((11 : Nat) : F)⟩, ⟨g, ((13 : Nat) : F)⟩, g5, 0, natToBits 8 0⟩
  let outZero := novaFold inpZero
  expect s!"{fieldName}: novaFoldStrict(8) r = 0 is identity"
    (outZero == inpZero.running && (strictC.check () (mkFoldPub inpZero outZero)).isEmpty)

  -- Forged output x' rejected.
  let badOut : RelaxedR1CSInstance F := ⟨out1.commW, out1.commE, out1.u, out1.x + 1⟩
  expect s!"{fieldName}: novaFoldStrict(8) rejects forged x'"
    (!(strictC.check () (mkFoldPub inp1 badOut)).isEmpty)

  -- Mismatched (r, rBits) attack: r = 46 while rBits = bits(45) -> rejected by novaFoldStrict!
  let badChall : NovaFoldInput 8 F :=
    ⟨inp1.running, inp1.fresh, inp1.commT, ((46 : Nat) : F), natToBits 8 45⟩
  expect s!"{fieldName}: novaFoldStrict(8) rejects mismatched r vs rBits"
    (!(strictC.check () (mkFoldPub badChall (novaFold badChall))).isEmpty)

  -- Non-boolean challenge bit attack: rBits[0] = 2 -> rejected by novaFoldStrict!
  let badBits : Vector F 8 := (natToBits 8 45).set 0 ((2 : Nat) : F)
  let badBitInp : NovaFoldInput 8 F :=
    ⟨inp1.running, inp1.fresh, inp1.commT, ((46 : Nat) : F), badBits⟩
  expect s!"{fieldName}: novaFoldStrict(8) rejects non-boolean rBits"
    (!(strictC.check () (mkFoldPub badBitInp (novaFold badBitInp))).isEmpty)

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

  -- Nova folding verifier tests on both Pallas and Vesta.
  runNovaFoldTests (F := Pasta.VestaScalar) "Pallas (𝔽_p)" failed
  runNovaFoldTests (F := Pasta.PallasScalar) "Vesta (𝔽_q)" failed

  -- 128-bit Nova folding verifier scaling check (standard 128-bit NIFS challenge width).
  let fold128C ← compile! (F := Pasta.VestaScalar) (H := Unit) 144 (do
    let running := pubRelaxed 0
    let fresh : R1CSInstance (Lin Pasta.VestaScalar) := ⟨pubPoint 8, pubInput 11⟩
    let commT := pubPoint 12
    let r := pubInput 15
    let rBits : Vector (Lin Pasta.VestaScalar) 128 :=
      Vector.ofFn fun i : Fin 128 => pubInput (16 + i.val)
    let _ ← novaFoldStrictGadget ⟨running, fresh, commT, r, rBits⟩
    pure ())
  expect "novaFoldStrict(128): 63*128 + 40 = 8104 constraints, 62*128 + 39 = 7975 allocs"
    (fold128C.shape.numConstraints == 8104 && fold128C.shape.numAux == 7975)
  let foldStats := fold128C.scopes.total
  let foldNnz := foldStats.nnzA + foldStats.nnzB + foldStats.nnzC
  IO.println s!"novaFoldStrict(128): constraints={foldStats.constraints}, allocs={foldStats.allocs}, \
    nnz=({foldStats.nnzA}, {foldStats.nnzB}, {foldStats.nnzC}) [total {foldNnz}], \
    linNodes={foldStats.linNodes}"
  expect "novaFoldStrict(128): no Lin blow-up (linNodes < 3 * nnz)"
    (foldStats.linNodes < 3 * foldNnz)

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
