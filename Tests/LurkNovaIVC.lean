module

public import Lurk.VM.StepCircuit
public import Lurk.Lang.Parser
public import Lurk.Circuit.Check

/-!
# End-to-End Lurk Nova IVC Tests (`Tests.LurkNovaIVC`)

Exercises the complete Lurk pipeline from `.lurk` surface syntax through `parseAndElaborate`,
`PointerStep.ptrRun`, `lurkStepCircuit`, and Pallas/Vesta `Nova.RecursiveSNARK` IVC proving and
verification (`docs/lurk-design.md` Section 2.3, milestone `E5e`):
- `Lurk.VM.setup` (checks `0 blowupWarnings` and prints constraint counts and setup timing),
- Arithmetic / closure evaluation (`((lambda (x) (+ (* x x) 1)) 6)` → `37`),
- Recursive `letrec` evaluation (`(letrec ((f (lambda (n) (if (= n 0) 10 (+ n (f (- n 1))))))) (f 1))` → `11`),
- Functional commitment (`((open (commit (lambda (x) (+ x 10)))) 5)` → `15`),
- Deterministic error transition (`(/ 5 0)` → `PtrState.errorState`),
- Negative tests: tampered `zOut`, tampered `z0`, and wrong `numSteps` rejected by `Lurk.VM.verify`.
-/

public section

namespace Tests.LurkNovaIVC

open Lurk
open Lurk.Lang
open Lurk.VM

private def expect (failed : IO.Ref Nat) (name : String) (ok : Bool) (detail : String := "") :
    IO Unit := do
  if ok then
    IO.println s!"ok    {name}"
  else
    failed.modify (· + 1)
    if detail.isEmpty then
      IO.println s!"FAIL  {name}"
    else
      IO.println s!"FAIL  {name}: {detail}"

private def unwrap! {α : Type} (label : String) (res : Except String α) : IO α :=
  match res with
  | .ok a => pure a
  | .error e => throw (IO.userError s!"{label} failed: {e}")

private def proveAndCheckVal (failed : IO.Ref Nat) (pp : Nova.PublicParams 6 Store)
    (name src : String) (expected : Val) (fuel : Nat := 200) : IO LurkProof := do
  let expr ← unwrap! s!"parseAndElaborate {name}" (parseAndElaborate src)
  let t0 ← IO.monoMsNow
  let proof ← unwrap! s!"Lurk.VM.prove {name}" (Lurk.VM.prove pp expr fuel)
  let t1 ← IO.monoMsNow
  let verified := proof.verify pp
  let t2 ← IO.monoMsNow
  let finalPtr := PtrState.ofVec proof.zOut
  let reified := proof.store.reifyVal 256 finalPtr.ctrl
  let isTerm := finalPtr.cont == terminalPtr && finalPtr.env == envEmptyPtr
  IO.println s!"  [timing] {name}: {proof.numSteps} steps, prove {t1 - t0} ms, verify {t2 - t1} ms"
  expect failed s!"LurkNovaIVC/{name}"
    (verified && isTerm && reified == some expected)
    s!"verified={verified}, isTerm={isTerm}, reified={repr reified}, expected={repr expected}"
  pure proof

/-- Execute the end-to-end Lurk Nova IVC test suite. Returns the number of failed tests. -/
def run : IO Nat := do
  let failed ← IO.mkRef 0
  let numV (n : Nat) : Val := .num (VestaFp.ofNat n)
  IO.println "\n--- Lurk Nova RecursiveSNARK (IVC) End-to-End Tests ---"

  -- 1. Setup PublicParams for lurkStepCircuit once
  let t0 ← IO.monoMsNow
  let pp ← unwrap! "Lurk.VM.setup" Lurk.VM.setup
  let tSetup ← IO.monoMsNow
  IO.println s!"  [timing] Lurk.VM.setup: {tSetup - t0} ms \
    (Step {pp.compiledStep.shape.numConstraints}c/{pp.compiledStep.shape.numAux}a, \
     Primary {pp.shapePrimary.numCons}c/{pp.shapePrimary.numAux}a, \
     Secondary {pp.shapeSecondary.numCons}c/{pp.shapeSecondary.numAux}a)"
  expect failed "LurkNovaIVC/setup-0-blowupWarnings"
    (pp.compiledStep.blowupWarnings.isEmpty &&
     pp.compiledPrimary.blowupWarnings.isEmpty &&
     pp.compiledSecondary.blowupWarnings.isEmpty)

  -- 2. Arithmetic / closure evaluation: ((lambda (x) (+ (* x x) 1)) 6) -> 37
  let arithProof ← proveAndCheckVal failed pp "closure-arith"
    "((lambda (x) (+ (* x x) 1)) 6)" (numV 37)

  -- 3. Recursive letrec program: (letrec ((f (lambda (n) (if (= n 0) 10 (+ n (f (- n 1))))))) (f 1)) -> 11
  let _ ← proveAndCheckVal failed pp "letrec-recursion"
    "(letrec ((f (lambda (n) (if (= n 0) 10 (+ n (f (- n 1))))))) (f 1))" (numV 11)

  -- 4. Functional commitment: ((open (commit (lambda (x) (+ x 10)))) 5) -> 15
  let _ ← proveAndCheckVal failed pp "functional-comm"
    "((open (commit (lambda (x) (+ x 10)))) 5)" (numV 15)

  -- 5. Deterministic error transition: (/ 5 0) -> PtrState.errorState
  let errExpr ← unwrap! "parseAndElaborate div-by-zero" (parseAndElaborate "(/ 5 0)")
  let tErr0 ← IO.monoMsNow
  let errProof ← unwrap! "Lurk.VM.prove div-by-zero" (Lurk.VM.prove pp errExpr 100)
  let tErr1 ← IO.monoMsNow
  let errVerified := errProof.verify pp
  let tErr2 ← IO.monoMsNow
  IO.println s!"  [timing] div-by-zero: {errProof.numSteps} steps, \
    prove {tErr1 - tErr0} ms, verify {tErr2 - tErr1} ms"
  expect failed "LurkNovaIVC/error-div-by-zero"
    (errVerified && errProof.zOut == PtrState.errorState.toVec)

  -- 6. Negative tests: tampered zOut, tampered z0, wrong numSteps
  let tamperedZOut : Vector VestaFp 6 :=
    #v[arithProof.zOut[0], arithProof.zOut[1] + 1, arithProof.zOut[2],
       arithProof.zOut[3], arithProof.zOut[4], arithProof.zOut[5]]
  expect failed "LurkNovaIVC/neg-tampered-zOut-rejected"
    (!Lurk.VM.verify pp arithProof.snark arithProof.numSteps arithProof.z0 tamperedZOut)

  let tamperedZ0 : Vector VestaFp 6 :=
    #v[arithProof.z0[0], arithProof.z0[1] + 1, arithProof.z0[2],
       arithProof.z0[3], arithProof.z0[4], arithProof.z0[5]]
  expect failed "LurkNovaIVC/neg-tampered-z0-rejected"
    (!Lurk.VM.verify pp arithProof.snark arithProof.numSteps tamperedZ0 arithProof.zOut)

  expect failed "LurkNovaIVC/neg-wrong-numSteps-rejected"
    (!Lurk.VM.verify pp arithProof.snark (arithProof.numSteps + 1) arithProof.z0 arithProof.zOut)

  -- 7. Multi-frame batching (`rc = 4`, exercising stutter padding and `zNext?` wiring)
  let t4_0 ← IO.monoMsNow
  let pp4 ← unwrap! "Lurk.VM.setupWithRC 4" (Lurk.VM.setupWithRC 4)
  let t4_setup ← IO.monoMsNow
  IO.println s!"  [timing] Lurk.VM.setupWithRC 4: {t4_setup - t4_0} ms \
    (Step {pp4.compiledStep.shape.numConstraints}c/{pp4.compiledStep.shape.numAux}a, \
     Primary {pp4.shapePrimary.numCons}c/{pp4.shapePrimary.numAux}a, \
     Secondary {pp4.shapeSecondary.numCons}c/{pp4.shapeSecondary.numAux}a)"
  expect failed "LurkNovaIVC/rc4-setup-0-blowupWarnings"
    (pp4.compiledStep.blowupWarnings.isEmpty &&
     pp4.compiledPrimary.blowupWarnings.isEmpty &&
     pp4.compiledSecondary.blowupWarnings.isEmpty &&
     pp4.compiledStep.shape.numConstraints == 4 * pp.compiledStep.shape.numConstraints)

  let arithExpr ← unwrap! "parseAndElaborate rc4 closure-arith"
    (parseAndElaborate "((lambda (x) (+ (* x x) 1)) 6)")
  let t4p0 ← IO.monoMsNow
  let arithProof4 ← unwrap! "Lurk.VM.proveWithRC 4 closure-arith"
    (Lurk.VM.proveWithRC 4 pp4 arithExpr 200)
  let t4p1 ← IO.monoMsNow
  let arithVer4 := arithProof4.verify pp4
  let t4p2 ← IO.monoMsNow
  let finalPtr4 := PtrState.ofVec arithProof4.zOut
  let reified4 := arithProof4.store.reifyVal 256 finalPtr4.ctrl
  let isTerm4 := finalPtr4.cont == terminalPtr && finalPtr4.env == envEmptyPtr
  IO.println s!"  [timing] rc=4 closure-arith: {arithProof4.numSteps} steps / {arithProof4.numCycles} cycles, \
    prove {t4p1 - t4p0} ms, verify {t4p2 - t4p1} ms"
  expect failed "LurkNovaIVC/rc4-closure-arith"
    (arithVer4 && isTerm4 && reified4 == some (numV 37) &&
     arithProof4.numCycles == (arithProof4.numSteps + 3) / 4)
    s!"verified={arithVer4}, isTerm={isTerm4}, reified={repr reified4}, cycles={arithProof4.numCycles}"

  let errProof4 ← unwrap! "Lurk.VM.proveWithRC 4 div-by-zero"
    (Lurk.VM.proveWithRC 4 pp4 errExpr 100)
  expect failed "LurkNovaIVC/rc4-error-div-by-zero"
    (errProof4.verify pp4 && errProof4.zOut == PtrState.errorState.toVec)

  expect failed "LurkNovaIVC/rc4-neg-wrong-numCycles-rejected"
    (!Lurk.VM.verify pp4 arithProof4.snark (arithProof4.numCycles + 1) arithProof4.z0 arithProof4.zOut)

  let numFailed ← failed.get
  IO.println s!"Tests.LurkNovaIVC: {if numFailed == 0 then "ALL PASSED" else s!"{numFailed} FAILED"}"
  return numFailed

end Tests.LurkNovaIVC
