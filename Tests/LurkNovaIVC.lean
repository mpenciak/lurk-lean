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

  let numFailed ← failed.get
  IO.println s!"Tests.LurkNovaIVC: {if numFailed == 0 then "ALL PASSED" else s!"{numFailed} FAILED"}"
  return numFailed

end Tests.LurkNovaIVC
