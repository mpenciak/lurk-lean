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
    (name src : String) (expected : Val) (fuel : Nat := 200) : IO (Expr × LurkProveReport) := do
  let expr ← unwrap! s!"parseAndElaborate {name}" (parseAndElaborate src)
  let t0 ← IO.monoMsNow
  let report ← unwrap! s!"Lurk.VM.prove {name}" (Lurk.VM.prove pp expr fuel)
  let t1 ← IO.monoMsNow
  let proof := report.proof
  let verified := proof.verify pp
  let claimOk := verifyClaim pp proof expr expected
  let claimCheckedOk := (verifyClaimChecked pp proof expr expected).isOk
  let t2 ← IO.monoMsNow
  let finalPtr := PtrState.ofVec proof.zOut
  let reified := report.store.reifyVal 256 finalPtr.ctrl
  let isTerm := finalPtr.cont == terminalPtr && finalPtr.env == envEmptyPtr
  IO.println s!"  [timing] {name}: {report.numSteps} steps, prove {t1 - t0} ms, verify {t2 - t1} ms"
  expect failed s!"LurkNovaIVC/{name}"
    (verified && claimOk && claimCheckedOk && isTerm && reified == some expected)
    s!"verified={verified}, claimOk={claimOk}, claimCheckedOk={claimCheckedOk}, isTerm={isTerm}, reified={repr reified}, expected={repr expected}"
  pure (expr, report)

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
  let (arithExpr0, arithReport) ← proveAndCheckVal failed pp "closure-arith"
    "((lambda (x) (+ (* x x) 1)) 6)" (numV 37)
  let arithProof := arithReport.proof

  -- 3. Recursive letrec program: (letrec ((f (lambda (n) (if (= n 0) 10 (+ n (f (- n 1))))))) (f 1)) -> 11
  let _ ← proveAndCheckVal failed pp "letrec-recursion"
    "(letrec ((f (lambda (n) (if (= n 0) 10 (+ n (f (- n 1))))))) (f 1))" (numV 11)

  -- 4. Functional commitment: ((open (commit (lambda (x) (+ x 10)))) 5) -> 15
  let _ ← proveAndCheckVal failed pp "functional-comm"
    "((open (commit (lambda (x) (+ x 10)))) 5)" (numV 15)

  -- 5. Deterministic error transition: (/ 5 0) -> PtrState.errorState
  let errExpr ← unwrap! "parseAndElaborate div-by-zero" (parseAndElaborate "(/ 5 0)")
  let tErr0 ← IO.monoMsNow
  let errReport ← unwrap! "Lurk.VM.prove div-by-zero" (Lurk.VM.prove pp errExpr 100)
  let tErr1 ← IO.monoMsNow
  let errProof := errReport.proof
  let errVerified := errProof.verify pp
  let errClaimOk := verifyErrorClaim pp errProof errExpr
  let errClaimCheckedOk := (verifyErrorClaimChecked pp errProof errExpr).isOk
  let tErr2 ← IO.monoMsNow
  IO.println s!"  [timing] div-by-zero: {errReport.numSteps} steps, \
    prove {tErr1 - tErr0} ms, verify {tErr2 - tErr1} ms"
  expect failed "LurkNovaIVC/error-div-by-zero"
    (errVerified && errClaimOk && errClaimCheckedOk && errProof.zOut == PtrState.errorState.toVec)

  -- 6. Negative tests: tampered zOut, tampered z0, wrong numCycles
  let tamperedZOut : Vector VestaFp 6 :=
    #v[arithProof.zOut[0], arithProof.zOut[1] + 1, arithProof.zOut[2],
       arithProof.zOut[3], arithProof.zOut[4], arithProof.zOut[5]]
  expect failed "LurkNovaIVC/neg-tampered-zOut-rejected"
    (!Lurk.VM.verify pp arithProof.snark arithProof.numCycles arithProof.z0 tamperedZOut)

  let tamperedZ0 : Vector VestaFp 6 :=
    #v[arithProof.z0[0], arithProof.z0[1] + 1, arithProof.z0[2],
       arithProof.z0[3], arithProof.z0[4], arithProof.z0[5]]
  expect failed "LurkNovaIVC/neg-tampered-z0-rejected"
    (!Lurk.VM.verify pp arithProof.snark arithProof.numCycles tamperedZ0 arithProof.zOut)

  expect failed "LurkNovaIVC/neg-wrong-numSteps-rejected"
    (!Lurk.VM.verify pp arithProof.snark (arithProof.numCycles + 1) arithProof.z0 arithProof.zOut)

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
  let arithReport4 ← unwrap! "Lurk.VM.proveWithRC 4 closure-arith"
    (Lurk.VM.proveWithRC 4 pp4 arithExpr 200)
  let t4p1 ← IO.monoMsNow
  let arithProof4 := arithReport4.proof
  let arithVer4 := arithProof4.verify pp4
  let t4p2 ← IO.monoMsNow
  let finalPtr4 := PtrState.ofVec arithProof4.zOut
  let reified4 := arithReport4.store.reifyVal 256 finalPtr4.ctrl
  let isTerm4 := finalPtr4.cont == terminalPtr && finalPtr4.env == envEmptyPtr
  IO.println s!"  [timing] rc=4 closure-arith: {arithReport4.numSteps} steps / {arithProof4.numCycles} cycles, \
    prove {t4p1 - t4p0} ms, verify {t4p2 - t4p1} ms"
  expect failed "LurkNovaIVC/rc4-closure-arith"
    (arithVer4 && verifyClaim pp4 arithProof4 arithExpr (numV 37) &&
     (verifyClaimChecked pp4 arithProof4 arithExpr (numV 37)).isOk &&
     isTerm4 && reified4 == some (numV 37) &&
     arithProof4.numCycles == (arithReport4.numSteps + 3) / 4)
    s!"verified={arithVer4}, isTerm={isTerm4}, reified={repr reified4}, cycles={arithProof4.numCycles}"

  let errReport4 ← unwrap! "Lurk.VM.proveWithRC 4 div-by-zero"
    (Lurk.VM.proveWithRC 4 pp4 errExpr 100)
  let errProof4 := errReport4.proof
  expect failed "LurkNovaIVC/rc4-error-div-by-zero"
    (errProof4.verify pp4 && verifyErrorClaim pp4 errProof4 errExpr &&
     (verifyErrorClaimChecked pp4 errProof4 errExpr).isOk &&
     errProof4.zOut == PtrState.errorState.toVec)

  expect failed "LurkNovaIVC/rc4-neg-wrong-numCycles-rejected"
    (!Lurk.VM.verify pp4 arithProof4.snark (arithProof4.numCycles + 1) arithProof4.z0 arithProof4.zOut)

  -- 8. AUD-26 Nova IVC regression tests: adversarial Store commitment payloads fail to prove
  -- (directly exercising `RecursiveSNARK.init` / `step` with raw adversarial `Store`s).
  let checkNovaAdversarialFails := fun (name : String) (expr : Expr) (advStore : Store) (steps : Nat) => do
    let (z0, store0) := advStore.internState (State.init expr)
    let proved := Id.run do
      let mut snark ← match Nova.RecursiveSNARK.init pp z0 store0 with
        | .ok s => pure s
        | .error _ => return false
      for _ in [1:steps] do
        match Nova.RecursiveSNARK.step pp snark store0 with
        | .ok s => snark := s
        | .error _ => return false
      return (snark.verify pp steps z0).isOk
    expect failed s!"LurkNovaIVC/aud26-{name}-rejected" (!proved)

  let var0Ptr : Ptr VestaFp := ⟨Tag.var, 0⟩
  let (cVar0Ptr, stVar0) := Store.empty.internComm 0 var0Ptr
  let cVar0 : Val := .comm cVar0Ptr.hash
  checkNovaAdversarialFails "binding-break"
    (.let_ (.val (numV 123)) (.binop .numEq (.unop .open_ (.val cVar0)) (.var 0))) stVar0 8
  checkNovaAdversarialFails "false-statement"
    (.let_ (.val (numV 1))
      (.binop .eq (.unop .open_ (.val cVar0))
        (.let_ (.val (numV 2)) (.unop .open_ (.val cVar0))))) stVar0 12
  let (pMulExpr, stMul0) := Store.empty.internExpr (.binop .mul (.var 0) (.var 0))
  let (cMulPtr, stMul) := stMul0.internComm 0 pMulExpr
  checkNovaAdversarialFails "code-injection"
    (.let_ (.val (numV 12)) (.unop .open_ (.val (.comm cMulPtr.hash)))) stMul 8
  let (pBadCons, stBadCons0) := Store.empty.internPair Tag.cons ⟨Tag.var, VestaFp.ofNat 1⟩ nilPtr
  let (cBadConsPtr, stBadCons) := stBadCons0.internComm 0 pBadCons
  checkNovaAdversarialFails "through-car"
    (.let_ (.val (numV 999))
      (.let_ (.unop .open_ (.val (.comm cBadConsPtr.hash))) (.unop .car (.var 0)))) stBadCons 10
  let (cBadU64Ptr, stBadU64) := Store.empty.internComm 0 ⟨Tag.u64, VestaFp.ofNat (2 ^ 64 + 5)⟩
  checkNovaAdversarialFails "non-canonical-u64"
    (.binop .ge (.unop .open_ (.val (.comm cBadU64Ptr.hash))) (.val (.u64 6))) stBadU64 8
  let (cBadNilPtr, stBadNil) := Store.empty.internComm 0 ⟨Tag.nil, 1⟩
  checkNovaAdversarialFails "non-canonical-nil"
    (.if_ (.unop .open_ (.val (.comm cBadNilPtr.hash))) (.val (numV 1)) (.val (numV 2))) stBadNil 8

  -- 7. AUD-32: `prove` / `proveWithRC` reject ill-formed expressions and >93-byte symbols
  let sym94 := String.ofList (List.replicate 94 'a')
  let sym200 := String.ofList (List.replicate 200 'a')
  let checkProveRejected (name : String) (e : Expr) (initComms : CommMap := {}) : IO Unit := do
    match Lurk.VM.prove pp e 10 initComms with
    | .error _ => expect failed s!"LurkNovaIVC/aud32-{name}" true
    | .ok _ =>
      IO.println s!"  [aud32/{name}] unexpected prove success"
      expect failed s!"LurkNovaIVC/aud32-{name}" false
  checkProveRejected "var-pasta-q-rejected" (.var Pasta.q)
  checkProveRejected "sym-nil-rejected" (.val (.sym "nil"))
  checkProveRejected "sym-94-bytes-rejected" (.val (.sym sym94))
  checkProveRejected "sym-200-bytes-rejected" (.val (.sym sym200))
  let badCommsWF : CommMap := ({} : CommMap).insert 0 (0, .sym "nil")
  let badCommsLong : CommMap := ({} : CommMap).insert 0 (0, .sym sym94)
  checkProveRejected "initComms-ill-formed-rejected" (.val (numV 1)) badCommsWF
  checkProveRejected "initComms-long-sym-rejected" (.val (numV 1)) badCommsLong

  -- 9. AUD-29: Fuel exhaustion rejection & claim-bound verifiers (`verifyClaim*`, `verifyErrorClaim*`)
  let ifExpr ← unwrap! "parseAndElaborate aud29-if"
    (parseAndElaborate "(if (= (+ 1 2) 4) 111 222)")
  let addExpr ← unwrap! "parseAndElaborate aud29-add"
    (parseAndElaborate "(+ 1 2)")
  expect failed "LurkNovaIVC/aud29-prove-fuel4-incomplete"
    (match Lurk.VM.prove pp ifExpr 4 with
     | .error msg => msg.startsWith "INCOMPLETE (fuel exhausted)"
     | .ok _ => false)
  expect failed "LurkNovaIVC/aud29-prove-fuel6-incomplete"
    (match Lurk.VM.prove pp ifExpr 6 with
     | .error msg => msg.startsWith "INCOMPLETE (fuel exhausted)"
     | .ok _ => false)
  expect failed "LurkNovaIVC/aud29-prove-add-fuel2-incomplete"
    (match Lurk.VM.prove pp addExpr 2 with
     | .error msg => msg.startsWith "INCOMPLETE (fuel exhausted)"
     | .ok _ => false)
  expect failed "LurkNovaIVC/aud29-proveWithRC4-fuel4-incomplete"
    (match Lurk.VM.proveWithRC 4 pp4 ifExpr 4 with
     | .error msg => msg.startsWith "INCOMPLETE (fuel exhausted)"
     | .ok _ => false)

  let ifReport ← unwrap! "Lurk.VM.prove aud29-if full" (Lurk.VM.prove pp ifExpr 20)
  expect failed "LurkNovaIVC/aud29-if-full-verifyClaim"
    (verifyClaim pp ifReport.proof ifExpr (numV 222) &&
     (verifyClaimChecked pp ifReport.proof ifExpr (numV 222)).isOk)

  -- Negative `verifyClaim` / `verifyClaimChecked` tests
  expect failed "LurkNovaIVC/aud29-verifyClaim-wrong-expr-rejected"
    (!verifyClaim pp arithProof addExpr (numV 37) &&
     !(verifyClaimChecked pp arithProof addExpr (numV 37)).isOk)
  expect failed "LurkNovaIVC/aud29-verifyClaim-wrong-val-rejected"
    (!verifyClaim pp arithProof arithExpr0 (numV 38) &&
     !(verifyClaimChecked pp arithProof arithExpr0 (numV 38)).isOk)
  expect failed "LurkNovaIVC/aud29-verifyClaim-wrong-numCycles-rejected"
    (!verifyClaim pp { arithProof with numCycles := arithProof.numCycles + 1 } arithExpr0 (numV 37) &&
     !(verifyClaimChecked pp { arithProof with numCycles := arithProof.numCycles + 1 } arithExpr0 (numV 37)).isOk)
  expect failed "LurkNovaIVC/aud29-verifyClaim-tampered-z0-rejected"
    (!verifyClaim pp { arithProof with z0 := tamperedZ0 } arithExpr0 (numV 37) &&
     !(verifyClaimChecked pp { arithProof with z0 := tamperedZ0 } arithExpr0 (numV 37)).isOk)
  expect failed "LurkNovaIVC/aud29-verifyClaim-tampered-zOut-rejected"
    (!verifyClaim pp { arithProof with zOut := tamperedZOut } arithExpr0 (numV 37) &&
     !(verifyClaimChecked pp { arithProof with zOut := tamperedZOut } arithExpr0 (numV 37)).isOk)
  expect failed "LurkNovaIVC/aud29-verifyClaim-rejects-error-proof"
    (!verifyClaim pp errProof errExpr .nil &&
     !(verifyClaimChecked pp errProof errExpr .nil).isOk)
  expect failed "LurkNovaIVC/aud29-verifyClaim-rejects-ill-formed-or-long-sym"
    (!verifyClaim pp arithProof (.var Pasta.q) (numV 37) &&
     !verifyClaim pp arithProof arithExpr0 (.sym "nil") &&
     !verifyClaim pp arithProof arithExpr0 (.sym sym94) &&
     !(verifyClaimChecked pp arithProof arithExpr0 (.sym sym94)).isOk)

  -- Negative `verifyErrorClaim` / `verifyErrorClaimChecked` tests
  expect failed "LurkNovaIVC/aud29-verifyErrorClaim-rejects-terminal-proof"
    (!verifyErrorClaim pp arithProof arithExpr0 &&
     !(verifyErrorClaimChecked pp arithProof arithExpr0).isOk)
  expect failed "LurkNovaIVC/aud29-verifyErrorClaim-wrong-expr-rejected"
    (!verifyErrorClaim pp errProof arithExpr0 &&
     !(verifyErrorClaimChecked pp errProof arithExpr0).isOk)
  expect failed "LurkNovaIVC/aud29-verifyErrorClaim-wrong-numCycles-rejected"
    (!verifyErrorClaim pp { errProof with numCycles := errProof.numCycles + 1 } errExpr &&
     !(verifyErrorClaimChecked pp { errProof with numCycles := errProof.numCycles + 1 } errExpr).isOk)
  expect failed "LurkNovaIVC/aud29-verifyErrorClaim-rejects-ill-formed-expr"
    (!verifyErrorClaim pp errProof (.var Pasta.q) &&
     !verifyErrorClaim pp errProof (.val (.sym sym94)) &&
     !(verifyErrorClaimChecked pp errProof (.val (.sym sym94))).isOk)

  -- Genuine verifying 2-cycle partial-run SNARK for `(+ 1 2)` (intermediate cont.tag = binop2Cont)
  -- passes low-level `LurkProof.verify`, but MUST be rejected by `verifyClaim` and `verifyErrorClaim`.
  let (addZ0, addStore0) := Store.empty.internState (State.init addExpr)
  let (pAdd1, addStore1) ← unwrap! "aud29 partial step 1" (ptrStep addStore0 (PtrState.ofVec addZ0))
  let (pAdd2, addStore2) ← unwrap! "aud29 partial step 2" (ptrStep addStore1 pAdd1)
  let snarkAdd1 ← unwrap! "aud29 partial init" (Nova.RecursiveSNARK.init pp addZ0 addStore2)
  let snarkAdd2 ← unwrap! "aud29 partial step" (Nova.RecursiveSNARK.step pp snarkAdd1 addStore2)
  let partialProof : LurkProof := {
    snark := snarkAdd2
    z0 := addZ0
    zOut := snarkAdd2.zi
    numCycles := 2
  }
  expect failed "LurkNovaIVC/aud29-non-terminal-snark-rejected-by-verifyClaim"
    (partialProof.verify pp &&
     partialProof.zOut == pAdd2.toVec &&
     partialProof.zOut[4] == Tag.binop2Cont &&
     !verifyClaim pp partialProof addExpr (numV 2) &&
     !verifyClaim pp partialProof addExpr (numV 3) &&
     !(verifyClaimChecked pp partialProof addExpr (numV 2)).isOk &&
     !verifyErrorClaim pp partialProof addExpr &&
     !(verifyErrorClaimChecked pp partialProof addExpr).isOk)

  let numFailed ← failed.get
  IO.println s!"Tests.LurkNovaIVC: {if numFailed == 0 then "ALL PASSED" else s!"{numFailed} FAILED"}"
  return numFailed

end Tests.LurkNovaIVC
