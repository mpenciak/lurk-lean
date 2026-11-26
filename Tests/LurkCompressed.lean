module

public import Lurk.VM.StepCircuit
public import Lurk.Lang.Parser

/-!
# End-to-End Lurk `CompressedSNARK` Tests (`Tests.LurkCompressed`)

Exercises the complete Lurk ZK `CompressedSNARK` pipeline (`D79`, `D80`, `D83`):
- Pure (`proveCompressed`, `proveCompressedWithRC`) and randomized OS-entropy (`proveCompressedIO`,
  `proveCompressedWithRCIO`) compressed proving at `rc = 1` and `rc = 3`,
- Functional & hiding commitments (`(open (hide 12345 42))`,
  `((open (hide 77 (lambda (x) (* x x)))) 9)`), verifying independent proofs are distinct and
  witness-free,
- Deterministic `State.errorState` claim (`(/ 5 0)`) and fuel-exhaustion fail-closed errors,
- Non-malleable `LurkCompressedProof.toBytes` / `ofBytes` wire round-trip and negative wire checks
  (bad magic, short input, truncated payload, trailing bytes, oversized `snarkLen`, non-canonical
  `z0`/`zOut`, tampered `z0`/`zOut`/`numCycles`),
- Negative claim rejections (wrong `Val`, wrong `Expr`, ill-formed/long-sym `Expr`/`Val`,
  terminal vs. error cross-rejection, tampered `snark`, and undersized non-compression
  `PublicParams`).
-/

public section

namespace Tests.LurkCompressed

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

private def numV (n : Nat) : Val :=
  .num (VestaFp.ofNat n)

private def setUInt32LE (bytes : ByteArray) (pos : Nat) (v : UInt32) : ByteArray :=
  let b0 := UInt8.ofNat (v.toNat &&& 0xff)
  let b1 := UInt8.ofNat ((v.toNat >>> 8) &&& 0xff)
  let b2 := UInt8.ofNat ((v.toNat >>> 16) &&& 0xff)
  let b3 := UInt8.ofNat ((v.toNat >>> 24) &&& 0xff)
  (((bytes.set! pos b0).set! (pos + 1) b1).set! (pos + 2) b2).set! (pos + 3) b3

/-- Execute the end-to-end Lurk `CompressedSNARK` test suite. Returns failure count. -/
def run : IO Nat := do
  let failed ← IO.mkRef 0
  IO.println "\n--- Lurk CompressedSNARK (ZK Spartan + IPA) End-to-End Tests ---"

  -- 1. Setup `rc = 1` and `rc = 3` compression-capable PublicParams
  let t0 ← IO.monoMsNow
  let pp1 ← unwrap! "Lurk.VM.setup" Lurk.VM.setup
  let t1 ← IO.monoMsNow
  expect failed "LurkCompressed/pp1-isValidForCompression" pp1.isValidForCompression
  IO.println s!"  [timing] setup rc=1: {t1 - t0} ms \
    (Primary K={pp1.shapePrimary.ipaKeySize}, Secondary K={pp1.shapeSecondary.ipaKeySize})"

  let pp3 ← unwrap! "Lurk.VM.setupWithRC 3" (Lurk.VM.setupWithRC 3)
  expect failed "LurkCompressed/pp3-isValidForCompression" pp3.isValidForCompression

  -- 2. Pure deterministic compressed proof at `rc = 1`
  let arithExpr ← unwrap! "parse arith" (parseAndElaborate "((lambda (x) (+ (* x x) 1)) 6)")
  let tP0 ← IO.monoMsNow
  let arithRepPure ← unwrap! "proveCompressed arith" (proveCompressed pp1 arithExpr 200)
  let tP1 ← IO.monoMsNow
  let arithWire := arithRepPure.proof.toBytes
  let tV0 ← IO.monoMsNow
  let arithClaimOk := verifyCompressedClaim pp1 arithRepPure.proof arithExpr (numV 37)
  let arithCheckedOk := (verifyCompressedClaimChecked pp1 arithRepPure.proof arithExpr (numV 37)).isOk
  let tV1 ← IO.monoMsNow
  IO.println s!"  [timing] rc=1 pure arith: {arithRepPure.numSteps} steps, \
    prove+compress {tP1 - tP0} ms, verify {tV1 - tV0} ms, wire {arithWire.size} B"
  expect failed "LurkCompressed/rc1-pure-arith"
    (arithRepPure.completed && arithRepPure.rc == 1 &&
     arithRepPure.proof.verify pp1 && arithClaimOk && arithCheckedOk &&
     arithWire.size < 16384)

  -- 3. Multi-frame `rc = 3` pure and randomized IO compressed proofs
  let letrecExpr ← unwrap! "parse letrec"
    (parseAndElaborate "(letrec ((f (lambda (n) (if (= n 0) 10 (+ n (f (- n 1))))))) (f 1))")
  let letrecPure ← unwrap! "proveCompressedWithRC 3 letrec"
    (proveCompressedWithRC 3 pp3 letrecExpr 200)
  expect failed "LurkCompressed/rc3-pure-letrec"
    (letrecPure.rc == 3 && letrecPure.proof.verify pp3 &&
     verifyCompressedClaim pp3 letrecPure.proof letrecExpr (numV 11) &&
     (verifyCompressedClaimChecked pp3 letrecPure.proof letrecExpr (numV 11)).isOk)

  let letrecIO ← unwrap! "proveCompressedWithRCIO 3 letrec"
    (← proveCompressedWithRCIO 3 pp3 letrecExpr 200)
  expect failed "LurkCompressed/rc3-IO-letrec"
    (letrecIO.rc == 3 && letrecIO.proof.verify pp3 &&
     verifyCompressedClaim pp3 letrecIO.proof letrecExpr (numV 11) &&
     (verifyCompressedClaimChecked pp3 letrecIO.proof letrecExpr (numV 11)).isOk)

  -- 4. Functional & hiding commitments: `(open (hide 12345 42))` and
  --    `((open (hide 77 (lambda (x) (* x x)))) 9)`, plus witness-free / per-run independence
  let hideExpr ← unwrap! "parse hide" (parseAndElaborate "(open (hide 12345 42))")
  let hideRepA ← unwrap! "proveCompressedIO hide A" (← proveCompressedIO pp1 hideExpr 200)
  let hideRepB ← unwrap! "proveCompressedIO hide B" (← proveCompressedIO pp1 hideExpr 200)
  expect failed "LurkCompressed/rc1-IO-hide-open"
    (hideRepA.proof.verify pp1 && hideRepB.proof.verify pp1 &&
     verifyCompressedClaim pp1 hideRepA.proof hideExpr (numV 42) &&
     (verifyCompressedClaimChecked pp1 hideRepA.proof hideExpr (numV 42)).isOk &&
     verifyCompressedClaim pp1 hideRepB.proof hideExpr (numV 42) &&
     (verifyCompressedClaimChecked pp1 hideRepB.proof hideExpr (numV 42)).isOk)

  expect failed "LurkCompressed/hide-distinct-randomized-proofs"
    (hideRepA.proof.snark != hideRepB.proof.snark &&
     hideRepA.proof.snark.rU1 != hideRepB.proof.snark.rU1 &&
     hideRepA.proof.snark.zkFoldPrimary.U2 != hideRepB.proof.snark.zkFoldPrimary.U2 &&
     hideRepA.proof.snark.zkFoldSecondary.U2 != hideRepB.proof.snark.zkFoldSecondary.U2)

  let funcHideExpr ← unwrap! "parse func-hide"
    (parseAndElaborate "((open (hide 77 (lambda (x) (* x x)))) 9)")
  let funcHideRep ← unwrap! "proveCompressedIO func-hide"
    (← proveCompressedIO pp1 funcHideExpr 200)
  expect failed "LurkCompressed/rc1-IO-functional-hide"
    (funcHideRep.proof.verify pp1 &&
     verifyCompressedClaim pp1 funcHideRep.proof funcHideExpr (numV 81) &&
     (verifyCompressedClaimChecked pp1 funcHideRep.proof funcHideExpr (numV 81)).isOk)

  -- Also exercise compressProofIO directly from a blinded trace
  let traceArith ← unwrap! "prepareTrace arith" (prepareTrace 1 arithExpr 200)
  let traceCompRep ← unwrap! "proveTraceCompressedIO" (← proveTraceCompressedIO pp1 traceArith)
  expect failed "LurkCompressed/proveTraceCompressedIO"
    (traceCompRep.proof.verify pp1 &&
     verifyCompressedClaim pp1 traceCompRep.proof arithExpr (numV 37) &&
     (verifyCompressedClaimChecked pp1 traceCompRep.proof arithExpr (numV 37)).isOk)

  -- 5. Deterministic State.errorState claim (`(/ 5 0)`) and fuel-exhaustion rejection
  let errExpr ← unwrap! "parse div-by-zero" (parseAndElaborate "(/ 5 0)")
  let errRep ← unwrap! "proveCompressedIO div-by-zero" (← proveCompressedIO pp1 errExpr 100)
  expect failed "LurkCompressed/error-div-by-zero"
    (errRep.proof.verify pp1 &&
     verifyCompressedErrorClaim pp1 errRep.proof errExpr &&
     (verifyCompressedErrorClaimChecked pp1 errRep.proof errExpr).isOk &&
     errRep.proof.zOut == PtrState.errorState.toVec)

  let fuelFail ← proveCompressedIO pp1 arithExpr 2
  expect failed "LurkCompressed/fuel-exhausted-rejected"
    (match fuelFail with
     | .error msg => msg.startsWith "INCOMPLETE (fuel exhausted)"
     | .ok _ => false)

  -- 6. Binary `LurkCompressedProof.toBytes` / `ofBytes` round-trip and malleability rejections
  let pGood := hideRepA.proof
  let pBytes := pGood.toBytes
  let decodedGood ← unwrap! "LurkCompressedProof.ofBytes" (LurkCompressedProof.ofBytes pBytes)
  expect failed "LurkCompressed/wire-roundtrip"
    (decodedGood == pGood &&
     (verifyCompressedClaimChecked pp1 decodedGood hideExpr (numV 42)).isOk)

  -- Short buffer (< 404 bytes)
  expect failed "LurkCompressed/wire-reject-short"
    (!(LurkCompressedProof.ofBytes (pBytes.extract 0 403)).isOk)

  -- Bad magic
  let badMagic := pBytes.set! 0 (pBytes.get! 0 ^^^ 0x01)
  expect failed "LurkCompressed/wire-reject-bad-magic"
    (!(LurkCompressedProof.ofBytes badMagic).isOk)

  -- Truncated inner SNARK payload
  let truncPayload := pBytes.extract 0 (pBytes.size - 1)
  expect failed "LurkCompressed/wire-reject-truncated"
    (!(LurkCompressedProof.ofBytes truncPayload).isOk)

  -- Trailing byte
  let trailingByte := pBytes.push 0x00
  expect failed "LurkCompressed/wire-reject-trailing"
    (!(LurkCompressedProof.ofBytes trailingByte).isOk)

  -- Oversized snarkLen header (> maxSnarkBytes)
  let badSnarkLen := setUInt32LE pBytes 400 (UInt32.ofNat (5 * 1024 * 1024))
  expect failed "LurkCompressed/wire-reject-oversized-snarkLen"
    (!(LurkCompressedProof.ofBytes badSnarkLen).isOk)

  -- Non-canonical z0[0] (>= Pasta.q, 0xfff... at byte 16..47)
  let mut nonCanonZ0 := pBytes
  for i in [16:48] do
    nonCanonZ0 := nonCanonZ0.set! i 0xff
  expect failed "LurkCompressed/wire-reject-noncanonical-z0"
    (!(LurkCompressedProof.ofBytes nonCanonZ0).isOk)

  -- Non-canonical zOut[0] (>= Pasta.q, 0xfff... at byte 208..239)
  let mut nonCanonZOut := pBytes
  for i in [208:240] do
    nonCanonZOut := nonCanonZOut.set! i 0xff
  expect failed "LurkCompressed/wire-reject-noncanonical-zOut"
    (!(LurkCompressedProof.ofBytes nonCanonZOut).isOk)

  -- Tampered valid z0 / zOut / numCycles on the wire: decoded, then rejected by verify/claim
  let tamperedWireZ0 := pBytes.set! 16 (pBytes.get! 16 ^^^ 0x01)
  let decTamperedZ0 ← unwrap! "ofBytes tamperedZ0" (LurkCompressedProof.ofBytes tamperedWireZ0)
  expect failed "LurkCompressed/wire-tampered-z0-rejected-by-verify"
    (!decTamperedZ0.verify pp1 &&
     !verifyCompressedClaim pp1 decTamperedZ0 hideExpr (numV 42) &&
     !(verifyCompressedClaimChecked pp1 decTamperedZ0 hideExpr (numV 42)).isOk)

  let tamperedWireZOut := pBytes.set! 208 (pBytes.get! 208 ^^^ 0x01)
  let decTamperedZOut ← unwrap! "ofBytes tamperedZOut" (LurkCompressedProof.ofBytes tamperedWireZOut)
  expect failed "LurkCompressed/wire-tampered-zOut-rejected-by-verify"
    (!decTamperedZOut.verify pp1 &&
     !verifyCompressedClaim pp1 decTamperedZOut hideExpr (numV 42) &&
     !(verifyCompressedClaimChecked pp1 decTamperedZOut hideExpr (numV 42)).isOk)

  let tamperedWireCycles := pBytes.set! 8 (pBytes.get! 8 + 1)
  let decTamperedCycles ← unwrap! "ofBytes tamperedCycles" (LurkCompressedProof.ofBytes tamperedWireCycles)
  expect failed "LurkCompressed/wire-tampered-numCycles-rejected-by-verify"
    (!decTamperedCycles.verify pp1 &&
     !verifyCompressedClaim pp1 decTamperedCycles hideExpr (numV 42) &&
     !(verifyCompressedClaimChecked pp1 decTamperedCycles hideExpr (numV 42)).isOk)

  -- 7. Negative claim rejections
  let sym94 := String.ofList (List.replicate 94 'a')
  let pArith := arithRepPure.proof

  -- Wrong expected Val / Expr
  expect failed "LurkCompressed/neg-wrong-val-rejected"
    (!verifyCompressedClaim pp1 pArith arithExpr (numV 38) &&
     !(verifyCompressedClaimChecked pp1 pArith arithExpr (numV 38)).isOk)
  expect failed "LurkCompressed/neg-wrong-expr-rejected"
    (!verifyCompressedClaim pp1 pArith hideExpr (numV 37) &&
     !(verifyCompressedClaimChecked pp1 pArith hideExpr (numV 37)).isOk)

  -- Ill-formed / long-sym Expr / Val
  expect failed "LurkCompressed/neg-ill-formed-or-long-sym-rejected"
    (!verifyCompressedClaim pp1 pArith (.var Pasta.q) (numV 37) &&
     !verifyCompressedClaim pp1 pArith arithExpr (.sym "nil") &&
     !verifyCompressedClaim pp1 pArith arithExpr (.sym sym94) &&
     !(verifyCompressedClaimChecked pp1 pArith arithExpr (.sym sym94)).isOk &&
     !verifyCompressedErrorClaim pp1 errRep.proof (.var Pasta.q) &&
     !verifyCompressedErrorClaim pp1 errRep.proof (.val (.sym sym94)) &&
     !(verifyCompressedErrorClaimChecked pp1 errRep.proof (.val (.sym sym94))).isOk)

  -- Cross-rejection: error proof vs value claim, terminal proof vs error claim
  expect failed "LurkCompressed/neg-terminal-error-cross-rejected"
    (!verifyCompressedClaim pp1 errRep.proof errExpr .nil &&
     !(verifyCompressedClaimChecked pp1 errRep.proof errExpr .nil).isOk &&
     !verifyCompressedErrorClaim pp1 pArith arithExpr &&
     !(verifyCompressedErrorClaimChecked pp1 pArith arithExpr).isOk)

  -- Tampered inner SNARK scalar/transcript field
  let tamperedSnark := { pArith with snark := { pArith.snark with ri1 := pArith.snark.ri1 + 1 } }
  expect failed "LurkCompressed/neg-tampered-snark-rejected"
    (!tamperedSnark.verify pp1 &&
     !verifyCompressedClaim pp1 tamperedSnark arithExpr (numV 37) &&
     !(verifyCompressedClaimChecked pp1 tamperedSnark arithExpr (numV 37)).isOk)

  -- Non-compression PublicParams (`minGenerators ≤ gens.size < ipaKeySize`):
  -- `isValid = true`, `isValidForCompression = false`, rejected by `verifyCompressedClaimChecked`
  -- and `compressProof`.
  let shortCkP := pp1.ckPrimary.withGens
    (pp1.ckPrimary.gens.extract 0 pp1.shapePrimary.minGenerators)
  let shortPP ← unwrap! "fromComponents shortCkP"
    (Nova.PublicParams.fromComponents pp1.compiledPrimary pp1.compiledSecondary pp1.compiledStep
      pp1.stepOutWires shortCkP pp1.ckSecondary)
  let traceShort ← unwrap! "prepareTrace short" (prepareTrace 1 arithExpr 200)
  let ivcShort ← unwrap! "proveTrace short" (proveTrace shortPP traceShort)
  expect failed "LurkCompressed/neg-non-compression-pp-rejected"
    (shortPP.isValid &&
     !shortPP.isValidForCompression &&
     !(compressProof shortPP ivcShort.proof).isOk &&
     !(verifyCompressedClaimChecked shortPP pArith arithExpr (numV 37)).isOk &&
     !(verifyCompressedErrorClaimChecked shortPP errRep.proof errExpr).isOk)

  -- 8. AUD-41 regression: `compressProofIO` rejects unblinded `LurkProof` inputs (e.g. from `Lurk.VM.prove`)
  let unblindedLurk ← unwrap! "prove unblinded arith" (Lurk.VM.prove pp1 arithExpr 200)
  let unblindedCompRes ← compressProofIO pp1 unblindedLurk.proof
  let rngBlind ← Nova.SeededRNG.fromOS
  let (scheds, _) := sampleBlindingScheduleArray rngBlind traceArith.ckpts.size
  let blindedLurk ← unwrap! "proveTraceWithBlinding arith"
    (proveTraceWithBlinding pp1 traceArith (fun c => scheds.getD c Nova.BlindingSchedule.zero))
  let bp := blindedLurk.proof
  let zeroRi1Res ← compressProofIO pp1 { bp with snark := { bp.snark with ri1 := 0 } }
  let zeroRi2Res ← compressProofIO pp1 { bp with snark := { bp.snark with ri2 := 0 } }
  let zeroRW1Res ← compressProofIO pp1
    { bp with snark := { bp.snark with rW1 := { bp.snark.rW1 with rW := 0 } } }
  let zeroLW2Res ← compressProofIO pp1
    { bp with snark := { bp.snark with l_w2 := { bp.snark.l_w2 with rW := 0 } } }
  let goodCompIO ← unwrap! "compressProofIO blinded arith" (← compressProofIO pp1 bp)
  expect failed "LurkCompressed/aud41-compressProofIO-rejects-unblinded-accepts-blinded"
    (!unblindedCompRes.isOk &&
     !zeroRi1Res.isOk && !zeroRi2Res.isOk && !zeroRW1Res.isOk && !zeroLW2Res.isOk &&
     (verifyCompressedClaimChecked pp1 goodCompIO arithExpr (numV 37)).isOk)

  -- 9. AUD-42 regression: `numCycles >= UInt64.size` rejected by compressProof/IO and all verifiers
  let pHuge := { pArith with numCycles := UInt64.size }
  let pHugeShift := { pArith with numCycles := UInt64.size + pArith.numCycles }
  let errHuge := { errRep.proof with numCycles := UInt64.size }
  let lurkHuge : LurkProof := {
    bp with
    numCycles := UInt64.size
    snark := { bp.snark with i := UInt64.size }
  }
  let compIOHugeRes ← compressProofIO pp1 lurkHuge
  expect failed "LurkCompressed/aud42-rejects-numCycles-ge-UInt64-size"
    (!pHuge.verify pp1 && !pHugeShift.verify pp1 &&
     !verifyCompressedClaim pp1 pHuge arithExpr (numV 37) &&
     !verifyCompressedClaim pp1 pHugeShift arithExpr (numV 37) &&
     !(verifyCompressedClaimChecked pp1 pHuge arithExpr (numV 37)).isOk &&
     !(verifyCompressedClaimChecked pp1 pHugeShift arithExpr (numV 37)).isOk &&
     !verifyCompressedErrorClaim pp1 errHuge errExpr &&
     !(verifyCompressedErrorClaimChecked pp1 errHuge errExpr).isOk &&
     !(compressProof pp1 lurkHuge).isOk &&
     !compIOHugeRes.isOk)

  let numFailed ← failed.get
  IO.println s!"Tests.LurkCompressed: {if numFailed == 0 then "ALL PASSED" else s!"{numFailed} FAILED"}"
  return numFailed

end Tests.LurkCompressed
