module

public import Lurk.VM.StepCircuit
public import Lurk.Lang.Parser
public import Lurk.Circuit.Check

/-!
# Lurk VM + Nova `RecursiveSNARK` & `CompressedSNARK` End-to-End Benchmarks (`Tests.LurkBench`)

High-water-mark benchmark suite for the Lean Lurk 2.0 VM and Pallas/Vesta Nova `RecursiveSNARK` +
`CompressedSNARK` stack, designed for direct comparison against upstream Rust `lurk-beta` (see
`docs/benchmarks.md` and `bench/lurk_beta_compare.rs`):

- **Circuit size breakdown (Lurk / Nova / Both)**:
  - Lurk CEK step circuit alone (`lurkStepCircuit`, 1 step/cycle) plus per-scope breakdown
    (`stepOp1`, `stepOp2`, `stepValCont`, `stepVarLookup`, `stepCompoundExpr`).
  - Primary Nova folding overhead (`Primary - Lurk step`).
  - Primary total (`Lurk + Primary Nova`), Secondary total (`Secondary Nova`), and Combined per
    Nova IVC cycle (`Primary + Secondary`), including `ipaKeySize` and `0 blowupWarnings` assertion.
- **Setup breakdown**:
  - Augmented + step circuit compilation, parallel `ipaKeySize` Pedersen generator derivation
    (Pallas + Vesta), and parallel dual-shape `ppDigest`.
- **Representative upstream-aligned workloads**:
  1. `fib-3` — iterative Fibonacci (verbatim from `lurk-beta/benches/synthesis.rs`) → `2`
  2. `go-base-10-1` — nested `letrec` accumulator loop (verbatim from `lurk-beta/benches/end2end.rs`) → `24`
  3. `func-comm` — functional commitment `commit`/`open` + call (from `lurk-beta/demo/functional-commitment.lurk`) → `122`
  4. `minroot-vdf-1` — MinRoot VDF inverse round over quoted lists (from `lurk-beta/demo/vdf.lurk`) → `454`
  5. `sha256-mix-1` — pure-Lurk `U64` 32-bit `rotr7`/`rotr18` + modular addition mixing round with
     SHA-256 constants (exercises `U64` `+`, `*`, `/`, `%`, `<`, `=` gadgets) → `4244615742u64`

Each benchmark reports step/cycle count, native pointer-VM eval time, Nova IVC base/recursive
cycle timings (using independent OS-sampled per-cycle `BlindingSchedule`s), constant-time IVC
verify time, and `CompressedSNARK` (`compressProofIO`, `LurkCompressedProof.toBytes`/`ofBytes` size
+ round-trip, and `verifyCompressedClaimChecked` verification time).
-/

public section

namespace Tests.LurkBench

open Lurk
open Lurk.Lang
open Lurk.VM
open Lurk.Nova

private def fmtFixed2 (num den : Nat) : String :=
  if den == 0 then "∞"
  else
    let hundredths := (num * 100 + den / 2) / den
    let frac := hundredths % 100
    let fracStr := if frac < 10 then s!"0{frac}" else s!"{frac}"
    s!"{hundredths / 100}.{fracStr}"

private def fmtMs (nanos : Nat) : String :=
  fmtFixed2 nanos 1_000_000

private def timeRun {α : Type} (run : Unit → α) : IO (Nat × α) := do
  let t0 ← IO.monoNanosNow
  let r := run ()
  let t1 ← IO.monoNanosNow
  pure (t1 - t0, r)

private def unwrap! {α : Type} (label : String) (res : Except String α) : IO α :=
  match res with
  | .ok a => pure a
  | .error e => throw (IO.userError s!"{label} failed: {e}")

private def blindingForStep (k : Nat) : BlindingSchedule where
  rW1 := VestaFp.ofNat (0x10001 + k * 97)
  rT1 := VestaFp.ofNat (0x20003 + k * 131)
  rW2 := PallasFp.ofNat (0x30007 + k * 193)
  rT2 := PallasFp.ofNat (0x40009 + k * 257)
  rNext1 := VestaFp.ofNat (0x5000b + k * 311)
  rNext2 := PallasFp.ofNat (0x6000d + k * 373)

private structure BenchCase where
  name : String
  origin : String
  src : String
  expected : Val
  fuel : Nat := 100_000

private def numV (n : Nat) : Val := .num (VestaFp.ofNat n)

private def benchCases : List BenchCase := [
  { name := "fib-3"
    origin := "lurk-beta/benches/synthesis.rs"
    src := "
(let ((fib (lambda (target)
              (letrec ((next (lambda (a b target)
                               (if (= 0 target)
                                   a
                                   (next b (+ a b) (- target 1))))))
                (next 0 1 target)))))
  (fib 3))
"
    expected := numV 2 },
  { name := "go-base-10-1"
    origin := "lurk-beta/benches/end2end.rs"
    src := "
(let ((foo (lambda (a b)
              (letrec ((aux (lambda (i a x)
                              (if (= i b)
                                  x
                                  (let ((x (+ x a))
                                        (a (+ a (* b 2))))
                                    (aux (+ i 1) a x))))))
                (let ((x (+ (* a b) 4)))
                  (aux 0 a x))))))
  (foo 10 1))
"
    expected := numV 24 },
  { name := "func-comm"
    origin := "lurk-beta/demo/functional-commitment.lurk"
    src := "
(let ((f (lambda (x) (+ (* 3 (* x x)) (+ (* 9 x) 2)))))
  ((open (commit f)) 5))
"
    expected := numV 122 },
  { name := "minroot-vdf-1"
    origin := "lurk-beta/demo/vdf.lurk (1 round)"
    src := "
(let ((fifth (lambda (n)
               (let ((n2 (* n n)))
                 (* (* n2 n2) n)))))
  (let ((inv-round (lambda (state)
                     (let ((x (car state))
                           (y (car (cdr state)))
                           (i (car (cdr (cdr state))))
                           (new-i (- i 1))
                           (new-x (- y new-i))
                           (new-y (- (fifth x) new-x)))
                       (cons new-x (cons new-y (cons new-i nil)))))))
    (letrec ((minroot-inv (lambda (state rounds)
                            (if (= rounds 0)
                                state
                                (minroot-inv (inv-round state) (- rounds 1))))))
      (car (minroot-inv '(123 456 3) 1)))))
"
    expected := numV 454 },
  { name := "sha256-mix-1"
    origin := "pure-Lurk U64 SHA-256-style mixing (1 round)"
    src := "
(let ((mod32 4294967296u64))
  (let ((add32 (lambda (a b) (% (+ a b) mod32)))
        (rotr7 (lambda (x) (+ (/ x 128u64) (* (% x 128u64) 33554432u64))))
        (rotr18 (lambda (x) (+ (/ x 262144u64) (* (% x 262144u64) 16384u64)))))
    (let ((mix-round (lambda (a b k)
                       (let ((s (add32 (rotr7 a) (rotr18 b))))
                         (add32 (add32 s k) (if (< a b) 1u64 0u64))))))
      (letrec ((loop (lambda (n a b)
                       (if (= n 0u64)
                           a
                           (loop (- n 1u64) (mix-round a b 1116352408u64) a)))))
        (loop 1u64 1779033703u64 3144134277u64)))))
"
    expected := .u64 4244615742 }
]

private structure BenchResult where
  name : String
  numSteps : Nat
  numCycles : Nat
  tEval : Nat
  tBase : Nat
  tRecAvg : Nat
  tRecMin : Nat
  tRecMax : Nat
  tProveTotal : Nat
  tVerify : Nat
  tCompress : Nat
  tCompVerify : Nat
  compSnarkBytes : Nat
  compLurkBytes : Nat
  checksum : UInt64

/-- Find a direct or nested child scope by name inside `ScopeNode`. -/
private partial def findScope? (target : String) (node : ScopeNode) : Option ScopeNode :=
  if node.name == target then some node
  else node.children.findSome? (findScope? target)

private def runOne (rc : Nat) (pp : Nova.PublicParams 6 Store) (bc : BenchCase) : IO BenchResult := do
  let expr ← unwrap! s!"parseAndElaborate {bc.name}" (parseAndElaborate bc.src)
  let (tEval, evalRes) ← timeRun fun _ => do
    let (z0, store0) := Store.empty.internState (Lang.State.init expr)
    let p0 := PtrState.ofVec z0
    let (pEnd, fullStore, numSteps, ckpts) ← ptrRunCheckpoints rc bc.fuel store0 p0
    pure (z0, pEnd, fullStore, numSteps, ckpts)
  let (z0, pEnd, fullStore, numSteps, ckpts) ← unwrap! s!"ptrRunCheckpoints {bc.name}" evalRes
  if numSteps == 0 || ckpts.isEmpty then
    throw (IO.userError s!"{bc.name}: took 0 steps")
  let numCycles := ckpts.size
  let zOut := pEnd.toVec

  -- Sample independent per-cycle BlindingSchedules from OS entropy (AUD-18 / E8d).
  let rng ← Nova.SeededRNG.fromOS
  let (schedules, _) := Lurk.VM.sampleBlindingScheduleArray rng numCycles
  let schedAt (idx : Nat) : Nova.BlindingSchedule := schedules.getD idx (blindingForStep idx)

  let (tBase, baseRes) ← timeRun fun _ =>
    RecursiveSNARK.init pp z0 fullStore (schedAt 0) (zNext? := ckpts[0]?)
  let mut snark ← unwrap! s!"base cycle {bc.name}" baseRes
  let mut recTotal : Nat := 0
  let mut recMin : Nat := 0
  let mut recMax : Nat := 0
  for k in [1:numCycles] do
    let prev := snark
    let (tk, stepRes) ← timeRun fun _ =>
      RecursiveSNARK.step pp prev fullStore (schedAt k) (zNext? := ckpts[k]?)
    snark ← unwrap! s!"cycle {k} {bc.name}" stepRes
    recTotal := recTotal + tk
    if k == 1 then
      recMin := tk
      recMax := tk
    else
      if tk < recMin then recMin := tk
      if tk > recMax then recMax := tk

  if snark.zi != zOut then
    throw (IO.userError s!"{bc.name} (rc={rc}): final Nova IVC state mismatch")
  let tProveTotal := tBase + recTotal
  let recCount := numCycles - 1
  let tRecAvg := if recCount == 0 then 0 else recTotal / recCount

  let (tVerify, verified) ← timeRun fun _ =>
    Lurk.VM.verify pp snark numCycles z0 zOut
  if !verified then
    throw (IO.userError s!"{bc.name} (rc={rc}): Nova IVC verification failed")
  if !Lurk.VM.verifyClaim pp { snark, z0, zOut, numCycles } expr bc.expected then
    throw (IO.userError s!"{bc.name} (rc={rc}): Nova IVC claim verification failed")

  -- CompressedSNARK proving, canonical serialization round-trip, and claim-bound verification
  let lurkProof : LurkProof := { snark, z0, zOut, numCycles }
  let tComp0 ← IO.monoNanosNow
  let compRes ← Lurk.VM.compressProofIO pp lurkProof
  let tComp1 ← IO.monoNanosNow
  let tCompress := tComp1 - tComp0
  let compProof ← unwrap! s!"compressProofIO {bc.name} (rc={rc})" compRes
  let compSnarkBytes := compProof.snark.toBytes.size
  let compWire := compProof.toBytes
  let compLurkBytes := compWire.size
  let compDecoded ← unwrap! s!"LurkCompressedProof.ofBytes {bc.name} (rc={rc})"
    (LurkCompressedProof.ofBytes compWire)
  if compDecoded != compProof then
    throw (IO.userError s!"{bc.name} (rc={rc}): LurkCompressedProof binary round-trip mismatch")
  let (tCompVerify, compVerRes) ← timeRun fun _ =>
    Lurk.VM.verifyCompressedClaimChecked pp compDecoded expr bc.expected
  unwrap! s!"verifyCompressedClaimChecked {bc.name} (rc={rc})" compVerRes

  let finalPtr := PtrState.ofVec zOut
  let isTerm := finalPtr.cont == terminalPtr && finalPtr.env == envEmptyPtr
  let reified := fullStore.reifyVal 256 finalPtr.ctrl
  if !isTerm || reified != some bc.expected then
    throw (IO.userError
      s!"{bc.name}: output mismatch (isTerm={isTerm}, got={repr reified}, expected={repr bc.expected})")

  let cs := zOut[0].val.l0 ^^^ zOut[1].val.l0 ^^^ snark.zi[1].val.l0 ^^^ compLurkBytes.toUInt64
  pure {
    name := bc.name
    numSteps
    numCycles
    tEval
    tBase
    tRecAvg
    tRecMin := recMin
    tRecMax := recMax
    tProveTotal
    tVerify
    tCompress
    tCompVerify
    compSnarkBytes
    compLurkBytes
    checksum := cs
  }

/-- Run the complete setup + circuit-size + end-to-end benchmark suite for a given reduction count `rc`. -/
private def runSuite (rc : Nat) : IO UInt64 := do
  let stepCirc : Nova.StepCircuitWithAdvice 6 Store :=
    if rc == 1 then lurkStepCircuit else lurkMultiStepCircuit rc
  IO.println s!"\n=== Lurk 2.0 VM + Nova RecursiveSNARK Benchmarks (Pallas/Vesta, rc = {rc} step(s)/cycle) ==="
  let mut checksum : UInt64 := 0

  -- 1. Setup breakdown (parallel compile, parallel Pedersen keygen, parallel dual-shape ppDigest)
  let (tCompile, compRes) ← timeRun fun _ => do
    let tPrim := Task.spawn fun _ => compileWithPubShape (In := Vec 2) (primaryAugmentedBody stepCirc)
    let tSec := Task.spawn fun _ => compileWithPubShape (In := Vec 2) secondaryAugmentedBody
    let stepCircuit := stepCirc.synthesize id (PubShape.pubWires (T := Vec 6) 0)
    let (stepOutWires, stepOps) := stepCircuit.build 0
    let compiledStep ← compileOps 6 stepOps
    let compiledPrimary ← tPrim.get
    let compiledSecondary ← tSec.get
    pure (compiledPrimary, compiledSecondary, compiledStep, stepOutWires)
  let (compiledPrimary, compiledSecondary, compiledStep, stepOutWires) ←
    unwrap! s!"compile Lurk + Nova circuits (rc={rc})" compRes
  if !compiledStep.blowupWarnings.isEmpty ||
     !compiledPrimary.blowupWarnings.isEmpty ||
     !compiledSecondary.blowupWarnings.isEmpty then
    throw (IO.userError s!"unexpected blowupWarnings in Lurk/Nova circuits (rc={rc})")

  let shapePrimary := R1CSShape.ofCompiled compiledPrimary
  let shapeSecondary := R1CSShape.ofCompiled compiledSecondary

  let (tKeygen, (ckPrimary, ckSecondary)) ← timeRun fun _ =>
    let ckPrimaryTask : Task Lurk.Pallas.GeneratorParams :=
      Task.spawn fun _ => Lurk.Pallas.GeneratorParams.generate shapePrimary.ipaKeySize
    let ckSecondary := Lurk.Vesta.GeneratorParams.generate shapeSecondary.ipaKeySize
    (ckPrimaryTask.get, ckSecondary)

  let (tDigest, ppRes) ← timeRun fun _ =>
    PublicParams.fromComponents compiledPrimary compiledSecondary compiledStep
      stepOutWires ckPrimary ckSecondary
  let pp ← unwrap! s!"assemble Lurk PublicParams (ppDigest, rc={rc})" ppRes

  let tSetupTotal := tCompile + tKeygen + tDigest
  checksum := checksum ^^^ pp.digest.primary.val.l0 ^^^ pp.digest.secondary.val.l0

  -- 2. Circuit size breakdown: Lurk / Nova / Both
  let lurkCons := compiledStep.shape.numConstraints
  let lurkAux := compiledStep.shape.numAux
  let lurkNnz := compiledStep.shape.nnz
  let primCons := shapePrimary.numCons
  let primAux := shapePrimary.numAux
  let primNnz := shapePrimary.r1cs.nnz
  let primNovaCons := primCons - lurkCons
  let primNovaAux := primAux - lurkAux
  let primNovaNnz := primNnz - lurkNnz
  let secCons := shapeSecondary.numCons
  let secAux := shapeSecondary.numAux
  let secNnz := shapeSecondary.r1cs.nnz
  let bothCons := primCons + secCons
  let bothAux := primAux + secAux
  let bothNnz := primNnz + secNnz

  IO.println "\n#### Circuit Sizes (Lurk / Nova / Both)"
  IO.println "| Component | Constraints | Aux Vars | Public | NNZ | Min Gens | IPA Key Size |"
  IO.println "| :--- | ---: | ---: | ---: | ---: | ---: | ---: |"
  IO.println s!"| Lurk step circuit (`rc = {rc}`) | {lurkCons} | {lurkAux} | {compiledStep.shape.numPub} | {lurkNnz} | — | — |"
  IO.println s!"| Primary Nova overhead (`Primary - Lurk`) | {primNovaCons} | {primNovaAux} | — | {primNovaNnz} | — | — |"
  IO.println s!"| **Primary total** (`Lurk + Primary Nova`, `VestaFp`) | **{primCons}** | **{primAux}** | {shapePrimary.numPub} | {primNnz} | {shapePrimary.minGenerators} Pallas | {shapePrimary.ipaKeySize} |"
  IO.println s!"| **Secondary total** (`Secondary Nova`, `PallasFp`) | **{secCons}** | **{secAux}** | {shapeSecondary.numPub} | {secNnz} | {shapeSecondary.minGenerators} Vesta | {shapeSecondary.ipaKeySize} |"
  IO.println s!"| **Combined per cycle** (`Primary + Secondary`) | **{bothCons}** | **{bothAux}** | {shapePrimary.numPub + shapeSecondary.numPub} | {bothNnz} | {shapePrimary.minGenerators + shapeSecondary.minGenerators} | {shapePrimary.ipaKeySize + shapeSecondary.ipaKeySize} |"

  if rc == 1 then
    IO.println "\n#### Lurk Step Circuit Per-Scope Breakdown (`lurkStepCircuit`)"
    IO.println "| Sub-gadget Scope | Constraints | % of Step | Aux Vars | NNZ |"
    IO.println "| :--- | ---: | ---: | ---: | ---: |"
    let topScopeNames := ["stepValCont", "stepVarLookup", "stepCompoundExpr"]
    let mut accountedCons : Nat := 0
    for sname in topScopeNames do
      match findScope? sname compiledStep.scopes with
      | some node =>
        let st := node.total
        accountedCons := accountedCons + st.constraints
        IO.println s!"| `{sname}` | {st.constraints} | {fmtFixed2 (st.constraints * 100) lurkCons}% | {st.allocs} | {st.nnz} |"
        if sname == "stepValCont" then
          for subName in ["stepOp1", "stepOp2"] do
            match findScope? subName node with
            | some sub =>
              let sst := sub.total
              IO.println s!"| &nbsp;&nbsp;↳ `{subName}` (inside `stepValCont`) | {sst.constraints} | {fmtFixed2 (sst.constraints * 100) lurkCons}% | {sst.allocs} | {sst.nnz} |"
            | none => pure ()
      | none => pure ()
    let dispatchCons := lurkCons - accountedCons
    IO.println s!"| top-level dispatch & mux (`lurkStepBody`) | {dispatchCons} | {fmtFixed2 (dispatchCons * 100) lurkCons}% | — | — |"

  IO.println s!"\n#### Setup Timing (`Lurk.VM.setupWithRC {rc}`)"
  IO.println "| Stage | Time (ms) |"
  IO.println "| :--- | ---: |"
  IO.println s!"| Setup: parallel compile Primary + Secondary + step | {fmtMs tCompile} |"
  IO.println s!"| Setup: parallel Pedersen keygen (Pallas + Vesta) | {fmtMs tKeygen} |"
  IO.println s!"| Setup: parallel dual-shape `ppDigest` | {fmtMs tDigest} |"
  IO.println s!"| **Setup total** | **{fmtMs tSetupTotal}** |"

  -- 3. End-to-end workloads
  IO.println s!"\n#### End-to-End Workloads (Blinded Pallas/Vesta Nova `RecursiveSNARK`, rc = {rc})"
  IO.println "| Benchmark | Steps | Cycles | Eval (ms) | Prove (ms) | Base (ms) | Rec Avg (ms) | Rec Min/Max (ms) | ms/Cycle | ms/Step | Verify (ms) |"
  IO.println "| :--- | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: |"

  let mut totalSteps : Nat := 0
  let mut totalCycles : Nat := 0
  let mut totalProveNs : Nat := 0
  let mut results : Array BenchResult := Array.emptyWithCapacity benchCases.length
  for bc in benchCases do
    let r ← runOne rc pp bc
    results := results.push r
    checksum := checksum ^^^ r.checksum
    totalSteps := totalSteps + r.numSteps
    totalCycles := totalCycles + r.numCycles
    totalProveNs := totalProveNs + r.tProveTotal
    let msPerCycle := r.tProveTotal / r.numCycles
    let msPerStep := r.tProveTotal / r.numSteps
    IO.println s!"| `{r.name}` | {r.numSteps} | {r.numCycles} | {fmtMs r.tEval} | {fmtMs r.tProveTotal} | {fmtMs r.tBase} | {fmtMs r.tRecAvg} | {fmtMs r.tRecMin} / {fmtMs r.tRecMax} | {fmtMs msPerCycle} | {fmtMs msPerStep} | {fmtMs r.tVerify} |"
    (← IO.getStdout).flush

  let avgNsPerCycle := if totalCycles == 0 then 0 else totalProveNs / totalCycles
  let avgNsPerStep := if totalSteps == 0 then 0 else totalProveNs / totalSteps
  let stepsPerSec := if totalProveNs == 0 then "∞" else fmtFixed2 (totalSteps * 1_000_000_000) totalProveNs
  IO.println s!"\nSummary (rc={rc}): {totalSteps} Lurk steps in {totalCycles} cycles proved in {fmtMs totalProveNs} ms \
    ({fmtMs avgNsPerCycle} ms/cycle, {fmtMs avgNsPerStep} ms/step, {stepsPerSec} steps/sec)"

  IO.println s!"\n#### CompressedSNARK Summary (`Spartan` + ZK-IPA, rc = {rc})"
  IO.println "| Benchmark | Cycles | Compress (ms) | Compressed Verify (ms) | Proof Size (B) | LurkEnvelope Size (B) |"
  IO.println "| :--- | ---: | ---: | ---: | ---: | ---: |"
  let mut totalCompNs : Nat := 0
  let mut totalCompVerNs : Nat := 0
  let mut totalSnarkBytes : Nat := 0
  let mut totalLurkBytes : Nat := 0
  for r in results do
    totalCompNs := totalCompNs + r.tCompress
    totalCompVerNs := totalCompVerNs + r.tCompVerify
    totalSnarkBytes := totalSnarkBytes + r.compSnarkBytes
    totalLurkBytes := totalLurkBytes + r.compLurkBytes
    IO.println s!"| `{r.name}` | {r.numCycles} | {fmtMs r.tCompress} | {fmtMs r.tCompVerify} | {r.compSnarkBytes} | {r.compLurkBytes} |"
  let nBench := results.size
  let avgCompNs := if nBench == 0 then 0 else totalCompNs / nBench
  let avgCompVerNs := if nBench == 0 then 0 else totalCompVerNs / nBench
  let avgSnarkBytes := if nBench == 0 then 0 else totalSnarkBytes / nBench
  let avgLurkBytes := if nBench == 0 then 0 else totalLurkBytes / nBench
  IO.println s!"| **Avg** | — | **{fmtMs avgCompNs}** | **{fmtMs avgCompVerNs}** | **{avgSnarkBytes}** | **{avgLurkBytes}** |"
  pure checksum

/-- Run the Lurk VM + Nova `RecursiveSNARK` benchmark suite for `rc = 1` and `rc = 10`. -/
def main : IO Unit := do
  let cs1 ← runSuite 1
  let cs10 ← runSuite 10
  IO.println s!"\n  [lurk-bench checksum={cs1 ^^^ cs10}]"

/-- Print native pointer-VM step counts and eval times for all benchmark cases without proving. -/
def evalOnly : IO Unit := do
  IO.println "| Benchmark | Steps | Eval (ms) | Output OK |"
  IO.println "| :--- | ---: | ---: | :--- |"
  for bc in benchCases do
    let expr ← unwrap! s!"parseAndElaborate {bc.name}" (parseAndElaborate bc.src)
    let (tEval, evalRes) ← timeRun fun _ => do
      let (z0, store0) := Store.empty.internState (Lang.State.init expr)
      let p0 := PtrState.ofVec z0
      ptrRun bc.fuel store0 p0
    let (pEnd, fullStore, numSteps) ← unwrap! s!"ptrRun {bc.name}" evalRes
    let reified := fullStore.reifyVal 256 pEnd.ctrl
    let ok := pEnd.cont == terminalPtr && pEnd.env == envEmptyPtr && reified == some bc.expected
    IO.println s!"| `{bc.name}` | {numSteps} | {fmtMs tEval} | {ok} |"

end Tests.LurkBench
