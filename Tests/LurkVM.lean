module

public import Lurk.VM.PointerStep
public import Lurk.VM.StepCircuit
public import Lurk.Circuit.Check
public import Lurk.Lang.Parser

/-!
# Pointer VM and R1CS Step Circuit Differential Tests (`Tests.LurkVM`)

Comprehensive step-by-step differential tests verifying that `Lurk.VM.PointerStep.ptrStep`,
`Lurk.VM.Store`, and the compiled R1CS step circuit `Lurk.VM.lurkStepCircuit` match
`Lurk.Lang.CEK.step?` and `Lurk.Lang.encodeState` bit-for-bit at every single step across:
- every `Expr` and `Cont` constructor,
- every `Op1` (`0..8`) and `Op2` (`0..12`),
- variable lookup at depths `0`, `1`, and `4`,
- `letrec` recursion (factorial, Fibonacci),
- closures, currying, and `Store.reifyVal` round-trips,
- commitments (`commit`, `hide`, `open`, `secret`, pre-seeded `CommMap`, functional commitments,
  and missing commitment preimage),
- every dynamic runtime error transition to `PtrState.errorState`,
- standalone `lurkStepCircuit` compilation (`blowupWarnings.isEmpty`), witness satisfaction,
  output-wire equality, and negative forged-witness tests (tampered assignment, missing pair/comm
  preimages, and corrupted hashes).
-/

@[expose] public section

namespace Tests.LurkVM

open Lurk
open Lurk.Lang
open Lurk.VM

inductive ExpectedOutcome where
  | val (expected : Val)
  | err
  | missingComm
  deriving DecidableEq, Repr

/-- Bundle of the standalone compiled `lurkStepCircuit` and its 6 output wires. -/
structure CompiledStep where
  compiled : Compiled VestaFp Store
  outWires : Vector (Lin VestaFp) 6

/-- Compile `lurkStepCircuit` standalone (`numPub = 6`). -/
def compileLurkStep : Except String CompiledStep := do
  let stepCircuit := lurkStepCircuit.synthesize id (PubShape.pubWires (T := Vec 6) 0)
  let (outWires, ops) := stepCircuit.build 0
  let compiled ← compileOps 6 ops
  pure { compiled, outWires }

/-- Run the compiled step circuit on `(store, zIn)`, checking all R1CS constraints and returning
the evaluated 6-wire output vector. -/
def checkCircuitStep (cs : CompiledStep) (store : Store) (zIn : Vector VestaFp 6) :
    Except String (Vector VestaFp 6) :=
  let pub := zIn.toArray
  let aux := cs.compiled.witgen store pub
  let z := R1CS.assemble aux pub
  let fails := cs.compiled.failures z
  if h : 0 < fails.size then
    .error s!"R1CS failed ({fails.size} unsatisfied constraints; first: {fails[0]})"
  else
    let env := Env.ofArrays pub aux
    .ok (cs.outWires.map (Lin.eval env))

/-- Record a pass/fail assertion against the failure counter. -/
def expect (failed : IO.Ref Nat) (name : String) (ok : Bool) (detail : String := "") : IO Unit := do
  if ok then
    IO.println s!"ok    {name}"
  else
    failed.modify (· + 1)
    if detail.isEmpty then
      IO.println s!"FAIL  {name}"
    else
      IO.println s!"FAIL  {name}: {detail}"

/-- Step-by-step differential runner comparing `CEK.step?` against `PointerStep.ptrStep` and the
compiled R1CS `lurkStepCircuit` from an arbitrary starting `State`. Verifies:
1. `Store.internState` produces the exact same 6-wire vector as `encodeState`.
2. At every single step `k`, `ptrStep` and `lurkStepCircuit` satisfy all R1CS constraints and
   agree bit-for-bit with `encodeState` of `CEK.step?`.
3. Terminal and error states stutter identically on all three machines.
4. `Store.reifyVal` recovers the exact `Val` at termination.
5. `ptrRun` agrees on the final state and step count. -/
def checkDifferentialState (failed : IO.Ref Nat) (cs : CompiledStep) (name : String) (s0 : State)
    (expected : ExpectedOutcome) (fuel : Nat := 2000) (initComms : CommMap := {}) : IO Unit := do
  let baseStore := Store.empty.internCommMap initComms
  let (z0, store0) := baseStore.internState s0
  let enc0 := encodeState s0
  if z0 != enc0 then
    expect failed name false "internState 6-vector mismatch with encodeState at step 0"
    return
  let p0 := PtrState.ofVec z0
  if p0.toVec != z0 then
    expect failed name false "PtrState.ofVec / toVec round-trip mismatch"
    return
  let rec loop (rem : Nat) (k : Nat) (s : State) (p : PtrState) (st : Store) (cm : CommMap) :
      IO (Option String) := do
    if p.toVec != encodeState s then
      return some s!"state vector mismatch at step {k}"
    match s.cont with
    | .terminal =>
      -- Check stutter step (CEK, ptrStep, and R1CS circuit)
      match CEK.step? cm.toOracle s, ptrStep st p, checkCircuitStep cs st p.toVec with
      | some sStut, .ok (pStut, _), .ok zStut =>
        if sStut != s || pStut != p || zStut != p.toVec then
          return some s!"terminal stutter mismatch at step {k}"
      | _, _, .error msg =>
        return some s!"terminal stutter R1CS failed at step {k}: {msg}"
      | _, _, _ =>
        return some s!"terminal stutter failed at step {k}"
      -- Check reifyVal and expected value
      match s.control, expected with
      | .expr (.val v), .val expV =>
        if v != expV then
          return some s!"expected val {repr expV}, got {repr v}"
        match st.reifyVal 256 p.ctrl with
        | some reified =>
          if reified != v then
            return some s!"reifyVal mismatch: expected {repr v}, got {repr reified}"
        | none =>
          return some s!"reifyVal returned none for terminal value {repr v}"
        -- Also check ptrRun agrees
        match ptrRun fuel store0 p0 with
        | .ok (pEnd, _, steps) =>
          if pEnd != p || steps != k then
            return some s!"ptrRun mismatch: steps={steps} vs {k}"
          return none
        | .error msg =>
          return some s!"ptrRun errored unexpectedly: {msg}"
      | _, _ =>
        return some s!"unexpected terminal state for expected={repr expected}"
    | .error =>
      -- Check stutter step (CEK, ptrStep, and R1CS circuit)
      match CEK.step? cm.toOracle s, ptrStep st p, checkCircuitStep cs st p.toVec with
      | some sStut, .ok (pStut, _), .ok zStut =>
        if sStut != s || pStut != p || zStut != p.toVec then
          return some s!"error stutter mismatch at step {k}"
      | _, _, .error msg =>
        return some s!"error stutter R1CS failed at step {k}: {msg}"
      | _, _, _ =>
        return some s!"error stutter failed at step {k}"
      if p != PtrState.errorState then
        return some s!"error state pointer mismatch at step {k}"
      match expected with
      | .err =>
        match ptrRun fuel store0 p0 with
        | .ok (pEnd, _, steps) =>
          if pEnd != p || steps != k then
            return some s!"ptrRun error mismatch: steps={steps} vs {k}"
          return none
        | .error msg =>
          return some s!"ptrRun errored unexpectedly on errorState: {msg}"
      | _ =>
        return some s!"reached errorState unexpectedly (expected {repr expected})"
    | _ =>
      match rem with
      | 0 => return some s!"out of fuel after {k} steps"
      | rem' + 1 =>
        let cm' := recordStepComm s cm
        match CEK.step? cm.toOracle s, ptrStep st p with
        | some s', .ok (p', st') =>
          let enc' := encodeState s'
          if p'.toVec != enc' then
            return some s!"ptrStep bit-for-bit mismatch after step {k + 1}"
          match checkCircuitStep cs st p.toVec with
          | .error msg =>
            return some s!"lurkStepCircuit R1CS failed at step {k}: {msg}"
          | .ok zOut =>
            if zOut != p'.toVec then
              return some s!"lurkStepCircuit output mismatch at step {k}"
            loop rem' (k + 1) s' p' st' cm'
        | none, .error _ =>
          match expected with
          | .missingComm =>
            -- R1CS must also reject the missing commitment preimage
            match checkCircuitStep cs st p.toVec with
            | .ok _ =>
              return some s!"lurkStepCircuit unexpectedly satisfied on missing commitment at step {k}"
            | .error _ =>
              match ptrRun fuel store0 p0 with
              | .error _ => return none
              | .ok _ => return some "ptrRun succeeded when missingComm was expected"
          | _ =>
            return some s!"both machines stuck on missing commitment at step {k} (expected {repr expected})"
        | some _, .error msg =>
          return some s!"ptrStep errored at step {k} while CEK stepped: {msg}"
        | none, .ok _ =>
          return some s!"CEK stuck on missing commitment at step {k} while ptrStep succeeded"
  match ← loop fuel 0 s0 p0 store0 initComms with
  | none => expect failed name true
  | some errMsg => expect failed name false errMsg

/-- Differential test helper parsing and elaborating `.lurk` surface syntax. -/
def checkProgram (failed : IO.Ref Nat) (cs : CompiledStep) (name : String) (src : String)
    (expected : ExpectedOutcome) (fuel : Nat := 2000) (initComms : CommMap := {}) : IO Unit := do
  match parseAndElaborate src with
  | .error e =>
    expect failed name false s!"parse/elaborate failed: {e}"
  | .ok expr =>
    checkDifferentialState failed cs name (State.init expr) expected fuel initComms

/-- Differential test helper for a core `Expr`. -/
def checkExpr (failed : IO.Ref Nat) (cs : CompiledStep) (name : String) (expr : Expr)
    (expected : ExpectedOutcome) (fuel : Nat := 2000) (initComms : CommMap := {}) : IO Unit :=
  checkDifferentialState failed cs name (State.init expr) expected fuel initComms

/-- Execute the full `Tests.LurkVM` differential and R1CS suite. Returns the number of failed tests. -/
def run : IO Nat := do
  let failed ← IO.mkRef 0
  let numV (n : Nat) : Val := .num (VestaFp.ofNat n)
  let u64V (n : UInt64) : Val := .u64 n
  let tV : Val := .sym "t"

  -- 0. Compile standalone lurkStepCircuit and check for 0 blowupWarnings
  let cs ← match compileLurkStep with
    | .ok cs => pure cs
    | .error e =>
      expect failed "stepCircuit/compile" false e
      return 1
  let warnings := cs.compiled.blowupWarnings
  IO.println s!"  [lurkStepCircuit] {cs.compiled.shape.numConstraints} constraints, \
    {cs.compiled.shape.numAux} aux, {cs.compiled.shape.numPub} pub, \
    {warnings.size} blowupWarnings"
  expect failed "stepCircuit/0-blowupWarnings" warnings.isEmpty
    (match warnings[0]? with
     | none => ""
     | some w => s!"first warning: {w}")

  -- 1. Literals, quote, and basic expressions
  checkProgram failed cs "lit/nil" "nil" (.val .nil)
  checkProgram failed cs "lit/t" "t" (.val tV)
  checkProgram failed cs "lit/sym" "'hello" (.val (.sym "hello"))
  checkProgram failed cs "lit/num" "42" (.val (numV 42))
  checkProgram failed cs "lit/neg-num" "-7" (.val (.num (- VestaFp.ofNat 7)))
  checkProgram failed cs "lit/u64" "18446744073709551615u64" (.val (u64V 18446744073709551615))
  checkProgram failed cs "lit/quoted-dotted" "'(1 2 . 3)"
    (.val (.cons (numV 1) (.cons (numV 2) (numV 3))))

  -- 2. Variable lookup at depth 0, 1, and 4 (exercises var, lookupCtrl, lookupCont)
  checkProgram failed cs "lookup/depth-0" "(let ((a 10)) a)" (.val (numV 10))
  checkProgram failed cs "lookup/depth-1" "(let ((a 10) (b 20)) a)" (.val (numV 10))
  checkProgram failed cs "lookup/depth-4"
    "(let ((a 1) (b 2) (c 3) (d 4) (e 5)) (+ a (+ b (+ c (+ d e)))))"
    (.val (numV 15))

  -- 3. Branching & truthiness (exercises ifExpr, ifCont)
  checkProgram failed cs "if/true-num-zero" "(if 0 11 22)" (.val (numV 11))
  checkProgram failed cs "if/true-u64-zero" "(if 0u64 11 22)" (.val (numV 11))
  checkProgram failed cs "if/false-nil" "(if nil 11 22)" (.val (numV 22))

  -- 4. Closures, currying, and reifying closure values
  checkProgram failed cs "closure/curried"
    "((lambda (x y z) (+ x (* y z))) 2 3 4)" (.val (numV 14))
  checkProgram failed cs "closure/return-val"
    "(let ((k 7)) (lambda (x) (+ x k)))"
    (.val (.closure (.binop .add (.var 0) (.var 1)) [numV 7]))
  checkProgram failed cs "closure/zero-arg"
    "((lambda () 99))" (.val (numV 99))

  -- 5. letrec recursion (factorial and Fibonacci, exercises recClosure)
  checkProgram failed cs "letrec/fact-5"
    "(letrec ((fact (lambda (n) (if (= n 0) 1 (* n (fact (- n 1))))))) (fact 5))"
    (.val (numV 120))
  checkProgram failed cs "letrec/fib-7"
    "(letrec ((fib (lambda (n) (if (< n 2u64) n (+ (fib (- n 1u64)) (fib (- n 2u64))))))) (fib 7u64))"
    (.val (u64V 13)) 5000
  checkProgram failed cs "letrec/return-recClosure"
    "(letrec ((f (lambda (x) (f x)))) f)"
    (.val (.recClosure (.app (.var 1) (.var 0)) []))

  -- 6. Every Op1 (codes 0..8)
  checkProgram failed cs "op1/car-cons" "(car (cons 1 2))" (.val (numV 1))
  checkProgram failed cs "op1/car-nil" "(car nil)" (.val .nil)
  checkProgram failed cs "op1/cdr-cons" "(cdr (cons 1 2))" (.val (numV 2))
  checkProgram failed cs "op1/cdr-nil" "(cdr nil)" (.val .nil)
  checkProgram failed cs "op1/atom-cons" "(atom (cons 1 2))" (.val .nil)
  checkProgram failed cs "op1/atom-nil" "(atom nil)" (.val tV)
  checkProgram failed cs "op1/atom-num" "(atom 5)" (.val tV)
  checkProgram failed cs "op1/atom-closure" "(atom (lambda (x) x))" (.val tV)
  checkProgram failed cs "op1/commit-open" "(open (commit '(1 . 2)))"
    (.val (.cons (numV 1) (numV 2)))
  checkProgram failed cs "op1/commit-secret" "(secret (commit 42))" (.val (numV 0))
  checkProgram failed cs "op1/open-via-num" "(open (num (commit 77)))" (.val (numV 77))
  checkProgram failed cs "op1/secret-via-num" "(secret (num (hide 123 77)))" (.val (numV 123))
  checkProgram failed cs "op1/num-from-num" "(num 9)" (.val (numV 9))
  checkProgram failed cs "op1/num-from-u64" "(num 9u64)" (.val (numV 9))
  checkProgram failed cs "op1/num-from-comm"
    "(num (commit 5))" (.val (.num (commitHash 0 (numV 5))))
  checkProgram failed cs "op1/u64-from-u64" "(u64 12u64)" (.val (u64V 12))
  checkProgram failed cs "op1/u64-from-num-trunc"
    "(u64 (+ 18446744073709551616 5))" (.val (u64V 5))
  checkProgram failed cs "op1/comm-from-comm"
    "(comm (commit 5))" (.val (.comm (commitHash 0 (numV 5))))
  checkProgram failed cs "op1/comm-from-num"
    "(open (comm (num (commit 55))))" (.val (numV 55))

  -- 7. Every Op2 (codes 0..12)
  checkProgram failed cs "op2/cons" "(cons 'a 'b)" (.val (.cons (.sym "a") (.sym "b")))
  checkProgram failed cs "op2/hide-open" "(open (hide 99 1234))" (.val (numV 1234))
  checkProgram failed cs "op2/hide-secret" "(secret (hide 99 1234))" (.val (numV 99))
  checkProgram failed cs "op2/eq-true" "(eq '(1 . 2) (cons 1 2))" (.val tV)
  checkProgram failed cs "op2/eq-false" "(eq 1 1u64)" (.val .nil)
  checkProgram failed cs "op2/numEq-num-true" "(= 7 7)" (.val tV)
  checkProgram failed cs "op2/numEq-num-false" "(= 7 8)" (.val .nil)
  checkProgram failed cs "op2/numEq-u64-true" "(= 7u64 7u64)" (.val tV)
  checkProgram failed cs "op2/numEq-u64-false" "(= 7u64 8u64)" (.val .nil)
  checkProgram failed cs "op2/add-num-wrap" "(+ -1 2)" (.val (numV 1))
  checkProgram failed cs "op2/add-u64-wrap" "(+ 18446744073709551615u64 2u64)" (.val (u64V 1))
  checkProgram failed cs "op2/sub-num" "(- 5 9)" (.val (.num (- VestaFp.ofNat 4)))
  checkProgram failed cs "op2/sub-u64-wrap" "(- 0u64 1u64)" (.val (u64V 18446744073709551615))
  checkProgram failed cs "op2/mul-num" "(* 6 7)" (.val (numV 42))
  checkProgram failed cs "op2/mul-u64-wrap"
    "(* 4294967296u64 4294967296u64)" (.val (u64V 0))
  checkProgram failed cs "op2/div-num" "(* (/ 7 3) 3)" (.val (numV 7))
  checkProgram failed cs "op2/div-u64" "(/ 17u64 5u64)" (.val (u64V 3))
  checkProgram failed cs "op2/mod-u64" "(% 17u64 5u64)" (.val (u64V 2))
  checkProgram failed cs "op2/lt-true" "(< 3u64 5u64)" (.val tV)
  checkProgram failed cs "op2/lt-eq-false" "(< 5u64 5u64)" (.val .nil)
  checkProgram failed cs "op2/le-eq-true" "(<= 5u64 5u64)" (.val tV)
  checkProgram failed cs "op2/le-false" "(<= 6u64 5u64)" (.val .nil)
  checkProgram failed cs "op2/gt-true" "(> 6u64 5u64)" (.val tV)
  checkProgram failed cs "op2/gt-eq-false" "(> 5u64 5u64)" (.val .nil)
  checkProgram failed cs "op2/ge-eq-true" "(>= 5u64 5u64)" (.val tV)
  checkProgram failed cs "op2/ge-false" "(>= 4u64 5u64)" (.val .nil)

  -- 8. Functional commitments & pre-seeded CommMap
  checkProgram failed cs "comm/functional"
    "((open (commit (lambda (x) (+ x 10)))) 32)" (.val (numV 42))
  checkProgram failed cs "comm/functional-hide"
    "((open (hide 77 (lambda (x) (* x x)))) 9)" (.val (numV 81))
  let preSec : VestaFp := VestaFp.ofNat 555
  let prePayload : Val := .cons (.sym "ok") (numV 88)
  let preHash := commitHash preSec prePayload
  let preComms : CommMap := ({} : CommMap).insert preHash (preSec, prePayload)
  checkExpr failed cs "comm/preseeded-open"
    (.unop .open_ (.val (.comm preHash))) (.val prePayload) 100 preComms
  checkExpr failed cs "comm/preseeded-secret"
    (.unop .secret (.val (.comm preHash))) (.val (.num preSec)) 100 preComms

  -- 9. Missing commitment preimage (both machines stuck, R1CS rejects)
  checkProgram failed cs "comm/missing-open-comm" "(open (comm 12345))" .missingComm
  checkProgram failed cs "comm/missing-secret-comm" "(secret (comm 12345))" .missingComm
  checkProgram failed cs "comm/missing-open-num" "(open 12345)" .missingComm

  -- 10. Every dynamic error case (deterministic transition to errorState)
  checkProgram failed cs "err/call-num" "(42 1)" .err
  checkProgram failed cs "err/call-nil" "(nil 1)" .err
  checkProgram failed cs "err/car-num" "(car 1)" .err
  checkProgram failed cs "err/cdr-sym" "(cdr 'a)" .err
  checkProgram failed cs "err/open-sym" "(open 'a)" .err
  checkProgram failed cs "err/secret-nil" "(secret nil)" .err
  checkProgram failed cs "err/num-sym" "(num 'a)" .err
  checkProgram failed cs "err/num-nil" "(num nil)" .err
  checkProgram failed cs "err/u64-sym" "(u64 'a)" .err
  checkProgram failed cs "err/u64-comm" "(u64 (commit 1))" .err
  checkProgram failed cs "err/comm-sym" "(comm 'a)" .err
  checkProgram failed cs "err/comm-u64" "(comm 1u64)" .err
  checkProgram failed cs "err/hide-sym-secret" "(hide 'a 1)" .err
  checkProgram failed cs "err/hide-u64-secret" "(hide 1u64 1)" .err
  checkProgram failed cs "err/numEq-mixed" "(= 1 1u64)" .err
  checkProgram failed cs "err/numEq-sym" "(= 'a 'a)" .err
  checkProgram failed cs "err/add-mixed" "(+ 1 1u64)" .err
  checkProgram failed cs "err/sub-sym" "(- 1 'a)" .err
  checkProgram failed cs "err/mul-nil" "(* nil 2)" .err
  checkProgram failed cs "err/div-num-zero" "(/ 1 0)" .err
  checkProgram failed cs "err/div-u64-zero" "(/ 1u64 0u64)" .err
  checkProgram failed cs "err/div-mixed" "(/ 1 1u64)" .err
  checkProgram failed cs "err/mod-u64-zero" "(% 1u64 0u64)" .err
  checkProgram failed cs "err/mod-num" "(% 5 2)" .err
  checkProgram failed cs "err/lt-num" "(< 1 2)" .err
  checkProgram failed cs "err/le-num" "(<= 1 2)" .err
  checkProgram failed cs "err/gt-num" "(> 1 2)" .err
  checkProgram failed cs "err/ge-num" "(>= 1 2)" .err
  checkProgram failed cs "err/lt-mixed" "(< 1u64 2)" .err

  -- 11. Unbound variable & malformed intermediate CEK states
  checkExpr failed cs "err/var-empty-env" (.var 0) .err
  checkDifferentialState failed cs "err/var-out-of-bounds"
    ⟨.expr (.var 2), [numV 1], .outermost⟩ .err
  checkDifferentialState failed cs "err/val-with-lookupCont"
    ⟨.expr (.val .nil), [], .lookup [] .outermost⟩ .err
  checkDifferentialState failed cs "err/lookupCtrl-with-outermost"
    ⟨.lookup 0, [numV 1], .outermost⟩ .err

  -- 12. Unknown control tag transitions cleanly to errorState in both ptrStep and R1CS
  let unknownCtrlState : PtrState := ⟨⟨Tag.op, 0⟩, envEmptyPtr, outermostPtr⟩
  expect failed "stepCircuit/unknown-ctrl-tag"
    (match ptrStep Store.empty unknownCtrlState, checkCircuitStep cs Store.empty unknownCtrlState.toVec with
     | .ok (p', _), .ok zOut => p' == PtrState.errorState && zOut == PtrState.errorState.toVec
     | _, _ => false)

  -- 13. Negative forged-witness R1CS tests
  -- 13a. Tampered output wire in a satisfied assignment
  let addState : State := State.init (.binop .add (.val (numV 2)) (.val (numV 3)))
  let (zAdd, stAdd) := Store.empty.internState addState
  let assignAdd := cs.compiled.assignment stAdd zAdd.toArray
  expect failed "neg/honest-assignment-satisfies" (cs.compiled.failures assignAdd).isEmpty
  let tamperedAssign :=
    if h : assignAdd.size > 7 then
      assignAdd.set (assignAdd.size - 1) (assignAdd[assignAdd.size - 1]! + 1)
    else assignAdd
  expect failed "neg/tampered-output-wire-rejected"
    (!(cs.compiled.failures tamperedAssign).isEmpty)

  -- 13b. Tampered public input tag/hash on an existing assignment
  let tamperedPubAssign :=
    if h : 2 < assignAdd.size then
      assignAdd.set 2 (assignAdd[2] + 1)
    else assignAdd
  expect failed "neg/tampered-pub-hash-rejected"
    (!(cs.compiled.failures tamperedPubAssign).isEmpty)

  -- 13c. Missing pair preimage in Store
  expect failed "neg/missing-pair-preimage-rejected"
    (!(cs.compiled.check Store.empty zAdd.toArray).isEmpty)

  -- 13d. Missing commitment preimage in Store
  let openState : State := ⟨.expr (.val (.comm preHash)), [], .unop .open_ .outermost⟩
  let (zOpen, stOpenNoComm) := Store.empty.internState openState
  expect failed "neg/missing-comm-preimage-rejected"
    (!(cs.compiled.check stOpenNoComm zOpen.toArray).isEmpty)

  -- 13e. Corrupted tag / hash mismatch on pair pointer (valid store, forged pointer hash)
  let forgedHashVec : Vector VestaFp 6 := #v[zAdd[0], zAdd[1] + 1, zAdd[2], zAdd[3], zAdd[4], zAdd[5]]
  expect failed "neg/forged-pair-hash-rejected"
    (!(cs.compiled.check stAdd forgedHashVec.toArray).isEmpty)

  -- 14. AUD-26 regression tests: all 6 audit reproductions + secret/var/closure hardening
  -- Helper: run an expression with an adversarial Store, asserting that BOTH `ptrStep` AND the
  -- compiled R1CS step circuit reject on the ill-formed advice step (never reaching terminal/error).
  let checkAdversarialRejected := fun (name : String) (expr : Expr) (advStore : Store) => do
    let (z0, store0) := advStore.internState (State.init expr)
    let p0 := PtrState.ofVec z0
    let rec go (rem : Nat) (st : Store) (p : PtrState) : IO (Bool × String) := do
      if p.cont.tag == Tag.terminal || p.cont.tag == Tag.error then
        return (false, s!"unexpectedly reached {if p.cont.tag == Tag.terminal then "terminal" else "error"}")
      match rem with
      | 0 => return (false, "ran out of fuel without rejecting")
      | rem' + 1 =>
        match ptrStep st p, checkCircuitStep cs st p.toVec with
        | .error _, .error _ => return (true, "")
        | .ok (p', st'), .ok zOut =>
          if zOut != p'.toVec then
            return (false, "circuit output diverged from ptrStep before rejection")
          go rem' st' p'
        | .error msg, .ok _ =>
          return (false, s!"ptrStep rejected ({msg}) but R1CS circuit SATISFIED!")
        | .ok _, .error msg =>
          return (false, s!"R1CS rejected ({msg}) but ptrStep SUCCEEDED!")
    let (ok, detail) ← go 200 store0 p0
    expect failed s!"aud26/{name}" ok detail

  -- 14a. Binding break: C = poseidonCommHash 0 ⟨Tag.var, 0⟩ with (let ((r 123)) (= (open C) r))
  let var0Ptr : Ptr VestaFp := ⟨Tag.var, 0⟩
  let (cVar0Ptr, stVar0) := Store.empty.internComm 0 var0Ptr
  let cVar0 : Val := .comm cVar0Ptr.hash
  checkAdversarialRejected "binding-break-123"
    (.let_ (.val (numV 123)) (.binop .numEq (.unop .open_ (.val cVar0)) (.var 0))) stVar0
  checkAdversarialRejected "binding-break-456"
    (.let_ (.val (numV 456)) (.binop .numEq (.unop .open_ (.val cVar0)) (.var 0))) stVar0

  -- 14b. False statement: (let ((x 1)) (eq (open c) (let ((x 2)) (open c))))
  checkAdversarialRejected "false-statement-eq-open"
    (.let_ (.val (numV 1))
      (.binop .eq
        (.unop .open_ (.val cVar0))
        (.let_ (.val (numV 2)) (.unop .open_ (.val cVar0))))) stVar0

  -- 14c. Code injection: payload encoding (* (var 0) (var 0)) in (let ((sk 12)) (open C))
  let (pMulExpr, stMul0) := Store.empty.internExpr (.binop .mul (.var 0) (.var 0))
  let (cMulPtr, stMul) := stMul0.internComm 0 pMulExpr
  checkAdversarialRejected "code-injection-mul"
    (.let_ (.val (numV 12)) (.unop .open_ (.val (.comm cMulPtr.hash)))) stMul

  -- 14d. Through car: cons cell whose car is ⟨Tag.var, 1⟩
  let (pBadCons, stBadCons0) := Store.empty.internPair Tag.cons ⟨Tag.var, VestaFp.ofNat 1⟩ nilPtr
  let (cBadConsPtr, stBadCons) := stBadCons0.internComm 0 pBadCons
  checkAdversarialRejected "through-car-var1"
    (.let_ (.val (numV 999))
      (.let_ (.unop .open_ (.val (.comm cBadConsPtr.hash)))
        (.unop .car (.var 0)))) stBadCons

  -- 14e. Non-canonical u64: ⟨Tag.u64, 2^64 + 5⟩
  let badU64Ptr : Ptr VestaFp := ⟨Tag.u64, VestaFp.ofNat (2 ^ 64 + 5)⟩
  let (cBadU64Ptr, stBadU64) := Store.empty.internComm 0 badU64Ptr
  checkAdversarialRejected "non-canonical-u64-ge"
    (.binop .ge (.unop .open_ (.val (.comm cBadU64Ptr.hash))) (.val (u64V 6))) stBadU64

  -- 14f. Non-canonical nil: ⟨Tag.nil, 1⟩
  let badNilPtr : Ptr VestaFp := ⟨Tag.nil, 1⟩
  let (cBadNilPtr, stBadNil) := Store.empty.internComm 0 badNilPtr
  checkAdversarialRejected "non-canonical-nil-if"
    (.if_ (.unop .open_ (.val (.comm cBadNilPtr.hash))) (.val (numV 1)) (.val (numV 2))) stBadNil

  -- 14g. Hardening: `secret` on ill-formed payloads (var, non-canonical u64, non-canonical nil)
  checkAdversarialRejected "secret-ill-formed-var"
    (.unop .secret (.val cVar0)) stVar0
  checkAdversarialRejected "secret-non-canonical-u64"
    (.unop .secret (.val (.comm cBadU64Ptr.hash))) stBadU64
  checkAdversarialRejected "secret-non-canonical-nil"
    (.unop .secret (.val (.comm cBadNilPtr.hash))) stBadNil

  -- 14h. Hardening: variable lookup hitting an ill-formed env cell (⟨Tag.var, 0⟩)
  let (badEnvPtr, stBadEnv) := Store.empty.internPair Tag.envCons var0Ptr envEmptyPtr
  let badVarState : PtrState := ⟨⟨Tag.var, 0⟩, badEnvPtr, outermostPtr⟩
  expect failed "aud26/var-lookup-ill-formed-env-rejected"
    (match ptrStep stBadEnv badVarState, checkCircuitStep cs stBadEnv badVarState.toVec with
     | .error _, .error _ => true
     | _, _ => false)

  -- 14i. Hardening: forged closure body containing non-canonical u64
  let (pBadClos, stBadClos0) := Store.empty.internPair Tag.closure badU64Ptr envEmptyPtr
  let (cBadClosPtr, stBadClos) := stBadClos0.internComm 0 pBadClos
  checkAdversarialRejected "forged-closure-non-canonical-u64"
    (.app (.unop .open_ (.val (.comm cBadClosPtr.hash))) (.val (numV 0))) stBadClos

  -- =========================================================================
  -- 15. AUD-32: Executable `isWellFormed` and `hasShortSyms` checks
  -- =========================================================================
  let sym93 := String.ofList (List.replicate 93 'a')
  let sym94 := String.ofList (List.replicate 94 'a')
  let sym200 := String.ofList (List.replicate 200 'a')
  expect failed "aud32/isWellFormed-accepts-valid"
    ((Expr.val (.sym sym93)).isWellFormed &&
     (Expr.var (Pasta.q - 1)).isWellFormed &&
     (Expr.lam (.var 0)).isWellFormed)
  expect failed "aud32/isWellFormed-rejects-var-ge-q"
    (!(Expr.var Pasta.q).isWellFormed &&
     !(Expr.lam (.var Pasta.q)).isWellFormed &&
     !(Expr.val (.closure (.var Pasta.q) [])).isWellFormed)
  expect failed "aud32/isWellFormed-rejects-unnormalized-sym-nil"
    (!(Expr.val (.sym "nil")).isWellFormed &&
     !(Expr.val (.cons (.num 1) (.sym "nil"))).isWellFormed)
  expect failed "aud32/hasShortSyms-boundary"
    ((Expr.val (.sym sym93)).hasShortSyms &&
     !(Expr.val (.sym sym94)).hasShortSyms &&
     !(Expr.val (.sym sym200)).hasShortSyms &&
     !(Expr.val (.cons (.num 1) (.sym sym94))).hasShortSyms &&
     !(Expr.val (.closure (.val (.sym sym94)) [])).hasShortSyms)

  -- =========================================================================
  -- 16. AUD-33: Verified `Store.reifyVal` re-hashes symbols and pairs
  -- =========================================================================
  let yesHash := hashSym "yes"
  let yesPtr : Ptr VestaFp := ⟨Tag.sym, yesHash⟩
  let stTamperedSym : Store := { Store.empty with syms := ({} : Std.HashMap VestaFp String).insert yesHash "no" }
  expect failed "aud33/reifyVal-rejects-tampered-sym"
    (stTamperedSym.reifyVal 64 yesPtr == none)

  let stTamperedT : Store := { Store.empty with syms := ({} : Std.HashMap VestaFp String).insert tSymHash "false" }
  expect failed "aud33/reifyVal-rejects-tampered-t-sym"
    (stTamperedT.reifyVal 64 tPtr == none)
  expect failed "aud33/reifyVal-accepts-default-t-sym"
    (Store.empty.reifyVal 64 tPtr == some (.sym "t"))

  let nilSymPtr : Ptr VestaFp := ⟨Tag.sym, hashSym "nil"⟩
  let stNilSym : Store := { Store.empty with syms := ({} : Std.HashMap VestaFp String).insert nilSymPtr.hash "nil" }
  expect failed "aud33/reifyVal-rejects-unnormalized-sym-nil"
    (stNilSym.reifyVal 64 nilSymPtr == none)

  let (pLongSym, stLongSym) := Store.empty.internSym sym94
  expect failed "aud33/reifyVal-rejects-overlong-sym"
    (stLongSym.reifyVal 64 pLongSym == none)

  expect failed "aud33/reifyVal-rejects-non-canonical-nil-and-u64"
    (Store.empty.reifyVal 64 ⟨Tag.nil, 1⟩ == none &&
     Store.empty.reifyVal 64 ⟨Tag.u64, VestaFp.ofNat (2 ^ 64)⟩ == none)

  let (pCons, stCons) := Store.empty.internVal (.cons (numV 1) (numV 2))
  let stTamperedCons : Store :=
    { stCons with pairs := stCons.pairs.insert pCons.hash (⟨Tag.num, VestaFp.ofNat 99⟩, ⟨Tag.num, VestaFp.ofNat 100⟩) }
  expect failed "aud33/reifyVal-rejects-tampered-cons-preimage"
    (stCons.reifyVal 64 pCons == some (.cons (numV 1) (numV 2)) &&
     stTamperedCons.reifyVal 64 pCons == none)

  let sampleBody : Expr :=
    .if_ (.var 0) (.binop .add (.var 0) (.val (numV 1))) (.val (.sym "yes"))
  let sampleClos : Val := .closure sampleBody [numV 7]
  let (pClos, stClos) := Store.empty.internVal sampleClos
  expect failed "aud33/reifyVal-roundtrips-honest-closure"
    (stClos.reifyVal 64 pClos == some sampleClos)

  let stTamperedClos : Store :=
    { stClos with pairs := stClos.pairs.insert pClos.hash (⟨Tag.var, 0⟩, envEmptyPtr) }
  expect failed "aud33/reifyVal-rejects-tampered-closure-pair"
    (stTamperedClos.reifyVal 64 pClos == none)

  let (pRecClos, stRecClos) := Store.empty.internVal (.recClosure (.var 0) [numV 9])
  let stTamperedRecClos : Store :=
    { stRecClos with pairs := stRecClos.pairs.insert pRecClos.hash (⟨Tag.var, 1⟩, envEmptyPtr) }
  expect failed "aud33/reifyVal-rejects-tampered-recClosure-pair"
    (stRecClos.reifyVal 64 pRecClos == some (.recClosure (.var 0) [numV 9]) &&
     stTamperedRecClos.reifyVal 64 pRecClos == none)

  -- Tamper inner envCons pair inside closure
  let pEnv := encodeEnv [numV 7]
  let stTamperedEnv : Store :=
    { stClos with pairs := stClos.pairs.insert pEnv.hash (⟨Tag.num, VestaFp.ofNat 999⟩, envEmptyPtr) }
  expect failed "aud33/reifyVal-rejects-tampered-env-pair"
    (stTamperedEnv.reifyVal 64 pClos == none)

  -- Tamper inner ifExpr Tag.pair branches node inside closure
  let pBranches := mkPair (encodeExpr (.binop .add (.var 0) (.val (numV 1)))) (encodeExpr (.val (.sym "yes")))
  let stTamperedIfBranches : Store :=
    { stClos with pairs := stClos.pairs.insert pBranches.hash (nilPtr, nilPtr) }
  expect failed "aud33/reifyVal-rejects-tampered-if-branches-pair"
    (stTamperedIfBranches.reifyVal 64 pClos == none)

  -- Tamper inner binopExpr Tag.pair args node inside closure
  let pBinArgs := mkPair (encodeExpr (.var 0)) (encodeExpr (.val (numV 1)))
  let stTamperedBinArgs : Store :=
    { stClos with pairs := stClos.pairs.insert pBinArgs.hash (⟨Tag.num, 0⟩, ⟨Tag.num, 0⟩) }
  expect failed "aud33/reifyVal-rejects-tampered-binop-args-pair"
    (stTamperedBinArgs.reifyVal 64 pClos == none)

  let numFailed ← failed.get
  IO.println s!"Tests.LurkVM: {if numFailed == 0 then "ALL PASSED" else s!"{numFailed} FAILED"}"
  return numFailed

end Tests.LurkVM
