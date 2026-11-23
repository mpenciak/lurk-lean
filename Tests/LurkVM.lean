module

public import Lurk.VM.PointerStep
public import Lurk.Lang.Parser

/-!
# Pointer VM Differential Tests (`Tests.LurkVM`)

Comprehensive step-by-step differential tests verifying that `Lurk.VM.PointerStep.ptrStep` and
`Lurk.VM.Store` match `Lurk.Lang.CEK.step?` and `Lurk.Lang.encodeState` bit-for-bit at every
single step across:
- every `Expr` and `Cont` constructor,
- every `Op1` (`0..8`) and `Op2` (`0..12`),
- variable lookup at depths `0`, `1`, and `4`,
- `letrec` recursion (factorial, Fibonacci),
- closures, currying, and `Store.reifyVal` round-trips,
- commitments (`commit`, `hide`, `open`, `secret`, pre-seeded `CommMap`, functional commitments,
  and missing commitment preimage),
- every dynamic runtime error transition to `PtrState.errorState`.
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

/-- Step-by-step differential runner comparing `CEK.step?` against `PointerStep.ptrStep` from an
arbitrary starting `State`. Verifies:
1. `Store.internState` produces the exact same 6-wire vector as `encodeState`.
2. At every single step `k`, `ptrStep` agrees bit-for-bit with `encodeState` of `CEK.step?`.
3. Terminal and error states stutter identically on both machines.
4. `Store.reifyVal` recovers the exact `Val` at termination.
5. `ptrRun` agrees on the final state and step count. -/
def checkDifferentialState (failed : IO.Ref Nat) (name : String) (s0 : State)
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
      -- Check stutter step
      match CEK.step? cm.toOracle s, ptrStep st p with
      | some sStut, .ok (pStut, _) =>
        if sStut != s || pStut != p then
          return some s!"terminal stutter mismatch at step {k}"
      | _, _ =>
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
      -- Check stutter step
      match CEK.step? cm.toOracle s, ptrStep st p with
      | some sStut, .ok (pStut, _) =>
        if sStut != s || pStut != p then
          return some s!"error stutter mismatch at step {k}"
      | _, _ =>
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
          if p'.toVec != encodeState s' then
            return some s!"bit-for-bit mismatch after step {k + 1}"
          loop rem' (k + 1) s' p' st' cm'
        | none, .error _ =>
          match expected with
          | .missingComm =>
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
def checkProgram (failed : IO.Ref Nat) (name : String) (src : String)
    (expected : ExpectedOutcome) (fuel : Nat := 2000) (initComms : CommMap := {}) : IO Unit := do
  match parseAndElaborate src with
  | .error e =>
    expect failed name false s!"parse/elaborate failed: {e}"
  | .ok expr =>
    checkDifferentialState failed name (State.init expr) expected fuel initComms

/-- Differential test helper for a core `Expr`. -/
def checkExpr (failed : IO.Ref Nat) (name : String) (expr : Expr)
    (expected : ExpectedOutcome) (fuel : Nat := 2000) (initComms : CommMap := {}) : IO Unit :=
  checkDifferentialState failed name (State.init expr) expected fuel initComms

/-- Execute the full `Tests.LurkVM` differential suite. Returns the number of failed tests. -/
def run : IO Nat := do
  let failed ← IO.mkRef 0
  let numV (n : Nat) : Val := .num (VestaFp.ofNat n)
  let u64V (n : UInt64) : Val := .u64 n
  let tV : Val := .sym "t"

  -- 1. Literals, quote, and basic expressions
  checkProgram failed "lit/nil" "nil" (.val .nil)
  checkProgram failed "lit/t" "t" (.val tV)
  checkProgram failed "lit/sym" "'hello" (.val (.sym "hello"))
  checkProgram failed "lit/num" "42" (.val (numV 42))
  checkProgram failed "lit/neg-num" "-7" (.val (.num (- VestaFp.ofNat 7)))
  checkProgram failed "lit/u64" "18446744073709551615u64" (.val (u64V 18446744073709551615))
  checkProgram failed "lit/quoted-dotted" "'(1 2 . 3)"
    (.val (.cons (numV 1) (.cons (numV 2) (numV 3))))

  -- 2. Variable lookup at depth 0, 1, and 4 (exercises var, lookupCtrl, lookupCont)
  checkProgram failed "lookup/depth-0" "(let ((a 10)) a)" (.val (numV 10))
  checkProgram failed "lookup/depth-1" "(let ((a 10) (b 20)) a)" (.val (numV 10))
  checkProgram failed "lookup/depth-4"
    "(let ((a 1) (b 2) (c 3) (d 4) (e 5)) (+ a (+ b (+ c (+ d e)))))"
    (.val (numV 15))

  -- 3. Branching & truthiness (exercises ifExpr, ifCont)
  checkProgram failed "if/true-num-zero" "(if 0 11 22)" (.val (numV 11))
  checkProgram failed "if/true-u64-zero" "(if 0u64 11 22)" (.val (numV 11))
  checkProgram failed "if/false-nil" "(if nil 11 22)" (.val (numV 22))

  -- 4. Closures, currying, and reifying closure values
  checkProgram failed "closure/curried"
    "((lambda (x y z) (+ x (* y z))) 2 3 4)" (.val (numV 14))
  checkProgram failed "closure/return-val"
    "(let ((k 7)) (lambda (x) (+ x k)))"
    (.val (.closure (.binop .add (.var 0) (.var 1)) [numV 7]))
  checkProgram failed "closure/zero-arg"
    "((lambda () 99))" (.val (numV 99))

  -- 5. letrec recursion (factorial and Fibonacci, exercises recClosure)
  checkProgram failed "letrec/fact-5"
    "(letrec ((fact (lambda (n) (if (= n 0) 1 (* n (fact (- n 1))))))) (fact 5))"
    (.val (numV 120))
  checkProgram failed "letrec/fib-7"
    "(letrec ((fib (lambda (n) (if (< n 2u64) n (+ (fib (- n 1u64)) (fib (- n 2u64))))))) (fib 7u64))"
    (.val (u64V 13)) 5000
  checkProgram failed "letrec/return-recClosure"
    "(letrec ((f (lambda (x) (f x)))) f)"
    (.val (.recClosure (.app (.var 1) (.var 0)) []))

  -- 6. Every Op1 (codes 0..8)
  checkProgram failed "op1/car-cons" "(car (cons 1 2))" (.val (numV 1))
  checkProgram failed "op1/car-nil" "(car nil)" (.val .nil)
  checkProgram failed "op1/cdr-cons" "(cdr (cons 1 2))" (.val (numV 2))
  checkProgram failed "op1/cdr-nil" "(cdr nil)" (.val .nil)
  checkProgram failed "op1/atom-cons" "(atom (cons 1 2))" (.val .nil)
  checkProgram failed "op1/atom-nil" "(atom nil)" (.val tV)
  checkProgram failed "op1/atom-num" "(atom 5)" (.val tV)
  checkProgram failed "op1/atom-closure" "(atom (lambda (x) x))" (.val tV)
  checkProgram failed "op1/commit-open" "(open (commit '(1 . 2)))"
    (.val (.cons (numV 1) (numV 2)))
  checkProgram failed "op1/commit-secret" "(secret (commit 42))" (.val (numV 0))
  checkProgram failed "op1/open-via-num" "(open (num (commit 77)))" (.val (numV 77))
  checkProgram failed "op1/secret-via-num" "(secret (num (hide 123 77)))" (.val (numV 123))
  checkProgram failed "op1/num-from-num" "(num 9)" (.val (numV 9))
  checkProgram failed "op1/num-from-u64" "(num 9u64)" (.val (numV 9))
  checkProgram failed "op1/num-from-comm"
    "(num (commit 5))" (.val (.num (commitHash 0 (numV 5))))
  checkProgram failed "op1/u64-from-u64" "(u64 12u64)" (.val (u64V 12))
  checkProgram failed "op1/u64-from-num-trunc"
    "(u64 (+ 18446744073709551616 5))" (.val (u64V 5))
  checkProgram failed "op1/comm-from-comm"
    "(comm (commit 5))" (.val (.comm (commitHash 0 (numV 5))))
  checkProgram failed "op1/comm-from-num"
    "(open (comm (num (commit 55))))" (.val (numV 55))

  -- 7. Every Op2 (codes 0..12)
  checkProgram failed "op2/cons" "(cons 'a 'b)" (.val (.cons (.sym "a") (.sym "b")))
  checkProgram failed "op2/hide-open" "(open (hide 99 1234))" (.val (numV 1234))
  checkProgram failed "op2/hide-secret" "(secret (hide 99 1234))" (.val (numV 99))
  checkProgram failed "op2/eq-true" "(eq '(1 . 2) (cons 1 2))" (.val tV)
  checkProgram failed "op2/eq-false" "(eq 1 1u64)" (.val .nil)
  checkProgram failed "op2/numEq-num-true" "(= 7 7)" (.val tV)
  checkProgram failed "op2/numEq-num-false" "(= 7 8)" (.val .nil)
  checkProgram failed "op2/numEq-u64-true" "(= 7u64 7u64)" (.val tV)
  checkProgram failed "op2/numEq-u64-false" "(= 7u64 8u64)" (.val .nil)
  checkProgram failed "op2/add-num-wrap" "(+ -1 2)" (.val (numV 1))
  checkProgram failed "op2/add-u64-wrap" "(+ 18446744073709551615u64 2u64)" (.val (u64V 1))
  checkProgram failed "op2/sub-num" "(- 5 9)" (.val (.num (- VestaFp.ofNat 4)))
  checkProgram failed "op2/sub-u64-wrap" "(- 0u64 1u64)" (.val (u64V 18446744073709551615))
  checkProgram failed "op2/mul-num" "(* 6 7)" (.val (numV 42))
  checkProgram failed "op2/mul-u64-wrap"
    "(* 4294967296u64 4294967296u64)" (.val (u64V 0))
  checkProgram failed "op2/div-num" "(* (/ 7 3) 3)" (.val (numV 7))
  checkProgram failed "op2/div-u64" "(/ 17u64 5u64)" (.val (u64V 3))
  checkProgram failed "op2/mod-u64" "(% 17u64 5u64)" (.val (u64V 2))
  checkProgram failed "op2/lt-true" "(< 3u64 5u64)" (.val tV)
  checkProgram failed "op2/lt-eq-false" "(< 5u64 5u64)" (.val .nil)
  checkProgram failed "op2/le-eq-true" "(<= 5u64 5u64)" (.val tV)
  checkProgram failed "op2/le-false" "(<= 6u64 5u64)" (.val .nil)
  checkProgram failed "op2/gt-true" "(> 6u64 5u64)" (.val tV)
  checkProgram failed "op2/gt-eq-false" "(> 5u64 5u64)" (.val .nil)
  checkProgram failed "op2/ge-eq-true" "(>= 5u64 5u64)" (.val tV)
  checkProgram failed "op2/ge-false" "(>= 4u64 5u64)" (.val .nil)

  -- 8. Functional commitments & pre-seeded CommMap
  checkProgram failed "comm/functional"
    "((open (commit (lambda (x) (+ x 10)))) 32)" (.val (numV 42))
  checkProgram failed "comm/functional-hide"
    "((open (hide 77 (lambda (x) (* x x)))) 9)" (.val (numV 81))
  let preSec : VestaFp := VestaFp.ofNat 555
  let prePayload : Val := .cons (.sym "ok") (numV 88)
  let preHash := commitHash preSec prePayload
  let preComms : CommMap := ({} : CommMap).insert preHash (preSec, prePayload)
  checkExpr failed "comm/preseeded-open"
    (.unop .open_ (.val (.comm preHash))) (.val prePayload) 100 preComms
  checkExpr failed "comm/preseeded-secret"
    (.unop .secret (.val (.comm preHash))) (.val (.num preSec)) 100 preComms

  -- 9. Missing commitment preimage (both machines stuck)
  checkProgram failed "comm/missing-open-comm" "(open (comm 12345))" .missingComm
  checkProgram failed "comm/missing-secret-comm" "(secret (comm 12345))" .missingComm
  checkProgram failed "comm/missing-open-num" "(open 12345)" .missingComm

  -- 10. Every dynamic error case (deterministic transition to errorState)
  checkProgram failed "err/call-num" "(42 1)" .err
  checkProgram failed "err/call-nil" "(nil 1)" .err
  checkProgram failed "err/car-num" "(car 1)" .err
  checkProgram failed "err/cdr-sym" "(cdr 'a)" .err
  checkProgram failed "err/open-sym" "(open 'a)" .err
  checkProgram failed "err/secret-nil" "(secret nil)" .err
  checkProgram failed "err/num-sym" "(num 'a)" .err
  checkProgram failed "err/num-nil" "(num nil)" .err
  checkProgram failed "err/u64-sym" "(u64 'a)" .err
  checkProgram failed "err/u64-comm" "(u64 (commit 1))" .err
  checkProgram failed "err/comm-sym" "(comm 'a)" .err
  checkProgram failed "err/comm-u64" "(comm 1u64)" .err
  checkProgram failed "err/hide-sym-secret" "(hide 'a 1)" .err
  checkProgram failed "err/hide-u64-secret" "(hide 1u64 1)" .err
  checkProgram failed "err/numEq-mixed" "(= 1 1u64)" .err
  checkProgram failed "err/numEq-sym" "(= 'a 'a)" .err
  checkProgram failed "err/add-mixed" "(+ 1 1u64)" .err
  checkProgram failed "err/sub-sym" "(- 1 'a)" .err
  checkProgram failed "err/mul-nil" "(* nil 2)" .err
  checkProgram failed "err/div-num-zero" "(/ 1 0)" .err
  checkProgram failed "err/div-u64-zero" "(/ 1u64 0u64)" .err
  checkProgram failed "err/div-mixed" "(/ 1 1u64)" .err
  checkProgram failed "err/mod-u64-zero" "(% 1u64 0u64)" .err
  checkProgram failed "err/mod-num" "(% 5 2)" .err
  checkProgram failed "err/lt-num" "(< 1 2)" .err
  checkProgram failed "err/le-num" "(<= 1 2)" .err
  checkProgram failed "err/gt-num" "(> 1 2)" .err
  checkProgram failed "err/ge-num" "(>= 1 2)" .err
  checkProgram failed "err/lt-mixed" "(< 1u64 2)" .err

  -- 11. Unbound variable & malformed intermediate CEK states
  checkExpr failed "err/var-empty-env" (.var 0) .err
  checkDifferentialState failed "err/var-out-of-bounds"
    ⟨.expr (.var 2), [numV 1], .outermost⟩ .err
  checkDifferentialState failed "err/val-with-lookupCont"
    ⟨.expr (.val .nil), [], .lookup [] .outermost⟩ .err
  checkDifferentialState failed "err/lookupCtrl-with-outermost"
    ⟨.lookup 0, [numV 1], .outermost⟩ .err

  let numFailed ← failed.get
  IO.println s!"Tests.LurkVM: {if numFailed == 0 then "ALL PASSED" else s!"{numFailed} FAILED"}"
  return numFailed

end Tests.LurkVM
