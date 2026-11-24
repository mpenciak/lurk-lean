module

public import Lurk.CLI

/-!
# Lurk CLI & Interactive REPL Tests (`Tests.LurkCLI`)

Exercises `Lurk.CLI` directly without spawning subprocesses:
- `formatVal` across all `Val` variants (`nil`, `sym`, `num`, `u64`, `comm`, proper lists, dotted
  pairs, `closure`, `recClosure`).
- Multi-line parenthesis balancing (`parenDepth`, `isBalancedInput`, `isBlankOrComment`) and
  top-level form splitting (`splitTopLevelForms`).
- REPL state & meta-command engine (`evalReplForm`): `!(def ...)`, `!(defrec ...)`, `!(assert ...)`,
  `!(assert-eq ...)`, `!(assert-error ...)`, `!(commit ...)` / `!(hide ...)` + `!(open ...)` across
  lines, `!(limit ...)`, `!(clear)`, `!(help)`, `!(quit)` / `:q`.
- Multi-expression `.lurk` script evaluation (`evalSource`).
- `lean4-cli` command validation (`lurkCmd.validate ["--help"]` and `lurkCmd.validate ["eval", ...]`).
-/

public section

namespace Tests.LurkCLI

open Lurk
open Lurk.Lang
open Lurk.CLI

private def expect (failed : IO.Ref Nat) (name : String) (ok : Bool) : IO Unit := do
  if ok then
    IO.println s!"ok    {name}"
  else
    failed.modify (· + 1)
    IO.println s!"FAIL  {name}"

private def numV (n : Nat) : Val := .num (VestaFp.ofNat n)
private def u64V (n : UInt64) : Val := .u64 n
private def containsSubstr (haystack needle : String) : Bool :=
  (haystack.splitOn needle).length > 1

def run : IO Nat := do
  let failed ← IO.mkRef 0
  let check := expect failed

  -- 1. `formatVal` across all `Val` variants
  check "formatVal: nil" (formatVal .nil == "nil")
  check "formatVal: sym t" (formatVal (.sym "t") == "t")
  check "formatVal: sym foo" (formatVal (.sym "foo") == "foo")
  check "formatVal: num 42" (formatVal (numV 42) == "42")
  check "formatVal: u64 42u64" (formatVal (u64V 42) == "42u64")
  check "formatVal: comm 0x1a" (formatVal (.comm (VestaFp.ofNat 0x1a)) == "(comm 0x1a)")
  check "formatVal: proper list (1 2 3)"
    (formatVal (.cons (numV 1) (.cons (numV 2) (.cons (numV 3) .nil))) == "(1 2 3)")
  check "formatVal: dotted pair (1 . 2)"
    (formatVal (.cons (numV 1) (numV 2)) == "(1 . 2)")
  check "formatVal: improper list (1 2 . 3)"
    (formatVal (.cons (numV 1) (.cons (numV 2) (numV 3))) == "(1 2 . 3)")
  check "formatVal: closure"
    (formatVal (.closure (.var 0) []) == "<closure>")
  check "formatVal: recClosure"
    (formatVal (.recClosure (.var 0) []) == "<rec-closure>")

  -- 2. Parenthesis balancing & top-level form splitting
  check "parenDepth: balanced nested expr"
    (parenDepth "(let ((x 1)) (+ x 2))" == 0 && isBalancedInput "(let ((x 1)) (+ x 2))")
  check "parenDepth: multi-line unclosed expr has positive depth"
    (parenDepth "(letrec ((f (lambda (n)\n  (if (= n 0) 1" == 5 &&
     !isBalancedInput "(letrec ((f (lambda (n)\n  (if (= n 0) 1")
  check "parenDepth: ignores parens inside line comments and strings"
    (parenDepth "!(load \"foo(bar.lurk\") ; (((\n" == 0 &&
     isBalancedInput "!(load \"foo(bar.lurk\") ; (((\n")
  check "isBlankOrComment: whitespace and comments"
    (isBlankOrComment "   ; hello\n  ; world\n" && !isBlankOrComment " ; comment\n 42")

  check "splitTopLevelForms: splits meta-commands and expressions"
    (match splitTopLevelForms "!(def x 10)\n; comment\n'(1 2) (+ x 5)" with
     | .ok ["!(def x 10)", "'(1 2)", "(+ x 5)"] => true
     | _ => false)
  check "splitTopLevelForms: rejects unclosed '('"
    (match splitTopLevelForms "(+ 1 2" with
     | .error _ => true
     | .ok _ => false)
  check "splitTopLevelForms: rejects unexpected ')'"
    (match splitTopLevelForms ")" with
     | .error _ => true
     | .ok _ => false)

  -- 3. Interactive REPL state & meta-commands
  let st0 : ReplState := {}

  -- !(def square (lambda (x) (* x x))) followed by (square 7)
  let rDef ← evalReplForm st0 "!(def square (lambda (x) (* x x)))"
  let (st1, defOk) := match rDef with
    | .ok (s, out) => (s, out.val?.isSome && s.bindings.length == 1)
    | .error _ => (st0, false)
  check "REPL !(def square ...): binds lambda" defOk

  let rSq ← evalReplForm st1 "(square 7)"
  check "REPL (square 7) using prior !(def): returns 49"
    (match rSq with
     | .ok (_, out) => out.val? == some (numV 49)
     | .error _ => false)

  -- !(defrec fact ...) followed by (fact 5)
  let rDefrec ← evalReplForm st1
    "!(defrec fact (lambda (n) (if (= n 0) 1 (* n (fact (- n 1))))))"
  let (st2, defrecOk) := match rDefrec with
    | .ok (s, out) => (s, out.val?.isSome && s.bindings.length == 2)
    | .error _ => (st1, false)
  check "REPL !(defrec fact ...): binds recursive lambda" defrecOk

  let rFact ← evalReplForm st2 "(fact 5)"
  check "REPL (fact 5) using prior !(defrec): returns 120"
    (match rFact with
     | .ok (_, out) => out.val? == some (numV 120)
     | .error _ => false)

  -- !(assert ...), !(assert-eq ...), !(assert-error ...)
  check "REPL !(assert (= (square 6) 36)): passes"
    (match ← evalReplForm st2 "!(assert (= (square 6) 36))" with
     | .ok _ => true
     | .error _ => false)
  check "REPL !(assert nil): fails"
    (match ← evalReplForm st2 "!(assert nil)" with
     | .error _ => true
     | .ok _ => false)
  check "REPL !(assert-eq (fact 5) 120): passes"
    (match ← evalReplForm st2 "!(assert-eq (fact 5) 120)" with
     | .ok _ => true
     | .error _ => false)
  check "REPL !(assert-eq 1 2): fails"
    (match ← evalReplForm st2 "!(assert-eq 1 2)" with
     | .error _ => true
     | .ok _ => false)
  check "REPL !(assert-error (/ 1 0)): passes"
    (match ← evalReplForm st2 "!(assert-error (/ 1 0))" with
     | .ok _ => true
     | .error _ => false)
  check "REPL !(assert-error 42): fails"
    (match ← evalReplForm st2 "!(assert-error 42)" with
     | .error _ => true
     | .ok _ => false)

  -- !(commit ...) + !(open ...) and cross-line (open (comm 0x...))
  let rCommit ← evalReplForm st2 "!(commit 42)"
  let (st3, commHash?) := match rCommit with
    | .ok (s, out) =>
      match out.val? with
      | some (.comm h) => (s, some h)
      | _ => (s, none)
    | .error _ => (st2, none)
  check "REPL !(commit 42): returns Comm and persists preimage"
    (commHash?.isSome && !st3.comms.isEmpty)

  match commHash? with
  | some h =>
    let hexStr := s!"0x{formatHex h.toNat}"
    check "REPL !(open 0x...): opens persisted commitment"
      (match ← evalReplForm st3 s!"!(open {hexStr})" with
       | .ok (_, out) => out.val? == some (numV 42)
       | .error _ => false)
    check "REPL (open (comm 0x...)): opens persisted commitment in expression"
      (match ← evalReplForm st3 s!"(open (comm {hexStr}))" with
       | .ok (_, out) => out.val? == some (numV 42)
       | .error _ => false)
  | none =>
    check "REPL !(open ...): skipped due to failed commit" false

  -- !(hide secret expr) + !(open ...)
  let rHide ← evalReplForm st3 "!(hide 99 (cons 1 2))"
  let (st4, hideHash?) := match rHide with
    | .ok (s, out) =>
      match out.val? with
      | some (.comm h) => (s, some h)
      | _ => (s, none)
    | .error _ => (st3, none)
  match hideHash? with
  | some h =>
    let hexStr := s!"0x{formatHex h.toNat}"
    check "REPL !(hide 99 (cons 1 2)) + !(open ...): recovers (1 . 2)"
      (match ← evalReplForm st4 s!"!(open {hexStr})" with
       | .ok (_, out) => out.val? == some (.cons (numV 1) (numV 2))
       | .error _ => false)
  | none =>
    check "REPL !(hide ...): failed" false

  -- !(limit n)
  let rLimitLow ← evalReplForm st4 "!(limit 3)"
  let (stLow, limitOk) := match rLimitLow with
    | .ok (s, _) => (s, s.fuel == 3)
    | .error _ => (st4, false)
  check "REPL !(limit 3): updates fuel" limitOk
  check "REPL fuel=3: (fact 5) hits out-of-fuel error"
    (match ← evalReplForm stLow "(fact 5)" with
     | .error _ => true
     | .ok _ => false)

  -- !(clear)
  let rClear ← evalReplForm st4 "!(clear)"
  let (stCleared, clearOk) := match rClear with
    | .ok (s, _) => (s, s.bindings.isEmpty && s.comms.isEmpty)
    | .error _ => (st4, false)
  check "REPL !(clear): clears bindings and commitments" clearOk
  check "REPL after !(clear): (square 7) is unbound"
    (match ← evalReplForm stCleared "(square 7)" with
     | .error _ => true
     | .ok _ => false)

  -- !(help), !(quit), :q
  check "REPL !(help): outputs help text"
    (match ← evalReplForm st0 "!(help)" with
     | .ok (_, out) => out.output.isSome && !out.quit
     | .error _ => false)
  check "REPL !(quit): sets quit = true"
    (match ← evalReplForm st0 "!(quit)" with
     | .ok (_, out) => out.quit
     | .error _ => false)
  check "REPL :q: sets quit = true"
    (match ← evalReplForm st0 ":q" with
     | .ok (_, out) => out.quit
     | .error _ => false)

  -- 4. `evalSource` on multi-expression `.lurk` script
  let script := String.intercalate "\n" [
    "; Multi-form Lurk script",
    "!(def base 10)",
    "!(def addBase (lambda (x) (+ x base)))",
    "!(defrec sumTo (lambda (n) (if (= n 0) 0 (+ n (sumTo (- n 1))))))",
    "!(assert-eq (sumTo 5) 15)",
    "(addBase (sumTo 5))"
  ]
  check "evalSource: multi-expression script with !(def), !(defrec), !(assert-eq)"
    (match ← evalSource script with
     | .ok (_, some v, steps) => v == numV 25 && steps > 0
     | _ => false)

  -- 5. `lurkCmd.validate` CLI entry point
  let helpCode ← lurkCmd.validate ["--help"]
  check "lurkCmd.validate [\"--help\"] returns 0" (helpCode == 0)

  let evalCode ← lurkCmd.validate ["eval", "(+ 20 22)"]
  check "lurkCmd.validate [\"eval\", \"(+ 20 22)\"] returns 0" (evalCode == 0)

  -- 6. AUD-29: Fuel-exhausted CLI proofs report incomplete and exit non-zero (never VERIFIED)
  let limit4Code ← lurkCmd.validate ["prove", "--limit", "4", "(if (= (+ 1 2) 4) 111 222)"]
  check "AUD-29: lurk prove --limit 4 (if (= (+ 1 2) 4) 111 222) exits non-zero" (limit4Code != 0)

  let limit6Code ← lurkCmd.validate ["prove", "--limit", "6", "(if (= (+ 1 2) 4) 111 222)"]
  check "AUD-29: lurk prove --limit 6 (if (= (+ 1 2) 4) 111 222) exits non-zero" (limit6Code != 0)

  let evalProveLimit4Code ← lurkCmd.validate ["eval", "--prove", "--limit", "4", "(if (= (+ 1 2) 4) 111 222)"]
  check "AUD-29: lurk eval --prove --limit 4 exits non-zero" (evalProveLimit4Code != 0)

  match parseAndElaborate "(+ 1 2)", parseAndElaborate "(if (= (+ 1 2) 4) 111 222)",
        parseAndElaborate "(/ 5 0)" with
  | .ok exprAdd, .ok exprIf, .ok exprDiv0 =>
    -- Fuel-exhausted `proveAndVerifyExpr none (+ 1 2) 2` must fail as incomplete
    let resAdd2 ← proveAndVerifyExpr none exprAdd 2
    check "AUD-29: proveAndVerifyExpr none (+ 1 2) (fuel := 2) is rejected as incomplete"
      (match resAdd2 with
       | .error err => containsSubstr err "INCOMPLETE (fuel exhausted)" && !containsSubstr err "VERIFIED"
       | .ok _ => false)

    -- Completing `proveAndVerifyExpr` verifies claim and prints VERIFIED
    let resAddFull ← proveAndVerifyExpr none exprAdd 20
    match resAddFull with
    | .error err =>
      IO.println s!"  [aud29] unexpected error on (+ 1 2): {err}"
      check "AUD-29: proveAndVerifyExpr (+ 1 2) succeeds" false
    | .ok repAdd =>
      let fmtOk := formatProveReport repAdd false
      check "AUD-29: proveAndVerifyExpr (+ 1 2) verifies claim and prints VERIFIED => 3"
        (repAdd.completed && repAdd.verified && repAdd.finalVal? == some (numV 3) &&
         containsSubstr fmtOk "VERIFIED" && containsSubstr fmtOk "=> 3")

      let fmtIncomplete := formatProveReport { repAdd with completed := false, verified := false } false
      check "AUD-29: formatProveReport on incomplete report prints INCOMPLETE and never VERIFIED"
        (containsSubstr fmtIncomplete "INCOMPLETE (fuel exhausted)" &&
         containsSubstr fmtIncomplete "<incomplete>" &&
         !containsSubstr fmtIncomplete "VERIFIED")

      -- Reuse cached `pp` for the remaining AUD-29 CLI cases
      let resIf4 ← proveAndVerifyExpr (some repAdd.pp) exprIf 4
      check "AUD-29: proveAndVerifyExpr (if (= (+ 1 2) 4) 111 222) fuel=4 rejected as incomplete"
        (match resIf4 with
         | .error err => containsSubstr err "INCOMPLETE (fuel exhausted)"
         | .ok _ => false)

      let resIf6 ← proveAndVerifyExpr (some repAdd.pp) exprIf 6
      check "AUD-29: proveAndVerifyExpr (if (= (+ 1 2) 4) 111 222) fuel=6 rejected as incomplete"
        (match resIf6 with
         | .error err => containsSubstr err "INCOMPLETE (fuel exhausted)"
         | .ok _ => false)

      let resIfFull ← proveAndVerifyExpr (some repAdd.pp) exprIf 20
      check "AUD-29: proveAndVerifyExpr (if (= (+ 1 2) 4) 111 222) fuel=20 verifies => 222"
        (match resIfFull with
         | .ok repIf => repIf.completed && repIf.verified && repIf.finalVal? == some (numV 222)
         | .error _ => false)

      let resErr ← proveAndVerifyExpr (some repAdd.pp) exprDiv0 20
      check "AUD-29: proveAndVerifyExpr (/ 5 0) verifies error claim => <error>"
        (match resErr with
         | .ok repErr =>
           let fmtErr := formatProveReport repErr true
           repErr.completed && repErr.isErrorState && repErr.verified && repErr.finalVal? == none &&
             containsSubstr fmtErr "=> <error>" && containsSubstr fmtErr "VERIFIED"
         | .error _ => false)

      -- REPL `!(prove ...)` with low fuel limit rejects incomplete run
      let stReplLow : ReplState := { fuel := 4, ppCache := some repAdd.pp }
      check "AUD-29: REPL !(prove (if (= (+ 1 2) 4) 111 222)) with fuel=4 fails as incomplete"
        (match ← evalReplForm stReplLow "!(prove (if (= (+ 1 2) 4) 111 222))" with
         | .error err => containsSubstr err "INCOMPLETE (fuel exhausted)"
         | .ok _ => false)
  | _, _, _ =>
    check "AUD-29: parse test expressions" false

  failed.get

end Tests.LurkCLI
