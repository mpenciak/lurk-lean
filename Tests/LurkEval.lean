module

public import Lurk.Lang.CEK

/-!
# Native CEK Evaluator Tests (`Tests.LurkEval`)

Exercises `Lurk.Lang.CEK` (`CEK.step?`, `evalFuel`, `evalOp1`, `evalOp2`, `hashSym`, `commitHash`,
`encodeState`) directly over core de Bruijn `Expr`s without importing `Parser` or `Elaborate`:
- Literals, truthiness, `if`, `let`, and deep de Bruijn variable lookup.
- Closures, currying, and higher-order function composition.
- `letrec` recursion: factorial, Fibonacci, and higher-order `map`.
- `Num` (`VestaFp`) and `U64` arithmetic, wraparound, field/unsigned division, modulo, casts, and
  comparisons.
- `cons`, `car`, `cdr`, `atom`, and structural `eq`.
- Commitments (`commit`, `hide`, `open`, `secret`, `Num`/`Comm` casts, pre-seeded `initComms`,
  functional commitments `((open (commit f)) arg)`, and `.missingCommitment`).
- Deterministic `Cont.error` transitions, `outOfFuel`, and terminal/error stuttering.
-/

public section

namespace Tests.LurkEval

open Lurk
open Lurk.Lang

private def expect (failed : IO.Ref Nat) (name : String) (ok : Bool) : IO Unit := do
  if ok then
    IO.println s!"ok    {name}"
  else
    failed.modify (· + 1)
    IO.println s!"FAIL  {name}"

private def isTerminal (expected : Val) : EvalResult → Bool
  | .terminal v _ _ => v == expected
  | _ => false

private def isError : EvalResult → Bool
  | .error _ => true
  | _ => false

private def isOutOfFuel : EvalResult → Bool
  | .outOfFuel _ => true
  | _ => false

private def isMissingComm (expectedHash : VestaFp) : EvalResult → Bool
  | .missingCommitment h => h == expectedHash
  | _ => false

private def numE (n : Nat) : Expr := .val (.num (VestaFp.ofNat n))
private def u64E (n : UInt64) : Expr := .val (.u64 n)
private def numV (n : Nat) : Val := .num (VestaFp.ofNat n)
private def u64V (n : UInt64) : Val := .u64 n
private def tVal : Val := .sym "t"

/-- Recursive factorial over `Num`:
`letrec fact (n) = if (= n 0) then 1 else (* n (fact (- n 1))) in (fact arg)`. -/
private def factExpr (n : Nat) : Expr :=
  -- Inside fnBody: var 0 = n, var 1 = fact
  let fnBody : Expr :=
    .if_ (.binop .numEq (.var 0) (numE 0))
      (numE 1)
      (.binop .mul (.var 0) (.app (.var 1) (.binop .sub (.var 0) (numE 1))))
  .letrec fnBody (.app (.var 0) (numE n))

/-- Recursive Fibonacci over `U64`:
`letrec fib (n) = if (< n 2u64) then n else (+ (fib (- n 1u64)) (fib (- n 2u64))) in (fib arg)`. -/
private def fibExpr (n : UInt64) : Expr :=
  -- Inside fnBody: var 0 = n, var 1 = fib
  let fnBody : Expr :=
    .if_ (.binop .lt (.var 0) (u64E 2))
      (.var 0)
      (.binop .add
        (.app (.var 1) (.binop .sub (.var 0) (u64E 1)))
        (.app (.var 1) (.binop .sub (.var 0) (u64E 2))))
  .letrec fnBody (.app (.var 0) (u64E n))

/-- Higher-order curried `map`:
`letrec map (f) = (lambda (xs) (if xs (cons (f (car xs)) ((map f) (cdr xs))) nil)) in body`. -/
private def mapLetrec (body : Expr) : Expr :=
  -- Inside fnBody: var 0 = f, var 1 = map
  -- Inside inner lam: var 0 = xs, var 1 = f, var 2 = map
  let inner : Expr :=
    .if_ (.var 0)
      (.binop .cons
        (.app (.var 1) (.unop .car (.var 0)))
        (.app (.app (.var 2) (.var 1)) (.unop .cdr (.var 0))))
      (.val .nil)
  .letrec (.lam inner) body

/-- Build a proper Lurk list value `[v₁, v₂, ...]`. -/
private def valList (vs : List Val) : Val :=
  vs.foldr .cons .nil

def run : IO Nat := do
  let failed ← IO.mkRef 0
  let check := expect failed
  let fuel : Nat := 20000

  -- 1. Literals, Truthiness, `let`, and Deep Variable Lookup
  check "val: nil evaluates to nil in 1 step"
    (match evalFuel fuel (.val .nil) with
     | .terminal .nil 1 _ => true
     | _ => false)
  check "if: nil is falsy"
    (isTerminal (numV 2) (evalFuel fuel (.if_ (.val .nil) (numE 1) (numE 2))))
  check "if: num 0 is truthy"
    (isTerminal (numV 1) (evalFuel fuel (.if_ (numE 0) (numE 1) (numE 2))))
  check "if: u64 0 is truthy"
    (isTerminal (numV 1) (evalFuel fuel (.if_ (u64E 0) (numE 1) (numE 2))))
  check "if: sym 't is truthy"
    (isTerminal (numV 1) (evalFuel fuel (.if_ (.val tVal) (numE 1) (numE 2))))
  check "if: cons pair is truthy"
    (isTerminal (numV 1)
      (evalFuel fuel (.if_ (.binop .cons (.val .nil) (.val .nil)) (numE 1) (numE 2))))

  let deepLet : Expr :=
    .let_ (numE 10)
      (.let_ (numE 20)
        (.let_ (numE 30)
          (.let_ (numE 40)
            (.binop .add (.binop .add (.var 3) (.var 2)) (.binop .add (.var 1) (.var 0))))))
  check "let: nested 4-deep de Bruijn lookup (10+20+30+40 = 100)"
    (isTerminal (numV 100) (evalFuel fuel deepLet))

  -- 2. Closures, Currying, and Higher-Order Composition
  let incApp : Expr :=
    .app (.lam (.binop .add (.var 0) (numE 1))) (numE 41)
  check "closure: ((lambda (x) (+ x 1)) 41) = 42"
    (isTerminal (numV 42) (evalFuel fuel incApp))

  let curriedSub : Expr :=
    .app (.app (.lam (.lam (.binop .sub (.var 1) (.var 0)))) (numE 10)) (numE 3)
  check "currying: (((lambda (x) (lambda (y) (- x y))) 10) 3) = 7"
    (isTerminal (numV 7) (evalFuel fuel curriedSub))

  -- compose f g x = f (g x); compose (x => x * 2) (x => x + 3) 5 = 16
  let composeE : Expr :=
    .lam (.lam (.lam (.app (.var 2) (.app (.var 1) (.var 0)))))
  let doubleE : Expr := .lam (.binop .mul (.var 0) (numE 2))
  let add3E : Expr := .lam (.binop .add (.var 0) (numE 3))
  let composeTest : Expr :=
    .app (.app (.app composeE doubleE) add3E) (numE 5)
  check "higher-order: (compose (*2) (+3) 5) = 16"
    (isTerminal (numV 16) (evalFuel fuel composeTest))

  -- 3. `letrec` Recursion: Factorial, Fibonacci, Higher-Order `map`
  check "letrec: fact 0 = 1"
    (isTerminal (numV 1) (evalFuel fuel (factExpr 0)))
  check "letrec: fact 5 = 120"
    (isTerminal (numV 120) (evalFuel fuel (factExpr 5)))
  check "letrec: fact 7 = 5040"
    (isTerminal (numV 5040) (evalFuel fuel (factExpr 7)))

  check "letrec: fib 0u64 = 0u64"
    (isTerminal (u64V 0) (evalFuel fuel (fibExpr 0)))
  check "letrec: fib 1u64 = 1u64"
    (isTerminal (u64V 1) (evalFuel fuel (fibExpr 1)))
  check "letrec: fib 8u64 = 21u64"
    (isTerminal (u64V 21) (evalFuel fuel (fibExpr 8)))

  let inputList : Val := valList [numV 1, numV 2, numV 3]
  let expectedMapped : Val := valList [numV 11, numV 12, numV 13]
  let add10E : Expr := .lam (.binop .add (.var 0) (numE 10))
  let mapTest : Expr :=
    mapLetrec (.app (.app (.var 0) add10E) (.val inputList))
  check "letrec higher-order: map (+10) [1, 2, 3] = [11, 12, 13]"
    (isTerminal expectedMapped (evalFuel fuel mapTest))

  -- 4. `Num` and `U64` Arithmetic, Casts, and Comparisons
  check "Num: 0 - 1 = q - 1 (field wraparound)"
    (isTerminal (.num (VestaFp.ofNat (Pasta.q - 1)))
      (evalFuel fuel (.binop .sub (numE 0) (numE 1))))
  check "Num: (1 / 3) * 3 = 1 (field division)"
    (isTerminal (numV 1)
      (evalFuel fuel (.binop .mul (.binop .div (numE 1) (numE 3)) (numE 3))))
  check "Num: 10 / 2 = 5"
    (isTerminal (numV 5) (evalFuel fuel (.binop .div (numE 10) (numE 2))))
  check "Num: (= 7 7) = 't"
    (isTerminal tVal (evalFuel fuel (.binop .numEq (numE 7) (numE 7))))
  check "Num: (= 7 8) = nil"
    (isTerminal .nil (evalFuel fuel (.binop .numEq (numE 7) (numE 8))))

  let u64Max : UInt64 := UInt64.ofNat (2 ^ 64 - 1)
  check "U64: max + 1 = 0 (mod 2^64)"
    (isTerminal (u64V 0) (evalFuel fuel (.binop .add (u64E u64Max) (u64E 1))))
  check "U64: 0 - 1 = max (mod 2^64)"
    (isTerminal (u64V u64Max) (evalFuel fuel (.binop .sub (u64E 0) (u64E 1))))
  check "U64: 6 * 7 = 42"
    (isTerminal (u64V 42) (evalFuel fuel (.binop .mul (u64E 6) (u64E 7))))
  check "U64: 17 / 5 = 3"
    (isTerminal (u64V 3) (evalFuel fuel (.binop .div (u64E 17) (u64E 5))))
  check "U64: 17 % 5 = 2"
    (isTerminal (u64V 2) (evalFuel fuel (.binop .mod (u64E 17) (u64E 5))))
  check "U64: (= 5u64 5u64) = 't"
    (isTerminal tVal (evalFuel fuel (.binop .numEq (u64E 5) (u64E 5))))
  check "U64: (< 3u64 5u64) = 't"
    (isTerminal tVal (evalFuel fuel (.binop .lt (u64E 3) (u64E 5))))
  check "U64: (< 5u64 5u64) = nil"
    (isTerminal .nil (evalFuel fuel (.binop .lt (u64E 5) (u64E 5))))
  check "U64: (<= 5u64 5u64) = 't"
    (isTerminal tVal (evalFuel fuel (.binop .le (u64E 5) (u64E 5))))
  check "U64: (> 6u64 5u64) = 't"
    (isTerminal tVal (evalFuel fuel (.binop .gt (u64E 6) (u64E 5))))
  check "U64: (>= 4u64 5u64) = nil"
    (isTerminal .nil (evalFuel fuel (.binop .ge (u64E 4) (u64E 5))))

  -- Casts
  check "cast: (num 42u64) = 42"
    (isTerminal (numV 42) (evalFuel fuel (.unop .num (u64E 42))))
  check "cast: (u64 (2^64 + 9)) = 9u64 (low 64-bit truncation)"
    (isTerminal (u64V 9)
      (evalFuel fuel (.unop .u64 (.val (.num (VestaFp.ofNat (2 ^ 64 + 9)))))))
  check "cast: (comm (num 123)) = .comm 123"
    (isTerminal (.comm (VestaFp.ofNat 123))
      (evalFuel fuel (.unop .comm (numE 123))))
  check "cast: (num (comm 123)) = .num 123"
    (isTerminal (numV 123)
      (evalFuel fuel (.unop .num (.val (.comm (VestaFp.ofNat 123))))))

  -- 5. `cons`, `car`, `cdr`, `atom`, and `eq`
  check "list: (car nil) = nil"
    (isTerminal .nil (evalFuel fuel (.unop .car (.val .nil))))
  check "list: (cdr nil) = nil"
    (isTerminal .nil (evalFuel fuel (.unop .cdr (.val .nil))))
  check "list: (car (cons 1 2)) = 1"
    (isTerminal (numV 1) (evalFuel fuel (.unop .car (.binop .cons (numE 1) (numE 2)))))
  check "list: (cdr (cons 1 2)) = 2"
    (isTerminal (numV 2) (evalFuel fuel (.unop .cdr (.binop .cons (numE 1) (numE 2)))))
  check "atom: (atom (cons 1 2)) = nil"
    (isTerminal .nil (evalFuel fuel (.unop .atom (.binop .cons (numE 1) (numE 2)))))
  check "atom: (atom nil) = 't"
    (isTerminal tVal (evalFuel fuel (.unop .atom (.val .nil))))
  check "atom: (atom 42) = 't"
    (isTerminal tVal (evalFuel fuel (.unop .atom (numE 42))))
  check "atom: (atom (lambda (x) x)) = 't"
    (isTerminal tVal (evalFuel fuel (.unop .atom (.lam (.var 0)))))
  check "eq: structural equality on pairs"
    (isTerminal tVal
      (evalFuel fuel (.binop .eq
        (.binop .cons (numE 1) (.val (.sym "foo")))
        (.val (.cons (numV 1) (.sym "foo"))))))
  check "eq: distinct numeric types (0 vs 0u64) are not eq"
    (isTerminal .nil (evalFuel fuel (.binop .eq (numE 0) (u64E 0))))

  -- 6. Commitments (`commit`, `hide`, `open`, `secret`, functional commitments)
  let expectedCommit42 : VestaFp := commitHash 0 (numV 42)
  check "commit: (commit 42) matches commitHash 0 42 and records preimage"
    (match evalFuel fuel (.unop .commit (numE 42)) with
     | .terminal (.comm h) _ comms =>
       h == expectedCommit42 && comms.get? h == some (0, numV 42)
     | _ => false)

  check "commit/open: (open (commit 42)) = 42"
    (isTerminal (numV 42) (evalFuel fuel (.unop .open_ (.unop .commit (numE 42)))))
  check "commit/secret: (secret (commit 42)) = 0"
    (isTerminal (numV 0) (evalFuel fuel (.unop .secret (.unop .commit (numE 42)))))

  let hidePair : Expr := .binop .hide (numE 99) (.binop .cons (numE 1) (numE 2))
  check "hide/open: (open (hide 99 (cons 1 2))) = (1 . 2)"
    (isTerminal (.cons (numV 1) (numV 2)) (evalFuel fuel (.unop .open_ hidePair)))
  check "hide/secret: (secret (hide 99 (cons 1 2))) = 99"
    (isTerminal (numV 99) (evalFuel fuel (.unop .secret hidePair)))

  let hideNumCast : Expr := .unop .num (.binop .hide (numE 77) (numE 123))
  check "hide/open via Num cast: (open (num (hide 77 123))) = 123"
    (isTerminal (numV 123) (evalFuel fuel (.unop .open_ hideNumCast)))
  check "hide/secret via Num cast: (secret (num (hide 77 123))) = 77"
    (isTerminal (numV 77) (evalFuel fuel (.unop .secret hideNumCast)))

  -- Pre-seeded external commitment
  let extSec : VestaFp := VestaFp.ofNat 555
  let extVal : Val := .sym "hello"
  let extHash : VestaFp := commitHash extSec extVal
  let initComms : CommMap := ({} : CommMap).insert extHash (extSec, extVal)
  check "pre-seeded initComms: (open (comm h)) recovers 'hello"
    (isTerminal extVal (evalFuel fuel (.unop .open_ (.val (.comm extHash))) initComms))

  -- Functional commitments: ((open (commit (lambda (x) (+ (* x x) 1)))) 6) = 37
  let sqPlus1 : Expr := .lam (.binop .add (.binop .mul (.var 0) (.var 0)) (numE 1))
  let funcCommTest : Expr :=
    .app (.unop .open_ (.unop .commit sqPlus1)) (numE 6)
  check "functional commitment: ((open (commit (lambda (x) (+ (* x x) 1)))) 6) = 37"
    (isTerminal (numV 37) (evalFuel fuel funcCommTest))

  let hiddenFnTest : Expr :=
    .app (.unop .open_ (.binop .hide (numE 12345) (.lam (.binop .add (.var 0) (numE 100))))) (numE 23)
  check "functional commitment (hide): ((open (hide 12345 (lambda (x) (+ x 100)))) 23) = 123"
    (isTerminal (numV 123) (evalFuel fuel hiddenFnTest))

  -- Missing commitment preimage
  let missingH1 : VestaFp := VestaFp.ofNat 999
  let missingH2 : VestaFp := VestaFp.ofNat 888
  check "missingCommitment: (open (comm 999)) returns missingCommitment 999"
    (isMissingComm missingH1 (evalFuel fuel (.unop .open_ (.val (.comm missingH1)))))
  check "missingCommitment: (secret (num 888)) returns missingCommitment 888"
    (isMissingComm missingH2 (evalFuel fuel (.unop .secret (.val (.num missingH2)))))

  -- 7. Deterministic `Cont.error`, `outOfFuel`, Stuttering, and Encoding Checks
  check "error: applying non-function (5 1)"
    (isError (evalFuel fuel (.app (numE 5) (numE 1))))
  check "error: unbound variable (var 0)"
    (isError (evalFuel fuel (.var 0)))
  check "error: unbound variable (var 3)"
    (isError (evalFuel fuel (.var 3)))
  check "error: (car 5)"
    (isError (evalFuel fuel (.unop .car (numE 5))))
  check "error: (cdr 'a)"
    (isError (evalFuel fuel (.unop .cdr (.val (.sym "a")))))
  check "error: (open 'a) is typeError, not missingCommitment"
    (isError (evalFuel fuel (.unop .open_ (.val (.sym "a")))))
  check "error: (secret (cons 1 2)) is typeError, not missingCommitment"
    (isError (evalFuel fuel (.unop .secret (.binop .cons (numE 1) (numE 2)))))
  check "error: (num nil)"
    (isError (evalFuel fuel (.unop .num (.val .nil))))
  check "error: (u64 'a)"
    (isError (evalFuel fuel (.unop .u64 (.val (.sym "a")))))
  check "error: (comm 1u64)"
    (isError (evalFuel fuel (.unop .comm (u64E 1))))
  check "error: Num division by zero (5 / 0)"
    (isError (evalFuel fuel (.binop .div (numE 5) (numE 0))))
  check "error: U64 division by zero (5u64 / 0u64)"
    (isError (evalFuel fuel (.binop .div (u64E 5) (u64E 0))))
  check "error: U64 modulo by zero (5u64 % 0u64)"
    (isError (evalFuel fuel (.binop .mod (u64E 5) (u64E 0))))
  check "error: modulo on Num (5 % 2)"
    (isError (evalFuel fuel (.binop .mod (numE 5) (numE 2))))
  check "error: (< 1 2) on Num"
    (isError (evalFuel fuel (.binop .lt (numE 1) (numE 2))))
  check "error: mixed Num + U64"
    (isError (evalFuel fuel (.binop .add (numE 1) (u64E 2))))
  check "error: mixed (= 1 1u64)"
    (isError (evalFuel fuel (.binop .numEq (numE 1) (u64E 1))))
  check "error: (hide 1u64 2) non-Num secret"
    (isError (evalFuel fuel (.binop .hide (u64E 1) (numE 2))))

  check "outOfFuel: fuel=0 returns outOfFuel"
    (isOutOfFuel (evalFuel 0 (numE 1)))

  -- Stuttering on terminal and error states
  let emptyOracle : CommOracle := fun _ => none
  let termState : State := ⟨.expr (.val (numV 7)), [], .terminal⟩
  check "stutter: CEK.step? fixes terminal state"
    (CEK.step? emptyOracle termState == some termState)
  check "stutter: CEK.step? fixes errorState"
    (CEK.step? emptyOracle State.errorState == some State.errorState)

  -- Symbol hashing sanity (empty, short, multi-limb, multi-block)
  let hEmpty := hashSym ""
  let hT := hashSym "t"
  let hLong1 := hashSym "abcdefghijklmnopqrstuvwxyz0123456789_extra_bytes_for_multi_limb"
  let hLong2 := hashSym "abcdefghijklmnopqrstuvwxyz0123456789_extra_bytes_for_multi_limB"
  let hVeryLong :=
    hashSym (String.intercalate "-" (List.replicate 10 "long_symbol_segment"))
  check "hashSym: distinct symbols produce distinct hashes"
    (hEmpty != hT && hLong1 != hLong2 && hLong1 != hVeryLong && hEmpty != hLong1)

  -- encodeState sanity check
  let encInit := encodeState (State.init (numE 42))
  check "encodeState: State.init (num 42) has expected tags and payload"
    (encInit[0] == VM.Tag.num &&
     encInit[1] == VestaFp.ofNat 42 &&
     encInit[2] == VM.Tag.envEmpty &&
     encInit[3] == 0 &&
     encInit[4] == VM.Tag.outermost &&
     encInit[5] == 0)

  failed.get

end Tests.LurkEval
