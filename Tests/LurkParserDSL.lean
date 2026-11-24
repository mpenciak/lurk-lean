module

public import Lurk.Lang.Parser
public import Lurk.Lang.DSL

/-!
# Lurk Parser and Embedded DSL Tests (`Tests.LurkParserDSL`)

Exercises `Lurk.Lang.Parser`, `Lurk.Lang.Elaborate`, and `Lurk.Lang.DSL`:
- `parseSExpr` / `parseProgram` / `parseAndElaborate` round-trips, comments, dotted pairs,
  `u64`/hex/negative literals, overflow rejection (`≥ 2^64`, `≥ Pasta.q`), and malformed syntax.
- `[lurk_sexp| ...]` and `[lurk| ...]` macros including `$(x)` antiquotations for all
  `ToLurkSExpr` and `ToLurkExpr` instances.
- Exact structural equality between `[lurk| ...]` and `parseAndElaborate "..."` across closures,
  `let`/`let*`/`letrec`, `cond`/`and`/`or`/`begin`, `quote`/`'`, `commit`/`hide`/`open`/`secret`,
  variadic `+`/`*`, `not`/`null?`, eta-expanded operators, and negative literals.
- Static error rejection (`unboundVariable`, `reservedKeyword`, `duplicateParam`, `arityMismatch`,
  `improperList`, `nonLambdaRecursiveBinding`).
-/

public section

namespace Tests.LurkParserDSL

open Lurk
open Lurk.Lang

private def expect (failed : IO.Ref Nat) (name : String) (ok : Bool) : IO Unit := do
  if ok then
    IO.println s!"ok    {name}"
  else
    failed.modify (· + 1)
    IO.println s!"FAIL  {name}"

private local instance {ε α : Type} [BEq ε] [BEq α] : BEq (Except ε α) where
  beq
    | .ok a, .ok b => a == b
    | .error e1, .error e2 => e1 == e2
    | _, _ => false

private def isErr {α β : Type} : Except α β → Bool
  | .error _ => true
  | .ok _ => false

private def isElabErr (expected : ElabError) (src : String) : Bool :=
  match parseProgram src with
  | .error _ => false
  | .ok sexp => elaborate sexp == .error expected

private def isElabErrPred (p : ElabError → Bool) (src : String) : Bool :=
  match parseProgram src with
  | .error _ => false
  | .ok sexp =>
      match elaborate sexp with
      | .error e => p e
      | .ok _ => false

/-- Run all parser, elaborator, and embedded DSL tests. Returns the number of failures. -/
def run : IO Nat := do
  let failed ← IO.mkRef 0
  let check := expect failed

  -- =========================================================================
  -- 1. Parser: atoms, literals, comments, dotted pairs, round-trips
  -- =========================================================================
  check "parseSExpr: nil and () normalize to SExpr.nil"
    (parseSExpr "nil" == .ok .nil && parseSExpr "()" == .ok .nil && parseSExpr "( )" == .ok .nil)

  check "parseSExpr: t and general symbols"
    (parseSExpr "t" == .ok (.sym "t") &&
     parseSExpr "foo" == .ok (.sym "foo") &&
     parseSExpr "-" == .ok (.sym "-") &&
     parseSExpr "-foo" == .ok (.sym "-foo") &&
     parseSExpr "let*" == .ok (.sym "let*") &&
     parseSExpr "null?" == .ok (.sym "null?") &&
     parseSExpr "a.b" == .ok (.sym "a.b") &&
     parseSExpr "<=" == .ok (.sym "<=") &&
     parseSExpr ">=" == .ok (.sym ">="))

  check "parseSExpr: decimal, hex, and negative Num literals"
    (parseSExpr "0" == .ok (.num (VestaFp.ofNat 0)) &&
     parseSExpr "42" == .ok (.num (VestaFp.ofNat 42)) &&
     parseSExpr "0xFF" == .ok (.num (VestaFp.ofNat 255)) &&
     parseSExpr "0xdeadBEEF" == .ok (.num (VestaFp.ofNat 0xdeadBEEF)) &&
     parseSExpr "-0" == .ok (.num (VestaFp.ofNat 0)) &&
     parseSExpr "-42" == .ok (.num (- VestaFp.ofNat 42)) &&
     parseSExpr "-0x10" == .ok (.num (- VestaFp.ofNat 16)))

  check "parseSExpr: U64 decimal and hex literals"
    (parseSExpr "0u64" == .ok (.u64 0) &&
     parseSExpr "42u64" == .ok (.u64 42) &&
     parseSExpr "0xFFu64" == .ok (.u64 255) &&
     parseSExpr "18446744073709551615u64" == .ok (.u64 18446744073709551615) &&
     parseSExpr "0xFFFFFFFFFFFFFFFFu64" == .ok (.u64 0xFFFFFFFFFFFFFFFF))

  check "parseSExpr: boundary Num literals (Pasta.q - 1 and -(Pasta.q - 1))"
    (let qMinus1 := toString (Pasta.q - 1)
     parseSExpr qMinus1 == .ok (.num (VestaFp.ofNat (Pasta.q - 1))) &&
     parseSExpr ("-" ++ qMinus1) == .ok (.num (- VestaFp.ofNat (Pasta.q - 1))))

  check "parseSExpr: comments and whitespace"
    (parseSExpr "; leading comment\n  (+ 1 ; inline comment\n\t2\r\n) ; trailing" ==
      .ok (SExpr.list [.sym "+", .num (VestaFp.ofNat 1), .num (VestaFp.ofNat 2)]))

  check "parseSExpr: quote shorthand"
    (parseSExpr "'x" == .ok (SExpr.list [.sym "quote", .sym "x"]) &&
     parseSExpr "'(1 2)" ==
       .ok (SExpr.list [.sym "quote", SExpr.list [.num (VestaFp.ofNat 1), .num (VestaFp.ofNat 2)]]) &&
     parseSExpr "'(a . b)" ==
       .ok (SExpr.list [.sym "quote", .cons (.sym "a") (.sym "b")]))

  check "parseSExpr: dotted pairs and nested lists"
    (parseSExpr "(1 . 2)" == .ok (.cons (.num (VestaFp.ofNat 1)) (.num (VestaFp.ofNat 2))) &&
     parseSExpr "(1 2 . 3)" ==
       .ok (SExpr.dottedList [.num (VestaFp.ofNat 1), .num (VestaFp.ofNat 2)] (.num (VestaFp.ofNat 3))) &&
     parseSExpr "(1 . nil)" == .ok (SExpr.list [.num (VestaFp.ofNat 1)]) &&
     parseSExpr "((a b) (c . d))" ==
       .ok (SExpr.list [SExpr.list [.sym "a", .sym "b"], .cons (.sym "c") (.sym "d")]))

  -- Pretty-printer round-trip
  let roundTripSamples : List SExpr := [
    .nil,
    .sym "t",
    .sym "foo",
    .num (VestaFp.ofNat 0),
    .num (VestaFp.ofNat 123456),
    .num (- VestaFp.ofNat 7),
    .u64 0,
    .u64 999999999999,
    SExpr.list [.sym "+", .num (VestaFp.ofNat 1), .num (VestaFp.ofNat 2)],
    SExpr.dottedList [.sym "a", .sym "b"] (.sym "c"),
    SExpr.list [.sym "let", SExpr.list [SExpr.list [.sym "x", .u64 5]],
      SExpr.list [.sym "*", .sym "x", .sym "x"]]
  ]
  check "parseSExpr: SExpr.toString round-trip"
    (roundTripSamples.all fun s => parseSExpr (toString s) == .ok s)

  -- parseProgram
  check "parseProgram: single expression is not wrapped in begin"
    (parseProgram "42" == .ok (.num (VestaFp.ofNat 42)))
  check "parseProgram: multiple expressions wrapped in (begin ...)"
    (parseProgram "; first\n1\n; second\n2\n3" ==
      .ok (SExpr.list [.sym "begin", .num (VestaFp.ofNat 1), .num (VestaFp.ofNat 2), .num (VestaFp.ofNat 3)]))
  check "parseProgram: empty or comment-only input rejected"
    (isErr (parseProgram "") && isErr (parseProgram "  ; just a comment\n  "))

  -- Overflow and malformed syntax rejection
  check "parseSExpr: reject U64 overflow (>= 2^64)"
    (isErr (parseSExpr "18446744073709551616u64") &&
     isErr (parseSExpr "0x10000000000000000u64") &&
     isErr (parseSExpr "99999999999999999999999999u64"))

  check "parseSExpr: reject Num overflow (>= Pasta.q and <= -Pasta.q)"
    (let qStr := toString Pasta.q
     let qPlus1Str := toString (Pasta.q + 1)
     isErr (parseSExpr qStr) &&
     isErr (parseSExpr qPlus1Str) &&
     isErr (parseSExpr ("-" ++ qStr)) &&
     isErr (parseSExpr ("-" ++ qPlus1Str)))

  check "parseSExpr: reject malformed dotted pairs and syntax errors"
    (isErr (parseSExpr "(. 1)") &&
     isErr (parseSExpr "(1 .)") &&
     isErr (parseSExpr "(1 . 2 3)") &&
     isErr (parseSExpr "(1 . 2 . 3)") &&
     isErr (parseSExpr "(1 2") &&
     isErr (parseSExpr ")") &&
     isErr (parseSExpr "1 2") &&
     isErr (parseSExpr "42foo") &&
     isErr (parseSExpr "-1u64"))

  -- =========================================================================
  -- 2. Embedded DSL: `[lurk_sexp| ...]` and `ToLurkSExpr` antiquotations
  -- =========================================================================
  check "DSL [lurk_sexp|]: atoms, operators, keywords, literals"
    ([lurk_sexp| nil] == SExpr.nil &&
     [lurk_sexp| ()] == SExpr.nil &&
     [lurk_sexp| t] == SExpr.sym "t" &&
     [lurk_sexp| 42] == SExpr.num (VestaFp.ofNat 42) &&
     [lurk_sexp| 0xFF] == SExpr.num (VestaFp.ofNat 255) &&
     [lurk_sexp| -42] == SExpr.num (- VestaFp.ofNat 42) &&
     [lurk_sexp| 42u64] == SExpr.u64 42 &&
     [lurk_sexp| 0xFFu64] == SExpr.u64 255 &&
     [lurk_sexp| let] == SExpr.sym "let" &&
     [lurk_sexp| let*] == SExpr.sym "let*" &&
     [lurk_sexp| if] == SExpr.sym "if" &&
     [lurk_sexp| else] == SExpr.sym "else" &&
     [lurk_sexp| open] == SExpr.sym "open" &&
     [lurk_sexp| null?] == SExpr.sym "null?" &&
     [lurk_sexp| +] == SExpr.sym "+" &&
     [lurk_sexp| -] == SExpr.sym "-" &&
     [lurk_sexp| <=] == SExpr.sym "<=" &&
     [lurk_sexp| >=] == SExpr.sym ">=")

  check "DSL [lurk_sexp|]: lists, dotted pairs, and quote shorthand"
    ([lurk_sexp| (+ 1 2)] == SExpr.list [.sym "+", .num (VestaFp.ofNat 1), .num (VestaFp.ofNat 2)] &&
     [lurk_sexp| (1 . 2)] == SExpr.cons (.num (VestaFp.ofNat 1)) (.num (VestaFp.ofNat 2)) &&
     [lurk_sexp| (1 2 . 3)] ==
       SExpr.dottedList [.num (VestaFp.ofNat 1), .num (VestaFp.ofNat 2)] (.num (VestaFp.ofNat 3)) &&
     [lurk_sexp| 'foo] == SExpr.list [.sym "quote", .sym "foo"] &&
     [lurk_sexp| 't] == SExpr.list [.sym "quote", .sym "t"] &&
     [lurk_sexp| '(1 2 3)] ==
       SExpr.list [.sym "quote",
         SExpr.list [.num (VestaFp.ofNat 1), .num (VestaFp.ofNat 2), .num (VestaFp.ofNat 3)]] &&
     [lurk_sexp| '(a . b)] == SExpr.list [.sym "quote", .cons (.sym "a") (.sym "b")])

  let sNat : Nat := 77
  let sIntPos : Int := 12
  let sIntNeg : Int := -9
  let sU64 : UInt64 := 12345
  let sFp : VestaFp := VestaFp.ofNat 999
  let sBoolT : Bool := true
  let sBoolF : Bool := false
  let sSub : SExpr := [lurk_sexp| (a b)]
  check "DSL [lurk_sexp|]: antiquotations for all ToLurkSExpr instances"
    ([lurk_sexp| ($(sNat) $(sIntPos) $(sIntNeg) $(sU64) $(sFp) $(sBoolT) $(sBoolF) $(sSub) $((1 + 2 : Nat)))] ==
      SExpr.list [
        .num (VestaFp.ofNat 77),
        .num (VestaFp.ofNat 12),
        .num (- VestaFp.ofNat 9),
        .u64 12345,
        .num (VestaFp.ofNat 999),
        .sym "t",
        .nil,
        SExpr.list [.sym "a", .sym "b"],
        .num (VestaFp.ofNat 3)
      ])

  -- =========================================================================
  -- 3. Embedded DSL: `[lurk| ...]` vs `parseAndElaborate "..."`
  -- =========================================================================
  check "DSL [lurk|] == parseAndElaborate: arithmetic and negative literals"
    (parseAndElaborate "(+ 1 2 3 4)" == .ok [lurk| (+ 1 2 3 4)] &&
     parseAndElaborate "(* 2 3 5)" == .ok [lurk| (* 2 3 5)] &&
     parseAndElaborate "(- 10 3)" == .ok [lurk| (- 10 3)] &&
     parseAndElaborate "(+ -10 3)" == .ok [lurk| (+ -10 3)] &&
     parseAndElaborate "(- -10 -3)" == .ok [lurk| (- -10 -3)] &&
     parseAndElaborate "(/ 20u64 4u64)" == .ok [lurk| (/ 20u64 4u64)] &&
     parseAndElaborate "(% 23u64 5u64)" == .ok [lurk| (% 23u64 5u64)] &&
     parseAndElaborate "(= 1 1)" == .ok [lurk| (= 1 1)] &&
     parseAndElaborate "(< 1u64 2u64)" == .ok [lurk| (< 1u64 2u64)] &&
     parseAndElaborate "(<= 1u64 2u64)" == .ok [lurk| (<= 1u64 2u64)] &&
     parseAndElaborate "(> 2u64 1u64)" == .ok [lurk| (> 2u64 1u64)] &&
     parseAndElaborate "(>= 2u64 1u64)" == .ok [lurk| (>= 2u64 1u64)])

  check "DSL [lurk|] == parseAndElaborate: closures, currying, 0-arg lambda, fn"
    (parseAndElaborate "((lambda (x y z) (+ x (* y z))) 1 2 3)" ==
       .ok [lurk| ((lambda (x y z) (+ x (* y z))) 1 2 3)] &&
     parseAndElaborate "((fn (x) (+ x 1)) 41)" ==
       .ok [lurk| ((fn (x) (+ x 1)) 41)] &&
     parseAndElaborate "(let ((thunk (lambda () 42))) (thunk))" ==
       .ok [lurk| (let ((thunk (lambda () 42))) (thunk))])

  check "DSL [lurk|] == parseAndElaborate: let, let*, multi-body"
    (parseAndElaborate "(let ((x 10) (y (+ x 5))) (+ x y))" ==
       .ok [lurk| (let ((x 10) (y (+ x 5))) (+ x y))] &&
     parseAndElaborate "(let* ((a 2) (b (* a 3)) (c (+ a b))) a b c)" ==
       .ok [lurk| (let* ((a 2) (b (* a 3)) (c (+ a b))) a b c)] &&
     parseAndElaborate "(let () 99)" ==
       .ok [lurk| (let () 99)])

  check "DSL [lurk|] == parseAndElaborate: letrec (factorial and non-lambda RHS)"
    (parseAndElaborate
       "(letrec ((fact (lambda (n) (if (= n 0) 1 (* n (fact (- n 1)))))) (k 5)) (fact k))" ==
       .ok [lurk|
         (letrec ((fact (lambda (n) (if (= n 0) 1 (* n (fact (- n 1)))))) (k 5)) (fact k))])

  check "DSL [lurk|] == parseAndElaborate: cond, and, or, begin"
    (parseAndElaborate "(cond)" == .ok [lurk| (cond)] &&
     parseAndElaborate "(let ((x 2)) (cond ((= x 1) 10) ((= x 2) 20 21) (else 30)))" ==
       .ok [lurk| (let ((x 2)) (cond ((= x 1) 10) ((= x 2) 20 21) (else 30)))] &&
     parseAndElaborate "(and)" == .ok [lurk| (and)] &&
     parseAndElaborate "(and 1 2 3)" == .ok [lurk| (and 1 2 3)] &&
     parseAndElaborate "(or)" == .ok [lurk| (or)] &&
     parseAndElaborate "(or nil 1 2)" == .ok [lurk| (or nil 1 2)] &&
     parseAndElaborate "(begin)" == .ok [lurk| (begin)] &&
     parseAndElaborate "(begin 1 2 3)" == .ok [lurk| (begin 1 2 3)])

  check "DSL [lurk|] == parseAndElaborate: quote, pairs, and commitments"
    (parseAndElaborate "(quote (1 2 . 3))" == .ok [lurk| (quote (1 2 . 3))] &&
     parseAndElaborate "'(a b (c . nil))" == .ok [lurk| '(a b (c . nil))] &&
     parseAndElaborate "'(1 -2 3u64)" == .ok [lurk| '(1 -2 3u64)] &&
     parseAndElaborate "(car (cdr (cons 1 (cons 2 3))))" ==
       .ok [lurk| (car (cdr (cons 1 (cons 2 3))))] &&
     parseAndElaborate "(atom 'foo)" == .ok [lurk| (atom 'foo)] &&
     parseAndElaborate "(eq '(1 2) '(1 2))" == .ok [lurk| (eq '(1 2) '(1 2))] &&
     parseAndElaborate "(let ((c (hide 7 42))) (cons (secret c) (open c)))" ==
       .ok [lurk| (let ((c (hide 7 42))) (cons (secret c) (open c)))] &&
     parseAndElaborate "(let ((c (commit (lambda (x) (+ x 1))))) ((open (comm (num c))) (u64 41)))" ==
       .ok [lurk| (let ((c (commit (lambda (x) (+ x 1))))) ((open (comm (num c))) (u64 41)))])

  check "DSL [lurk|] == parseAndElaborate: not, null?, and shadowing"
    (parseAndElaborate "(not nil)" == .ok [lurk| (not nil)] &&
     parseAndElaborate "(null? '())" == .ok [lurk| (null? '())] &&
     parseAndElaborate "(let ((not (lambda (x) x)) (else t)) (cond (else (not 42))))" ==
       .ok [lurk| (let ((not (lambda (x) x)) (else t)) (cond (else (not 42))))])

  check "DSL [lurk|] == parseAndElaborate: eta-expanded first-class operators"
    (parseAndElaborate "(let ((f +) (g car) (h open)) (cons (f 1 2) (g (cons 3 h))))" ==
       .ok [lurk| (let ((f +) (g car) (h open)) (cons (f 1 2) (g (cons 3 h))))])

  -- `[lurk| ...]` antiquotations for all `ToLurkExpr` instances
  let eNat : Nat := 10
  let eIntNeg : Int := -5
  let eU64 : UInt64 := 7
  let eFp : VestaFp := VestaFp.ofNat 33
  let eBoolT : Bool := true
  let eBoolF : Bool := false
  let eVal : Val := .cons (.num (VestaFp.ofNat 1)) (.num (VestaFp.ofNat 2))
  let eSExp : SExpr := [lurk_sexp| (x y)]
  let eClosed : Expr := [lurk| (lambda (z) (+ z 1))]
  check "DSL [lurk|]: antiquotations for all ToLurkExpr instances"
    ([lurk| (+ $(eNat) $(eIntNeg))] ==
       .binop .add (.val (.num (VestaFp.ofNat 10))) (.val (.num (- VestaFp.ofNat 5))) &&
     [lurk| (+ $(eU64) 1u64)] ==
       .binop .add (.val (.u64 7)) (.val (.u64 1)) &&
     [lurk| (= $(eFp) 33)] ==
       .binop .numEq (.val (.num (VestaFp.ofNat 33))) (.val (.num (VestaFp.ofNat 33))) &&
     [lurk| (if $(eBoolT) 1 $(eBoolF))] ==
       .if_ (.val (.sym "t")) (.val (.num (VestaFp.ofNat 1))) (.val .nil) &&
     [lurk| (car $(eVal))] ==
       .unop .car (.val eVal) &&
     [lurk| (car $(eSExp))] ==
       .unop .car (.val (.cons (.sym "x") (.cons (.sym "y") .nil))) &&
     [lurk| (let ((x 41)) ($(eClosed) x))] ==
       .let_ (.val (.num (VestaFp.ofNat 41))) (.app eClosed (.var 0)) &&
     [lurk| (+ $((1 + 2 : Nat)) 4)] ==
       .binop .add (.val (.num (VestaFp.ofNat 3))) (.val (.num (VestaFp.ofNat 4))))

  -- =========================================================================
  -- 4. Static elaboration error rejection
  -- =========================================================================
  check "elaborate: reject unboundVariable"
    (isElabErr (.unboundVariable "unknown_var") "unknown_var" &&
     isElabErr (.unboundVariable "y") "(let ((x 1)) y)")

  check "elaborate: reject reservedKeyword bindings"
    (isElabErr (.reservedKeyword "let") "(let ((let 1)) 2)" &&
     isElabErr (.reservedKeyword "lambda") "(lambda (lambda) 1)" &&
     isElabErr (.reservedKeyword "if") "(let ((if 1)) 2)" &&
     isElabErr (.reservedKeyword "nil") "(lambda (nil) 1)" &&
     isElabErr (.reservedKeyword "t") "(let ((t 1)) 2)" &&
     isElabErr (.reservedKeyword "quote") "(letrec ((quote (lambda (x) x))) 1)" &&
     isElabErr (.reservedKeyword "let*") "(lambda (let*) 1)")

  check "elaborate: reject duplicateParam"
    (isElabErr (.duplicateParam "x") "(lambda (x y x) x)" &&
     isElabErr (.duplicateParam "a") "(fn (a a) a)")

  check "elaborate: reject arityMismatch"
    (isElabErrPred (fun | .arityMismatch "if" _ _ => true | _ => false) "(if 1 2)" &&
     isElabErrPred (fun | .arityMismatch "car" _ _ => true | _ => false) "(car)" &&
     isElabErrPred (fun | .arityMismatch "car" _ _ => true | _ => false) "(car 1 2)" &&
     isElabErrPred (fun | .arityMismatch "+" _ _ => true | _ => false) "(+ 1)" &&
     isElabErrPred (fun | .arityMismatch "-" _ _ => true | _ => false) "(- 1)" &&
     isElabErrPred (fun | .arityMismatch "-" _ _ => true | _ => false) "(- 1 2 3)" &&
     isElabErrPred (fun | .arityMismatch "quote" _ _ => true | _ => false) "(quote)" &&
     isElabErrPred (fun | .arityMismatch "quote" _ _ => true | _ => false) "(quote 1 2)" &&
     isElabErrPred (fun | .arityMismatch "not" _ _ => true | _ => false) "(not 1 2)" &&
     isElabErrPred (fun | .arityMismatch "lambda" _ _ => true | _ => false) "(lambda (x))")

  check "elaborate: reject improperList"
    (isElabErr (.improperList "+") "(+ 1 . 2)" &&
     isElabErr (.improperList "lambda") "(lambda (x . y) x)" &&
     isElabErr (.improperList "let") "(let ((x 1) . (y 2)) x)" &&
     isElabErr (.improperList "begin") "(begin 1 . 2)" &&
     isElabErr (.improperList "and") "(and 1 . 2)" &&
     isElabErr (.improperList "or") "(or 1 . 2)" &&
     isElabErr (.improperList "cond") "(cond (t 1) . (else 2))")

  check "elaborate: reject nonLambdaRecursiveBinding"
    (isElabErr (.nonLambdaRecursiveBinding "x") "(letrec ((x (+ x 1))) x)" &&
     isElabErr (.nonLambdaRecursiveBinding "a") "(letrec ((a (cons 1 a))) a)")

  -- =========================================================================
  -- 5. AUD-32: ShortSyms enforcement (<= 93 UTF-8 bytes) in parser & elaborator
  -- =========================================================================
  let sym93 := String.ofList (List.replicate 93 'a')
  let sym94 := String.ofList (List.replicate 94 'a')
  let sym200 := String.ofList (List.replicate 200 'a')
  check "AUD-32 parseSExpr: accept 93-byte boundary symbol"
    (parseSExpr sym93 == .ok (.sym sym93) &&
     parseAndElaborate ("'" ++ sym93) == .ok (.val (.sym sym93)))
  check "AUD-32 parseSExpr: reject 94-byte and 200-byte symbols"
    (isErr (parseSExpr sym94) &&
     isErr (parseSExpr sym200) &&
     isErr (parseSExpr ("'" ++ sym94)) &&
     isErr (parseAndElaborate ("'" ++ sym200)))
  check "AUD-32 elaborate: reject >93-byte symbols on direct SExpr input"
    (elaborate (SExpr.list [.sym "quote", .sym sym94]) == .error (.symbolTooLong sym94 94) &&
     elaborate (SExpr.list [.sym "quote", .sym sym200]) == .error (.symbolTooLong sym200 200) &&
     elaborate (.sym sym94) == .error (.symbolTooLong sym94 94) &&
     elaborate (SExpr.list [.sym "let", SExpr.list [SExpr.list [.sym sym94, .num 1]], .sym sym94]) ==
       .error (.symbolTooLong sym94 94))

  failed.get

end Tests.LurkParserDSL
