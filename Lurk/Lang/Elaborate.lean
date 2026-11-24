module

public import Lurk.Lang.AST

/-!
# Surface S-Expression Elaborator (`Lurk.Lang.Elaborate`)

Shared parameterized elaborator lowering surface S-expressions (`SurfaceSExpr Hole`)
to the core curried, de Bruijn-indexed `Expr` AST (or to Lean syntax terms for the
`[lurk| ...]` embedded DSL). Implements every desugaring, currying, lexical resolution,
and static validation rule in `docs/lurk-design.md` Sections 3.3 and 4.2.
-/

@[expose] public section

namespace Lurk.Lang

open Lurk

/-- Surface S-expression parameterized by an antiquotation/splice `Hole` type.
    Use `Hole = Empty` for parsed `.lurk` source (`SExpr`), and `Hole = TSyntax \`term`
    for the `[lurk| ...]` embedded Lean DSL. -/
inductive SurfaceSExpr (Hole : Type) where
  | nil
  | sym (name : String)
  | num (val : VestaFp)
  | u64 (val : UInt64)
  | cons (car cdr : SurfaceSExpr Hole)
  | hole (h : Hole)
  deriving Repr, Inhabited

namespace SurfaceSExpr

/-- Construct a symbol while preserving the `"nil" ↦ .nil` normalization invariant. -/
def mkSym {Hole : Type} (s : String) : SurfaceSExpr Hole :=
  if s == "nil" then .nil else .sym s

/-- Build a proper `nil`-terminated list from elements. -/
def list {Hole : Type} (xs : List (SurfaceSExpr Hole)) : SurfaceSExpr Hole :=
  xs.foldr .cons .nil

/-- Build a (possibly improper) dotted list ending with `tail`. -/
def dottedList {Hole : Type} (init : List (SurfaceSExpr Hole)) (tail : SurfaceSExpr Hole) :
    SurfaceSExpr Hole :=
  init.foldr .cons tail

/-- Embed a ground `SExpr` into `SurfaceSExpr Empty`. -/
def ofSExpr : SExpr → SurfaceSExpr Empty
  | .nil => .nil
  | .sym name => mkSym name
  | .num v => .num v
  | .u64 u => .u64 u
  | .cons a d => .cons (ofSExpr a) (ofSExpr d)

/-- Unpack a proper `nil`-terminated `SurfaceSExpr` list, or return `none` if improper. -/
def toProperList? {Hole : Type} : SurfaceSExpr Hole → Option (List (SurfaceSExpr Hole))
  | .nil => some []
  | .cons a d => (toProperList? d).map (a :: ·)
  | _ => none

end SurfaceSExpr

/-- Static elaboration errors reported by `elaborateSurface` and `elaborate`. -/
inductive ElabError where
  | unboundVariable (name : String)
  | reservedKeyword (name : String)
  | duplicateParam (name : String)
  | invalidParam (msg : String)
  | arityMismatch (form : String) (expected : String) (got : Nat)
  | improperList (form : String)
  | nonLambdaRecursiveBinding (name : String)
  | variableDepthExceeded (name : String) (idx : Nat)
  | symbolTooLong (name : String) (byteSize : Nat)
  | invalidForm (msg : String)
  | quoteHole
  deriving Repr, DecidableEq

namespace ElabError

/-- Human-readable error message for `ElabError`. -/
def toString : ElabError → String
  | .unboundVariable name => s!"unbound variable '{name}'"
  | .reservedKeyword name => s!"reserved keyword '{name}' cannot be bound as a variable or parameter"
  | .duplicateParam name => s!"duplicate parameter '{name}'"
  | .invalidParam msg => s!"invalid parameter: {msg}"
  | .arityMismatch form expected got =>
      s!"arity mismatch in '{form}': expected {expected} argument(s), got {got}"
  | .improperList form => s!"improper (dotted) list in '{form}'"
  | .nonLambdaRecursiveBinding name =>
      s!"recursive letrec binding '{name}' must have a lambda/fn right-hand side"
  | .variableDepthExceeded name idx =>
      s!"variable '{name}' exceeds maximum de Bruijn depth 2^32 (got {idx})"
  | .symbolTooLong name byteSize =>
      s!"symbol '{name}' exceeds maximum length of {maxSymUtf8Bytes} UTF-8 bytes (got {byteSize})"
  | .invalidForm msg => s!"invalid form: {msg}"
  | .quoteHole => "cannot splice a hole inside 'quote'"

instance : ToString ElabError := ⟨ElabError.toString⟩

end ElabError

/-- Convert a `SurfaceSExpr Hole` structurally into a runtime `Val`, rejecting splice holes and
    symbols exceeding `maxSymUtf8Bytes` (93 UTF-8 bytes, `D65` / `AUD-32`). -/
def SurfaceSExpr.toVal {Hole : Type} : SurfaceSExpr Hole → Except ElabError Val
  | .nil => .ok .nil
  | .sym name =>
      if name == "nil" then .ok .nil
      else if name.utf8ByteSize > maxSymUtf8Bytes then
        .error (.symbolTooLong name name.utf8ByteSize)
      else .ok (.sym name)
  | .num v => .ok (.num v)
  | .u64 u => .ok (.u64 u)
  | .cons a d => do
      let va ← a.toVal
      let vd ← d.toVal
      .ok (.cons va vd)
  | .hole _ => .error .quoteHole

/-- Abstract AST builder interface shared by runtime `Expr` elaboration (`Hole = Empty`)
    and compile-time `[lurk| ...]` Lean DSL elaboration (`Hole = TSyntax \`term`). -/
structure ExprBuilder (Hole Result : Type) where
  mkVal    : Val → Result
  mkVar    : Nat → Result
  mkLam    : Result → Result
  mkApp    : Result → Result → Result
  mkLet    : Result → Result → Result
  mkLetrec : Result → Result → Result
  mkIf     : Result → Result → Result → Result
  mkUnop   : Op1 → Result → Result
  mkBinop  : Op2 → Result → Result → Result
  mkHole   : Hole → Result

/-- Concrete `ExprBuilder` targeting `Expr` with no splice holes. -/
def ExprBuilder.expr : ExprBuilder Empty Expr where
  mkVal    := Expr.val
  mkVar    := Expr.var
  mkLam    := Expr.lam
  mkApp    := Expr.app
  mkLet    := Expr.let_
  mkLetrec := Expr.letrec
  mkIf     := Expr.if_
  mkUnop   := Expr.unop
  mkBinop  := Expr.binop
  mkHole   := Empty.elim

/-- Maximum allowed de Bruijn index (`2^32 < Pasta.q`), ensuring `VestaFp.ofNat idx` never wraps. -/
def maxVarDepth : Nat := 2 ^ 32

/-- Reserved keywords that cannot be bound as variable or parameter names. -/
def isReservedKeyword (s : String) : Bool :=
  match s with
  | "quote" | "lambda" | "fn" | "let" | "let*" | "letrec"
  | "if" | "begin" | "and" | "or" | "cond" | "nil" | "t" => true
  | _ => false

/-- Look up a variable name in the lexical context, returning its innermost de Bruijn index. -/
def lookupCtx (ctx : List (Option String)) (name : String) : Option Nat :=
  go ctx 0
where
  go : List (Option String) → Nat → Option Nat
    | [], _ => none
    | some n :: rest, idx => if n == name then some idx else go rest (idx + 1)
    | none :: rest, idx => go rest (idx + 1)

/-- Whether `name` is currently lexically bound (shadowing any built-in or keyword-like form). -/
def isShadowed (ctx : List (Option String)) (name : String) : Bool :=
  (lookupCtx ctx name).isSome

/-- Validate that a surface expression is a bindable symbol name (not a reserved keyword and
    within `maxSymUtf8Bytes` UTF-8 bytes, `D65` / `AUD-32`). -/
def validateBindableName {Hole : Type} : SurfaceSExpr Hole → Except ElabError String
  | .nil => .error (.reservedKeyword "nil")
  | .sym name =>
      if isReservedKeyword name then .error (.reservedKeyword name)
      else if name.utf8ByteSize > maxSymUtf8Bytes then
        .error (.symbolTooLong name name.utf8ByteSize)
      else .ok name
  | .num _ => .error (.invalidParam "expected symbol, got number")
  | .u64 _ => .error (.invalidParam "expected symbol, got u64")
  | .cons _ _ => .error (.invalidParam "expected symbol, got list")
  | .hole _ => .error (.invalidParam "expected symbol, got splice hole")

/-- Validate a `lambda`/`fn` parameter list: proper list of distinct bindable symbols. -/
def validateParams {Hole : Type} (form : String) (s : SurfaceSExpr Hole) :
    Except ElabError (List String) :=
  go s []
where
  go : SurfaceSExpr Hole → List String → Except ElabError (List String)
    | .nil, acc => .ok acc.reverse
    | .cons p rest, acc => do
        let name ← validateBindableName p
        if acc.contains name then
          .error (.duplicateParam name)
        else
          go rest (name :: acc)
    | _, _ => .error (.improperList form)

/-- Check whether `x` appears as a symbol in a `SurfaceSExpr` parameter list. -/
def symInParamList {Hole : Type} (x : String) : SurfaceSExpr Hole → Bool
  | .cons (.sym p) rest => p == x || symInParamList x rest
  | .cons _ rest => symInParamList x rest
  | _ => false

mutual
  /-- Determine whether variable `x` occurs free in a surface S-expression `s`,
      respecting `quote` and lexical shadowing by `lambda`, `fn`, `let`, `let*`, and `letrec`. -/
  def isFreeIn {Hole : Type} (x : String) : SurfaceSExpr Hole → Bool
    | .nil | .num _ | .u64 _ | .hole _ => false
    | .sym name => name == x
    | .cons (.sym "quote") _ => false
    | .cons (.sym "lambda") (.cons params bodies) =>
        if symInParamList x params then false else isFreeIn x bodies
    | .cons (.sym "fn") (.cons params bodies) =>
        if symInParamList x params then false else isFreeIn x bodies
    | .cons (.sym "let") (.cons bindings bodies) =>
        isFreeInLet x bindings bodies
    | .cons (.sym "let*") (.cons bindings bodies) =>
        isFreeInLet x bindings bodies
    | .cons (.sym "letrec") (.cons bindings bodies) =>
        isFreeInLetrec x bindings bodies
    | .cons head tail =>
        isFreeIn x head || isFreeIn x tail
  termination_by s => sizeOf s

  /-- Free-variable check for sequential `let` / `let*` bindings and body. -/
  def isFreeInLet {Hole : Type} (x : String) (bindings bodies : SurfaceSExpr Hole) : Bool :=
    match bindings with
    | .nil => isFreeIn x bodies
    | .cons (.cons (.sym v) (.cons rhs .nil)) rest =>
        if isFreeIn x rhs then true
        else if v == x then false
        else isFreeInLet x rest bodies
    | .cons b rest =>
        isFreeIn x b || isFreeInLet x rest bodies
    | other => isFreeIn x other || isFreeIn x bodies
  termination_by sizeOf bindings + sizeOf bodies + 1

  /-- Free-variable check for sequential `letrec` bindings and body. -/
  def isFreeInLetrec {Hole : Type} (x : String) (bindings bodies : SurfaceSExpr Hole) : Bool :=
    match bindings with
    | .nil => isFreeIn x bodies
    | .cons (.cons (.sym v) (.cons rhs .nil)) rest =>
        if v == x then false
        else if isFreeIn x rhs then true
        else isFreeInLetrec x rest bodies
    | .cons b rest =>
        isFreeIn x b || isFreeInLetrec x rest bodies
    | other => isFreeIn x other || isFreeIn x bodies
  termination_by sizeOf bindings + sizeOf bodies + 1
end

/-- Report `improperList` if `tail` is not a proper list, or `arityMismatch` with its length. -/
def improperOrArity {Hole : Type} (form expected : String) (tail : SurfaceSExpr Hole) :
    ElabError :=
  match tail.toProperList? with
  | none => .improperList form
  | some xs => .arityMismatch form expected xs.length

mutual
  /-- Core parameterized elaborator translating `SurfaceSExpr Hole` into `Result`
      under lexical environment `ctx`. -/
  def elaborateSurface {Hole Result : Type} (b : ExprBuilder Hole Result)
      (ctx : List (Option String)) (s : SurfaceSExpr Hole) : Except ElabError Result :=
    match s with
    | .nil => .ok (b.mkVal .nil)
    | .num x => .ok (b.mkVal (.num x))
    | .u64 u => .ok (b.mkVal (.u64 u))
    | .hole h => .ok (b.mkHole h)
    | .sym "nil" => .ok (b.mkVal .nil)
    | .sym "t" => .ok (b.mkVal (.sym "t"))
    | .sym name =>
        if name.utf8ByteSize > maxSymUtf8Bytes then
          .error (.symbolTooLong name name.utf8ByteSize)
        else
          match lookupCtx ctx name with
        | some idx =>
            if idx >= maxVarDepth then .error (.variableDepthExceeded name idx)
            else .ok (b.mkVar idx)
        | none =>
            match Op1.ofName? name with
            | some op => .ok (b.mkLam (b.mkUnop op (b.mkVar 0)))
            | none =>
                match Op2.ofName? name with
                | some op => .ok (b.mkLam (b.mkLam (b.mkBinop op (b.mkVar 1) (b.mkVar 0))))
                | none => .error (.unboundVariable name)
    | .cons head tail =>
        match head with
        | .sym "quote" =>
            match tail with
            | .cons d .nil => do
                let v ← d.toVal
                .ok (b.mkVal v)
            | _ => .error (improperOrArity "quote" "1" tail)
        | .sym "lambda" =>
            match tail with
            | .cons paramsSExpr (.cons b1 brest) => do
                let params ← validateParams "lambda" paramsSExpr
                let fnBody ← elabLambdaBody b "lambda" ctx params (.cons b1 brest)
                .ok (b.mkLam fnBody)
            | _ => .error (improperOrArity "lambda" "at least 2 (params and body)" tail)
        | .sym "fn" =>
            match tail with
            | .cons paramsSExpr (.cons b1 brest) => do
                let params ← validateParams "fn" paramsSExpr
                let fnBody ← elabLambdaBody b "fn" ctx params (.cons b1 brest)
                .ok (b.mkLam fnBody)
            | _ => .error (improperOrArity "fn" "at least 2 (params and body)" tail)
        | .sym "let" =>
            match tail with
            | .cons bindingsSExpr (.cons b1 brest) =>
                elabLetBindings b "let" ctx bindingsSExpr (.cons b1 brest)
            | _ => .error (improperOrArity "let" "at least 2 (bindings and body)" tail)
        | .sym "let*" =>
            match tail with
            | .cons bindingsSExpr (.cons b1 brest) =>
                elabLetBindings b "let*" ctx bindingsSExpr (.cons b1 brest)
            | _ => .error (improperOrArity "let*" "at least 2 (bindings and body)" tail)
        | .sym "letrec" =>
            match tail with
            | .cons bindingsSExpr (.cons b1 brest) =>
                elabLetrecBindings b ctx bindingsSExpr (.cons b1 brest)
            | _ => .error (improperOrArity "letrec" "at least 2 (bindings and body)" tail)
        | .sym "if" =>
            match tail with
            | .cons c (.cons t (.cons e .nil)) => do
                let c' ← elaborateSurface b ctx c
                let t' ← elaborateSurface b ctx t
                let e' ← elaborateSurface b ctx e
                .ok (b.mkIf c' t' e')
            | _ => .error (improperOrArity "if" "3" tail)
        | .sym "begin" => elabBegin b "begin" ctx tail
        | .sym "and" => elabAnd b ctx tail
        | .sym "or" => elabOr b ctx tail
        | .sym "cond" => elabCond b ctx tail
        | .sym name =>
            if !isShadowed ctx name && (name == "not" || name == "null?") then
              match tail with
              | .cons e .nil => do
                  let e' ← elaborateSurface b ctx e
                  .ok (b.mkIf e' (b.mkVal .nil) (b.mkVal (.sym "t")))
              | _ => .error (improperOrArity name "1" tail)
            else if !isShadowed ctx name then
              match Op1.ofName? name with
              | some op =>
                  match tail with
                  | .cons a .nil => do
                      let a' ← elaborateSurface b ctx a
                      .ok (b.mkUnop op a')
                  | _ => .error (improperOrArity name "1" tail)
              | none =>
                  match Op2.ofName? name with
                  | some op =>
                      if op == .add || op == .mul then
                        match tail with
                        | .cons a1 (.cons a2 rest) => do
                            let e1 ← elaborateSurface b ctx a1
                            let e2 ← elaborateSurface b ctx a2
                            elabBinopChain b name op ctx (b.mkBinop op e1 e2) rest
                        | _ => .error (improperOrArity name "at least 2" tail)
                      else
                        match tail with
                        | .cons a1 (.cons a2 .nil) => do
                            let e1 ← elaborateSurface b ctx a1
                            let e2 ← elaborateSurface b ctx a2
                            .ok (b.mkBinop op e1 e2)
                        | _ => .error (improperOrArity name "2" tail)
                  | none => do
                      let fn ← elaborateSurface b ctx (.sym name)
                      elabAppArgs b name ctx fn tail
            else do
              let fn ← elaborateSurface b ctx (.sym name)
              elabAppArgs b name ctx fn tail
        | otherHead => do
            let fn ← elaborateSurface b ctx otherHead
            elabAppArgs b "application" ctx fn tail
  termination_by sizeOf s

  /-- Elaborate the body inside the outermost `.lam` of a `lambda`/`fn` (shared by `lambda`,
      `fn`, and `letrec` recursive lambda RHS). -/
  def elabLambdaBody {Hole Result : Type} (b : ExprBuilder Hole Result) (form : String)
      (ctx : List (Option String)) (params : List String) (bodies : SurfaceSExpr Hole) :
      Except ElabError Result :=
    match params with
    | [] => elabBegin b form (none :: ctx) bodies
    | p1 :: rest => do
        let innerCtx := (p1 :: rest).foldl (fun c p => some p :: c) ctx
        let innerBody ← elabBegin b form innerCtx bodies
        .ok (rest.foldr (fun _ acc => b.mkLam acc) innerBody)
  termination_by sizeOf bodies + 1

  /-- Elaborate a `(begin ...)` sequence of expressions. -/
  def elabBegin {Hole Result : Type} (b : ExprBuilder Hole Result) (form : String)
      (ctx : List (Option String)) (bodies : SurfaceSExpr Hole) : Except ElabError Result :=
    match bodies with
    | .nil => .ok (b.mkVal .nil)
    | .cons e .nil => elaborateSurface b ctx e
    | .cons e rest => do
        let e' ← elaborateSurface b ctx e
        let rest' ← elabBegin b form (none :: ctx) rest
        .ok (b.mkLet e' rest')
    | _ => .error (.improperList form)
  termination_by sizeOf bodies

  /-- Elaborate sequential `let` / `let*` bindings followed by body expressions. -/
  def elabLetBindings {Hole Result : Type} (b : ExprBuilder Hole Result) (form : String)
      (ctx : List (Option String)) (bindings bodies : SurfaceSExpr Hole) :
      Except ElabError Result :=
    match bindings with
    | .nil => elabBegin b form ctx bodies
    | .cons binding restBindings =>
        match binding with
        | .cons varSExpr (.cons rhs .nil) => do
            let name ← validateBindableName varSExpr
            let rhs' ← elaborateSurface b ctx rhs
            let body' ← elabLetBindings b form (some name :: ctx) restBindings bodies
            .ok (b.mkLet rhs' body')
        | _ =>
            match binding.toProperList? with
            | none => .error (.improperList form)
            | some _ => .error (.invalidForm s!"{form} binding must have form (var expr)")
    | _ => .error (.improperList form)
  termination_by sizeOf bindings + sizeOf bodies + 1

  /-- Elaborate sequential `letrec` bindings followed by body expressions. -/
  def elabLetrecBindings {Hole Result : Type} (b : ExprBuilder Hole Result)
      (ctx : List (Option String)) (bindings bodies : SurfaceSExpr Hole) :
      Except ElabError Result :=
    match bindings with
    | .nil => elabBegin b "letrec" ctx bodies
    | .cons binding restBindings =>
        match binding with
        | .cons varSExpr (.cons rhs .nil) => do
            let name ← validateBindableName varSExpr
            match rhs with
            | .cons (.sym "lambda") lamTail =>
                match lamTail with
                | .cons paramsSExpr (.cons lb1 lbrest) => do
                    let params ← validateParams "lambda" paramsSExpr
                    let fnBody ← elabLambdaBody b "lambda" (some name :: ctx) params (.cons lb1 lbrest)
                    let body' ← elabLetrecBindings b (some name :: ctx) restBindings bodies
                    .ok (b.mkLetrec fnBody body')
                | _ => .error (improperOrArity "lambda" "at least 2 (params and body)" lamTail)
            | .cons (.sym "fn") lamTail =>
                match lamTail with
                | .cons paramsSExpr (.cons lb1 lbrest) => do
                    let params ← validateParams "fn" paramsSExpr
                    let fnBody ← elabLambdaBody b "fn" (some name :: ctx) params (.cons lb1 lbrest)
                    let body' ← elabLetrecBindings b (some name :: ctx) restBindings bodies
                    .ok (b.mkLetrec fnBody body')
                | _ => .error (improperOrArity "fn" "at least 2 (params and body)" lamTail)
            | otherRhs =>
                if isFreeIn name otherRhs then
                  .error (.nonLambdaRecursiveBinding name)
                else do
                  let rhs' ← elaborateSurface b ctx otherRhs
                  let body' ← elabLetrecBindings b (some name :: ctx) restBindings bodies
                  .ok (b.mkLet rhs' body')
        | _ =>
            match binding.toProperList? with
            | none => .error (.improperList "letrec")
            | some _ => .error (.invalidForm "letrec binding must have form (var expr)")
    | _ => .error (.improperList "letrec")
  termination_by sizeOf bindings + sizeOf bodies + 1

  /-- Elaborate `(and ...)`. -/
  def elabAnd {Hole Result : Type} (b : ExprBuilder Hole Result)
      (ctx : List (Option String)) (args : SurfaceSExpr Hole) : Except ElabError Result :=
    match args with
    | .nil => .ok (b.mkVal (.sym "t"))
    | .cons e .nil => elaborateSurface b ctx e
    | .cons e rest => do
        let e' ← elaborateSurface b ctx e
        let rest' ← elabAnd b ctx rest
        .ok (b.mkIf e' rest' (b.mkVal .nil))
    | _ => .error (.improperList "and")
  termination_by sizeOf args

  /-- Elaborate `(or ...)`. -/
  def elabOr {Hole Result : Type} (b : ExprBuilder Hole Result)
      (ctx : List (Option String)) (args : SurfaceSExpr Hole) : Except ElabError Result :=
    match args with
    | .nil => .ok (b.mkVal .nil)
    | .cons e .nil => elaborateSurface b ctx e
    | .cons e rest => do
        let e' ← elaborateSurface b ctx e
        let rest' ← elabOr b (none :: ctx) rest
        .ok (b.mkLet e' (b.mkIf (b.mkVar 0) (b.mkVar 0) rest'))
    | _ => .error (.improperList "or")
  termination_by sizeOf args

  /-- Elaborate `(cond ...)`. -/
  def elabCond {Hole Result : Type} (b : ExprBuilder Hole Result)
      (ctx : List (Option String)) (clauses : SurfaceSExpr Hole) : Except ElabError Result :=
    match clauses with
    | .nil => .ok (b.mkVal .nil)
    | .cons clause rest =>
        match clause with
        | .cons (.sym "else") (.cons b1 brest) =>
            match rest with
            | .nil =>
                if !isShadowed ctx "else" then
                  elabBegin b "cond" ctx (.cons b1 brest)
                else do
                  let c' ← elaborateSurface b ctx (.sym "else")
                  let t' ← elabBegin b "cond" ctx (.cons b1 brest)
                  .ok (b.mkIf c' t' (b.mkVal .nil))
            | r => do
                let c' ← elaborateSurface b ctx (.sym "else")
                let t' ← elabBegin b "cond" ctx (.cons b1 brest)
                let e' ← elabCond b ctx r
                .ok (b.mkIf c' t' e')
        | .cons c (.cons b1 brest) => do
            let c' ← elaborateSurface b ctx c
            let t' ← elabBegin b "cond" ctx (.cons b1 brest)
            let e' ← elabCond b ctx rest
            .ok (b.mkIf c' t' e')
        | _ =>
            match clause.toProperList? with
            | none => .error (.improperList "cond")
            | some _ => .error (.invalidForm "cond clause must have form (test body ...)")
    | _ => .error (.improperList "cond")
  termination_by sizeOf clauses

  /-- Left-associate remaining arguments of variadic `+` or `*`. -/
  def elabBinopChain {Hole Result : Type} (b : ExprBuilder Hole Result) (form : String)
      (op : Op2) (ctx : List (Option String)) (acc : Result) (rest : SurfaceSExpr Hole) :
      Except ElabError Result :=
    match rest with
    | .nil => .ok acc
    | .cons a tail => do
        let e ← elaborateSurface b ctx a
        elabBinopChain b form op ctx (b.mkBinop op acc e) tail
    | _ => .error (.improperList form)
  termination_by sizeOf rest

  /-- Elaborate general function application arguments `(f)` or `(f a₁ ... aₙ)`. -/
  def elabAppArgs {Hole Result : Type} (b : ExprBuilder Hole Result) (form : String)
      (ctx : List (Option String)) (fn : Result) (args : SurfaceSExpr Hole) :
      Except ElabError Result :=
    match args with
    | .nil => .ok (b.mkApp fn (b.mkVal .nil))
    | .cons a rest => do
        let arg ← elaborateSurface b ctx a
        elabAppArgsRest b form ctx (b.mkApp fn arg) rest
    | _ => .error (.improperList form)
  termination_by sizeOf args

  /-- Left-nest remaining arguments of a multi-argument function application. -/
  def elabAppArgsRest {Hole Result : Type} (b : ExprBuilder Hole Result) (form : String)
      (ctx : List (Option String)) (acc : Result) (args : SurfaceSExpr Hole) :
      Except ElabError Result :=
    match args with
    | .nil => .ok acc
    | .cons a rest => do
        let arg ← elaborateSurface b ctx a
        elabAppArgsRest b form ctx (b.mkApp acc arg) rest
    | _ => .error (.improperList form)
  termination_by sizeOf args
end

/-- Elaborate a ground surface `SExpr` into a core de Bruijn `Expr` under an empty context. -/
def elaborate (s : SExpr) : Except ElabError Expr :=
  elaborateSurface ExprBuilder.expr [] (SurfaceSExpr.ofSExpr s)

/-- Elaborate a ground surface `SExpr` into a core de Bruijn `Expr` under an explicit lexical context. -/
def elaborateInCtx (ctx : List (Option String)) (s : SExpr) : Except ElabError Expr :=
  elaborateSurface ExprBuilder.expr ctx (SurfaceSExpr.ofSExpr s)

end Lurk.Lang
