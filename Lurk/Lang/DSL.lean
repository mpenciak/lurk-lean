module

public import Lean
public import Lurk.Lang.SExpr
public import Lurk.Lang.AST
public import Lurk.Lang.Elaborate
public meta import Lurk.Field.Reference
public meta import Lurk.Field.Limbs4
public meta import Lurk.Field.Pasta
public meta import Lurk.Lang.SExpr
public meta import Lurk.Lang.AST
public meta import Lurk.Lang.Elaborate

/-!
# Embedded Lurk Lean DSL (`Lurk.Lang.DSL`)

Provides the `lurk_sexp` syntax category, `[lurk_sexp| ...]` (`: SExpr`) macro, and
`[lurk| ...]` (`: Expr`) compile-time elaborator with `$(t)` antiquotations, backed by
the shared `Lurk.Lang.elaborateSurface` elaborator (`Lurk/Lang/Elaborate.lean`).
See `docs/lurk-design.md` Section 3.3 (decisions D53, D54, D55).
-/

@[expose] public section

namespace Lurk.Lang

open Lean
open Lurk

/-! ## Antiquotation typeclasses (`ToLurkSExpr`, `ToLurkExpr`) -/

/-- Conversion from Lean values into surface Lurk `SExpr` for `$(t)` splices inside
    `[lurk_sexp| ...]`. -/
class ToLurkSExpr (α : Type) where
  toLurkSExpr : α → SExpr

instance : ToLurkSExpr SExpr where
  toLurkSExpr s := s

instance : ToLurkSExpr VestaFp where
  toLurkSExpr v := .num v

instance : ToLurkSExpr UInt64 where
  toLurkSExpr u := .u64 u

instance : ToLurkSExpr Nat where
  toLurkSExpr n := .num (VestaFp.ofNat n)

instance : ToLurkSExpr Int where
  toLurkSExpr
    | .ofNat n => .num (VestaFp.ofNat n)
    | .negSucc n => .num (- VestaFp.ofNat (n + 1))

instance : ToLurkSExpr Bool where
  toLurkSExpr
    | true => .sym "t"
    | false => .nil

/-- Conversion from Lean values into core Lurk `Expr` for `$(t)` splices inside
    `[lurk| ...]`. Spliced `Expr`s are assumed closed (`Expr.Closed`). -/
class ToLurkExpr (α : Type) where
  toLurkExpr : α → Expr

instance : ToLurkExpr Expr where
  toLurkExpr e := e

instance : ToLurkExpr Val where
  toLurkExpr v := .val v

instance : ToLurkExpr VestaFp where
  toLurkExpr v := .val (.num v)

instance : ToLurkExpr UInt64 where
  toLurkExpr u := .val (.u64 u)

instance : ToLurkExpr Nat where
  toLurkExpr n := .val (.num (VestaFp.ofNat n))

instance : ToLurkExpr Int where
  toLurkExpr
    | .ofNat n => .val (.num (VestaFp.ofNat n))
    | .negSucc n => .val (.num (- VestaFp.ofNat (n + 1)))

instance : ToLurkExpr Bool where
  toLurkExpr
    | true => .val (.sym "t")
    | false => .val .nil

instance : ToLurkExpr SExpr where
  toLurkExpr s := .val (Val.ofSExpr s)

/-! ## Surface `lurk_sexp` syntax category -/

declare_syntax_cat lurk_sexp

-- Antiquotation splice `$(t)` (using `"$" noWs "("` so we do not register `"$("` as a token)
syntax (name := lurkAntiquot) "$" noWs "(" term ")" : lurk_sexp

-- Numeric literals: U64 (`42u64`, `0xFFu64`), negative Num (`-42`), unsigned Num (`42`, `0xFF`)
syntax (name := lurkU64) num noWs ident : lurk_sexp
syntax (name := lurkNegNum) "-" noWs num : lurk_sexp
syntax (name := lurkNum) num : lurk_sexp

-- Lurk special-form keywords that are reserved tokens in Lean
syntax (name := lurkLetStar) "let" noWs "*" : lurk_sexp
syntax (name := lurkLet) "let" : lurk_sexp
syntax (name := lurkIf) "if" : lurk_sexp
syntax (name := lurkElse) "else" : lurk_sexp
syntax (name := lurkOpen) "open" : lurk_sexp

-- Operator symbols
syntax (name := lurkAdd) "+" : lurk_sexp
syntax (name := lurkSub) "-" : lurk_sexp
syntax (name := lurkMul) "*" : lurk_sexp
syntax (name := lurkDiv) "/" : lurk_sexp
syntax (name := lurkMod) "%" : lurk_sexp
syntax (name := lurkNumEq) "=" : lurk_sexp
syntax (name := lurkLt) "<" : lurk_sexp
syntax (name := lurkLe) "<=" : lurk_sexp
syntax (name := lurkGt) ">" : lurk_sexp
syntax (name := lurkGe) ">=" : lurk_sexp

-- General identifiers (covers `lambda`, `fn`, `letrec`, `begin`, `and`, `or`, `cond`, `quote`,
-- `not`, `null?`, `car`, `cdr`, `atom`, `cons`, `eq`, `commit`, `hide`, `secret`, `num`, `u64`,
-- `comm`, `nil`, `t`, and user symbols)
syntax (name := lurkIdent) ident : lurk_sexp

-- Lists `()`, `(e₁ ... eₙ)`, and dotted pairs `(e₁ ... eₙ . tail)`
syntax (name := lurkNilList) "(" ")" : lurk_sexp
syntax (name := lurkList) "(" lurk_sexp+ ")" : lurk_sexp
syntax (name := lurkDottedList) "(" lurk_sexp+ "." lurk_sexp ")" : lurk_sexp

/-- Recursive-descent wrapper over `lurk_sexp` that intercepts single-quote shorthand `'e`
    before Lean's character-literal lexer runs, and delegates all atoms/antiquotations to
    the `lurk_sexp` syntax category. -/
meta partial def lurkSexpPFn : Parser.ParserFn := fun c s =>
  let i := s.pos
  if h : c.atEnd i then
    (Parser.categoryParser `lurk_sexp 0).fn c s
  else
    let ch := c.get' i h
    if ch == '\'' then
      let startPos := i
      let s := s.next' c i h
      let stopPos := s.pos
      let s := Parser.whitespace c s
      let info := SourceInfo.original "".toRawSubstring startPos "".toRawSubstring stopPos
      let stxSize := s.stxStack.size
      let s := s.pushSyntax (Syntax.atom info "'")
      let s := lurkSexpPFn c s
      if s.hasError then s
      else s.mkNode `Lurk.Lang.lurkQuote stxSize
    else if ch == '$' && isAntiquotStart c i h then
      let startPos := i
      let s := s.next' c i h
      let stopPos := s.pos
      let stxSize := s.stxStack.size
      let s := s.pushSyntax
        (Syntax.atom (SourceInfo.original "".toRawSubstring startPos "".toRawSubstring stopPos) "$")
      let j := s.pos
      if hj : c.atEnd j then
        s.mkUnexpectedError "expected '('"
      else
        let lpStart := j
        let s := s.next' c j hj
        let lpStop := s.pos
        let s := Parser.whitespace c s
        let s := s.pushSyntax
          (Syntax.atom (SourceInfo.original "".toRawSubstring lpStart "".toRawSubstring lpStop) "(")
        let s := (Parser.categoryParser `term 0).fn c s
        if s.hasError then s
        else
          let k := s.pos
          if hk : c.atEnd k then
            s.mkUnexpectedError "expected ')'"
          else if c.get' k hk == ')' then
            let rpStart := k
            let s := s.next' c k hk
            let rpStop := s.pos
            let s := Parser.whitespace c s
            let s := s.pushSyntax
              (Syntax.atom (SourceInfo.original "".toRawSubstring rpStart "".toRawSubstring rpStop) ")")
            s.mkNode `Lurk.Lang.lurkAntiquot stxSize
          else
            s.mkUnexpectedError "expected ')'"
    else if ch == '(' then
      let startPos := i
      let s := s.next' c i h
      let stopPos := s.pos
      let s := Parser.whitespace c s
      let lparenInfo := SourceInfo.original "".toRawSubstring startPos "".toRawSubstring stopPos
      let stxSize := s.stxStack.size
      let s := s.pushSyntax (Syntax.atom lparenInfo "(")
      let j := s.pos
      if hj : c.atEnd j then
        s.mkUnexpectedError "expected ')'"
      else if c.get' j hj == ')' then
        let rStart := j
        let s := s.next' c j hj
        let rStop := s.pos
        let s := Parser.whitespace c s
        let rparen := Syntax.atom (SourceInfo.original "".toRawSubstring rStart "".toRawSubstring rStop) ")"
        let s := s.pushSyntax rparen
        s.mkNode `Lurk.Lang.lurkNilList stxSize
      else
        parseListElems stxSize c s
    else
      (Parser.categoryParser `lurk_sexp 0).fn c s
where
  isAntiquotStart (c : Parser.ParserContext) (j : String.Pos.Raw) (hj : ¬ c.atEnd j) : Bool :=
    let nextPos := c.next' j hj
    if h2 : c.atEnd nextPos then false
    else c.get' nextPos h2 == '('
  isDotToken (c : Parser.ParserContext) (j : String.Pos.Raw) (hj : ¬ c.atEnd j) : Bool :=
    let nextPos := c.next' j hj
    if h2 : c.atEnd nextPos then true
    else
      let nc := c.get' nextPos h2
      nc == ' ' || nc == '\t' || nc == '\r' || nc == '\n' || nc == '(' || nc == '\''
  parseListElems (listStart : Nat) : Parser.ParserFn := fun c s =>
    let elemsStart := s.stxStack.size
    let rec loop (s : Parser.ParserState) : Parser.ParserState :=
      let s := lurkSexpPFn c s
      if s.hasError then s
      else
        let j := s.pos
        if hj : c.atEnd j then
          s.mkUnexpectedError "expected ')'"
        else
          let ch := c.get' j hj
          if ch == ')' then
            let s := s.mkNode `null elemsStart
            let rStart := j
            let s := s.next' c j hj
            let rStop := s.pos
            let s := Parser.whitespace c s
            let rparen := Syntax.atom (SourceInfo.original "".toRawSubstring rStart "".toRawSubstring rStop) ")"
            let s := s.pushSyntax rparen
            s.mkNode `Lurk.Lang.lurkList listStart
          else if ch == '.' && isDotToken c j hj then
            let s := s.mkNode `null elemsStart
            let dStart := j
            let s := s.next' c j hj
            let dStop := s.pos
            let s := Parser.whitespace c s
            let dot := Syntax.atom (SourceInfo.original "".toRawSubstring dStart "".toRawSubstring dStop) "."
            let s := s.pushSyntax dot
            let s := lurkSexpPFn c s
            if s.hasError then s
            else
              let k := s.pos
              if hk : c.atEnd k then
                s.mkUnexpectedError "expected ')' after dotted pair tail"
              else if c.get' k hk == ')' then
                let rStart := k
                let s := s.next' c k hk
                let rStop := s.pos
                let s := Parser.whitespace c s
                let rparen := Syntax.atom (SourceInfo.original "".toRawSubstring rStart "".toRawSubstring rStop) ")"
                let s := s.pushSyntax rparen
                s.mkNode `Lurk.Lang.lurkDottedList listStart
              else
                s.mkUnexpectedError "expected ')' after dotted pair tail"
          else
            loop s
    loop s

meta def lurkSexp : Parser.Parser where
  fn := lurkSexpPFn
  info := { firstTokens := .unknown }

@[combinator_formatter Lurk.Lang.lurkSexp]
meta def lurkSexp.formatter : PrettyPrinter.Formatter := pure ()

@[combinator_parenthesizer Lurk.Lang.lurkSexp]
meta def lurkSexp.parenthesizer : PrettyPrinter.Parenthesizer := pure ()

-- Entry-point term macros
syntax (name := lurkSexpTerm) "[lurk_sexp|" lurkSexp "]" : term
syntax (name := lurkExprTerm) "[lurk|" lurkSexp "]" : term

/-! ## Pure-`Nat` Montgomery helpers for compile-time macro expansion -/

/-- `2^(-256) mod Pasta.q`, enabling pure-`Nat` Montgomery encoding/decoding during macro
    expansion without invoking `@[extern]` `Limbs4.mulHi` in the Lean interpreter. -/
private meta def qRInv : Nat :=
  0x1f7a89dd176479535790be58c050df13c68de1279dc601eb6119a3dd8e1a6f7f

meta def vestaOfNatPure (n : Nat) : VestaFp :=
  let m := ((n % Pasta.q) * 2 ^ 256) % Pasta.q
  let limbs := Limbs4.ofNat m
  if h : limbs.toNat < Pasta.q then ⟨limbs, h⟩ else VestaFp.zero

meta def vestaToNatPure (v : VestaFp) : Nat :=
  (v.val.toNat * qRInv) % Pasta.q

/-! ## Syntax-to-`SExpr` expansion (`[lurk_sexp| ...]`) -/

meta partial def expandLurkSExpr (stx : TSyntax `lurk_sexp) : MacroM (TSyntax `term) := do
  match stx.raw with
  | .node _ ``lurkAntiquot #[_, _, t, _] =>
      let t : TSyntax `term := ⟨t⟩
      `(Lurk.Lang.ToLurkSExpr.toLurkSExpr $t)
  | .node _ `lurk_sexp.pseudo.antiquot #[_, _, .node _ `antiquotNestedExpr #[_, t, _], _] =>
      let t : TSyntax `term := ⟨t⟩
      `(Lurk.Lang.ToLurkSExpr.toLurkSExpr $t)
  | .node _ ``lurkU64 #[n, suf] =>
      let nStx : TSyntax `num := ⟨n⟩
      let sufStx : TSyntax `ident := ⟨suf⟩
      if sufStx.getId != `u64 then
        Macro.throwErrorAt sufStx s!"unknown numeric literal suffix '{sufStx.getId}' (expected 'u64')"
      let val := nStx.getNat
      if val >= UInt64.size then
        Macro.throwErrorAt nStx s!"U64 literal out of range (must be < 2^64): {val}u64"
      `(Lurk.Lang.SExpr.u64 (UInt64.ofNat $(quote val)))
  | .node _ ``lurkNegNum #[_, n] =>
      let nStx : TSyntax `num := ⟨n⟩
      let val := nStx.getNat
      if val >= Pasta.q then
        Macro.throwErrorAt nStx s!"Num literal magnitude out of range (must be < Pasta.q): -{val}"
      `(Lurk.Lang.SExpr.num (- Lurk.VestaFp.ofNat $(quote val)))
  | .node _ ``lurkNum #[n] =>
      let nStx : TSyntax `num := ⟨n⟩
      let val := nStx.getNat
      if val >= Pasta.q then
        Macro.throwErrorAt nStx s!"Num literal out of range (must be < Pasta.q): {val}"
      `(Lurk.Lang.SExpr.num (Lurk.VestaFp.ofNat $(quote val)))
  | .node _ ``lurkLetStar _ => `(Lurk.Lang.SExpr.sym "let*")
  | .node _ ``lurkLet _     => `(Lurk.Lang.SExpr.sym "let")
  | .node _ ``lurkIf _      => `(Lurk.Lang.SExpr.sym "if")
  | .node _ ``lurkElse _    => `(Lurk.Lang.SExpr.sym "else")
  | .node _ ``lurkOpen _    => `(Lurk.Lang.SExpr.sym "open")
  | .node _ ``lurkAdd _     => `(Lurk.Lang.SExpr.sym "+")
  | .node _ ``lurkSub _     => `(Lurk.Lang.SExpr.sym "-")
  | .node _ ``lurkMul _     => `(Lurk.Lang.SExpr.sym "*")
  | .node _ ``lurkDiv _     => `(Lurk.Lang.SExpr.sym "/")
  | .node _ ``lurkMod _     => `(Lurk.Lang.SExpr.sym "%")
  | .node _ ``lurkNumEq _   => `(Lurk.Lang.SExpr.sym "=")
  | .node _ ``lurkLt _      => `(Lurk.Lang.SExpr.sym "<")
  | .node _ ``lurkLe _      => `(Lurk.Lang.SExpr.sym "<=")
  | .node _ ``lurkGt _      => `(Lurk.Lang.SExpr.sym ">")
  | .node _ ``lurkGe _      => `(Lurk.Lang.SExpr.sym ">=")
  | .node _ ``lurkIdent #[id] =>
      let idStx : TSyntax `ident := ⟨id⟩
      let name := idStx.getId.toString
      if name == "nil" then
        `(Lurk.Lang.SExpr.nil)
      else
        `(Lurk.Lang.SExpr.sym $(quote name))
  | .node _ `Lurk.Lang.lurkQuote #[_, e] =>
      let e' ← expandLurkSExpr ⟨e⟩
      `(Lurk.Lang.SExpr.cons (Lurk.Lang.SExpr.sym "quote") (Lurk.Lang.SExpr.cons $e' Lurk.Lang.SExpr.nil))
  | .node _ ``lurkNilList _ =>
      `(Lurk.Lang.SExpr.nil)
  | .node _ ``lurkList #[_, elems, _] =>
      let mut acc : TSyntax `term ← `(Lurk.Lang.SExpr.nil)
      for e in elems.getArgs.reverse do
        let e' ← expandLurkSExpr ⟨e⟩
        acc ← `(Lurk.Lang.SExpr.cons $e' $acc)
      return acc
  | .node _ ``lurkDottedList #[_, elems, _, tail, _] =>
      let mut acc : TSyntax `term ← expandLurkSExpr ⟨tail⟩
      for e in elems.getArgs.reverse do
        let e' ← expandLurkSExpr ⟨e⟩
        acc ← `(Lurk.Lang.SExpr.cons $e' $acc)
      return acc
  | _ => Macro.throwErrorAt stx s!"unsupported lurk_sexp syntax: {stx}"

@[macro lurkSexpTerm]
meta def expandLurkSexpTerm : Macro := fun stx =>
  match stx with
  | .node _ _ #[_, s, _] => expandLurkSExpr ⟨s⟩
  | _ => Macro.throwUnsupported

/-! ## Syntax-to-`Expr` compile-time elaboration (`[lurk| ...]`) -/

meta partial def parseSurfaceSExpr (stx : TSyntax `lurk_sexp) :
    MacroM (SurfaceSExpr (TSyntax `term)) := do
  match stx.raw with
  | .node _ ``lurkAntiquot #[_, _, t, _] =>
      return .hole ⟨t⟩
  | .node _ `lurk_sexp.pseudo.antiquot #[_, _, .node _ `antiquotNestedExpr #[_, t, _], _] =>
      return .hole ⟨t⟩
  | .node _ ``lurkU64 #[n, suf] =>
      let nStx : TSyntax `num := ⟨n⟩
      let sufStx : TSyntax `ident := ⟨suf⟩
      if sufStx.getId != `u64 then
        Macro.throwErrorAt sufStx s!"unknown numeric literal suffix '{sufStx.getId}' (expected 'u64')"
      let val := nStx.getNat
      if val >= UInt64.size then
        Macro.throwErrorAt nStx s!"U64 literal out of range (must be < 2^64): {val}u64"
      return .u64 (UInt64.ofNat val)
  | .node _ ``lurkNegNum #[_, n] =>
      let nStx : TSyntax `num := ⟨n⟩
      let val := nStx.getNat
      if val >= Pasta.q then
        Macro.throwErrorAt nStx s!"Num literal magnitude out of range (must be < Pasta.q): -{val}"
      let negVal := if val == 0 then 0 else Pasta.q - val
      return .num (vestaOfNatPure negVal)
  | .node _ ``lurkNum #[n] =>
      let nStx : TSyntax `num := ⟨n⟩
      let val := nStx.getNat
      if val >= Pasta.q then
        Macro.throwErrorAt nStx s!"Num literal out of range (must be < Pasta.q): {val}"
      return .num (vestaOfNatPure val)
  | .node _ ``lurkLetStar _ => return .sym "let*"
  | .node _ ``lurkLet _     => return .sym "let"
  | .node _ ``lurkIf _      => return .sym "if"
  | .node _ ``lurkElse _    => return .sym "else"
  | .node _ ``lurkOpen _    => return .sym "open"
  | .node _ ``lurkAdd _     => return .sym "+"
  | .node _ ``lurkSub _     => return .sym "-"
  | .node _ ``lurkMul _     => return .sym "*"
  | .node _ ``lurkDiv _     => return .sym "/"
  | .node _ ``lurkMod _     => return .sym "%"
  | .node _ ``lurkNumEq _   => return .sym "="
  | .node _ ``lurkLt _      => return .sym "<"
  | .node _ ``lurkLe _      => return .sym "<="
  | .node _ ``lurkGt _      => return .sym ">"
  | .node _ ``lurkGe _      => return .sym ">="
  | .node _ ``lurkIdent #[id] =>
      let idStx : TSyntax `ident := ⟨id⟩
      return SurfaceSExpr.mkSym idStx.getId.toString
  | .node _ `Lurk.Lang.lurkQuote #[_, e] =>
      let e' ← parseSurfaceSExpr ⟨e⟩
      return SurfaceSExpr.list [.sym "quote", e']
  | .node _ ``lurkNilList _ =>
      return .nil
  | .node _ ``lurkList #[_, elems, _] =>
      let mut xs : List (SurfaceSExpr (TSyntax `term)) := []
      for e in elems.getArgs.reverse do
        let e' ← parseSurfaceSExpr ⟨e⟩
        xs := e' :: xs
      return SurfaceSExpr.list xs
  | .node _ ``lurkDottedList #[_, elems, _, tail, _] =>
      let tail' ← parseSurfaceSExpr ⟨tail⟩
      let mut xs : List (SurfaceSExpr (TSyntax `term)) := []
      for e in elems.getArgs.reverse do
        let e' ← parseSurfaceSExpr ⟨e⟩
        xs := e' :: xs
      return SurfaceSExpr.dottedList xs tail'
  | _ => Macro.throwErrorAt stx s!"unsupported lurk_sexp syntax: {stx}"

meta def op1ToSyntax : Op1 → MacroM (TSyntax `term)
  | .car    => `(Lurk.Lang.Op1.car)
  | .cdr    => `(Lurk.Lang.Op1.cdr)
  | .atom   => `(Lurk.Lang.Op1.atom)
  | .commit => `(Lurk.Lang.Op1.commit)
  | .open_  => `(Lurk.Lang.Op1.open_)
  | .secret => `(Lurk.Lang.Op1.secret)
  | .num    => `(Lurk.Lang.Op1.num)
  | .u64    => `(Lurk.Lang.Op1.u64)
  | .comm   => `(Lurk.Lang.Op1.comm)

meta def op2ToSyntax : Op2 → MacroM (TSyntax `term)
  | .cons  => `(Lurk.Lang.Op2.cons)
  | .hide  => `(Lurk.Lang.Op2.hide)
  | .eq    => `(Lurk.Lang.Op2.eq)
  | .numEq => `(Lurk.Lang.Op2.numEq)
  | .add   => `(Lurk.Lang.Op2.add)
  | .sub   => `(Lurk.Lang.Op2.sub)
  | .mul   => `(Lurk.Lang.Op2.mul)
  | .div   => `(Lurk.Lang.Op2.div)
  | .mod   => `(Lurk.Lang.Op2.mod)
  | .lt    => `(Lurk.Lang.Op2.lt)
  | .le    => `(Lurk.Lang.Op2.le)
  | .gt    => `(Lurk.Lang.Op2.gt)
  | .ge    => `(Lurk.Lang.Op2.ge)

meta partial def valToSyntax : Val → MacroM (TSyntax `term)
  | .nil => `(Lurk.Lang.Val.nil)
  | .sym s => `(Lurk.Lang.Val.sym $(quote s))
  | .num v => `(Lurk.Lang.Val.num (Lurk.VestaFp.ofNat $(quote (vestaToNatPure v))))
  | .u64 u => `(Lurk.Lang.Val.u64 (UInt64.ofNat $(quote u.toNat)))
  | .comm h => `(Lurk.Lang.Val.comm (Lurk.VestaFp.ofNat $(quote (vestaToNatPure h))))
  | .cons a d => do
      let a' ← valToSyntax a
      let d' ← valToSyntax d
      `(Lurk.Lang.Val.cons $a' $d')
  | .closure _ _ => Macro.throwError "internal error: unexpected closure literal during elaboration"
  | .recClosure _ _ => Macro.throwError "internal error: unexpected recClosure literal during elaboration"

meta def syntaxExprBuilder : ExprBuilder (TSyntax `term) (MacroM (TSyntax `term)) where
  mkVal v := do
    let v' ← valToSyntax v
    `(Lurk.Lang.Expr.val $v')
  mkVar idx := `(Lurk.Lang.Expr.var $(quote idx))
  mkLam body := do
    let b' ← body
    `(Lurk.Lang.Expr.lam $b')
  mkApp fn arg := do
    let f' ← fn
    let a' ← arg
    `(Lurk.Lang.Expr.app $f' $a')
  mkLet rhs body := do
    let r' ← rhs
    let b' ← body
    `(Lurk.Lang.Expr.let_ $r' $b')
  mkLetrec fnBody body := do
    let f' ← fnBody
    let b' ← body
    `(Lurk.Lang.Expr.letrec $f' $b')
  mkIf c t e := do
    let c' ← c
    let t' ← t
    let e' ← e
    `(Lurk.Lang.Expr.if_ $c' $t' $e')
  mkUnop op arg := do
    let op' ← op1ToSyntax op
    let a' ← arg
    `(Lurk.Lang.Expr.unop $op' $a')
  mkBinop op a1 a2 := do
    let op' ← op2ToSyntax op
    let e1' ← a1
    let e2' ← a2
    `(Lurk.Lang.Expr.binop $op' $e1' $e2')
  mkHole t := `(Lurk.Lang.ToLurkExpr.toLurkExpr $t)

@[macro lurkExprTerm]
meta def expandLurkExprTerm : Macro := fun stx =>
  match stx with
  | .node _ _ #[_, s, _] => do
      let surf ← parseSurfaceSExpr ⟨s⟩
      match elaborateSurface syntaxExprBuilder [] surf with
      | .ok act => act
      | .error err => Macro.throwErrorAt s s!"Lurk elaboration error: {err}"
  | _ => Macro.throwUnsupported

end Lurk.Lang
