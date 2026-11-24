module

public import ParseIt
public import Lurk.Lang.SExpr
public import Lurk.Lang.Elaborate

/-!
# Surface `.lurk` Lexer and Parser (`Lurk.Lang.Parser`)

Implements the `.lurk` S-expression lexer and parser using `ParseIt`
(`fgdorais/lean4-parseit`), following `docs/lurk-design.md` Section 3.2 (decision D53).
-/

@[expose] public section

namespace Lurk.Lang

open Lurk
open ParseIt

/-- Parser error recording byte offset, optional offending character, and optional message. -/
structure ParseError where
  pos : String.Pos.Raw
  token : Option Char := none
  msg : Option String := none
  deriving DecidableEq, Repr, Inhabited

instance : ParseIt.Error ParseError CharIterator Char where
  unexpected it tok := ⟨HasPos.pos it, tok, none⟩
  addMessage e it m :=
    let p := HasPos.pos it
    if e.pos < p then ⟨p, none, some m⟩
    else match e.msg with
      | some _ => e
      | none => { e with msg := some m }
  merge e₁ e₂ :=
    if e₁.pos < e₂.pos then e₂
    else if e₂.pos < e₁.pos then e₁
    else match e₁.msg, e₂.msg with
      | some _, none => e₁
      | _, _ => e₂

instance : ToString ParseError where
  toString e :=
    let loc := s!"byte {e.pos.byteIdx}"
    match e.msg, e.token with
    | some m, some c => s!"parse error at {loc} (near {repr c}): {m}"
    | some m, none => s!"parse error at {loc}: {m}"
    | none, some c => s!"parse error at {loc}: unexpected {repr c}"
    | none, none => s!"parse error at {loc}: unexpected end of input"

/-- Parser monad for `.lurk` surface syntax over `CharIterator`. -/
abbrev LurkParser := ParseIt.Parser ParseError CharIterator Char

/-- ASCII whitespace characters skipped between tokens (`' '`, `'\t'`, `'\r'`, `'\n'`). -/
def isWhitespace (c : Char) : Bool :=
  c == ' ' || c == '\t' || c == '\r' || c == '\n'

/-- Valid initial character of a Lurk symbol (case-sensitive).
    Note: standalone `.` is reserved for dotted pairs. -/
def isSymInitChar (c : Char) : Bool :=
  (c >= 'a' && c <= 'z') ||
  (c >= 'A' && c <= 'Z') ||
  c == '+' || c == '-' || c == '*' || c == '/' || c == '%' ||
  c == '=' || c == '<' || c == '>' || c == '!' || c == '?' ||
  c == '_' || c == '&' || c == '$' || c == '^' || c == '~' || c == ':'

/-- Valid subsequent character of a Lurk symbol: initial char, ASCII digit, or `.`. -/
def isSymContChar (c : Char) : Bool :=
  isSymInitChar c || (c >= '0' && c <= '9') || c == '.'

namespace Parser

/-- Skip a `; ...` line comment through `\n` or EOF. -/
def lineComment : LurkParser Unit := do
  discard <| token ';'
  discard <| dropMany (tokenFilter (· != '\n'))
  discard <| optional (token '\n')

/-- Skip zero or more ASCII whitespace characters and `; ...` line comments. -/
def ws : LurkParser Unit :=
  discard <| dropMany (discard (tokenFilter isWhitespace) <|> lineComment)

/-- Parse one or more ASCII decimal digits into a `Nat`. -/
def decNat1 : LurkParser Nat := do
  let d ← ParseIt.Char.ASCII.digit
  foldl (fun acc (d : Fin 10) => acc * 10 + d.val) d.val ParseIt.Char.ASCII.digit

/-- Parse one or more ASCII hexadecimal digits into a `Nat`. -/
def hexNat1 : LurkParser Nat := do
  let d ← ParseIt.Char.ASCII.hexDigit
  foldl (fun acc (d : Fin 16) => acc * 16 + d.val) d.val ParseIt.Char.ASCII.hexDigit

/-- Parse an unsigned integer magnitude (`0x[0-9a-fA-F]+` or `[0-9]+`). -/
def unsignedMag : LurkParser Nat :=
  (token '0' *> token 'x' *> hexNat1) <|> decNat1

/-- Parse a symbol token, rejecting symbols exceeding `maxSymUtf8Bytes` (93 UTF-8 bytes, `D65` /
    `AUD-32`), and normalize `"nil"` via `SExpr.mkSym`. -/
def symbol : LurkParser SExpr := do
  let (_, slice) ← captureSlice (tokenFilter isSymInitChar *> dropMany (tokenFilter isSymContChar))
  let name := slice.copy
  if name.utf8ByteSize > maxSymUtf8Bytes then
    throwUnexpectedWithMessage none
      s!"symbol exceeds maximum length of {maxSymUtf8Bytes} UTF-8 bytes (got {name.utf8ByteSize})"
  return SExpr.mkSym name

/-- Parse a `U64` literal (`[0-9]+u64` or `0x[0-9a-fA-F]+u64`) or unsigned `Num` literal. -/
def unsignedNumOrU64 : LurkParser SExpr := do
  let mag ← unsignedMag
  match ← option? (ParseIt.Char.string "u64" *> notFollowedBy (tokenFilter isSymContChar)) with
  | some _ =>
    if mag < UInt64.size then
      return SExpr.u64 (UInt64.ofNat mag)
    else
      throwUnexpectedWithMessage none
        s!"U64 literal out of range (must be < 2^64): {mag}u64"
  | none =>
    discard <| withErrorMessage "unexpected character after numeric literal" <|
      notFollowedBy (tokenFilter isSymContChar)
    if mag < Pasta.q then
      return SExpr.num (VestaFp.ofNat mag)
    else
      throwUnexpectedWithMessage none
        s!"Num literal out of range (must be < Pasta.q): {mag}"

/-- Attempt to parse a syntactic negative `Num` literal `-(0x[0-9a-fA-F]+|[0-9]+)` not followed
    by a symbol continuation character. Returns `none` (without consuming input) if the token is
    instead a symbol starting with `-` (such as `-` or `-foo`). -/
def negNumMag? : LurkParser (Option Nat) :=
  option? do
    discard <| token '-'
    let mag ← unsignedMag
    discard <| notFollowedBy (tokenFilter isSymContChar)
    return mag

/-- Parse either a negative `Num` literal (failing if magnitude `≥ Pasta.q` or if suffixed
    with `u64`) or a symbol beginning with `-`. -/
def negNumOrSym : LurkParser SExpr := do
  match ← negNumMag? with
  | some mag =>
    if mag < Pasta.q then
      return SExpr.num (- VestaFp.ofNat mag)
    else
      throwUnexpectedWithMessage none
        s!"Num literal magnitude out of range (must be < Pasta.q): -{mag}"
  | none =>
    let isNegU64 ← option? do
      discard <| token '-'
      let _ ← unsignedMag
      discard <| token 'u'
      discard <| token '6'
      discard <| token '4'
      discard <| notFollowedBy (tokenFilter isSymContChar)
      return ()
    if isNegU64.isSome then
      throwUnexpectedWithMessage none "negative U64 literal is not allowed"
    else
      symbol

mutual

/-- Parse a single surface `SExpr` (does not consume surrounding whitespace). -/
partial def sexpr : LurkParser SExpr := fun it =>
  (do
    match ← option? (lookAhead anyToken) with
    | none => throwUnexpectedWithMessage none "expected S-expression"
    | some c =>
      if c == '(' then
        parseList
      else if c == '\'' then
        parseQuote
      else if c == '-' then
        negNumOrSym
      else if c >= '0' && c <= '9' then
        unsignedNumOrU64
      else if isSymInitChar c then
        symbol
      else
        throwUnexpectedWithMessage (some c) "expected S-expression") it

/-- Parse quote shorthand `' <sexpr>` as `(quote <sexpr>)`. -/
partial def parseQuote : LurkParser SExpr := fun it =>
  (do
    discard <| token '\''
    ws
    let e ← sexpr
    return SExpr.list [.sym "quote", e]) it

/-- Parse `()`, `(e₁ ... eₙ)`, or `(e₁ ... eₙ . tail)`. -/
partial def parseList : LurkParser SExpr := fun it =>
  (do
    discard <| token '('
    ws
    match ← option? (token ')') with
    | some _ => return SExpr.nil
    | none =>
      let first ← sexpr
      ws
      parseListTail #[first]) it

/-- Parse the remainder of a non-empty list after its first element and following whitespace. -/
partial def parseListTail (acc : Array SExpr) : LurkParser SExpr := fun it =>
  (do
    match ← option? (token ')') with
    | some _ => return SExpr.list acc.toList
    | none =>
      match ← option? (token '.' *> notFollowedBy (tokenFilter isSymContChar)) with
      | some _ =>
        ws
        let tail ← sexpr
        ws
        discard <| withErrorMessage "expected ')' after dotted pair tail" <| token ')'
        return SExpr.dottedList acc.toList tail
      | none =>
        let e ← sexpr
        ws
        parseListTail (acc.push e)) it

end

/-- Parser for a single top-level `SExpr` surrounded by whitespace/comments and followed by EOF. -/
def singleSExpr : LurkParser SExpr := do
  ws
  let e ← sexpr
  ws
  discard <| withErrorMessage "expected end of input" <| endOfInput
  return e

/-- Parser for one or more top-level `SExpr`s, wrapping multiple expressions in `(begin ...)`. -/
def program : LurkParser SExpr := do
  ws
  let first ← sexpr
  ws
  let (rest, _) ← takeUntil endOfInput (sexpr <* ws)
  if rest.isEmpty then
    return first
  else
    return SExpr.list (.sym "begin" :: first :: rest.toList)

end Parser

/-- Parse a single `.lurk` surface `SExpr`, requiring full input consumption. -/
def parseSExpr (input : String) : Except String SExpr :=
  (Parser.singleSExpr.parseString input).mapError toString

/-- Parse a `.lurk` program (one or more top-level `SExpr`s). Returns `e` for a single
    expression, `SExpr.list (.sym "begin" :: es)` for multiple expressions, and fails on
    empty input. -/
def parseProgram (input : String) : Except String SExpr :=
  (Parser.program.parseString input).mapError toString

/-- Parse a `.lurk` program (one or more top-level expressions) and elaborate it into core
    de Bruijn `Expr`. -/
def parseAndElaborate (input : String) : Except String Expr := do
  let sexp ← parseProgram input
  (elaborate sexp).mapError toString

end Lurk.Lang
