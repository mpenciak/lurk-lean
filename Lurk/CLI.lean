module

public import Cli
public import Lurk

/-!
# Lurk Command-Line Interface & Interactive REPL (`Lurk.CLI`)

Provides the `lurk` executable built with `lean4-cli`, supporting:
- Evaluating `.lurk` files (`lurk file.lurk`, optionally with `--prove` and `--trace`/`--steps`)
- Single-expression evaluation (`lurk eval "<expr>"`)
- Nova IVC proving and verification (`lurk prove <file-or-expr>`)
- Surface S-expression parsing and core AST elaboration inspection (`lurk parse <file-or-expr>`)
- Interactive REPL (`lurk` / `lurk repl`) with multi-line balanced parentheses, persistent
  `!(def ...)` / `!(defrec ...)` bindings, persistent commitment store, cached Nova
  `PublicParams`, and `lurk-beta`-style meta-commands.
-/

@[expose] public section

namespace Lurk.CLI

open Lurk
open Lurk.Lang
open Lurk.VM
open Cli

/-! ## Formatting & Pretty-Printing -/

/-- Default maximum evaluation fuel (steps) for CLI and REPL commands. -/
def defaultFuel : Nat := 100000

/-- Format a natural number as a lowercase hexadecimal string without `0x` prefix. -/
def formatHex (n : Nat) : String :=
  String.ofList (Nat.toDigits 16 n)

/-- Pretty-print a runtime `Val` in concise Lisp style. -/
partial def formatVal : Val → String
  | .nil => "nil"
  | .sym name => name
  | .num v => s!"{v.toNat}"
  | .u64 u => s!"{u}u64"
  | .comm h => s!"(comm 0x{formatHex h.toNat})"
  | .cons a d => s!"({formatConsList a d})"
  | .closure _ _ => "<closure>"
  | .recClosure _ _ => "<rec-closure>"
where
  formatConsList (head tail : Val) : String :=
    let h := formatVal head
    match tail with
    | .nil => h
    | .cons a d => s!"{h} {formatConsList a d}"
    | other => s!"{h} . {formatVal other}"

/-! ## Lexical Helpers: Balanced Parentheses & Top-Level Form Splitting -/

/-- Check whether `s` contains only whitespace and `; ...` line comments. -/
def isBlankOrComment (s : String) : Bool :=
  go s.toList false
where
  go : List Char → Bool → Bool
    | [], _ => true
    | '\n' :: rest, _ => go rest false
    | _ :: rest, true => go rest true
    | ';' :: rest, false => go rest true
    | c :: rest, false =>
      if isWhitespace c then go rest false else false

/-- Compute the net parenthesis nesting depth of `s`, ignoring `; ...` line comments and
`\"...\"` string literals. Positive means unclosed `(`, zero means balanced, negative means
excess `)`. -/
def parenDepth (s : String) : Int :=
  go s.toList 0 false false false
where
  go : List Char → Int → Bool → Bool → Bool → Int
    | [], depth, _, _, _ => depth
    | c :: rest, depth, inComment, inString, escaped =>
      if inComment then
        if c == '\n' then go rest depth false false false
        else go rest depth true false false
      else if inString then
        if escaped then go rest depth false true false
        else if c == '\\' then go rest depth false true true
        else if c == '"' then go rest depth false false false
        else go rest depth false true false
      else
        if c == ';' then go rest depth true false false
        else if c == '"' then go rest depth false true false
        else if c == '(' then go rest (depth + 1) false false false
        else if c == ')' then go rest (depth - 1) false false false
        else go rest depth false false false

/-- Return `true` when `s` has no unclosed parentheses (depth `≤ 0`). -/
def isBalancedInput (s : String) : Bool :=
  parenDepth s <= 0

/-- Split a `.lurk` source string into top-level forms, supporting both regular S-expressions
(including quote shorthand `'...`) and `!(...)` meta-commands. -/
partial def splitTopLevelForms (src : String) : Except String (List String) :=
  go src.toList []
where
  skipWsAndComments : List Char → List Char
    | [] => []
    | ';' :: rest => skipLineComment rest
    | c :: rest =>
      if isWhitespace c then skipWsAndComments rest
      else c :: rest

  skipLineComment : List Char → List Char
    | [] => []
    | '\n' :: rest => skipWsAndComments rest
    | _ :: rest => skipLineComment rest

  readParenForm (cs : List Char) (acc : List Char) (depth : Nat)
      (inComment inString escaped : Bool) : Except String (List Char × List Char) :=
    match cs with
    | [] => .error "unexpected end of input: unclosed '('"
    | c :: rest =>
      let acc' := c :: acc
      if inComment then
        if c == '\n' then readParenForm rest acc' depth false false false
        else readParenForm rest acc' depth true false false
      else if inString then
        if escaped then readParenForm rest acc' depth false true false
        else if c == '\\' then readParenForm rest acc' depth false true true
        else if c == '"' then readParenForm rest acc' depth false false false
        else readParenForm rest acc' depth false true false
      else
        if c == ';' then readParenForm rest acc' depth true false false
        else if c == '"' then readParenForm rest acc' depth false true false
        else if c == '(' then readParenForm rest acc' (depth + 1) false false false
        else if c == ')' then
          if depth <= 1 then .ok (acc'.reverse, rest)
          else readParenForm rest acc' (depth - 1) false false false
        else readParenForm rest acc' depth false false false

  readAtom (cs : List Char) (acc : List Char) : List Char × List Char :=
    match cs with
    | [] => (acc.reverse, [])
    | c :: rest =>
      if isWhitespace c || c == '(' || c == ')' || c == ';' then
        (acc.reverse, c :: rest)
      else
        readAtom rest (c :: acc)

  readOneForm (cs : List Char) : Except String (List Char × List Char) :=
    match cs with
    | [] => .error "expected form"
    | ')' :: _ => .error "unexpected ')'"
    | '!' :: '(' :: rest =>
      readParenForm rest ['(', '!'] 1 false false false
    | '(' :: rest =>
      readParenForm rest ['('] 1 false false false
    | '\'' :: rest => do
      let afterWs := skipWsAndComments rest
      let (inner, rem) ← readOneForm afterWs
      .ok ('\'' :: inner, rem)
    | _ =>
      .ok (readAtom cs [])

  go (cs : List Char) (acc : List String) : Except String (List String) :=
    let cs' := skipWsAndComments cs
    match cs' with
    | [] => .ok acc.reverse
    | _ => do
      let (formChars, rem) ← readOneForm cs'
      go rem (String.ofList formChars :: acc)

/-! ## REPL State & Persistent Bindings -/

/-- A persistent top-level binding created in the REPL or a `.lurk` script. -/
inductive ReplBinding where
  | def_ (name : String) (rhs : SExpr)
  | defrec (name : String) (rhs : SExpr)
  deriving Repr, DecidableEq

/-- Persistent session state for the interactive REPL and `.lurk` script runner. -/
structure ReplState where
  /-- Persistent `!(def ...)` and `!(defrec ...)` bindings in definition order. -/
  bindings : List ReplBinding := []
  /-- Persistent commitment preimage store across expressions. -/
  comms    : CommMap := {}
  /-- Maximum evaluation steps (fuel) per expression. -/
  fuel     : Nat := defaultFuel
  /-- Lazily initialized Nova `PublicParams` reused across `!(prove ...)` calls. -/
  ppCache  : Option (Nova.PublicParams 6 Store) := none

/-- Wrap a surface `SExpr` inside nested `let` / `letrec` frames for all active `ReplBinding`s. -/
def wrapWithBindings (bindings : List ReplBinding) (e : SExpr) : SExpr :=
  bindings.foldr (init := e) fun b acc =>
    match b with
    | .def_ name rhs =>
      SExpr.list [.sym "let", SExpr.list [SExpr.list [.sym name, rhs]], acc]
    | .defrec name rhs =>
      SExpr.list [.sym "letrec", SExpr.list [SExpr.list [.sym name, rhs]], acc]

/-- Elaborate a surface `SExpr` in the current REPL binding environment. -/
def elaborateWithState (state : ReplState) (s : SExpr) : Except String Expr :=
  (elaborate (wrapWithBindings state.bindings s)).mapError toString

/-- Evaluate a surface `SExpr` under `state`'s bindings, commitments, and fuel limit. -/
def evalSExprWithState (state : ReplState) (s : SExpr) : Except String EvalResult := do
  let expr ← elaborateWithState state s
  .ok (evalFuel state.fuel expr state.comms)

/-! ## Nova Proving & Verification Helper -/

/-- Result of running `proveAndVerifyExpr`. -/
structure ProveReport where
  pp                  : Nova.PublicParams 6 Store
  proof               : LurkProof
  numSteps            : Nat
  rc                  : Nat := 1
  completed           : Bool := true
  verified            : Bool
  setupMs             : Nat
  proveMs             : Nat
  verifyMs            : Nat
  finalVal?           : Option Val
  isErrorState        : Bool
  compress            : Bool := false
  compressMs?         : Option Nat := none
  compressedVerifyMs? : Option Nat := none
  compressedBytes?    : Option Nat := none

/-- Run (or reuse cached) `Lurk.VM.setup`, `Lurk.VM.prepareTrace`, `Lurk.VM.proveTrace` (or
per-cycle randomly blinded `proveTraceWithBlinding` + `compressProofIO` when `compress := true`),
and claim-bound verification (`verifyClaim*` / `verifyCompressedClaim*`) for `expr`, returning
timing, reified output value, and verification status (`AUD-29`, `D83`).

Rejects fuel-exhausted runs with an `INCOMPLETE (fuel exhausted)` error rather than proving or
printing `VERIFIED` for an intermediate state. -/
def proveAndVerifyExpr (ppCache : Option (Nova.PublicParams 6 Store))
    (expr : Expr) (fuel : Nat) (initComms : CommMap := {})
    (compress : Bool := false) :
    IO (Except String ProveReport) := do
  -- Fail fast on ill-formed expressions or fuel exhaustion before paying for Nova setup/proving.
  let trace ←
    match Lurk.VM.prepareTrace 1 expr fuel initComms with
    | .ok tr => pure tr
    | .error err =>
      if err.startsWith "INCOMPLETE" then
        return .error err
      else
        return .error s!"Nova prove failed: {err}"
  let t0 ← IO.monoMsNow
  let pp ←
    match ppCache with
    | some cached => pure cached
    | none =>
      match Lurk.VM.setup with
      | .ok p => pure p
      | .error err => return .error s!"Nova setup failed: {err}"
  if compress && !pp.isValidForCompression then
    return .error "Nova compress failed: PublicParams is not valid for compression (requires ipaKeySize generators)"
  let t1 ← IO.monoMsNow
  let setupMs := t1 - t0
  let proveRes ←
    if compress then
      let rng ← Nova.SeededRNG.fromOS
      let (schedules, _) := Lurk.VM.sampleBlindingScheduleArray rng trace.ckpts.size
      pure (Lurk.VM.proveTraceWithBlinding pp trace (fun c => schedules.getD c Nova.BlindingSchedule.zero))
    else
      pure (Lurk.VM.proveTrace pp trace)
  match proveRes with
  | .error err =>
    if err.startsWith "INCOMPLETE" then
      return .error err
    else
      return .error s!"Nova prove failed: {err}"
  | .ok proveRep =>
    let t2 ← IO.monoMsNow
    let proveMs := t2 - t1
    let proof := proveRep.proof
    let isTerminal := proof.zOut[4] == Tag.terminal
    let isErrorState := proof.zOut[4] == Tag.error
    let completed := proveRep.completed && (isTerminal || isErrorState)
    let finalVal? :=
      if completed && isTerminal then
        proveRep.store.reifyVal 1024 ⟨proof.zOut[0], proof.zOut[1]⟩
      else
        none
    if compress then
      match ← Lurk.VM.compressProofIO pp proof with
      | .error err => return .error s!"Nova compress failed: {err}"
      | .ok compProof =>
        let t3 ← IO.monoMsNow
        let compressMs := t3 - t2
        let compressedBytes := compProof.toBytes.size
        let t4 ← IO.monoMsNow
        let verified :=
          if !completed then
            false
          else if isErrorState then
            (Lurk.VM.verifyCompressedErrorClaimChecked pp compProof expr).isOk
          else
            match finalVal? with
            | some v => (Lurk.VM.verifyCompressedClaimChecked pp compProof expr v).isOk
            | none => false
        let t5 ← IO.monoMsNow
        let compressedVerifyMs := t5 - t4
        return .ok {
          pp, proof, numSteps := proveRep.numSteps, rc := proveRep.rc,
          completed, verified, setupMs, proveMs, verifyMs := compressedVerifyMs,
          finalVal?, isErrorState,
          compress := true,
          compressMs? := some compressMs,
          compressedVerifyMs? := some compressedVerifyMs,
          compressedBytes? := some compressedBytes
        }
    else
      let verified :=
        if !completed then
          false
        else if isErrorState then
          Lurk.VM.verifyErrorClaim pp proof expr
        else
          match finalVal? with
          | some v => Lurk.VM.verifyClaim pp proof expr v
          | none => false
      let t3 ← IO.monoMsNow
      let verifyMs := t3 - t2
      return .ok {
        pp, proof, numSteps := proveRep.numSteps, rc := proveRep.rc,
        completed, verified, setupMs, proveMs, verifyMs,
        finalVal?, isErrorState
      }

/-- Format a `ProveReport` into a concise human-readable summary (`AUD-29`, `D83`). -/
def formatProveReport (r : ProveReport) (reusedPP : Bool) : String :=
  let status :=
    if !r.completed then "INCOMPLETE (fuel exhausted)"
    else if r.verified then "VERIFIED"
    else "FAILED"
  let valStr :=
    if !r.completed then "<incomplete>"
    else if r.isErrorState then "<error>"
    else match r.finalVal? with
      | some v => formatVal v
      | none => s!"<unreifiable ptr tag={r.proof.zOut[0].toNat} hash=0x{formatHex r.proof.zOut[1].toNat}>"
  let setupStr := if reusedPP then "cached" else s!"{r.setupMs} ms"
  let primaryCons := r.pp.shapePrimary.numCons
  let secondaryCons := r.pp.shapeSecondary.numCons
  let stepCons := r.pp.compiledStep.shape.numConstraints
  let compressLines :=
    match r.compressMs?, r.compressedVerifyMs?, r.compressedBytes? with
    | some cMs, some cvMs, some cBytes =>
      [s!"Compress    : prove={cMs} ms, verify={cvMs} ms, size={cBytes} B"]
    | _, _, _ => []
  String.intercalate "\n" ([
    s!"[{r.numSteps} iterations] => {valStr}",
    s!"Constraints : step={stepCons}, primary={primaryCons}, secondary={secondaryCons}",
    s!"Timing      : setup={setupStr}, prove={r.proveMs} ms, verify={r.verifyMs} ms"
  ] ++ compressLines ++ [
    s!"Proof       : {status}"
  ])

/-! ## Meta-Command & Expression Execution Engine -/

/-- Outcome of evaluating a single REPL form or meta-command. -/
structure ReplStepOutcome where
  output : Option String := none
  val?   : Option Val := none
  steps? : Option Nat := none
  quit   : Bool := false
  deriving Repr

/-- Help text for REPL meta-commands. -/
def replHelpText : String :=
  String.intercalate "\n" [
    "Lurk REPL meta-commands:",
    "  !(def name expr)          Evaluate expr and bind name in the REPL",
    "  !(defrec name (lambda..)) Bind a recursive function in the REPL",
    "  !(load \"path/to/file\")    Load and execute a .lurk file",
    "  !(assert expr)            Assert expr evaluates to truthy (!= nil)",
    "  !(assert-eq e1 e2)        Assert e1 and e2 evaluate to equal values",
    "  !(assert-error expr)      Assert expr evaluates to an error",
    "  !(commit expr)            Commit to expr and store its preimage",
    "  !(hide secret expr)       Hide expr with blinding secret and store preimage",
    "  !(open hash)              Open a stored commitment by digest or comm value",
    "  !(prove expr)             Generate and verify a Nova IVC proof for expr",
    "  !(prove-compressed expr)  Generate and verify a compressed ZK proof for expr",
    "  !(limit n)                Set maximum evaluation steps (fuel)",
    "  !(clear)                  Clear all REPL bindings and commitments",
    "  !(help)                   Show this help message",
    "  !(quit) / :q              Exit the REPL"
  ]

/-- Parse the path argument of `!(load "path/to/file.lurk")` or `!(load path/to/file.lurk)`. -/
def parseLoadPath? (trimmedForm : String) : Option String := do
  if !trimmedForm.startsWith "!(" || !trimmedForm.endsWith ")" then
    none
  let inner := ((trimmedForm.drop 2).dropEnd 1).trimAscii.toString
  if !(inner.startsWith "load") then
    none
  let afterLoad := inner.drop 4
  if afterLoad.isEmpty then
    none
  let firstChar := afterLoad.front
  if !isWhitespace firstChar then
    none
  let arg := afterLoad.trimAscii.toString
  if arg.isEmpty then
    none
  else if arg.startsWith "\"" && arg.endsWith "\"" && arg.length >= 2 then
    some ((arg.drop 1).dropEnd 1).toString
  else
    some arg

/-- Unpack a proper `SExpr` list into `List SExpr`, or `none` if improper. -/
def sexprToProperList? : SExpr → Option (List SExpr)
  | .nil => some []
  | .cons a d => (sexprToProperList? d).map (a :: ·)
  | _ => none

/-- Format an `EvalResult` failure into an error message. -/
def evalFailureMsg : EvalResult → String
  | .error steps => s!"evaluation error after {steps} steps"
  | .outOfFuel _ => "evaluation exceeded step limit (out of fuel)"
  | .missingCommitment h => s!"missing commitment preimage for 0x{formatHex h.toNat}"
  | .terminal _ _ _ => "unexpected terminal state"

/-- Shared REPL handler for `!(prove <expr>)` and `!(prove-compressed <expr>)`. -/
def runReplProve (state : ReplState) (compress : Bool) (exprSexp : SExpr) :
    IO (Except String (ReplState × ReplStepOutcome)) := do
  match elaborateWithState state exprSexp with
  | .error err => return .error err
  | .ok expr =>
    let reusedPP := state.ppCache.isSome
    match ← proveAndVerifyExpr state.ppCache expr state.fuel state.comms (compress := compress) with
    | .error err => return .error err
    | .ok report =>
      let state' := { state with ppCache := some report.pp }
      return .ok (state', {
        output := some (formatProveReport report reusedPP)
        val? := if report.completed && report.verified then report.finalVal? else none
        steps? := some report.numSteps
      })

mutual

/-- Execute a single top-level form (either a `!(...)` meta-command or a Lurk S-expression)
against `state`. -/
partial def evalReplForm (state : ReplState) (rawForm : String) :
    IO (Except String (ReplState × ReplStepOutcome)) := do
  let trimmed := rawForm.trimAscii.toString
  if trimmed.isEmpty || isBlankOrComment trimmed then
    return .ok (state, {})
  if trimmed == ":q" || trimmed == ":quit" then
    return .ok (state, { quit := true })
  if trimmed == ":h" || trimmed == ":help" then
    return .ok (state, { output := some replHelpText })
  if trimmed.startsWith "!(" then
    -- Special-case `!(load ...)` because `.lurk` surface syntax has no string literals.
    if let some path := parseLoadPath? trimmed then
      let contents ←
        try
          pure (Except.ok (← IO.FS.readFile path))
        catch e =>
          pure (Except.error s!"failed to read '{path}': {e}")
      match contents with
      | .error err => return .error err
      | .ok src =>
        match ← evalSource src state with
        | .error err => return .error s!"in '{path}': {err}"
        | .ok (state', lastVal?, totalSteps) =>
          let msg := match lastVal? with
            | some v => s!"Loaded {path} ({totalSteps} steps) => {formatVal v}"
            | none => s!"Loaded {path}"
          return .ok (state', { output := some msg, val? := lastVal?, steps? := some totalSteps })
    -- Parse remaining `!(...)` meta-commands as standard S-expressions after stripping `!`.
    let metaSrc := (trimmed.drop 1).toString
    match parseSExpr metaSrc with
    | .error err => return .error s!"invalid meta-command: {err}"
    | .ok sexp =>
      match sexprToProperList? sexp with
      | none => return .error "meta-command must be a proper list"
      | some [] => return .error "empty meta-command"
      | some (.sym cmd :: args) => evalMetaCmd state cmd args
      | some _ => return .error "meta-command name must be a symbol"
  else
    match parseSExpr trimmed with
    | .error err => return .error err
    | .ok sexp =>
      match evalSExprWithState state sexp with
      | .error err => return .error err
      | .ok (.terminal v steps comms) =>
        let state' := { state with comms }
        return .ok (state', {
          output := some s!"[{steps} iterations] => {formatVal v}"
          val? := some v
          steps? := some steps
        })
      | .ok other => return .error (evalFailureMsg other)

/-- Dispatch a parsed `!(cmd args...)` meta-command. -/
partial def evalMetaCmd (state : ReplState) (cmd : String) (args : List SExpr) :
    IO (Except String (ReplState × ReplStepOutcome)) := do
  match cmd, args with
  | "quit", [] =>
    return .ok (state, { quit := true })
  | "help", [] =>
    return .ok (state, { output := some replHelpText })
  | "clear", [] =>
    let state' := { state with bindings := [], comms := {} }
    return .ok (state', { output := some "Cleared bindings and commitments." })
  | "limit", [.num n] =>
    let newFuel := n.toNat
    if newFuel == 0 then
      return .error "!(limit n): limit must be > 0"
    let state' := { state with fuel := newFuel }
    return .ok (state', { output := some s!"Step limit set to {newFuel}." })
  | "limit", _ =>
    return .error "usage: !(limit <positive-int>)"
  | "def", [.sym name, rhs] =>
    let newBindings := state.bindings ++ [.def_ name rhs]
    let testState := { state with bindings := newBindings }
    match evalSExprWithState testState (.sym name) with
    | .error err => return .error err
    | .ok (.terminal v steps comms) =>
      let state' := { testState with comms }
      return .ok (state', {
        output := some s!"{name} = {formatVal v}"
        val? := some v
        steps? := some steps
      })
    | .ok other => return .error (evalFailureMsg other)
  | "def", _ =>
    return .error "usage: !(def <name> <expr>)"
  | "defrec", [.sym name, rhs] =>
    let newBindings := state.bindings ++ [.defrec name rhs]
    let testState := { state with bindings := newBindings }
    match evalSExprWithState testState (.sym name) with
    | .error err => return .error err
    | .ok (.terminal v steps comms) =>
      let state' := { testState with comms }
      return .ok (state', {
        output := some s!"{name} = {formatVal v}"
        val? := some v
        steps? := some steps
      })
    | .ok other => return .error (evalFailureMsg other)
  | "defrec", _ =>
    return .error "usage: !(defrec <name> (lambda ...))"
  | "assert", [exprSexp] =>
    match evalSExprWithState state exprSexp with
    | .error err => return .error err
    | .ok (.terminal v steps comms) =>
      let state' := { state with comms }
      if v == .nil then
        return .error s!"assertion failed: expression evaluated to nil ({steps} iterations)"
      else
        return .ok (state', {
          output := some s!"Assertion passed ({steps} iterations) => {formatVal v}"
          val? := some v
          steps? := some steps
        })
    | .ok other => return .error s!"assertion failed: {evalFailureMsg other}"
  | "assert", _ =>
    return .error "usage: !(assert <expr>)"
  | "assert-eq", [e1, e2] =>
    match evalSExprWithState state e1 with
    | .error err => return .error err
    | .ok (.terminal v1 s1 comms1) =>
      let state1 := { state with comms := comms1 }
      match evalSExprWithState state1 e2 with
      | .error err => return .error err
      | .ok (.terminal v2 s2 comms2) =>
        let state2 := { state1 with comms := comms2 }
        if v1 == v2 then
          return .ok (state2, {
            output := some s!"Assertion passed: {formatVal v1} == {formatVal v2}"
            val? := some (.sym "t")
            steps? := some (s1 + s2)
          })
        else
          return .error s!"assertion failed: {formatVal v1} != {formatVal v2}"
      | .ok other => return .error s!"assertion failed on rhs: {evalFailureMsg other}"
    | .ok other => return .error s!"assertion failed on lhs: {evalFailureMsg other}"
  | "assert-eq", _ =>
    return .error "usage: !(assert-eq <expr1> <expr2>)"
  | "assert-error", [exprSexp] =>
    match evalSExprWithState state exprSexp with
    | .error err => return .error err
    | .ok (.error steps) =>
      return .ok (state, {
        output := some s!"Assertion passed: evaluated to error ({steps} iterations)"
        val? := some (.sym "t")
        steps? := some steps
      })
    | .ok (.terminal v steps _) =>
      return .error s!"assertion failed: expected error, got {formatVal v} ({steps} iterations)"
    | .ok other => return .error s!"assertion failed: {evalFailureMsg other}"
  | "assert-error", _ =>
    return .error "usage: !(assert-error <expr>)"
  | "commit", [exprSexp] =>
    let commitSexp := SExpr.list [.sym "commit", exprSexp]
    match evalSExprWithState state commitSexp with
    | .error err => return .error err
    | .ok (.terminal v steps comms) =>
      let state' := { state with comms }
      return .ok (state', {
        output := some s!"[{steps} iterations] => {formatVal v}"
        val? := some v
        steps? := some steps
      })
    | .ok other => return .error (evalFailureMsg other)
  | "commit", _ =>
    return .error "usage: !(commit <expr>)"
  | "hide", [secSexp, exprSexp] =>
    let hideSexp := SExpr.list [.sym "hide", secSexp, exprSexp]
    match evalSExprWithState state hideSexp with
    | .error err => return .error err
    | .ok (.terminal v steps comms) =>
      let state' := { state with comms }
      return .ok (state', {
        output := some s!"[{steps} iterations] => {formatVal v}"
        val? := some v
        steps? := some steps
      })
    | .ok other => return .error (evalFailureMsg other)
  | "hide", _ =>
    return .error "usage: !(hide <secret-expr> <expr>)"
  | "open", [hashSexp] =>
    let openSexp := SExpr.list [.sym "open", hashSexp]
    match evalSExprWithState state openSexp with
    | .error err => return .error err
    | .ok (.terminal v steps comms) =>
      let state' := { state with comms }
      return .ok (state', {
        output := some s!"[{steps} iterations] => {formatVal v}"
        val? := some v
        steps? := some steps
      })
    | .ok other => return .error (evalFailureMsg other)
  | "open", _ =>
    return .error "usage: !(open <hash-or-comm>)"
  | "prove", [exprSexp] =>
    runReplProve state false exprSexp
  | "prove", _ =>
    return .error "usage: !(prove <expr>)"
  | "prove-compressed", [exprSexp] =>
    runReplProve state true exprSexp
  | "prove-compressed", _ =>
    return .error "usage: !(prove-compressed <expr>)"
  | other, _ =>
    return .error s!"unknown meta-command '!({other} ...)' (try !(help))"

/-- Execute a multi-form `.lurk` script (supporting expressions and `!(...)` meta-commands)
starting from `initState`, returning the final `ReplState`, last evaluated value, and total
step count. -/
partial def evalSource (src : String) (initState : ReplState := {}) :
    IO (Except String (ReplState × Option Val × Nat)) := do
  match splitTopLevelForms src with
  | .error err => return .error err
  | .ok forms =>
    if forms.isEmpty then
      return .error "empty input"
    let mut state := initState
    let mut lastVal? : Option Val := none
    let mut totalSteps : Nat := 0
    for form in forms do
      match ← evalReplForm state form with
      | .error err => return .error err
      | .ok (state', outcome) =>
        state := state'
        if let some v := outcome.val? then
          lastVal? := some v
        if let some s := outcome.steps? then
          totalSteps := totalSteps + s
        if outcome.quit then
          break
    return .ok (state, lastVal?, totalSteps)

end

/-! ## Interactive REPL Loop -/

/-- Run the interactive Lurk REPL loop on stdin/stdout. -/
partial def runRepl (fuel : Nat := defaultFuel) : IO UInt32 := do
  IO.println "Lurk 2.0 REPL (type !(help) for commands, !(quit) or Ctrl-D to exit)"
  let stdin ← IO.getStdin
  let stdout ← IO.getStdout
  loop stdin stdout { fuel } ""
where
  loop (stdin : IO.FS.Stream) (stdout : IO.FS.Stream)
      (state : ReplState) (buf : String) : IO UInt32 := do
    stdout.putStr (if buf.isEmpty then "> " else ".. ")
    stdout.flush
    let line ← stdin.getLine
    if line.isEmpty then
      -- EOF
      if !buf.isEmpty && !isBlankOrComment buf then
        match ← evalReplForm state buf with
        | .ok (_, outcome) =>
          if let some msg := outcome.output then
            IO.println msg
        | .error err =>
          IO.eprintln s!"Error: {err}"
      IO.println ""
      return 0
    let combined := if buf.isEmpty then line else buf ++ line
    if isBlankOrComment combined then
      loop stdin stdout state ""
    else if !isBalancedInput combined then
      loop stdin stdout state combined
    else
      match splitTopLevelForms combined with
      | .error err =>
        IO.eprintln s!"Error: {err}"
        loop stdin stdout state ""
      | .ok forms =>
        let mut st := state
        let mut shouldQuit := false
        for form in forms do
          match ← evalReplForm st form with
          | .ok (st', outcome) =>
            st := st'
            if let some msg := outcome.output then
              IO.println msg
            if outcome.quit then
              shouldQuit := true
              break
          | .error err =>
            IO.eprintln s!"Error: {err}"
            break
        if shouldQuit then
          return 0
        else
          loop stdin stdout st ""

/-! ## CLI Subcommand Handlers -/

/-- Resolve `--limit` flag or return `defaultFuel`. -/
def getFuel (p : Parsed) : Nat :=
  match p.flag? "limit" with
  | some f => f.as! Nat
  | none => defaultFuel

/-- Load source from `-e` / `--expr` or a positional file path (falling back to treating a single
non-existent path as an inline expression if `allowInlineFallback` is true). -/
def resolveSource (p : Parsed) (allowInlineFallback : Bool) : IO (Except String String) := do
  if let some exprFlag := p.flag? "expr" then
    return .ok (exprFlag.as! String)
  let targets := p.variableArgsAs! String
  if targets.isEmpty then
    return .error "expected a file path or -e/--expr argument"
  if targets.size > 1 then
    return .error "expected at most one target argument"
  let target := targets[0]!
  let path : System.FilePath := target
  if ← path.pathExists then
    try
      return .ok (← IO.FS.readFile path)
    catch e =>
      return .error s!"failed to read '{target}': {e}"
  else if allowInlineFallback then
    return .ok target
  else
    return .error s!"file not found: '{target}'"

/-- Elaborate the final expression of a `.lurk` script (honoring any preceding `!(def ...)` /
`!(defrec ...)` forms) for Nova proving. -/
def prepareProofExpr (src : String) (fuel : Nat) :
    IO (Except String (Expr × CommMap)) := do
  match splitTopLevelForms src with
  | .error err => return .error err
  | .ok [] => return .error "empty input"
  | .ok forms =>
    let initForms := forms.dropLast
    let lastForm := forms.getLast!
    let mut state : ReplState := { fuel }
    for form in initForms do
      match ← evalReplForm state form with
      | .error err => return .error err
      | .ok (state', _) => state := state'
    match parseSExpr lastForm with
    | .error err => return .error err
    | .ok lastSexp =>
      match elaborateWithState state lastSexp with
      | .error err => return .error err
      | .ok expr => return .ok (expr, state.comms)

/-- Prepare, prove (optionally compressing), verify, and print report for CLI commands. -/
def runProveOnSource (src : String) (fuel : Nat) (compress : Bool) : IO UInt32 := do
  match ← prepareProofExpr src fuel with
  | .error err =>
    IO.eprintln s!"Error: {err}"
    return 1
  | .ok (expr, comms) =>
    match ← proveAndVerifyExpr none expr fuel comms (compress := compress) with
    | .error err =>
      IO.eprintln s!"Error: {err}"
      return 1
    | .ok report =>
      IO.println (formatProveReport report false)
      return if report.completed && report.verified then 0 else 1

/-- Handler for `lurk [FILE]`. -/
def runRoot (p : Parsed) : IO UInt32 := do
  let fuel := getFuel p
  let files := p.variableArgsAs! String
  if files.isEmpty then
    runRepl fuel
  else if files.size > 1 then
    IO.eprintln "Error: expected at most one .lurk file"
    return 1
  else
    let filePath := files[0]!
    let src ←
      try
        pure (Except.ok (← IO.FS.readFile filePath))
      catch e =>
        pure (Except.error s!"failed to read '{filePath}': {e}")
    match src with
    | .error err =>
      IO.eprintln s!"Error: {err}"
      return 1
    | .ok content =>
      let doCompress := p.hasFlag "compress"
      let doProve := p.hasFlag "prove" || doCompress
      let showSteps := p.hasFlag "trace" || p.hasFlag "steps"
      if doProve then
        runProveOnSource content fuel doCompress
      else
        match ← evalSource content { fuel } with
        | .error err =>
          IO.eprintln s!"Error: {err}"
          return 1
        | .ok (_, lastVal?, totalSteps) =>
          match lastVal? with
          | some v =>
            if showSteps then
              IO.println s!"[{totalSteps} iterations] => {formatVal v}"
            else
              IO.println (formatVal v)
          | none =>
            if showSteps then
              IO.println s!"[{totalSteps} iterations] => nil"
          return 0

/-- Handler for `lurk eval`. -/
def runEval (p : Parsed) : IO UInt32 := do
  let fuel := getFuel p
  let exprSrc ←
    match p.flag? "expr" with
    | some f => pure (Except.ok (f.as! String))
    | none =>
      let args := p.variableArgsAs! String
      if args.isEmpty then
        pure (Except.error "missing expression (pass <EXPR> or -e <EXPR>)")
      else
        pure (Except.ok (" ".intercalate args.toList))
  match exprSrc with
  | .error err =>
    IO.eprintln s!"Error: {err}"
    return 1
  | .ok src =>
    let doCompress := p.hasFlag "compress"
    let doProve := p.hasFlag "prove" || doCompress
    if doProve then
      runProveOnSource src fuel doCompress
    else
      match ← evalSource src { fuel } with
      | .error err =>
        IO.eprintln s!"Error: {err}"
        return 1
      | .ok (_, lastVal?, totalSteps) =>
        let v := lastVal?.getD .nil
        IO.println s!"[{totalSteps} iterations] => {formatVal v}"
        return 0

/-- Handler for `lurk repl`. -/
def runReplCmd (p : Parsed) : IO UInt32 :=
  runRepl (getFuel p)

/-- Handler for `lurk prove`. -/
def runProve (p : Parsed) : IO UInt32 := do
  let fuel := getFuel p
  match ← resolveSource p true with
  | .error err =>
    IO.eprintln s!"Error: {err}"
    return 1
  | .ok src =>
    runProveOnSource src fuel (p.hasFlag "compress")

/-- Handler for `lurk parse`. -/
def runParse (p : Parsed) : IO UInt32 := do
  match ← resolveSource p true with
  | .error err =>
    IO.eprintln s!"Error: {err}"
    return 1
  | .ok src =>
    match parseProgram src with
    | .error err =>
      IO.eprintln s!"Parse error: {err}"
      return 1
    | .ok sexp =>
      match elaborate sexp with
      | .error err =>
        IO.eprintln s!"Elaboration error: {err}"
        return 1
      | .ok expr =>
        if p.hasFlag "ast" then
          IO.println s!"SExpr: {repr sexp}"
          IO.println s!"Expr:  {repr expr}"
        else
          IO.println s!"SExpr: {sexp}"
          IO.println s!"Expr:  {repr expr}"
        return 0

/-! ## `lean4-cli` Command Definitions -/

/-- `lurk eval` subcommand. -/
def evalCmd : Cmd := `[Cli|
  eval VIA runEval; ["0.1.0"]
  "Parse, elaborate, and evaluate a single Lurk expression."

  FLAGS:
    l, limit : Nat;    "Maximum evaluation steps (default: 100000)."
    e, expr : String;  "Lurk expression to evaluate."
    prove;             "Generate and verify a Nova RecursiveSNARK proof."
    compress;          "Compress the Nova proof via ZK Spartan + IPA."

  ARGS:
    ...input : String; "Lurk expression to evaluate."
]

/-- `lurk repl` subcommand. -/
def replCmd : Cmd := `[Cli|
  repl VIA runReplCmd; ["0.1.0"]
  "Launch the interactive Lurk REPL."

  FLAGS:
    l, limit : Nat;    "Maximum evaluation steps per expression (default: 100000)."
]

/-- `lurk prove` subcommand. -/
def proveCmd : Cmd := `[Cli|
  prove VIA runProve; ["0.1.0"]
  "Generate and verify a Nova RecursiveSNARK proof for a Lurk file or expression."

  FLAGS:
    l, limit : Nat;    "Maximum evaluation steps (default: 100000)."
    e, expr : String;  "Lurk expression to prove (instead of a file)."
    compress;          "Compress the Nova proof via ZK Spartan + IPA."

  ARGS:
    ...target : String; "Path to a .lurk file, or an inline Lurk expression."
]

/-- `lurk parse` subcommand. -/
def parseCmd : Cmd := `[Cli|
  parse VIA runParse; ["0.1.0"]
  "Parse and elaborate a Lurk file or expression, printing SExpr and core Expr."

  FLAGS:
    e, expr : String;  "Lurk expression to parse (instead of a file)."
    ast;               "Print raw Repr of both SExpr and elaborated Expr."

  ARGS:
    ...target : String; "Path to a .lurk file, or an inline Lurk expression."
]

/-- Root `lurk` CLI command. -/
def lurkCmd : Cmd := `[Cli|
  lurk VIA runRoot; ["0.1.0"]
  "Lurk 2.0 interpreter, interactive REPL, and Nova IVC prover."

  FLAGS:
    l, limit : Nat;    "Maximum evaluation steps (default: 100000)."
    prove;             "Generate and verify a Nova RecursiveSNARK proof."
    compress;          "Compress the Nova proof via ZK Spartan + IPA."
    trace;             "Print evaluation step count."
    steps;             "Print evaluation step count (alias for --trace)."

  ARGS:
    ...file : String;  "Optional .lurk file to evaluate (launches REPL if omitted)."

  SUBCOMMANDS:
    evalCmd;
    replCmd;
    proveCmd;
    parseCmd
]

/-- Executable entry point helper for `lurk`. -/
def runMain (args : List String) : IO UInt32 :=
  lurkCmd.validate args

end Lurk.CLI
