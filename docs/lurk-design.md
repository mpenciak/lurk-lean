# Lurk Language and Backend VM Design (`E5`)

This document is the complete, authoritative specification and implementation blueprint for the
(mini) Lurk 2.0 language, frontend, abstract machine, pointer store, R1CS step circuit, Nova IVC
integration, and formal verification suite (`TODO.md` item `E5`; requirements `R5`–`R11` in
[requirements.md](requirements.md); decisions `D53`–`D60` in [decisions.md](decisions.md)).

Every choice in this document is **Decided** (`R5`–`R11`, `D53`–`D60`). Working agents implementing
any slice of `E5` should follow the types, tag encodings, reduction rules, gadget contracts, and
theorem shapes specified here without inventing ad-hoc variants; if an unforeseen implementation
detail comes up, record it as an `I` entry in [open-questions.md](open-questions.md) per
[`AGENTS.md`](../AGENTS.md).

---

## 1. Architecture Overview

The implementation is organized as a five-stage pipeline from surface syntax down to Pallas/Vesta
Nova `RecursiveSNARK` proofs, with formal refinement bridges in `proofs/` (`D12`, `D57`, `D60`):

```mermaid
flowchart TD
  Text[".lurk Text Source"] -->|"ParseIt (Lurk/Lang/Parser.lean)"| SExpr["Surface SExpr"]
  DSL["Lean DSL [lurk_sexp| ...]"] --> SExpr
  DSLDirect["Lean DSL [lurk| ...] (with $(x) splices)"] -->|"Compile-time shared elaborator"| Expr["Core De Bruijn Expr AST"]
  SExpr -->|"Lurk.Lang.elaborate"| Expr
  Expr -->|"Total 1-step CEK.step? + evalFuel"| CEK["Tree CEK Machine (State = Control × Env × Cont)"]
  CEK <-->|"BigStep ≃ CEK* (proofs/)"| BigStep["Inductive BigStep Semantics"]
  CEK <-->|"encodeState / Store (collision extraction)"| PtrVM["Pointer VM (3 × Ptr VestaFp = 6 wires + Store)"]
  PtrVM <-->|"Verified StepCircuitWithAdvice 6 Store"| Circuit["Muxed R1CS Step Circuit (VestaFp)"]
  Circuit -->|"Lurk/Nova/IVC.lean"| Nova["Pallas/Vesta Nova RecursiveSNARK"]
```

### Fixed Architectural Invariants

1. **Runtime field (`D49`, `I25`)**: In our Pallas/Vesta Nova cycle, Primary augmented circuits run
   over `VestaFp` (scalar field of Pallas, modulus `Pasta.q`) and commit on `Pallas`. Consequently,
   all Lurk `Num` scalars, pointer tags, Poseidon hashes, and VM wires live natively in **`VestaFp`**.
2. **Mathlib-free runtime (`D4`, `D53`)**: Everything in the root `lurk` package (`Lurk/Lang/*`,
   `Lurk/VM/*`, `Tests/*`) must remain free of Mathlib. `fgdorais/lean4-parseit` (`v1.0.0`,
   targeting `leanprover/lean4:v4.36.0` with Lean's `module` system per `D31`) is the sole external
   Lake dependency of `lurk`. All formal semantics equivalence and circuit soundness/completeness
   theorems live in `proofs/LurkProofs/`.
3. **Lean `module` system (`D31`)**: Every new `.lean` file in both `lurk` and `lurkProofs` begins
   with `module`, uses `public import`, and encapsulates internal proof-carrying or heavy structures
   behind plain `public section` where needed so `lake build --wfail` passes on both packages.

---

## 2. Package and Module Layout

### 2.1 Root `lakefile.toml` Dependency (`D53`)

Add `ParseIt` pinned to release tag `v1.0.0` (`b85d32afc91c47b4fcda653acf2cde56846dde44`):

```toml
[[require]]
name = "ParseIt"
git = "https://github.com/fgdorais/lean4-parseit"
rev = "v1.0.0"
```

### 2.2 Runtime Modules (`Lurk/`)

| Module | Responsibility |
| :--- | :--- |
| `Lurk/Lang/SExpr.lean` | `SExpr` inductive type, constructors (`mkSym`, `list`, `dottedList`), pretty-printer (`ToString`). |
| `Lurk/Lang/AST.lean` | `Op1`, `Op2`, `Expr` (de Bruijn core AST), `Val` (runtime values), `Expr.WellFormed`. |
| `Lurk/Lang/Elaborate.lean` | Shared `SurfaceSExpr Hole` elaborator: `elaborate : SExpr → Except ElabError Expr` (desugaring, currying, lexical resolution, static validation). |
| `Lurk/Lang/Parser.lean` | `ParseIt` lexer and parser (`parseSExpr`, `parseProgram`, `parseAndElaborate`) for `.lurk` text. |
| `Lurk/Lang/DSL.lean` | Embedded Lean macros `[lurk_sexp| ...]` (`: SExpr`) and `[lurk| ...]` (`: Expr`) with `$(e)` antiquotations (`ToLurkSExpr`, `ToLurkExpr`). |
| `Lurk/Lang/CEK.lean` | Native tree-level `CEK` types (`Control`, `Cont`, `State`), `CommOracle`, `evalOp1`, `evalOp2`, total 1-step `CEK.step?`, `CommMap`-threaded `evalFuel`, and symbol/commitment Poseidon helpers (`hashSym`, `commitHash`, `encodeVal`). |
| `Lurk/VM/Tag.lean` | Canonical numeric `Tag` constants in `VestaFp` (`Val`, `Env`/`Pair`/`Op`, `Lookup`, `Expr`, `Cont`) and `Op1`/`Op2` numeric codes. |
| `Lurk/VM/Store.lean` | Content-addressed `Store` (`pairs`, `comms`, `syms`), `internExpr` / `internState` / `reifyVal`, and advice instances (`HasPairPreimage`, `HasCommPreimage`). |
| `Lurk/VM/PointerStep.lean` | Native 6-wire pointer machine (`PtrState`, `ptrStep : Store → PtrState → Except String (PtrState × Store)`) mirroring `CEK.step?` step-for-step. |
| `Lurk/VM/CircuitGadgets.lean` | Conditional opening and `U64` gadgets (`condUnconsPair`, `condOpenComm`, zero-gated `u64Add`/`u64SubLt`/`u64Mul`/`u64DivRem`, `u64Truncate`). |
| `Lurk/VM/StepCircuit.lean` | `lurkStepCircuit : StepCircuitWithAdvice 6 Store` (naive one-hot muxed CEK step circuit) and end-to-end `Lurk.VM.prove` / `Lurk.VM.verify` wrappers over `Nova.RecursiveSNARK`. |

Also register the two new Poseidon domain tags in `Lurk/Gadgets/DomainTag.lean` (Section 6.1).

### 2.3 Test Modules (`Tests/`)

- `Tests/LurkParserDSL.lean`: parser round-trips, comments, dotted pairs, `u64`/hex/negative literals,
  `[lurk_sexp| ...]` and `[lurk| ...]` antiquotations, and static error rejection tests.
- `Tests/LurkEval.lean`: `evalFuel` tests covering closures, currying, `letrec` recursion (factorial,
  Fibonacci, higher-order `map`/`fold`), `Num` and `U64` arithmetic/casts/comparisons, `quote`/`cons`/
  `car`/`cdr`/`atom`/`eq`, commitments (`commit`, `hide`, `open`, `secret`, functional commitments),
  and deterministic `Cont.error` transitions.
- `Tests/LurkVM.lean`: differential tests checking `CEK.step?` vs. `PointerStep.ptrStep` vs.
  standalone `lurkStepCircuit` witness + R1CS checker across every `Expr`, `Cont`, `Op1`, `Op2`, and
  error transition, plus negative forged-witness tests.
- `Tests/LurkNovaIVC.lean`: end-to-end multi-step `Nova.RecursiveSNARK` prove/verify tests running
  recursive Lurk programs (including functional commitments) on the Pallas/Vesta cycle.

### 2.4 Proof Modules (`proofs/LurkProofs/`)

- `LurkProofs/Lang/BigStep.lean`: fuel-free inductive `BigStep` relation over `Expr`, adequacy
  theorem `BigStep ≃ CEK*` for terminating runs, and soundness/completeness of `evalFuel`.
- `LurkProofs/VM/Collision.lean`: `PoseidonCollision` definition and injectivity-up-to-collision
  lemmas for `hashSym`, `encodeVal`, `encodeExpr`, `encodeEnv`, `encodeCont`, and `commitHash`.
- `LurkProofs/VM/CircuitGadgets.lean` & `Causality/VMGadgets.lean`: `Spec` / `Verified` proofs for
  `condUnconsPair`, `condOpenComm`, and the `U64` arithmetic/comparison gadgets.
- `LurkProofs/VM/StepSoundness.lean`: end-to-end `lurkStepCircuit` soundness (with deterministic
  `PoseidonCollision` extraction, `D60`) and completeness (`R10`).

---

## 3. Surface Syntax, Parser, and Embedded DSL (`R5`–`R7`, `D53`, `D54`)

### 3.1 `SExpr` Representation (`Lurk/Lang/SExpr.lean`)

```lean
inductive SExpr where
  | nil
  | sym (name : String)
  | num (val : VestaFp)
  | u64 (val : UInt64)
  | cons (car cdr : SExpr)
  deriving DecidableEq, Repr, Inhabited
```

- **Symbol normalization invariant (`SExpr.WellFormed`)**: the string `"nil"` is never stored as
  `SExpr.sym "nil"`; `SExpr.mkSym s` returns `.nil` if `s == "nil"` and `.sym s` otherwise. The
  boolean truth constant `t` is represented as `SExpr.sym "t"`.
- Helper constructors:
  - `SExpr.list (xs : List SExpr) : SExpr := xs.foldr .cons .nil`
  - `SExpr.dottedList (init : List SExpr) (tail : SExpr) : SExpr := init.foldr .cons tail`

### 3.2 Lexical and Grammar Rules (`Lurk/Lang/Parser.lean`)

Implemented with `ParseIt` (`fgdorais/lean4-parseit`):

- **Whitespace and comments**: ASCII `' '`, `'\t'`, `'\r'`, `'\n'` and line comments `; ... \n` (to
  end-of-line or EOF) are skipped between tokens.
- **Tokens and atoms**:
  1. **`U64` literals** (unsigned only, `u64` suffix):
     - Decimal `[0-9]+u64` or hexadecimal `0x[0-9a-fA-F]+u64`, not immediately followed by a symbol
       character.
     - Reject with a parse error if the parsed natural number `n ≥ 2^64`.
     - Produces `SExpr.u64 (UInt64.ofNat n)`.
  2. **`Num` (`VestaFp`) literals**:
     - Optional `-` followed immediately by `[0-9]+` or `0x[0-9a-fA-F]+`, not immediately followed
       by a symbol character (so `-42` is a negative field literal, whereas standalone `-` is
       `SExpr.sym "-"` and `-foo` is `SExpr.sym "-foo"`).
     - Reject with a parse error if the unsigned magnitude `mag ≥ Pasta.q` (prevents silent modular
       wraparound on oversized literals).
     - Produces `SExpr.num (VestaFp.ofNat mag)` (or `- VestaFp.ofNat mag` when `-` is present).
  3. **Symbols** (case-sensitive):
     - Initial character: ASCII letter `a-z`, `A-Z`, or symbol punctuation from
       `+ - * / % = < > ! ? _ & $ ^ ~ :` (note: standalone `.` is reserved for dotted pairs).
     - Subsequent characters: any initial character, ASCII digit `0-9`, or `.`.
     - Mapped through `SExpr.mkSym` (`"nil"` → `SExpr.nil`, `"t"` → `SExpr.sym "t"`).
  4. **Quote shorthand**: `' <sexpr>` parses as `SExpr.list [.sym "quote", e]`.
  5. **Lists and dotted pairs**:
     - `()` parses as `SExpr.nil`.
     - `(e₁ e₂ ... eₙ)` (`n ≥ 1`) parses as `SExpr.list [e₁, ..., eₙ]`.
     - `(e₁ ... eₙ . tail)` (`n ≥ 1`) parses as `SExpr.dottedList [e₁, ..., eₙ] tail`.
- **`parseSExpr : String → Except String SExpr`**: parses one `SExpr` surrounded by optional
  whitespace/comments and requires EOF.
- **`parseProgram : String → Except String SExpr`**: parses one or more top-level `SExpr`s; returns
  `e` when there is a single expression and wraps multiple top-level expressions `e₁ ... eₖ` into
  `(begin e₁ ... eₖ)`.

### 3.3 Embedded Lean DSL with Antiquotations (`Lurk/Lang/DSL.lean`)

Define a custom syntax category `declare_syntax_cat lurk_sexp` mirroring Section 3.2 plus Lean
antiquotations `$(t:term)`:

1. **S-expression macro `[lurk_sexp| s]` (`: SExpr`)**:
   - Uses typeclass `ToLurkSExpr α` (`toLurkSExpr : α → SExpr`), with instances for `SExpr`,
     `VestaFp`, `UInt64`, `Nat` (`SExpr.num ∘ VestaFp.ofNat`), `Int`, and `Bool`
     (`true ↦ .sym "t"`, `false ↦ .nil`).
2. **Direct AST elaborator `[lurk| s]` (`: Expr`)**:
   - Uses parameterized `SurfaceSExpr Hole` (`Hole = Empty` for `SExpr`, `Hole = TSyntax \`term` for
     `[lurk| ...]`) so **one** shared elaboration implementation (`Lurk/Lang/Elaborate.lean`) drives
     both `.lurk` files and `[lurk| ...]`.
   - Runs lexical resolution, desugaring, and arity checking at **Lean compile time**, reporting
     malformed Lurk syntax as standard Lean elaboration errors at the macro call site.
   - Splices `$(e)` via typeclass `ToLurkExpr α` (`toLurkExpr : α → Expr`), with instances for
     `Expr` (assumed closed: `Expr.Closed`), `Val` (`Expr.val`), `VestaFp`, `UInt64`, `Nat`, `Bool`,
     and `SExpr` (`fun s => Expr.val (Val.ofSExpr s)`). Because spliced expressions are closed, they
     require no de Bruijn shifting under binders.

---

## 4. Core De Bruijn AST, Values, and Elaboration (`R7`, `D54`, `D55`)

### 4.1 Operators, Core `Expr`, and Runtime `Val` (`Lurk/Lang/AST.lean`)

```lean
/-- Unary built-in operators (codes 0..8). -/
inductive Op1 where
  | car     -- 0: (car nil) = nil; (car (a . b)) = a; else Error
  | cdr     -- 1: (cdr nil) = nil; (cdr (a . b)) = b; else Error
  | atom    -- 2: (atom (_ . _)) = nil; else 't
  | commit  -- 3: (commit v) = (hide 0 v)
  | open_   -- 4: (open c) on Comm/Num recovers committed payload via advice; else Error
  | secret  -- 5: (secret c) on Comm/Num recovers blinding Num via advice; else Error
  | num     -- 6: casts Num/U64/Comm payload to Num; else Error
  | u64     -- 7: truncates Num/U64 low 64 bits to U64; else Error
  | comm    -- 8: casts Num/Comm payload to Comm; else Error
  deriving DecidableEq, Repr, Inhabited

/-- Binary built-in operators (codes 0..12). -/
inductive Op2 where
  | cons    -- 0: (cons a b) = (a . b)
  | hide    -- 1: (hide (s : Num) v) = Comm(commitHash s v); else Error
  | eq      -- 2: structural equality on all Val ('t or nil)
  | numEq   -- 3: `=` on (Num, Num) or (U64, U64); mixed/non-numeric -> Error
  | add     -- 4: `+` on (Num, Num) mod q or (U64, U64) mod 2^64; else Error
  | sub     -- 5: `-` on (Num, Num) mod q or (U64, U64) mod 2^64; else Error
  | mul     -- 6: `*` on (Num, Num) mod q or (U64, U64) mod 2^64; else Error
  | div     -- 7: `/` field div on (Num, Num) or unsigned div on (U64, U64); /0 or mismatch -> Error
  | mod     -- 8: `%` unsigned rem on (U64, U64) only; %0 or non-U64 -> Error
  | lt      -- 9: `<` unsigned on (U64, U64) only; else Error
  | le      -- 10: `<=` unsigned on (U64, U64) only; else Error
  | gt      -- 11: `>` unsigned on (U64, U64) only; else Error
  | ge      -- 12: `>=` unsigned on (U64, U64) only; else Error
  deriving DecidableEq, Repr, Inhabited

mutual
  /-- Core curried, de Bruijn-indexed Lurk AST. -/
  inductive Expr where
    | val (v : Val)
    | var (idx : Nat)
    | lam (body : Expr)
    | app (fn arg : Expr)
    | let_ (rhs body : Expr)
    | letrec (fnBody body : Expr)
    | if_ (cond thenBranch elseBranch : Expr)
    | unop (op : Op1) (arg : Expr)
    | binop (op : Op2) (arg1 arg2 : Expr)
    deriving DecidableEq, Repr

  /-- First-class runtime values. -/
  inductive Val where
    | nil
    | sym (name : String)
    | num (v : VestaFp)
    | u64 (v : UInt64)
    | comm (h : VestaFp)
    | cons (car cdr : Val)
    | closure (body : Expr) (env : List Val)
    | recClosure (fnBody : Expr) (env : List Val)
    deriving DecidableEq, Repr
end
```

- **`Val.WellFormed` / `Expr.WellFormed`**:
  - `Val.sym name` has `name ≠ "nil"`.
  - `Expr.var idx` satisfies `idx < Pasta.q` (`elaborate` enforces `idx < 2^32 < Pasta.q`, ensuring
    `VestaFp.ofNat idx` never wraps modulo `Pasta.q` and needs zero range-check constraints in
    circuit).
- **Dynamic `eval` is intentionally excluded (`D54`)**: code is statically elaborated to de Bruijn
  `Expr` before execution, avoiding an in-circuit S-expression parser and symbol resolver. Quoted
  lists/symbols (`quote`) and higher-order functional commitments (`(commit (lambda (x) ...))` and
  `((open c) arg)`) are supported directly over `Val`.

### 4.2 Elaboration and Desugaring Rules (`Lurk/Lang/Elaborate.lean`)

`elaborate` maintains a lexical environment `ctx : List (Option String)` (`none` represents an
unnamed compiler-inserted binder slot for `begin`, `or`, or 0-arg `lambda` so outer de Bruijn
indices shift accurately).

- **Reserved special-form keywords** (cannot be bound as variable/parameter names, alongside `nil`
  and `t`): `quote`, `lambda`, `fn`, `let`, `let*`, `letrec`, `if`, `begin`, `and`, `or`, `cond`.
- **Atoms**:
  - `.nil` → `.val .nil`
  - `.num x` → `.val (.num x)`
  - `.u64 u` → `.val (.u64 u)`
  - `.sym "t"` → `.val (.sym "t")`
  - `.sym s` →
    1. If `some s` occurs in `ctx` at innermost index `idx`: `.var idx` (fail if `idx ≥ 2^32`).
    2. Else if `s` names a built-in `Op1` (`car`, `cdr`, `atom`, `commit`, `open`, `secret`, `num`,
       `u64`, `comm`): eta-expand to `.lam (.unop op (.var 0))` so built-ins work as first-class
       functions (e.g. `(map car xs)`).
    3. Else if `s` names a built-in `Op2` (`cons`, `hide`, `eq`, `=`, `+`, `-`, `*`, `/`, `%`, `<`,
       `<=`, `>`, `>=`): eta-expand to `.lam (.lam (.binop op (.var 1) (.var 0)))`.
    4. Else fail statically with `ElabError.unboundVariable s`.
- **Special forms**:
  - `(quote d)` → `.val (Val.ofSExpr d)` (where `Val.ofSExpr` converts `SExpr` structurally into
    `Val`).
  - `(lambda (p₁ ... pₙ) b₁ ... bₘ)` / `(fn (p₁ ... pₙ) b₁ ... bₘ)` (`m ≥ 1`):
    - Validate each `pᵢ` is a bindable symbol with no duplicates in `p₁ ... pₙ`.
    - Let `bodySExpr := (begin b₁ ... bₘ)`.
    - If `n = 0`: `.lam (elab (none :: ctx) bodySExpr)`.
    - If `n ≥ 1`: nested `.lam` from `p₁` outermost to `pₙ` innermost
      (`some pₙ :: ... :: some p₁ :: ctx`).
  - `(let ((x₁ e₁) ... (xₙ eₙ)) b₁ ... bₘ)` and alias `let*` (`m ≥ 1`, sequential per `lurk-beta`):
    - `n = 0`: `elab ctx (begin b₁ ... bₘ)`.
    - `n ≥ 1`: `.let_ (elab ctx e₁) (elab (some x₁ :: ctx) (let ((x₂ e₂) ... (xₙ eₙ)) b₁ ... bₘ))`.
  - `(letrec ((x₁ e₁) ... (xₙ eₙ)) b₁ ... bₘ)` (`m ≥ 1`, sequential per `lurk-beta`):
    - `n = 0`: `elab ctx (begin b₁ ... bₘ)`.
    - `n ≥ 1`: let `restSExpr := (letrec ((x₂ e₂) ... (xₙ eₙ)) b₁ ... bₘ)`:
      1. **Lambda RHS** `e₁ = (lambda (p₁ ... pₖ) lb₁ ... lbₘ)` (or `fn`): elaborate `(lambda ...)`
         under `some x₁ :: ctx`, producing `.lam fnBody` (for any `k ≥ 0`, currying guarantees the
         outer `.lam` binds `p₁`—or dummy `none` when `k = 0`—at index `0` and `x₁` at index `1`,
         with inner parameters shifting both uniformly!), and emit
         `.letrec fnBody (elab (some x₁ :: ctx) restSExpr)`.
      2. **Non-lambda RHS where `x₁` is not free in `e₁`**: emit
         `.let_ (elab ctx e₁) (elab (some x₁ :: ctx) restSExpr)`.
      3. **Non-lambda RHS where `x₁` occurs free in `e₁`**: fail statically with
         `ElabError.nonLambdaRecursiveBinding x₁` (in strict CBV Lisp without cyclic cons cells,
         self-referential non-lambda bindings cannot produce a value; restricting recursive `letrec`
         RHS to syntactic lambdas eliminates uninitialized `Dummy` slots and avoids the de Bruijn
         index-shift bug that would arise if an inner `let` extended `closedEnv` before `lambda`).
  - `(if c t e)` → `.if_ (elab ctx c) (elab ctx t) (elab ctx e)`.
  - `(begin)`:
    - `(begin)` → `.val .nil`
    - `(begin e)` → `elab ctx e`
    - `(begin e₁ e₂ ... eₘ)` → `.let_ (elab ctx e₁) (elab (none :: ctx) (begin e₂ ... eₘ))`
  - `(and)`:
    - `(and)` → `.val (.sym "t")`
    - `(and e)` → `elab ctx e`
    - `(and e₁ e₂ ... eₘ)` → `.if_ (elab ctx e₁) (elab ctx (and e₂ ... eₘ)) (.val .nil)`
  - `(or)`:
    - `(or)` → `.val .nil`
    - `(or e)` → `elab ctx e`
    - `(or e₁ e₂ ... eₘ)` →
      `.let_ (elab ctx e₁) (.if_ (.var 0) (.var 0) (elab (none :: ctx) (or e₂ ... eₘ)))`
  - `(cond clause₁ ... clauseₘ)`:
    - `(cond)` → `.val .nil`
    - `(cond (else b₁ ... bₖ))` (when `else` is the final clause and not shadowed in `ctx`) →
      `elab ctx (begin b₁ ... bₖ)`
    - `(cond (c₁ b₁ ... bₖ) rest...)` →
      `.if_ (elab ctx c₁) (elab ctx (begin b₁ ... bₖ)) (elab ctx (cond rest...))`
  - `(not e)` / `(null? e)` (when not shadowed in `ctx`) → `.if_ (elab ctx e) (.val .nil) (.val (.sym "t"))`.
- **Operator and general applications `(head a₁ ... aₙ)`**:
  - Dotted/improper call lists `(f a . b)` (where tail `≠ nil`) fail with `ElabError.improperList`.
  - If `head = .sym s` is not shadowed in `ctx`:
    - If `s` is a built-in `Op1`: require `n = 1`, emit `.unop op (elab ctx a₁)` (else `ElabError.arityMismatch`).
    - If `s` is `+` or `*` and `n ≥ 2`: left-associate `(op (op a₁ a₂) a₃ ...)`; if `n < 2`, fail with `ElabError.arityMismatch`.
    - If `s` is any other built-in `Op2`: require `n = 2`, emit `.binop op (elab ctx a₁) (elab ctx a₂)`.
  - Otherwise (general function call):
    - If `n = 0` (`(f)`): `.app (elab ctx head) (.val .nil)` (matches `0`-arg `(lambda () ...)`).
    - If `n ≥ 1` (`(f a₁ ... aₙ)`): left-nested `.app (... (.app (elab ctx head) (elab ctx a₁)) ...) (elab ctx aₙ)`.

---

## 5. Formal Operational Semantics (`R8`, `R9`, `D56`, `D57`)

### 5.1 CEK Machine Types (`Lurk/Lang/CEK.lean`)

```lean
abbrev Env := List Val

inductive Control where
  | expr (e : Expr)
  | lookup (idx : Nat)
  deriving DecidableEq, Repr

inductive Cont where
  | outermost
  | terminal
  | error
  | lookup (savedEnv : Env) (k : Cont)
  | arg (argExpr : Expr) (savedEnv : Env) (k : Cont)
  | func (fnVal : Val) (k : Cont)
  | let_ (body : Expr) (savedEnv : Env) (k : Cont)
  | if_ (thenExpr elseExpr : Expr) (savedEnv : Env) (k : Cont)
  | unop (op : Op1) (k : Cont)
  | binop1 (op : Op2) (arg2 : Expr) (savedEnv : Env) (k : Cont)
  | binop2 (op : Op2) (val1 : Val) (k : Cont)
  deriving DecidableEq, Repr

structure State where
  control : Control
  env : Env
  cont : Cont
  deriving DecidableEq, Repr
```

- **Initial state**: `State.init (e : Expr) : State := ⟨.expr e, [], .outermost⟩`.
- **Canonical error state**: `State.errorState : State := ⟨.expr (.val .nil), [], .error⟩`.
  Clearing both `control` and `env` on transition to `.error` prevents leaking private environment
  bindings in public Nova outputs (matching `Cont.outermost → Cont.terminal` clearing `env := []`)
  and lets all circuit error branches share one constant target state.
- **Truthiness (`D56`)**: `Val.nil` is false; **every** other `Val` (including `.num 0`, `.u64 0`,
  `.sym "t"`, `.cons _ _`, closures) is truthy. Boolean predicates (`atom`, `eq`, `=`, `<`, `<=`,
  `>`, `>=`) return `Val.sym "t"` for true and `Val.nil` for false.

### 5.2 Commitment Oracle and Monotonicity

Opening a cryptographic commitment `(open h)` or `(secret h)` on `Val.comm h` / `Val.num h` recovers
`(secret, payload)` from its Poseidon digest `h = commitHash secret payload`. Because no R1CS prover
can prove *non-existence* of a Poseidon preimage, calling `open`/`secret` on a `Comm`/`Num` digest
for which no preimage is known must be **stuck (`none`)**, whereas calling `open`/`secret` on a
wrong tag (such as `Cons` or `Sym`) is a deterministic runtime type error (`some errorState`).

```lean
/-- Partial map from commitment digests to valid `(secret, payload)` preimages. -/
abbrev CommOracle := VestaFp → Option (VestaFp × Val)

def CommOracle.Valid (co : CommOracle) : Prop :=
  ∀ h s v, co h = some (s, v) → commitHash s v = h
```

### 5.3 Exact 1-Step Transition Function (`CEK.step?`)

`CEK.step? (co : CommOracle) (s : State) : Option State` is **non-recursive** (total in Lean with
zero fuel):

1. **Stutter (`s.cont = .terminal` or `s.cont = .error`)**:
   - Return `some s` (`s ↦ s` 1-step fixed point, `D56`).
2. **Value continuation dispatch (`s.control = .expr (.val v)`, `s.cont ∉ {.terminal, .error}`)**:
   - `.outermost` → `some ⟨.expr (.val v), [], .terminal⟩` (erases `env`).
   - `.arg argE savedEnv k` → `some ⟨.expr argE, savedEnv, .func v k⟩`.
   - `.func (.closure body closedEnv) k` → `some ⟨.expr body, v :: closedEnv, k⟩`.
   - `.func (.recClosure fnBody closedEnv) k` →
     `some ⟨.expr fnBody, v :: .recClosure fnBody closedEnv :: closedEnv, k⟩`.
   - `.func _ k` (non-function value) → `some State.errorState`.
   - `.let_ body savedEnv k` → `some ⟨.expr body, v :: savedEnv, k⟩`.
   - `.if_ thenE elseE savedEnv k` →
     `if v == .nil then some ⟨.expr elseE, savedEnv, k⟩ else some ⟨.expr thenE, savedEnv, k⟩`.
   - `.unop op k` →
     - `evalOp1 co op v = .ok v'` → `some ⟨.expr (.val v'), s.env, k⟩`
     - `evalOp1 co op v = .typeError` → `some State.errorState`
     - `evalOp1 co op v = .missingPreimage` → `none`
   - `.binop1 op arg2 savedEnv k` → `some ⟨.expr arg2, savedEnv, .binop2 op v k⟩`.
   - `.binop2 op v1 k` →
     - `evalOp2 op v1 v = .ok v'` → `some ⟨.expr (.val v'), s.env, k⟩`
     - `evalOp2 op v1 v = .error` → `some State.errorState`
   - `.lookup _ _` (unreachable from valid start states) → `some State.errorState`.
3. **Variable lookup start (`s.control = .expr (.var idx)`, `s.cont ∉ {.terminal, .error}`, 4-hop per `I35` / `RG-116`)**:
   - `idx ∈ {0, 1, 2, 3}`:
     - If `s.env[idx]? = some v` → `some ⟨.expr (.val v), s.env, s.cont⟩` (resolved in 1 step
       without allocating `Cont.lookup`).
     - Else → `some State.errorState`.
   - `idx ≥ 4`:
     - If `s.env.length ≥ 4` → `some ⟨.lookup (idx - 4), s.env.drop 4, .lookup s.env s.cont⟩`.
     - Else → `some State.errorState`.
4. **Variable lookup hop (`s.control = .lookup idx`, `s.cont ∉ {.terminal, .error}`, 4-hop per `I35` / `RG-116`)**:
   - If `s.cont = .lookup savedEnv origCont`:
     - `idx ∈ {0, 1, 2, 3}`:
       - If `s.env[idx]? = some v` → `some ⟨.expr (.val v), savedEnv, origCont⟩`.
       - Else → `some State.errorState`.
     - `idx ≥ 4`:
       - If `s.env.length ≥ 4` → `some ⟨.lookup (idx - 4), s.env.drop 4, s.cont⟩`.
       - Else → `some State.errorState`.
   - Else (malformed state where `s.cont ≠ .lookup _ _`) → `some State.errorState`.
5. **Compound expression steps (`s.control = .expr e`, `s.cont ∉ {.terminal, .error}`)**:
   - `.lam body` → `some ⟨.expr (.val (.closure body s.env)), s.env, s.cont⟩`
   - `.letrec fnBody body` →
     `let rv := Val.recClosure fnBody s.env; some ⟨.expr body, rv :: s.env, s.cont⟩`
   - `.app fnE argE` → `some ⟨.expr fnE, s.env, .arg argE s.env s.cont⟩`
   - `.let_ rhs body` → `some ⟨.expr rhs, s.env, .let_ body s.env s.cont⟩`
   - `.if_ condE thenE elseE` → `some ⟨.expr condE, s.env, .if_ thenE elseE s.env s.cont⟩`
   - `.unop op argE` → `some ⟨.expr argE, s.env, .unop op s.cont⟩`
   - `.binop op arg1 arg2` → `some ⟨.expr arg1, s.env, .binop1 op arg2 s.env s.cont⟩`

### 5.4 Executable `evalFuel` and Big-Step Equivalence (`D57`)

- **Executable interpreter (`Lurk/Lang/CEK.lean`)**: `evalFuel` threads a concrete
  `CommMap := Std.HashMap VestaFp (VestaFp × Val)` (automatically inserting
  `commitHash s v ↦ (s, v)` whenever `Op1.commit` or `Op2.hide` produces a commitment, and accepting
  optional pre-seeded external commitments), running up to `fuel : Nat` steps and returning:
  - `.terminal (v : Val) (steps : Nat) (comms : CommMap)`
  - `.error (steps : Nat)`
  - `.outOfFuel (state : State)`
  - `.missingCommitment (hash : VestaFp)`
- **Big-step relational semantics (`proofs/LurkProofs/Lang/BigStep.lean`)**:
  Define an inductive relation `BigStep (co : CommOracle) : Env → Expr → Result → Prop`
  (`Result = .val Val | .err`) directly over `Expr` without continuations, and prove:
  `BigStep co [] e (.val v) ↔ ∃ n, CEK.Steps co n (State.init e) ⟨.expr (.val v), [], .terminal⟩`
  and `BigStep co [] e .err ↔ ∃ n, CEK.Steps co n (State.init e) State.errorState`.

---

## 6. Backend Pointer VM, Poseidon Hashing, and Store (`D58`)

### 6.1 Domain-Separation Tags (`Lurk/Gadgets/DomainTag.lean`)

All cryptographic hashes in the Lurk VM use our already-verified width-5 Neptune Poseidon
permutation **`neptuneVestaT5`** (`t = 5`, `R_F = 8`, `R_P = 56`, `x^5`, verified bijective over
`VestaFp` in `proofs/LurkProofs/PastaField.lean`). No new Poseidon parameter sets are needed.

Three disjoint capacity-lane domain tags separate the three hash roles:

1. **Heap pair hashes (`poseidonHashPtrs neptuneVestaT5`)**:
   - Capacity lane 0 = `DomainTag.merkleArity4` (`15`, matching `poseidonHash4Gadget` in
     `Lurk/Gadgets/Poseidon.lean`).
   - Input state: `#v[15, left.tag, left.hash, right.tag, right.hash]`, output = lane `1`.
2. **Commitment hashes (`poseidonCommHash`)**:
   - Add `def lurkCommTag : Nat := customTag 6` (`6 * 2^40`) to `Lurk/Gadgets/DomainTag.lean`.
   - Input state: `#v[(lurkCommTag : VestaFp), secret, payload.tag, payload.hash, 0]`,
     output = lane `1` of `poseidonPerm neptuneVestaT5`.
3. **Symbol hashes (`hashSym : String → VestaFp`)** (computed statically outside the circuit):
   - Add `def lurkSymTag : Nat := customTag 7` (`7 * 2^40`) to `Lurk/Gadgets/DomainTag.lean`.
   - Encode `s.toUTF8` into 31-byte little-endian `VestaFp` limbs (`< 2^248 < Pasta.q`), group into
     3-limb blocks `blocks : List (Vector VestaFp 3)` (padding any trailing partial block with `0`),
     initialize `acc₀ := VestaFp.ofNat s.utf8ByteSize`, and chain via lane-1 compression:
     - If `blocks = []` (empty string `""`):
       `(poseidonPerm neptuneVestaT5 #v[(lurkSymTag : VestaFp), acc₀, 0, 0, 0])[1]`.
     - If `blocks = b₁ :: ...`: fold
       `acc' := (poseidonPerm neptuneVestaT5 #v[(lurkSymTag : VestaFp), acc, b[0], b[1], b[2]])[1]`.
   - *Why chained lane-1 compression instead of sponge addition*: every collision between distinct
     symbol strings reduces by simple induction directly to a lane-1 `poseidonPerm neptuneVestaT5`
     collision (Section 8.1), unifying symbol, commitment, and pair collision extraction into a
     single proposition!

### 6.2 Canonical Disjoint `Tag` Namespace (`Lurk/VM/Tag.lean`)

Every VM pointer is `Ptr VestaFp = ⟨tag : VestaFp, hash : VestaFp⟩` (`Lurk/Gadgets/Cons.lean`).
Tags are partitioned into disjoint integer ranges so `encodeVal`, `encodeEnv`, `encodeControl`, and
`encodeCont` never alias:

| Range | Tag Name | Numeric Value | Payload (`Ptr.hash`) | Heap Pair? |
| :--- | :--- | ---: | :--- | :---: |
| **Values (`0..7`)** | `Tag.nil` | `0` | `0` | No |
| | `Tag.cons` | `1` (`= Lurk.consTag`) | `hashPair(car, cdr)` | **Yes** |
| | `Tag.sym` | `2` | `hashSym name` | No |
| | `Tag.num` | `3` | `x : VestaFp` | No |
| | `Tag.u64` | `4` | `(u.toNat : VestaFp)` (`< 2^64`) | No |
| | `Tag.comm` | `5` | `commitHash s v` | No |
| | `Tag.closure` | `6` | `hashPair(encodeExpr body, encodeEnv env)` | **Yes** |
| | `Tag.recClosure` | `7` | `hashPair(encodeExpr fnBody, encodeEnv env)` | **Yes** |
| **Env & Aux (`16..19`)** | `Tag.envEmpty` | `16` | `0` | No |
| | `Tag.envCons` | `17` | `hashPair(encodeVal head, encodeEnv tail)` | **Yes** |
| | `Tag.pair` | `18` | `hashPair(fst, snd)` (internal tuple node) | **Yes** |
| | `Tag.op` | `19` | `(opCode : VestaFp)` (`Op1` `0..8` or `Op2` `0..12`) | No |
| **Lookup (`24`)** | `Tag.lookupCtrl` | `24` | `(idx : VestaFp)` | No |
| **Non-Val `Expr` (`32..39`)** | `Tag.var` | `32` | `(idx : VestaFp)` | No |
| | `Tag.lam` | `33` | `hashPair(encodeExpr body, nilPtr)` | **Yes** |
| | `Tag.app` | `34` | `hashPair(encodeExpr fn, encodeExpr arg)` | **Yes** |
| | `Tag.let_` | `35` | `hashPair(encodeExpr rhs, encodeExpr body)` | **Yes** |
| | `Tag.letrec` | `36` | `hashPair(encodeExpr fnBody, encodeExpr body)` | **Yes** |
| | `Tag.ifExpr` | `37` | `hashPair(encodeExpr cond, mkPair(encodeExpr t, encodeExpr e))` | **Yes** |
| | `Tag.unopExpr` | `38` | `hashPair(⟨Tag.op, op.code⟩, encodeExpr arg)` | **Yes** |
| | `Tag.binopExpr` | `39` | `hashPair(⟨Tag.op, op.code⟩, mkPair(encodeExpr a1, encodeExpr a2))` | **Yes** |
| **Continuations (`48..58`)** | `Tag.outermost` | `48` | `0` | No |
| | `Tag.terminal` | `49` | `0` | No |
| | `Tag.error` | `50` | `0` | No |
| | `Tag.lookupCont` | `51` | `hashPair(encodeEnv savedEnv, encodeCont k)` | **Yes** |
| | `Tag.argCont` | `52` | `hashPair(mkPair(encodeExpr argE, encodeEnv savedEnv), encodeCont k)` | **Yes** |
| | `Tag.funcCont` | `53` | `hashPair(encodeVal fnVal, encodeCont k)` | **Yes** |
| | `Tag.letCont` | `54` | `hashPair(mkPair(encodeExpr body, encodeEnv savedEnv), encodeCont k)` | **Yes** |
| | `Tag.ifCont` | `55` | `hashPair(mkPair(mkPair(encodeExpr t, encodeExpr e), encodeEnv savedEnv), encodeCont k)` | **Yes** |
| | `Tag.unopCont` | `56` | `hashPair(⟨Tag.op, op.code⟩, encodeCont k)` | **Yes** |
| | `Tag.binop1Cont` | `57` | `hashPair(mkPair(⟨Tag.op, op.code⟩, encodeExpr a2), mkPair(encodeEnv savedEnv, encodeCont k))` | **Yes** |
| | `Tag.binop2Cont` | `58` | `hashPair(mkPair(⟨Tag.op, op.code⟩, encodeVal v1), encodeCont k)` | **Yes** |

Here `nilPtr := ⟨0, 0⟩`, `mkPair a b := ⟨Tag.pair, hashPair(a, b)⟩`, and `Control.expr (.val v)`
encodes directly as `encodeVal v` (tags `0..7`), while `Control.lookup idx` encodes as
`⟨Tag.lookupCtrl, VestaFp.ofNat idx⟩`. Notice `Tag.ifExpr` already pre-hashes
`branches = mkPair(encodeExpr t, encodeExpr e)`, so transitioning from `Tag.ifExpr` to `Tag.ifCont`
simply reuses `branches` without re-opening or re-hashing `(t, e)`!

### 6.3 Content-Addressed `Store` and Advice Capabilities (`Lurk/VM/Store.lean`)

```lean
structure Store where
  /-- Maps `hashPair(a, b)` to `(a, b)` for every heap-allocated pair node. -/
  pairs : Std.HashMap VestaFp (Ptr VestaFp × Ptr VestaFp) := {}
  /-- Maps `poseidonCommHash(secret, payload)` to `(secret, payload)` for commitments. -/
  comms : Std.HashMap VestaFp (VestaFp × Ptr VestaFp) := {}
  /-- Optional reverse table `hashSym name ↦ name` for pretty-printing output symbols. -/
  syms  : Std.HashMap VestaFp String := {}

class HasCommPreimage (H F : Type) where
  commPreimage : H → F → Option (F × Ptr F)
```

- `Store` implements both `HasConsPreimage Store VestaFp` (`Lurk/Gadgets/Cons.lean`, reading
  `store.pairs`) and `HasCommPreimage Store VestaFp` (reading `store.comms`).
- When proving an `N`-step Lurk execution with `Nova.RecursiveSNARK`:
  1. Intern the initial `State.init expr` into `store₀ : Store` (`internState`), producing the
     6-element public input vector
     `z₀ = #v[ctrl.tag, ctrl.hash, env.tag, env.hash, cont.tag, cont.hash]`.
  2. Run `PointerStep.ptrStep` step by step to extend `store` with every newly constructed `Cons`,
     `Closure`, `RecClosure`, `EnvCons`, `Cont`, and `Comm` node along the trace (so each IVC step
     receives a `Store` containing all preimages needed by that step, or the accumulated final
     `Store` can be passed uniformly to every step!).

---

## 7. "Quick and Dirty" R1CS Step Circuit (`R11`, `D59`)

### 7.1 Step Circuit Signature and Relocatability Contract (`Lurk/VM/StepCircuit.lean`)

```lean
def lurkStepCircuit : Nova.StepCircuitWithAdvice 6 Store where
  synthesize proj zIn := ...
```

- **Wire layout (`arity = 6`)**:
  `z = #v[ctrl.tag, ctrl.hash, env.tag, env.hash, cont.tag, cont.hash]`.
- **Nova relocatability contract (`AUD-22`)**:
  `Nova.PublicParams.setupWithAdvice` synthesizes `lurkStepCircuit` both standalone at `aux` offset
  `0` (`numPub = 6`) and inside `primaryAugmentedBody` at `aux` offset `n₀ > 0` (`numPub = 2`).
  Therefore `lurkStepCircuit` **must never** reference raw `.var (.pub i)` wires or raw `env.aux k`
  indices inside hints—every witness closure must evaluate its input `Lin VestaFp` wires through
  `Lin.eval env` and access the store solely through `proj h : Store`.
- **Use compacted Poseidon (`poseidonPermCompactGadget`)**:
  Always instantiate `neptuneVestaT5` hashes via `poseidonPermCompactGadget`
  (`Lurk/Gadgets/Poseidon.lean`), which uses zero-constraint `Lin.compact` in partial rounds (`288`
  constraints per width-5 permutation, zero `blowupWarnings`).

### 7.2 Mandatory Conditional-Gadget Rules (`Lurk/VM/CircuitGadgets.lean`)

In an unoptimized muxed step circuit where all CEK rule blocks synthesize into one R1CS matrix and
select the active output via `caseSelectOneHot` (`Lurk/Gadgets/Mux.lean`), **inactive branches must
never fail R1CS constraints on arbitrary 255-bit wires from other branches**:

1. **Conditional pair opening (`condUnconsPair`)**:
   - Given `active : Lin VestaFp` (`active ∈ {0, 1}`), `expectedTag : VestaFp`, and
     `p : Ptr (Lin VestaFp)`:
   - Allocate 4 wires `(a.tag, a.hash, b.tag, b.hash)` using `allocN 4`: when `active.eval env == 1`,
     query `(proj h).pairs[p.hash.eval env]?` (defaulting to `#v[0, 0, 0, 0]`); when
     `active.eval env == 0`, emit `#v[0, 0, 0, 0]` without touching the store.
   - Compute `h ← poseidonHashPtrsCompact neptuneVestaT5 (a, b)`.
   - Enforce `Nova.condAssertEq active p.tag (.const expectedTag)` and
     `Nova.condAssertEq active h p.hash` (`Lurk/Nova/AugmentedGadgets.lean`).
   - Do **not** call unconditional `unconsPoseidon` inside conditional branches.
2. **Conditional commitment opening (`condOpenComm`)**:
   - Given `active : Lin VestaFp` and `digest : Lin VestaFp`:
   - Allocate `(secret, payload.tag, payload.hash)` via `allocN 3` gated on `active.eval env == 1`
     via `(proj h).comms[digest.eval env]?`.
   - Compute `h ← poseidonCommHashCompact neptuneVestaT5 secret payload`.
   - Enforce `Nova.condAssertEq active h digest`.
3. **Zero-gating before sub-modulus `toBits` in `U64` operations**:
   - On steps where `v1` or `v2` is a 255-bit `Num` or hash, passing `v1 + v2` directly to an
     unconditional `toBits 65` in an inactive `U64` branch would fail bit reconstruction!
   - Always zero-gate `U64` operands by their active branch selector first:
     `a ← mul activeU64 v1.hash`, `b ← mul activeU64 v2.hash` (so `a = b = 0 < 2^64` whenever
     `activeU64 = 0`!).
   - **`U64 +`**: decompose `a + b` with `toBits 65` (`66` constraints); low 64 bits (`fromBits`) =
     `(a + b) mod 2^64`.
   - **`U64 -` and `<` / `<=` / `>` / `>=`**: decompose `a + (2^64 : VestaFp) - b` with `toBits 65`
     (`66` constraints); low 64 bits = `(a - b) mod 2^64`, and bit `64` (`noBorrow`) equals `1` iff
     `a ≥ b` (`0` iff `a < b`). Share this single 65-bit decomposition across `-`, `<`, `<=`, `>`,
     `>=` (swapping `(a, b)` for `>` and `<=`).
   - **`U64 *`**: decompose `a * b` with `toBits 128` (`129` constraints); low 64 bits =
     `(a * b) mod 2^64`.
   - **`U64 /` and `%`** (active only when `b ≠ 0`): set `aSafe ← mul activeDivMod v1.hash` and
     `bSafe ← select activeDivMod v2.hash 1` (so `bSafe = 1` when inactive!). Witness quotient `q`
     and remainder `r`, constrain `q` (`toBits 64`), `r` (`toBits 64`), and `bSafe - 1 - r`
     (`toBits 64`), and enforce `q * bSafe + r = aSafe` (`2^64 * 2^64 + 2^64 < Pasta.q`, so no
     field wraparound is possible).
   - **`Op1.u64` truncation**: gate `x ← mul activeTrunc v.hash`, decompose `x` with
     `toBitsCanonical` (`255` bits + `< Pasta.q` check), and reconstruct low 64 bits via `fromBits`.

### 7.3 Top-Level Dispatch Structure, Pooling, and Lazy Value Checks (`I30`, `I31`, `I35`, `D67`)

1. Compute boolean tag selectors for `cont.tag` (`isTerminal`, `isError`, `isStutter := isTerminal + isError`
   — disjoint tags so their sum is boolean!) and, when `1 - isStutter`, mutually exclusive active
   selectors `c₁, ..., cₘ` covering every `Control` / `Cont` transition of Section 5.3, verified
   one-hot with `isStutter` via `assertOneHotStrict (isStutter :: [c₁, ..., cₘ])`.
2. Each rule block pools its mutually exclusive Poseidon `neptuneVestaT5` permutations and `U64`
   `toBits` slots (`I30`, `RG-110`, upgraded to 4-hop lookup in `I35` / `RG-116`) and computes its
   happy-path candidate `(ctrlᵣ, envᵣ, contᵣ)` and local boolean error flag `errᵣ` (for type
   mismatches, unbound `env`, `/ 0`, `% 0`).
3. **Lazy in-circuit value well-formedness (`D67` / `AUD-26`, `RG-134`)**: every advice-derived
   pointer entering `ctrl` (`car`/`cdr`/`open`/`secret` payload in `stepOp1`, lookup hits in
   `stepVarLookup`, and `outCtrl` in `lurkStepBody`) is constrained by `condAssertValTag`
   (`tag ∈ 0..7`), `condAssertNilCanon` (`nil → hash = 0`), and a single pooled 64-bit `toBits`
   check over `outU64Hash + secU64Hash` (`condU64HashGate`). Total step circuit size is **6,228
   constraints** (`0 blowupWarnings`), and `lurkMultiStepCircuit rc` (`I31`, `RG-111`) chains `rc`
   frames per Nova fold cycle using `D56` stutter padding.
4. If `errᵣ = 1` on the active rule, route the output to constant `State.errorState` pointers
   `(nilPtr, envEmptyPtr, errorContPtr)`; if `isStutter = 1`, output the input `(ctrl, env, cont)`
   unchanged; otherwise select `(ctrlᵣ, envᵣ, contᵣ)` via `caseSelectOneHot`.

---

## 8. Formal Verification and Finite-Query Collision Extraction (`R10`, `D60` rev., `D67`–`D68`)

### 8.1 Finite-Query Poseidon Collision Extraction (`proofs/LurkProofs/VM/Collision.lean`)

Because heap pairs (`lane 0 = 15`), commitments (`lane 0 = lurkCommTag`), and chained symbol hashes
(`lane 0 = lurkSymTag`) all invoke `poseidonPerm neptuneVestaT5` and read lane `1`, every hash
collision across the entire VM reduces to a **choice-free finite-query collision predicate**
(revising `D60` per `AUD-27`, `RG-143`):

```lean
/-- Active capacity tags used by Lurk's width-5 Poseidon hashes. -/
def ActiveCapacityTag (c : VestaFp) : Prop :=
  c = (DomainTag.merkleArity4 : VestaFp) ∨
  c = (DomainTag.lurkCommTag : VestaFp) ∨
  c = (DomainTag.lurkSymTag : VestaFp)

/-- Two distinct entries in the explicit finite query list `qs` collide on lane 1. -/
def HasLane1Collision (qs : List (Vector VestaFp 5)) : Prop :=
  ∃ x ∈ qs, ∃ y ∈ qs,
    ActiveCapacityTag x[0] ∧ ActiveCapacityTag y[0] ∧
    x ≠ y ∧ (poseidonPerm neptuneVestaT5 x)[1] = (poseidonPerm neptuneVestaT5 y)[1]
```

*(As `oldPoseidonCollision_provable` machine-checks, an unrestricted closed existential
`∃ x ≠ y, (poseidonPerm x)[1] = (poseidonPerm y)[1]` is trivially provable by pigeonhole; bounding
collisions to the explicit finite query list `qs` makes every soundness theorem non-vacuous.)*

Structural tree-encoding injectivity theorems collect the exact finite query lists (`symQueries`,
`valQueries`, `exprQueries`, `stateQueries`):

- `hashSym_eq_imp_eq_or_collision`:
  `hashSym s₁ = hashSym s₂ → s₁ = s₂ ∨ HasLane1Collision (symQueries s₁ ++ symQueries s₂)`
- `encodeState_eq_imp_eq_or_collision` (on `WellFormed` + `ShortSyms` trees):
  `encodeState st₁ = encodeState st₂ → st₁ = st₂ ∨ HasLane1Collision (stateQueries st₁ ++ stateQueries st₂)`
- `commitHash_eq_imp_eq_or_collision`:
  `commitHash s₁ v₁ = commitHash s₂ v₂ → (s₁ = s₂ ∧ v₁ = v₂) ∨ HasLane1Collision (...)`

### 8.2 Step Circuit, Verified Reification, and End-to-End Lurk-in-Nova Theorems (`proofs/LurkProofs/VM/`)

`StepSoundness.lean`, `ReifySoundness.lean`, and `NovaComposition.lean` bridge `lurkStepCircuit`,
`lurkMultiStepCircuit rc`, `Store.reifyVal`, and `Nova.RecursiveSNARK` all the way to `BigStep`
with zero `sorry` and standard Lean axioms only (`RG-134`, `RG-141`, `RG-143`, `RG-144`):

1. **Step Soundness without `hcov` (`D60` rev., `D67`)**:
   For any well-formed short-symbol `st : CEK.State`, well-formed commitment oracle `co : CommOracle`,
   and **any** R1CS witness satisfying compiled `lurkStepCircuit` (or `lurkMultiStepCircuit rc`) on
   `encodeState st` with output `zOut`:
   - **Either** `HasLane1Collision (witnessQueries ...)` holds over the explicit finite list of
     inputs hashed by the witness and state,
   - **Or** there exist a well-formed oracle extension `co'` (`OracleExtends co co'`) and well-formed
     `st'` with `CEK.step? co' st = some st'` (or `CEK.Steps co' rc st st'`) and `zOut = encodeState st'`,
   - **Or** `StepOpensOpaqueCompound co' st` (an uncovered `open`/`secret` opening to a well-formed
     compound/symbol pointer outside the image of `encodeVal`; non-value tags, non-canonical `nil`,
     and non-canonical `u64` are ruled out unconditionally).
2. **Direct Honest-Output Completeness (`RG-143`, `I36`)**:
   For any well-formed short-symbol `st` with `CEK.step? co st = some st'` (or `CEK.Steps co rc st st'`)
   and `StepStoreReady` advice, if `¬ HasLane1Collision (eqStepQueries st)` (or `cekEqTraceQueries`),
   then the executable witness generator satisfies all R1CS constraints (`R1CS.isSat`) and outputs
   `encodeState st'` directly (no false `rc ≤ 1 ∨ ¬ PoseidonCollision` guard).
3. **Unconditional `reifyVal` Soundness (`ReifySoundness.lean`, `D68`, `RG-141`)**:
   `Store.reifyVal store fuel p = some v → encodeVal v = p ∧ v.isWellFormed = true ∧ v.hasShortSyms = true`,
   with zero hash-collision or store-trust assumptions.
4. **End-to-End Lurk-in-Nova Claim Composition (`NovaComposition.lean`, `RG-144`)**:
   `lurk{MultiStep,Step}_verify{Error,}Claim{,Checked}_sound` connect `Lurk.VM.verifyClaim*` /
   `verifyErrorClaim*` (under `CompiledPublicParams` and `NIFSExtractor pp`) directly to
   `BigStep co' [] expr (.val v / .err)` up to non-vacuous `NovaIVCHashCollision`, finite-query
   `HasLane1Collision`, or `StepOpensOpaqueCompound`; `lurk{MultiStep,Step}_verify{Error,}Claim_complete`
   establish end-to-end Nova proving and verification completeness via `ExactHonestStep` (`I36`).

*(Probabilistic / game-based soundness modelling over probability monads is tracked separately as
future work `E9` in [TODO.md](TODO.md) per `D60`).*

---

## 9. Recommended Implementation Milestones (`E5a`–`E5f`)

Keep commits small, self-contained, building with `--wfail`, and accompanied by `RG-<n>` entries in
[review-guide.md](review-guide.md) (`D14`, `D15`):

1. **`E5a` — Core AST, `SExpr`, elaborator, `ParseIt` parser, and `[lurk| ...]` DSL**:
   Add `ParseIt` `v1.0.0` to `lakefile.toml`; implement `Lurk/Lang/{SExpr,AST,Elaborate,Parser,DSL}.lean`
   and `Tests/LurkParserDSL.lean`.
2. **`E5b` — Tree-level CEK machine, `evalFuel`, Poseidon symbol/commitment helpers, and tests**:
   Add `lurkCommTag` / `lurkSymTag` to `DomainTag.lean`; implement `Lurk/Lang/CEK.lean` and
   `Tests/LurkEval.lean`.
3. **`E5c` — `BigStep` relational semantics and `BigStep ≃ CEK*` equivalence in `proofs/`**:
   Implement `proofs/LurkProofs/Lang/BigStep.lean` proving `BigStep`, `CEK.Steps`, and `evalFuel`
   agreement.
4. **`E5d` — Pointer VM (`Tag`, `Store`, `PointerStep`) and differential tests**:
   Implement `Lurk/VM/{Tag,Store,PointerStep}.lean` and differential tests against `CEK.step?` in
   `Tests/LurkVM.lean`.
5. **`E5e` — R1CS VM gadgets, `lurkStepCircuit`, and Nova `RecursiveSNARK` integration**:
   Implement `Lurk/VM/{CircuitGadgets,StepCircuit}.lean` and end-to-end tests in `Tests/LurkVM.lean`
   and `Tests/LurkNovaIVC.lean`.
6. **`E5f` — Formal verification of VM gadgets, collision extraction, and `lurkStepCircuit` (`R10`)**:
   Implement `proofs/LurkProofs/VM/{Collision,CircuitGadgets,StepSoundness}.lean` and
   `Causality/VMGadgets.lean`, discharging end-to-end `R1CS.isSat` soundness and completeness with
   zero `sorry` and standard Lean axioms only.
