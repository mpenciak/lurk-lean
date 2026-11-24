module

public import Lurk.Lang.SExpr

/-!
# Core De Bruijn AST and Runtime Values (`Lurk.Lang.AST`)

Core curried, de Bruijn-indexed Lurk AST (`Expr`), runtime values (`Val`), built-in operators
(`Op1`, `Op2`), and structural well-formedness predicates (`Expr.WellFormed`, `Val.WellFormed`).
See `docs/lurk-design.md` Section 4.1.
-/

@[expose] public section

namespace Lurk.Lang

open Lurk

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

namespace Op1

/-- Canonical numeric opcode (`0..8`) used by the pointer VM and R1CS step circuit. -/
def code : Op1 → Nat
  | .car => 0
  | .cdr => 1
  | .atom => 2
  | .commit => 3
  | .open_ => 4
  | .secret => 5
  | .num => 6
  | .u64 => 7
  | .comm => 8

/-- Parse a surface operator symbol into `Op1`. -/
def ofName? : String → Option Op1
  | "car" => some .car
  | "cdr" => some .cdr
  | "atom" => some .atom
  | "commit" => some .commit
  | "open" => some .open_
  | "secret" => some .secret
  | "num" => some .num
  | "u64" => some .u64
  | "comm" => some .comm
  | _ => none

end Op1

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

namespace Op2

/-- Canonical numeric opcode (`0..12`) used by the pointer VM and R1CS step circuit. -/
def code : Op2 → Nat
  | .cons => 0
  | .hide => 1
  | .eq => 2
  | .numEq => 3
  | .add => 4
  | .sub => 5
  | .mul => 6
  | .div => 7
  | .mod => 8
  | .lt => 9
  | .le => 10
  | .gt => 11
  | .ge => 12

/-- Parse a surface operator symbol into `Op2`. -/
def ofName? : String → Option Op2
  | "cons" => some .cons
  | "hide" => some .hide
  | "eq" => some .eq
  | "=" => some .numEq
  | "+" => some .add
  | "-" => some .sub
  | "*" => some .mul
  | "/" => some .div
  | "%" => some .mod
  | "<" => some .lt
  | "<=" => some .le
  | ">" => some .gt
  | ">=" => some .ge
  | _ => none

end Op2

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
    deriving Repr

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
    deriving Repr
end

mutual
  /-- Decidable equality for `Expr`. -/
  def decEqExpr : (a b : Expr) → Decidable (a = b)
    | .val v1, .val v2 =>
      match decEqVal v1 v2 with
      | isTrue h => isTrue (h ▸ rfl)
      | isFalse h => isFalse (fun heq => h (by cases heq; rfl))
    | .var i1, .var i2 =>
      if h : i1 = i2 then isTrue (h ▸ rfl)
      else isFalse (fun heq => h (by cases heq; rfl))
    | .lam b1, .lam b2 =>
      match decEqExpr b1 b2 with
      | isTrue h => isTrue (h ▸ rfl)
      | isFalse h => isFalse (fun heq => h (by cases heq; rfl))
    | .app f1 a1, .app f2 a2 =>
      match decEqExpr f1 f2, decEqExpr a1 a2 with
      | isTrue hf, isTrue ha => isTrue (hf ▸ ha ▸ rfl)
      | isFalse hf, _ => isFalse (fun heq => hf (by cases heq; rfl))
      | _, isFalse ha => isFalse (fun heq => ha (by cases heq; rfl))
    | .let_ r1 b1, .let_ r2 b2 =>
      match decEqExpr r1 r2, decEqExpr b1 b2 with
      | isTrue hr, isTrue hb => isTrue (hr ▸ hb ▸ rfl)
      | isFalse hr, _ => isFalse (fun heq => hr (by cases heq; rfl))
      | _, isFalse hb => isFalse (fun heq => hb (by cases heq; rfl))
    | .letrec f1 b1, .letrec f2 b2 =>
      match decEqExpr f1 f2, decEqExpr b1 b2 with
      | isTrue hf, isTrue hb => isTrue (hf ▸ hb ▸ rfl)
      | isFalse hf, _ => isFalse (fun heq => hf (by cases heq; rfl))
      | _, isFalse hb => isFalse (fun heq => hb (by cases heq; rfl))
    | .if_ c1 t1 e1, .if_ c2 t2 e2 =>
      match decEqExpr c1 c2, decEqExpr t1 t2, decEqExpr e1 e2 with
      | isTrue hc, isTrue ht, isTrue he => isTrue (hc ▸ ht ▸ he ▸ rfl)
      | isFalse hc, _, _ => isFalse (fun heq => hc (by cases heq; rfl))
      | _, isFalse ht, _ => isFalse (fun heq => ht (by cases heq; rfl))
      | _, _, isFalse he => isFalse (fun heq => he (by cases heq; rfl))
    | .unop o1 a1, .unop o2 a2 =>
      if ho : o1 = o2 then
        match decEqExpr a1 a2 with
        | isTrue ha => isTrue (ho ▸ ha ▸ rfl)
        | isFalse ha => isFalse (fun heq => ha (by cases heq; rfl))
      else isFalse (fun heq => ho (by cases heq; rfl))
    | .binop o1 a1 b1, .binop o2 a2 b2 =>
      if ho : o1 = o2 then
        match decEqExpr a1 a2, decEqExpr b1 b2 with
        | isTrue ha, isTrue hb => isTrue (ho ▸ ha ▸ hb ▸ rfl)
        | isFalse ha, _ => isFalse (fun heq => ha (by cases heq; rfl))
        | _, isFalse hb => isFalse (fun heq => hb (by cases heq; rfl))
      else isFalse (fun heq => ho (by cases heq; rfl))
    | .val _, .var _ | .val _, .lam _ | .val _, .app _ _ | .val _, .let_ _ _
    | .val _, .letrec _ _ | .val _, .if_ _ _ _ | .val _, .unop _ _ | .val _, .binop _ _ _
    | .var _, .val _ | .var _, .lam _ | .var _, .app _ _ | .var _, .let_ _ _
    | .var _, .letrec _ _ | .var _, .if_ _ _ _ | .var _, .unop _ _ | .var _, .binop _ _ _
    | .lam _, .val _ | .lam _, .var _ | .lam _, .app _ _ | .lam _, .let_ _ _
    | .lam _, .letrec _ _ | .lam _, .if_ _ _ _ | .lam _, .unop _ _ | .lam _, .binop _ _ _
    | .app _ _, .val _ | .app _ _, .var _ | .app _ _, .lam _ | .app _ _, .let_ _ _
    | .app _ _, .letrec _ _ | .app _ _, .if_ _ _ _ | .app _ _, .unop _ _ | .app _ _, .binop _ _ _
    | .let_ _ _, .val _ | .let_ _ _, .var _ | .let_ _ _, .lam _ | .let_ _ _, .app _ _
    | .let_ _ _, .letrec _ _ | .let_ _ _, .if_ _ _ _ | .let_ _ _, .unop _ _ | .let_ _ _, .binop _ _ _
    | .letrec _ _, .val _ | .letrec _ _, .var _ | .letrec _ _, .lam _ | .letrec _ _, .app _ _
    | .letrec _ _, .let_ _ _ | .letrec _ _, .if_ _ _ _ | .letrec _ _, .unop _ _ | .letrec _ _, .binop _ _ _
    | .if_ _ _ _, .val _ | .if_ _ _ _, .var _ | .if_ _ _ _, .lam _ | .if_ _ _ _, .app _ _
    | .if_ _ _ _, .let_ _ _ | .if_ _ _ _, .letrec _ _ | .if_ _ _ _, .unop _ _ | .if_ _ _ _, .binop _ _ _
    | .unop _ _, .val _ | .unop _ _, .var _ | .unop _ _, .lam _ | .unop _ _, .app _ _
    | .unop _ _, .let_ _ _ | .unop _ _, .letrec _ _ | .unop _ _, .if_ _ _ _ | .unop _ _, .binop _ _ _
    | .binop _ _ _, .val _ | .binop _ _ _, .var _ | .binop _ _ _, .lam _ | .binop _ _ _, .app _ _
    | .binop _ _ _, .let_ _ _ | .binop _ _ _, .letrec _ _ | .binop _ _ _, .if_ _ _ _ | .binop _ _ _, .unop _ _ =>
      isFalse (fun h => by cases h)

  /-- Decidable equality for `Val`. -/
  def decEqVal : (a b : Val) → Decidable (a = b)
    | .nil, .nil => isTrue rfl
    | .sym s1, .sym s2 =>
      if h : s1 = s2 then isTrue (h ▸ rfl)
      else isFalse (fun heq => h (by cases heq; rfl))
    | .num x1, .num x2 =>
      if h : x1 = x2 then isTrue (h ▸ rfl)
      else isFalse (fun heq => h (by cases heq; rfl))
    | .u64 x1, .u64 x2 =>
      if h : x1 = x2 then isTrue (h ▸ rfl)
      else isFalse (fun heq => h (by cases heq; rfl))
    | .comm h1, .comm h2 =>
      if h : h1 = h2 then isTrue (h ▸ rfl)
      else isFalse (fun heq => h (by cases heq; rfl))
    | .cons a1 d1, .cons a2 d2 =>
      match decEqVal a1 a2, decEqVal d1 d2 with
      | isTrue ha, isTrue hd => isTrue (ha ▸ hd ▸ rfl)
      | isFalse ha, _ => isFalse (fun heq => ha (by cases heq; rfl))
      | _, isFalse hd => isFalse (fun heq => hd (by cases heq; rfl))
    | .closure b1 e1, .closure b2 e2 =>
      match decEqExpr b1 b2, decEqValList e1 e2 with
      | isTrue hb, isTrue he => isTrue (hb ▸ he ▸ rfl)
      | isFalse hb, _ => isFalse (fun heq => hb (by cases heq; rfl))
      | _, isFalse he => isFalse (fun heq => he (by cases heq; rfl))
    | .recClosure b1 e1, .recClosure b2 e2 =>
      match decEqExpr b1 b2, decEqValList e1 e2 with
      | isTrue hb, isTrue he => isTrue (hb ▸ he ▸ rfl)
      | isFalse hb, _ => isFalse (fun heq => hb (by cases heq; rfl))
      | _, isFalse he => isFalse (fun heq => he (by cases heq; rfl))
    | .nil, .sym _ | .nil, .num _ | .nil, .u64 _ | .nil, .comm _ | .nil, .cons _ _
    | .nil, .closure _ _ | .nil, .recClosure _ _
    | .sym _, .nil | .sym _, .num _ | .sym _, .u64 _ | .sym _, .comm _ | .sym _, .cons _ _
    | .sym _, .closure _ _ | .sym _, .recClosure _ _
    | .num _, .nil | .num _, .sym _ | .num _, .u64 _ | .num _, .comm _ | .num _, .cons _ _
    | .num _, .closure _ _ | .num _, .recClosure _ _
    | .u64 _, .nil | .u64 _, .sym _ | .u64 _, .num _ | .u64 _, .comm _ | .u64 _, .cons _ _
    | .u64 _, .closure _ _ | .u64 _, .recClosure _ _
    | .comm _, .nil | .comm _, .sym _ | .comm _, .num _ | .comm _, .u64 _ | .comm _, .cons _ _
    | .comm _, .closure _ _ | .comm _, .recClosure _ _
    | .cons _ _, .nil | .cons _ _, .sym _ | .cons _ _, .num _ | .cons _ _, .u64 _
    | .cons _ _, .comm _ | .cons _ _, .closure _ _ | .cons _ _, .recClosure _ _
    | .closure _ _, .nil | .closure _ _, .sym _ | .closure _ _, .num _ | .closure _ _, .u64 _
    | .closure _ _, .comm _ | .closure _ _, .cons _ _ | .closure _ _, .recClosure _ _
    | .recClosure _ _, .nil | .recClosure _ _, .sym _ | .recClosure _ _, .num _ | .recClosure _ _, .u64 _
    | .recClosure _ _, .comm _ | .recClosure _ _, .cons _ _ | .recClosure _ _, .closure _ _ =>
      isFalse (fun h => by cases h)

  /-- Decidable equality for `List Val`. -/
  def decEqValList : (a b : List Val) → Decidable (a = b)
    | [], [] => isTrue rfl
    | v1 :: vs1, v2 :: vs2 =>
      match decEqVal v1 v2, decEqValList vs1 vs2 with
      | isTrue hv, isTrue hvs => isTrue (hv ▸ hvs ▸ rfl)
      | isFalse hv, _ => isFalse (fun heq => hv (by cases heq; rfl))
      | _, isFalse hvs => isFalse (fun heq => hvs (by cases heq; rfl))
    | [], _ :: _ | _ :: _, [] => isFalse (fun h => by cases h)
end

instance : DecidableEq Expr := decEqExpr
instance : DecidableEq Val := decEqVal

instance : Inhabited Val := ⟨.nil⟩
instance : Inhabited Expr := ⟨.val .nil⟩

/-- Convert a surface `SExpr` structurally into a runtime `Val` (normalizing `"nil"` to `.nil`). -/
def Val.ofSExpr : SExpr → Val
  | .nil => .nil
  | .sym name => if name == "nil" then .nil else .sym name
  | .num v => .num v
  | .u64 u => .u64 u
  | .cons a d => .cons (Val.ofSExpr a) (Val.ofSExpr d)

mutual
  /-- Structural well-formedness of core expressions:
  - every `Val.sym name` satisfies `name ≠ "nil"`;
  - every `Expr.var idx` satisfies `idx < Pasta.q` (so `VestaFp.ofNat idx` never wraps). -/
  def Expr.WellFormed : Expr → Prop
    | .val v => Val.WellFormed v
    | .var idx => idx < Pasta.q
    | .lam body => Expr.WellFormed body
    | .app fn arg => Expr.WellFormed fn ∧ Expr.WellFormed arg
    | .let_ rhs body => Expr.WellFormed rhs ∧ Expr.WellFormed body
    | .letrec fnBody body => Expr.WellFormed fnBody ∧ Expr.WellFormed body
    | .if_ c t e => Expr.WellFormed c ∧ Expr.WellFormed t ∧ Expr.WellFormed e
    | .unop _ arg => Expr.WellFormed arg
    | .binop _ a1 a2 => Expr.WellFormed a1 ∧ Expr.WellFormed a2

  /-- Structural well-formedness of runtime values. -/
  def Val.WellFormed : Val → Prop
    | .nil => True
    | .sym name => name ≠ "nil"
    | .num _ => True
    | .u64 _ => True
    | .comm _ => True
    | .cons a d => Val.WellFormed a ∧ Val.WellFormed d
    | .closure body env => Expr.WellFormed body ∧ EnvWellFormed env
    | .recClosure fnBody env => Expr.WellFormed fnBody ∧ EnvWellFormed env

  /-- Structural well-formedness of a value environment list. -/
  def EnvWellFormed : List Val → Prop
    | [] => True
    | v :: vs => Val.WellFormed v ∧ EnvWellFormed vs
end

/-- Maximum UTF-8 byte length of a symbol (`D65`: 3 Poseidon lanes × 31 bytes = 93 bytes). -/
def maxSymUtf8Bytes : Nat := 93

mutual
  /-- Executable structural well-formedness check matching `Expr.WellFormed` (`AUD-32`):
  - every `Val.sym name` satisfies `name ≠ "nil"`;
  - every `Expr.var idx` satisfies `idx < Pasta.q`. -/
  def Expr.isWellFormed : Expr → Bool
    | .val v => Val.isWellFormed v
    | .var idx => decide (idx < Pasta.q)
    | .lam body => Expr.isWellFormed body
    | .app fn arg => Expr.isWellFormed fn && Expr.isWellFormed arg
    | .let_ rhs body => Expr.isWellFormed rhs && Expr.isWellFormed body
    | .letrec fnBody body => Expr.isWellFormed fnBody && Expr.isWellFormed body
    | .if_ c t e => Expr.isWellFormed c && Expr.isWellFormed t && Expr.isWellFormed e
    | .unop _ arg => Expr.isWellFormed arg
    | .binop _ a1 a2 => Expr.isWellFormed a1 && Expr.isWellFormed a2

  /-- Executable structural well-formedness check matching `Val.WellFormed` (`AUD-32`). -/
  def Val.isWellFormed : Val → Bool
    | .nil => true
    | .sym name => name != "nil"
    | .num _ => true
    | .u64 _ => true
    | .comm _ => true
    | .cons a d => Val.isWellFormed a && Val.isWellFormed d
    | .closure body env => Expr.isWellFormed body && envIsWellFormed env
    | .recClosure fnBody env => Expr.isWellFormed fnBody && envIsWellFormed env

  /-- Executable structural well-formedness check matching `EnvWellFormed` (`AUD-32`). -/
  def envIsWellFormed : List Val → Bool
    | [] => true
    | v :: vs => Val.isWellFormed v && envIsWellFormed vs
end

mutual
  /-- Executable single-block symbol length check (`name.utf8ByteSize ≤ maxSymUtf8Bytes`,
  matching `D65` `ShortSyms`; `AUD-32`). -/
  def Expr.hasShortSyms : Expr → Bool
    | .val v => Val.hasShortSyms v
    | .var _ => true
    | .lam body => Expr.hasShortSyms body
    | .app fn arg => Expr.hasShortSyms fn && Expr.hasShortSyms arg
    | .let_ rhs body => Expr.hasShortSyms rhs && Expr.hasShortSyms body
    | .letrec fnBody body => Expr.hasShortSyms fnBody && Expr.hasShortSyms body
    | .if_ c t e => Expr.hasShortSyms c && Expr.hasShortSyms t && Expr.hasShortSyms e
    | .unop _ arg => Expr.hasShortSyms arg
    | .binop _ a1 a2 => Expr.hasShortSyms a1 && Expr.hasShortSyms a2

  /-- Executable single-block symbol length check for `Val` (`AUD-32`). -/
  def Val.hasShortSyms : Val → Bool
    | .nil => true
    | .sym name => decide (name.utf8ByteSize ≤ maxSymUtf8Bytes)
    | .num _ => true
    | .u64 _ => true
    | .comm _ => true
    | .cons a d => Val.hasShortSyms a && Val.hasShortSyms d
    | .closure body env => Expr.hasShortSyms body && envHasShortSyms env
    | .recClosure fnBody env => Expr.hasShortSyms fnBody && envHasShortSyms env

  /-- Executable single-block symbol length check for environments (`AUD-32`). -/
  def envHasShortSyms : List Val → Bool
    | [] => true
    | v :: vs => Val.hasShortSyms v && envHasShortSyms vs
end

/-- `Expr.ClosedAt d e` holds when every free de Bruijn variable in `e` has `idx < d`. -/
def Expr.ClosedAt (d : Nat) : Expr → Prop
  | .val _ => True
  | .var idx => idx < d
  | .lam body => body.ClosedAt (d + 1)
  | .app fn arg => fn.ClosedAt d ∧ arg.ClosedAt d
  | .let_ rhs body => rhs.ClosedAt d ∧ body.ClosedAt (d + 1)
  | .letrec fnBody body => fnBody.ClosedAt (d + 2) ∧ body.ClosedAt (d + 1)
  | .if_ c t e => c.ClosedAt d ∧ t.ClosedAt d ∧ e.ClosedAt d
  | .unop _ arg => arg.ClosedAt d
  | .binop _ a1 a2 => a1.ClosedAt d ∧ a2.ClosedAt d

/-- An expression with no free de Bruijn variables. -/
abbrev Expr.Closed (e : Expr) : Prop := e.ClosedAt 0

end Lurk.Lang
