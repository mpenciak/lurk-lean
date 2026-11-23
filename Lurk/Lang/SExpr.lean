module

public import Lurk.Field.Pasta

/-!
# Surface S-Expressions (`Lurk.Lang.SExpr`)

Surface S-expression representation produced by both the `ParseIt` text parser
(`Lurk/Lang/Parser.lean`) and the `[lurk_sexp| ...]` Lean DSL (`Lurk/Lang/DSL.lean`).
See `docs/lurk-design.md` Section 3.1.
-/

@[expose] public section

namespace Lurk.Lang

open Lurk

/-- Surface S-expression AST. -/
inductive SExpr where
  | nil
  | sym (name : String)
  | num (val : VestaFp)
  | u64 (val : UInt64)
  | cons (car cdr : SExpr)
  deriving DecidableEq, Repr, Inhabited

namespace SExpr

/-- Construct a symbol while preserving the normalization invariant (`"nil" ↦ .nil`). -/
def mkSym (s : String) : SExpr :=
  if s == "nil" then .nil else .sym s

/-- Normalization invariant: `"nil"` is never stored as `SExpr.sym "nil"`. -/
def WellFormed : SExpr → Prop
  | .nil => True
  | .sym name => name ≠ "nil"
  | .num _ => True
  | .u64 _ => True
  | .cons car cdr => car.WellFormed ∧ cdr.WellFormed

/-- Build a proper `nil`-terminated list from elements. -/
def list (xs : List SExpr) : SExpr :=
  xs.foldr .cons .nil

/-- Build a (possibly improper) dotted list ending with `tail`. -/
def dottedList (init : List SExpr) (tail : SExpr) : SExpr :=
  init.foldr .cons tail

/-- Pretty-print a surface `SExpr`. -/
partial def toString : SExpr → String
  | .nil => "nil"
  | .sym name => name
  | .num v => s!"{v.toNat}"
  | .u64 u => s!"{u}u64"
  | .cons a d => s!"({toStringList a d})"
where
  toStringList (head tail : SExpr) : String :=
    let h := toString head
    match tail with
    | .nil => h
    | .cons a d => s!"{h} {toStringList a d}"
    | other => s!"{h} . {toString other}"

instance : ToString SExpr := ⟨SExpr.toString⟩

end SExpr

end Lurk.Lang
