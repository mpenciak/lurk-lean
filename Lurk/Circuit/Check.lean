module

public import Lurk.Circuit.Compile

/-!
# Finding unsatisfied constraints, reporting sizes, and diagnosing `Lin` blow-up

These are the developer-facing tools of docs/decisions.md, D11 and docs/TODO.md, B8:
- `Compiled.check` / `Compiled.failures`: run the witness program (or check an arbitrary vector `z`)
  and report every unsatisfied constraint with its scope path, local index, label, and evaluated sides.
- `Compiled.report` / `Compiled.reportWith`: print a per-scope table of constraints, allocations,
  non-zeros (`A`, `B`, `C`), and `Lin` tree nodes, appending `BlowupWarning`s whenever a scope's
  `linNodes` exceeds `ratio * max 1 nnz` (default `ratio := 4`, `minNodes := 64`).
- `Compiled.blowupWarnings` / `ScopeNode.blowupWarnings`: inspect `Lin` tree blow-up warnings
  programmatically (e.g. in tests and CI regressions).
-/

public section

namespace Lurk

variable {F H : Type}

/-- A constraint that does not hold, with the values of its three sides. -/
structure Failure (F : Type) where
  /-- The index of the constraint in the R1CS shape. -/
  index : Nat
  info : ConstraintInfo
  a : F
  b : F
  c : F

def Failure.toString [PrimeField F] (f : Failure F) : String :=
  s!"constraint {f.index} at {f.info}: a * b ≠ c with a = {PrimeField.toNat f.a}, \
     b = {PrimeField.toNat f.b}, c = {PrimeField.toNat f.c}"

instance [PrimeField F] : ToString (Failure F) := ⟨Failure.toString⟩

namespace Compiled

/-- Every constraint that the variable vector `z` does not satisfy, in order. -/
def failures [PrimeField F] (c : Compiled F H) (z : Array F) : Array (Failure F) := Id.run do
  let mut out := #[]
  for i in [0:c.shape.numConstraints] do
    let a := (c.shape.a.getD i #[]).eval z
    let b := (c.shape.b.getD i #[]).eval z
    let c' := (c.shape.c.getD i #[]).eval z
    if a * b ≠ c' then
      out := out.push { index := i, info := c.info.getD i ⟨#[], 0, ""⟩, a, b, c := c' }
  return out

/-- Run the witness program for the given advice and public inputs, and return every constraint
that the result does not satisfy. An empty array means the witness is valid. -/
def check [PrimeField F] (c : Compiled F H) (h : H) (pub : Array F) : Array (Failure F) :=
  c.failures (c.assignment h pub)

end Compiled

/-! ## Size report -/

private def padRight (s : String) (n : Nat) : String :=
  s ++ String.ofList (List.replicate (n - s.length) ' ')

private def padLeft (s : String) (n : Nat) : String :=
  String.ofList (List.replicate (n - s.length) ' ') ++ s

/-- The rows of the size report: an indented scope name and its total size. -/
private partial def ScopeNode.rows (node : ScopeNode) (depth : Nat) : Array (String × Stats) :=
  let name := String.ofList (List.replicate (2 * depth) ' ') ++ node.name
  node.children.foldl (init := #[(name, node.total)]) fun acc child =>
    acc ++ child.rows (depth + 1)

/-- A table with one line per scope. Each line gives the scope's totals, children included. -/
def ScopeNode.render (node : ScopeNode) : String :=
  let rows := node.rows 0
  let width := rows.foldl (fun w r => max w r.1.length) 5
  let line (name : String) (cols : List String) : String :=
    padRight name width ++ String.join (cols.map fun c => padLeft c 13)
  let header := line "scope" ["constraints", "allocs", "nnz A", "nnz B", "nnz C", "lin nodes"]
  let body := rows.toList.map fun (name, s) =>
    line name [toString s.constraints, toString s.allocs, toString s.nnzA, toString s.nnzB,
      toString s.nnzC, toString s.linNodes]
  "\n".intercalate (header :: body)

/-- A scope whose `Lin` expression trees grew much larger than the sparse non-zero entries
they produced (docs/decisions.md, D9; docs/TODO.md, B8). -/
structure BlowupWarning where
  /-- Slash-separated scope path. -/
  path : String
  /-- Total `Lin` tree nodes compiled directly in this scope. -/
  linNodes : Nat
  /-- Total non-zero sparse entries produced directly in this scope. -/
  nnz : Nat
  deriving DecidableEq, Repr

def BlowupWarning.toString (w : BlowupWarning) : String :=
  let ratio := w.linNodes / max 1 w.nnz
  s!"warning: scope {w.path} has {w.linNodes} lin nodes for {w.nnz} nnz (~{ratio}x); \
     consider `Lin.compact` or `materialize`"

instance : ToString BlowupWarning := ⟨BlowupWarning.toString⟩

/-- Walk the scope tree and collect every scope whose own `linNodes` is at least `minNodes` and
strictly exceeds `ratio * max 1 own.nnz`. -/
private partial def ScopeNode.collectBlowup (node : ScopeNode) (prefixPath : String)
    (ratio minNodes : Nat) : Array BlowupWarning :=
  let here := if prefixPath.isEmpty then node.name else s!"{prefixPath}/{node.name}"
  let nnz := node.own.nnz
  let self : Array BlowupWarning :=
    if node.own.linNodes ≥ minNodes && node.own.linNodes > ratio * max 1 nnz then
      #[{ path := here, linNodes := node.own.linNodes, nnz }]
    else
      #[]
  node.children.foldl (init := self) fun acc child =>
    acc ++ child.collectBlowup here ratio minNodes

/-- Return every scope in the tree that triggers a `Lin` blow-up warning. -/
def ScopeNode.blowupWarnings (node : ScopeNode) (ratio : Nat := 4) (minNodes : Nat := 64) :
    Array BlowupWarning :=
  node.collectBlowup "" ratio minNodes

/-- Return every scope in the compiled circuit whose `Lin` trees grew disproportionately large
relative to the sparse non-zero entries they produced (docs/TODO.md, B8). -/
def Compiled.blowupWarnings (c : Compiled F H) (ratio : Nat := 4) (minNodes : Nat := 64) :
    Array BlowupWarning :=
  c.scopes.blowupWarnings ratio minNodes

/-- The size report of a compiled circuit, appending `Lin` blow-up warnings (if any) using the
given thresholds. -/
def Compiled.reportWith (c : Compiled F H) (ratio : Nat := 4) (minNodes : Nat := 64) : String :=
  let base :=
    s!"{c.scopes.render}\n\
       variables: {c.shape.numAux} auxiliary, {c.shape.numPub} public, 1 constant"
  let warnings := c.blowupWarnings ratio minNodes
  if warnings.isEmpty then
    base
  else
    let lines := warnings.toList.map toString
    s!"{base}\n{"\n".intercalate lines}"

/-- The size report of a compiled circuit (with default `Lin` blow-up warnings). -/
def Compiled.report (c : Compiled F H) : String :=
  c.reportWith

end Lurk
