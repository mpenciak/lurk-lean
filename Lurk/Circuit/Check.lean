import Lurk.Circuit.Compile

/-!
# Finding unsatisfied constraints and reporting sizes

These are the developer-facing tools of docs/decisions.md, D11. `Compiled.check` runs the witness program
and names every constraint that fails. `Compiled.report` prints the size of every scope.
-/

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

/-- The size report of a compiled circuit. -/
def Compiled.report (c : Compiled F H) : String :=
  s!"{c.scopes.render}\n\
     variables: {c.shape.numAux} auxiliary, {c.shape.numPub} public, 1 constant"

end Lurk
