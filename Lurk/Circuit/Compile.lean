import Lurk.Circuit.Basic

/-!
# Compiling a circuit

`compile` turns the operations of a circuit into the three things a prover and a developer need:

* the R1CS shape, as three sparse matrices;
* the witness program, the allocation generators in order;
* debugging data: where each constraint came from, and the size of every scope (docs/decisions.md, D11).

The variable vector is laid out as in Nova: `z = (aux, 1, pub)`.
-/

namespace Lurk

variable {F H α : Type}

/-! ## Sparse rows -/

/-- A sparse row: pairs of a column of `z` and a non-zero coefficient, sorted by column. -/
abbrev Row (F : Type) := Array (Nat × F)

/-- The column of `z` that holds the constant one. -/
def oneCol (numAux : Nat) : Nat := numAux

/-- The column of `z` that holds a variable. -/
def Var.col (numAux : Nat) : Var → Nat
  | .aux i => i
  | .pub i => numAux + 1 + i

/-- Whether every variable of a linear combination exists in a system of the given size. -/
def Lin.inRange (numPub numAux : Nat) : Lin F → Bool
  | .var (.pub i) => i < numPub
  | .var (.aux i) => i < numAux
  | .const _ => true
  | .add a b | .sub a b => a.inRange numPub numAux && b.inRange numPub numAux
  | .neg a | .scale _ a => a.inRange numPub numAux

/-- The terms of `coef * l`, appended to `acc`, without merging or sorting. -/
def Lin.collect [PrimeField F] (numAux : Nat) (coef : F) : Lin F → Row F → Row F
  | .var v, acc => acc.push (v.col numAux, coef)
  | .const c, acc => acc.push (oneCol numAux, coef * c)
  | .add a b, acc => collect numAux coef b (collect numAux coef a acc)
  | .sub a b, acc => collect numAux (-coef) b (collect numAux coef a acc)
  | .neg a, acc => collect numAux (-coef) a acc
  | .scale c a, acc => collect numAux (coef * c) a acc

/-- The sparse row of a linear combination: terms merged by column, zeros dropped. -/
def Lin.toRow [PrimeField F] (numAux : Nat) (l : Lin F) : Row F :=
  let sorted := (l.collect numAux 1 #[]).qsort fun x y => x.1 < y.1
  let merged : Row F := sorted.foldl (init := #[]) fun acc (j, c) =>
    match acc.back? with
    | some (j', c') => if j' = j then acc.pop.push (j, c' + c) else acc.push (j, c)
    | none => acc.push (j, c)
  merged.filter fun (_, c) => c ≠ 0

/-- The dot product of a sparse row with the variable vector. -/
def Row.eval [PrimeField F] (row : Row F) (z : Array F) : F :=
  row.foldl (init := 0) fun acc (j, c) => acc + c * z.getD j 0

/-! ## The R1CS shape -/

/-- An R1CS shape: `(A z) ∘ (B z) = C z` with `z = (aux, 1, pub)`. Row `i` of each matrix is the
`i`-th constraint. -/
structure R1CS (F : Type) where
  numPub : Nat
  numAux : Nat
  a : Array (Row F)
  b : Array (Row F)
  c : Array (Row F)

namespace R1CS

def numConstraints (s : R1CS F) : Nat := s.a.size

/-- Assemble the variable vector from auxiliary values and public inputs. -/
def assemble [PrimeField F] (aux pub : Array F) : Array F := (aux.push 1) ++ pub

/-- Whether constraint `i` holds for the variable vector `z`. -/
def holdsAt [PrimeField F] (s : R1CS F) (z : Array F) (i : Nat) : Bool :=
  (s.a.getD i #[]).eval z * (s.b.getD i #[]).eval z = (s.c.getD i #[]).eval z

/-- Whether the variable vector `z` satisfies every constraint. -/
def isSat [PrimeField F] (s : R1CS F) (z : Array F) : Bool :=
  (List.range s.numConstraints).all (s.holdsAt z)

end R1CS

/-! ## Debugging data -/

/-- Where a constraint came from. -/
structure ConstraintInfo where
  /-- The names of the enclosing scopes, outermost first. Sibling scopes have distinct names. -/
  path : Array String
  /-- The position of the constraint among those written directly in its innermost scope. -/
  localIndex : Nat
  /-- The label given to `enforce`, if any. -/
  label : String

def ConstraintInfo.toString (i : ConstraintInfo) : String :=
  let base := s!"{"/".intercalate i.path.toList}#{i.localIndex}"
  if i.label.isEmpty then base else s!"{base} ({i.label})"

instance : ToString ConstraintInfo := ⟨ConstraintInfo.toString⟩

/-- Size counters for a scope. -/
structure Stats where
  constraints : Nat := 0
  allocs : Nat := 0
  /-- Non-zero entries contributed to `A`, `B` and `C`. -/
  nnzA : Nat := 0
  nnzB : Nat := 0
  nnzC : Nat := 0
  /-- Total size of the `Lin` trees that were compiled. Much larger than the non-zero count means a
  large combination is being rebuilt where it should be allocated once. -/
  linNodes : Nat := 0

def Stats.add (x y : Stats) : Stats where
  constraints := x.constraints + y.constraints
  allocs := x.allocs + y.allocs
  nnzA := x.nnzA + y.nnzA
  nnzB := x.nnzB + y.nnzB
  nnzC := x.nnzC + y.nnzC
  linNodes := x.linNodes + y.linNodes

/-- The size of a scope and of the scopes inside it. `total` includes the children, `own` does not. -/
inductive ScopeNode where
  | mk (name : String) (total own : Stats) (children : Array ScopeNode)

def ScopeNode.name : ScopeNode → String | .mk n _ _ _ => n
def ScopeNode.total : ScopeNode → Stats | .mk _ t _ _ => t
def ScopeNode.own : ScopeNode → Stats | .mk _ _ o _ => o
def ScopeNode.children : ScopeNode → Array ScopeNode | .mk _ _ _ c => c

/-! ## The witness program -/

/-- One step of witness generation. -/
inductive WitStep (F H : Type) where
  | one (gen : H → Env F → F)
  | many (n : Nat) (gen : H → Env F → Vector F n)

/-- The assignment that reads from arrays of values. Indices past the end read as zero. -/
def Env.ofArrays [PrimeField F] (pub aux : Array F) : Env F where
  pub i := pub.getD i 0
  aux i := aux.getD i 0

/-! ## Compilation -/

/-- A compiled circuit. -/
structure Compiled (F H : Type) where
  shape : R1CS F
  /-- The allocation generators, in allocation order. -/
  witness : Array (WitStep F H)
  /-- For each constraint, where it came from. -/
  info : Array ConstraintInfo
  /-- Sizes of all scopes. -/
  scopes : ScopeNode

/-- A scope that is still open during compilation. -/
private structure Frame where
  name : String
  own : Stats := {}
  children : Array ScopeNode := #[]
  /-- The names children asked for, used to keep the names of siblings distinct. -/
  requested : Array String := #[]

private def Frame.close (f : Frame) : ScopeNode :=
  .mk f.name (f.children.foldl (fun s c => s.add c.total) f.own) f.own f.children

/-- Compile the operations of a circuit with `numPub` public inputs.

Fails if a scope is closed without being opened or left open, or if a constraint mentions a variable
that does not exist. The builder's own combinators cannot produce the first two. -/
def compileOps [PrimeField F] (numPub : Nat) (ops : List (Op F H)) :
    Except String (Compiled F H) := do
  let numAux := allocCount ops
  let mut a : Array (Row F) := #[]
  let mut b : Array (Row F) := #[]
  let mut c : Array (Row F) := #[]
  let mut info : Array ConstraintInfo := #[]
  let mut witness : Array (WitStep F H) := #[]
  let mut top : Frame := { name := "circuit" }
  -- The open scopes other than the innermost one, outermost first.
  let mut outer : Array Frame := #[]
  for op in ops do
    match op with
    | .alloc gen =>
      witness := witness.push (.one gen)
      top := { top with own := { top.own with allocs := top.own.allocs + 1 } }
    | .allocN n gen =>
      witness := witness.push (.many n gen)
      top := { top with own := { top.own with allocs := top.own.allocs + n } }
    | .enforce la lb lc label =>
      let path := (outer.push top).map (·.name)
      let here : ConstraintInfo := { path, localIndex := top.own.constraints, label }
      unless la.inRange numPub numAux && lb.inRange numPub numAux && lc.inRange numPub numAux do
        throw s!"constraint {here} mentions a variable that does not exist"
      let ra := la.toRow numAux
      let rb := lb.toRow numAux
      let rc := lc.toRow numAux
      a := a.push ra
      b := b.push rb
      c := c.push rc
      info := info.push here
      top := { top with own := { top.own with
        constraints := top.own.constraints + 1
        nnzA := top.own.nnzA + ra.size
        nnzB := top.own.nnzB + rb.size
        nnzC := top.own.nnzC + rc.size
        linNodes := top.own.linNodes + la.size + lb.size + lc.size } }
    | .enter name =>
      let earlier := (top.requested.filter (· == name)).size
      let unique := if earlier = 0 then name else s!"{name}[{earlier}]"
      outer := outer.push { top with requested := top.requested.push name }
      top := { name := unique }
    | .exit =>
      match outer.back? with
      | none => throw "a scope was closed that was never opened"
      | some parent =>
        outer := outer.pop
        top := { parent with children := parent.children.push top.close }
  unless outer.isEmpty do
    throw s!"scope {top.name} was never closed"
  return {
    shape := { numPub, numAux, a, b, c }
    witness, info
    scopes := top.close }

/-- Compile a circuit with `numPub` public inputs. -/
def Circuit.compile [PrimeField F] (numPub : Nat) (circuit : Circuit F H α) :
    Except String (Compiled F H) :=
  compileOps numPub (circuit.ops 0)

namespace Compiled

/-- Run the witness program: compute the value of every auxiliary variable, in allocation order,
from the advice and the public inputs. -/
def witgen [PrimeField F] (c : Compiled F H) (h : H) (pub : Array F) : Array F :=
  c.witness.foldl (init := Array.emptyWithCapacity c.shape.numAux) fun aux step =>
    match step with
    | .one gen => aux.push (gen h (Env.ofArrays pub aux))
    | .many _ gen => aux ++ (gen h (Env.ofArrays pub aux)).toArray

/-- Run the witness program and assemble the full variable vector. -/
def assignment [PrimeField F] (c : Compiled F H) (h : H) (pub : Array F) : Array F :=
  R1CS.assemble (c.witgen h pub) pub

end Compiled

end Lurk
