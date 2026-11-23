module

public import Lurk.Circuit.Basic

/-!
# Compiling a circuit

`compile` turns the operations of a circuit into the three things a prover and a developer need:

* the R1CS shape, as three sparse matrices (`Lin.toRow` uses `List.mergeSort` + `mergeRowAux`
  for `O(n log n)` normalization and permutation-based compiler verification);
* the witness program, the allocation generators in order (`Compiled.witgen`);
* debugging data: where each constraint came from, and the size of every scope (docs/decisions.md, D11).

The variable vector is laid out as in Nova: `z = (aux, 1, pub)`. The compilation state machine
(`Frame`, `CompileState`, `compileStep`, `compileOpsLoop`) is public so `proofs/LurkProofs/Compiler.lean`
and `Witness.lean` can verify compilation and witness generation by structural induction on `ops`.
-/

@[expose] public section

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
@[specialize] def Lin.collect [PrimeField F] (numAux : Nat) (coef : F) : Lin F → Row F → Row F
  | .var v, acc => acc.push (v.col numAux, coef)
  | .const c, acc => acc.push (oneCol numAux, coef * c)
  | .add a b, acc => collect numAux coef b (collect numAux coef a acc)
  | .sub a b, acc => collect numAux (-coef) b (collect numAux coef a acc)
  | .neg a, acc => collect numAux (-coef) a acc
  | .scale c a, acc => collect numAux (coef * c) a acc

/-- Merge adjacent entries with equal column indices and drop zero coefficients (tail-recursive).
Preserves ascending column order when given an ascending sorted list. -/
@[specialize] def mergeRowAux [PrimeField F] (acc : List (Nat × F)) :
    List (Nat × F) → List (Nat × F)
  | [] => acc.reverse
  | (j, c) :: rest =>
    match acc with
    | (j', c') :: tail =>
      if j = j' then
        let s := c' + c
        if s = 0 then mergeRowAux tail rest else mergeRowAux ((j', s) :: tail) rest
      else
        if c = 0 then mergeRowAux acc rest else mergeRowAux ((j, c) :: acc) rest
    | [] =>
      if c = 0 then mergeRowAux [] rest else mergeRowAux [(j, c)] rest

/-- The sparse row of a linear combination: terms merged by column, zeros dropped, sorted by
column index. Uses `List.mergeSort` for guaranteed `O(n log n)` time on duplicate columns and
direct permutation reasoning (`List.mergeSort_perm`). -/
@[specialize] def Lin.toRow [PrimeField F] (numAux : Nat) (l : Lin F) : Row F :=
  let sorted := (l.collect numAux 1 #[]).toList.mergeSort fun x y => x.1 ≤ y.1
  (mergeRowAux [] sorted).toArray

/-- The dot product of a sparse row with the variable vector. -/
@[specialize] def Row.eval [PrimeField F] (row : Row F) (z : Array F) : F :=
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

/-- Total length of the variable vector `z = (aux, 1, pub)`. -/
def numVars (s : R1CS F) : Nat := s.numAux + 1 + s.numPub

/-- Total number of non-zero entries in matrix `A`. -/
def nnzA (s : R1CS F) : Nat := s.a.foldl (fun acc row => acc + row.size) 0

/-- Total number of non-zero entries in matrix `B`. -/
def nnzB (s : R1CS F) : Nat := s.b.foldl (fun acc row => acc + row.size) 0

/-- Total number of non-zero entries in matrix `C`. -/
def nnzC (s : R1CS F) : Nat := s.c.foldl (fun acc row => acc + row.size) 0

/-- Total number of non-zero entries across `A`, `B`, and `C`. -/
def nnz (s : R1CS F) : Nat := s.nnzA + s.nnzB + s.nnzC

/-- Assemble the variable vector from auxiliary values and public inputs. -/
def assemble [PrimeField F] (aux pub : Array F) : Array F := (aux.push 1) ++ pub

/-- Whether constraint `i` holds for the variable vector `z`. -/
def holdsAt [PrimeField F] (s : R1CS F) (z : Array F) (i : Nat) : Bool :=
  (s.a.getD i #[]).eval z * (s.b.getD i #[]).eval z = (s.c.getD i #[]).eval z

/-- Whether the variable vector `z` has length `s.numVars` and satisfies every constraint. -/
def isSat [PrimeField F] (s : R1CS F) (z : Array F) : Bool :=
  z.size == s.numVars && (List.range s.numConstraints).all (s.holdsAt z)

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
  large combination is being rebuilt where it should be compacted or materialized. -/
  linNodes : Nat := 0

/-- Total non-zero entries contributed across `A`, `B`, and `C`. -/
def Stats.nnz (s : Stats) : Nat := s.nnzA + s.nnzB + s.nnzC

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
@[inline, specialize] def Env.ofArrays [PrimeField F] (pub aux : Array F) : Env F where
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
structure Frame where
  name : String
  own : Stats := {}
  children : Array ScopeNode := #[]
  /-- The names children asked for, used to keep the names of siblings distinct. -/
  requested : Array String := #[]

/-- Close an open scope frame into a `ScopeNode`. -/
def Frame.close (f : Frame) : ScopeNode :=
  .mk f.name (f.children.foldl (fun s c => s.add c.total) f.own) f.own f.children

/-- State threaded across operations during `compileOps`. Exposed so verification modules can state
loop invariants over compilation directly. -/
structure CompileState (F H : Type) where
  a : Array (Row F) := #[]
  b : Array (Row F) := #[]
  c : Array (Row F) := #[]
  info : Array ConstraintInfo := #[]
  witness : Array (WitStep F H) := #[]
  top : Frame := { name := "circuit" }
  /-- The open scopes other than the innermost one, outermost first. -/
  outer : Array Frame := #[]

/-- Process one operation during compilation. -/
@[specialize] def compileStep [PrimeField F] (numPub numAux : Nat) (st : CompileState F H) (op : Op F H) :
    Except String (CompileState F H) :=
  match op with
  | .alloc gen =>
    .ok { st with
      witness := st.witness.push (.one gen)
      top := { st.top with own := { st.top.own with allocs := st.top.own.allocs + 1 } } }
  | .allocN n gen =>
    .ok { st with
      witness := st.witness.push (.many n gen)
      top := { st.top with own := { st.top.own with allocs := st.top.own.allocs + n } } }
  | .enforce la lb lc label =>
    let path := (st.outer.push st.top).map (·.name)
    let here : ConstraintInfo := { path, localIndex := st.top.own.constraints, label }
    if !(la.inRange numPub numAux && lb.inRange numPub numAux && lc.inRange numPub numAux) then
      .error s!"constraint {here} mentions a variable that does not exist"
    else
      let ra := la.toRow numAux
      let rb := lb.toRow numAux
      let rc := lc.toRow numAux
      .ok { st with
        a := st.a.push ra
        b := st.b.push rb
        c := st.c.push rc
        info := st.info.push here
        top := { st.top with own := { st.top.own with
          constraints := st.top.own.constraints + 1
          nnzA := st.top.own.nnzA + ra.size
          nnzB := st.top.own.nnzB + rb.size
          nnzC := st.top.own.nnzC + rc.size
          linNodes := st.top.own.linNodes + la.size + lb.size + lc.size } } }
  | .enter name =>
    if name.contains '[' || name.contains ']' || name.contains '/' then
      .error s!"scope name '{name}' must not contain '[', ']', or '/'"
    else
      let earlier := (st.top.requested.filter (· == name)).size
      let unique := if earlier = 0 then name else s!"{name}[{earlier}]"
      .ok { st with
        outer := st.outer.push { st.top with requested := st.top.requested.push name }
        top := { name := unique } }
  | .exit =>
    match st.outer.back? with
    | none => .error "a scope was closed that was never opened"
    | some parent =>
      .ok { st with
        outer := st.outer.pop
        top := { parent with children := parent.children.push st.top.close } }
  | .fail msg => .error msg

/-- Process a list of operations sequentially from an initial `CompileState`. -/
@[specialize] def compileOpsLoop [PrimeField F] (numPub numAux : Nat) :
    CompileState F H → List (Op F H) → Except String (CompileState F H)
  | st, [] => .ok st
  | st, op :: ops => do
    let st' ← compileStep numPub numAux st op
    compileOpsLoop numPub numAux st' ops

/-- Compile the operations of a circuit with `numPub` public inputs.

Fails if a scope is closed without being opened or left open, if a scope name contains `[`, `]`,
or `/`, if a constraint mentions a variable that does not exist, or if a compile-time parameter
guard fails (`Op.fail`). The builder's own combinators cannot produce unbalanced scopes. -/
@[specialize] def compileOps [PrimeField F] (numPub : Nat) (ops : List (Op F H)) :
    Except String (Compiled F H) := do
  let numAux := allocCount ops
  let st ← compileOpsLoop numPub numAux {} ops
  unless st.outer.isEmpty do
    throw s!"scope {st.top.name} was never closed"
  return {
    shape := { numPub, numAux, a := st.a, b := st.b, c := st.c }
    witness := st.witness
    info := st.info
    scopes := st.top.close }

/-- Compile a circuit with an explicit `numPub` public-input count.

This is a low-level internal helper kept for backwards compatibility with existing gadget proofs and
tests; top-level circuits should prefer `PubCircuit.compile` or `compileWithPubShape` from
`Lurk.Circuit.PubInput` (docs/decisions.md, D36, D51). -/
@[specialize] def Circuit.compile [PrimeField F] (numPub : Nat) (circuit : Circuit F H α) :
    Except String (Compiled F H) :=
  compileOps numPub (circuit.ops 0)

namespace Compiled

/-- Number of R1CS constraints in the compiled circuit. -/
def numConstraints (c : Compiled F H) : Nat := c.shape.numConstraints

/-- Number of auxiliary (witness) variables in the compiled circuit. -/
def numAux (c : Compiled F H) : Nat := c.shape.numAux

/-- Number of public inputs in the compiled circuit. -/
def numPub (c : Compiled F H) : Nat := c.shape.numPub

/-- Total number of non-zero matrix entries across `A`, `B`, and `C`. -/
def nnz (c : Compiled F H) : Nat := c.shape.nnz

/-- Run the witness program: compute the value of every auxiliary variable, in allocation order,
from the advice and the public inputs. -/
@[specialize] def witgen [PrimeField F] (c : Compiled F H) (h : H) (pub : Array F) : Array F :=
  let pubFn : Nat → F := fun i => pub.getD i 0
  c.witness.foldl (init := Array.emptyWithCapacity c.shape.numAux) fun aux step =>
    match step with
    | .one gen => aux.push (gen h { pub := pubFn, aux := fun i => aux.getD i 0 })
    | .many _ gen => aux ++ (gen h { pub := pubFn, aux := fun i => aux.getD i 0 }).toArray

/-- Run the witness program and assemble the full variable vector. -/
def assignment [PrimeField F] (c : Compiled F H) (h : H) (pub : Array F) : Array F :=
  R1CS.assemble (c.witgen h pub) pub

/-- Run the witness program and check whether the assembled assignment satisfies every constraint. -/
def isSat [PrimeField F] (c : Compiled F H) (h : H) (pub : Array F) : Bool :=
  c.shape.isSat (c.assignment h pub)

end Compiled

end Lurk
