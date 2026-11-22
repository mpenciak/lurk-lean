module

public import Lurk

/-!
# Tests for Circuit DSL polish (B2, B8, C3)

Exercises:
- `Lin` combinators (`NatCast`, `sum`, `dot`, `comb`, `sumVec`, `dotVec`) and zero-constraint
  `Lin.compact` / `Lin.compactIfLarge`.
- `materialize` and `materializeIfLarge`.
- Collection combinators (`Circuit.forList`, `forVec`, `forFin`, `mapList`, `mapVec`, `foldList`,
  `foldVec`, `foldFin`).
- `Lin.toRow` (`List.mergeSort`) ordering and duplicate-column scaling, plus `Compiled.blowupWarnings`
  and `Compiled.report` warnings on synthetic Poseidon-like partial-round blow-up.
- Compile-time typechecking of C3 `Shape` instances (`UnitShape`, `Pair`, `Triple`, `Quad`,
  `Vec`, `VecOf`, `ListOf`, `ArrayOf`), spec-first `Spec.Implements`, and `AssertSpec.Implements`
  on curried gadgets without wrappers.
-/

public section

namespace Tests.CircuitPolish

open Lurk

private abbrev F := Pasta.PallasScalar
private def f (n : Nat) : F := (n : F)

/-! ## Compile-time C3 Shape / Spec / AssertSpec ergonomic checks -/

section TypeChecks

variable {G H : Type} [PrimeField G]

-- Curried two-argument gadget with `Pair` and spec-first `Spec.Implements` (no wrapper needed).
private def mulSpecEx (G H : Type) [PrimeField G] : Spec G H Pair Single :=
  .ofFun fun (x, y) => x * y
private example : Prop := (mulSpecEx G H).Implements fun (x, y) => mul x y

-- Curried three-argument gadget with `Triple` and spec-first `Spec.Implements` (no wrapper needed).
private def selectSpecEx (G H : Type) [PrimeField G] :
    Spec G H (Triple Single Single Single) Single where
  pre := fun (c, _, _) => c = 0 ∨ c = 1
  post := fun (c, a, b) r => r = if c = 0 then b else a
private example : Prop := (selectSpecEx G H).Implements fun (c, a, b) => select c a b

-- Curried assertion gadgets with `AssertSpec.Implements` (no vacuous soundness).
private def assertEqSpecEx (G H : Type) : AssertSpec G H Pair := .ofProp fun (x, y) => x = y
private example : Prop := (assertEqSpecEx G H).Implements fun (x, y) => assertEq x y
private example : Prop := (assertEqSpecEx G H).toSpec.Implements fun (x, y) => assertEq x y

private def assertBoolSpecEx (G H : Type) [PrimeField G] : AssertSpec G H Single :=
  .ofProp fun b => b = 0 ∨ b = 1
private example : Prop := (assertBoolSpecEx G H).Implements fun b => assertBool b

-- Vector, nested VecOf, ListOf, ArrayOf, Quad, and UnitShape synthesis.
private def vecSpecEx (G H : Type) (k : Nat) : Spec G H (Vec k) (Vec k) := .ofFun id
private example (k : Nat) : Prop := (vecSpecEx G H k).Implements fun v => pure v

private def vecOfPtrSpecEx (G H : Type) (k : Nat) : Spec G H (VecOf Ptr k) UnitShape where
  post _ _ := True
private example (k : Nat) : Prop := (vecOfPtrSpecEx G H k).Implements fun _ => pure ()

private def listOfPairSpecEx (G H : Type) [PrimeField G] : Spec G H (ListOf Pair) Single :=
  .ofFun fun _ => 0
private example : Prop := (listOfPairSpecEx G H).Implements fun _ => pure (0 : Lin G)

private def arrayOfSpecEx (G H : Type) [PrimeField G] :
    Spec G H (ArrayOf Single) (Quad Single Single Single Single) :=
  .ofFun fun _ => (0, 0, 0, 0)
private example : Prop := (arrayOfSpecEx G H).Implements fun _ => pure (0, 0, 0, 0)

end TypeChecks

/-! ## Synthetic Poseidon-like linear mixing circuit (B8 blow-up test) -/

/-- Repeated 3-lane linear mixing mimicking Poseidon partial rounds: lane 0 gets a fresh squared
wire each round, while lanes 1 and 2 mix linearly without an S-box. -/
private def partialMix (rounds : Nat) (mode : Nat) : Circuit F Unit (Vector (Lin F) 3) :=
  scope "partialMix" do
    let mut s0 : Lin F := pubInput 0
    let mut s1 : Lin F := pubInput 1
    let mut s2 : Lin F := pubInput 2
    for _ in List.range rounds do
      let t0 ← square s0
      let n0 := t0 + Lin.scale (f 2) s1 + Lin.scale (f 3) s2 + ((5 : Nat) : Lin F)
      let n1 := Lin.scale (f 2) t0 + Lin.scale (f 3) s1 + Lin.scale (f 5) s2 + ((7 : Nat) : Lin F)
      let n2 := Lin.scale (f 3) t0 + Lin.scale (f 5) s1 + Lin.scale (f 7) s2 + ((11 : Nat) : Lin F)
      if mode == 1 then
        -- Zero-constraint compaction
        s0 := n0.compact
        s1 := n1.compact
        s2 := n2.compact
      else if mode == 2 then
        -- Explicit materialization
        s0 ← materialize n0
        s1 ← materialize n1
        s2 ← materialize n2
      else
        -- Raw uncompacted trees (exponential blow-up in `rounds`)
        s0 := n0
        s1 := n1
        s2 := n2
    -- Constrain final state against public outputs 3, 4, 5
    assertEq s0 (pubInput 3) "out0"
    assertEq s1 (pubInput 4) "out1"
    assertEq s2 (pubInput 5) "out2"
    pure #v[s0, s1, s2]

private def partialMixNative (rounds : Nat) (x0 x1 x2 : F) : F × F × F := Id.run do
  let mut s0 := x0
  let mut s1 := x1
  let mut s2 := x2
  for _ in List.range rounds do
    let t0 := s0 * s0
    let n0 := t0 + f 2 * s1 + f 3 * s2 + f 5
    let n1 := f 2 * t0 + f 3 * s1 + f 5 * s2 + f 7
    let n2 := f 3 * t0 + f 5 * s1 + f 7 * s2 + f 11
    s0 := n0; s1 := n1; s2 := n2
  return (s0, s1, s2)

/-! ## Test runner -/

private def expect (failed : IO.Ref Nat) (name : String) (ok : Bool) : IO Unit := do
  if ok then
    IO.println s!"ok    [polish] {name}"
  else
    failed.modify (· + 1)
    IO.println s!"FAIL  [polish] {name}"

private def compile! {H α : Type} (numPub : Nat) (c : Circuit F H α) : IO (Compiled F H) :=
  match c.compile numPub with
  | .ok compiled => pure compiled
  | .error e => throw (IO.userError s!"compilation failed: {e}")

/-- Run the Circuit DSL polish test suite; returns the number of failed checks. -/
def run : IO Nat := do
  let failed ← IO.mkRef 0
  let expect := expect failed

  -- 1. Lin combinators and NatCast.
  let env : Env F := { pub := fun i => f (i + 10), aux := fun i => f (i + 100) }
  let x0 : Lin F := pubInput 0
  let x1 : Lin F := pubInput 1
  let x2 : Lin F := pubInput 2
  expect "lin: NatCast evaluates properly" ((((42 : Nat) : Lin F)).eval env == f 42)
  expect "lin: sum evaluates properly"
    ((Lin.sum [x0, x1, x2]).eval env == f 10 + f 11 + f 12)
  expect "lin: dot evaluates properly"
    ((Lin.dot [f 2, f 3, f 5] [x0, x1, x2]).eval env == f 2 * f 10 + f 3 * f 11 + f 5 * f 12)
  expect "lin: comb evaluates properly"
    ((Lin.comb [(f 2, x0), (f 3, x1)]).eval env == f 2 * f 10 + f 3 * f 11)
  expect "lin: sumVec evaluates properly"
    ((Lin.sumVec #v[x0, x1, x2]).eval env == f 10 + f 11 + f 12)
  expect "lin: dotVec evaluates properly"
    ((Lin.dotVec #v[f 2, f 3, f 5] #v[x0, x1, x2]).eval env ==
      f 2 * f 10 + f 3 * f 11 + f 5 * f 12)

  -- 2. Lin.compact and Lin.compactIfLarge.
  let cancelled : Lin F := x0 + x0 - Lin.scale (f 2) x0
  expect "compact: x + x - 2x collapses to 0 (size 1)"
    (cancelled.compact.eval env == 0 && cancelled.compact.size == 1)
  let noisy : Lin F :=
    (x0 + x1 + x0 + x2 - x1 + ((3 : Nat) : Lin F) + ((4 : Nat) : Lin F) + Lin.scale (f 5) x0)
  let compacted := noisy.compact
  expect "compact: preserves evaluation" (compacted.eval env == noisy.eval env)
  expect "compact: shrinks tree size" (compacted.size < noisy.size)
  expect "compact: single var stays size 1" (x0.compact.size == 1 && x0.compact.eval env == f 10)
  expect "compactIfLarge: leaves small tree untouched"
    (((x0 + x1).compactIfLarge 10).size == (x0 + x1).size)
  expect "compactIfLarge: compacts tree above threshold"
    ((noisy.compactIfLarge 4).size == compacted.size)

  -- 3. Lin.toRow sorting (List.mergeSort) and cancellation.
  let row := (x2 + x0 + Lin.scale (f 3) x1 + x0 - x2).toRow 2
  expect "toRow: merges duplicates and drops cancelled column" (row.size == 2)
  expect "toRow: sorted strictly ascending by column"
    (row.size == 2 && row[0]!.1 < row[1]!.1)
  let zVec := R1CS.assemble #[f 100, f 101] #[f 10, f 11, f 12]
  expect "toRow: Row.eval matches Lin.eval"
    (row.eval zVec == (x2 + x0 + Lin.scale (f 3) x1 + x0 - x2).eval env)

  -- 4. materialize and materializeIfLarge.
  let matC ← compile! 3 (do
    let v ← materialize (H := Unit) (pubInput 0 + pubInput 1)
    assertEq v (pubInput 2))
  expect "materialize: 2 constraints (materialize + assertEq), 1 alloc"
    (matC.numConstraints == 2 && matC.numAux == 1 && matC.numPub == 3 && matC.nnz == matC.shape.nnz)
  expect "materialize: satisfied for 10 + 11 = 21" (matC.isSat () #[f 10, f 11, f 21])
  expect "materialize: rejects forged witness"
    (!matC.shape.isSat (R1CS.assemble #[f 99] #[f 10, f 11, f 99]))
  let matSmallC ← compile! 2 (do
    let v ← materializeIfLarge (H := Unit) 4 (pubInput 0 + pubInput 1)
    assertEq v (pubInput 1 + pubInput 0))
  expect "materializeIfLarge: skips allocation when size ≤ threshold"
    (matSmallC.shape.numConstraints == 1 && matSmallC.shape.numAux == 0)
  let matBigC ← compile! 2 (do
    let v ← materializeIfLarge (H := Unit) 2 (pubInput 0 + pubInput 1)
    assertEq v (pubInput 1 + pubInput 0))
  expect "materializeIfLarge: allocates when size > threshold"
    (matBigC.shape.numConstraints == 2 && matBigC.shape.numAux == 1)

  -- 5. Collection combinators: forList, forVec, forFin, mapList, mapVec, foldList, foldVec, foldFin.
  let collC ← compile! 4 (scope "collections" do
    let v : Vector (Lin F) 3 := #v[pubInput 0, pubInput 1, pubInput 2]
    Circuit.forVec v fun b => assertBool b "bool"
    let sqs ← Circuit.mapVec v square
    let total ← Circuit.foldVec (0 : Lin F) sqs fun acc x => mul (acc + 1) (x + 1)
    -- For bits (1, 0, 1): sqs = (1, 0, 1) -> ((0+1)*(1+1)=2) -> ((2+1)*(0+1)=3) -> ((3+1)*(1+1)=8)
    assertEq total (pubInput 3) "fold result")
  expect "collections: 3 bools + 3 squares + 3 muls + 1 eq = 10 constraints, 6 allocs"
    (collC.shape.numConstraints == 10 && collC.shape.numAux == 6)
  expect "collections: satisfied for bits (1, 0, 1) -> 8"
    (collC.check () #[1, 0, 1, f 8]).isEmpty
  expect "collections: rejects non-boolean input"
    (!(collC.check () #[f 2, 0, 1, f 8]).isEmpty)

  let finC ← compile! 2 (do
    let acc ← Circuit.foldFin 4 (pubInput 0) fun acc _ => square acc
    -- x^(2^4) = x^16
    assertEq acc (pubInput 1))
  expect "foldFin: 4 squarings (2^16 = 65536)"
    (finC.shape.numConstraints == 5 && finC.isSat () #[f 2, f 65536])

  -- 6. B8 blow-up diagnostics vs Lin.compact vs materialize.
  let (e0, e1, e2) := partialMixNative 8 (f 1) (f 2) (f 3)
  let rawC ← compile! 6 (partialMix 8 0)
  let rawWarnings := rawC.blowupWarnings
  expect "blowup: raw 8-round partial mix satisfies witness"
    (rawC.check () #[f 1, f 2, f 3, e0, e1, e2]).isEmpty
  expect "blowup: raw 8-round partial mix triggers BlowupWarning" (!rawWarnings.isEmpty)
  expect "blowup: report mentions warning"
    ((rawC.report.splitOn "warning: scope circuit/partialMix").length > 1)

  let (c0, c1, c2) := partialMixNative 56 (f 1) (f 2) (f 3)
  let compactC ← compile! 6 (partialMix 56 1)
  expect "compact-56: 0 extra constraints (56 squares + 3 eq = 59)"
    (compactC.shape.numConstraints == 59 && compactC.shape.numAux == 56)
  expect "compact-56: satisfies 56-round witness"
    (compactC.check () #[f 1, f 2, f 3, c0, c1, c2]).isEmpty
  expect "compact-56: zero blow-up warnings" compactC.blowupWarnings.isEmpty

  let mat56C ← compile! 6 (partialMix 56 2)
  expect "materialize-56: 56*(1+3) + 3 = 227 constraints, 224 allocs"
    (mat56C.shape.numConstraints == 227 && mat56C.shape.numAux == 224)
  expect "materialize-56: satisfies 56-round witness"
    (mat56C.check () #[f 1, f 2, f 3, c0, c1, c2]).isEmpty
  expect "materialize-56: zero blow-up warnings" mat56C.blowupWarnings.isEmpty
  expect "materialize-56: lower nnz than compact-56"
    (mat56C.shape.nnz < compactC.shape.nnz)

  IO.println s!"      [B8 summary] raw-8:   {rawC.shape.numConstraints}c, nnz={rawC.shape.nnz}, \
    linNodes={rawC.scopes.total.linNodes}, warnings={rawWarnings.size}"
  IO.println s!"      [B8 summary] cmp-56:  {compactC.shape.numConstraints}c, nnz={compactC.shape.nnz}, \
    linNodes={compactC.scopes.total.linNodes}, warnings={compactC.blowupWarnings.size}"
  IO.println s!"      [B8 summary] mat-56:  {mat56C.shape.numConstraints}c, nnz={mat56C.shape.nnz}, \
    linNodes={mat56C.scopes.total.linNodes}, warnings={mat56C.blowupWarnings.size}"

  -- 7. AUD-14: O(N) Circuit builder under deep left-nested binds (assertBitsBoolPrefix).
  let leftNestedCircuit (n : Nat) : Circuit F Unit Unit :=
    let bits : Vector (Lin F) n := Vector.ofFn fun i : Fin n => pubInput i.1
    assertBitsBoolPrefix bits n
  let prefix4000 ← compile! 4000 (leftNestedCircuit 4000)
  expect "AUD-14: 4000-step left-nested assertBitsBoolPrefix compiles (4000c, 0 aux)"
    (prefix4000.shape.numConstraints == 4000 && prefix4000.shape.numAux == 0)
  expect "AUD-14: 4000-step left-nested circuit satisfied on all-1 inputs"
    (prefix4000.isSat () (Array.replicate 4000 (1 : F)))
  expect "AUD-14: 4000-step left-nested circuit rejects non-bit input"
    (!prefix4000.isSat () ((Array.replicate 4000 (1 : F)).set! 2999 (f 2)))
  for k in [1000, 2000, 4000, 8000] do
    let t0 ← IO.monoNanosNow
    let c := leftNestedCircuit k
    let opsLen := (c.ops 0).length
    let t1 ← IO.monoNanosNow
    let comp ← compile! k (leftNestedCircuit k)
    let t2 ← IO.monoNanosNow
    let buildUs := (t1 - t0) / 1000
    let compileUs := (t2 - t1) / 1000
    IO.println s!"      [AUD-14 bench] k={k}: build={buildUs}us, compile={compileUs}us \
      ({opsLen} ops, {comp.shape.numConstraints}c)"
    expect s!"AUD-14: left-nested ops length == {k}" (opsLen == k && comp.shape.numConstraints == k)

  -- 8. AUD-16: R1CS.isSat variable-vector length check and scope-name validation.
  let lenCheckC ← compile! 2 (assertEq (pubInput 0) (pubInput 1))
  let validZ := R1CS.assemble #[] #[f 7, f 7]
  expect "AUD-16: R1CS.isSat accepts matching length z (numVars = 3)"
    (lenCheckC.shape.isSat validZ)
  expect "AUD-16: R1CS.isSat rejects short z vector"
    (!lenCheckC.shape.isSat validZ.pop)
  expect "AUD-16: R1CS.isSat rejects long z vector"
    (!lenCheckC.shape.isSat (validZ.push 0))
  expect "AUD-16: Compiled.isSat rejects wrong pub length (0 vs 2)"
    (!lenCheckC.isSat () #[])
  let zeroC ← compile! (H := Unit) 1 (assertEq (pubInput 0) 0)
  expect "AUD-16: R1CS.isSat rejects short z even when missing entry reads 0"
    (!zeroC.shape.isSat (R1CS.assemble #[] #[]))
  let rejectsScope (name : String) : Bool :=
    match (scope name (pure () : Circuit F Unit Unit)).compile 0 with
    | .error _ => true
    | .ok _ => false
  expect "AUD-16: compile rejects scope name containing '[' (\"isZero[1]\")"
    (rejectsScope "isZero[1]")
  expect "AUD-16: compile rejects scope name containing ']'"
    (rejectsScope "foo]bar")
  expect "AUD-16: compile rejects scope name containing '/'"
    (rejectsScope "a/b")

  failed.get

end Tests.CircuitPolish
