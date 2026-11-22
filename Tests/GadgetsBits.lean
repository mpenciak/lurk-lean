import Lurk.Field.Reference
import Lurk.Circuit.Check
import Lurk.Gadgets.Basic
import Lurk.Gadgets.Bool

/-!
# Runtime tests for Basic, Bool, Bits, and Mux gadgets

Standalone test suite exercising happy paths, forged witnesses, boundary cases, and printing
`Compiled.report` constraint counts & `linNodes` metrics.
-/

namespace Tests.GadgetsBits

open Lurk

abbrev F := Pasta.PallasScalar

private def f (n : Nat) : F := (n : F)

private def expect (failed : IO.Ref Nat) (name : String) (ok : Bool) : IO Unit := do
  if ok then
    IO.println s!"ok    {name}"
  else
    failed.modify (· + 1)
    IO.println s!"FAIL  {name}"

private def compile! {H α : Type} (numPub : Nat) (c : Circuit F H α) : IO (Compiled F H) :=
  match c.compile numPub with
  | .ok compiled => pure compiled
  | .error e => throw (IO.userError s!"compilation failed: {e}")

/-- Run all gadgets-bits tests; returns the number of failed checks. -/
def run : IO Nat := do
  let failed ← IO.mkRef 0
  let expect := expect failed

  -- boolNot (0 constraints, 0 allocs)
  let notC ← compile! 2 (do
    let r ← boolNot (H := Unit) (F := F) (pubInput 0)
    assertEq r (pubInput 1))
  expect "boolNot: 1 total constraint (just assertEq), 0 allocs"
    (notC.shape.numConstraints == 1 && notC.shape.numAux == 0)
  expect "boolNot: not 0 = 1" (notC.check () #[0, 1]).isEmpty
  expect "boolNot: not 1 = 0" (notC.check () #[1, 0]).isEmpty
  expect "boolNot: forged not 1 = 1 rejected" (!(notC.check () #[1, 1]).isEmpty)

  -- boolAnd (1 constraint, 1 alloc)
  let andC ← compile! 3 (do
    let r ← boolAnd (H := Unit) (F := F) (pubInput 0) (pubInput 1)
    assertEq r (pubInput 2))
  expect "boolAnd: 1 gadget constraint + 1 assertEq, 1 alloc"
    (andC.shape.numConstraints == 2 && andC.shape.numAux == 1)
  for (a, b, out) in [(0, 0, 0), (0, 1, 0), (1, 0, 0), (1, 1, 1)] do
    expect s!"boolAnd: {a} && {b} = {out}" (andC.check () #[f a, f b, f out]).isEmpty
  expect "boolAnd: forged 1 && 0 = 1 rejected"
    (!andC.shape.isSat (R1CS.assemble #[1] #[1, 0, 1]))

  -- boolOr (1 constraint, 1 alloc)
  let orC ← compile! 3 (do
    let r ← boolOr (H := Unit) (F := F) (pubInput 0) (pubInput 1)
    assertEq r (pubInput 2))
  expect "boolOr: 1 gadget constraint + 1 assertEq, 1 alloc"
    (orC.shape.numConstraints == 2 && orC.shape.numAux == 1)
  for (a, b, out) in [(0, 0, 0), (0, 1, 1), (1, 0, 1), (1, 1, 1)] do
    expect s!"boolOr: {a} || {b} = {out}" (orC.check () #[f a, f b, f out]).isEmpty
  expect "boolOr: forged 0 || 0 = 1 rejected"
    (!orC.shape.isSat (R1CS.assemble #[1] #[0, 0, 1]))

  -- boolXor (1 constraint, 1 alloc)
  let xorC ← compile! 3 (do
    let r ← boolXor (H := Unit) (F := F) (pubInput 0) (pubInput 1)
    assertEq r (pubInput 2))
  expect "boolXor: 1 gadget constraint + 1 assertEq, 1 alloc"
    (xorC.shape.numConstraints == 2 && xorC.shape.numAux == 1)
  for (a, b, out) in [(0, 0, 0), (0, 1, 1), (1, 0, 1), (1, 1, 0)] do
    expect s!"boolXor: {a} ^^ {b} = {out}" (xorC.check () #[f a, f b, f out]).isEmpty
  expect "boolXor: forged 1 ^^ 1 = 1 rejected"
    (!xorC.shape.isSat (R1CS.assemble #[1] #[1, 1, 1]))

  -- assertNotZero (1 constraint, 1 alloc)
  let nzAssertC ← compile! 1 (assertNotZero (H := Unit) (F := F) (pubInput 0))
  expect "assertNotZero: 1 constraint, 1 alloc"
    (nzAssertC.shape.numConstraints == 1 && nzAssertC.shape.numAux == 1)
  expect "assertNotZero: accepts 1" (nzAssertC.check () #[1]).isEmpty
  expect "assertNotZero: accepts p-1" (nzAssertC.check () #[-(1 : F)]).isEmpty
  expect "assertNotZero: rejects 0" ((nzAssertC.check () #[0]).size == 1)
  expect "assertNotZero: forged inverse for 0 rejected"
    (!nzAssertC.shape.isSat (R1CS.assemble #[f 42] #[0]))

  -- isNonZero (2 constraints, 2 allocs)
  let nzC ← compile! 2 (do
    let r ← isNonZero (H := Unit) (F := F) (pubInput 0)
    assertEq r (pubInput 1))
  expect "isNonZero: 2 gadget constraints + 1 assertEq, 2 allocs"
    (nzC.shape.numConstraints == 3 && nzC.shape.numAux == 2)
  expect "isNonZero: 0 -> 0" (nzC.check () #[0, 0]).isEmpty
  expect "isNonZero: 7 -> 1" (nzC.check () #[f 7, 1]).isEmpty
  expect "isNonZero: forged 0 -> 1 rejected"
    (!nzC.shape.isSat (R1CS.assemble #[0, 0] #[0, 1]))
  expect "isNonZero: forged 7 -> 0 rejected"
    (!nzC.shape.isSat (R1CS.assemble #[0, 1] #[f 7, 0]))

  -- condSwap (1 constraint, 1 alloc)
  let swapC ← compile! 5 (do
    let (a', b') ← condSwap (H := Unit) (F := F) (pubInput 0) (pubInput 1) (pubInput 2)
    assertEq a' (pubInput 3)
    assertEq b' (pubInput 4))
  expect "condSwap: 1 gadget constraint + 2 assertEq, 1 alloc"
    (swapC.shape.numConstraints == 3 && swapC.shape.numAux == 1)
  expect "condSwap: cond = 0 keeps (10, 20)"
    (swapC.check () #[0, f 10, f 20, f 10, f 20]).isEmpty
  expect "condSwap: cond = 1 swaps to (20, 10)"
    (swapC.check () #[1, f 10, f 20, f 20, f 10]).isEmpty
  expect "condSwap: forged swap when cond = 0 rejected"
    (!swapC.shape.isSat (R1CS.assemble #[f 10] #[0, f 10, f 20, f 20, f 10]))

  -- Combined report for Bool suite
  let boolBenchC ← compile! (H := Unit) 4 (scope "boolSuite" do
    let a := pubInput 0
    let b := pubInput 1
    let c := pubInput 2
    let x := pubInput 3
    let _ ← boolNot a
    let _ ← boolAnd a b
    let _ ← boolOr a b
    let _ ← boolXor a b
    assertNotZero x
    let _ ← isNonZero x
    let _ ← condSwap c a b
    pure ())
  IO.println ""
  IO.println boolBenchC.report
  IO.println ""

  failed.get

end Tests.GadgetsBits
