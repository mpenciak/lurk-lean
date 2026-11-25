module

public import Lurk
public import Std.Data.HashMap
public import Tests.CircuitPolish
public import Tests.PubInput
public import Tests.GadgetsBits
public import Tests.GadgetsPoseidon
public import Tests.GadgetsNova
public import Tests.GadgetsNonNative
public import Tests.FieldPasta
public import Tests.FieldBench
public import Tests.CurvePasta
public import Tests.CurveMSM
public import Tests.NovaRelaxedR1CS
public import Tests.NovaNIFS
public import Tests.NovaAugmentedGadgets
public import Tests.NovaAugmented
public import Tests.NovaIVC
public import Tests.NovaSumcheck
public import Tests.NovaIPA
public import Tests.NovaCompressed
public import Tests.LurkParserDSL
public import Tests.LurkEval
public import Tests.LurkVM
public import Tests.LurkNovaIVC
public import Tests.LurkCompressed
public import Tests.LurkCLI

/-!
# Tests for the circuit DSL

Run with `lake test`. Every circuit here is over the reference model of the Pallas scalar field.
-/

public section

open Lurk

abbrev F := Pasta.PallasScalar

def f (n : Nat) : F := (n : F)

/-! ## Advice: a store of cons cells -/

/-- The prover's store: the components of every cons cell, keyed by the cell's hash. -/
abbrev Store := Std.HashMap Nat (Ptr F × Ptr F)

instance : HasConsPreimage Store F where
  consPreimage store hash := store[PrimeField.toNat hash]?

/-- Add a cons cell to the store and return a pointer to it. -/
def Store.cons (store : Store) (car cdr : Ptr F) : Ptr F × Store :=
  let hash := toyHash car cdr
  (⟨consTag, hash⟩, store.insert (PrimeField.toNat hash) (car, cdr))

/-! ## Circuits under test -/

/-- Takes a cons cell (allocated as a `Ptr` public input), selects one of the two component hashes,
range-checks it to eight bits and exposes it as the next public output — using `PubCircuit` with
zero raw `pubInput` indices or manual `numPub` count (D36, D51). -/
def demo : PubCircuit F Store (Lin F) := PubCircuit.scope "demo" do
  let p ← allocPubShape Ptr
  let r ← PubCircuit.lift do
    let (a, d) ← unconsCheckedToy p
    let same ← isEqual a.tag d.tag
    let r ← select same a.hash d.hash
    let _ ← toBits 8 r
    pure r
  let _ ← exposePub r "result is the public output"
  pure r

/-- A gadget whose witness generator disagrees with its constraint. -/
def brokenDouble (x : Lin F) : Circuit F Unit (Lin F) := scope "brokenDouble" do
  let y ← alloc fun _ env => x.eval env + x.eval env + 1
  assertEq y (x + x) "y = 2x"
  pure y

/-! ## Test harness -/

def expect (failed : IO.Ref Nat) (name : String) (ok : Bool) : IO Unit := do
  if ok then
    IO.println s!"ok    {name}"
  else
    failed.modify (· + 1)
    IO.println s!"FAIL  {name}"

/-- Compile a circuit or stop the test run. -/
def compile! {H α : Type} (numPub : Nat) (c : Circuit F H α) : IO (Compiled F H) :=
  match c.compile numPub with
  | .ok compiled => pure compiled
  | .error e => throw (IO.userError s!"compilation failed: {e}")

def main : IO UInt32 := do
  let failed ← IO.mkRef 0
  let expect := expect failed

  -- Reference field.
  expect "field: a * a⁻¹ = 1" (f 12345 * (f 12345)⁻¹ == 1)
  expect "field: 0⁻¹ = 0" ((0 : F)⁻¹ == 0)
  expect "field: a - a = 0" (f 7 - f 7 == 0)
  expect "field: -1 + 1 = 0" (-(1 : F) + 1 == 0)

  -- Row normalization.
  let x : Lin F := pubInput 0
  expect "row: x + x - 2x is empty" ((x + x - Lin.scale (f 2) x).toRow 3).isEmpty
  expect "row: x + x has one entry" (((x + x).toRow 3).size == 1)
  expect "row: 0 constant is dropped" ((((0 : Lin F) + x).toRow 3).size == 1)

  -- isZero.
  let isZeroC ← compile! 1 (isZero (H := Unit) (pubInput 0) : Circuit F Unit (Lin F))
  expect "isZero: shape is 2 constraints, 2 allocations"
    (isZeroC.shape.numConstraints == 2 && isZeroC.shape.numAux == 2)
  expect "isZero: satisfied for 0" (isZeroC.check () #[0]).isEmpty
  expect "isZero: satisfied for 5" (isZeroC.check () #[f 5]).isEmpty
  expect "isZero: output is 1 for 0" ((isZeroC.witgen () #[0]).getD 1 0 == 1)
  expect "isZero: output is 0 for 5" ((isZeroC.witgen () #[f 5]).getD 1 1 == 0)
  -- A dishonest witness claiming that 5 is zero is rejected.
  expect "isZero: forged output is rejected"
    (!isZeroC.shape.isSat (R1CS.assemble #[(f 5)⁻¹, 1] #[f 5]))

  -- mul and select.
  let mulC ← compile! 3 (do
    let z ← mul (H := Unit) (F := F) (pubInput 0) (pubInput 1)
    assertEq z (pubInput 2))
  expect "mul: 6 * 7 = 42" (mulC.check () #[f 6, f 7, f 42]).isEmpty
  expect "mul: 6 * 7 ≠ 43" ((mulC.check () #[f 6, f 7, f 43]).size == 1)
  let selectC ← compile! 4 (do
    let r ← select (H := Unit) (F := F) (pubInput 0) (pubInput 1) (pubInput 2)
    assertEq r (pubInput 3))
  expect "select: cond = 1 picks a" (selectC.check () #[1, f 10, f 20, f 10]).isEmpty
  expect "select: cond = 0 picks b" (selectC.check () #[0, f 10, f 20, f 20]).isEmpty

  -- toBits.
  let bitsC ← compile! 1 (toBits (H := Unit) (F := F) 8 (pubInput 0))
  expect "toBits: 9 constraints, 8 allocations"
    (bitsC.shape.numConstraints == 9 && bitsC.shape.numAux == 8)
  expect "toBits: 0xA5 decomposes" (bitsC.check () #[f 0xA5]).isEmpty
  expect "toBits: bits of 0xA5 are correct"
    (bitsC.witgen () #[f 0xA5] == #[1, 0, 1, 0, 0, 1, 0, 1])
  let overflow := bitsC.check () #[f 300]
  expect "toBits: 300 does not fit in 8 bits" (overflow.size == 1)
  expect "toBits: the failure is named"
    ((overflow.map (·.info.toString)) == #["circuit/toBits#0 (bits recompose)"])

  -- Sibling scopes get distinct names.
  let twoC ← compile! 2 (do
    let _ ← isZero (H := Unit) (F := F) (pubInput 0)
    let _ ← isZero (H := Unit) (F := F) (pubInput 1))
  expect "scopes: siblings are renamed apart"
    (twoC.info.map (·.toString) ==
      #["circuit/isZero#0 (x * inv = 1 - b)", "circuit/isZero#1 (x * b = 0)",
        "circuit/isZero[1]#0 (x * inv = 1 - b)", "circuit/isZero[1]#1 (x * b = 0)"])

  -- A generator that disagrees with its constraint is located by the checker.
  let brokenC ← compile! 1 (brokenDouble (pubInput 0))
  let broken := brokenC.check () #[f 4]
  expect "checker: broken generator is located"
    (broken.map (·.info.toString) == #["circuit/brokenDouble#0 (y = 2x)"])
  for failure in broken do
    IO.println s!"      {failure}"

  -- A constraint over a variable that does not exist is a compile error.
  expect "compile: out-of-range public input is rejected"
    (match (assertEq (H := Unit) (F := F) (pubInput 3) 0).compile 1 with
     | .error _ => true
     | .ok _ => false)

  -- The demo circuit, with advice (compiled via `PubCircuit.compile` with tracked `numPub`).
  let demoC ← match demo.compile with
    | .ok compiled => pure compiled
    | .error e => throw (IO.userError s!"compilation failed: {e}")
  IO.println ""
  IO.println demoC.report
  IO.println ""
  let (cell, store) := (∅ : Store).cons ⟨f 2, f 17⟩ ⟨f 3, f 200⟩
  let (twin, store) := store.cons ⟨f 2, f 17⟩ ⟨f 2, f 200⟩
  -- Different tags: `select` picks the cdr's hash.
  expect "demo: satisfied, tags differ" (demoC.check store #[cell.tag, cell.hash, f 200]).isEmpty
  -- Equal tags: `select` picks the car's hash.
  expect "demo: satisfied, tags equal" (demoC.check store #[twin.tag, twin.hash, f 17]).isEmpty
  expect "demo: wrong public output is rejected"
    ((demoC.check store #[cell.tag, cell.hash, f 17]).map (·.info.toString) ==
      #["circuit/demo#0 (result is the public output)"])
  -- Without the store entry the hint fails and the hash constraint names the problem.
  let missing := demoC.check (∅ : Store) #[cell.tag, cell.hash, f 200]
  expect "demo: missing advice fails at the hash check"
    ((missing.map (·.info.toString)).contains
      "circuit/demo/uncons/unconsUnchecked#0 (hash of components = hash of cell)")
  -- The shape does not depend on the advice or the inputs: it was compiled once, above.
  expect "demo: shape" (demoC.shape.numConstraints == 18 && demoC.shape.numAux == 18)

  -- AUD-5: unqualified `uncons` is tag-checked and rejects a wrong tag even when the hash
  -- preimage matches in the store.
  let unconsC ← compile! 6 (do
    let (a, d) ← uncons (H := Store) (fun cd => toyHashGadget cd.1 cd.2) ⟨pubInput 0, pubInput 1⟩
    assertPtrEq a ⟨pubInput 2, pubInput 3⟩ "car"
    assertPtrEq d ⟨pubInput 4, pubInput 5⟩ "cdr")
  expect "uncons: valid cons cell accepted"
    (unconsC.check store #[cell.tag, cell.hash, f 2, f 17, f 3, f 200]).isEmpty
  let wrongTag := unconsC.check store #[f 99, cell.hash, f 2, f 17, f 3, f 200]
  expect "uncons: wrong tag rejected even with valid hash in store"
    (wrongTag.map (·.info.toString) == #["circuit/uncons#0 (pointer tag = consTag)"])
  expect "uncons: no blowup warnings" unconsC.blowupWarnings.isEmpty

  let polishFailed ← Tests.CircuitPolish.run
  failed.modify (· + polishFailed)

  let pubInputFailed ← Tests.PubInput.run
  failed.modify (· + pubInputFailed)

  let bitsFailed ← Tests.GadgetsBits.run
  failed.modify (· + bitsFailed)

  let poseidonFailed ← Lurk.Tests.Poseidon.runTests
  failed.modify (· + poseidonFailed)

  let novaFailed ← Tests.GadgetsNova.run
  failed.modify (· + novaFailed)

  let nonNativeFailed ← Tests.GadgetsNonNative.run
  failed.modify (· + nonNativeFailed)

  let fieldPastaFailed ← Tests.FieldPasta.run
  failed.modify (· + fieldPastaFailed)

  let fieldOracleFailed ← Tests.FieldBench.runOracleTests
  failed.modify (· + fieldOracleFailed)

  let curvePastaFailed ← Tests.CurvePasta.run
  failed.modify (· + curvePastaFailed)

  let curveMSMFailed ← Tests.CurveMSM.run
  failed.modify (· + curveMSMFailed)

  let novaRelaxedFailed ← Tests.NovaRelaxedR1CS.run
  failed.modify (· + novaRelaxedFailed)

  let novaNIFSFailed ← Tests.NovaNIFS.run
  failed.modify (· + novaNIFSFailed)

  let augGadgetsFailed ← Tests.NovaAugmentedGadgets.run
  failed.modify (· + augGadgetsFailed)

  let augFailed ← Tests.NovaAugmented.run
  failed.modify (· + augFailed)

  let ivcFailed ← Tests.NovaIVC.run
  failed.modify (· + ivcFailed)

  let novaSumcheckFailed ← Tests.NovaSumcheck.run
  failed.modify (· + novaSumcheckFailed)

  let novaIPAFailed ← Tests.NovaIPA.run
  failed.modify (· + novaIPAFailed)

  let novaCompressedFailed ← Tests.NovaCompressed.run
  failed.modify (· + novaCompressedFailed)

  let lurkParserFailed ← Tests.LurkParserDSL.run
  failed.modify (· + lurkParserFailed)

  let lurkEvalFailed ← Tests.LurkEval.run
  failed.modify (· + lurkEvalFailed)

  let lurkVMFailed ← Tests.LurkVM.run
  failed.modify (· + lurkVMFailed)

  let lurkNovaFailed ← Tests.LurkNovaIVC.run
  failed.modify (· + lurkNovaFailed)

  let lurkCompressedFailed ← Tests.LurkCompressed.run
  failed.modify (· + lurkCompressedFailed)

  let lurkCLIFailed ← Tests.LurkCLI.run
  failed.modify (· + lurkCLIFailed)

  let n ← failed.get
  IO.println (if n == 0 then "\nall tests passed" else s!"\n{n} test(s) failed")
  return if n == 0 then 0 else 1
