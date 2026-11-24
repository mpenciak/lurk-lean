module

public import Lurk.Field.Reference
public import Lurk.Circuit.Check
public import Lurk.Gadgets.Basic
public import Lurk.Gadgets.Bool
public import Lurk.Gadgets.Bits
public import Lurk.Gadgets.Mux
public import Lurk.Gadgets.Merkle

/-!
# Runtime tests for Basic, Bool, Bits, and Mux gadgets

Standalone test suite exercising happy paths, forged witnesses, boundary cases, and printing
`Compiled.report` constraint counts & `linNodes` metrics.
-/

public section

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

private def isCompileError {α : Type} : Except String α → Bool
  | .error _ => true
  | .ok _ => false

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

  -- assertNotEqual (1 constraint, 1 alloc)
  let neqC ← compile! 2 (assertNotEqual (H := Unit) (F := F) (pubInput 0) (pubInput 1))
  expect "assertNotEqual: 1 constraint, 1 alloc"
    (neqC.shape.numConstraints == 1 && neqC.shape.numAux == 1)
  expect "assertNotEqual: accepts 5 ≠ 7" (neqC.check () #[f 5, f 7]).isEmpty
  expect "assertNotEqual: rejects 5 = 5" ((neqC.check () #[f 5, f 5]).size == 1)
  expect "assertNotEqual: forged inverse for 5 = 5 rejected"
    (!neqC.shape.isSat (R1CS.assemble #[f 1] #[f 5, f 5]))

  -- divUnchecked (1 constraint, 1 alloc) and divChecked (2 constraints, 2 allocs)
  let sdivC ← compile! 3 (do
    let q ← divUnchecked (H := Unit) (F := F) (pubInput 0) (pubInput 1)
    assertEq q (pubInput 2))
  expect "divUnchecked: 1 gadget constraint + 1 assertEq, 1 alloc"
    (sdivC.shape.numConstraints == 2 && sdivC.shape.numAux == 1)
  expect "divUnchecked: 42 / 7 = 6" (sdivC.check () #[f 42, f 7, f 6]).isEmpty
  expect "divUnchecked: 1 / 3 = 3⁻¹" (sdivC.check () #[1, f 3, (f 3)⁻¹]).isEmpty
  expect "divUnchecked: forged 42 / 7 = 5 rejected"
    (!sdivC.shape.isSat (R1CS.assemble #[f 5] #[f 42, f 7, f 5]))

  let cdivC ← compile! 3 (do
    let q ← divChecked (H := Unit) (F := F) (pubInput 0) (pubInput 1)
    assertEq q (pubInput 2))
  expect "divChecked: 2 gadget constraints + 1 assertEq, 2 allocs"
    (cdivC.shape.numConstraints == 3 && cdivC.shape.numAux == 2)
  expect "divChecked: 42 / 7 = 6" (cdivC.check () #[f 42, f 7, f 6]).isEmpty
  expect "divChecked: rejects division by 0" (!(cdivC.check () #[f 5, 0, 0]).isEmpty)
  expect "divChecked: forged 0 / 0 = 5 rejected"
    (!cdivC.shape.isSat (R1CS.assemble #[0, f 5] #[0, 0, f 5]))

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

  -- fromBits (0 constraints, 0 allocs)
  let fromBitsC ← compile! (H := Unit) 9 (do
    let bits : Vector (Lin F) 8 := Vector.ofFn fun i : Fin 8 => pubInput i.val
    let r ← fromBits bits
    assertEq r (pubInput 8))
  expect "fromBits(8): 1 total constraint (just assertEq), 0 allocs"
    (fromBitsC.shape.numConstraints == 1 && fromBitsC.shape.numAux == 0)
  expect "fromBits(8): 0xA5 recomposes"
    (fromBitsC.check () #[1, 0, 1, 0, 0, 1, 0, 1, f 0xA5]).isEmpty
  expect "fromBits(8): wrong recomposition rejected"
    (!(fromBitsC.check () #[1, 0, 1, 0, 0, 1, 0, 1, f 0xA4]).isEmpty)

  -- lessThanConst: edge bounds (0, 2^k, power of 2, general bound)
  let ltc0 ← compile! (H := Unit) 9 (do
    let bits : Vector (Lin F) 8 := Vector.ofFn fun i : Fin 8 => pubInput i.val
    let r ← lessThanConst 8 0 bits
    assertEq r (pubInput 8))
  expect "lessThanConst(8, 0): 0 gadget constraints"
    (ltc0.shape.numConstraints == 1 && ltc0.shape.numAux == 0)
  expect "lessThanConst(8, 0): 0 < 0 is 0"
    (ltc0.check () #[0, 0, 0, 0, 0, 0, 0, 0, 0]).isEmpty

  let ltc256 ← compile! (H := Unit) 9 (do
    let bits : Vector (Lin F) 8 := Vector.ofFn fun i : Fin 8 => pubInput i.val
    let r ← lessThanConst 8 256 bits
    assertEq r (pubInput 8))
  expect "lessThanConst(8, 256): 0 gadget constraints"
    (ltc256.shape.numConstraints == 1 && ltc256.shape.numAux == 0)
  expect "lessThanConst(8, 256): 255 < 256 is 1"
    (ltc256.check () #[1, 1, 1, 1, 1, 1, 1, 1, 1]).isEmpty

  let ltc128 ← compile! (H := Unit) 9 (do
    let bits : Vector (Lin F) 8 := Vector.ofFn fun i : Fin 8 => pubInput i.val
    let r ← lessThanConst 8 128 bits
    assertEq r (pubInput 8))
  expect "lessThanConst(8, 128): 0 gadget constraints (trailing zeros)"
    (ltc128.shape.numConstraints == 1 && ltc128.shape.numAux == 0)
  expect "lessThanConst(8, 128): 127 < 128 is 1"
    (ltc128.check () #[1, 1, 1, 1, 1, 1, 1, 0, 1]).isEmpty
  expect "lessThanConst(8, 128): 128 < 128 is 0"
    (ltc128.check () #[0, 0, 0, 0, 0, 0, 0, 1, 0]).isEmpty

  let bitsOf (k n : Nat) : Array F :=
    (Array.range k).map fun i => if n.testBit i then 1 else 0

  let ltc173 ← compile! (H := Unit) 9 (do
    let bits : Vector (Lin F) 8 := Vector.ofFn fun i : Fin 8 => pubInput i.val
    let r ← lessThanConst 8 173 bits
    assertEq r (pubInput 8))
  expect "lessThanConst(8, 173): 7 gadget constraints + 1 assertEq, 7 allocs"
    (ltc173.shape.numConstraints == 8 && ltc173.shape.numAux == 7)
  for (v, expected) in [(0, 1), (172, 1), (173, 0), (174, 0), (255, 0)] do
    expect s!"lessThanConst(8, 173): {v} < 173 is {expected}"
      (ltc173.check () ((bitsOf 8 v).push (f expected))).isEmpty
  -- Forged output claiming 173 < 173 is rejected even if intermediate witness is tampered.
  let ltc173Wit := ltc173.witgen () ((bitsOf 8 173).push 0)
  let forged173Wit := ltc173Wit.set! (ltc173Wit.size - 1) 1
  expect "lessThanConst(8, 173): forged 173 < 173 rejected"
    (!ltc173.shape.isSat (R1CS.assemble forged173Wit ((bitsOf 8 173).push 1)))

  -- toBitsStrict (full-width 255-bit Pallas scalar modulus Pasta.q)
  -- `toBits 255` is now rejected at compile time because `2 ^ 255 > Pasta.q`.
  expect "toBits(255): rejected at compile time when 2^255 > Pasta.q"
    (isCompileError ((toBits (F := F) (H := Unit) 255 (pubInput 0)).compile 1))
  let raw255C ← compile! (H := Unit) 1 (toBitsUnchecked 255 (pubInput 0))
  let strict255C ← compile! (H := Unit) 1 (toBitsStrict 255 Pasta.q (pubInput 0))
  let canon255C ← compile! (H := Unit) 1 (toBitsCanonical 255 (pubInput 0))
  expect "toBitsCanonical(255): 511 constraints, 509 allocs"
    (canon255C.shape.numConstraints == 511 && canon255C.shape.numAux == 509)
  expect "toBitsStrict(255, q): 511 constraints (256 + 255), 509 allocs"
    (strict255C.shape.numConstraints == 511 && strict255C.shape.numAux == 509)
  expect "toBitsStrict(255, q): x = 0 passes" (strict255C.check () #[0]).isEmpty
  expect "toBitsStrict(255, q): x = 1 passes" (strict255C.check () #[1]).isEmpty
  expect "toBitsStrict(255, q): x = 0xDEADBEEF passes"
    (strict255C.check () #[f 0xDEADBEEF]).isEmpty
  expect "toBitsStrict(255, q): x = q - 1 (max field element) passes"
    (strict255C.check () #[-(1 : F)]).isEmpty
  -- Forged overflow attack: 1 + q < 2^255 recomposes to 1 mod q.
  -- `toBitsUnchecked 255` accepts this non-canonical representation, while `toBitsStrict`/`toBitsCanonical` rejects it!
  let forgedOverflowBits := bitsOf 255 (1 + Pasta.q)
  expect "toBitsUnchecked(255): accepts forged non-canonical 1 + q (shows why B6 is needed)"
    (raw255C.shape.isSat (R1CS.assemble forgedOverflowBits #[1]))
  -- Build a full witness for `strict255C` starting from the forged `1 + q` bits and running
  -- `lessThanConst` honestly on those bits (which yields lt = 0, failing `lt = 1`).
  let strictForgedCheck ← compile! (H := Unit) 255 (do
    let bits : Vector (Lin F) 255 := Vector.ofFn fun i : Fin 255 => pubInput i.val
    assertLessThanConst 255 Pasta.q bits)
  expect "assertLessThanConst(255, q): rejects forged 1 + q"
    ((strictForgedCheck.check () forgedOverflowBits).size == 1)
  expect "toBitsStrict(255, q): rejects forged 1 + q witness"
    (!strict255C.shape.isSat
      (R1CS.assemble (forgedOverflowBits ++ strictForgedCheck.witgen () forgedOverflowBits) #[1]))
  expect "toBitsCanonical(255): rejects forged 1 + q witness"
    (!canon255C.shape.isSat
      (R1CS.assemble (forgedOverflowBits ++ strictForgedCheck.witgen () forgedOverflowBits) #[1]))

  -- lessThanUnchecked (k-bit comparison, k + 2 constraints)
  let lt8C ← compile! (H := Unit) 3 (do
    let r ← lessThanUnchecked 8 (pubInput 0) (pubInput 1)
    assertEq r (pubInput 2))
  expect "lessThanUnchecked(8): 10 gadget constraints + 1 assertEq, 9 allocs"
    (lt8C.shape.numConstraints == 11 && lt8C.shape.numAux == 9)
  for (x, y, expected) in
      [(0, 0, 0), (0, 1, 1), (1, 0, 0), (42, 42, 0), (42, 43, 1),
       (43, 42, 0), (0, 255, 1), (255, 0, 0), (255, 255, 0)] do
    expect s!"lessThanUnchecked(8): {x} < {y} is {expected}"
      (lt8C.check () #[f x, f y, f expected]).isEmpty
  let lt8Wit := lt8C.witgen () #[f 50, f 40, 0]
  expect "lessThanUnchecked(8): forged 50 < 40 = 1 rejected"
    (!lt8C.shape.isSat (R1CS.assemble lt8Wit #[f 50, f 40, 1]))

  -- lessThanChecked (range-checked k-bit comparison, 3k + 4 constraints, 3k + 1 allocs)
  let ltc8C ← compile! (H := Unit) 3 (do
    let r ← lessThanChecked 8 (pubInput 0) (pubInput 1)
    assertEq r (pubInput 2))
  expect "lessThanChecked(8): 28 gadget constraints + 1 assertEq, 25 allocs"
    (ltc8C.shape.numConstraints == 29 && ltc8C.shape.numAux == 25)
  for (x, y, expected) in
      [(0, 0, 0), (0, 1, 1), (1, 0, 0), (42, 43, 1), (43, 42, 0),
       (254, 255, 1), (255, 254, 0), (255, 255, 0)] do
    expect s!"lessThanChecked(8): {x} < {y} is {expected}"
      (ltc8C.check () #[f x, f y, f expected]).isEmpty
  let ltc8Wit := ltc8C.witgen () #[f 50, f 40, 0]
  expect "lessThanChecked(8): forged 50 < 40 = 1 rejected"
    (!ltc8C.shape.isSat (R1CS.assemble ltc8Wit #[f 50, f 40, 1]))
  expect "lessThanChecked(8): out-of-range y = 256 rejected (even for (10, 256) where unchecked accepts)"
    (!(ltc8C.check () #[f 10, f 256, 1]).isEmpty && !(ltc8C.check () #[f 10, f 256, 0]).isEmpty)
  expect "lessThanChecked(8): out-of-range x = 257 rejected"
    (!(ltc8C.check () #[f 257, f 1, 0]).isEmpty && !(ltc8C.check () #[f 257, f 1, 1]).isEmpty)
  expect "lessThanChecked(8): both out-of-range (256, 300) rejected"
    (!(ltc8C.check () #[f 256, f 300, 1]).isEmpty && !(ltc8C.check () #[f 256, f 300, 0]).isEmpty)

  let lt64C ← compile! (H := Unit) 3 (do
    let r ← lessThanUnchecked 64 (pubInput 0) (pubInput 1)
    assertEq r (pubInput 2))
  expect "lessThanUnchecked(64): 66 gadget constraints + 1 assertEq, 65 allocs"
    (lt64C.shape.numConstraints == 67 && lt64C.shape.numAux == 65)
  let u64Max := 2 ^ 64 - 1
  expect "lessThanUnchecked(64): (2^64 - 2) < (2^64 - 1) is 1"
    (lt64C.check () #[f (u64Max - 1), f u64Max, 1]).isEmpty
  expect "lessThanUnchecked(64): (2^64 - 1) < (2^64 - 2) is 0"
    (lt64C.check () #[f u64Max, f (u64Max - 1), 0]).isEmpty
  expect "lessThanUnchecked(64): (2^64 - 1) < (2^64 - 1) is 0"
    (lt64C.check () #[f u64Max, f u64Max, 0]).isEmpty

  -- Check zero blow-up warnings on full-width 255-bit strict decomposition and 64-bit lessThanUnchecked
  let s255 := strict255C.scopes.total
  IO.println s!"toBitsStrict(255, q): constraints={s255.constraints}, allocs={s255.allocs}, \
    nnz=({s255.nnzA}, {s255.nnzB}, {s255.nnzC}) [total {s255.nnz}], linNodes={s255.linNodes}"
  expect "toBitsStrict(255, q): zero blowupWarnings" (strict255C.blowupWarnings.isEmpty)
  expect "lessThanUnchecked(64): zero blowupWarnings" (lt64C.blowupWarnings.isEmpty)

  -- Compact Compiled.report for Bits suite
  let bitsBenchC ← compile! (H := Unit) 3 (scope "bitsSuite" do
    let _ ← toBitsStrict 8 173 (pubInput 0)
    let _ ← lessThanUnchecked 8 (pubInput 1) (pubInput 2)
    pure ())
  IO.println bitsBenchC.report
  IO.println ""

  -- select2 / mux2 (3 constraints, 3 allocs)
  let mux2C ← compile! (H := Unit) 7 (do
    let vals : Vector (Lin F) 4 := #v[pubInput 2, pubInput 3, pubInput 4, pubInput 5]
    let r ← mux2 (pubInput 0) (pubInput 1) vals
    assertEq r (pubInput 6))
  expect "mux2: 3 gadget constraints + 1 assertEq, 3 allocs"
    (mux2C.shape.numConstraints == 4 && mux2C.shape.numAux == 3)
  for (s0, s1, expected) in [(0, 0, 10), (1, 0, 20), (0, 1, 30), (1, 1, 40)] do
    expect s!"mux2: (s0={s0}, s1={s1}) -> {expected}"
      (mux2C.check () #[f s0, f s1, f 10, f 20, f 30, f 40, f expected]).isEmpty
  let mux2Wit := mux2C.witgen () #[1, 0, f 10, f 20, f 30, f 40, f 20]
  expect "mux2: forged wrong output rejected"
    (!mux2C.shape.isSat (R1CS.assemble (mux2Wit.set! 2 (f 30)) #[1, 0, f 10, f 20, f 30, f 40, f 30]))

  -- mux2Const (1 constraint, 1 alloc)
  let mux2ConstC ← compile! (H := Unit) 3 (do
    let r ← mux2Const (pubInput 0) (pubInput 1) (f 100) (f 200) (f 300) (f 400)
    assertEq r (pubInput 2))
  expect "mux2Const: 1 gadget constraint + 1 assertEq, 1 alloc"
    (mux2ConstC.shape.numConstraints == 2 && mux2ConstC.shape.numAux == 1)
  for (s0, s1, expected) in [(0, 0, 100), (1, 0, 200), (0, 1, 300), (1, 1, 400)] do
    expect s!"mux2Const: (s0={s0}, s1={s1}) -> {expected}"
      (mux2ConstC.check () #[f s0, f s1, f expected]).isEmpty
  expect "mux2Const: forged output rejected"
    (!mux2ConstC.shape.isSat (R1CS.assemble #[1] #[0, 1, f 400]))

  -- assertSumOne and assertOneHotStrict
  let ohStrictC ← compile! (H := Unit) 4 (do
    assertOneHotStrict [pubInput 0, pubInput 1, pubInput 2, pubInput 3])
  expect "assertOneHotStrict(4): 5 constraints, 0 allocs"
    (ohStrictC.shape.numConstraints == 5 && ohStrictC.shape.numAux == 0)
  expect "assertOneHotStrict(4): accepts [0, 1, 0, 0]"
    (ohStrictC.check () #[0, 1, 0, 0]).isEmpty
  expect "assertOneHotStrict(4): rejects all-zero [0, 0, 0, 0]"
    ((ohStrictC.check () #[0, 0, 0, 0]).size == 1)
  expect "assertOneHotStrict(4): rejects two-hot [1, 1, 0, 0]"
    ((ohStrictC.check () #[1, 1, 0, 0]).size == 1)
  expect "assertOneHotStrict(4): rejects non-boolean [2, -1, 0, 0] summing to 1"
    ((ohStrictC.check () #[f 2, -(1 : F), 0, 0]).size == 2)

  -- AUD-4 / D16 compile-time parameter guard regression tests (including Fp 13 reproduction)
  expect "AUD-4 (Fp 13): toBitsStrict 4 16 fails compilation (16 > 13)"
    (isCompileError ((toBitsStrict (F := Fp 13) (H := Unit) 4 16 (pubInput 0)).compile 1))
  expect "AUD-4 (Fp 13): toBits 4 fails compilation (2^4 = 16 > 13)"
    (isCompileError ((toBits (F := Fp 13) (H := Unit) 4 (pubInput 0)).compile 1))
  expect "AUD-4 (Fp 13): toBitsCanonical 3 fails compilation (13 > 2^3 = 8)"
    (isCompileError ((toBitsCanonical (F := Fp 13) (H := Unit) 3 (pubInput 0)).compile 1))
  expect "AUD-4 (Fp 13): lessThanUnchecked 3 fails compilation (2^4 = 16 > 13)"
    (isCompileError ((lessThanUnchecked (F := Fp 13) (H := Unit) 3 (pubInput 0) (pubInput 1)).compile 2))
  expect "AUD-4 (Fp 13): lessThanChecked 3 fails compilation (2^4 = 16 > 13)"
    (isCompileError ((lessThanChecked (F := Fp 13) (H := Unit) 3 (pubInput 0) (pubInput 1)).compile 2))
  expect "AUD-4 (Fp 5): assertOneHotStrict with 6 selectors fails compilation (6 > 5)"
    (isCompileError ((assertOneHotStrict (F := Fp 5) (H := Unit)
      (List.replicate 6 (pubInput 0))).compile 1))
  let fp13CanonOk := (toBitsCanonical (F := Fp 13) (H := Unit) 4 (pubInput 0)).compile 1
  expect "AUD-4 (Fp 13): toBitsCanonical 4 compiles cleanly" (!isCompileError fp13CanonOk)
  if let .ok c13 := fp13CanonOk then
    let fp13ForgeRes := (do
      let bits : Vector (Lin (Fp 13)) 4 := Vector.ofFn fun i : Fin 4 => pubInput i.val
      assertLessThanConst (H := Unit) 4 13 bits).compile 4
    if let .ok fp13ForgeCheck := fp13ForgeRes then
      let bits14 : Vector (Fp 13) 4 := #v[0, 1, 1, 1] -- 14 = 1 + 13 ≡ 1 (mod 13)
      expect "AUD-4 (Fp 13): toBitsCanonical 4 accepts canonical 1"
        (c13.check () #[((1 : Nat) : Fp 13)]).isEmpty
      expect "AUD-4 (Fp 13): toBitsCanonical 4 rejects forged 14 = 1 + 13"
        (!c13.shape.isSat
          (R1CS.assemble (bits14.toArray ++ fp13ForgeCheck.witgen () bits14.toArray)
            #[((1 : Nat) : Fp 13)]))
    else
      expect "AUD-4 (Fp 13): assertLessThanConst 4 13 compiles" false

  -- caseSelect (4 cases: 4 constraints, 4 allocs)
  let caseC ← compile! (H := Unit) 9 (do
    let pairs := [(pubInput 0, pubInput 4), (pubInput 1, pubInput 5),
      (pubInput 2, pubInput 6), (pubInput 3, pubInput 7)]
    let r ← caseSelect pairs
    assertEq r (pubInput 8))
  expect "caseSelect(4): 4 gadget constraints + 1 assertEq, 4 allocs"
    (caseC.shape.numConstraints == 5 && caseC.shape.numAux == 4)
  for (i, expected) in [(0, 11), (1, 22), (2, 33), (3, 44)] do
    let pub := #[if i == 0 then (1 : F) else 0, if i == 1 then 1 else 0,
      if i == 2 then 1 else 0, if i == 3 then 1 else 0,
      f 11, f 22, f 33, f 44, f expected]
    expect s!"caseSelect(4): one-hot index {i} -> {expected}" (caseC.check () pub).isEmpty
  expect "caseSelect(4): all-zero selectors -> 0"
    (caseC.check () #[0, 0, 0, 0, f 11, f 22, f 33, f 44, 0]).isEmpty
  let caseWit := caseC.witgen () #[0, 1, 0, 0, f 11, f 22, f 33, f 44, f 22]
  expect "caseSelect(4): forged output rejected"
    (!caseC.shape.isSat (R1CS.assemble (caseWit.set! 3 (f 33))
      #[0, 1, 0, 0, f 11, f 22, f 33, f 44, f 33]))

  -- caseSelectOneHot (4 cases: 3 constraints, 3 allocs — saves 1 constraint over caseSelect)
  let caseOHC ← compile! (H := Unit) 9 (do
    let pairs := [(pubInput 0, pubInput 4), (pubInput 1, pubInput 5),
      (pubInput 2, pubInput 6), (pubInput 3, pubInput 7)]
    let r ← caseSelectOneHot pairs
    assertEq r (pubInput 8))
  expect "caseSelectOneHot(4): 3 gadget constraints + 1 assertEq, 3 allocs"
    (caseOHC.shape.numConstraints == 4 && caseOHC.shape.numAux == 3)
  for (i, expected) in [(0, 11), (1, 22), (2, 33), (3, 44)] do
    let pub := #[if i == 0 then (1 : F) else 0, if i == 1 then 1 else 0,
      if i == 2 then 1 else 0, if i == 3 then 1 else 0,
      f 11, f 22, f 33, f 44, f expected]
    expect s!"caseSelectOneHot(4): one-hot index {i} -> {expected}" (caseOHC.check () pub).isEmpty
  let caseOHWit := caseOHC.witgen () #[1, 0, 0, 0, f 11, f 22, f 33, f 44, f 11]
  expect "caseSelectOneHot(4): forged output rejected"
    (!caseOHC.shape.isSat (R1CS.assemble (caseOHWit.set! 2 (f 44))
      #[1, 0, 0, 0, f 11, f 22, f 33, f 44, f 44]))

  -- 16-way dispatch benchmark (typical Lurk evaluation step dispatch)
  let dispatch16C ← compile! (H := Unit) 32 (scope "muxSuite" do
    let _ ← mux2 (pubInput 0) (pubInput 1) #v[pubInput 2, pubInput 3, pubInput 4, pubInput 5]
    let _ ← mux2Const (pubInput 0) (pubInput 1) (f 1) (f 2) (f 3) (f 4)
    let conds := (List.range 16).map fun i => pubInput i
    let pairs := (List.range 16).map fun i => (pubInput i, pubInput (16 + i))
    assertSumOne conds
    let _ ← caseSelect pairs
    let _ ← caseSelectOneHot pairs
    pure ())
  expect "muxSuite (with 16-way dispatch): zero blowupWarnings"
    (dispatch16C.blowupWarnings.isEmpty)
  IO.println dispatch16C.report
  IO.println ""

  -- Compositional Merkle inclusion (depth-3 Poseidon tree, materialized vs Lin.compact)
  let p3 : PoseidonParams F 3 := PoseidonParams.mkTestBenchParams 3 .pow5 4 56
  let h2 (a b : F) : F := poseidonHash2 p3 a b
  -- 8 leaves at level 0
  let l0 := f 100; let l1 := f 101; let l2 := f 102; let l3 := f 103
  let l4 := f 104; let l5 := f 105; let l6 := f 106; let l7 := f 107
  let n01 := h2 l0 l1; let n23 := h2 l2 l3; let n45 := h2 l4 l5; let n67 := h2 l6 l7
  let n03 := h2 n01 n23; let n47 := h2 n45 n67
  let treeRoot := h2 n03 n47

  -- Public layout for depth-3 MerkleVerifyInput: [leaf, sib0, sib1, sib2, bit0, bit1, bit2, root]
  let mkVerifyIn : MerkleVerifyInput 3 (Lin F) :=
    { path := { leaf := pubInput 0
                siblings := #v[pubInput 1, pubInput 2, pubInput 3]
                isRight := #v[pubInput 4, pubInput 5, pubInput 6] }
      root := pubInput 7 }
  let merkleMatC ← compile! (H := Unit) 8 (assertMerkleVerifyCheckedPoseidon p3 mkVerifyIn)
  let merkleCmpC ← compile! (H := Unit) 8 (assertMerkleVerifyCheckedPoseidonCompact p3 mkVerifyIn)
  -- Depth-3 materialized: 3 * (352 + 1) + 3 bool + 1 eq = 1063 constraints
  -- Depth-3 compact:      3 * (240 + 1) + 3 bool + 1 eq =  727 constraints (saves 336c!)
  expect "merkle(d=3, Poseidon mat=1): 1063 constraints, 1059 allocs"
    (merkleMatC.numConstraints == 1063 && merkleMatC.numAux == 1059)
  expect "merkle(d=3, Poseidon compact): 727 constraints, 723 allocs (saves 336c)"
    (merkleCmpC.numConstraints == 727 && merkleCmpC.numAux == 723)
  expect "merkle(d=3, Poseidon mat=1): zero blowupWarnings" (merkleMatC.blowupWarnings.isEmpty)
  expect "merkle(d=3, Poseidon compact): zero blowupWarnings" (merkleCmpC.blowupWarnings.isEmpty)
  let mMat := merkleMatC.scopes.total
  let mCmp := merkleCmpC.scopes.total
  IO.println s!"merkle(d=3, mat=1):   constraints={mMat.constraints}, allocs={mMat.allocs}, \
    nnz={mMat.nnz}, linNodes={mMat.linNodes}"
  IO.println s!"merkle(d=3, compact): constraints={mCmp.constraints}, allocs={mCmp.allocs}, \
    nnz={mCmp.nnz}, linNodes={mCmp.linNodes}"

  -- Leaf 0 (index 000): siblings [l1, n23, n47], isRight [0, 0, 0]
  let pubLeaf0 := #[l0, l1, n23, n47, 0, 0, 0, treeRoot]
  -- Leaf 5 (index 101 -> LSB-first [1, 0, 1]): siblings [l4, n67, n03], isRight [1, 0, 1]
  let pubLeaf5 := #[l5, l4, n67, n03, 1, 0, 1, treeRoot]
  -- Leaf 7 (index 111): siblings [l6, n45, n03], isRight [1, 1, 1]
  let pubLeaf7 := #[l7, l6, n45, n03, 1, 1, 1, treeRoot]
  expect "merkle(d=3): native merkleRoot agrees with treeRoot on leaf 5"
    (merkleRoot h2 ⟨l5, #v[l4, n67, n03], #v[1, 0, 1]⟩ == treeRoot)
  expect "merkle(d=3, mat=1): accepts leaf 0" (merkleMatC.check () pubLeaf0).isEmpty
  expect "merkle(d=3, mat=1): accepts leaf 5" (merkleMatC.check () pubLeaf5).isEmpty
  expect "merkle(d=3, mat=1): accepts leaf 7" (merkleMatC.check () pubLeaf7).isEmpty
  expect "merkle(d=3, compact): accepts leaf 0" (merkleCmpC.check () pubLeaf0).isEmpty
  expect "merkle(d=3, compact): accepts leaf 5" (merkleCmpC.check () pubLeaf5).isEmpty
  expect "merkle(d=3, compact): accepts leaf 7" (merkleCmpC.check () pubLeaf7).isEmpty
  -- Forged leaf, sibling, root, and non-boolean direction bit
  expect "merkle(d=3, compact): rejects forged leaf"
    ((merkleCmpC.check () #[f 999, l4, n67, n03, 1, 0, 1, treeRoot]).size == 1)
  expect "merkle(d=3, compact): rejects forged sibling"
    ((merkleCmpC.check () #[l5, f 999, n67, n03, 1, 0, 1, treeRoot]).size == 1)
  expect "merkle(d=3, compact): rejects wrong root"
    ((merkleCmpC.check () #[l5, l4, n67, n03, 1, 0, 1, f 999]).size == 1)
  expect "merkle(d=3, checked): rejects non-boolean isRight = 2"
    (!(merkleCmpC.check () #[l5, l4, n67, n03, f 2, 0, 1, treeRoot]).isEmpty)

  -- AUD-34: Fast bit-comparison & canonical-decomposition gadgets (`lessThanConstFast`,
  -- `assertLessThanConstFast`, `toBitsStrictFast`, `toBitsCanonicalFast`) — positive & forged tests
  let ltcFast0 ← compile! (H := Unit) 9 (do
    let bits : Vector (Lin F) 8 := Vector.ofFn fun i : Fin 8 => pubInput i.val
    let r ← lessThanConstFast 8 0 bits
    assertEq r (pubInput 8))
  expect "AUD-34 lessThanConstFast(8, 0): 0 gadget constraints, 0 < 0 is 0"
    (ltcFast0.shape.numConstraints == 1 && ltcFast0.shape.numAux == 0 &&
     (ltcFast0.check () #[0, 0, 0, 0, 0, 0, 0, 0, 0]).isEmpty)

  let ltcFast256 ← compile! (H := Unit) 9 (do
    let bits : Vector (Lin F) 8 := Vector.ofFn fun i : Fin 8 => pubInput i.val
    let r ← lessThanConstFast 8 256 bits
    assertEq r (pubInput 8))
  expect "AUD-34 lessThanConstFast(8, 256): 0 gadget constraints, 255 < 256 is 1"
    (ltcFast256.shape.numConstraints == 1 && ltcFast256.shape.numAux == 0 &&
     (ltcFast256.check () #[1, 1, 1, 1, 1, 1, 1, 1, 1]).isEmpty)

  let ltcFast128 ← compile! (H := Unit) 9 (do
    let bits : Vector (Lin F) 8 := Vector.ofFn fun i : Fin 8 => pubInput i.val
    let r ← lessThanConstFast 8 128 bits
    assertEq r (pubInput 8))
  expect "AUD-34 lessThanConstFast(8, 128): 127 < 128 is 1, 128 < 128 is 0"
    ((ltcFast128.check () ((bitsOf 8 127).push 1)).isEmpty &&
     (ltcFast128.check () ((bitsOf 8 128).push 0)).isEmpty)

  -- Run-length compression test bounds (long 0-run and long 1-run in 16 bits: 0x00FF and 0xFF00)
  let ltcFastLoOnes ← compile! (H := Unit) 17 (do
    let bits : Vector (Lin F) 16 := Vector.ofFn fun i : Fin 16 => pubInput i.val
    let r ← lessThanConstFast 16 0x00FF bits
    assertEq r (pubInput 16))
  let ltcFastHiOnes ← compile! (H := Unit) 17 (do
    let bits : Vector (Lin F) 16 := Vector.ofFn fun i : Fin 16 => pubInput i.val
    let r ← lessThanConstFast 16 0xFF00 bits
    assertEq r (pubInput 16))
  expect "AUD-34 lessThanConstFast(16, 0x00FF / 0xFF00): run-length boundaries exact"
    ([(0, 1), (0x00FE, 1), (0x00FF, 0), (0x0100, 0), (0xFFFF, 0)].all (fun (v, e) =>
       (ltcFastLoOnes.check () ((bitsOf 16 v).push (f e))).isEmpty) &&
     [(0, 1), (0xFEFF, 1), (0xFF00, 0), (0xFF01, 0), (0xFFFF, 0)].all (fun (v, e) =>
       (ltcFastHiOnes.check () ((bitsOf 16 v).push (f e))).isEmpty))

  let ltcFast173 ← compile! (H := Unit) 9 (do
    let bits : Vector (Lin F) 8 := Vector.ofFn fun i : Fin 8 => pubInput i.val
    let r ← lessThanConstFast 8 173 bits
    assertEq r (pubInput 8))
  expect "AUD-34 lessThanConstFast(8, 173): agrees with lessThanConst on {0,172,173,174,255}"
    ([(0, 1), (172, 1), (173, 0), (174, 0), (255, 0)].all fun (v, expected) =>
      (ltcFast173.check () ((bitsOf 8 v).push (f expected))).isEmpty)
  let ltcFast173Wit := ltcFast173.witgen () ((bitsOf 8 173).push 0)
  expect "AUD-34 lessThanConstFast(8, 173): forged 173 < 173 (tampered output aux wire) rejected"
    (!ltcFast173.shape.isSat
      (R1CS.assemble (ltcFast173Wit.set! (ltcFast173Wit.size - 1) 1) ((bitsOf 8 173).push 1)))

  -- Full 255-bit toBitsStrictFast / toBitsCanonicalFast + forged 1 + q overflow alias attack
  let strictFast255C ← compile! (H := Unit) 1 (toBitsStrictFast 255 Pasta.q (pubInput 0))
  let canonFast255C ← compile! (H := Unit) 1 (toBitsCanonicalFast 255 (pubInput 0))
  expect "AUD-34 toBitsCanonicalFast(255, q): strictly fewer constraints than baseline & zero blowupWarnings"
    (canonFast255C.shape.numConstraints < canon255C.shape.numConstraints &&
     strictFast255C.shape.numConstraints == canonFast255C.shape.numConstraints &&
     canonFast255C.blowupWarnings.isEmpty)
  expect "AUD-34 toBitsCanonicalFast(255, q): accepts 0, 1, 0xDEADBEEF, q - 1"
    ([0, 1, f 0xDEADBEEF, -(1 : F)].all fun x => (canonFast255C.check () #[x]).isEmpty)
  let strictFastForgedCheck ← compile! (H := Unit) 255 (do
    let bits : Vector (Lin F) 255 := Vector.ofFn fun i : Fin 255 => pubInput i.val
    assertLessThanConstFast 255 Pasta.q bits)
  expect "AUD-34 assertLessThanConstFast(255, q): rejects forged 1 + q"
    ((strictFastForgedCheck.check () forgedOverflowBits).size == 1)
  let fastForgedSuffix := strictFastForgedCheck.witgen () forgedOverflowBits
  let fastForgedAux := forgedOverflowBits ++ fastForgedSuffix
  let fastForgedAuxTampered := fastForgedAux.set! (fastForgedAux.size - 1) 1
  expect "AUD-34 toBitsCanonicalFast(255, q): rejects forged 1 + q alias witness (honest & tampered suffix)"
    (!canonFast255C.shape.isSat (R1CS.assemble fastForgedAux #[1]) &&
     !canonFast255C.shape.isSat (R1CS.assemble fastForgedAuxTampered #[1]) &&
     !strictFast255C.shape.isSat (R1CS.assemble fastForgedAux #[1]) &&
     !strictFast255C.shape.isSat (R1CS.assemble fastForgedAuxTampered #[1]))
  expect "AUD-34 toBitsCanonicalFast / toBitsStrictFast: compile-time parameter guards"
    (isCompileError ((toBitsCanonicalFast (F := F) (H := Unit) 254 (pubInput 0)).compile 1) &&
     isCompileError ((toBitsStrictFast (F := F) (H := Unit) 255 (Pasta.q + 1) (pubInput 0)).compile 1))

  -- Also verify toBitsCanonicalFast(255, p) over VestaScalar (Pasta.p) + forged 1 + p rejection
  let vestaCanonFastC ← match (toBitsCanonicalFast (F := Pasta.VestaScalar) (H := Unit) 255
      (pubInput 0)).compile 1 with
    | .ok c => pure c
    | .error e => throw (IO.userError s!"compilation failed: {e}")
  let vestaAssertFastC ← match (do
      let bits : Vector (Lin Pasta.VestaScalar) 255 := Vector.ofFn fun i : Fin 255 => pubInput i.val
      assertLessThanConstFast (H := Unit) 255 Pasta.p bits).compile 255 with
    | .ok c => pure c
    | .error e => throw (IO.userError s!"compilation failed: {e}")
  let forgedOverflowP : Array Pasta.VestaScalar :=
    (Array.range 255).map fun i => if (1 + Pasta.p).testBit i then 1 else 0
  let vestaForgedAux := forgedOverflowP ++ vestaAssertFastC.witgen () forgedOverflowP
  expect "AUD-34 toBitsCanonicalFast(255, p / VestaScalar): accepts 0, p-1 & rejects forged 1 + p"
    ((vestaCanonFastC.check () #[0]).isEmpty &&
     (vestaCanonFastC.check () #[-(1 : Pasta.VestaScalar)]).isEmpty &&
     vestaCanonFastC.blowupWarnings.isEmpty &&
     !vestaCanonFastC.shape.isSat (R1CS.assemble vestaForgedAux #[1]) &&
     !vestaCanonFastC.shape.isSat
       (R1CS.assemble (vestaForgedAux.set! (vestaForgedAux.size - 1) 1) #[1]))

  failed.get

end Tests.GadgetsBits
