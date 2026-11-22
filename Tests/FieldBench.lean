module

public import Lurk.Field.Pasta
public import Lurk.Gadgets.Poseidon

/-!
# CompPoly 8-limb Montgomery Oracle and Native Field Benchmarks (D3, D5)

This module contains:

1. **`CompPoly8`**: A faithful runtime port of the zero-import 8-limb (32-bit limbs in `UInt64`)
   CIOS Montgomery arithmetic for the Pasta fields from `Verified-zkEVM/CompPoly`
   (`CompPoly/Fields/Montgomery/Native64x8Defs.lean`, `Native64x8Field.lean`, and
   `CompPoly/Fields/Pasta/Fast.lean`, Apache 2.0, author Gregor Mitscha-Baude).
2. **`runOracleTests`**: Differential oracle tests comparing our 4-limb `PallasFp` / `VestaFp`
   against BOTH `CompPoly8.{PallasFp, VestaFp}` and the reference `Fp Pasta.{p, q}` across
   boundary edge cases, 128 random 256-bit pairs (`add`, `sub`, `neg`, `mul`, `inv`, `toNat`),
   and Neptune Poseidon `T3` / `T5` digests.
3. **`main`**: Warmed-up native compiled benchmarks comparing `PallasFp` (4-limb `UInt64` +
   `mulHi`), `CompPoly8.PallasFp` (8-limb pure Lean), and `Fp Pasta.p` (`Nat` reference).
-/

public section

/-! ## Faithful port of Verified-zkEVM/CompPoly 8-limb Montgomery arithmetic (Apache 2.0) -/

namespace CompPoly8

open Lurk

/-! ### Word helpers (verbatim from CompPoly `Native64x8Defs.lean`) -/

/-- Mask selecting the low 32 bits of a `UInt64`. -/
@[inline] def mask : UInt64 := 0xffffffff

/-- Low limb of add-with-carry: `(x + y + c) mod 2^32`. -/
@[inline] def adcLo (x y c : UInt64) : UInt64 := (x + y + c) &&& mask

/-- Carry-out of add-with-carry: `(x + y + c) / 2^32`. -/
@[inline] def adcCo (x y c : UInt64) : UInt64 := (x + y + c) >>> 32

/-- Low limb of subtract-with-borrow: `(x - y - b) mod 2^32`. -/
@[inline] def sbbLo (x y b : UInt64) : UInt64 := (x - y - b) &&& mask

/-- Borrow-out of subtract-with-borrow, read off the sign bit of the 64-bit difference. -/
@[inline] def sbbBo (x y b : UInt64) : UInt64 := (x - y - b) >>> 63

/-- Low limb of multiply-accumulate: `(t + x * y + c) mod 2^32`. -/
@[inline] def macLo (t x y c : UInt64) : UInt64 := (t + x * y + c) &&& mask

/-- High word of multiply-accumulate: `(t + x * y + c) / 2^32`. -/
@[inline] def macHi (t x y c : UInt64) : UInt64 := (t + x * y + c) >>> 32

/-- The Montgomery multiplier of a limb: `(s * negInv) mod 2^32`. -/
@[inline] def montM (s negInv : UInt64) : UInt64 := ((s &&& mask) * negInv) &&& mask

/-! ### Eight-limb values -/

/-- A 256-bit value as eight little-endian 32-bit limbs, each stored in a `UInt64`. -/
structure Limbs8 where
  l0 : UInt64
  l1 : UInt64
  l2 : UInt64
  l3 : UInt64
  l4 : UInt64
  l5 : UInt64
  l6 : UInt64
  l7 : UInt64
  deriving DecidableEq, Repr, Inhabited

namespace Limbs8

def zero : Limbs8 := ⟨0, 0, 0, 0, 0, 0, 0, 0⟩
def one : Limbs8 := ⟨1, 0, 0, 0, 0, 0, 0, 0⟩

@[inline] def ofNat (n : Nat) : Limbs8 :=
  ⟨UInt64.ofNat (n &&& 0xffffffff), UInt64.ofNat (n >>> 32 &&& 0xffffffff),
    UInt64.ofNat (n >>> 64 &&& 0xffffffff), UInt64.ofNat (n >>> 96 &&& 0xffffffff),
    UInt64.ofNat (n >>> 128 &&& 0xffffffff), UInt64.ofNat (n >>> 160 &&& 0xffffffff),
    UInt64.ofNat (n >>> 192 &&& 0xffffffff), UInt64.ofNat (n >>> 224 &&& 0xffffffff)⟩

def toNat (x : Limbs8) : Nat :=
  x.l0.toNat + 2 ^ 32 * x.l1.toNat + 2 ^ 64 * x.l2.toNat + 2 ^ 96 * x.l3.toNat +
  2 ^ 128 * x.l4.toNat + 2 ^ 160 * x.l5.toNat + 2 ^ 192 * x.l6.toNat + 2 ^ 224 * x.l7.toNat

end Limbs8

/-! ### Limbwise addition, subtraction, and modular ops -/

@[inline] def addLimbs (a b : Limbs8) : Limbs8 :=
  let c0 := adcCo a.l0 b.l0 0
  let c1 := adcCo a.l1 b.l1 c0
  let c2 := adcCo a.l2 b.l2 c1
  let c3 := adcCo a.l3 b.l3 c2
  let c4 := adcCo a.l4 b.l4 c3
  let c5 := adcCo a.l5 b.l5 c4
  let c6 := adcCo a.l6 b.l6 c5
  ⟨adcLo a.l0 b.l0 0, adcLo a.l1 b.l1 c0, adcLo a.l2 b.l2 c1, adcLo a.l3 b.l3 c2,
   adcLo a.l4 b.l4 c3, adcLo a.l5 b.l5 c4, adcLo a.l6 b.l6 c5, adcLo a.l7 b.l7 c6⟩

@[inline] def addCarry (a b : Limbs8) : UInt64 :=
  let c0 := adcCo a.l0 b.l0 0
  let c1 := adcCo a.l1 b.l1 c0
  let c2 := adcCo a.l2 b.l2 c1
  let c3 := adcCo a.l3 b.l3 c2
  let c4 := adcCo a.l4 b.l4 c3
  let c5 := adcCo a.l5 b.l5 c4
  let c6 := adcCo a.l6 b.l6 c5
  adcCo a.l7 b.l7 c6

@[inline] def subLimbs (a b : Limbs8) : Limbs8 :=
  let b0 := sbbBo a.l0 b.l0 0
  let b1 := sbbBo a.l1 b.l1 b0
  let b2 := sbbBo a.l2 b.l2 b1
  let b3 := sbbBo a.l3 b.l3 b2
  let b4 := sbbBo a.l4 b.l4 b3
  let b5 := sbbBo a.l5 b.l5 b4
  let b6 := sbbBo a.l6 b.l6 b5
  ⟨sbbLo a.l0 b.l0 0, sbbLo a.l1 b.l1 b0, sbbLo a.l2 b.l2 b1, sbbLo a.l3 b.l3 b2,
   sbbLo a.l4 b.l4 b3, sbbLo a.l5 b.l5 b4, sbbLo a.l6 b.l6 b5, sbbLo a.l7 b.l7 b6⟩

@[inline] def subBorrow (a b : Limbs8) : UInt64 :=
  let b0 := sbbBo a.l0 b.l0 0
  let b1 := sbbBo a.l1 b.l1 b0
  let b2 := sbbBo a.l2 b.l2 b1
  let b3 := sbbBo a.l3 b.l3 b2
  let b4 := sbbBo a.l4 b.l4 b3
  let b5 := sbbBo a.l5 b.l5 b4
  let b6 := sbbBo a.l6 b.l6 b5
  sbbBo a.l7 b.l7 b6

@[inline] def condSub (q t : Limbs8) : Limbs8 :=
  if subBorrow t q == 0 then subLimbs t q else t

@[inline] def add (q a b : Limbs8) : Limbs8 :=
  let s := addLimbs a b
  if addCarry a b != 0 then subLimbs s q else condSub q s

@[inline] def sub (q a b : Limbs8) : Limbs8 :=
  let d := subLimbs a b
  if subBorrow a b == 0 then d else addLimbs d q

@[inline] def neg (q a : Limbs8) : Limbs8 := sub q Limbs8.zero a

/-! ### CIOS multiplication -/

structure State9 where
  t0 : UInt64
  t1 : UInt64
  t2 : UInt64
  t3 : UInt64
  t4 : UInt64
  t5 : UInt64
  t6 : UInt64
  t7 : UInt64
  t8 : UInt64
  deriving DecidableEq, Repr, Inhabited

namespace State9

@[inline] def zero : State9 := ⟨0, 0, 0, 0, 0, 0, 0, 0, 0⟩
@[inline] def toLimbs8 (t : State9) : Limbs8 := ⟨t.t0, t.t1, t.t2, t.t3, t.t4, t.t5, t.t6, t.t7⟩

end State9

@[inline] def mulAccum (a : Limbs8) (bi : UInt64) (t : State9) : State9 :=
  let k0 := macHi t.t0 a.l0 bi 0
  let k1 := macHi t.t1 a.l1 bi k0
  let k2 := macHi t.t2 a.l2 bi k1
  let k3 := macHi t.t3 a.l3 bi k2
  let k4 := macHi t.t4 a.l4 bi k3
  let k5 := macHi t.t5 a.l5 bi k4
  let k6 := macHi t.t6 a.l6 bi k5
  let k7 := macHi t.t7 a.l7 bi k6
  ⟨macLo t.t0 a.l0 bi 0, macLo t.t1 a.l1 bi k0, macLo t.t2 a.l2 bi k1,
    macLo t.t3 a.l3 bi k2, macLo t.t4 a.l4 bi k3, macLo t.t5 a.l5 bi k4,
    macLo t.t6 a.l6 bi k5, macLo t.t7 a.l7 bi k6, t.t8 + k7⟩

@[inline] def mulReduce (q : Limbs8) (negInv : UInt64) (s : State9) : State9 :=
  let m := montM s.t0 negInv
  let u0 := macHi s.t0 m q.l0 0
  let u1 := macHi s.t1 m q.l1 u0
  let u2 := macHi s.t2 m q.l2 u1
  let u3 := macHi s.t3 m q.l3 u2
  let u4 := macHi s.t4 m q.l4 u3
  let u5 := macHi s.t5 m q.l5 u4
  let u6 := macHi s.t6 m q.l6 u5
  let u7 := macHi s.t7 m q.l7 u6
  ⟨macLo s.t1 m q.l1 u0, macLo s.t2 m q.l2 u1, macLo s.t3 m q.l3 u2,
    macLo s.t4 m q.l4 u3, macLo s.t5 m q.l5 u4, macLo s.t6 m q.l6 u5,
    macLo s.t7 m q.l7 u6, adcLo s.t8 u7 0, adcCo s.t8 u7 0⟩

@[inline] def mulRound (q : Limbs8) (negInv : UInt64) (a : Limbs8) (bi : UInt64)
    (t : State9) : State9 :=
  mulReduce q negInv (mulAccum a bi t)

@[inline] def condSubWide (q : Limbs8) (t : State9) : Limbs8 :=
  let r := t.toLimbs8
  if t.t8 != 0 then subLimbs r q else condSub q r

@[inline] def mul (q : Limbs8) (negInv : UInt64) (a b : Limbs8) : Limbs8 :=
  let t := mulRound q negInv a b.l0 State9.zero
  let t := mulRound q negInv a b.l1 t
  let t := mulRound q negInv a b.l2 t
  let t := mulRound q negInv a b.l3 t
  let t := mulRound q negInv a b.l4 t
  let t := mulRound q negInv a b.l5 t
  let t := mulRound q negInv a b.l6 t
  let t := mulRound q negInv a b.l7 t
  condSubWide q t

@[inline] def square (q : Limbs8) (negInv : UInt64) (a : Limbs8) : Limbs8 :=
  mul q negInv a a

/-- Montgomery reduction (`x * 2^(-256) mod q`), matching CompPoly `FastField.toLimbs8`. -/
@[inline] def reduce (q : Limbs8) (negInv : UInt64) (x : Limbs8) : Limbs8 :=
  mul q negInv x Limbs8.one

/-- Tail-recursive binary exponentiation in Montgomery form. -/
def powAux (q : Limbs8) (negInv : UInt64) (acc base : Limbs8) (exp : Nat) : Limbs8 :=
  if exp = 0 then acc
  else
    let acc' := if exp % 2 = 1 then mul q negInv acc base else acc
    let base' := mul q negInv base base
    powAux q negInv acc' base' (exp / 2)
termination_by exp
decreasing_by omega

def pow (q : Limbs8) (negInv : UInt64) (oneMont base : Limbs8) (exp : Nat) : Limbs8 :=
  powAux q negInv oneMont base exp

/-! ### Pasta constants (from CompPoly `CompPoly/Fields/Pasta/Fast.lean`) -/

def pModulusLimbs : Limbs8 :=
  ⟨0x1, 0x992d30ed, 0x94cf91b, 0x224698fc, 0x0, 0x0, 0x0, 0x40000000⟩

def pRMod : Limbs8 :=
  ⟨0xfffffffd, 0x34786d38, 0xe41914ad, 0x992c350b, 0xffffffff, 0xffffffff, 0xffffffff, 0x3fffffff⟩

def pR2Mod : Limbs8 :=
  ⟨0xf, 0x8c78ecb3, 0x8b0de0e7, 0xd7d30dbd, 0xc3c95d18, 0x7797a99b, 0x7b9cb714, 0x96d41af⟩

def pNegInv : UInt64 := 0xffffffff

def qModulusLimbs : Limbs8 :=
  ⟨0x1, 0x8c46eb21, 0x994a8dd, 0x224698fc, 0x0, 0x0, 0x0, 0x40000000⟩

def qRMod : Limbs8 :=
  ⟨0xfffffffd, 0x5b2b3e9c, 0xe3420567, 0x992c350b, 0xffffffff, 0xffffffff, 0xffffffff, 0x3fffffff⟩

def qR2Mod : Limbs8 :=
  ⟨0xf, 0xfc9678ff, 0x891a16e3, 0x67bb433d, 0x4ccf590, 0x7fae2310, 0x7ccfdaa9, 0x96d41af⟩

def qNegInv : UInt64 := 0xffffffff

/-! ### `CompPoly8.PallasFp` (`Pasta.p`) -/

structure PallasFp where
  val : Limbs8
  deriving DecidableEq, Repr, Inhabited

namespace PallasFp

@[inline] def zero : PallasFp := ⟨Limbs8.zero⟩
@[inline] def one : PallasFp := ⟨pRMod⟩
@[inline] def ofNat (n : Nat) : PallasFp :=
  ⟨CompPoly8.mul pModulusLimbs pNegInv (Limbs8.ofNat (n % Pasta.p)) pR2Mod⟩
@[inline] def toNat (x : PallasFp) : Nat :=
  (CompPoly8.reduce pModulusLimbs pNegInv x.val).toNat
@[inline] def add (a b : PallasFp) : PallasFp := ⟨CompPoly8.add pModulusLimbs a.val b.val⟩
@[inline] def sub (a b : PallasFp) : PallasFp := ⟨CompPoly8.sub pModulusLimbs a.val b.val⟩
@[inline] def neg (a : PallasFp) : PallasFp := ⟨CompPoly8.neg pModulusLimbs a.val⟩
@[inline] def mul (a b : PallasFp) : PallasFp := ⟨CompPoly8.mul pModulusLimbs pNegInv a.val b.val⟩
@[inline] def sqr (a : PallasFp) : PallasFp := ⟨CompPoly8.square pModulusLimbs pNegInv a.val⟩
def pow (a : PallasFp) (e : Nat) : PallasFp :=
  ⟨CompPoly8.pow pModulusLimbs pNegInv pRMod a.val e⟩
def inv (a : PallasFp) : PallasFp := pow a (Pasta.p - 2)

instance : PrimeField PallasFp where
  zero := zero
  one := one
  add := add
  sub := sub
  neg := neg
  mul := mul
  inv := inv
  natCast := ofNat
  modulus := Pasta.p
  toNat := toNat
  decEq := inferInstance

end PallasFp

/-! ### `CompPoly8.VestaFp` (`Pasta.q`) -/

structure VestaFp where
  val : Limbs8
  deriving DecidableEq, Repr, Inhabited

namespace VestaFp

@[inline] def zero : VestaFp := ⟨Limbs8.zero⟩
@[inline] def one : VestaFp := ⟨qRMod⟩
@[inline] def ofNat (n : Nat) : VestaFp :=
  ⟨CompPoly8.mul qModulusLimbs qNegInv (Limbs8.ofNat (n % Pasta.q)) qR2Mod⟩
@[inline] def toNat (x : VestaFp) : Nat :=
  (CompPoly8.reduce qModulusLimbs qNegInv x.val).toNat
@[inline] def add (a b : VestaFp) : VestaFp := ⟨CompPoly8.add qModulusLimbs a.val b.val⟩
@[inline] def sub (a b : VestaFp) : VestaFp := ⟨CompPoly8.sub qModulusLimbs a.val b.val⟩
@[inline] def neg (a : VestaFp) : VestaFp := ⟨CompPoly8.neg qModulusLimbs a.val⟩
@[inline] def mul (a b : VestaFp) : VestaFp := ⟨CompPoly8.mul qModulusLimbs qNegInv a.val b.val⟩
@[inline] def sqr (a : VestaFp) : VestaFp := ⟨CompPoly8.square qModulusLimbs qNegInv a.val⟩
def pow (a : VestaFp) (e : Nat) : VestaFp :=
  ⟨CompPoly8.pow qModulusLimbs qNegInv qRMod a.val e⟩
def inv (a : VestaFp) : VestaFp := pow a (Pasta.q - 2)

instance : PrimeField VestaFp where
  zero := zero
  one := one
  add := add
  sub := sub
  neg := neg
  mul := mul
  inv := inv
  natCast := ofNat
  modulus := Pasta.q
  toNat := toNat
  decEq := inferInstance

end VestaFp

end CompPoly8

/-! ## Differential Oracle Tests and Benchmarks -/

namespace Tests.FieldBench

open Lurk

private def expect (failed : IO.Ref Nat) (name : String) (ok : Bool) : IO Unit := do
  if ok then
    IO.println s!"ok    {name}"
  else
    failed.modify (· + 1)
    IO.println s!"FAIL  {name}"

private def splitmix64 (state : UInt64) : UInt64 × UInt64 :=
  let s := state + 0x9e3779b97f4a7c15
  let z := (s ^^^ (s >>> 30)) * 0xbf58476d1ce4e5b9
  let z := (z ^^^ (z >>> 27)) * 0x94d049bb133111eb
  (s, z ^^^ (z >>> 31))

private def nextNat256 (state : UInt64) : UInt64 × Nat :=
  let (s1, w0) := splitmix64 state
  let (s2, w1) := splitmix64 s1
  let (s3, w2) := splitmix64 s2
  let (s4, w3) := splitmix64 s3
  let n := w0.toNat + (w1.toNat <<< 64) + (w2.toNat <<< 128) + (w3.toNat <<< 192)
  (s4, n)

private def edgeCases (m : Nat) : List Nat :=
  [ 0, 1, 2, 3,
    m - 1, m - 2, m, m + 1, 2 * m - 1,
    (1 <<< 32) - 1, 1 <<< 32,
    (1 <<< 64) - 1, 1 <<< 64,
    (1 <<< 128) - 1, 1 <<< 128,
    (1 <<< 192) - 1, 1 <<< 192,
    (1 <<< 254) - 1, 1 <<< 254,
    (1 <<< 255) - 1, 1 <<< 255,
    (1 <<< 256) - 1, 1 <<< 256 ]

private def checkPallas3Way (a b : Nat) (checkInv : Bool) : Bool :=
  let f4a : PallasFp := PallasFp.ofNat a
  let f4b : PallasFp := PallasFp.ofNat b
  let c8a : CompPoly8.PallasFp := CompPoly8.PallasFp.ofNat a
  let c8b : CompPoly8.PallasFp := CompPoly8.PallasFp.ofNat b
  let ra : Fp Pasta.p := Fp.ofNat Pasta.p a
  let rb : Fp Pasta.p := Fp.ofNat Pasta.p b
  let okToNat := f4a.toNat == c8a.toNat && f4a.toNat == ra.val &&
                 f4b.toNat == c8b.toNat && f4b.toNat == rb.val
  let okAdd := (f4a + f4b).toNat == (c8a + c8b).toNat && (f4a + f4b).toNat == (ra + rb).val
  let okSub := (f4a - f4b).toNat == (c8a - c8b).toNat && (f4a - f4b).toNat == (ra - rb).val
  let okNeg := (-f4a).toNat == (-c8a).toNat && (-f4a).toNat == (-ra).val
  let okMul := (f4a * f4b).toNat == (c8a * c8b).toNat && (f4a * f4b).toNat == (ra * rb).val
  let okInv :=
    if checkInv then
      let i4 := f4a⁻¹
      let i8 := c8a⁻¹
      let ir := ra⁻¹
      i4.toNat == i8.toNat && i4.toNat == ir.val
    else true
  okToNat && okAdd && okSub && okNeg && okMul && okInv

private def checkVesta3Way (a b : Nat) (checkInv : Bool) : Bool :=
  let f4a : VestaFp := VestaFp.ofNat a
  let f4b : VestaFp := VestaFp.ofNat b
  let c8a : CompPoly8.VestaFp := CompPoly8.VestaFp.ofNat a
  let c8b : CompPoly8.VestaFp := CompPoly8.VestaFp.ofNat b
  let ra : Fp Pasta.q := Fp.ofNat Pasta.q a
  let rb : Fp Pasta.q := Fp.ofNat Pasta.q b
  let okToNat := f4a.toNat == c8a.toNat && f4a.toNat == ra.val &&
                 f4b.toNat == c8b.toNat && f4b.toNat == rb.val
  let okAdd := (f4a + f4b).toNat == (c8a + c8b).toNat && (f4a + f4b).toNat == (ra + rb).val
  let okSub := (f4a - f4b).toNat == (c8a - c8b).toNat && (f4a - f4b).toNat == (ra - rb).val
  let okNeg := (-f4a).toNat == (-c8a).toNat && (-f4a).toNat == (-ra).val
  let okMul := (f4a * f4b).toNat == (c8a * c8b).toNat && (f4a * f4b).toNat == (ra * rb).val
  let okInv :=
    if checkInv then
      let i4 := f4a⁻¹
      let i8 := c8a⁻¹
      let ir := ra⁻¹
      i4.toNat == i8.toNat && i4.toNat == ir.val
    else true
  okToNat && okAdd && okSub && okNeg && okMul && okInv

/-- Differential oracle test suite comparing 4-limb `PallasFp`/`VestaFp` against BOTH
`CompPoly8.{PallasFp, VestaFp}` and `Fp Pasta.{p, q}`. Returns the failure count. -/
def runOracleTests : IO Nat := do
  let failed ← IO.mkRef 0
  let expect := expect failed

  -- 1. Edge-case matrices (all pairs + inverses on every edge value)
  let pEdges := edgeCases Pasta.p
  let mut pEdgeOk := true
  for a in pEdges do
    if !checkPallas3Way a a true then
      pEdgeOk := false
    for b in pEdges do
      if !checkPallas3Way a b false then
        pEdgeOk := false
  expect s!"Pallas 3-way oracle: {pEdges.length}×{pEdges.length} edge cases + inverses" pEdgeOk

  let qEdges := edgeCases Pasta.q
  let mut qEdgeOk := true
  for a in qEdges do
    if !checkVesta3Way a a true then
      qEdgeOk := false
    for b in qEdges do
      if !checkVesta3Way a b false then
        qEdgeOk := false
  expect s!"Vesta  3-way oracle: {qEdges.length}×{qEdges.length} edge cases + inverses" qEdgeOk

  -- 2. 128 random 256-bit pairs (all ops including inv)
  let numRand := 128
  let mut st : UInt64 := 0x436f6d70506f6c79
  let mut pRandOk := true
  let mut qRandOk := true
  for _ in [:numRand] do
    let (st1, a) := nextNat256 st
    let (st2, b) := nextNat256 st1
    st := st2
    if !checkPallas3Way a b true then
      pRandOk := false
    if !checkVesta3Way a b true then
      qRandOk := false
  expect s!"Pallas 3-way oracle: {numRand} random 256-bit pairs (add/sub/neg/mul/inv/toNat)" pRandOk
  expect s!"Vesta  3-way oracle: {numRand} random 256-bit pairs (add/sub/neg/mul/inv/toNat)" qRandOk

  -- 3. Neptune Poseidon T3 and T5 digests (3-way agreement on both Pallas and Vesta)
  let p4T3 : PoseidonParams PallasFp 3 := PoseidonParams.mkNeptuneParams 3 4 55
  let p8T3 : PoseidonParams CompPoly8.PallasFp 3 := PoseidonParams.mkNeptuneParams 3 4 55
  let prT3 : PoseidonParams (Fp Pasta.p) 3 := PoseidonParams.mkNeptuneParams 3 4 55

  let p4T5 : PoseidonParams PallasFp 5 := PoseidonParams.mkNeptuneParams 5 4 56
  let p8T5 : PoseidonParams CompPoly8.PallasFp 5 := PoseidonParams.mkNeptuneParams 5 4 56
  let prT5 : PoseidonParams (Fp Pasta.p) 5 := PoseidonParams.mkNeptuneParams 5 4 56

  let q4T3 : PoseidonParams VestaFp 3 := PoseidonParams.mkNeptuneParams 3 4 55
  let q8T3 : PoseidonParams CompPoly8.VestaFp 3 := PoseidonParams.mkNeptuneParams 3 4 55
  let qrT3 : PoseidonParams (Fp Pasta.q) 3 := PoseidonParams.mkNeptuneParams 3 4 55

  let q4T5 : PoseidonParams VestaFp 5 := PoseidonParams.mkNeptuneParams 5 4 56
  let q8T5 : PoseidonParams CompPoly8.VestaFp 5 := PoseidonParams.mkNeptuneParams 5 4 56
  let qrT5 : PoseidonParams (Fp Pasta.q) 5 := PoseidonParams.mkNeptuneParams 5 4 56

  let okPallasT3 :=
    (poseidonHash2 p4T3 0 1).toNat == (poseidonHash2 p8T3 0 1).toNat &&
    (poseidonHash2 p4T3 0 1).toNat == (poseidonHash2 prT3 0 1).val &&
    (poseidonHash2 p4T3 (42 : Nat) (99 : Nat)).toNat == (poseidonHash2 p8T3 (42 : Nat) (99 : Nat)).toNat &&
    (poseidonHash2 p4T3 (42 : Nat) (99 : Nat)).toNat == (poseidonHash2 prT3 (42 : Nat) (99 : Nat)).val
  expect "Neptune Poseidon T3 over Pallas (Pasta.p): 4-limb == CompPoly8 == Fp" okPallasT3

  let okPallasT5 :=
    (poseidonHash4 p4T5 0 1 (2 : Nat) (3 : Nat)).toNat == (poseidonHash4 p8T5 0 1 (2 : Nat) (3 : Nat)).toNat &&
    (poseidonHash4 p4T5 0 1 (2 : Nat) (3 : Nat)).toNat == (poseidonHash4 prT5 0 1 (2 : Nat) (3 : Nat)).val &&
    (poseidonHash4 p4T5 1 (17 : Nat) (2 : Nat) (200 : Nat)).toNat == (poseidonHash4 p8T5 1 (17 : Nat) (2 : Nat) (200 : Nat)).toNat &&
    (poseidonHash4 p4T5 1 (17 : Nat) (2 : Nat) (200 : Nat)).toNat == (poseidonHash4 prT5 1 (17 : Nat) (2 : Nat) (200 : Nat)).val
  expect "Neptune Poseidon T5 over Pallas (Pasta.p): 4-limb == CompPoly8 == Fp" okPallasT5

  let okVestaT3 :=
    (poseidonHash2 q4T3 0 1).toNat == (poseidonHash2 q8T3 0 1).toNat &&
    (poseidonHash2 q4T3 0 1).toNat == (poseidonHash2 qrT3 0 1).val &&
    (poseidonHash2 q4T3 (42 : Nat) (99 : Nat)).toNat == (poseidonHash2 q8T3 (42 : Nat) (99 : Nat)).toNat &&
    (poseidonHash2 q4T3 (42 : Nat) (99 : Nat)).toNat == (poseidonHash2 qrT3 (42 : Nat) (99 : Nat)).val
  expect "Neptune Poseidon T3 over Vesta  (Pasta.q): 4-limb == CompPoly8 == Fp" okVestaT3

  let okVestaT5 :=
    (poseidonHash4 q4T5 0 1 (2 : Nat) (3 : Nat)).toNat == (poseidonHash4 q8T5 0 1 (2 : Nat) (3 : Nat)).toNat &&
    (poseidonHash4 q4T5 0 1 (2 : Nat) (3 : Nat)).toNat == (poseidonHash4 qrT5 0 1 (2 : Nat) (3 : Nat)).val &&
    (poseidonHash4 q4T5 1 (17 : Nat) (2 : Nat) (200 : Nat)).toNat == (poseidonHash4 q8T5 1 (17 : Nat) (2 : Nat) (200 : Nat)).toNat &&
    (poseidonHash4 q4T5 1 (17 : Nat) (2 : Nat) (200 : Nat)).toNat == (poseidonHash4 qrT5 1 (17 : Nat) (2 : Nat) (200 : Nat)).val
  expect "Neptune Poseidon T5 over Vesta  (Pasta.q): 4-limb == CompPoly8 == Fp" okVestaT5

  failed.get

/-! ### Benchmark loops (monomorphic per field implementation to avoid dictionary overhead) -/

@[noinline] private def benchAdd4 (n : Nat) (a b : PallasFp) : PallasFp :=
  let rec go (i : Nat) (acc : PallasFp) : PallasFp :=
    match i with
    | 0 => acc
    | k + 1 => go k (PallasFp.add acc b)
  go n a

@[noinline] private def benchSub4 (n : Nat) (a b : PallasFp) : PallasFp :=
  let rec go (i : Nat) (acc : PallasFp) : PallasFp :=
    match i with
    | 0 => acc
    | k + 1 => go k (PallasFp.sub acc b)
  go n a

@[noinline] private def benchMul4 (n : Nat) (a b : PallasFp) : PallasFp :=
  let rec go (i : Nat) (acc : PallasFp) : PallasFp :=
    match i with
    | 0 => acc
    | k + 1 => go k (PallasFp.mul acc b)
  go n a

@[noinline] private def benchSqr4 (n : Nat) (a : PallasFp) : PallasFp :=
  let rec go (i : Nat) (acc : PallasFp) : PallasFp :=
    match i with
    | 0 => acc
    | k + 1 => go k (PallasFp.mul acc acc)
  go n a

@[noinline] private def benchInv4 (n : Nat) (a step : PallasFp) : PallasFp :=
  let rec go (i : Nat) (acc : PallasFp) : PallasFp :=
    match i with
    | 0 => acc
    | k + 1 => go k (PallasFp.add (PallasFp.inv acc) step)
  go n a

@[noinline] private def benchAdd8 (n : Nat) (a b : CompPoly8.PallasFp) : CompPoly8.PallasFp :=
  let rec go (i : Nat) (acc : CompPoly8.PallasFp) : CompPoly8.PallasFp :=
    match i with
    | 0 => acc
    | k + 1 => go k (CompPoly8.PallasFp.add acc b)
  go n a

@[noinline] private def benchSub8 (n : Nat) (a b : CompPoly8.PallasFp) : CompPoly8.PallasFp :=
  let rec go (i : Nat) (acc : CompPoly8.PallasFp) : CompPoly8.PallasFp :=
    match i with
    | 0 => acc
    | k + 1 => go k (CompPoly8.PallasFp.sub acc b)
  go n a

@[noinline] private def benchMul8 (n : Nat) (a b : CompPoly8.PallasFp) : CompPoly8.PallasFp :=
  let rec go (i : Nat) (acc : CompPoly8.PallasFp) : CompPoly8.PallasFp :=
    match i with
    | 0 => acc
    | k + 1 => go k (CompPoly8.PallasFp.mul acc b)
  go n a

@[noinline] private def benchSqr8 (n : Nat) (a : CompPoly8.PallasFp) : CompPoly8.PallasFp :=
  let rec go (i : Nat) (acc : CompPoly8.PallasFp) : CompPoly8.PallasFp :=
    match i with
    | 0 => acc
    | k + 1 => go k (CompPoly8.PallasFp.sqr acc)
  go n a

@[noinline] private def benchInv8 (n : Nat) (a step : CompPoly8.PallasFp) : CompPoly8.PallasFp :=
  let rec go (i : Nat) (acc : CompPoly8.PallasFp) : CompPoly8.PallasFp :=
    match i with
    | 0 => acc
    | k + 1 => go k (CompPoly8.PallasFp.add (CompPoly8.PallasFp.inv acc) step)
  go n a

@[noinline] private def benchAddRef (n : Nat) (a b : Fp Pasta.p) : Fp Pasta.p :=
  let rec go (i : Nat) (acc : Fp Pasta.p) : Fp Pasta.p :=
    match i with
    | 0 => acc
    | k + 1 => go k (Fp.add acc b)
  go n a

@[noinline] private def benchSubRef (n : Nat) (a b : Fp Pasta.p) : Fp Pasta.p :=
  let rec go (i : Nat) (acc : Fp Pasta.p) : Fp Pasta.p :=
    match i with
    | 0 => acc
    | k + 1 => go k (Fp.sub acc b)
  go n a

@[noinline] private def benchMulRef (n : Nat) (a b : Fp Pasta.p) : Fp Pasta.p :=
  let rec go (i : Nat) (acc : Fp Pasta.p) : Fp Pasta.p :=
    match i with
    | 0 => acc
    | k + 1 => go k (Fp.mul acc b)
  go n a

@[noinline] private def benchSqrRef (n : Nat) (a : Fp Pasta.p) : Fp Pasta.p :=
  let rec go (i : Nat) (acc : Fp Pasta.p) : Fp Pasta.p :=
    match i with
    | 0 => acc
    | k + 1 => go k (Fp.mul acc acc)
  go n a

@[noinline] private def benchInvRef (n : Nat) (a step : Fp Pasta.p) : Fp Pasta.p :=
  let rec go (i : Nat) (acc : Fp Pasta.p) : Fp Pasta.p :=
    match i with
    | 0 => acc
    | k + 1 => go k (Fp.add (Fp.inv acc) step)
  go n a

@[noinline] private def benchPoseidon {F : Type} [PrimeField F] {t : Nat}
    (n : Nat) (params : PoseidonParams F t) (init : Vector F t) : Vector F t :=
  let rec go (i : Nat) (st : Vector F t) : Vector F t :=
    match i with
    | 0 => st
    | k + 1 => go k (poseidonPerm params st)
  go n init

/-! ### Timing and formatting helpers -/

private def fmtFixed1 (num den : Nat) : String :=
  if den == 0 then "∞"
  else
    let tenths := (num * 10 + den / 2) / den
    s!"{tenths / 10}.{tenths % 10}"

private def fmtFixed2 (num den : Nat) : String :=
  if den == 0 then "∞"
  else
    let hundredths := (num * 100 + den / 2) / den
    let frac := hundredths % 100
    let fracStr := if frac < 10 then s!"0{frac}" else s!"{frac}"
    s!"{hundredths / 100}.{fracStr}"

private def timeRun {α : Type} (warmup : Unit → α) (run : Unit → α) : IO (Nat × α) := do
  let _ := warmup ()
  let t0 ← IO.monoNanosNow
  let r := run ()
  let t1 ← IO.monoNanosNow
  pure (t1 - t0, r)

private def printRow (op : String) (unit : String) (scale : Nat) (iters : Nat)
    (ns4 ns8 nsRef : Nat) : IO Unit := do
  let v4 := fmtFixed1 ns4 (iters * scale)
  let v8 := fmtFixed1 ns8 (iters * scale)
  let vr := fmtFixed1 nsRef (iters * scale)
  let r8 := fmtFixed2 ns8 ns4
  let rr := fmtFixed2 nsRef ns4
  IO.println s!"| {op} | {v4} {unit} | {v8} {unit} | {vr} {unit} | {r8}× | {rr}× |"

/-- Run differential oracle tests and native compiled field benchmarks on Pallas (`Pasta.p`). -/
def main : IO Unit := do
  IO.println "=== CompPoly 8-limb Oracle Differential Tests ==="
  let failures ← runOracleTests
  if failures > 0 then
    IO.println s!"ERROR: {failures} oracle test(s) failed!"
    IO.Process.exit 1
  IO.println "All oracle tests passed (0 failures).\n"

  IO.println "=== Native Compiled Field Benchmarks (Pallas, Pasta.p) ==="
  let (st1, aNat) := nextNat256 0x123456789abcdef0
  let (_, bNat) := nextNat256 st1

  let a4 := PallasFp.ofNat aNat
  let b4 := PallasFp.ofNat bNat
  let a8 := CompPoly8.PallasFp.ofNat aNat
  let b8 := CompPoly8.PallasFp.ofNat bNat
  let ar := Fp.ofNat Pasta.p aNat
  let br := Fp.ofNat Pasta.p bNat

  let nArith := 1_000_000
  let wArith := 50_000
  let nInv := 2_000
  let wInv := 100
  let nPerm := 1_000
  let wPerm := 50

  let mut checksum : UInt64 := 0

  IO.println "| Operation | 4-limb `PallasFp` | 8-limb `CompPoly8` | `Nat` `Fp Pasta.p` | 4-limb vs CompPoly8 | 4-limb vs `Nat` Fp |"
  IO.println "| :--- | ---: | ---: | ---: | ---: | ---: |"

  -- add
  let (tAdd4, rAdd4) ← timeRun (fun _ => benchAdd4 wArith a4 b4) (fun _ => benchAdd4 nArith a4 b4)
  let (tAdd8, rAdd8) ← timeRun (fun _ => benchAdd8 wArith a8 b8) (fun _ => benchAdd8 nArith a8 b8)
  let (tAddR, rAddR) ← timeRun (fun _ => benchAddRef wArith ar br) (fun _ => benchAddRef nArith ar br)
  checksum := checksum ^^^ rAdd4.val.l0 ^^^ rAdd8.val.l0 ^^^ UInt64.ofNat rAddR.val
  printRow "add (1M)" "ns/op" 1 nArith tAdd4 tAdd8 tAddR

  -- sub
  let (tSub4, rSub4) ← timeRun (fun _ => benchSub4 wArith a4 b4) (fun _ => benchSub4 nArith a4 b4)
  let (tSub8, rSub8) ← timeRun (fun _ => benchSub8 wArith a8 b8) (fun _ => benchSub8 nArith a8 b8)
  let (tSubR, rSubR) ← timeRun (fun _ => benchSubRef wArith ar br) (fun _ => benchSubRef nArith ar br)
  checksum := checksum ^^^ rSub4.val.l0 ^^^ rSub8.val.l0 ^^^ UInt64.ofNat rSubR.val
  printRow "sub (1M)" "ns/op" 1 nArith tSub4 tSub8 tSubR

  -- mul
  let (tMul4, rMul4) ← timeRun (fun _ => benchMul4 wArith a4 b4) (fun _ => benchMul4 nArith a4 b4)
  let (tMul8, rMul8) ← timeRun (fun _ => benchMul8 wArith a8 b8) (fun _ => benchMul8 nArith a8 b8)
  let (tMulR, rMulR) ← timeRun (fun _ => benchMulRef wArith ar br) (fun _ => benchMulRef nArith ar br)
  checksum := checksum ^^^ rMul4.val.l0 ^^^ rMul8.val.l0 ^^^ UInt64.ofNat rMulR.val
  printRow "mul (1M)" "ns/op" 1 nArith tMul4 tMul8 tMulR

  -- sqr
  let (tSqr4, rSqr4) ← timeRun (fun _ => benchSqr4 wArith a4) (fun _ => benchSqr4 nArith a4)
  let (tSqr8, rSqr8) ← timeRun (fun _ => benchSqr8 wArith a8) (fun _ => benchSqr8 nArith a8)
  let (tSqrR, rSqrR) ← timeRun (fun _ => benchSqrRef wArith ar) (fun _ => benchSqrRef nArith ar)
  checksum := checksum ^^^ rSqr4.val.l0 ^^^ rSqr8.val.l0 ^^^ UInt64.ofNat rSqrR.val
  printRow "sqr (1M)" "ns/op" 1 nArith tSqr4 tSqr8 tSqrR

  -- inv
  let (tInv4, rInv4) ← timeRun (fun _ => benchInv4 wInv a4 b4) (fun _ => benchInv4 nInv a4 b4)
  let (tInv8, rInv8) ← timeRun (fun _ => benchInv8 wInv a8 b8) (fun _ => benchInv8 nInv a8 b8)
  let (tInvR, rInvR) ← timeRun (fun _ => benchInvRef wInv ar br) (fun _ => benchInvRef nInv ar br)
  checksum := checksum ^^^ rInv4.val.l0 ^^^ rInv8.val.l0 ^^^ UInt64.ofNat rInvR.val
  printRow "inv (2k)" "ns/op" 1 nInv tInv4 tInv8 tInvR

  -- Neptune Poseidon t = 3 (RF=8, RP=55)
  let p4T3 : PoseidonParams PallasFp 3 := PoseidonParams.mkNeptuneParams 3 4 55
  let p8T3 : PoseidonParams CompPoly8.PallasFp 3 := PoseidonParams.mkNeptuneParams 3 4 55
  let prT3 : PoseidonParams (Fp Pasta.p) 3 := PoseidonParams.mkNeptuneParams 3 4 55
  let init4T3 : Vector PallasFp 3 := #v[PallasFp.ofNat 3, a4, b4]
  let init8T3 : Vector CompPoly8.PallasFp 3 := #v[CompPoly8.PallasFp.ofNat 3, a8, b8]
  let initRT3 : Vector (Fp Pasta.p) 3 := #v[Fp.ofNat Pasta.p 3, ar, br]

  let (tP3_4, rP3_4) ← timeRun (fun _ => benchPoseidon wPerm p4T3 init4T3) (fun _ => benchPoseidon nPerm p4T3 init4T3)
  let (tP3_8, rP3_8) ← timeRun (fun _ => benchPoseidon wPerm p8T3 init8T3) (fun _ => benchPoseidon nPerm p8T3 init8T3)
  let (tP3_R, rP3_R) ← timeRun (fun _ => benchPoseidon wPerm prT3 initRT3) (fun _ => benchPoseidon nPerm prT3 initRT3)
  checksum := checksum ^^^ rP3_4[1].val.l0 ^^^ rP3_8[1].val.l0 ^^^ UInt64.ofNat rP3_R[1].val
  printRow "Poseidon t=3 (1k)" "µs/perm" 1000 nPerm tP3_4 tP3_8 tP3_R

  -- Neptune Poseidon t = 5 (RF=8, RP=56)
  let p4T5 : PoseidonParams PallasFp 5 := PoseidonParams.mkNeptuneParams 5 4 56
  let p8T5 : PoseidonParams CompPoly8.PallasFp 5 := PoseidonParams.mkNeptuneParams 5 4 56
  let prT5 : PoseidonParams (Fp Pasta.p) 5 := PoseidonParams.mkNeptuneParams 5 4 56
  let init4T5 : Vector PallasFp 5 := #v[PallasFp.ofNat 15, a4, b4, a4 + b4, a4 * b4]
  let init8T5 : Vector CompPoly8.PallasFp 5 := #v[CompPoly8.PallasFp.ofNat 15, a8, b8, a8 + b8, a8 * b8]
  let initRT5 : Vector (Fp Pasta.p) 5 := #v[Fp.ofNat Pasta.p 15, ar, br, ar + br, ar * br]

  let (tP5_4, rP5_4) ← timeRun (fun _ => benchPoseidon wPerm p4T5 init4T5) (fun _ => benchPoseidon nPerm p4T5 init4T5)
  let (tP5_8, rP5_8) ← timeRun (fun _ => benchPoseidon wPerm p8T5 init8T5) (fun _ => benchPoseidon nPerm p8T5 init8T5)
  let (tP5_R, rP5_R) ← timeRun (fun _ => benchPoseidon wPerm prT5 initRT5) (fun _ => benchPoseidon nPerm prT5 initRT5)
  checksum := checksum ^^^ rP5_4[1].val.l0 ^^^ rP5_8[1].val.l0 ^^^ UInt64.ofNat rP5_R[1].val
  printRow "Poseidon t=5 (1k)" "µs/perm" 1000 nPerm tP5_4 tP5_8 tP5_R

  IO.println s!"\nChecksum (anti-DCE): 0x{Nat.toDigits 16 checksum.toNat |> String.ofList}"

end Tests.FieldBench
