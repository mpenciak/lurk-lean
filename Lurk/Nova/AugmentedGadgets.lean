module

public import Lurk.Gadgets.Basic
public import Lurk.Gadgets.Bits
public import Lurk.Gadgets.Curve
public import Lurk.Gadgets.DomainTag
public import Lurk.Gadgets.NonNative
public import Lurk.Gadgets.NovaFold
public import Lurk.Gadgets.Poseidon
public import Lurk.Gadgets.Transcript

/-!
# Reusable Helper Gadgets for Nova Augmented Step Circuits

Provides the verified building blocks shared by Nova's Primary and Secondary augmented IVC step
circuits on the Pallas/Vesta curve cycle (decisions D12, D16, D18, D49, D52):

- **Default running instance**: `defaultCycleRelaxedInstance` and `defaultCycleRelaxedInstanceLin`
  (`commW = 𝒪`, `commE = 𝒪`, `u = 0`, `x = 0`).
- **Conditional assertions** (1 constraint per wire, 0 allocations, via `cond * (a - b) = 0`):
  `condAssertEq`, `condAssertVecEq`, `condAssertLimbsEq`, `condAssertCurvePointEq`,
  `condAssertCycleRelaxedEq`.
- **Unconditional structural equality assertions** (1 constraint per wire, 0 allocations):
  `assertVecEq`, `assertCurvePointEq`, `assertCycleRelaxedEq`.
- **Conditional selectors** (1 constraint and 1 allocation per wire, `a` if `cond = 1`, `b` if
  `cond = 0`): `selectVec`, `selectLimbs`, `selectCycleRelaxedWith` / `selectCycleRelaxed`.
- **250-bit cross-field IVC state hash & limbs bridge** (`novaHashBits = 250`):
  - `IVCStateHashInput stateArity ioArity k` and `IVCHashOut k` (`Shape` instances with
    `@[simp] evalShape_*` lemmas) unifying Primary (`stateArity = stepArity`) and Secondary
    (`stateArity = 0`).
  - Native `ivcStateHashFullWith` / `ivcStateHashFull`, `ivcStateHashWith` / `ivcStateHash`.
  - In-circuit `ivcStateHashFullGadgetWith`, `ivcStateHashGadgetWith`, `ivcStateHashCompact`
    (SAFE pattern-bound Poseidon transcript using `DomainTag.novaIVCStateDomainSep` and
    `DomainTag.novaIVCStateIOPattern`, truncated to `novaHashBits` bits and output as both a native
    field wire and `k` little-endian `w`-bit limbs).
  - `assertNativeMatchesLimbsWith` / `assertNativeMatchesLimbs` (constraining a native wire
    `< 2 ^ hashBits` to equal a `k`-limb non-native integer with zero wraparound ambiguity).

All loops use `Circuit.forVec` / `Circuit.mapVec` and non-trivial child gadgets are parameterized
via `*With` variants (D12) with compile-time `guard` checks (D16).
-/

@[expose] public section

namespace Lurk

/-- Bit-width of truncated cross-field Nova IVC state hashes (`250 < min(log₂ p, log₂ q)`).
Every `250`-bit integer embeds injectively into both Pasta fields (`PallasFp` and `VestaFp`)
without modular wraparound. -/
def novaHashBits : Nat := 250

/-! ## Default Cycle Relaxed R1CS Instance -/

section DefaultInstance

variable {F : Type} [PrimeField F]

/-- The default (identity) running `CycleRelaxedR1CSInstance` for Nova's base case (`i = 0`):
`commW = 𝒪`, `commE = 𝒪`, `u = 0`, and all `arity` public-input `Limbs k` set to `0`. -/
def defaultCycleRelaxedInstance (arity k : Nat) : CycleRelaxedR1CSInstance arity k F where
  commW := CurvePoint.inf
  commE := CurvePoint.inf
  u := 0
  x := Vector.replicate arity ⟨Vector.replicate k 0⟩

/-- Constant circuit-wire form of `defaultCycleRelaxedInstance` (0 constraints, 0 allocations). -/
def defaultCycleRelaxedInstanceLin (arity k : Nat) : CycleRelaxedR1CSInstance arity k (Lin F) where
  commW := CurvePoint.infLin
  commE := CurvePoint.infLin
  u := 0
  x := Vector.replicate arity ⟨Vector.replicate k 0⟩

@[simp] theorem evalShape_defaultCycleRelaxedInstanceLin (arity k : Nat) (env : Env F) :
    evalShape (In := CycleRelaxedR1CSInstance arity k) env
      (defaultCycleRelaxedInstanceLin (F := F) arity k) =
    defaultCycleRelaxedInstance arity k := by
  simp [defaultCycleRelaxedInstanceLin, defaultCycleRelaxedInstance,
    CurvePoint.infLin, CurvePoint.inf]

end DefaultInstance

/-! ## Conditional and Unconditional Structural Equality Assertions -/

section EqualityAssertions

variable {F H : Type} [PrimeField F]

/-- Conditionally constrain `a = b` when `cond ≠ 0` (in particular, when `cond = 1`) via
`cond * (a - b) = 0`. Holds unconditionally when `cond = 0`. 1 constraint, 0 allocations. -/
@[specialize] def condAssertEq (cond a b : Lin F) (label : String := "") : Circuit F H Unit :=
  enforce cond (a - b) 0 label

/-- Conditionally constrain two length-`n` wire vectors to be element-wise equal when `cond ≠ 0`.
`n` constraints, 0 allocations. -/
@[specialize] def condAssertVecEq {n : Nat} (cond : Lin F) (a b : Vector (Lin F) n) : Circuit F H Unit :=
  scope "condAssertVecEq" do
    Circuit.forVec (Vector.ofFn fun i : Fin n => (a[i], b[i])) fun pq =>
      condAssertEq cond pq.1 pq.2 "conditional vector element equality"

/-- Conditionally constrain two `k`-limb non-native integers to be limb-wise equal when `cond ≠ 0`.
`k` constraints, 0 allocations. -/
@[specialize] def condAssertLimbsEq {k : Nat} (cond : Lin F) (a b : Limbs k (Lin F)) : Circuit F H Unit :=
  scope "condAssertLimbsEq" (condAssertVecEq cond a.limbs b.limbs)

/-- Conditionally constrain two curve points to be coordinate-wise equal (`x`, `y`, `isInf`) when
`cond ≠ 0`. 3 constraints, 0 allocations. -/
@[specialize] def condAssertCurvePointEq (cond : Lin F) (p q : CurvePoint (Lin F)) : Circuit F H Unit :=
  scope "condAssertCurvePointEq" do
    condAssertEq cond p.x q.x "conditional point.x equality"
    condAssertEq cond p.y q.y "conditional point.y equality"
    condAssertEq cond p.isInf q.isInf "conditional point.isInf equality"

/-- Conditionally constrain two `CycleRelaxedR1CSInstance`s to be equal field-by-field when
`cond ≠ 0`. `7 + arity * k` constraints, 0 allocations. -/
@[specialize] def condAssertCycleRelaxedEq {arity k : Nat} (cond : Lin F)
    (u1 u2 : CycleRelaxedR1CSInstance arity k (Lin F)) : Circuit F H Unit :=
  scope "condAssertCycleRelaxedEq" do
    condAssertCurvePointEq cond u1.commW u2.commW
    condAssertCurvePointEq cond u1.commE u2.commE
    condAssertEq cond u1.u u2.u "conditional instance.u equality"
    Circuit.forVec (Vector.ofFn fun j : Fin arity => (u1.x[j], u2.x[j])) fun pq =>
      condAssertLimbsEq cond pq.1 pq.2

/-- Constrain two length-`n` wire vectors to be element-wise equal. `n` constraints, 0 allocations. -/
@[specialize] def assertVecEq {n : Nat} (a b : Vector (Lin F) n) : Circuit F H Unit :=
  scope "assertVecEq" do
    Circuit.forVec (Vector.ofFn fun i : Fin n => (a[i], b[i])) fun pq =>
      assertEq pq.1 pq.2 "vector element equality"

/-- Constrain two curve points to be coordinate-wise equal (`x`, `y`, `isInf`).
3 constraints, 0 allocations. -/
@[specialize] def assertCurvePointEq (p q : CurvePoint (Lin F)) : Circuit F H Unit :=
  scope "assertCurvePointEq" do
    assertEq p.x q.x "point.x equality"
    assertEq p.y q.y "point.y equality"
    assertEq p.isInf q.isInf "point.isInf equality"

/-- Constrain two `CycleRelaxedR1CSInstance`s to be equal field-by-field.
`7 + arity * k` constraints, 0 allocations. -/
@[specialize] def assertCycleRelaxedEq {arity k : Nat}
    (u1 u2 : CycleRelaxedR1CSInstance arity k (Lin F)) : Circuit F H Unit :=
  scope "assertCycleRelaxedEq" do
    assertCurvePointEq u1.commW u2.commW
    assertCurvePointEq u1.commE u2.commE
    assertEq u1.u u2.u "instance.u equality"
    Circuit.forVec (Vector.ofFn fun j : Fin arity => (u1.x[j], u2.x[j])) fun pq =>
      assertLimbsEq pq.1 pq.2

end EqualityAssertions

/-! ## Conditional Selectors -/

section Selectors

variable {F H : Type} [PrimeField F]

/-- Conditional selection between two length-`n` wire vectors: `a` when `cond = 1`, `b` when
`cond = 0`. `cond` must already be boolean (`0` or `1`). `n` constraints, `n` allocations. -/
@[specialize] def selectVec {n : Nat} (cond : Lin F) (a b : Vector (Lin F) n) :
    Circuit F H (Vector (Lin F) n) :=
  scope "selectVec" <|
    Circuit.mapVec (Vector.ofFn fun i : Fin n => (a[i], b[i])) fun pq =>
      select cond pq.1 pq.2

/-- Conditional selection between two `k`-limb non-native integers: `a` when `cond = 1`, `b` when
`cond = 0`. `cond` must already be boolean. `k` constraints, `k` allocations. -/
@[specialize] def selectLimbs {k : Nat} (cond : Lin F) (a b : Limbs k (Lin F)) :
    Circuit F H (Limbs k (Lin F)) :=
  scope "selectLimbs" do
    let limbs ← selectVec cond a.limbs b.limbs
    pure ⟨limbs⟩

/-- Conditional selection between two `CycleRelaxedR1CSInstance`s (`a` when `cond = 1`, `b` when
`cond = 0`), parameterized by curve-point and multi-limb selector gadgets (D12).
`cond` must already be boolean. With standard selectors: `7 + arity * k` constraints and
allocations. -/
@[specialize] def selectCycleRelaxedWith {arity k : Nat}
    (selectPt' : Both Single (Both CurvePoint CurvePoint) (Lin F) →
      Circuit F H (CurvePoint (Lin F)))
    (selectLimbs' : Both Single (Both (Limbs k) (Limbs k)) (Lin F) →
      Circuit F H (Limbs k (Lin F)))
    (cond : Lin F) (a b : CycleRelaxedR1CSInstance arity k (Lin F)) :
    Circuit F H (CycleRelaxedR1CSInstance arity k (Lin F)) :=
  scope "selectCycleRelaxed" do
    let commW ← selectPt' (cond, (a.commW, b.commW))
    let commE ← selectPt' (cond, (a.commE, b.commE))
    let u ← select cond a.u b.u
    let x ← Circuit.mapVec (Vector.ofFn fun j : Fin arity => (a.x[j], b.x[j])) fun pq =>
      selectLimbs' (cond, pq)
    pure ⟨commW, commE, u, x⟩

/-- Default conditional selection between two `CycleRelaxedR1CSInstance`s, reusing `selectPointIn`
from `Lurk/Gadgets/Curve.lean` and `selectLimbs`. `7 + arity * k` constraints and allocations. -/
@[specialize] def selectCycleRelaxed {arity k : Nat} (cond : Lin F)
    (a b : CycleRelaxedR1CSInstance arity k (Lin F)) :
    Circuit F H (CycleRelaxedR1CSInstance arity k (Lin F)) :=
  selectCycleRelaxedWith selectPointIn (fun inp => selectLimbs inp.1 inp.2.1 inp.2.2) cond a b

end Selectors

/-! ## 250-bit Cross-Field IVC State Hash and Limbs Bridge -/

/-- Input shape for Nova's IVC state hash: public-parameter digest `ppDigest`, step counter `i`,
initial state `z0`, current state `zi`, running relaxed R1CS instance `U`, and per-step blinding
salt `r` (D62 / AUD-18, matching `microsoft/Nova`'s `(vk, i, z_0, z_i, U, r_i)`).

Unifies both Nova circuits:
- Primary circuit: `stateArity = stepArity`, `ioArity = 2`, `k = 4`.
- Secondary circuit: `stateArity = 0` (`z0 = #v[]`, `zi = #v[]`), `ioArity = 2`, `k = 4`. -/
@[ext]
structure IVCStateHashInput (stateArity ioArity k : Nat) (α : Type) where
  ppDigest : α
  i : α
  z0 : Vector α stateArity
  zi : Vector α stateArity
  U : CycleRelaxedR1CSInstance ioArity k α
  r : α
  deriving DecidableEq, Repr

instance {stateArity ioArity k : Nat} : Shape (IVCStateHashInput stateArity ioArity k) where
  map f inp :=
    ⟨f inp.ppDigest, f inp.i, inp.z0.map f, inp.zi.map f, Shape.map f inp.U, f inp.r⟩

@[simp] theorem evalShape_ivcStateHashInput {F : Type} [PrimeField F]
    {stateArity ioArity k : Nat} (env : Env F)
    (inp : IVCStateHashInput stateArity ioArity k (Lin F)) :
    evalShape (In := IVCStateHashInput stateArity ioArity k) env inp =
      ⟨inp.ppDigest.eval env,
       inp.i.eval env,
       inp.z0.map (Lin.eval env),
       inp.zi.map (Lin.eval env),
       evalShape (In := CycleRelaxedR1CSInstance ioArity k) env inp.U,
       inp.r.eval env⟩ := rfl

/-- Output shape of the truncated cross-field IVC state hash: both the native field element
`hNative` (`< 2 ^ hashBits`) and the exact same integer encoded as `k` little-endian `w`-bit
non-native limbs `hLimbs`. -/
@[ext]
structure IVCHashOut (k : Nat) (α : Type) where
  hNative : α
  hLimbs : Limbs k α
  deriving DecidableEq, Repr

instance {k : Nat} : Shape (IVCHashOut k) where
  map f out := ⟨f out.hNative, Shape.map f out.hLimbs⟩

@[simp] theorem evalShape_ivcHashOut {F : Type} [PrimeField F] {k : Nat} (env : Env F)
    (out : IVCHashOut k (Lin F)) :
    evalShape (In := IVCHashOut k) env out =
      ⟨out.hNative.eval env, evalShape (In := Limbs k) env out.hLimbs⟩ := rfl

/-- Total number of field elements absorbed by the IVC state hash transcript:
`ppDigest` (1) + `i` (1) + `z0` (`stateArity`) + `zi` (`stateArity`) + `U.commW` (3) +
`U.commE` (3) + `U.u` (1) + `limbsVecFlat U.x` (`ioArity * k`) + `r` (1)
= `10 + 2 * stateArity + ioArity * k` (D62 / AUD-18). -/
def ivcStateHashAbsorbCount (stateArity ioArity k : Nat) : Nat :=
  10 + 2 * stateArity + ioArity * k

section NativeIVCHash

variable {F : Type} [PrimeField F]

/-- Absorb an `IVCStateHashInput` (`ppDigest`, `i`, `z0`, `zi`, `U.commW`, `U.commE`, `U.u`,
`limbsVecFlat U.x`, `r`) into a fresh SAFE pattern-bound duplex transcript
(`DomainTag.novaIVCStateIOPattern`, `DomainTag.novaIVCStateDomainSep`) and squeeze the full-field
digest `hFull`. -/
def ivcStateHashFullWith {stateArity ioArity k rate : Nat} (hr : 0 < rate)
    (perm : Vector F (rate + 1) → Vector F (rate + 1))
    (inp : IVCStateHashInput stateArity ioArity k F) : F :=
  let absorbed := ivcStateHashAbsorbCount stateArity ioArity k
  let st0 := Transcript.initPattern (rate := rate)
    (DomainTag.novaIVCStateIOPattern absorbed) DomainTag.novaIVCStateDomainSep
  let st1 := Transcript.absorbFieldWith hr perm st0 inp.ppDigest
  let st2 := Transcript.absorbFieldWith hr perm st1 inp.i
  let st3 := Transcript.absorbFieldsWith hr perm st2 inp.z0.toList
  let st4 := Transcript.absorbFieldsWith hr perm st3 inp.zi.toList
  let st5 := Transcript.absorbPointWith hr perm st4 inp.U.commW
  let st6 := Transcript.absorbPointWith hr perm st5 inp.U.commE
  let st7 := Transcript.absorbFieldWith hr perm st6 inp.U.u
  let st8 := Transcript.absorbFieldsWith hr perm st7 (limbsVecFlat inp.U.x)
  let st9 := Transcript.absorbFieldWith hr perm st8 inp.r
  (Transcript.squeezeFieldWith hr perm st9).1

/-- Concrete Poseidon-backed full-field IVC state hash. -/
def ivcStateHashFull {stateArity ioArity k rate : Nat} (hr : 0 < rate)
    (params : PoseidonParams F (rate + 1))
    (inp : IVCStateHashInput stateArity ioArity k F) : F :=
  ivcStateHashFullWith hr (poseidonPerm params) inp

/-- Native truncated cross-field IVC state hash: squeezes `hFull` via `ivcStateHashFullWith`,
truncates to its low `hashBits` canonical bits (`hTrunc = toNat hFull % 2 ^ hashBits`), and returns
both `hNative = (hTrunc : F)` and `hLimbs = natToLimbs k w hTrunc`. -/
def ivcStateHashWith {stateArity ioArity k rate : Nat} (hr : 0 < rate)
    (perm : Vector F (rate + 1) → Vector F (rate + 1))
    (w hashBits : Nat) (inp : IVCStateHashInput stateArity ioArity k F) : IVCHashOut k F :=
  let hFull := ivcStateHashFullWith hr perm inp
  let hTrunc := PrimeField.toNat hFull % 2 ^ hashBits
  ⟨(hTrunc : F), natToLimbs k w hTrunc⟩

/-- Concrete Poseidon-backed native IVC state hash with Pasta parameters
(`k = 4`, `w = 64`, `hashBits = novaHashBits = 250`). -/
def ivcStateHash {stateArity ioArity rate : Nat} (hr : 0 < rate)
    (params : PoseidonParams F (rate + 1))
    (inp : IVCStateHashInput stateArity ioArity 4 F) : IVCHashOut 4 F :=
  ivcStateHashWith hr (poseidonPerm params) 64 novaHashBits inp

end NativeIVCHash

section IVCHashGadgets

variable {F H : Type} [PrimeField F]

/-- In-circuit full-field IVC state hash: absorbs `ppDigest`, `i`, `z0`, `zi`, `U.commW`, `U.commE`,
`U.u`, `limbsVecFlat U.x`, and blinding salt `r` (D62 / AUD-18) into a SAFE pattern-bound duplex
`Transcript` (`DomainTag.novaIVCStateIOPattern`, `DomainTag.novaIVCStateDomainSep`) parameterized
by `perm'`, and squeezes `hFull`. -/
@[specialize] def ivcStateHashFullGadgetWith {stateArity ioArity k rate : Nat} (hr : 0 < rate)
    (perm' : Vector (Lin F) (rate + 1) → Circuit F H (Vector (Lin F) (rate + 1)))
    (inp : IVCStateHashInput stateArity ioArity k (Lin F)) : Circuit F H (Lin F) :=
  scope "ivcStateHashFull" do
    let absorbed := ivcStateHashAbsorbCount stateArity ioArity k
    let st0 := Transcript.initPatternLin (rate := rate)
      (DomainTag.novaIVCStateIOPattern absorbed) DomainTag.novaIVCStateDomainSep
    let st1 ← Transcript.absorbFieldGadgetWith hr perm' st0 inp.ppDigest
    let st2 ← Transcript.absorbFieldGadgetWith hr perm' st1 inp.i
    let st3 ← Transcript.absorbFieldsGadgetWith hr perm' st2 inp.z0.toList
    let st4 ← Transcript.absorbFieldsGadgetWith hr perm' st3 inp.zi.toList
    let st5 ← Transcript.absorbPointGadgetWith hr perm' st4 inp.U.commW
    let st6 ← Transcript.absorbPointGadgetWith hr perm' st5 inp.U.commE
    let st7 ← Transcript.absorbFieldGadgetWith hr perm' st6 inp.U.u
    let st8 ← Transcript.absorbFieldsGadgetWith hr perm' st7 (limbsVecFlat inp.U.x)
    let st9 ← Transcript.absorbFieldGadgetWith hr perm' st8 inp.r
    let (hFull, _) ← Transcript.squeezeFieldGadgetWith hr perm' st9
    pure hFull

/-- End-to-end truncated cross-field IVC state hash gadget, compositionally parameterized over
`perm'`, `toBitsStrict'`, and `limbsOfBits'` (D12).

Absorbs `inp` via `ivcStateHashFullGadgetWith`, decomposes `hFull` into `fullBits` canonical bits,
truncates to the low `hashBits` bits (`hBits`), materializes `hNative = fromBitsLin hBits` (1
constraint), zero-pads `hBits` to `k * w` bits, and produces `hLimbs ← limbsOfBits' padded`.

Compile-time guards (D16): `hashBits ≤ k * w`, `2 ^ hashBits ≤ PrimeField.modulus F`, and
`2 ^ w ≤ PrimeField.modulus F`. -/
@[specialize] def ivcStateHashGadgetWith {stateArity ioArity k rate : Nat} (hr : 0 < rate)
    (w fullBits hashBits : Nat) (hle : hashBits ≤ fullBits)
    (perm' : Vector (Lin F) (rate + 1) → Circuit F H (Vector (Lin F) (rate + 1)))
    (toBitsStrict' : Lin F → Circuit F H (Vector (Lin F) fullBits))
    (limbsOfBits' : Vector (Lin F) (k * w) → Circuit F H (Limbs k (Lin F)))
    (inp : IVCStateHashInput stateArity ioArity k (Lin F)) :
    Circuit F H (IVCHashOut k (Lin F)) :=
  scope "ivcStateHash" do
    guard (hashBits ≤ k * w && 2 ^ hashBits ≤ PrimeField.modulus F &&
        2 ^ w ≤ PrimeField.modulus F)
      s!"ivcStateHash: invalid hashBits={hashBits}, k={k}, w={w}, modulus={PrimeField.modulus F}"
    let hFull ← ivcStateHashFullGadgetWith hr perm' inp
    let hAllBits ← toBitsStrict' hFull
    let hBits : Vector (Lin F) hashBits :=
      Vector.ofFn fun i : Fin hashBits => hAllBits[i.val]'(Nat.lt_of_lt_of_le i.isLt hle)
    let hNative ← materialize (fromBitsLin hBits) "ivc state hash native"
    let padded : Vector (Lin F) (k * w) :=
      Vector.ofFn fun i : Fin (k * w) => if h : i.val < hashBits then hBits[i.val] else 0
    let hLimbs ← limbsOfBits' padded
    pure ⟨hNative, hLimbs⟩

/-- Concrete Pasta IVC state hash gadget backed by zero-extra-constraint `Lin.compact` Poseidon
(`poseidonPermCompactGadget`), canonical 255-bit decomposition (`toBitsCanonicalFast 255`),
4 × 64-bit limbs (`limbsOfBits 4 64`), and `hashBits = novaHashBits = 250`. -/
@[specialize] def ivcStateHashCompact {stateArity ioArity rate : Nat} (hr : 0 < rate)
    (params : PoseidonParams F (rate + 1))
    (inp : IVCStateHashInput stateArity ioArity 4 (Lin F)) :
    Circuit F H (IVCHashOut 4 (Lin F)) :=
  ivcStateHashGadgetWith hr 64 255 novaHashBits (by decide)
    (poseidonPermCompactGadget params)
    (toBitsCanonicalFast 255)
    (limbsOfBits 4 64)
    inp

/-- Assert that a native wire `x` represents a `hashBits`-bit integer (`toNat x < 2 ^ hashBits`)
matching the `k`-limb non-native integer `l` (`limbsBounded w l ∧ limbsToNat w l = toNat x`,
equivalently `l = natToLimbs k w (toNat x)`). Parameterized by `toBits'` and `limbsOfBits'` (D12).

Used by Nova's Secondary augmented circuit to forward `u1.x[0]` (non-native limbs) to native
public output `X2[0]` with zero cross-field wraparound ambiguity.

Compile-time guards (D16): `hashBits ≤ k * w`, `2 ^ hashBits ≤ PrimeField.modulus F`, and
`2 ^ w ≤ PrimeField.modulus F`. -/
@[specialize] def assertNativeMatchesLimbsWith (w hashBits : Nat) {k : Nat}
    (toBits' : Lin F → Circuit F H (Vector (Lin F) hashBits))
    (limbsOfBits' : Vector (Lin F) (k * w) → Circuit F H (Limbs k (Lin F)))
    (xl : Both Single (Limbs k) (Lin F)) : Circuit F H Unit :=
  scope "assertNativeMatchesLimbs" do
    guard (hashBits ≤ k * w && 2 ^ hashBits ≤ PrimeField.modulus F &&
        2 ^ w ≤ PrimeField.modulus F)
      s!"assertNativeMatchesLimbs: invalid hashBits={hashBits}, k={k}, w={w}, \
        modulus={PrimeField.modulus F}"
    let bits ← toBits' xl.1
    let padded : Vector (Lin F) (k * w) :=
      Vector.ofFn fun i : Fin (k * w) => if h : i.val < hashBits then bits[i.val] else 0
    let fromX ← limbsOfBits' padded
    assertLimbsEq fromX xl.2

/-- Default `assertNativeMatchesLimbs` gadget backed by `toBits hashBits` and `limbsOfBits k w`.
`hashBits + k + 1` constraints, `hashBits` allocations. -/
@[specialize] def assertNativeMatchesLimbs (w hashBits : Nat) {k : Nat}
    (x : Lin F) (l : Limbs k (Lin F)) : Circuit F H Unit :=
  assertNativeMatchesLimbsWith w hashBits (toBits hashBits) (limbsOfBits k w) (x, l)

end IVCHashGadgets

end Lurk
