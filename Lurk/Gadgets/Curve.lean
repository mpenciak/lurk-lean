module

public import Lurk.Gadgets.Basic
public import Lurk.Circuit.Spec

/-!
# In-circuit Pasta elliptic curve arithmetic

Short Weierstrass curves of the form `y² = x³ + b` (`a = 0`) over a prime field `F`. Both Pasta
curves (Pallas over `𝔽_p` and Vesta over `𝔽_q`) have `b = 5`.

A curve point is represented as `(x, y, isInf)` (`CurvePoint`), matching Nova's `AllocatedPoint`:
- `isInf = 0`: affine point `(x, y)` satisfying `y² = x³ + b`.
- `isInf = 1`: point at infinity `𝒪` (canonical form `(0, 0, 1)`).

Every gadget here is parameterized by its child gadgets (`*With` variants) so proofs compose through
child specs alone (docs/decisions.md, D12), and witness generators are total (`0⁻¹ = 0`).
-/

@[expose] public section

namespace Lurk

/-- A curve point in affine-plus-infinity form `(x, y, isInf)`. -/
structure CurvePoint (α : Type) where
  x : α
  y : α
  isInf : α
  deriving DecidableEq, Repr

instance : Shape CurvePoint := ⟨fun f p => ⟨f p.x, f p.y, f p.isInf⟩⟩

@[simp] theorem evalShape_curvePoint {F : Type} [PrimeField F] (env : Env F)
    (p : CurvePoint (Lin F)) :
    evalShape (In := CurvePoint) env p = ⟨p.x.eval env, p.y.eval env, p.isInf.eval env⟩ := rfl

/-- Input shape for `scalarMulBits`: a base curve point and a `k`-bit little-endian scalar. -/
structure ScalarMulInput (k : Nat) (α : Type) where
  point : CurvePoint α
  bits : Vector α k
  deriving DecidableEq, Repr

instance {k : Nat} : Shape (ScalarMulInput k) :=
  ⟨fun f inp => ⟨Shape.map f inp.point, inp.bits.map f⟩⟩

@[simp] theorem evalShape_scalarMulInput {F : Type} [PrimeField F] {k : Nat} (env : Env F)
    (inp : ScalarMulInput k (Lin F)) :
    evalShape (In := ScalarMulInput k) env inp =
      ⟨evalShape (In := CurvePoint) env inp.point, inp.bits.map (Lin.eval env)⟩ := rfl

section Native

variable {F : Type} [PrimeField F]

/-- The curve constant `b = 5` shared by Pallas and Vesta (`y² = x³ + 5`). -/
def pastaB : F := ((5 : Nat) : F)

/-- Canonical point at infinity `(0, 0, 1)`. -/
def CurvePoint.inf : CurvePoint F := ⟨0, 0, 1⟩

/-- Canonical point at infinity as constant circuit wires. -/
def CurvePoint.infLin : CurvePoint (Lin F) := ⟨0, 0, 1⟩

@[simp] theorem evalShape_curvePoint_infLin (env : Env F) :
    evalShape (In := CurvePoint) env (CurvePoint.infLin (F := F)) = CurvePoint.inf := rfl

/-- Predicate: `p` has boolean `isInf`, lies on `y² = x³ + b` when affine (`isInf = 0`), and
uses the canonical infinity representation `(0, 0, 1)` when `isInf = 1`. -/
def onCurve (b : F) (p : CurvePoint F) : Prop :=
  (p.isInf = 0 ∨ p.isInf = 1) ∧
  (p.isInf = 0 → p.y * p.y = p.x * p.x * p.x + b) ∧
  (p.isInf = 1 → p.x = 0 ∧ p.y = 0)

/-- Decidable runtime check for `onCurve`. -/
def isOnCurve (b : F) (p : CurvePoint F) : Bool :=
  (p.isInf == 0 || p.isInf == 1) &&
    (if p.isInf == 0 then p.y * p.y == p.x * p.x * p.x + b else true) &&
    (if p.isInf == 1 then p.x == 0 && p.y == 0 else true)

/-- Point negation `-(x, y) = (x, -y)`, leaving `isInf` unchanged. -/
def pointNeg (p : CurvePoint F) : CurvePoint F :=
  ⟨p.x, -p.y, p.isInf⟩

/-- Native point doubling on `y² = x³ + b`, handling infinity and 2-torsion (`2y = 0`). -/
def pointDouble (p : CurvePoint F) : CurvePoint F :=
  if p.isInf ≠ 0 then CurvePoint.inf
  else if p.y + p.y = 0 then CurvePoint.inf
  else
    let lam := ((3 : Nat) : F) * p.x * p.x * (p.y + p.y)⁻¹
    let x3 := lam * lam - p.x - p.x
    let y3 := lam * (p.x - x3) - p.y
    ⟨x3, y3, 0⟩

/-- Native complete point addition on `y² = x³ + b`, handling infinity, doubling (`x₁ = x₂`,
`y₁ + y₂ ≠ 0`, which forces `y₁ = y₂` on-curve), negation / 2-torsion (`x₁ = x₂`, `y₁ + y₂ = 0`),
and distinct x-coordinates (`x₁ ≠ x₂`). -/
def pointAdd (p1 p2 : CurvePoint F) : CurvePoint F :=
  if p1.isInf ≠ 0 then p2
  else if p2.isInf ≠ 0 then p1
  else if p1.x = p2.x then
    if p1.y + p2.y = 0 then CurvePoint.inf
    else
      let lam := ((3 : Nat) : F) * p1.x * p1.x * (p1.y + p2.y)⁻¹
      let x3 := lam * lam - p1.x - p2.x
      let y3 := lam * (p1.x - x3) - p1.y
      ⟨x3, y3, 0⟩
  else
    let lam := (p2.y - p1.y) * (p2.x - p1.x)⁻¹
    let x3 := lam * lam - p1.x - p2.x
    let y3 := lam * (p1.x - x3) - p1.y
    ⟨x3, y3, 0⟩

/-- Helper for MSB-to-LSB double-and-add over little-endian `bits : Vector F k`. -/
def scalarMulBitsAux {k : Nat} (p : CurvePoint F) (bits : Vector F k) :
    (m : Nat) → m ≤ k → CurvePoint F → CurvePoint F
  | 0, _, acc => acc
  | m + 1, hm, acc =>
    let dbl := pointDouble acc
    let added := pointAdd dbl p
    let next := if bits[m] = 0 then dbl else added
    scalarMulBitsAux p bits m (Nat.le_of_succ_le hm) next

/-- Native scalar multiplication `[s] · p` where `bits` are the `k` little-endian bits of `s`. -/
def scalarMulBits {k : Nat} (p : CurvePoint F) (bits : Vector F k) : CurvePoint F :=
  scalarMulBitsAux p bits k (Nat.le_refl k) CurvePoint.inf

end Native

section Gadgets

variable {F H : Type} [PrimeField F]

/-- Point negation in circuit: free (0 constraints). -/
def pointNegGadget (p : CurvePoint (Lin F)) : CurvePoint (Lin F) :=
  ⟨p.x, -p.y, p.isInf⟩

/-- Constrain `p` to lie on `y² = x³ + b` (or be canonical infinity `(0, 0, 1)`), and constrain
`p.isInf` to be boolean. 7 constraints, 3 allocations. -/
@[specialize] def assertOnCurve (b : F) (p : CurvePoint (Lin F)) : Circuit F H Unit := scope "assertOnCurve" do
  assertBool p.isInf "isInf is boolean"
  let x2 ← square p.x
  let x3 ← mul x2 p.x
  let y2 ← square p.y
  enforce (1 - p.isInf) (y2 - x3 - .const b) 0 "(1 - isInf) * (y^2 - x^3 - b) = 0"
  enforce p.isInf p.x 0 "inf x = 0"
  enforce p.isInf p.y 0 "inf y = 0"

/-- Conditional selection between two curve points: `p1` when `cond = 1`, `p2` when `cond = 0`.
`cond` must already be boolean (`0` or `1`). 3 constraints, 3 allocations. -/
@[specialize] def selectPoint (cond : Lin F) (p1 p2 : CurvePoint (Lin F)) :
    Circuit F H (CurvePoint (Lin F)) := scope "selectPoint" do
  let x ← select cond p1.x p2.x
  let y ← select cond p1.y p2.y
  let isInf ← select cond p1.isInf p2.isInf
  pure ⟨x, y, isInf⟩

/-- Shape-friendly uncurried form of `selectPoint` for verification and composition. -/
@[specialize] def selectPointIn (inp : Both Single (Both CurvePoint CurvePoint) (Lin F)) :
    Circuit F H (CurvePoint (Lin F)) :=
  selectPoint inp.1 inp.2.1 inp.2.2

/-- Complete point doubling on `y² = x³ + b`, parameterized by a zero-test gadget `isZero'`.
Handles infinity (`p.isInf = 1`) and 2-torsion (`p.y + p.y = 0`), returning canonical infinity
`(0, 0, 1)` in both cases. `p.isInf` must be boolean.
With standard `isZero`: 9 constraints, 9 allocations. -/
@[specialize] def pointDoubleWith (isZero' : Lin F → Circuit F H (Lin F))
    (p : CurvePoint (Lin F)) : Circuit F H (CurvePoint (Lin F)) := scope "pointDouble" do
  let twoYZero ← isZero' (p.y + p.y)
  let outInf ← select p.isInf 1 twoYZero
  let xSq ← square p.x
  let num : Lin F := .scale ((3 : Nat) : F) xSq
  -- `den` is always non-zero: when `2y = 0`, `twoYZero = 1`, so `den = 1`.
  let den : Lin F := p.y + p.y + twoYZero
  let lam ← alloc fun _ env => num.eval env * (den.eval env)⁻¹
  enforce den lam num "den * lam = num"
  let lamSq ← square lam
  let x3 : Lin F := lamSq - p.x - p.x
  let lamDx ← mul lam (p.x - x3)
  let y3 : Lin F := lamDx - p.y
  let rx ← mul (1 - outInf) x3
  let ry ← mul (1 - outInf) y3
  pure ⟨rx, ry, outInf⟩

/-- Complete point doubling on `y² = x³ + b` using standard `isZero`.
9 constraints, 9 allocations. -/
@[specialize] def pointDoubleGadget (p : CurvePoint (Lin F)) : Circuit F H (CurvePoint (Lin F)) :=
  pointDoubleWith isZero p

/-- Complete point addition on `y² = x³ + b`, parameterized by a zero-test gadget `isZero'`.
Handles all four cases:
- either input is infinity (`p1.isInf = 1` returns `p2`; `p2.isInf = 1` returns `p1`),
- distinct x-coordinates (`x₁ ≠ x₂`): chord slope `(y₂ - y₁) / (x₂ - x₁)`,
- doubling (`x₁ = x₂ ∧ y₁ + y₂ ≠ 0`, which implies `y₁ = y₂` on-curve): tangent slope `3x₁² / (y₁ + y₂)`,
- negation / 2-torsion (`x₁ = x₂ ∧ y₁ + y₂ = 0`): returns canonical infinity `(0, 0, 1)`.

Both `p1.isInf` and `p2.isInf` must be boolean.
With standard `isZero`: 19 constraints, 19 allocations. -/
@[specialize] def pointAddWith (isZero' : Lin F → Circuit F H (Lin F))
    (pq : Both CurvePoint CurvePoint (Lin F)) : Circuit F H (CurvePoint (Lin F)) :=
  scope "pointAdd" do
    let p1 := pq.1
    let p2 := pq.2
    let xEq ← isEqualWith isZero' (p1.x, p2.x)
    let ySumZero ← isZero' (p1.y + p2.y)
    let addIsInf ← mul xEq ySumZero
    let x1Sq ← square p1.x
    let num ← select xEq (.scale ((3 : Nat) : F) x1Sq) (p2.y - p1.y)
    let denRaw ← select xEq (p1.y + p2.y) (p2.x - p1.x)
    -- `den` is always non-zero: when `x₁ = x₂` and `y₁ + y₂ = 0`, `denRaw = 0` and `addIsInf = 1`.
    let den : Lin F := denRaw + addIsInf
    let lam ← alloc fun _ env => num.eval env * (den.eval env)⁻¹
    enforce den lam num "den * lam = num"
    let lamSq ← square lam
    let x3 : Lin F := lamSq - p1.x - p2.x
    let lamDx ← mul lam (p1.x - x3)
    let y3 : Lin F := lamDx - p1.y
    let ax ← mul (1 - addIsInf) x3
    let ay ← mul (1 - addIsInf) y3
    let t ← selectPointIn (p2.isInf, (p1, ⟨ax, ay, addIsInf⟩))
    selectPointIn (p1.isInf, (p2, t))

/-- Complete point addition on `y² = x³ + b` using standard `isZero`.
19 constraints, 19 allocations. -/
@[specialize] def pointAddGadget (pq : Both CurvePoint CurvePoint (Lin F)) : Circuit F H (CurvePoint (Lin F)) :=
  pointAddWith isZero pq

/-- Double-and-add loop helper for `scalarMulBitsWith`, parameterized by curve gadgets (D12). -/
@[specialize] def scalarMulBitsAuxWith {k : Nat}
    (double' : CurvePoint (Lin F) → Circuit F H (CurvePoint (Lin F)))
    (add' : Both CurvePoint CurvePoint (Lin F) → Circuit F H (CurvePoint (Lin F)))
    (selectPt' : Both Single (Both CurvePoint CurvePoint) (Lin F) → Circuit F H (CurvePoint (Lin F)))
    (p : CurvePoint (Lin F)) (bits : Vector (Lin F) k) :
    (m : Nat) → m ≤ k → CurvePoint (Lin F) → Circuit F H (CurvePoint (Lin F))
  | 0, _, acc => pure acc
  | m + 1, hm, acc => do
    let dbl ← double' acc
    let added ← add' (dbl, p)
    let next ← selectPt' (bits[m], (added, dbl))
    scalarMulBitsAuxWith double' add' selectPt' p bits m (Nat.le_of_succ_le hm) next

/-- Scalar multiplication `[s] · p` by a `k`-bit little-endian boolean vector, parameterized by
`double'`, `add'`, and `selectPt'` gadgets. `p.isInf` and every bit in `bits` must be boolean.
With standard gadgets: `31 * k` constraints, `31 * k` allocations. -/
@[specialize] def scalarMulBitsWith {k : Nat}
    (double' : CurvePoint (Lin F) → Circuit F H (CurvePoint (Lin F)))
    (add' : Both CurvePoint CurvePoint (Lin F) → Circuit F H (CurvePoint (Lin F)))
    (selectPt' : Both Single (Both CurvePoint CurvePoint) (Lin F) → Circuit F H (CurvePoint (Lin F)))
    (inp : ScalarMulInput k (Lin F)) : Circuit F H (CurvePoint (Lin F)) :=
  scope "scalarMulBits" <|
    scalarMulBitsAuxWith double' add' selectPt' inp.point inp.bits k (Nat.le_refl k)
      CurvePoint.infLin

/-- Scalar multiplication `[s] · p` using standard curve gadgets.
`31 * k` constraints, `31 * k` allocations. -/
@[specialize] def scalarMulBitsGadget {k : Nat} (inp : ScalarMulInput k (Lin F)) :
    Circuit F H (CurvePoint (Lin F)) :=
  scalarMulBitsWith pointDoubleGadget pointAddGadget selectPointIn inp

/-- Complete point doubling for canonical points (`p.isInf = 1 → p.y = 0`).
Because canonical infinity already has `2y = 0`, `outInf = twoYZero` directly, saving 1 constraint
per doubling (`8c` vs `9c`). -/
@[specialize] def pointDoubleCanonWith (isZero' : Lin F → Circuit F H (Lin F))
    (p : CurvePoint (Lin F)) : Circuit F H (CurvePoint (Lin F)) := scope "pointDoubleCanon" do
  let twoYZero ← isZero' (p.y + p.y)
  let xSq ← square p.x
  let num : Lin F := .scale ((3 : Nat) : F) xSq
  let den : Lin F := p.y + p.y + twoYZero
  let lam ← alloc fun _ env => num.eval env * (den.eval env)⁻¹
  enforce den lam num "den * lam = num"
  let lamSq ← square lam
  let x3 : Lin F := lamSq - p.x - p.x
  let lamDx ← mul lam (p.x - x3)
  let y3 : Lin F := lamDx - p.y
  let rx ← mul (1 - twoYZero) x3
  let ry ← mul (1 - twoYZero) y3
  pure ⟨rx, ry, twoYZero⟩

/-- Canonical-point doubling using standard `isZero`. 8 constraints, 8 allocations. -/
@[specialize] def pointDoubleCanonGadget (p : CurvePoint (Lin F)) : Circuit F H (CurvePoint (Lin F)) :=
  pointDoubleCanonWith isZero p

/-- 4-way point multiplexer selecting `tbl[b0 + 2*b1]` where `tbl = (p0, p1, p2, p3)`.
9 constraints, 9 allocations. -/
@[specialize] def selectPoint4
    (selectPt' : Both Single (Both CurvePoint CurvePoint) (Lin F) → Circuit F H (CurvePoint (Lin F)))
    (b0 b1 : Lin F)
    (tbl : CurvePoint (Lin F) × CurvePoint (Lin F) × CurvePoint (Lin F) × CurvePoint (Lin F)) :
    Circuit F H (CurvePoint (Lin F)) := do
  let lo ← selectPt' (b0, (tbl.2.1, tbl.1))
  let hi ← selectPt' (b0, (tbl.2.2.2, tbl.2.2.1))
  selectPt' (b1, (hi, lo))

/-- Signed 3-bit odd-digit point multiplexer selecting
`((2*b0 - 1) + 2*(2*b1 - 1) + 4*(2*b2 - 1)) • P` from `tbl = (P, 3P, 5P, 7P)`:
- when `b2 = 1`: `+tbl[b0 + 2*b1]` (`+1, +3, +5, +7`),
- when `b2 = 0`: `-tbl[(1-b0) + 2*(1-b1)]` (`-7, -5, -3, -1`).
12 constraints (`2 select + 9 selectPoint4 + 1 y-sign select`). -/
@[specialize] def selectSignedOdd3
    (selectPt' : Both Single (Both CurvePoint CurvePoint) (Lin F) → Circuit F H (CurvePoint (Lin F)))
    (b0 b1 b2 : Lin F)
    (tbl : CurvePoint (Lin F) × CurvePoint (Lin F) × CurvePoint (Lin F) × CurvePoint (Lin F)) :
    Circuit F H (CurvePoint (Lin F)) := do
  let s0 ← select b2 b0 (1 - b0)
  let s1 ← select b2 b1 (1 - b1)
  let q ← selectPoint4 selectPt' s0 s1 tbl
  let y ← select b2 q.y (-q.y)
  pure ⟨q.x, y, q.isInf⟩

/-- MSB-to-LSB 3-bit signed odd-digit window loop for `scalarMulBitsFastWith`.
Processes `numWins` full 3-bit windows covering `bits[1 .. 3*numWins]`. -/
@[specialize] def scalarMulBitsOddWindowAux {k : Nat}
    (double' : CurvePoint (Lin F) → Circuit F H (CurvePoint (Lin F)))
    (add' : Both CurvePoint CurvePoint (Lin F) → Circuit F H (CurvePoint (Lin F)))
    (selectPt' : Both Single (Both CurvePoint CurvePoint) (Lin F) → Circuit F H (CurvePoint (Lin F)))
    (bits : Vector (Lin F) k)
    (tbl : CurvePoint (Lin F) × CurvePoint (Lin F) × CurvePoint (Lin F) × CurvePoint (Lin F)) :
    (numWins : Nat) → 3 * numWins + 1 ≤ k → CurvePoint (Lin F) → Circuit F H (CurvePoint (Lin F))
  | 0, _, acc => pure acc
  | w + 1, hw, acc => do
    let d1 ← double' acc
    let d2 ← double' d1
    let d3 ← double' d2
    let term ← selectSignedOdd3 selectPt'
      (bits[3 * w + 1]'(by omega)) (bits[3 * w + 2]'(by omega)) (bits[3 * w + 3]'(by omega)) tbl
    let next ← add' (d3, term)
    scalarMulBitsOddWindowAux double' add' selectPt' bits tbl w (by omega) next

/-- 3-bit signed odd-digit windowed scalar multiplication `[s] · p` for **on-curve** points `p` on
`y² = x³ + b` (`b ≠ 0`, `3 < modulus F`).

**Precondition (`scalarMulBitsOnCurveSpec b`, AUD-35)**: Unlike `scalarMulBitsWith` (which only
requires boolean `p.isInf` and scalar bits), this gadget relies on the short-Weierstrass curve
group law and canonical infinity `(0, 0, 1)`. Callers MUST enforce `onCurve b inp.point` (e.g., via
`assertOnCurve b inp.point`, as `cycleNovaNIFSVerifyCheckedWith` does) and boolean scalar bits
before calling this gadget; on off-curve inputs or non-canonical infinity `(x, y, 1)` with
`(x, y) ≠ (0, 0)`, its output can disagree with `scalarMulBitsWith`.

Uses `s = b_0 + 2 * s_hi = (2^{k-1} + Σ_{i=0}^{k-2} (2*b_{i+1} - 1) 2^i) - (1 - b_0)`,
grouping `b_1..b_{k-1}` into 3-bit signed odd-digit windows over `{±P, ±3P, ±5P, ±7P}`.
For `k < 4`, falls back to `scalarMulBitsWith`.
For `k = 128` with `pointDoubleCanonGadget`/`pointAddGadget`/`selectPointIn`: 2,400 constraints
(vs 3,968 for double-and-add). -/
@[specialize] def scalarMulBitsFastWith {k : Nat}
    (double' : CurvePoint (Lin F) → Circuit F H (CurvePoint (Lin F)))
    (add' : Both CurvePoint CurvePoint (Lin F) → Circuit F H (CurvePoint (Lin F)))
    (selectPt' : Both Single (Both CurvePoint CurvePoint) (Lin F) → Circuit F H (CurvePoint (Lin F)))
    (inp : ScalarMulInput k (Lin F)) : Circuit F H (CurvePoint (Lin F)) :=
  scope "scalarMulBitsFast" <|
    if hk : 4 ≤ k then do
      let p := inp.point
      let p2 ← double' p
      let p3 ← add' (p2, p)
      let p5 ← add' (p3, p2)
      let p7 ← add' (p5, p2)
      let tbl := (p, p3, p5, p7)
      let m := k - 1
      let numWins := m / 3
      let rem := m % 3
      let acc0 ←
        if rem = 0 then pure p
        else if rem = 1 then selectPt' (inp.bits[k - 1]'(by omega), (p3, p))
        else selectPoint4 selectPt' (inp.bits[k - 2]'(by omega)) (inp.bits[k - 1]'(by omega)) tbl
      let accOdd ← scalarMulBitsOddWindowAux double' add' selectPt' inp.bits tbl numWins
        (by omega) acc0
      let accSub ← add' (accOdd, pointNegGadget p)
      selectPt' (inp.bits[0]'(by omega), (accOdd, accSub))
    else
      scalarMulBitsWith double' add' selectPt' inp

/-- 3-bit signed odd-digit windowed scalar multiplication `[s] · p` for **on-curve** points `p`
with canonical infinity `(0, 0, 1)` (`scalarMulBitsOnCurveSpec b`, AUD-35).

**Precondition**: Callers MUST ensure `onCurve b inp.point` (e.g., via `assertOnCurve b inp.point`
on `y² = x³ + b` with `b ≠ 0` and `3 < modulus F`) and boolean scalar bits. On off-curve inputs or
non-canonical infinity `(x, y, 1)` with `(x, y) ≠ (0, 0)`, `pointDoubleCanonGadget` and the signed
window algebraic identity are not sound and will disagree with `scalarMulBitsGadget`.
For `k = 128`: 2,400 constraints (vs 3,968 for `scalarMulBitsGadget`). -/
@[specialize] def scalarMulBitsFast {k : Nat} (inp : ScalarMulInput k (Lin F)) :
    Circuit F H (CurvePoint (Lin F)) :=
  scalarMulBitsFastWith pointDoubleCanonGadget pointAddGadget selectPointIn inp

end Gadgets

end Lurk
