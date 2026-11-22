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
def assertOnCurve (b : F) (p : CurvePoint (Lin F)) : Circuit F H Unit := scope "assertOnCurve" do
  assertBool p.isInf "isInf is boolean"
  let x2 ← square p.x
  let x3 ← mul x2 p.x
  let y2 ← square p.y
  enforce (1 - p.isInf) (y2 - x3 - .const b) 0 "(1 - isInf) * (y^2 - x^3 - b) = 0"
  enforce p.isInf p.x 0 "inf x = 0"
  enforce p.isInf p.y 0 "inf y = 0"

/-- Conditional selection between two curve points: `p1` when `cond = 1`, `p2` when `cond = 0`.
`cond` must already be boolean (`0` or `1`). 3 constraints, 3 allocations. -/
def selectPoint (cond : Lin F) (p1 p2 : CurvePoint (Lin F)) :
    Circuit F H (CurvePoint (Lin F)) := scope "selectPoint" do
  let x ← select cond p1.x p2.x
  let y ← select cond p1.y p2.y
  let isInf ← select cond p1.isInf p2.isInf
  pure ⟨x, y, isInf⟩

/-- Shape-friendly uncurried form of `selectPoint` for verification and composition. -/
def selectPointIn (inp : Both Single (Both CurvePoint CurvePoint) (Lin F)) :
    Circuit F H (CurvePoint (Lin F)) :=
  selectPoint inp.1 inp.2.1 inp.2.2

/-- Complete point doubling on `y² = x³ + b`, parameterized by a zero-test gadget `isZero'`.
Handles infinity (`p.isInf = 1`) and 2-torsion (`p.y + p.y = 0`), returning canonical infinity
`(0, 0, 1)` in both cases. `p.isInf` must be boolean.
With standard `isZero`: 9 constraints, 9 allocations. -/
def pointDoubleWith (isZero' : Lin F → Circuit F H (Lin F))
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
def pointDoubleGadget (p : CurvePoint (Lin F)) : Circuit F H (CurvePoint (Lin F)) :=
  pointDoubleWith isZero p

/-- Complete point addition on `y² = x³ + b`, parameterized by a zero-test gadget `isZero'`.
Handles all four cases:
- either input is infinity (`p1.isInf = 1` returns `p2`; `p2.isInf = 1` returns `p1`),
- distinct x-coordinates (`x₁ ≠ x₂`): chord slope `(y₂ - y₁) / (x₂ - x₁)`,
- doubling (`x₁ = x₂ ∧ y₁ + y₂ ≠ 0`, which implies `y₁ = y₂` on-curve): tangent slope `3x₁² / (y₁ + y₂)`,
- negation / 2-torsion (`x₁ = x₂ ∧ y₁ + y₂ = 0`): returns canonical infinity `(0, 0, 1)`.

Both `p1.isInf` and `p2.isInf` must be boolean.
With standard `isZero`: 19 constraints, 19 allocations. -/
def pointAddWith (isZero' : Lin F → Circuit F H (Lin F))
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
def pointAddGadget (pq : Both CurvePoint CurvePoint (Lin F)) : Circuit F H (CurvePoint (Lin F)) :=
  pointAddWith isZero pq

/-- Double-and-add loop helper for `scalarMulBitsWith`, parameterized by curve gadgets (D12). -/
def scalarMulBitsAuxWith {k : Nat}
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
def scalarMulBitsWith {k : Nat}
    (double' : CurvePoint (Lin F) → Circuit F H (CurvePoint (Lin F)))
    (add' : Both CurvePoint CurvePoint (Lin F) → Circuit F H (CurvePoint (Lin F)))
    (selectPt' : Both Single (Both CurvePoint CurvePoint) (Lin F) → Circuit F H (CurvePoint (Lin F)))
    (inp : ScalarMulInput k (Lin F)) : Circuit F H (CurvePoint (Lin F)) :=
  scope "scalarMulBits" <|
    scalarMulBitsAuxWith double' add' selectPt' inp.point inp.bits k (Nat.le_refl k)
      CurvePoint.infLin

/-- Scalar multiplication `[s] · p` using standard curve gadgets.
`31 * k` constraints, `31 * k` allocations. -/
def scalarMulBitsGadget {k : Nat} (inp : ScalarMulInput k (Lin F)) :
    Circuit F H (CurvePoint (Lin F)) :=
  scalarMulBitsWith pointDoubleGadget pointAddGadget selectPointIn inp

end Gadgets

end Lurk
