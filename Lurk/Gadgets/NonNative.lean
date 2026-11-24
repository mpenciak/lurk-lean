module

public import Lurk.Gadgets.Basic
public import Lurk.Gadgets.Bits
public import Lurk.Circuit.Spec

/-!
# Non-native multi-limb integer and modular arithmetic

Represents big integers in base `B = 2^w` as `k` little-endian field limbs (`Limbs k`), where
each limb is range-checked to `< 2^w`. This is the arithmetic core needed by Nova's recursive
verifier when emulating one Pasta curve's scalar/base field inside the other (e.g., `k = 4`
limbs of `w = 64` bits for 256-bit Pasta field elements inside a ~255-bit native prime field).

Provides:
- `Limbs k` (`Shape` instance), `LimbsAddOut k`, `LimbsMulModOut k`
- Native conversions & predicates: `limbsBounded`, `limbsBoundedBool`, `limbsToNat`, `natToLimbs`,
  `limbsZeroExtend`
- R1CS gadgets:
  - `assertRangeBits w x`: constrains `x ∈ [0, 2^w)` (`w + 1` constraints, `w` allocs)
  - `assertLimbsRange w x`: constrains every limb `< 2^w` (`k * (w + 1)` constraints)
  - `assertLimbsEq a b`: constrains limb-wise equality (`k` constraints)
  - `assertLimbsLessThanConst w mLimbs x`: constrains `limbsToNat w x < limbsToNat w mLimbs`
  - `assertLimbsCanonical w mLimbs x`: `assertLimbsRange` followed by `assertLimbsLessThanConst`
  - `limbsOfBits k w bits` / `limbsToField w x`: zero-constraint conversions between bits, `Limbs`,
    and `Lin F`
  - `fieldToLimbs k w fullBits hle x`: canonical field-to-limbs conversion via `toBitsCanonical`
  - `limbsAdd w (a, b)`: `k`-limb addition with carry propagation (`k * (w + 3)` constraints)
  - `limbsAddModWith` / `limbsAddMod`: modular `(a + b) % m` via `limbsAdd` and quotient bit
  - `limbsMul w cw (a, b)`: schoolbook `k × k → 2k`-limb exact multiplication with non-negative
    carry propagation (`k²` muls + carry range checks)
  - `limbsReduceWith` / `limbsReduce`: modular reduction `x % m` for `w`-bounded `k`-limb `x`
  - `limbsMulModLazyWith` / `limbsMulModLazy`: lazy non-native modular multiplication verifying
    `a * b = q * m + r` without enforcing `r < m`
  - `limbsMulModWith` / `limbsMulMod`: canonical non-native modular multiplication verifying
    `a * b = q * m + r` and `r < m` via witness hints for `(q, r)` and compositional calls to
    `assertLimbsRange`, `assertLimbsLessThanConst`, `limbsMul`, and `limbsAdd`
    (docs/decisions.md, D12).
  - `limbsMulAddModWith` / `limbsMulAddMod`: compositional `(x₁ + r * x₂) % m`
-/

@[expose] public section

namespace Lurk

/-- A little-endian multi-limb integer with `k` limbs (`limbs[0]` is least significant). -/
structure Limbs (k : Nat) (α : Type) where
  limbs : Vector α k
  deriving DecidableEq, Repr

instance {k : Nat} : Shape (Limbs k) :=
  ⟨fun f x => ⟨x.limbs.map f⟩⟩

@[simp] theorem evalShape_limbs {F : Type} [PrimeField F] {k : Nat} (env : Env F)
    (x : Limbs k (Lin F)) :
    evalShape (In := Limbs k) env x = ⟨x.limbs.map (Lin.eval env)⟩ := rfl

/-- Output of `limbsAdd`: a `k`-limb sum and a boolean carry-out bit. -/
structure LimbsAddOut (k : Nat) (α : Type) where
  sum : Limbs k α
  carry : α
  deriving DecidableEq, Repr

instance {k : Nat} : Shape (LimbsAddOut k) :=
  ⟨fun f o => ⟨Shape.map f o.sum, f o.carry⟩⟩

@[simp] theorem evalShape_limbsAddOut {F : Type} [PrimeField F] {k : Nat} (env : Env F)
    (o : LimbsAddOut k (Lin F)) :
    evalShape (In := LimbsAddOut k) env o =
      ⟨evalShape (In := Limbs k) env o.sum, o.carry.eval env⟩ := rfl

/-- Output of `limbsMulMod`: quotient `q` and remainder `r`, both `k`-limb integers satisfying
`val a * val b = val q * val m + val r`. -/
structure LimbsMulModOut (k : Nat) (α : Type) where
  quot : Limbs k α
  rem : Limbs k α
  deriving DecidableEq, Repr

instance {k : Nat} : Shape (LimbsMulModOut k) :=
  ⟨fun f o => ⟨Shape.map f o.quot, Shape.map f o.rem⟩⟩

@[simp] theorem evalShape_limbsMulModOut {F : Type} [PrimeField F] {k : Nat} (env : Env F)
    (o : LimbsMulModOut k (Lin F)) :
    evalShape (In := LimbsMulModOut k) env o =
      ⟨evalShape (In := Limbs k) env o.quot, evalShape (In := Limbs k) env o.rem⟩ := rfl

section Native

variable {F : Type} [PrimeField F]

/-- Predicate: every limb's canonical integer representative is strictly less than `2 ^ w`. -/
def limbsBounded (w : Nat) {k : Nat} (x : Limbs k F) : Prop :=
  ∀ i (hi : i < k), PrimeField.toNat x.limbs[i] < 2 ^ w

/-- Boolean decision procedure checking that every limb's canonical representative is `< 2 ^ w`. -/
def limbsBoundedBool (w : Nat) {k : Nat} (x : Limbs k F) : Bool :=
  x.limbs.all fun l => PrimeField.toNat l < 2 ^ w

/-- Helper computing `∑_{i=0}^{m-1} toNat(xs[i]) * (2^w)^i`. -/
def limbsToNatAux (w : Nat) {k : Nat} (xs : Vector F k) : (m : Nat) → m ≤ k → Nat
  | 0, _ => 0
  | m + 1, hm =>
    limbsToNatAux w xs m (Nat.le_of_succ_le hm) +
      PrimeField.toNat xs[m] * (2 ^ w) ^ m

/-- Integer value `∑_{i=0}^{k-1} toNat(x[i]) * (2^w)^i` of a `k`-limb number in base `2^w`. -/
def limbsToNat (w : Nat) {k : Nat} (x : Limbs k F) : Nat :=
  limbsToNatAux w x.limbs k (Nat.le_refl k)

/-- Encode a natural number `n` into `k` little-endian `w`-bit limbs. -/
def natToLimbs (k w : Nat) (n : Nat) : Limbs k F :=
  ⟨Vector.ofFn fun i : Fin k => (((n / (2 ^ w) ^ i.val) % 2 ^ w : Nat) : F)⟩

/-- Convert a constant `Limbs k F` into constant circuit wires `Limbs k (Lin F)`. -/
def limbsConst {k : Nat} (x : Limbs k F) : Limbs k (Lin F) :=
  ⟨x.limbs.map Lin.const⟩

/-- Zero-extend a `k`-limb integer to `2 * k` limbs. -/
def limbsZeroExtend {α : Type} [Zero α] {k : Nat} (x : Limbs k α) : Limbs (2 * k) α :=
  ⟨Vector.ofFn fun i : Fin (2 * k) =>
    if h : i.val < k then x.limbs[i.val] else 0⟩

/-- Native schoolbook column sum `∑_{i+j=t} toNat(a[i]) * toNat(b[j])` (helper over `i < m`). -/
def schoolbookColNatAux {k : Nat} (a b : Vector F k) (t : Nat) : (m : Nat) → m ≤ k → Nat
  | 0, _ => 0
  | m + 1, hm =>
    let prev := schoolbookColNatAux a b t m (Nat.le_of_succ_le hm)
    if h : m ≤ t ∧ t - m < k then
      prev + PrimeField.toNat a[m] * PrimeField.toNat b[t - m]
    else prev

/-- Native schoolbook column sum `∑_{i+j=t, 0 ≤ i, j < k} toNat(a[i]) * toNat(b[j])`. -/
def schoolbookColNat {k : Nat} (a b : Limbs k F) (t : Nat) : Nat :=
  schoolbookColNatAux a.limbs b.limbs t k (Nat.le_refl k)

/-- Native carry-propagating addition on `k` limbs of width `w`. -/
def limbsAddNative (w : Nat) {k : Nat} (a b : Limbs k F) : LimbsAddOut k F :=
  let total := limbsToNat w a + limbsToNat w b
  ⟨natToLimbs k w total, ((total / (2 ^ w) ^ k : Nat) : F)⟩

/-- Native exact multiplication `k × k → 2k` limbs of width `w`. -/
def limbsMulNative (w : Nat) {k : Nat} (a b : Limbs k F) : Limbs (2 * k) F :=
  natToLimbs (2 * k) w (limbsToNat w a * limbsToNat w b)

end Native

section Gadgets

variable {F H : Type} [PrimeField F]

/-- Constrain `x` to represent a natural number strictly less than `2 ^ w`.
Guards `2 ^ w ≤ PrimeField.modulus F`. Allocates `w` bit witnesses and enforces booleanity +
recomposition via `toBits`. `w + 1` constraints, `w` allocations. -/
@[specialize] def assertRangeBits (w : Nat) (x : Lin F) : Circuit F H Unit := scope "assertRangeBits" do
  let _ ← toBits w x
  pure ()

/-- Constrain all `k` limbs of `x` to lie in `[0, 2 ^ w)`, using `Circuit.forVec`.
`k * (w + 1)` constraints. -/
@[specialize] def assertLimbsRange (w : Nat) {k : Nat} (x : Limbs k (Lin F)) : Circuit F H Unit :=
  scope "assertLimbsRange" (Circuit.forVec x.limbs (assertRangeBits w))

/-- Constrain two `k`-limb integers to be limb-wise equal, using `Circuit.forVec`.
`k` constraints. -/
@[specialize] def assertLimbsEq {k : Nat} (a b : Limbs k (Lin F)) : Circuit F H Unit :=
  scope "assertLimbsEq" do
    Circuit.forVec (Vector.ofFn fun i : Fin k => (a.limbs[i], b.limbs[i])) fun pq =>
      assertEq pq.1 pq.2 "limb equality"

/-- Recursive LSB-to-MSB helper for `assertLimbsLessThanConst`. Computes whether the low `m`
limbs of `x` encode an integer strictly less than the low `m` limbs of `mLimbs`, returning
`none` when statically known to be `0` (`mLimbs` low `m` limbs are all `0`) and `some w` for a
boolean wire `w` otherwise. -/
@[specialize] def assertLimbsLessThanConstAux (w : Nat) {k : Nat} (mLimbs : Limbs k F)
    (x : Limbs k (Lin F)) : (m : Nat) → m ≤ k → Circuit F H (Option (Lin F))
  | 0, _ => pure none
  | m + 1, hm => do
    let prev ← assertLimbsLessThanConstAux w mLimbs x m (Nat.le_of_succ_le hm)
    let mVal := PrimeField.toNat mLimbs.limbs[m]
    match prev with
    | none =>
      if mVal = 0 then
        pure none
      else
        let bits ← toBits w x.limbs[m]
        let ltHere ← lessThanConst w mVal bits
        pure (some ltHere)
    | some prevLt =>
      let eqHere ← isEqual x.limbs[m] (.const mLimbs.limbs[m])
      let tieLt ← boolAnd eqHere prevLt
      if mVal = 0 then
        pure (some tieLt)
      else
        let bits ← toBits w x.limbs[m]
        let ltHere ← lessThanConst w mVal bits
        let r ← boolOr ltHere tieLt
        pure (some r)

/-- Constrain a `w`-bounded `k`-limb integer `x` to satisfy `limbsToNat w x < limbsToNat w mLimbs`
via lexicographic comparison over `w`-bit limbs.
Guards `limbsBoundedBool w mLimbs` and `2 ^ w ≤ PrimeField.modulus F`. -/
@[specialize] def assertLimbsLessThanConst (w : Nat) {k : Nat} (mLimbs : Limbs k F)
    (x : Limbs k (Lin F)) : Circuit F H Unit := scope "assertLimbsLessThanConst" do
  guard (limbsBoundedBool w mLimbs && 2 ^ w ≤ PrimeField.modulus F)
    s!"assertLimbsLessThanConst: invalid modulus limbs or 2^{w} > modulus {PrimeField.modulus F}"
  match ← assertLimbsLessThanConstAux w mLimbs x k (Nat.le_refl k) with
  | none => assertEq 0 1 "limbs < 0 impossible"
  | some lt => assertEq lt 1 "limbs < modulus"

/-- Constrain `x` to be a canonical `w`-bit-limbed residue modulo `mLimbs`: every limb is in
`[0, 2 ^ w)` (`assertLimbsRange`) and `limbsToNat w x < limbsToNat w mLimbs`
(`assertLimbsLessThanConst`). `k * (w + 1)` range constraints plus the comparison. Used to check
prover-supplied public inputs of a folded instance. -/
@[specialize] def assertLimbsCanonical (w : Nat) {k : Nat} (mLimbs : Limbs k F)
    (x : Limbs k (Lin F)) : Circuit F H Unit := scope "assertLimbsCanonical" do
  assertLimbsRange w x
  assertLimbsLessThanConst w mLimbs x

/-- Flatten `k` per-limb `w`-bit vectors into a single LSB-first `(k * w)`-bit vector. -/
def flattenLimbBits {α : Type} {k w : Nat} (limbBits : Vector (Vector α w) k) :
    Vector α (k * w) :=
  Vector.ofFn fun i : Fin (k * w) =>
    have hwPos : 0 < w := by
      rcases Nat.eq_zero_or_pos w with rfl | hpos
      · exact absurd i.isLt (by simp)
      · exact hpos
    have hLimb : i.val / w < k := Nat.div_lt_of_lt_mul (Nat.mul_comm k w ▸ i.isLt)
    have hBit : i.val % w < w := Nat.mod_lt i.val hwPos
    (limbBits[i.val / w]'hLimb)[i.val % w]'hBit

/-- Fast canonical limbs assertion implementing `assertLimbsCanonicalSpec w mLimbs`:
decomposes each of the `k` limbs into `w` bits ONCE (`k * (w + 1)` constraints) and compares
the concatenated `(k * w)`-bit vector against `limbsToNat w mLimbs` using `assertLessThanConstFast`
(run-length compressed). Eliminates the redundant `k * (w + 1)` bit decompositions and reduces
Pasta modulus comparisons from ~255c to ~80c. -/
@[specialize] def assertLimbsCanonicalFast (w : Nat) {k : Nat} (mLimbs : Limbs k F)
    (x : Limbs k (Lin F)) : Circuit F H Unit := scope "assertLimbsCanonicalFast" do
  guard (limbsBoundedBool w mLimbs && 2 ^ w ≤ PrimeField.modulus F)
    s!"assertLimbsCanonicalFast: invalid modulus limbs or 2^{w} > modulus {PrimeField.modulus F}"
  let limbBits ← Circuit.mapVec x.limbs (toBits w)
  assertLessThanConstFast (k * w) (limbsToNat w mLimbs) (flattenLimbBits limbBits)

/-- Carry-propagating addition over the first `m` limbs, returning the `m` sum limbs in a
`Vector (Lin F) m` and the carry-out bit. -/
@[specialize] def limbsAddAux (w : Nat) {k : Nat} (a b : Limbs k (Lin F)) :
    (m : Nat) → m ≤ k → Circuit F H (Vector (Lin F) m × Lin F)
  | 0, _ => pure (#v[], 0)
  | m + 1, hm => do
    let (prevLimbs, cIn) ← limbsAddAux w a b m (Nat.le_of_succ_le hm)
    let ai := a.limbs[m]
    let bi := b.limbs[m]
    let baseNat : Nat := 2 ^ w
    let baseF : F := (baseNat : F)
    let s ← alloc fun _ env =>
      let tot := PrimeField.toNat (ai.eval env) + PrimeField.toNat (bi.eval env) +
        PrimeField.toNat (cIn.eval env)
      ((tot % baseNat : Nat) : F)
    let cOut ← alloc fun _ env =>
      let tot := PrimeField.toNat (ai.eval env) + PrimeField.toNat (bi.eval env) +
        PrimeField.toNat (cIn.eval env)
      ((tot / baseNat : Nat) : F)
    assertEq (ai + bi + cIn) (s + .scale baseF cOut) "limb add carry equation"
    assertRangeBits w s
    assertBool cOut "limb add carry is boolean"
    pure (prevLimbs.push s, cOut)

/-- Multi-limb addition with carry propagation for `k` limbs of width `w`.
Guards `2 ^ (w + 1) ≤ PrimeField.modulus F`; soundness requires `limbsBounded w` on both inputs.
`k * (w + 3)` constraints, `k * (w + 2)` allocations. -/
@[specialize] def limbsAdd (w : Nat) {k : Nat} (ab : Both (Limbs k) (Limbs k) (Lin F)) :
    Circuit F H (LimbsAddOut k (Lin F)) := scope "limbsAdd" do
  guard (2 ^ (w + 1) ≤ PrimeField.modulus F)
    s!"limbsAdd: 2^{w + 1} exceeds field modulus {PrimeField.modulus F}"
  let (sumVec, carry) ← limbsAddAux w ab.1 ab.2 k (Nat.le_refl k)
  pure ⟨⟨sumVec⟩, carry⟩

/-- Compute the schoolbook convolution column `∑_{i+j=t, i < m} a[i] * b[j]` in-circuit. -/
@[specialize] def schoolbookColGadgetAux {k : Nat} (a b : Limbs k (Lin F)) (t : Nat) :
    (m : Nat) → m ≤ k → Circuit F H (Lin F)
  | 0, _ => pure 0
  | m + 1, hm => do
    let prev ← schoolbookColGadgetAux a b t m (Nat.le_of_succ_le hm)
    if h : m ≤ t ∧ t - m < k then
      let prod ← mul a.limbs[m] b.limbs[t - m]
      pure (prev + prod)
    else
      pure prev

/-- Compute the schoolbook convolution column `t` (`∑_{i+j=t} a[i] * b[j]`) in-circuit. -/
@[specialize] def schoolbookColGadget {k : Nat} (a b : Limbs k (Lin F)) (t : Nat) : Circuit F H (Lin F) :=
  schoolbookColGadgetAux a b t k (Nat.le_refl k)

/-- Propagate non-negative carries across the first `m` schoolbook columns (`m ≤ 2 * k`),
returning the `m` normalized `w`-bit product limbs and the carry out of column `m - 1`.
Every intermediate carry is range-checked to `cw` bits. -/
@[specialize] def limbsMulCarryAux (w cw : Nat) {k : Nat} (a b : Limbs k (Lin F)) :
    (m : Nat) → m ≤ 2 * k → Circuit F H (Vector (Lin F) m × Lin F)
  | 0, _ => pure (#v[], 0)
  | m + 1, hm => do
    let (prevLimbs, cIn) ← limbsMulCarryAux w cw a b m (Nat.le_of_succ_le hm)
    let col ← schoolbookColGadget a b m
    let baseNat : Nat := 2 ^ w
    let baseF : F := (baseNat : F)
    let pLimb ← alloc fun _ env =>
      let tot := PrimeField.toNat (col.eval env) + PrimeField.toNat (cIn.eval env)
      ((tot % baseNat : Nat) : F)
    let cOut ← alloc fun _ env =>
      let tot := PrimeField.toNat (col.eval env) + PrimeField.toNat (cIn.eval env)
      ((tot / baseNat : Nat) : F)
    assertEq (col + cIn) (pLimb + .scale baseF cOut) "mul carry equation"
    assertRangeBits w pLimb
    assertRangeBits cw cOut
    pure (prevLimbs.push pLimb, cOut)

/-- Exact `k × k → 2k` multi-limb multiplication gadget using schoolbook convolution and
non-negative `cw`-bit carry propagation.
Guards `1 ≤ w`, `k * 2 ^ w ≤ 2 ^ cw`, and `2 ^ (w + cw) ≤ PrimeField.modulus F`; soundness and
completeness require `limbsBounded w` on both inputs. -/
@[specialize] def limbsMul (w cw : Nat) {k : Nat} (ab : Both (Limbs k) (Limbs k) (Lin F)) :
    Circuit F H (Limbs (2 * k) (Lin F)) := scope "limbsMul" do
  guard (1 ≤ w && k * 2 ^ w ≤ 2 ^ cw && 2 ^ (w + cw) ≤ PrimeField.modulus F)
    s!"limbsMul: invalid parameters (w={w}, cw={cw}, k={k}, modulus={PrimeField.modulus F})"
  let (prodLimbs, finalCarry) ← limbsMulCarryAux w cw ab.1 ab.2 (2 * k) (Nat.le_refl (2 * k))
  assertEq finalCarry 0 "mul final carry is zero"
  pure ⟨prodLimbs⟩

/-- Lazy non-native modular multiplication gadget verifying `val(a) * val(b) = val(q) * val(m) + val(r)`
with `w`-bit limb range checks on the witness-hinted quotient `q` and remainder `r`, without
constraining `r < m`. Prefer `limbsMulModWith` / `limbsMulMod` unless lazy reduction is intended.

Guards that every limb of `mLimbs` is `< 2 ^ w` and `limbsToNat w mLimbs ≠ 0`. Parameterized by
`mul'` and `add'` gadgets (docs/decisions.md, D12) so its proof composes purely through
`limbsMulSpec` and `limbsAddSpec`. -/
@[specialize] def limbsMulModLazyWith (w : Nat) {k : Nat} (mLimbs : Limbs k F)
    (mul' : Both (Limbs k) (Limbs k) (Lin F) → Circuit F H (Limbs (2 * k) (Lin F)))
    (add' : Both (Limbs (2 * k)) (Limbs (2 * k)) (Lin F) →
      Circuit F H (LimbsAddOut (2 * k) (Lin F)))
    (ab : Both (Limbs k) (Limbs k) (Lin F)) : Circuit F H (LimbsMulModOut k (Lin F)) :=
  scope "limbsMulModLazy" do
    guard (limbsBoundedBool w mLimbs && limbsToNat w mLimbs != 0)
      s!"limbsMulModLazy: modulus limbs must be < 2^{w} and non-zero"
    let mNat := limbsToNat w mLimbs
    let qVec ← allocN k fun _ env =>
      let aVal := limbsToNat w (evalShape (In := Limbs k) env ab.1)
      let bVal := limbsToNat w (evalShape (In := Limbs k) env ab.2)
      let qVal := if mNat = 0 then 0 else (aVal * bVal) / mNat
      (natToLimbs (F := F) k w qVal).limbs
    let rVec ← allocN k fun _ env =>
      let aVal := limbsToNat w (evalShape (In := Limbs k) env ab.1)
      let bVal := limbsToNat w (evalShape (In := Limbs k) env ab.2)
      let rVal := if mNat = 0 then 0 else (aVal * bVal) % mNat
      (natToLimbs (F := F) k w rVal).limbs
    let q : Limbs k (Lin F) := ⟨qVec⟩
    let r : Limbs k (Lin F) := ⟨rVec⟩
    assertLimbsRange w q
    assertLimbsRange w r
    let abProd ← mul' (ab.1, ab.2)
    let qmProd ← mul' (q, limbsConst mLimbs)
    let rExt : Limbs (2 * k) (Lin F) := limbsZeroExtend r
    let rhs ← add' (qmProd, rExt)
    assertEq rhs.carry 0 "mulMod rhs carry is zero"
    assertLimbsEq abProd rhs.sum
    pure ⟨q, r⟩

/-- Default lazy non-native modular multiplication gadget using `limbsMul w cw` and `limbsAdd w`. -/
@[specialize] def limbsMulModLazy (w cw : Nat) {k : Nat} (mLimbs : Limbs k F)
    (ab : Both (Limbs k) (Limbs k) (Lin F)) : Circuit F H (LimbsMulModOut k (Lin F)) :=
  limbsMulModLazyWith w mLimbs (limbsMul w cw) (limbsAdd w) ab

/-- Canonical non-native modular multiplication gadget verifying
`val(a) * val(b) = val(q) * val(m) + val(r)` with `w`-bit limb range checks on `(q, r)` and a
canonical remainder check `val(r) < val(m)` (`assertLimbsLessThanConst`).

Guards `limbsBoundedBool w mLimbs`, `limbsToNat w mLimbs ≠ 0`, and `2 ^ w ≤ PrimeField.modulus F`.
Parameterized by `mul'` and `add'` gadgets (docs/decisions.md, D12) so its proof composes purely
through `limbsMulSpec` and `limbsAddSpec`. -/
@[specialize] def limbsMulModWith (w : Nat) {k : Nat} (mLimbs : Limbs k F)
    (mul' : Both (Limbs k) (Limbs k) (Lin F) → Circuit F H (Limbs (2 * k) (Lin F)))
    (add' : Both (Limbs (2 * k)) (Limbs (2 * k)) (Lin F) →
      Circuit F H (LimbsAddOut (2 * k) (Lin F)))
    (ab : Both (Limbs k) (Limbs k) (Lin F)) : Circuit F H (LimbsMulModOut k (Lin F)) :=
  scope "limbsMulMod" do
    guard (limbsBoundedBool w mLimbs && limbsToNat w mLimbs != 0 &&
        2 ^ w ≤ PrimeField.modulus F)
      s!"limbsMulMod: modulus limbs must be < 2^{w}, non-zero, and 2^{w} ≤ modulus {PrimeField.modulus F}"
    let mNat := limbsToNat w mLimbs
    let qVec ← allocN k fun _ env =>
      let aVal := limbsToNat w (evalShape (In := Limbs k) env ab.1)
      let bVal := limbsToNat w (evalShape (In := Limbs k) env ab.2)
      let qVal := if mNat = 0 then 0 else (aVal * bVal) / mNat
      (natToLimbs (F := F) k w qVal).limbs
    let rVec ← allocN k fun _ env =>
      let aVal := limbsToNat w (evalShape (In := Limbs k) env ab.1)
      let bVal := limbsToNat w (evalShape (In := Limbs k) env ab.2)
      let rVal := if mNat = 0 then 0 else (aVal * bVal) % mNat
      (natToLimbs (F := F) k w rVal).limbs
    let q : Limbs k (Lin F) := ⟨qVec⟩
    let r : Limbs k (Lin F) := ⟨rVec⟩
    assertLimbsRange w q
    assertLimbsRange w r
    assertLimbsLessThanConst w mLimbs r
    let abProd ← mul' (ab.1, ab.2)
    let qmProd ← mul' (q, limbsConst mLimbs)
    let rExt : Limbs (2 * k) (Lin F) := limbsZeroExtend r
    let rhs ← add' (qmProd, rExt)
    assertEq rhs.carry 0 "mulMod rhs carry is zero"
    assertLimbsEq abProd rhs.sum
    pure ⟨q, r⟩

/-- Default canonical non-native modular multiplication gadget using `limbsMul w cw` and
`limbsAdd w`. -/
@[specialize] def limbsMulMod (w cw : Nat) {k : Nat} (mLimbs : Limbs k F)
    (ab : Both (Limbs k) (Limbs k) (Lin F)) : Circuit F H (LimbsMulModOut k (Lin F)) :=
  limbsMulModWith w mLimbs (limbsMul w cw) (limbsAdd w) ab

/-- Extract the `i`-th `w`-bit little-endian limb slice (`bits[i*w .. i*w + w)`). -/
def limbBitsSlice {α : Type} (k w : Nat) (bits : Vector α (k * w)) (i : Fin k) : Vector α w :=
  Vector.ofFn fun j : Fin w =>
    bits[i.val * w + j.val]'(by
      have h1 : i.val + 1 ≤ k := i.isLt
      calc i.val * w + j.val
          < i.val * w + w := Nat.add_lt_add_left j.isLt _
        _ = (i.val + 1) * w := by rw [Nat.succ_mul]
        _ ≤ k * w := Nat.mul_le_mul_right w h1)

/-- Zero-constraint linear recomposition of a `(k * w)`-bit vector (LSB-first) into `k` `w`-bit
limbs via `fromBitsLin` followed by zero-constraint `Lin.compact` (eliminating zero-padding and
duplicate tree overhead). -/
def limbsOfBitsLin (k w : Nat) (bits : Vector (Lin F) (k * w)) : Limbs k (Lin F) :=
  ⟨Vector.ofFn fun i : Fin k => Lin.compact (fromBitsLin (limbBitsSlice k w bits i))⟩

/-- Recompose a `(k * w)`-bit boolean vector (LSB-first) into `k` `w`-bit limbs (`0` constraints).
Guards `2 ^ w ≤ PrimeField.modulus F`. -/
@[specialize] def limbsOfBits (k w : Nat) (bits : Vector (Lin F) (k * w)) : Circuit F H (Limbs k (Lin F)) :=
  scope "limbsOfBits" do
    guard (2 ^ w ≤ PrimeField.modulus F)
      s!"limbsOfBits: 2^{w} exceeds field modulus {PrimeField.modulus F}"
    pure (limbsOfBitsLin k w bits)

/-- Recursive helper for `limbsToField`, computing `∑_{i < m} x[i] * (2^w)^i`. -/
def limbsToFieldAux (w : Nat) {k : Nat} (xs : Vector (Lin F) k) : (m : Nat) → m ≤ k → Lin F
  | 0, _ => 0
  | m + 1, hm =>
    limbsToFieldAux w xs m (Nat.le_of_succ_le hm) +
      .scale ((((2 ^ w) ^ m : Nat) : F)) xs[m]

/-- Zero-constraint linear recomposition `∑_{i < k} x[i] * (2^w)^i` of a `k`-limb integer into
a single field wire `Lin F`. -/
def limbsToField (w : Nat) {k : Nat} (x : Limbs k (Lin F)) : Lin F :=
  limbsToFieldAux w x.limbs k (Nat.le_refl k)

/-- Circuit wrapper around `limbsToField` (`0` constraints, `0` allocations). -/
@[specialize] def limbsToFieldGadget (w : Nat) {k : Nat} (x : Limbs k (Lin F)) : Circuit F H (Lin F) :=
  pure (limbsToField w x)

/-- Decompose a field element `x` into `k` little-endian `w`-bit limbs via canonical
`fullBits`-bit decomposition (`toBitsCanonical fullBits`) zero-padded to `k * w` bits followed by
`limbsOfBits`.

Guards `PrimeField.modulus F ≤ 2 ^ fullBits` (via `toBitsCanonical`) and
`2 ^ w ≤ PrimeField.modulus F` (via `limbsOfBits`). -/
@[specialize] def fieldToLimbs (k w fullBits : Nat) (_hle : fullBits ≤ k * w) (x : Lin F) :
    Circuit F H (Limbs k (Lin F)) :=
  scope "fieldToLimbs" do
    let bits ← toBitsCanonical fullBits x
    let padded : Vector (Lin F) (k * w) :=
      Vector.ofFn fun i : Fin (k * w) =>
        if h : i.val < fullBits then bits[i.val] else 0
    limbsOfBits k w padded

/-- Non-native modular reduction gadget for a `w`-bounded `k`-limb integer `x` modulo `mLimbs`,
returning canonical `r` with `val(r) = val(x) % val(m)`.

Guards `limbsBoundedBool w mLimbs`, `limbsToNat w mLimbs ≠ 0`, and `2 ^ w ≤ PrimeField.modulus F`.
Parameterized by `mul'` and `add'` gadgets (docs/decisions.md, D12) so its proof composes purely
through `limbsMulSpec` and `limbsAddSpec`. -/
@[specialize] def limbsReduceWith (w : Nat) {k : Nat} (mLimbs : Limbs k F)
    (mul' : Both (Limbs k) (Limbs k) (Lin F) → Circuit F H (Limbs (2 * k) (Lin F)))
    (add' : Both (Limbs (2 * k)) (Limbs (2 * k)) (Lin F) →
      Circuit F H (LimbsAddOut (2 * k) (Lin F)))
    (x : Limbs k (Lin F)) : Circuit F H (Limbs k (Lin F)) :=
  scope "limbsReduce" do
    guard (limbsBoundedBool w mLimbs && limbsToNat w mLimbs != 0 &&
        2 ^ w ≤ PrimeField.modulus F)
      s!"limbsReduce: modulus limbs must be < 2^{w}, non-zero, and 2^{w} ≤ modulus {PrimeField.modulus F}"
    let mNat := limbsToNat w mLimbs
    let qVec ← allocN k fun _ env =>
      let xVal := limbsToNat w (evalShape (In := Limbs k) env x)
      let qVal := if mNat = 0 then 0 else xVal / mNat
      (natToLimbs (F := F) k w qVal).limbs
    let rVec ← allocN k fun _ env =>
      let xVal := limbsToNat w (evalShape (In := Limbs k) env x)
      let rVal := if mNat = 0 then 0 else xVal % mNat
      (natToLimbs (F := F) k w rVal).limbs
    let q : Limbs k (Lin F) := ⟨qVec⟩
    let r : Limbs k (Lin F) := ⟨rVec⟩
    assertLimbsRange w q
    assertLimbsRange w r
    assertLimbsLessThanConst w mLimbs r
    let qmProd ← mul' (q, limbsConst mLimbs)
    let rExt : Limbs (2 * k) (Lin F) := limbsZeroExtend r
    let rhs ← add' (qmProd, rExt)
    assertEq rhs.carry 0 "reduce rhs carry is zero"
    assertLimbsEq (limbsZeroExtend x) rhs.sum
    pure r

/-- Default non-native modular reduction gadget using `limbsMul w cw` and `limbsAdd w`. -/
@[specialize] def limbsReduce (w cw : Nat) {k : Nat} (mLimbs : Limbs k F)
    (x : Limbs k (Lin F)) : Circuit F H (Limbs k (Lin F)) :=
  limbsReduceWith w mLimbs (limbsMul w cw) (limbsAdd w) x

/-- Non-native modular addition gadget computing `(a + b) % m` for `w`-bounded `k`-limb inputs
satisfying `val(a) + val(b) < 2 * val(m)` (in particular whenever `val(a) < val(m)` and
`val(b) < val(m)`).

Uses `add'` (typically `limbsAdd w`), a boolean-constrained quotient/borrow bit `qBit ∈ {0, 1}`
representing `(val(a) + val(b)) / val(m)`, constant-scaled `qBit * m`, and
`assertLimbsLessThanConst w mLimbs r`.

Guards `limbsBoundedBool w mLimbs`, `limbsToNat w mLimbs ≠ 0`, and `2 ^ w ≤ PrimeField.modulus F`.
Parameterized by `add'` (docs/decisions.md, D12) so its proof composes purely through `limbsAddSpec`. -/
@[specialize] def limbsAddModWith (w : Nat) {k : Nat} (mLimbs : Limbs k F)
    (add' : Both (Limbs k) (Limbs k) (Lin F) → Circuit F H (LimbsAddOut k (Lin F)))
    (ab : Both (Limbs k) (Limbs k) (Lin F)) : Circuit F H (Limbs k (Lin F)) :=
  scope "limbsAddMod" do
    guard (limbsBoundedBool w mLimbs && limbsToNat w mLimbs != 0 &&
        2 ^ w ≤ PrimeField.modulus F)
      s!"limbsAddMod: modulus limbs must be < 2^{w}, non-zero, and 2^{w} ≤ modulus {PrimeField.modulus F}"
    let mNat := limbsToNat w mLimbs
    let qBit ← alloc fun _ env =>
      let aVal := limbsToNat w (evalShape (In := Limbs k) env ab.1)
      let bVal := limbsToNat w (evalShape (In := Limbs k) env ab.2)
      if aVal + bVal < mNat then 0 else 1
    let rVec ← allocN k fun _ env =>
      let aVal := limbsToNat w (evalShape (In := Limbs k) env ab.1)
      let bVal := limbsToNat w (evalShape (In := Limbs k) env ab.2)
      let rVal := if mNat = 0 then 0 else (aVal + bVal) % mNat
      (natToLimbs (F := F) k w rVal).limbs
    let r : Limbs k (Lin F) := ⟨rVec⟩
    assertBool qBit "addMod quotient bit is boolean"
    assertLimbsRange w r
    assertLimbsLessThanConst w mLimbs r
    let qmLimbs : Limbs k (Lin F) := ⟨mLimbs.limbs.map fun l => .scale l qBit⟩
    let lhs ← add' (ab.1, ab.2)
    let rhs ← add' (qmLimbs, r)
    assertLimbsEq lhs.sum rhs.sum
    assertEq lhs.carry rhs.carry "addMod carry equality"
    pure r

/-- Default non-native modular addition gadget using `limbsAdd w`. -/
@[specialize] def limbsAddMod (w : Nat) {k : Nat} (mLimbs : Limbs k F)
    (ab : Both (Limbs k) (Limbs k) (Lin F)) : Circuit F H (Limbs k (Lin F)) :=
  limbsAddModWith w mLimbs (limbsAdd w) ab

/-- Non-native modular multiply-add gadget computing `(x₁ + r * x₂) % m` by composing a
`limbsMulModSpec w mLimbs` gadget (`mulMod'`) and a `limbsAddModSpec w mLimbs` gadget (`addMod'`)
(docs/decisions.md, D12). -/
@[specialize] def limbsMulAddModWith {k : Nat}
    (mulMod' : Both (Limbs k) (Limbs k) (Lin F) → Circuit F H (LimbsMulModOut k (Lin F)))
    (addMod' : Both (Limbs k) (Limbs k) (Lin F) → Circuit F H (Limbs k (Lin F)))
    (x₁ r x₂ : Limbs k (Lin F)) : Circuit F H (Limbs k (Lin F)) :=
  scope "limbsMulAddMod" do
    let prod ← mulMod' (r, x₂)
    addMod' (x₁, prod.rem)

/-- Default non-native modular multiply-add gadget computing `(x₁ + r * x₂) % m` using
`limbsMulMod w cw` and `limbsAddMod w`. -/
@[specialize] def limbsMulAddMod (w cw : Nat) {k : Nat} (mLimbs : Limbs k F)
    (x₁ r x₂ : Limbs k (Lin F)) : Circuit F H (Limbs k (Lin F)) :=
  limbsMulAddModWith (limbsMulMod w cw mLimbs) (limbsAddMod w mLimbs) x₁ r x₂

/-- Constant-scaled schoolbook column `∑_{i+j=t, i < m} mLimbs[j] * q[i]` (0 constraints). -/
def schoolbookColConstLinAux {k : Nat} (q : Limbs k (Lin F)) (mLimbs : Limbs k F) (t : Nat) :
    (m : Nat) → m ≤ k → Lin F
  | 0, _ => 0
  | m + 1, hm =>
    let prev := schoolbookColConstLinAux q mLimbs t m (Nat.le_of_succ_le hm)
    if h : m ≤ t ∧ t - m < k then
      prev + .scale mLimbs.limbs[t - m] q.limbs[m]
    else prev

/-- Constant-scaled schoolbook column `∑_{i+j=t} mLimbs[j] * q[i]` (0 constraints). -/
def schoolbookColConstLin {k : Nat} (q : Limbs k (Lin F)) (mLimbs : Limbs k F) (t : Nat) : Lin F :=
  schoolbookColConstLinAux q mLimbs t k (Nat.le_refl k)

/-- Positive column `t` of `x₁ + r * x₂` in-circuit. -/
@[specialize] def mulAddPosColGadget {k : Nat} (x₁ r x₂ : Limbs k (Lin F)) (t : Nat) : Circuit F H (Lin F) := do
  let prod ← schoolbookColGadget r x₂ t
  if h : t < k then
    pure (Lin.compact (prod + x₁.limbs[t]))
  else
    pure (Lin.compact prod)

/-- Negative column `t` of `(qLo + qHi * B^k) * m + rem` (0 constraints, pure linear). -/
def mulAddNegColLin {k : Nat} (mLimbs : Limbs k F) (qLo : Limbs k (Lin F)) (qHi : Lin F)
    (rem : Limbs k (Lin F)) (t : Nat) : Lin F :=
  let qm := schoolbookColConstLin qLo mLimbs t
  let qHiTerm : Lin F :=
    if h : k ≤ t ∧ t - k < k then .scale mLimbs.limbs[t - k] qHi else 0
  let remTerm : Lin F :=
    if h : t < k then rem.limbs[t] else 0
  Lin.compact (qm + qHiTerm + remTerm)

/-- Propagate shifted non-negative carries across the first `m` base-`2^(2w)` super-columns
`(2j, 2j+1)` of `x₁ + r * x₂ - (qLo + qHi * B^k) * m - rem = 0`.
Each carry `c'_j = c_j + O` is offset by `O = 2^(cw + 1)` and range-checked to `cw + 2` bits. -/
@[specialize] def mulAddSuperColCarryAux (w cw : Nat) {k : Nat} (mLimbs : Limbs k F)
    (x₁ r x₂ qLo : Limbs k (Lin F)) (qHi : Lin F) (rem : Limbs k (Lin F)) :
    (m : Nat) → Circuit F H (Lin F)
  | 0 => pure (.const (((2 ^ (cw + 1) : Nat) : F)))
  | m + 1 => do
    let cIn ← mulAddSuperColCarryAux w cw mLimbs x₁ r x₂ qLo qHi rem m
    let pos0 ← mulAddPosColGadget x₁ r x₂ (2 * m)
    let pos1 ← mulAddPosColGadget x₁ r x₂ (2 * m + 1)
    let baseNat : Nat := 2 ^ w
    let baseF : F := (baseNat : F)
    let b2Nat : Nat := 2 ^ (2 * w)
    let b2F : F := (b2Nat : F)
    let oNat : Nat := 2 ^ (cw + 1)
    let oF : F := (oNat : F)
    let ob2F : F := ((oNat * b2Nat : Nat) : F)
    let pSup := Lin.compact (pos0 + .scale baseF pos1)
    let nSup := Lin.compact (mulAddNegColLin mLimbs qLo qHi rem (2 * m) +
      .scale baseF (mulAddNegColLin mLimbs qLo qHi rem (2 * m + 1)))
    let cOut ← alloc fun _ env =>
      let lhs := PrimeField.toNat (pSup.eval env) + PrimeField.toNat (cIn.eval env) + oNat * b2Nat
      let rhs := PrimeField.toNat (nSup.eval env) + oNat
      (((lhs - rhs) / b2Nat : Nat) : F)
    assertRangeBits (cw + 2) cOut
    assertEq (pSup + cIn + .const ob2F) (nSup + .const oF + .scale b2F cOut)
      "mulAddMod super-column carry"
    pure cOut

/-- Fused single-pass grouped-carry non-native modular multiply-add gadget computing
`(x₁ + r * x₂) % m` when `1 ≤ k`, `1 ≤ w`, `k * 2^w ≤ 2^cw`, and `2^(2*w + cw + 3) ≤ modulus F`.
Verifies `x₁ + r * x₂ = (qLo + qHi * B^k) * m + rem` and `rem < m` directly in `k` base-`2^(2w)`
super-columns with `k - 1` shifted carries and zero `q * m` multiplication constraints.
For Pasta (`k = 4, w = 64, cw = 66`): ~845 constraints (vs ~4,300–5,000 for `limbsMulAddMod`). -/
@[specialize] def limbsMulAddModGrouped (w cw : Nat) {k : Nat} (mLimbs : Limbs k F)
    (x₁ r x₂ : Limbs k (Lin F)) : Circuit F H (Limbs k (Lin F)) :=
  scope "limbsMulAddModGrouped" do
    guard (1 ≤ k && 1 ≤ w && k * 2 ^ w ≤ 2 ^ cw &&
        2 ^ (2 * w + cw + 3) ≤ PrimeField.modulus F &&
        limbsBoundedBool w mLimbs && limbsToNat w mLimbs != 0)
      s!"limbsMulAddModGrouped: invalid parameters (k={k}, w={w}, cw={cw}, modulus={PrimeField.modulus F}) or invalid modulus limbs"
    let mNat := limbsToNat w mLimbs
    let bkNat := (2 ^ w) ^ k
    let qLoVec ← allocN k fun _ env =>
      let x1Val := limbsToNat w (evalShape (In := Limbs k) env x₁)
      let rVal := limbsToNat w (evalShape (In := Limbs k) env r)
      let x2Val := limbsToNat w (evalShape (In := Limbs k) env x₂)
      let qVal := if mNat = 0 then 0 else (x1Val + rVal * x2Val) / mNat
      (natToLimbs (F := F) k w (qVal % bkNat)).limbs
    let qHi ← alloc fun _ env =>
      let x1Val := limbsToNat w (evalShape (In := Limbs k) env x₁)
      let rVal := limbsToNat w (evalShape (In := Limbs k) env r)
      let x2Val := limbsToNat w (evalShape (In := Limbs k) env x₂)
      let qVal := if mNat = 0 then 0 else (x1Val + rVal * x2Val) / mNat
      ((qVal / bkNat : Nat) : F)
    let remVec ← allocN k fun _ env =>
      let x1Val := limbsToNat w (evalShape (In := Limbs k) env x₁)
      let rVal := limbsToNat w (evalShape (In := Limbs k) env r)
      let x2Val := limbsToNat w (evalShape (In := Limbs k) env x₂)
      let remVal := if mNat = 0 then 0 else (x1Val + rVal * x2Val) % mNat
      (natToLimbs (F := F) k w remVal).limbs
    let qLo : Limbs k (Lin F) := ⟨qLoVec⟩
    let rem : Limbs k (Lin F) := ⟨remVec⟩
    assertLimbsRange w qLo
    assertBool qHi "mulAddMod qHi is boolean"
    assertLimbsCanonicalFast w mLimbs rem
    let cPrev ← mulAddSuperColCarryAux w cw mLimbs x₁ r x₂ qLo qHi rem (k - 1)
    let pos0 ← mulAddPosColGadget x₁ r x₂ (2 * (k - 1))
    let pos1 ← mulAddPosColGadget x₁ r x₂ (2 * (k - 1) + 1)
    let baseNat : Nat := 2 ^ w
    let baseF : F := (baseNat : F)
    let b2Nat : Nat := 2 ^ (2 * w)
    let oNat : Nat := 2 ^ (cw + 1)
    let ob2F : F := ((oNat * b2Nat : Nat) : F)
    let oPlusOb2F : F := ((oNat + oNat * b2Nat : Nat) : F)
    let pSup := Lin.compact (pos0 + .scale baseF pos1)
    let nSup := Lin.compact (mulAddNegColLin mLimbs qLo qHi rem (2 * (k - 1)) +
      .scale baseF (mulAddNegColLin mLimbs qLo qHi rem (2 * (k - 1) + 1)))
    assertEq (pSup + cPrev + .const ob2F) (nSup + .const oPlusOb2F)
      "mulAddMod final super-column"
    pure rem

/-- Optimized non-native modular multiply-add gadget implementing the exact same
`limbsMulAddModSpec w mLimbs` as `limbsMulAddMod`: uses the fused grouped-carry polynomial
identity (`limbsMulAddModGrouped`) whenever `1 ≤ k` and `2^(2*w + cw + 3) ≤ modulus F` (true on
both Pasta fields), and falls back to `limbsMulAddMod` on small test fields. -/
@[specialize] def limbsMulAddModFast (w cw : Nat) {k : Nat} (mLimbs : Limbs k F)
    (x₁ r x₂ : Limbs k (Lin F)) : Circuit F H (Limbs k (Lin F)) :=
  if 1 ≤ k ∧ 1 ≤ w ∧ k * 2 ^ w ≤ 2 ^ cw ∧ 2 ^ (2 * w + cw + 3) ≤ PrimeField.modulus F then
    limbsMulAddModGrouped w cw mLimbs x₁ r x₂
  else
    limbsMulAddMod w cw mLimbs x₁ r x₂

end Gadgets

end Lurk
