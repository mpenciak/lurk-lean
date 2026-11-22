import Lurk.Gadgets.Basic
import Lurk.Gadgets.Curve

/-!
# Nova Relaxed R1CS folding verifier gadget

Implements the in-circuit non-interactive folding scheme (NIFS) verifier step of Nova
(Kothapalli–Setty–Tzialla, Section 4): given a running `RelaxedR1CSInstance` `(commW₁, commE₁, u₁, x₁)`,
a fresh `R1CSInstance` `(commW₂, x₂)`, a cross-term commitment `commT`, and a folding challenge
`r` (together with its `k`-bit little-endian decomposition `rBits`), produces the folded relaxed
instance:
- `commW' = commW₁ + [r] · commW₂`
- `commE' = commE₁ + [r] · commT`
- `u'     = u₁ + r`
- `x'     = x₁ + r · x₂`

Following docs/decisions.md (D12), `novaFoldWith` is parameterized by arbitrary `scalarMul'` and
`add'` curve gadgets so its verification depends only on their specs and never unfolds curve
internals. `novaFoldStrictWith` additionally enforces booleanity of `rBits` and recomposition
`∑ 2ⁱ · rBits[i] = r` in-circuit, preventing a malicious prover from supplying mismatched `r` and
`rBits`.
-/

namespace Lurk

/-- A relaxed R1CS instance `(commW, commE, u, x)` as used by Nova's folding verifier. -/
structure RelaxedR1CSInstance (α : Type) where
  commW : CurvePoint α
  commE : CurvePoint α
  u : α
  x : α
  deriving DecidableEq, Repr

instance : Shape RelaxedR1CSInstance where
  map f inst := ⟨Shape.map f inst.commW, Shape.map f inst.commE, f inst.u, f inst.x⟩

@[simp] theorem evalShape_relaxedR1CS {F : Type} [PrimeField F] (env : Env F)
    (inst : RelaxedR1CSInstance (Lin F)) :
    evalShape (In := RelaxedR1CSInstance) env inst =
      ⟨evalShape (In := CurvePoint) env inst.commW,
       evalShape (In := CurvePoint) env inst.commE,
       inst.u.eval env,
       inst.x.eval env⟩ := rfl

/-- A standard (non-relaxed) R1CS instance `(commW, x)` (`u = 1`, `commE = 𝒪`). -/
structure R1CSInstance (α : Type) where
  commW : CurvePoint α
  x : α
  deriving DecidableEq, Repr

instance : Shape R1CSInstance where
  map f inst := ⟨Shape.map f inst.commW, f inst.x⟩

@[simp] theorem evalShape_r1cs {F : Type} [PrimeField F] (env : Env F)
    (inst : R1CSInstance (Lin F)) :
    evalShape (In := R1CSInstance) env inst =
      ⟨evalShape (In := CurvePoint) env inst.commW, inst.x.eval env⟩ := rfl

/-- Input shape for Nova's folding verifier gadget: running relaxed instance, fresh instance,
cross-term commitment `commT`, scalar challenge `r`, and its `k` little-endian bits `rBits`. -/
structure NovaFoldInput (k : Nat) (α : Type) where
  running : RelaxedR1CSInstance α
  fresh : R1CSInstance α
  commT : CurvePoint α
  r : α
  rBits : Vector α k
  deriving DecidableEq, Repr

instance {k : Nat} : Shape (NovaFoldInput k) where
  map f inp :=
    ⟨Shape.map f inp.running,
     Shape.map f inp.fresh,
     Shape.map f inp.commT,
     f inp.r,
     inp.rBits.map f⟩

@[simp] theorem evalShape_novaFoldInput {F : Type} [PrimeField F] {k : Nat} (env : Env F)
    (inp : NovaFoldInput k (Lin F)) :
    evalShape (In := NovaFoldInput k) env inp =
      ⟨evalShape (In := RelaxedR1CSInstance) env inp.running,
       evalShape (In := R1CSInstance) env inp.fresh,
       evalShape (In := CurvePoint) env inp.commT,
       inp.r.eval env,
       inp.rBits.map (Lin.eval env)⟩ := rfl

section Native

variable {F : Type} [PrimeField F]

/-- Helper evaluating `∑_{i=0}^{m-1} 2^i * bits[i]` natively in `F`. -/
def bitsValueAux {k : Nat} (bits : Vector F k) : (m : Nat) → m ≤ k → F
  | 0, _ => 0
  | m + 1, hm => bitsValueAux bits m (Nat.le_of_succ_le hm) + ((2 ^ m : Nat) : F) * bits[m]

/-- Value `∑_{i=0}^{k-1} 2^i * bits[i]` in `F` of a little-endian bit vector. -/
def bitsValue {k : Nat} (bits : Vector F k) : F :=
  bitsValueAux bits k (Nat.le_refl k)

/-- Native Nova Relaxed R1CS folding step:
`commW' = commW₁ + [rBits] · commW₂`, `commE' = commE₁ + [rBits] · commT`,
`u' = u₁ + r`, `x' = x₁ + r · x₂`. -/
def novaFold {k : Nat} (inp : NovaFoldInput k F) : RelaxedR1CSInstance F where
  commW := pointAdd inp.running.commW (scalarMulBits inp.fresh.commW inp.rBits)
  commE := pointAdd inp.running.commE (scalarMulBits inp.commT inp.rBits)
  u := inp.running.u + inp.r
  x := inp.running.x + inp.r * inp.fresh.x

/-- Predicate: all four commitment curve points in a `NovaFoldInput` lie on `y² = x³ + b`. -/
def novaFoldOnCurve {k : Nat} (b : F) (inp : NovaFoldInput k F) : Prop :=
  onCurve b inp.running.commW ∧
  onCurve b inp.running.commE ∧
  onCurve b inp.fresh.commW ∧
  onCurve b inp.commT

end Native

section Gadgets

variable {F H : Type} [PrimeField F]

/-- Linear combination `∑_{i=0}^{m-1} 2^i * bits[i]` (0 constraints). -/
def bitsRecomposeAux {k : Nat} (bits : Vector (Lin F) k) : (m : Nat) → m ≤ k → Lin F
  | 0, _ => 0
  | m + 1, hm =>
    bitsRecomposeAux bits m (Nat.le_of_succ_le hm) + .scale (((2 ^ m : Nat) : F)) bits[m]

/-- Linear combination `∑_{i=0}^{k-1} 2^i * bits[i]` (0 constraints). -/
def bitsRecompose {k : Nat} (bits : Vector (Lin F) k) : Lin F :=
  bitsRecomposeAux bits k (Nat.le_refl k)

/-- Constrain the first `m` entries of `bits` to be boolean (`0` or `1`). `m` constraints. -/
def assertBitsBoolAux {k : Nat} (bits : Vector (Lin F) k) :
    (m : Nat) → m ≤ k → Circuit F H Unit
  | 0, _ => pure ()
  | m + 1, hm => do
    assertBitsBoolAux bits m (Nat.le_of_succ_le hm)
    assertBool bits[m] "challenge bit is boolean"

/-- Constrain every entry of `bits` to be boolean (`0` or `1`). `k` constraints. -/
def assertBitsBool {k : Nat} (bits : Vector (Lin F) k) : Circuit F H Unit :=
  scope "assertBitsBool" (assertBitsBoolAux bits k (Nat.le_refl k))

/-- Nova Relaxed R1CS folding verifier gadget, parameterized by curve scalar-mul and point-add
gadgets (docs/decisions.md, D12).

Assumes the caller has already constrained `rBits` to be the boolean bit-decomposition of `r`
and all commitment `isInf` flags to be boolean (see `novaFoldStrictWith` for the self-contained
variant that enforces `rBits` booleanity and recomposition to `r` in-circuit).

With standard curve gadgets: `62 * k + 39` constraints, `62 * k + 39` allocations. -/
def novaFoldWith {k : Nat}
    (scalarMul' : ScalarMulInput k (Lin F) → Circuit F H (CurvePoint (Lin F)))
    (add' : Both CurvePoint CurvePoint (Lin F) → Circuit F H (CurvePoint (Lin F)))
    (inp : NovaFoldInput k (Lin F)) : Circuit F H (RelaxedR1CSInstance (Lin F)) :=
  scope "novaFold" do
    let rCommW2 ← scalarMul' ⟨inp.fresh.commW, inp.rBits⟩
    let commW' ← add' (inp.running.commW, rCommW2)
    let rCommT ← scalarMul' ⟨inp.commT, inp.rBits⟩
    let commE' ← add' (inp.running.commE, rCommT)
    let u' : Lin F := inp.running.u + inp.r
    let rx2 ← mul inp.r inp.fresh.x
    let x' : Lin F := inp.running.x + rx2
    pure ⟨commW', commE', u', x'⟩

/-- Default Nova folding verifier gadget instantiated with `scalarMulBitsGadget` and
`pointAddGadget`. `62 * k + 39` constraints, `62 * k + 39` allocations. -/
def novaFoldGadget {k : Nat} (inp : NovaFoldInput k (Lin F)) :
    Circuit F H (RelaxedR1CSInstance (Lin F)) :=
  novaFoldWith scalarMulBitsGadget pointAddGadget inp

/-- Self-contained Nova folding verifier gadget that additionally enforces booleanity of every
challenge bit in `rBits` and recomposition `∑ 2ⁱ · rBits[i] = r` in-circuit.
With standard curve gadgets: `63 * k + 40` constraints, `62 * k + 39` allocations. -/
def novaFoldStrictWith {k : Nat}
    (scalarMul' : ScalarMulInput k (Lin F) → Circuit F H (CurvePoint (Lin F)))
    (add' : Both CurvePoint CurvePoint (Lin F) → Circuit F H (CurvePoint (Lin F)))
    (inp : NovaFoldInput k (Lin F)) : Circuit F H (RelaxedR1CSInstance (Lin F)) :=
  scope "novaFoldStrict" do
    assertBitsBool inp.rBits
    assertEq (bitsRecompose inp.rBits) inp.r "challenge bits recompose to r"
    novaFoldWith scalarMul' add' inp

/-- Default strict Nova folding verifier gadget. `63 * k + 40` constraints, `62 * k + 39` allocs. -/
def novaFoldStrictGadget {k : Nat} (inp : NovaFoldInput k (Lin F)) :
    Circuit F H (RelaxedR1CSInstance (Lin F)) :=
  novaFoldStrictWith scalarMulBitsGadget pointAddGadget inp

end Gadgets

end Lurk
