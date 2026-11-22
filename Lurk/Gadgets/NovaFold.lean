module

public import Lurk.Gadgets.Basic
public import Lurk.Gadgets.Bits
public import Lurk.Gadgets.Curve
public import Lurk.Gadgets.Transcript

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

@[expose] public section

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

/-! ## End-to-End Nova NIFS Verifier (`Transcript` + `toBitsStrict` + `novaFold`) -/

/-- Input to the end-to-end Nova NIFS verifier: running relaxed instance, fresh R1CS instance,
and cross-term commitment `commT`. The folding challenge scalar `r` is derived in-circuit via
a Poseidon-sponge Fiat-Shamir `Transcript`. -/
structure NovaNIFSInput (α : Type) where
  running : RelaxedR1CSInstance α
  fresh : R1CSInstance α
  commT : CurvePoint α
  deriving DecidableEq, Repr

instance : Shape NovaNIFSInput where
  map f inp := ⟨Shape.map f inp.running, Shape.map f inp.fresh, Shape.map f inp.commT⟩

@[simp] theorem evalShape_novaNIFSInput {F : Type} [PrimeField F] (env : Env F)
    (inp : NovaNIFSInput (Lin F)) :
    evalShape (In := NovaNIFSInput) env inp =
      ⟨evalShape (In := RelaxedR1CSInstance) env inp.running,
       evalShape (In := R1CSInstance) env inp.fresh,
       evalShape (In := CurvePoint) env inp.commT⟩ := rfl

section NativeNIFS

variable {F : Type} [PrimeField F]

/-- Absorb a `NovaNIFSInput` (`running`, `fresh`, `commT`) into a fresh duplex transcript and
squeeze the full-field Fiat-Shamir challenge scalar `rFull`. -/
def novaNIFSChallengeWith {rate : Nat} (hr : 0 < rate)
    (perm : Vector F (rate + 1) → Vector F (rate + 1)) (domainTag : F)
    (inp : NovaNIFSInput F) : F :=
  let st0 := Transcript.init (rate := rate) domainTag
  let st1 := Transcript.absorbPointWith hr perm st0 inp.running.commW
  let st2 := Transcript.absorbPointWith hr perm st1 inp.running.commE
  let st3 := Transcript.absorbFieldWith hr perm st2 inp.running.u
  let st4 := Transcript.absorbFieldWith hr perm st3 inp.running.x
  let st5 := Transcript.absorbPointWith hr perm st4 inp.fresh.commW
  let st6 := Transcript.absorbFieldWith hr perm st5 inp.fresh.x
  let st7 := Transcript.absorbPointWith hr perm st6 inp.commT
  (Transcript.squeezeFieldWith hr perm st7).1

/-- End-to-end native Nova NIFS verifier: derives the Fiat-Shamir challenge via `Transcript`,
truncates to its low `challBits` canonical bits (`128` in Nova), and folds the instances. -/
def novaNIFSVerifyWith {rate : Nat} (hr : 0 < rate)
    (perm : Vector F (rate + 1) → Vector F (rate + 1)) (domainTag : F)
    (challBits : Nat) (inp : NovaNIFSInput F) : RelaxedR1CSInstance F :=
  let rFull := novaNIFSChallengeWith hr perm domainTag inp
  let rNat := PrimeField.toNat rFull
  let rBits : Vector F challBits :=
    Vector.ofFn fun i : Fin challBits => if rNat.testBit i.val then 1 else 0
  let rLo : F := bitsValue rBits
  novaFold ⟨inp.running, inp.fresh, inp.commT, rLo, rBits⟩

/-- Concrete Poseidon-backed native Nova NIFS verifier. -/
def novaNIFSVerify {rate : Nat} (hr : 0 < rate) (params : PoseidonParams F (rate + 1))
    (domainTag : F) (challBits : Nat) (inp : NovaNIFSInput F) : RelaxedR1CSInstance F :=
  novaNIFSVerifyWith hr (poseidonPerm params) domainTag challBits inp

/-- Predicate: all four commitment curve points in a `NovaNIFSInput` lie on `y² = x³ + b`. -/
def novaNIFSOnCurve (b : F) (inp : NovaNIFSInput F) : Prop :=
  onCurve b inp.running.commW ∧
  onCurve b inp.running.commE ∧
  onCurve b inp.fresh.commW ∧
  onCurve b inp.commT

end NativeNIFS

section GadgetsNIFS

variable {F H : Type} [PrimeField F]

/-- Derive the full-field Fiat-Shamir challenge scalar `rFull` in-circuit by absorbing
`running` (`commW`, `commE`, `u`, `x`), `fresh` (`commW`, `x`), and `commT` into a fresh
duplex sponge `Transcript` parameterized by `perm'`. -/
def novaNIFSChallengeGadgetWith {rate : Nat} (hr : 0 < rate) (domainTag : F)
    (perm' : Vector (Lin F) (rate + 1) → Circuit F H (Vector (Lin F) (rate + 1)))
    (inp : NovaNIFSInput (Lin F)) : Circuit F H (Lin F) :=
  scope "novaNIFSChallenge" do
    let st0 := Transcript.initLin (rate := rate) domainTag
    let st1 ← Transcript.absorbPointGadgetWith hr perm' st0 inp.running.commW
    let st2 ← Transcript.absorbPointGadgetWith hr perm' st1 inp.running.commE
    let st3 ← Transcript.absorbFieldGadgetWith hr perm' st2 inp.running.u
    let st4 ← Transcript.absorbFieldGadgetWith hr perm' st3 inp.running.x
    let st5 ← Transcript.absorbPointGadgetWith hr perm' st4 inp.fresh.commW
    let st6 ← Transcript.absorbFieldGadgetWith hr perm' st5 inp.fresh.x
    let st7 ← Transcript.absorbPointGadgetWith hr perm' st6 inp.commT
    let (rFull, _) ← Transcript.squeezeFieldGadgetWith hr perm' st7
    pure rFull

/-- End-to-end Nova NIFS verifier circuit, compositionally parameterized over:
- `perm'`: sponge permutation gadget (e.g. `poseidonPermCompactGadget params`)
- `toBitsStrict'`: canonical full-width bit-decomposition gadget (`toBitsStrict fullBits p`)
- `scalarMul'` & `add'`: curve scalar-multiplication and complete point-addition gadgets.

Absorbs `running` (`commW`, `commE`, `u`, `x`), `fresh` (`commW`, `x`), and `commT` into a
Poseidon `Transcript`, squeezes the challenge `rFull`, decomposes `rFull` into `fullBits`
canonical bits, takes the low `challBits` bits (`rBits`), materializes `rLo = fromBitsLin rBits`
(1 constraint, avoiding `Lin` duplication in `u'` and `x'`), and folds via `novaFoldWith`. -/
def novaNIFSVerifyGadgetWith {rate : Nat} (hr : 0 < rate) (domainTag : F)
    (fullBits challBits : Nat) (hle : challBits ≤ fullBits)
    (perm' : Vector (Lin F) (rate + 1) → Circuit F H (Vector (Lin F) (rate + 1)))
    (toBitsStrict' : Lin F → Circuit F H (Vector (Lin F) fullBits))
    (scalarMul' : ScalarMulInput challBits (Lin F) → Circuit F H (CurvePoint (Lin F)))
    (add' : Both CurvePoint CurvePoint (Lin F) → Circuit F H (CurvePoint (Lin F)))
    (inp : NovaNIFSInput (Lin F)) : Circuit F H (RelaxedR1CSInstance (Lin F)) :=
  scope "novaNIFSVerify" do
    let rFull ← novaNIFSChallengeGadgetWith hr domainTag perm' inp
    let rAllBits ← toBitsStrict' rFull
    let rBits : Vector (Lin F) challBits :=
      Vector.ofFn fun i : Fin challBits => rAllBits[i.val]'(Nat.lt_of_lt_of_le i.isLt hle)
    let rLo ← materialize (fromBitsLin rBits) "challenge r_lo"
    novaFoldWith scalarMul' add' ⟨inp.running, inp.fresh, inp.commT, rLo, rBits⟩

/-- Concrete end-to-end Nova NIFS verifier backed by zero-extra-constraint `Lin.compact` Poseidon
(`poseidonPermCompactGadget`), `toBitsStrict fullBits bound`, `scalarMulBitsGadget`, and
`pointAddGadget`. -/
def novaNIFSVerifyCompact {rate : Nat} (hr : 0 < rate)
    (params : PoseidonParams F (rate + 1)) (domainTag : F)
    (fullBits bound challBits : Nat) (hle : challBits ≤ fullBits)
    (inp : NovaNIFSInput (Lin F)) : Circuit F H (RelaxedR1CSInstance (Lin F)) :=
  novaNIFSVerifyGadgetWith hr domainTag fullBits challBits hle
    (poseidonPermCompactGadget params)
    (toBitsStrict fullBits bound)
    scalarMulBitsGadget
    pointAddGadget
    inp

end GadgetsNIFS

end Lurk
