module

public import Lurk.Gadgets.Basic
public import Lurk.Gadgets.Bits
public import Lurk.Gadgets.Curve
public import Lurk.Gadgets.NonNative
public import Lurk.Gadgets.Transcript

/-!
# Nova Relaxed R1CS folding verifier gadgets

Two verifier circuits live here. They are deliberately separate (D17, AUD-1).

## Single-field verifier (the abstract NIFS verifier of Nova §4)

`novaFold`, `novaFoldWith`, `novaFoldStrictWith`, and `novaNIFSVerifyWith` /
`novaNIFSVerifyGadgetWith` / `novaNIFSVerifyCompact` (plus their `Checked` variants) implement the
in-circuit non-interactive folding scheme (NIFS) verifier step of Nova (Kothapalli–Setty–Tzialla,
Section 4), which is stated over ONE field: given a running `RelaxedR1CSInstance`
`(commW₁, commE₁, u₁, x₁)`, a fresh `R1CSInstance` `(commW₂, x₂)`, a cross-term commitment `commT`,
and a folding challenge `r` (together with its little-endian bit decomposition `rBits`), it
produces the folded relaxed instance:
- `commW' = commW₁ + [r] · commW₂`
- `commE' = commE₁ + [r] · commT`
- `u'     = u₁ + r`
- `x'     = x₁ + r · x₂`

with ALL arithmetic in the circuit's own field `F`. This is the right specification of the
abstract scheme, but it is NOT the verifier circuit on the Pallas/Vesta cycle: there `u` and `x`
belong to the OTHER curve's scalar field, whose modulus differs from `modulus F`, so `x₁ + r · x₂`
reduced modulo `modulus F` is not the folded instance.

## Cycle-aware verifier (`cycleNova*`, D17)

`cycleNovaFold`, `cycleNovaFoldWith`, `cycleNovaNIFSVerifyWith` /
`cycleNovaNIFSVerifyGadgetWith` / `cycleNovaNIFSVerifyCompact` (plus `Checked` variants) implement
the folding verifier on the cycle: the commitments and `u` are folded natively in `F`
(`u' = u₁ + r`, with an explicit no-wrap condition, `cycleNovaFoldNoWrap`), while the `arity`
public inputs `x` (default `2`: Nova's `(z₀, zᵢ)` hashes) are non-native `Limbs k` integers folded
modulo an explicit second modulus `m` (the other Pasta curve's scalar field order):
`x'[j] = (x₁[j] + r · x₂[j]) mod m`, via `limbsMulAddMod`.

Following docs/decisions.md (D12), every gadget is parameterized by its child gadgets
(`scalarMul'`, `add'`, `mulAddMod'`, …) so its verification depends only on their specs and never
unfolds curve or non-native internals. `novaFoldStrictWith` additionally enforces booleanity of
`rBits` and recomposition `∑ 2ⁱ · rBits[i] = r` in-circuit, preventing a malicious prover from
supplying mismatched `r` and `rBits`.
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

/-- Input to the end-to-end Nova NIFS verifier: public-parameter digest `ppDigest`, running
relaxed instance, fresh R1CS instance, and cross-term commitment `commT`. The folding challenge
scalar `r` is derived in-circuit via a SAFE pattern-bound Poseidon-sponge Fiat-Shamir `Transcript`
that absorbs `ppDigest` first (D18), binding the challenge to the public parameters / R1CS shape
being folded. -/
structure NovaNIFSInput (α : Type) where
  ppDigest : α
  running : RelaxedR1CSInstance α
  fresh : R1CSInstance α
  commT : CurvePoint α
  deriving DecidableEq, Repr

instance : Shape NovaNIFSInput where
  map f inp :=
    ⟨f inp.ppDigest, Shape.map f inp.running, Shape.map f inp.fresh, Shape.map f inp.commT⟩

@[simp] theorem evalShape_novaNIFSInput {F : Type} [PrimeField F] (env : Env F)
    (inp : NovaNIFSInput (Lin F)) :
    evalShape (In := NovaNIFSInput) env inp =
      ⟨inp.ppDigest.eval env,
       evalShape (In := RelaxedR1CSInstance) env inp.running,
       evalShape (In := R1CSInstance) env inp.fresh,
       evalShape (In := CurvePoint) env inp.commT⟩ := rfl

section NativeNIFS

variable {F : Type} [PrimeField F]

/-- Absorb a `NovaNIFSInput` (`ppDigest`, `running`, `fresh`, `commT`; 16 field elements) into a
fresh SAFE pattern-bound duplex transcript (`DomainTag.novaNIFSIOPattern`,
`DomainTag.novaNIFSDomainSep`) and squeeze the full-field Fiat-Shamir challenge scalar `rFull`.
`ppDigest` is absorbed FIRST. -/
def novaNIFSChallengeWith {rate : Nat} (hr : 0 < rate)
    (perm : Vector F (rate + 1) → Vector F (rate + 1))
    (inp : NovaNIFSInput F) : F :=
  let st0 := Transcript.initPattern (rate := rate) DomainTag.novaNIFSIOPattern
    DomainTag.novaNIFSDomainSep
  let st1 := Transcript.absorbFieldWith hr perm st0 inp.ppDigest
  let st2 := Transcript.absorbPointWith hr perm st1 inp.running.commW
  let st3 := Transcript.absorbPointWith hr perm st2 inp.running.commE
  let st4 := Transcript.absorbFieldWith hr perm st3 inp.running.u
  let st5 := Transcript.absorbFieldWith hr perm st4 inp.running.x
  let st6 := Transcript.absorbPointWith hr perm st5 inp.fresh.commW
  let st7 := Transcript.absorbFieldWith hr perm st6 inp.fresh.x
  let st8 := Transcript.absorbPointWith hr perm st7 inp.commT
  (Transcript.squeezeFieldWith hr perm st8).1

/-- End-to-end native single-field Nova NIFS verifier (the abstract verifier of Nova §4; see
`cycleNovaNIFSVerifyWith` for the Pallas/Vesta cycle verifier, D17): derives the Fiat-Shamir
challenge via the SAFE `Transcript`, truncates to its low `challBits` canonical bits (`128` in
Nova), and folds the instances. -/
def novaNIFSVerifyWith {rate : Nat} (hr : 0 < rate)
    (perm : Vector F (rate + 1) → Vector F (rate + 1))
    (challBits : Nat) (inp : NovaNIFSInput F) : RelaxedR1CSInstance F :=
  let rFull := novaNIFSChallengeWith hr perm inp
  let rNat := PrimeField.toNat rFull
  let rBits : Vector F challBits :=
    Vector.ofFn fun i : Fin challBits => if rNat.testBit i.val then 1 else 0
  let rLo : F := bitsValue rBits
  novaFold ⟨inp.running, inp.fresh, inp.commT, rLo, rBits⟩

/-- Concrete Poseidon-backed native Nova NIFS verifier. -/
def novaNIFSVerify {rate : Nat} (hr : 0 < rate) (params : PoseidonParams F (rate + 1))
    (challBits : Nat) (inp : NovaNIFSInput F) : RelaxedR1CSInstance F :=
  novaNIFSVerifyWith hr (poseidonPerm params) challBits inp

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
`ppDigest`, `running` (`commW`, `commE`, `u`, `x`), `fresh` (`commW`, `x`), and `commT` into a
fresh SAFE pattern-bound duplex sponge `Transcript` (`DomainTag.novaNIFSIOPattern`,
`DomainTag.novaNIFSDomainSep`) parameterized by `perm'`. -/
def novaNIFSChallengeGadgetWith {rate : Nat} (hr : 0 < rate)
    (perm' : Vector (Lin F) (rate + 1) → Circuit F H (Vector (Lin F) (rate + 1)))
    (inp : NovaNIFSInput (Lin F)) : Circuit F H (Lin F) :=
  scope "novaNIFSChallenge" do
    let st0 := Transcript.initPatternLin (rate := rate) DomainTag.novaNIFSIOPattern
      DomainTag.novaNIFSDomainSep
    let st1 ← Transcript.absorbFieldGadgetWith hr perm' st0 inp.ppDigest
    let st2 ← Transcript.absorbPointGadgetWith hr perm' st1 inp.running.commW
    let st3 ← Transcript.absorbPointGadgetWith hr perm' st2 inp.running.commE
    let st4 ← Transcript.absorbFieldGadgetWith hr perm' st3 inp.running.u
    let st5 ← Transcript.absorbFieldGadgetWith hr perm' st4 inp.running.x
    let st6 ← Transcript.absorbPointGadgetWith hr perm' st5 inp.fresh.commW
    let st7 ← Transcript.absorbFieldGadgetWith hr perm' st6 inp.fresh.x
    let st8 ← Transcript.absorbPointGadgetWith hr perm' st7 inp.commT
    let (rFull, _) ← Transcript.squeezeFieldGadgetWith hr perm' st8
    pure rFull

/-- End-to-end single-field Nova NIFS verifier circuit (the abstract verifier of Nova §4; see
`cycleNovaNIFSVerifyGadgetWith` for the Pallas/Vesta cycle verifier, D17), compositionally
parameterized over:
- `perm'`: sponge permutation gadget (e.g. `poseidonPermCompactGadget params`)
- `toBitsStrict'`: canonical full-width bit-decomposition gadget (`toBitsStrict fullBits p`)
- `scalarMul'` & `add'`: curve scalar-multiplication and complete point-addition gadgets.

Absorbs `ppDigest`, `running` (`commW`, `commE`, `u`, `x`), `fresh` (`commW`, `x`), and `commT`
into a SAFE pattern-bound Poseidon `Transcript`, squeezes the challenge `rFull`, decomposes `rFull`
into `fullBits` canonical bits, takes the low `challBits` bits (`rBits`), materializes
`rLo = fromBitsLin rBits` (1 constraint, avoiding `Lin` duplication in `u'` and `x'`), and folds
via `novaFoldWith`.

**Caller obligations (unchecked verifier).** This gadget checks NONE of its input points. The
surrounding circuit owes `assertOnCurve b` (which also enforces the canonical infinity encoding
and boolean `isInf`) for:
- `inp.fresh.commW` and `inp.commT`, which are supplied by the prover; and
- `inp.running.commW` and `inp.running.commE`, unless they are already known to be valid, e.g.
  because they are the output of a previous verified fold (`onCurve_novaNIFSVerifyWith`).
`novaNIFSVerifyCheckedWith` enforces the first two obligations itself. The only fact the
specification of this gadget needs is booleanity of every `isInf` flag (`novaNIFSPointsValid`). -/
def novaNIFSVerifyGadgetWith {rate : Nat} (hr : 0 < rate)
    (fullBits challBits : Nat) (hle : challBits ≤ fullBits)
    (perm' : Vector (Lin F) (rate + 1) → Circuit F H (Vector (Lin F) (rate + 1)))
    (toBitsStrict' : Lin F → Circuit F H (Vector (Lin F) fullBits))
    (scalarMul' : ScalarMulInput challBits (Lin F) → Circuit F H (CurvePoint (Lin F)))
    (add' : Both CurvePoint CurvePoint (Lin F) → Circuit F H (CurvePoint (Lin F)))
    (inp : NovaNIFSInput (Lin F)) : Circuit F H (RelaxedR1CSInstance (Lin F)) :=
  scope "novaNIFSVerify" do
    let rFull ← novaNIFSChallengeGadgetWith hr perm' inp
    let rAllBits ← toBitsStrict' rFull
    let rBits : Vector (Lin F) challBits :=
      Vector.ofFn fun i : Fin challBits => rAllBits[i.val]'(Nat.lt_of_lt_of_le i.isLt hle)
    let rLo ← materialize (fromBitsLin rBits) "challenge r_lo"
    novaFoldWith scalarMul' add' ⟨inp.running, inp.fresh, inp.commT, rLo, rBits⟩

/-- Checked end-to-end single-field Nova NIFS verifier: first asserts `assertOnCurve'` (on-curve,
canonical infinity, boolean `isInf`) for the prover-supplied `inp.fresh.commW` and `inp.commT`,
then runs `novaNIFSVerifyGadgetWith`.

**Caller obligations.** `inp.running.commW` and `inp.running.commE` are NOT checked here (they are
the running instance carried between folds, valid by induction from the previous verified fold, or
from the base case); the surrounding circuit owes `assertOnCurve b` for them unless that invariant
is established elsewhere. The specification therefore assumes `onCurve b` of the running
commitments only, and nothing about `fresh.commW` or `commT`. -/
def novaNIFSVerifyCheckedWith {rate : Nat} (hr : 0 < rate)
    (fullBits challBits : Nat) (hle : challBits ≤ fullBits)
    (assertOnCurve' : CurvePoint (Lin F) → Circuit F H Unit)
    (perm' : Vector (Lin F) (rate + 1) → Circuit F H (Vector (Lin F) (rate + 1)))
    (toBitsStrict' : Lin F → Circuit F H (Vector (Lin F) fullBits))
    (scalarMul' : ScalarMulInput challBits (Lin F) → Circuit F H (CurvePoint (Lin F)))
    (add' : Both CurvePoint CurvePoint (Lin F) → Circuit F H (CurvePoint (Lin F)))
    (inp : NovaNIFSInput (Lin F)) : Circuit F H (RelaxedR1CSInstance (Lin F)) :=
  scope "novaNIFSVerifyChecked" do
    assertOnCurve' inp.fresh.commW
    assertOnCurve' inp.commT
    novaNIFSVerifyGadgetWith hr fullBits challBits hle perm' toBitsStrict' scalarMul' add' inp

/-- Concrete end-to-end Nova NIFS verifier backed by zero-extra-constraint `Lin.compact` Poseidon
(`poseidonPermCompactGadget`), canonical `toBitsCanonical fullBits`, `scalarMulBitsGadget`, and
`pointAddGadget`. Unchecked: see `novaNIFSVerifyGadgetWith` for the `assertOnCurve b` obligations
that the caller owes (`fresh.commW`, `commT`, and, unless established by induction,
`running.commW` / `running.commE`); `novaNIFSVerifyCheckedCompact` enforces the prover-supplied two
itself. -/
def novaNIFSVerifyCompact {rate : Nat} (hr : 0 < rate)
    (params : PoseidonParams F (rate + 1))
    (fullBits challBits : Nat) (hle : challBits ≤ fullBits)
    (inp : NovaNIFSInput (Lin F)) : Circuit F H (RelaxedR1CSInstance (Lin F)) :=
  novaNIFSVerifyGadgetWith hr fullBits challBits hle
    (poseidonPermCompactGadget params)
    (toBitsCanonical fullBits)
    scalarMulBitsGadget
    pointAddGadget
    inp

/-- Checked concrete end-to-end Nova NIFS verifier: `novaNIFSVerifyCompact` preceded by
`assertOnCurve b` on the prover-supplied `inp.fresh.commW` and `inp.commT` (14 extra constraints).
The caller still owes `onCurve b` for `inp.running.commW` and `inp.running.commE`. -/
def novaNIFSVerifyCheckedCompact {rate : Nat} (hr : 0 < rate)
    (params : PoseidonParams F (rate + 1)) (b : F)
    (fullBits challBits : Nat) (hle : challBits ≤ fullBits)
    (inp : NovaNIFSInput (Lin F)) : Circuit F H (RelaxedR1CSInstance (Lin F)) :=
  novaNIFSVerifyCheckedWith hr fullBits challBits hle
    (assertOnCurve b)
    (poseidonPermCompactGadget params)
    (toBitsCanonical fullBits)
    scalarMulBitsGadget
    pointAddGadget
    inp

end GadgetsNIFS

/-! ## Cycle-aware Nova folding verifier (D17, AUD-1) -/

/-- A relaxed R1CS instance on the Pallas/Vesta cycle: commitments and `u` live in the circuit's
field, while the `arity` public inputs `x` are non-native `k`-limb integers (the scalar field of
the other curve). -/
structure CycleRelaxedR1CSInstance (arity k : Nat) (α : Type) where
  commW : CurvePoint α
  commE : CurvePoint α
  u : α
  x : Vector (Limbs k α) arity
  deriving DecidableEq, Repr

instance {arity k : Nat} : Shape (CycleRelaxedR1CSInstance arity k) where
  map f inst :=
    ⟨Shape.map f inst.commW, Shape.map f inst.commE, f inst.u,
     inst.x.map (Shape.map (T := Limbs k) f)⟩

@[simp] theorem evalShape_cycleRelaxedR1CS {F : Type} [PrimeField F] {arity k : Nat}
    (env : Env F) (inst : CycleRelaxedR1CSInstance arity k (Lin F)) :
    evalShape (In := CycleRelaxedR1CSInstance arity k) env inst =
      ⟨evalShape (In := CurvePoint) env inst.commW,
       evalShape (In := CurvePoint) env inst.commE,
       inst.u.eval env,
       inst.x.map (evalShape (In := Limbs k) env)⟩ := rfl

/-- A standard (non-relaxed) R1CS instance on the cycle: commitment `commW` and `arity` non-native
`k`-limb public inputs `x`. -/
structure CycleR1CSInstance (arity k : Nat) (α : Type) where
  commW : CurvePoint α
  x : Vector (Limbs k α) arity
  deriving DecidableEq, Repr

instance {arity k : Nat} : Shape (CycleR1CSInstance arity k) where
  map f inst := ⟨Shape.map f inst.commW, inst.x.map (Shape.map (T := Limbs k) f)⟩

@[simp] theorem evalShape_cycleR1CS {F : Type} [PrimeField F] {arity k : Nat} (env : Env F)
    (inst : CycleR1CSInstance arity k (Lin F)) :
    evalShape (In := CycleR1CSInstance arity k) env inst =
      ⟨evalShape (In := CurvePoint) env inst.commW,
       inst.x.map (evalShape (In := Limbs k) env)⟩ := rfl

/-- Input shape for the cycle-aware folding step: running and fresh instances, cross-term
commitment `commT`, the native challenge `r` with its `chBits` little-endian bits `rBits` (for the
commitment scalar multiplications and `u' = u₁ + r`), and the same challenge as non-native limbs
`rLimbs` (for the `x` fold). -/
structure CycleNovaFoldInput (arity k chBits : Nat) (α : Type) where
  running : CycleRelaxedR1CSInstance arity k α
  fresh : CycleR1CSInstance arity k α
  commT : CurvePoint α
  r : α
  rBits : Vector α chBits
  rLimbs : Limbs k α
  deriving DecidableEq, Repr

instance {arity k chBits : Nat} : Shape (CycleNovaFoldInput arity k chBits) where
  map f inp :=
    ⟨Shape.map f inp.running, Shape.map f inp.fresh, Shape.map f inp.commT, f inp.r,
     inp.rBits.map f, Shape.map f inp.rLimbs⟩

@[simp] theorem evalShape_cycleNovaFoldInput {F : Type} [PrimeField F] {arity k chBits : Nat}
    (env : Env F) (inp : CycleNovaFoldInput arity k chBits (Lin F)) :
    evalShape (In := CycleNovaFoldInput arity k chBits) env inp =
      ⟨evalShape (In := CycleRelaxedR1CSInstance arity k) env inp.running,
       evalShape (In := CycleR1CSInstance arity k) env inp.fresh,
       evalShape (In := CurvePoint) env inp.commT,
       inp.r.eval env,
       inp.rBits.map (Lin.eval env),
       evalShape (In := Limbs k) env inp.rLimbs⟩ := rfl

/-- Input to the end-to-end cycle-aware NIFS verifier: public-parameter digest `ppDigest`, running
instance, fresh instance and cross-term commitment `commT`. The challenge is derived in-circuit
from a SAFE pattern-bound transcript absorbing exactly these `14 + 2 * arity * k` field elements. -/
structure CycleNovaNIFSInput (arity k : Nat) (α : Type) where
  ppDigest : α
  running : CycleRelaxedR1CSInstance arity k α
  fresh : CycleR1CSInstance arity k α
  commT : CurvePoint α
  deriving DecidableEq, Repr

instance {arity k : Nat} : Shape (CycleNovaNIFSInput arity k) where
  map f inp :=
    ⟨f inp.ppDigest, Shape.map f inp.running, Shape.map f inp.fresh, Shape.map f inp.commT⟩

@[simp] theorem evalShape_cycleNovaNIFSInput {F : Type} [PrimeField F] {arity k : Nat}
    (env : Env F) (inp : CycleNovaNIFSInput arity k (Lin F)) :
    evalShape (In := CycleNovaNIFSInput arity k) env inp =
      ⟨inp.ppDigest.eval env,
       evalShape (In := CycleRelaxedR1CSInstance arity k) env inp.running,
       evalShape (In := CycleR1CSInstance arity k) env inp.fresh,
       evalShape (In := CurvePoint) env inp.commT⟩ := rfl

/-- The limbs of a vector of non-native integers, flattened in order (`xs[0]`'s limbs first). The
transcript absorbs the public inputs `x` in this order. -/
def limbsVecFlat {α : Type} {arity k : Nat} (xs : Vector (Limbs k α) arity) : List α :=
  xs.toList.flatMap fun l => l.limbs.toList

section CycleNative

variable {F : Type} [PrimeField F]

/-- Native cycle-aware Nova folding step with `w`-bit limbs modulo `mLimbs`:
`commW' = commW₁ + [rBits] · commW₂`, `commE' = commE₁ + [rBits] · commT`, `u' = u₁ + r` (native,
see `cycleNovaFoldNoWrap`), and, for every public input `j < arity`,
`x'[j] = (x₁[j] + rLimbs · x₂[j]) mod m`, all as `Nat` arithmetic on the limb values. -/
def cycleNovaFold {arity k chBits : Nat} (w : Nat) (mLimbs : Limbs k F)
    (inp : CycleNovaFoldInput arity k chBits F) : CycleRelaxedR1CSInstance arity k F where
  commW := pointAdd inp.running.commW (scalarMulBits inp.fresh.commW inp.rBits)
  commE := pointAdd inp.running.commE (scalarMulBits inp.commT inp.rBits)
  u := inp.running.u + inp.r
  x := Vector.ofFn fun j : Fin arity =>
    natToLimbs k w ((limbsToNat w inp.running.x[j] +
      limbsToNat w inp.rLimbs * limbsToNat w inp.fresh.x[j]) % limbsToNat w mLimbs)

/-- The no-wrap condition for `u' = u₁ + r` on the cycle: with `r < 2 ^ challBits`, the native sum
`u₁ + r` neither wraps modulo `modulus F` nor modulo the other field's modulus `m`. This is a
caller-owned invariant (the running `u` is a sum of at most `steps` challenges of `challBits` bits,
so it holds whenever `steps * 2 ^ challBits` is below both moduli). -/
def cycleNovaFoldNoWrap {arity k chBits : Nat} (w : Nat) (mLimbs : Limbs k F)
    (inp : CycleNovaFoldInput arity k chBits F) : Prop :=
  PrimeField.toNat inp.running.u + 2 ^ chBits < PrimeField.modulus F ∧
  PrimeField.toNat inp.running.u + 2 ^ chBits < limbsToNat w mLimbs

/-- Predicate: all four commitment curve points of a `CycleNovaFoldInput` lie on `y² = x³ + b`. -/
def cycleNovaFoldOnCurve {arity k chBits : Nat} (b : F)
    (inp : CycleNovaFoldInput arity k chBits F) : Prop :=
  onCurve b inp.running.commW ∧
  onCurve b inp.running.commE ∧
  onCurve b inp.fresh.commW ∧
  onCurve b inp.commT

/-- Absorb a `CycleNovaNIFSInput` (`ppDigest`, `running` with its `arity * k` limbs, `fresh` with
its `arity * k` limbs, `commT`; `14 + 2 * arity * k` field elements) into a fresh SAFE
pattern-bound transcript (`DomainTag.novaCycleNIFSIOPattern`, `DomainTag.novaCycleNIFSDomainSep`)
and squeeze the full-field challenge `rFull`. `ppDigest` is absorbed FIRST. -/
def cycleNovaNIFSChallengeWith {arity k rate : Nat} (hr : 0 < rate)
    (perm : Vector F (rate + 1) → Vector F (rate + 1))
    (inp : CycleNovaNIFSInput arity k F) : F :=
  let st0 := Transcript.initPattern (rate := rate)
    (DomainTag.novaCycleNIFSIOPattern (14 + 2 * arity * k)) DomainTag.novaCycleNIFSDomainSep
  let st1 := Transcript.absorbFieldWith hr perm st0 inp.ppDigest
  let st2 := Transcript.absorbPointWith hr perm st1 inp.running.commW
  let st3 := Transcript.absorbPointWith hr perm st2 inp.running.commE
  let st4 := Transcript.absorbFieldWith hr perm st3 inp.running.u
  let st5 := Transcript.absorbFieldsWith hr perm st4 (limbsVecFlat inp.running.x)
  let st6 := Transcript.absorbPointWith hr perm st5 inp.fresh.commW
  let st7 := Transcript.absorbFieldsWith hr perm st6 (limbsVecFlat inp.fresh.x)
  let st8 := Transcript.absorbPointWith hr perm st7 inp.commT
  (Transcript.squeezeFieldWith hr perm st8).1

/-- End-to-end native cycle-aware Nova NIFS verifier: derives the Fiat-Shamir challenge via the
SAFE `Transcript`, truncates it to its low `challBits` canonical bits (`rBits`, `rLo = ∑ 2ⁱ rBits[i]`
in `F` and the same value as `w`-bit limbs `rLimbs`), and folds with `cycleNovaFold`. -/
def cycleNovaNIFSVerifyWith {arity k rate : Nat} (hr : 0 < rate)
    (perm : Vector F (rate + 1) → Vector F (rate + 1)) (w : Nat) (mLimbs : Limbs k F)
    (challBits : Nat) (inp : CycleNovaNIFSInput arity k F) : CycleRelaxedR1CSInstance arity k F :=
  let rFull := cycleNovaNIFSChallengeWith hr perm inp
  let rNat := PrimeField.toNat rFull
  let rBits : Vector F challBits :=
    Vector.ofFn fun i : Fin challBits => if rNat.testBit i.val then 1 else 0
  let rLo : F := bitsValue rBits
  let rLimbs : Limbs k F := natToLimbs k w (rNat % 2 ^ challBits)
  cycleNovaFold w mLimbs ⟨inp.running, inp.fresh, inp.commT, rLo, rBits, rLimbs⟩

/-- Concrete Poseidon-backed native cycle-aware Nova NIFS verifier. -/
def cycleNovaNIFSVerify {arity k rate : Nat} (hr : 0 < rate) (params : PoseidonParams F (rate + 1))
    (w : Nat) (mLimbs : Limbs k F) (challBits : Nat) (inp : CycleNovaNIFSInput arity k F) :
    CycleRelaxedR1CSInstance arity k F :=
  cycleNovaNIFSVerifyWith hr (poseidonPerm params) w mLimbs challBits inp

/-- Predicate: all four commitment curve points in a `CycleNovaNIFSInput` lie on `y² = x³ + b`. -/
def cycleNovaNIFSOnCurve {arity k : Nat} (b : F) (inp : CycleNovaNIFSInput arity k F) : Prop :=
  onCurve b inp.running.commW ∧
  onCurve b inp.running.commE ∧
  onCurve b inp.fresh.commW ∧
  onCurve b inp.commT

end CycleNative

section CycleGadgets

variable {F H : Type} [PrimeField F]

/-- Fold the `arity` non-native public inputs: `x'[j] = (x₁[j] + r · x₂[j]) mod m` for every
`j < arity`, by mapping the multiply-add gadget `mulAddMod'` (typically
`limbsMulAddMod w cw mLimbs`) over the pairs. Input `(x₁, (rLimbs, x₂))`. -/
def cycleFoldXWith {arity k : Nat}
    (mulAddMod' : Triple (Limbs k) (Limbs k) (Limbs k) (Lin F) → Circuit F H (Limbs k (Lin F)))
    (inp : Triple (VecOf (Limbs k) arity) (Limbs k) (VecOf (Limbs k) arity) (Lin F)) :
    Circuit F H (Vector (Limbs k (Lin F)) arity) :=
  scope "cycleFoldX" <|
    Circuit.mapVec (Vector.ofFn fun j : Fin arity => (inp.1[j], (inp.2.1, inp.2.2[j]))) mulAddMod'

/-- Cycle-aware Nova folding verifier gadget, parameterized by curve scalar-mul and point-add
gadgets and a non-native multiply-add gadget (docs/decisions.md, D12): folds `commW` and `commE`
with `[rBits]`-scalar multiplications, `u' = u₁ + r` natively, and every public input
`x'[j] = (x₁[j] + rLimbs · x₂[j]) mod m` via `mulAddMod'`.

Assumes the caller has already constrained `rBits` to be the boolean bit-decomposition of `r`,
`rLimbs` to be the same value as limbs (see `cycleNovaNIFSVerifyGadgetWith`, which derives all
three from one transcript challenge), and the `isInf` flags to be boolean. -/
def cycleNovaFoldWith {arity k chBits : Nat}
    (scalarMul' : ScalarMulInput chBits (Lin F) → Circuit F H (CurvePoint (Lin F)))
    (add' : Both CurvePoint CurvePoint (Lin F) → Circuit F H (CurvePoint (Lin F)))
    (mulAddMod' : Triple (Limbs k) (Limbs k) (Limbs k) (Lin F) → Circuit F H (Limbs k (Lin F)))
    (inp : CycleNovaFoldInput arity k chBits (Lin F)) :
    Circuit F H (CycleRelaxedR1CSInstance arity k (Lin F)) :=
  scope "cycleNovaFold" do
    let rCommW2 ← scalarMul' ⟨inp.fresh.commW, inp.rBits⟩
    let commW' ← add' (inp.running.commW, rCommW2)
    let rCommT ← scalarMul' ⟨inp.commT, inp.rBits⟩
    let commE' ← add' (inp.running.commE, rCommT)
    let xs' ← cycleFoldXWith mulAddMod' (inp.running.x, (inp.rLimbs, inp.fresh.x))
    pure ⟨commW', commE', inp.running.u + inp.r, xs'⟩

/-- Derive the full-field Fiat-Shamir challenge scalar `rFull` in-circuit by absorbing `ppDigest`,
`running` (`commW`, `commE`, `u`, the `arity * k` limbs of `x`), `fresh` (`commW`, the limbs of `x`),
and `commT` into a fresh SAFE pattern-bound duplex `Transcript`
(`DomainTag.novaCycleNIFSIOPattern (14 + 2 * arity * k)`, `DomainTag.novaCycleNIFSDomainSep`). -/
def cycleNovaNIFSChallengeGadgetWith {arity k rate : Nat} (hr : 0 < rate)
    (perm' : Vector (Lin F) (rate + 1) → Circuit F H (Vector (Lin F) (rate + 1)))
    (inp : CycleNovaNIFSInput arity k (Lin F)) : Circuit F H (Lin F) :=
  scope "cycleNovaNIFSChallenge" do
    let st0 := Transcript.initPatternLin (rate := rate)
      (DomainTag.novaCycleNIFSIOPattern (14 + 2 * arity * k)) DomainTag.novaCycleNIFSDomainSep
    let st1 ← Transcript.absorbFieldGadgetWith hr perm' st0 inp.ppDigest
    let st2 ← Transcript.absorbPointGadgetWith hr perm' st1 inp.running.commW
    let st3 ← Transcript.absorbPointGadgetWith hr perm' st2 inp.running.commE
    let st4 ← Transcript.absorbFieldGadgetWith hr perm' st3 inp.running.u
    let st5 ← Transcript.absorbFieldsGadgetWith hr perm' st4 (limbsVecFlat inp.running.x)
    let st6 ← Transcript.absorbPointGadgetWith hr perm' st5 inp.fresh.commW
    let st7 ← Transcript.absorbFieldsGadgetWith hr perm' st6 (limbsVecFlat inp.fresh.x)
    let st8 ← Transcript.absorbPointGadgetWith hr perm' st7 inp.commT
    let (rFull, _) ← Transcript.squeezeFieldGadgetWith hr perm' st8
    pure rFull

/-- End-to-end cycle-aware Nova NIFS verifier circuit (D17), compositionally parameterized over the
sponge permutation `perm'`, the canonical bit decomposition `toBitsStrict'`, the bits-to-limbs
conversion `limbsOfBits'` (`limbsOfBits k w`), the curve gadgets `scalarMul'` / `add'`, and the
non-native multiply-add `mulAddMod'` (`limbsMulAddMod w cw mLimbs`).

Absorbs `ppDigest`, `running`, `fresh`, and `commT` into a SAFE Poseidon `Transcript`, squeezes
`rFull`, decomposes it into `fullBits` canonical bits, takes the low `challBits` bits (`rBits`),
materializes `rLo = fromBitsLin rBits` (the native `r` for `u'`), zero-pads `rBits` to `k * w` bits
and converts them to limbs `rLimbs` (the same challenge for the non-native `x` fold), and folds via
`cycleNovaFoldWith`.

Compile-time guards: `challBits ≤ k * w` (the challenge fits in `k` limbs),
`2 ^ challBits ≤ limbsToNat w mLimbs` (so `r < m` and the `limbsMulAddMod` quotient fits),
`2 ^ w ≤ PrimeField.modulus F`, and `limbsBoundedBool w mLimbs`.

**Caller obligations (unchecked verifier).** This gadget checks NONE of its inputs. The surrounding
circuit owes:
- `assertOnCurve b` for `fresh.commW` and `commT` (prover-supplied), and for `running.commW` /
  `running.commE` unless they are the output of a previous verified fold;
- `limbsBounded w` (each limb `< 2 ^ w`) for every limb of `running.x` and `fresh.x`, and, for
  completeness, `running.x[j] < m`;
- the no-wrap condition `cycleNovaFoldNoWrap` for `u'`.
`cycleNovaNIFSVerifyCheckedWith` enforces the prover-supplied obligations itself
(`fresh.commW`, `commT`, and canonical `fresh.x[j] < m`). -/
def cycleNovaNIFSVerifyGadgetWith {arity k rate : Nat} (hr : 0 < rate)
    (w : Nat) (mLimbs : Limbs k F) (fullBits challBits : Nat) (hle : challBits ≤ fullBits)
    (perm' : Vector (Lin F) (rate + 1) → Circuit F H (Vector (Lin F) (rate + 1)))
    (toBitsStrict' : Lin F → Circuit F H (Vector (Lin F) fullBits))
    (limbsOfBits' : Vector (Lin F) (k * w) → Circuit F H (Limbs k (Lin F)))
    (scalarMul' : ScalarMulInput challBits (Lin F) → Circuit F H (CurvePoint (Lin F)))
    (add' : Both CurvePoint CurvePoint (Lin F) → Circuit F H (CurvePoint (Lin F)))
    (mulAddMod' : Triple (Limbs k) (Limbs k) (Limbs k) (Lin F) → Circuit F H (Limbs k (Lin F)))
    (inp : CycleNovaNIFSInput arity k (Lin F)) :
    Circuit F H (CycleRelaxedR1CSInstance arity k (Lin F)) :=
  scope "cycleNovaNIFSVerify" do
    guard (challBits ≤ k * w && 2 ^ challBits ≤ limbsToNat w mLimbs &&
        2 ^ w ≤ PrimeField.modulus F && limbsBoundedBool w mLimbs)
      s!"cycleNovaNIFSVerify: invalid challenge width {challBits}, limb width {w}, or modulus limbs"
    let rFull ← cycleNovaNIFSChallengeGadgetWith hr perm' inp
    let rAllBits ← toBitsStrict' rFull
    let rBits : Vector (Lin F) challBits :=
      Vector.ofFn fun i : Fin challBits => rAllBits[i.val]'(Nat.lt_of_lt_of_le i.isLt hle)
    let rLo ← materialize (fromBitsLin rBits) "challenge r_lo"
    let padded : Vector (Lin F) (k * w) :=
      Vector.ofFn fun i : Fin (k * w) => if h : i.val < challBits then rBits[i.val] else 0
    let rLimbs ← limbsOfBits' padded
    cycleNovaFoldWith scalarMul' add' mulAddMod'
      ⟨inp.running, inp.fresh, inp.commT, rLo, rBits, rLimbs⟩

/-- Checked cycle-aware Nova NIFS verifier: first asserts `assertOnCurve'` (on-curve, canonical
infinity, boolean `isInf`) for the prover-supplied `fresh.commW` and `commT`, and `assertCanon'`
(every limb `< 2 ^ w` and value `< m`) for every prover-supplied public input `fresh.x[j]`, then
runs `cycleNovaNIFSVerifyGadgetWith`.

**Caller obligations.** `running.commW` / `running.commE` (`onCurve b`), the limb bounds of
`running.x`, and the no-wrap condition on `u` are NOT checked here: they are invariants carried
from the previous verified fold (or the base case). -/
def cycleNovaNIFSVerifyCheckedWith {arity k rate : Nat} (hr : 0 < rate)
    (w : Nat) (mLimbs : Limbs k F) (fullBits challBits : Nat) (hle : challBits ≤ fullBits)
    (assertOnCurve' : CurvePoint (Lin F) → Circuit F H Unit)
    (assertCanon' : Limbs k (Lin F) → Circuit F H Unit)
    (perm' : Vector (Lin F) (rate + 1) → Circuit F H (Vector (Lin F) (rate + 1)))
    (toBitsStrict' : Lin F → Circuit F H (Vector (Lin F) fullBits))
    (limbsOfBits' : Vector (Lin F) (k * w) → Circuit F H (Limbs k (Lin F)))
    (scalarMul' : ScalarMulInput challBits (Lin F) → Circuit F H (CurvePoint (Lin F)))
    (add' : Both CurvePoint CurvePoint (Lin F) → Circuit F H (CurvePoint (Lin F)))
    (mulAddMod' : Triple (Limbs k) (Limbs k) (Limbs k) (Lin F) → Circuit F H (Limbs k (Lin F)))
    (inp : CycleNovaNIFSInput arity k (Lin F)) :
    Circuit F H (CycleRelaxedR1CSInstance arity k (Lin F)) :=
  scope "cycleNovaNIFSVerifyChecked" do
    assertOnCurve' inp.fresh.commW
    assertOnCurve' inp.commT
    Circuit.forVec inp.fresh.x assertCanon'
    cycleNovaNIFSVerifyGadgetWith hr w mLimbs fullBits challBits hle perm' toBitsStrict'
      limbsOfBits' scalarMul' add' mulAddMod' inp

/-- Concrete cycle-aware Nova NIFS verifier backed by zero-extra-constraint `Lin.compact` Poseidon,
canonical `toBitsCanonical fullBits`, `limbsOfBits k w`, `scalarMulBitsGadget`, `pointAddGadget`
and `limbsMulAddMod w cw mLimbs`. Unchecked: see `cycleNovaNIFSVerifyGadgetWith` for the caller's
obligations. -/
def cycleNovaNIFSVerifyCompact {arity k rate : Nat} (hr : 0 < rate)
    (params : PoseidonParams F (rate + 1)) (w cw : Nat) (mLimbs : Limbs k F)
    (fullBits challBits : Nat) (hle : challBits ≤ fullBits)
    (inp : CycleNovaNIFSInput arity k (Lin F)) :
    Circuit F H (CycleRelaxedR1CSInstance arity k (Lin F)) :=
  cycleNovaNIFSVerifyGadgetWith hr w mLimbs fullBits challBits hle
    (poseidonPermCompactGadget params)
    (toBitsCanonical fullBits)
    (limbsOfBits k w)
    scalarMulBitsGadget
    pointAddGadget
    (fun t => limbsMulAddMod w cw mLimbs t.1 t.2.1 t.2.2)
    inp

/-- Checked concrete cycle-aware Nova NIFS verifier: `cycleNovaNIFSVerifyCompact` preceded by
`assertOnCurve b` on `fresh.commW` / `commT` and `assertLimbsCanonical w mLimbs` on every
`fresh.x[j]`. -/
def cycleNovaNIFSVerifyCheckedCompact {arity k rate : Nat} (hr : 0 < rate)
    (params : PoseidonParams F (rate + 1)) (b : F) (w cw : Nat) (mLimbs : Limbs k F)
    (fullBits challBits : Nat) (hle : challBits ≤ fullBits)
    (inp : CycleNovaNIFSInput arity k (Lin F)) :
    Circuit F H (CycleRelaxedR1CSInstance arity k (Lin F)) :=
  cycleNovaNIFSVerifyCheckedWith hr w mLimbs fullBits challBits hle
    (assertOnCurve b)
    (assertLimbsCanonical w mLimbs)
    (poseidonPermCompactGadget params)
    (toBitsCanonical fullBits)
    (limbsOfBits k w)
    scalarMulBitsGadget
    pointAddGadget
    (fun t => limbsMulAddMod w cw mLimbs t.1 t.2.1 t.2.2)
    inp

end CycleGadgets

end Lurk
