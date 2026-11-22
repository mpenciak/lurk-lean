module

public import Lurk.Field.Reference
public import Lurk.Gadgets.Basic
public import Lurk.Gadgets.Cons
public import Lurk.Gadgets.DomainTag

/-!
# Poseidon hash function and R1CS gadgets

Generic Poseidon permutation and fixed-arity hash gadgets over any `PrimeField F`
(docs/TODO.md E1, B7).

## S-box exponent over the Pasta fields

An S-box `x ↦ x^α` is a bijection on `𝔽_p` iff `gcd(α, p - 1) = 1`.
For the Pasta moduli in `Lurk.Field.Reference`:
* `Pasta.p` (Pallas base / Vesta scalar): `gcd(3, p - 1) = 3`, `gcd(5, p - 1) = 1`, `gcd(7, p - 1) = 1`.
* `Pasta.q` (Vesta base / Pallas scalar): `gcd(3, q - 1) = 3`, `gcd(5, q - 1) = 1`, `gcd(7, q - 1) = 1`.

Thus `α = 3` is NOT invertible on Pasta, while BOTH `α = 5` (3 R1CS constraints per S-box,
standard in Halo2/Pasta/Nova) and `α = 7` (4 R1CS constraints per S-box) are valid bijections.
Both are supported via `SboxExp`.

## Linear combination tree blow-up in partial rounds (D9, B7, B8)

In full rounds, every lane passes through an S-box whose output is a freshly allocated variable
(`Lin.size = 1`), so MDS mixing keeps `Lin` trees `O(t)`.
In partial rounds, only lane 0 passes through an S-box; lanes `1 .. t-1` are repeatedly mixed by
the MDS matrix, causing unmaterialized `Lin` trees to grow as `Ω((t - 1)^{R_P})` (`2^56 ≈ 7.2e16`
for `t = 3, R_P = 56`). `poseidonPermGadget` therefore accepts `materializePeriod : Nat := 1`:
* `materializePeriod = 1` (default): materializes lanes `1 .. t-1` before MDS in every partial
  round (`t - 1` extra constraints per partial round, keeping both `linNodes` and `nnz` small).
* `materializePeriod = k > 1`: materializes lanes `1 .. t-1` every `k` partial rounds.
* `materializePeriod = 0`: never materializes (optimal constraint count, only suitable for small
  `R_P` or when paired with a zero-constraint `Lin` compaction pass).
-/

@[expose] public section

namespace Lurk

/-! ## Parameters -/

/-- Supported Poseidon S-box exponents (`x^5` or `x^7`). -/
inductive SboxExp where
  | pow5
  | pow7
  deriving DecidableEq, Repr

/-- The natural-number exponent of an `SboxExp`. -/
def SboxExp.exponent : SboxExp → Nat
  | .pow5 => 5
  | .pow7 => 7

/-- Parameters for a width-`t` Hades/Poseidon permutation over field `F`. -/
structure PoseidonParams (F : Type) (t : Nat) where
  /-- S-box exponent (`5` or `7`). -/
  sboxExp : SboxExp
  /-- Half the number of full rounds (`R_F = 2 * halfFullRounds`). -/
  halfFullRounds : Nat
  /-- Number of partial rounds (`R_P`). -/
  partialRounds : Nat
  /-- Round constants, one length-`t` vector per round (`2 * halfFullRounds + partialRounds`). -/
  roundConstants : Vector (Vector F t) (2 * halfFullRounds + partialRounds)
  /-- `t × t` MDS matrix (stored row-major). -/
  mds : Vector (Vector F t) t

namespace PoseidonParams

/-- Total number of full rounds (`R_F = 2 * halfFullRounds`). -/
abbrev fullRounds {F : Type} {t : Nat} (p : PoseidonParams F t) : Nat :=
  2 * p.halfFullRounds

/-- Total number of rounds (`R_F + R_P`). -/
abbrev totalRounds {F : Type} {t : Nat} (p : PoseidonParams F t) : Nat :=
  2 * p.halfFullRounds + p.partialRounds

end PoseidonParams

/-! ## Native Poseidon operations -/

section Native

variable {F : Type} [PrimeField F]

/-- Native Poseidon S-box (`x^5` or `x^7`), matching the R1CS multiplication tree. -/
def sbox (exp : SboxExp) (x : F) : F :=
  match exp with
  | .pow5 =>
    let x2 := x * x
    let x4 := x2 * x2
    x4 * x
  | .pow7 =>
    let x2 := x * x
    let x4 := x2 * x2
    let x6 := x4 * x2
    x6 * x

/-- Add round constants element-wise to the state. -/
def addRoundConstants {t : Nat} (rc state : Vector F t) : Vector F t :=
  Vector.ofFn fun i : Fin t => state[i] + rc[i]

/-- Prefix dot product of `row` and `state` over indices `0 .. k-1`. -/
def dotAux {t : Nat} (row state : Vector F t) : (k : Nat) → (hk : k ≤ t) → F
  | 0, _ => 0
  | k + 1, hk => dotAux row state k (Nat.le_of_succ_le hk) + row[k] * state[k]

/-- Dot product of two length-`t` field vectors. -/
def dotProd {t : Nat} (row state : Vector F t) : F :=
  dotAux row state t (Nat.le_refl t)

/-- Multiply state by the `t × t` MDS matrix. -/
def mdsMul {t : Nat} (mds : Vector (Vector F t) t) (state : Vector F t) : Vector F t :=
  Vector.ofFn fun i : Fin t => dotProd mds[i] state

/-- One full Poseidon round: add round constants, apply S-box to all lanes, multiply by MDS. -/
def fullRound {t : Nat} (exp : SboxExp) (mds : Vector (Vector F t) t)
    (rc state : Vector F t) : Vector F t :=
  let s1 := addRoundConstants rc state
  let s2 := Vector.ofFn fun i : Fin t => sbox exp s1[i]
  mdsMul mds s2

/-- One partial Poseidon round: add round constants, apply S-box to lane 0 only, multiply by MDS. -/
def partialRound {t : Nat} (exp : SboxExp) (mds : Vector (Vector F t) t)
    (rc state : Vector F t) : Vector F t :=
  let s1 := addRoundConstants rc state
  let s2 := Vector.ofFn fun i : Fin t => if i.val = 0 then sbox exp s1[i] else s1[i]
  mdsMul mds s2

/-- Apply `k` consecutive full rounds starting at round index `offset`. -/
def fullRoundsLoop {t : Nat} (params : PoseidonParams F t) (offset : Nat) :
    (k : Nat) → (hk : offset + k ≤ 2 * params.halfFullRounds + params.partialRounds) →
    Vector F t → Vector F t
  | 0, _, s => s
  | k + 1, hk, s =>
      let s' := fullRound params.sboxExp params.mds params.roundConstants[offset] s
      fullRoundsLoop params (offset + 1) k (by omega) s'

/-- Apply `k` consecutive partial rounds starting at round index `offset`. -/
def partialRoundsLoop {t : Nat} (params : PoseidonParams F t) (offset : Nat) :
    (k : Nat) → (hk : offset + k ≤ 2 * params.halfFullRounds + params.partialRounds) →
    Vector F t → Vector F t
  | 0, _, s => s
  | k + 1, hk, s =>
      let s' := partialRound params.sboxExp params.mds params.roundConstants[offset] s
      partialRoundsLoop params (offset + 1) k (by omega) s'

/-- Full Poseidon permutation: `halfFullRounds` full rounds, `partialRounds` partial rounds,
then `halfFullRounds` full rounds. -/
def poseidonPerm {t : Nat} (params : PoseidonParams F t) (state : Vector F t) : Vector F t :=
  let rf := params.halfFullRounds
  let rp := params.partialRounds
  let s1 := fullRoundsLoop params 0 rf (by omega) state
  let s2 := partialRoundsLoop params rf rp (by omega) s1
  fullRoundsLoop params (rf + rp) rf (by omega) s2

/-- Fixed-arity 2-to-1 Poseidon hash (width `t = 3`, capacity lane 0 = `DomainTag.merkleArity2`
(`3`, Neptune `HashType::MerkleTree`), rate lanes 1..2 = `(x, y)`, output = lane 1). -/
def poseidonHash2 (params : PoseidonParams F 3) (x y : F) : F :=
  (poseidonPerm params #v[((DomainTag.merkleArity2 : Nat) : F), x, y])[1]

/-- Fixed-arity 4-to-1 Poseidon hash (width `t = 5`, capacity lane 0 = `DomainTag.merkleArity4`
(`15`, Neptune `HashType::MerkleTree`), rate lanes 1..4 = `(a, b, c, d)`, output = lane 1). -/
def poseidonHash4 (params : PoseidonParams F 5) (a b c d : F) : F :=
  (poseidonPerm params #v[((DomainTag.merkleArity4 : Nat) : F), a, b, c, d])[1]

/-- Absorb a list of rate-`r` blocks into a width-`(r + 1)` Poseidon sponge (capacity in lane 0). -/
def poseidonSpongeAbsorb {r : Nat} (params : PoseidonParams F (r + 1)) :
    Vector F (r + 1) → List (Vector F r) → Vector F (r + 1)
  | state, [] => state
  | state, blk :: rest =>
      let absorbed : Vector F (r + 1) := Vector.ofFn fun i : Fin (r + 1) =>
        if h : i.val = 0 then state[0]
        else state[i] + blk[i.val - 1]'(by omega)
      poseidonSpongeAbsorb params (poseidonPerm params absorbed) rest

/-- Sponge hash over a list of rate-`r` blocks with domain separation tag `domainTag` in lane 0,
squeezing lane 1 (requires `r ≥ 1`, so `r + 1 ≥ 2`). Always runs at least one permutation even
when `blocks = []` (D18). -/
def poseidonSponge {r : Nat} (hr : 0 < r) (params : PoseidonParams F (r + 1))
    (domainTag : F) (blocks : List (Vector F r)) : F :=
  let init : Vector F (r + 1) := Vector.ofFn fun i : Fin (r + 1) =>
    if i.val = 0 then domainTag else 0
  let finalState := match blocks with
    | [] => poseidonPerm params init
    | _ :: _ => poseidonSpongeAbsorb params init blocks
  finalState[1]'(by omega)

/-- Hash two Lurk pointers `(car, cdr)` using 4-to-1 Poseidon (`t = 5`). -/
def poseidonHashPtrs (params : PoseidonParams F 5) (car cdr : Ptr F) : F :=
  poseidonHash4 params car.tag car.hash cdr.tag cdr.hash

end Native

/-! ## R1CS Circuit Gadgets -/

section Gadgets

variable {F H : Type} [PrimeField F]

/-- Allocate a fresh wire constrained to equal `x`, resetting `x`'s `Lin` tree size to 1.
One constraint, one allocation. -/
def materializeWire (x : Lin F) : Circuit F H (Lin F) := do
  let y ← alloc fun _ env => x.eval env
  assertEq y x "materialize"
  pure y

/-- S-box gadget: `x^5` (3 constraints) or `x^7` (4 constraints). -/
def sboxGadget (exp : SboxExp) (x : Lin F) : Circuit F H (Lin F) :=
  scope "sbox" do
    match exp with
    | .pow5 =>
      let x2 ← square x
      let x4 ← square x2
      mul x4 x
    | .pow7 =>
      let x2 ← square x
      let x4 ← square x2
      let x6 ← mul x4 x2
      mul x6 x

/-- Add round constants to a state of linear combinations (0 constraints). -/
def addRoundConstantsLin {t : Nat} (rc : Vector F t) (state : Vector (Lin F) t) :
    Vector (Lin F) t :=
  Vector.ofFn fun i : Fin t => state[i] + .const rc[i]

/-- Prefix linear combination for `row · state` over indices `0 .. k-1` (0 constraints). -/
def linDotAux {t : Nat} (row : Vector F t) (state : Vector (Lin F) t) :
    (k : Nat) → (hk : k ≤ t) → Lin F
  | 0, _ => 0
  | 1, hk => .scale row[0] state[0]
  | k + 1, hk =>
      linDotAux row state k (Nat.le_of_succ_le hk) + .scale row[k] state[k]

/-- Linear combination for the dot product `row · state` (0 constraints). -/
def linDot {t : Nat} (row : Vector F t) (state : Vector (Lin F) t) : Lin F :=
  linDotAux row state t (Nat.le_refl t)

/-- Multiply a state of linear combinations by the `t × t` MDS matrix (0 constraints). -/
def mdsMulLin {t : Nat} (mds : Vector (Vector F t) t) (state : Vector (Lin F) t) :
    Vector (Lin F) t :=
  Vector.ofFn fun i : Fin t => linDot mds[i] state

/-- Apply a wire gadget `f` to indices `0 .. k-1` of a vector, in order. -/
def mapPrefixAux {t : Nat} (f : Lin F → Circuit F H (Lin F)) (s : Vector (Lin F) t) :
    (k : Nat) → (hk : k ≤ t) → Circuit F H (Vector (Lin F) k)
  | 0, _ => pure #v[]
  | k + 1, hk => do
      let init ← mapPrefixAux f s k (Nat.le_of_succ_le hk)
      let y ← f s[k]
      pure (init.push y)

/-- Apply a wire gadget `f` to every lane of a length-`t` state vector. -/
def mapVecCircuit {t : Nat} (f : Lin F → Circuit F H (Lin F)) (s : Vector (Lin F) t) :
    Circuit F H (Vector (Lin F) t) :=
  mapPrefixAux f s t (Nat.le_refl t)

/-- Materialize lanes `1 .. k-1` of `s`, leaving lane 0 untouched (since lane 0 is already a fresh
variable after the partial-round S-box). -/
def materializeTailAux {t : Nat} (s : Vector (Lin F) t) :
    (k : Nat) → (hk : k ≤ t) → Circuit F H (Vector (Lin F) k)
  | 0, _ => pure #v[]
  | 1, hk => pure #v[s[0]]
  | k + 1, hk => do
      let init ← materializeTailAux s k (Nat.le_of_succ_le hk)
      let y ← materializeWire s[k]
      pure (init.push y)

/-- Materialize lanes `1 .. t-1` of `s`, leaving lane 0 untouched (`t - 1` constraints). -/
def materializeTail {t : Nat} (s : Vector (Lin F) t) : Circuit F H (Vector (Lin F) t) :=
  materializeTailAux s t (Nat.le_refl t)

/-- One full Poseidon round gadget: add round constants, apply `sboxGadget` to all `t` lanes,
then apply `mdsMulLin`. -/
def fullRoundGadget {t : Nat} (exp : SboxExp) (mds : Vector (Vector F t) t)
    (rc : Vector F t) (state : Vector (Lin F) t) : Circuit F H (Vector (Lin F) t) :=
  scope "fullRound" do
    let s1 := addRoundConstantsLin rc state
    let s2 ← mapVecCircuit (sboxGadget exp) s1
    pure (mdsMulLin mds s2)

/-- One partial Poseidon round gadget: add round constants, apply `sboxGadget` to lane 0 only,
optionally materialize lanes `1 .. t-1` to prevent exponential `Lin` tree blow-up, then apply
`mdsMulLin`. -/
def partialRoundGadget {t : Nat} (exp : SboxExp) (mds : Vector (Vector F t) t)
    (rc : Vector F t) (state : Vector (Lin F) t) (doMaterialize : Bool := true) :
    Circuit F H (Vector (Lin F) t) :=
  scope "partialRound" do
    let s1 := addRoundConstantsLin rc state
    if h : 0 < t then
      let y0 ← sboxGadget exp s1[0]
      let s2 : Vector (Lin F) t := Vector.ofFn fun i : Fin t =>
        if i.val = 0 then y0 else s1[i]
      let s3 ← if doMaterialize then materializeTail s2 else pure s2
      pure (mdsMulLin mds s3)
    else
      pure (mdsMulLin mds s1)

/-- Apply `k` consecutive full round gadgets starting at round index `offset`. -/
def fullRoundsLoopGadget {t : Nat} (params : PoseidonParams F t) (offset : Nat) :
    (k : Nat) → (hk : offset + k ≤ 2 * params.halfFullRounds + params.partialRounds) →
    Vector (Lin F) t → Circuit F H (Vector (Lin F) t)
  | 0, _, s => pure s
  | k + 1, hk, s => do
      let s' ← fullRoundGadget params.sboxExp params.mds params.roundConstants[offset] s
      fullRoundsLoopGadget params (offset + 1) k (by omega) s'

/-- Apply `k` consecutive partial round gadgets starting at round index `offset`.
When `materializePeriod > 0`, materializes lanes `1 .. t-1` every `materializePeriod` partial
rounds using the relative partial-round index `offset - params.halfFullRounds` (`0 .. rp - 1`),
so materialization phase does not shift with `halfFullRounds`. When `materializePeriod = 0`,
never materializes. -/
def partialRoundsLoopGadget {t : Nat} (params : PoseidonParams F t)
    (materializePeriod : Nat) (offset : Nat) :
    (k : Nat) → (hk : offset + k ≤ 2 * params.halfFullRounds + params.partialRounds) →
    Vector (Lin F) t → Circuit F H (Vector (Lin F) t)
  | 0, _, s => pure s
  | k + 1, hk, s => do
      let relStep := offset - params.halfFullRounds
      let doMat := materializePeriod > 0 && (relStep + 1) % materializePeriod == 0
      let s' ← partialRoundGadget params.sboxExp params.mds params.roundConstants[offset] s doMat
      partialRoundsLoopGadget params materializePeriod (offset + 1) k (by omega) s'

/-- Full Poseidon permutation gadget.

`materializePeriod` controls how often lanes `1 .. t-1` are materialized during partial rounds
to avoid exponential `Lin` tree growth (default `1`: every partial round). -/
def poseidonPermGadget {t : Nat} (params : PoseidonParams F t)
    (state : Vector (Lin F) t) (materializePeriod : Nat := 1) :
    Circuit F H (Vector (Lin F) t) :=
  scope "poseidonPerm" do
    let rf := params.halfFullRounds
    let rp := params.partialRounds
    let s1 ← fullRoundsLoopGadget params 0 rf (by omega) state
    let s2 ← partialRoundsLoopGadget params materializePeriod rf rp (by omega) s1
    fullRoundsLoopGadget params (rf + rp) rf (by omega) s2

/-- 2-to-1 Poseidon hash gadget (width `t = 3`, capacity = `DomainTag.merkleArity2`,
output = lane 1). -/
def poseidonHash2Gadget (params : PoseidonParams F 3) (x y : Lin F)
    (materializePeriod : Nat := 1) : Circuit F H (Lin F) :=
  scope "poseidonHash2" do
    let out ← poseidonPermGadget params #v[.const ((DomainTag.merkleArity2 : Nat) : F), x, y]
      materializePeriod
    pure out[1]

/-- 4-to-1 Poseidon hash gadget (width `t = 5`, capacity = `DomainTag.merkleArity4`,
output = lane 1). -/
def poseidonHash4Gadget (params : PoseidonParams F 5) (a b c d : Lin F)
    (materializePeriod : Nat := 1) : Circuit F H (Lin F) :=
  scope "poseidonHash4" do
    let out ← poseidonPermGadget params #v[.const ((DomainTag.merkleArity4 : Nat) : F), a, b, c, d]
      materializePeriod
    pure out[1]

/-- Absorb a list of rate-`r` blocks into a width-`(r + 1)` Poseidon sponge gadget. -/
def poseidonSpongeAbsorbGadget {r : Nat} (params : PoseidonParams F (r + 1))
    (materializePeriod : Nat := 1) :
    Vector (Lin F) (r + 1) → List (Vector (Lin F) r) → Circuit F H (Vector (Lin F) (r + 1))
  | state, [] => pure state
  | state, blk :: rest => do
      let absorbed : Vector (Lin F) (r + 1) := Vector.ofFn fun i : Fin (r + 1) =>
        if h : i.val = 0 then state[0]
        else state[i] + blk[i.val - 1]'(by omega)
      let next ← poseidonPermGadget params absorbed materializePeriod
      poseidonSpongeAbsorbGadget params materializePeriod next rest

/-- Sponge hash gadget over a list of rate-`r` blocks with `domainTag` in lane 0,
squeezing lane 1. Always runs at least one permutation even when `blocks = []` (D18). -/
def poseidonSpongeGadget {r : Nat} (hr : 0 < r) (params : PoseidonParams F (r + 1))
    (domainTag : F) (blocks : List (Vector (Lin F) r)) (materializePeriod : Nat := 1) :
    Circuit F H (Lin F) :=
  scope "poseidonSponge" do
    let init : Vector (Lin F) (r + 1) := Vector.ofFn fun i : Fin (r + 1) =>
      if i.val = 0 then .const domainTag else 0
    let out ← match blocks with
      | [] => poseidonPermGadget params init materializePeriod
      | _ :: _ => poseidonSpongeAbsorbGadget params materializePeriod init blocks
    pure (out[1]'(by omega))

/-- Hash two Lurk pointers `(car, cdr)` in-circuit using 4-to-1 Poseidon (`t = 5`). -/
def poseidonHashPtrsGadget (params : PoseidonParams F 5)
    (cd : Ptr (Lin F) × Ptr (Lin F)) (materializePeriod : Nat := 1) : Circuit F H (Lin F) :=
  poseidonHash4Gadget params cd.1.tag cd.1.hash cd.2.tag cd.2.hash materializePeriod

/-- Construct a cons cell pointer using Poseidon-4. -/
def consPoseidon (params : PoseidonParams F 5) (cd : Ptr (Lin F) × Ptr (Lin F))
    (materializePeriod : Nat := 1) : Circuit F H (Ptr (Lin F)) :=
  consWith (fun p => poseidonHashPtrsGadget params p materializePeriod) cd

/-- Open a cons cell using Poseidon-4 (unchecked tag). -/
def unconsPoseidon [HasConsPreimage H F] (params : PoseidonParams F 5) (p : Ptr (Lin F))
    (materializePeriod : Nat := 1) : Circuit F H (Ptr (Lin F) × Ptr (Lin F)) :=
  unconsWith (fun cd => poseidonHashPtrsGadget params cd materializePeriod) p

/-- Open a cons cell using Poseidon-4 with tag check (`p.tag = consTag`). -/
def unconsCheckedPoseidon [HasConsPreimage H F] (params : PoseidonParams F 5) (p : Ptr (Lin F))
    (materializePeriod : Nat := 1) : Circuit F H (Ptr (Lin F) × Ptr (Lin F)) :=
  unconsCheckedWith (fun cd => poseidonHashPtrsGadget params cd materializePeriod) p

/-! ## Zero-extra-constraint `Lin.compact` Poseidon refinement (R4, B8) -/

/-- Apply zero-constraint `Lin.compact` to every lane of a state vector (0 constraints, 0 allocs). -/
def compactState {t : Nat} (state : Vector (Lin F) t) : Vector (Lin F) t :=
  state.map Lin.compact

/-- One partial Poseidon round using zero-constraint `Lin.compact` after MDS mixing instead of
materializing lanes `1 .. t-1`. Costs only the single lane-0 S-box (`3` constraints for `pow5`,
`4` for `pow7`) while keeping `Lin` trees `O(nnz)` across arbitrary partial round counts (B8). -/
def partialRoundCompactGadget {t : Nat} (exp : SboxExp) (mds : Vector (Vector F t) t)
    (rc : Vector F t) (state : Vector (Lin F) t) : Circuit F H (Vector (Lin F) t) :=
  scope "partialRoundCompact" do
    let s1 := addRoundConstantsLin rc state
    if h : 0 < t then
      let y0 ← sboxGadget exp s1[0]
      let s2 : Vector (Lin F) t := Vector.ofFn fun i : Fin t =>
        if i.val = 0 then y0 else s1[i]
      pure (compactState (mdsMulLin mds s2))
    else
      pure (compactState (mdsMulLin mds s1))

/-- Apply `k` consecutive compacted partial round gadgets starting at round index `offset`. -/
def partialRoundsCompactLoopGadget {t : Nat} (params : PoseidonParams F t) (offset : Nat) :
    (k : Nat) → (hk : offset + k ≤ 2 * params.halfFullRounds + params.partialRounds) →
    Vector (Lin F) t → Circuit F H (Vector (Lin F) t)
  | 0, _, s => pure s
  | k + 1, hk, s => do
      let s' ← partialRoundCompactGadget params.sboxExp params.mds params.roundConstants[offset] s
      partialRoundsCompactLoopGadget params (offset + 1) k (by omega) s'

/-- Full Poseidon permutation gadget using zero-constraint `Lin.compact` in partial rounds.

Achieves the optimal R1CS constraint count (`(2 * R_F * t + R_P) * sboxConstraints`, e.g. 240
constraints for `t = 3, R_F = 8, R_P = 56, α = 5` and 288 constraints for `t = 5, R_F = 8,
R_P = 56, α = 5`) with zero exponential `Lin` blow-up, and implements the exact same
`poseidonPermSpec` as `poseidonPermGadget` (R4/D12 refinement). -/
def poseidonPermCompactGadget {t : Nat} (params : PoseidonParams F t)
    (state : Vector (Lin F) t) : Circuit F H (Vector (Lin F) t) :=
  scope "poseidonPermCompact" do
    let rf := params.halfFullRounds
    let rp := params.partialRounds
    let s1 ← fullRoundsLoopGadget params 0 rf (by omega) state
    let s2 ← partialRoundsCompactLoopGadget params rf rp (by omega) s1
    fullRoundsLoopGadget params (rf + rp) rf (by omega) s2

/-- Compacted 2-to-1 Poseidon hash gadget (optimal 240c for `R_F = 8, R_P = 56, α = 5`). -/
def poseidonHash2CompactGadget (params : PoseidonParams F 3) (x y : Lin F) : Circuit F H (Lin F) :=
  scope "poseidonHash2Compact" do
    let out ← poseidonPermCompactGadget params #v[.const ((DomainTag.merkleArity2 : Nat) : F), x, y]
    pure out[1]

/-- Compacted 4-to-1 Poseidon hash gadget (optimal 288c for `R_F = 8, R_P = 56, α = 5`). -/
def poseidonHash4CompactGadget (params : PoseidonParams F 5) (a b c d : Lin F) :
    Circuit F H (Lin F) :=
  scope "poseidonHash4Compact" do
    let out ← poseidonPermCompactGadget params
      #v[.const ((DomainTag.merkleArity4 : Nat) : F), a, b, c, d]
    pure out[1]

/-- Compacted 4-to-1 Poseidon hash gadget on two Lurk pointers `(car, cdr)`. -/
def poseidonHashPtrsCompactGadget (params : PoseidonParams F 5)
    (cd : Ptr (Lin F) × Ptr (Lin F)) : Circuit F H (Lin F) :=
  poseidonHash4CompactGadget params cd.1.tag cd.1.hash cd.2.tag cd.2.hash

/-- Construct a cons cell pointer using compacted Poseidon-4 (saves 224 constraints for `R_P = 56`). -/
def consPoseidonCompact (params : PoseidonParams F 5) (cd : Ptr (Lin F) × Ptr (Lin F)) :
    Circuit F H (Ptr (Lin F)) :=
  consWith (poseidonHashPtrsCompactGadget params) cd

/-- Open a cons cell using compacted Poseidon-4 (unchecked tag). -/
def unconsPoseidonCompact [HasConsPreimage H F] (params : PoseidonParams F 5) (p : Ptr (Lin F)) :
    Circuit F H (Ptr (Lin F) × Ptr (Lin F)) :=
  unconsWith (poseidonHashPtrsCompactGadget params) p

/-- Open a cons cell using compacted Poseidon-4 with tag check (`p.tag = consTag`). -/
def unconsCheckedPoseidonCompact [HasConsPreimage H F] (params : PoseidonParams F 5)
    (p : Ptr (Lin F)) : Circuit F H (Ptr (Lin F) × Ptr (Lin F)) :=
  unconsCheckedWith (poseidonHashPtrsCompactGadget params) p

end Gadgets

/-! ## Deterministic Cauchy-MDS parameter builders & Neptune Grain LFSR (D21) -/

namespace PoseidonParams

/-- Build a `t × t` Cauchy MDS matrix `M_{i,j} = (i + j + t + 2)⁻¹` over any `PrimeField F`.
Valid whenever `char(F) > 3t` (since `i + j + t + 2 ≤ 3t`). Used by `mkTestBenchParams`. -/
def mkCauchyMDS {F : Type} [PrimeField F] (t : Nat) : Vector (Vector F t) t :=
  Vector.ofFn fun i : Fin t =>
    Vector.ofFn fun j : Fin t =>
      (((i.val + j.val + t + 2 : Nat) : F))⁻¹

/-- Build Neptune's `t × t` Cauchy MDS matrix `M_{i,j} = (i + j + t)⁻¹` over any `PrimeField F`
(`lurk-lab/neptune/src/mds.rs`: `xs = 0..t`, `ys = t..2t`). Valid whenever `t > 0` and
`char(F) > 3t - 2`. -/
def mkNeptuneMDS {F : Type} [PrimeField F] (t : Nat) : Vector (Vector F t) t :=
  Vector.ofFn fun i : Fin t =>
    Vector.ofFn fun j : Fin t =>
      (((i.val + j.val + t : Nat) : F))⁻¹

end PoseidonParams

end Lurk

end

public section

namespace Lurk.PoseidonParams

/-- 80-bit Grain LFSR state (`lo` holds bits `0..63`, `hi` holds bits `64..79`). -/
private structure GrainState where
  lo : UInt64
  hi : UInt64

private def GrainState.pushBit (st : GrainState) (idx : Nat) (bit : Bool) : GrainState :=
  if !bit then st
  else if idx < 64 then { st with lo := st.lo ||| (1 <<< idx.toUInt64) }
  else { st with hi := st.hi ||| (1 <<< (idx - 64).toUInt64) }

private def GrainState.appendBits (st : GrainState) (idx width val : Nat) : GrainState × Nat :=
  (List.range width).foldl (fun (acc, pos) k =>
    let shift := width - 1 - k
    let bit := ((val >>> shift) &&& 1) == 1
    (acc.pushBit pos bit, pos + 1)) (st, idx)

private def GrainState.nextRawBit (st : GrainState) : Nat × GrainState :=
  let nb := ((st.lo >>> 62) ^^^ (st.lo >>> 51) ^^^ (st.lo >>> 38) ^^^
             (st.lo >>> 23) ^^^ (st.lo >>> 13) ^^^ st.lo) &&& 1
  let lo' := (st.lo >>> 1) ||| ((st.hi &&& 1) <<< 63)
  let hi' := (st.hi >>> 1) ||| (nb <<< 15)
  (nb.toNat, ⟨lo', hi'⟩)

private def GrainState.discard (st : GrainState) : Nat → GrainState
  | 0 => st
  | n + 1 => (st.nextRawBit).2.discard n

private def GrainState.nextShrunkBit (st : GrainState) : Nat → Nat × GrainState
  | 0 => (0, st)
  | fuel + 1 =>
      let (b1, st1) := st.nextRawBit
      let (b2, st2) := st1.nextRawBit
      if b1 == 1 then (b2, st2) else st2.nextShrunkBit fuel

private def GrainState.nextBitsNat (st : GrainState) : Nat → Nat → Nat × GrainState
  | 0, acc => (acc, st)
  | k + 1, acc =>
      let (b, st') := st.nextShrunkBit 4096
      st'.nextBitsNat k ((acc <<< 1) ||| b)

private def GrainState.packBytes (st : GrainState) (acc : Nat) : Nat → Nat × GrainState
  | 0 => (acc, st)
  | n + 1 =>
      let (byteVal, st') := st.nextBitsNat 8 0
      st'.packBytes ((acc <<< 8) ||| byteVal) n

private def GrainState.nextCandidate (st : GrainState) (fieldSize : Nat) : Nat × GrainState :=
  let nBytes := (fieldSize + 7) / 8
  let rem := fieldSize % 8
  let firstBits := if rem > 0 then rem else 8
  let (b0, st0) := st.nextBitsNat firstBits 0
  st0.packBytes b0 (nBytes - 1)

private def GrainState.nextFieldElem (st : GrainState) (fieldSize modulus : Nat) :
    Nat → Nat × GrainState
  | 0 => (0, st)
  | fuel + 1 =>
      let (cand, st') := st.nextCandidate fieldSize
      if cand < modulus then (cand, st') else st'.nextFieldElem fieldSize modulus fuel

private def genGrainRow {F : Type} [PrimeField F] (fieldSize : Nat) :
    (k : Nat) → GrainState → Vector F k × GrainState
  | 0, st => (#v[], st)
  | k + 1, st =>
      let (init, st1) := genGrainRow fieldSize k st
      let (val, st2) := st1.nextFieldElem fieldSize (PrimeField.modulus F) 4096
      (init.push (val : F), st2)

private def genGrainRounds {F : Type} [PrimeField F] (fieldSize t : Nat) :
    (r : Nat) → GrainState → Vector (Vector F t) r × GrainState
  | 0, st => (#v[], st)
  | r + 1, st =>
      let (init, st1) := genGrainRounds fieldSize t r st
      let (row, st2) := genGrainRow fieldSize t st1
      (init.push row, st2)

/-- Generate Poseidon round constants using Neptune's Grain LFSR in self-shrinking mode
(`lurk-lab/neptune/src/round_constants.rs`):
- 80-bit seed: `FIELD` (2b), `SBOX` (4b), `fieldSize` (12b), `t` (12b), `fullRounds` (10b),
  `partialRounds` (10b), followed by 30 ones.
- Discard the first 160 raw bits.
- Self-shrinking pairs `(b1, b2)` emitting `b2` iff `b1 = 1`.
- Pack `rem = fieldSize % 8` bits MSB-first into byte 0 (or 8 if `rem = 0`), then remaining
  8-bit bytes in big-endian order, rejecting candidates `≥ PrimeField.modulus F`. -/
def grainGenerateConstants {F : Type} [PrimeField F]
    (fieldSize t fullRounds partialRounds : Nat)
    (fieldType : Nat := 1) (sboxType : Nat := 1) :
    Vector (Vector F t) (fullRounds + partialRounds) :=
  let st0 : GrainState := ⟨0, 0⟩
  let (st0, i) := st0.appendBits 0 2 fieldType
  let (st0, i) := st0.appendBits i 4 sboxType
  let (st0, i) := st0.appendBits i 12 fieldSize
  let (st0, i) := st0.appendBits i 12 t
  let (st0, i) := st0.appendBits i 10 fullRounds
  let (st0, i) := st0.appendBits i 10 partialRounds
  let (st0, _) := st0.appendBits i 30 ((1 <<< 30) - 1)
  let stInit := st0.discard 160
  (genGrainRounds fieldSize t (fullRounds + partialRounds) stInit).1

/-- Deterministic SplitMix64 step for generating non-trivial test/benchmark round constants. -/
private def splitmix64 (state : UInt64) : UInt64 × UInt64 :=
  let s := state + 0x9e3779b97f4a7c15
  let z := (s ^^^ (s >>> 30)) * 0xbf58476d1ce4e5b9
  let z := (z ^^^ (z >>> 27)) * 0x94d049bb133111eb
  (s, z ^^^ (z >>> 31))

/-- Generate a 256-bit deterministic `Nat` from four SplitMix64 outputs. -/
private def nextNat256 (state : UInt64) : UInt64 × Nat :=
  let (s1, w0) := splitmix64 state
  let (s2, w1) := splitmix64 s1
  let (s3, w2) := splitmix64 s2
  let (s4, w3) := splitmix64 s3
  let n := w0.toNat + (w1.toNat <<< 64) + (w2.toNat <<< 128) + (w3.toNat <<< 192)
  (s4, n)

/-- Build deterministic Cauchy-MDS Poseidon parameters for **testing and benchmarking only**.

NOTE: Round constants are generated via SplitMix64 for reproducible testing and B7 benchmarking,
NOT the audited Grain-LFSR constants used in production Neptune deployments (use `mkNeptuneParams`
or `neptunePallasT3`/`T5`/`neptuneVestaT3`/`T5` for production hashing). -/
def mkTestBenchParams {F : Type} [PrimeField F] (t : Nat) (sboxExp : SboxExp)
    (halfFullRounds partialRounds : Nat) (seed : UInt64 := 0x506f736569646f6e) :
    PoseidonParams F t :=
  let rcs : Vector (Vector F t) (2 * halfFullRounds + partialRounds) :=
    Vector.ofFn fun r : Fin (2 * halfFullRounds + partialRounds) =>
      Vector.ofFn fun j : Fin t =>
        let idx := (r.val * t + j.val + 1).toUInt64
        let (_, n) := nextNat256 (seed ^^^ (idx * 0x9e3779b97f4a7c15))
        (n : F)
  { sboxExp
    halfFullRounds
    partialRounds
    roundConstants := rcs
    mds := mkCauchyMDS t }

/-- Temporary compatibility alias for `mkTestBenchParams` during Wave 1 (to be removed in Wave 3). -/
abbrev mkBenchParams {F : Type} [PrimeField F] (t : Nat) (sboxExp : SboxExp)
    (halfFullRounds partialRounds : Nat) (seed : UInt64 := 0x506f736569646f6e) :
    PoseidonParams F t :=
  mkTestBenchParams t sboxExp halfFullRounds partialRounds seed

end Lurk.PoseidonParams

end

@[expose] public section

namespace Lurk.PoseidonParams

/-- Build production Neptune Poseidon parameters (`lurk-lab/neptune`, `Strength::Standard`,
`x^5` S-box) over any `PrimeField F`, using Grain LFSR round constants and `mkNeptuneMDS t`. -/
def mkNeptuneParams {F : Type} [PrimeField F] (t halfFullRounds partialRounds : Nat)
    (fieldSize : Nat := 255) : PoseidonParams F t where
  sboxExp := .pow5
  halfFullRounds := halfFullRounds
  partialRounds := partialRounds
  roundConstants := grainGenerateConstants fieldSize t (2 * halfFullRounds) partialRounds
  mds := mkNeptuneMDS t

/-- Production Neptune Poseidon parameters for Pallas scalar field (`Pasta.PallasScalar = Fp q`),
width `t = 3` (arity 2), `R_F = 8` (`halfFullRounds = 4`), `R_P = 55`, `x^5`. -/
def neptunePallasT3 : PoseidonParams Pasta.PallasScalar 3 :=
  mkNeptuneParams 3 4 55

/-- Production Neptune Poseidon parameters for Pallas scalar field (`Pasta.PallasScalar = Fp q`),
width `t = 5` (arity 4), `R_F = 8` (`halfFullRounds = 4`), `R_P = 56`, `x^5`. -/
def neptunePallasT5 : PoseidonParams Pasta.PallasScalar 5 :=
  mkNeptuneParams 5 4 56

/-- Production Neptune Poseidon parameters for Vesta scalar field (`Pasta.VestaScalar = Fp p`),
width `t = 3` (arity 2), `R_F = 8` (`halfFullRounds = 4`), `R_P = 55`, `x^5`. -/
def neptuneVestaT3 : PoseidonParams Pasta.VestaScalar 3 :=
  mkNeptuneParams 3 4 55

/-- Production Neptune Poseidon parameters for Vesta scalar field (`Pasta.VestaScalar = Fp p`),
width `t = 5` (arity 4), `R_F = 8` (`halfFullRounds = 4`), `R_P = 56`, `x^5`. -/
def neptuneVestaT5 : PoseidonParams Pasta.VestaScalar 5 :=
  mkNeptuneParams 5 4 56

end Lurk.PoseidonParams

end
