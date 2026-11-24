module

public import Lurk.Field.Pasta
public import Lurk.Curve.Pedersen
public import Lurk.Circuit.Compile
public import Lurk.Circuit.PubInput
public import Lurk.Nova.AugmentedGadgets

/-!
# Nova Primary and Secondary Augmented Step Circuits

Implements the two mutually recursive augmented step circuits of Nova IVC on the Pallas/Vesta
curve cycle (Kothapalli–Setty–Tzialla; docs/decisions.md D17, D18, D49, D52):

- **Primary augmented circuit** (`primaryAugmentedBody`, over `VestaFp`, committed on `Pallas`):
  executes one step of a user `StepCircuitWithAdvice arity UserH` (`z_i ↦ z_{i+1}`) while
  verifying and folding a Secondary (`Vesta`, scalar `PallasFp`) relaxed R1CS instance `U_2` with
  a fresh Secondary instance `u_2` via `cycleNovaNIFSVerifyCheckedCompact`.
  - Base case (`i = 0`): enforces `z_i = z_0`, resets `U_2' = default`, sets `pubIO[1] = 0`, and
    outputs `pubIO[0] = H_P(ppDigest, 1, z_0, z_1, U_2', r_next)`.
  - Recursive step (`i > 0`): enforces `u_2.x[0] = H_P(ppDigest, i, z_0, z_i, U_2, r_i)`, folds
    `U_2' = NIFS.V(ppDigest, U_2, u_2, T_2)`, forwards `pubIO[1] = limbsToField(u_2.x[1])`
    (injective because `u_2.x[1] < Pasta.p < Pasta.q = modulus VestaFp`), and outputs
    `pubIO[0] = H_P(ppDigest, i + 1, z_0, z_{i+1}, U_2', r_next)`.

- **Secondary augmented circuit** (`secondaryAugmentedBody`, over `PallasFp`, committed on `Vesta`):
  verifies and folds a Primary (`Pallas`, scalar `VestaFp`) relaxed R1CS instance `U_1` with a
  fresh Primary instance `u_1` via `cycleNovaNIFSVerifyCheckedCompact`.
  - Base case (`i = 0`): enforces `U_1 = default` and `u_1.x[1] = 0`, folds `U_1' = NIFS.V(...)`,
    forwards `pubIO[0] = u_1.x[0]` via `assertNativeMatchesLimbs 64 250` (preventing `q > p`
    wraparound), and outputs `pubIO[1] = H_S(ppDigest, 1, U_1', r_next)`.
  - Recursive step (`i > 0`): enforces `u_1.x[1] = H_S(ppDigest, i, U_1, r_i)`, folds
    `U_1' = NIFS.V(ppDigest, U_1, u_1, T_1)`, forwards `pubIO[0] = u_1.x[0]` via
    `assertNativeMatchesLimbs 64 250`, and outputs `pubIO[1] = H_S(ppDigest, i + 1, U_1', r_next)`.

Both bodies take `pubIO : Vector (Lin _) 2` directly and compile via tracked public-input
allocation (`compileWithPubShape (In := Vec 2)`, D51) with zero raw `pubInput` indices or
manual `numPub` counts.
-/

@[expose] public section

namespace Lurk.Nova

open Lurk

/-! ## Pasta Cycle Parameters & Default Instances -/

/-- `Pasta.p` (Pallas base / Vesta scalar modulus) encoded as 4 × 64-bit limbs in `VestaFp`,
used by Primary's non-native NIFS verifier when folding Secondary (`PallasFp`) public inputs. -/
def pLimbsVesta : Limbs 4 VestaFp :=
  natToLimbs 4 64 Pasta.p

/-- `Pasta.q` (Vesta base / Pallas scalar modulus) encoded as 4 × 64-bit limbs in `PallasFp`,
used by Secondary's non-native NIFS verifier when folding Primary (`VestaFp`) public inputs. -/
def qLimbsPallas : Limbs 4 PallasFp :=
  natToLimbs 4 64 Pasta.q

/-- All-zero `k`-limb non-native integer. -/
def defaultZeroLimbs {F : Type} [PrimeField F] (k : Nat) : Limbs k F :=
  ⟨Vector.replicate k 0⟩

/-- Constant all-zero `k`-limb non-native circuit wires (0 constraints, 0 allocations). -/
def defaultZeroLimbsLin {F : Type} [PrimeField F] (k : Nat) : Limbs k (Lin F) :=
  ⟨Vector.replicate k 0⟩

/-- Dummy / default standard `CycleR1CSInstance` (`commW = 𝒪`, all `x[j] = 0`), supplied to
Primary's NIFS verifier during the base case (`i = 0`) where `U2Folded` is discarded. -/
def defaultCycleR1CSInstance {F : Type} [PrimeField F] (arity k : Nat) :
    CycleR1CSInstance arity k F where
  commW := CurvePoint.inf
  x := Vector.replicate arity (defaultZeroLimbs k)

/-! ## User Step Circuit Interface -/

/-- Whether a linear combination `l` references any public-input variable `.var (.pub _)`. -/
def linHasPub {F : Type} : Lin F → Bool
  | .var (.pub _) => true
  | .var (.aux _) => false
  | .const _ => false
  | .add a b | .sub a b => linHasPub a || linHasPub b
  | .neg a | .scale _ a => linHasPub a

/-- Whether a circuit operation references any public-input variable `.var (.pub _)`. -/
def opHasPub {F H : Type} : Op F H → Bool
  | .enforce a b c _ => linHasPub a || linHasPub b || linHasPub c
  | .alloc _ | .allocN _ _ | .enter _ | .exit | .fail _ => false

/-- A user IVC step computation `F : VestaFp^arity → VestaFp^arity` requiring no external prover
advice (polymorphic in the circuit advice type `H`).

### Dual-synthesis and relocatability contract (AUD-22)

`PublicParams.setup` synthesizes `synthesize` **twice**:
1. Standalone (`compiledStep`) at starting aux index `0` with `numPub = arity`, passing
   `zi = PubShape.pubWires (T := Vec arity) 0` (`.var (.pub 0..arity-1)`).
2. Embedded inside `primaryAugmentedBody` at starting aux index `n₀ > 0` with `numPub = 2`,
   passing auxiliary wires `zi` where `.var (.pub 0..1)` are the augmented circuit's IVC state
   hashes.

Every `StepCircuit` MUST therefore satisfy:
- **No raw `pubInput`**: when given `.aux`-only input wires `zi`, `synthesize` must not emit any
  `.var (.pub _)` reference in any `Op.enforce` constraint or in any returned output `Lin`. All
  state inputs must be read exclusively through `zi`.
- **Relocatable causal witnesses**: every allocation generator `fun h env => ...` must be causal
  (`GadgetCausal`) and independent of `env.pub` and absolute aux offsets (reading only `zi` and
  previously allocated wires via `Lin.eval env`), so standalone `evalStep` and embedded synthesis
  compute identical witnesses and outputs.

The no-raw-`pubInput` syntactic condition is enforced at build time by
`StepCircuitWithAdvice.validateNoPub` in `PublicParams.setupWithAdvice` and
`compilePrimaryAugmented`. -/
structure StepCircuit (arity : Nat) where
  /-- Synthesize one step of `F` in-circuit, mapping `z_i` to `z_{i+1}`. -/
  synthesize : ∀ {H : Type},
    Vector (Lin VestaFp) arity → Circuit VestaFp H (Vector (Lin VestaFp) arity)

/-- A user IVC step computation `F : VestaFp^arity → VestaFp^arity` that may read prover-side
advice of type `UserH` via a projection `H → UserH` (for example, a Lurk VM step reading a
content-addressed cons store).

### Dual-synthesis and relocatability contract (AUD-22)

`PublicParams.setupWithAdvice` synthesizes `synthesize` both standalone (at aux offset `0` with
`zi = pubWires 0`, `numPub = arity`) and embedded inside `primaryAugmentedBody` (at aux offset
`n₀ > 0` with `.aux` input wires `zi` and `numPub = 2`). Implementations MUST satisfy:
- **No raw `pubInput`**: when given `.aux`-only input wires `zi`, `synthesize` must not emit any
  `.var (.pub _)` in its operations or output `Lin`s.
- **Relocatable causal witnesses**: witness generators must be causal (`GadgetCausal`), depend on
  prover advice only through the supplied `H → UserH` projection, and read wire values only via
  `Lin.eval env` on `zi` and previously allocated wires (never inspecting `env.pub` or hardcoded
  aux indices).

The no-raw-`pubInput` check is enforced at setup/compile time by
`StepCircuitWithAdvice.validateNoPub` (called in `PublicParams.setupWithAdvice` and
`compilePrimaryAugmented`). -/
structure StepCircuitWithAdvice (arity : Nat) (UserH : Type) where
  /-- Synthesize one step of `F` in-circuit, given a projection `H → UserH`. -/
  synthesize : ∀ {H : Type},
    (H → UserH) → Vector (Lin VestaFp) arity → Circuit VestaFp H (Vector (Lin VestaFp) arity)

/-- Lift a pure `StepCircuit` (no user advice) to `StepCircuitWithAdvice arity Unit`. -/
def StepCircuit.withUnitAdvice {arity : Nat} (step : StepCircuit arity) :
    StepCircuitWithAdvice arity Unit where
  synthesize _ z := step.synthesize z

/-- Validate at circuit build time that `step.synthesize` emits no raw `.var (.pub _)` references in
any constraint or output `Lin` when synthesized on fresh `.aux` input wires (AUD-22). -/
def StepCircuitWithAdvice.validateNoPub {arity : Nat} {UserH : Type}
    (step : StepCircuitWithAdvice arity UserH) : Except String Unit :=
  let dummyZi : Vector (Lin VestaFp) arity :=
    Vector.ofFn fun i : Fin arity => .var (.aux i.val)
  let (outWires, ops) := (step.synthesize id dummyZi).build arity
  if ops.any opHasPub then
    .error "StepCircuitWithAdvice.validateNoPub: step circuit references raw public input (.pub) in constraints"
  else if outWires.toArray.any linHasPub then
    .error "StepCircuitWithAdvice.validateNoPub: step circuit references raw public input (.pub) in output wires"
  else
    .ok ()

/-- Validate at circuit build time that a pure `StepCircuit` emits no raw `.var (.pub _)` references
when synthesized on fresh `.aux` input wires (AUD-22). -/
def StepCircuit.validateNoPub {arity : Nat} (step : StepCircuit arity) : Except String Unit :=
  step.withUnitAdvice.validateNoPub

/-! ## Witness Allocation Helpers -/

section AllocHelpers

variable {F H : Type} [PrimeField F]

/-- Allocate a length-`n` witness vector from prover advice. -/
def allocVec (n : Nat) (get : H → Vector F n) : Circuit F H (Vector (Lin F) n) :=
  allocN n fun h _ => get h

/-- Allocate a `k`-limb non-native witness integer from prover advice. -/
def allocLimbs (k : Nat) (get : H → Limbs k F) : Circuit F H (Limbs k (Lin F)) := do
  let v ← allocN k fun h _ => (get h).limbs
  pure ⟨v⟩

/-- Allocate a `CurvePoint` witness `(x, y, isInf)` from prover advice. -/
def allocCurvePoint (get : H → CurvePoint F) : Circuit F H (CurvePoint (Lin F)) := do
  let v ← allocN 3 fun h _ =>
    let p := get h
    #v[p.x, p.y, p.isInf]
  pure ⟨v[0], v[1], v[2]⟩

/-- Allocate a `CycleRelaxedR1CSInstance` witness from prover advice. -/
def allocCycleRelaxed (arity k : Nat)
    (get : H → CycleRelaxedR1CSInstance arity k F) :
    Circuit F H (CycleRelaxedR1CSInstance arity k (Lin F)) := do
  let commW ← allocCurvePoint fun h => (get h).commW
  let commE ← allocCurvePoint fun h => (get h).commE
  let u ← alloc fun h _ => (get h).u
  let x ← Circuit.mapVec (Vector.ofFn id) fun j : Fin arity =>
    allocLimbs k fun h => (get h).x[j]
  pure ⟨commW, commE, u, x⟩

/-- Allocate a `CycleR1CSInstance` witness from prover advice. -/
def allocCycleR1CS (arity k : Nat)
    (get : H → CycleR1CSInstance arity k F) :
    Circuit F H (CycleR1CSInstance arity k (Lin F)) := do
  let commW ← allocCurvePoint fun h => (get h).commW
  let x ← Circuit.mapVec (Vector.ofFn id) fun j : Fin arity =>
    allocLimbs k fun h => (get h).x[j]
  pure ⟨commW, x⟩

end AllocHelpers

/-! ## Native IVC State Hash Helpers (Bit-for-Bit Match with In-Circuit Hashes) -/

/-- Native Primary IVC state hash returning both the truncated 250-bit `VestaFp` value and its
4 × 64-bit limb encoding (`H_P(ppDigest, i, z_0, z_i, U_2, r)`, D62 / AUD-18). -/
def ivcHashPrimaryOut {arity : Nat} (ppDigest : VestaFp) (i : Nat)
    (z0 zi : Vector VestaFp arity) (U2 : CycleRelaxedR1CSInstance 2 4 VestaFp)
    (r : VestaFp := 0) :
    IVCHashOut 4 VestaFp :=
  ivcStateHash (F := VestaFp) (rate := 2) (by omega) Vesta.poseidonT3Params
    ⟨ppDigest, VestaFp.ofNat i, z0, zi, U2, r⟩

/-- Native Primary IVC state hash (`VestaFp`, `< 2 ^ 250`), matching `primaryAugmentedBody`'s
in-circuit `ivcStateHashCompact` bit-for-bit. -/
def ivcHashPrimary {arity : Nat} (ppDigest : VestaFp) (i : Nat)
    (z0 zi : Vector VestaFp arity) (U2 : CycleRelaxedR1CSInstance 2 4 VestaFp)
    (r : VestaFp := 0) : VestaFp :=
  (ivcHashPrimaryOut ppDigest i z0 zi U2 r).hNative

/-- Native Secondary IVC state hash returning both the truncated 250-bit `PallasFp` value and its
4 × 64-bit limb encoding (`H_S(ppDigest, i, U_1, r)`, D62 / AUD-18). -/
def ivcHashSecondaryOut (ppDigest : PallasFp) (i : Nat)
    (U1 : CycleRelaxedR1CSInstance 2 4 PallasFp) (r : PallasFp := 0) : IVCHashOut 4 PallasFp :=
  ivcStateHash (F := PallasFp) (stateArity := 0) (rate := 2) (by omega) Pallas.poseidonT3Params
    ⟨ppDigest, PallasFp.ofNat i, #v[], #v[], U1, r⟩

/-- Native Secondary IVC state hash (`PallasFp`, `< 2 ^ 250`), matching `secondaryAugmentedBody`'s
in-circuit `ivcStateHashCompact` bit-for-bit. -/
def ivcHashSecondary (ppDigest : PallasFp) (i : Nat)
    (U1 : CycleRelaxedR1CSInstance 2 4 PallasFp) (r : PallasFp := 0) : PallasFp :=
  (ivcHashSecondaryOut ppDigest i U1 r).hNative

/-! ## Primary Augmented Step Circuit (over `VestaFp`, commits on `Pallas`) -/

/-- Prover-side private witness inputs to one step of the Primary augmented circuit. -/
structure PrimaryAdvice (arity : Nat) (UserH : Type) where
  userAdvice : UserH
  ppDigest : VestaFp
  i : VestaFp
  z0 : Vector VestaFp arity
  zi : Vector VestaFp arity
  U2 : CycleRelaxedR1CSInstance 2 4 VestaFp
  u2 : CycleR1CSInstance 2 4 VestaFp
  commT2 : CurvePoint VestaFp
  /-- Blinding salt `r_i` from the previous Primary state hash (`0` in base case, D62 / AUD-18). -/
  ri : VestaFp := 0
  /-- Fresh blinding salt `r_{i+1}` for this step's outgoing Primary state hash (D62 / AUD-18). -/
  rNext : VestaFp := 0
  deriving DecidableEq

/-- Convenience constructor for the Primary base-case (`i = 0`) advice with dummy `U2`, `u2`, and
`commT2` (all canonical infinity / zero limbs), `ri = 0`, and outgoing salt `rNext`. -/
def PrimaryAdvice.mkBase {arity : Nat} {UserH : Type}
    (userAdvice : UserH) (ppDigest : VestaFp) (z0 : Vector VestaFp arity)
    (rNext : VestaFp := 0) :
    PrimaryAdvice arity UserH where
  userAdvice := userAdvice
  ppDigest := ppDigest
  i := 0
  z0 := z0
  zi := z0
  U2 := defaultCycleRelaxedInstance 2 4
  u2 := defaultCycleR1CSInstance 2 4
  commT2 := CurvePoint.inf
  ri := 0
  rNext := rNext

/-- Body of Nova's Primary augmented step circuit over `VestaFp` (`pubIO : Vector (Lin VestaFp) 2`).

Public outputs enforced:
- `pubIO[0] = H_P(ppDigest, i + 1, z_0, z_{i+1}, U_2', r_next)` (250-bit truncated SAFE Poseidon
  hash blinded by `r_next`, D62 / AUD-18),
- `pubIO[1] = 0` when `i = 0`, else `limbsToField 64 u_2.x[1]` (forwarded Secondary output hash;
  injective in `VestaFp` because `cycleNovaNIFSVerifyCheckedCompact` enforces
  `u_2.x[1] < Pasta.p < Pasta.q = modulus VestaFp`). -/
def primaryAugmentedBody {arity : Nat} {UserH : Type}
    (step : StepCircuitWithAdvice arity UserH)
    (pubIO : Vector (Lin VestaFp) 2) :
    Circuit VestaFp (PrimaryAdvice arity UserH) Unit :=
  scope "primaryAugmented" do
    -- a. Allocate all private witness inputs from `PrimaryAdvice`.
    let ppDigest ← alloc fun h _ => h.ppDigest
    let i ← alloc fun h _ => h.i
    let z0 ← allocVec arity fun h => h.z0
    let zi ← allocVec arity fun h => h.zi
    let U2 ← allocCycleRelaxed 2 4 fun h => h.U2
    let u2 ← allocCycleR1CS 2 4 fun h => h.u2
    let commT2 ← allocCurvePoint fun h => h.commT2
    let ri ← alloc fun h _ => h.ri
    let rNext ← alloc fun h _ => h.rNext
    -- b. Detect base case `i = 0`.
    let isBase ← isZero i
    -- c. In the base case, enforce `z_i = z_0`.
    condAssertVecEq isBase zi z0
    -- d. Compute incoming Primary IVC state hash `H_P(ppDigest, i, z_0, z_i, U_2, r_i)`.
    let hIn ← ivcStateHashCompact (rate := 2) (by omega) Vesta.poseidonT3Params
      ⟨ppDigest, i, z0, zi, U2, ri⟩
    -- e. In recursive steps (`isBase = 0`), enforce `u_2.x[0] = hIn.hLimbs`.
    condAssertLimbsEq (1 - isBase) u2.x[0] hIn.hLimbs
    -- f. Verify and fold Secondary instance `u_2` into `U_2` (mod `Pasta.p`).
    let U2Folded ← cycleNovaNIFSVerifyCheckedCompact (rate := 2) (by omega)
      Vesta.poseidonT3Params Vesta.b 64 66 pLimbsVesta 255 128 (by omega)
      ⟨ppDigest, U2, u2, commT2⟩
    -- g. Select running Secondary instance: default in base case, folded otherwise.
    let U2Next ← selectCycleRelaxed isBase (defaultCycleRelaxedInstanceLin 2 4) U2Folded
    -- h. Execute one step of the user circuit `F : z_i ↦ z_{i+1}`.
    let zNext ← step.synthesize (·.userAdvice) zi
    -- i. Compute outgoing Primary IVC state hash `H_P(ppDigest, i + 1, z_0, z_{i+1}, U_2', r_next)`.
    let hOut ← ivcStateHashCompact (rate := 2) (by omega) Vesta.poseidonT3Params
      ⟨ppDigest, i + 1, z0, zNext, U2Next, rNext⟩
    -- j. Expose outgoing Primary hash on `pubIO[0]`.
    assertEq pubIO[0] hOut.hNative "primary output hash"
    -- k–m. Forward Secondary hash (`0` in base case, `u_2.x[1]` otherwise) on `pubIO[1]`.
    let u2x1Native := limbsToField 64 u2.x[1]
    let secOut ← select isBase 0 u2x1Native
    assertEq pubIO[1] secOut "secondary forwarded hash"

/-- Compile the Primary augmented step circuit for a `StepCircuitWithAdvice` using tracked
`PubShape` public-input allocation (`Vec 2`, D51), first validating that `step` emits no raw
`.var (.pub _)` references when synthesized on `.aux` input wires (AUD-22). -/
def compilePrimaryAugmented {arity : Nat} {UserH : Type}
    (step : StepCircuitWithAdvice arity UserH) :
    Except String (Compiled VestaFp (PrimaryAdvice arity UserH)) := do
  step.validateNoPub
  compileWithPubShape (In := Vec 2) (primaryAugmentedBody step)

/-- Compile the Primary augmented step circuit for a pure `StepCircuit` using tracked `PubShape`
public-input allocation (`Vec 2`, D51). -/
def compilePrimaryAugmentedPure {arity : Nat} (step : StepCircuit arity) :
    Except String (Compiled VestaFp (PrimaryAdvice arity Unit)) :=
  compilePrimaryAugmented step.withUnitAdvice

/-! ## Secondary Augmented Step Circuit (over `PallasFp`, commits on `Vesta`) -/

/-- Prover-side private witness inputs to one step of the Secondary augmented circuit. -/
structure SecondaryAdvice where
  ppDigest : PallasFp
  i : PallasFp
  U1 : CycleRelaxedR1CSInstance 2 4 PallasFp
  u1 : CycleR1CSInstance 2 4 PallasFp
  commT1 : CurvePoint PallasFp
  /-- Blinding salt `r_i` from the previous Secondary state hash (`0` in base case, D62 / AUD-18). -/
  ri : PallasFp := 0
  /-- Fresh blinding salt `r_{i+1}` for this step's outgoing Secondary state hash (D62 / AUD-18). -/
  rNext : PallasFp := 0
  deriving DecidableEq

/-- Convenience constructor for the Secondary base-case (`i = 0`) advice with `U1 = default`,
the base-case Primary instance `u1`, cross-term commitment `commT1`, `ri = 0`, and outgoing salt
`rNext`. -/
def SecondaryAdvice.mkBase (ppDigest : PallasFp)
    (u1 : CycleR1CSInstance 2 4 PallasFp) (commT1 : CurvePoint PallasFp := CurvePoint.inf)
    (rNext : PallasFp := 0) :
    SecondaryAdvice where
  ppDigest := ppDigest
  i := 0
  U1 := defaultCycleRelaxedInstance 2 4
  u1 := u1
  commT1 := commT1
  ri := 0
  rNext := rNext

/-- Body of Nova's Secondary augmented step circuit over `PallasFp` (`pubIO : Vector (Lin PallasFp) 2`).

Public outputs enforced:
- `pubIO[0] = u_1.x[0]` via `assertNativeMatchesLimbs 64 250` (enforcing `< 2 ^ 250` and exact
  4 × 64-bit limb equality, eliminating any `Pasta.q > Pasta.p` wraparound ambiguity),
- `pubIO[1] = H_S(ppDigest, i + 1, U_1', r_next)` (250-bit truncated SAFE Poseidon hash blinded
  by `r_next`, D62 / AUD-18). -/
def secondaryAugmentedBody (pubIO : Vector (Lin PallasFp) 2) :
    Circuit PallasFp SecondaryAdvice Unit :=
  scope "secondaryAugmented" do
    -- a. Allocate all private witness inputs from `SecondaryAdvice`.
    let ppDigest ← alloc fun h _ => h.ppDigest
    let i ← alloc fun h _ => h.i
    let U1 ← allocCycleRelaxed 2 4 fun h => h.U1
    let u1 ← allocCycleR1CS 2 4 fun h => h.u1
    let commT1 ← allocCurvePoint fun h => h.commT1
    let ri ← alloc fun h _ => h.ri
    let rNext ← alloc fun h _ => h.rNext
    -- b. Detect base case `i = 0`.
    let isBase ← isZero i
    -- c. In the base case, enforce `U_1 = default`.
    condAssertCycleRelaxedEq isBase U1 (defaultCycleRelaxedInstanceLin 2 4)
    -- d. In the base case, enforce `u_1.x[1] = 0`.
    condAssertLimbsEq isBase u1.x[1] (defaultZeroLimbsLin 4)
    -- e. Compute incoming Secondary IVC state hash `H_S(ppDigest, i, U_1, r_i)`.
    let hIn ← ivcStateHashCompact (stateArity := 0) (rate := 2) (by omega) Pallas.poseidonT3Params
      ⟨ppDigest, i, #v[], #v[], U1, ri⟩
    -- f. In recursive steps (`isBase = 0`), enforce `u_1.x[1] = hIn.hLimbs`.
    condAssertLimbsEq (1 - isBase) u1.x[1] hIn.hLimbs
    -- g. Verify and fold Primary instance `u_1` into `U_1` (mod `Pasta.q`).
    let U1Next ← cycleNovaNIFSVerifyCheckedCompact (rate := 2) (by omega)
      Pallas.poseidonT3Params Pallas.b 64 66 qLimbsPallas 255 128 (by omega)
      ⟨ppDigest, U1, u1, commT1⟩
    -- h. Compute outgoing Secondary IVC state hash `H_S(ppDigest, i + 1, U_1', r_next)`.
    let hOut ← ivcStateHashCompact (stateArity := 0) (rate := 2) (by omega) Pallas.poseidonT3Params
      ⟨ppDigest, i + 1, #v[], #v[], U1Next, rNext⟩
    -- i. Forward Primary hash `u_1.x[0]` on `pubIO[0]` with 250-bit range & limb check.
    assertNativeMatchesLimbs 64 novaHashBits pubIO[0] u1.x[0]
    -- j. Expose outgoing Secondary hash on `pubIO[1]`.
    assertEq pubIO[1] hOut.hNative "secondary output hash"

/-- Compile the Secondary augmented step circuit using tracked `PubShape` public-input allocation
(`Vec 2`, D51). -/
def compileSecondaryAugmented : Except String (Compiled PallasFp SecondaryAdvice) :=
  compileWithPubShape (In := Vec 2) secondaryAugmentedBody

end Lurk.Nova
