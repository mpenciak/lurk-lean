module

public import Lurk.Gadgets.Poseidon
public import Lurk.Gadgets.Curve
public import Lurk.Gadgets.DomainTag
public import Lurk.Gadgets.NonNative

/-!
# Poseidon-Sponge Fiat-Shamir Transcript (Random Oracle)

Duplex Poseidon sponge transcript for Nova's in-circuit folding verifier and Lurk commitments.
A width-`(rate + 1)` sponge holds capacity in lane `0` and rate in lanes `1 .. rate` (`rate ≥ 1`).

The transcript cursor (`pos`) and phase (`squeezing`) depend ONLY on the static sequence of
absorb/squeeze calls, never on witness values, so the compiled R1CS shape is uniform (D7).

Every circuit operation has a `*With` variant parameterized by an arbitrary permutation gadget
`perm : Vector (Lin F) (rate + 1) → Circuit F H (Vector (Lin F) (rate + 1))` so proofs compose
purely through `poseidonPermSpec` (docs/decisions.md, D12) — allowing zero-proof substitution of
optimized Poseidon implementations (e.g. `Lin.compact`).
-/

@[expose] public section

namespace Lurk

/-- State of a width-`(rate + 1)` Poseidon duplex sponge transcript.
Lane `0` is the capacity; lanes `1 .. rate` are the rate. `pos`, `squeezing`, and `remaining`
(the unconsumed tail of the declared SAFE `IOPattern`, AUD-36) are static compile-time state
independent of witness values. -/
@[ext]
structure TranscriptState (rate : Nat) (α : Type) where
  state : Vector α (rate + 1)
  pos : Nat
  squeezing : Bool
  remaining : DomainTag.IOPattern
  deriving DecidableEq, Repr

/-- Map a function across the sponge's field/wire lanes, preserving static cursor metadata. -/
def TranscriptState.map {rate : Nat} {α β : Type} (f : α → β)
    (st : TranscriptState rate α) : TranscriptState rate β where
  state := st.state.map f
  pos := st.pos
  squeezing := st.squeezing
  remaining := st.remaining

instance {rate : Nat} : Shape (TranscriptState rate) := ⟨TranscriptState.map⟩

@[simp] theorem evalShape_transcriptState {F : Type} [PrimeField F] {rate : Nat}
    (env : Env F) (st : TranscriptState rate (Lin F)) :
    evalShape (In := TranscriptState rate) env st =
      { state := st.state.map (Lin.eval env), pos := st.pos, squeezing := st.squeezing,
        remaining := st.remaining } := rfl

namespace Transcript

/-! ## Native Transcript Operations -/

section Native

variable {F : Type} [PrimeField F]

/-- Initialize a SAFE pattern-bound transcript (D18, matching Neptune's `sponge/api.rs`).
Loads `((DomainTag.ioPatternTag pat domainSep : Nat) : F)` into capacity lane `0`, sets all
rate lanes to `0`, and records `DomainTag.IOPattern.normalize pat` as the remaining expected
operations (AUD-36). For checked initialization that also validates `DomainTag.IOPattern.valid pat`,
use `initPattern?`. -/
def initPattern {rate : Nat} (pat : DomainTag.IOPattern) (domainSep : UInt32 := 0) :
    TranscriptState rate F where
  state := Vector.ofFn fun i : Fin (rate + 1) =>
    if i.val = 0 then ((DomainTag.ioPatternTag pat domainSep : Nat) : F) else 0
  pos := 0
  squeezing := false
  remaining := DomainTag.IOPattern.normalize pat

/-- Checked native SAFE transcript initialization (AUD-36): returns `none` if `pat` fails
`DomainTag.IOPattern.valid` (empty or any raw/coalesced count outside `1 .. 2^31 - 1`). -/
def initPattern? {rate : Nat} (pat : DomainTag.IOPattern) (domainSep : UInt32 := 0) :
    Option (TranscriptState rate F) :=
  if pat.valid then some (initPattern (rate := rate) pat domainSep) else none

/-- Whether every operation in the transcript's declared SAFE `IOPattern` has been consumed. -/
def isFinished {rate : Nat} (st : TranscriptState rate F) : Bool :=
  st.remaining.isEmpty

/-- Add `x` into lane `idx` (`idx < rate + 1`) of `v`. -/
def addLane {rate : Nat} (v : Vector F (rate + 1)) (idx : Nat) (x : F) :
    Vector F (rate + 1) :=
  Vector.ofFn fun i : Fin (rate + 1) => if i.val = idx then v[i] + x else v[i]

/-- Absorb a single field element into the duplex sponge.
If the sponge was squeezing or the rate buffer is full (`pos ≥ rate`), permute first and reset
the cursor to `0`. Advances `remaining` by one `absorb` via `IOPattern.stepAbsorb`. -/
def absorbFieldWith {rate : Nat} (_hr : 0 < rate)
    (perm : Vector F (rate + 1) → Vector F (rate + 1))
    (st : TranscriptState rate F) (x : F) : TranscriptState rate F :=
  let rem := st.remaining.stepAbsorb.getD []
  if st.squeezing || decide (rate ≤ st.pos) then
    let s' := perm st.state
    { state := addLane s' 1 x, pos := 1, squeezing := false, remaining := rem }
  else
    { state := addLane st.state (st.pos + 1) x, pos := st.pos + 1, squeezing := false,
      remaining := rem }

/-- Absorb a list of field elements in order. -/
def absorbFieldsWith {rate : Nat} (hr : 0 < rate)
    (perm : Vector F (rate + 1) → Vector F (rate + 1)) :
    TranscriptState rate F → List F → TranscriptState rate F
  | st, [] => st
  | st, x :: xs => absorbFieldsWith hr perm (absorbFieldWith hr perm st x) xs

/-- Absorb a Nova curve point `(x, y, isInf)` as three field elements. -/
def absorbPointWith {rate : Nat} (hr : 0 < rate)
    (perm : Vector F (rate + 1) → Vector F (rate + 1))
    (st : TranscriptState rate F) (p : CurvePoint F) : TranscriptState rate F :=
  absorbFieldsWith hr perm st [p.x, p.y, p.isInf]

/-- Absorb a non-native multi-limb integer `x : Limbs k` as its `k` little-endian limb field
elements (`x.limbs[0]` first). -/
def absorbLimbsWith {rate k : Nat} (hr : 0 < rate)
    (perm : Vector F (rate + 1) → Vector F (rate + 1))
    (st : TranscriptState rate F) (x : Limbs k F) : TranscriptState rate F :=
  absorbFieldsWith hr perm st x.limbs.toList

/-- Absorb a Lurk tagged pointer `(tag, hash)` as two field elements. -/
def absorbPtrWith {rate : Nat} (hr : 0 < rate)
    (perm : Vector F (rate + 1) → Vector F (rate + 1))
    (st : TranscriptState rate F) (p : Ptr F) : TranscriptState rate F :=
  absorbFieldsWith hr perm st [p.tag, p.hash]

/-- Squeeze one field-element challenge from the duplex sponge.
If the sponge was absorbing or all rate lanes were already squeezed (`pos ≥ rate`), permute
first and output lane `1`; otherwise output the next rate lane `pos + 1`. Advances `remaining`
by one `squeeze` via `IOPattern.stepSqueeze`. -/
def squeezeFieldWith {rate : Nat} (hr : 0 < rate)
    (perm : Vector F (rate + 1) → Vector F (rate + 1))
    (st : TranscriptState rate F) : F × TranscriptState rate F :=
  let rem := st.remaining.stepSqueeze.getD []
  if h : !st.squeezing || decide (rate ≤ st.pos) then
    let s' := perm st.state
    (s'[1]'(by omega), { state := s', pos := 1, squeezing := true, remaining := rem })
  else
    have hlt : st.pos + 1 < rate + 1 := by
      simp at h; omega
    (st.state[st.pos + 1]'hlt,
      { state := st.state, pos := st.pos + 1, squeezing := true, remaining := rem })

/-- Squeeze `k` field-element challenges in order. -/
def squeezeFieldsWith {rate : Nat} (hr : 0 < rate)
    (perm : Vector F (rate + 1) → Vector F (rate + 1)) :
    (k : Nat) → TranscriptState rate F → Vector F k × TranscriptState rate F
  | 0, st => (#v[], st)
  | k + 1, st =>
      let (out, st1) := squeezeFieldWith hr perm st
      let (rest, st2) := squeezeFieldsWith hr perm k st1
      (Vector.ofFn (fun i : Fin (k + 1) =>
        if h : i.val = 0 then out else rest[i.val - 1]'(by omega)), st2)

@[simp] theorem initPattern_remaining {rate : Nat} (pat : DomainTag.IOPattern)
    (domainSep : UInt32 := 0) :
    (initPattern (F := F) (rate := rate) pat domainSep).remaining =
      DomainTag.IOPattern.normalize pat := rfl

@[simp] theorem absorbFieldWith_remaining {rate : Nat} (hr : 0 < rate)
    (perm : Vector F (rate + 1) → Vector F (rate + 1))
    (st : TranscriptState rate F) (x : F) :
    (absorbFieldWith hr perm st x).remaining = st.remaining.stepAbsorb.getD [] := by
  dsimp only [absorbFieldWith]
  split <;> rfl

@[simp] theorem absorbFieldsWith_remaining {rate : Nat} (hr : 0 < rate)
    (perm : Vector F (rate + 1) → Vector F (rate + 1))
    (st : TranscriptState rate F) (xs : List F) :
    (absorbFieldsWith hr perm st xs).remaining =
      (st.remaining.stepAbsorbN xs.length).getD [] := by
  induction xs generalizing st with
  | nil => rfl
  | cons x xs ih =>
      simp only [absorbFieldsWith, List.length_cons, DomainTag.IOPattern.stepAbsorbN]
      rw [ih, absorbFieldWith_remaining]
      cases h : st.remaining.stepAbsorb with
      | none => simp
      | some pat' => rfl

@[simp] theorem absorbPointWith_remaining {rate : Nat} (hr : 0 < rate)
    (perm : Vector F (rate + 1) → Vector F (rate + 1))
    (st : TranscriptState rate F) (p : CurvePoint F) :
    (absorbPointWith hr perm st p).remaining = (st.remaining.stepAbsorbN 3).getD [] := by
  simp [absorbPointWith]

@[simp] theorem absorbLimbsWith_remaining {rate k : Nat} (hr : 0 < rate)
    (perm : Vector F (rate + 1) → Vector F (rate + 1))
    (st : TranscriptState rate F) (x : Limbs k F) :
    (absorbLimbsWith hr perm st x).remaining = (st.remaining.stepAbsorbN k).getD [] := by
  simp [absorbLimbsWith]

@[simp] theorem absorbPtrWith_remaining {rate : Nat} (hr : 0 < rate)
    (perm : Vector F (rate + 1) → Vector F (rate + 1))
    (st : TranscriptState rate F) (p : Ptr F) :
    (absorbPtrWith hr perm st p).remaining = (st.remaining.stepAbsorbN 2).getD [] := by
  simp [absorbPtrWith]

omit [PrimeField F] in
@[simp] theorem squeezeFieldWith_remaining {rate : Nat} (hr : 0 < rate)
    (perm : Vector F (rate + 1) → Vector F (rate + 1))
    (st : TranscriptState rate F) :
    (squeezeFieldWith hr perm st).2.remaining = st.remaining.stepSqueeze.getD [] := by
  dsimp only [squeezeFieldWith]
  split <;> rfl

omit [PrimeField F] in
@[simp] theorem squeezeFieldsWith_remaining {rate : Nat} (hr : 0 < rate)
    (perm : Vector F (rate + 1) → Vector F (rate + 1))
    (k : Nat) (st : TranscriptState rate F) :
    (squeezeFieldsWith hr perm k st).2.remaining =
      (st.remaining.stepSqueezeN k).getD [] := by
  induction k generalizing st with
  | zero => rfl
  | succ k ih =>
      simp only [squeezeFieldsWith, DomainTag.IOPattern.stepSqueezeN]
      rw [ih, squeezeFieldWith_remaining]
      cases h : st.remaining.stepSqueeze with
      | none => simp
      | some pat' => rfl

/-- Poseidon-backed native `absorbField`. -/
def absorbField {rate : Nat} (hr : 0 < rate) (params : PoseidonParams F (rate + 1))
    (st : TranscriptState rate F) (x : F) : TranscriptState rate F :=
  absorbFieldWith hr (poseidonPerm params) st x

/-- Poseidon-backed native `absorbFields`. -/
def absorbFields {rate : Nat} (hr : 0 < rate) (params : PoseidonParams F (rate + 1))
    (st : TranscriptState rate F) (xs : List F) : TranscriptState rate F :=
  absorbFieldsWith hr (poseidonPerm params) st xs

/-- Poseidon-backed native `absorbPoint`. -/
def absorbPoint {rate : Nat} (hr : 0 < rate) (params : PoseidonParams F (rate + 1))
    (st : TranscriptState rate F) (p : CurvePoint F) : TranscriptState rate F :=
  absorbPointWith hr (poseidonPerm params) st p

/-- Poseidon-backed native `absorbLimbs`. -/
def absorbLimbs {rate k : Nat} (hr : 0 < rate) (params : PoseidonParams F (rate + 1))
    (st : TranscriptState rate F) (x : Limbs k F) : TranscriptState rate F :=
  absorbLimbsWith hr (poseidonPerm params) st x

/-- Poseidon-backed native `absorbPtr`. -/
def absorbPtr {rate : Nat} (hr : 0 < rate) (params : PoseidonParams F (rate + 1))
    (st : TranscriptState rate F) (p : Ptr F) : TranscriptState rate F :=
  absorbPtrWith hr (poseidonPerm params) st p

/-- Poseidon-backed native `squeezeField`. -/
def squeezeField {rate : Nat} (hr : 0 < rate) (params : PoseidonParams F (rate + 1))
    (st : TranscriptState rate F) : F × TranscriptState rate F :=
  squeezeFieldWith hr (poseidonPerm params) st

/-- Poseidon-backed native `squeezeFields`. -/
def squeezeFields {rate : Nat} (hr : 0 < rate) (params : PoseidonParams F (rate + 1))
    (k : Nat) (st : TranscriptState rate F) : Vector F k × TranscriptState rate F :=
  squeezeFieldsWith hr (poseidonPerm params) k st

end Native

/-! ## R1CS Circuit Gadgets -/

section Gadgets

variable {F H : Type} [PrimeField F]

/-- Initialize an in-circuit SAFE pattern-bound transcript (D18, matching Neptune's `sponge/api.rs`)
loading `((DomainTag.ioPatternTag pat domainSep : Nat) : F)` into capacity lane `0` and seeding
`remaining := DomainTag.IOPattern.normalize pat` (0 constraints).
Prefer `initPatternGadget` in circuits so `DomainTag.IOPattern.valid pat` (`0 < count < 2^31`)
is also enforced at compile time via `guard`. -/
def initPatternLin {rate : Nat} (pat : DomainTag.IOPattern) (domainSep : UInt32 := 0) :
    TranscriptState rate (Lin F) where
  state := Vector.ofFn fun i : Fin (rate + 1) =>
    if i.val = 0 then .const ((DomainTag.ioPatternTag pat domainSep : Nat) : F) else 0
  pos := 0
  squeezing := false
  remaining := DomainTag.IOPattern.normalize pat

/-- Monadic circuit wrapper around `initPatternLin` (0 constraints, 0 allocations).
Enforces `DomainTag.IOPattern.valid pat` at compile time via `guard`, rejecting empty patterns
and any raw or coalesced op with `count = 0` or `count ≥ 2^31` (AUD-36). -/
def initPatternGadget {rate : Nat} (pat : DomainTag.IOPattern) (domainSep : UInt32 := 0) :
    Circuit F H (TranscriptState rate (Lin F)) := do
  guard pat.valid
    "transcriptInit: invalid SAFE IOPattern (must be non-empty with 0 < count < 2^31 after coalescing)"
  pure (initPatternLin pat domainSep)

/-- Compile-time check that every operation in the transcript's declared SAFE `IOPattern` has been
consumed (`st.remaining.isEmpty = true`, 0 constraints, 0 allocations, AUD-36). -/
def finishGadget {rate : Nat} (st : TranscriptState rate (Lin F)) : Circuit F H Unit :=
  scope "transcriptFinish" do
    guard st.remaining.isEmpty
      "transcriptFinish: declared SAFE IOPattern has unconsumed operations"

/-- Add linear combination `x` into lane `idx` of `v` (0 constraints). -/
def addLaneLin {rate : Nat} (v : Vector (Lin F) (rate + 1)) (idx : Nat) (x : Lin F) :
    Vector (Lin F) (rate + 1) :=
  Vector.ofFn fun i : Fin (rate + 1) => if i.val = idx then v[i] + x else v[i]

/-- In-circuit `absorbField` parameterized by any permutation gadget `perm`.
Enforces via `guard` that the declared `IOPattern` expects an `absorb` at this point (AUD-36). -/
@[specialize] def absorbFieldGadgetWith {rate : Nat} (_hr : 0 < rate)
    (perm : Vector (Lin F) (rate + 1) → Circuit F H (Vector (Lin F) (rate + 1)))
    (st : TranscriptState rate (Lin F)) (x : Lin F) :
    Circuit F H (TranscriptState rate (Lin F)) :=
  scope "transcriptAbsorb" do
    let nextRem := st.remaining.stepAbsorb
    guard nextRem.isSome
      "transcriptAbsorb: absorb does not match declared SAFE IOPattern"
    let rem := nextRem.getD []
    if st.squeezing || decide (rate ≤ st.pos) then
      let s' ← perm st.state
      pure { state := addLaneLin s' 1 x, pos := 1, squeezing := false, remaining := rem }
    else
      pure
        { state := addLaneLin st.state (st.pos + 1) x, pos := st.pos + 1, squeezing := false,
          remaining := rem }

/-- In-circuit `absorbFields` parameterized by any permutation gadget `perm`. -/
@[specialize] def absorbFieldsGadgetWith {rate : Nat} (hr : 0 < rate)
    (perm : Vector (Lin F) (rate + 1) → Circuit F H (Vector (Lin F) (rate + 1))) :
    TranscriptState rate (Lin F) → List (Lin F) → Circuit F H (TranscriptState rate (Lin F))
  | st, [] => pure st
  | st, x :: xs => do
      let st1 ← absorbFieldGadgetWith hr perm st x
      absorbFieldsGadgetWith hr perm st1 xs

/-- In-circuit `absorbPoint` for a Nova `CurvePoint (Lin F)` (`x`, `y`, `isInf`). -/
@[specialize] def absorbPointGadgetWith {rate : Nat} (hr : 0 < rate)
    (perm : Vector (Lin F) (rate + 1) → Circuit F H (Vector (Lin F) (rate + 1)))
    (st : TranscriptState rate (Lin F)) (p : CurvePoint (Lin F)) :
    Circuit F H (TranscriptState rate (Lin F)) :=
  scope "transcriptAbsorbPoint" do
    absorbFieldsGadgetWith hr perm st [p.x, p.y, p.isInf]

/-- In-circuit `absorbLimbs` for a non-native `Limbs k (Lin F)` integer (its `k` limb wires,
`limbs[0]` first). -/
@[specialize] def absorbLimbsGadgetWith {rate k : Nat} (hr : 0 < rate)
    (perm : Vector (Lin F) (rate + 1) → Circuit F H (Vector (Lin F) (rate + 1)))
    (st : TranscriptState rate (Lin F)) (x : Limbs k (Lin F)) :
    Circuit F H (TranscriptState rate (Lin F)) :=
  scope "transcriptAbsorbLimbs" do
    absorbFieldsGadgetWith hr perm st x.limbs.toList

/-- In-circuit `absorbPtr` for a Lurk `Ptr (Lin F)` (`tag`, `hash`). -/
@[specialize] def absorbPtrGadgetWith {rate : Nat} (hr : 0 < rate)
    (perm : Vector (Lin F) (rate + 1) → Circuit F H (Vector (Lin F) (rate + 1)))
    (st : TranscriptState rate (Lin F)) (p : Ptr (Lin F)) :
    Circuit F H (TranscriptState rate (Lin F)) :=
  scope "transcriptAbsorbPtr" do
    absorbFieldsGadgetWith hr perm st [p.tag, p.hash]

/-- In-circuit `squeezeField` parameterized by any permutation gadget `perm`.
Enforces via `guard` that the declared `IOPattern` expects a `squeeze` at this point (AUD-36). -/
@[specialize] def squeezeFieldGadgetWith {rate : Nat} (hr : 0 < rate)
    (perm : Vector (Lin F) (rate + 1) → Circuit F H (Vector (Lin F) (rate + 1)))
    (st : TranscriptState rate (Lin F)) :
    Circuit F H (Lin F × TranscriptState rate (Lin F)) :=
  scope "transcriptSqueeze" do
    let nextRem := st.remaining.stepSqueeze
    guard nextRem.isSome
      "transcriptSqueeze: squeeze does not match declared SAFE IOPattern"
    let rem := nextRem.getD []
    if h : !st.squeezing || decide (rate ≤ st.pos) then
      let s' ← perm st.state
      pure (s'[1]'(by omega), { state := s', pos := 1, squeezing := true, remaining := rem })
    else
      have hlt : st.pos + 1 < rate + 1 := by
        simp at h; omega
      pure (st.state[st.pos + 1]'hlt,
        { state := st.state, pos := st.pos + 1, squeezing := true, remaining := rem })

/-- In-circuit `squeezeFields` parameterized by any permutation gadget `perm`. -/
@[specialize] def squeezeFieldsGadgetWith {rate : Nat} (hr : 0 < rate)
    (perm : Vector (Lin F) (rate + 1) → Circuit F H (Vector (Lin F) (rate + 1))) :
    (k : Nat) → TranscriptState rate (Lin F) →
    Circuit F H (Vector (Lin F) k × TranscriptState rate (Lin F))
  | 0, st => pure (#v[], st)
  | k + 1, st => do
      let (out, st1) ← squeezeFieldGadgetWith hr perm st
      let (rest, st2) ← squeezeFieldsGadgetWith hr perm k st1
      pure (Vector.ofFn (fun i : Fin (k + 1) =>
        if h : i.val = 0 then out else rest[i.val - 1]'(by omega)), st2)

/-- Poseidon-backed in-circuit `absorbField`. -/
@[specialize] def absorbFieldGadget {rate : Nat} (hr : 0 < rate) (params : PoseidonParams F (rate + 1))
    (st : TranscriptState rate (Lin F)) (x : Lin F) (materializePeriod : Nat := 1) :
    Circuit F H (TranscriptState rate (Lin F)) :=
  absorbFieldGadgetWith hr (fun s => poseidonPermGadget params s materializePeriod) st x

/-- Poseidon-backed in-circuit `absorbFields`. -/
@[specialize] def absorbFieldsGadget {rate : Nat} (hr : 0 < rate) (params : PoseidonParams F (rate + 1))
    (st : TranscriptState rate (Lin F)) (xs : List (Lin F)) (materializePeriod : Nat := 1) :
    Circuit F H (TranscriptState rate (Lin F)) :=
  absorbFieldsGadgetWith hr (fun s => poseidonPermGadget params s materializePeriod) st xs

/-- Poseidon-backed in-circuit `absorbPoint`. -/
@[specialize] def absorbPointGadget {rate : Nat} (hr : 0 < rate) (params : PoseidonParams F (rate + 1))
    (st : TranscriptState rate (Lin F)) (p : CurvePoint (Lin F)) (materializePeriod : Nat := 1) :
    Circuit F H (TranscriptState rate (Lin F)) :=
  absorbPointGadgetWith hr (fun s => poseidonPermGadget params s materializePeriod) st p

/-- Poseidon-backed in-circuit `absorbLimbs`. -/
@[specialize] def absorbLimbsGadget {rate k : Nat} (hr : 0 < rate) (params : PoseidonParams F (rate + 1))
    (st : TranscriptState rate (Lin F)) (x : Limbs k (Lin F)) (materializePeriod : Nat := 1) :
    Circuit F H (TranscriptState rate (Lin F)) :=
  absorbLimbsGadgetWith hr (fun s => poseidonPermGadget params s materializePeriod) st x

/-- Poseidon-backed in-circuit `absorbPtr`. -/
@[specialize] def absorbPtrGadget {rate : Nat} (hr : 0 < rate) (params : PoseidonParams F (rate + 1))
    (st : TranscriptState rate (Lin F)) (p : Ptr (Lin F)) (materializePeriod : Nat := 1) :
    Circuit F H (TranscriptState rate (Lin F)) :=
  absorbPtrGadgetWith hr (fun s => poseidonPermGadget params s materializePeriod) st p

/-- Poseidon-backed in-circuit `squeezeField`. -/
@[specialize] def squeezeFieldGadget {rate : Nat} (hr : 0 < rate) (params : PoseidonParams F (rate + 1))
    (st : TranscriptState rate (Lin F)) (materializePeriod : Nat := 1) :
    Circuit F H (Lin F × TranscriptState rate (Lin F)) :=
  squeezeFieldGadgetWith hr (fun s => poseidonPermGadget params s materializePeriod) st

/-- Poseidon-backed in-circuit `squeezeFields`. -/
@[specialize] def squeezeFieldsGadget {rate : Nat} (hr : 0 < rate) (params : PoseidonParams F (rate + 1))
    (k : Nat) (st : TranscriptState rate (Lin F)) (materializePeriod : Nat := 1) :
    Circuit F H (Vector (Lin F) k × TranscriptState rate (Lin F)) :=
  squeezeFieldsGadgetWith hr (fun s => poseidonPermGadget params s materializePeriod) k st

end Gadgets

end Transcript

end Lurk
