module

public import Lurk.Curve.MSM
public import Lurk.Gadgets.Poseidon
public import Lurk.Gadgets.DomainTag

/-!
# Pedersen Commitments & Deterministic Poseidon Generator Derivation

Pure-Lean try-and-increment hash-to-curve using our verified Neptune Poseidon (`t = 3`)
permutation (`Lurk/Gadgets/Poseidon.lean`) with dedicated domain tags in `DomainTag.lean`
(docs/decisions.md D44):
- Derives deterministic, prefix-stable Pedersen generator bases `(G_0, ..., G_{n-1}, H)` for
  both `Pallas` (base `PallasFp`, scalar `VestaFp`) and `Vesta` (base `VestaFp`, scalar `PallasFp`).
- Uses `sqrtCanonical` (even canonical representative) for deterministic `y`-coordinate selection.
- Since both Pasta curves have prime order (cofactor 1), every affine point on `y² = x³ + 5` is a
  valid generator of the full group.
- Provides `GeneratorParams`, `commit`, `commitBlinded`, `commitAffine`, and `commitBlindedAffine`
  backed by parallel signed-bucket Pippenger MSM (`Lurk/Curve/MSM.lean`).
-/

namespace Lurk

/-! ## Pallas Pedersen Commitments (base `PallasFp`, scalars `VestaFp`) -/

namespace Pallas

@[expose] public section

/-- Production Neptune Poseidon (`t = 3`, `R_F = 8`, `R_P = 55`, `x^5`) over `PallasFp`. -/
def poseidonT3Params : PoseidonParams PallasFp 3 :=
  PoseidonParams.mkNeptuneParams 3 4 55

/-- Try-and-increment hash-to-curve on Pallas using Neptune Poseidon (`t = 3`):
evaluates `x = poseidonPerm(tag, idx, attempt)[1]` for `attempt = 0, ..., 1023` until
`x³ + 5` is a quadratic residue in `PallasFp`, then selects its canonical even square root `y`.
Returns `none` if all 1024 attempts fail (never silently falling back to `Affine.generator`,
AUD-25). -/
def hashToCurveWithParams (params : PoseidonParams PallasFp 3) (tag idx : Nat) : Option Affine :=
  Id.run do
    let tagF : PallasFp := PallasFp.ofNat tag
    let idxF : PallasFp := PallasFp.ofNat idx
    for attempt in [:1024] do
      let x := (poseidonPerm params #v[tagF, idxF, PallasFp.ofNat attempt])[1]
      let rhs := x.sqr * x + b
      match rhs.sqrtCanonical with
      | some y =>
        let p : Affine := ⟨x, y, false⟩
        if p.isOnCurve then return some p
      | none => pure ()
    return none

/-- Checked derivation of the `idx`-th Pallas Pedersen message generator `G_idx`
(`DomainTag.pedersenGenPallasTag`). Returns `none` if try-and-increment exhausts 1024 attempts. -/
def deriveGenerator? (idx : Nat) : Option Affine :=
  hashToCurveWithParams poseidonT3Params DomainTag.pedersenGenPallasTag idx

/-- Checked derivation of the Pallas Pedersen blinding generator `H`
(`DomainTag.pedersenGenPallasBlindingTag`). Returns `none` if try-and-increment exhausts 1024
attempts. -/
def deriveBlindingGenerator? : Option Affine :=
  hashToCurveWithParams poseidonT3Params DomainTag.pedersenGenPallasBlindingTag 0

/-- Derive the `idx`-th Pallas Pedersen message generator `G_idx` (`DomainTag.pedersenGenPallasTag`).
Returns `Affine.inf` (never `Affine.generator`) if try-and-increment ever fails; prefer
`deriveGenerator?` or `GeneratorParams.generateChecked` for explicit error handling. -/
def deriveGenerator (idx : Nat) : Affine :=
  (deriveGenerator? idx).getD Affine.inf

/-- Derive the Pallas Pedersen blinding generator `H` (`DomainTag.pedersenGenPallasBlindingTag`).
Returns `Affine.inf` (never `Affine.generator`) if try-and-increment ever fails; prefer
`deriveBlindingGenerator?` or `GeneratorParams.generateChecked` for explicit error handling. -/
def deriveBlindingGenerator : Affine :=
  deriveBlindingGenerator?.getD Affine.inf

end

public section

/-- Pedersen commitment generator parameters `(G_0, ..., G_{n-1}, H)` on Pallas, with a pre-packed
`64 * gens.size`-byte `ByteArray` cache (`packedBases`) so repeated MSM commitments avoid
re-packing immutable generator bases.

**Cache invariant (`AUD-28`)**: `GeneratorParams.mk` is `private` so external callers cannot
construct stale or forged `(gens, h, packedBases)` records via raw constructors or `{ ck with ... }`
updates. Always construct or update keys via `generate`, `generateChecked`, `ofGens`, `withGens`,
`withH`, or `normalize`, and validate externally deserialized keys via `isValidPackedBases` /
`normalize`. `BEq` compares `(gens, h)` only and excludes the derived `packedBases` cache. -/
structure GeneratorParams where
  private mk ::
  /-- Message generators `G_0, ..., G_{n-1}`. -/
  gens : Array Affine
  /-- Domain-separated blinding generator `H`. -/
  h : Affine
  /-- Pre-packed little-endian Montgomery limbs `(x, y)` for `gens` (`64` bytes/pt). -/
  packedBases : ByteArray := ByteArray.empty

namespace GeneratorParams

/-- Construct `GeneratorParams` from explicit generators `gens` and blinding generator `h`,
always computing `packedBases := packBases gens` so the cache cannot be stale or forged (AUD-28). -/
def ofGens (gens : Array Affine) (h : Affine) : GeneratorParams :=
  ⟨gens, h, packBases gens⟩

@[simp] theorem ofGens_gens (gens : Array Affine) (h : Affine) :
    (ofGens gens h).gens = gens := by rfl

@[simp] theorem ofGens_h (gens : Array Affine) (h : Affine) :
    (ofGens gens h).h = h := by rfl

@[simp] theorem ofGens_packedBases (gens : Array Affine) (h : Affine) :
    (ofGens gens h).packedBases = packBases gens := by rfl

/-- Deterministically generate `n` Pallas Pedersen message generators plus blinding generator `H`,
returning `.error` if any try-and-increment derivation exhausts its 1024 attempts (AUD-25).
Parallelizes across chunks with `Task.spawn` when `n ≥ 64`, packing `packedBases` in the same
pass. -/
def generateChecked (n : Nat) : Except String GeneratorParams := do
  let params := poseidonT3Params
  let some h := hashToCurveWithParams params DomainTag.pedersenGenPallasBlindingTag 0
    | throw "Pallas.GeneratorParams.generateChecked: failed to derive blinding generator H"
  if n == 0 then
    return ⟨#[], h, ByteArray.empty⟩
  if n < 64 then
    let mut gens : Array Affine := Array.mkEmpty n
    for i in [:n] do
      let some g := hashToCurveWithParams params DomainTag.pedersenGenPallasTag i
        | throw s!"Pallas.GeneratorParams.generateChecked: failed to derive generator G_{i}"
      gens := gens.push g
    return ⟨gens, h, packBases gens⟩
  let numChunks := min 16 ((n + 15) / 16)
  let chunkSize := (n + numChunks - 1) / numChunks
  let mut tasks : Array (Task (Except String (Array Affine × ByteArray))) := Array.mkEmpty numChunks
  for t in [:numChunks] do
    let lo := t * chunkSize
    let hi := min n (lo + chunkSize)
    if lo < hi then
      tasks := tasks.push (Task.spawn fun _ => do
        let mut chunk : Array Affine := Array.mkEmpty (hi - lo)
        for i in [lo:hi] do
          let some g := hashToCurveWithParams params DomainTag.pedersenGenPallasTag i
            | throw s!"Pallas.GeneratorParams.generateChecked: failed to derive generator G_{i}"
          chunk := chunk.push g
        return (chunk, packBases chunk))
  let mut gens : Array Affine := Array.mkEmpty n
  let mut packed : ByteArray := ByteArray.emptyWithCapacity (n * 64)
  for task in tasks do
    let (ch, chBytes) ← task.get
    gens := gens ++ ch
    packed := packed ++ chBytes
  return ⟨gens, h, packed⟩

/-- Deterministically generate `n` Pallas Pedersen message generators plus blinding generator `H`.
Delegates to `generateChecked`; if derivation ever failed (probability `2^-1024` per point under
D44 Neptune Poseidon), returns an empty key with `h = Affine.inf` (never `Affine.generator`, and
rejected by all size / validity checks). -/
def generate (n : Nat) : GeneratorParams :=
  match generateChecked n with
  | .ok ck => ck
  | .error _ => ⟨#[], Affine.inf, ByteArray.empty⟩

end GeneratorParams

end

@[expose] public section

/-- Equality on `GeneratorParams` compares `(gens, h)` and excludes the derived `packedBases`
cache (AUD-28). -/
instance : BEq GeneratorParams where
  beq a b := a.gens == b.gens && a.h == b.h

instance : Inhabited GeneratorParams :=
  ⟨GeneratorParams.ofGens #[] Affine.inf⟩

namespace GeneratorParams

/-- Return a copy of `ck` with updated message generators `gens` and freshly recomputed
`packedBases := packBases gens` (AUD-28). -/
def withGens (ck : GeneratorParams) (gens : Array Affine) : GeneratorParams :=
  ofGens gens ck.h

/-- Return a copy of `ck` with updated blinding generator `h` and normalized `packedBases`
(AUD-28). -/
def withH (ck : GeneratorParams) (h : Affine) : GeneratorParams :=
  ofGens ck.gens h

/-- Rebuild `packedBases := packBases ck.gens` so any externally supplied key has a consistent
pre-packed base table (AUD-28). -/
def normalize (ck : GeneratorParams) : GeneratorParams :=
  ofGens ck.gens ck.h

/-- Check whether `ck.packedBases` matches `packBases ck.gens` byte-for-byte (AUD-28). -/
def isValidPackedBases (ck : GeneratorParams) : Bool :=
  ck.packedBases == packBases ck.gens

end GeneratorParams

/-- Unblinded Pedersen vector commitment `∑_{i} vals[i] · G_i` on Pallas.
Precondition: `vals.size ≤ params.gens.size` (trailing entries beyond `params.gens.size` are
ignored by `msm`; use `commitChecked` to enforce key sufficiency, AUD-21). -/
def commit (params : GeneratorParams) (vals : Array VestaFp) : Jacobian :=
  if params.packedBases.size == params.gens.size * 64 then
    msmPrepacked params.packedBases vals
  else
    msm params.gens vals

/-- Blinded Pedersen vector commitment `∑_{i} vals[i] · G_i + blind · H` on Pallas.
Precondition: `vals.size ≤ params.gens.size` (use `commitBlindedChecked` to enforce, AUD-21). -/
def commitBlinded (params : GeneratorParams) (vals : Array VestaFp) (blind : VestaFp) : Jacobian :=
  (commit params vals).add (params.h.scalarMul blind)

/-- Unblinded Pedersen vector commitment in affine form on Pallas.
Precondition: `vals.size ≤ params.gens.size` (use `commitAffineChecked` to enforce, AUD-21). -/
def commitAffine (params : GeneratorParams) (vals : Array VestaFp) : Affine :=
  (commit params vals).toAffine

/-- Blinded Pedersen vector commitment in affine form on Pallas.
Precondition: `vals.size ≤ params.gens.size` (use `commitBlindedAffineChecked` to enforce,
AUD-21). -/
def commitBlindedAffine (params : GeneratorParams) (vals : Array VestaFp) (blind : VestaFp) :
    Affine :=
  (commitBlinded params vals blind).toAffine

/-- Checked unblinded Pedersen vector commitment on Pallas, rejecting `vals.size > params.gens.size`
instead of silently truncating high coordinates (AUD-21). -/
def commitChecked (params : GeneratorParams) (vals : Array VestaFp) : Except String Jacobian := do
  if vals.size > params.gens.size then
    throw s!"Pallas.commitChecked: vector length ({vals.size}) exceeds generator count ({params.gens.size})"
  if params.packedBases.size == params.gens.size * 64 then
    msmPrepackedChecked params.packedBases vals
  else
    msmChecked params.gens vals

/-- Checked blinded Pedersen vector commitment on Pallas, rejecting `vals.size > params.gens.size`
(AUD-21). -/
def commitBlindedChecked (params : GeneratorParams) (vals : Array VestaFp) (blind : VestaFp) :
    Except String Jacobian := do
  let c ← commitChecked params vals
  pure (c.add (params.h.scalarMul blind))

/-- Checked unblinded Pedersen vector commitment in affine form on Pallas, rejecting
`vals.size > params.gens.size` (AUD-21). -/
def commitAffineChecked (params : GeneratorParams) (vals : Array VestaFp) :
    Except String Affine := do
  let c ← commitChecked params vals
  pure c.toAffine

/-- Checked blinded Pedersen vector commitment in affine form on Pallas, rejecting
`vals.size > params.gens.size` (AUD-21). -/
def commitBlindedAffineChecked (params : GeneratorParams) (vals : Array VestaFp)
    (blind : VestaFp) : Except String Affine := do
  let c ← commitBlindedChecked params vals blind
  pure c.toAffine

end

end Pallas

/-! ## Vesta Pedersen Commitments (base `VestaFp`, scalars `PallasFp`) -/

namespace Vesta

@[expose] public section

/-- Production Neptune Poseidon (`t = 3`, `R_F = 8`, `R_P = 55`, `x^5`) over `VestaFp`. -/
def poseidonT3Params : PoseidonParams VestaFp 3 :=
  PoseidonParams.mkNeptuneParams 3 4 55

/-- Try-and-increment hash-to-curve on Vesta using Neptune Poseidon (`t = 3`):
evaluates `x = poseidonPerm(tag, idx, attempt)[1]` for `attempt = 0, ..., 1023` until
`x³ + 5` is a quadratic residue in `VestaFp`, then selects its canonical even square root `y`.
Returns `none` if all 1024 attempts fail (never silently falling back to `Affine.generator`,
AUD-25). -/
def hashToCurveWithParams (params : PoseidonParams VestaFp 3) (tag idx : Nat) : Option Affine :=
  Id.run do
    let tagF : VestaFp := VestaFp.ofNat tag
    let idxF : VestaFp := VestaFp.ofNat idx
    for attempt in [:1024] do
      let x := (poseidonPerm params #v[tagF, idxF, VestaFp.ofNat attempt])[1]
      let rhs := x.sqr * x + b
      match rhs.sqrtCanonical with
      | some y =>
        let p : Affine := ⟨x, y, false⟩
        if p.isOnCurve then return some p
      | none => pure ()
    return none

/-- Checked derivation of the `idx`-th Vesta Pedersen message generator `G_idx`
(`DomainTag.pedersenGenVestaTag`). Returns `none` if try-and-increment exhausts 1024 attempts. -/
def deriveGenerator? (idx : Nat) : Option Affine :=
  hashToCurveWithParams poseidonT3Params DomainTag.pedersenGenVestaTag idx

/-- Checked derivation of the Vesta Pedersen blinding generator `H`
(`DomainTag.pedersenGenVestaBlindingTag`). Returns `none` if try-and-increment exhausts 1024
attempts. -/
def deriveBlindingGenerator? : Option Affine :=
  hashToCurveWithParams poseidonT3Params DomainTag.pedersenGenVestaBlindingTag 0

/-- Derive the `idx`-th Vesta Pedersen message generator `G_idx` (`DomainTag.pedersenGenVestaTag`).
Returns `Affine.inf` (never `Affine.generator`) if try-and-increment ever fails; prefer
`deriveGenerator?` or `GeneratorParams.generateChecked` for explicit error handling. -/
def deriveGenerator (idx : Nat) : Affine :=
  (deriveGenerator? idx).getD Affine.inf

/-- Derive the Vesta Pedersen blinding generator `H` (`DomainTag.pedersenGenVestaBlindingTag`).
Returns `Affine.inf` (never `Affine.generator`) if try-and-increment ever fails; prefer
`deriveBlindingGenerator?` or `GeneratorParams.generateChecked` for explicit error handling. -/
def deriveBlindingGenerator : Affine :=
  deriveBlindingGenerator?.getD Affine.inf

end

public section

/-- Pedersen commitment generator parameters `(G_0, ..., G_{n-1}, H)` on Vesta, with a pre-packed
`64 * gens.size`-byte `ByteArray` cache (`packedBases`) so repeated MSM commitments avoid
re-packing immutable generator bases.

**Cache invariant (`AUD-28`)**: `GeneratorParams.mk` is `private` so external callers cannot
construct stale or forged `(gens, h, packedBases)` records via raw constructors or `{ ck with ... }`
updates. Always construct or update keys via `generate`, `generateChecked`, `ofGens`, `withGens`,
`withH`, or `normalize`, and validate externally deserialized keys via `isValidPackedBases` /
`normalize`. `BEq` compares `(gens, h)` only and excludes the derived `packedBases` cache. -/
structure GeneratorParams where
  private mk ::
  /-- Message generators `G_0, ..., G_{n-1}`. -/
  gens : Array Affine
  /-- Domain-separated blinding generator `H`. -/
  h : Affine
  /-- Pre-packed little-endian Montgomery limbs `(x, y)` for `gens` (`64` bytes/pt). -/
  packedBases : ByteArray := ByteArray.empty

namespace GeneratorParams

/-- Construct `GeneratorParams` from explicit generators `gens` and blinding generator `h`,
always computing `packedBases := packBases gens` so the cache cannot be stale or forged (AUD-28). -/
def ofGens (gens : Array Affine) (h : Affine) : GeneratorParams :=
  ⟨gens, h, packBases gens⟩

@[simp] theorem ofGens_gens (gens : Array Affine) (h : Affine) :
    (ofGens gens h).gens = gens := by rfl

@[simp] theorem ofGens_h (gens : Array Affine) (h : Affine) :
    (ofGens gens h).h = h := by rfl

@[simp] theorem ofGens_packedBases (gens : Array Affine) (h : Affine) :
    (ofGens gens h).packedBases = packBases gens := by rfl

/-- Deterministically generate `n` Vesta Pedersen message generators plus blinding generator `H`,
returning `.error` if any try-and-increment derivation exhausts its 1024 attempts (AUD-25).
Parallelizes across chunks with `Task.spawn` when `n ≥ 64`, packing `packedBases` in the same
pass. -/
def generateChecked (n : Nat) : Except String GeneratorParams := do
  let params := poseidonT3Params
  let some h := hashToCurveWithParams params DomainTag.pedersenGenVestaBlindingTag 0
    | throw "Vesta.GeneratorParams.generateChecked: failed to derive blinding generator H"
  if n == 0 then
    return ⟨#[], h, ByteArray.empty⟩
  if n < 64 then
    let mut gens : Array Affine := Array.mkEmpty n
    for i in [:n] do
      let some g := hashToCurveWithParams params DomainTag.pedersenGenVestaTag i
        | throw s!"Vesta.GeneratorParams.generateChecked: failed to derive generator G_{i}"
      gens := gens.push g
    return ⟨gens, h, packBases gens⟩
  let numChunks := min 16 ((n + 15) / 16)
  let chunkSize := (n + numChunks - 1) / numChunks
  let mut tasks : Array (Task (Except String (Array Affine × ByteArray))) := Array.mkEmpty numChunks
  for t in [:numChunks] do
    let lo := t * chunkSize
    let hi := min n (lo + chunkSize)
    if lo < hi then
      tasks := tasks.push (Task.spawn fun _ => do
        let mut chunk : Array Affine := Array.mkEmpty (hi - lo)
        for i in [lo:hi] do
          let some g := hashToCurveWithParams params DomainTag.pedersenGenVestaTag i
            | throw s!"Vesta.GeneratorParams.generateChecked: failed to derive generator G_{i}"
          chunk := chunk.push g
        return (chunk, packBases chunk))
  let mut gens : Array Affine := Array.mkEmpty n
  let mut packed : ByteArray := ByteArray.emptyWithCapacity (n * 64)
  for task in tasks do
    let (ch, chBytes) ← task.get
    gens := gens ++ ch
    packed := packed ++ chBytes
  return ⟨gens, h, packed⟩

/-- Deterministically generate `n` Vesta Pedersen message generators plus blinding generator `H`.
Delegates to `generateChecked`; if derivation ever failed (probability `2^-1024` per point under
D44 Neptune Poseidon), returns an empty key with `h = Affine.inf` (never `Affine.generator`, and
rejected by all size / validity checks). -/
def generate (n : Nat) : GeneratorParams :=
  match generateChecked n with
  | .ok ck => ck
  | .error _ => ⟨#[], Affine.inf, ByteArray.empty⟩

end GeneratorParams

end

@[expose] public section

/-- Equality on `GeneratorParams` compares `(gens, h)` and excludes the derived `packedBases`
cache (AUD-28). -/
instance : BEq GeneratorParams where
  beq a b := a.gens == b.gens && a.h == b.h

instance : Inhabited GeneratorParams :=
  ⟨GeneratorParams.ofGens #[] Affine.inf⟩

namespace GeneratorParams

/-- Return a copy of `ck` with updated message generators `gens` and freshly recomputed
`packedBases := packBases gens` (AUD-28). -/
def withGens (ck : GeneratorParams) (gens : Array Affine) : GeneratorParams :=
  ofGens gens ck.h

/-- Return a copy of `ck` with updated blinding generator `h` and normalized `packedBases`
(AUD-28). -/
def withH (ck : GeneratorParams) (h : Affine) : GeneratorParams :=
  ofGens ck.gens h

/-- Rebuild `packedBases := packBases ck.gens` so any externally supplied key has a consistent
pre-packed base table (AUD-28). -/
def normalize (ck : GeneratorParams) : GeneratorParams :=
  ofGens ck.gens ck.h

/-- Check whether `ck.packedBases` matches `packBases ck.gens` byte-for-byte (AUD-28). -/
def isValidPackedBases (ck : GeneratorParams) : Bool :=
  ck.packedBases == packBases ck.gens

end GeneratorParams

/-- Unblinded Pedersen vector commitment `∑_{i} vals[i] · G_i` on Vesta.
Precondition: `vals.size ≤ params.gens.size` (trailing entries beyond `params.gens.size` are
ignored by `msm`; use `commitChecked` to enforce key sufficiency, AUD-21). -/
def commit (params : GeneratorParams) (vals : Array PallasFp) : Jacobian :=
  if params.packedBases.size == params.gens.size * 64 then
    msmPrepacked params.packedBases vals
  else
    msm params.gens vals

/-- Blinded Pedersen vector commitment `∑_{i} vals[i] · G_i + blind · H` on Vesta.
Precondition: `vals.size ≤ params.gens.size` (use `commitBlindedChecked` to enforce, AUD-21). -/
def commitBlinded (params : GeneratorParams) (vals : Array PallasFp) (blind : PallasFp) : Jacobian :=
  (commit params vals).add (params.h.scalarMul blind)

/-- Unblinded Pedersen vector commitment in affine form on Vesta.
Precondition: `vals.size ≤ params.gens.size` (use `commitAffineChecked` to enforce, AUD-21). -/
def commitAffine (params : GeneratorParams) (vals : Array PallasFp) : Affine :=
  (commit params vals).toAffine

/-- Blinded Pedersen vector commitment in affine form on Vesta.
Precondition: `vals.size ≤ params.gens.size` (use `commitBlindedAffineChecked` to enforce,
AUD-21). -/
def commitBlindedAffine (params : GeneratorParams) (vals : Array PallasFp) (blind : PallasFp) :
    Affine :=
  (commitBlinded params vals blind).toAffine

/-- Checked unblinded Pedersen vector commitment on Vesta, rejecting `vals.size > params.gens.size`
instead of silently truncating high coordinates (AUD-21). -/
def commitChecked (params : GeneratorParams) (vals : Array PallasFp) : Except String Jacobian := do
  if vals.size > params.gens.size then
    throw s!"Vesta.commitChecked: vector length ({vals.size}) exceeds generator count ({params.gens.size})"
  if params.packedBases.size == params.gens.size * 64 then
    msmPrepackedChecked params.packedBases vals
  else
    msmChecked params.gens vals

/-- Checked blinded Pedersen vector commitment on Vesta, rejecting `vals.size > params.gens.size`
(AUD-21). -/
def commitBlindedChecked (params : GeneratorParams) (vals : Array PallasFp) (blind : PallasFp) :
    Except String Jacobian := do
  let c ← commitChecked params vals
  pure (c.add (params.h.scalarMul blind))

/-- Checked unblinded Pedersen vector commitment in affine form on Vesta, rejecting
`vals.size > params.gens.size` (AUD-21). -/
def commitAffineChecked (params : GeneratorParams) (vals : Array PallasFp) :
    Except String Affine := do
  let c ← commitChecked params vals
  pure c.toAffine

/-- Checked blinded Pedersen vector commitment in affine form on Vesta, rejecting
`vals.size > params.gens.size` (AUD-21). -/
def commitBlindedAffineChecked (params : GeneratorParams) (vals : Array PallasFp)
    (blind : PallasFp) : Except String Affine := do
  let c ← commitBlindedChecked params vals blind
  pure c.toAffine

end

end Vesta

end Lurk
