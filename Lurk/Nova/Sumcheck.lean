module

public import Lurk.Nova.MLE
public import Lurk.Nova.Transcript

/-!
# Compressed Univariate Polynomials and Sumcheck Provers/Verifiers

Implements compressed degree-2 and degree-3 univariate round polynomials (`UniPolyDeg2`,
`UniPolyDeg3`) and the degree-2/degree-3 Sumcheck provers and verifiers used by Relaxed-R1CS
Spartan (`docs/compressed-snark-design.md` §6.1–§6.4):

- `UniPolyDeg2`: stores `(c0, c2)` and reconstructs `c1 := claim - 2 * c0 - c2`.
- `UniPolyDeg3`: stores `(c0, c2, c3)` and reconstructs `c1 := claim - 2 * c0 - c2 - c3`.
- `Sumcheck.proveProductDeg2`: degree-2 sumcheck for `∑ a[i] * b[i]`.
- `Sumcheck.proveBatchDeg2`: degree-2 sumcheck for Stage 3 shared-point batching
  `∑ (w[u] * bW[u] + beta * e[u] * bE[u])`.
- `Sumcheck.proveOuterDeg3`: degree-3 sumcheck for Stage 1 outer R1CS satisfaction
  `∑ eqTau[i] * (az[i] * bz[i] - u * cz[i] - e[i])`.
- `Sumcheck.verifyDeg2` / `Sumcheck.verifyDeg3`: Fiat-Shamir transcript replay and univariate
  evaluation chain returning `(challenges, finalEval, tr')`.

All vector indexing follows the MSB-first multilinear convention (`MLE.bindFirst`).
-/

@[expose] public section

namespace Lurk.Nova

/-! ## Compressed Univariate Round Polynomials (§6.1) -/

/-- Compressed degree-2 univariate polynomial `g(X) = c0 + c1 * X + c2 * X^2`, omitting `c1`
which is reconstructed from the round sum claim `S = g(0) + g(1)`. -/
structure UniPolyDeg2 (F : Type) where
  c0 : F
  c2 : F
  deriving BEq, DecidableEq, Inhabited

namespace UniPolyDeg2

/-- Reconstruct the linear coefficient `c1 = claim - 2 * c0 - c2` from `claim = g(0) + g(1)`. -/
@[inline] def c1 {F : Type} [PrimeField F] (p : UniPolyDeg2 F) (claim : F) : F :=
  claim - p.c0 - p.c0 - p.c2

/-- Evaluate `g(x) = c0 + x * (c1 + x * c2)` using `claim` to recover `c1`. -/
def eval {F : Type} [PrimeField F] (p : UniPolyDeg2 F) (claim x : F) : F :=
  let c1 := p.c1 claim
  p.c0 + x * (c1 + x * p.c2)

/-- Interpolate compressed `(c0, c2)` from evaluations `(y0, y1, y2) = (g(0), g(1), g(2))`. -/
def fromEvals {F : Type} [PrimeField F] [TranscriptField F] (y0 y1 y2 : F) : UniPolyDeg2 F :=
  let c0 := y0
  let c2 := (TranscriptField.inv2 : F) * (y2 - y1 - y1 + y0)
  { c0, c2 }

end UniPolyDeg2

/-- Compressed degree-3 univariate polynomial `g(X) = c0 + c1 * X + c2 * X^2 + c3 * X^3`, omitting
`c1` which is reconstructed from the round sum claim `S = g(0) + g(1)`. -/
structure UniPolyDeg3 (F : Type) where
  c0 : F
  c2 : F
  c3 : F
  deriving BEq, DecidableEq, Inhabited

namespace UniPolyDeg3

/-- Reconstruct the linear coefficient `c1 = claim - 2 * c0 - c2 - c3` from `claim = g(0) + g(1)`. -/
@[inline] def c1 {F : Type} [PrimeField F] (p : UniPolyDeg3 F) (claim : F) : F :=
  claim - p.c0 - p.c0 - p.c2 - p.c3

/-- Evaluate `g(x) = c0 + x * (c1 + x * (c2 + x * c3))` using `claim` to recover `c1`. -/
def eval {F : Type} [PrimeField F] (p : UniPolyDeg3 F) (claim x : F) : F :=
  let c1 := p.c1 claim
  p.c0 + x * (c1 + x * (p.c2 + x * p.c3))

/-- Interpolate compressed `(c0, c2, c3)` from `(y0, y1, y2, y3) = (g(0), g(1), g(2), g(3))`. -/
def fromEvals {F : Type} [PrimeField F] [TranscriptField F] (y0 y1 y2 y3 : F) : UniPolyDeg3 F :=
  let c0 := y0
  let threeY2 := y2 + y2 + y2
  let threeY1 := y1 + y1 + y1
  let c3 := (TranscriptField.inv6 : F) * (y3 - threeY2 + threeY1 - y0)
  let threeC3 := c3 + c3 + c3
  let c2 := (TranscriptField.inv2 : F) * (y2 - y1 - y1 + y0) - threeC3
  { c0, c2, c3 }

end UniPolyDeg3

/-! ## Sumcheck Proof Objects -/

/-- Degree-2 Sumcheck proof carrying one compressed polynomial per round. -/
structure SumcheckProofDeg2 (F : Type) where
  polys : Array (UniPolyDeg2 F)
  deriving BEq, DecidableEq, Inhabited

/-- Degree-3 Sumcheck proof carrying one compressed polynomial per round. -/
structure SumcheckProofDeg3 (F : Type) where
  polys : Array (UniPolyDeg3 F)
  deriving BEq, DecidableEq, Inhabited

/-! ## Sumcheck Provers & Verifiers -/

namespace Sumcheck

/-- Canonical per-round transcript label shared by all Sumcheck provers and verifiers. -/
@[inline] def roundLabel (label : String) (round : Nat) : String :=
  s!"{label}_{round}"

/-- Check that `arr.size == expected` and return a contextual error otherwise. -/
@[inline] def checkArrayLen {F : Type} (fnName arrName : String) (arr : Array F)
    (expected : Nat) : Except String Unit :=
  if arr.size != expected then
    throw s!"{fnName}: {arrName} length mismatch ({arr.size} vs {expected})"
  else
    pure ()

/-- Tail-recursive evaluation accumulator for `proveProductDeg2` over `i ∈ [0, half)` at
`X ∈ {0, 1, 2}` where `f(2) = 2 * f(1) - f(0)`. -/
@[specialize] def productRoundEvals {F : Type} [PrimeField F] (a b : Array F) (half : Nat)
    (i : Nat) (y0 y1 y2 : F) : F × F × F :=
  if _hi : i < half then
    if hBound : i + half < a.size ∧ i + half < b.size then
      let a0 := a[i]'(by omega)
      let a1 := a[i + half]
      let b0 := b[i]'(by omega)
      let b1 := b[i + half]
      let a2 := a1 + a1 - a0
      let b2 := b1 + b1 - b0
      productRoundEvals a b half (i + 1)
        (y0 + a0 * b0) (y1 + a1 * b1) (y2 + a2 * b2)
    else
      (y0, y1, y2)
  else
    (y0, y1, y2)
termination_by half - i

/-- Tail-recursive evaluation accumulator for `proveBatchDeg2` over `i ∈ [0, half)` at
`X ∈ {0, 1, 2}`, summing `w * bW + beta * (e * bE)`. -/
@[specialize] def batchRoundEvals {F : Type} [PrimeField F]
    (w e bW bE : Array F) (beta : F) (half : Nat)
    (i : Nat) (y0 y1 y2 : F) : F × F × F :=
  if _hi : i < half then
    if hBound : i + half < w.size ∧ i + half < e.size ∧
        i + half < bW.size ∧ i + half < bE.size then
      let w0 := w[i]'(by omega)
      let w1 := w[i + half]
      let e0 := e[i]'(by omega)
      let e1 := e[i + half]
      let bw0 := bW[i]'(by omega)
      let bw1 := bW[i + half]
      let be0 := bE[i]'(by omega)
      let be1 := bE[i + half]
      let w2 := w1 + w1 - w0
      let e2 := e1 + e1 - e0
      let bw2 := bw1 + bw1 - bw0
      let be2 := be1 + be1 - be0
      let y0' := y0 + (w0 * bw0 + beta * (e0 * be0))
      let y1' := y1 + (w1 * bw1 + beta * (e1 * be1))
      let y2' := y2 + (w2 * bw2 + beta * (e2 * be2))
      batchRoundEvals w e bW bE beta half (i + 1) y0' y1' y2'
    else
      (y0, y1, y2)
  else
    (y0, y1, y2)
termination_by half - i

/-- Tail-recursive evaluation accumulator for `proveOuterDeg3` over `i ∈ [0, half)` at
`X ∈ {0, 1, 2, 3}`, summing `q * (a * b - u * c - e)` where `f(2) = 2*f1 - f0` and
`f(3) = 3*f1 - 2*f0`. -/
@[specialize] def outerRoundEvals {F : Type} [PrimeField F]
    (eqTau az bz cz e : Array F) (u : F) (half : Nat)
    (i : Nat) (y0 y1 y2 y3 : F) : F × F × F × F :=
  if _hi : i < half then
    if hBound : i + half < eqTau.size ∧ i + half < az.size ∧
        i + half < bz.size ∧ i + half < cz.size ∧ i + half < e.size then
      let q0 := eqTau[i]'(by omega)
      let q1 := eqTau[i + half]
      let a0 := az[i]'(by omega)
      let a1 := az[i + half]
      let b0 := bz[i]'(by omega)
      let b1 := bz[i + half]
      let c0 := cz[i]'(by omega)
      let c1 := cz[i + half]
      let e0 := e[i]'(by omega)
      let e1 := e[i + half]
      let dq := q1 - q0
      let q2 := q1 + dq
      let q3 := q2 + dq
      let da := a1 - a0
      let a2 := a1 + da
      let a3 := a2 + da
      let db := b1 - b0
      let b2 := b1 + db
      let b3 := b2 + db
      let dc := c1 - c0
      let c2 := c1 + dc
      let c3 := c2 + dc
      let de := e1 - e0
      let e2 := e1 + de
      let e3 := e2 + de
      let y0' := y0 + q0 * (a0 * b0 - u * c0 - e0)
      let y1' := y1 + q1 * (a1 * b1 - u * c1 - e1)
      let y2' := y2 + q2 * (a2 * b2 - u * c2 - e2)
      let y3' := y3 + q3 * (a3 * b3 - u * c3 - e3)
      outerRoundEvals eqTau az bz cz e u half (i + 1) y0' y1' y2' y3'
    else
      (y0, y1, y2, y3)
  else
    (y0, y1, y2, y3)
termination_by half - i

/-- Generic Sumcheck prover round loop parameterized by table-size validation, univariate round
polynomial construction, transcript serialization, and state folding (`MLE.bindFirst`). -/
@[specialize] def proveRoundsAux {F P S : Type} [PrimeField F] [TranscriptField F]
    (fnName : String)
    (checkSize : S → Nat → Bool)
    (roundPoly : S → Nat → P)
    (encodePoly : P → Array F)
    (bindState : S → F → S)
    (label : String) (numRounds j : Nat) (tr : ByteTranscript)
    (state : S) (polys : Array P) (rs : Array F) :
    Except String (Array P × Array F × S × ByteTranscript) :=
  if _hj : j < numRounds then
    let half := 2 ^ (numRounds - 1 - j)
    let expected := 2 * half
    if !checkSize state expected then
      throw s!"{fnName}: round {j} table length mismatch (expected {expected})"
    else
      let poly := roundPoly state half
      let rLabel := roundLabel label j
      let tr1 := TranscriptField.absorbArray tr rLabel (encodePoly poly)
      let (rj, tr2) := TranscriptField.squeeze tr1 rLabel
      let state' := bindState state rj
      proveRoundsAux fnName checkSize roundPoly encodePoly bindState
        label numRounds (j + 1) tr2 state' (polys.push poly) (rs.push rj)
  else
    pure (polys, rs, state, tr)
termination_by numRounds - j

/-- Generic Sumcheck verifier round loop replaying compressed round polynomials against
`ByteTranscript` and updating the running claim. -/
@[specialize] def verifyRoundsAux {F P : Type} [PrimeField F] [TranscriptField F]
    (encodePoly : P → Array F) (evalPoly : P → F → F → F)
    (label : String) (polys : Array P) (j : Nat)
    (claim : F) (rs : Array F) (tr : ByteTranscript) :
    Array F × F × ByteTranscript :=
  if hj : j < polys.size then
    let p := polys[j]
    let rLabel := roundLabel label j
    let tr1 := TranscriptField.absorbArray tr rLabel (encodePoly p)
    let (rj, tr2) := TranscriptField.squeeze tr1 rLabel
    verifyRoundsAux encodePoly evalPoly label polys (j + 1)
      (evalPoly p claim rj) (rs.push rj) tr2
  else
    (rs, claim, tr)
termination_by polys.size - j

/-- Prove a degree-2 product sumcheck for `∑_{x ∈ {0,1}^numRounds} a[x] * b[x]`.
Absorbs `#[poly.c0, poly.c2]` per round under `roundLabel label j` and folds `a, b` via
`MLE.bindFirst`. Returns `(proof, r, a[0], b[0], tr')`. -/
def proveProductDeg2 {F : Type} [PrimeField F] [TranscriptField F]
    (tr : ByteTranscript) (label : String) (numRounds : Nat)
    (a b : Array F) :
    Except String (SumcheckProofDeg2 F × Array F × F × F × ByteTranscript) := do
  let expected := 2 ^ numRounds
  checkArrayLen "Sumcheck.proveProductDeg2" "a" a expected
  checkArrayLen "Sumcheck.proveProductDeg2" "b" b expected
  let (polys, rs, (aFinal, bFinal), tr') ←
    proveRoundsAux
      (fnName := "Sumcheck.proveProductDeg2")
      (checkSize := fun (curA, curB) exp => curA.size == exp && curB.size == exp)
      (roundPoly := fun (curA, curB) half =>
        let (y0, y1, y2) := productRoundEvals curA curB half 0 0 0 0
        UniPolyDeg2.fromEvals y0 y1 y2)
      (encodePoly := fun p => #[p.c0, p.c2])
      (bindState := fun (curA, curB) rj => (MLE.bindFirst curA rj, MLE.bindFirst curB rj))
      label numRounds 0 tr (a, b)
      (Array.emptyWithCapacity numRounds) (Array.emptyWithCapacity numRounds)
  if ha : 0 < aFinal.size then
    if hb : 0 < bFinal.size then
      pure ({ polys }, rs, aFinal[0], bFinal[0], tr')
    else
      throw "Sumcheck.proveProductDeg2: empty b after folding"
  else
    throw "Sumcheck.proveProductDeg2: empty a after folding"

/-- Prove a degree-2 batched evaluation sumcheck for
`∑_{u ∈ {0,1}^numRounds} (w[u] * bW[u] + beta * e[u] * bE[u])` (Stage 3 shared-point batching).
Returns `(proof, r, w[0], e[0], tr')`. -/
def proveBatchDeg2 {F : Type} [PrimeField F] [TranscriptField F]
    (tr : ByteTranscript) (label : String) (numRounds : Nat)
    (w e bW bE : Array F) (beta : F) :
    Except String (SumcheckProofDeg2 F × Array F × F × F × ByteTranscript) := do
  let expected := 2 ^ numRounds
  checkArrayLen "Sumcheck.proveBatchDeg2" "w" w expected
  checkArrayLen "Sumcheck.proveBatchDeg2" "e" e expected
  checkArrayLen "Sumcheck.proveBatchDeg2" "bW" bW expected
  checkArrayLen "Sumcheck.proveBatchDeg2" "bE" bE expected
  let (polys, rs, (wFinal, eFinal, _, _), tr') ←
    proveRoundsAux
      (fnName := "Sumcheck.proveBatchDeg2")
      (checkSize := fun (cw, ce, cbW, cbE) exp =>
        cw.size == exp && ce.size == exp && cbW.size == exp && cbE.size == exp)
      (roundPoly := fun (cw, ce, cbW, cbE) half =>
        let (y0, y1, y2) := batchRoundEvals cw ce cbW cbE beta half 0 0 0 0
        UniPolyDeg2.fromEvals y0 y1 y2)
      (encodePoly := fun p => #[p.c0, p.c2])
      (bindState := fun (cw, ce, cbW, cbE) rj =>
        (MLE.bindFirst cw rj, MLE.bindFirst ce rj, MLE.bindFirst cbW rj, MLE.bindFirst cbE rj))
      label numRounds 0 tr (w, e, bW, bE)
      (Array.emptyWithCapacity numRounds) (Array.emptyWithCapacity numRounds)
  if hw : 0 < wFinal.size then
    if he : 0 < eFinal.size then
      pure ({ polys }, rs, wFinal[0], eFinal[0], tr')
    else
      throw "Sumcheck.proveBatchDeg2: empty e after folding"
  else
    throw "Sumcheck.proveBatchDeg2: empty w after folding"

/-- Prove the Stage 1 degree-3 outer Spartan sumcheck for
`∑_{x ∈ {0,1}^numRounds} eqTau[x] * (az[x] * bz[x] - u * cz[x] - e[x])`.
Binds all 5 tables via `MLE.bindFirst` and returns `(proof, r, az[0], bz[0], cz[0], e[0], tr')`. -/
def proveOuterDeg3 {F : Type} [PrimeField F] [TranscriptField F]
    (tr : ByteTranscript) (label : String) (numRounds : Nat)
    (eqTau az bz cz e : Array F) (u : F) :
    Except String (SumcheckProofDeg3 F × Array F × F × F × F × F × ByteTranscript) := do
  let expected := 2 ^ numRounds
  checkArrayLen "Sumcheck.proveOuterDeg3" "eqTau" eqTau expected
  checkArrayLen "Sumcheck.proveOuterDeg3" "az" az expected
  checkArrayLen "Sumcheck.proveOuterDeg3" "bz" bz expected
  checkArrayLen "Sumcheck.proveOuterDeg3" "cz" cz expected
  checkArrayLen "Sumcheck.proveOuterDeg3" "e" e expected
  let (polys, rs, (_, aFinal, bFinal, cFinal, eFinal), tr') ←
    proveRoundsAux
      (fnName := "Sumcheck.proveOuterDeg3")
      (checkSize := fun (cq, ca, cb, cc, ce) exp =>
        cq.size == exp && ca.size == exp && cb.size == exp && cc.size == exp && ce.size == exp)
      (roundPoly := fun (cq, ca, cb, cc, ce) half =>
        let (y0, y1, y2, y3) := outerRoundEvals cq ca cb cc ce u half 0 0 0 0 0
        UniPolyDeg3.fromEvals y0 y1 y2 y3)
      (encodePoly := fun p => #[p.c0, p.c2, p.c3])
      (bindState := fun (cq, ca, cb, cc, ce) rj =>
        (MLE.bindFirst cq rj, MLE.bindFirst ca rj, MLE.bindFirst cb rj,
         MLE.bindFirst cc rj, MLE.bindFirst ce rj))
      label numRounds 0 tr (eqTau, az, bz, cz, e)
      (Array.emptyWithCapacity numRounds) (Array.emptyWithCapacity numRounds)
  if ha : 0 < aFinal.size then
    if hb : 0 < bFinal.size then
      if hc : 0 < cFinal.size then
        if he : 0 < eFinal.size then
          pure ({ polys }, rs, aFinal[0], bFinal[0], cFinal[0], eFinal[0], tr')
        else
          throw "Sumcheck.proveOuterDeg3: empty e after folding"
      else
        throw "Sumcheck.proveOuterDeg3: empty cz after folding"
    else
      throw "Sumcheck.proveOuterDeg3: empty bz after folding"
  else
    throw "Sumcheck.proveOuterDeg3: empty az after folding"

/-- Verify a degree-2 Sumcheck proof against `initialClaim` by replaying `numRounds` rounds
with `ByteTranscript`. Checks `proof.polys.size == numRounds` and returns `(r, finalEval, tr')`. -/
def verifyDeg2 {F : Type} [PrimeField F] [TranscriptField F]
    (tr : ByteTranscript) (label : String) (numRounds : Nat)
    (initialClaim : F) (proof : SumcheckProofDeg2 F) :
    Except String (Array F × F × ByteTranscript) := do
  if proof.polys.size != numRounds then
    throw s!"Sumcheck.verifyDeg2: round count mismatch ({proof.polys.size} vs {numRounds})"
  pure (verifyRoundsAux (fun p => #[p.c0, p.c2]) UniPolyDeg2.eval
    label proof.polys 0 initialClaim (Array.emptyWithCapacity numRounds) tr)

/-- Verify a degree-3 Sumcheck proof against `initialClaim` by replaying `numRounds` rounds
with `ByteTranscript`. Checks `proof.polys.size == numRounds` and returns `(r, finalEval, tr')`. -/
def verifyDeg3 {F : Type} [PrimeField F] [TranscriptField F]
    (tr : ByteTranscript) (label : String) (numRounds : Nat)
    (initialClaim : F) (proof : SumcheckProofDeg3 F) :
    Except String (Array F × F × ByteTranscript) := do
  if proof.polys.size != numRounds then
    throw s!"Sumcheck.verifyDeg3: round count mismatch ({proof.polys.size} vs {numRounds})"
  pure (verifyRoundsAux (fun p => #[p.c0, p.c2, p.c3]) UniPolyDeg3.eval
    label proof.polys 0 initialClaim (Array.emptyWithCapacity numRounds) tr)

end Sumcheck

end Lurk.Nova
