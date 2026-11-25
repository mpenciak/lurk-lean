module

public import Lurk.Nova.RelaxedR1CS

/-!
# MSB-First Multilinear Extensions and Sparse Matrix Evaluation for Spartan

Implements big-endian (MSB-first) multilinear polynomial operations over any `[PrimeField F]`
(`docs/compressed-snark-design.md` §3.2–§3.3, decision `D80`):

- **MSB-first hypercube convention**: index `i ∈ [0, 2^s)` encodes `(x_0, ..., x_{s-1}) ∈ {0, 1}^s`
  with `i = ∑_{j=0}^{s-1} x_j · 2^{s - 1 - j}`, so `x_0` selects the first half (`0`) vs. the second
  half (`1`) of an array (`MLE.bindFirst`).
- **Equality polynomial `EqPoly`**: point evaluation (`eval`, `evalBits`) and full hypercube table
  generation (`evals`, built backward from `j = s - 1` down to `0` so the table is MSB-first).
- **Split-`Z` layout and sparse R1CS matrices**: `assembleSplitZ`, `evalUX`, `evalSparseMatrix`,
  parallel `evalSparseABC`, and single-pass `buildBoundMatrixRowComb` using `R1CSShape.spartanCol`.
-/

@[expose] public section

namespace Lurk.Nova

/-! ## Equality Polynomial (`EqPoly`) -/

namespace EqPoly

/-- Tail-recursive loop for `EqPoly.eval`. -/
@[specialize] def evalLoop {F : Type} [PrimeField F] (r x : Array F) (j : Nat) (acc : F) : F :=
  if h : j < r.size then
    if hx : j < x.size then
      let rj := r[j]
      let xj := x[j]
      let term := rj * xj + (1 - rj) * (1 - xj)
      evalLoop r x (j + 1) (acc * term)
    else
      acc
  else
    acc
termination_by r.size - j

/-- Evaluate the multilinear equality polynomial `eq~(r, x) = ∏_{j=0}^{s-1} (r_j x_j + (1 - r_j)(1 - x_j))`.
Returns `0` if `r.size ≠ x.size`. -/
@[specialize] def eval {F : Type} [PrimeField F] (r x : Array F) : F :=
  if r.size != x.size then 0
  else evalLoop r x 0 1

/-- Tail-recursive loop for `EqPoly.evalBits`. -/
@[specialize] def evalBitsLoop {F : Type} [PrimeField F] (r : Array F) (idx : Nat)
    (j : Nat) (acc : F) : F :=
  if h : j < r.size then
    let rj := r[j]
    let factor := if idx.testBit (r.size - 1 - j) then rj else 1 - rj
    evalBitsLoop r idx (j + 1) (acc * factor)
  else
    acc
termination_by r.size - j

/-- Evaluate `eq~(r, bits(idx))` using MSB-first bit ordering (`r[j]` corresponds to
`idx.testBit (r.size - 1 - j)`). -/
@[specialize] def evalBits {F : Type} [PrimeField F] (r : Array F) (idx : Nat) : F :=
  evalBitsLoop r idx 0 1

/-- Recursive MSB-first expansion of `EqPoly.evals` from coordinate `j` to `r.size - 1`.
Folding from `j = r.size - 1` up to `0` keeps coordinate `0` as the outermost MSB split
(`(1 - r[0]) * ·` in the first half, `r[0] * ·` in the second half). -/
@[specialize] def evalsFrom {F : Type} [PrimeField F] (r : Array F) (j : Nat) : Array F :=
  if hj : j < r.size then
    let sub := evalsFrom r (j + 1)
    let rj := r[j]
    let oneSubR := 1 - rj
    sub.map (oneSubR * ·) ++ sub.map (rj * ·)
  else
    #[1]
termination_by r.size - j

/-- Build the length-`2^r.size` Lagrange evaluation table `[eq~(r, bits(0)), ..., eq~(r, bits(2^s - 1))]`
in MSB-first variable order. -/
@[specialize, inline] def evals {F : Type} [PrimeField F] (r : Array F) : Array F :=
  evalsFrom r 0

end EqPoly

/-! ## Multilinear Extensions (`MLE`) and Sparse R1CS Evaluation -/

namespace MLE

/-- Pad `v` with trailing zeros up to `targetLen` (no-op if `v.size ≥ targetLen`).
Under MSB-first indexing, trailing zeros live exclusively where the top `k - s'` MSB coordinates
are all `0`. -/
@[inline] def padPow2Zero {F : Type} [PrimeField F] (v : Array F) (targetLen : Nat) : Array F :=
  if v.size < targetLen then v ++ Array.replicate (targetLen - v.size) 0 else v

/-- Bind the first (MSB) variable of a table `v` of length `2 * half` to `r0`:
`(bindFirst v r0)[j] = v[j] + r0 * (v[j + half] - v[j]) = (1 - r0) * v[j] + r0 * v[j + half]`. -/
@[specialize] def bindFirst {F : Type} [PrimeField F] (v : Array F) (r0 : F) : Array F :=
  let half := v.size / 2
  Array.ofFn (n := half) fun j : Fin half =>
    let lo := v[j.val]'(by omega)
    let hi := v[j.val + half]'(by omega)
    lo + r0 * (hi - lo)

/-- Evaluate the multilinear extension of `v` at MSB-first point `r` by folding `bindFirst` across
`r` (zero-padding `v` to `2^r.size` if `0 < v.size < 2^r.size`). -/
@[specialize] def eval {F : Type} [PrimeField F] (v r : Array F) : F :=
  if v.isEmpty then 0
  else
    let target := 2 ^ r.size
    let vPad := if v.size < target then padPow2Zero v target else v
    (r.foldl bindFirst vPad).getD 0 0

/-- Lift an `s'`-variable MSB-first evaluation point `r` to `k` variables by prepending `k - r.size`
zeros at the MSB front (no-op if `r.size ≥ k`). -/
@[inline] def liftPointMSB {F : Type} [PrimeField F] (k : Nat) (r : Array F) : Array F :=
  if r.size < k then Array.replicate (k - r.size) 0 ++ r else r

/-- Tail-recursive loop for `MLE.innerProd`. -/
@[specialize] def innerProdLoop {F : Type} [PrimeField F] (a b : Array F) (i : Nat) (acc : F) : F :=
  if h : i < min a.size b.size then
    let ai := a[i]
    let bi := b[i]
    let acc' := if ai == 0 || bi == 0 then acc else acc + ai * bi
    innerProdLoop a b (i + 1) acc'
  else
    acc
termination_by min a.size b.size - i

/-- Inner product `∑_{i=0}^{min a.size b.size - 1} a[i] * b[i]`. -/
@[specialize, inline] def innerProd {F : Type} [PrimeField F] (a b : Array F) : F :=
  innerProdLoop a b 0 0

/-- Assemble the split-`Z` vector `Z_pad = W_pad ++ UX_pad` of length `2 * shape.paddedVarsHalf`,
where `W_pad` holds `W` zero-padded to `N_W = shape.paddedVarsHalf` (`y_0 = 0`) and `UX_pad` holds
`(u, X)` zero-padded to `N_W` (`y_0 = 1`). -/
def assembleSplitZ {F : Type} [PrimeField F] (shape : R1CSShape F)
    (W : Array F) (u : F) (X : Array F) : Array F :=
  let nW := shape.paddedVarsHalf
  padPow2Zero W nW ++ padPow2Zero (#[u] ++ X) nW

/-- Tail-recursive loop for `MLE.evalUX`. -/
@[specialize] def evalUXLoop {F : Type} [PrimeField F] (X : Array F) (r'y : Array F)
    (k : Nat) (acc : F) : F :=
  if hk : k < X.size then
    let acc' := acc + X[k] * EqPoly.evalBits r'y (k + 1)
    evalUXLoop X r'y (k + 1) acc'
  else
    acc
termination_by X.size - k

/-- Verifier helper computing `UX_pad~(r'y) = u * eq~(r'y, bits(0)) + ∑_k X[k] * eq~(r'y, bits(k+1))`
in `O((1 + X.size) * r'y.size)` field operations without materializing a length-`N_W` vector. -/
@[specialize] def evalUX {F : Type} [PrimeField F] (u : F) (X : Array F) (r'y : Array F) : F :=
  evalUXLoop X r'y 0 (u * EqPoly.evalBits r'y 0)

/-- Tail-recursive sparse row dot product with `eqRy` under `R1CSShape.spartanCol` remapping,
avoiding field multiplication for unit coefficients `±1` and zero `eqRy` entries. -/
@[specialize] def evalSparseRowLoop {F : Type} [PrimeField F] (numAux paddedVarsHalf : Nat)
    (row : Row F) (eqRy : Array F) (negOne : F) (k : Nat) (acc : F) : F :=
  if hk : k < row.size then
    let (j, c) := row[k]
    let col := R1CSShape.spartanCol numAux paddedVarsHalf j
    let acc' :=
      if hcol : col < eqRy.size then
        let ry := eqRy[col]
        if c == 1 then acc + ry
        else if c == negOne then acc - ry
        else if ry != 0 then acc + c * ry
        else acc
      else acc
    evalSparseRowLoop numAux paddedVarsHalf row eqRy negOne (k + 1) acc'
  else
    acc
termination_by row.size - k

/-- Tail-recursive outer loop for `MLE.evalSparseMatrix`. -/
@[specialize] def evalSparseMatrixLoop {F : Type} [PrimeField F] (numAux paddedVarsHalf : Nat)
    (M : Array (Row F)) (eqRx eqRy : Array F) (negOne : F) (i : Nat) (acc : F) : F :=
  if hi : i < min M.size eqRx.size then
    let rx := eqRx[i]
    let acc' :=
      if rx == 0 then acc
      else
        let rowVal := evalSparseRowLoop numAux paddedVarsHalf M[i] eqRy negOne 0 0
        if rowVal == 0 then acc else acc + rx * rowVal
    evalSparseMatrixLoop numAux paddedVarsHalf M eqRx eqRy negOne (i + 1) acc'
  else
    acc
termination_by min M.size eqRx.size - i

/-- Evaluate the multilinear extension `M~(r_x, r_y) = ∑_i eqRx[i] * ∑_{(j, c) ∈ M[i]} c * eqRy[spartanCol j]`
given precomputed `eqRx = EqPoly.evals r_x` and `eqRy = EqPoly.evals r_y`. -/
@[specialize] def evalSparseMatrix {F : Type} [PrimeField F] (numAux paddedVarsHalf : Nat)
    (M : Array (Row F)) (eqRx eqRy : Array F) : F :=
  evalSparseMatrixLoop numAux paddedVarsHalf M eqRx eqRy (-(1 : F)) 0 0

/-- Evaluate `(A~(r_x, r_y), B~(r_x, r_y), C~(r_x, r_y))` in parallel via `Task.spawn` when the
shape is non-trivial (`shape.ipaKeySize ≥ 128`). -/
@[specialize] def evalSparseABC {F : Type} [PrimeField F] (shape : R1CSShape F)
    (r_x r_y : Array F) : F × F × F :=
  let numAux := shape.numAux
  let nW := shape.paddedVarsHalf
  if shape.ipaKeySize < 128 then
    let eqRx := EqPoly.evals r_x
    let eqRy := EqPoly.evals r_y
    (evalSparseMatrix numAux nW shape.r1cs.a eqRx eqRy,
     evalSparseMatrix numAux nW shape.r1cs.b eqRx eqRy,
     evalSparseMatrix numAux nW shape.r1cs.c eqRx eqRy)
  else
    let eqRxTask := Task.spawn fun _ => EqPoly.evals r_x
    let eqRy := EqPoly.evals r_y
    let eqRx := eqRxTask.get
    let aTask := Task.spawn fun _ => evalSparseMatrix numAux nW shape.r1cs.a eqRx eqRy
    let bTask := Task.spawn fun _ => evalSparseMatrix numAux nW shape.r1cs.b eqRx eqRy
    let cVal := evalSparseMatrix numAux nW shape.r1cs.c eqRx eqRy
    (aTask.get, bTask.get, cVal)

/-- Accumulate `scale * row` into dense array `acc` at indices `R1CSShape.spartanCol numAux nW j`
via in-place `Array.modify`. -/
@[specialize] def accumBoundRowLoop {F : Type} [PrimeField F] (numAux paddedVarsHalf : Nat)
    (row : Row F) (scale negOne : F) (k : Nat) (acc : Array F) : Array F :=
  if hk : k < row.size then
    let (j, c) := row[k]
    let col := R1CSShape.spartanCol numAux paddedVarsHalf j
    let delta :=
      if c == 1 then scale
      else if c == negOne then -scale
      else scale * c
    let acc' := acc.modify col (· + delta)
    accumBoundRowLoop numAux paddedVarsHalf row scale negOne (k + 1) acc'
  else
    acc
termination_by row.size - k

/-- Tail-recursive outer loop for `MLE.buildBoundMatrixRowComb`. -/
@[specialize] def buildBoundMatrixLoop {F : Type} [PrimeField F]
    (numAux nW : Nat) (matA matB matC : Array (Row F))
    (eqRx : Array F) (rIn rIn2 negOne : F) (m i : Nat) (acc : Array F) : Array F :=
  if hi : i < m then
    if hrx : i < eqRx.size then
      let rx := eqRx[i]
      let acc :=
        if rx == 0 then acc
        else
          let acc := if ha : i < matA.size then
            accumBoundRowLoop numAux nW matA[i] rx negOne 0 acc else acc
          let acc :=
            if rIn == 0 then acc
            else if hb : i < matB.size then
              accumBoundRowLoop numAux nW matB[i] (rx * rIn) negOne 0 acc else acc
          let acc :=
            if rIn2 == 0 then acc
            else if hc : i < matC.size then
              accumBoundRowLoop numAux nW matC[i] (rx * rIn2) negOne 0 acc else acc
          acc
      buildBoundMatrixLoop numAux nW matA matB matC eqRx rIn rIn2 negOne m (i + 1) acc
    else
      acc
  else
    acc
termination_by m - i

/-- Build the bound row-combination table `M_{r_x}` of length `2 * shape.paddedVarsHalf` in a single
sparse pass over `A, B, C`, accumulating `M_rx[spartanCol j] += eqRx[i] * coeff` scaled by
`1`, `rIn`, and `rIn^2`. -/
@[specialize] def buildBoundMatrixRowComb {F : Type} [PrimeField F] (shape : R1CSShape F)
    (eqRx : Array F) (rIn : F) : Array F :=
  let nAux := shape.numAux
  let nW := shape.paddedVarsHalf
  let matA := shape.r1cs.a
  let matB := shape.r1cs.b
  let matC := shape.r1cs.c
  let m := min (max matA.size (max matB.size matC.size)) eqRx.size
  let init := Array.replicate (2 * nW) (0 : F)
  buildBoundMatrixLoop nAux nW matA matB matC eqRx rIn (rIn * rIn) (-(1 : F)) m 0 init

end MLE

end Lurk.Nova
