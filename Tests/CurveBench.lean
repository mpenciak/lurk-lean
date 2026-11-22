module

public import Lurk.Curve.Pedersen

/-!
# Native Pasta Curve & Parallel Pippenger MSM Benchmarks

Benchmarks native Pallas/Vesta Jacobian curve operations (`double`, `addMixed`, `add`, `scalarMul`,
`batchToAffine`, `sqrt`), Pedersen generator derivation (`GeneratorParams.generate`), and
sequential vs. parallel signed-bucket Pippenger MSM at `2^10`, `2^14`, and `2^16` points.
-/

public section

namespace Tests.CurveBench

open Lurk

private def splitmix64 (state : UInt64) : UInt64 × UInt64 :=
  let s := state + 0x9e3779b97f4a7c15
  let z := (s ^^^ (s >>> 30)) * 0xbf58476d1ce4e5b9
  let z := (z ^^^ (z >>> 27)) * 0x94d049bb133111eb
  (s, z ^^^ (z >>> 31))

private def nextNat256 (state : UInt64) : UInt64 × Nat :=
  let (s1, w0) := splitmix64 state
  let (s2, w1) := splitmix64 s1
  let (s3, w2) := splitmix64 s2
  let (s4, w3) := splitmix64 s3
  let n := w0.toNat + (w1.toNat <<< 64) + (w2.toNat <<< 128) + (w3.toNat <<< 192)
  (s4, n)

private def fmtFixed1 (num den : Nat) : String :=
  if den == 0 then "0.0"
  else
    let tenths := (num * 10 + den / 2) / den
    s!"{tenths / 10}.{tenths % 10}"

private def fmtFixed2 (num den : Nat) : String :=
  if den == 0 then "∞"
  else
    let hundredths := (num * 100 + den / 2) / den
    let frac := hundredths % 100
    let fracStr := if frac < 10 then s!"0{frac}" else s!"{frac}"
    s!"{hundredths / 100}.{fracStr}"

private def timeRun {α : Type} (run : Unit → α) : IO (Nat × α) := do
  let t0 ← IO.monoNanosNow
  let r := run ()
  let t1 ← IO.monoNanosNow
  pure (t1 - t0, r)

private def benchDoublePallas (n : Nat) (p : Pallas.Jacobian) : Pallas.Jacobian := Id.run do
  let mut acc := p
  for _ in [:n] do
    acc := acc.double
  return acc

private def benchAddMixedPallas (n : Nat) (p : Pallas.Jacobian) (q : Pallas.Affine) :
    Pallas.Jacobian := Id.run do
  let mut acc := p
  for _ in [:n] do
    acc := acc.addMixed q
  return acc

private def benchAddPallas (n : Nat) (p q : Pallas.Jacobian) : Pallas.Jacobian := Id.run do
  let mut acc := p
  for _ in [:n] do
    acc := acc.add q
  return acc

private def benchScalarMulPallas (n : Nat) (p : Pallas.Affine) (s step : VestaFp) :
    Pallas.Jacobian := Id.run do
  let mut acc := Pallas.Jacobian.inf
  let mut cur := s
  for _ in [:n] do
    acc := acc.add (p.scalarMul cur)
    cur := cur + step
  return acc

private def benchSqrtPallas (n : Nat) (a step : PallasFp) : PallasFp := Id.run do
  let mut acc := a
  let mut cur := a
  for _ in [:n] do
    let sq := cur.sqr
    match sq.sqrt with
    | some y => acc := acc + y
    | none => pure ()
    cur := cur + step
  return acc

/-- Build `n` distinct affine Pallas points quickly via `batchToAffine` on multiples of `G`. -/
private def makeBenchBasesPallas (n : Nat) : Array Pallas.Affine := Id.run do
  let mut jac : Array Pallas.Jacobian := Array.mkEmpty n
  let g := Pallas.Affine.generator
  let mut cur := g.toJacobian
  for _ in [:n] do
    jac := jac.push cur
    cur := cur.addMixed g
  return Pallas.batchToAffine jac

/-- Build `n` deterministic pseudorandom 255-bit Pallas scalars (`VestaFp`). -/
private def makeBenchScalarsPallas (n : Nat) : Array VestaFp := Id.run do
  let mut st : UInt64 := 0x4d534d42454e4348
  let mut out : Array VestaFp := Array.mkEmpty n
  for _ in [:n] do
    let (st1, x) := nextNat256 st
    st := st1
    out := out.push (VestaFp.ofNat x)
  return out

/-- Run native Pasta curve & parallel Pippenger MSM benchmarks. -/
def main : IO Unit := do
  IO.println "\n=== Native Pallas Curve Primitives Benchmarks ==="
  let g := Pallas.Affine.generator
  let p0 := g.scalarMul (VestaFp.ofNat 0x123456789abcdef)
  let q0 := g.scalarMul (VestaFp.ofNat 0xfedcba987654321)
  let qAff := q0.toAffine
  let s0 := VestaFp.ofNat 0x112233445566778899aabbccddeeff00112233445566778899aabbccddeeff01
  let sStep := VestaFp.ofNat 0x9e3779b97f4a7c15
  let mut checksum : UInt64 := 0

  IO.println "| Operation | Iterations | Time |"
  IO.println "| :--- | ---: | ---: |"

  -- Warmup & measure double
  let _ := benchDoublePallas 5_000 p0
  let nOps := 100_000
  let (tDbl, rDbl) ← timeRun fun _ => benchDoublePallas nOps p0
  checksum := checksum ^^^ rDbl.x.val.l0
  IO.println s!"| `Pallas.Jacobian.double` (`dbl-2009-l`) | 100k | {fmtFixed1 tDbl nOps} ns/op |"

  -- addMixed
  let _ := benchAddMixedPallas 5_000 p0 qAff
  let (tMadd, rMadd) ← timeRun fun _ => benchAddMixedPallas nOps p0 qAff
  checksum := checksum ^^^ rMadd.x.val.l0
  IO.println s!"| `Pallas.Jacobian.addMixed` (`madd-2007-bl`) | 100k | {fmtFixed1 tMadd nOps} ns/op |"

  -- add
  let _ := benchAddPallas 5_000 p0 q0
  let (tAdd, rAdd) ← timeRun fun _ => benchAddPallas nOps p0 q0
  checksum := checksum ^^^ rAdd.x.val.l0
  IO.println s!"| `Pallas.Jacobian.add` (`add-2007-bl`) | 100k | {fmtFixed1 tAdd nOps} ns/op |"

  -- scalarMul
  let nSmul := 200
  let _ := benchScalarMulPallas 10 g s0 sStep
  let (tSmul, rSmul) ← timeRun fun _ => benchScalarMulPallas nSmul g s0 sStep
  checksum := checksum ^^^ rSmul.x.val.l0
  IO.println s!"| `Pallas.Affine.scalarMul` (255-bit) | 200 | {fmtFixed1 tSmul (nSmul * 1000)} µs/op |"

  -- sqrt
  let nSqrt := 2_000
  let _ := benchSqrtPallas 100 (PallasFp.ofNat 12345) (PallasFp.ofNat 67891)
  let (tSqrt, rSqrt) ← timeRun fun _ =>
    benchSqrtPallas nSqrt (PallasFp.ofNat 12345) (PallasFp.ofNat 67891)
  checksum := checksum ^^^ rSqrt.val.l0
  IO.println s!"| `PallasFp.sqrt` (Tonelli-Shanks) | 2k | {fmtFixed1 tSqrt (nSqrt * 1000)} µs/op |"

  -- batchToAffine (1024 points, averaged over 10 runs to prevent CSE)
  let jac1024 : Array Pallas.Jacobian := Id.run do
    let mut arr := Array.mkEmpty 1024
    let mut cur := p0
    for _ in [:1024] do
      arr := arr.push cur
      cur := cur.addMixed g
    return arr
  let (tBatch, rBatch) ← timeRun fun _ => Id.run do
    let mut acc := Pallas.Affine.inf
    let mut pts := jac1024
    for i in [:10] do
      let aff := Pallas.batchToAffine pts
      acc := aff[i]!
      pts := pts.set! 0 (pts[0]!.addMixed g)
    return acc
  checksum := checksum ^^^ rBatch.x.val.l0
  IO.println s!"| `Pallas.batchToAffine` (1,024 pts) | 10×1,024 | {fmtFixed1 tBatch 10240} ns/pt ({fmtFixed2 tBatch 10_000_000} ms/batch) |"

  -- Pedersen generator derivation (1024 bases, parallel)
  let (tGen, rGen) ← timeRun fun _ => Pallas.GeneratorParams.generate 1024
  checksum := checksum ^^^ rGen.gens[0]!.x.val.l0 ^^^ rGen.h.x.val.l0
  IO.println s!"| `Pallas.GeneratorParams.generate` (1,024 pts) | 1,024 | {fmtFixed2 tGen 1_000_000} ms ({fmtFixed1 tGen (1024 * 1000)} µs/pt) |"

  IO.println "\n=== Parallel Signed-Bucket Pippenger MSM Benchmarks (Pallas) ==="
  let maxN := 65536
  let allBases := makeBenchBasesPallas maxN
  let allScalars := makeBenchScalarsPallas maxN

  IO.println "| Size (`n`) | Window (`c`) | Sequential | Parallel (`Task.spawn`) | Amortized (par) | Speedup |"
  IO.println "| :--- | ---: | ---: | ---: | ---: | ---: |"

  for (label, n) in #[("2^10 (1,024)", 1024), ("2^14 (16,384)", 16384), ("2^16 (65,536)", 65536)] do
    let bases := allBases.extract 0 n
    let scalars := allScalars.extract 0 n
    let c := MSM.optimalWindowBits n
    -- Warmup on small slice
    let _ := Pallas.msm (allBases.extract 0 256) (allScalars.extract 0 256)
    let (tSeq, rSeq) ← timeRun fun _ => Pallas.msmSeqWithWindow c bases scalars
    let (tPar, rPar) ← timeRun fun _ => Pallas.msmWithWindow c bases scalars
    if !rSeq.eq rPar then
      IO.println s!"ERROR: sequential != parallel MSM at n={n}!"
      IO.Process.exit 1
    checksum := checksum ^^^ rPar.x.val.l0
    let seqMs := fmtFixed2 tSeq 1_000_000
    let parMs := fmtFixed2 tPar 1_000_000
    let parNsPt := fmtFixed1 tPar n
    let speedup := fmtFixed2 tSeq tPar
    IO.println s!"| {label} | {c} | {seqMs} ms | {parMs} ms | {parNsPt} ns/pt | {speedup}× |"

  IO.println s!"\nCurve/MSM Checksum (anti-DCE): 0x{Nat.toDigits 16 checksum.toNat |> String.ofList}"

end Tests.CurveBench
