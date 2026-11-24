module

public import Lurk.Field.Pasta
public import Lurk.Gadgets.Poseidon

/-!
# Runtime tests for the fast 4-limb Montgomery Pasta fields (`PallasFp` and `VestaFp`)

Differential tests comparing `PallasFp` against `Fp Pasta.p` and `VestaFp` against `Fp Pasta.q`
across boundary edge cases and 256-bit pseudorandom pairs, plus Neptune Poseidon known-answer
tests (`t = 3` and `t = 5`) run directly over `PallasFp` and `VestaFp`.
-/

public section

namespace Tests.FieldPasta

open Lurk

private def expect (failed : IO.Ref Nat) (name : String) (ok : Bool) : IO Unit := do
  if ok then
    IO.println s!"ok    {name}"
  else
    failed.modify (· + 1)
    IO.println s!"FAIL  {name}"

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

private def edgeCases (m : Nat) : List Nat :=
  [ 0, 1, 2, 3,
    m - 1, m - 2, m, m + 1, 2 * m - 1,
    (1 <<< 64) - 1, 1 <<< 64,
    (1 <<< 128) - 1, 1 <<< 128,
    (1 <<< 192) - 1, 1 <<< 192,
    (1 <<< 254) - 1, 1 <<< 254,
    (1 <<< 255) - 1, 1 <<< 255,
    (1 <<< 256) - 1, 1 <<< 256 ]

private def checkPallasPair (a b : Nat) (exp : Nat) : Bool :=
  let fa : PallasFp := PallasFp.ofNat a
  let fb : PallasFp := PallasFp.ofNat b
  let ra : Fp Pasta.p := Fp.ofNat Pasta.p a
  let rb : Fp Pasta.p := Fp.ofNat Pasta.p b
  let okOfNat := fa.toNat == ra.val && fb.toNat == rb.val
  let okFpConv := (PallasFp.ofFp ra == fa) && (fa.toFp == ra) &&
                  (PallasFp.ofFp rb == fb) && (fb.toFp == rb)
  let okAdd := (fa + fb).toNat == (ra + rb).val
  let okSub := (fa - fb).toNat == (ra - rb).val
  let okNeg := (-fa).toNat == (-ra).val
  let okMul := (fa * fb).toNat == (ra * rb).val
  let okPow := (fa.pow exp).toNat == powMod Pasta.p ra.val exp
  let okEq := (fa == fb) == (ra == rb)
  okOfNat && okFpConv && okAdd && okSub && okNeg && okMul && okPow && okEq

private def checkPallasInv (a : Nat) : Bool :=
  let fa : PallasFp := PallasFp.ofNat a
  let ra : Fp Pasta.p := Fp.ofNat Pasta.p a
  let invF := fa⁻¹
  let invR := ra⁻¹
  let okMatch := invF.toNat == invR.val
  let okLaw := if fa == 0 then invF == 0 else fa * invF == 1
  okMatch && okLaw

private def checkVestaPair (a b : Nat) (exp : Nat) : Bool :=
  let fa : VestaFp := VestaFp.ofNat a
  let fb : VestaFp := VestaFp.ofNat b
  let ra : Fp Pasta.q := Fp.ofNat Pasta.q a
  let rb : Fp Pasta.q := Fp.ofNat Pasta.q b
  let okOfNat := fa.toNat == ra.val && fb.toNat == rb.val
  let okFpConv := (VestaFp.ofFp ra == fa) && (fa.toFp == ra) &&
                  (VestaFp.ofFp rb == fb) && (fb.toFp == rb)
  let okAdd := (fa + fb).toNat == (ra + rb).val
  let okSub := (fa - fb).toNat == (ra - rb).val
  let okNeg := (-fa).toNat == (-ra).val
  let okMul := (fa * fb).toNat == (ra * rb).val
  let okPow := (fa.pow exp).toNat == powMod Pasta.q ra.val exp
  let okEq := (fa == fb) == (ra == rb)
  okOfNat && okFpConv && okAdd && okSub && okNeg && okMul && okPow && okEq

private def checkVestaInv (a : Nat) : Bool :=
  let fa : VestaFp := VestaFp.ofNat a
  let ra : Fp Pasta.q := Fp.ofNat Pasta.q a
  let invF := fa⁻¹
  let invR := ra⁻¹
  let okMatch := invF.toNat == invR.val
  let okLaw := if fa == 0 then invF == 0 else fa * invF == 1
  okMatch && okLaw

/-- Run all fast Pasta field tests; returns the number of failed checks. -/
def run : IO Nat := do
  let failed ← IO.mkRef 0
  let expect := expect failed

  -- 1. Constants & identity checks
  expect "PallasFp: 0.toNat == 0 and 1.toNat == 1"
    ((0 : PallasFp).toNat == 0 && (1 : PallasFp).toNat == 1 && (0 : PallasFp)⁻¹ == 0)
  expect "VestaFp: 0.toNat == 0 and 1.toNat == 1"
    ((0 : VestaFp).toNat == 0 && (1 : VestaFp).toNat == 1 && (0 : VestaFp)⁻¹ == 0)

  -- 1b. AUD-34: direct oracle test for the single @[extern] primitive `Limbs4.mulHi`
  let mulHiEdges : Array UInt64 := #[
    0, 1, 2, 3, 7,
    0x7fffffff, 0x80000000, 0xffffffff, 0x100000000,
    0x7fffffffffffffff, 0x8000000000000000, 0x8000000000000001,
    0xfffffffffffffffe, 0xffffffffffffffff,
    0x5555555555555555, 0xaaaaaaaaaaaaaaaa,
    Pasta.pLimbs.l0, Pasta.pNegInv, Pasta.qLimbs.l0, Pasta.qNegInv
  ]
  let checkMulHi (a b : UInt64) : Bool :=
    let hi := Limbs4.mulHi a b
    let expected := UInt64.ofNat ((a.toNat * b.toNat) >>> 64)
    let lo := a * b
    hi == expected && a.toNat * b.toNat == lo.toNat + hi.toNat * (1 <<< 64)
  let mut mulHiEdgeOk := true
  for a in mulHiEdges do
    for b in mulHiEdges do
      if !checkMulHi a b then mulHiEdgeOk := false
  let mut stMulHi : UInt64 := 0x6d756c48694f7261
  let mut mulHiRandOk := true
  for _ in [:4096] do
    let (s1, a) := splitmix64 stMulHi
    let (s2, b) := splitmix64 s1
    stMulHi := s2
    if !checkMulHi a b then mulHiRandOk := false
  expect s!"AUD-34: Limbs4.mulHi matches pure Nat oracle on {mulHiEdges.size}×{mulHiEdges.size} edge matrix + 4096 random pairs"
    (mulHiEdgeOk && mulHiRandOk)

  -- 2. Edge-case differential tests (all pairs + inverses)
  let pEdges := edgeCases Pasta.p
  let mut pEdgeOk := true
  for a in pEdges do
    if !checkPallasInv a then
      pEdgeOk := false
    for b in pEdges do
      if !checkPallasPair a b ((a + b) % 19) then
        pEdgeOk := false
  expect s!"PallasFp: {pEdges.length}×{pEdges.length} edge-case differential matrix + inv" pEdgeOk

  let qEdges := edgeCases Pasta.q
  let mut qEdgeOk := true
  for a in qEdges do
    if !checkVestaInv a then
      qEdgeOk := false
    for b in qEdges do
      if !checkVestaPair a b ((a + b) % 19) then
        qEdgeOk := false
  expect s!"VestaFp: {qEdges.length}×{qEdges.length} edge-case differential matrix + inv" qEdgeOk

  -- 3. 256 pseudorandom 256-bit pairs for PallasFp and VestaFp
  let numRand := 256
  let mut st : UInt64 := 0x5061737461467031
  let mut pRandOk := true
  let mut qRandOk := true
  for i in [:numRand] do
    let (st1, a) := nextNat256 st
    let (st2, b) := nextNat256 st1
    let (st3, eWord) := splitmix64 st2
    st := st3
    let exp := (eWord.toNat % 67)
    if !checkPallasPair a b exp then
      pRandOk := false
    if !checkVestaPair a b exp then
      qRandOk := false
    -- Check full 255-bit Fermat inverse on 64 random elements per field
    if i < 64 then
      if !checkPallasInv a then
        pRandOk := false
      if !checkVestaInv b then
        qRandOk := false
  expect s!"PallasFp: {numRand} random 256-bit pairs + 64 random inverses match Fp Pasta.p" pRandOk
  expect s!"VestaFp: {numRand} random 256-bit pairs + 64 random inverses match Fp Pasta.q" qRandOk

  -- 4. Neptune Poseidon KATs over fast PallasFp (Vesta scalar) and VestaFp (Pallas scalar)
  let pallasScalarT3 : PoseidonParams VestaFp 3 := PoseidonParams.mkNeptuneParams 3 4 55
  let pallasScalarT5 : PoseidonParams VestaFp 5 := PoseidonParams.mkNeptuneParams 5 4 56
  let vestaScalarT3 : PoseidonParams PallasFp 3 := PoseidonParams.mkNeptuneParams 3 4 55
  let vestaScalarT5 : PoseidonParams PallasFp 5 := PoseidonParams.mkNeptuneParams 5 4 56

  let expPalT3_01 : VestaFp :=
    ((0x2b7db7fdc2e46d2821dfcd49113949f195ee9daf6d747322af95319a9facd9b2 : Nat) : VestaFp)
  let expPalT3_42 : VestaFp :=
    ((0x1e8455ff06141c5cea32e824c00d08a9725c29b6aefa998440c8b503845556cd : Nat) : VestaFp)
  let expPalT5_03 : VestaFp :=
    ((0x2df964ad7070b0992448f0fe1a1e053e50e1a9c0abb2f8149106295dfe3f5c2d : Nat) : VestaFp)
  let expPalT5_17 : VestaFp :=
    ((0x826799178e0d418d6ad8f7bdedb9516a12bb6ab3e5f300dad6871a955d00823 : Nat) : VestaFp)

  let expVesT3_01 : PallasFp :=
    ((0x3c06fe79d4d0c13874bba873163e9ad82e5d60d75b6737867a664cfef49cc6c9 : Nat) : PallasFp)
  let expVesT3_42 : PallasFp :=
    ((0x29d40aaff31e5b4bcd820f69cbf0064faf1214fd52ce717d94351b518a62176 : Nat) : PallasFp)
  let expVesT5_03 : PallasFp :=
    ((0x223ac5ce3692226e950043eeaca3994646ec68e2370b7b9e77b7c74d0ef02a43 : Nat) : PallasFp)
  let expVesT5_17 : PallasFp :=
    ((0x3330300de717f0b30b71f9ab9b917c981314f8ac3faaeba23b4249b1375ddc94 : Nat) : PallasFp)

  expect "Neptune Poseidon T3 over VestaFp (Pallas scalar) matches KATs"
    (poseidonHash2 pallasScalarT3 0 1 == expPalT3_01 &&
     poseidonHash2 pallasScalarT3 (42 : Nat) (99 : Nat) == expPalT3_42)
  expect "Neptune Poseidon T5 over VestaFp (Pallas scalar) matches KATs"
    (poseidonHash4 pallasScalarT5 0 1 (2 : Nat) (3 : Nat) == expPalT5_03 &&
     poseidonHash4 pallasScalarT5 1 (17 : Nat) (2 : Nat) (200 : Nat) == expPalT5_17)
  expect "Neptune Poseidon T3 over PallasFp (Vesta scalar) matches KATs"
    (poseidonHash2 vestaScalarT3 0 1 == expVesT3_01 &&
     poseidonHash2 vestaScalarT3 (42 : Nat) (99 : Nat) == expVesT3_42)
  expect "Neptune Poseidon T5 over PallasFp (Vesta scalar) matches KATs"
    (poseidonHash4 vestaScalarT5 0 1 (2 : Nat) (3 : Nat) == expVesT5_03 &&
     poseidonHash4 vestaScalarT5 1 (17 : Nat) (2 : Nat) (200 : Nat) == expVesT5_17)

  -- 5. Tonelli-Shanks square root, canonical parity, quadratic non-residues, and toLimbs4
  let checkSqrtPallas (x : PallasFp) : Bool :=
    let sq := x.sqr
    let okSq := match sq.sqrt with
      | some y => y.sqr == sq && (y == x || y == -x)
      | none => false
    let okCanon := match sq.sqrtCanonical with
      | some y => y.sqr == sq && y.isEven && (!y.isOdd) && (y == x || y == -x)
      | none => false
    let okIsSq := sq.isSquare
    -- 5 is a quadratic non-residue mod Pasta.p, so 5 * x^2 is non-square whenever x ≠ 0
    let nonSq := PallasFp.ofNat 5 * sq
    let okNonSq := if x == 0 then nonSq.sqrt == some 0 else nonSq.sqrt == none && !nonSq.isSquare
    let okLimbs := x.toLimbs4.toNat == x.toNat && (x.isOdd == (x.toNat % 2 == 1))
    okSq && okCanon && okIsSq && okNonSq && okLimbs

  let checkSqrtVesta (x : VestaFp) : Bool :=
    let sq := x.sqr
    let okSq := match sq.sqrt with
      | some y => y.sqr == sq && (y == x || y == -x)
      | none => false
    let okCanon := match sq.sqrtCanonical with
      | some y => y.sqr == sq && y.isEven && (!y.isOdd) && (y == x || y == -x)
      | none => false
    let okIsSq := sq.isSquare
    -- 5 is a quadratic non-residue mod Pasta.q, so 5 * x^2 is non-square whenever x ≠ 0
    let nonSq := VestaFp.ofNat 5 * sq
    let okNonSq := if x == 0 then nonSq.sqrt == some 0 else nonSq.sqrt == none && !nonSq.isSquare
    let okLimbs := x.toLimbs4.toNat == x.toNat && (x.isOdd == (x.toNat % 2 == 1))
    okSq && okCanon && okIsSq && okNonSq && okLimbs

  let mut pSqrtOk := checkSqrtPallas 0 && checkSqrtPallas 1 && checkSqrtPallas (PallasFp.ofNat 2) &&
    checkSqrtPallas (-(1 : PallasFp)) && (PallasFp.ofNat 5).sqrt == none &&
    PallasFp.rootOfUnity.sqr == PallasFp.rootOfUnity * PallasFp.rootOfUnity
  let mut qSqrtOk := checkSqrtVesta 0 && checkSqrtVesta 1 && checkSqrtVesta (VestaFp.ofNat 2) &&
    checkSqrtVesta (-(1 : VestaFp)) && (VestaFp.ofNat 5).sqrt == none &&
    VestaFp.rootOfUnity.sqr == VestaFp.rootOfUnity * VestaFp.rootOfUnity
  -- Also test high-2-adicity powers of rootOfUnity (exercises multi-step Tonelli-Shanks loop)
  let mut rP := PallasFp.rootOfUnity
  let mut rQ := VestaFp.rootOfUnity
  for _ in [:32] do
    if !checkSqrtPallas rP then pSqrtOk := false
    if !checkSqrtVesta rQ then qSqrtOk := false
    rP := rP.sqr
    rQ := rQ.sqr
  -- And 64 pseudorandom field elements
  let mut stSqrt : UInt64 := 0x5351525454455354
  for _ in [:64] do
    let (st1, a) := nextNat256 stSqrt
    let (st2, b) := nextNat256 st1
    stSqrt := st2
    if !checkSqrtPallas (PallasFp.ofNat a) then pSqrtOk := false
    if !checkSqrtVesta (VestaFp.ofNat b) then qSqrtOk := false
  expect "PallasFp: Tonelli-Shanks sqrt, sqrtCanonical, non-residues, 2-adic roots, toLimbs4" pSqrtOk
  expect "VestaFp: Tonelli-Shanks sqrt, sqrtCanonical, non-residues, 2-adic roots, toLimbs4" qSqrtOk

  failed.get

end Tests.FieldPasta
