module

public import Lurk.Field.Reference
public import Lurk.Circuit.Check
public import Lurk.Gadgets.Basic
public import Lurk.Gadgets.Curve
public import Lurk.Gadgets.NovaFold
public import Lurk.Gadgets.NonNative

/-!
# Runtime tests for Nova verifier gadgets (Curve, NovaFold, NonNative)

Exercises in-circuit Pasta elliptic curve arithmetic on both Pallas (`y² = x³ + 5` over `𝔽_p`,
`Pasta.VestaScalar`) and Vesta (`y² = x³ + 5` over `𝔽_q`, `Pasta.PallasScalar`), including
all edge cases (infinity, doubling, negation, 2-torsion, forged witnesses), `scalarMulBits`,
and `Compiled.report` constraint / `linNodes` metrics.
-/

public section

namespace Tests.GadgetsNova

open Lurk

private def expect (failed : IO.Ref Nat) (name : String) (ok : Bool) : IO Unit := do
  if ok then
    IO.println s!"ok    {name}"
  else
    failed.modify (· + 1)
    IO.println s!"FAIL  {name}"

private def isCompileError {α : Type} : Except String α → Bool
  | .error _ => true
  | .ok _ => false

private def compile! {F H α : Type} [PrimeField F] (numPub : Nat) (c : Circuit F H α) :
    IO (Compiled F H) :=
  match c.compile numPub with
  | .ok compiled => pure compiled
  | .error e => throw (IO.userError s!"compilation failed: {e}")

private def pubPoint {F : Type} [PrimeField F] (offset : Nat) : CurvePoint (Lin F) :=
  ⟨pubInput offset, pubInput (offset + 1), pubInput (offset + 2)⟩

private def assertPointEq {F H : Type} [PrimeField F]
    (a b : CurvePoint (Lin F)) : Circuit F H Unit := do
  assertEq a.x b.x "point.x"
  assertEq a.y b.y "point.y"
  assertEq a.isInf b.isInf "point.isInf"

private def pointArr {F : Type} (p : CurvePoint F) : Array F :=
  #[p.x, p.y, p.isInf]

private def natToBits {F : Type} [PrimeField F] (k n : Nat) : Vector F k :=
  Vector.ofFn fun i : Fin k => if n.testBit i then 1 else 0

private def relaxedArr {F : Type} (inst : RelaxedR1CSInstance F) : Array F :=
  pointArr inst.commW ++ pointArr inst.commE ++ #[inst.u, inst.x]

private def pubRelaxed {F : Type} [PrimeField F] (offset : Nat) : RelaxedR1CSInstance (Lin F) :=
  ⟨pubPoint offset, pubPoint (offset + 3), pubInput (offset + 6), pubInput (offset + 7)⟩

private def assertRelaxedEq {F H : Type} [PrimeField F]
    (a b : RelaxedR1CSInstance (Lin F)) : Circuit F H Unit := do
  assertPointEq a.commW b.commW
  assertPointEq a.commE b.commE
  assertEq a.u b.u "relaxed.u"
  assertEq a.x b.x "relaxed.x"

private def runNovaFoldTests {F : Type} [PrimeField F] (fieldName : String)
    (failed : IO.Ref Nat) : IO Unit := do
  let expect := expect failed
  let b : F := pastaB
  let g : CurvePoint F := ⟨-(1 : F), ((2 : Nat) : F), 0⟩
  let g2 := pointDouble g
  let g3 := pointAdd g2 g
  let g5 := pointAdd g2 g3
  let inf : CurvePoint F := CurvePoint.inf

  -- Layout of public inputs for k = 8:
  -- running (8: commW[3], commE[3], u, x) | fresh (4: commW[3], x) | commT (3) | r (1) | rBits (8) | expected (8)
  -- Total = 32 public inputs.
  let mkFoldPub (inp : NovaFoldInput 8 F) (out : RelaxedR1CSInstance F) : Array F :=
    relaxedArr inp.running ++ pointArr inp.fresh.commW ++ #[inp.fresh.x] ++
    pointArr inp.commT ++ #[inp.r] ++ inp.rBits.toArray ++ relaxedArr out

  let mkFoldCircuit (strict : Bool) : Circuit F Unit Unit := do
    let running := pubRelaxed 0
    let fresh : R1CSInstance (Lin F) := ⟨pubPoint 8, pubInput 11⟩
    let commT := pubPoint 12
    let r := pubInput 15
    let rBits : Vector (Lin F) 8 := Vector.ofFn fun i : Fin 8 => pubInput (16 + i.val)
    let inp : NovaFoldInput 8 (Lin F) := ⟨running, fresh, commT, r, rBits⟩
    let out ← if strict then novaFoldStrictGadget inp else novaFoldGadget inp
    assertRelaxedEq out (pubRelaxed 24)

  let foldC ← compile! (F := F) (H := Unit) 32 (mkFoldCircuit false)
  let strictC ← compile! (F := F) (H := Unit) 32 (mkFoldCircuit true)
  -- novaFoldGadget(8): 62*8 + 39 = 535 gadget + 8 assertEq = 543c, 535a.
  expect s!"{fieldName}: novaFold(8) shape (535 gadget + 8 eq = 543c, 535a)"
    (foldC.shape.numConstraints == 543 && foldC.shape.numAux == 535)
  -- novaFoldStrictGadget(8): 63*8 + 40 = 544 gadget + 8 assertEq = 552c, 535a.
  expect s!"{fieldName}: novaFoldStrict(8) shape (544 gadget + 8 eq = 552c, 535a)"
    (strictC.shape.numConstraints == 552 && strictC.shape.numAux == 535)

  -- Non-trivial fold: running = (2G, 3G, u=7, x=11), fresh = (G, x=13), commT = 5G, r = 0x2D (45).
  let rNat := 45
  let inp1 : NovaFoldInput 8 F :=
    ⟨⟨g2, g3, ((7 : Nat) : F), ((11 : Nat) : F)⟩,
     ⟨g, ((13 : Nat) : F)⟩,
     g5,
     ((rNat : Nat) : F),
     natToBits 8 rNat⟩
  let out1 := novaFold inp1
  expect s!"{fieldName}: novaFold output commitments are on curve"
    (isOnCurve b out1.commW && isOnCurve b out1.commE)
  expect s!"{fieldName}: novaFold(8) satisfies non-trivial fold"
    (foldC.check () (mkFoldPub inp1 out1)).isEmpty
  expect s!"{fieldName}: novaFoldStrict(8) satisfies non-trivial fold"
    (strictC.check () (mkFoldPub inp1 out1)).isEmpty

  -- Base-case fold from running infinity (O, O, u=0, x=0) with r = 1.
  let inpBase : NovaFoldInput 8 F :=
    ⟨⟨inf, inf, 0, 0⟩, ⟨g, ((99 : Nat) : F)⟩, g2, 1, natToBits 8 1⟩
  let outBase := novaFold inpBase
  expect s!"{fieldName}: novaFoldStrict(8) base case (O, O, 0, 0) + 1*(G, 99)"
    (outBase.commW == g && outBase.commE == g2 && outBase.u == 1 && outBase.x == ((99 : Nat) : F) &&
     (strictC.check () (mkFoldPub inpBase outBase)).isEmpty)

  -- Zero-challenge fold (r = 0) leaves running instance unchanged.
  let inpZero : NovaFoldInput 8 F :=
    ⟨⟨g2, g3, ((7 : Nat) : F), ((11 : Nat) : F)⟩, ⟨g, ((13 : Nat) : F)⟩, g5, 0, natToBits 8 0⟩
  let outZero := novaFold inpZero
  expect s!"{fieldName}: novaFoldStrict(8) r = 0 is identity"
    (outZero == inpZero.running && (strictC.check () (mkFoldPub inpZero outZero)).isEmpty)

  -- Forged output x' rejected.
  let badOut : RelaxedR1CSInstance F := ⟨out1.commW, out1.commE, out1.u, out1.x + 1⟩
  expect s!"{fieldName}: novaFoldStrict(8) rejects forged x'"
    (!(strictC.check () (mkFoldPub inp1 badOut)).isEmpty)

  -- Mismatched (r, rBits) attack: r = 46 while rBits = bits(45) -> rejected by novaFoldStrict!
  let badChall : NovaFoldInput 8 F :=
    ⟨inp1.running, inp1.fresh, inp1.commT, ((46 : Nat) : F), natToBits 8 45⟩
  expect s!"{fieldName}: novaFoldStrict(8) rejects mismatched r vs rBits"
    (!(strictC.check () (mkFoldPub badChall (novaFold badChall))).isEmpty)

  -- Non-boolean challenge bit attack: rBits[0] = 2 -> rejected by novaFoldStrict!
  let badBits : Vector F 8 := (natToBits 8 45).set 0 ((2 : Nat) : F)
  let badBitInp : NovaFoldInput 8 F :=
    ⟨inp1.running, inp1.fresh, inp1.commT, ((46 : Nat) : F), badBits⟩
  expect s!"{fieldName}: novaFoldStrict(8) rejects non-boolean rBits"
    (!(strictC.check () (mkFoldPub badBitInp (novaFold badBitInp))).isEmpty)

private def runNovaNIFSTests {F : Type} [PrimeField F] (fieldName : String)
    (params : PoseidonParams F 3) (failed : IO.Ref Nat) : IO Unit := do
  let expect := expect failed
  let b : F := pastaB
  let g : CurvePoint F := ⟨-(1 : F), ((2 : Nat) : F), 0⟩
  let g2 := pointDouble g
  let g3 := pointAdd g2 g
  let g5 := pointAdd g2 g3
  let inf : CurvePoint F := CurvePoint.inf
  -- Production Neptune Pasta Poseidon parameters (`neptunePallasT3` / `neptuneVestaT3`): width
  -- t = 3 (rate = 2), R_F = 8, R_P = 55, α = 5; SAFE-bound Fiat-Shamir transcript.
  let ppDigest : F := ((0x70704469676573 : Nat) : F)
  let fullBits := 255
  let challBits := 128

  -- Layout of public inputs:
  -- ppDigest (1) | running (8) | fresh (4) | commT (3) | expected (8) => 24 public inputs.
  let mkNIFSPub (inp : NovaNIFSInput F) (out : RelaxedR1CSInstance F) : Array F :=
    #[inp.ppDigest] ++ relaxedArr inp.running ++ pointArr inp.fresh.commW ++ #[inp.fresh.x] ++
    pointArr inp.commT ++ relaxedArr out
  let nifsInput : NovaNIFSInput (Lin F) :=
    ⟨pubInput 0, pubRelaxed 1, ⟨pubPoint 9, pubInput 12⟩, pubPoint 13⟩

  let nifsC ← compile! (F := F) (H := Unit) 24 (do
    let out ← novaNIFSVerifyCompact (rate := 2) (by omega) params
      fullBits challBits (by omega) nifsInput
    assertRelaxedEq out (pubRelaxed 16))
  let nifsChkC ← compile! (F := F) (H := Unit) 24 (do
    let out ← novaNIFSVerifyCheckedCompact (rate := 2) (by omega) params b
      fullBits challBits (by omega) nifsInput
    assertRelaxedEq out (pubRelaxed 16))
  expect s!"{fieldName}: novaNIFSVerifyCheckedCompact costs exactly 2 * 7 = 14 more constraints"
    (nifsChkC.shape.numConstraints == nifsC.shape.numConstraints + 14 &&
     nifsChkC.shape.numAux == nifsC.shape.numAux + 6)

  -- Non-trivial end-to-end NIFS fold.
  let inp1 : NovaNIFSInput F :=
    ⟨ppDigest, ⟨g2, g3, ((7 : Nat) : F), ((11 : Nat) : F)⟩, ⟨g, ((13 : Nat) : F)⟩, g5⟩
  let out1 := novaNIFSVerify (rate := 2) (by omega) params challBits inp1
  expect s!"{fieldName}: novaNIFSVerifyCompact(255/128, Neptune t=3 RF=8 RP=55) output on curve"
    (isOnCurve b out1.commW && isOnCurve b out1.commE)
  expect s!"{fieldName}: novaNIFSVerifyCompact(255/128) satisfies non-trivial fold"
    (nifsC.check () (mkNIFSPub inp1 out1)).isEmpty
  expect s!"{fieldName}: novaNIFSVerifyCheckedCompact(255/128) satisfies non-trivial fold"
    (nifsChkC.check () (mkNIFSPub inp1 out1)).isEmpty

  -- Base-case end-to-end NIFS fold from infinity running instance (O, O, u=0, x=0).
  let inpBase : NovaNIFSInput F :=
    ⟨ppDigest, ⟨inf, inf, 0, 0⟩, ⟨g, ((99 : Nat) : F)⟩, g2⟩
  let outBase := novaNIFSVerify (rate := 2) (by omega) params challBits inpBase
  expect s!"{fieldName}: novaNIFSVerifyCompact(255/128) base case (O, O, 0, 0)"
    (isOnCurve b outBase.commW && isOnCurve b outBase.commE &&
     (nifsC.check () (mkNIFSPub inpBase outBase)).isEmpty)
  expect s!"{fieldName}: novaNIFSVerifyCheckedCompact(255/128) base case (O, O, 0, 0)"
    (nifsChkC.check () (mkNIFSPub inpBase outBase)).isEmpty

  -- Forged output scalar x' rejected.
  let forgedX : RelaxedR1CSInstance F := { out1 with x := out1.x + 1 }
  expect s!"{fieldName}: novaNIFSVerifyCompact rejects forged x'"
    !(nifsC.check () (mkNIFSPub inp1 forgedX)).isEmpty

  -- Forged output commitment commW' rejected.
  let forgedW : RelaxedR1CSInstance F := { out1 with commW := g }
  expect s!"{fieldName}: novaNIFSVerifyCompact rejects forged commW'"
    !(nifsC.check () (mkNIFSPub inp1 forgedW)).isEmpty

  -- Tampered cross-term commT (changes Fiat-Shamir challenge r!) rejected against old output.
  let forgedT : NovaNIFSInput F := { inp1 with commT := g2 }
  expect s!"{fieldName}: novaNIFSVerifyCompact rejects tampered commT (Fiat-Shamir binding)"
    !(nifsC.check () (mkNIFSPub forgedT out1)).isEmpty

  -- AUD-3: the challenge is bound to `ppDigest` (absorbed first by the SAFE transcript).
  let inpPP : NovaNIFSInput F := { inp1 with ppDigest := ppDigest + 1 }
  let chall1 := novaNIFSChallengeWith (rate := 2) (by omega) (poseidonPerm params) inp1
  let challPP := novaNIFSChallengeWith (rate := 2) (by omega) (poseidonPerm params) inpPP
  expect s!"{fieldName}: NIFS challenge depends on ppDigest (different ppDigest, different challenge)"
    (chall1 != challPP)
  expect s!"{fieldName}: novaNIFSVerifyCompact rejects output folded under a different ppDigest"
    (!(nifsC.check () (mkNIFSPub inpPP out1)).isEmpty &&
     (nifsC.check () (mkNIFSPub inpPP (novaNIFSVerify (rate := 2) (by omega) params challBits
       inpPP))).isEmpty)

  -- AUD-6: the checked verifier rejects invalid prover-supplied points (fresh.commW, commT).
  -- The unchecked verifier accepts them whenever the claimed output matches the native fold.
  let checkRejects (label : String) (bad : NovaNIFSInput F) : IO Unit := do
    let outBad := novaNIFSVerify (rate := 2) (by omega) params challBits bad
    expect s!"{fieldName}: unchecked novaNIFSVerifyCompact accepts {label} (caller owes assertOnCurve)"
      (nifsC.check () (mkNIFSPub bad outBad)).isEmpty
    expect s!"{fieldName}: novaNIFSVerifyCheckedCompact rejects {label}"
      !(nifsChkC.check () (mkNIFSPub bad outBad)).isEmpty
  let offCurve : CurvePoint F := ⟨1, 1, 0⟩
  let nonCanonInf : CurvePoint F := ⟨1, 0, 1⟩
  let nonCanonInf2 : CurvePoint F := ⟨0, ((5 : Nat) : F), 1⟩
  checkRejects "off-curve fresh.commW (1, 1, 0)"
    { inp1 with fresh := { inp1.fresh with commW := offCurve } }
  checkRejects "non-canonical infinity fresh.commW (1, 0, 1)"
    { inp1 with fresh := { inp1.fresh with commW := nonCanonInf } }
  checkRejects "non-canonical infinity fresh.commW (0, 5, 1)"
    { inp1 with fresh := { inp1.fresh with commW := nonCanonInf2 } }
  checkRejects "off-curve commT (1, 1, 0)" { inp1 with commT := offCurve }
  checkRejects "non-canonical infinity commT (1, 0, 1)" { inp1 with commT := nonCanonInf }
  checkRejects "non-canonical infinity commT (0, 5, 1)" { inp1 with commT := nonCanonInf2 }

private def pubLimbs {F : Type} [PrimeField F] (k offset : Nat) : Limbs k (Lin F) :=
  ⟨Vector.ofFn fun i : Fin k => pubInput (offset + i.val)⟩

private def limbsArr {F : Type} [PrimeField F] {k : Nat} (l : Limbs k F) : Array F :=
  l.limbs.toArray

private def limbsVecArr {F : Type} [PrimeField F] {arity k : Nat} (xs : Vector (Limbs k F) arity) :
    Array F :=
  xs.toList.foldl (fun acc l => acc ++ limbsArr l) #[]

private def cycleRelaxedArr {F : Type} [PrimeField F] {arity k : Nat}
    (inst : CycleRelaxedR1CSInstance arity k F) : Array F :=
  pointArr inst.commW ++ pointArr inst.commE ++ #[inst.u] ++ limbsVecArr inst.x

private def pubCycleRelaxed {F : Type} [PrimeField F] (arity k offset : Nat) :
    CycleRelaxedR1CSInstance arity k (Lin F) :=
  ⟨pubPoint offset, pubPoint (offset + 3), pubInput (offset + 6),
   Vector.ofFn fun j : Fin arity => pubLimbs k (offset + 7 + k * j.val)⟩

private def assertCycleRelaxedEq {F H : Type} [PrimeField F] {arity k : Nat}
    (a b : CycleRelaxedR1CSInstance arity k (Lin F)) : Circuit F H Unit := do
  assertPointEq a.commW b.commW
  assertPointEq a.commE b.commE
  assertEq a.u b.u "cycle relaxed.u"
  Circuit.forFin arity fun j => assertLimbsEq a.x[j] b.x[j]

/-- Cycle-aware Nova NIFS verifier tests (`arity = 2`, `k = 4`, `w = 64`, `cw = 66`) over the circuit
field `F`, whose public inputs live modulo the OTHER Pasta modulus `m` (D17, AUD-1). -/
private def runCycleNovaTests {F : Type} [PrimeField F] (fieldName : String)
    (params : PoseidonParams F 3) (m : Nat) (failed : IO.Ref Nat) : IO Unit := do
  let expect := expect failed
  let b : F := pastaB
  let g : CurvePoint F := ⟨-(1 : F), ((2 : Nat) : F), 0⟩
  let g2 := pointDouble g
  let g3 := pointAdd g2 g
  let g5 := pointAdd g2 g3
  let inf : CurvePoint F := CurvePoint.inf
  let w := 64
  let cw := 66
  let fullBits := 255
  let challBits := 128
  let mLimbs : Limbs 4 F := natToLimbs 4 64 m
  let ppDigest : F := ((0x70704469676573 : Nat) : F)
  let limbsOf (n : Nat) : Limbs 4 F := natToLimbs 4 64 n
  let xVec (a b' : Nat) : Vector (Limbs 4 F) 2 := #v[limbsOf a, limbsOf b']
  let xBig : Nat := 0x123456789abcdef0fedcba98765432100123456789abcdef1122334455667788
  let xBig2 : Nat := 0x2fedcba9876543210123456789abcdef88776655443322110fedcba987654321

  -- Public inputs: ppDigest (1) | running (15) | fresh (3 + 8) | commT (3) | expected (15) = 45.
  let mkPub (inp : CycleNovaNIFSInput 2 4 F) (out : CycleRelaxedR1CSInstance 2 4 F) : Array F :=
    #[inp.ppDigest] ++ cycleRelaxedArr inp.running ++ pointArr inp.fresh.commW ++
    limbsVecArr inp.fresh.x ++ pointArr inp.commT ++ cycleRelaxedArr out
  let cycInput : CycleNovaNIFSInput 2 4 (Lin F) :=
    ⟨pubInput 0, pubCycleRelaxed 2 4 1,
     ⟨pubPoint 16, Vector.ofFn fun j : Fin 2 => pubLimbs 4 (19 + 4 * j.val)⟩, pubPoint 27⟩

  let cycC ← compile! (F := F) (H := Unit) 45 (do
    let out ← cycleNovaNIFSVerifyCompact (rate := 2) (by omega) params w cw mLimbs
      fullBits challBits (by omega) cycInput
    assertCycleRelaxedEq out (pubCycleRelaxed 2 4 30))
  let cycChkC ← compile! (F := F) (H := Unit) 45 (do
    let out ← cycleNovaNIFSVerifyCheckedCompact (rate := 2) (by omega) params b w cw mLimbs
      fullBits challBits (by omega) cycInput
    assertCycleRelaxedEq out (pubCycleRelaxed 2 4 30))

  -- Size and blow-up metrics.
  for (label, c) in [("cycleNovaNIFSVerifyCompact", cycC), ("cycleNovaNIFSVerifyCheckedCompact", cycChkC)] do
    let st := c.scopes.total
    let nnz := st.nnzA + st.nnzB + st.nnzC
    IO.println s!"{fieldName} {label}(arity=2, k=4, w=64, cw=66, 255/128): \
      constraints={st.constraints}, allocs={st.allocs}, nnz=({st.nnzA}, {st.nnzB}, {st.nnzC}) \
      [total {nnz}], linNodes={st.linNodes}, blowupWarnings={c.blowupWarnings.size}"
    for bw in c.blowupWarnings do
      IO.println s!"  blowup: {bw}"
    expect s!"{fieldName}: {label}: zero blowupWarnings and linear linNodes (< 4 * nnz)"
      (c.blowupWarnings.isEmpty && st.linNodes < 4 * nnz)
  -- The checked verifier adds 2 assertOnCurve (14c) + 2 assertLimbsCanonicalFast (~682c),
  -- which unlocks 3-bit signed odd-digit windowed scalarMulBitsFast (-3,136c vs double-and-add),
  -- so the checked verifier is strictly smaller than the unchecked one while enforcing all checks.
  expect s!"{fieldName}: cycleNovaNIFSVerifyCheckedCompact is smaller via on-curve windowed scalarMul"
    (cycChkC.shape.numConstraints < cycC.shape.numConstraints)

  -- Honest folds, compared against pure `Nat` reference arithmetic.
  let checkFold (label : String) (inp : CycleNovaNIFSInput 2 4 F) : IO Unit := do
    let out := cycleNovaNIFSVerify (rate := 2) (by omega) params w mLimbs challBits inp
    let rNat := PrimeField.toNat
      (cycleNovaNIFSChallengeWith (rate := 2) (by omega) (poseidonPerm params) inp) % 2 ^ challBits
    let rBits : Vector F challBits := natToBits challBits rNat
    let xRef (j : Fin 2) : Nat :=
      (limbsToNat w inp.running.x[j] + rNat * limbsToNat w inp.fresh.x[j]) % m
    expect s!"{fieldName}: cycle fold {label}: x'[j] = (x₁[j] + r * x₂[j]) mod m (Nat reference)"
      (limbsToNat w out.x[0] == xRef 0 && limbsToNat w out.x[1] == xRef 1 &&
       limbsToNat w out.x[0] < m && limbsToNat w out.x[1] < m &&
       limbsBoundedBool w out.x[0] && limbsBoundedBool w out.x[1])
    expect s!"{fieldName}: cycle fold {label}: u' = u₁ + r natively without wrap"
      (PrimeField.toNat out.u == PrimeField.toNat inp.running.u + rNat)
    expect s!"{fieldName}: cycle fold {label}: commW', commE' match native curve reference"
      (out.commW == pointAdd inp.running.commW (scalarMulBits inp.fresh.commW rBits) &&
       out.commE == pointAdd inp.running.commE (scalarMulBits inp.commT rBits) &&
       isOnCurve b out.commW && isOnCurve b out.commE)
    expect s!"{fieldName}: cycle fold {label}: cycleNovaNIFSVerifyCompact satisfied"
      (cycC.check () (mkPub inp out)).isEmpty
    expect s!"{fieldName}: cycle fold {label}: cycleNovaNIFSVerifyCheckedCompact satisfied"
      (cycChkC.check () (mkPub inp out)).isEmpty
    let wrongModulus := (limbsToNat w inp.running.x[0] + rNat * limbsToNat w inp.fresh.x[0]) %
      PrimeField.modulus F
    expect s!"{fieldName}: cycle fold {label}: x'[0] differs from reduction modulo modulus F (AUD-1)"
      (wrongModulus != xRef 0 || limbsToNat w inp.fresh.x[0] * rNat + limbsToNat w inp.running.x[0] < m)

  let inp1 : CycleNovaNIFSInput 2 4 F :=
    ⟨ppDigest, ⟨g2, g3, ((7 : Nat) : F), xVec (m - 1) xBig⟩, ⟨g, xVec 5 (m - 2)⟩, g5⟩
  checkFold "large x (x₁[0] = m - 1)" inp1
  let inp2 : CycleNovaNIFSInput 2 4 F :=
    ⟨ppDigest, ⟨g3, g2, ((11 : Nat) : F), xVec xBig 0⟩, ⟨g5, xVec xBig2 (m - 1)⟩, g⟩
  checkFold "x₁ = (xBig, 0), x₂ = (xBig2, m - 1)" inp2
  let inpBase : CycleNovaNIFSInput 2 4 F :=
    ⟨ppDigest, ⟨inf, inf, 0, xVec 0 0⟩, ⟨g, xVec 99 xBig⟩, g2⟩
  checkFold "base case (O, O, 0, 0)" inpBase
  let inpZero : CycleNovaNIFSInput 2 4 F :=
    ⟨ppDigest, ⟨g2, g3, ((7 : Nat) : F), xVec 123 456⟩, ⟨g, xVec 0 0⟩, g5⟩
  checkFold "x₂ = 0 leaves x₁" inpZero

  let out1 := cycleNovaNIFSVerify (rate := 2) (by omega) params w mLimbs challBits inp1

  -- Forged outputs / tampered inputs are rejected.
  let forgedX : CycleRelaxedR1CSInstance 2 4 F :=
    { out1 with x := out1.x.set 1 (limbsOf ((limbsToNat w out1.x[1] + 1) % m)) }
  expect s!"{fieldName}: cycleNovaNIFSVerifyCompact rejects forged x'[1]"
    !(cycC.check () (mkPub inp1 forgedX)).isEmpty
  let forgedU : CycleRelaxedR1CSInstance 2 4 F := { out1 with u := out1.u + 1 }
  expect s!"{fieldName}: cycleNovaNIFSVerifyCompact rejects forged u'"
    !(cycC.check () (mkPub inp1 forgedU)).isEmpty
  let forgedW : CycleRelaxedR1CSInstance 2 4 F := { out1 with commW := g }
  expect s!"{fieldName}: cycleNovaNIFSVerifyCompact rejects forged commW'"
    !(cycC.check () (mkPub inp1 forgedW)).isEmpty
  let tamperedX : CycleNovaNIFSInput 2 4 F :=
    { inp1 with running := { inp1.running with x := xVec (m - 2) xBig } }
  expect s!"{fieldName}: cycleNovaNIFSVerifyCompact rejects tampered running.x (Fiat-Shamir binding)"
    !(cycC.check () (mkPub tamperedX out1)).isEmpty
  let inpPP : CycleNovaNIFSInput 2 4 F := { inp1 with ppDigest := ppDigest + 1 }
  expect s!"{fieldName}: cycle NIFS challenge depends on ppDigest"
    (cycleNovaNIFSChallengeWith (rate := 2) (by omega) (poseidonPerm params) inp1 !=
      cycleNovaNIFSChallengeWith (rate := 2) (by omega) (poseidonPerm params) inpPP)
  expect s!"{fieldName}: cycleNovaNIFSVerifyCompact rejects output folded under a different ppDigest"
    !(cycC.check () (mkPub inpPP out1)).isEmpty

  -- AUD-6 / AUD-1: the checked verifier rejects invalid prover-supplied points and public inputs.
  let offCurve : CurvePoint F := ⟨1, 1, 0⟩
  let nonCanonInf : CurvePoint F := ⟨1, 0, 1⟩
  let checkRejects (label : String) (bad : CycleNovaNIFSInput 2 4 F) (uncheckedAccepts : Bool) :
      IO Unit := do
    let outBad := cycleNovaNIFSVerify (rate := 2) (by omega) params w mLimbs challBits bad
    expect s!"{fieldName}: cycleNovaNIFSVerifyCheckedCompact rejects {label}"
      !(cycChkC.check () (mkPub bad outBad)).isEmpty
    if uncheckedAccepts then
      expect s!"{fieldName}: unchecked cycleNovaNIFSVerifyCompact accepts {label} (caller owes the check)"
        (cycC.check () (mkPub bad outBad)).isEmpty
  checkRejects "off-curve fresh.commW (1, 1, 0)"
    { inp1 with fresh := { inp1.fresh with commW := offCurve } } true
  checkRejects "non-canonical infinity fresh.commW (1, 0, 1)"
    { inp1 with fresh := { inp1.fresh with commW := nonCanonInf } } true
  checkRejects "off-curve commT (1, 1, 0)" { inp1 with commT := offCurve } true
  checkRejects "non-canonical infinity commT (1, 0, 1)" { inp1 with commT := nonCanonInf } true
  checkRejects "non-reduced fresh.x[1] = m + 5 (bounded limbs, value >= m)"
    { inp1 with fresh := { inp1.fresh with x := xVec 5 (m + 5) } } true
  checkRejects "out-of-range fresh.x[0] (limb 2^64 + 3 >= 2^w)"
    { inp1 with fresh := { inp1.fresh with
        x := #v[⟨#v[((2 ^ 64 + 3 : Nat) : F), 0, 0, 0]⟩, limbsOf 0] } } false

  -- Compile-time parameter guards (AUD-4 style): challenge must fit in k limbs and below m,
  -- 2 ^ w ≤ modulus F, and mLimbs must be w-bounded.
  expect s!"{fieldName}: cycleNovaNIFSVerifyCompact challBits=300 > k*w=256 fails compilation"
    (isCompileError ((do
      cycleNovaNIFSVerifyCompact (H := Unit) (rate := 2) (by omega) params w cw mLimbs
        320 300 (by omega) cycInput).compile 45))
  expect s!"{fieldName}: cycleNovaNIFSVerifyCompact with 2^challBits > m fails compilation"
    (isCompileError ((do
      cycleNovaNIFSVerifyCompact (H := Unit) (rate := 2) (by omega) params w cw
        (natToLimbs 4 64 (2 ^ 100)) fullBits challBits (by omega) cycInput).compile 45))
  expect s!"{fieldName}: cycleNovaNIFSVerifyCompact with 2^w > modulus fails compilation (w=256)"
    (isCompileError ((do
      cycleNovaNIFSVerifyCompact (H := Unit) (rate := 2) (by omega) params 256 260 mLimbs
        fullBits challBits (by omega) cycInput).compile 45))
  expect s!"{fieldName}: cycleNovaNIFSVerifyCompact with out-of-range mLimbs fails compilation"
    (isCompileError ((do
      cycleNovaNIFSVerifyCompact (H := Unit) (rate := 2) (by omega) params w cw
        ⟨#v[((2 ^ 64 + 1 : Nat) : F), 0, 0, 1]⟩ fullBits challBits (by omega) cycInput).compile 45))

private def runNonNativeTests (failed : IO.Ref Nat) : IO Unit := do
  let expect := expect failed

  -- assertRangeBits(8)
  let rngC ← compile! (F := Pasta.VestaScalar) (H := Unit) 1 (assertRangeBits 8 (pubInput 0))
  expect "nonNative: assertRangeBits(8) shape (9c, 8a)"
    (rngC.shape.numConstraints == 9 && rngC.shape.numAux == 8)
  expect "nonNative: assertRangeBits(8) accepts 0" (rngC.check () #[0]).isEmpty
  expect "nonNative: assertRangeBits(8) accepts 255"
    (rngC.check () #[((255 : Nat) : Pasta.VestaScalar)]).isEmpty
  expect "nonNative: assertRangeBits(8) rejects 256"
    (!(rngC.check () #[((256 : Nat) : Pasta.VestaScalar)]).isEmpty)

  -- limbsAdd (k = 4, w = 16): 64-bit multi-limb addition with carry propagation
  let addC ← compile! (F := Pasta.VestaScalar) (H := Unit) 13 (do
    let a := pubLimbs 4 0
    let b := pubLimbs 4 4
    let out ← limbsAdd 16 (a, b)
    assertLimbsEq out.sum (pubLimbs 4 8)
    assertEq out.carry (pubInput 12) "carry")
  expect "nonNative: limbsAdd(k=4, w=16) shape (4*19 + 5 = 81c, 4*18 = 72a)"
    (addC.shape.numConstraints == 81 && addC.shape.numAux == 72)
  let x1 : Nat := 0x123456789ABCDEF0
  let y1 : Nat := 0x0001000200030004
  let a1 : Limbs 4 Pasta.VestaScalar := natToLimbs 4 16 x1
  let b1 : Limbs 4 Pasta.VestaScalar := natToLimbs 4 16 y1
  let s1 := limbsAddNative 16 a1 b1
  expect "nonNative: limbsAdd(k=4, w=16) no-carry sum"
    (limbsToNat 16 s1.sum == x1 + y1 && s1.carry == 0 &&
     (addC.check () (a1.limbs.toArray ++ b1.limbs.toArray ++ s1.sum.limbs.toArray ++ #[s1.carry])).isEmpty)
  -- Carry propagation across all 4 limbs: (2^64 - 1) + 1 = 0 with carry = 1.
  let max64 : Nat := 2 ^ 64 - 1
  let aMax : Limbs 4 Pasta.VestaScalar := natToLimbs 4 16 max64
  let bOne : Limbs 4 Pasta.VestaScalar := natToLimbs 4 16 1
  let sWrap := limbsAddNative 16 aMax bOne
  expect "nonNative: limbsAdd(k=4, w=16) full carry cascade (2^64-1)+1"
    (limbsToNat 16 sWrap.sum == 0 && sWrap.carry == 1 &&
     (addC.check () (aMax.limbs.toArray ++ bOne.limbs.toArray ++ sWrap.sum.limbs.toArray ++ #[sWrap.carry])).isEmpty)
  expect "nonNative: limbsAdd(k=4, w=16) rejects forged carry=0"
    (!(addC.check () (aMax.limbs.toArray ++ bOne.limbs.toArray ++ sWrap.sum.limbs.toArray ++ #[0])).isEmpty)

  -- limbsMul (k = 4, w = 16, cw = 18): exact 64x64 -> 128-bit multiplication
  let mulC ← compile! (F := Pasta.VestaScalar) (H := Unit) 16 (do
    let a := pubLimbs 4 0
    let b := pubLimbs 4 4
    let prod ← limbsMul 16 18 (a, b)
    assertLimbsEq prod (pubLimbs 8 8))
  let p1 : Limbs 8 Pasta.VestaScalar := limbsMulNative 16 a1 b1
  expect "nonNative: limbsMul(k=4, w=16) 64x64 -> 128-bit exact product"
    (limbsToNat 16 p1 == x1 * y1 &&
     (mulC.check () (a1.limbs.toArray ++ b1.limbs.toArray ++ p1.limbs.toArray)).isEmpty)
  let pMax : Limbs 8 Pasta.VestaScalar := limbsMulNative 16 aMax aMax
  expect "nonNative: limbsMul(k=4, w=16) (2^64-1)^2 exact product"
    (limbsToNat 16 pMax == max64 * max64 &&
     (mulC.check () (aMax.limbs.toArray ++ aMax.limbs.toArray ++ pMax.limbs.toArray)).isEmpty)
  let badProd : Limbs 8 Pasta.VestaScalar := natToLimbs 8 16 (max64 * max64 - 1)
  expect "nonNative: limbsMul(k=4, w=16) rejects wrong product"
    (!(mulC.check () (aMax.limbs.toArray ++ aMax.limbs.toArray ++ badProd.limbs.toArray)).isEmpty)

  -- Real 256-bit Pasta cross-field modular multiplication (k = 4, w = 64, cw = 66):
  -- 1) Emulate Vesta modulus `Pasta.q` inside Pallas base field `𝔽_p` (`Pasta.VestaScalar`).
  let qLimbs : Limbs 4 Pasta.VestaScalar := natToLimbs 4 64 Pasta.q
  expect "nonNative: Pasta.q round-trips through 4x64 limbs"
    (limbsToNat 64 qLimbs == Pasta.q)
  let modQC ← compile! (F := Pasta.VestaScalar) (H := Unit) 16 (do
    let a := pubLimbs 4 0
    let b := pubLimbs 4 4
    let out ← limbsMulMod 64 66 qLimbs (a, b)
    assertLimbsEq out.quot (pubLimbs 4 8)
    assertLimbsEq out.rem (pubLimbs 4 12))
  let testMulModQ (label : String) (an bn : Nat) : IO Unit := do
    let aL : Limbs 4 Pasta.VestaScalar := natToLimbs 4 64 an
    let bL : Limbs 4 Pasta.VestaScalar := natToLimbs 4 64 bn
    let qL : Limbs 4 Pasta.VestaScalar := natToLimbs 4 64 ((an * bn) / Pasta.q)
    let rL : Limbs 4 Pasta.VestaScalar := natToLimbs 4 64 ((an * bn) % Pasta.q)
    expect s!"nonNative (mod Pasta.q in 𝔽_p): {label}"
      (modQC.check () (aL.limbs.toArray ++ bL.limbs.toArray ++ qL.limbs.toArray ++ rL.limbs.toArray)).isEmpty
  testMulModQ "(q - 1) * (q - 2) ≡ 2 (mod q)" (Pasta.q - 1) (Pasta.q - 2)
  testMulModQ "254-bit * 254-bit mod q"
    0x123456789abcdef0fedcba98765432100123456789abcdef1122334455667788
    0x2fedcba9876543210123456789abcdef88776655443322110fedcba987654321
  testMulModQ "0 * (q - 1) = 0" 0 (Pasta.q - 1)
  -- Forged remainder rejected:
  let aF : Limbs 4 Pasta.VestaScalar := natToLimbs 4 64 (Pasta.q - 1)
  let bF : Limbs 4 Pasta.VestaScalar := natToLimbs 4 64 (Pasta.q - 2)
  let qF : Limbs 4 Pasta.VestaScalar := natToLimbs 4 64 (((Pasta.q - 1) * (Pasta.q - 2)) / Pasta.q)
  let rBad : Limbs 4 Pasta.VestaScalar := natToLimbs 4 64 3
  expect "nonNative (mod Pasta.q in 𝔽_p): rejects forged remainder (3 instead of 2)"
    (!(modQC.check () (aF.limbs.toArray ++ bF.limbs.toArray ++ qF.limbs.toArray ++ rBad.limbs.toArray)).isEmpty)

  -- 2) Emulate Pallas modulus `Pasta.p` inside Vesta base field `𝔽_q` (`Pasta.PallasScalar`).
  let pLimbs : Limbs 4 Pasta.PallasScalar := natToLimbs 4 64 Pasta.p
  expect "nonNative: Pasta.p round-trips through 4x64 limbs"
    (limbsToNat 64 pLimbs == Pasta.p)
  let modPC ← compile! (F := Pasta.PallasScalar) (H := Unit) 16 (do
    let a := pubLimbs 4 0
    let b := pubLimbs 4 4
    let out ← limbsMulMod 64 66 pLimbs (a, b)
    assertLimbsEq out.quot (pubLimbs 4 8)
    assertLimbsEq out.rem (pubLimbs 4 12))
  let aP : Limbs 4 Pasta.PallasScalar := natToLimbs 4 64 (Pasta.p - 1)
  let bP : Limbs 4 Pasta.PallasScalar := natToLimbs 4 64 (Pasta.p - 3)
  let qP : Limbs 4 Pasta.PallasScalar := natToLimbs 4 64 (((Pasta.p - 1) * (Pasta.p - 3)) / Pasta.p)
  let rP : Limbs 4 Pasta.PallasScalar := natToLimbs 4 64 (((Pasta.p - 1) * (Pasta.p - 3)) % Pasta.p)
  expect "nonNative (mod Pasta.p in 𝔽_q): (p - 1) * (p - 3) ≡ 3 (mod p)"
    (limbsToNat 64 rP == 3 &&
     (modPC.check () (aP.limbs.toArray ++ bP.limbs.toArray ++ qP.limbs.toArray ++ rP.limbs.toArray)).isEmpty)

  -- Size & blow-up check for 256-bit Pasta limbsMulMod (k = 4, w = 64, cw = 66).
  let modQBenchC ← compile! (F := Pasta.VestaScalar) (H := Unit) 8 (do
    let _ ← limbsMulMod 64 66 qLimbs (pubLimbs 4 0, pubLimbs 4 4)
    pure ())
  let nnStats := modQBenchC.scopes.total
  let nnNnz := nnStats.nnzA + nnStats.nnzB + nnStats.nnzC
  IO.println s!"limbsMulMod(k=4, w=64, cw=66): constraints={nnStats.constraints}, \
    allocs={nnStats.allocs}, nnz=({nnStats.nnzA}, {nnStats.nnzB}, {nnStats.nnzC}) [total {nnNnz}], \
    linNodes={nnStats.linNodes}, blowupWarnings={modQBenchC.blowupWarnings.size}"
  expect "nonNative: limbsMulMod(4x64) has zero blowupWarnings"
    modQBenchC.blowupWarnings.isEmpty
  expect "nonNative: limbsMulMod(4x64) linear Lin size (linNodes < 3 * nnz)"
    (nnStats.linNodes < 3 * nnNnz)

private def runCurveFieldTests {F : Type} [PrimeField F] (fieldName : String)
    (failed : IO.Ref Nat) : IO Unit := do
  let expect := expect failed
  let b : F := pastaB
  -- Standard Pasta generator G = (-1, 2): (-1)³ + 5 = 4 = 2².
  let g : CurvePoint F := ⟨-(1 : F), ((2 : Nat) : F), 0⟩
  let g2 := pointDouble g
  let g3 := pointAdd g2 g
  let g4 := pointDouble g2
  let g5 := pointAdd g2 g3
  let gNeg := pointNeg g
  let inf : CurvePoint F := CurvePoint.inf
  let twoTorsion : CurvePoint F := ⟨1, 0, 0⟩

  expect s!"{fieldName}: G = (-1, 2) is on curve" (isOnCurve b g)
  expect s!"{fieldName}: 2G is on curve" (isOnCurve b g2)
  expect s!"{fieldName}: 3G is on curve" (isOnCurve b g3)
  expect s!"{fieldName}: 5G is on curve and commutative (2G+3G = 3G+2G)"
    (isOnCurve b g5 && g5 == pointAdd g3 g2)
  expect s!"{fieldName}: G + (-G) = O natively" (pointAdd g gNeg == inf)
  expect s!"{fieldName}: G + G = 2G natively" (pointAdd g g == g2)
  expect s!"{fieldName}: canonical infinity (0, 0, 1) accepted by isOnCurve"
    (isOnCurve b ⟨0, 0, 1⟩)
  expect s!"{fieldName}: non-canonical infinity (1, 0, 1) rejected by isOnCurve"
    (!isOnCurve b ⟨1, 0, 1⟩)
  expect s!"{fieldName}: non-canonical infinity (0, 5, 1) rejected by isOnCurve"
    (!isOnCurve b ⟨0, ((5 : Nat) : F), 1⟩)

  -- assertOnCurve (7 constraints, 3 allocs)
  let onCurveC ← compile! (F := F) (H := Unit) 3 (assertOnCurve b (pubPoint 0))
  expect s!"{fieldName}: assertOnCurve shape (7c, 3a)"
    (onCurveC.shape.numConstraints == 7 && onCurveC.shape.numAux == 3)
  expect s!"{fieldName}: assertOnCurve accepts G" (onCurveC.check () (pointArr g)).isEmpty
  expect s!"{fieldName}: assertOnCurve accepts 2G" (onCurveC.check () (pointArr g2)).isEmpty
  expect s!"{fieldName}: assertOnCurve accepts O = (0, 0, 1)"
    (onCurveC.check () (pointArr inf)).isEmpty
  expect s!"{fieldName}: assertOnCurve rejects non-canonical infinity (1, 0, 1)"
    (!(onCurveC.check () #[1, 0, 1]).isEmpty)
  expect s!"{fieldName}: assertOnCurve rejects non-canonical infinity (0, 5, 1)"
    (!(onCurveC.check () #[0, ((5 : Nat) : F), 1]).isEmpty)
  expect s!"{fieldName}: assertOnCurve rejects off-curve (1, 1, 0)"
    (!(onCurveC.check () #[1, 1, 0]).isEmpty)
  expect s!"{fieldName}: assertOnCurve rejects non-boolean isInf = 2"
    (!(onCurveC.check () #[-(1 : F), ((2 : Nat) : F), ((2 : Nat) : F)]).isEmpty)
  expect s!"{fieldName}: assertOnCurve forged off-curve witness rejected"
    (!onCurveC.shape.isSat (R1CS.assemble #[1, 1, 1] #[1, 1, 0]))

  -- selectPoint (3 constraints, 3 allocs)
  let selPtC ← compile! (F := F) (H := Unit) 10 (do
    let r ← selectPoint (pubInput 0) (pubPoint 1) (pubPoint 4)
    assertPointEq r (pubPoint 7))
  expect s!"{fieldName}: selectPoint shape (3 gadget + 3 eq = 6c, 3a)"
    (selPtC.shape.numConstraints == 6 && selPtC.shape.numAux == 3)
  expect s!"{fieldName}: selectPoint cond=1 picks G"
    (selPtC.check () (#[1] ++ pointArr g ++ pointArr g2 ++ pointArr g)).isEmpty
  expect s!"{fieldName}: selectPoint cond=0 picks 2G"
    (selPtC.check () (#[0] ++ pointArr g ++ pointArr g2 ++ pointArr g2)).isEmpty
  expect s!"{fieldName}: selectPoint rejects wrong output"
    (!(selPtC.check () (#[1] ++ pointArr g ++ pointArr g2 ++ pointArr g2)).isEmpty)

  -- pointDoubleGadget (9 constraints, 9 allocs)
  let dblC ← compile! (F := F) (H := Unit) 6 (do
    let r ← pointDoubleGadget (pubPoint 0)
    assertPointEq r (pubPoint 3))
  expect s!"{fieldName}: pointDouble shape (9 gadget + 3 eq = 12c, 9a)"
    (dblC.shape.numConstraints == 12 && dblC.shape.numAux == 9)
  expect s!"{fieldName}: pointDouble(G) = 2G"
    (dblC.check () (pointArr g ++ pointArr g2)).isEmpty
  expect s!"{fieldName}: pointDouble(2G) = 4G"
    (dblC.check () (pointArr g2 ++ pointArr g4)).isEmpty
  expect s!"{fieldName}: pointDouble(O) = O"
    (dblC.check () (pointArr inf ++ pointArr inf)).isEmpty
  expect s!"{fieldName}: pointDouble(2-torsion (1, 0, 0)) = O"
    (dblC.check () (pointArr twoTorsion ++ pointArr inf)).isEmpty
  expect s!"{fieldName}: pointDouble rejects forged wrong output"
    (!(dblC.check () (pointArr g ++ pointArr g3)).isEmpty)

  -- pointAddGadget (19 constraints, 19 allocs)
  let addC ← compile! (F := F) (H := Unit) 9 (do
    let r ← pointAddGadget (pubPoint 0, pubPoint 3)
    assertPointEq r (pubPoint 6))
  expect s!"{fieldName}: pointAdd shape (19 gadget + 3 eq = 22c, 19a)"
    (addC.shape.numConstraints == 22 && addC.shape.numAux == 19)
  expect s!"{fieldName}: pointAdd(G, 2G) = 3G (distinct x)"
    (addC.check () (pointArr g ++ pointArr g2 ++ pointArr g3)).isEmpty
  expect s!"{fieldName}: pointAdd(G, G) = 2G (doubling branch)"
    (addC.check () (pointArr g ++ pointArr g ++ pointArr g2)).isEmpty
  expect s!"{fieldName}: pointAdd(G, -G) = O (negation branch)"
    (addC.check () (pointArr g ++ pointArr gNeg ++ pointArr inf)).isEmpty
  expect s!"{fieldName}: pointAdd(O, G) = G"
    (addC.check () (pointArr inf ++ pointArr g ++ pointArr g)).isEmpty
  expect s!"{fieldName}: pointAdd(G, O) = G"
    (addC.check () (pointArr g ++ pointArr inf ++ pointArr g)).isEmpty
  expect s!"{fieldName}: pointAdd(O, O) = O"
    (addC.check () (pointArr inf ++ pointArr inf ++ pointArr inf)).isEmpty
  expect s!"{fieldName}: pointAdd(2-torsion, 2-torsion) = O"
    (addC.check () (pointArr twoTorsion ++ pointArr twoTorsion ++ pointArr inf)).isEmpty
  expect s!"{fieldName}: pointAdd(2G, 3G) = 5G"
    (addC.check () (pointArr g2 ++ pointArr g3 ++ pointArr g5)).isEmpty
  expect s!"{fieldName}: pointAdd rejects wrong sum"
    (!(addC.check () (pointArr g ++ pointArr g2 ++ pointArr g4)).isEmpty)

  -- scalarMulBitsGadget (k = 4: 31 * 4 = 124 constraints, 124 allocs)
  let mul4C ← compile! (F := F) (H := Unit) 10 (do
    let p := pubPoint 0
    let bits : Vector (Lin F) 4 := Vector.ofFn fun i : Fin 4 => pubInput (3 + i.val)
    let r ← scalarMulBitsGadget ⟨p, bits⟩
    assertPointEq r (pubPoint 7))
  expect s!"{fieldName}: scalarMulBits(4) shape (124 gadget + 3 eq = 127c, 124a)"
    (mul4C.shape.numConstraints == 127 && mul4C.shape.numAux == 124)
  for (s, expected) in [(0, inf), (1, g), (2, g2), (3, g3), (4, g4), (5, g5)] do
    let bits := natToBits (F := F) 4 s
    expect s!"{fieldName}: [{s}]G matches native"
      (scalarMulBits g bits == expected &&
       (mul4C.check () (pointArr g ++ bits.toArray ++ pointArr expected)).isEmpty)
  -- [13]G = 8G + 4G + G
  let g8 := pointDouble g4
  let g13 := pointAdd (pointAdd g8 g4) g
  let bits13 := natToBits (F := F) 4 13
  expect s!"{fieldName}: [13]G = 8G + 4G + G"
    (scalarMulBits g bits13 == g13 &&
     (mul4C.check () (pointArr g ++ bits13.toArray ++ pointArr g13)).isEmpty)
  expect s!"{fieldName}: [13]O = O"
    ((mul4C.check () (pointArr inf ++ bits13.toArray ++ pointArr inf)).isEmpty)

  -- scalarMulBitsGadget (k = 8)
  let mul8C ← compile! (F := F) (H := Unit) 14 (do
    let p := pubPoint 0
    let bits : Vector (Lin F) 8 := Vector.ofFn fun i : Fin 8 => pubInput (3 + i.val)
    let r ← scalarMulBitsGadget ⟨p, bits⟩
    assertPointEq r (pubPoint 11))
  let bitsA5 := natToBits (F := F) 8 0xA5
  let gA5 := scalarMulBits g bitsA5
  expect s!"{fieldName}: [0xA5]G is on curve and satisfies circuit"
    (isOnCurve b gA5 &&
     (mul8C.check () (pointArr g ++ bitsA5.toArray ++ pointArr gA5)).isEmpty)

  -- AUD-34: `pointDoubleCanonGadget` positive & forged-witness regression tests
  let dblCanonC ← compile! (F := F) (H := Unit) 6 (do
    let r ← pointDoubleCanonGadget (pubPoint 0)
    assertPointEq r (pubPoint 3))
  expect s!"AUD-34 {fieldName}: pointDoubleCanon shape (8 gadget + 3 eq = 11c, 8a)"
    (dblCanonC.shape.numConstraints == 11 && dblCanonC.shape.numAux == 8)
  expect s!"AUD-34 {fieldName}: pointDoubleCanon(G)=2G, (2G)=4G, (O)=O, (2-torsion)=O"
    ((dblCanonC.check () (pointArr g ++ pointArr g2)).isEmpty &&
     (dblCanonC.check () (pointArr g2 ++ pointArr g4)).isEmpty &&
     (dblCanonC.check () (pointArr inf ++ pointArr inf)).isEmpty &&
     (dblCanonC.check () (pointArr twoTorsion ++ pointArr inf)).isEmpty)
  let dblCanonWitG := dblCanonC.witgen () (pointArr g ++ pointArr g2)
  let dblCanonWitO := dblCanonC.witgen () (pointArr inf ++ pointArr inf)
  expect s!"AUD-34 {fieldName}: pointDoubleCanon rejects wrong output & tampered twoYZero/isInf witness"
    (!(dblCanonC.check () (pointArr g ++ pointArr g3)).isEmpty &&
     !dblCanonC.shape.isSat (R1CS.assemble (dblCanonWitG.set! 0 1) (pointArr g ++ pointArr inf)) &&
     !dblCanonC.shape.isSat (R1CS.assemble (dblCanonWitG.set! 1 1) (pointArr g ++ pointArr inf)) &&
     !dblCanonC.shape.isSat (R1CS.assemble (dblCanonWitO.set! 0 0) (pointArr inf ++ pointArr g)) &&
     !dblCanonC.shape.isSat (R1CS.assemble (dblCanonWitO.set! 1 0) (pointArr inf ++ pointArr g)))

  -- AUD-34 / AUD-35: `scalarMulBitsFast` positive & forged-witness regression tests across
  -- k = 3 (fallback < 4), k = 4 (rem = 0), k = 5 (rem = 1), k = 6 (rem = 2, all 64 scalars), k = 8
  let mulFast3C ← compile! (F := F) (H := Unit) 9 (do
    let p := pubPoint 0
    let bits : Vector (Lin F) 3 := Vector.ofFn fun i : Fin 3 => pubInput (3 + i.val)
    let r ← scalarMulBitsFast ⟨p, bits⟩
    assertPointEq r (pubPoint 6))
  let mulFast4C ← compile! (F := F) (H := Unit) 10 (do
    let p := pubPoint 0
    let bits : Vector (Lin F) 4 := Vector.ofFn fun i : Fin 4 => pubInput (3 + i.val)
    let r ← scalarMulBitsFast ⟨p, bits⟩
    assertPointEq r (pubPoint 7))
  let mulFast5C ← compile! (F := F) (H := Unit) 11 (do
    let p := pubPoint 0
    let bits : Vector (Lin F) 5 := Vector.ofFn fun i : Fin 5 => pubInput (3 + i.val)
    let r ← scalarMulBitsFast ⟨p, bits⟩
    assertPointEq r (pubPoint 8))
  let mulFast6C ← compile! (F := F) (H := Unit) 12 (do
    let p := pubPoint 0
    let bits : Vector (Lin F) 6 := Vector.ofFn fun i : Fin 6 => pubInput (3 + i.val)
    let r ← scalarMulBitsFast ⟨p, bits⟩
    assertPointEq r (pubPoint 9))
  let mulFast8C ← compile! (F := F) (H := Unit) 14 (do
    let p := pubPoint 0
    let bits : Vector (Lin F) 8 := Vector.ofFn fun i : Fin 8 => pubInput (3 + i.val)
    let r ← scalarMulBitsFast ⟨p, bits⟩
    assertPointEq r (pubPoint 11))

  expect s!"AUD-34 {fieldName}: scalarMulBitsFast(k=3,4,5) matches scalarMulBits on G and canonical O"
    ([0, 1, 5, 7].all (fun s =>
       let bits := natToBits (F := F) 3 s
       (mulFast3C.check () (pointArr g ++ bits.toArray ++ pointArr (scalarMulBits g bits))).isEmpty &&
       (mulFast3C.check () (pointArr inf ++ bits.toArray ++ pointArr inf)).isEmpty) &&
     [0, 1, 2, 7, 13, 15].all (fun s =>
       let bits := natToBits (F := F) 4 s
       (mulFast4C.check () (pointArr g ++ bits.toArray ++ pointArr (scalarMulBits g bits))).isEmpty &&
       (mulFast4C.check () (pointArr inf ++ bits.toArray ++ pointArr inf)).isEmpty) &&
     [0, 1, 13, 21, 31].all (fun s =>
       let bits := natToBits (F := F) 5 s
       (mulFast5C.check () (pointArr g ++ bits.toArray ++ pointArr (scalarMulBits g bits))).isEmpty &&
       (mulFast5C.check () (pointArr inf ++ bits.toArray ++ pointArr inf)).isEmpty))

  let mut fast6AllOk := true
  for s in [:64] do
    let bits := natToBits (F := F) 6 s
    let expG := scalarMulBits g bits
    if !(mulFast6C.check () (pointArr g ++ bits.toArray ++ pointArr expG)).isEmpty then
      fast6AllOk := false
  for s in [0, 1, 42, 63] do
    let bits := natToBits (F := F) 6 s
    if !(mulFast6C.check () (pointArr inf ++ bits.toArray ++ pointArr inf)).isEmpty then
      fast6AllOk := false
  expect s!"AUD-34 {fieldName}: scalarMulBitsFast(k=6) matches scalarMulBits on all 64 scalars (G) & canonical O"
    fast6AllOk

  expect s!"AUD-34 {fieldName}: scalarMulBitsFast(k=8) matches scalarMulBits on 0, 1, 0xA5, 0xFF (and 2G)"
    ([0, 1, 0xA5, 0xFF].all fun s =>
      let bits := natToBits (F := F) 8 s
      (mulFast8C.check () (pointArr g ++ bits.toArray ++ pointArr (scalarMulBits g bits))).isEmpty &&
      (mulFast8C.check () (pointArr g2 ++ bits.toArray ++ pointArr (scalarMulBits g2 bits))).isEmpty)

  -- Forged-witness tests on scalarMulBitsFast(k=6): wrong output, tampered internal witness wires,
  -- and AUD-35 precondition check (non-canonical infinity `(-1, 2, 1)` rejected by `assertOnCurve`)
  let bits42 := natToBits (F := F) 6 42
  let g42 := scalarMulBits g bits42
  let g43 := pointAdd g42 g
  let pub42 := pointArr g ++ bits42.toArray ++ pointArr g42
  let pub42Wrong := pointArr g ++ bits42.toArray ++ pointArr g43
  let wit42 := mulFast6C.witgen () pub42
  let nonCanonInfG : CurvePoint F := ⟨g.x, g.y, 1⟩
  expect s!"AUD-34 {fieldName}: scalarMulBitsFast(k=6) rejects wrong output & tampered internal wires"
    (!(mulFast6C.check () pub42Wrong).isEmpty &&
     !mulFast6C.shape.isSat (R1CS.assemble wit42 pub42Wrong) &&
     !mulFast6C.shape.isSat (R1CS.assemble (wit42.set! 0 (wit42[0]! + 1)) pub42) &&
     !mulFast6C.shape.isSat (R1CS.assemble (wit42.set! (wit42.size - 1) (wit42[wit42.size - 1]! + 1)) pub42))
  expect s!"AUD-35 {fieldName}: non-canonical infinity (-1, 2, 1) violates onCurve & is rejected by assertOnCurve"
    (!isOnCurve b nonCanonInfG && !(onCurveC.check () (pointArr nonCanonInfG)).isEmpty)

/-- Run all Nova verifier gadget tests; returns the number of failed checks. -/
def run : IO Nat := do
  let failed ← IO.mkRef 0
  let expect := expect failed

  -- Pallas curve is y² = x³ + 5 over 𝔽_p (`Pasta.VestaScalar`).
  runCurveFieldTests (F := Pasta.VestaScalar) "Pallas (𝔽_p)" failed
  -- Vesta curve is y² = x³ + 5 over 𝔽_q (`Pasta.PallasScalar`).
  runCurveFieldTests (F := Pasta.PallasScalar) "Vesta (𝔽_q)" failed

  -- Nova folding verifier tests on both Pallas and Vesta.
  runNovaFoldTests (F := Pasta.VestaScalar) "Pallas (𝔽_p)" failed
  runNovaFoldTests (F := Pasta.PallasScalar) "Vesta (𝔽_q)" failed

  -- End-to-end Nova NIFS verifier tests (Transcript + Poseidon Compact + toBitsCanonical + novaFold)
  -- on both Pallas (𝔽_p) and Vesta (𝔽_q).
  runNovaNIFSTests (F := Pasta.VestaScalar) "Pallas (𝔽_p)" PoseidonParams.neptuneVestaT3 failed
  runNovaNIFSTests (F := Pasta.PallasScalar) "Vesta (𝔽_q)" PoseidonParams.neptunePallasT3 failed

  -- Cycle-aware Nova NIFS verifier (non-native x mod the other Pasta modulus, D17) on both curves.
  runCycleNovaTests (F := Pasta.PallasScalar) "Vesta (𝔽_q, m = p)" PoseidonParams.neptunePallasT3
    Pasta.p failed
  runCycleNovaTests (F := Pasta.VestaScalar) "Pallas (𝔽_p, m = q)" PoseidonParams.neptuneVestaT3
    Pasta.q failed

  -- Non-native multi-limb & 256-bit Pasta modular multiplication tests.
  runNonNativeTests failed

  -- AUD-4 / D16 compile-time guard tests for NonNative and NovaNIFSVerifyCompact
  expect "AUD-4 (Fp 13): assertRangeBits 4 fails compilation (2^4 = 16 > 13)"
    (isCompileError ((assertRangeBits (F := Fp 13) (H := Unit) 4 (pubInput 0)).compile 1))
  expect "AUD-4 (Fp 13): limbsAdd 3 fails compilation (2^4 = 16 > 13)"
    (isCompileError ((limbsAdd (F := Fp 13) (H := Unit) (k := 2) 3
      (pubLimbs 2 0, pubLimbs 2 2)).compile 4))
  expect "AUD-4 (Fp 13): limbsMul 2 3 fails compilation (2^(2+3) = 32 > 13)"
    (isCompileError ((limbsMul (F := Fp 13) (H := Unit) (k := 2) 2 3
      (pubLimbs 2 0, pubLimbs 2 2)).compile 4))
  expect "AUD-4 (Fp 13): limbsMul 0 2 fails compilation (w = 0 < 1)"
    (isCompileError ((limbsMul (F := Fp 13) (H := Unit) (k := 2) 0 2
      (pubLimbs 2 0, pubLimbs 2 2)).compile 4))
  expect "AUD-4 (Fp 13): limbsMul 2 2 fails compilation (k * 2^w = 8 > 2^cw = 4)"
    (isCompileError ((limbsMul (F := Fp 13) (H := Unit) (k := 2) 2 2
      (pubLimbs 2 0, pubLimbs 2 2)).compile 4))
  expect "AUD-4 (Fp 101): limbsMulModWith w=2 zero modulus fails compilation"
    (isCompileError ((limbsMulModWith (F := Fp 101) (H := Unit) (k := 2) 2 ⟨#v[0, 0]⟩
      (limbsMul 2 4) (limbsAdd 2) (pubLimbs 2 0, pubLimbs 2 2)).compile 4))
  expect "AUD-4 (Fp 101): limbsMulModWith w=2 out-of-range modulus limb fails compilation"
    (isCompileError ((limbsMulModWith (F := Fp 101) (H := Unit) (k := 2) 2
      ⟨#v[((5 : Nat) : Fp 101), 0]⟩
      (limbsMul 2 4) (limbsAdd 2) (pubLimbs 2 0, pubLimbs 2 2)).compile 4))

  -- Full Pasta end-to-end Nova NIFS verifier metrics (compact vs materialized Poseidon,
  -- Neptune t=3, RF=8, RP=55, α=5, fullBits=255, challBits=128).
  let nifsParams : PoseidonParams Pasta.VestaScalar 3 := PoseidonParams.neptuneVestaT3
  let nifsInput : NovaNIFSInput (Lin Pasta.VestaScalar) :=
    ⟨pubInput 0, pubRelaxed 1, ⟨pubPoint 9, pubInput 12⟩, pubPoint 13⟩
  expect "AUD-4 (VestaScalar): novaNIFSVerifyCompact fullBits=254 fails compilation (Pasta.p > 2^254)"
    (isCompileError ((do
      novaNIFSVerifyCompact (H := Unit) (rate := 2) (by omega) nifsParams
        254 128 (by omega) nifsInput).compile 16))
  let nifsCompactC ← compile! (F := Pasta.VestaScalar) (H := Unit) 16 (do
    let _ ← novaNIFSVerifyCompact (rate := 2) (by omega) nifsParams
      255 128 (by omega) nifsInput
    pure ())
  let nifsMatC ← compile! (F := Pasta.VestaScalar) (H := Unit) 16 (do
    let _ ← novaNIFSVerifyGadgetWith (rate := 2) (by omega)
      255 128 (by omega)
      (fun s => poseidonPermGadget nifsParams s 1)
      (toBitsCanonical 255)
      scalarMulBitsGadget
      pointAddGadget
      nifsInput
    pure ())
  let nifsStats := nifsCompactC.scopes.total
  let nifsNnz := nifsStats.nnzA + nifsStats.nnzB + nifsStats.nnzC
  let nifsWarnings := nifsCompactC.blowupWarnings
  IO.println s!"novaNIFSVerifyCompact(Neptune t=3, RF=8, RP=55, 255/128): \
    constraints={nifsStats.constraints}, allocs={nifsStats.allocs}, \
    nnz=({nifsStats.nnzA}, {nifsStats.nnzB}, {nifsStats.nnzC}) [total {nifsNnz}], \
    linNodes={nifsStats.linNodes}, blowupWarnings={nifsWarnings.size} \
    (saves {nifsMatC.shape.numConstraints - nifsCompactC.shape.numConstraints}c vs materialized)"
  expect "novaNIFSVerifyCompact(255/128): compact Poseidon saves 880c vs materialized (8 perms x 2 * RP)"
    (nifsCompactC.shape.numConstraints + 880 == nifsMatC.shape.numConstraints)
  expect "novaNIFSVerifyCompact(255/128): zero blowupWarnings and linear linNodes (< 4 * nnz)"
    (nifsWarnings.isEmpty && nifsStats.linNodes < 4 * nifsNnz)
  let nifsChkC ← compile! (F := Pasta.VestaScalar) (H := Unit) 16 (do
    let _ ← novaNIFSVerifyCheckedCompact (rate := 2) (by omega) nifsParams pastaB
      255 128 (by omega) nifsInput
    pure ())
  expect "novaNIFSVerifyCheckedCompact(255/128): 14 more constraints, zero blowupWarnings"
    (nifsChkC.shape.numConstraints == nifsCompactC.shape.numConstraints + 14 &&
     nifsChkC.blowupWarnings.isEmpty)

  -- 128-bit Nova folding verifier scaling check (standard 128-bit NIFS challenge width).
  let fold128C ← compile! (F := Pasta.VestaScalar) (H := Unit) 144 (do
    let running := pubRelaxed 0
    let fresh : R1CSInstance (Lin Pasta.VestaScalar) := ⟨pubPoint 8, pubInput 11⟩
    let commT := pubPoint 12
    let r := pubInput 15
    let rBits : Vector (Lin Pasta.VestaScalar) 128 :=
      Vector.ofFn fun i : Fin 128 => pubInput (16 + i.val)
    let _ ← novaFoldStrictGadget ⟨running, fresh, commT, r, rBits⟩
    pure ())
  expect "novaFoldStrict(128): 63*128 + 40 = 8104 constraints, 62*128 + 39 = 7975 allocs"
    (fold128C.shape.numConstraints == 8104 && fold128C.shape.numAux == 7975)
  let foldStats := fold128C.scopes.total
  let foldNnz := foldStats.nnzA + foldStats.nnzB + foldStats.nnzC
  IO.println s!"novaFoldStrict(128): constraints={foldStats.constraints}, allocs={foldStats.allocs}, \
    nnz=({foldStats.nnzA}, {foldStats.nnzB}, {foldStats.nnzC}) [total {foldNnz}], \
    linNodes={foldStats.linNodes}"
  expect "novaFoldStrict(128): no Lin blow-up (linNodes < 3 * nnz)"
    (foldStats.linNodes < 3 * foldNnz)

  -- Size / linNodes report for curve suite + 255-bit scalarMulBits scaling check.
  let curveSuiteC ← compile! (F := Pasta.VestaScalar) (H := Unit) 10 (scope "curveSuite" do
    let p1 := pubPoint 0
    let p2 := pubPoint 3
    assertOnCurve pastaB p1
    let _ ← selectPoint (pubInput 6) p1 p2
    let _ ← pointDoubleGadget p1
    let _ ← pointAddGadget (p1, p2)
    pure ())
  IO.println ""
  IO.println curveSuiteC.report
  IO.println ""

  let mul255C ← compile! (F := Pasta.VestaScalar) (H := Unit) 258 (do
    let p := pubPoint 0
    let bits : Vector (Lin Pasta.VestaScalar) 255 :=
      Vector.ofFn fun i : Fin 255 => pubInput (3 + i.val)
    let _ ← scalarMulBitsGadget ⟨p, bits⟩
    pure ())
  expect "scalarMulBits(255): 31*255 = 7905 constraints, 7905 allocs"
    (mul255C.shape.numConstraints == 7905 && mul255C.shape.numAux == 7905)
  let totalStats := mul255C.scopes.total
  let totalNnz := totalStats.nnzA + totalStats.nnzB + totalStats.nnzC
  IO.println s!"scalarMulBits(255): constraints={totalStats.constraints}, allocs={totalStats.allocs}, \
    nnz=({totalStats.nnzA}, {totalStats.nnzB}, {totalStats.nnzC}) [total {totalNnz}], \
    linNodes={totalStats.linNodes}"
  -- Verify linear scaling (no exponential Lin tree blow-up): linNodes / nnz < 3.
  expect "scalarMulBits(255): no Lin blow-up (linNodes < 3 * nnz)"
    (totalStats.linNodes < 3 * totalNnz)

  -- AUD-34: 128-bit scalarMulBitsFast scaling & constraint-count regression check
  let mulFast128C ← compile! (F := Pasta.VestaScalar) (H := Unit) 131 (do
    let p := pubPoint 0
    let bits : Vector (Lin Pasta.VestaScalar) 128 :=
      Vector.ofFn fun i : Fin 128 => pubInput (3 + i.val)
    let _ ← scalarMulBitsFast ⟨p, bits⟩
    pure ())
  let mulFastStats := mulFast128C.scopes.total
  let mulFastNnz := mulFastStats.nnzA + mulFastStats.nnzB + mulFastStats.nnzC
  expect "AUD-34 scalarMulBitsFast(128): 2400 constraints (vs 3968 baseline), zero blowupWarnings, linear linNodes"
    (mulFast128C.shape.numConstraints == 2400 &&
     mulFast128C.blowupWarnings.isEmpty &&
     mulFastStats.linNodes < 3 * mulFastNnz)

  failed.get

end Tests.GadgetsNova
