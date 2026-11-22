module

public import Lurk.Field.Reference
public import Lurk.Circuit.Check
public import Lurk.Gadgets.Poseidon
public import Lurk.Gadgets.Transcript
public import Std.Data.HashMap

/-!
# Poseidon and Lurk Pointer/Cons Tests & B7/B8 Benchmarks

Exercises:
* S-box bijection `gcd` checks on `Pasta.p` and `Pasta.q`;
* `sboxGadget` (`pow5`, `pow7`), `fullRoundGadget`, `partialRoundGadget`, `poseidonPermGadget`,
  `poseidonHash2Gadget`, `poseidonHash4Gadget`, `poseidonSpongeGadget`;
* `assertPtrEq`, `selectPtr`, `consPoseidon`, `unconsPoseidon`, `unconsCheckedPoseidon`;
* B7 benchmark: compile time, witness generation time, constraint count, allocs, nnz, and
  `linNodes` on full Pasta-sized Poseidon (`t = 3`, `R_F = 8`, `R_P = 56`, `α = 5` & `α = 7`;
  `t = 5`, `R_F = 8`, `R_P = 56`, `α = 5`);
* B8 blow-up measurement: unmaterialized `materializePeriod = 0` growth across `R_P = 2..12`.
-/

public section

namespace Lurk.Tests.Poseidon

open Lurk

abbrev F := Pasta.PallasScalar
abbrev FV := Pasta.VestaScalar

private def f (n : Nat) : F := (n : F)

private abbrev PStore := Std.HashMap Nat (Ptr F × Ptr F)

private instance : HasConsPreimage PStore F where
  consPreimage store hash := store[PrimeField.toNat hash]?

private def PStore.consWith (params : PoseidonParams F 5) (store : PStore) (car cdr : Ptr F) :
    Ptr F × PStore :=
  let h := poseidonHashPtrs params car cdr
  (⟨consTag, h⟩, store.insert (PrimeField.toNat h) (car, cdr))

private def expect (failed : IO.Ref Nat) (name : String) (ok : Bool) : IO Unit := do
  if ok then
    IO.println s!"ok    {name}"
  else
    failed.modify (· + 1)
    IO.println s!"FAIL  {name}"

private def compile! {G H α : Type} [PrimeField G] (numPub : Nat) (c : Circuit G H α) :
    IO (Compiled G H) :=
  match c.compile numPub with
  | .ok compiled => pure compiled
  | .error e => throw (IO.userError s!"compilation failed: {e}")

/-- Format nanoseconds as milliseconds with 2 decimal places. -/
private def fmtMs (ns : Nat) : String :=
  let us := ns / 1000
  let ms := us / 1000
  let frac := (us % 1000) / 10
  let fracStr := if frac < 10 then s!"0{frac}" else s!"{frac}"
  s!"{ms}.{fracStr} ms"

/-- Compile and benchmark a Poseidon permutation circuit, checking exact agreement with native
`poseidonPerm`. Returns `true` if all constraints and output checks pass. -/
private def benchPerm {G : Type} [PrimeField G] {t : Nat}
    (label : String) (params : PoseidonParams G t) (input : Vector G t)
    (materializePeriod : Nat) : IO Bool := do
  let expected := poseidonPerm params input
  let pubInputs : Array G := input.toArray ++ expected.toArray
  let circ : Circuit G Unit Unit := scope label do
    let state : Vector (Lin G) t := Vector.ofFn fun i : Fin t => pubInput i.val
    let out ← poseidonPermGadget params state materializePeriod
    for h : i in [0:t] do
      assertEq out[i] (pubInput (t + i)) s!"lane {i} matches native"
  let t0 ← IO.monoNanosNow
  let compiled ← compile! (2 * t) circ
  let t1 ← IO.monoNanosNow
  let z := compiled.assignment () pubInputs
  let t2 ← IO.monoNanosNow
  let failures := compiled.failures z
  let st := compiled.scopes.total
  let nnz := st.nnzA + st.nnzB + st.nnzC
  let ratio := if nnz == 0 then 0 else st.linNodes / nnz
  IO.println s!"  [bench] {label}: constraints={st.constraints}, allocs={st.allocs}, \
    nnz={nnz} (A={st.nnzA}, B={st.nnzB}, C={st.nnzC}), linNodes={st.linNodes} \
    (lin/nnz={ratio}x), compile={fmtMs (t1 - t0)}, witgen={fmtMs (t2 - t1)}"
  pure failures.isEmpty

/-- Compile and benchmark `poseidonPermCompactGadget` (`Lin.compact`, 0 extra constraints),
checking exact agreement with native `poseidonPerm` and verifying `blowupWarnings` is empty. -/
private def benchPermCompact {G : Type} [PrimeField G] {t : Nat}
    (label : String) (params : PoseidonParams G t) (input : Vector G t) :
    IO (Bool × Nat × Nat) := do
  let expected := poseidonPerm params input
  let pubInputs : Array G := input.toArray ++ expected.toArray
  let circ : Circuit G Unit Unit := scope label do
    let state : Vector (Lin G) t := Vector.ofFn fun i : Fin t => pubInput i.val
    let out ← poseidonPermCompactGadget params state
    for h : i in [0:t] do
      assertEq out[i] (pubInput (t + i)) s!"lane {i} matches native"
  let t0 ← IO.monoNanosNow
  let compiled ← compile! (2 * t) circ
  let t1 ← IO.monoNanosNow
  let z := compiled.assignment () pubInputs
  let t2 ← IO.monoNanosNow
  let failures := compiled.failures z
  let st := compiled.scopes.total
  let nnz := st.nnzA + st.nnzB + st.nnzC
  let ratio := if nnz == 0 then 0 else st.linNodes / nnz
  let warns := compiled.blowupWarnings.size
  IO.println s!"  [bench] {label}: constraints={st.constraints}, allocs={st.allocs}, \
    nnz={nnz} (A={st.nnzA}, B={st.nnzB}, C={st.nnzC}), linNodes={st.linNodes} \
    (lin/nnz={ratio}x, warns={warns}), compile={fmtMs (t1 - t0)}, witgen={fmtMs (t2 - t1)}"
  pure (failures.isEmpty, st.constraints, warns)

/-- Run all Poseidon and pointer/cons tests and B7/B8 benchmarks. Returns failure count. -/
def runTests : IO Nat := do
  let failed ← IO.mkRef 0
  let expect := expect failed

  -- 1. Pasta S-box bijection gcd checks.
  expect "pasta: gcd(3, p-1) = 3 (not a bijection)" (Nat.gcd 3 (Pasta.p - 1) == 3)
  expect "pasta: gcd(3, q-1) = 3 (not a bijection)" (Nat.gcd 3 (Pasta.q - 1) == 3)
  expect "pasta: gcd(5, p-1) = 1 (bijection)" (Nat.gcd 5 (Pasta.p - 1) == 1)
  expect "pasta: gcd(5, q-1) = 1 (bijection)" (Nat.gcd 5 (Pasta.q - 1) == 1)
  expect "pasta: gcd(7, p-1) = 1 (bijection)" (Nat.gcd 7 (Pasta.p - 1) == 1)
  expect "pasta: gcd(7, q-1) = 1 (bijection)" (Nat.gcd 7 (Pasta.q - 1) == 1)

  -- 2. S-box gadgets (pow5 and pow7).
  let sbox5C ← compile! 2 (do
    let y ← sboxGadget (H := Unit) (F := F) .pow5 (pubInput 0)
    assertEq y (pubInput 1) "sbox5 output")
  expect "sbox5: 4 constraints (3 sbox + 1 eq), 3 allocs"
    (sbox5C.shape.numConstraints == 4 && sbox5C.shape.numAux == 3)
  expect "sbox5: 3^5 = 243" (sbox5C.check () #[f 3, sbox .pow5 (f 3)]).isEmpty
  expect "sbox5: wrong output rejected" (!(sbox5C.check () #[f 3, f 244]).isEmpty)

  let sbox7C ← compile! 2 (do
    let y ← sboxGadget (H := Unit) (F := F) .pow7 (pubInput 0)
    assertEq y (pubInput 1) "sbox7 output")
  expect "sbox7: 5 constraints (4 sbox + 1 eq), 4 allocs"
    (sbox7C.shape.numConstraints == 5 && sbox7C.shape.numAux == 4)
  expect "sbox7: 3^7 = 2187" (sbox7C.check () #[f 3, sbox .pow7 (f 3)]).isEmpty
  expect "sbox7: wrong output rejected" (!(sbox7C.check () #[f 3, f 2188]).isEmpty)

  -- 3. B8 exponential Lin tree blow-up curve (materializePeriod = 0, t = 3, R_F = 2).
  IO.println "\n--- B8 Lin tree blow-up curve (t=3, R_F=2, alpha=5, materializePeriod=0) ---"
  for rp in [2, 4, 6, 8] do
    let p := PoseidonParams.mkBenchParams (F := F) 3 .pow5 1 rp
    let ok ← benchPerm s!"unmat(t=3,RF=2,RP={rp})" p #v[f 1, f 2, f 3] 0
    expect s!"poseidon unmaterialized RP={rp} matches native" ok

  -- 4. B7 full Pasta-sized Poseidon benchmarks.
  IO.println "\n--- B7 full Pasta-sized Poseidon benchmarks (PallasScalar & VestaScalar) ---"
  let p3_5 := PoseidonParams.mkBenchParams (F := F) 3 .pow5 4 56
  let ok3_5_m1 ← benchPerm "Pallas t=3 RF=8 RP=56 a=5 mat=1" p3_5 #v[f 1, f 2, f 3] 1
  expect "poseidon Pallas t=3 RF=8 RP=56 a=5 mat=1 matches native" ok3_5_m1

  let ok3_5_m4 ← benchPerm "Pallas t=3 RF=8 RP=56 a=5 mat=4" p3_5 #v[f 1, f 2, f 3] 4
  expect "poseidon Pallas t=3 RF=8 RP=56 a=5 mat=4 matches native" ok3_5_m4

  let p3_7 := PoseidonParams.mkBenchParams (F := F) 3 .pow7 4 56
  let ok3_7_m1 ← benchPerm "Pallas t=3 RF=8 RP=56 a=7 mat=1" p3_7 #v[f 1, f 2, f 3] 1
  expect "poseidon Pallas t=3 RF=8 RP=56 a=7 mat=1 matches native" ok3_7_m1

  let p3_5_v := PoseidonParams.mkBenchParams (F := FV) 3 .pow5 4 56
  let fv (n : Nat) : FV := (n : FV)
  let ok3_5_v ← benchPerm "Vesta  t=3 RF=8 RP=56 a=5 mat=1" p3_5_v #v[fv 1, fv 2, fv 3] 1
  expect "poseidon Vesta  t=3 RF=8 RP=56 a=5 mat=1 matches native" ok3_5_v

  let p5_5 := PoseidonParams.mkBenchParams (F := F) 5 .pow5 4 56
  let ok5_5_m1 ← benchPerm "Pallas t=5 RF=8 RP=56 a=5 mat=1" p5_5 #v[f 4, f 10, f 20, f 30, f 40] 1
  expect "poseidon Pallas t=5 RF=8 RP=56 a=5 mat=1 matches native" ok5_5_m1

  -- 4b. B7/B8 zero-extra-constraint `Lin.compact` Poseidon comparison (optimal constraint counts).
  IO.println "\n--- B7/B8 Lin.compact Poseidon benchmarks (0 extra constraints, R4 refinement) ---"
  let (ok3_5_cmp, c3_5_cmp, w3_5_cmp) ←
    benchPermCompact "Pallas t=3 RF=8 RP=56 a=5 compact" p3_5 #v[f 1, f 2, f 3]
  expect "poseidonCompact Pallas t=3 RF=8 RP=56 a=5 matches native (240 perm + 3 eq = 243c)"
    (ok3_5_cmp && c3_5_cmp == 243 && w3_5_cmp == 0)

  let (ok3_7_cmp, c3_7_cmp, w3_7_cmp) ←
    benchPermCompact "Pallas t=3 RF=8 RP=56 a=7 compact" p3_7 #v[f 1, f 2, f 3]
  expect "poseidonCompact Pallas t=3 RF=8 RP=56 a=7 matches native (320 perm + 3 eq = 323c)"
    (ok3_7_cmp && c3_7_cmp == 323 && w3_7_cmp == 0)

  let (ok3_5_vcmp, c3_5_vcmp, w3_5_vcmp) ←
    benchPermCompact "Vesta  t=3 RF=8 RP=56 a=5 compact" p3_5_v #v[fv 1, fv 2, fv 3]
  expect "poseidonCompact Vesta  t=3 RF=8 RP=56 a=5 matches native (243c)"
    (ok3_5_vcmp && c3_5_vcmp == 243 && w3_5_vcmp == 0)

  let (ok5_5_cmp, c5_5_cmp, w5_5_cmp) ←
    benchPermCompact "Pallas t=5 RF=8 RP=56 a=5 compact" p5_5 #v[f 4, f 10, f 20, f 30, f 40]
  expect "poseidonCompact Pallas t=5 RF=8 RP=56 a=5 matches native (288 perm + 5 eq = 293c)"
    (ok5_5_cmp && c5_5_cmp == 293 && w5_5_cmp == 0)
  IO.println ""

  -- 5. Fixed-arity hash2, hash4, and sponge gadgets.
  let h2C ← compile! 3 (do
    let h ← poseidonHash2Gadget (H := Unit) p3_5 (pubInput 0) (pubInput 1)
    assertEq h (pubInput 2) "hash2 output")
  let h2Val := poseidonHash2 p3_5 (f 42) (f 99)
  expect "poseidonHash2: matches native" (h2C.check () #[f 42, f 99, h2Val]).isEmpty
  expect "poseidonHash2: wrong digest rejected" (!(h2C.check () #[f 42, f 99, h2Val + 1]).isEmpty)

  let h4C ← compile! 5 (do
    let h ← poseidonHash4Gadget (H := Unit) p5_5 (pubInput 0) (pubInput 1) (pubInput 2) (pubInput 3)
    assertEq h (pubInput 4) "hash4 output")
  let h4Val := poseidonHash4 p5_5 (f 1) (f 17) (f 2) (f 200)
  expect "poseidonHash4: matches native" (h4C.check () #[f 1, f 17, f 2, f 200, h4Val]).isEmpty
  expect "poseidonHash4: wrong digest rejected"
    (!(h4C.check () #[f 1, f 17, f 2, f 200, h4Val + 1]).isEmpty)

  -- Multi-block sponge (rate 2, 2 blocks = 4 field elements).
  let p3_small := PoseidonParams.mkBenchParams (F := F) 3 .pow5 2 4
  let spC ← compile! 5 (do
    let blocks : List (Vector (Lin F) 2) := [#v[pubInput 0, pubInput 1], #v[pubInput 2, pubInput 3]]
    let h ← poseidonSpongeGadget (H := Unit) (by omega) p3_small (f 123) blocks
    assertEq h (pubInput 4) "sponge output")
  let spVal := poseidonSponge (by omega) p3_small (f 123) [#v[f 10, f 20], #v[f 30, f 40]]
  expect "poseidonSponge: 2-block sponge matches native"
    (spC.check () #[f 10, f 20, f 30, f 40, spVal]).isEmpty
  expect "poseidonSponge: wrong digest rejected"
    (!(spC.check () #[f 10, f 20, f 30, f 40, spVal + 1]).isEmpty)

  -- 6. Ptr helpers (assertPtrEq, selectPtr) and Poseidon-backed cons / unconsChecked.
  let ptrEqC ← compile! 4 (assertPtrEq (H := Unit) (F := F)
    ⟨pubInput 0, pubInput 1⟩ ⟨pubInput 2, pubInput 3⟩ "p = q")
  expect "assertPtrEq: 2 constraints, 0 allocs"
    (ptrEqC.shape.numConstraints == 2 && ptrEqC.shape.numAux == 0)
  expect "assertPtrEq: equal pointers accepted" (ptrEqC.check () #[f 1, f 77, f 1, f 77]).isEmpty
  expect "assertPtrEq: differing tag rejected" (!(ptrEqC.check () #[f 1, f 77, f 2, f 77]).isEmpty)
  expect "assertPtrEq: differing hash rejected" (!(ptrEqC.check () #[f 1, f 77, f 1, f 78]).isEmpty)

  let selPtrC ← compile! 7 (do
    let r ← selectPtr (H := Unit) (F := F) (pubInput 0)
      ⟨pubInput 1, pubInput 2⟩ ⟨pubInput 3, pubInput 4⟩
    assertPtrEq r ⟨pubInput 5, pubInput 6⟩)
  expect "selectPtr: cond = 1 selects a"
    (selPtrC.check () #[1, f 1, f 10, f 2, f 20, f 1, f 10]).isEmpty
  expect "selectPtr: cond = 0 selects b"
    (selPtrC.check () #[0, f 1, f 10, f 2, f 20, f 2, f 20]).isEmpty

  let p5_small := PoseidonParams.mkBenchParams (F := F) 5 .pow5 2 6
  let consC ← compile! 6 (do
    let p ← consPoseidon (H := Unit) p5_small (⟨pubInput 0, pubInput 1⟩, ⟨pubInput 2, pubInput 3⟩)
    assertPtrEq p ⟨pubInput 4, pubInput 5⟩ "cons result")
  let carV : Ptr F := ⟨f 2, f 17⟩
  let cdrV : Ptr F := ⟨f 3, f 200⟩
  let (cellV, store) := (∅ : PStore).consWith p5_small carV cdrV
  expect "consPoseidon: matches native consTag and poseidonHashPtrs"
    (consC.check () #[carV.tag, carV.hash, cdrV.tag, cdrV.hash, cellV.tag, cellV.hash]).isEmpty

  let unconsChkC ← compile! 6 (do
    let (a, d) ← unconsCheckedPoseidon p5_small ⟨pubInput 0, pubInput 1⟩
    assertPtrEq a ⟨pubInput 2, pubInput 3⟩ "car"
    assertPtrEq d ⟨pubInput 4, pubInput 5⟩ "cdr")
  expect "unconsCheckedPoseidon: valid cons cell accepted"
    (unconsChkC.check store
      #[cellV.tag, cellV.hash, carV.tag, carV.hash, cdrV.tag, cdrV.hash]).isEmpty
  expect "unconsCheckedPoseidon: wrong tag rejected even with valid hash in store"
    (!(unconsChkC.check store
      #[f 99, cellV.hash, carV.tag, carV.hash, cdrV.tag, cdrV.hash]).isEmpty)
  expect "unconsCheckedPoseidon: missing advice rejected"
    (!(unconsChkC.check (∅ : PStore)
      #[cellV.tag, cellV.hash, carV.tag, carV.hash, cdrV.tag, cdrV.hash]).isEmpty)

  -- Compacted cons / unconsCheckedPoseidonCompact (R4 refinement: same digest, fewer constraints).
  let unconsChkCmpC ← compile! 6 (do
    let (a, d) ← unconsCheckedPoseidonCompact p5_small ⟨pubInput 0, pubInput 1⟩
    assertPtrEq a ⟨pubInput 2, pubInput 3⟩ "car"
    assertPtrEq d ⟨pubInput 4, pubInput 5⟩ "cdr")
  expect "unconsCheckedPoseidonCompact: valid cons cell accepted"
    (unconsChkCmpC.check store
      #[cellV.tag, cellV.hash, carV.tag, carV.hash, cdrV.tag, cdrV.hash]).isEmpty
  expect "unconsCheckedPoseidonCompact: strictly fewer constraints than materialized"
    (unconsChkCmpC.shape.numConstraints < unconsChkC.shape.numConstraints)
  expect "unconsCheckedPoseidonCompact: wrong tag rejected"
    (!(unconsChkCmpC.check store
      #[f 99, cellV.hash, carV.tag, carV.hash, cdrV.tag, cdrV.hash]).isEmpty)

  -- 7. Pointer tag assertion (`assertTag`) and boolean pointer equality (`isPtrEqual`).
  let tagC ← compile! 2 (assertTag (H := Unit) (F := F) ⟨pubInput 0, pubInput 1⟩ consTag)
  expect "assertTag: 1 constraint, 0 allocs"
    (tagC.shape.numConstraints == 1 && tagC.shape.numAux == 0)
  expect "assertTag: matching tag accepted" (tagC.check () #[consTag, f 42]).isEmpty
  expect "assertTag: non-matching tag rejected" (!(tagC.check () #[f 7, f 42]).isEmpty)

  let ptrEqBoolC ← compile! 5 (do
    let b ← isPtrEqual (H := Unit) (F := F) ⟨pubInput 0, pubInput 1⟩ ⟨pubInput 2, pubInput 3⟩
    assertEq b (pubInput 4) "isPtrEqual result")
  expect "isPtrEqual: 6 constraints (5 gadget + 1 eq), 5 allocs"
    (ptrEqBoolC.shape.numConstraints == 6 && ptrEqBoolC.shape.numAux == 5)
  expect "isPtrEqual: equal pointers -> 1"
    (ptrEqBoolC.check () #[f 1, f 77, f 1, f 77, 1]).isEmpty
  expect "isPtrEqual: differing tag -> 0"
    (ptrEqBoolC.check () #[f 1, f 77, f 2, f 77, 0]).isEmpty
  expect "isPtrEqual: differing hash -> 0"
    (ptrEqBoolC.check () #[f 1, f 77, f 1, f 78, 0]).isEmpty
  expect "isPtrEqual: forged 1 on unequal pointers rejected"
    (!(ptrEqBoolC.check () #[f 1, f 77, f 2, f 77, 1]).isEmpty)

  -- 8. Nova Poseidon-Sponge Fiat-Shamir Transcript (`Lurk.Gadgets.Transcript`).
  -- Exercise rate=2 (t=3): absorb CurvePoint (3 elems, crosses rate boundary),
  -- absorb Ptr (2 elems), squeeze 3 challenges (crosses squeeze boundary), then
  -- duplex absorb another field element and squeeze final challenge.
  let hr2 : 0 < 2 := by omega
  let ptV : CurvePoint F := ⟨-(1 : F), f 2, 0⟩
  let ptrV : Ptr F := ⟨consTag, f 999⟩
  let st0N := Transcript.init (F := F) (rate := 2) (f 42)
  let st1N := Transcript.absorbPoint hr2 p3_small st0N ptV
  let st2N := Transcript.absorbPtr hr2 p3_small st1N ptrV
  let (chalsN, st3N) := Transcript.squeezeFields hr2 p3_small 3 st2N
  let st4N := Transcript.absorbField hr2 p3_small st3N (f 777)
  let (finalChalN, _) := Transcript.squeezeField hr2 p3_small st4N

  let trC ← compile! 10 (scope "novaTranscript" do
    let pt : CurvePoint (Lin F) := ⟨pubInput 0, pubInput 1, pubInput 2⟩
    let ptr : Ptr (Lin F) := ⟨pubInput 3, pubInput 4⟩
    let extra : Lin F := pubInput 5
    let st0 := Transcript.initLin (F := F) (rate := 2) (f 42)
    let st1 ← Transcript.absorbPointGadget (H := Unit) hr2 p3_small st0 pt
    let st2 ← Transcript.absorbPtrGadget (H := Unit) hr2 p3_small st1 ptr
    let (chals, st3) ← Transcript.squeezeFieldsGadget (H := Unit) hr2 p3_small 3 st2
    let st4 ← Transcript.absorbFieldGadget (H := Unit) hr2 p3_small st3 extra
    let (finalChal, _) ← Transcript.squeezeFieldGadget (H := Unit) hr2 p3_small st4
    assertEq chals[0] (pubInput 6) "challenge 0"
    assertEq chals[1] (pubInput 7) "challenge 1"
    assertEq chals[2] (pubInput 8) "challenge 2"
    assertEq finalChal (pubInput 9) "duplex final challenge")
  let trPub : Array F :=
    #[ptV.x, ptV.y, ptV.isInf, ptrV.tag, ptrV.hash, f 777,
      chalsN[0], chalsN[1], chalsN[2], finalChalN]
  expect "transcript: Nova absorbPoint + absorbPtr + multi-squeeze + duplex matches native"
    (trC.check () trPub).isEmpty
  expect "transcript: forged challenge rejected"
    (!(trC.check () (trPub.set! 6 (chalsN[0] + 1))).isEmpty)
  expect "transcript: forged duplex challenge rejected"
    (!(trC.check () (trPub.set! 9 (finalChalN + 1))).isEmpty)
  -- Also test absorbing the point at infinity (0, 0, 1).
  let infV : CurvePoint F := CurvePoint.inf
  let infSt1 := Transcript.absorbPoint hr2 p3_small st0N infV
  let infSt2 := Transcript.absorbPtr hr2 p3_small infSt1 ptrV
  let (infChals, infSt3) := Transcript.squeezeFields hr2 p3_small 3 infSt2
  let infSt4 := Transcript.absorbField hr2 p3_small infSt3 (f 777)
  let (infFinal, _) := Transcript.squeezeField hr2 p3_small infSt4
  expect "transcript: point at infinity matches native"
    (trC.check () #[infV.x, infV.y, infV.isInf, ptrV.tag, ptrV.hash, f 777,
      infChals[0], infChals[1], infChals[2], infFinal]).isEmpty

  failed.get

end Lurk.Tests.Poseidon
