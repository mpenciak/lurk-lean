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
* `assertPtrEq`, `selectPtr`, `consPoseidon`, `unconsPoseidon`, `unconsPoseidonUnchecked`;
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

def blsFrMod : Nat :=
  0x73eda753299d7d483339d80809a1d80553bda402fffe5bfeffffffff00000001

instance : NeZero blsFrMod := ⟨by decide⟩

abbrev FBLS := Fp blsFrMod

private def f (n : Nat) : F := (n : F)
private def fbls (n : Nat) : FBLS := (n : FBLS)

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
    let p := PoseidonParams.mkTestBenchParams (F := F) 3 .pow5 1 rp
    let ok ← benchPerm s!"unmat(t=3,RF=2,RP={rp})" p #v[f 1, f 2, f 3] 0
    expect s!"poseidon unmaterialized RP={rp} matches native" ok

  -- 4. B7 full Pasta-sized Poseidon benchmarks.
  IO.println "\n--- B7 full Pasta-sized Poseidon benchmarks (PallasScalar & VestaScalar) ---"
  let p3_5 := PoseidonParams.mkTestBenchParams (F := F) 3 .pow5 4 56
  let ok3_5_m1 ← benchPerm "Pallas t=3 RF=8 RP=56 a=5 mat=1" p3_5 #v[f 1, f 2, f 3] 1
  expect "poseidon Pallas t=3 RF=8 RP=56 a=5 mat=1 matches native" ok3_5_m1

  let ok3_5_m4 ← benchPerm "Pallas t=3 RF=8 RP=56 a=5 mat=4" p3_5 #v[f 1, f 2, f 3] 4
  expect "poseidon Pallas t=3 RF=8 RP=56 a=5 mat=4 matches native" ok3_5_m4

  let p3_7 := PoseidonParams.mkTestBenchParams (F := F) 3 .pow7 4 56
  let ok3_7_m1 ← benchPerm "Pallas t=3 RF=8 RP=56 a=7 mat=1" p3_7 #v[f 1, f 2, f 3] 1
  expect "poseidon Pallas t=3 RF=8 RP=56 a=7 mat=1 matches native" ok3_7_m1

  let p3_5_v := PoseidonParams.mkTestBenchParams (F := FV) 3 .pow5 4 56
  let fv (n : Nat) : FV := (n : FV)
  let ok3_5_v ← benchPerm "Vesta  t=3 RF=8 RP=56 a=5 mat=1" p3_5_v #v[fv 1, fv 2, fv 3] 1
  expect "poseidon Vesta  t=3 RF=8 RP=56 a=5 mat=1 matches native" ok3_5_v

  let p5_5 := PoseidonParams.mkTestBenchParams (F := F) 5 .pow5 4 56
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
  let p3_small := PoseidonParams.mkTestBenchParams (F := F) 3 .pow5 2 4
  let spC ← compile! 5 (do
    let blocks : List (Vector (Lin F) 2) := [#v[pubInput 0, pubInput 1], #v[pubInput 2, pubInput 3]]
    let h ← poseidonSpongeGadget (H := Unit) (by omega) p3_small (f 123) blocks
    assertEq h (pubInput 4) "sponge output")
  let spVal := poseidonSponge (by omega) p3_small (f 123) [#v[f 10, f 20], #v[f 30, f 40]]
  expect "poseidonSponge: 2-block sponge matches native"
    (spC.check () #[f 10, f 20, f 30, f 40, spVal]).isEmpty
  expect "poseidonSponge: wrong digest rejected"
    (!(spC.check () #[f 10, f 20, f 30, f 40, spVal + 1]).isEmpty)

  -- 5b. AUD-16: partialRoundsLoopGadget uses relative partial-round index (0 .. rp - 1).
  -- With t=3, pow5, rp=6, materializePeriod=4, only relative step 3 materializes (+2c = 20c partial):
  -- rf=3 (6 full * 9c = 54c) => 74c; rf=4 (8 full * 9c = 72c) => 92c.
  let p_rf3 := PoseidonParams.mkTestBenchParams (F := F) 3 .pow5 3 6
  let p_rf4 := PoseidonParams.mkTestBenchParams (F := F) 3 .pow5 4 6
  let c_rf3 ← compile! 6 (do
    let state : Vector (Lin F) 3 := Vector.ofFn fun i : Fin 3 => pubInput i.val
    let out ← poseidonPermGadget (H := Unit) p_rf3 state 4
    for h : i in [0:3] do assertEq out[i] (pubInput (3 + i)) "lane")
  let c_rf4 ← compile! 6 (do
    let state : Vector (Lin F) 3 := Vector.ofFn fun i : Fin 3 => pubInput i.val
    let out ← poseidonPermGadget (H := Unit) p_rf4 state 4
    for h : i in [0:3] do assertEq out[i] (pubInput (3 + i)) "lane")
  let in_phase : Vector F 3 := #v[f 7, f 8, f 9]
  let out_rf3 := poseidonPerm p_rf3 in_phase
  let out_rf4 := poseidonPerm p_rf4 in_phase
  expect "AUD-16: partialRoundsLoopGadget rf=3 mat=4 materializes once (74 perm + 3 eq = 77c)"
    (c_rf3.shape.numConstraints == 77 &&
     (c_rf3.check () (in_phase.toArray ++ out_rf3.toArray)).isEmpty)
  expect "AUD-16: partialRoundsLoopGadget rf=4 mat=4 materializes once (92 perm + 3 eq = 95c)"
    (c_rf4.shape.numConstraints == 95 &&
     (c_rf4.check () (in_phase.toArray ++ out_rf4.toArray)).isEmpty)

  -- 5c. AUD-3: Central DomainTag registry, Neptune SAFE sponge/api.rs vectors, non-empty sponge,
  -- and non-collision tests.
  expect "DomainTag: merkleArity2 = 3 and merkleArity4 = 15"
    (DomainTag.merkleArity2 == 3 && DomainTag.merkleArity4 == 15)
  expect "DomainTag: Neptune sponge/api.rs test vectors match bit-for-bit"
    (DomainTag.ioPatternTag [] 0 == 0 &&
     DomainTag.ioPatternTag [] 123 == 340282366920938463463374607431768191899 &&
     DomainTag.ioPatternTag [.absorb 2, .squeeze 2] 0 == 340282366920938463463374607090318361668 &&
     DomainTag.ioPatternTag [.absorb 2, .squeeze 2] 1 == 340282366920938463463374607090314341989 &&
     DomainTag.ioPatternTag [.absorb 1, .absorb 1, .squeeze 2] 0 ==
       340282366920938463463374607090318361668 &&
     DomainTag.ioPatternTag [.absorb 1, .absorb 1, .squeeze 1, .squeeze 1] 0 ==
       340282366920938463463374607090318361668)
  let registryTags : List Nat := DomainTag.registryTags
  let uniqueNat := registryTags.eraseDups.length == registryTags.length
  let uniquePallas := (registryTags.map fun t => ((t : Nat) : F)).eraseDups.length ==
    registryTags.length
  let uniqueVesta := (registryTags.map fun t => ((t : Nat) : FV)).eraseDups.length ==
    registryTags.length
  let uniqueSepNames :=
    (DomainTag.protocolDomainSeps.map Prod.fst).eraseDups.length ==
      DomainTag.protocolDomainSeps.length
  let uniqueSepVals :=
    (DomainTag.protocolDomainSeps.map Prod.snd).eraseDups.length ==
      DomainTag.protocolDomainSeps.length
  let uniqueCustom :=
    (DomainTag.customTags.map Prod.snd).eraseDups.length == DomainTag.customTags.length
  let uniqueEntryNames :=
    (DomainTag.registryEntries.map Prod.fst).eraseDups.length == DomainTag.registryEntries.length
  expect "AUD-3/AUD-24: all DomainTag registry tags & separators are distinct (Nat, PallasScalar, VestaScalar)"
    (!registryTags.isEmpty && uniqueNat && uniquePallas && uniqueVesta &&
     uniqueSepNames && uniqueSepVals && uniqueCustom && uniqueEntryNames)

  -- SAFE Transcript non-collision: [42] vs [42, 0] under distinct SAFE patterns.
  let hr2S : 0 < 2 := by omega
  let pat1 : DomainTag.IOPattern := [.absorb 1, .squeeze 1]
  let pat2 : DomainTag.IOPattern := [.absorb 2, .squeeze 1]
  let pat0 : DomainTag.IOPattern := [.squeeze 1]
  let runSafeNative (pat : DomainTag.IOPattern) (xs : List F) : F :=
    let st0 := Transcript.initPattern (F := F) (rate := 2) pat DomainTag.lurkStepDomainSep
    let st1 := Transcript.absorbFields hr2S p3_5 st0 xs
    (Transcript.squeezeField hr2S p3_5 st1).1
  let safe42 := runSafeNative pat1 [f 42]
  let safe42_0 := runSafeNative pat2 [f 42, 0]
  expect "AUD-3 SAFE Transcript: [42] vs [42, 0] do NOT collide" (safe42 != safe42_0)

  let safe1C ← compile! 2 (do
    let st0 ← Transcript.initPatternGadget (H := Unit) (F := F) (rate := 2)
      pat1 DomainTag.lurkStepDomainSep
    let st1 ← Transcript.absorbFieldsGadget hr2S p3_5 st0 [pubInput 0]
    let (c, _) ← Transcript.squeezeFieldGadget hr2S p3_5 st1
    assertEq c (pubInput 1) "safe [42]")
  let safe2C ← compile! 3 (do
    let st0 := Transcript.initPatternLin (F := F) (rate := 2) pat2 DomainTag.lurkStepDomainSep
    let st1 ← Transcript.absorbFieldsGadget (H := Unit) hr2S p3_5 st0 [pubInput 0, pubInput 1]
    let (c, _) ← Transcript.squeezeFieldGadget hr2S p3_5 st1
    assertEq c (pubInput 2) "safe [42, 0]")
  expect "AUD-3 SAFE Transcript circuits match native and reject cross-pattern collision"
    ((safe1C.check () #[f 42, safe42]).isEmpty &&
     !(safe1C.check () #[f 42, safe42_0]).isEmpty &&
     (safe2C.check () #[f 42, 0, safe42_0]).isEmpty &&
     !(safe2C.check () #[f 42, 0, safe42]).isEmpty)

  -- SAFE Transcript non-collision: [], [0], [0, 0] under their SAFE patterns.
  let safeEmpty := runSafeNative pat0 []
  let safeZero1 := runSafeNative pat1 [0]
  let safeZero2 := runSafeNative pat2 [0, 0]
  expect "AUD-3 SAFE Transcript: [], [0], [0, 0] do NOT collide"
    (safeEmpty != safeZero1 && safeEmpty != safeZero2 && safeZero1 != safeZero2)
  let safe0C ← compile! 1 (do
    let st0 := Transcript.initPatternLin (F := F) (rate := 2) pat0 DomainTag.lurkStepDomainSep
    let (c, _) ← Transcript.squeezeFieldGadget (H := Unit) hr2S p3_5 st0
    assertEq c (pubInput 0) "safe []")
  expect "AUD-3 SAFE Transcript: [] circuit matches native and rejects [0]/[0, 0] challenges"
    ((safe0C.check () #[safeEmpty]).isEmpty &&
     !(safe0C.check () #[safeZero1]).isEmpty &&
     !(safe0C.check () #[safeZero2]).isEmpty)

  -- Empty poseidonSponge always permutes at least once and separates tags and poseidonHash2.
  let emptyTag1 := poseidonSponge (by omega) p3_5 (f 1) []
  let emptyTag2 := poseidonSponge (by omega) p3_5 (f 2) []
  let hash2Zero := poseidonHash2 p3_5 0 0
  expect "AUD-3 poseidonSponge([]): non-zero, distinct tags 1 vs 2, distinct from poseidonHash2"
    (emptyTag1 != 0 && emptyTag2 != 0 && emptyTag1 != emptyTag2 &&
     emptyTag1 != hash2Zero && emptyTag2 != hash2Zero)
  let emptySp1C ← compile! 1 (do
    let h ← poseidonSpongeGadget (H := Unit) (by omega) p3_5 (f 1) []
    assertEq h (pubInput 0) "empty sponge tag 1")
  let emptySp2C ← compile! 1 (do
    let h ← poseidonSpongeGadget (H := Unit) (by omega) p3_5 (f 2) []
    assertEq h (pubInput 0) "empty sponge tag 2")
  expect "AUD-3 poseidonSponge([]) circuits match native and reject 0 / hash2(0,0)"
    ((emptySp1C.check () #[emptyTag1]).isEmpty &&
     !(emptySp1C.check () #[0]).isEmpty &&
     !(emptySp1C.check () #[hash2Zero]).isEmpty &&
     (emptySp2C.check () #[emptyTag2]).isEmpty &&
     !(emptySp2C.check () #[emptyTag1]).isEmpty)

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

  -- 5d. AUD-9: Neptune Grain-LFSR BLS12-381 Fr compatibility vectors (`lurk-lab/neptune/src/poseidon.rs`)
  -- and named Pasta production parameter sets (`neptunePallasT3`/`T5`, `neptuneVestaT3`/`T5`).
  let blsT3 := PoseidonParams.mkNeptuneParams (F := FBLS) 3 4 55
  let blsT5 := PoseidonParams.mkNeptuneParams (F := FBLS) 5 4 56
  let expBlsT3 : FBLS := fbls 0x396508d75e76a56b739e0fd902efe161a6fba9339d05a69d2e203c369a02e7ff
  let expBlsT5 : FBLS := fbls 0x58a54b10a9e5848a00db3c6579229399fb6b4605bf1327ec019814ff6662075d
  let expBlsT5ConstLen4 : FBLS :=
    fbls 0x3a21a6ae86754a2939443980077d75934984de08542c99778935b00a07909d45
  expect "AUD-9 Neptune BLS12-381 Fr arity-2 (t=3, RF=8, RP=55) matches bit-for-bit"
    (poseidonHash2 blsT3 0 1 == expBlsT3)
  expect "AUD-9 Neptune BLS12-381 Fr arity-4 (t=5, RF=8, RP=56) matches bit-for-bit"
    (poseidonHash4 blsT5 0 1 (fbls 2) (fbls 3) == expBlsT5)
  expect "AUD-9 Neptune BLS12-381 Fr ConstantLength(4) arity-4 matches bit-for-bit"
    ((poseidonPerm blsT5 #v[fbls (DomainTag.constLenTag 4), 0, 1, fbls 2, fbls 3])[1] ==
      expBlsT5ConstLen4)
  let blsH2C ← compile! (G := FBLS) (H := Unit) 3 (do
    let h ← poseidonHash2CompactGadget blsT3 (pubInput 0) (pubInput 1)
    assertEq h (pubInput 2) "bls hash2")
  let blsH4C ← compile! (G := FBLS) (H := Unit) 5 (do
    let h ← poseidonHash4CompactGadget blsT5 (pubInput 0) (pubInput 1) (pubInput 2) (pubInput 3)
    assertEq h (pubInput 4) "bls hash4")
  expect "AUD-9 Neptune BLS12-381 Fr compiled circuits (T3 & T5) match published vectors"
    ((blsH2C.check () #[0, 1, expBlsT3]).isEmpty &&
     !(blsH2C.check () #[0, 1, expBlsT3 + 1]).isEmpty &&
     (blsH4C.check () #[0, 1, fbls 2, fbls 3, expBlsT5]).isEmpty &&
     !(blsH4C.check () #[0, 1, fbls 2, fbls 3, expBlsT5 + 1]).isEmpty)

  -- Production Neptune Pasta known-answer vectors (native + compiled circuits).
  let pallasT3 := PoseidonParams.neptunePallasT3
  let pallasT5 := PoseidonParams.neptunePallasT5
  let vestaT3 := PoseidonParams.neptuneVestaT3
  let vestaT5 := PoseidonParams.neptuneVestaT5
  let expPalT3_01 : F :=
    ((0x2b7db7fdc2e46d2821dfcd49113949f195ee9daf6d747322af95319a9facd9b2 : Nat) : F)
  let expPalT3_42 : F :=
    ((0x1e8455ff06141c5cea32e824c00d08a9725c29b6aefa998440c8b503845556cd : Nat) : F)
  let expPalT5_03 : F :=
    ((0x2df964ad7070b0992448f0fe1a1e053e50e1a9c0abb2f8149106295dfe3f5c2d : Nat) : F)
  let expPalT5_17 : F :=
    ((0x826799178e0d418d6ad8f7bdedb9516a12bb6ab3e5f300dad6871a955d00823 : Nat) : F)
  let expVesT3_01 : FV :=
    ((0x3c06fe79d4d0c13874bba873163e9ad82e5d60d75b6737867a664cfef49cc6c9 : Nat) : FV)
  let expVesT3_42 : FV :=
    ((0x29d40aaff31e5b4bcd820f69cbf0064faf1214fd52ce717d94351b518a62176 : Nat) : FV)
  let expVesT5_03 : FV :=
    ((0x223ac5ce3692226e950043eeaca3994646ec68e2370b7b9e77b7c74d0ef02a43 : Nat) : FV)
  let expVesT5_17 : FV :=
    ((0x3330300de717f0b30b71f9ab9b917c981314f8ac3faaeba23b4249b1375ddc94 : Nat) : FV)
  expect "AUD-9 neptunePallasT3 known-answer digests match"
    (poseidonHash2 pallasT3 0 1 == expPalT3_01 &&
     poseidonHash2 pallasT3 (f 42) (f 99) == expPalT3_42)
  expect "AUD-9 neptunePallasT5 known-answer digests match"
    (poseidonHash4 pallasT5 0 1 (f 2) (f 3) == expPalT5_03 &&
     poseidonHash4 pallasT5 1 (f 17) (f 2) (f 200) == expPalT5_17)
  expect "AUD-9 neptuneVestaT3 known-answer digests match"
    (poseidonHash2 vestaT3 0 1 == expVesT3_01 &&
     poseidonHash2 vestaT3 (fv 42) (fv 99) == expVesT3_42)
  expect "AUD-9 neptuneVestaT5 known-answer digests match"
    (poseidonHash4 vestaT5 0 1 (fv 2) (fv 3) == expVesT5_03 &&
     poseidonHash4 vestaT5 1 (fv 17) (fv 2) (fv 200) == expVesT5_17)

  let palT3C ← compile! 3 (do
    let h ← poseidonHash2CompactGadget (H := Unit) pallasT3 (pubInput 0) (pubInput 1)
    assertEq h (pubInput 2) "pallas T3")
  let palT5C ← compile! 5 (do
    let h ← poseidonHash4CompactGadget (H := Unit) pallasT5
      (pubInput 0) (pubInput 1) (pubInput 2) (pubInput 3)
    assertEq h (pubInput 4) "pallas T5")
  let vesT3C ← compile! (G := FV) (H := Unit) 3 (do
    let h ← poseidonHash2CompactGadget vestaT3 (pubInput 0) (pubInput 1)
    assertEq h (pubInput 2) "vesta T3")
  let vesT5C ← compile! (G := FV) (H := Unit) 5 (do
    let h ← poseidonHash4CompactGadget vestaT5
      (pubInput 0) (pubInput 1) (pubInput 2) (pubInput 3)
    assertEq h (pubInput 4) "vesta T5")
  expect "AUD-9 neptunePallasT3/T5 & neptuneVestaT3/T5 compiled circuits match & have 0 warnings"
    (palT3C.blowupWarnings.isEmpty && palT5C.blowupWarnings.isEmpty &&
     vesT3C.blowupWarnings.isEmpty && vesT5C.blowupWarnings.isEmpty &&
     (palT3C.check () #[0, 1, expPalT3_01]).isEmpty &&
     (palT3C.check () #[f 42, f 99, expPalT3_42]).isEmpty &&
     !(palT3C.check () #[0, 1, expPalT3_01 + 1]).isEmpty &&
     (palT5C.check () #[0, 1, f 2, f 3, expPalT5_03]).isEmpty &&
     (palT5C.check () #[1, f 17, f 2, f 200, expPalT5_17]).isEmpty &&
     !(palT5C.check () #[0, 1, f 2, f 3, expPalT5_03 + 1]).isEmpty &&
     (vesT3C.check () #[0, 1, expVesT3_01]).isEmpty &&
     (vesT3C.check () #[fv 42, fv 99, expVesT3_42]).isEmpty &&
     !(vesT3C.check () #[0, 1, expVesT3_01 + 1]).isEmpty &&
     (vesT5C.check () #[0, 1, fv 2, fv 3, expVesT5_03]).isEmpty &&
     (vesT5C.check () #[1, fv 17, fv 2, fv 200, expVesT5_17]).isEmpty &&
     !(vesT5C.check () #[0, 1, fv 2, fv 3, expVesT5_03 + 1]).isEmpty)

  let p5_small := PoseidonParams.mkTestBenchParams (F := F) 5 .pow5 2 6
  let consC ← compile! 6 (do
    let p ← consPoseidon (H := Unit) p5_small (⟨pubInput 0, pubInput 1⟩, ⟨pubInput 2, pubInput 3⟩)
    assertPtrEq p ⟨pubInput 4, pubInput 5⟩ "cons result")
  let carV : Ptr F := ⟨f 2, f 17⟩
  let cdrV : Ptr F := ⟨f 3, f 200⟩
  let (cellV, store) := (∅ : PStore).consWith p5_small carV cdrV
  expect "consPoseidon: matches native consTag and poseidonHashPtrs"
    (consC.check () #[carV.tag, carV.hash, cdrV.tag, cdrV.hash, cellV.tag, cellV.hash]).isEmpty

  let unconsChkC ← compile! 6 (do
    let (a, d) ← unconsPoseidon p5_small ⟨pubInput 0, pubInput 1⟩
    assertPtrEq a ⟨pubInput 2, pubInput 3⟩ "car"
    assertPtrEq d ⟨pubInput 4, pubInput 5⟩ "cdr")
  expect "unconsPoseidon: valid cons cell accepted"
    (unconsChkC.check store
      #[cellV.tag, cellV.hash, carV.tag, carV.hash, cdrV.tag, cdrV.hash]).isEmpty
  expect "unconsPoseidon: wrong tag rejected even with valid hash in store"
    (!(unconsChkC.check store
      #[f 99, cellV.hash, carV.tag, carV.hash, cdrV.tag, cdrV.hash]).isEmpty)
  expect "unconsPoseidon: missing advice rejected"
    (!(unconsChkC.check (∅ : PStore)
      #[cellV.tag, cellV.hash, carV.tag, carV.hash, cdrV.tag, cdrV.hash]).isEmpty)

  -- Compacted cons / unconsPoseidonCompact (R4 refinement: same digest, fewer constraints).
  let unconsChkCmpC ← compile! 6 (do
    let (a, d) ← unconsPoseidonCompact p5_small ⟨pubInput 0, pubInput 1⟩
    assertPtrEq a ⟨pubInput 2, pubInput 3⟩ "car"
    assertPtrEq d ⟨pubInput 4, pubInput 5⟩ "cdr")
  expect "unconsPoseidonCompact: valid cons cell accepted"
    (unconsChkCmpC.check store
      #[cellV.tag, cellV.hash, carV.tag, carV.hash, cdrV.tag, cdrV.hash]).isEmpty
  expect "unconsPoseidonCompact: strictly fewer constraints than materialized"
    (unconsChkCmpC.shape.numConstraints < unconsChkC.shape.numConstraints)
  expect "unconsPoseidonCompact: wrong tag rejected"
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
  let testPat : DomainTag.IOPattern := [.absorb 5, .squeeze 3, .absorb 1, .squeeze 1]
  let st0N := Transcript.initPattern (F := F) (rate := 2) testPat 42
  let st1N := Transcript.absorbPoint hr2 p3_small st0N ptV
  let st2N := Transcript.absorbPtr hr2 p3_small st1N ptrV
  let (chalsN, st3N) := Transcript.squeezeFields hr2 p3_small 3 st2N
  let st4N := Transcript.absorbField hr2 p3_small st3N (f 777)
  let (finalChalN, st5N) := Transcript.squeezeField hr2 p3_small st4N

  let trC ← compile! 10 (scope "novaTranscript" do
    let pt : CurvePoint (Lin F) := ⟨pubInput 0, pubInput 1, pubInput 2⟩
    let ptr : Ptr (Lin F) := ⟨pubInput 3, pubInput 4⟩
    let extra : Lin F := pubInput 5
    let st0 ← Transcript.initPatternGadget (H := Unit) (F := F) (rate := 2) testPat 42
    let st1 ← Transcript.absorbPointGadget (H := Unit) hr2 p3_small st0 pt
    let st2 ← Transcript.absorbPtrGadget (H := Unit) hr2 p3_small st1 ptr
    let (chals, st3) ← Transcript.squeezeFieldsGadget (H := Unit) hr2 p3_small 3 st2
    let st4 ← Transcript.absorbFieldGadget (H := Unit) hr2 p3_small st3 extra
    let (finalChal, st5) ← Transcript.squeezeFieldGadget (H := Unit) hr2 p3_small st4
    Transcript.finishGadget st5
    assertEq chals[0] (pubInput 6) "challenge 0"
    assertEq chals[1] (pubInput 7) "challenge 1"
    assertEq chals[2] (pubInput 8) "challenge 2"
    assertEq finalChal (pubInput 9) "duplex final challenge")
  let trPub : Array F :=
    #[ptV.x, ptV.y, ptV.isInf, ptrV.tag, ptrV.hash, f 777,
      chalsN[0], chalsN[1], chalsN[2], finalChalN]
  expect "transcript: Nova absorbPoint + absorbPtr + multi-squeeze + duplex matches native & finishes"
    (Transcript.isFinished st5N && (trC.check () trPub).isEmpty)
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

  -- 8b. AUD-36: IOPattern count-bound validation (< 2^31) and in-circuit remaining-pattern guards.
  let maxOpCount : Nat := 2 ^ 31 - 1
  let overflowOpCount : Nat := 2 ^ 31
  expect "AUD-36 SpongeOp.valid & encode? enforce 0 < count < 2^31 boundary"
    (!(DomainTag.SpongeOp.absorb 0).valid &&
     !(DomainTag.SpongeOp.squeeze 0).valid &&
     (DomainTag.SpongeOp.absorb 1).valid &&
     (DomainTag.SpongeOp.absorb maxOpCount).valid &&
     !(DomainTag.SpongeOp.absorb overflowOpCount).valid &&
     (DomainTag.SpongeOp.squeeze maxOpCount).valid &&
     !(DomainTag.SpongeOp.squeeze overflowOpCount).valid &&
     (DomainTag.SpongeOp.absorb 0).encode?.isNone &&
     (DomainTag.SpongeOp.absorb overflowOpCount).encode?.isNone &&
     (DomainTag.SpongeOp.squeeze overflowOpCount).encode?.isNone &&
     (DomainTag.SpongeOp.absorb maxOpCount).encode?.isSome &&
     (DomainTag.SpongeOp.squeeze maxOpCount).encode?.isSome)

  expect "AUD-36 IOPattern.valid / ioPatternTag? / initPattern? reject empty, 0-count, >=2^31, coalesced overflow"
    (!DomainTag.IOPattern.valid [] &&
     !DomainTag.IOPattern.valid [.absorb 0, .squeeze 1] &&
     !DomainTag.IOPattern.valid [.absorb 1, .squeeze 0] &&
     !DomainTag.IOPattern.valid [.absorb overflowOpCount, .squeeze 1] &&
     !DomainTag.IOPattern.valid [.squeeze overflowOpCount] &&
     !DomainTag.IOPattern.valid [.absorb (2 ^ 30), .absorb (2 ^ 30), .squeeze 1] &&
     (DomainTag.ioPatternTag? [.absorb overflowOpCount, .squeeze 1] 0).isNone &&
     (Transcript.initPattern? (F := F) (rate := 2) [.absorb overflowOpCount, .squeeze 1] 0).isNone &&
     DomainTag.IOPattern.valid [.absorb maxOpCount, .squeeze 1] &&
     (DomainTag.ioPatternTag? [.absorb maxOpCount, .squeeze 1] 0).isSome &&
     (Transcript.initPattern? (F := F) (rate := 2) [.absorb maxOpCount, .squeeze 1] 0).isSome &&
     DomainTag.IOPattern.valid DomainTag.novaNIFSIOPattern &&
     DomainTag.IOPattern.valid (DomainTag.novaCycleNIFSIOPattern 14) &&
     DomainTag.IOPattern.valid (DomainTag.novaCycleNIFSIOPattern 30) &&
     DomainTag.IOPattern.valid (DomainTag.novaIVCStateIOPattern 17) &&
     DomainTag.IOPattern.valid (DomainTag.novaIVCStateIOPattern 30))

  let compileFails (numPub : Nat) (c : Circuit F Unit Unit) : Bool :=
    match c.compile numPub with
    | .error _ => true
    | .ok _ => false

  expect "AUD-36 initPatternGadget rejects count >= 2^31, coalesced 2^31, 0-count, and empty pattern"
    (compileFails 0 (do
        let _ ← Transcript.initPatternGadget (H := Unit) (F := F) (rate := 2)
          [.absorb overflowOpCount, .squeeze 1] 0
        pure ()) &&
     compileFails 0 (do
        let _ ← Transcript.initPatternGadget (H := Unit) (F := F) (rate := 2)
          [.squeeze overflowOpCount] 0
        pure ()) &&
     compileFails 0 (do
        let _ ← Transcript.initPatternGadget (H := Unit) (F := F) (rate := 2)
          [.absorb (2 ^ 30), .absorb (2 ^ 30), .squeeze 1] 0
        pure ()) &&
     compileFails 0 (do
        let _ ← Transcript.initPatternGadget (H := Unit) (F := F) (rate := 2) [] 0
        pure ()) &&
     compileFails 0 (do
        let _ ← Transcript.initPatternGadget (H := Unit) (F := F) (rate := 2)
          [.absorb 0, .squeeze 1] 0
        pure ()) &&
     !compileFails 0 (do
        let _ ← Transcript.initPatternGadget (H := Unit) (F := F) (rate := 2)
          [.absorb maxOpCount, .squeeze 1] 0
        pure ()))

  expect "AUD-36 Transcript guards reject mismatched absorb/squeeze sequences and unfinished patterns"
    (-- Absorbing more elements than declared ([.absorb 1, .squeeze 1], absorbing 2)
     compileFails 2 (do
        let st0 ← Transcript.initPatternGadget (H := Unit) (F := F) (rate := 2)
          [.absorb 1, .squeeze 1] 0
        let _ ← Transcript.absorbFieldsGadget hr2 p3_small st0 [pubInput 0, pubInput 1]
        pure ()) &&
     -- Squeezing before declared absorbs complete ([.absorb 2, .squeeze 1], absorbing 1 then squeezing)
     compileFails 1 (do
        let st0 ← Transcript.initPatternGadget (H := Unit) (F := F) (rate := 2)
          [.absorb 2, .squeeze 1] 0
        let st1 ← Transcript.absorbFieldGadget hr2 p3_small st0 (pubInput 0)
        let _ ← Transcript.squeezeFieldGadget hr2 p3_small st1
        pure ()) &&
     -- Squeezing more elements than declared ([.absorb 1, .squeeze 1], absorbing 1 then squeezing 2)
     compileFails 1 (do
        let st0 ← Transcript.initPatternGadget (H := Unit) (F := F) (rate := 2)
          [.absorb 1, .squeeze 1] 0
        let st1 ← Transcript.absorbFieldGadget hr2 p3_small st0 (pubInput 0)
        let _ ← Transcript.squeezeFieldsGadget hr2 p3_small 2 st1
        pure ()) &&
     -- Absorbing when pattern begins with squeeze ([.squeeze 1], absorbing 1)
     compileFails 1 (do
        let st0 ← Transcript.initPatternGadget (H := Unit) (F := F) (rate := 2) [.squeeze 1] 0
        let _ ← Transcript.absorbFieldGadget hr2 p3_small st0 (pubInput 0)
        pure ()) &&
     -- finishGadget rejects unconsumed operations ([.absorb 2, .squeeze 1], absorbing 2 without squeeze)
     compileFails 2 (do
        let st0 ← Transcript.initPatternGadget (H := Unit) (F := F) (rate := 2)
          [.absorb 2, .squeeze 1] 0
        let st1 ← Transcript.absorbFieldsGadget hr2 p3_small st0 [pubInput 0, pubInput 1]
        Transcript.finishGadget st1))

  -- Coalesced valid pattern ([.absorb 1, .absorb 1, .squeeze 1, .squeeze 1]) matches [.absorb 2, .squeeze 2].
  let coalPat : DomainTag.IOPattern := [.absorb 1, .absorb 1, .squeeze 1, .squeeze 1]
  let coalN0 := Transcript.initPattern (F := F) (rate := 2) coalPat 7
  let coalN1 := Transcript.absorbFields hr2 p3_small coalN0 [f 11, f 22]
  let (coalChalsN, coalN2) := Transcript.squeezeFields hr2 p3_small 2 coalN1
  let coalC ← compile! 4 (do
    let st0 ← Transcript.initPatternGadget (H := Unit) (F := F) (rate := 2) coalPat 7
    let st1 ← Transcript.absorbFieldsGadget hr2 p3_small st0 [pubInput 0, pubInput 1]
    let (chals, st2) ← Transcript.squeezeFieldsGadget hr2 p3_small 2 st1
    Transcript.finishGadget st2
    assertEq chals[0] (pubInput 2) "coalesced chal 0"
    assertEq chals[1] (pubInput 3) "coalesced chal 1")
  expect "AUD-36 coalesced pattern [.absorb 1, .absorb 1, .squeeze 1, .squeeze 1] matches native & finishes"
    (Transcript.isFinished coalN2 &&
     (coalC.check () #[f 11, f 22, coalChalsN[0], coalChalsN[1]]).isEmpty)

  failed.get

end Lurk.Tests.Poseidon
