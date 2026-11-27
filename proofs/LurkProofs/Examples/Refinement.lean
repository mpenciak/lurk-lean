module

public import LurkProofs.Tactics
public import LurkProofs.ReferenceField
public import LurkProofs.Compiler
public import LurkProofs.Gadgets.IsEqual
public import LurkProofs.Gadgets.Bits
public import LurkProofs.Gadgets.Poseidon

/-!
# Example: swapping one implementation of a spec for another

`isZeroNaive` tests for zero with three constraints where `isZero` uses two. Both implement
`isZeroSpec`. Because `isEqualWith` was proved against that spec alone, the equality test built on
either one implements `isEqualSpec` with no further proof. This is refinement in the first sense of
docs/decisions.md, D12: replace a gadget by a cheaper one and keep every theorem above it.
-/

@[expose] public section

namespace Lurk

variable {F H : Type} [FieldModel F]

/-- A zero test with a redundant constraint that the output is zero or one. Three constraints. -/
def isZeroNaive (x : Lin F) : Circuit F H (Lin F) := scope "isZeroNaive" do
  let inv ← alloc fun _ env => (x.eval env)⁻¹
  let b ← alloc fun _ env => if x.eval env = 0 then 1 else 0
  assertBool b
  enforce x inv (1 - b)
  enforce x b 0
  pure b

theorem isZeroNaive_implements : Implements (isZeroNaive (F := F) (H := H)) isZeroSpec where
  sound := by
    intro n env x _ hc
    simp [isZeroNaive, assertBool] at hc
    simp [isZeroSpec, isZeroNaive, assertBool]
    obtain ⟨_, h1, h2⟩ := hc
    by_cases hx : x.eval env = 0
    · rw [hx, zero_mul] at h1
      simp only [hx, ↓reduceIte]
      linear_combination h1
    · simp only [hx, ↓reduceIte]
      exact h2.resolve_left hx
  complete := by
    intro n h env x _ _ hh
    simp [isZeroNaive, assertBool] at hh ⊢
    obtain ⟨hinv, hb⟩ := hh
    rw [hinv, hb]
    by_cases hx : x.eval env = 0 <;> simp [hx]

/-- The equality test built on the two-constraint zero test. `isEqual x y` is by definition
`isEqualWith isZero (x, y)`. -/
theorem isEqual_implements :
    Implements (isEqualWith (isZero (F := F) (H := H))) isEqualSpec :=
  isEqualWith_implements isZero_implements

/-- The equality test built on the three-constraint zero test satisfies the same spec, by the same
theorem. -/
theorem isEqualNaive_implements :
    Implements (isEqualWith (isZeroNaive (F := F) (H := H))) isEqualSpec :=
  isEqualWith_implements isZeroNaive_implements

/-! ## Single-pass 4-mode `Std.WP` + `vcgen` + `SymM` + `grind` verification (§3, §5.1)

The proofs below demonstrate `cwp_to_relocVerified`, `vcgen` / `circuit_verify`, `lurk_sym_simp`,
`sym_lift_lets`, `RelocVerified.spec`, and `LawfulShape` / `selectShape` / `assertShapeEq`
discharging all four `CMode` branches (`.sound`, `.complete`, `.causal false`, `.causal true`)
in a single pass with zero `maxHeartbeats` overrides and only standard Lean axioms. -/

section SinglePassDemo

set_option experimental.vcgen true
open scoped Std.WP

/-- Single-pass 4-mode `RelocVerified` proof for `isZeroNaive` via `cwp_to_relocVerified`,
`vcgen`, `lurk_sym_simp`, and `grind`. -/
theorem isZeroNaive_relocVerified :
    (isZeroSpec (F := F) (H := H)).RelocVerified isZeroNaive := by
  apply cwp_to_relocVerified
  intro x
  unfold isZeroNaive isZeroSpec
  circuit_verify

/-- Compositional single-pass 4-mode proof of `isEqualWith`: lifts any `isZeroSpec.RelocVerified`
child gadget via `RelocVerified.spec` directly inside `vcgen`. -/
theorem isEqualWith_relocVerified {z : Lin F → Circuit F H (Lin F)}
    (hz : (isZeroSpec (F := F) (H := H)).RelocVerified z) :
    (isEqualSpec (F := F) (H := H)).RelocVerified (isEqualWith z) := by
  have hspec := hz.spec
  apply cwp_to_relocVerified
  intro ab
  unfold isZeroSpec at hspec
  unfold isEqualWith isEqualSpec
  circuit_verify [hspec]

/-- Refinement instantiation: `isEqualWith isZeroNaive` inherits full 4-mode `RelocVerified`
(soundness, completeness, causality, and relocation safety) with zero extra proof. -/
theorem isEqualNaive_relocVerified :
    (isEqualSpec (F := F) (H := H)).RelocVerified (isEqualWith (isZeroNaive (F := F) (H := H))) :=
  isEqualWith_relocVerified isZeroNaive_relocVerified

/-- Projection from `RelocVerified` to standard 3-mode `Spec.Verified`. -/
theorem isEqualNaive_verified :
    (isEqualSpec (F := F) (H := H)).Verified (isEqualWith (isZeroNaive (F := F) (H := H))) :=
  isEqualNaive_relocVerified.verified

/-- Example structured-shape gadget exercising `guard`, `selectShape`, `assertShapeEq`, `mul`,
and `LawfulShape` over `Ptr`. -/
def ptrMuxChecked (c : Lin F) (a b : Ptr (Lin F)) : Circuit F H (Ptr (Lin F)) := do
  guard true "mux guard"
  let out₁ ← selectShape c a b
  let out₂ ← selectShape c a b
  assertShapeEq out₁ out₂ "mux determinism"
  let _ ← mul c out₁.tag
  pure out₁

/-- Specification for `ptrMuxChecked`. -/
def ptrMuxCheckedSpec : Spec F H (Both Single (Both Ptr Ptr)) Ptr where
  pre cab := cab.1 = 0 ∨ cab.1 = 1
  post cab out := out = if cab.1 = 1 then cab.2.1 else cab.2.2

/-- Single-pass 4-mode `RelocVerified` proof for `ptrMuxChecked` exercising `LawfulShape`,
`guard_spec`, `selectShape_spec`, `assertShapeEq_spec`, `mul_spec`, and `sym_lift_lets`. -/
theorem ptrMuxChecked_relocVerified :
    (ptrMuxCheckedSpec (F := F) (H := H)).RelocVerified
      (fun cab => ptrMuxChecked cab.1 cab.2.1 cab.2.2) := by
  apply cwp_to_relocVerified
  intro cab
  unfold ptrMuxChecked ptrMuxCheckedSpec
  sym_lift_lets
  circuit_verify

end SinglePassDemo

/-! ## End-to-end compiled `R1CS.isSat` theorems on runtime `Fp p` -/

section EndToEndFp

variable {p : Nat} [Fact (Nat.Prime p)] [Fact (2 < p)] {H : Type}

/-- End-to-end compiled **Soundness** of `isEqual` on the runtime reference field `Fp p`:
any witness `aux` and public inputs `pub` of size 2 satisfying the compiled R1CS shape force the
output wire to evaluate to `1` if `pub[0] = pub[1]` and `0` otherwise. -/
theorem isEqual_fp_endToEnd_sound (c : Compiled (Fp p) H)
    (hcomp : (isEqual (F := Fp p) (H := H) (pubInput 0) (pubInput 1)).compile 2 = .ok c)
    (aux pub : Array (Fp p)) (haux : aux.size = c.shape.numAux) (hpub : pub.size = 2)
    (hsat : c.shape.isSat (R1CS.assemble aux pub) = true) :
    ((isEqual (F := Fp p) (H := H) (pubInput 0) (pubInput 1)).output 0).eval
        (Env.ofArrays pub aux) =
      if pub.getD 0 0 = pub.getD 1 0 then 1 else 0 := by
  have hpost := Circuit.compile_sound_isSat
    (main := fun xy : Pair (Lin (Fp p)) => isEqual xy.1 xy.2)
    (S := isEqualSpec (F := Fp p) (H := H))
    (isEqualWith_sound (isZero_sound (F := Fp p) (H := H)))
    (x := (pubInput 0, pubInput 1)) hcomp haux hpub trivial hsat
  simpa [isEqualSpec, pubInput, Env.ofArrays] using hpost

/-- End-to-end compiled **Completeness** of `isEqual` on the runtime reference field `Fp p`:
running the executable witness generator `c.witgen h pub` on any 2 public inputs always satisfies
every R1CS row (`c.isSat h pub = true`). -/
theorem isEqual_fp_endToEnd_complete (c : Compiled (Fp p) H)
    (hcomp : (isEqual (F := Fp p) (H := H) (pubInput 0) (pubInput 1)).compile 2 = .ok c)
    (h : H) (pub : Array (Fp p)) (hpub : pub.size = 2) :
    c.isSat h pub = true := by
  have hcausal : OpsCausal 0 ((isEqual (F := Fp p) (H := H) (pubInput 0) (pubInput 1)).ops 0) :=
    (isEqual_causal (F := Fp p) (H := H) 0 (pubInput 0, pubInput 1) ⟨trivial, trivial⟩).1
  exact Circuit.compile_complete_isSat
    (main := fun xy : Pair (Lin (Fp p)) => isEqual xy.1 xy.2)
    (S := isEqualSpec (F := Fp p) (H := H))
    (isEqualWith_complete (isZero_complete (F := Fp p) (H := H)))
    (x := (pubInput 0, pubInput 1)) hcomp hcausal hpub trivial trivial

/-- End-to-end compiled **Soundness** of `toBitsStrict k p` on runtime `Fp p`:
any satisfying R1CS assignment forces the `k` output wires to be the unique canonical binary
representation of `(pub.getD 0 0).val`. -/
theorem toBitsStrict_fp_endToEnd_sound (k : Nat) (hpk : p ≤ 2 ^ k) (c : Compiled (Fp p) H)
    (hcomp : (toBitsStrict (F := Fp p) (H := H) k p (pubInput 0)).compile 1 = .ok c)
    (aux pub : Array (Fp p)) (haux : aux.size = c.shape.numAux) (hpub : pub.size = 1)
    (hsat : c.shape.isSat (R1CS.assemble aux pub) = true) :
    let bits := evalShape (In := Vec k) (Env.ofArrays pub aux)
      ((toBitsStrict (F := Fp p) (H := H) k p (pubInput 0)).output 0)
    (∀ (i : Fin k), bits[i] = if (pub.getD 0 0).val.testBit i then 1 else 0) ∧
      bitsToNat bits = (pub.getD 0 0).val := by
  have himp := toBitsStrict_implements_modulus (F := Fp p) (H := H) k hpk
  have hpost := Circuit.compile_sound_isSat himp.sound (x := pubInput 0) hcomp haux hpub
    trivial hsat
  simp only [toBitsStrictModulusSpec, pubInput, evalShape_single,
    Lin.eval_var, Env.get_pub, Env.ofArrays] at hpost
  exact ⟨hpost.2.2.2, hpost.2.2.1⟩

/-- End-to-end compiled **Completeness** of `toBitsStrict k p` on runtime `Fp p` (when `p ≤ 2 ^ k`,
e.g. `k = 255` for Pasta `p` and `q`): executable `Compiled.witgen` unconditionally satisfies every
compiled R1CS row for every field element `pub[0]`. -/
theorem toBitsStrict_fp_endToEnd_complete (k : Nat) (hpk : p ≤ 2 ^ k) (c : Compiled (Fp p) H)
    (hcomp : (toBitsStrict (F := Fp p) (H := H) k p (pubInput 0)).compile 1 = .ok c)
    (h : H) (pub : Array (Fp p)) (hpub : pub.size = 1) :
    c.isSat h pub = true := by
  have himp := toBitsStrict_implements_modulus (F := Fp p) (H := H) k hpk
  have hcausal : OpsCausal 0 ((toBitsStrict (F := Fp p) (H := H) k p (pubInput 0)).ops 0) :=
    (toBitsStrict_causal (F := Fp p) (H := H) k p 0 (pubInput 0) trivial).1
  exact Circuit.compile_complete_isSat himp.complete (x := pubInput 0) hcomp hcausal hpub
    trivial trivial

/-- End-to-end compiled **Soundness** of `poseidonHash2Gadget` on runtime `Fp p`:
any satisfying R1CS assignment forces the compiled Poseidon output wire to equal the native
`poseidonHash2 params (pub.getD 0 0) (pub.getD 1 0)`. -/
theorem poseidonHash2_fp_endToEnd_sound (params : PoseidonParams (Fp p) 3)
    (materializePeriod : Nat) (c : Compiled (Fp p) H)
    (hcomp : (poseidonHash2Gadget (F := Fp p) (H := H) params
        (pubInput 0) (pubInput 1) materializePeriod).compile 2 = .ok c)
    (aux pub : Array (Fp p)) (haux : aux.size = c.shape.numAux) (hpub : pub.size = 2)
    (hsat : c.shape.isSat (R1CS.assemble aux pub) = true) :
    ((poseidonHash2Gadget (F := Fp p) (H := H) params
        (pubInput 0) (pubInput 1) materializePeriod).output 0).eval (Env.ofArrays pub aux) =
      poseidonHash2 params (pub.getD 0 0) (pub.getD 1 0) := by
  have himp := poseidonHash2Gadget_implements (F := Fp p) (H := H) params materializePeriod
  have hpost := Circuit.compile_sound_isSat himp.sound (x := (pubInput 0, pubInput 1))
    hcomp haux hpub trivial hsat
  simpa [poseidonHash2Spec, hash2Spec, pubInput, Env.ofArrays] using hpost

/-- End-to-end compiled **Completeness** of `poseidonHash2Gadget` on runtime `Fp p`:
running executable `Compiled.witgen` on any two public inputs always satisfies every R1CS row of
the full compiled Poseidon hash circuit (`c.isSat h pub = true`). -/
theorem poseidonHash2_fp_endToEnd_complete (params : PoseidonParams (Fp p) 3)
    (materializePeriod : Nat) (c : Compiled (Fp p) H)
    (hcomp : (poseidonHash2Gadget (F := Fp p) (H := H) params
        (pubInput 0) (pubInput 1) materializePeriod).compile 2 = .ok c)
    (h : H) (pub : Array (Fp p)) (hpub : pub.size = 2) :
    c.isSat h pub = true := by
  have himp := poseidonHash2Gadget_implements (F := Fp p) (H := H) params materializePeriod
  have hcausal : OpsCausal 0 ((poseidonHash2Gadget (F := Fp p) (H := H) params
      (pubInput 0) (pubInput 1) materializePeriod).ops 0) :=
    (poseidonHash2Gadget_causal (F := Fp p) (H := H) params materializePeriod 0
      (pubInput 0, pubInput 1) ⟨trivial, trivial⟩).1
  exact Circuit.compile_complete_isSat himp.complete (x := (pubInput 0, pubInput 1))
    hcomp hcausal hpub trivial trivial

end EndToEndFp

end Lurk
