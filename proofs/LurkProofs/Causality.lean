module

public import LurkProofs.ReferenceField
public import LurkProofs.Witness
public import LurkProofs.Compiler
public import LurkProofs.Causality.Helpers
public import LurkProofs.Causality.Basic
public import LurkProofs.Causality.Bool
public import LurkProofs.Causality.Bits
public import LurkProofs.Causality.Mux
public import LurkProofs.Causality.Cons
public import LurkProofs.Causality.Curve
public import LurkProofs.Causality.Transcript
public import LurkProofs.Causality.Poseidon
public import LurkProofs.Causality.Merkle
public import LurkProofs.Causality.NonNative
public import LurkProofs.Causality.NovaFold
public import LurkProofs.Causality.NovaAugmented
public import LurkProofs.Causality.VMGadgets

/-!
# Thin Compatibility Re-Export for `LurkProofs.Causality.*` and Core `Fp p` R1CS Examples

Re-exports the compatibility causality modules (`Causality.{Helpers,Basic,Bool,Bits,Mux,Cons,Curve,
Transcript,Poseidon,Merkle,NonNative,NovaFold,NovaAugmented,VMGadgets}`) and holds the core
end-to-end `Fp p` R1CS verification examples. All core gadget causality proofs now live as
single-pass `RelocVerified` theorems in `LurkProofs.Gadgets.*`.
-/

@[expose] public section

namespace Lurk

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
