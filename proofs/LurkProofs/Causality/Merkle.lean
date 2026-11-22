module

public import LurkProofs.Causality.Helpers
public import LurkProofs.Causality.Basic
public import LurkProofs.Causality.Bool
public import LurkProofs.Causality.Bits
public import LurkProofs.Causality.Poseidon
public import LurkProofs.Gadgets.Merkle

/-!
# Witness causality and `Verified` bundles for Merkle gadgets (`Lurk/Gadgets/Merkle.lean`)

Proves `GadgetCausal` and `Verified` / `AssertSpec.Verified` for:
- `merkleStepWith` (`_causal`)
- `merkleRootWith`, `assertMerkleVerifyWith`, `assertMerkleVerifyCheckedWith`
- Concrete Poseidon specializations (materialized and `Lin.compact`):
  `merkleRootPoseidon`, `assertMerkleVerifyPoseidon`, `assertMerkleVerifyCheckedPoseidon`,
  `merkleRootPoseidonCompact`, `assertMerkleVerifyPoseidonCompact`,
  `assertMerkleVerifyCheckedPoseidonCompact`.
-/

@[expose] public section

namespace Lurk

/-! ## Causality (`GadgetCausal`) -/

section Causality

variable {F H : Type} [PrimeField F]

theorem merkleStepWith_causal_wires {hash2' : Lin F × Lin F → Circuit F H (Lin F)}
    (hh2 : GadgetCausal (In := Pair) (Out := Single) hash2')
    (n : Nat) (cur sib isRight : Lin F)
    (hcur : cur.auxBelow n) (hsib : sib.auxBelow n) (hisRight : isRight.auxBelow n) :
    OpsCausal n ((merkleStepWith hash2' cur sib isRight).ops n) ∧
      ((merkleStepWith hash2' cur sib isRight).output n).auxBelow
        (n + (merkleStepWith hash2' cur sib isRight).size n) := by
  simp only [merkleStepWith, opsCausal_scope, output_scope, size_scope]
  have hswap := condSwap_causal (F := F) (H := H) n (isRight, cur, sib) ⟨hisRight, hcur, hsib⟩
  refine causal_bind (P := fun m (lr : Lin F × Lin F) => lr.1.auxBelow m ∧ lr.2.auxBelow m)
    (Q := fun m (w : Lin F) => w.auxBelow m) hswap fun m lr _ hlr => ?_
  exact hh2 m lr hlr

theorem merkleStepWith_causal {hash2' : Lin F × Lin F → Circuit F H (Lin F)}
    (hh2 : GadgetCausal (In := Pair) (Out := Single) hash2') :
    GadgetCausal (In := Triple Single Single Single) (Out := Single)
      (fun x => merkleStepWith hash2' x.1 x.2.1 x.2.2) := by
  intro n x hx
  simp only [allWires_both, allWires_single] at hx
  exact merkleStepWith_causal_wires hh2 n x.1 x.2.1 x.2.2 hx.1 hx.2.1 hx.2.2

theorem merkleRootWith_causal {hash2' : Lin F × Lin F → Circuit F H (Lin F)}
    (hh2 : GadgetCausal (In := Pair) (Out := Single) hash2') (d : Nat) :
    GadgetCausal (In := MerkleInput d) (Out := Single) (merkleRootWith (d := d) hash2') := by
  intro n m hm
  simp only [merkleRootWith, allWires_merkleInput, allWires_single, opsCausal_scope,
    output_scope, size_scope] at hm ⊢
  let pairs : Vector (Lin F × Lin F) d :=
    Vector.ofFn fun i : Fin d => (m.siblings[i], m.isRight[i])
  refine opsCausal_foldVec n pairs m.leaf
    (fun cur sibBit => merkleStepWith hash2' cur sibBit.1 sibBit.2)
    (fun mm (acc : Lin F) => acc.auxBelow mm) hm.1 fun i hi mm acc hnm hacc => ?_
  simpa [pairs] using merkleStepWith_causal_wires hh2 mm acc m.siblings[i] m.isRight[i]
    hacc (hm.2.1 i hi |>.mono hnm) (hm.2.2 i hi |>.mono hnm)

theorem assertMerkleVerifyWith_causal {hash2' : Lin F × Lin F → Circuit F H (Lin F)}
    (hh2 : GadgetCausal (In := Pair) (Out := Single) hash2') (d : Nat) :
    GadgetCausal (In := MerkleVerifyInput d) (Out := UnitShape)
      (assertMerkleVerifyWith (d := d) hash2') := by
  intro n m hm
  simp only [assertMerkleVerifyWith, allWires_merkleVerifyInput, allWires_const,
    opsCausal_scope, output_scope, size_scope] at hm ⊢
  have hroot := merkleRootWith_causal hh2 d n m.path hm.1
  refine ⟨?_, trivial⟩
  refine (causal_bind_lin (Q := fun _ (_ : Unit) => True) hroot fun m1 computed _ _ => ?_).1
  exact ⟨by simp [assertEq], trivial⟩

theorem assertMerkleVerifyCheckedWith_causal {hash2' : Lin F × Lin F → Circuit F H (Lin F)}
    (hh2 : GadgetCausal (In := Pair) (Out := Single) hash2') (d : Nat) :
    GadgetCausal (In := MerkleVerifyInput d) (Out := UnitShape)
      (assertMerkleVerifyCheckedWith (d := d) hash2') := by
  intro n m hm
  simp only [assertMerkleVerifyCheckedWith, allWires_merkleVerifyInput, allWires_const,
    opsCausal_scope, output_scope, size_scope] at hm ⊢
  have hbool := assertVecBool_causal (F := F) (H := H) d n m.path.isRight hm.1.2.2
  refine ⟨?_, trivial⟩
  refine (causal_seq (Q := fun _ (_ : Unit) => True) hbool.1 fun m1 hnm1 => ?_).1
  have hm1 : AllWires.all (T := MerkleVerifyInput d) (Lin.auxBelow m1) m :=
    ⟨⟨hm.1.1.mono hnm1, fun i hi => (hm.1.2.1 i hi).mono hnm1,
      fun i hi => (hm.1.2.2 i hi).mono hnm1⟩, hm.2.mono hnm1⟩
  exact ⟨(assertMerkleVerifyWith_causal hh2 d m1 m hm1).1, trivial⟩

theorem merkleRootPoseidon_causal {d : Nat} (params : PoseidonParams F 3)
    (materializePeriod : Nat := 1) :
    GadgetCausal (F := F) (H := H) (In := MerkleInput d) (Out := Single)
      (fun m => merkleRootPoseidon params m materializePeriod) :=
  merkleRootWith_causal (poseidonHash2Gadget_causal params materializePeriod) d

theorem assertMerkleVerifyPoseidon_causal {d : Nat} (params : PoseidonParams F 3)
    (materializePeriod : Nat := 1) :
    GadgetCausal (F := F) (H := H) (In := MerkleVerifyInput d) (Out := UnitShape)
      (fun m => assertMerkleVerifyPoseidon params m materializePeriod) :=
  assertMerkleVerifyWith_causal (poseidonHash2Gadget_causal params materializePeriod) d

theorem assertMerkleVerifyCheckedPoseidon_causal {d : Nat} (params : PoseidonParams F 3)
    (materializePeriod : Nat := 1) :
    GadgetCausal (F := F) (H := H) (In := MerkleVerifyInput d) (Out := UnitShape)
      (fun m => assertMerkleVerifyCheckedPoseidon params m materializePeriod) :=
  assertMerkleVerifyCheckedWith_causal (poseidonHash2Gadget_causal params materializePeriod) d

theorem merkleRootPoseidonCompact_causal {d : Nat} (params : PoseidonParams F 3) :
    GadgetCausal (F := F) (H := H) (In := MerkleInput d) (Out := Single)
      (fun m => merkleRootPoseidonCompact params m) :=
  merkleRootWith_causal (poseidonHash2CompactGadget_causal params) d

theorem assertMerkleVerifyPoseidonCompact_causal {d : Nat} (params : PoseidonParams F 3) :
    GadgetCausal (F := F) (H := H) (In := MerkleVerifyInput d) (Out := UnitShape)
      (fun m => assertMerkleVerifyPoseidonCompact params m) :=
  assertMerkleVerifyWith_causal (poseidonHash2CompactGadget_causal params) d

theorem assertMerkleVerifyCheckedPoseidonCompact_causal {d : Nat} (params : PoseidonParams F 3) :
    GadgetCausal (F := F) (H := H) (In := MerkleVerifyInput d) (Out := UnitShape)
      (fun m => assertMerkleVerifyCheckedPoseidonCompact params m) :=
  assertMerkleVerifyCheckedWith_causal (poseidonHash2CompactGadget_causal params) d

end Causality

/-! ## Bundled verification (`Verified` / `AssertSpec.Verified`) -/

section Verified

variable {F H : Type} [FieldModel F]

theorem merkleRootWith_verified {hash2 : F → F → F}
    {hash2' : Lin F × Lin F → Circuit F H (Lin F)}
    (hh2 : (hash2Spec (H := H) hash2).Verified hash2') (d : Nat) :
    (merkleRootSpec (H := H) hash2 d).Verified (merkleRootWith (d := d) hash2') :=
  ⟨merkleRootWith_implements hh2.implements d, merkleRootWith_causal hh2.causal d⟩

theorem assertMerkleVerifyWith_verified {hash2 : F → F → F}
    {hash2' : Lin F × Lin F → Circuit F H (Lin F)}
    (hh2 : (hash2Spec (H := H) hash2).Verified hash2') (d : Nat) :
    (assertMerkleVerifySpec (H := H) hash2 d).Verified
      (assertMerkleVerifyWith (d := d) hash2') :=
  ⟨assertMerkleVerifyWith_implements hh2.implements d,
   assertMerkleVerifyWith_causal hh2.causal d⟩

theorem assertMerkleVerifyCheckedWith_verified {hash2 : F → F → F}
    {hash2' : Lin F × Lin F → Circuit F H (Lin F)}
    (hh2 : (hash2Spec (H := H) hash2).Verified hash2') (d : Nat) :
    (assertMerkleVerifyCheckedSpec (H := H) hash2 d).Verified
      (assertMerkleVerifyCheckedWith (d := d) hash2') :=
  ⟨assertMerkleVerifyCheckedWith_implements hh2.implements d,
   assertMerkleVerifyCheckedWith_causal hh2.causal d⟩

theorem merkleRootPoseidon_verified {d : Nat} (params : PoseidonParams F 3)
    (materializePeriod : Nat := 1) :
    (merkleRootSpec (H := H) (poseidonHash2 params) d).Verified
      (fun m => merkleRootPoseidon params m materializePeriod) :=
  ⟨merkleRootPoseidon_implements params materializePeriod,
   merkleRootPoseidon_causal params materializePeriod⟩

theorem assertMerkleVerifyPoseidon_verified {d : Nat} (params : PoseidonParams F 3)
    (materializePeriod : Nat := 1) :
    (assertMerkleVerifySpec (H := H) (poseidonHash2 params) d).Verified
      (fun m => assertMerkleVerifyPoseidon params m materializePeriod) :=
  ⟨assertMerkleVerifyPoseidon_implements params materializePeriod,
   assertMerkleVerifyPoseidon_causal params materializePeriod⟩

theorem assertMerkleVerifyCheckedPoseidon_verified {d : Nat} (params : PoseidonParams F 3)
    (materializePeriod : Nat := 1) :
    (assertMerkleVerifyCheckedSpec (H := H) (poseidonHash2 params) d).Verified
      (fun m => assertMerkleVerifyCheckedPoseidon params m materializePeriod) :=
  ⟨assertMerkleVerifyCheckedPoseidon_implements params materializePeriod,
   assertMerkleVerifyCheckedPoseidon_causal params materializePeriod⟩

theorem merkleRootPoseidonCompact_verified {d : Nat} (params : PoseidonParams F 3) :
    (merkleRootSpec (H := H) (poseidonHash2 params) d).Verified
      (fun m => merkleRootPoseidonCompact params m) :=
  ⟨merkleRootPoseidonCompact_implements params, merkleRootPoseidonCompact_causal params⟩

theorem assertMerkleVerifyPoseidonCompact_verified {d : Nat} (params : PoseidonParams F 3) :
    (assertMerkleVerifySpec (H := H) (poseidonHash2 params) d).Verified
      (fun m => assertMerkleVerifyPoseidonCompact params m) :=
  ⟨assertMerkleVerifyPoseidonCompact_implements params,
   assertMerkleVerifyPoseidonCompact_causal params⟩

theorem assertMerkleVerifyCheckedPoseidonCompact_verified {d : Nat} (params : PoseidonParams F 3) :
    (assertMerkleVerifyCheckedSpec (H := H) (poseidonHash2 params) d).Verified
      (fun m => assertMerkleVerifyCheckedPoseidonCompact params m) :=
  ⟨assertMerkleVerifyCheckedPoseidonCompact_implements params,
   assertMerkleVerifyCheckedPoseidonCompact_causal params⟩

end Verified

end Lurk
