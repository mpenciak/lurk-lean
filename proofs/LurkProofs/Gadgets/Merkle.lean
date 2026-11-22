module

public import LurkProofs.Tactics
public import LurkProofs.Gadgets.Basic
public import LurkProofs.Gadgets.Bool
public import LurkProofs.Gadgets.Bits
public import LurkProofs.Gadgets.Poseidon
public import Lurk.Gadgets.Merkle

/-!
# Verification of compositional Merkle inclusion gadgets

Verifies `merkleRootWith`, `assertMerkleVerifyWith`, and `assertMerkleVerifyCheckedWith` from
`Lurk/Gadgets/Merkle.lean` compositionally over ANY 2-to-1 hash gadget `hash2'` implementing
`hash2Spec hash2` (docs/decisions.md, D12), and derives 1-line corollaries for both materialized
`poseidonHash2Gadget` and zero-extra-constraint `poseidonHash2CompactGadget` (R4 refinement).
-/

@[expose] public section

namespace Lurk

attribute [lurk_circuit] evalShape_merkleInput evalShape_merkleVerifyInput

variable {F H : Type} [FieldModel F]

/-- Specification of a 2-to-1 hash gadget computing `hash2 : F → F → F`. -/
def hash2Spec (hash2 : F → F → F) : Spec F H Pair Single where
  post xy out := out = hash2 xy.1 xy.2

/-! ## Step & loop lemmas -/

private theorem vector_map_getD_merkle {α β : Type} {d : Nat} (f : α → β) (v : Vector α d)
    (i : Nat) (hi : i < d) (d₁ : α) (d₂ : β) : (v.map f).getD i d₂ = f (v.getD i d₁) := by
  simp [Vector.getD, hi]

theorem merkleStepWith_sound {hash2 : F → F → F}
    {hash2' : Lin F × Lin F → Circuit F H (Lin F)}
    (hh2 : (hash2Spec (H := H) hash2).Sound hash2')
    (n : Nat) (env : Env F) (cur sib isRight : Lin F)
    (hbool : IsBool (isRight.eval env))
    (hc : ConstraintsHold env ((merkleStepWith hash2' cur sib isRight).ops n)) :
    ((merkleStepWith hash2' cur sib isRight).output n).eval env =
      merkleStep hash2 (cur.eval env) (sib.eval env) (isRight.eval env) := by
  circuit_simp [merkleStepWith] at hc ⊢
  rcases hc with ⟨hc_swap, hc_hash⟩
  have hswap := condSwap_sound (H := H) n env (isRight, cur, sib) hbool hc_swap
  simp only [condSwapSpec, evalShape_both, evalShape_single] at hswap
  have hhash := hh2 _ env ((condSwap (H := H) isRight cur sib).output n) trivial hc_hash
  simp only [hash2Spec, evalShape_single] at hhash
  rw [hhash]
  have hpair : evalShape (In := Pair) env ((condSwap (H := H) isRight cur sib).output n) =
      if isRight.eval env = 1 then (sib.eval env, cur.eval env) else (cur.eval env, sib.eval env) :=
    hswap
  rw [hpair]
  simp only [merkleStep]
  split_ifs <;> rfl

theorem merkleStepWith_complete {hash2 : F → F → F}
    {hash2' : Lin F × Lin F → Circuit F H (Lin F)}
    (hh2 : (hash2Spec (H := H) hash2).Complete hash2')
    (n : Nat) (h : H) (env : Env F) (cur sib isRight : Lin F)
    (hbool : IsBool (isRight.eval env))
    (hh : Honest h env n ((merkleStepWith hash2' cur sib isRight).ops n)) :
    ConstraintsHold env ((merkleStepWith hash2' cur sib isRight).ops n) := by
  circuit_simp [merkleStepWith] at hh ⊢
  rcases hh with ⟨hh_swap, hh_hash⟩
  exact ⟨condSwap_complete (H := H) n h env (isRight, cur, sib) hbool trivial hh_swap,
    hh2 _ h env ((condSwap (H := H) isRight cur sib).output n) trivial trivial hh_hash⟩

private theorem merkleRootLoopWith_sound {hash2 : F → F → F}
    {hash2' : Lin F × Lin F → Circuit F H (Lin F)}
    (hh2 : (hash2Spec (H := H) hash2).Sound hash2')
    {d : Nat} (siblings isRight : Vector (Lin F) d) (leaf : Lin F) (env : Env F) :
    ∀ m, m ≤ d → ∀ n,
      (∀ i, i < m → IsBool ((isRight.getD i 0).eval env)) →
      ConstraintsHold env ((merkleRootLoopWith hash2' siblings isRight leaf m).ops n) →
      ((merkleRootLoopWith hash2' siblings isRight leaf m).output n).eval env =
        merkleRootPrefix hash2 (siblings.map (Lin.eval env)) (isRight.map (Lin.eval env))
          (leaf.eval env) m
  | 0, _, _, _, _ => by simp [merkleRootLoopWith, merkleRootPrefix]
  | m + 1, hm, n, hbool, hc => by
    have hm_le : m ≤ d := Nat.le_of_succ_le hm
    circuit_simp [merkleRootLoopWith] at hc ⊢
    rcases hc with ⟨hc_prev, hc_step⟩
    have ih := merkleRootLoopWith_sound hh2 siblings isRight leaf env m hm_le n
      (fun i hi => hbool i (Nat.lt_succ_of_lt hi)) hc_prev
    have hstep := merkleStepWith_sound hh2 _ env
      ((merkleRootLoopWith hash2' siblings isRight leaf m).output n)
      (siblings.getD m 0) (isRight.getD m 0) (hbool m (Nat.lt_succ_self m)) hc_step
    rw [hstep, ih]
    simp only [merkleRootPrefix]
    rw [vector_map_getD_merkle (Lin.eval env) siblings m hm 0 0,
      vector_map_getD_merkle (Lin.eval env) isRight m hm 0 0]

private theorem merkleRootLoopWith_complete {hash2 : F → F → F}
    {hash2' : Lin F × Lin F → Circuit F H (Lin F)}
    (hh2 : (hash2Spec (H := H) hash2).Complete hash2')
    {d : Nat} (siblings isRight : Vector (Lin F) d) (leaf : Lin F) (h : H) (env : Env F) :
    ∀ m, m ≤ d → ∀ n,
      (∀ i, i < m → IsBool ((isRight.getD i 0).eval env)) →
      Honest h env n ((merkleRootLoopWith hash2' siblings isRight leaf m).ops n) →
      ConstraintsHold env ((merkleRootLoopWith hash2' siblings isRight leaf m).ops n)
  | 0, _, _, _, _ => by simp [merkleRootLoopWith]
  | m + 1, hm, n, hbool, hh => by
    have hm_le : m ≤ d := Nat.le_of_succ_le hm
    circuit_simp [merkleRootLoopWith] at hh ⊢
    rcases hh with ⟨hh_prev, hh_step⟩
    exact ⟨merkleRootLoopWith_complete hh2 siblings isRight leaf h env m hm_le n
        (fun i hi => hbool i (Nat.lt_succ_of_lt hi)) hh_prev,
      merkleStepWith_complete hh2 _ h env
        ((merkleRootLoopWith hash2' siblings isRight leaf m).output n)
        (siblings.getD m 0) (isRight.getD m 0) (hbool m (Nat.lt_succ_self m)) hh_step⟩

/-! ## `merkleRootWith` -/

/-- Spec of `merkleRootWith`: under boolean direction bits `isRight`, outputs `merkleRoot hash2 m`. -/
def merkleRootSpec (hash2 : F → F → F) (d : Nat) : Spec F H (MerkleInput d) Single where
  pre m := ∀ i : Fin d, IsBool m.isRight[i]
  post m out := out = merkleRoot hash2 m

theorem merkleRootWith_sound {hash2 : F → F → F}
    {hash2' : Lin F × Lin F → Circuit F H (Lin F)}
    (hh2 : (hash2Spec (H := H) hash2).Sound hash2') (d : Nat) :
    (merkleRootSpec (H := H) hash2 d).Sound (merkleRootWith (d := d) hash2') := by
  intro n env m hpre hc
  simp only [merkleRootSpec, evalShape_merkleInput] at hpre
  circuit_simp [merkleRootSpec, merkleRootWith, merkleRoot] at hc ⊢
  have hbool : ∀ i, i < d → IsBool ((m.isRight.getD i 0).eval env) := by
    intro i hi
    have h := hpre ⟨i, hi⟩
    simpa [Vector.getD, hi] using h
  exact merkleRootLoopWith_sound hh2 m.siblings m.isRight m.leaf env d (Nat.le_refl d) n hbool hc

theorem merkleRootWith_complete {hash2 : F → F → F}
    {hash2' : Lin F × Lin F → Circuit F H (Lin F)}
    (hh2 : (hash2Spec (H := H) hash2).Complete hash2') (d : Nat) :
    (merkleRootSpec (H := H) hash2 d).Complete (merkleRootWith (d := d) hash2') := by
  intro n h env m hpre _ hh
  simp only [merkleRootSpec, evalShape_merkleInput] at hpre
  circuit_simp [merkleRootWith] at hh ⊢
  have hbool : ∀ i, i < d → IsBool ((m.isRight.getD i 0).eval env) := by
    intro i hi
    have h := hpre ⟨i, hi⟩
    simpa [Vector.getD, hi] using h
  exact merkleRootLoopWith_complete hh2 m.siblings m.isRight m.leaf h env d (Nat.le_refl d) n
    hbool hh

theorem merkleRootWith_implements {hash2 : F → F → F}
    {hash2' : Lin F × Lin F → Circuit F H (Lin F)}
    (hh2 : (hash2Spec (H := H) hash2).Implements hash2') (d : Nat) :
    (merkleRootSpec (H := H) hash2 d).Implements (merkleRootWith (d := d) hash2') :=
  ⟨merkleRootWith_sound hh2.sound d, merkleRootWith_complete hh2.complete d⟩

/-! ## `assertMerkleVerifyWith` and `assertMerkleVerifyCheckedWith` -/

/-- Spec of `assertMerkleVerifyWith`: assumes `isRight` bits are boolean (`pre`) and enforces
`merkleRoot hash2 m.path = m.root` (`prop`). -/
def assertMerkleVerifySpec (hash2 : F → F → F) (d : Nat) :
    AssertSpec F H (MerkleVerifyInput d) where
  pre m := ∀ i : Fin d, IsBool m.path.isRight[i]
  prop m := merkleRoot hash2 m.path = m.root

theorem assertMerkleVerifyWith_sound {hash2 : F → F → F}
    {hash2' : Lin F × Lin F → Circuit F H (Lin F)}
    (hh2 : (hash2Spec (H := H) hash2).Sound hash2') (d : Nat) :
    (assertMerkleVerifySpec (H := H) hash2 d).Sound
      (assertMerkleVerifyWith (d := d) hash2') := by
  intro n env m hpre hc
  simp only [assertMerkleVerifySpec, evalShape_merkleVerifyInput, evalShape_merkleInput] at hpre ⊢
  circuit_simp [assertMerkleVerifyWith, assertEq, eq_constraint_iff] at hc
  rcases hc with ⟨hc_root, hc_eq⟩
  have hroot := merkleRootWith_sound hh2 d n env m.path hpre hc_root
  simp only [merkleRootSpec, evalShape_merkleInput, evalShape_single] at hroot
  rw [← hroot]
  exact hc_eq

theorem assertMerkleVerifyWith_complete {hash2 : F → F → F}
    {hash2' : Lin F × Lin F → Circuit F H (Lin F)}
    (hh2 : (hash2Spec (H := H) hash2).Implements hash2') (d : Nat) :
    (assertMerkleVerifySpec (H := H) hash2 d).Complete
      (assertMerkleVerifyWith (d := d) hash2') := by
  intro n h env m hpre hprop _ hh
  simp only [assertMerkleVerifySpec, evalShape_merkleVerifyInput, evalShape_merkleInput] at hpre hprop
  circuit_simp [assertMerkleVerifyWith, assertEq, eq_constraint_iff] at hh ⊢
  have hc_root := merkleRootWith_complete hh2.complete d n h env m.path hpre trivial hh
  have hroot := merkleRootWith_sound hh2.sound d n env m.path hpre hc_root
  simp only [merkleRootSpec, evalShape_merkleInput, evalShape_single] at hroot
  exact ⟨hc_root, by rw [hroot]; exact hprop⟩

theorem assertMerkleVerifyWith_implements {hash2 : F → F → F}
    {hash2' : Lin F × Lin F → Circuit F H (Lin F)}
    (hh2 : (hash2Spec (H := H) hash2).Implements hash2') (d : Nat) :
    (assertMerkleVerifySpec (H := H) hash2 d).Implements
      (assertMerkleVerifyWith (d := d) hash2') :=
  ⟨assertMerkleVerifyWith_sound hh2.sound d, assertMerkleVerifyWith_complete hh2 d⟩

/-- Unconditional spec of `assertMerkleVerifyCheckedWith`: assumes nothing on the inputs (`pre := True`)
and enforces both booleanity of every `isRight` bit AND `merkleRoot hash2 m.path = m.root`. -/
def assertMerkleVerifyCheckedSpec (hash2 : F → F → F) (d : Nat) :
    AssertSpec F H (MerkleVerifyInput d) where
  prop m := (∀ i : Fin d, IsBool m.path.isRight[i]) ∧ merkleRoot hash2 m.path = m.root

private theorem assertBitsBoolPrefix_constraintsHold_merkle {d : Nat} (env : Env F)
    (bits : Vector (Lin F) d) (n : Nat) :
    ∀ m, ConstraintsHold env ((assertBitsBoolPrefix (H := H) bits m).ops n) ↔
      ∀ i, i < m → IsBool ((bits.getD i 0).eval env)
  | 0 => by simp [assertBitsBoolPrefix]
  | m + 1 => by
    circuit_simp [assertBitsBoolPrefix, assertBitsBoolPrefix_constraintsHold_merkle env bits n m,
      assertBool, bool_constraint_iff]
    constructor
    · rintro ⟨hprev, hm⟩ i hi
      by_cases hlt : i < m
      · exact hprev i hlt
      · have heq : i = m := by omega
        subst heq
        exact hm
    · intro hall
      exact ⟨fun i hi => hall i (Nat.lt_succ_of_lt hi), hall m (Nat.lt_succ_self m)⟩

private theorem assertBitsBoolPrefix_size_merkle {d : Nat} (bits : Vector (Lin F) d) (n : Nat) :
    ∀ m, (assertBitsBoolPrefix (H := H) bits m).size n = 0
  | 0 => by simp [assertBitsBoolPrefix]
  | m + 1 => by simp [assertBitsBoolPrefix, assertBool, assertBitsBoolPrefix_size_merkle bits n m]

theorem assertMerkleVerifyCheckedWith_sound {hash2 : F → F → F}
    {hash2' : Lin F × Lin F → Circuit F H (Lin F)}
    (hh2 : (hash2Spec (H := H) hash2).Sound hash2') (d : Nat) :
    (assertMerkleVerifyCheckedSpec (H := H) hash2 d).Sound
      (assertMerkleVerifyCheckedWith (d := d) hash2') := by
  intro n env m _ hc
  circuit_simp [assertMerkleVerifyCheckedWith, assertBitsBoolPrefix_constraintsHold_merkle] at hc
  rcases hc with ⟨hc_bool, hc_ver⟩
  have hbool : ∀ i : Fin d, IsBool (m.path.isRight.map (Lin.eval env))[i] := by
    intro i
    have h := hc_bool i.val i.isLt
    simpa [Vector.getD, i.isLt] using h
  have hroot := assertMerkleVerifyWith_sound hh2 d _ env m hbool hc_ver
  simp only [assertMerkleVerifySpec, evalShape_merkleVerifyInput, evalShape_merkleInput] at hroot
  simp only [assertMerkleVerifyCheckedSpec, evalShape_merkleVerifyInput, evalShape_merkleInput]
  exact ⟨hbool, hroot⟩

theorem assertMerkleVerifyCheckedWith_complete {hash2 : F → F → F}
    {hash2' : Lin F × Lin F → Circuit F H (Lin F)}
    (hh2 : (hash2Spec (H := H) hash2).Implements hash2') (d : Nat) :
    (assertMerkleVerifyCheckedSpec (H := H) hash2 d).Complete
      (assertMerkleVerifyCheckedWith (d := d) hash2') := by
  intro n h env m _ hprop _ hh
  simp only [assertMerkleVerifyCheckedSpec, evalShape_merkleVerifyInput,
    evalShape_merkleInput] at hprop
  rcases hprop with ⟨hbool, hroot⟩
  circuit_simp [assertMerkleVerifyCheckedWith, assertBitsBoolPrefix_constraintsHold_merkle,
    Circuit.allocCount_ops, assertBitsBoolPrefix_size_merkle] at hh ⊢
  refine ⟨?_, assertMerkleVerifyWith_complete hh2 d n h env m hbool hroot trivial hh.2⟩
  intro i hi
  have h := hbool ⟨i, hi⟩
  simpa [Vector.getD, hi] using h

theorem assertMerkleVerifyCheckedWith_implements {hash2 : F → F → F}
    {hash2' : Lin F × Lin F → Circuit F H (Lin F)}
    (hh2 : (hash2Spec (H := H) hash2).Implements hash2') (d : Nat) :
    (assertMerkleVerifyCheckedSpec (H := H) hash2 d).Implements
      (assertMerkleVerifyCheckedWith (d := d) hash2') :=
  ⟨assertMerkleVerifyCheckedWith_sound hh2.sound d,
   assertMerkleVerifyCheckedWith_complete hh2 d⟩

/-! ## Concrete Poseidon-backed corollaries (materialized & `Lin.compact`, D12 / R4) -/

theorem merkleRootPoseidon_implements {d : Nat} (params : PoseidonParams F 3)
    (materializePeriod : Nat := 1) :
    (merkleRootSpec (H := H) (poseidonHash2 params) d).Implements
      (fun m => merkleRootPoseidon params m materializePeriod) :=
  merkleRootWith_implements (poseidonHash2Gadget_implements params materializePeriod) d

theorem assertMerkleVerifyPoseidon_implements {d : Nat} (params : PoseidonParams F 3)
    (materializePeriod : Nat := 1) :
    (assertMerkleVerifySpec (H := H) (poseidonHash2 params) d).Implements
      (fun m => assertMerkleVerifyPoseidon params m materializePeriod) :=
  assertMerkleVerifyWith_implements (poseidonHash2Gadget_implements params materializePeriod) d

theorem assertMerkleVerifyCheckedPoseidon_implements {d : Nat} (params : PoseidonParams F 3)
    (materializePeriod : Nat := 1) :
    (assertMerkleVerifyCheckedSpec (H := H) (poseidonHash2 params) d).Implements
      (fun m => assertMerkleVerifyCheckedPoseidon params m materializePeriod) :=
  assertMerkleVerifyCheckedWith_implements
    (poseidonHash2Gadget_implements params materializePeriod) d

theorem merkleRootPoseidonCompact_implements {d : Nat} (params : PoseidonParams F 3) :
    (merkleRootSpec (H := H) (poseidonHash2 params) d).Implements
      (fun m => merkleRootPoseidonCompact params m) :=
  merkleRootWith_implements (poseidonHash2CompactGadget_implements params) d

theorem assertMerkleVerifyPoseidonCompact_implements {d : Nat} (params : PoseidonParams F 3) :
    (assertMerkleVerifySpec (H := H) (poseidonHash2 params) d).Implements
      (fun m => assertMerkleVerifyPoseidonCompact params m) :=
  assertMerkleVerifyWith_implements (poseidonHash2CompactGadget_implements params) d

theorem assertMerkleVerifyCheckedPoseidonCompact_implements {d : Nat} (params : PoseidonParams F 3) :
    (assertMerkleVerifyCheckedSpec (H := H) (poseidonHash2 params) d).Implements
      (fun m => assertMerkleVerifyCheckedPoseidonCompact params m) :=
  assertMerkleVerifyCheckedWith_implements (poseidonHash2CompactGadget_implements params) d

end Lurk
