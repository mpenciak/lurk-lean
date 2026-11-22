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
`hash2Spec hash2` (`LurkProofs.Gadgets.Poseidon`, docs/decisions.md D12), and derives 1-line
corollaries for both materialized `poseidonHash2Gadget` and zero-extra-constraint
`poseidonHash2CompactGadget` (R4 refinement).
-/

@[expose] public section

namespace Lurk

attribute [lurk_circuit] evalShape_merkleInput evalShape_merkleVerifyInput

variable {F H : Type} [FieldModel F]

/-! ## Step & fold lemmas -/

private theorem vector_getD_eq_getElem_merkle {α : Type} {d : Nat} (v : Vector α d)
    (i : Nat) (hi : i < d) (d₀ : α) : v.getD i d₀ = v[i] := by
  simp [Vector.getD, hi]

private theorem merkleRootPrefix_eq_foldl (hash2 : F → F → F) {d : Nat}
    (siblings isRight : Vector F d) (leaf : F) :
    ∀ (m : Nat), m ≤ d →
      merkleRootPrefix hash2 siblings isRight leaf m =
        ((Vector.ofFn fun i : Fin d => (siblings[i], isRight[i])).toList.take m).foldl
          (fun cur sb => merkleStep hash2 cur sb.1 sb.2) leaf
  | 0, _ => by simp [merkleRootPrefix]
  | m + 1, hm => by
    have hmLt : m < d := hm
    have hmLe : m ≤ d := Nat.le_of_succ_le hm
    have ih := merkleRootPrefix_eq_foldl hash2 siblings isRight leaf m hmLe
    let pairs : Vector (F × F) d := Vector.ofFn fun i : Fin d => (siblings[i], isRight[i])
    have htake : pairs.toList.take (m + 1) =
        pairs.toList.take m ++ [(siblings[m], isRight[m])] := by
      have hlen : m < pairs.toList.length := by simp [pairs, hmLt]
      rw [List.take_add_one, List.getElem?_eq_getElem hlen]
      simp [pairs]
    rw [merkleRootPrefix, vector_getD_eq_getElem_merkle siblings m hmLt 0,
      vector_getD_eq_getElem_merkle isRight m hmLt 0, ih, htake, List.foldl_append]
    rfl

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
  let pairs : Vector (Lin F × Lin F) d :=
    Vector.ofFn fun i : Fin d => (m.siblings[i], m.isRight[i])
  let P : List (Lin F × Lin F) → Lin F → Prop := fun done acc =>
    acc.eval env =
      (done.map fun sb => (sb.1.eval env, sb.2.eval env)).foldl
        (fun cur sb => merkleStep hash2 cur sb.1 sb.2) (m.leaf.eval env)
  have hfold := Circuit.foldVec_sound env n pairs m.leaf
    (fun cur sibBit => merkleStepWith hash2' cur sibBit.1 sibBit.2) P rfl hc
    (fun _ x acc mm hx hP hcm => by
      obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hx
      have hid : i < d := by simpa [pairs] using hi
      have hbool : IsBool (pairs.toList[i].2.eval env) := by
        simpa [pairs, hid] using hpre ⟨i, hid⟩
      have hstep := merkleStepWith_sound hh2 mm env acc
        pairs.toList[i].1 pairs.toList[i].2 hbool hcm
      simpa [P, List.map_append, List.foldl_append, hP] using hstep)
  have hmap : pairs.toList.map (fun sb => (sb.1.eval env, sb.2.eval env)) =
      (Vector.ofFn fun i : Fin d =>
        ((m.siblings.map (Lin.eval env))[i], (m.isRight.map (Lin.eval env))[i])).toList := by
    apply List.ext_getElem
    · simp [pairs]
    · intro i _ _
      simp [pairs]
  have hfull := merkleRootPrefix_eq_foldl hash2
    (m.siblings.map (Lin.eval env)) (m.isRight.map (Lin.eval env)) (m.leaf.eval env) d (Nat.le_refl d)
  rw [List.take_of_length_le (by simp)] at hfull
  rw [hfull, ← hmap]
  exact hfold

theorem merkleRootWith_complete {hash2 : F → F → F}
    {hash2' : Lin F × Lin F → Circuit F H (Lin F)}
    (hh2 : (hash2Spec (H := H) hash2).Complete hash2') (d : Nat) :
    (merkleRootSpec (H := H) hash2 d).Complete (merkleRootWith (d := d) hash2') := by
  intro n h env m hpre _ hh
  simp only [merkleRootSpec, evalShape_merkleInput] at hpre
  circuit_simp [merkleRootWith] at hh ⊢
  let pairs : Vector (Lin F × Lin F) d :=
    Vector.ofFn fun i : Fin d => (m.siblings[i], m.isRight[i])
  exact Circuit.foldVec_complete h env n pairs m.leaf
    (fun cur sibBit => merkleStepWith hash2' cur sibBit.1 sibBit.2)
    (fun _ _ => True) trivial hh
    (fun _ _ acc mm hx _ hhm => by
      obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hx
      have hid : i < d := by simpa [pairs] using hi
      have hbool : IsBool (pairs.toList[i].2.eval env) := by
        simpa [pairs, hid] using hpre ⟨i, hid⟩
      exact merkleStepWith_complete hh2 mm h env acc
        pairs.toList[i].1 pairs.toList[i].2 hbool hhm)
    (fun _ _ _ _ _ _ _ => trivial)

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

theorem assertMerkleVerifyCheckedWith_sound {hash2 : F → F → F}
    {hash2' : Lin F × Lin F → Circuit F H (Lin F)}
    (hh2 : (hash2Spec (H := H) hash2).Sound hash2') (d : Nat) :
    (assertMerkleVerifyCheckedSpec (H := H) hash2 d).Sound
      (assertMerkleVerifyCheckedWith (d := d) hash2') := by
  intro n env m _ hc
  circuit_simp [assertMerkleVerifyCheckedWith, size_assertVecBool] at hc
  rcases hc with ⟨hc_bool, hc_ver⟩
  have hbool := assertVecBool_sound d n env m.path.isRight trivial hc_bool
  simp only [assertVecBoolSpec, evalShape_vec] at hbool
  have hroot := assertMerkleVerifyWith_sound hh2 d n env m hbool hc_ver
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
  circuit_simp [assertMerkleVerifyCheckedWith, Circuit.allocCount_ops, size_assertVecBool] at hh ⊢
  exact ⟨assertVecBool_complete d n h env m.path.isRight trivial
      (by simpa [assertVecBoolSpec, evalShape_vec] using hbool) trivial hh.1,
    assertMerkleVerifyWith_complete hh2 d n h env m hbool hroot trivial hh.2⟩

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
