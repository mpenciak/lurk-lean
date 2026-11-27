module

public import LurkProofs.Tactics
public import LurkProofs.Gadgets.Basic
public import LurkProofs.Gadgets.Bool
public import LurkProofs.Gadgets.Bits
public import LurkProofs.Gadgets.Poseidon
public import Lurk.Gadgets.Merkle

/-!
# Verification of compositional Merkle inclusion gadgets

Single-pass `RelocVerified` verification (soundness + completeness + causality + `.pub`-free
relocatability, `CircuitWP.lean` / `docs/proof-modernization-design.md` §3.4) of
`merkleRootWith`, `assertMerkleVerifyWith`, and `assertMerkleVerifyCheckedWith` from
`Lurk/Gadgets/Merkle.lean` compositionally over ANY 2-to-1 hash gadget `hash2'` satisfying
`(hash2Spec hash2).RelocVerified hash2'`, with 1-line corollaries for both materialized
`poseidonHash2Gadget` and zero-extra-constraint `poseidonHash2CompactGadget` (R4 refinement).
-/

set_option experimental.vcgen true

@[expose] public section

open scoped Std.WP

namespace Lurk

attribute [lurk_circuit] evalShape_merkleInput evalShape_merkleVerifyInput

variable {F H : Type} [FieldModel F]

/-! ## Step gadget (`merkleStepWith`) -/

theorem merkleStepWith_triple {hash2 : F → F → F}
    {hash2' : Lin F × Lin F → Circuit F H (Lin F)}
    (hh2 : (hash2Spec (F := F) (H := H) hash2).RelocVerified hash2')
    (cur sib isRight : Lin F)
    (post : Lin F → CMode F H → Nat → Prop) (eposts : Std.WP.EStackEnd) :
    Std.WP.Triple (merkleStepWith hash2' cur sib isRight)
      (fun mode n =>
        (match mode with
          | .sound env | .complete _ env => IsBool (isRight.eval env)
          | .causal noPub =>
              cur.wfBelow noPub n ∧ sib.wfBelow noPub n ∧ isRight.wfBelow noPub n) ∧
        ∀ (r : Lin F) (m : Nat), n ≤ m →
          (match mode with
            | .sound env | .complete _ env =>
                r.eval env = merkleStep hash2 (cur.eval env) (sib.eval env) (isRight.eval env)
            | .causal noPub => r.wfBelow noPub m) →
          post r mode m)
      post eposts := by
  have h2S := hh2.spec
  have hsw (c a b : Lin F) (post' : Pair (Lin F) → CMode F H → Nat → Prop) (ep : Std.WP.EStackEnd) :
      Std.WP.Triple (condSwap (H := H) c a b) _ post' ep :=
    (condSwap_relocVerified (F := F) (H := H)).spec (c, (a, b)) post' ep
  unfold condSwapSpec at hsw
  unfold merkleStepWith
  sym =>
    vcgen [h2S, hsw]
    · tactic => clear h2S hsw; split_cmode; all_goals grind
    · tactic =>
        clear h2S hsw
        split_cmode
        case sound => trivial
        case complete => exact ⟨trivial, trivial⟩
        case causal.false | causal.true => exact ‹_›
    · tactic =>
        clear h2S hsw
        split_cmode
        case sound | complete =>
          rename_i env hpre hswap hhash
          refine hpre.2 _ _ (by omega) ?_
          simp only [hash2Spec] at hhash
          have h1 := congrArg Prod.fst hswap
          have h2 := congrArg Prod.snd hswap
          dsimp only at h1 h2
          rw [hhash, h1, h2]
          simp only [merkleStep]
          split_ifs <;> rfl
        case causal.false | causal.true =>
          rename_i hpre _ hhash
          exact hpre.2 _ _ (by omega) hhash

/-! ## `merkleRootWith` -/

/-- Spec of `merkleRootWith`: under boolean direction bits `isRight`, outputs `merkleRoot hash2 m`. -/
def merkleRootSpec (hash2 : F → F → F) (d : Nat) : Spec F H (MerkleInput d) Single where
  pre m := ∀ i : Fin d, IsBool m.isRight[i]
  post m out := out = merkleRoot hash2 m

theorem merkleRootWith_relocVerified {hash2 : F → F → F}
    {hash2' : Lin F × Lin F → Circuit F H (Lin F)}
    (hh2 : (hash2Spec (F := F) (H := H) hash2).RelocVerified hash2') (d : Nat) :
    (merkleRootSpec (F := F) (H := H) hash2 d).RelocVerified (merkleRootWith (d := d) hash2') := by
  apply cwp_to_relocVerified
  intro m
  unfold merkleRootWith merkleRootSpec
  let pairs : Vector (Lin F × Lin F) d := Vector.ofFn fun i : Fin d => (m.siblings[i], m.isRight[i])
  let Inv : Nat → Lin F → CMode F H → Nat → Prop := fun i acc mode cur =>
    match mode with
    | .sound env | .complete _ env =>
        (∀ j : Fin d, IsBool (m.isRight[j].eval env)) ∧
        acc.eval env = merkleRootPrefix hash2
          (m.siblings.map (Lin.eval env)) (m.isRight.map (Lin.eval env)) (m.leaf.eval env) i
    | .causal noPub =>
        acc.wfBelow noPub cur ∧
        (∀ (j : Nat) (hj : j < d), m.siblings[j].wfBelow noPub cur) ∧
        (∀ (j : Nat) (hj : j < d), m.isRight[j].wfBelow noPub cur)
  have hstep : ∀ (i : Nat) (hi : i < d) (acc : Lin F),
      Std.WP.Triple (merkleStepWith hash2' acc pairs[i].1 pairs[i].2)
        (Inv i acc) (fun acc' => Inv (i + 1) acc') Std.WP.EStackEnd.mk := by
    intro i hi acc
    have hms := merkleStepWith_triple hh2 acc pairs[i].1 pairs[i].2
    sym =>
      vcgen [hms]
      · tactic =>
          clear hms
          split_cmode
          case sound | complete =>
            rename_i hinv
            simpa [pairs] using hinv.1 ⟨i, hi⟩
          case causal.false | causal.true =>
            rename_i hinv
            exact ⟨hinv.1, by simpa [pairs] using hinv.2.1 i hi, by simpa [pairs] using hinv.2.2 i hi⟩
      · tactic =>
          clear hms
          split_cmode
          case sound | complete =>
            rename_i env hinv hr
            refine ⟨hinv.1, ?_⟩
            rw [hr, hinv.2]
            simp [pairs, merkleRootPrefix, Vector.getD, hi]
          case causal.false | causal.true =>
            rename_i hinv hr
            exact ⟨hr, fun j hj => (hinv.2.1 j hj).mono (by omega),
              fun j hj => (hinv.2.2 j hj).mono (by omega)⟩
  have hfold := foldVec_spec m.leaf pairs (fun cur sibBit => merkleStepWith hash2' cur sibBit.1 sibBit.2)
    Inv
    (fun out mode cur =>
      match mode with
      | .sound env | .complete _ env =>
          out.eval env = merkleRoot hash2 (evalShape (In := MerkleInput d) env m)
      | .causal noPub => out.wfBelow noPub cur)
    Std.WP.EStackEnd.mk hstep
    (fun out mode cur hinv => by
      cases mode with
      | sound env | complete _ env => exact hinv.2
      | causal _ => exact hinv.1)
  have hsc : Std.WP.Triple
      (scope "merkleRoot" (Circuit.foldVec m.leaf pairs
        (fun cur sibBit => merkleStepWith hash2' cur sibBit.1 sibBit.2)))
      (Inv 0 m.leaf)
      (fun out mode cur =>
        match mode with
        | .sound env | .complete _ env =>
            out.eval env = merkleRoot hash2 (evalShape (In := MerkleInput d) env m)
        | .causal noPub => out.wfBelow noPub cur)
      Std.WP.EStackEnd.mk :=
    Std.WP.Triple.intro (Std.WP.Triple.entails_wp_of_pre
      (scope_spec "merkleRoot" _ _ Std.WP.EStackEnd.mk)
      (fun mode n hinv => hfold.le_wp mode n hinv))
  refine Std.WP.Triple.intro (Std.WP.Triple.entails_wp_of_pre hsc ?_)
  intro mode n hpre
  cases mode with
  | sound env => exact ⟨by simpa using hpre, rfl⟩
  | complete _ env => exact ⟨by simpa using hpre.1, rfl⟩
  | causal _ => exact ⟨hpre.1, hpre.2.1, hpre.2.2⟩

/-! ## `assertMerkleVerifyWith` and `assertMerkleVerifyCheckedWith` -/

/-- Spec of `assertMerkleVerifyWith`: assumes `isRight` bits are boolean (`pre`) and enforces
`merkleRoot hash2 m.path = m.root` (`prop`). -/
def assertMerkleVerifySpec (hash2 : F → F → F) (d : Nat) :
    AssertSpec F H (MerkleVerifyInput d) where
  pre m := ∀ i : Fin d, IsBool m.path.isRight[i]
  prop m := merkleRoot hash2 m.path = m.root

theorem assertMerkleVerifyWith_relocVerified {hash2 : F → F → F}
    {hash2' : Lin F × Lin F → Circuit F H (Lin F)}
    (hh2 : (hash2Spec (F := F) (H := H) hash2).RelocVerified hash2') (d : Nat) :
    (assertMerkleVerifySpec (F := F) (H := H) hash2 d).RelocVerified
      (assertMerkleVerifyWith (d := d) hash2') := by
  apply cwp_to_assert_relocVerified
  intro m
  unfold assertMerkleVerifyWith assertMerkleVerifySpec
  have hroot := (merkleRootWith_relocVerified hh2 d).spec m.path
  sym =>
    vcgen [hroot]
    all_goals tactic =>
      clear hroot
      split_cmode
      all_goals grind [merkleRootSpec]

/-- Unconditional spec of `assertMerkleVerifyCheckedWith`: assumes nothing on the inputs (`pre := True`)
and enforces both booleanity of every `isRight` bit AND `merkleRoot hash2 m.path = m.root`. -/
def assertMerkleVerifyCheckedSpec (hash2 : F → F → F) (d : Nat) :
    AssertSpec F H (MerkleVerifyInput d) where
  prop m := (∀ i : Fin d, IsBool m.path.isRight[i]) ∧ merkleRoot hash2 m.path = m.root

theorem assertMerkleVerifyCheckedWith_relocVerified {hash2 : F → F → F}
    {hash2' : Lin F × Lin F → Circuit F H (Lin F)}
    (hh2 : (hash2Spec (F := F) (H := H) hash2).RelocVerified hash2') (d : Nat) :
    (assertMerkleVerifyCheckedSpec (F := F) (H := H) hash2 d).RelocVerified
      (assertMerkleVerifyCheckedWith (d := d) hash2') := by
  apply cwp_to_assert_relocVerified
  intro m
  unfold assertMerkleVerifyCheckedWith assertMerkleVerifyCheckedSpec
  have hver := (assertMerkleVerifyWith_relocVerified hh2 d).spec m
  sym =>
    vcgen [hver]
    · tactic =>
        clear hver
        split_cmode
        case complete => rename_i hpre; simpa [Vector.getElem_map] using hpre.2.1.1
        case causal.false | causal.true => rename_i hpre; exact hpre.1.2.2
    · tactic =>
        clear hver
        split_cmode
        case sound => simpa [assertMerkleVerifySpec] using ‹_›
        case complete =>
          rename_i hpre hbool
          exact ⟨by simpa [assertMerkleVerifySpec] using hbool,
            by simpa [assertMerkleVerifySpec] using hpre.2.1.2, trivial⟩
        case causal.false | causal.true =>
          rename_i hpre _
          exact ⟨⟨hpre.1.1.mono (by omega), fun i hi => (hpre.1.2.1 i hi).mono (by omega),
            fun i hi => (hpre.1.2.2 i hi).mono (by omega)⟩, hpre.2.mono (by omega)⟩
    · tactic =>
        clear hver
        split_cmode
        case sound | complete =>
          rename_i _ hbool hroot
          exact ⟨by simpa [Vector.getElem_map] using hbool,
            by simpa [assertMerkleVerifySpec] using hroot⟩

/-! ## Concrete Poseidon-backed corollaries (materialized & `Lin.compact`, D12 / R4) -/

theorem merkleRootPoseidon_relocVerified {d : Nat} (params : PoseidonParams F 3)
    (materializePeriod : Nat := 1) :
    (merkleRootSpec (F := F) (H := H) (poseidonHash2 params) d).RelocVerified
      (fun m => merkleRootPoseidon params m materializePeriod) :=
  merkleRootWith_relocVerified (poseidonHash2Gadget_relocVerified params materializePeriod) d
theorem assertMerkleVerifyPoseidon_relocVerified {d : Nat} (params : PoseidonParams F 3)
    (materializePeriod : Nat := 1) :
    (assertMerkleVerifySpec (F := F) (H := H) (poseidonHash2 params) d).RelocVerified
      (fun m => assertMerkleVerifyPoseidon params m materializePeriod) :=
  assertMerkleVerifyWith_relocVerified (poseidonHash2Gadget_relocVerified params materializePeriod) d
theorem assertMerkleVerifyCheckedPoseidon_relocVerified {d : Nat} (params : PoseidonParams F 3)
    (materializePeriod : Nat := 1) :
    (assertMerkleVerifyCheckedSpec (F := F) (H := H) (poseidonHash2 params) d).RelocVerified
      (fun m => assertMerkleVerifyCheckedPoseidon params m materializePeriod) :=
  assertMerkleVerifyCheckedWith_relocVerified
    (poseidonHash2Gadget_relocVerified params materializePeriod) d
theorem merkleRootPoseidonCompact_relocVerified {d : Nat} (params : PoseidonParams F 3) :
    (merkleRootSpec (F := F) (H := H) (poseidonHash2 params) d).RelocVerified
      (fun m => merkleRootPoseidonCompact params m) :=
  merkleRootWith_relocVerified (poseidonHash2CompactGadget_relocVerified params) d
theorem assertMerkleVerifyPoseidonCompact_relocVerified {d : Nat} (params : PoseidonParams F 3) :
    (assertMerkleVerifySpec (F := F) (H := H) (poseidonHash2 params) d).RelocVerified
      (fun m => assertMerkleVerifyPoseidonCompact params m) :=
  assertMerkleVerifyWith_relocVerified (poseidonHash2CompactGadget_relocVerified params) d
theorem assertMerkleVerifyCheckedPoseidonCompact_relocVerified {d : Nat}
    (params : PoseidonParams F 3) :
    (assertMerkleVerifyCheckedSpec (F := F) (H := H) (poseidonHash2 params) d).RelocVerified
      (fun m => assertMerkleVerifyCheckedPoseidonCompact params m) :=
  assertMerkleVerifyCheckedWith_relocVerified (poseidonHash2CompactGadget_relocVerified params) d
end Lurk
