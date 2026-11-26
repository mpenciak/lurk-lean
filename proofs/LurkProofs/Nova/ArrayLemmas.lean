module

public import Lurk.Nova.MLE

/-!
# `@[grind]` Array, `MLE.padPow2Zero`, and `R1CSShape` Bound Lemmas

Leaf proof module providing declarative `@[grind]` rules for `Array.getD`, `MLE.padPow2Zero`,
`Array.extract`, and `R1CSShape` padding bounds (`docs/proof-modernization-design.md` §4.2, `D86`).

Lives in `namespace Lurk.Nova.ArrayLemmas` with zero imports from `LurkProofs.Nova.*` so all
downstream Nova proof modules (`RelaxedR1CS`, `MLE`, `Sumcheck`, `IPA`, `RelaxedNIFS`,
`CompressedSNARK`) can import it cleanly without cycles or declaration clashes.
-/

@[expose] public section

namespace Lurk.Nova.ArrayLemmas

/-! ## `Array.getD` Lemmas -/

/-- Bridge `Array.getInternal` (produced when `Array.getD` unfolds inside `grind`) to `a[i]`. -/
@[grind =] theorem array_getInternal_eq_getElem {α : Type} (a : Array α) (i : Nat)
    (hi : i < a.size) :
    a.getInternal i hi = a[i] := rfl

/-- `a.getD i d = a[i]` whenever `i < a.size`. -/
@[simp] theorem array_getD_eq_getElem {α : Type} (a : Array α) (i : Nat) (d : α)
    (hi : i < a.size) :
    a.getD i d = a[i] := by
  simp [Array.getD, hi]

/-- `a.getD i d = d` whenever `a.size ≤ i`. -/
@[simp] theorem array_getD_eq_default {α : Type} (a : Array α) (i : Nat) (d : α)
    (hi : a.size ≤ i) :
    a.getD i d = d := by
  have hnot : ¬ i < a.size := Nat.not_lt.mpr hi
  simp [Array.getD, hnot]

/-! ## `MLE.padPow2Zero` Lemmas -/

section PadPow2Zero

variable {F : Type} [PrimeField F]

/-- Length of `MLE.padPow2Zero v targetLen` is `max v.size targetLen`. -/
@[simp, grind =] theorem padPow2Zero_size (v : Array F) (targetLen : Nat) :
    (MLE.padPow2Zero v targetLen).size = max v.size targetLen := by
  unfold MLE.padPow2Zero
  split
  · simp; omega
  · omega

/-- In-bounds index `< v.size` into `MLE.padPow2Zero v targetLen` recovers `v[i]`. -/
@[grind =] theorem padPow2Zero_getElem_lt (v : Array F) (targetLen : Nat) {i : Nat}
    (hi : i < v.size) :
    (MLE.padPow2Zero v targetLen)[i]'(by simp; omega) = v[i] := by
  unfold MLE.padPow2Zero
  split
  · exact Array.getElem_append_left hi
  · rfl

/-- Padding index `v.size ≤ i < targetLen` into `MLE.padPow2Zero v targetLen` is `0`. -/
@[grind =] theorem padPow2Zero_getElem_ge (v : Array F) (targetLen : Nat) {i : Nat}
    (hlo : v.size ≤ i) (hhi : i < targetLen) :
    (MLE.padPow2Zero v targetLen)[i]'(by simp; omega) = 0 := by
  unfold MLE.padPow2Zero
  have hlt : v.size < targetLen := by omega
  simp only [hlt, ↓reduceIte]
  rw [Array.getElem_append_right hlo]
  simp

/-- Zero-default lookup `getD i 0` is invariant under `MLE.padPow2Zero`. -/
@[simp] theorem padPow2Zero_getD (v : Array F) (targetLen i : Nat) :
    (MLE.padPow2Zero v targetLen).getD i 0 = v.getD i 0 := by
  by_cases hi : i < v.size
  · rw [array_getD_eq_getElem _ _ _ (by simp; omega),
        padPow2Zero_getElem_lt v targetLen hi,
        array_getD_eq_getElem _ _ _ hi]
  · rw [array_getD_eq_default v i 0 (by omega)]
    by_cases hhi : i < targetLen
    · rw [array_getD_eq_getElem _ _ _ (by simp; omega),
          padPow2Zero_getElem_ge v targetLen (by omega) hhi]
    · rw [array_getD_eq_default _ _ _ (by simp; omega)]

/-- Prefix `extract 0 n` of `MLE.padPow2Zero v targetLen` agrees with `v.extract 0 n` for
`n ≤ v.size`. -/
@[grind =] theorem extract_padPow2Zero (v : Array F) (targetLen n : Nat) (hn : n ≤ v.size) :
    (MLE.padPow2Zero v targetLen).extract 0 n = v.extract 0 n := by
  apply Array.ext
  · simp; omega
  · intro i h1 h2
    simp only [Array.size_extract, padPow2Zero_size] at h1
    simp only [Array.getElem_extract, Nat.zero_add]
    exact padPow2Zero_getElem_lt v targetLen (by omega)

/-- Extracting the original prefix `[0, v.size)` from `MLE.padPow2Zero v targetLen` recovers `v`. -/
@[grind =] theorem extract_padPow2Zero_self (v : Array F) (targetLen : Nat) :
    (MLE.padPow2Zero v targetLen).extract 0 v.size = v := by
  rw [extract_padPow2Zero v targetLen v.size (Nat.le_refl _)]
  simp

end PadPow2Zero

/-! ## `nextPow2` and `R1CSShape` Padding Bounds -/

/-- `n ≤ nextPow2 n` for all `n : Nat`. -/
theorem nextPow2_ge (n : Nat) : n ≤ nextPow2 n := by
  unfold nextPow2
  split
  · omega
  · have hpos : n - 1 ≠ 0 := by omega
    have hlt : n - 1 < 2 ^ (Nat.log2 (n - 1) + 1) := by
      have h := Nat.lt_log2_self (n := n - 1)
      -- Wait: `Nat.log2_lt` gives `m < 2^k ↔ Nat.log2 m < k`
      exact (Nat.log2_lt hpos).mp (Nat.lt_succ_self _)
    omega

/-- `0 < nextPow2 n` for all `n : Nat`. -/
theorem nextPow2_pos (n : Nat) : 0 < nextPow2 n := by
  unfold nextPow2
  split
  · omega
  · exact Nat.two_pow_pos _

/-- `shape.numAux ≤ shape.paddedVarsHalf`. -/
@[grind .] theorem numAux_le_paddedVarsHalf {F : Type} (shape : R1CSShape F) :
    shape.numAux ≤ shape.paddedVarsHalf := by
  unfold R1CSShape.paddedVarsHalf
  have h := nextPow2_ge (max shape.numAux (max (1 + shape.numPub) 2))
  omega

/-- `1 + shape.numPub ≤ shape.paddedVarsHalf`. -/
@[grind .] theorem one_add_numPub_le_paddedVarsHalf {F : Type} (shape : R1CSShape F) :
    1 + shape.numPub ≤ shape.paddedVarsHalf := by
  unfold R1CSShape.paddedVarsHalf
  have h := nextPow2_ge (max shape.numAux (max (1 + shape.numPub) 2))
  omega

/-- `2 ≤ shape.paddedVarsHalf`. -/
@[grind .] theorem two_le_paddedVarsHalf {F : Type} (shape : R1CSShape F) :
    2 ≤ shape.paddedVarsHalf := by
  unfold R1CSShape.paddedVarsHalf
  have h := nextPow2_ge (max shape.numAux (max (1 + shape.numPub) 2))
  omega

/-- `shape.numCons ≤ shape.paddedCons`. -/
@[grind .] theorem numCons_le_paddedCons {F : Type} (shape : R1CSShape F) :
    shape.numCons ≤ shape.paddedCons := by
  unfold R1CSShape.paddedCons
  have h := nextPow2_ge (max shape.numCons 2)
  omega

/-- `2 ≤ shape.paddedCons`. -/
@[grind .] theorem two_le_paddedCons {F : Type} (shape : R1CSShape F) :
    2 ≤ shape.paddedCons := by
  unfold R1CSShape.paddedCons
  have h := nextPow2_ge (max shape.numCons 2)
  omega

/-- `shape.paddedCons ≤ shape.ipaKeySize`. -/
@[grind .] theorem paddedCons_le_ipaKeySize {F : Type} (shape : R1CSShape F) :
    shape.paddedCons ≤ shape.ipaKeySize := by
  unfold R1CSShape.ipaKeySize
  omega

/-- `shape.paddedVarsHalf ≤ shape.ipaKeySize`. -/
@[grind .] theorem paddedVarsHalf_le_ipaKeySize {F : Type} (shape : R1CSShape F) :
    shape.paddedVarsHalf ≤ shape.ipaKeySize := by
  unfold R1CSShape.ipaKeySize
  omega

/-- `shape.numAux ≤ shape.ipaKeySize`. -/
@[grind .] theorem numAux_le_ipaKeySize {F : Type} (shape : R1CSShape F) :
    shape.numAux ≤ shape.ipaKeySize :=
  Nat.le_trans (numAux_le_paddedVarsHalf shape) (paddedVarsHalf_le_ipaKeySize shape)

/-- `shape.numCons ≤ shape.ipaKeySize`. -/
@[grind .] theorem numCons_le_ipaKeySize {F : Type} (shape : R1CSShape F) :
    shape.numCons ≤ shape.ipaKeySize :=
  Nat.le_trans (numCons_le_paddedCons shape) (paddedCons_le_ipaKeySize shape)

/-- `shape.minGenerators ≤ shape.ipaKeySize`. -/
@[grind .] theorem minGenerators_le_ipaKeySize {F : Type} (shape : R1CSShape F) :
    shape.minGenerators ≤ shape.ipaKeySize := by
  unfold R1CSShape.minGenerators
  have h1 := numAux_le_ipaKeySize shape
  have h2 := numCons_le_ipaKeySize shape
  omega

/-- `2 ≤ shape.ipaKeySize`. -/
@[grind .] theorem two_le_ipaKeySize {F : Type} (shape : R1CSShape F) :
    2 ≤ shape.ipaKeySize :=
  Nat.le_trans (two_le_paddedCons shape) (paddedCons_le_ipaKeySize shape)

end Lurk.Nova.ArrayLemmas
