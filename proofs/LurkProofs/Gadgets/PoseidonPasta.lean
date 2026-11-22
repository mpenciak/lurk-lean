module

public import LurkProofs.PastaPrime
public import LurkProofs.Gadgets.Poseidon

/-!
# Concrete Pasta Poseidon validity and bijectivity (C5)

Discharges `PoseidonParams.Valid` and `Function.Bijective (poseidonPerm ...)` for all four
production Neptune Pasta parameter sets (`neptunePallasT3`, `neptunePallasT5`, `neptuneVestaT3`,
`neptuneVestaT5`), using:
* Explicit integer-entry inverse matrices for Neptune's Cauchy MDS matrices
  `M_{i,j} = (i + j + t)⁻¹` at widths `t = 3` (valid whenever `7 < char F`) and `t = 5`
  (valid whenever `13 < char F`), proved generically over any `FieldModel F`.
* `LurkProofs.PastaPrime` (`FieldModel Pasta.PallasScalar` and `FieldModel Pasta.VestaScalar`)
  plus `Nat.Coprime 5 (Pasta.p - 1)` and `Nat.Coprime 5 (Pasta.q - 1)`.
-/

@[expose] public section

namespace Lurk

section NeptuneMDS

variable {F : Type} [FieldModel F]

/-- Explicit inverse of Neptune's `3 × 3` Cauchy MDS matrix `M_{i,j} = (i + j + 3)⁻¹`. -/
private def invNeptuneMDS3 : Vector (Vector F 3) 3 :=
  #v[
    #v[ (300 : F), (-900 : F),   (630 : F)],
    #v[(-900 : F), (2880 : F), (-2100 : F)],
    #v[ (630 : F), (-2100 : F), (1575 : F)]
  ]

/-- Explicit inverse of Neptune's `5 × 5` Cauchy MDS matrix `M_{i,j} = (i + j + 5)⁻¹`. -/
private def invNeptuneMDS5 : Vector (Vector F 5) 5 :=
  #v[
    #v[  (79380 : F),  (-529200 : F),  (1247400 : F),  (-1247400 : F),   (450450 : F)],
    #v[(-529200 : F),  (3628800 : F), (-8731800 : F),   (8870400 : F), (-3243240 : F)],
    #v[(1247400 : F), (-8731800 : F), (21344400 : F), (-21954240 : F),  (8108100 : F)],
    #v[(-1247400 : F),  (8870400 : F), (-21954240 : F), (22809600 : F), (-8494200 : F)],
    #v[ (450450 : F), (-3243240 : F),  (8108100 : F),  (-8494200 : F),  (3185325 : F)]
  ]

/-- Neptune's `3 × 3` Cauchy MDS matrix `mkNeptuneMDS 3` induces a bijection on `Vector F 3`
over any `FieldModel F` with `7 < FieldModel.modulus F`. -/
theorem mdsMul_mkNeptuneMDS_bijective_three (hmod : 7 < FieldModel.modulus F) :
    Function.Bijective (mdsMul (PoseidonParams.mkNeptuneMDS (F := F) 3)) := by
  have h3 : (3 : F) ≠ 0 := by simpa using FieldModel.natCast_ne_zero_of_lt (F := F) (n := 3) (by omega) (by omega)
  have h4 : (4 : F) ≠ 0 := by simpa using FieldModel.natCast_ne_zero_of_lt (F := F) (n := 4) (by omega) (by omega)
  have h5 : (5 : F) ≠ 0 := by simpa using FieldModel.natCast_ne_zero_of_lt (F := F) (n := 5) (by omega) (by omega)
  have h6 : (6 : F) ≠ 0 := by simpa using FieldModel.natCast_ne_zero_of_lt (F := F) (n := 6) (by omega) (by omega)
  have h7 : (7 : F) ≠ 0 := by simpa using FieldModel.natCast_ne_zero_of_lt (F := F) (n := 7) (by omega) (by omega)
  refine Function.bijective_iff_has_inverse.mpr ⟨mdsMul (invNeptuneMDS3 (F := F)), ?_, ?_⟩
  · intro s
    ext i hi
    rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2) with rfl | rfl | rfl <;>
      simp [mdsMul, dotProd, dotAux, PoseidonParams.mkNeptuneMDS, invNeptuneMDS3] <;>
      grind
  · intro s
    ext i hi
    rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2) with rfl | rfl | rfl <;>
      simp [mdsMul, dotProd, dotAux, PoseidonParams.mkNeptuneMDS, invNeptuneMDS3] <;>
      grind

/-- Neptune's `5 × 5` Cauchy MDS matrix `mkNeptuneMDS 5` induces a bijection on `Vector F 5`
over any `FieldModel F` with `13 < FieldModel.modulus F`. -/
theorem mdsMul_mkNeptuneMDS_bijective_five (hmod : 13 < FieldModel.modulus F) :
    Function.Bijective (mdsMul (PoseidonParams.mkNeptuneMDS (F := F) 5)) := by
  have h5  : (5  : F) ≠ 0 := by simpa using FieldModel.natCast_ne_zero_of_lt (F := F) (n := 5)  (by omega) (by omega)
  have h6  : (6  : F) ≠ 0 := by simpa using FieldModel.natCast_ne_zero_of_lt (F := F) (n := 6)  (by omega) (by omega)
  have h7  : (7  : F) ≠ 0 := by simpa using FieldModel.natCast_ne_zero_of_lt (F := F) (n := 7)  (by omega) (by omega)
  have h8  : (8  : F) ≠ 0 := by simpa using FieldModel.natCast_ne_zero_of_lt (F := F) (n := 8)  (by omega) (by omega)
  have h9  : (9  : F) ≠ 0 := by simpa using FieldModel.natCast_ne_zero_of_lt (F := F) (n := 9)  (by omega) (by omega)
  have h10 : (10 : F) ≠ 0 := by simpa using FieldModel.natCast_ne_zero_of_lt (F := F) (n := 10) (by omega) (by omega)
  have h11 : (11 : F) ≠ 0 := by simpa using FieldModel.natCast_ne_zero_of_lt (F := F) (n := 11) (by omega) (by omega)
  have h12 : (12 : F) ≠ 0 := by simpa using FieldModel.natCast_ne_zero_of_lt (F := F) (n := 12) (by omega) (by omega)
  have h13 : (13 : F) ≠ 0 := by simpa using FieldModel.natCast_ne_zero_of_lt (F := F) (n := 13) (by omega) (by omega)
  refine Function.bijective_iff_has_inverse.mpr ⟨mdsMul (invNeptuneMDS5 (F := F)), ?_, ?_⟩
  · intro s
    ext i hi
    rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4) with rfl | rfl | rfl | rfl | rfl <;>
      simp [mdsMul, dotProd, dotAux, PoseidonParams.mkNeptuneMDS, invNeptuneMDS5] <;>
      grind
  · intro s
    ext i hi
    rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4) with rfl | rfl | rfl | rfl | rfl <;>
      simp [mdsMul, dotProd, dotAux, PoseidonParams.mkNeptuneMDS, invNeptuneMDS5] <;>
      grind

end NeptuneMDS

namespace PoseidonParams

/-- Generic validity of width-3 Neptune Poseidon parameters over any `FieldModel F` with
`7 < FieldModel.modulus F`, `Nat.Coprime 5 (FieldModel.modulus F - 1)`, and `0 < halfFullRounds`. -/
theorem mkNeptuneParams_valid_t3 {F : Type} [FieldModel F]
    (halfFullRounds partialRounds : Nat) (fieldSize : Nat := 255)
    (hmod : 7 < FieldModel.modulus F)
    (hcop : Nat.Coprime 5 (FieldModel.modulus F - 1))
    (hrf : 0 < halfFullRounds) :
    (mkNeptuneParams (F := F) 3 halfFullRounds partialRounds fieldSize).Valid where
  halfFullRounds_pos := hrf
  sbox_coprime := hcop
  mds_bijective := mdsMul_mkNeptuneMDS_bijective_three hmod

/-- Generic validity of width-5 Neptune Poseidon parameters over any `FieldModel F` with
`13 < FieldModel.modulus F`, `Nat.Coprime 5 (FieldModel.modulus F - 1)`, and `0 < halfFullRounds`. -/
theorem mkNeptuneParams_valid_t5 {F : Type} [FieldModel F]
    (halfFullRounds partialRounds : Nat) (fieldSize : Nat := 255)
    (hmod : 13 < FieldModel.modulus F)
    (hcop : Nat.Coprime 5 (FieldModel.modulus F - 1))
    (hrf : 0 < halfFullRounds) :
    (mkNeptuneParams (F := F) 5 halfFullRounds partialRounds fieldSize).Valid where
  halfFullRounds_pos := hrf
  sbox_coprime := hcop
  mds_bijective := mdsMul_mkNeptuneMDS_bijective_five hmod

end PoseidonParams

/-! ## Concrete Neptune Pasta parameter sets -/

/-- `PoseidonParams.neptunePallasT3` is valid over `Pasta.PallasScalar`. -/
theorem neptunePallasT3_valid : PoseidonParams.neptunePallasT3.Valid :=
  PoseidonParams.mkNeptuneParams_valid_t3 4 55 255 (by decide) (by decide) (by decide)

/-- `poseidonPerm PoseidonParams.neptunePallasT3` is a bijection on `Vector Pasta.PallasScalar 3`. -/
theorem neptunePallasT3_bijective :
    Function.Bijective (poseidonPerm PoseidonParams.neptunePallasT3) :=
  poseidonPerm_bijective neptunePallasT3_valid

/-- `PoseidonParams.neptunePallasT5` is valid over `Pasta.PallasScalar`. -/
theorem neptunePallasT5_valid : PoseidonParams.neptunePallasT5.Valid :=
  PoseidonParams.mkNeptuneParams_valid_t5 4 56 255 (by decide) (by decide) (by decide)

/-- `poseidonPerm PoseidonParams.neptunePallasT5` is a bijection on `Vector Pasta.PallasScalar 5`. -/
theorem neptunePallasT5_bijective :
    Function.Bijective (poseidonPerm PoseidonParams.neptunePallasT5) :=
  poseidonPerm_bijective neptunePallasT5_valid

/-- `PoseidonParams.neptuneVestaT3` is valid over `Pasta.VestaScalar`. -/
theorem neptuneVestaT3_valid : PoseidonParams.neptuneVestaT3.Valid :=
  PoseidonParams.mkNeptuneParams_valid_t3 4 55 255 (by decide) (by decide) (by decide)

/-- `poseidonPerm PoseidonParams.neptuneVestaT3` is a bijection on `Vector Pasta.VestaScalar 3`. -/
theorem neptuneVestaT3_bijective :
    Function.Bijective (poseidonPerm PoseidonParams.neptuneVestaT3) :=
  poseidonPerm_bijective neptuneVestaT3_valid

/-- `PoseidonParams.neptuneVestaT5` is valid over `Pasta.VestaScalar`. -/
theorem neptuneVestaT5_valid : PoseidonParams.neptuneVestaT5.Valid :=
  PoseidonParams.mkNeptuneParams_valid_t5 4 56 255 (by decide) (by decide) (by decide)

/-- `poseidonPerm PoseidonParams.neptuneVestaT5` is a bijection on `Vector Pasta.VestaScalar 5`. -/
theorem neptuneVestaT5_bijective :
    Function.Bijective (poseidonPerm PoseidonParams.neptuneVestaT5) :=
  poseidonPerm_bijective neptuneVestaT5_valid

end Lurk
