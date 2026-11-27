module

public import Mathlib.Tactic.ReduceModChar
public import Std.WP
public import LurkProofs.PastaField

/-!
# Formal verification of `sqrt`, `sqrtCanonical`, `isSquare`, and Tonelli-Shanks on Pasta fields

Proves full soundness, completeness, and uniqueness of the square-root family in
`Lurk/Field/Pasta.lean` (`powTMinus1Div2`, `rootTable`, `mulRootPow`, `tonelliDlog`, `sqrt`,
`sqrtCanonical`, `isSquare`) for both `PallasFp` (modulus `Pasta.p`) and `VestaFp` (modulus
`Pasta.q`), closing the `sqrt` verification gap in AUD-31.

All loop invariants (`rootTable`, `mulRootPow` via `Std.WP` `vcgen`), divide-and-conquer discrete
log (`tonelliDlog`), Euler's criterion, and canonical even-root uniqueness are proved **once** over
the proof-side `TonelliSqrtModel` (`D87`), then specialized to `PallasFp` and `VestaFp` as thin
wrappers.
-/

set_option experimental.vcgen true

@[expose] public section

open scoped Std.WP

namespace Lurk

/-! ## Generic arithmetic, bit-twiddling, and `ZMod` helpers -/

private theorem limbs4_toNat_mod_two (l : Limbs4) : l.toNat % 2 = l.l0.toNat % 2 := by
  unfold Limbs4.toNat
  omega

private theorem uint64_and_one_toNat (w : UInt64) : (w &&& 1).toNat = w.toNat % 2 := by
  rw [UInt64.toNat_and, show (1 : UInt64).toNat = 1 from rfl, Nat.and_one_is_mod]

private theorem uint64_and_one_eq_zero_iff (w : UInt64) :
    ((w &&& 1) == 0) = true ↔ w.toNat % 2 = 0 := by
  rw [beq_iff_eq, ← UInt64.toNat_inj, uint64_and_one_toNat]
  rfl

private theorem uint64_and_one_ne_zero_iff (w : UInt64) :
    ((w &&& 1) != 0) = true ↔ w.toNat % 2 = 1 := by
  simp only [bne_iff_ne, ne_eq, ← UInt64.toNat_inj, uint64_and_one_toNat]
  change w.toNat % 2 ≠ 0 ↔ w.toNat % 2 = 1
  omega

private theorem uint32_and_one_toNat (w : UInt32) : (w &&& 1).toNat = w.toNat % 2 := by
  rw [UInt32.toNat_and, show (1 : UInt32).toNat = 1 from rfl, Nat.and_one_is_mod]

private theorem uint32_shr_one_toNat (w : UInt32) : (w >>> 1).toNat = w.toNat / 2 := by
  rw [UInt32.toNat_shiftRight, show (1 : UInt32).toNat % 32 = 1 from rfl,
    Nat.shiftRight_eq_div_pow, pow_one]

private theorem uint32_or_shl_toNat {eLo eHi : UInt32} {m r : ℕ}
    (hmr : m + r ≤ 32) (hLo : eLo.toNat < 2 ^ m) (hHi : eHi.toNat < 2 ^ r) :
    (eLo ||| (eHi <<< m.toUInt32)).toNat = eLo.toNat + eHi.toNat * 2 ^ m := by
  by_cases hm_eq : m = 32
  · subst hm_eq
    have hr0 : r = 0 := by omega
    subst hr0
    have hHi0 : eHi = 0 := UInt32.toNat_inj.mp (by change eHi.toNat = 0; omega)
    subst hHi0
    simp
  · have hm_lt : m < 32 := by omega
    have hshl_toNat : (eHi <<< m.toUInt32).toNat = eHi.toNat * 2 ^ m := by
      rw [UInt32.toNat_shiftLeft]
      have hm_mod : m.toUInt32.toNat % 32 = m := by simp [Nat.toUInt32]; omega
      rw [hm_mod, Nat.shiftLeft_eq]
      have hprod_lt : eHi.toNat * 2 ^ m < 2 ^ 32 := by
        calc eHi.toNat * 2 ^ m < 2 ^ r * 2 ^ m :=
              Nat.mul_lt_mul_of_pos_right hHi (Nat.two_pow_pos m)
          _ = 2 ^ (r + m) := (Nat.pow_add 2 r m).symm
          _ ≤ 2 ^ 32 := Nat.pow_le_pow_right (by omega) (by omega)
      exact Nat.mod_eq_of_lt hprod_lt
    rw [UInt32.toNat_or, hshl_toNat, Nat.or_comm, Nat.mul_comm eHi.toNat (2 ^ m),
      ← Nat.two_pow_add_eq_or_of_lt hLo eHi.toNat, Nat.add_comm, Nat.mul_comm]

private theorem zmod_sq_eq_one_iff {p : ℕ} [Fact (Nat.Prime p)] {x : ZMod p} :
    x ^ 2 = 1 ↔ x = 1 ∨ x = -1 := by
  constructor
  · intro h
    have hmul : (x - 1) * (x + 1) = 0 := by linear_combination h
    rcases mul_eq_zero.mp hmul with h1 | h2
    · exact Or.inl (sub_eq_zero.mp h1)
    · exact Or.inr (eq_neg_of_add_eq_zero_left h2)
  · rintro (rfl | rfl) <;> ring

private theorem zmod_sq_eq_sq_iff {p : ℕ} [Fact (Nat.Prime p)] {x y : ZMod p} :
    x * x = y * y ↔ x = y ∨ x = -y := by
  constructor
  · intro h
    have hmul : (x - y) * (x + y) = 0 := by linear_combination h
    rcases mul_eq_zero.mp hmul with h1 | h2
    · exact Or.inl (sub_eq_zero.mp h1)
    · exact Or.inr (eq_neg_of_add_eq_zero_left h2)
  · rintro (rfl | rfl) <;> ring

private theorem range_toList_length (n : ℕ) : (ForIn.toList ([:n] : Std.Legacy.Range)).length = n := by
  simp

/-! ## Shared Tonelli-Shanks square-root proof model (`TonelliSqrtModel`) -/

/-- Proof-side abstraction of 2-adicity-32 divide-and-conquer Tonelli-Shanks square roots over a
`FieldModel F` (`PallasFp`, `VestaFp`), keeping all runtime definitions in `Lurk/Field/Pasta.lean`
concrete and untouched (`D4`, `D40`, `D75`, `D87`). -/
structure TonelliSqrtModel (F : Type) [FieldModel F] [BEq F] [LawfulBEq F] where
  primeP : Fact (Nat.Prime (FieldModel.modulus F))
  p_odd : FieldModel.modulus F % 2 = 1
  t_decomp :
    1 + ((FieldModel.modulus F - 1) / 2 ^ 32 - 1) / 2 +
      ((FieldModel.modulus F - 1) / 2 ^ 32 - 1) / 2 =
    (FieldModel.modulus F - 1) / 2 ^ 32
  t_mul_pow : (FieldModel.modulus F - 1) / 2 ^ 32 * 2 ^ 31 = (FieldModel.modulus F - 1) / 2
  two_mul_half : 2 * ((FieldModel.modulus F - 1) / 2) = FieldModel.modulus F - 1
  toZMod : F → ZMod (FieldModel.modulus F)
  toZMod_eq : ∀ x : F, toZMod x = (FieldModel.toNat x : ZMod (FieldModel.modulus F))
  toZMod_injective : Function.Injective toZMod
  toZMod_zero : toZMod 0 = 0
  toZMod_one : toZMod 1 = 1
  toZMod_mul : ∀ a b : F, toZMod (a * b) = toZMod a * toZMod b
  toZMod_neg : ∀ a : F, toZMod (-a) = -toZMod a
  zeroF : F
  oneF : F
  mulF : F → F → F
  negF : F → F
  zeroF_eq : zeroF = 0
  oneF_eq : oneF = 1
  mulF_eq : ∀ a b : F, mulF a b = a * b
  negF_eq : ∀ a : F, negF a = -a
  sqr : F → F
  toZMod_sqr : ∀ a : F, toZMod (sqr a) = toZMod a ^ 2
  sqrN : F → ℕ → F
  toZMod_sqrN : ∀ a n, toZMod (sqrN a n) = toZMod a ^ (2 ^ n)
  toLimbs4 : F → Limbs4
  toLimbs4_toNat : ∀ x : F, (toLimbs4 x).toNat = FieldModel.toNat x
  isEven : F → Bool
  isEven_eq : ∀ x : F, isEven x = ((toLimbs4 x).l0 &&& 1 == 0)
  isOdd : F → Bool
  isOdd_eq : ∀ x : F, isOdd x = ((toLimbs4 x).l0 &&& 1 != 0)
  rootOfUnity : F
  rootOfUnity_pow_2_31 : toZMod rootOfUnity ^ (2 ^ 31) = -1
  powTMinus1Div2 : F → F
  toZMod_powTMinus1Div2 :
    ∀ a : F, toZMod (powTMinus1Div2 a) = toZMod a ^ (((FieldModel.modulus F - 1) / 2 ^ 32 - 1) / 2)
  rootTable : Array F
  rootTable_eq :
    rootTable = Id.run do
      let mut arr := Array.mkEmpty 32
      let mut cur := rootOfUnity
      for _ in [:32] do
        arr := arr.push cur
        cur := sqr cur
      return arr
  mulRootPow : F → ℕ → UInt32 → ℕ → F
  mulRootPow_eq :
    ∀ acc startIdx e nBits,
      mulRootPow acc startIdx e nBits = Id.run do
        let mut res := acc
        let mut bits := e
        let mut idx := startIdx
        for _ in [:nBits] do
          if bits == 0 then break
          if (bits &&& 1) != 0 then
            res := mulF res (rootTable.getD idx oneF)
          bits := bits >>> 1
          idx := idx + 1
        return res
  tonelliDlog : F → ℕ → UInt32
  tonelliDlog_eq :
    ∀ b k,
      tonelliDlog b k =
        if _hk : k ≤ 1 then
          if k == 0 || b == oneF then 0 else 1
        else if b == oneF then 0
        else
          let m := k / 2
          let r := k - m
          let bHi := sqrN b r
          let eLo := tonelliDlog bHi m
          let b' := if eLo == 0 then b else mulRootPow b (32 - k) eLo m
          let eHi := tonelliDlog b' r
          eLo ||| (eHi <<< m.toUInt32)
  sqrt : F → Option F
  sqrt_eq :
    ∀ a : F,
      sqrt a =
        if a == zeroF then some zeroF
        else
          let w := powTMinus1Div2 a
          let x := mulF a w
          let b := mulF x w
          if b == oneF then
            if sqr x == a then some x else none
          else
            let e := tonelliDlog b 31
            let y := mulRootPow x 0 e 31
            if sqr y == a then some y else none
  sqrtCanonical : F → Option F
  sqrtCanonical_eq :
    ∀ a : F,
      sqrtCanonical a =
        match sqrt a with
        | none => none
        | some y => some (if isEven y then y else negF y)
  isSquare : F → Bool
  isSquare_eq : ∀ a : F, isSquare a = (sqrt a).isSome

namespace TonelliSqrtModel

variable {F : Type} [FieldModel F] [BEq F] [LawfulBEq F] (M : TonelliSqrtModel F)

theorem sqr_eq_mul_self (a : F) : M.sqr a = a * a :=
  M.toZMod_injective (by rw [M.toZMod_sqr, M.toZMod_mul, sq])

theorem toZMod_pow_nat (a : F) (n : ℕ) : M.toZMod (a ^ n) = M.toZMod a ^ n := by
  induction n with
  | zero => rw [pow_zero, pow_zero]; exact M.toZMod_one
  | succ k ih => rw [pow_succ, pow_succ, M.toZMod_mul, ih]

theorem isEven_iff (x : F) : M.isEven x = true ↔ FieldModel.toNat x % 2 = 0 := by
  rw [M.isEven_eq, uint64_and_one_eq_zero_iff, ← limbs4_toNat_mod_two, M.toLimbs4_toNat]

theorem isOdd_iff (x : F) : M.isOdd x = true ↔ FieldModel.toNat x % 2 = 1 := by
  rw [M.isOdd_eq, uint64_and_one_ne_zero_iff, ← limbs4_toNat_mod_two, M.toLimbs4_toNat]

theorem isOdd_eq_not_isEven (x : F) : M.isOdd x = !M.isEven x := by
  cases he : M.isEven x
  · simp only [Bool.not_false]
    have hne : FieldModel.toNat x % 2 ≠ 0 := fun h => by
      have := (M.isEven_iff x).mpr h
      rw [he] at this; cases this
    exact (M.isOdd_iff x).mpr (by omega)
  · simp only [Bool.not_true]
    have h0 := (M.isEven_iff x).mp he
    cases ho : M.isOdd x
    · rfl
    · have h1 := (M.isOdd_iff x).mp ho
      omega

theorem toNat_neg_of_ne_zero (_M : TonelliSqrtModel F) {x : F} (hx : x ≠ 0) :
    FieldModel.toNat (-x) = FieldModel.modulus F - FieldModel.toNat x := by
  have hx_pos : 0 < FieldModel.toNat x := by
    have hne : FieldModel.toNat x ≠ 0 := mt FieldModel.toNat_eq_zero.mp hx
    omega
  have hx_lt : FieldModel.toNat x < FieldModel.modulus F := FieldModel.toNat_lt x
  rw [FieldModel.toNat_neg, Nat.mod_eq_of_lt (by omega)]

theorem toNat_neg_mod_two_of_ne_zero (M : TonelliSqrtModel F) {x : F} (hx : x ≠ 0) :
    FieldModel.toNat (-x) % 2 = 1 - FieldModel.toNat x % 2 := by
  rw [M.toNat_neg_of_ne_zero hx]
  have hp_odd := M.p_odd
  have hx_lt : FieldModel.toNat x < FieldModel.modulus F := FieldModel.toNat_lt x
  omega

theorem isEven_neg_of_isEven_false {x : F} (hx : M.isEven x = false) :
    M.isEven (-x) = true := by
  have hodd : FieldModel.toNat x % 2 = 1 := by
    have hne : FieldModel.toNat x % 2 ≠ 0 := fun h0 => by
      have := (M.isEven_iff x).mpr h0
      rw [hx] at this; cases this
    omega
  have hx_ne : x ≠ 0 := by
    intro h0
    subst h0
    rw [FieldModel.toNat_zero] at hodd
    omega
  rw [M.isEven_iff, M.toNat_neg_mod_two_of_ne_zero hx_ne, hodd]

theorem rootOfUnity_pow_2_32 : M.toZMod M.rootOfUnity ^ (2 ^ 32) = 1 := by
  have h : (2 ^ 32 : ℕ) = 2 ^ 31 * 2 := by norm_num
  rw [h, pow_mul, M.rootOfUnity_pow_2_31]
  ring

theorem powTMinus1Div2_eq_pow (a : F) :
    M.powTMinus1Div2 a = a ^ (((FieldModel.modulus F - 1) / 2 ^ 32 - 1) / 2) :=
  M.toZMod_injective (by rw [M.toZMod_powTMinus1Div2, M.toZMod_pow_nat])

/-- Loop verification of `rootTable` via `Std.WP` `vcgen` (zero `__do_jp` copy-pasting). -/
theorem rootTable_spec :
    M.rootTable.size = 32 ∧
      ∀ i < 32, M.toZMod (M.rootTable.getD i 1) = M.toZMod M.rootOfUnity ^ (2 ^ i) := by
  rw [M.rootTable_eq]
  suffices h :
      Std.WP.Triple
        ((do
          let mut arr := Array.mkEmpty 32
          let mut cur := M.rootOfUnity
          for _ in [:32] do
            arr := arr.push cur
            cur := M.sqr cur
          return arr) : Id (Array F))
        True
        (fun arr =>
          arr.size = 32 ∧
            ∀ i < 32, M.toZMod (arr.getD i 1) = M.toZMod M.rootOfUnity ^ (2 ^ i))
        Std.WP.EStackEnd.mk by
    exact h.le_wp trivial
  vcgen invariants
    · fun pref _suff st =>
        st.1.size = pref.length ∧
        M.toZMod st.2 = M.toZMod M.rootOfUnity ^ (2 ^ pref.length) ∧
        ∀ i < pref.length, M.toZMod (st.1.getD i 1) = M.toZMod M.rootOfUnity ^ (2 ^ i)
  · simp [arr]
  · simp [cur]
  · simp_all
  · rename_i a b hinv
    simpa [range_toList_length] using hinv.1
  · rename_i a b hinv i hi
    have hsz : a.size = 32 := by simpa [range_toList_length] using hinv.1
    have hg := hinv.2.2 i (by simpa [range_toList_length] using hi)
    simpa [Array.getD_eq_getD_getElem?, hsz, hi] using hg
  · rename_i pref _cur _suff _h a b hinv
    obtain ⟨hsz, hcur, hget⟩ := hinv
    dsimp only at hsz hcur hget ⊢
    refine ⟨by simp [arr, hsz], ?_, ?_⟩
    · dsimp only [cur]
      rw [M.toZMod_sqr, hcur, ← pow_mul, ← pow_succ]
      simp
    · intro i hi
      simp only [List.length_append, List.length_singleton] at hi
      dsimp only [arr]
      by_cases hilt : i < a.size
      · have hpi : i < pref.length := hsz ▸ hilt
        have hg := hget i hpi
        simp only [hilt, ↓reduceDIte] at hg
        have hlt' : i < (a.push b).size := by simp; omega
        simp only [hlt', ↓reduceDIte]
        change M.toZMod (a.push b)[i] = _
        rw [Array.getElem_push_lt hilt]
        exact hg
      · have hieq : i = a.size := by omega
        have hlt' : i < (a.push b).size := by simp; omega
        simp only [hlt', ↓reduceDIte]
        change M.toZMod (a.push b)[i] = _
        subst hieq
        rw [Array.getElem_push_eq, hsz]
        exact hcur

theorem rootTable_size : M.rootTable.size = 32 :=
  M.rootTable_spec.1

theorem toZMod_rootTable_getD {i : ℕ} (hi : i < 32) :
    M.toZMod (M.rootTable.getD i 1) = M.toZMod M.rootOfUnity ^ (2 ^ i) :=
  M.rootTable_spec.2 i hi

/-- Loop verification of `mulRootPow` (including early `break` / `ForInStep.done`) via `Std.WP`
`vcgen` (zero `__do_jp` references). -/
theorem toZMod_mulRootPow (acc : F) (startIdx : ℕ) (e : UInt32) (nBits : ℕ)
    (h : startIdx + nBits ≤ 32) :
    M.toZMod (M.mulRootPow acc startIdx e nBits) =
      M.toZMod acc * (M.toZMod M.rootOfUnity ^ (2 ^ startIdx)) ^ (e.toNat % 2 ^ nBits) := by
  rw [M.mulRootPow_eq]
  have hmul : ∀ a b : F, M.mulF a b = a * b := M.mulF_eq
  have hone : M.oneF = 1 := M.oneF_eq
  simp only [hmul, hone]
  suffices htr :
      Std.WP.Triple
        ((do
          let mut res := acc
          let mut bits := e
          let mut idx := startIdx
          for _ in [:nBits] do
            if bits == 0 then break
            if (bits &&& 1) != 0 then
              res := res * M.rootTable.getD idx 1
            bits := bits >>> 1
            idx := idx + 1
          return res) : Id F)
        True
        (fun res =>
          M.toZMod res =
            M.toZMod acc * (M.toZMod M.rootOfUnity ^ (2 ^ startIdx)) ^ (e.toNat % 2 ^ nBits))
        Std.WP.EStackEnd.mk by
    exact htr.le_wp trivial
  vcgen invariants
    · fun _pref suff st =>
        st.2.2 ≤ 32 ∧
        st.2.2 + suff.length ≤ 32 ∧
        M.toZMod st.1 * (M.toZMod M.rootOfUnity ^ (2 ^ st.2.2)) ^ (st.2.1.toNat % 2 ^ suff.length) =
          M.toZMod acc * (M.toZMod M.rootOfUnity ^ (2 ^ startIdx)) ^ (e.toNat % 2 ^ nBits)
  · dsimp only; omega
  · dsimp only; rw [range_toList_length]; exact h
  · dsimp only; rw [range_toList_length]
  · rename_i r b i hinv
    simpa [Nat.mod_one] using hinv.2.2
  · rename_i _pref _cur _suff _h r bits0 idx0 hinv hzero
    have hb0 : bits0 = 0 := beq_iff_eq.mp hzero
    subst hb0
    exact ⟨hinv.1, by simpa using hinv.1, by simpa using hinv.2.2⟩
  · rename_i _pref _cur suff _h r bits0 idx0 hinv _hne hbit
    obtain ⟨hidx_le, hrem_le, hmul⟩ := hinv
    dsimp only at hidx_le hrem_le hmul ⊢
    simp only [List.length_cons] at hrem_le hmul
    have hidx_lt : idx0 < 32 := by omega
    have hodd : bits0.toNat % 2 = 1 := by
      have hne : (bits0 &&& 1).toNat ≠ 0 := fun hz =>
        by
          have heq : (bits0 &&& 1) = 0 := UInt32.toNat_inj.mp hz
          simp [heq] at hbit
      rw [uint32_and_one_toNat] at hne
      omega
    have hmod_decomp :
        bits0.toNat % 2 + 2 * ((bits0 >>> 1).toNat % 2 ^ suff.length) =
          bits0.toNat % 2 ^ (suff.length + 1) := by
      rw [uint32_shr_one_toNat, pow_succ', Nat.mod_mul]
    have hpow_succ : M.toZMod M.rootOfUnity ^ (2 ^ (idx0 + 1)) =
        (M.toZMod M.rootOfUnity ^ (2 ^ idx0)) ^ 2 := by
      rw [← pow_mul, ← pow_succ]
    refine ⟨by dsimp only [idx]; omega, by dsimp only [idx]; omega, ?_⟩
    dsimp only [res, bits, idx]
    rw [M.toZMod_mul, M.toZMod_rootTable_getD hidx_lt, hpow_succ, ← pow_mul,
      mul_assoc, ← pow_succ']
    have hexp : 2 * ((bits0 >>> 1).toNat % 2 ^ suff.length) + 1 =
        bits0.toNat % 2 ^ (suff.length + 1) := by omega
    rw [hexp]
    exact hmul
  · rename_i _pref _cur suff _h r bits0 idx0 hinv _hne hbit
    obtain ⟨hidx_le, hrem_le, hmul⟩ := hinv
    dsimp only at hidx_le hrem_le hmul ⊢
    simp only [List.length_cons] at hrem_le hmul
    have heven : bits0.toNat % 2 = 0 := by
      have h0 : (bits0 &&& 1) = 0 := by
        by_contra hne
        exact hbit (bne_iff_ne.mpr hne)
      have h' := congrArg UInt32.toNat h0
      rw [uint32_and_one_toNat] at h'
      exact h'
    have hmod_decomp :
        bits0.toNat % 2 + 2 * ((bits0 >>> 1).toNat % 2 ^ suff.length) =
          bits0.toNat % 2 ^ (suff.length + 1) := by
      rw [uint32_shr_one_toNat, pow_succ', Nat.mod_mul]
    have hpow_succ : M.toZMod M.rootOfUnity ^ (2 ^ (idx0 + 1)) =
        (M.toZMod M.rootOfUnity ^ (2 ^ idx0)) ^ 2 := by
      rw [← pow_mul, ← pow_succ]
    refine ⟨by dsimp only [idx]; omega, by dsimp only [idx]; omega, ?_⟩
    dsimp only [bits, idx]
    rw [hpow_succ, ← pow_mul]
    have hexp : 2 * ((bits0 >>> 1).toNat % 2 ^ suff.length) =
        bits0.toNat % 2 ^ (suff.length + 1) := by omega
    rw [hexp]
    exact hmul

theorem tonelliDlog_spec (b : F) (k : ℕ) (hk : k ≤ 32) (hb : M.toZMod b ^ (2 ^ k) = 1) :
    (M.tonelliDlog b k).toNat < 2 ^ k ∧
      M.toZMod b * (M.toZMod M.rootOfUnity ^ (2 ^ (32 - k))) ^ (M.tonelliDlog b k).toNat = 1 := by
  have : Fact (Nat.Prime (FieldModel.modulus F)) := M.primeP
  induction k using Nat.strongRecOn generalizing b with
  | ind k ih =>
    rw [M.tonelliDlog_eq, M.oneF_eq]
    by_cases hk1 : k ≤ 1
    · simp only [hk1, ↓reduceDIte]
      by_cases hk0 : k = 0
      · subst hk0
        simp only [beq_self_eq_true, Bool.true_or, ↓reduceIte]
        rw [pow_zero, pow_one] at hb
        refine ⟨by decide, ?_⟩
        change M.toZMod b * _ ^ 0 = 1
        rw [pow_zero, mul_one, hb]
      · have hk_eq : k = 1 := by omega
        subst hk_eq
        simp only [show (1 == 0) = false by decide, Bool.false_or]
        by_cases hb1 : (b == 1) = true
        · simp only [hb1, ↓reduceIte]
          have hbe : b = 1 := beq_iff_eq.mp hb1
          subst hbe
          refine ⟨by decide, ?_⟩
          change M.toZMod 1 * _ ^ 0 = 1
          rw [M.toZMod_one, pow_zero, mul_one]
        · simp only [hb1, Bool.false_eq_true, ↓reduceIte]
          have hbne : M.toZMod b ≠ 1 := fun heq =>
            hb1 (beq_iff_eq.mpr (M.toZMod_injective (by rw [heq, M.toZMod_one])))
          rw [pow_one] at hb
          rcases zmod_sq_eq_one_iff.mp hb with h1 | hm1
          · exact absurd h1 hbne
          · refine ⟨by decide, ?_⟩
            change M.toZMod b * (M.toZMod M.rootOfUnity ^ (2 ^ 31)) ^ 1 = 1
            rw [pow_one, M.rootOfUnity_pow_2_31, hm1]
            ring
    · simp only [hk1, ↓reduceDIte]
      by_cases hb1 : (b == 1) = true
      · simp only [hb1, ↓reduceIte]
        have hbe : b = 1 := beq_iff_eq.mp hb1
        subst hbe
        refine ⟨Nat.two_pow_pos k, ?_⟩
        change M.toZMod 1 * _ ^ 0 = 1
        rw [M.toZMod_one, pow_zero, mul_one]
      · simp only [hb1, Bool.false_eq_true, ↓reduceIte]
        set m := k / 2
        set r := k - m
        have hm_lt : m < k := by omega
        have hr_lt : r < k := by omega
        set bHi := M.sqrN b r
        have hbHi_pow : M.toZMod bHi ^ (2 ^ m) = 1 := by
          dsimp only [bHi]
          rw [M.toZMod_sqrN, ← pow_mul, ← pow_add, show r + m = k by omega, hb]
        obtain ⟨heLo_lt, heLo_eq⟩ := ih m hm_lt bHi (by omega) hbHi_pow
        set eLo := M.tonelliDlog bHi m
        set b' := if eLo == 0 then b else M.mulRootPow b (32 - k) eLo m
        have hb'_eq : M.toZMod b' =
            M.toZMod b * (M.toZMod M.rootOfUnity ^ (2 ^ (32 - k))) ^ eLo.toNat := by
          dsimp only [b']
          by_cases h0 : (eLo == 0) = true
          · simp only [h0, ↓reduceIte]
            have he0 : eLo.toNat = 0 := by
              have := beq_iff_eq.mp h0; rw [this]; rfl
            rw [he0, pow_zero, mul_one]
          · simp only [h0, Bool.false_eq_true, ↓reduceIte]
            rw [M.toZMod_mulRootPow b (32 - k) eLo m (by omega), Nat.mod_eq_of_lt heLo_lt]
        have hb'_pow : M.toZMod b' ^ (2 ^ r) = 1 := by
          rw [hb'_eq, mul_pow, ← pow_mul, ← pow_mul,
            show 2 ^ (32 - k) * (eLo.toNat * 2 ^ r) = 2 ^ (32 - m) * eLo.toNat by
              calc 2 ^ (32 - k) * (eLo.toNat * 2 ^ r) = (2 ^ (32 - k) * 2 ^ r) * eLo.toNat := by ring
                _ = 2 ^ (32 - k + r) * eLo.toNat := by rw [← pow_add]
                _ = 2 ^ (32 - m) * eLo.toNat := by congr 2; omega,
            pow_mul]
          have hbHi_val : M.toZMod b ^ (2 ^ r) = M.toZMod bHi := (M.toZMod_sqrN b r).symm
          rw [hbHi_val]
          exact heLo_eq
        obtain ⟨heHi_lt, heHi_eq⟩ := ih r hr_lt b' (by omega) hb'_pow
        set eHi := M.tonelliDlog b' r
        have hcomb : (eLo ||| (eHi <<< m.toUInt32)).toNat = eLo.toNat + eHi.toNat * 2 ^ m :=
          uint32_or_shl_toNat (by omega) heLo_lt heHi_lt
        refine ⟨?_, ?_⟩
        · rw [hcomb]
          calc eLo.toNat + eHi.toNat * 2 ^ m
              < 2 ^ m + eHi.toNat * 2 ^ m := Nat.add_lt_add_right heLo_lt _
            _ = (1 + eHi.toNat) * 2 ^ m := by ring
            _ ≤ 2 ^ r * 2 ^ m := Nat.mul_le_mul_right _ (by omega)
            _ = 2 ^ (r + m) := (pow_add 2 r m).symm
            _ = 2 ^ k := by rw [show r + m = k by omega]
        · rw [hcomb, pow_add, ← mul_assoc, ← hb'_eq, ← pow_mul,
            show 2 ^ (32 - k) * (eHi.toNat * 2 ^ m) = 2 ^ (32 - r) * eHi.toNat by
              calc 2 ^ (32 - k) * (eHi.toNat * 2 ^ m) = (2 ^ (32 - k) * 2 ^ m) * eHi.toNat := by ring
                _ = 2 ^ (32 - k + m) * eHi.toNat := by rw [← pow_add]
                _ = 2 ^ (32 - r) * eHi.toNat := by congr 2; omega,
            pow_mul]
          exact heHi_eq

theorem sqrt_zero : M.sqrt 0 = some 0 := by
  rw [M.sqrt_eq, M.zeroF_eq]
  simp

theorem sqrt_sound {a r : F} (h : M.sqrt a = some r) : r * r = a := by
  rw [M.sqrt_eq] at h
  simp only [M.zeroF_eq, M.oneF_eq, M.mulF_eq] at h
  by_cases ha : (a == 0) = true
  · simp only [ha, ↓reduceIte, Option.some.injEq] at h
    have ha0 : a = 0 := beq_iff_eq.mp ha
    subst h ha0
    exact mul_zero 0
  · simp only [ha, Bool.false_eq_true, ↓reduceIte] at h
    generalize M.powTMinus1Div2 a = w at h
    generalize a * w = x at h
    generalize x * w = b at h
    by_cases hb1 : (b == 1) = true
    · simp only [hb1, ↓reduceIte] at h
      by_cases hsq : (M.sqr x == a) = true
      · simp only [hsq, ↓reduceIte, Option.some.injEq] at h
        subst h
        rw [← M.sqr_eq_mul_self]
        exact beq_iff_eq.mp hsq
      · simp only [hsq, Bool.false_eq_true, ↓reduceIte] at h
        cases h
    · simp only [hb1, Bool.false_eq_true, ↓reduceIte] at h
      generalize M.tonelliDlog b 31 = e at h
      generalize M.mulRootPow x 0 e 31 = y at h
      by_cases hsq : (M.sqr y == a) = true
      · simp only [hsq, ↓reduceIte, Option.some.injEq] at h
        subst h
        rw [← M.sqr_eq_mul_self]
        exact beq_iff_eq.mp hsq
      · simp only [hsq, Bool.false_eq_true, ↓reduceIte] at h
        cases h

theorem sqrt_complete_of_euler {a : F}
    (ha : a = 0 ∨ a ^ ((FieldModel.modulus F - 1) / 2) = 1) : (M.sqrt a).isSome = true := by
  rcases ha with rfl | heuler
  · rw [M.sqrt_zero]; rfl
  · by_cases ha0 : (a == 0) = true
    · rw [M.sqrt_eq, M.zeroF_eq]; simp only [ha0, ↓reduceIte, Option.isSome_some]
    · rw [M.sqrt_eq]
      simp only [M.zeroF_eq, M.oneF_eq, M.mulF_eq, ha0, Bool.false_eq_true, ↓reduceIte]
      set w := M.powTMinus1Div2 a
      set x := a * w
      set b := x * w
      have hw := M.toZMod_powTMinus1Div2 a
      have hx : M.toZMod x = M.toZMod a * M.toZMod w := M.toZMod_mul a w
      have hb : M.toZMod b = M.toZMod x * M.toZMod w := M.toZMod_mul x w
      have hx_sq : M.toZMod x ^ 2 = M.toZMod a * M.toZMod b := by rw [hb, hx]; ring
      have hb_pow_t : M.toZMod b = M.toZMod a ^ ((FieldModel.modulus F - 1) / 2 ^ 32) := by
        rw [hb, hx, hw]
        calc M.toZMod a * M.toZMod a ^ (((FieldModel.modulus F - 1) / 2 ^ 32 - 1) / 2) *
              M.toZMod a ^ (((FieldModel.modulus F - 1) / 2 ^ 32 - 1) / 2)
            = M.toZMod a ^ (1 + ((FieldModel.modulus F - 1) / 2 ^ 32 - 1) / 2 +
                ((FieldModel.modulus F - 1) / 2 ^ 32 - 1) / 2) := by
              rw [pow_add, pow_add, pow_one]
          _ = M.toZMod a ^ ((FieldModel.modulus F - 1) / 2 ^ 32) := by rw [M.t_decomp]
      have hb_order : M.toZMod b ^ (2 ^ 31) = 1 := by
        rw [hb_pow_t, ← pow_mul, M.t_mul_pow, ← M.toZMod_pow_nat, heuler, M.toZMod_one]
      by_cases hb1 : (b == 1) = true
      · simp only [hb1, ↓reduceIte]
        have hb_eq : M.toZMod b = 1 := by
          have := beq_iff_eq.mp hb1; rw [this, M.toZMod_one]
        have hsqr : M.sqr x = a :=
          M.toZMod_injective (by rw [M.toZMod_sqr, hx_sq, hb_eq, mul_one])
        simp [hsqr]
      · simp only [hb1, Bool.false_eq_true, ↓reduceIte]
        obtain ⟨he_lt, he_eq⟩ := M.tonelliDlog_spec b 31 (by omega) hb_order
        set e := M.tonelliDlog b 31
        set y := M.mulRootPow x 0 e 31
        have hy : M.toZMod y = M.toZMod x * M.toZMod M.rootOfUnity ^ e.toNat := by
          dsimp only [y]
          rw [M.toZMod_mulRootPow x 0 e 31 (by omega), pow_zero, pow_one, Nat.mod_eq_of_lt he_lt]
        have hy_sq : M.toZMod y ^ 2 = M.toZMod a := by
          rw [hy, mul_pow, hx_sq, mul_assoc, ← pow_mul, mul_comm e.toNat 2, pow_mul]
          have h32 : (2 ^ (32 - 31) : ℕ) = 2 := by norm_num
          rw [h32] at he_eq
          rw [he_eq, mul_one]
        have hsqr : M.sqr y = a := M.toZMod_injective (by rw [M.toZMod_sqr, hy_sq])
        simp [hsqr]

theorem exists_sq_iff_euler (M : TonelliSqrtModel F) (a : F) :
    (∃ y : F, y * y = a) ↔ a = 0 ∨ a ^ ((FieldModel.modulus F - 1) / 2) = 1 := by
  have : Fact (Nat.Prime (FieldModel.modulus F)) := M.primeP
  constructor
  · rintro ⟨y, rfl⟩
    by_cases hy : y = 0
    · left; subst hy; exact mul_zero 0
    · right
      apply M.toZMod_injective
      rw [M.toZMod_pow_nat, M.toZMod_mul, ← sq, ← pow_mul, M.toZMod_one, M.two_mul_half]
      have hy_ne : M.toZMod y ≠ 0 := fun hz =>
        hy (M.toZMod_injective (by rw [hz, M.toZMod_zero]))
      exact ZMod.pow_card_sub_one_eq_one hy_ne
  · intro heuler
    have hsome := M.sqrt_complete_of_euler heuler
    cases hs : M.sqrt a with
    | none => rw [hs] at hsome; cases hsome
    | some r => exact ⟨r, M.sqrt_sound hs⟩

theorem sqrt_isSome_iff (a : F) : (M.sqrt a).isSome = true ↔ ∃ y : F, y * y = a := by
  constructor
  · intro h
    cases hs : M.sqrt a with
    | none => rw [hs] at h; cases h
    | some r => exact ⟨r, M.sqrt_sound hs⟩
  · intro hex
    exact M.sqrt_complete_of_euler ((M.exists_sq_iff_euler a).mp hex)

theorem isSquare_iff (a : F) : M.isSquare a = true ↔ ∃ y : F, y * y = a := by
  rw [M.isSquare_eq]; exact M.sqrt_isSome_iff a

theorem sqrt_eq_none_iff (a : F) : M.sqrt a = none ↔ ∀ y : F, y * y ≠ a := by
  cases hs : M.sqrt a with
  | none =>
    simp only [true_iff]
    intro y hy
    have hsome := (M.sqrt_isSome_iff a).mpr ⟨y, hy⟩
    rw [hs] at hsome; cases hsome
  | some r =>
    simp only [Option.some_ne_none, false_iff, not_forall, not_not]
    exact ⟨r, M.sqrt_sound hs⟩

theorem sqrtCanonical_zero : M.sqrtCanonical 0 = some 0 := by
  rw [M.sqrtCanonical_eq, M.sqrt_zero]
  have h0 : M.isEven 0 = true := by rw [M.isEven_iff, FieldModel.toNat_zero]
  simp [h0]

theorem sqrtCanonical_sound {a r : F} (h : M.sqrtCanonical a = some r) :
    r * r = a ∧ FieldModel.toNat r % 2 = 0 := by
  rw [M.sqrtCanonical_eq] at h
  cases hs : M.sqrt a with
  | none => rw [hs] at h; cases h
  | some y =>
    rw [hs] at h
    dsimp only at h
    rw [M.negF_eq] at h
    injection h with hr
    subst hr
    have hy : y * y = a := M.sqrt_sound hs
    cases he : M.isEven y
    · simp only [Bool.false_eq_true, ↓reduceIte]
      refine ⟨?_, (M.isEven_iff _).mp (M.isEven_neg_of_isEven_false he)⟩
      exact M.toZMod_injective (by rw [M.toZMod_mul, M.toZMod_neg, neg_mul_neg, ← M.toZMod_mul, hy])
    · simp only [↓reduceIte]
      exact ⟨hy, (M.isEven_iff y).mp he⟩

theorem sqrtCanonical_isSome_iff (a : F) :
    (M.sqrtCanonical a).isSome = true ↔ ∃ y : F, y * y = a := by
  rw [M.sqrtCanonical_eq]
  cases hs : M.sqrt a with
  | none =>
    simp only [Option.isSome_none, Bool.false_eq_true, false_iff, not_exists]
    exact (M.sqrt_eq_none_iff a).mp hs
  | some y =>
    simp only [Option.isSome_some, true_iff]
    exact ⟨y, M.sqrt_sound hs⟩

theorem sqrtCanonical_eq_some_of_sq {a r : F} (hsq : r * r = a)
    (heven : FieldModel.toNat r % 2 = 0) : M.sqrtCanonical a = some r := by
  have : Fact (Nat.Prime (FieldModel.modulus F)) := M.primeP
  have hsome := (M.sqrtCanonical_isSome_iff a).mpr ⟨r, hsq⟩
  cases hc : M.sqrtCanonical a with
  | none => rw [hc] at hsome; cases hsome
  | some y =>
    obtain ⟨hy_sq, hy_even⟩ := M.sqrtCanonical_sound hc
    have hzm : M.toZMod y * M.toZMod y = M.toZMod r * M.toZMod r := by
      rw [← M.toZMod_mul, ← M.toZMod_mul, hy_sq, hsq]
    rcases zmod_sq_eq_sq_iff.mp hzm with heq | hneg
    · have hyr : y = r := M.toZMod_injective heq
      subst hyr; rfl
    · by_cases hr0 : r = 0
      · subst hr0
        have hy0 : y = 0 := M.toZMod_injective (by rw [hneg, M.toZMod_zero, neg_zero])
        subst hy0; rfl
      · have hy_neg : y = -r := M.toZMod_injective (by rw [hneg, M.toZMod_neg])
        have hodd := M.toNat_neg_mod_two_of_ne_zero hr0
        rw [← hy_neg, hy_even, heven] at hodd
        omega

theorem sqrtCanonical_eq_some_iff (a r : F) :
    M.sqrtCanonical a = some r ↔ r * r = a ∧ FieldModel.toNat r % 2 = 0 :=
  ⟨M.sqrtCanonical_sound, fun ⟨hsq, heven⟩ => M.sqrtCanonical_eq_some_of_sq hsq heven⟩

theorem sqrtCanonical_eq_none_iff (a : F) :
    M.sqrtCanonical a = none ↔ ∀ y : F, y * y ≠ a := by
  rw [M.sqrtCanonical_eq]
  cases hs : M.sqrt a with
  | none =>
    simp only [true_iff]
    exact (M.sqrt_eq_none_iff a).mp hs
  | some y =>
    simp only [Option.some_ne_none, false_iff, not_forall, not_not]
    exact ⟨y, M.sqrt_sound hs⟩

end TonelliSqrtModel

/-! ## `PallasFp` square root verification -/

namespace PallasFp

theorem toZMod_rootOfUnity :
    PallasFp.rootOfUnity.toZMod =
      (19814229590243028906643993866117402072516588566294623396325693409366934201135 : ZMod Pasta.p) := by
  rw [toZMod_eq]
  change (Pasta.pRootOfUnityMont.toNat : ZMod Pasta.p) * (2 ^ 256 : ZMod Pasta.p)⁻¹ = _
  have hmod :
      (19814229590243028906643993866117402072516588566294623396325693409366934201135 * 2 ^ 256) %
        Pasta.p = Pasta.pRootOfUnityMont.toNat := by decide
  have hcast := congrArg (fun n : ℕ => (n : ZMod Pasta.p)) hmod
  simp only [ZMod.natCast_mod, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat] at hcast
  rw [← hcast, mul_assoc]
  have hR : (2 ^ 256 : ZMod Pasta.p) ≠ 0 := by
    apply pow_ne_zero
    intro h2
    have hdvd : Pasta.p ∣ 2 := (ZMod.natCast_eq_zero_iff 2 Pasta.p).mp (by simpa using h2)
    have hle : Pasta.p ≤ 2 := Nat.le_of_dvd (by decide) hdvd
    have hgt : 2 < Pasta.p := Pasta.two_lt_p_fact.out
    omega
  rw [mul_inv_cancel₀ hR, mul_one]

theorem rootOfUnity_pow_2_31 : PallasFp.rootOfUnity.toZMod ^ (2 ^ 31) = -1 := by
  rw [toZMod_rootOfUnity]
  unfold Pasta.p
  reduce_mod_char

/-- The addition chain `PallasFp.powTMinus1Div2 a` computes `a ^ ((t_p - 1) / 2)` in `ZMod Pasta.p`. -/
theorem toZMod_powTMinus1Div2 (a : PallasFp) :
    (PallasFp.powTMinus1Div2 a).toZMod = a.toZMod ^ (((Pasta.p - 1) / 2 ^ 32 - 1) / 2) := by
  unfold PallasFp.powTMinus1Div2
  have hmul : ∀ x y : PallasFp, (PallasFp.mulChain x y).toZMod = x.toZMod * y.toZMod := toZMod_mul
  simp only [hmul, toZMod_sqrN]
  have h1 : ∀ (z : ZMod Pasta.p) (k : ℕ), z ^ k * z = z ^ (k + 1) := fun z k => (pow_succ z k).symm
  simp only [← pow_mul, ← pow_add, h1]
  congr 1

/-- `TonelliSqrtModel` instance for `PallasFp`. -/
def sqrtModel : TonelliSqrtModel PallasFp where
  primeP := Pasta.p_prime_fact
  p_odd := by change Pasta.p % 2 = 1; decide
  t_decomp := by
    change 1 + ((Pasta.p - 1) / 2 ^ 32 - 1) / 2 + ((Pasta.p - 1) / 2 ^ 32 - 1) / 2 =
      (Pasta.p - 1) / 2 ^ 32
    decide
  t_mul_pow := by change (Pasta.p - 1) / 2 ^ 32 * 2 ^ 31 = (Pasta.p - 1) / 2; decide
  two_mul_half := by change 2 * ((Pasta.p - 1) / 2) = Pasta.p - 1; decide
  toZMod := PallasFp.toZMod
  toZMod_eq _ := rfl
  toZMod_injective := PallasFp.toZMod_injective
  toZMod_zero := PallasFp.toZMod_zero
  toZMod_one := PallasFp.toZMod_one
  toZMod_mul := PallasFp.toZMod_mul
  toZMod_neg := PallasFp.toZMod_neg
  zeroF := PallasFp.zero
  oneF := PallasFp.one
  mulF := PallasFp.mul
  negF := PallasFp.neg
  zeroF_eq := rfl
  oneF_eq := rfl
  mulF_eq _ _ := rfl
  negF_eq _ := rfl
  sqr := PallasFp.sqr
  toZMod_sqr := PallasFp.toZMod_sqr
  sqrN := PallasFp.sqrN
  toZMod_sqrN := PallasFp.toZMod_sqrN
  toLimbs4 := PallasFp.toLimbs4
  toLimbs4_toNat _ := rfl
  isEven := PallasFp.isEven
  isEven_eq _ := rfl
  isOdd := PallasFp.isOdd
  isOdd_eq _ := rfl
  rootOfUnity := PallasFp.rootOfUnity
  rootOfUnity_pow_2_31 := PallasFp.rootOfUnity_pow_2_31
  powTMinus1Div2 := PallasFp.powTMinus1Div2
  toZMod_powTMinus1Div2 := PallasFp.toZMod_powTMinus1Div2
  rootTable := PallasFp.rootTable
  rootTable_eq := by rw [PallasFp.rootTable.eq_def]
  mulRootPow := PallasFp.mulRootPow
  mulRootPow_eq acc startIdx e nBits := by rw [PallasFp.mulRootPow.eq_def]
  tonelliDlog := PallasFp.tonelliDlog
  tonelliDlog_eq b k := by rw [PallasFp.tonelliDlog.eq_1]
  sqrt := PallasFp.sqrt
  sqrt_eq a := by rw [PallasFp.sqrt.eq_def]
  sqrtCanonical := PallasFp.sqrtCanonical
  sqrtCanonical_eq a := by rw [PallasFp.sqrtCanonical.eq_def]; cases a.sqrt <;> rfl
  isSquare := PallasFp.isSquare
  isSquare_eq _ := rfl

theorem sqr_eq_mul_self (a : PallasFp) : PallasFp.sqr a = a * a :=
  sqrtModel.sqr_eq_mul_self a

theorem toZMod_pow_nat (a : PallasFp) (n : ℕ) : (a ^ n).toZMod = a.toZMod ^ n :=
  sqrtModel.toZMod_pow_nat a n

theorem isEven_iff (x : PallasFp) : x.isEven = true ↔ x.toNat % 2 = 0 :=
  sqrtModel.isEven_iff x

theorem isOdd_iff (x : PallasFp) : x.isOdd = true ↔ x.toNat % 2 = 1 :=
  sqrtModel.isOdd_iff x

theorem isOdd_eq_not_isEven (x : PallasFp) : x.isOdd = !x.isEven :=
  sqrtModel.isOdd_eq_not_isEven x

theorem toNat_neg_of_ne_zero {x : PallasFp} (hx : x ≠ 0) :
    (PallasFp.neg x).toNat = Pasta.p - x.toNat :=
  sqrtModel.toNat_neg_of_ne_zero hx

theorem toNat_neg_mod_two_of_ne_zero {x : PallasFp} (hx : x ≠ 0) :
    (PallasFp.neg x).toNat % 2 = 1 - x.toNat % 2 :=
  sqrtModel.toNat_neg_mod_two_of_ne_zero hx

theorem isEven_neg_of_isEven_false {x : PallasFp} (hx : x.isEven = false) :
    (PallasFp.neg x).isEven = true :=
  sqrtModel.isEven_neg_of_isEven_false hx

theorem rootOfUnity_pow_2_32 : PallasFp.rootOfUnity.toZMod ^ (2 ^ 32) = 1 :=
  sqrtModel.rootOfUnity_pow_2_32

/-- `PallasFp.powTMinus1Div2 a` equals `a ^ ((t_p - 1) / 2)` where `t_p = (Pasta.p - 1) / 2^32`. -/
theorem powTMinus1Div2_eq_pow (a : PallasFp) :
    PallasFp.powTMinus1Div2 a = a ^ (((Pasta.p - 1) / 2 ^ 32 - 1) / 2) :=
  sqrtModel.powTMinus1Div2_eq_pow a

/-- `PallasFp.powTMinus1Div2 a` equals `a ^ Pasta.pTMinus1Div2Limbs.toNat`. -/
theorem powTMinus1Div2_eq_pow_limbs (a : PallasFp) :
    PallasFp.powTMinus1Div2 a = a ^ Pasta.pTMinus1Div2Limbs.toNat := by
  rw [Pasta.pTMinus1Div2Limbs_toNat, powTMinus1Div2_eq_pow]

theorem rootTable_spec :
    PallasFp.rootTable.size = 32 ∧
      ∀ i < 32, (PallasFp.rootTable.getD i PallasFp.one).toZMod =
        PallasFp.rootOfUnity.toZMod ^ (2 ^ i) :=
  sqrtModel.rootTable_spec

theorem rootTable_size : PallasFp.rootTable.size = 32 :=
  sqrtModel.rootTable_size

theorem toZMod_rootTable_getD {i : ℕ} (hi : i < 32) :
    (PallasFp.rootTable.getD i PallasFp.one).toZMod = PallasFp.rootOfUnity.toZMod ^ (2 ^ i) :=
  sqrtModel.toZMod_rootTable_getD hi

theorem toZMod_mulRootPow (acc : PallasFp) (startIdx : ℕ) (e : UInt32) (nBits : ℕ)
    (h : startIdx + nBits ≤ 32) :
    (PallasFp.mulRootPow acc startIdx e nBits).toZMod =
      acc.toZMod * (PallasFp.rootOfUnity.toZMod ^ (2 ^ startIdx)) ^ (e.toNat % 2 ^ nBits) :=
  sqrtModel.toZMod_mulRootPow acc startIdx e nBits h

/-- Correctness of divide-and-conquer `PallasFp.tonelliDlog`: for any `k ≤ 32` and `b` with
`b^(2^k) = 1`, `tonelliDlog b k` returns `e < 2^k` such that `b * (ω ^ (2^(32 - k))) ^ e = 1`. -/
theorem tonelliDlog_spec (b : PallasFp) (k : ℕ) (hk : k ≤ 32) (hb : b.toZMod ^ (2 ^ k) = 1) :
    (PallasFp.tonelliDlog b k).toNat < 2 ^ k ∧
      b.toZMod * (PallasFp.rootOfUnity.toZMod ^ (2 ^ (32 - k))) ^ (PallasFp.tonelliDlog b k).toNat = 1 :=
  sqrtModel.tonelliDlog_spec b k hk hb

theorem sqrt_zero : PallasFp.sqrt 0 = some 0 :=
  sqrtModel.sqrt_zero

theorem sqrt_sound {a r : PallasFp} (h : PallasFp.sqrt a = some r) : r * r = a :=
  sqrtModel.sqrt_sound h

theorem sqrt_complete_of_euler {a : PallasFp}
    (ha : a = 0 ∨ a ^ ((Pasta.p - 1) / 2) = 1) : (PallasFp.sqrt a).isSome = true :=
  sqrtModel.sqrt_complete_of_euler ha

theorem exists_sq_iff_euler (a : PallasFp) :
    (∃ y : PallasFp, y * y = a) ↔ a = 0 ∨ a ^ ((Pasta.p - 1) / 2) = 1 :=
  sqrtModel.exists_sq_iff_euler a

theorem sqrt_isSome_iff (a : PallasFp) :
    (PallasFp.sqrt a).isSome = true ↔ ∃ y : PallasFp, y * y = a :=
  sqrtModel.sqrt_isSome_iff a

theorem isSquare_iff (a : PallasFp) :
    PallasFp.isSquare a = true ↔ ∃ y : PallasFp, y * y = a :=
  sqrtModel.isSquare_iff a

theorem sqrt_eq_none_iff (a : PallasFp) :
    PallasFp.sqrt a = none ↔ ∀ y : PallasFp, y * y ≠ a :=
  sqrtModel.sqrt_eq_none_iff a

theorem sqrtCanonical_zero : PallasFp.sqrtCanonical 0 = some 0 :=
  sqrtModel.sqrtCanonical_zero

theorem sqrtCanonical_sound {a r : PallasFp} (h : PallasFp.sqrtCanonical a = some r) :
    r * r = a ∧ r.toNat % 2 = 0 :=
  sqrtModel.sqrtCanonical_sound h

theorem sqrtCanonical_isSome_iff (a : PallasFp) :
    (PallasFp.sqrtCanonical a).isSome = true ↔ ∃ y : PallasFp, y * y = a :=
  sqrtModel.sqrtCanonical_isSome_iff a

theorem sqrtCanonical_eq_some_of_sq {a r : PallasFp} (hsq : r * r = a) (heven : r.toNat % 2 = 0) :
    PallasFp.sqrtCanonical a = some r :=
  sqrtModel.sqrtCanonical_eq_some_of_sq hsq heven

theorem sqrtCanonical_eq_some_iff (a r : PallasFp) :
    PallasFp.sqrtCanonical a = some r ↔ r * r = a ∧ r.toNat % 2 = 0 :=
  sqrtModel.sqrtCanonical_eq_some_iff a r

theorem sqrtCanonical_eq_none_iff (a : PallasFp) :
    PallasFp.sqrtCanonical a = none ↔ ∀ y : PallasFp, y * y ≠ a :=
  sqrtModel.sqrtCanonical_eq_none_iff a

end PallasFp

/-! ## `VestaFp` square root verification -/

namespace VestaFp

theorem toZMod_rootOfUnity :
    VestaFp.rootOfUnity.toZMod =
      (20761624379169977859705911634190121761503565370703356079647768903521299517535 : ZMod Pasta.q) := by
  rw [toZMod_eq]
  change (Pasta.qRootOfUnityMont.toNat : ZMod Pasta.q) * (2 ^ 256 : ZMod Pasta.q)⁻¹ = _
  have hmod :
      (20761624379169977859705911634190121761503565370703356079647768903521299517535 * 2 ^ 256) %
        Pasta.q = Pasta.qRootOfUnityMont.toNat := by decide
  have hcast := congrArg (fun n : ℕ => (n : ZMod Pasta.q)) hmod
  simp only [ZMod.natCast_mod, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat] at hcast
  rw [← hcast, mul_assoc]
  have hR : (2 ^ 256 : ZMod Pasta.q) ≠ 0 := by
    apply pow_ne_zero
    intro h2
    have hdvd : Pasta.q ∣ 2 := (ZMod.natCast_eq_zero_iff 2 Pasta.q).mp (by simpa using h2)
    have hle : Pasta.q ≤ 2 := Nat.le_of_dvd (by decide) hdvd
    have hgt : 2 < Pasta.q := Pasta.two_lt_q_fact.out
    omega
  rw [mul_inv_cancel₀ hR, mul_one]

theorem rootOfUnity_pow_2_31 : VestaFp.rootOfUnity.toZMod ^ (2 ^ 31) = -1 := by
  rw [toZMod_rootOfUnity]
  unfold Pasta.q
  reduce_mod_char

/-- The addition chain `VestaFp.powTMinus1Div2 a` computes `a ^ ((t_q - 1) / 2)` in `ZMod Pasta.q`. -/
theorem toZMod_powTMinus1Div2 (a : VestaFp) :
    (VestaFp.powTMinus1Div2 a).toZMod = a.toZMod ^ (((Pasta.q - 1) / 2 ^ 32 - 1) / 2) := by
  unfold VestaFp.powTMinus1Div2
  have hmul : ∀ x y : VestaFp, (VestaFp.mulChain x y).toZMod = x.toZMod * y.toZMod := toZMod_mul
  simp only [hmul, toZMod_sqrN]
  have h1 : ∀ (z : ZMod Pasta.q) (k : ℕ), z ^ k * z = z ^ (k + 1) := fun z k => (pow_succ z k).symm
  simp only [← pow_mul, ← pow_add, h1]
  congr 1

/-- `TonelliSqrtModel` instance for `VestaFp`. -/
def sqrtModel : TonelliSqrtModel VestaFp where
  primeP := Pasta.q_prime_fact
  p_odd := by change Pasta.q % 2 = 1; decide
  t_decomp := by
    change 1 + ((Pasta.q - 1) / 2 ^ 32 - 1) / 2 + ((Pasta.q - 1) / 2 ^ 32 - 1) / 2 =
      (Pasta.q - 1) / 2 ^ 32
    decide
  t_mul_pow := by change (Pasta.q - 1) / 2 ^ 32 * 2 ^ 31 = (Pasta.q - 1) / 2; decide
  two_mul_half := by change 2 * ((Pasta.q - 1) / 2) = Pasta.q - 1; decide
  toZMod := VestaFp.toZMod
  toZMod_eq _ := rfl
  toZMod_injective := VestaFp.toZMod_injective
  toZMod_zero := VestaFp.toZMod_zero
  toZMod_one := VestaFp.toZMod_one
  toZMod_mul := VestaFp.toZMod_mul
  toZMod_neg := VestaFp.toZMod_neg
  zeroF := VestaFp.zero
  oneF := VestaFp.one
  mulF := VestaFp.mul
  negF := VestaFp.neg
  zeroF_eq := rfl
  oneF_eq := rfl
  mulF_eq _ _ := rfl
  negF_eq _ := rfl
  sqr := VestaFp.sqr
  toZMod_sqr := VestaFp.toZMod_sqr
  sqrN := VestaFp.sqrN
  toZMod_sqrN := VestaFp.toZMod_sqrN
  toLimbs4 := VestaFp.toLimbs4
  toLimbs4_toNat _ := rfl
  isEven := VestaFp.isEven
  isEven_eq _ := rfl
  isOdd := VestaFp.isOdd
  isOdd_eq _ := rfl
  rootOfUnity := VestaFp.rootOfUnity
  rootOfUnity_pow_2_31 := VestaFp.rootOfUnity_pow_2_31
  powTMinus1Div2 := VestaFp.powTMinus1Div2
  toZMod_powTMinus1Div2 := VestaFp.toZMod_powTMinus1Div2
  rootTable := VestaFp.rootTable
  rootTable_eq := by rw [VestaFp.rootTable.eq_def]
  mulRootPow := VestaFp.mulRootPow
  mulRootPow_eq acc startIdx e nBits := by rw [VestaFp.mulRootPow.eq_def]
  tonelliDlog := VestaFp.tonelliDlog
  tonelliDlog_eq b k := by rw [VestaFp.tonelliDlog.eq_1]
  sqrt := VestaFp.sqrt
  sqrt_eq a := by rw [VestaFp.sqrt.eq_def]
  sqrtCanonical := VestaFp.sqrtCanonical
  sqrtCanonical_eq a := by rw [VestaFp.sqrtCanonical.eq_def]; cases a.sqrt <;> rfl
  isSquare := VestaFp.isSquare
  isSquare_eq _ := rfl

theorem sqr_eq_mul_self (a : VestaFp) : VestaFp.sqr a = a * a :=
  sqrtModel.sqr_eq_mul_self a

theorem toZMod_pow_nat (a : VestaFp) (n : ℕ) : (a ^ n).toZMod = a.toZMod ^ n :=
  sqrtModel.toZMod_pow_nat a n

theorem isEven_iff (x : VestaFp) : x.isEven = true ↔ x.toNat % 2 = 0 :=
  sqrtModel.isEven_iff x

theorem isOdd_iff (x : VestaFp) : x.isOdd = true ↔ x.toNat % 2 = 1 :=
  sqrtModel.isOdd_iff x

theorem isOdd_eq_not_isEven (x : VestaFp) : x.isOdd = !x.isEven :=
  sqrtModel.isOdd_eq_not_isEven x

theorem toNat_neg_of_ne_zero {x : VestaFp} (hx : x ≠ 0) :
    (VestaFp.neg x).toNat = Pasta.q - x.toNat :=
  sqrtModel.toNat_neg_of_ne_zero hx

theorem toNat_neg_mod_two_of_ne_zero {x : VestaFp} (hx : x ≠ 0) :
    (VestaFp.neg x).toNat % 2 = 1 - x.toNat % 2 :=
  sqrtModel.toNat_neg_mod_two_of_ne_zero hx

theorem isEven_neg_of_isEven_false {x : VestaFp} (hx : x.isEven = false) :
    (VestaFp.neg x).isEven = true :=
  sqrtModel.isEven_neg_of_isEven_false hx

theorem rootOfUnity_pow_2_32 : VestaFp.rootOfUnity.toZMod ^ (2 ^ 32) = 1 :=
  sqrtModel.rootOfUnity_pow_2_32

/-- `VestaFp.powTMinus1Div2 a` equals `a ^ ((t_q - 1) / 2)` where `t_q = (Pasta.q - 1) / 2^32`. -/
theorem powTMinus1Div2_eq_pow (a : VestaFp) :
    VestaFp.powTMinus1Div2 a = a ^ (((Pasta.q - 1) / 2 ^ 32 - 1) / 2) :=
  sqrtModel.powTMinus1Div2_eq_pow a

/-- `VestaFp.powTMinus1Div2 a` equals `a ^ Pasta.qTMinus1Div2Limbs.toNat`. -/
theorem powTMinus1Div2_eq_pow_limbs (a : VestaFp) :
    VestaFp.powTMinus1Div2 a = a ^ Pasta.qTMinus1Div2Limbs.toNat := by
  rw [Pasta.qTMinus1Div2Limbs_toNat, powTMinus1Div2_eq_pow]

theorem rootTable_spec :
    VestaFp.rootTable.size = 32 ∧
      ∀ i < 32, (VestaFp.rootTable.getD i VestaFp.one).toZMod =
        VestaFp.rootOfUnity.toZMod ^ (2 ^ i) :=
  sqrtModel.rootTable_spec

theorem rootTable_size : VestaFp.rootTable.size = 32 :=
  sqrtModel.rootTable_size

theorem toZMod_rootTable_getD {i : ℕ} (hi : i < 32) :
    (VestaFp.rootTable.getD i VestaFp.one).toZMod = VestaFp.rootOfUnity.toZMod ^ (2 ^ i) :=
  sqrtModel.toZMod_rootTable_getD hi

theorem toZMod_mulRootPow (acc : VestaFp) (startIdx : ℕ) (e : UInt32) (nBits : ℕ)
    (h : startIdx + nBits ≤ 32) :
    (VestaFp.mulRootPow acc startIdx e nBits).toZMod =
      acc.toZMod * (VestaFp.rootOfUnity.toZMod ^ (2 ^ startIdx)) ^ (e.toNat % 2 ^ nBits) :=
  sqrtModel.toZMod_mulRootPow acc startIdx e nBits h

/-- Correctness of divide-and-conquer `VestaFp.tonelliDlog`: for any `k ≤ 32` and `b` with
`b^(2^k) = 1`, `tonelliDlog b k` returns `e < 2^k` such that `b * (ω ^ (2^(32 - k))) ^ e = 1`. -/
theorem tonelliDlog_spec (b : VestaFp) (k : ℕ) (hk : k ≤ 32) (hb : b.toZMod ^ (2 ^ k) = 1) :
    (VestaFp.tonelliDlog b k).toNat < 2 ^ k ∧
      b.toZMod * (VestaFp.rootOfUnity.toZMod ^ (2 ^ (32 - k))) ^ (VestaFp.tonelliDlog b k).toNat = 1 :=
  sqrtModel.tonelliDlog_spec b k hk hb

theorem sqrt_zero : VestaFp.sqrt 0 = some 0 :=
  sqrtModel.sqrt_zero

theorem sqrt_sound {a r : VestaFp} (h : VestaFp.sqrt a = some r) : r * r = a :=
  sqrtModel.sqrt_sound h

theorem sqrt_complete_of_euler {a : VestaFp}
    (ha : a = 0 ∨ a ^ ((Pasta.q - 1) / 2) = 1) : (VestaFp.sqrt a).isSome = true :=
  sqrtModel.sqrt_complete_of_euler ha

theorem exists_sq_iff_euler (a : VestaFp) :
    (∃ y : VestaFp, y * y = a) ↔ a = 0 ∨ a ^ ((Pasta.q - 1) / 2) = 1 :=
  sqrtModel.exists_sq_iff_euler a

theorem sqrt_isSome_iff (a : VestaFp) :
    (VestaFp.sqrt a).isSome = true ↔ ∃ y : VestaFp, y * y = a :=
  sqrtModel.sqrt_isSome_iff a

theorem isSquare_iff (a : VestaFp) :
    VestaFp.isSquare a = true ↔ ∃ y : VestaFp, y * y = a :=
  sqrtModel.isSquare_iff a

theorem sqrt_eq_none_iff (a : VestaFp) :
    VestaFp.sqrt a = none ↔ ∀ y : VestaFp, y * y ≠ a :=
  sqrtModel.sqrt_eq_none_iff a

theorem sqrtCanonical_zero : VestaFp.sqrtCanonical 0 = some 0 :=
  sqrtModel.sqrtCanonical_zero

theorem sqrtCanonical_sound {a r : VestaFp} (h : VestaFp.sqrtCanonical a = some r) :
    r * r = a ∧ r.toNat % 2 = 0 :=
  sqrtModel.sqrtCanonical_sound h

theorem sqrtCanonical_isSome_iff (a : VestaFp) :
    (VestaFp.sqrtCanonical a).isSome = true ↔ ∃ y : VestaFp, y * y = a :=
  sqrtModel.sqrtCanonical_isSome_iff a

theorem sqrtCanonical_eq_some_of_sq {a r : VestaFp} (hsq : r * r = a) (heven : r.toNat % 2 = 0) :
    VestaFp.sqrtCanonical a = some r :=
  sqrtModel.sqrtCanonical_eq_some_of_sq hsq heven

theorem sqrtCanonical_eq_some_iff (a r : VestaFp) :
    VestaFp.sqrtCanonical a = some r ↔ r * r = a ∧ r.toNat % 2 = 0 :=
  sqrtModel.sqrtCanonical_eq_some_iff a r

theorem sqrtCanonical_eq_none_iff (a : VestaFp) :
    VestaFp.sqrtCanonical a = none ↔ ∀ y : VestaFp, y * y ≠ a :=
  sqrtModel.sqrtCanonical_eq_none_iff a

end VestaFp

end Lurk
