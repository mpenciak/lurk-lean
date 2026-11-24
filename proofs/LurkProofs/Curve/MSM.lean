module

public import Lurk.Curve.MSM
public import Lurk.Curve.Pedersen
public import LurkProofs.Curve.Pasta

/-!
# Formal verification of signed-bucket Pippenger MSM & Pedersen commitments

Proves end-to-end correctness of `Lurk/Curve/MSM.lean` and `Lurk/Curve/Pedersen.lean` for both
`Lurk.Pallas` and `Lurk.Vesta` against Mathlib's `(shortWeierstrass b).toAffine.Point` group law:

1. **Little-endian `ByteArray` packing & `USize` reading**: `pushU64LE` / `pushLimbs4LE` /
   `ugetU64LE` round-trip faithfully.
2. **Signed-digit window recoding**: `extractWindowPre`, `extractWindow4`, `extractWindow`,
   `carryIntoWindow4`, `carryIntoWindow`, and `signedWindowDigit` satisfy the exact telescoping
   sum identity `∑_{w=0}^{nw-1} d_w · 2^(w·c) = s.toNat` with zero final carry for every canonical
   scalar `s.toNat < 2^255` and valid window width `2 ≤ c ≤ 63`.
3. **XYZZ group-law equivalence**: `FlatXYZZ` (`inf`, `double`, `addMixed`, `add`, `toJacobian`)
   preserves canonical limb bounds and the XYZZ projective invariant (`ZZ = Z²`, `ZZZ = Z³`,
   `(X/ZZ, Y/ZZZ)` on curve) and maps via `toJacobian` / `toWeierstrass` to Mathlib's curve group
   law (proving the fallback branch in `FlatXYZZ.toJacobian` is unreachable under the invariant).
4. **Pippenger MSM & Pedersen homomorphism**: sequential (`msmSeqWithWindow`), parallel
   (`msmWithWindow`, `msmWithWindowSplits` including 3-way sub-window split), automatic (`msm`),
   pre-packed (`packBases` + `msmPrepacked`), and checked (`*Checked`) paths all compute
   `∑_{i < n} s_i.toNat • toWeierstrass B_i`, yielding `commit`, `commitBlinded`, `commitAffine`,
   `commitBlindedAffine`, and additive Pedersen homomorphism theorems.
-/

@[expose] public section

namespace Lurk

/-! ## Section 1: Little-endian `ByteArray` packing & `USize` reading -/

namespace MSM

private theorem byteArray_size_eq (ba : ByteArray) : ba.size = ba.data.size := rfl

private theorem byteArray_uget_eq (ba : ByteArray) (i : USize) (h : i.toNat < ba.size) :
    ba.uget i h = ba.data[i.toNat] := rfl

private theorem byteArray_push_size (ba : ByteArray) (b : UInt8) :
    (ba.push b).size = ba.size + 1 :=
  Array.size_push (v := b)

private theorem byteArray_push_get_lt (ba : ByteArray) (b : UInt8) {i : Nat}
    (h1 : i < (ba.push b).data.size) (hi : i < ba.size) :
    (ba.push b).data[i]'h1 = ba.data[i] :=
  Array.getElem_push_lt hi

private theorem byteArray_push_get_eq (ba : ByteArray) (b : UInt8) {i : Nat}
    (h1 : i < (ba.push b).data.size) (hi : i = ba.size) :
    (ba.push b).data[i]'h1 = b := by
  subst hi
  exact Array.getElem_push_eq

theorem pushU64LE_size (ba : ByteArray) (v : UInt64) :
    (pushU64LE ba v).size = ba.size + 8 := by
  unfold pushU64LE
  simp only [byteArray_push_size]

theorem pushU64LE_get_lt (ba : ByteArray) (v : UInt64) {i : Nat} (hi : i < ba.size) :
    (pushU64LE ba v).data[i]'(by rw [← byteArray_size_eq, pushU64LE_size]; omega) =
      ba.data[i] := by
  generalize_proofs hlt
  dsimp only [pushU64LE] at hlt ⊢
  rw [byteArray_push_get_lt _ _ hlt (by simp only [byteArray_push_size]; omega)]
  rw [byteArray_push_get_lt _ _ _ (by simp only [byteArray_push_size]; omega)]
  rw [byteArray_push_get_lt _ _ _ (by simp only [byteArray_push_size]; omega)]
  rw [byteArray_push_get_lt _ _ _ (by simp only [byteArray_push_size]; omega)]
  rw [byteArray_push_get_lt _ _ _ (by simp only [byteArray_push_size]; omega)]
  rw [byteArray_push_get_lt _ _ _ (by simp only [byteArray_push_size]; omega)]
  rw [byteArray_push_get_lt _ _ _ (by simp only [byteArray_push_size]; omega)]
  exact byteArray_push_get_lt ba _ _ hi

private theorem pushU64LE_get_offset (ba : ByteArray) (v : UInt64) :
    let ba' := pushU64LE ba v
    have hs : ba'.data.size = ba.size + 8 := pushU64LE_size ba v
    (ba'.data[ba.size]'(by omega) = v.toUInt8) ∧
    (ba'.data[ba.size + 1]'(by omega) = (v >>> 8).toUInt8) ∧
    (ba'.data[ba.size + 2]'(by omega) = (v >>> 16).toUInt8) ∧
    (ba'.data[ba.size + 3]'(by omega) = (v >>> 24).toUInt8) ∧
    (ba'.data[ba.size + 4]'(by omega) = (v >>> 32).toUInt8) ∧
    (ba'.data[ba.size + 5]'(by omega) = (v >>> 40).toUInt8) ∧
    (ba'.data[ba.size + 6]'(by omega) = (v >>> 48).toUInt8) ∧
    (ba'.data[ba.size + 7]'(by omega) = (v >>> 56).toUInt8) := by
  dsimp only [pushU64LE]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · repeat rw [byteArray_push_get_lt _ _ _ (by simp only [byteArray_push_size]; omega)]
    exact byteArray_push_get_eq _ _ _ rfl
  · repeat rw [byteArray_push_get_lt _ _ _ (by simp only [byteArray_push_size]; omega)]
    exact byteArray_push_get_eq _ _ _ (by simp only [byteArray_push_size])
  · repeat rw [byteArray_push_get_lt _ _ _ (by simp only [byteArray_push_size]; omega)]
    exact byteArray_push_get_eq _ _ _ (by simp only [byteArray_push_size])
  · repeat rw [byteArray_push_get_lt _ _ _ (by simp only [byteArray_push_size]; omega)]
    exact byteArray_push_get_eq _ _ _ (by simp only [byteArray_push_size])
  · repeat rw [byteArray_push_get_lt _ _ _ (by simp only [byteArray_push_size]; omega)]
    exact byteArray_push_get_eq _ _ _ (by simp only [byteArray_push_size])
  · repeat rw [byteArray_push_get_lt _ _ _ (by simp only [byteArray_push_size]; omega)]
    exact byteArray_push_get_eq _ _ _ (by simp only [byteArray_push_size])
  · rw [byteArray_push_get_lt _ _ _ (by simp only [byteArray_push_size]; omega)]
    exact byteArray_push_get_eq _ _ _ (by simp only [byteArray_push_size])
  · exact byteArray_push_get_eq _ _ _ (by simp only [byteArray_push_size])

private theorem uint64_toNat_ofNat_lt64 {k : Nat} (hk : k < 64) :
    k.toUInt64.toNat % 64 = k := by
  have h1 : k.toUInt64.toNat = k := by
    rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]
  rw [h1, Nat.mod_eq_of_lt hk]

private theorem uint64_byte_shift_testBit (v : UInt64) (k j : Nat) (hk : k < 8) :
    (((v >>> (8 * k).toUInt64).toUInt8.toUInt64 <<< (8 * k).toUInt64).toNat.testBit j) =
      if 8 * k ≤ j ∧ j < 8 * k + 8 then v.toNat.testBit j else false := by
  have hk64 : (8 * k).toUInt64.toNat % 64 = 8 * k := uint64_toNat_ofNat_lt64 (by omega)
  have hsh : ((v >>> (8 * k).toUInt64).toUInt8.toUInt64 <<< (8 * k).toUInt64).toNat =
      (((v.toNat / 2 ^ (8 * k)) % 256) * 2 ^ (8 * k)) % 2 ^ 64 := by
    rw [UInt64.toNat_shiftLeft, hk64, UInt8.toNat_toUInt64, UInt64.toNat_toUInt8,
      UInt64.toNat_shiftRight, hk64, Nat.shiftRight_eq_div_pow, Nat.shiftLeft_eq]
  have hlt64 : ((v.toNat / 2 ^ (8 * k)) % 256) * 2 ^ (8 * k) < 2 ^ 64 := by
    have h1 : (v.toNat / 2 ^ (8 * k)) % 256 < 2 ^ 8 := Nat.mod_lt _ (by decide)
    have h2 : ((v.toNat / 2 ^ (8 * k)) % 256) * 2 ^ (8 * k) < 2 ^ 8 * 2 ^ (8 * k) :=
      Nat.mul_lt_mul_of_pos_right h1 (by positivity)
    have h3 : 2 ^ 8 * 2 ^ (8 * k) = 2 ^ (8 + 8 * k) := (Nat.pow_add 2 8 (8 * k)).symm
    have h4 : 2 ^ (8 + 8 * k) ≤ 2 ^ 64 := Nat.pow_le_pow_right (by omega) (by omega)
    omega
  rw [hsh, Nat.mod_eq_of_lt hlt64, Nat.mul_comm, Nat.testBit_two_pow_mul]
  by_cases hj1 : 8 * k ≤ j
  · simp only [hj1, decide_true, Bool.true_and, true_and]
    rw [show (256 : Nat) = 2 ^ 8 from rfl, Nat.testBit_mod_two_pow]
    by_cases hj2 : j < 8 * k + 8
    · have hsub : j - 8 * k < 8 := by omega
      simp only [hj2, hsub, decide_true, Bool.true_and, ↓reduceIte]
      rw [Nat.testBit_div_two_pow]
      congr 1; omega
    · have hsub : ¬(j - 8 * k < 8) := by omega
      simp [hj2, hsub]
  · simp [hj1]

private theorem uint64_reconstruct_le (v : UInt64) :
    let b0 := v.toUInt8.toUInt64
    let b1 := (v >>> 8).toUInt8.toUInt64
    let b2 := (v >>> 16).toUInt8.toUInt64
    let b3 := (v >>> 24).toUInt8.toUInt64
    let b4 := (v >>> 32).toUInt8.toUInt64
    let b5 := (v >>> 40).toUInt8.toUInt64
    let b6 := (v >>> 48).toUInt8.toUInt64
    let b7 := (v >>> 56).toUInt8.toUInt64
    b0 ||| (b1 <<< 8) ||| (b2 <<< 16) ||| (b3 <<< 24) |||
      (b4 <<< 32) ||| (b5 <<< 40) ||| (b6 <<< 48) ||| (b7 <<< 56) = v := by
  dsimp only
  apply UInt64.toNat_inj.mp
  apply Nat.eq_of_testBit_eq
  intro j
  simp only [UInt64.toNat_or, Nat.testBit_or]
  have h0 : v.toUInt8.toUInt64.toNat.testBit j =
      if 0 ≤ j ∧ j < 8 then v.toNat.testBit j else false := by
    simpa using uint64_byte_shift_testBit v 0 j (by omega)
  have h1 : ((v >>> 8).toUInt8.toUInt64 <<< 8).toNat.testBit j =
      if 8 ≤ j ∧ j < 16 then v.toNat.testBit j else false :=
    uint64_byte_shift_testBit v 1 j (by omega)
  have h2 : ((v >>> 16).toUInt8.toUInt64 <<< 16).toNat.testBit j =
      if 16 ≤ j ∧ j < 24 then v.toNat.testBit j else false :=
    uint64_byte_shift_testBit v 2 j (by omega)
  have h3 : ((v >>> 24).toUInt8.toUInt64 <<< 24).toNat.testBit j =
      if 24 ≤ j ∧ j < 32 then v.toNat.testBit j else false :=
    uint64_byte_shift_testBit v 3 j (by omega)
  have h4 : ((v >>> 32).toUInt8.toUInt64 <<< 32).toNat.testBit j =
      if 32 ≤ j ∧ j < 40 then v.toNat.testBit j else false :=
    uint64_byte_shift_testBit v 4 j (by omega)
  have h5 : ((v >>> 40).toUInt8.toUInt64 <<< 40).toNat.testBit j =
      if 40 ≤ j ∧ j < 48 then v.toNat.testBit j else false :=
    uint64_byte_shift_testBit v 5 j (by omega)
  have h6 : ((v >>> 48).toUInt8.toUInt64 <<< 48).toNat.testBit j =
      if 48 ≤ j ∧ j < 56 then v.toNat.testBit j else false :=
    uint64_byte_shift_testBit v 6 j (by omega)
  have h7 : ((v >>> 56).toUInt8.toUInt64 <<< 56).toNat.testBit j =
      if 56 ≤ j ∧ j < 64 then v.toNat.testBit j else false :=
    uint64_byte_shift_testBit v 7 j (by omega)
  rw [h0, h1, h2, h3, h4, h5, h6, h7]
  by_cases hj0 : j < 8
  · simp [hj0, show ¬(8 ≤ j) by omega, show ¬(16 ≤ j) by omega, show ¬(24 ≤ j) by omega,
      show ¬(32 ≤ j) by omega, show ¬(40 ≤ j) by omega, show ¬(48 ≤ j) by omega,
      show ¬(56 ≤ j) by omega]
  · by_cases hj1 : j < 16
    · simp [hj0, hj1, show 8 ≤ j by omega, show ¬(16 ≤ j) by omega, show ¬(24 ≤ j) by omega,
        show ¬(32 ≤ j) by omega, show ¬(40 ≤ j) by omega, show ¬(48 ≤ j) by omega,
        show ¬(56 ≤ j) by omega]
    · by_cases hj2 : j < 24
      · simp [hj0, hj1, hj2, show 16 ≤ j by omega, show ¬(24 ≤ j) by omega,
          show ¬(32 ≤ j) by omega, show ¬(40 ≤ j) by omega, show ¬(48 ≤ j) by omega,
          show ¬(56 ≤ j) by omega]
      · by_cases hj3 : j < 32
        · simp [hj0, hj1, hj2, hj3, show 24 ≤ j by omega, show ¬(32 ≤ j) by omega,
            show ¬(40 ≤ j) by omega, show ¬(48 ≤ j) by omega, show ¬(56 ≤ j) by omega]
        · by_cases hj4 : j < 40
          · simp [hj0, hj1, hj2, hj3, hj4, show 32 ≤ j by omega, show ¬(40 ≤ j) by omega,
              show ¬(48 ≤ j) by omega, show ¬(56 ≤ j) by omega]
          · by_cases hj5 : j < 48
            · simp [hj0, hj1, hj2, hj3, hj4, hj5, show 40 ≤ j by omega, show ¬(48 ≤ j) by omega,
                show ¬(56 ≤ j) by omega]
            · by_cases hj6 : j < 56
              · simp [hj0, hj1, hj2, hj3, hj4, hj5, hj6, show 48 ≤ j by omega,
                  show ¬(56 ≤ j) by omega]
              · by_cases hj7 : j < 64
                · simp [hj0, hj1, hj2, hj3, hj4, hj5, hj6, hj7, show 56 ≤ j by omega]
                · have hv : v.toNat.testBit j = false :=
                    Nat.testBit_lt_two_pow
                      (lt_of_lt_of_le v.toNat_lt_size
                        (Nat.pow_le_pow_right (by omega : 0 < 2) (by omega : 64 ≤ j)))
                  simp [hj0, hj1, hj2, hj3, hj4, hj5, hj6, hj7, hv]

/-- Predicate asserting that `ba` stores little-endian `v : UInt64` at byte offset `off`. -/
def ByteArrayHasU64LE (ba : ByteArray) (off : Nat) (v : UInt64) : Prop :=
  ∃ h : off + 8 ≤ ba.size,
    ba.data[off]'(by rw [← byteArray_size_eq]; omega) = v.toUInt8 ∧
    ba.data[off + 1]'(by rw [← byteArray_size_eq]; omega) = (v >>> 8).toUInt8 ∧
    ba.data[off + 2]'(by rw [← byteArray_size_eq]; omega) = (v >>> 16).toUInt8 ∧
    ba.data[off + 3]'(by rw [← byteArray_size_eq]; omega) = (v >>> 24).toUInt8 ∧
    ba.data[off + 4]'(by rw [← byteArray_size_eq]; omega) = (v >>> 32).toUInt8 ∧
    ba.data[off + 5]'(by rw [← byteArray_size_eq]; omega) = (v >>> 40).toUInt8 ∧
    ba.data[off + 6]'(by rw [← byteArray_size_eq]; omega) = (v >>> 48).toUInt8 ∧
    ba.data[off + 7]'(by rw [← byteArray_size_eq]; omega) = (v >>> 56).toUInt8

/-- Predicate asserting that `ba` stores little-endian `v : Limbs4` (32 bytes) at byte offset `off`. -/
def ByteArrayHasLimbs4LE (ba : ByteArray) (off : Nat) (v : Limbs4) : Prop :=
  ByteArrayHasU64LE ba off v.l0 ∧
  ByteArrayHasU64LE ba (off + 8) v.l1 ∧
  ByteArrayHasU64LE ba (off + 16) v.l2 ∧
  ByteArrayHasU64LE ba (off + 24) v.l3

theorem byteArrayHasU64LE_pushU64LE_self (ba : ByteArray) (v : UInt64) :
    ByteArrayHasU64LE (pushU64LE ba v) ba.size v :=
  ⟨by rw [pushU64LE_size], pushU64LE_get_offset ba v⟩

theorem byteArrayHasU64LE_pushU64LE_old {ba : ByteArray} {off : Nat} {u : UInt64}
    (h : ByteArrayHasU64LE ba off u) (v : UInt64) :
    ByteArrayHasU64LE (pushU64LE ba v) off u := by
  obtain ⟨hsz, h0, h1, h2, h3, h4, h5, h6, h7⟩ := h
  refine ⟨by rw [pushU64LE_size]; omega, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [pushU64LE_get_lt ba v (by omega)]; exact h0
  · rw [pushU64LE_get_lt ba v (by omega)]; exact h1
  · rw [pushU64LE_get_lt ba v (by omega)]; exact h2
  · rw [pushU64LE_get_lt ba v (by omega)]; exact h3
  · rw [pushU64LE_get_lt ba v (by omega)]; exact h4
  · rw [pushU64LE_get_lt ba v (by omega)]; exact h5
  · rw [pushU64LE_get_lt ba v (by omega)]; exact h6
  · rw [pushU64LE_get_lt ba v (by omega)]; exact h7

theorem pushLimbs4LE_size (ba : ByteArray) (v : Limbs4) :
    (pushLimbs4LE ba v).size = ba.size + 32 := by
  unfold pushLimbs4LE
  simp only [pushU64LE_size]

theorem byteArrayHasLimbs4LE_pushLimbs4LE_self (ba : ByteArray) (v : Limbs4) :
    ByteArrayHasLimbs4LE (pushLimbs4LE ba v) ba.size v := by
  unfold pushLimbs4LE ByteArrayHasLimbs4LE
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact byteArrayHasU64LE_pushU64LE_old (byteArrayHasU64LE_pushU64LE_old
      (byteArrayHasU64LE_pushU64LE_old (byteArrayHasU64LE_pushU64LE_self ba v.l0) v.l1) v.l2) v.l3
  · have h := byteArrayHasU64LE_pushU64LE_self (pushU64LE ba v.l0) v.l1
    rw [pushU64LE_size] at h
    exact byteArrayHasU64LE_pushU64LE_old (byteArrayHasU64LE_pushU64LE_old h v.l2) v.l3
  · have h := byteArrayHasU64LE_pushU64LE_self (pushU64LE (pushU64LE ba v.l0) v.l1) v.l2
    simp only [pushU64LE_size] at h
    rw [show ba.size + 8 + 8 = ba.size + 16 by omega] at h
    exact byteArrayHasU64LE_pushU64LE_old h v.l3
  · have h := byteArrayHasU64LE_pushU64LE_self
      (pushU64LE (pushU64LE (pushU64LE ba v.l0) v.l1) v.l2) v.l3
    simp only [pushU64LE_size] at h
    rw [show ba.size + 8 + 8 + 8 = ba.size + 24 by omega] at h
    exact h

theorem byteArrayHasLimbs4LE_pushLimbs4LE_old {ba : ByteArray} {off : Nat} {u : Limbs4}
    (h : ByteArrayHasLimbs4LE ba off u) (v : Limbs4) :
    ByteArrayHasLimbs4LE (pushLimbs4LE ba v) off u := by
  obtain ⟨h0, h1, h2, h3⟩ := h
  unfold pushLimbs4LE
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
    exact byteArrayHasU64LE_pushU64LE_old (byteArrayHasU64LE_pushU64LE_old
      (byteArrayHasU64LE_pushU64LE_old (byteArrayHasU64LE_pushU64LE_old ‹_› v.l0) v.l1) v.l2) v.l3

private theorem usize_ofNat_add_toNat (a k : Nat) (h : a + k < USize.size) :
    (USize.ofNat a + USize.ofNat k).toNat = a + k := by
  have ha : (USize.ofNat a).toNat = a := USize.toNat_ofNat_of_lt (by omega)
  rw [usize_add_toNat (off := USize.ofNat a) (k := k) (by rw [ha]; exact h), ha]

theorem ugetU64LE_eq_of_has {ba : ByteArray} {off : USize} {v : UInt64}
    (h1 : off.toNat + 8 ≤ ba.size) (h2 : off.toNat + 8 < USize.size)
    (hhas : ByteArrayHasU64LE ba off.toNat v) :
    ugetU64LE ba off h1 h2 = v := by
  obtain ⟨_, b0, b1, b2, b3, b4, b5, b6, b7⟩ := hhas
  unfold ugetU64LE
  simp only [byteArray_uget_eq]
  have e1 : (off + 1).toNat = off.toNat + 1 := usize_add_toNat (k := 1) (by omega)
  have e2 : (off + 2).toNat = off.toNat + 2 := usize_add_toNat (k := 2) (by omega)
  have e3 : (off + 3).toNat = off.toNat + 3 := usize_add_toNat (k := 3) (by omega)
  have e4 : (off + 4).toNat = off.toNat + 4 := usize_add_toNat (k := 4) (by omega)
  have e5 : (off + 5).toNat = off.toNat + 5 := usize_add_toNat (k := 5) (by omega)
  have e6 : (off + 6).toNat = off.toNat + 6 := usize_add_toNat (k := 6) (by omega)
  have e7 : (off + 7).toNat = off.toNat + 7 := usize_add_toNat (k := 7) (by omega)
  simp only [e1, e2, e3, e4, e5, e6, e7, b0, b1, b2, b3, b4, b5, b6, b7]
  exact uint64_reconstruct_le v

/-! ## Section 2: Signed-digit window recoding -/

private theorem nat_testBit_add_mul_pow {a b n k : Nat} (ha : a < 2 ^ n) :
    (a + 2 ^ n * b).testBit k = if k < n then a.testBit k else b.testBit (k - n) := by
  rw [Nat.add_comm]
  by_cases hk : k < n
  · simp only [hk, ↓reduceIte]
    have h2 : (2 ^ n * b + a) / 2 ^ k = 2 ^ (n - k) * b + a / 2 ^ k := by
      have hpow : 2 ^ n * b = 2 ^ k * (2 ^ (n - k) * b) := by
        rw [← Nat.mul_assoc, ← Nat.pow_add, show k + (n - k) = n by omega]
      rw [hpow, Nat.mul_add_div (Nat.pow_pos (by omega : 0 < 2))]
    rw [Nat.testBit_eq_decide_div_mod_eq, Nat.testBit_eq_decide_div_mod_eq, h2]
    have h2pos : 2 ∣ 2 ^ (n - k) := dvd_pow_self 2 (by omega)
    rcases h2pos with ⟨t, ht⟩
    rw [ht, Nat.mul_assoc, Nat.mul_add_mod]
  · simp only [hk, ↓reduceIte]
    have hdiv : (2 ^ n * b + a) / 2 ^ k = b / 2 ^ (k - n) := by
      have hpow : 2 ^ k = 2 ^ n * 2 ^ (k - n) := by
        rw [← Nat.pow_add, show n + (k - n) = k by omega]
      rw [hpow, ← Nat.div_div_eq_div_mul,
        Nat.mul_add_div (Nat.pow_pos (by omega : 0 < 2)), Nat.div_eq_of_lt ha, Nat.add_zero]
    rw [Nat.testBit_eq_decide_div_mod_eq, Nat.testBit_eq_decide_div_mod_eq, hdiv]

private theorem limbs4_toNat_testBit (s : Limbs4) (k : Nat) :
    s.toNat.testBit k =
      if k < 64 then s.l0.toNat.testBit k
      else if k < 128 then s.l1.toNat.testBit (k - 64)
      else if k < 192 then s.l2.toNat.testBit (k - 128)
      else if k < 256 then s.l3.toNat.testBit (k - 192)
      else false := by
  have hlt0 : s.l0.toNat < 2 ^ 64 := s.l0.toNat_lt_size
  have hlt1 : s.l1.toNat < 2 ^ 64 := s.l1.toNat_lt_size
  have hlt2 : s.l2.toNat < 2 ^ 64 := s.l2.toNat_lt_size
  have hlt3 : s.l3.toNat < 2 ^ 64 := s.l3.toNat_lt_size
  have hto : s.toNat =
      s.l0.toNat + 2 ^ 64 * (s.l1.toNat + 2 ^ 64 * (s.l2.toNat + 2 ^ 64 * s.l3.toNat)) := by
    unfold Limbs4.toNat; ring
  rw [hto, nat_testBit_add_mul_pow hlt0]
  by_cases h0 : k < 64
  · simp [h0]
  · simp only [h0, ↓reduceIte]
    rw [nat_testBit_add_mul_pow hlt1]
    by_cases h1 : k < 128
    · have : k - 64 < 64 := by omega
      simp [h1, this]
    · have : ¬(k - 64 < 64) := by omega
      simp only [h1, this, ↓reduceIte]
      rw [show k - 64 - 64 = k - 128 by omega]
      rw [nat_testBit_add_mul_pow hlt2]
      by_cases h2 : k < 192
      · have : k - 128 < 64 := by omega
        simp [h2, this]
      · have : ¬(k - 128 < 64) := by omega
        simp only [h2, this, ↓reduceIte]
        rw [show k - 128 - 64 = k - 192 by omega]
        by_cases h3 : k < 256
        · simp [h3]
        · simp only [h3, ↓reduceIte]
          exact Nat.testBit_lt_two_pow
            (lt_of_lt_of_le hlt3 (Nat.pow_le_pow_right (by omega) (by omega)))

private theorem selectLimb4_toNat_testBit (s : Limbs4) (idx j : Nat) (hj : j < 64) :
    (selectLimb4 s.l0 s.l1 s.l2 s.l3 idx).toNat.testBit j =
      s.toNat.testBit (64 * idx + j) := by
  rw [limbs4_toNat_testBit]
  match idx with
  | 0 =>
    dsimp only [selectLimb4]
    have h0 : 64 * 0 + j < 64 := by omega
    simp only [h0, ↓reduceIte]
    exact congrArg (Nat.testBit s.l0.toNat) (by omega)
  | 1 =>
    dsimp only [selectLimb4]
    have h0 : ¬(64 * 1 + j < 64) := by omega
    have h1 : 64 * 1 + j < 128 := by omega
    simp only [h0, h1, ↓reduceIte]
    exact congrArg (Nat.testBit s.l1.toNat) (by omega)
  | 2 =>
    dsimp only [selectLimb4]
    have h0 : ¬(64 * 2 + j < 64) := by omega
    have h1 : ¬(64 * 2 + j < 128) := by omega
    have h2 : 64 * 2 + j < 192 := by omega
    simp only [h0, h1, h2, ↓reduceIte]
    exact congrArg (Nat.testBit s.l2.toNat) (by omega)
  | 3 =>
    dsimp only [selectLimb4]
    have h0 : ¬(64 * 3 + j < 64) := by omega
    have h1 : ¬(64 * 3 + j < 128) := by omega
    have h2 : ¬(64 * 3 + j < 192) := by omega
    have h3 : 64 * 3 + j < 256 := by omega
    simp only [h0, h1, h2, h3, ↓reduceIte]
    exact congrArg (Nat.testBit s.l3.toNat) (by omega)
  | idx + 4 =>
    dsimp only [selectLimb4]
    have h0 : ¬(64 * (idx + 4) + j < 64) := by omega
    have h1 : ¬(64 * (idx + 4) + j < 128) := by omega
    have h2 : ¬(64 * (idx + 4) + j < 192) := by omega
    have h3 : ¬(64 * (idx + 4) + j < 256) := by omega
    simp only [h0, h1, h2, h3, ↓reduceIte]
    simp

/-- `extractWindowPre` with precomputed parameters equals `extractWindow4` for `1 ≤ c ≤ 63`. -/
theorem extractWindowPre_eq_extractWindow4 (s0 s1 s2 s3 : UInt64) (c w : Nat)
    (hc1 : 1 ≤ c) (hc63 : c ≤ 63) :
    let bitPos := w * c
    let limbIdx := bitPos / 64
    let bitOffNat := bitPos % 64
    let bitOff : UInt64 := bitOffNat.toUInt64
    let spans : Bool := bitOffNat + c > 64
    let hiShift : UInt64 := (64 - bitOffNat).toUInt64
    let mask : UInt64 := (1 <<< c.toUInt64) - 1
    extractWindowPre s0 s1 s2 s3 limbIdx bitOff spans hiShift mask =
      extractWindow4 s0 s1 s2 s3 c w := by
  dsimp only [extractWindowPre, extractWindow4]
  have hguard : (c == 0 || c > 63) = false := by
    simp only [Bool.or_eq_false_iff, beq_eq_false_iff_ne, decide_eq_false_iff_not]
    omega
  rw [hguard]
  simp only [Bool.false_eq_true, ↓reduceIte]
  by_cases hsp : w * c % 64 + c ≤ 64
  · have hsp' : ¬(w * c % 64 + c > 64) := by omega
    simp [hsp, hsp']
  · have hsp' : w * c % 64 + c > 64 := by omega
    simp [hsp, hsp']

private theorem uint64_one_shiftLeft_toNat (k : Nat) (hk : k < 64) :
    ((1 : UInt64) <<< k.toUInt64).toNat = 2 ^ k := by
  have hk64 : k.toUInt64.toNat % 64 = k := uint64_toNat_ofNat_lt64 hk
  rw [UInt64.toNat_shiftLeft, hk64, show (1 : UInt64).toNat = 1 from rfl,
    Nat.shiftLeft_eq, Nat.one_mul]
  exact Nat.mod_eq_of_lt (Nat.pow_lt_pow_right (by omega) hk)

private theorem uint64_mask_toNat (c : Nat) (hc : c < 64) :
    (((1 : UInt64) <<< c.toUInt64) - 1).toNat = 2 ^ c - 1 := by
  have h1 : ((1 : UInt64) <<< c.toUInt64).toNat = 2 ^ c := uint64_one_shiftLeft_toNat c hc
  have hpos : (1 : UInt64).toNat ≤ ((1 : UInt64) <<< c.toUInt64).toNat := by
    rw [h1]; exact Nat.one_le_pow c 2 (by omega)
  rw [UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr hpos), h1]
  rfl

/-- `extractWindow s c w` extracts exact bits `[w*c, (w+1)*c)` of `s.toNat` for `1 ≤ c ≤ 63`. -/
theorem extractWindow_eq (s : Limbs4) (c w : Nat) (hc1 : 1 ≤ c) (hc63 : c ≤ 63) :
    extractWindow s c w = (s.toNat / 2 ^ (w * c)) % 2 ^ c := by
  unfold extractWindow extractWindow4
  have hguard : (c == 0 || c > 63) = false := by
    simp only [Bool.or_eq_false_iff, beq_eq_false_iff_ne, decide_eq_false_iff_not]
    omega
  rw [hguard]
  simp only [Bool.false_eq_true, ↓reduceIte]
  set bitPos := w * c
  set limbIdx := bitPos / 64
  set bitOff := bitPos % 64
  have hbitOff_lt : bitOff < 64 := Nat.mod_lt bitPos (by omega)
  have hbitPos_eq : 64 * limbIdx + bitOff = bitPos := Nat.div_add_mod bitPos 64
  have hbitOff_mod : bitOff.toUInt64.toNat % 64 = bitOff := uint64_toNat_ofNat_lt64 hbitOff_lt
  have hmask_nat : (((1 : UInt64) <<< c.toUInt64) - 1).toNat = 2 ^ c - 1 :=
    uint64_mask_toNat c (by omega)
  have hmask_tb : ∀ j, ((((1 : UInt64) <<< c.toUInt64) - 1).toNat).testBit j = decide (j < c) := by
    intro j
    rw [hmask_nat, Nat.testBit_two_pow_sub_one]
  apply Nat.eq_of_testBit_eq
  intro j
  rw [Nat.testBit_mod_two_pow, Nat.testBit_div_two_pow]
  by_cases hsp : bitOff + c ≤ 64
  · simp only [hsp, ↓reduceIte, UInt64.toNat_and, Nat.testBit_and, hmask_tb]
    by_cases hj : j < c
    · simp only [hj, decide_true, Bool.and_true, Bool.true_and]
      rw [UInt64.toNat_shiftRight, hbitOff_mod, Nat.shiftRight_eq_div_pow,
        Nat.testBit_div_two_pow, Nat.add_comm j bitOff,
        selectLimb4_toNat_testBit s limbIdx (bitOff + j) (by omega)]
      congr 1; omega
    · simp only [hj, decide_false, Bool.and_false, Bool.false_and]
  · simp only [hsp, ↓reduceIte, UInt64.toNat_and, UInt64.toNat_or, Nat.testBit_and,
      Nat.testBit_or, hmask_tb]
    by_cases hj : j < c
    · simp only [hj, decide_true, Bool.and_true, Bool.true_and]
      have hhiOff_lt : 64 - bitOff < 64 := by omega
      have hhiOff_mod : (64 - bitOff).toUInt64.toNat % 64 = 64 - bitOff :=
        uint64_toNat_ofNat_lt64 hhiOff_lt
      have hlo_tb : ((selectLimb4 s.l0 s.l1 s.l2 s.l3 limbIdx >>> bitOff.toUInt64).toNat).testBit j =
          if bitOff + j < 64 then s.toNat.testBit (bitPos + j) else false := by
        rw [UInt64.toNat_shiftRight, hbitOff_mod, Nat.shiftRight_eq_div_pow,
          Nat.testBit_div_two_pow]
        by_cases hbj : bitOff + j < 64
        · simp only [hbj, ↓reduceIte]
          rw [show j + bitOff = bitOff + j by omega,
            selectLimb4_toNat_testBit s limbIdx (bitOff + j) hbj]
          congr 1; omega
        · simp only [hbj, ↓reduceIte]
          exact Nat.testBit_lt_two_pow
            (lt_of_lt_of_le (selectLimb4 s.l0 s.l1 s.l2 s.l3 limbIdx).toNat_lt_size
              (Nat.pow_le_pow_right (by omega : 0 < 2) (by omega : 64 ≤ j + bitOff)))
      have hhi_tb : ((selectLimb4 s.l0 s.l1 s.l2 s.l3 (limbIdx + 1) <<<
            (64 - bitOff).toUInt64).toNat).testBit j =
          if 64 - bitOff ≤ j then s.toNat.testBit (bitPos + j) else false := by
        rw [UInt64.toNat_shiftLeft, hhiOff_mod, Nat.shiftLeft_eq,
          show (2 ^ 64 : Nat) = 2 ^ 64 from rfl, Nat.testBit_mod_two_pow]
        have hj64 : j < 64 := by omega
        simp only [hj64, decide_true, Bool.true_and]
        rw [Nat.mul_comm, Nat.testBit_two_pow_mul]
        by_cases hge : 64 - bitOff ≤ j
        · simp only [hge, decide_true, Bool.true_and, ↓reduceIte]
          have hsub64 : j - (64 - bitOff) < 64 := Nat.lt_of_le_of_lt (Nat.sub_le _ _) hj64
          rw [selectLimb4_toNat_testBit s (limbIdx + 1) (j - (64 - bitOff)) hsub64]
          congr 1
          have : 64 * (limbIdx + 1) + (j - (64 - bitOff)) = (64 * limbIdx + bitOff) + j := by omega
          rw [this, hbitPos_eq]
        · simp [hge]
      rw [hlo_tb, hhi_tb, show j + bitPos = bitPos + j by omega]
      by_cases hbj : bitOff + j < 64
      · have hnot : ¬(64 - bitOff ≤ j) := by omega
        simp [hbj, hnot]
      · have hge : 64 - bitOff ≤ j := by omega
        simp [hbj, hge]
    · simp only [hj, decide_false, Bool.and_false, Bool.false_and]

theorem extractWindow_lt (s : Limbs4) (c w : Nat) (hc1 : 1 ≤ c) (hc63 : c ≤ 63) :
    extractWindow s c w < 2 ^ c := by
  rw [extractWindow_eq s c w hc1 hc63]
  exact Nat.mod_lt _ (by positivity)

theorem carryIntoWindow4_le_one (s0 s1 s2 s3 : UInt64) (c : Nat) (half : UInt64) (w : Nat) :
    (carryIntoWindow4 s0 s1 s2 s3 c half w).toNat ≤ 1 := by
  induction w with
  | zero => simp [carryIntoWindow4]
  | succ w ih =>
    unfold carryIntoWindow4
    dsimp only
    split_ifs <;> simp [ih]

theorem carryIntoWindow_le_one (s : Limbs4) (c w : Nat) :
    carryIntoWindow s c w ≤ 1 :=
  carryIntoWindow4_le_one s.l0 s.l1 s.l2 s.l3 c (1 <<< (c - 1).toUInt64) w

/-- Exact signed-digit carry recurrence: `carry(w+1) = 1` iff `raw(w) + carry(w) > 2^(c-1)`. -/
theorem carryIntoWindow_succ (s : Limbs4) (c w : Nat) (hc2 : 2 ≤ c) (hc63 : c ≤ 63) :
    carryIntoWindow s c (w + 1) =
      if extractWindow s c w + carryIntoWindow s c w > 2 ^ (c - 1) then 1 else 0 := by
  unfold carryIntoWindow extractWindow
  conv_lhs => unfold carryIntoWindow4
  dsimp only
  set half : UInt64 := 1 <<< (c - 1).toUInt64
  have hhalf : half.toNat = 2 ^ (c - 1) := uint64_one_shiftLeft_toNat (c - 1) (by omega)
  set raw : UInt64 := extractWindow4 s.l0 s.l1 s.l2 s.l3 c w
  set cy : UInt64 := carryIntoWindow4 s.l0 s.l1 s.l2 s.l3 c half w
  have hcy : cy.toNat ≤ 1 := carryIntoWindow4_le_one s.l0 s.l1 s.l2 s.l3 c half w
  by_cases hgt : raw > half
  · have hgtN : raw.toNat > 2 ^ (c - 1) := by
      rw [← hhalf]; exact UInt64.lt_iff_toNat_lt.mp hgt
    have hsum : raw.toNat + cy.toNat > 2 ^ (c - 1) := by omega
    simp [hgt, hsum]
  · by_cases hlt : raw < half
    · have hltN : raw.toNat < 2 ^ (c - 1) := by
        rw [← hhalf]; exact UInt64.lt_iff_toNat_lt.mp hlt
      have hsum : ¬(raw.toNat + cy.toNat > 2 ^ (c - 1)) := by omega
      simp [hgt, hlt, hsum]
    · have heq : raw.toNat = 2 ^ (c - 1) := by
        have h1 : ¬(half.toNat < raw.toNat) := fun h => hgt (UInt64.lt_iff_toNat_lt.mpr h)
        have h2 : ¬(raw.toNat < half.toNat) := fun h => hlt (UInt64.lt_iff_toNat_lt.mpr h)
        omega
      simp only [hgt, hlt, ↓reduceIte, heq]
      by_cases hcy1 : cy.toNat = 1
      · simp [hcy1]
      · have hcy0 : cy.toNat = 0 := by omega
        simp [hcy0]

/-- Signed integer value of window `w` of width `c` for scalar `s`. -/
def signedDigitInt (s : Limbs4) (c w : Nat) : Int :=
  let (isNeg, mag) := signedWindowDigit s c w
  if isNeg then -(mag : Int) else (mag : Int)

/-- Bounds and one-step signed-digit recurrence for `signedWindowDigit` (`2 ≤ c ≤ 63`). -/
theorem signedWindowDigit_spec (s : Limbs4) (c w : Nat) (hc2 : 2 ≤ c) (hc63 : c ≤ 63) :
    let (isNeg, mag) := signedWindowDigit s c w
    mag ≤ 2 ^ (c - 1) ∧
    (isNeg = true → mag < 2 ^ (c - 1)) ∧
    (if isNeg then -(mag : Int) else (mag : Int)) +
      (carryIntoWindow s c (w + 1) : Int) * (2 ^ c : Int) =
      (extractWindow s c w : Int) + (carryIntoWindow s c w : Int) := by
  have hraw_lt : extractWindow s c w < 2 ^ c := extractWindow_lt s c w (by omega) hc63
  have hcy_le : carryIntoWindow s c w ≤ 1 := carryIntoWindow_le_one s c w
  have hhalf : ((1 : UInt64) <<< (c - 1).toUInt64).toNat = 2 ^ (c - 1) :=
    uint64_one_shiftLeft_toNat (c - 1) (by omega)
  have hfull : ((1 : UInt64) <<< c.toUInt64).toNat = 2 ^ c :=
    uint64_one_shiftLeft_toNat c (by omega)
  have h2c : 2 ^ c = 2 * 2 ^ (c - 1) := by
    conv_lhs => rw [show c = (c - 1) + 1 by omega, Nat.pow_succ']
  have h2c64 : 2 ^ c < 2 ^ 64 := Nat.pow_lt_pow_right (by omega) (by omega)
  have hval_lt : extractWindow s c w + carryIntoWindow s c w ≤ 2 ^ c := by omega
  rw [carryIntoWindow_succ s c w hc2 hc63]
  unfold signedWindowDigit
  dsimp only
  set halfU : UInt64 := 1 <<< (c - 1).toUInt64
  set fullU : UInt64 := 1 <<< c.toUInt64
  set rawU : UInt64 := extractWindow4 s.l0 s.l1 s.l2 s.l3 c w
  set cyU : UInt64 := carryIntoWindow4 s.l0 s.l1 s.l2 s.l3 c halfU w
  have hrawU : rawU.toNat = extractWindow s c w := rfl
  have hcyU : cyU.toNat = carryIntoWindow s c w := rfl
  have hvalU_nat : (rawU + cyU).toNat = extractWindow s c w + carryIntoWindow s c w := by
    rw [UInt64.toNat_add, hrawU, hcyU]
    exact Nat.mod_eq_of_lt (by omega)
  by_cases hle : rawU + cyU ≤ halfU
  · have hleN : extractWindow s c w + carryIntoWindow s c w ≤ 2 ^ (c - 1) := by
      rw [← hvalU_nat, ← hhalf]; exact UInt64.le_iff_toNat_le.mp hle
    have hnotgt : ¬(extractWindow s c w + carryIntoWindow s c w > 2 ^ (c - 1)) := by omega
    simp only [hle, ↓reduceIte, hnotgt, Bool.false_eq_true, false_implies, true_and, hvalU_nat]
    refine ⟨hleN, ?_⟩
    simp
  · have hgtN : extractWindow s c w + carryIntoWindow s c w > 2 ^ (c - 1) := by
      have hnotle : ¬((rawU + cyU).toNat ≤ halfU.toNat) :=
        fun h => hle (UInt64.le_iff_toNat_le.mpr h)
      rw [hvalU_nat, hhalf] at hnotle
      omega
    have hsub_nat : (fullU - (rawU + cyU)).toNat =
        2 ^ c - (extractWindow s c w + carryIntoWindow s c w) := by
      have hle_full : rawU + cyU ≤ fullU :=
        UInt64.le_iff_toNat_le.mpr (by rw [hvalU_nat, hfull]; exact hval_lt)
      rw [UInt64.toNat_sub_of_le _ _ hle_full, hfull, hvalU_nat]
    simp only [hle, ↓reduceIte, hgtN, true_implies, hsub_nat]
    refine ⟨by omega, by omega, ?_⟩
    have hsub_int : ((2 ^ c - (extractWindow s c w + carryIntoWindow s c w) : Nat) : Int) =
        (2 ^ c : Int) - ((extractWindow s c w : Int) + (carryIntoWindow s c w : Int)) := by
      have h1 : (extractWindow s c w + carryIntoWindow s c w : Nat) ≤ 2 ^ c := hval_lt
      have h2 := Int.ofNat_sub h1
      push_cast at h2
      exact h2
    rw [hsub_int]
    ring

/-- Signed digit lower bound: `-(2^(c-1) - 1) ≤ signedDigitInt s c w`. -/
theorem signedDigitInt_ge (s : Limbs4) (c w : Nat) (hc2 : 2 ≤ c) (hc63 : c ≤ 63) :
    -((2 ^ (c - 1) : Int) - 1) ≤ signedDigitInt s c w := by
  have hspec := signedWindowDigit_spec s c w hc2 hc63
  unfold signedDigitInt
  rcases h : signedWindowDigit s c w with ⟨isNeg, mag⟩
  rw [h] at hspec
  dsimp only at hspec ⊢
  cases isNeg
  · simp only [Bool.false_eq_true, ↓reduceIte]
    have : (1 : Int) ≤ 2 ^ (c - 1) := by
      exact_mod_cast Nat.one_le_pow (c - 1) 2 (by omega)
    omega
  · simp only [↓reduceIte]
    have hlt : (mag : Int) < (2 ^ (c - 1) : Int) := by exact_mod_cast hspec.2.1 rfl
    omega

/-- Exact telescoping identity over the first `k` signed windows. -/
theorem signedDigitInt_telescope (s : Limbs4) (c k : Nat) (hc2 : 2 ≤ c) (hc63 : c ≤ 63) :
    (∑ w ∈ Finset.range k, signedDigitInt s c w * (2 ^ (w * c) : Int)) +
      (carryIntoWindow s c k : Int) * (2 ^ (k * c) : Int) =
      ((s.toNat % 2 ^ (k * c) : Nat) : Int) := by
  induction k with
  | zero =>
    simp [carryIntoWindow, carryIntoWindow4]
  | succ k ih =>
    rw [Finset.sum_range_succ]
    have hstep := (signedWindowDigit_spec s c k hc2 hc63).2.2
    have hdig : signedDigitInt s c k +
        (carryIntoWindow s c (k + 1) : Int) * (2 ^ c : Int) =
        (extractWindow s c k : Int) + (carryIntoWindow s c k : Int) := hstep
    have hpow : (2 ^ ((k + 1) * c) : Int) = (2 ^ c : Int) * (2 ^ (k * c) : Int) := by
      rw [Nat.succ_mul, Nat.add_comm, pow_add]
    have hmod : s.toNat % 2 ^ ((k + 1) * c) =
        s.toNat % 2 ^ (k * c) + ((s.toNat / 2 ^ (k * c)) % 2 ^ c) * 2 ^ (k * c) := by
      rw [Nat.succ_mul, pow_add, Nat.mod_mul, Nat.mul_comm (2 ^ (k * c))]
    have hraw : extractWindow s c k = (s.toNat / 2 ^ (k * c)) % 2 ^ c :=
      extractWindow_eq s c k (by omega) hc63
    calc
      (∑ w ∈ Finset.range k, signedDigitInt s c w * (2 ^ (w * c) : Int)) +
          signedDigitInt s c k * (2 ^ (k * c) : Int) +
          (carryIntoWindow s c (k + 1) : Int) * (2 ^ ((k + 1) * c) : Int)
          = (∑ w ∈ Finset.range k, signedDigitInt s c w * (2 ^ (w * c) : Int)) +
              (signedDigitInt s c k + (carryIntoWindow s c (k + 1) : Int) * (2 ^ c : Int)) *
              (2 ^ (k * c) : Int) := by rw [hpow]; ring
      _ = (∑ w ∈ Finset.range k, signedDigitInt s c w * (2 ^ (w * c) : Int)) +
              ((extractWindow s c k : Int) + (carryIntoWindow s c k : Int)) *
              (2 ^ (k * c) : Int) := by rw [hdig]
      _ = ((∑ w ∈ Finset.range k, signedDigitInt s c w * (2 ^ (w * c) : Int)) +
              (carryIntoWindow s c k : Int) * (2 ^ (k * c) : Int)) +
              (extractWindow s c k : Int) * (2 ^ (k * c) : Int) := by ring
      _ = ((s.toNat % 2 ^ (k * c) : Nat) : Int) +
              (((s.toNat / 2 ^ (k * c)) % 2 ^ c : Nat) : Int) * (2 ^ (k * c) : Int) := by
            rw [ih, hraw]
      _ = ((s.toNat % 2 ^ ((k + 1) * c) : Nat) : Int) := by
            rw [hmod]; push_cast; ring

private theorem geom_sum_pow_two (c k : Nat) :
    ((2 ^ c : Int) - 1) * (∑ w ∈ Finset.range k, (2 ^ (w * c) : Int)) + 1 =
      (2 ^ (k * c) : Int) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ, mul_add, add_right_comm, ih]
    rw [Nat.succ_mul, pow_add]
    ring

theorem numWindows_mul_ge (c : Nat) (hc : 1 ≤ c) : 256 ≤ numWindows c * c := by
  unfold numWindows
  have hdiv := Nat.div_add_mod (255 + c) c
  have hmod : (255 + c) % c < c := Nat.mod_lt (255 + c) (by omega)
  have hcomm : c * ((255 + c) / c) = (255 + c) / c * c := Nat.mul_comm _ _
  omega

theorem numWindows_pos (c : Nat) (hc : 1 ≤ c) : 0 < numWindows c := by
  have h := numWindows_mul_ge c hc
  by_contra h0
  have h0' : numWindows c = 0 := by omega
  rw [h0', Nat.zero_mul] at h
  omega

/-- For any canonical 255-bit scalar (`s.toNat < 2^255`) and `2 ≤ c ≤ 63`, the carry out of the
top window `numWindows c` is strictly `0`. -/
theorem carryIntoWindow_numWindows_eq_zero (s : Limbs4) (c : Nat)
    (hs : s.toNat < 2 ^ 255) (hc2 : 2 ≤ c) (hc63 : c ≤ 63) :
    carryIntoWindow s c (numWindows c) = 0 := by
  set nw := numWindows c
  have hge : 256 ≤ nw * c := numWindows_mul_ge c (by omega)
  have hcy_le : carryIntoWindow s c nw ≤ 1 := carryIntoWindow_le_one s c nw
  by_contra hne
  have hcy1 : carryIntoWindow s c nw = 1 := by omega
  have htel := signedDigitInt_telescope s c nw hc2 hc63
  have hs_lt_pow : s.toNat < 2 ^ (nw * c) :=
    lt_of_lt_of_le hs (Nat.pow_le_pow_right (by omega) (by omega))
  rw [hcy1, Nat.mod_eq_of_lt hs_lt_pow] at htel
  simp only [Nat.cast_one, one_mul] at htel
  have hsum_ge :
      -((2 ^ (c - 1) : Int) - 1) * (∑ w ∈ Finset.range nw, (2 ^ (w * c) : Int)) ≤
        ∑ w ∈ Finset.range nw, signedDigitInt s c w * (2 ^ (w * c) : Int) := by
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro w _
    exact mul_le_mul_of_nonneg_right (signedDigitInt_ge s c w hc2 hc63) (by positivity)
  have hgeom := geom_sum_pow_two c nw
  have h2c : (2 ^ c : Int) = 2 * (2 ^ (c - 1) : Int) := by
    have : 2 ^ c = 2 * 2 ^ (c - 1) := by
      conv_lhs => rw [show c = (c - 1) + 1 by omega, Nat.pow_succ']
    exact_mod_cast this
  have hS_nonneg : (0 : Int) ≤ ∑ w ∈ Finset.range nw, (2 ^ (w * c) : Int) :=
    Finset.sum_nonneg fun w _ => by positivity
  have h2sum : 1 - (2 ^ (nw * c) : Int) ≤
      2 * (∑ w ∈ Finset.range nw, signedDigitInt s c w * (2 ^ (w * c) : Int)) := by
    have h1 : -((2 ^ c : Int) - 1) * (∑ w ∈ Finset.range nw, (2 ^ (w * c) : Int)) ≤
        2 * (-((2 ^ (c - 1) : Int) - 1) * (∑ w ∈ Finset.range nw, (2 ^ (w * c) : Int))) := by
      have : 2 * (-((2 ^ (c - 1) : Int) - 1)) = -((2 ^ c : Int) - 2) := by omega
      nlinarith
    linarith
  have hpow256 : (2 ^ 256 : Int) ≤ (2 ^ (nw * c) : Int) := by
    exact_mod_cast Nat.pow_le_pow_right (by omega : 0 < 2) hge
  have hs_int : (s.toNat : Int) < (2 ^ 255 : Int) := by exact_mod_cast hs
  have h256 : (2 ^ 256 : Int) = 2 * (2 ^ 255 : Int) := by norm_num
  linarith

/-- Exact signed-digit telescoping sum identity: for every canonical scalar `s.toNat < 2^255` and
window width `2 ≤ c ≤ 63`, `∑_{w < numWindows c} signedDigitInt s c w * 2^(w*c) = s.toNat`. -/
theorem signedDigitInt_sum_eq (s : Limbs4) (c : Nat)
    (hs : s.toNat < 2 ^ 255) (hc2 : 2 ≤ c) (hc63 : c ≤ 63) :
    ∑ w ∈ Finset.range (numWindows c), signedDigitInt s c w * (2 ^ (w * c) : Int) =
      (s.toNat : Int) := by
  have htel := signedDigitInt_telescope s c (numWindows c) hc2 hc63
  have hcy := carryIntoWindow_numWindows_eq_zero s c hs hc2 hc63
  have hge : 256 ≤ numWindows c * c := numWindows_mul_ge c (by omega)
  have hs_lt_pow : s.toNat < 2 ^ (numWindows c * c) :=
    lt_of_lt_of_le hs (Nat.pow_le_pow_right (by omega) (by omega))
  rw [hcy, Nat.mod_eq_of_lt hs_lt_pow] at htel
  simpa using htel

theorem clampWindowBits_ge_two (c : Nat) : 2 ≤ clampWindowBits c := by
  unfold clampWindowBits; split_ifs <;> omega

theorem clampWindowBits_le_18 (c : Nat) : clampWindowBits c ≤ 18 := by
  unfold clampWindowBits; split_ifs <;> omega

end MSM

/-! ## Section 3: Generic XYZZ projective algebra over any `[FieldModel F]` -/

section GenericXYZZ

variable {F : Type} [FieldModel F]

/-- Map an XYZZ projective quadruple `(X, Y, ZZ, ZZZ)` (`ZZ = Z²`, `ZZZ = Z³`) to an affine
`CurvePoint F` (`𝒪` when `ZZ = 0`, else `(X / ZZ, Y / ZZZ)`). -/
def xyzzToCurvePoint (X Y ZZ ZZZ : F) : CurvePoint F :=
  if ZZ = 0 then CurvePoint.inf
  else ⟨X * ZZ⁻¹, Y * ZZZ⁻¹, 0⟩

/-- Valid XYZZ projective invariant: `ZZ = Z²`, `ZZZ = Z³` for some `Z : F`, and the represented
affine point lies on `y² = x³ + b`. -/
def xyzzValid (b : F) (X Y ZZ ZZZ : F) : Prop :=
  (∃ Z : F, ZZ = Z * Z ∧ ZZZ = Z * Z * Z) ∧ onCurve b (xyzzToCurvePoint X Y ZZ ZZZ)

theorem xyzzToCurvePoint_inf : xyzzToCurvePoint (0 : F) 0 0 0 = CurvePoint.inf := by
  simp [xyzzToCurvePoint]

theorem xyzzValid_inf (b : F) : xyzzValid b (0 : F) 0 0 0 :=
  ⟨⟨0, by simp, by simp⟩, by rw [xyzzToCurvePoint_inf]; exact onCurve_inf b⟩

/-- Pure algebraic `dbl-2008-s-1` XYZZ doubling over any `[FieldModel F]`. -/
def xyzzDouble (X Y ZZ ZZZ : F) : F × F × F × F :=
  if ZZ = 0 ∨ Y = 0 then (0, 0, 0, 0)
  else
    let u := Y + Y
    let v := u * u
    let w := u * v
    let s := X * v
    let xSq := X * X
    let m := (xSq + xSq) + xSq
    let x3 := m * m - (s + s)
    let y3 := m * (s - x3) - w * Y
    let zz3 := v * ZZ
    let zzz3 := w * ZZZ
    (x3, y3, zz3, zzz3)

/-- `dbl-2008-s-1` preserves the `ZZ = Z²`, `ZZZ = Z³` invariant and agrees with `pointDouble`. -/
theorem xyzzDouble_spec (h3 : 3 < FieldModel.modulus F) {b : F} (X Y ZZ ZZZ : F)
    (hval : xyzzValid b X Y ZZ ZZZ) :
    let r := xyzzDouble X Y ZZ ZZZ
    xyzzValid b r.1 r.2.1 r.2.2.1 r.2.2.2 ∧
    xyzzToCurvePoint r.1 r.2.1 r.2.2.1 r.2.2.2 = pointDouble (xyzzToCurvePoint X Y ZZ ZZZ) := by
  have h2ne : (2 : F) ≠ 0 := FieldModel.two_ne_zero (by omega)
  rcases hval with ⟨⟨Z, hZZ, hZZZ⟩, hon⟩
  by_cases hZZ0 : ZZ = 0
  · dsimp only [xyzzDouble]
    simp only [hZZ0, true_or, ↓reduceIte]
    exact ⟨xyzzValid_inf b, by simp [xyzzToCurvePoint, pointDouble, CurvePoint.inf]⟩
  · have hZ : Z ≠ 0 := by intro hz; apply hZZ0; rw [hZZ, hz, mul_zero]
    have hZZZ_ne : ZZZ ≠ 0 := by rw [hZZZ]; exact mul_ne_zero (mul_ne_zero hZ hZ) hZ
    by_cases hY0 : Y = 0
    · dsimp only [xyzzDouble]
      simp only [hZZ0, hY0, or_true, ↓reduceIte]
      exact ⟨xyzzValid_inf b, by simp [xyzzToCurvePoint, hZZ0, pointDouble, CurvePoint.inf]⟩
    · have h2Y : Y + Y ≠ 0 := by
        rw [← two_mul]; exact mul_ne_zero h2ne hY0
      have hv : (Y + Y) * (Y + Y) ≠ 0 := mul_ne_zero h2Y h2Y
      have hzz3_ne : ((Y + Y) * (Y + Y)) * ZZ ≠ 0 := mul_ne_zero hv hZZ0
      have hZ3_rel : ((Y + Y) * (Y + Y)) * ZZ = ((Y + Y) * Z) * ((Y + Y) * Z) ∧
          ((Y + Y) * ((Y + Y) * (Y + Y))) * ZZZ =
            ((Y + Y) * Z) * ((Y + Y) * Z) * ((Y + Y) * Z) := by
        rw [hZZ, hZZZ]; constructor <;> ring
      have hySum : Y * ZZZ⁻¹ + Y * ZZZ⁻¹ ≠ 0 := by
        have h : Y * ZZZ⁻¹ + Y * ZZZ⁻¹ = (Y + Y) * ZZZ⁻¹ := by ring
        rw [h]; exact mul_ne_zero h2Y (inv_ne_zero hZZZ_ne)
      have hpt : xyzzToCurvePoint (xyzzDouble X Y ZZ ZZZ).1 (xyzzDouble X Y ZZ ZZZ).2.1
          (xyzzDouble X Y ZZ ZZZ).2.2.1 (xyzzDouble X Y ZZ ZZZ).2.2.2 =
          pointDouble (xyzzToCurvePoint X Y ZZ ZZZ) := by
        simp only [xyzzDouble, hZZ0, hY0, or_self, ↓reduceIte, xyzzToCurvePoint, hzz3_ne,
          pointDouble, ne_eq, not_true_eq_false, hySum, CurvePoint.mk.injEq, and_true]
        simp only [Nat.cast_ofNat]
        rw [hZZ, hZZZ]
        have h2Y_eq : Y + Y = 2 * Y := by ring
        have hys2 : Y * (Z * Z * Z)⁻¹ + Y * (Z * Z * Z)⁻¹ = 2 * Y * (Z * Z * Z)⁻¹ := by ring
        rw [h2Y_eq, hys2]
        constructor
        · field_simp [h2ne, hY0, hZ]; ring
        · field_simp [h2ne, hY0, hZ]; ring
      refine ⟨⟨⟨(Y + Y) * Z, ?_⟩, ?_⟩, hpt⟩
      · simpa only [xyzzDouble, hZZ0, hY0, or_self, ↓reduceIte] using hZ3_rel
      · rw [hpt]; exact onCurve_pointDouble hon

/-- Pure algebraic `madd-2008-s` mixed XYZZ + finite Affine addition over any `[FieldModel F]`. -/
def xyzzAddMixed (X1 Y1 ZZ1 ZZZ1 qx qy : F) (isNeg : Bool) : F × F × F × F :=
  let qy' := if isNeg then -qy else qy
  if ZZ1 = 0 then (qx, qy', 1, 1)
  else
    let u2 := qx * ZZ1
    let s2 := qy' * ZZZ1
    let pL := u2 - X1
    let rL := s2 - Y1
    if pL = 0 then
      if rL = 0 then xyzzDouble X1 Y1 ZZ1 ZZZ1
      else (0, 0, 0, 0)
    else
      let pp := pL * pL
      let ppp := pL * pp
      let qL := X1 * pp
      let x3 := (rL * rL - ppp) - (qL + qL)
      let y3 := rL * (qL - x3) - Y1 * ppp
      let zz3 := ZZ1 * pp
      let zzz3 := ZZZ1 * ppp
      (x3, y3, zz3, zzz3)

/-- `madd-2008-s` preserves `xyzzValid` and agrees with `pointAdd` (with optional negation `isNeg`). -/
theorem xyzzAddMixed_spec (h3 : 3 < FieldModel.modulus F) {b : F}
    (X1 Y1 ZZ1 ZZZ1 qx qy : F) (isNeg : Bool)
    (hp : xyzzValid b X1 Y1 ZZ1 ZZZ1) (hq : qy * qy = qx * qx * qx + b) :
    let r := xyzzAddMixed X1 Y1 ZZ1 ZZZ1 qx qy isNeg
    let qPt : CurvePoint F := if isNeg then pointNeg ⟨qx, qy, 0⟩ else ⟨qx, qy, 0⟩
    xyzzValid b r.1 r.2.1 r.2.2.1 r.2.2.2 ∧
    xyzzToCurvePoint r.1 r.2.1 r.2.2.1 r.2.2.2 =
      pointAdd (xyzzToCurvePoint X1 Y1 ZZ1 ZZZ1) qPt := by
  set qy' : F := if isNeg then -qy else qy
  have hqPt_eq : (if isNeg then pointNeg (⟨qx, qy, 0⟩ : CurvePoint F) else ⟨qx, qy, 0⟩) =
      ⟨qx, qy', 0⟩ := by
    cases isNeg <;> simp [qy', pointNeg]
  have hqAff : qy' * qy' = qx * qx * qx + b := by
    cases isNeg
    · simpa [qy'] using hq
    · simp only [qy', ↓reduceIte, neg_mul_neg]; exact hq
  have hqOn : onCurve b (⟨qx, qy', 0⟩ : CurvePoint F) :=
    ⟨Or.inl rfl, fun _ => hqAff, fun h => absurd h zero_ne_one⟩
  rcases hp with ⟨⟨Z1, hZZ1, hZZZ1⟩, hpOn⟩
  dsimp only
  rw [hqPt_eq]
  by_cases hZZ1_0 : ZZ1 = 0
  · dsimp only [xyzzAddMixed]
    have hpt : xyzzToCurvePoint qx qy' 1 1 =
        pointAdd (xyzzToCurvePoint X1 Y1 ZZ1 ZZZ1) ⟨qx, qy', 0⟩ := by
      simp [xyzzToCurvePoint, hZZ1_0, pointAdd, CurvePoint.inf]
    simp only [hZZ1_0, ↓reduceIte]
    refine ⟨⟨⟨1, by simp, by simp⟩, ?_⟩, ?_⟩
    · change onCurve b (xyzzToCurvePoint qx qy' 1 1)
      rw [hpt]; exact onCurve_pointAdd hpOn hqOn
    · simpa [qy', hZZ1_0] using hpt
  · have hZ1 : Z1 ≠ 0 := by intro hz; apply hZZ1_0; rw [hZZ1, hz, mul_zero]
    have hZZZ1_ne : ZZZ1 ≠ 0 := by rw [hZZZ1]; exact mul_ne_zero (mul_ne_zero hZ1 hZ1) hZ1
    set x1 : F := X1 * ZZ1⁻¹
    set y1 : F := Y1 * ZZZ1⁻¹
    have hpAff : y1 * y1 = x1 * x1 * x1 + b := by
      have h := hpOn.2.1
      simp only [xyzzToCurvePoint, hZZ1_0, ↓reduceIte] at h
      exact h trivial
    set u2 := qx * ZZ1
    set s2 := qy' * ZZZ1
    set pL := u2 - X1
    set rL := s2 - Y1
    have hpL_eq : pL = (qx - x1) * ZZ1 := by
      simp only [pL, u2, x1]; field_simp [hZZ1_0]
    have hrL_eq : rL = (qy' - y1) * ZZZ1 := by
      simp only [rL, s2, y1]; field_simp [hZZZ1_ne]
    by_cases hp0 : pL = 0
    · have hxEq : X1 * ZZ1⁻¹ = qx := by
        have hmul : (qx - x1) * ZZ1 = 0 := by rw [← hpL_eq]; exact hp0
        have hsub : qx - x1 = 0 := (mul_eq_zero.mp hmul).resolve_right hZZ1_0
        exact (sub_eq_zero.mp hsub).symm
      by_cases hr0 : rL = 0
      · have hyEq : Y1 * ZZZ1⁻¹ = qy' := by
          have hmul : (qy' - y1) * ZZZ1 = 0 := by rw [← hrL_eq]; exact hr0
          have hsub : qy' - y1 = 0 := (mul_eq_zero.mp hmul).resolve_right hZZZ1_ne
          exact (sub_eq_zero.mp hsub).symm
        have hstep : xyzzAddMixed X1 Y1 ZZ1 ZZZ1 qx qy isNeg = xyzzDouble X1 Y1 ZZ1 ZZZ1 := by
          simp (config := { zeta := false }) only [xyzzAddMixed, hZZ1_0, ↓reduceIte]
          change (if pL = 0 then if rL = 0 then xyzzDouble X1 Y1 ZZ1 ZZZ1 else (0, 0, 0, 0) else _) = _
          simp only [hp0, hr0, ↓reduceIte]
        rw [hstep]
        have hdbl := xyzzDouble_spec h3 X1 Y1 ZZ1 ZZZ1 ⟨⟨Z1, hZZ1, hZZZ1⟩, hpOn⟩
        refine ⟨hdbl.1, ?_⟩
        rw [hdbl.2]
        have hqEq : (⟨qx, qy', 0⟩ : CurvePoint F) = xyzzToCurvePoint X1 Y1 ZZ1 ZZZ1 := by
          simp only [xyzzToCurvePoint, hZZ1_0, ↓reduceIte]
          exact CurvePoint.ext hxEq.symm hyEq.symm rfl
        rw [hqEq, pointAdd_self (by simp [xyzzToCurvePoint, hZZ1_0])]
      · have hstep : xyzzAddMixed X1 Y1 ZZ1 ZZZ1 qx qy isNeg = (0, 0, 0, 0) := by
          simp (config := { zeta := false }) only [xyzzAddMixed, hZZ1_0, ↓reduceIte]
          change (if pL = 0 then if rL = 0 then xyzzDouble X1 Y1 ZZ1 ZZZ1 else (0, 0, 0, 0) else _) = _
          simp only [hp0, hr0, ↓reduceIte]
        rw [hstep]
        refine ⟨xyzzValid_inf b, ?_⟩
        rw [xyzzToCurvePoint_inf]
        have hyNe : qy' - y1 ≠ 0 := by
          intro hsub; apply hr0; rw [hrL_eq, hsub, zero_mul]
        have hysq : (qy' - y1) * (y1 + qy') = 0 := by
          have hxEq' : x1 = qx := hxEq
          rw [← hxEq'] at hqAff
          linear_combination hqAff - hpAff
        have hySum : Y1 * ZZZ1⁻¹ + qy' = 0 := (mul_eq_zero.mp hysq).resolve_left hyNe
        simp only [xyzzToCurvePoint, hZZ1_0, ↓reduceIte, pointAdd, ne_eq, not_true_eq_false,
          hxEq, hySum]
    · have hxNe : X1 * ZZ1⁻¹ ≠ qx := by
        intro hEq; apply hp0
        have hEq' : x1 = qx := hEq
        rw [hpL_eq, hEq', sub_self, zero_mul]
      have hpp_ne : pL * pL ≠ 0 := mul_ne_zero hp0 hp0
      have hzz3_ne : ZZ1 * (pL * pL) ≠ 0 := mul_ne_zero hZZ1_0 hpp_ne
      have hZ3_rel : ZZ1 * (pL * pL) = (Z1 * pL) * (Z1 * pL) ∧
          ZZZ1 * (pL * (pL * pL)) = (Z1 * pL) * (Z1 * pL) * (Z1 * pL) := by
        rw [hZZ1, hZZZ1]; constructor <;> ring
      have hdx_eq : qx - X1 * ZZ1⁻¹ = pL * ZZ1⁻¹ := by
        simp only [pL, u2]; field_simp [hZZ1_0]
      have hdy_eq : qy' - Y1 * ZZZ1⁻¹ = rL * ZZZ1⁻¹ := by
        simp only [rL, s2]; field_simp [hZZZ1_ne]
      have hres_eq : xyzzAddMixed X1 Y1 ZZ1 ZZZ1 qx qy isNeg =
          ((rL * rL - pL * (pL * pL)) - (X1 * (pL * pL) + X1 * (pL * pL)),
           rL * (X1 * (pL * pL) - ((rL * rL - pL * (pL * pL)) - (X1 * (pL * pL) + X1 * (pL * pL)))) -
             Y1 * (pL * (pL * pL)),
           ZZ1 * (pL * pL),
           ZZZ1 * (pL * (pL * pL))) := by
        simp (config := { zeta := false }) only [xyzzAddMixed, hZZ1_0, ↓reduceIte]
        change (if pL = 0 then _ else _) = _
        simp only [hp0, ↓reduceIte]
        rfl
      rw [hres_eq]
      have hpt : xyzzToCurvePoint
          ((rL * rL - pL * (pL * pL)) - (X1 * (pL * pL) + X1 * (pL * pL)))
          (rL * (X1 * (pL * pL) - ((rL * rL - pL * (pL * pL)) - (X1 * (pL * pL) + X1 * (pL * pL)))) -
            Y1 * (pL * (pL * pL)))
          (ZZ1 * (pL * pL))
          (ZZZ1 * (pL * (pL * pL))) =
          pointAdd (xyzzToCurvePoint X1 Y1 ZZ1 ZZZ1) ⟨qx, qy', 0⟩ := by
        simp only [xyzzToCurvePoint, hZZ1_0, hzz3_ne, ↓reduceIte, pointAdd, ne_eq,
          not_true_eq_false, hxNe, CurvePoint.mk.injEq, and_true]
        rw [hdx_eq, hdy_eq, hZZ1, hZZZ1]
        have hpL_sub : qx = (pL + X1) * (Z1 * Z1)⁻¹ := by
          simp only [pL, u2, hZZ1]; field_simp [hZ1]; ring
        constructor
        · rw [hpL_sub]; field_simp [hZ1, hp0]; ring
        · rw [hpL_sub]; field_simp [hZ1, hp0]; ring
      refine ⟨⟨⟨Z1 * pL, hZ3_rel⟩, ?_⟩, hpt⟩
      rw [hpt]; exact onCurve_pointAdd hpOn hqOn

/-- Pure algebraic `add-2008-s` XYZZ + XYZZ addition over any `[FieldModel F]`. -/
def xyzzAdd (X1 Y1 ZZ1 ZZZ1 X2 Y2 ZZ2 ZZZ2 : F) : F × F × F × F :=
  if ZZ2 = 0 then (X1, Y1, ZZ1, ZZZ1)
  else if ZZ1 = 0 then (X2, Y2, ZZ2, ZZZ2)
  else
    let u1 := X1 * ZZ2
    let u2 := X2 * ZZ1
    let s1 := Y1 * ZZZ2
    let s2 := Y2 * ZZZ1
    let pL := u2 - u1
    let rL := s2 - s1
    if pL = 0 then
      if rL = 0 then xyzzDouble X1 Y1 ZZ1 ZZZ1
      else (0, 0, 0, 0)
    else
      let pp := pL * pL
      let ppp := pL * pp
      let qL := u1 * pp
      let x3 := (rL * rL - ppp) - (qL + qL)
      let y3 := rL * (qL - x3) - s1 * ppp
      let zz3 := (ZZ1 * ZZ2) * pp
      let zzz3 := (ZZZ1 * ZZZ2) * ppp
      (x3, y3, zz3, zzz3)

/-- `add-2008-s` preserves `xyzzValid` and agrees with `pointAdd`. -/
theorem xyzzAdd_spec (h3 : 3 < FieldModel.modulus F) {b : F}
    (X1 Y1 ZZ1 ZZZ1 X2 Y2 ZZ2 ZZZ2 : F)
    (hp : xyzzValid b X1 Y1 ZZ1 ZZZ1) (hq : xyzzValid b X2 Y2 ZZ2 ZZZ2) :
    let r := xyzzAdd X1 Y1 ZZ1 ZZZ1 X2 Y2 ZZ2 ZZZ2
    xyzzValid b r.1 r.2.1 r.2.2.1 r.2.2.2 ∧
    xyzzToCurvePoint r.1 r.2.1 r.2.2.1 r.2.2.2 =
      pointAdd (xyzzToCurvePoint X1 Y1 ZZ1 ZZZ1) (xyzzToCurvePoint X2 Y2 ZZ2 ZZZ2) := by
  rcases hp with ⟨⟨Z1, hZZ1, hZZZ1⟩, hpOn⟩
  rcases hq with ⟨⟨Z2, hZZ2, hZZZ2⟩, hqOn⟩
  dsimp only
  by_cases hZZ2_0 : ZZ2 = 0
  · simp only [xyzzAdd, hZZ2_0, ↓reduceIte]
    refine ⟨⟨⟨Z1, hZZ1, hZZZ1⟩, hpOn⟩, ?_⟩
    by_cases hZZ1_0 : ZZ1 = 0
    · simp [xyzzToCurvePoint, hZZ1_0, pointAdd, CurvePoint.inf]
    · simp only [xyzzToCurvePoint, ↓reduceIte]
      rw [pointAdd_inf_right (by simp [hZZ1_0])]
  · by_cases hZZ1_0 : ZZ1 = 0
    · simp only [xyzzAdd, hZZ1_0, hZZ2_0, ↓reduceIte]
      refine ⟨⟨⟨Z2, hZZ2, hZZZ2⟩, hqOn⟩, ?_⟩
      simp [xyzzToCurvePoint, hZZ2_0, pointAdd, CurvePoint.inf]
    · have hZ1 : Z1 ≠ 0 := by intro hz; apply hZZ1_0; rw [hZZ1, hz, mul_zero]
      have hZ2 : Z2 ≠ 0 := by intro hz; apply hZZ2_0; rw [hZZ2, hz, mul_zero]
      have hZZZ1_ne : ZZZ1 ≠ 0 := by rw [hZZZ1]; exact mul_ne_zero (mul_ne_zero hZ1 hZ1) hZ1
      have hZZZ2_ne : ZZZ2 ≠ 0 := by rw [hZZZ2]; exact mul_ne_zero (mul_ne_zero hZ2 hZ2) hZ2
      set x1 : F := X1 * ZZ1⁻¹
      set y1 : F := Y1 * ZZZ1⁻¹
      set x2 : F := X2 * ZZ2⁻¹
      set y2 : F := Y2 * ZZZ2⁻¹
      have hpAff : y1 * y1 = x1 * x1 * x1 + b := by
        have h := hpOn.2.1; simp only [xyzzToCurvePoint, hZZ1_0, ↓reduceIte] at h; exact h trivial
      have hqAff : y2 * y2 = x2 * x2 * x2 + b := by
        have h := hqOn.2.1; simp only [xyzzToCurvePoint, hZZ2_0, ↓reduceIte] at h; exact h trivial
      set u1 := X1 * ZZ2
      set u2 := X2 * ZZ1
      set s1 := Y1 * ZZZ2
      set s2 := Y2 * ZZZ1
      set pL := u2 - u1
      set rL := s2 - s1
      have hpL_eq : pL = (x2 - x1) * (ZZ1 * ZZ2) := by
        simp only [pL, u1, u2, x1, x2]; field_simp [hZZ1_0, hZZ2_0]
      have hrL_eq : rL = (y2 - y1) * (ZZZ1 * ZZZ2) := by
        simp only [rL, s1, s2, y1, y2]; field_simp [hZZZ1_ne, hZZZ2_ne]
      have hZZ12 : ZZ1 * ZZ2 ≠ 0 := mul_ne_zero hZZ1_0 hZZ2_0
      have hZZZ12 : ZZZ1 * ZZZ2 ≠ 0 := mul_ne_zero hZZZ1_ne hZZZ2_ne
      by_cases hp0 : pL = 0
      · have hxEq : X1 * ZZ1⁻¹ = X2 * ZZ2⁻¹ := by
          have hmul : (x2 - x1) * (ZZ1 * ZZ2) = 0 := by rw [← hpL_eq]; exact hp0
          have hsub : x2 - x1 = 0 := (mul_eq_zero.mp hmul).resolve_right hZZ12
          exact (sub_eq_zero.mp hsub).symm
        by_cases hr0 : rL = 0
        · have hyEq : Y1 * ZZZ1⁻¹ = Y2 * ZZZ2⁻¹ := by
            have hmul : (y2 - y1) * (ZZZ1 * ZZZ2) = 0 := by rw [← hrL_eq]; exact hr0
            have hsub : y2 - y1 = 0 := (mul_eq_zero.mp hmul).resolve_right hZZZ12
            exact (sub_eq_zero.mp hsub).symm
          have hstep : xyzzAdd X1 Y1 ZZ1 ZZZ1 X2 Y2 ZZ2 ZZZ2 = xyzzDouble X1 Y1 ZZ1 ZZZ1 := by
            simp (config := { zeta := false }) only [xyzzAdd, hZZ1_0, hZZ2_0, ↓reduceIte]
            change (if pL = 0 then if rL = 0 then xyzzDouble X1 Y1 ZZ1 ZZZ1 else (0, 0, 0, 0) else _) = _
            simp only [hp0, hr0, ↓reduceIte]
          rw [hstep]
          have hdbl := xyzzDouble_spec h3 X1 Y1 ZZ1 ZZZ1 ⟨⟨Z1, hZZ1, hZZZ1⟩, hpOn⟩
          refine ⟨hdbl.1, ?_⟩
          rw [hdbl.2]
          have hqEq : xyzzToCurvePoint X2 Y2 ZZ2 ZZZ2 = xyzzToCurvePoint X1 Y1 ZZ1 ZZZ1 := by
            simp only [xyzzToCurvePoint, hZZ1_0, hZZ2_0, ↓reduceIte]
            exact CurvePoint.ext hxEq.symm hyEq.symm rfl
          rw [hqEq, pointAdd_self (by simp [xyzzToCurvePoint, hZZ1_0])]
        · have hstep : xyzzAdd X1 Y1 ZZ1 ZZZ1 X2 Y2 ZZ2 ZZZ2 = (0, 0, 0, 0) := by
            simp (config := { zeta := false }) only [xyzzAdd, hZZ1_0, hZZ2_0, ↓reduceIte]
            change (if pL = 0 then if rL = 0 then xyzzDouble X1 Y1 ZZ1 ZZZ1 else (0, 0, 0, 0) else _) = _
            simp only [hp0, hr0, ↓reduceIte]
          rw [hstep]
          refine ⟨xyzzValid_inf b, ?_⟩
          rw [xyzzToCurvePoint_inf]
          have hyNe : y2 - y1 ≠ 0 := by
            intro hsub; apply hr0; rw [hrL_eq, hsub, zero_mul]
          have hysq : (y2 - y1) * (y1 + y2) = 0 := by
            have hxEq' : x1 = x2 := hxEq
            rw [← hxEq'] at hqAff
            linear_combination hqAff - hpAff
          have hySum : Y1 * ZZZ1⁻¹ + Y2 * ZZZ2⁻¹ = 0 := (mul_eq_zero.mp hysq).resolve_left hyNe
          simp only [xyzzToCurvePoint, hZZ1_0, hZZ2_0, ↓reduceIte, pointAdd, ne_eq,
            not_true_eq_false, hxEq, hySum]
      · have hxNe : X1 * ZZ1⁻¹ ≠ X2 * ZZ2⁻¹ := by
          intro hEq; apply hp0
          have hEq' : x1 = x2 := hEq
          rw [hpL_eq, hEq', sub_self, zero_mul]
        have hpp_ne : pL * pL ≠ 0 := mul_ne_zero hp0 hp0
        have hzz3_ne : (ZZ1 * ZZ2) * (pL * pL) ≠ 0 := mul_ne_zero hZZ12 hpp_ne
        have hZ3_rel : (ZZ1 * ZZ2) * (pL * pL) = (Z1 * Z2 * pL) * (Z1 * Z2 * pL) ∧
            (ZZZ1 * ZZZ2) * (pL * (pL * pL)) =
              (Z1 * Z2 * pL) * (Z1 * Z2 * pL) * (Z1 * Z2 * pL) := by
          rw [hZZ1, hZZZ1, hZZ2, hZZZ2]; constructor <;> ring
        have hdx_eq : X2 * ZZ2⁻¹ - X1 * ZZ1⁻¹ = pL * (ZZ1⁻¹ * ZZ2⁻¹) := by
          simp only [pL, u1, u2]; field_simp [hZZ1_0, hZZ2_0]
        have hdy_eq : Y2 * ZZZ2⁻¹ - Y1 * ZZZ1⁻¹ = rL * (ZZZ1⁻¹ * ZZZ2⁻¹) := by
          simp only [rL, s1, s2]; field_simp [hZZZ1_ne, hZZZ2_ne]
        have hres_eq : xyzzAdd X1 Y1 ZZ1 ZZZ1 X2 Y2 ZZ2 ZZZ2 =
            ((rL * rL - pL * (pL * pL)) - (u1 * (pL * pL) + u1 * (pL * pL)),
             rL * (u1 * (pL * pL) - ((rL * rL - pL * (pL * pL)) - (u1 * (pL * pL) + u1 * (pL * pL)))) -
               s1 * (pL * (pL * pL)),
             (ZZ1 * ZZ2) * (pL * pL),
             (ZZZ1 * ZZZ2) * (pL * (pL * pL))) := by
          simp (config := { zeta := false }) only [xyzzAdd, hZZ1_0, hZZ2_0, ↓reduceIte]
          change (if pL = 0 then _ else _) = _
          simp only [hp0, ↓reduceIte]
          rfl
        rw [hres_eq]
        have hpt : xyzzToCurvePoint
            ((rL * rL - pL * (pL * pL)) - (u1 * (pL * pL) + u1 * (pL * pL)))
            (rL * (u1 * (pL * pL) - ((rL * rL - pL * (pL * pL)) - (u1 * (pL * pL) + u1 * (pL * pL)))) -
              s1 * (pL * (pL * pL)))
            ((ZZ1 * ZZ2) * (pL * pL))
            ((ZZZ1 * ZZZ2) * (pL * (pL * pL))) =
            pointAdd (xyzzToCurvePoint X1 Y1 ZZ1 ZZZ1) (xyzzToCurvePoint X2 Y2 ZZ2 ZZZ2) := by
          simp only [xyzzToCurvePoint, hZZ1_0, hZZ2_0, hzz3_ne, ↓reduceIte, pointAdd, ne_eq,
            not_true_eq_false, hxNe, CurvePoint.mk.injEq, and_true]
          rw [hdx_eq, hdy_eq, hZZ1, hZZZ1, hZZ2, hZZZ2]
          have hx2_sub : X2 * (Z2 * Z2)⁻¹ = (pL + u1) * (Z1 * Z1)⁻¹ * (Z2 * Z2)⁻¹ := by
            simp only [pL, u1, u2, hZZ1, hZZ2]; field_simp [hZ1, hZ2]; ring
          constructor
          · rw [hx2_sub]; simp only [u1, hZZ2]; field_simp [hZ1, hZ2, hp0]; ring
          · rw [hx2_sub]; simp only [u1, s1, hZZ2, hZZZ2]; field_simp [hZ1, hZ2, hp0]; ring
        refine ⟨⟨⟨Z1 * Z2 * pL, hZ3_rel⟩, ?_⟩, hpt⟩
        rw [hpt]; exact onCurve_pointAdd hpOn hqOn

/-- Pure algebraic XYZZ → Jacobian conversion `(X·ZZ², Y·ZZZ², ZZZ)` (infinity when `ZZ = 0`). -/
def xyzzToJac (X Y ZZ ZZZ : F) : F × F × F :=
  if ZZ = 0 then (1, 1, 0)
  else (X * (ZZ * ZZ), Y * (ZZZ * ZZZ), ZZZ)

/-- `xyzzToJac` preserves the represented affine point and curve membership under `xyzzValid`. -/
theorem xyzzToJac_spec {b : F} (X Y ZZ ZZZ : F) (hval : xyzzValid b X Y ZZ ZZZ) :
    let r := xyzzToJac X Y ZZ ZZZ
    jacToCurvePoint r.1 r.2.1 r.2.2 = xyzzToCurvePoint X Y ZZ ZZZ ∧
    jacOnCurve b r.1 r.2.1 r.2.2 := by
  rcases hval with ⟨⟨Z, hZZ, hZZZ⟩, hon⟩
  dsimp only [xyzzToJac]
  by_cases hZZ0 : ZZ = 0
  · simp only [hZZ0, ↓reduceIte, jacToCurvePoint_inf, xyzzToCurvePoint]
    exact ⟨trivial, by simp [jacOnCurve]⟩
  · have hZ : Z ≠ 0 := by intro hz; apply hZZ0; rw [hZZ, hz, mul_zero]
    have hZZZ_ne : ZZZ ≠ 0 := by rw [hZZZ]; exact mul_ne_zero (mul_ne_zero hZ hZ) hZ
    have hpt : jacToCurvePoint (X * (ZZ * ZZ)) (Y * (ZZZ * ZZZ)) ZZZ =
        xyzzToCurvePoint X Y ZZ ZZZ := by
      simp only [jacToCurvePoint, xyzzToCurvePoint, hZZ0, hZZZ_ne, ↓reduceIte,
        CurvePoint.mk.injEq, and_true]
      rw [hZZ, hZZZ]
      constructor
      · field_simp [hZ]
      · field_simp [hZ]
    simp only [hZZ0, ↓reduceIte]
    exact ⟨hpt, jacOnCurve_iff_onCurve_toCurvePoint.mpr (by rw [hpt]; exact hon)⟩

end GenericXYZZ

/-! ## Section 4: Generic imperative loop, bucket-reduction, Horner, and parallel-split theorems -/

section GenericMSMLoops

open Lurk.MSM

private theorem task_get_spawn {α : Type} (f : Unit → α) : (Task.spawn f).get = f () := rfl

private theorem forIn_list_yield {α β : Type} (xs : List β) (init : α) (f : β → α → α) :
    (forIn (m := Id) xs init fun x acc => pure (ForInStep.yield (f x acc))) =
      xs.foldl (fun acc x => f x acc) init := by
  induction xs generalizing init with
  | nil => rfl
  | cons x xs ih =>
    rw [List.forIn_cons]
    exact ih (f x init)

private theorem forIn_array_yield {α β : Type} (arr : Array β) (init : α) (f : β → α → α) :
    (forIn (m := Id) arr init fun x acc => pure (ForInStep.yield (f x acc))) =
      arr.toList.foldl (fun acc x => f x acc) init := by
  rw [← Array.forIn_toList, forIn_list_yield]

private theorem forIn_range_yield {α : Type} (n : Nat) (init : α) (f : Nat → α → α) :
    (forIn (m := Id) [:n] init fun i acc => pure (ForInStep.yield (f i acc))) =
      (List.range n).foldl (fun acc i => f i acc) init := by
  rw [Std.Legacy.Range.forIn_eq_forIn_range', forIn_list_yield]
  have hr : List.range' 0 [:n].size = List.range n := by
    simp [Std.Legacy.Range.size, List.range_eq_range']
  rw [hr]

private theorem forIn_range_lo_hi_yield {α : Type} (lo hi : Nat) (init : α) (f : Nat → α → α) :
    (forIn (m := Id) [lo:hi] init fun i acc => pure (ForInStep.yield (f i acc))) =
      (List.range' lo (hi - lo)).foldl (fun acc i => f i acc) init := by
  rw [Std.Legacy.Range.forIn_eq_forIn_range', forIn_list_yield]
  have hr : [lo:hi].size = hi - lo := by simp [Std.Legacy.Range.size]
  rw [hr]

private theorem foldl_range_inv {α : Type} (n : Nat) (init : α) (f : Nat → α → α)
    (P : Nat → α → Prop) (h0 : P 0 init)
    (hstep : ∀ i acc, i < n → P i acc → P (i + 1) (f i acc)) :
    P n ((List.range n).foldl (fun acc i => f i acc) init) := by
  have hgen : ∀ k (hk : k ≤ n), P k ((List.range k).foldl (fun acc i => f i acc) init) := by
    intro k
    induction k with
    | zero => intro _; simpa using h0
    | succ k ih =>
      intro hk
      rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
      exact hstep k _ hk (ih (Nat.le_of_succ_le hk))
  exact hgen n (Nat.le_refl n)

private theorem range'_succ_append (lo k : Nat) :
    List.range' lo (k + 1) = List.range' lo k ++ [lo + k] := by
  induction k generalizing lo with
  | zero => simp [List.range']
  | succ k ih =>
    conv_lhs => unfold List.range'
    conv_rhs => unfold List.range'
    simp only [List.cons_append, List.cons.injEq, true_and]
    rw [ih (lo + 1)]
    congr 2; omega

private theorem foldl_range'_inv {α : Type} (lo len : Nat) (init : α) (f : Nat → α → α)
    (P : Nat → α → Prop) (h0 : P 0 init)
    (hstep : ∀ i acc, i < len → P i acc → P (i + 1) (f (lo + i) acc)) :
    P len ((List.range' lo len).foldl (fun acc i => f i acc) init) := by
  have hgen : ∀ k (hk : k ≤ len), P k ((List.range' lo k).foldl (fun acc i => f i acc) init) := by
    intro k
    induction k with
    | zero => intro _; simpa using h0
    | succ k ih =>
      intro hk
      rw [range'_succ_append, List.foldl_append, List.foldl_cons, List.foldl_nil]
      exact hstep k _ hk (ih (Nat.le_of_succ_le hk))
  exact hgen len (Nat.le_refl len)

/-- Generic correctness of Pippenger's running-sum bucket reduction loop over any `[AddCommGroup G]`. -/
theorem bucketReduceLoop_spec {X G : Type} [AddCommGroup G] [Inhabited X]
    (inv : X → Prop) (toG : (x : X) → inv x → G)
    (infX : X) (isInfX : X → Bool) (addX : X → X → X)
    (hinf_inv : inv infX) (hinf_val : toG infX hinf_inv = 0)
    (hisInf : ∀ x (hx : inv x), isInfX x = true → toG x hx = 0)
    (hadd_inv : ∀ x y, inv x → inv y → inv (addX x y))
    (hadd_val : ∀ x y (hx : inv x) (hy : inv y),
      toG (addX x y) (hadd_inv x y hx hy) = toG x hx + toG y hy)
    (numBuckets : Nat) (buckets : Array X)
    (hsz : buckets.size = numBuckets)
    (hb_inv : ∀ j (hj : j < numBuckets), inv (buckets[j]'(hsz ▸ hj))) :
    let res : X := Id.run do
      let mut running := infX
      let mut windowSum := infX
      for k in [:numBuckets] do
        let idx := numBuckets - 1 - k
        let bkt := buckets[idx]!
        if !isInfX bkt then
          running := addX running bkt
        if !isInfX running then
          windowSum := addX windowSum running
      return windowSum
    ∃ (hres : inv res),
      toG res hres = ∑ j ∈ Finset.range numBuckets,
        if hj : j < numBuckets then (j + 1) • toG (buckets[j]'(hsz ▸ hj)) (hb_inv j hj) else 0 := by
  let bVal : Nat → G := fun j =>
    if hj : j < numBuckets then toG (buckets[j]'(hsz ▸ hj)) (hb_inv j hj) else 0
  let step : Nat → X × X → X × X := fun k st =>
    let idx := numBuckets - 1 - k
    let bkt := buckets[idx]!
    let running := if !isInfX bkt then addX st.1 bkt else st.1
    let windowSum := if !isInfX running then addX st.2 running else st.2
    (running, windowSum)
  have hloop :
      (Id.run do
        let mut running := infX
        let mut windowSum := infX
        for k in [:numBuckets] do
          let idx := numBuckets - 1 - k
          let bkt := buckets[idx]!
          if !isInfX bkt then
            running := addX running bkt
          if !isInfX running then
            windowSum := addX windowSum running
        return windowSum) =
      ((List.range numBuckets).foldl (fun st k => step k st) (infX, infX)).2 := by
    rw [← forIn_range_yield]
    refine congrArg Prod.snd ?_
    change forIn (m := Id) [:numBuckets] (infX, infX) _ = _
    congr 1
    funext k st
    dsimp only [step]
    split_ifs <;> rfl
  dsimp only
  rw [hloop]
  have hinv := foldl_range_inv numBuckets (infX, infX) step
    (fun k st =>
      ∃ (hr : inv st.1) (hw : inv st.2),
        toG st.1 hr = ∑ j ∈ Finset.Ico (numBuckets - k) numBuckets, bVal j ∧
        toG st.2 hw = ∑ j ∈ Finset.Ico (numBuckets - k) numBuckets,
          (j + 1 - (numBuckets - k)) • bVal j)
    (by
      refine ⟨hinf_inv, hinf_inv, ?_, ?_⟩
      · simp [hinf_val]
      · simp [hinf_val])
    (by
      intro k st hk ⟨hr, hw, hrVal, hwVal⟩
      set m := numBuckets - 1 - k
      have hm_lt : m < numBuckets := by omega
      have hnk : numBuckets - k = m + 1 := by omega
      have hnk1 : numBuckets - (k + 1) = m := by omega
      have hbkt_eq : buckets[m]! = buckets[m]'(hsz ▸ hm_lt) :=
        getElem!_pos buckets m (hsz ▸ hm_lt)
      have hbkt_inv : inv buckets[m]! := by rw [hbkt_eq]; exact hb_inv m hm_lt
      have hbkt_val : toG buckets[m]! hbkt_inv = bVal m := by
        simp only [bVal, hm_lt, ↓reduceDIte]
        congr 1
      dsimp only [step]
      set run' := if !isInfX buckets[m]! then addX st.1 buckets[m]! else st.1
      have hrun' : ∃ hr' : inv run', toG run' hr' =
          ∑ j ∈ Finset.Ico m numBuckets, bVal j := by
        have hIco : Finset.Ico m numBuckets = insert m (Finset.Ico (m + 1) numBuckets) := by
          ext j; simp only [Finset.mem_Ico, Finset.mem_insert]; omega
        have hnotmem : m ∉ Finset.Ico (m + 1) numBuckets := by simp
        by_cases hbi : isInfX buckets[m]! = true
        · have hrun_eq : run' = st.1 := by simp [run', hbi]
          refine ⟨by rw [hrun_eq]; exact hr, ?_⟩
          have hb0 : bVal m = 0 := by rw [← hbkt_val]; exact hisInf _ hbkt_inv hbi
          rw [hIco, Finset.sum_insert hnotmem, hb0, zero_add, ← hnk, ← hrVal]
          simp only [hrun_eq]
        · have hbiF : isInfX buckets[m]! = false := Bool.eq_false_iff.mpr hbi
          have hrun_eq : run' = addX st.1 buckets[m]! := by simp [run', hbiF]
          refine ⟨by rw [hrun_eq]; exact hadd_inv st.1 _ hr hbkt_inv, ?_⟩
          have hadd_eq : toG (addX st.1 buckets[m]!) (hadd_inv st.1 _ hr hbkt_inv) =
              toG st.1 hr + bVal m := by rw [hadd_val st.1 _ hr hbkt_inv, hbkt_val]
          have hsum_eq : ∑ j ∈ Finset.Ico m numBuckets, bVal j = toG st.1 hr + bVal m := by
            rw [hIco, Finset.sum_insert hnotmem, ← hnk, ← hrVal, add_comm]
          rw [hsum_eq]
          simp only [hrun_eq, hadd_eq]
      obtain ⟨hr', hrun'_val⟩ := hrun'
      set ws' := if !isInfX run' then addX st.2 run' else st.2
      have hws' : ∃ hw' : inv ws', toG ws' hw' =
          ∑ j ∈ Finset.Ico m numBuckets, (j + 1 - m) • bVal j := by
        have hsum_step :
            toG st.2 hw + toG run' hr' =
              ∑ j ∈ Finset.Ico m numBuckets, (j + 1 - m) • bVal j := by
          rw [hwVal, hrun'_val, hnk]
          have hIco : Finset.Ico m numBuckets = insert m (Finset.Ico (m + 1) numBuckets) := by
            ext j; simp only [Finset.mem_Ico, Finset.mem_insert]; omega
          have hnotmem : m ∉ Finset.Ico (m + 1) numBuckets := by simp
          rw [hIco, Finset.sum_insert hnotmem, Finset.sum_insert hnotmem]
          rw [show m + 1 - m = 1 by omega, one_nsmul]
          rw [add_left_comm, ← Finset.sum_add_distrib]
          congr 1
          apply Finset.sum_congr rfl
          intro j hj
          simp only [Finset.mem_Ico] at hj
          rw [← succ_nsmul]
          congr 1; omega
        by_cases hri : isInfX run' = true
        · have hws_eq : ws' = st.2 := by simp [ws', hri]
          refine ⟨by rw [hws_eq]; exact hw, ?_⟩
          have hr0 : toG run' hr' = 0 := hisInf run' hr' hri
          rw [← hsum_step, hr0, add_zero]
          simp only [hws_eq]
        · have hriF : isInfX run' = false := Bool.eq_false_iff.mpr hri
          have hws_eq : ws' = addX st.2 run' := by simp [ws', hriF]
          refine ⟨by rw [hws_eq]; exact hadd_inv st.2 run' hw hr', ?_⟩
          rw [← hsum_step]
          have hadd_eq : toG (addX st.2 run') (hadd_inv st.2 run' hw hr') =
              toG st.2 hw + toG run' hr' := hadd_val st.2 run' hw hr'
          simp only [hws_eq, hadd_eq]
      obtain ⟨hw', hws'_val⟩ := hws'
      refine ⟨hr', hw', ?_, ?_⟩
      · rw [hnk1]; exact hrun'_val
      · rw [hnk1]; exact hws'_val)
  obtain ⟨_, hw, _, hwVal⟩ := hinv
  refine ⟨hw, ?_⟩
  rw [hwVal, Nat.sub_self, Nat.Ico_zero_eq_range]
  apply Finset.sum_congr rfl
  intro j hj
  simp only [Finset.mem_range] at hj
  simp only [Nat.sub_zero, bVal, hj, ↓reduceDIte]

/-- Generic correctness of Horner window folding (`combineWindows`) over any `[AddCommGroup G]`. -/
theorem combineWindowsLoop_spec {J G : Type} [AddCommGroup G] [Inhabited J]
    (inv : J → Prop) (toG : (x : J) → inv x → G)
    (infJ : J) (dbl : J → J) (addJ : J → J → J)
    (hinf_inv : inv infJ) (hinf_val : toG infJ hinf_inv = 0)
    (hdbl_inv : ∀ x, inv x → inv (dbl x))
    (hdbl_val : ∀ x (hx : inv x), toG (dbl x) (hdbl_inv x hx) = toG x hx + toG x hx)
    (hadd_inv : ∀ x y, inv x → inv y → inv (addJ x y))
    (hadd_val : ∀ x y (hx : inv x) (hy : inv y),
      toG (addJ x y) (hadd_inv x y hx hy) = toG x hx + toG y hy)
    (windowSums : Array J) (c : Nat)
    (hws_inv : ∀ w (hw : w < windowSums.size), inv windowSums[w]) :
    let res : J := Id.run do
      let nw := windowSums.size
      if nw == 0 then return infJ
      let mut acc := windowSums[nw - 1]!
      for k in [1:nw] do
        let w := nw - 1 - k
        for _ in [:c] do
          acc := dbl acc
        acc := addJ acc windowSums[w]!
      return acc
    ∃ (hres : inv res),
      toG res hres = ∑ w ∈ Finset.range windowSums.size,
        if hw : w < windowSums.size then (2 ^ (w * c)) • toG windowSums[w] (hws_inv w hw) else 0 := by
  set nw := windowSums.size
  let wVal : Nat → G := fun w =>
    if hw : w < nw then toG windowSums[w] (hws_inv w hw) else 0
  let dblN : J → J := fun acc0 =>
    Id.run do
      let mut acc := acc0
      for _ in [:c] do
        acc := dbl acc
      return acc
  have hdblN : ∀ x (hx : inv x), ∃ h : inv (dblN x), toG (dblN x) h = (2 ^ c) • toG x hx := by
    intro x hx
    have hloop : dblN x = (List.range c).foldl (fun acc _ => dbl acc) x :=
      forIn_range_yield c x (fun _ acc => dbl acc)
    rw [hloop]
    exact foldl_range_inv c x (fun _ acc => dbl acc)
      (fun k acc => ∃ h : inv acc, toG acc h = (2 ^ k) • toG x hx)
      ⟨hx, by simp⟩
      (fun i acc _ ⟨hacc, hval⟩ => ⟨hdbl_inv acc hacc, by
        rw [hdbl_val acc hacc, hval, ← two_nsmul, ← mul_nsmul', ← Nat.pow_succ']⟩)
  dsimp only
  by_cases hnw : nw = 0
  · have hret :
        (Id.run do
          let nw := windowSums.size
          if nw == 0 then return infJ
          let mut acc := windowSums[nw - 1]!
          for k in [1:nw] do
            let w := nw - 1 - k
            for _ in [:c] do
              acc := dbl acc
            acc := addJ acc windowSums[w]!
          return acc) = infJ := by
      have hnw' : windowSums.size = 0 := hnw
      simp [hnw']
    rw [hret]
    refine ⟨hinf_inv, ?_⟩
    have hnw' : windowSums.size = 0 := hnw
    simp [hinf_val, hnw']
  · have hnwB : (windowSums.size == 0) = false := beq_false_of_ne hnw
    let step : Nat → J → J := fun k acc =>
      addJ (dblN acc) windowSums[nw - 1 - k]!
    have hloop :
        (Id.run do
          let nw := windowSums.size
          if nw == 0 then return infJ
          let mut acc := windowSums[nw - 1]!
          for k in [1:nw] do
            let w := nw - 1 - k
            for _ in [:c] do
              acc := dbl acc
            acc := addJ acc windowSums[w]!
          return acc) =
        (List.range' 1 (nw - 1)).foldl (fun acc k => step k acc) windowSums[nw - 1]! := by
      have hite :
          (Id.run do
            let nw := windowSums.size
            if nw == 0 then return infJ
            let mut acc := windowSums[nw - 1]!
            for k in [1:nw] do
              let w := nw - 1 - k
              for _ in [:c] do
                acc := dbl acc
              acc := addJ acc windowSums[w]!
            return acc) =
          forIn (m := Id) [1:nw] windowSums[nw - 1]! fun k acc =>
            pure (ForInStep.yield (step k acc)) := by
        simp only [Id.run, hnwB, Bool.false_eq_true, ↓reduceIte]
        rfl
      rw [hite, forIn_range_lo_hi_yield]
    rw [hloop]
    have hlast_lt : nw - 1 < nw := by omega
    have hlast_eq : windowSums[nw - 1]! = windowSums[nw - 1] := getElem!_pos windowSums (nw - 1) hlast_lt
    have hinit_inv : inv windowSums[nw - 1]! := by rw [hlast_eq]; exact hws_inv (nw - 1) hlast_lt
    have hinv := foldl_range'_inv 1 (nw - 1) windowSums[nw - 1]! step
      (fun t acc => ∃ h : inv acc,
        toG acc h = ∑ w ∈ Finset.Ico (nw - 1 - t) nw,
          (2 ^ ((w - (nw - 1 - t)) * c)) • wVal w)
      (by
        refine ⟨hinit_inv, ?_⟩
        have hIco : Finset.Ico (nw - 1 - 0) nw = {nw - 1} := by
          ext w; simp only [Finset.mem_Ico, Finset.mem_singleton]; omega
        rw [hIco, Finset.sum_singleton]
        simp only [Nat.sub_zero, Nat.sub_self, Nat.zero_mul, pow_zero, one_nsmul,
          wVal, hlast_lt, ↓reduceDIte]
        congr 1)
      (by
        intro i acc hi ⟨hacc, hval⟩
        dsimp only [step]
        set wNew := nw - 1 - (1 + i)
        have hwNew_lt : wNew < nw := by omega
        have hprev : nw - 1 - i = wNew + 1 := by omega
        have hnext : nw - 1 - (i + 1) = wNew := by omega
        obtain ⟨hd_inv, hd_val⟩ := hdblN acc hacc
        have hw_eq : windowSums[wNew]! = windowSums[wNew] := getElem!_pos windowSums wNew hwNew_lt
        have hw_inv : inv windowSums[wNew]! := by rw [hw_eq]; exact hws_inv wNew hwNew_lt
        refine ⟨hadd_inv _ _ hd_inv hw_inv, ?_⟩
        rw [hadd_val _ _ hd_inv hw_inv, hd_val, hval, hprev, hnext, Finset.smul_sum]
        have hIco : Finset.Ico wNew nw = insert wNew (Finset.Ico (wNew + 1) nw) := by
          ext w; simp only [Finset.mem_Ico, Finset.mem_insert]; omega
        have hnotmem : wNew ∉ Finset.Ico (wNew + 1) nw := by simp
        rw [hIco, Finset.sum_insert hnotmem, Nat.sub_self, Nat.zero_mul, pow_zero, one_nsmul,
          add_comm]
        congr 1
        · simp only [wVal, hwNew_lt, ↓reduceDIte]
          congr 1
        · apply Finset.sum_congr rfl
          intro w hw
          simp only [Finset.mem_Ico] at hw
          rw [← mul_nsmul', ← Nat.pow_add]
          congr 2
          have : c + (w - (wNew + 1)) * c = (w - wNew) * c := by
            have h1 : w - wNew = (w - (wNew + 1)) + 1 := by omega
            rw [h1, Nat.succ_mul, Nat.add_comm]
          exact this)
    obtain ⟨hres, hres_val⟩ := hinv
    refine ⟨hres, ?_⟩
    rw [hres_val, Nat.sub_self, Nat.Ico_zero_eq_range]
    apply Finset.sum_congr rfl
    intro w hw
    have hw_nw : w < nw := Finset.mem_range.mp hw
    have hw_lt : w < windowSums.size := hw_nw
    simp only [Nat.sub_zero, wVal, hw_nw, hw_lt, ↓reduceDIte]

/-- Signed-digit bucket sum equals the direct window signed-digit linear combination. -/
theorem bucket_sum_eq_window_sum {G : Type} [AddCommGroup G]
    (c w lo hi : Nat) (hc2 : 2 ≤ c) (hc63 : c ≤ 63)
    (P : Nat → G) (s : Nat → Limbs4) :
    let numBuckets := 1 <<< (c - 1)
    (∑ j ∈ Finset.range numBuckets,
      (j + 1) • (∑ i ∈ Finset.Ico lo hi,
        if (signedWindowDigit (s i) c w).2 = j + 1 then
          (if (signedWindowDigit (s i) c w).1 then -(P i) else P i)
        else 0)) =
    ∑ i ∈ Finset.Ico lo hi, signedDigitInt (s i) c w • P i := by
  dsimp only
  have hnb : (1 <<< (c - 1)) = 2 ^ (c - 1) := by
    rw [Nat.shiftLeft_eq, Nat.one_mul]
  rw [hnb]
  conv_lhs =>
    arg 2; ext j
    rw [Finset.smul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  have hspec := signedWindowDigit_spec (s i) c w hc2 hc63
  unfold signedDigitInt
  rcases hdig : signedWindowDigit (s i) c w with ⟨isNeg, mag⟩
  rw [hdig] at hspec
  dsimp only at hspec ⊢
  by_cases hmag0 : mag = 0
  · subst hmag0
    simp only [Nat.cast_zero, neg_zero, ite_self, zero_zsmul]
    apply Finset.sum_eq_zero
    intro j _
    simp
  · have hidx_lt : mag - 1 < 2 ^ (c - 1) := by omega
    rw [Finset.sum_eq_single (mag - 1)]
    · have hEq : mag = (mag - 1) + 1 := by omega
      rw [ite_eq_left_iff.mpr (fun h => absurd hEq h), ← hEq]
      cases isNeg
      · simp only [Bool.false_eq_true, ↓reduceIte]
        exact (natCast_zsmul (P i) mag).symm
      · simp only [↓reduceIte]
        rw [neg_zsmul, natCast_zsmul, smul_neg]
    · intro j _ hne
      have hne' : mag ≠ j + 1 := by omega
      simp [hne']
    · intro hnot
      exact absurd (Finset.mem_range.mpr hidx_lt) hnot

/-- Recombining signed window sums via `2^(w*c)` recovers `∑_{i < n} s_i.toNat • P_i`. -/
theorem msm_window_recombine {G : Type} [AddCommGroup G]
    (n c : Nat) (hc2 : 2 ≤ c) (hc63 : c ≤ 63)
    (P : Nat → G) (s : Nat → Limbs4)
    (hs : ∀ i, i < n → (s i).toNat < 2 ^ 255) :
    ∑ w ∈ Finset.range (numWindows c),
      (2 ^ (w * c)) • (∑ i ∈ Finset.range n, signedDigitInt (s i) c w • P i) =
    ∑ i ∈ Finset.range n, (s i).toNat • P i := by
  conv_lhs =>
    arg 2; ext w
    rw [Finset.smul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i hi
  have hi_lt : i < n := Finset.mem_range.mp hi
  have h1 : ∀ w, (2 ^ (w * c)) • (signedDigitInt (s i) c w • P i) =
      (signedDigitInt (s i) c w * (2 ^ (w * c) : Int)) • P i := by
    intro w
    rw [← natCast_zsmul (signedDigitInt (s i) c w • P i) (2 ^ (w * c)), ← mul_zsmul, mul_comm]
    norm_cast
  simp_rw [h1]
  rw [← Finset.sum_smul, signedDigitInt_sum_eq (s i) c (hs i hi_lt) hc2 hc63, natCast_zsmul]

/-- Contiguous interval partition property for `packChunksPar` / `packScalarsPar`. -/
theorem packPar_partition_spec {C : Type}
    (mkChunk : Nat → Nat → C) (P : Nat → Nat → C → Prop)
    (n numChunks : Nat) (hnc : 1 ≤ numChunks)
    (hmk : ∀ lo hi, lo < hi → hi ≤ n → P lo hi (mkChunk lo hi)) :
    let chunks : Array C :=
      if n < 2048 then #[mkChunk 0 n]
      else Id.run do
        let kMax := min numChunks n
        let step := (n + kMax - 1) / kMax
        let mut tasks : Array (Task C) := Array.mkEmpty kMax
        for k in [:kMax] do
          let lo := k * step
          if lo < n then
            let hi := min (lo + step) n
            tasks := tasks.push (Task.spawn fun _ => mkChunk lo hi)
        return tasks.map Task.get
    0 < n →
    ∃ bounds : Nat → Nat,
      bounds 0 = 0 ∧
      bounds chunks.size = n ∧
      ∀ t (ht : t < chunks.size),
        bounds t < bounds (t + 1) ∧ P (bounds t) (bounds (t + 1)) chunks[t] := by
  dsimp only
  intro hn0
  by_cases hn : n < 2048
  · simp only [hn, ↓reduceIte]
    refine ⟨fun t => if t = 0 then 0 else n, rfl, by simp, ?_⟩
    intro t ht
    have ht0 : t = 0 := by simp at ht; omega
    subst ht0
    simpa using ⟨hn0, hmk 0 n hn0 (Nat.le_refl n)⟩
  · simp only [hn, ↓reduceIte]
    set kMax := min numChunks n
    have hkMax_pos : 0 < kMax := by omega
    set step := (n + kMax - 1) / kMax
    have hstep_pos : 0 < step := by
      have hge : kMax ≤ n + kMax - 1 := by omega
      exact Nat.div_pos hge hkMax_pos
    have hcover : n ≤ kMax * step := by
      have hdiv : kMax * step + (n + kMax - 1) % kMax = n + kMax - 1 :=
        Nat.div_add_mod (n + kMax - 1) kMax
      have hmod : (n + kMax - 1) % kMax < kMax := Nat.mod_lt _ hkMax_pos
      omega
    let pushStep : Nat → Array (Task C) → Array (Task C) := fun k tasks =>
      let lo := k * step
      if lo < n then
        let hi := min (lo + step) n
        tasks.push (Task.spawn fun _ => mkChunk lo hi)
      else tasks
    have hloop :
        (Id.run do
          let mut tasks : Array (Task C) := Array.mkEmpty kMax
          for k in [:kMax] do
            let lo := k * step
            if lo < n then
              let hi := min (lo + step) n
              tasks := tasks.push (Task.spawn fun _ => mkChunk lo hi)
          return tasks.map Task.get) =
        ((List.range kMax).foldl (fun tasks k => pushStep k tasks) (Array.mkEmpty kMax)).map Task.get := by
      have hfun :
          (fun k (tasks : Array (Task C)) =>
            let lo := k * step
            if lo < n then
              let hi := min (lo + step) n
              (pure (ForInStep.yield (tasks.push (Task.spawn fun _ => mkChunk lo hi))) :
                Id (ForInStep (Array (Task C))))
            else pure (ForInStep.yield tasks)) =
          (fun k tasks => (pure (ForInStep.yield (pushStep k tasks)) : Id (ForInStep (Array (Task C))))) := by
        funext k tasks; dsimp only [pushStep]; split_ifs <;> rfl
      change (forIn (m := Id) [:kMax] (Array.mkEmpty kMax) fun k tasks =>
        let lo := k * step
        if lo < n then
          let hi := min (lo + step) n
          pure (ForInStep.yield (tasks.push (Task.spawn fun _ => mkChunk lo hi)))
        else pure (ForInStep.yield tasks)).map Task.get = _
      rw [hfun, forIn_range_yield]
    rw [hloop]
    have hinv := foldl_range_inv kMax (Array.mkEmpty kMax) pushStep
      (fun k tasks =>
        min (k * step) n = min (tasks.size * step) n ∧
        (tasks.size * step ≤ n ∨ (tasks.size - 1) * step < n) ∧
        ∀ t (ht : t < tasks.size),
          t * step < n ∧
          P (t * step) (min ((t + 1) * step) n) tasks[t].get)
      ⟨by simp, Or.inl (by simp), fun t ht => by simp at ht⟩
      (by
        intro k tasks hk ⟨hmin, hszB, hget⟩
        dsimp only [pushStep]
        by_cases hlt : k * step < n
        · simp only [hlt, ↓reduceIte]
          have hsz_eq : tasks.size = k := by
            have h1 : min (k * step) n = k * step := Nat.min_eq_left (Nat.le_of_lt hlt)
            rw [h1] at hmin
            have hts : tasks.size * step = k * step := by
              by_cases hle : tasks.size * step ≤ n
              · rw [Nat.min_eq_left hle] at hmin; exact hmin.symm
              · rw [Nat.min_eq_right (Nat.le_of_not_ge hle)] at hmin; omega
            exact Nat.eq_of_mul_eq_mul_right hstep_pos hts
          refine ⟨by simp [hsz_eq], ?_, ?_⟩
          · right; simp [hsz_eq, hlt]
          · intro t ht
            simp only [Array.size_push] at ht
            by_cases htk : t < tasks.size
            · rw [Array.getElem_push_lt htk]
              exact hget t htk
            · have ht_eq : t = tasks.size := by omega
              subst ht_eq
              rw [Array.getElem_push_eq, task_get_spawn, hsz_eq]
              have hsucc : k * step + step = (k + 1) * step := by ring
              rw [hsucc]
              refine ⟨hlt, hmk (k * step) (min ((k + 1) * step) n) ?_ (Nat.min_le_right _ _)⟩
              have : k * step < (k + 1) * step := by nlinarith
              exact lt_min this hlt
        · simp only [hlt, ↓reduceIte]
          have hmin' : min ((k + 1) * step) n = n := by
            apply Nat.min_eq_right
            have : k * step ≤ (k + 1) * step := by nlinarith
            omega
          have hmink : min (k * step) n = n := Nat.min_eq_right (Nat.le_of_not_lt hlt)
          rw [hmink] at hmin
          exact ⟨by rw [hmin', ← hmin], hszB, hget⟩)
    obtain ⟨hmin_end, _, hget_end⟩ := hinv
    set tasks := (List.range kMax).foldl (fun tasks k => pushStep k tasks) (Array.mkEmpty kMax)
    have hcov_end : min (tasks.size * step) n = n := by
      rw [← hmin_end, Nat.min_eq_right hcover]
    refine ⟨fun t => min (t * step) n, by simp, by simp [hcov_end], ?_⟩
    intro t ht
    rw [Array.size_map] at ht
    obtain ⟨htlt, hP⟩ := hget_end t ht
    rw [Array.getElem_map]
    dsimp only
    have hlo : min (t * step) n = t * step := Nat.min_eq_left (Nat.le_of_lt htlt)
    rw [hlo]
    refine ⟨?_, hP⟩
    have : t * step < (t + 1) * step := by nlinarith
    exact lt_min this htlt

private def splitCount (nc s : Nat) : Nat → Nat
  | 0 => 0
  | j + 1 => if j * nc / s < (j + 1) * nc / s then splitCount nc s j + 1 else splitCount nc s j

private theorem splitCount_mono (nc s : Nat) {a b : Nat} (hab : a ≤ b) :
    splitCount nc s a ≤ splitCount nc s b := by
  induction hab with
  | refl => exact Nat.le_refl _
  | @step m _ ih =>
    conv_rhs => unfold splitCount
    split_ifs <;> omega

private theorem splitCount_lt_of_act (nc s j k : Nat) (hj : j < k)
    (hact : j * nc / s < (j + 1) * nc / s) :
    splitCount nc s j + 1 ≤ splitCount nc s k := by
  have h1 : splitCount nc s (j + 1) ≤ splitCount nc s k := splitCount_mono nc s hj
  have h2 : splitCount nc s (j + 1) = splitCount nc s j + 1 := by
    conv_lhs => unfold splitCount
    simp only [hact, ↓reduceIte]
  omega

/-- Generic correctness of the `s`-way sub-window task split and recombination loops
(`msmWithWindowSplits` and `msmPrepacked`). -/
theorem splitSubWindow_spec {C J G : Type} [AddCommGroup G] [Inhabited J]
    (inv : J → Prop) (toG : (x : J) → inv x → G)
    (infJ : J) (addJ : J → J → J)
    (hinf_inv : inv infJ) (hinf_val : toG infJ hinf_inv = 0)
    (hadd_inv : ∀ x y, inv x → inv y → inv (addJ x y))
    (hadd_val : ∀ x y (hx : inv x) (hy : inv y),
      toG (addJ x y) (hadd_inv x y hx hy) = toG x hx + toG y hy)
    (chunks : Array C) (nw s : Nat) (hs : 1 ≤ s)
    (runWindow : Array C → Nat → J)
    (chunkSum : Nat → Nat → G)
    (hrun : ∀ w lo hi, w < nw → lo < hi → hi ≤ chunks.size →
      ∃ h : inv (runWindow (chunks.extract lo hi) w),
        toG (runWindow (chunks.extract lo hi) w) h = ∑ t ∈ Finset.Ico lo hi, chunkSum t w) :
    let res : Array J := Id.run do
      let nc := chunks.size
      let mut tasks : Array (Task J) := Array.mkEmpty (nw * s)
      for w in [:nw] do
        for j in [:s] do
          let lo := j * nc / s
          let hi := (j + 1) * nc / s
          if lo < hi then
            let sub := chunks.extract lo hi
            tasks := tasks.push (Task.spawn fun _ => runWindow sub w)
      let partials := tasks.map Task.get
      let mut sums : Array J := Array.mkEmpty nw
      let mut idx := 0
      for _ in [:nw] do
        let mut acc := infJ
        for j in [:s] do
          let lo := j * nc / s
          let hi := (j + 1) * nc / s
          if lo < hi then
            acc := addJ acc partials[idx]!
            idx := idx + 1
        sums := sums.push acc
      return sums
    ∃ (hsz : res.size = nw),
      ∀ w (hw : w < nw),
        ∃ (h : inv (res[w]'(hsz ▸ hw))),
          toG (res[w]'(hsz ▸ hw)) h = ∑ t ∈ Finset.range chunks.size, chunkSum t w := by
  set nc := chunks.size
  have hdiv_le : ∀ j, j * nc / s ≤ (j + 1) * nc / s := fun j =>
    Nat.div_le_div_right (Nat.mul_le_mul_right nc (Nat.le_succ j))
  have hdiv_le_nc : ∀ j, j ≤ s → j * nc / s ≤ nc := by
    intro j hj
    calc j * nc / s ≤ s * nc / s := Nat.div_le_div_right (Nat.mul_le_mul_right nc hj)
      _ = nc := Nat.mul_div_cancel_left nc (by omega)
  let taskStep : Nat → Nat → Array (Task J) → Array (Task J) := fun w j tasks =>
    let lo := j * nc / s
    let hi := (j + 1) * nc / s
    if lo < hi then tasks.push (Task.spawn fun _ => runWindow (chunks.extract lo hi) w)
    else tasks
  let innerTasks : Nat → Array (Task J) → Array (Task J) := fun w tasks0 =>
    (List.range s).foldl (fun tasks j => taskStep w j tasks) tasks0
  have hinner_tasks_spec : ∀ w (tasks0 : Array (Task J)),
      let t1 := innerTasks w tasks0
      ∃ (hsz : t1.size = tasks0.size + splitCount nc s s),
        (∀ i (hi : i < tasks0.size), t1[i]'(by omega) = tasks0[i]) ∧
        ∀ j (hj : j < s) (hact : j * nc / s < (j + 1) * nc / s),
          have hlt : tasks0.size + splitCount nc s j < t1.size := by
            have := splitCount_lt_of_act nc s j s hj hact; omega
          (t1[tasks0.size + splitCount nc s j]'hlt).get =
            runWindow (chunks.extract (j * nc / s) ((j + 1) * nc / s)) w := by
    intro w tasks0
    exact foldl_range_inv s tasks0 (taskStep w)
      (fun k t =>
        ∃ (hsz : t.size = tasks0.size + splitCount nc s k),
          (∀ i (hi : i < tasks0.size), t[i]'(by omega) = tasks0[i]) ∧
          ∀ j (hj : j < k) (hact : j * nc / s < (j + 1) * nc / s),
            have hlt : tasks0.size + splitCount nc s j < t.size := by
              have := splitCount_lt_of_act nc s j k hj hact; omega
            (t[tasks0.size + splitCount nc s j]'hlt).get =
              runWindow (chunks.extract (j * nc / s) ((j + 1) * nc / s)) w)
      ⟨by simp [splitCount], fun i hi => rfl, fun j hj => by omega⟩
      (by
        intro j t hj ⟨htsz, htold, htnew⟩
        dsimp only [taskStep]
        by_cases hact : j * nc / s < (j + 1) * nc / s
        · simp only [hact, ↓reduceIte]
          have hcnt_succ : splitCount nc s (j + 1) = splitCount nc s j + 1 := by
            simp [splitCount, hact]
          refine ⟨by rw [Array.size_push, htsz, hcnt_succ]; omega, ?_, ?_⟩
          · intro i hi
            rw [Array.getElem_push_lt (by omega)]
            exact htold i hi
          · intro j' hj' hact'
            by_cases hlt' : j' < j
            · have hlt_prev : tasks0.size + splitCount nc s j' < t.size := by
                have := splitCount_lt_of_act nc s j' j hlt' hact'; omega
              rw [Array.getElem_push_lt hlt_prev]
              exact htnew j' hlt' hact'
            · have hj_eq : j' = j := by omega
              subst hj_eq
              have heq_idx : tasks0.size + splitCount nc s j' = t.size := htsz.symm
              simp only [heq_idx, Array.getElem_push_eq, task_get_spawn]
        · simp only [hact, ↓reduceIte]
          have hcnt_succ : splitCount nc s (j + 1) = splitCount nc s j := by
            simp [splitCount, hact]
          refine ⟨by rw [htsz, hcnt_succ], htold, ?_⟩
          intro j' hj' hact'
          by_cases hlt' : j' < j
          · exact htnew j' hlt' hact'
          · have hj_eq : j' = j := by omega
            subst hj_eq; exact absurd hact' hact)
  let tasksArr : Array (Task J) :=
    (List.range nw).foldl (fun tasks w => innerTasks w tasks) (Array.mkEmpty (nw * s))
  have htasks_spec :
      ∃ (hsz : tasksArr.size = nw * splitCount nc s s),
        ∀ w (hw : w < nw) j (hj : j < s) (hact : j * nc / s < (j + 1) * nc / s),
          have hlt : w * splitCount nc s s + splitCount nc s j < tasksArr.size := by
            have := splitCount_lt_of_act nc s j s hj hact
            have h1 : (w + 1) * splitCount nc s s ≤ nw * splitCount nc s s :=
              Nat.mul_le_mul_right _ hw
            rw [Nat.succ_mul] at h1
            omega
          (tasksArr[w * splitCount nc s s + splitCount nc s j]'hlt).get =
            runWindow (chunks.extract (j * nc / s) ((j + 1) * nc / s)) w :=
    foldl_range_inv nw (Array.mkEmpty (nw * s)) innerTasks
      (fun k t =>
        ∃ (hsz : t.size = k * splitCount nc s s),
          ∀ w (hw : w < k) j (hj : j < s) (hact : j * nc / s < (j + 1) * nc / s),
            have hlt : w * splitCount nc s s + splitCount nc s j < t.size := by
              have := splitCount_lt_of_act nc s j s hj hact
              have h1 : (w + 1) * splitCount nc s s ≤ k * splitCount nc s s :=
                Nat.mul_le_mul_right _ hw
              rw [Nat.succ_mul] at h1
              omega
            (t[w * splitCount nc s s + splitCount nc s j]'hlt).get =
              runWindow (chunks.extract (j * nc / s) ((j + 1) * nc / s)) w)
      ⟨by simp, fun w hw => by omega⟩
      (by
        intro w t hw ⟨htsz, htget⟩
        obtain ⟨hsz1, hold1, hnew1⟩ := hinner_tasks_spec w t
        refine ⟨by rw [hsz1, htsz, Nat.succ_mul], ?_⟩
        intro w' hw' j hj hact
        by_cases hlt' : w' < w
        · dsimp only
          have hlt_prev : w' * splitCount nc s s + splitCount nc s j < t.size := by
            have := splitCount_lt_of_act nc s j s hj hact
            have h1 : (w' + 1) * splitCount nc s s ≤ w * splitCount nc s s :=
              Nat.mul_le_mul_right _ hlt'
            rw [Nat.succ_mul] at h1
            omega
          rw [hold1 (w' * splitCount nc s s + splitCount nc s j) hlt_prev]
          exact htget w' hlt' j hj hact
        · have hw_eq : w' = w := by omega
          subst hw_eq
          have heq := hnew1 j hj hact
          simp only [htsz] at heq
          exact heq)
  obtain ⟨htasks_sz, htasks_get⟩ := htasks_spec
  let partials : Array J := tasksArr.map Task.get
  have hpartials_get : ∀ w (hw : w < nw) j (hj : j < s) (hact : j * nc / s < (j + 1) * nc / s),
      partials[w * splitCount nc s s + splitCount nc s j]! =
        runWindow (chunks.extract (j * nc / s) ((j + 1) * nc / s)) w := by
    intro w hw j hj hact
    have hlt : w * splitCount nc s s + splitCount nc s j < partials.size := by
      rw [Array.size_map, htasks_sz]
      have := splitCount_lt_of_act nc s j s hj hact
      have h1 : (w + 1) * splitCount nc s s ≤ nw * splitCount nc s s :=
        Nat.mul_le_mul_right _ hw
      rw [Nat.succ_mul] at h1
      omega
    rw [getElem!_pos partials _ hlt, Array.getElem_map]
    exact htasks_get w hw j hj hact
  let sumStep : Nat → Nat × J → Nat × J := fun j st =>
    let lo := j * nc / s
    let hi := (j + 1) * nc / s
    if lo < hi then (st.1 + 1, addJ st.2 partials[st.1]!)
    else st
  let innerSum : Nat → Nat × J := fun idx0 =>
    (List.range s).foldl (fun st j => sumStep j st) (idx0, infJ)
  have hinner_sum_spec : ∀ w (hw : w < nw),
      let r := innerSum (w * splitCount nc s s)
      r.1 = (w + 1) * splitCount nc s s ∧
      ∃ h : inv r.2, toG r.2 h = ∑ t ∈ Finset.range chunks.size, chunkSum t w := by
    intro w hw
    have hinv := foldl_range_inv s (w * splitCount nc s s, infJ) sumStep
      (fun k st =>
        st.1 = w * splitCount nc s s + splitCount nc s k ∧
        ∃ h : inv st.2, toG st.2 h = ∑ t ∈ Finset.range (k * nc / s), chunkSum t w)
      ⟨by simp [splitCount], ⟨hinf_inv, by simp [hinf_val]⟩⟩
      (by
        intro j st hj ⟨hidx, hacc, hacc_val⟩
        dsimp only [sumStep]
        by_cases hact : j * nc / s < (j + 1) * nc / s
        · simp only [hact, ↓reduceIte]
          have hcnt_succ : splitCount nc s (j + 1) = splitCount nc s j + 1 := by
            conv_lhs => unfold splitCount
            simp only [hact, ↓reduceIte]
          have hp_eq : partials[st.1]! =
              runWindow (chunks.extract (j * nc / s) ((j + 1) * nc / s)) w := by
            rw [hidx]; exact hpartials_get w hw j hj hact
          have hhi_le : (j + 1) * nc / s ≤ chunks.size := hdiv_le_nc (j + 1) hj
          obtain ⟨hr_inv, hr_val⟩ := hrun w (j * nc / s) ((j + 1) * nc / s) hw hact hhi_le
          have hp_inv : inv partials[st.1]! := by rw [hp_eq]; exact hr_inv
          refine ⟨by rw [hidx, hcnt_succ]; omega, hadd_inv st.2 _ hacc hp_inv, ?_⟩
          rw [hadd_val st.2 _ hacc hp_inv, hacc_val]
          have hp_val : toG partials[st.1]! hp_inv =
              ∑ t ∈ Finset.Ico (j * nc / s) ((j + 1) * nc / s), chunkSum t w := by
            have h1 : toG partials[st.1]! hp_inv =
                toG (runWindow (chunks.extract (j * nc / s) ((j + 1) * nc / s)) w) hr_inv := by
              congr 1
            rw [h1, hr_val]
          rw [hp_val, Finset.sum_range_add_sum_Ico _ (Nat.le_of_lt hact)]
        · simp only [hact, ↓reduceIte]
          have hcnt_succ : splitCount nc s (j + 1) = splitCount nc s j := by
            conv_lhs => unfold splitCount
            simp only [hact, ↓reduceIte]
          have hdiv_eq : (j + 1) * nc / s = j * nc / s := by
            have hle := hdiv_le j; omega
          refine ⟨by rw [hidx, hcnt_succ], hacc, ?_⟩
          exact hacc_val.trans (by rw [hdiv_eq]))
    obtain ⟨hidx, hres_inv, hres_val⟩ := hinv
    have hsnc : s * nc / s = chunks.size := Nat.mul_div_cancel_left nc (by omega)
    refine ⟨by rw [hidx, Nat.succ_mul], hres_inv, ?_⟩
    rwa [hsnc] at hres_val
  let outerSumStep : Nat → Array J × Nat → Array J × Nat := fun _ st =>
    let r := innerSum st.2
    (st.1.push r.2, r.1)
  have houter_tasks_eq :
      (Id.run do
        let mut tasks : Array (Task J) := Array.mkEmpty (nw * s)
        for w in [:nw] do
          for j in [:s] do
            let lo := j * nc / s
            let hi := (j + 1) * nc / s
            if lo < hi then
              let sub := chunks.extract lo hi
              tasks := tasks.push (Task.spawn fun _ => runWindow sub w)
        return tasks) =
      tasksArr := by
    change forIn (m := Id) [:nw] (Array.mkEmpty (nw * s)) _ = _
    dsimp only [tasksArr]
    rw [← forIn_range_yield]
    congr 1
    funext w tasks
    refine congrArg (fun x => (pure (ForInStep.yield x) : Id _)) ?_
    change forIn (m := Id) [:s] tasks _ = innerTasks w tasks
    dsimp only [innerTasks]
    rw [← forIn_range_yield]
    congr 1
    funext j t
    dsimp only [taskStep]
    split_ifs <;> rfl
  have hres_eq :
      (Id.run do
        let nc := chunks.size
        let mut tasks : Array (Task J) := Array.mkEmpty (nw * s)
        for w in [:nw] do
          for j in [:s] do
            let lo := j * nc / s
            let hi := (j + 1) * nc / s
            if lo < hi then
              let sub := chunks.extract lo hi
              tasks := tasks.push (Task.spawn fun _ => runWindow sub w)
        let partials := tasks.map Task.get
        let mut sums : Array J := Array.mkEmpty nw
        let mut idx := 0
        for _ in [:nw] do
          let mut acc := infJ
          for j in [:s] do
            let lo := j * nc / s
            let hi := (j + 1) * nc / s
            if lo < hi then
              acc := addJ acc partials[idx]!
              idx := idx + 1
          sums := sums.push acc
        return sums) =
      ((List.range nw).foldl (fun st k => outerSumStep k st) (Array.mkEmpty nw, 0)).1 := by
    have hrun_split :
        (Id.run do
          let nc := chunks.size
          let mut tasks : Array (Task J) := Array.mkEmpty (nw * s)
          for w in [:nw] do
            for j in [:s] do
              let lo := j * nc / s
              let hi := (j + 1) * nc / s
              if lo < hi then
                let sub := chunks.extract lo hi
                tasks := tasks.push (Task.spawn fun _ => runWindow sub w)
          let partials := tasks.map Task.get
          let mut sums : Array J := Array.mkEmpty nw
          let mut idx := 0
          for _ in [:nw] do
            let mut acc := infJ
            for j in [:s] do
              let lo := j * nc / s
              let hi := (j + 1) * nc / s
              if lo < hi then
                acc := addJ acc partials[idx]!
                idx := idx + 1
            sums := sums.push acc
          return sums) =
        (Id.run do
          let mut sums : Array J := Array.mkEmpty nw
          let mut idx := 0
          for _ in [:nw] do
            let mut acc := infJ
            for j in [:s] do
              let lo := j * nc / s
              let hi := (j + 1) * nc / s
              if lo < hi then
                acc := addJ acc partials[idx]!
                idx := idx + 1
            sums := sums.push acc
          return sums) := by
      exact congrArg (fun (tasks : Array (Task J)) =>
        let partials' := tasks.map Task.get
        Id.run do
          let mut sums : Array J := Array.mkEmpty nw
          let mut idx := 0
          for _ in [:nw] do
            let mut acc := infJ
            for j in [:s] do
              let lo := j * nc / s
              let hi := (j + 1) * nc / s
              if lo < hi then
                acc := addJ acc partials'[idx]!
                idx := idx + 1
            sums := sums.push acc
          return sums) houter_tasks_eq
    rw [hrun_split]
    rw [← forIn_range_yield]
    refine congrArg Prod.fst ?_
    change forIn (m := Id) [:nw] (Array.mkEmpty nw, 0) _ = _
    congr 1
    funext _ st
    dsimp only [outerSumStep]
    have hinner :
        (forIn (m := Id) [:s] (st.2, infJ) fun j __s =>
          let idx := __s.1
          let acc := __s.2
          let lo := j * nc / s
          let hi := (j + 1) * nc / s
          if lo < hi then
            let acc := addJ acc partials[idx]!
            let idx := idx + 1
            pure (ForInStep.yield (idx, acc))
          else pure (ForInStep.yield (idx, acc))) = innerSum st.2 := by
      dsimp only [innerSum]
      rw [← forIn_range_yield]
      congr 1; funext j st'; dsimp only [sumStep]; split_ifs <;> rfl
    exact congrArg (fun (p : Nat × J) => (pure (ForInStep.yield (st.1.push p.2, p.1)) :
      Id (ForInStep (Array J × Nat)))) hinner
  dsimp only
  rw [hres_eq]
  have houter_inv := foldl_range_inv nw (Array.mkEmpty nw, 0) outerSumStep
    (fun k st =>
      ∃ (hsz : st.1.size = k), st.2 = k * splitCount nc s s ∧
      ∀ w (hw : w < k),
        ∃ h : inv (st.1[w]'(by omega)),
          toG (st.1[w]'(by omega)) h = ∑ t ∈ Finset.range chunks.size, chunkSum t w)
    ⟨by simp, by simp, fun w hw => by omega⟩
    (by
      intro k st hk ⟨hsz, hidx, hget⟩
      rcases st with ⟨sumsAcc, idxAcc⟩
      dsimp only [outerSumStep] at hsz hidx hget ⊢
      subst hidx
      obtain ⟨hidx', hval_inv, hval_eq⟩ := hinner_sum_spec k hk
      refine ⟨by rw [Array.size_push, hsz], hidx', ?_⟩
      intro w hw
      by_cases hlt : w < k
      · obtain ⟨hw_inv, hw_val⟩ := hget w hlt
        have heq : (sumsAcc.push (innerSum (k * splitCount nc s s)).2)[w]'(by rw [Array.size_push, hsz]; omega) =
            sumsAcc[w]'(by omega) := Array.getElem_push_lt (by omega)
        refine ⟨by rw [heq]; exact hw_inv, ?_⟩
        simpa only [heq] using hw_val
      · have hwk : w = k := by omega
        subst w
        have heq : (sumsAcc.push (innerSum (k * splitCount nc s s)).2)[k]'(by rw [Array.size_push, hsz]; omega) =
            (innerSum (k * splitCount nc s s)).2 := by
          simp only [← hsz, Array.getElem_push_eq]
        refine ⟨by rw [heq]; exact hval_inv, ?_⟩
        simpa only [heq] using hval_eq)
  obtain ⟨hsz, _, hget⟩ := houter_inv
  exact ⟨hsz, hget⟩

private theorem forIn'_range_yield {α : Type} (n : Nat) (init : α)
    (f : (i : Nat) → i ∈ [:n] → α → α) (g : Nat → α → α)
    (hfg : ∀ i (hi : i ∈ [:n]) acc, f i hi acc = g i acc) :
    (forIn' (m := Id) [:n] init fun i hi acc => pure (ForInStep.yield (f i hi acc))) =
      (List.range n).foldl (fun acc i => g i acc) init := by
  have hmem : (forIn' (m := Id) [:n] init fun i hi acc => pure (ForInStep.yield (f i hi acc))) =
      (forIn' (m := Id) [:n] init fun i _ acc => pure (ForInStep.yield (g i acc))) := by
    congr 1; funext i hi acc; rw [hfg i hi acc]
  rw [hmem]
  have hEq : (forIn' (m := Id) [:n] init fun i _ acc => pure (ForInStep.yield (g i acc))) =
      (forIn (m := Id) [:n] init fun i acc => pure (ForInStep.yield (g i acc))) := by
    simp [Std.Legacy.Range.forIn_eq_forIn_range']
  rw [hEq, forIn_range_yield]

end GenericMSMLoops

/-! ## Section 5: `Lurk.Pallas` — `FlatXYZZ`, Pippenger MSM, and Pedersen commitments -/

private theorem forIn'_range_yield_eq {α : Type} (n : Nat) (init : α)
    (f : (i : Nat) → i ∈ [:n] → α → Id (ForInStep α))
    (g : Nat → α → α)
    (hfg : ∀ (i : Nat) (hi : i ∈ [:n]) (acc : α), f i hi acc = pure (ForInStep.yield (g i acc))) :
    forIn' (m := Id) [:n] init f = (List.range n).foldl (fun acc i => g i acc) init := by
  have heq : f = fun i _ acc => pure (ForInStep.yield (g i acc)) := by
    funext i hi acc; exact hfg i hi acc
  rw [heq]
  exact forIn'_range_yield n init (fun i _ acc => g i acc) g (fun _ _ _ => rfl)

private theorem pure_yield_ite {α : Type} (c : Bool) (a b : α) :
    (if c = true then (pure (ForInStep.yield a) : Id (ForInStep α)) else pure (ForInStep.yield b)) =
    pure (ForInStep.yield (if c = true then a else b)) := by
  cases c <;> rfl

private theorem nsmul_mod_eq_of_order_zero {G : Type*} [AddCommGroup G] {q : Nat} {P : G}
    (hq : q • P = 0) (k : Nat) : (k % q) • P = k • P := by
  conv_rhs => rw [← Nat.div_add_mod k q]
  rw [add_nsmul, Nat.mul_comm, mul_nsmul', hq, smul_zero, zero_add]

private theorem sum_Ico_chunk_telescope {G : Type*} [AddCommGroup G]
    (bounds : Nat → Nat) (f : Nat → G) (lo hi : Nat)
    (hmono : ∀ t, lo ≤ t → t < hi → bounds t ≤ bounds (t + 1)) (hlo_hi : lo ≤ hi) :
    ∑ t ∈ Finset.Ico lo hi, ∑ i ∈ Finset.Ico (bounds t) (bounds (t + 1)), f i =
      ∑ i ∈ Finset.Ico (bounds lo) (bounds hi), f i := by
  have hle_of_mono : ∀ m, lo ≤ m → m ≤ hi → bounds lo ≤ bounds m := by
    intro m hlm hmh
    induction hlm with
    | refl => exact Nat.le_refl _
    | @step k hk ih => exact le_trans (ih (by omega)) (hmono k hk (by omega))
  induction hlo_hi with
  | refl => simp
  | @step k hk ih =>
    have hlk : lo ≤ k := hk
    have hIco : Finset.Ico lo (k + 1) = insert k (Finset.Ico lo k) := by
      ext t; simp only [Finset.mem_Ico, Finset.mem_insert]; omega
    have hnotmem : k ∉ Finset.Ico lo k := by simp
    have hbl_k : bounds lo ≤ bounds k := hle_of_mono k hk (Nat.le_succ k)
    rw [hIco, Finset.sum_insert hnotmem,
      ih (fun t ht1 ht2 => hmono t ht1 (Nat.lt_succ_of_lt ht2))
        (fun m h1 h2 => hle_of_mono m h1 (le_trans h2 (Nat.le_succ k))),
      add_comm, Finset.sum_Ico_consecutive f hbl_k (hmono k hk (Nat.lt_succ_self k))]

private theorem seqWindowArray_spec {J : Type} (nw : Nat) (mkWin : Nat → J) :
    let sums : Array J :=
      forIn (m := Id) [:nw] (Array.mkEmpty nw) fun w acc => pure (ForInStep.yield (acc.push (mkWin w)))
    ∃ (hsz : sums.size = nw), ∀ w (hw : w < nw), sums[w]'(hsz ▸ hw) = mkWin w := by
  dsimp only
  rw [forIn_range_yield nw (Array.mkEmpty nw) (fun w sums => sums.push (mkWin w))]
  exact foldl_range_inv nw (Array.mkEmpty nw) (fun w sums => sums.push (mkWin w))
    (fun k sums => ∃ hsz : sums.size = k, ∀ w (hw : w < k), sums[w]'(hsz ▸ hw) = mkWin w)
    ⟨by simp, fun w hw => by omega⟩
    (fun k sums _ ⟨hsz, hget⟩ => by
      refine ⟨by simp [hsz], ?_⟩
      intro w hw
      by_cases hlt : w < k
      · rw [Array.getElem_push_lt (hsz ▸ hlt)]; exact hget w hlt
      · have hwk : w = k := by omega
        subst hwk
        simp [Array.getElem_push, hsz])

private theorem parWindowArray_spec {J : Type} (nw : Nat) (mkWin : Nat → J) :
    let sums : Array J :=
      (forIn (m := Id) [:nw] (Array.mkEmpty nw) fun w acc =>
        pure (ForInStep.yield (acc.push (Task.spawn fun _ => mkWin w)))).map Task.get
    ∃ (hsz : sums.size = nw), ∀ w (hw : w < nw), sums[w]'(hsz ▸ hw) = mkWin w := by
  have htasks := seqWindowArray_spec nw (fun w => Task.spawn fun _ => mkWin w)
  obtain ⟨hsz, hget⟩ := htasks
  refine ⟨by rw [Array.size_map, hsz], ?_⟩
  intro w hw
  rw [Array.getElem_map, hget w hw, task_get_spawn]

namespace Pallas

open Lurk.MSM

/-! ### 5.1 `Pallas.FlatXYZZ` group-law equivalence -/

namespace FlatXYZZ

/-- Construct a `Pallas.FlatXYZZ` from four canonical `PallasFp` coordinates `(X, Y, ZZ, ZZZ)`. -/
def ofFp (X Y ZZ ZZZ : PallasFp) : FlatXYZZ :=
  ⟨X.val.l0, X.val.l1, X.val.l2, X.val.l3,
   Y.val.l0, Y.val.l1, Y.val.l2, Y.val.l3,
   ZZ.val.l0, ZZ.val.l1, ZZ.val.l2, ZZ.val.l3,
   ZZZ.val.l0, ZZZ.val.l1, ZZZ.val.l2, ZZZ.val.l3⟩

private abbrev ofQuad (t : PallasFp × PallasFp × PallasFp × PallasFp) : FlatXYZZ :=
  ofFp t.1 t.2.1 t.2.2.1 t.2.2.2

private theorem limbs4_eta (v : Limbs4) : (⟨v.l0, v.l1, v.l2, v.l3⟩ : Limbs4) = v := by
  cases v; rfl

private theorem pallasFp_or_zero_iff (a : PallasFp) :
    ((a.val.l0 ||| a.val.l1 ||| a.val.l2 ||| a.val.l3) == 0) = true ↔ a = 0 :=
  PallasFp.limbs4IsZero_val_iff a

/-- Valid `Pallas.FlatXYZZ` invariant: canonical `PallasFp` limbs `(X, Y, ZZ, ZZZ)` satisfying
`ZZ = Z²`, `ZZZ = Z³`, and on-curve `(X / ZZ, Y / ZZZ)`. -/
def Valid (p : FlatXYZZ) : Prop :=
  ∃ X Y ZZ ZZZ : PallasFp, p = ofFp X Y ZZ ZZZ ∧ xyzzValid Pallas.b X Y ZZ ZZZ

theorem inf_eq_ofFp : FlatXYZZ.inf = ofFp 0 0 0 0 := rfl

theorem valid_inf : FlatXYZZ.inf.Valid :=
  ⟨0, 0, 0, 0, inf_eq_ofFp, xyzzValid_inf Pallas.b⟩

theorem isInf_ofFp_iff (X Y ZZ ZZZ : PallasFp) :
    (ofFp X Y ZZ ZZZ).isInf = true ↔ ZZ = 0 := by
  have h : (ofFp X Y ZZ ZZZ).isInf = limbs4IsZero ZZ.val := by
    cases ZZ with | mk v hlt => cases v; rfl
  rw [h, PallasFp.limbs4IsZero_val_iff]

private theorem fAdd_val (a b : PallasFp) : fAdd a.val b.val = (a + b).val := rfl
private theorem fSub_val (a b : PallasFp) : fSub a.val b.val = (a - b).val := rfl
private theorem fMul_val (a b : PallasFp) : fMul a.val b.val = (a * b).val := rfl
private theorem fDbl_val (a : PallasFp) : fDbl a.val = (a + a).val := rfl
private theorem fSqr_val (a : PallasFp) : fSqr a.val = (a * a).val :=
  congrArg PallasFp.val (PallasFp.sqr_eq_mul a)
private theorem fIsZero_val_iff (a : PallasFp) : fIsZero a.val = true ↔ a = 0 :=
  PallasFp.limbs4IsZero_val_iff a

private theorem ite_ofQuad_congr {c : Prop} {d1 d2 : Decidable c}
    {a1 b1 : FlatXYZZ} {a2 b2 : PallasFp × PallasFp × PallasFp × PallasFp}
    (ha : a1 = ofQuad a2) (hb : b1 = ofQuad b2) :
    @ite _ c d1 a1 b1 = ofQuad (@ite _ c d2 a2 b2) := by
  by_cases h : c <;> simp only [h, ↓reduceIte, ha, hb]

private theorem double_ofFp (X Y ZZ ZZZ : PallasFp) :
    (ofFp X Y ZZ ZZZ).double = ofQuad (xyzzDouble X Y ZZ ZZZ) := by
  unfold FlatXYZZ.double xyzzDouble
  dsimp (config := { zeta := false }) only [ofFp]
  have hcond_iff :
      ((ZZ.val.l0 ||| ZZ.val.l1 ||| ZZ.val.l2 ||| ZZ.val.l3) == 0 ||
       (Y.val.l0 ||| Y.val.l1 ||| Y.val.l2 ||| Y.val.l3) == 0) = true ↔
      ZZ = 0 ∨ Y = 0 := by
    rw [Bool.or_eq_true, pallasFp_or_zero_iff ZZ, pallasFp_or_zero_iff Y]
  by_cases hcond : ZZ = 0 ∨ Y = 0
  · have hb : ((ZZ.val.l0 ||| ZZ.val.l1 ||| ZZ.val.l2 ||| ZZ.val.l3) == 0 ||
       (Y.val.l0 ||| Y.val.l1 ||| Y.val.l2 ||| Y.val.l3) == 0) = true := hcond_iff.mpr hcond
    rw [hb]; simp (config := { zeta := false }) only [hcond, ↓reduceIte, ofQuad, inf_eq_ofFp]
  · have hb : ((ZZ.val.l0 ||| ZZ.val.l1 ||| ZZ.val.l2 ||| ZZ.val.l3) == 0 ||
       (Y.val.l0 ||| Y.val.l1 ||| Y.val.l2 ||| Y.val.l3) == 0) = false :=
      Bool.eq_false_iff.mpr (fun h => hcond (hcond_iff.mp h))
    rw [hb]; simp (config := { zeta := false }) only [hcond, Bool.false_eq_true, ↓reduceIte]
    dsimp only [ofFp, ofQuad]
    simp only [limbs4_eta, fAdd_val, fSub_val, fMul_val, fDbl_val, fSqr_val]

private theorem addMixed_ofFp (X Y ZZ ZZZ qx qy : PallasFp) (isNeg : Bool) :
    (ofFp X Y ZZ ZZZ).addMixed
      qx.val.l0 qx.val.l1 qx.val.l2 qx.val.l3
      qy.val.l0 qy.val.l1 qy.val.l2 qy.val.l3 isNeg =
    ofQuad (xyzzAddMixed X Y ZZ ZZZ qx qy isNeg) := by
  unfold FlatXYZZ.addMixed xyzzAddMixed
  dsimp (config := { zeta := false }) only [ofFp]
  have hqy'_val :
      (if isNeg then Limbs4.negMod Pasta.pLimbs qy.val else qy.val) =
        (if isNeg then -qy else qy).val := by
    cases isNeg <;> rfl
  by_cases hZZ0 : ZZ = 0
  · have hb : ((ZZ.val.l0 ||| ZZ.val.l1 ||| ZZ.val.l2 ||| ZZ.val.l3) == 0) = true :=
      (pallasFp_or_zero_iff ZZ).mpr hZZ0
    dsimp only [ofQuad]
    rw [hb]; simp only [hZZ0, ↓reduceIte, limbs4_eta, hqy'_val]
    rfl
  · have hb : ((ZZ.val.l0 ||| ZZ.val.l1 ||| ZZ.val.l2 ||| ZZ.val.l3) == 0) = false :=
      Bool.eq_false_iff.mpr (fun h => hZZ0 ((pallasFp_or_zero_iff ZZ).mp h))
    dsimp only [ofQuad]
    rw [hb]; simp only [hZZ0, Bool.false_eq_true, ↓reduceIte, limbs4_eta, hqy'_val,
      fSub_val, fMul_val, fDbl_val, fSqr_val]
    set pQy' : PallasFp := if isNeg then -qy else qy
    set pL : PallasFp := qx * ZZ - X
    set rL : PallasFp := pQy' * ZZZ - Y
    by_cases hp0 : pL = 0
    · have hpb : fIsZero pL.val = true := (fIsZero_val_iff pL).mpr hp0
      rw [hpb]; simp only [hp0, ↓reduceIte]
      by_cases hr0 : rL = 0
      · have hrb : fIsZero rL.val = true := (fIsZero_val_iff rL).mpr hr0
        rw [hrb]; simp only [hr0, ↓reduceIte]
        exact double_ofFp X Y ZZ ZZZ
      · have hrb : fIsZero rL.val = false := Bool.eq_false_iff.mpr (fun h => hr0 ((fIsZero_val_iff rL).mp h))
        rw [hrb]; simp only [hr0, Bool.false_eq_true, ↓reduceIte, inf_eq_ofFp]
    · have hpb : fIsZero pL.val = false := Bool.eq_false_iff.mpr (fun h => hp0 ((fIsZero_val_iff pL).mp h))
      rw [hpb]; simp only [hp0, Bool.false_eq_true, ↓reduceIte, ofFp]

private theorem add_ofFp (X1 Y1 ZZ1 ZZZ1 X2 Y2 ZZ2 ZZZ2 : PallasFp) :
    (ofFp X1 Y1 ZZ1 ZZZ1).add (ofFp X2 Y2 ZZ2 ZZZ2) =
    ofQuad (xyzzAdd X1 Y1 ZZ1 ZZZ1 X2 Y2 ZZ2 ZZZ2) := by
  unfold FlatXYZZ.add xyzzAdd
  by_cases hZZ2_0 : ZZ2 = 0
  · have hb2 : (ofFp X2 Y2 ZZ2 ZZZ2).isInf = true := (isInf_ofFp_iff ..).mpr hZZ2_0
    rw [hb2]; simp (config := { zeta := false }) only [hZZ2_0, ↓reduceIte, ofQuad]
  · have hb2 : (ofFp X2 Y2 ZZ2 ZZZ2).isInf = false :=
      Bool.eq_false_iff.mpr (fun h => hZZ2_0 ((isInf_ofFp_iff ..).mp h))
    rw [hb2]; simp (config := { zeta := false }) only [hZZ2_0, Bool.false_eq_true, ↓reduceIte]
    dsimp (config := { zeta := false }) only [ofFp]
    by_cases hZZ1_0 : ZZ1 = 0
    · have hb1 : ((ZZ1.val.l0 ||| ZZ1.val.l1 ||| ZZ1.val.l2 ||| ZZ1.val.l3) == 0) = true :=
        (pallasFp_or_zero_iff ZZ1).mpr hZZ1_0
      dsimp only [ofQuad]
      simp (config := { zeta := false }) only [hb1, ↓reduceIte]
      simp only [hZZ1_0, ↓reduceIte, ofFp]
    · have hb1 : ((ZZ1.val.l0 ||| ZZ1.val.l1 ||| ZZ1.val.l2 ||| ZZ1.val.l3) == 0) = false :=
        Bool.eq_false_iff.mpr (fun h => hZZ1_0 ((pallasFp_or_zero_iff ZZ1).mp h))
      dsimp only [ofQuad]
      simp (config := { zeta := false }) only [hb1, Bool.false_eq_true, ↓reduceIte]
      simp only [hZZ1_0, ↓reduceIte, limbs4_eta,
        fSub_val, fMul_val, fDbl_val, fSqr_val]
      set u1 : PallasFp := X1 * ZZ2
      set s1 : PallasFp := Y1 * ZZZ2
      set pL : PallasFp := X2 * ZZ1 - u1
      set rL : PallasFp := Y2 * ZZZ1 - s1
      by_cases hp0 : pL = 0
      · have hpb : fIsZero pL.val = true := (fIsZero_val_iff pL).mpr hp0
        rw [hpb]; simp only [hp0, ↓reduceIte]
        by_cases hr0 : rL = 0
        · have hrb : fIsZero rL.val = true := (fIsZero_val_iff rL).mpr hr0
          rw [hrb]; simp only [hr0, ↓reduceIte]
          exact double_ofFp X1 Y1 ZZ1 ZZZ1
        · have hrb : fIsZero rL.val = false := Bool.eq_false_iff.mpr (fun h => hr0 ((fIsZero_val_iff rL).mp h))
          rw [hrb]; simp only [hr0, Bool.false_eq_true, ↓reduceIte, inf_eq_ofFp]
      · have hpb : fIsZero pL.val = false := Bool.eq_false_iff.mpr (fun h => hp0 ((fIsZero_val_iff pL).mp h))
        rw [hpb]; simp only [hp0, Bool.false_eq_true, ↓reduceIte, ofFp]

/-- Under canonical limbs `ofFp X Y ZZ ZZZ`, all three `Limbs4.lt ... Pasta.pLimbs` guards in
`FlatXYZZ.toJacobian` hold (proving the AUD-37 fallback branch is unreachable) and `toJacobian`
equals `Jacobian.mkFp (X·ZZ²) (Y·ZZZ²) ZZZ` (or `Jacobian.inf` when `ZZ = 0`). -/
theorem toJacobian_ofFp (X Y ZZ ZZZ : PallasFp) :
    (ofFp X Y ZZ ZZZ).toJacobian =
      let r := xyzzToJac X Y ZZ ZZZ
      Jacobian.mkFp r.1 r.2.1 r.2.2 := by
  unfold FlatXYZZ.toJacobian xyzzToJac
  by_cases hZZ0 : ZZ = 0
  · have hb : (ofFp X Y ZZ ZZZ).isInf = true := (isInf_ofFp_iff ..).mpr hZZ0
    rw [hb]
    simp only [hZZ0, ↓reduceIte]
    rfl
  · have hb : (ofFp X Y ZZ ZZZ).isInf = false :=
      Bool.eq_false_iff.mpr (fun h => hZZ0 ((isInf_ofFp_iff ..).mp h))
    simp only [hb, Bool.false_eq_true, hZZ0, ↓reduceIte]
    have hxL : (⟨(ofFp X Y ZZ ZZZ).x0, (ofFp X Y ZZ ZZZ).x1, (ofFp X Y ZZ ZZZ).x2, (ofFp X Y ZZ ZZZ).x3⟩ : Limbs4) = X.val := by
      cases X with | mk v _ => cases v; rfl
    have hyL : (⟨(ofFp X Y ZZ ZZZ).y0, (ofFp X Y ZZ ZZZ).y1, (ofFp X Y ZZ ZZZ).y2, (ofFp X Y ZZ ZZZ).y3⟩ : Limbs4) = Y.val := by
      cases Y with | mk v _ => cases v; rfl
    have hzzL : (⟨(ofFp X Y ZZ ZZZ).zz0, (ofFp X Y ZZ ZZZ).zz1, (ofFp X Y ZZ ZZZ).zz2, (ofFp X Y ZZ ZZZ).zz3⟩ : Limbs4) = ZZ.val := by
      cases ZZ with | mk v _ => cases v; rfl
    have hzzzL : (⟨(ofFp X Y ZZ ZZZ).zzz0, (ofFp X Y ZZ ZZZ).zzz1, (ofFp X Y ZZ ZZZ).zzz2, (ofFp X Y ZZ ZZZ).zzz3⟩ : Limbs4) = ZZZ.val := by
      cases ZZZ with | mk v _ => cases v; rfl
    simp only [hxL, hyL, hzzL, hzzzL, fSqr_val, fMul_val]
    have hltX : Limbs4.lt (X * (ZZ * ZZ)).val Pasta.pLimbs = true :=
      (Limbs4.lt_iff _ _).mpr (Pasta.pLimbs_toNat.symm ▸ (X * (ZZ * ZZ)).isLt)
    have hltY : Limbs4.lt (Y * (ZZZ * ZZZ)).val Pasta.pLimbs = true :=
      (Limbs4.lt_iff _ _).mpr (Pasta.pLimbs_toNat.symm ▸ (Y * (ZZZ * ZZZ)).isLt)
    have hltZ : Limbs4.lt ZZZ.val Pasta.pLimbs = true :=
      (Limbs4.lt_iff _ _).mpr (Pasta.pLimbs_toNat.symm ▸ ZZZ.isLt)
    simp only [hltX, hltY, hltZ, ↓reduceDIte]

theorem isOnCurve_toJacobian {p : FlatXYZZ} (hp : p.Valid) :
    p.toJacobian.isOnCurve = true := by
  rcases hp with ⟨X, Y, ZZ, ZZZ, rfl, hval⟩
  rw [toJacobian_ofFp, Jacobian.isOnCurve_iff, Jacobian.mkFp_x, Jacobian.mkFp_y, Jacobian.mkFp_z]
  exact (xyzzToJac_spec X Y ZZ ZZZ hval).2

/-- Map a valid `Pallas.FlatXYZZ` point to Mathlib's `(shortWeierstrass Pallas.b).toAffine.Point`. -/
def toWeierstrass (p : FlatXYZZ) (hp : p.Valid) :
    (shortWeierstrass Pallas.b).toAffine.Point :=
  p.toJacobian.toWeierstrass (isOnCurve_toJacobian hp)

@[simp] theorem toWeierstrass_toJacobian (p : FlatXYZZ) (hp : p.Valid) :
    p.toJacobian.toWeierstrass (isOnCurve_toJacobian hp) = p.toWeierstrass hp := rfl

private theorem toWeierstrass_ofFp_eq (X Y ZZ ZZZ : PallasFp) (hval : xyzzValid Pallas.b X Y ZZ ZZZ) :
    (ofFp X Y ZZ ZZZ).toWeierstrass ⟨X, Y, ZZ, ZZZ, rfl, hval⟩ =
      toWeierstrassPoint Pasta.three_lt_p Pallas.b_ne_zero (xyzzToCurvePoint X Y ZZ ZZZ) hval.2 := by
  unfold toWeierstrass Jacobian.toWeierstrass Affine.toWeierstrass
  have hcp : (ofFp X Y ZZ ZZZ).toJacobian.toAffine.toCurvePoint = xyzzToCurvePoint X Y ZZ ZZZ := by
    rw [Jacobian.toCurvePoint_toAffine, toJacobian_ofFp, Jacobian.mkFp_x, Jacobian.mkFp_y,
      Jacobian.mkFp_z]
    exact (xyzzToJac_spec X Y ZZ ZZZ hval).1
  simp only [hcp]

@[simp] theorem toWeierstrass_inf :
    FlatXYZZ.inf.toWeierstrass valid_inf = 0 := by
  unfold toWeierstrass
  have h : FlatXYZZ.inf.toJacobian = Jacobian.inf := by simp [FlatXYZZ.toJacobian, FlatXYZZ.isInf, FlatXYZZ.inf]
  simp only [h, Jacobian.toWeierstrass_inf]

theorem toWeierstrass_eq_zero_of_isInf {p : FlatXYZZ} (hp : p.Valid) (hinf : p.isInf = true) :
    p.toWeierstrass hp = 0 := by
  unfold toWeierstrass
  have h : p.toJacobian = Jacobian.inf := by simp [FlatXYZZ.toJacobian, hinf]
  simp only [h, Jacobian.toWeierstrass_inf]

theorem valid_double {p : FlatXYZZ} (hp : p.Valid) : p.double.Valid := by
  rcases hp with ⟨X, Y, ZZ, ZZZ, rfl, hval⟩
  rw [double_ofFp]
  exact ⟨_, _, _, _, rfl, (xyzzDouble_spec Pasta.three_lt_p X Y ZZ ZZZ hval).1⟩

theorem toWeierstrass_double {p : FlatXYZZ} (hp : p.Valid) :
    p.double.toWeierstrass (valid_double hp) = p.toWeierstrass hp + p.toWeierstrass hp := by
  rcases hp with ⟨X, Y, ZZ, ZZZ, rfl, hval⟩
  have hspec := xyzzDouble_spec Pasta.three_lt_p X Y ZZ ZZZ hval
  have h1 : (ofFp X Y ZZ ZZZ).double = ofQuad (xyzzDouble X Y ZZ ZZZ) := double_ofFp X Y ZZ ZZZ
  have h2 : (ofQuad (xyzzDouble X Y ZZ ZZZ)).toWeierstrass ⟨_, _, _, _, rfl, hspec.1⟩ =
      toWeierstrassPoint Pasta.three_lt_p Pallas.b_ne_zero (pointDouble (xyzzToCurvePoint X Y ZZ ZZZ))
        (onCurve_pointDouble hval.2) := by
    rw [toWeierstrass_ofFp_eq _ _ _ _ hspec.1]
    simp only [hspec.2]
  simp only [h1, h2, toWeierstrass_ofFp_eq X Y ZZ ZZZ hval]
  exact toWeierstrassPoint_double Pasta.three_lt_p Pallas.b_ne_zero _ hval.2

theorem valid_addMixed {p : FlatXYZZ} (hp : p.Valid) {q : Affine}
    (hq : q.isOnCurve = true) (hqf : q.isInf = false) (isNeg : Bool) :
    (p.addMixed q.x.val.l0 q.x.val.l1 q.x.val.l2 q.x.val.l3
      q.y.val.l0 q.y.val.l1 q.y.val.l2 q.y.val.l3 isNeg).Valid := by
  rcases hp with ⟨X, Y, ZZ, ZZZ, rfl, hval⟩
  rw [addMixed_ofFp]
  have hqEq : q.y * q.y = q.x * q.x * q.x + Pallas.b := ((Affine.isOnCurve_iff q).mp hq).2 hqf
  exact ⟨_, _, _, _, rfl, (xyzzAddMixed_spec Pasta.three_lt_p X Y ZZ ZZZ q.x q.y isNeg hval hqEq).1⟩

theorem toWeierstrass_addMixed {p : FlatXYZZ} (hp : p.Valid) {q : Affine}
    (hq : q.isOnCurve = true) (hqf : q.isInf = false) (isNeg : Bool) :
    (p.addMixed q.x.val.l0 q.x.val.l1 q.x.val.l2 q.x.val.l3
      q.y.val.l0 q.y.val.l1 q.y.val.l2 q.y.val.l3 isNeg).toWeierstrass
      (valid_addMixed hp hq hqf isNeg) =
    p.toWeierstrass hp + (if isNeg then -(q.toWeierstrass hq) else q.toWeierstrass hq) := by
  rcases hp with ⟨X, Y, ZZ, ZZZ, rfl, hval⟩
  have hqEq : q.y * q.y = q.x * q.x * q.x + Pallas.b := ((Affine.isOnCurve_iff q).mp hq).2 hqf
  have hspec := xyzzAddMixed_spec Pasta.three_lt_p X Y ZZ ZZZ q.x q.y isNeg hval hqEq
  have h1 := addMixed_ofFp X Y ZZ ZZZ q.x q.y isNeg
  have hqcp : q.toCurvePoint = ⟨q.x, q.y, 0⟩ := by simp [Affine.toCurvePoint, hqf]
  have hqOn : onCurve Pallas.b (⟨q.x, q.y, 0⟩ : CurvePoint PallasFp) := by
    rw [← hqcp]; exact Affine.onCurve_toCurvePoint hq
  have h2 : (ofQuad (xyzzAddMixed X Y ZZ ZZZ q.x q.y isNeg)).toWeierstrass ⟨_, _, _, _, rfl, hspec.1⟩ =
      toWeierstrassPoint Pasta.three_lt_p Pallas.b_ne_zero (xyzzToCurvePoint X Y ZZ ZZZ) hval.2 +
        (if isNeg then -(toWeierstrassPoint Pasta.three_lt_p Pallas.b_ne_zero ⟨q.x, q.y, 0⟩ hqOn)
         else toWeierstrassPoint Pasta.three_lt_p Pallas.b_ne_zero ⟨q.x, q.y, 0⟩ hqOn) := by
    rw [toWeierstrass_ofFp_eq _ _ _ _ hspec.1]
    cases isNeg
    · simp only [Bool.false_eq_true, ↓reduceIte] at hspec ⊢
      have hcongr :
          toWeierstrassPoint Pasta.three_lt_p Pallas.b_ne_zero
            (xyzzToCurvePoint (xyzzAddMixed X Y ZZ ZZZ q.x q.y false).1
              (xyzzAddMixed X Y ZZ ZZZ q.x q.y false).2.1
              (xyzzAddMixed X Y ZZ ZZZ q.x q.y false).2.2.1
              (xyzzAddMixed X Y ZZ ZZZ q.x q.y false).2.2.2) hspec.1.2 =
          toWeierstrassPoint Pasta.three_lt_p Pallas.b_ne_zero
            (pointAdd (xyzzToCurvePoint X Y ZZ ZZZ) ⟨q.x, q.y, 0⟩)
            (onCurve_pointAdd hval.2 hqOn) := by
        simp only [hspec.2]
      rw [hcongr, toWeierstrassPoint_add]
    · simp only [↓reduceIte] at hspec ⊢
      have hqNegOn : onCurve Pallas.b (pointNeg (⟨q.x, q.y, 0⟩ : CurvePoint PallasFp)) :=
        onCurve_pointNeg hqOn
      have hcongr :
          toWeierstrassPoint Pasta.three_lt_p Pallas.b_ne_zero
            (xyzzToCurvePoint (xyzzAddMixed X Y ZZ ZZZ q.x q.y true).1
              (xyzzAddMixed X Y ZZ ZZZ q.x q.y true).2.1
              (xyzzAddMixed X Y ZZ ZZZ q.x q.y true).2.2.1
              (xyzzAddMixed X Y ZZ ZZZ q.x q.y true).2.2.2) hspec.1.2 =
          toWeierstrassPoint Pasta.three_lt_p Pallas.b_ne_zero
            (pointAdd (xyzzToCurvePoint X Y ZZ ZZZ) (pointNeg ⟨q.x, q.y, 0⟩))
            (onCurve_pointAdd hval.2 hqNegOn) := by
        simp only [hspec.2]
      rw [hcongr, toWeierstrassPoint_add Pasta.three_lt_p Pallas.b_ne_zero hval.2 hqNegOn,
        toWeierstrassPoint_neg]
  have hqw : q.toWeierstrass hq =
      toWeierstrassPoint Pasta.three_lt_p Pallas.b_ne_zero ⟨q.x, q.y, 0⟩ hqOn := by
    unfold Affine.toWeierstrass; simp only [hqcp]
  simp only [h1, h2, toWeierstrass_ofFp_eq X Y ZZ ZZZ hval, hqw]

theorem valid_add {p q : FlatXYZZ} (hp : p.Valid) (hq : q.Valid) : (p.add q).Valid := by
  rcases hp with ⟨X1, Y1, ZZ1, ZZZ1, rfl, hval1⟩
  rcases hq with ⟨X2, Y2, ZZ2, ZZZ2, rfl, hval2⟩
  rw [add_ofFp]
  exact ⟨_, _, _, _, rfl, (xyzzAdd_spec Pasta.three_lt_p X1 Y1 ZZ1 ZZZ1 X2 Y2 ZZ2 ZZZ2 hval1 hval2).1⟩

theorem toWeierstrass_add {p q : FlatXYZZ} (hp : p.Valid) (hq : q.Valid) :
    (p.add q).toWeierstrass (valid_add hp hq) = p.toWeierstrass hp + q.toWeierstrass hq := by
  rcases hp with ⟨X1, Y1, ZZ1, ZZZ1, rfl, hval1⟩
  rcases hq with ⟨X2, Y2, ZZ2, ZZZ2, rfl, hval2⟩
  have hspec := xyzzAdd_spec Pasta.three_lt_p X1 Y1 ZZ1 ZZZ1 X2 Y2 ZZ2 ZZZ2 hval1 hval2
  have h1 := add_ofFp X1 Y1 ZZ1 ZZZ1 X2 Y2 ZZ2 ZZZ2
  have h2 : (ofQuad (xyzzAdd X1 Y1 ZZ1 ZZZ1 X2 Y2 ZZ2 ZZZ2)).toWeierstrass ⟨_, _, _, _, rfl, hspec.1⟩ =
      toWeierstrassPoint Pasta.three_lt_p Pallas.b_ne_zero (xyzzToCurvePoint X1 Y1 ZZ1 ZZZ1) hval1.2 +
      toWeierstrassPoint Pasta.three_lt_p Pallas.b_ne_zero (xyzzToCurvePoint X2 Y2 ZZ2 ZZZ2) hval2.2 := by
    rw [toWeierstrass_ofFp_eq _ _ _ _ hspec.1]
    have hcongr :
        toWeierstrassPoint Pasta.three_lt_p Pallas.b_ne_zero
          (xyzzToCurvePoint (xyzzAdd X1 Y1 ZZ1 ZZZ1 X2 Y2 ZZ2 ZZZ2).1
            (xyzzAdd X1 Y1 ZZ1 ZZZ1 X2 Y2 ZZ2 ZZZ2).2.1
            (xyzzAdd X1 Y1 ZZ1 ZZZ1 X2 Y2 ZZ2 ZZZ2).2.2.1
            (xyzzAdd X1 Y1 ZZ1 ZZZ1 X2 Y2 ZZ2 ZZZ2).2.2.2) hspec.1.2 =
        toWeierstrassPoint Pasta.three_lt_p Pallas.b_ne_zero
          (pointAdd (xyzzToCurvePoint X1 Y1 ZZ1 ZZZ1) (xyzzToCurvePoint X2 Y2 ZZ2 ZZZ2))
          (onCurve_pointAdd hval1.2 hval2.2) := by
      simp only [hspec.2]
    rw [hcongr, toWeierstrassPoint_add]
  simp only [h1, h2, toWeierstrass_ofFp_eq X1 Y1 ZZ1 ZZZ1 hval1,
    toWeierstrass_ofFp_eq X2 Y2 ZZ2 ZZZ2 hval2]

end FlatXYZZ

/-! ### 5.2 `Pallas` byte-packing, `packBases`, and chunk invariants -/

/-- A finite on-curve Pallas point `(x, y)` cannot have all 8 limbs equal to `0` since `0² ≠ 0³ + 5`. -/
theorem Affine.or_limbs_ne_zero_of_isOnCurve {p : Affine}
    (hp : p.isOnCurve = true) (hf : p.isInf = false) :
    ((p.x.val.l0 ||| p.x.val.l1 ||| p.x.val.l2 ||| p.x.val.l3 |||
      p.y.val.l0 ||| p.y.val.l1 ||| p.y.val.l2 ||| p.y.val.l3) != 0) = true := by
  rw [bne_iff_ne]
  intro h0
  have h1 : ∀ a b : UInt64, (a ||| b) = 0 → a = 0 ∧ b = 0 := fun a b h => by
    have hn : (a ||| b).toNat = 0 := by rw [h]; rfl
    rw [UInt64.toNat_or] at hn
    have hb := Nat.or_eq_zero_iff.mp hn
    exact ⟨UInt64.toNat_inj.mp hb.1, UInt64.toNat_inj.mp hb.2⟩
  have ⟨h06, hy3⟩ := h1 _ _ h0
  have ⟨h05, hy2⟩ := h1 _ _ h06
  have ⟨h04, hy1⟩ := h1 _ _ h05
  have ⟨h03, hy0⟩ := h1 _ _ h04
  have ⟨h02, hx3⟩ := h1 _ _ h03
  have ⟨h01, hx2⟩ := h1 _ _ h02
  have ⟨hx0, hx1⟩ := h1 _ _ h01
  have hx : p.x = 0 := PallasFp.ext (by
    change p.x.val = ⟨0, 0, 0, 0⟩
    cases hv : p.x.val; rw [hv] at hx0 hx1 hx2 hx3; dsimp at hx0 hx1 hx2 hx3; subst_vars; rfl)
  have hy : p.y = 0 := PallasFp.ext (by
    change p.y.val = ⟨0, 0, 0, 0⟩
    cases hv : p.y.val; rw [hv] at hy0 hy1 hy2 hy3; dsimp at hy0 hy1 hy2 hy3; subst_vars; rfl)
  have heq := ((Affine.isOnCurve_iff p).mp hp).2 hf
  rw [hx, hy] at heq
  simp only [mul_zero, zero_add] at heq
  exact Pallas.b_ne_zero heq.symm

/-- Predicate asserting that `ba` encodes Pallas affine point `p` at byte offset `off` (64 bytes,
all zeros for infinity, little-endian Montgomery `(p.x.val, p.y.val)` for finite points). -/
def BaseEncodedAt (ba : ByteArray) (off : Nat) (p : Affine) : Prop :=
  if p.isInf then
    ByteArrayHasLimbs4LE ba off Limbs4.zero ∧ ByteArrayHasLimbs4LE ba (off + 32) Limbs4.zero
  else
    ByteArrayHasLimbs4LE ba off p.x.val ∧ ByteArrayHasLimbs4LE ba (off + 32) p.y.val

/-- Predicate asserting that `baseBytes` faithfully encodes `bases[lo..hi)` (`(hi - lo) * 64` bytes). -/
def BaseBytesMatch (bases : Array Affine) (lo hi : Nat) (baseBytes : ByteArray) : Prop :=
  baseBytes.size = (hi - lo) * 64 ∧
  ∀ i, i < hi - lo → BaseEncodedAt baseBytes (i * 64) bases[lo + i]!

/-- Predicate asserting that `scalarBytes` faithfully encodes `scalars[lo..hi)` (`(hi - lo) * 32` bytes). -/
def ScalarBytesMatch (scalars : Array VestaFp) (lo hi : Nat) (scalarBytes : ByteArray) : Prop :=
  scalarBytes.size = (hi - lo) * 32 ∧
  ∀ i, i < hi - lo → ByteArrayHasLimbs4LE scalarBytes (i * 32) scalars[lo + i]!.toLimbs4

/-- Predicate asserting that `ch : PackedChunk` faithfully encodes `(bases[lo..hi), scalars[lo..hi))`. -/
def PackedChunkMatches (bases : Array Affine) (scalars : Array VestaFp) (lo hi : Nat)
    (ch : PackedChunk) : Prop :=
  ch.len = hi - lo ∧
  BaseBytesMatch bases lo hi ch.baseBytes ∧
  ScalarBytesMatch scalars lo hi ch.scalarBytes

/-- Predicate asserting that `ch : ScalarChunk` faithfully encodes `scalars[lo..hi)` starting at `lo`. -/
def ScalarChunkMatches (scalars : Array VestaFp) (lo hi : Nat) (ch : ScalarChunk) : Prop :=
  ch.baseStart = lo ∧ ch.len = hi - lo ∧ ScalarBytesMatch scalars lo hi ch.scalarBytes

private theorem baseEncodedAt_pushLimbs4LE_old {ba : ByteArray} {off : Nat} {p : Affine}
    (h : BaseEncodedAt ba off p) (v : Limbs4) :
    BaseEncodedAt (pushLimbs4LE ba v) off p := by
  unfold BaseEncodedAt at h ⊢
  cases hp : p.isInf <;> simp only [hp, ↓reduceIte, Bool.false_eq_true] at h ⊢
  · exact ⟨byteArrayHasLimbs4LE_pushLimbs4LE_old h.1 v,
      byteArrayHasLimbs4LE_pushLimbs4LE_old h.2 v⟩
  · exact ⟨byteArrayHasLimbs4LE_pushLimbs4LE_old h.1 v,
      byteArrayHasLimbs4LE_pushLimbs4LE_old h.2 v⟩

private theorem baseEncodedAt_push_pair (ba : ByteArray) (p : Affine) :
    BaseEncodedAt
      (if p.isInf then pushLimbs4LE (pushLimbs4LE ba Limbs4.zero) Limbs4.zero
       else pushLimbs4LE (pushLimbs4LE ba p.x.val) p.y.val)
      ba.size p := by
  unfold BaseEncodedAt
  cases hinf : p.isInf
  · simp only [Bool.false_eq_true, ↓reduceIte]
    refine ⟨byteArrayHasLimbs4LE_pushLimbs4LE_old (byteArrayHasLimbs4LE_pushLimbs4LE_self ba p.x.val) p.y.val, ?_⟩
    simpa [pushLimbs4LE_size] using byteArrayHasLimbs4LE_pushLimbs4LE_self (pushLimbs4LE ba p.x.val) p.y.val
  · simp only [↓reduceIte]
    refine ⟨byteArrayHasLimbs4LE_pushLimbs4LE_old (byteArrayHasLimbs4LE_pushLimbs4LE_self ba Limbs4.zero) Limbs4.zero, ?_⟩
    simpa [pushLimbs4LE_size] using byteArrayHasLimbs4LE_pushLimbs4LE_self (pushLimbs4LE ba Limbs4.zero) Limbs4.zero

theorem packChunk_spec (bases : Array Affine) (scalars : Array VestaFp) (lo hi : Nat) :
    PackedChunkMatches bases scalars lo hi (packChunk bases scalars lo hi) := by
  unfold packChunk
  let step : Nat → ByteArray × ByteArray → ByteArray × ByteArray := fun idx st =>
    let p := bases[idx]!
    let bBa :=
      if p.isInf then pushLimbs4LE (pushLimbs4LE st.1 Limbs4.zero) Limbs4.zero
      else pushLimbs4LE (pushLimbs4LE st.1 p.x.val) p.y.val
    let sBa := pushLimbs4LE st.2 scalars[idx]!.toLimbs4
    (bBa, sBa)
  have hloop :
      (Id.run do
        let len := hi - lo
        let mut bBa := ByteArray.emptyWithCapacity (len * 64)
        let mut sBa := ByteArray.emptyWithCapacity (len * 32)
        for idx in [lo:hi] do
          let p := bases[idx]!
          if p.isInf then
            bBa := pushLimbs4LE (pushLimbs4LE bBa Limbs4.zero) Limbs4.zero
          else
            bBa := pushLimbs4LE (pushLimbs4LE bBa p.x.val) p.y.val
          sBa := pushLimbs4LE sBa scalars[idx]!.toLimbs4
        return (⟨bBa, sBa, len⟩ : PackedChunk)) =
      let r := (List.range' lo (hi - lo)).foldl (fun st idx => step idx st)
        (ByteArray.emptyWithCapacity ((hi - lo) * 64), ByteArray.emptyWithCapacity ((hi - lo) * 32))
      ⟨r.1, r.2, hi - lo⟩ := by
    dsimp only
    rw [← forIn_range_lo_hi_yield]
    refine congrArg (fun p : ByteArray × ByteArray => (⟨p.1, p.2, hi - lo⟩ : PackedChunk)) ?_
    change forIn (m := Id) [lo:hi] _ _ = _
    congr 1; funext idx st; dsimp only [step]; split_ifs <;> rfl
  rw [hloop]
  have hinv := foldl_range'_inv lo (hi - lo)
    (ByteArray.emptyWithCapacity ((hi - lo) * 64), ByteArray.emptyWithCapacity ((hi - lo) * 32))
    step
    (fun k st =>
      st.1.size = k * 64 ∧
      (∀ i, i < k → BaseEncodedAt st.1 (i * 64) bases[lo + i]!) ∧
      st.2.size = k * 32 ∧
      (∀ i, i < k → ByteArrayHasLimbs4LE st.2 (i * 32) scalars[lo + i]!.toLimbs4))
    ⟨rfl, fun i hi => by omega,
     rfl, fun i hi => by omega⟩
    (by
      intro k st _ ⟨hbsz, hbget, hssz, hsget⟩
      dsimp only [step]
      refine ⟨?_, ?_, ?_, ?_⟩
      · split_ifs <;> simp only [pushLimbs4LE_size, hbsz] <;> omega
      · intro i hi'
        by_cases hlt : i < k
        · split_ifs
          · exact baseEncodedAt_pushLimbs4LE_old (baseEncodedAt_pushLimbs4LE_old (hbget i hlt) _) _
          · exact baseEncodedAt_pushLimbs4LE_old (baseEncodedAt_pushLimbs4LE_old (hbget i hlt) _) _
        · have hik : i = k := by omega
          subst i
          simpa [hbsz] using baseEncodedAt_push_pair st.1 bases[lo + k]!
      · rw [pushLimbs4LE_size, hssz]; omega
      · intro i hi'
        by_cases hlt : i < k
        · exact byteArrayHasLimbs4LE_pushLimbs4LE_old (hsget i hlt) _
        · have hik : i = k := by omega
          subst i
          simpa [hssz] using byteArrayHasLimbs4LE_pushLimbs4LE_self st.2 scalars[lo + k]!.toLimbs4)
  obtain ⟨hbsz, hbget, hssz, hsget⟩ := hinv
  exact ⟨rfl, ⟨hbsz, hbget⟩, ⟨hssz, hsget⟩⟩

/-- `packBases` faithfully packs all `bases` into `64 * bases.size` bytes. -/
theorem packBases_spec (bases : Array Affine) :
    BaseBytesMatch bases 0 bases.size (packBases bases) := by
  unfold packBases
  let step : Affine → ByteArray → ByteArray := fun p bBa =>
    if p.isInf then pushLimbs4LE (pushLimbs4LE bBa Limbs4.zero) Limbs4.zero
    else pushLimbs4LE (pushLimbs4LE bBa p.x.val) p.y.val
  have hloop :
      (Id.run do
        let n := bases.size
        let mut bBa := ByteArray.emptyWithCapacity (n * 64)
        for p in bases do
          if p.isInf then
            bBa := pushLimbs4LE (pushLimbs4LE bBa Limbs4.zero) Limbs4.zero
          else
            bBa := pushLimbs4LE (pushLimbs4LE bBa p.x.val) p.y.val
        return bBa) =
      (List.range bases.size).foldl (fun bBa i => step bases[i]! bBa)
        (ByteArray.emptyWithCapacity (bases.size * 64)) := by
    have h1 :
        (Id.run do
          let n := bases.size
          let mut bBa := ByteArray.emptyWithCapacity (n * 64)
          for p in bases do
            if p.isInf then
              bBa := pushLimbs4LE (pushLimbs4LE bBa Limbs4.zero) Limbs4.zero
            else
              bBa := pushLimbs4LE (pushLimbs4LE bBa p.x.val) p.y.val
          return bBa) =
        bases.toList.foldl (fun bBa p => step p bBa)
          (ByteArray.emptyWithCapacity (bases.size * 64)) := by
      rw [← forIn_array_yield]
      change forIn (m := Id) bases _ _ = _
      congr 1; funext p bBa; dsimp only [step]; split_ifs <;> rfl
    rw [h1]
    have hlist : bases.toList = (List.range bases.size).map (fun i => bases[i]!) := by
      apply List.ext_getElem
      · simp
      · intro i h1 h2
        simp only [List.getElem_map, List.getElem_range]
        rw [getElem!_pos bases i (by simpa using h1)]
        rfl
    rw [hlist, List.foldl_map]
  rw [hloop]
  have hinv := foldl_range_inv bases.size (ByteArray.emptyWithCapacity (bases.size * 64))
    (fun i bBa => step bases[i]! bBa)
    (fun k bBa =>
      bBa.size = k * 64 ∧ ∀ i, i < k → BaseEncodedAt bBa (i * 64) bases[i]!)
    ⟨rfl, fun i hi => by omega⟩
    (by
      intro k bBa _ ⟨hsz, hget⟩
      dsimp only [step]
      refine ⟨?_, ?_⟩
      · split_ifs <;> simp only [pushLimbs4LE_size, hsz] <;> omega
      · intro i hi
        by_cases hlt : i < k
        · split_ifs
          · exact baseEncodedAt_pushLimbs4LE_old (baseEncodedAt_pushLimbs4LE_old (hget i hlt) _) _
          · exact baseEncodedAt_pushLimbs4LE_old (baseEncodedAt_pushLimbs4LE_old (hget i hlt) _) _
        · have hik : i = k := by omega
          subst i
          simpa [hsz] using baseEncodedAt_push_pair bBa bases[k]!)
  simpa [BaseBytesMatch] using hinv

theorem packBases_size (bases : Array Affine) : (packBases bases).size = bases.size * 64 := by
  simpa using (packBases_spec bases).1

theorem packScalarsChunk_spec (scalars : Array VestaFp) (lo hi : Nat) :
    ScalarChunkMatches scalars lo hi (packScalarsChunk scalars lo hi) := by
  unfold packScalarsChunk
  let step : Nat → ByteArray → ByteArray := fun idx sBa =>
    pushLimbs4LE sBa scalars[idx]!.toLimbs4
  have hloop :
      (Id.run do
        let len := hi - lo
        let mut sBa := ByteArray.emptyWithCapacity (len * 32)
        for idx in [lo:hi] do
          sBa := pushLimbs4LE sBa scalars[idx]!.toLimbs4
        return (⟨sBa, lo, len⟩ : ScalarChunk)) =
      ⟨(List.range' lo (hi - lo)).foldl (fun sBa idx => step idx sBa)
        (ByteArray.emptyWithCapacity ((hi - lo) * 32)), lo, hi - lo⟩ := by
    rw [← forIn_range_lo_hi_yield]
    rfl
  rw [hloop]
  have hinv := foldl_range'_inv lo (hi - lo) (ByteArray.emptyWithCapacity ((hi - lo) * 32)) step
    (fun k sBa =>
      sBa.size = k * 32 ∧ ∀ i, i < k → ByteArrayHasLimbs4LE sBa (i * 32) scalars[lo + i]!.toLimbs4)
    ⟨rfl, fun i hi => by omega⟩
    (by
      intro k sBa _ ⟨hsz, hget⟩
      dsimp only [step]
      refine ⟨by rw [pushLimbs4LE_size, hsz]; omega, ?_⟩
      intro i hi'
      by_cases hlt : i < k
      · exact byteArrayHasLimbs4LE_pushLimbs4LE_old (hget i hlt) _
      · have hik : i = k := by omega
        subst i
        simpa [hsz] using byteArrayHasLimbs4LE_pushLimbs4LE_self sBa scalars[lo + k]!.toLimbs4)
  exact ⟨rfl, rfl, hinv⟩

theorem packChunksPar_spec (bases : Array Affine) (scalars : Array VestaFp)
    (n numChunks : Nat) (hn0 : 0 < n) (hnc : 1 ≤ numChunks) :
    let chunks := packChunksPar bases scalars n numChunks
    ∃ bounds : Nat → Nat,
      bounds 0 = 0 ∧
      bounds chunks.size = n ∧
      ∀ t (ht : t < chunks.size),
        bounds t < bounds (t + 1) ∧ PackedChunkMatches bases scalars (bounds t) (bounds (t + 1)) chunks[t] :=
  packPar_partition_spec (packChunk bases scalars) (PackedChunkMatches bases scalars) n numChunks hnc
    (fun lo hi _ _ => packChunk_spec bases scalars lo hi) hn0

theorem packScalarsPar_spec (scalars : Array VestaFp)
    (n numChunks : Nat) (hn0 : 0 < n) (hnc : 1 ≤ numChunks) :
    let chunks := packScalarsPar scalars n numChunks
    ∃ bounds : Nat → Nat,
      bounds 0 = 0 ∧
      bounds chunks.size = n ∧
      ∀ t (ht : t < chunks.size),
        bounds t < bounds (t + 1) ∧ ScalarChunkMatches scalars (bounds t) (bounds (t + 1)) chunks[t] :=
  packPar_partition_spec (packScalarsChunk scalars) (ScalarChunkMatches scalars) n numChunks hnc
    (fun lo hi _ _ => packScalarsChunk_spec scalars lo hi) hn0

/-! ### 5.3 `Pallas` bucket accumulation, window reduction, and Horner folding -/

private theorem vestaFp_toLimbs4_toNat_lt (s : VestaFp) : s.toLimbs4.toNat < 2 ^ 255 := by
  have h1 : s.toLimbs4.toNat = s.toNat := rfl
  have h2 : s.toNat < Pasta.q := VestaFp.toNat_lt s
  have h3 : Pasta.q < 2 ^ 255 := by decide
  omega

/-- Helper evaluating one signed-digit bucket update for a single point `(p, s)`. -/
private theorem bucket_point_step_spec
    (buckets : Array FlatXYZZ) (c w : Nat) (hc2 : 2 ≤ c) (hc63 : c ≤ 63)
    (hsz : buckets.size = 1 <<< (c - 1))
    (hb_inv : ∀ j (hj : j < 1 <<< (c - 1)), (buckets[j]'(hsz ▸ hj)).Valid)
    (p : Affine) (hp : p.isOnCurve = true) (s : VestaFp) :
    let raw := extractWindow4 s.toLimbs4.l0 s.toLimbs4.l1 s.toLimbs4.l2 s.toLimbs4.l3 c w
    let half : UInt64 := 1 <<< (c - 1).toUInt64
    let full : UInt64 := 1 <<< c.toUInt64
    let carry := carryIntoWindow4 s.toLimbs4.l0 s.toLimbs4.l1 s.toLimbs4.l2 s.toLimbs4.l3 c half w
    let val := raw + carry
    let isNeg : Bool := decide (val > half)
    let mag := if isNeg then full - val else val
    let bkts' : Array FlatXYZZ :=
      if mag != 0 then
        let qx := if p.isInf then Limbs4.zero else p.x.val
        let qy := if p.isInf then Limbs4.zero else p.y.val
        if (qx.l0 ||| qx.l1 ||| qx.l2 ||| qx.l3 ||| qy.l0 ||| qy.l1 ||| qy.l2 ||| qy.l3) != 0 then
          let idx := (mag - 1).toNat
          buckets.modify idx fun cur =>
            cur.addMixed qx.l0 qx.l1 qx.l2 qx.l3 qy.l0 qy.l1 qy.l2 qy.l3 isNeg
        else buckets
      else buckets
    ∃ (hsz' : bkts'.size = 1 <<< (c - 1))
      (hb_inv' : ∀ j (hj : j < 1 <<< (c - 1)), (bkts'[j]'(hsz' ▸ hj)).Valid),
      ∀ j (hj : j < 1 <<< (c - 1)),
        (bkts'[j]'(hsz' ▸ hj)).toWeierstrass (hb_inv' j hj) =
          (buckets[j]'(hsz ▸ hj)).toWeierstrass (hb_inv j hj) +
            if (signedWindowDigit s.toLimbs4 c w).2 = j + 1 then
              if (signedWindowDigit s.toLimbs4 c w).1 then -(p.toWeierstrass hp) else p.toWeierstrass hp
            else 0 := by
  dsimp only
  set sL := s.toLimbs4
  set raw := extractWindow4 sL.l0 sL.l1 sL.l2 sL.l3 c w
  set half : UInt64 := 1 <<< (c - 1).toUInt64
  set full : UInt64 := 1 <<< c.toUInt64
  set carry := carryIntoWindow4 sL.l0 sL.l1 sL.l2 sL.l3 c half w
  set val := raw + carry
  set isNeg : Bool := decide (val > half)
  set mag : UInt64 := if isNeg then full - val else val
  have hdig : signedWindowDigit sL c w = (isNeg, mag.toNat) := by
    unfold signedWindowDigit
    change (if val ≤ half then (false, val.toNat) else (true, (full - val).toNat)) = (isNeg, mag.toNat)
    by_cases hle : val ≤ half
    · have hgt : ¬(val > half) := fun h =>
        not_lt_of_ge (UInt64.le_iff_toNat_le.mp hle) (UInt64.lt_iff_toNat_lt.mp h)
      have hisNeg : isNeg = false := decide_eq_false hgt
      simp only [hle, ↓reduceIte, mag, hisNeg, Bool.false_eq_true]
    · have hgt : val > half := by
        apply UInt64.lt_iff_toNat_lt.mpr
        have hnot : ¬(val.toNat ≤ half.toNat) := fun h => hle (UInt64.le_iff_toNat_le.mpr h)
        omega
      have hisNeg : isNeg = true := decide_eq_true hgt
      simp only [hle, ↓reduceIte, mag, hisNeg]
  have hspec := signedWindowDigit_spec sL c w hc2 hc63
  rw [hdig] at hspec
  dsimp only at hspec
  have hnb : 1 <<< (c - 1) = 2 ^ (c - 1) := by rw [Nat.shiftLeft_eq, Nat.one_mul]
  by_cases hmag0 : mag = 0
  · have hb : (mag != 0) = false := by simp [hmag0]
    simp only [hb, Bool.false_eq_true, ↓reduceIte]
    refine ⟨hsz, hb_inv, ?_⟩
    intro j hj
    rw [hdig]
    have hm0 : mag.toNat = 0 := by rw [hmag0]; rfl
    have hne : mag.toNat ≠ j + 1 := by omega
    simp [hne]
  · have hb : (mag != 0) = true := bne_iff_ne.mpr hmag0
    have hmag_pos : 0 < mag.toNat := by
      by_contra h0
      have h0' : mag.toNat = 0 := by omega
      exact hmag0 (UInt64.toNat_inj.mp h0')
    have hsub1 : (mag - 1).toNat = mag.toNat - 1 := by
      have hle1 : (1 : UInt64) ≤ mag := UInt64.le_iff_toNat_le.mpr hmag_pos
      rw [UInt64.toNat_sub_of_le _ _ hle1]; rfl
    have hidx_lt : (mag - 1).toNat < 1 <<< (c - 1) := by rw [hsub1, hnb]; omega
    cases hpInf : p.isInf
    · -- finite on-curve point
      have hor := Affine.or_limbs_ne_zero_of_isOnCurve hp hpInf
      simp only [hb, Bool.false_eq_true, ↓reduceIte, hor]
      have hsz' : (buckets.modify (mag - 1).toNat fun cur =>
          cur.addMixed p.x.val.l0 p.x.val.l1 p.x.val.l2 p.x.val.l3
            p.y.val.l0 p.y.val.l1 p.y.val.l2 p.y.val.l3 isNeg).size = 1 <<< (c - 1) := by
        rw [Array.size_modify, hsz]
      have hb_inv' : ∀ j (hj : j < 1 <<< (c - 1)),
          ((buckets.modify (mag - 1).toNat fun cur =>
            cur.addMixed p.x.val.l0 p.x.val.l1 p.x.val.l2 p.x.val.l3
              p.y.val.l0 p.y.val.l1 p.y.val.l2 p.y.val.l3 isNeg)[j]'(hsz' ▸ hj)).Valid := by
        intro j hj
        rw [Array.getElem_modify]
        split_ifs
        · exact FlatXYZZ.valid_addMixed (hb_inv j hj) hp hpInf isNeg
        · exact hb_inv j hj
      refine ⟨hsz', hb_inv', ?_⟩
      intro j hj
      rw [hdig]
      dsimp only
      by_cases hjeq : (mag - 1).toNat = j
      · have hmag_eq : mag.toNat = j + 1 := by omega
        have heq_get :
            (buckets.modify (mag - 1).toNat fun cur =>
              cur.addMixed p.x.val.l0 p.x.val.l1 p.x.val.l2 p.x.val.l3
                p.y.val.l0 p.y.val.l1 p.y.val.l2 p.y.val.l3 isNeg)[j]'(hsz' ▸ hj) =
            (buckets[j]'(hsz ▸ hj)).addMixed p.x.val.l0 p.x.val.l1 p.x.val.l2 p.x.val.l3
              p.y.val.l0 p.y.val.l1 p.y.val.l2 p.y.val.l3 isNeg := by
          rw [Array.getElem_modify]; simp [hjeq]
        simp only [heq_get, hmag_eq, ↓reduceIte]
        exact FlatXYZZ.toWeierstrass_addMixed (hb_inv j hj) hp hpInf isNeg
      · have hmag_ne : mag.toNat ≠ j + 1 := by omega
        have heq_get :
            (buckets.modify (mag - 1).toNat fun cur =>
              cur.addMixed p.x.val.l0 p.x.val.l1 p.x.val.l2 p.x.val.l3
                p.y.val.l0 p.y.val.l1 p.y.val.l2 p.y.val.l3 isNeg)[j]'(hsz' ▸ hj) =
            buckets[j]'(hsz ▸ hj) := by
          rw [Array.getElem_modify]; simp [hjeq]
        simp only [heq_get, hmag_ne, ↓reduceIte, add_zero]
    · -- infinity point (encoded as all zeros)
      have hor0 : ((Limbs4.zero.l0 ||| Limbs4.zero.l1 ||| Limbs4.zero.l2 ||| Limbs4.zero.l3 |||
          Limbs4.zero.l0 ||| Limbs4.zero.l1 ||| Limbs4.zero.l2 ||| Limbs4.zero.l3) != 0) = false := by
        decide
      simp only [hb, ↓reduceIte, hor0, Bool.false_eq_true]
      refine ⟨hsz, hb_inv, ?_⟩
      intro j hj
      have hpEq : p = Affine.inf := ((Affine.isOnCurve_iff_onCurve p).mp hp).1 hpInf
      have hp0 : p.toWeierstrass hp = 0 := by subst hpEq; exact Affine.toWeierstrass_inf
      simp [hp0]

/-- Exact bucket accumulation invariant for `accumChunkPallas`. -/
theorem accumChunkPallas_spec
    (buckets : Array FlatXYZZ) (bases : Array Affine) (scalars : Array VestaFp)
    (lo hi c w : Nat) (chunk : PackedChunk)
    (hc2 : 2 ≤ c) (hc63 : c ≤ 63)
    (hlo_hi : lo ≤ hi) (hhi_b : hi ≤ bases.size) (_hhi_s : hi ≤ scalars.size)
    (hUS : (hi - lo) * 64 < USize.size)
    (hb_on : ∀ i (hi' : i < bases.size), bases[i].isOnCurve = true)
    (hch : PackedChunkMatches bases scalars lo hi chunk)
    (hsz : buckets.size = 1 <<< (c - 1))
    (hb_inv : ∀ j (hj : j < 1 <<< (c - 1)), (buckets[j]'(hsz ▸ hj)).Valid) :
    let bitPos := w * c
    let limbIdx := bitPos / 64
    let bitOffNat := bitPos % 64
    let bitOff : UInt64 := bitOffNat.toUInt64
    let spans : Bool := bitOffNat + c > 64
    let hiShift : UInt64 := (64 - bitOffNat).toUInt64
    let mask : UInt64 := (1 <<< c.toUInt64) - 1
    let half : UInt64 := 1 <<< (c - 1).toUInt64
    let full : UInt64 := 1 <<< c.toUInt64
    let bkts' := accumChunkPallas buckets chunk c w limbIdx bitOff spans hiShift mask half full
    ∃ (hsz' : bkts'.size = 1 <<< (c - 1))
      (hb_inv' : ∀ j (hj : j < 1 <<< (c - 1)), (bkts'[j]'(hsz' ▸ hj)).Valid),
      ∀ j (hj : j < 1 <<< (c - 1)),
        (bkts'[j]'(hsz' ▸ hj)).toWeierstrass (hb_inv' j hj) =
          (buckets[j]'(hsz ▸ hj)).toWeierstrass (hb_inv j hj) +
            ∑ i ∈ Finset.Ico lo hi,
              if hi' : i < bases.size then
                if (signedWindowDigit scalars[i]!.toLimbs4 c w).2 = j + 1 then
                  if (signedWindowDigit scalars[i]!.toLimbs4 c w).1 then
                    -(bases[i].toWeierstrass (hb_on i hi'))
                  else bases[i].toWeierstrass (hb_on i hi')
                else 0
              else 0 := by
  dsimp only
  obtain ⟨hlen, ⟨hbsz, hbget⟩, ⟨hssz, hsget⟩⟩ := hch
  set len := hi - lo
  have hBound : chunk.len * 64 ≤ chunk.baseBytes.size ∧
      chunk.len * 32 ≤ chunk.scalarBytes.size ∧ chunk.len * 64 < USize.size := by
    rw [hlen, hbsz, hssz]; exact ⟨Nat.le_refl _, Nat.le_refl _, hUS⟩
  let half : UInt64 := 1 <<< (c - 1).toUInt64
  let full : UInt64 := 1 <<< c.toUInt64
  let step : Nat → Array FlatXYZZ → Array FlatXYZZ := fun i bkts =>
    let s := scalars[lo + i]!
    let p := bases[lo + i]!
    let raw := extractWindow4 s.toLimbs4.l0 s.toLimbs4.l1 s.toLimbs4.l2 s.toLimbs4.l3 c w
    let carry := carryIntoWindow4 s.toLimbs4.l0 s.toLimbs4.l1 s.toLimbs4.l2 s.toLimbs4.l3 c half w
    let val := raw + carry
    let isNeg : Bool := decide (val > half)
    let mag := if isNeg then full - val else val
    if mag != 0 then
      let qx := if p.isInf then Limbs4.zero else p.x.val
      let qy := if p.isInf then Limbs4.zero else p.y.val
      if (qx.l0 ||| qx.l1 ||| qx.l2 ||| qx.l3 ||| qy.l0 ||| qy.l1 ||| qy.l2 ||| qy.l3) != 0 then
        let idx := (mag - 1).toNat
        bkts.modify idx fun cur =>
          cur.addMixed qx.l0 qx.l1 qx.l2 qx.l3 qy.l0 qy.l1 qy.l2 qy.l3 isNeg
      else bkts
    else bkts
  have hloop :
      accumChunkPallas buckets chunk c w (w * c / 64) (w * c % 64).toUInt64
        (decide (w * c % 64 + c > 64)) (64 - w * c % 64).toUInt64
        ((1 <<< c.toUInt64) - 1) half full =
      (List.range len).foldl (fun bkts i => step i bkts) buckets := by
    unfold accumChunkPallas
    rw [dite_eq_left_of_eq_true (eq_true hBound)]
    simp only [Id.run]
    rw [← hlen]
    refine forIn'_range_yield_eq chunk.len buckets _ step ?_
    intro i hiMem bkts
    have hiLt : i < len := hlen ▸ hiMem.2.1
    have hsHas := hsget i hiLt
    have hbHas := hbget i hiLt
    have hsUS : i * 32 + 32 < USize.size := by omega
    have hbUS : i * 64 + 64 < USize.size := by omega
    have hsOff : (USize.ofNat (i * 32)).toNat = i * 32 := USize.toNat_ofNat_of_lt (by omega)
    have hsOff8 : (USize.ofNat (i * 32) + 8).toNat = i * 32 + 8 := usize_ofNat_add_toNat (i * 32) 8 (by omega)
    have hsOff16 : (USize.ofNat (i * 32) + 16).toNat = i * 32 + 16 := usize_ofNat_add_toNat (i * 32) 16 (by omega)
    have hsOff24 : (USize.ofNat (i * 32) + 24).toNat = i * 32 + 24 := usize_ofNat_add_toNat (i * 32) 24 (by omega)
    have hs0 : ugetU64LE chunk.scalarBytes (USize.ofNat (i * 32)) (by omega) (by omega) =
        scalars[lo + i]!.toLimbs4.l0 := ugetU64LE_eq_of_has _ _ (by rw [hsOff]; exact hsHas.1)
    have hs1 : ugetU64LE chunk.scalarBytes (USize.ofNat (i * 32) + 8) (by omega) (by omega) =
        scalars[lo + i]!.toLimbs4.l1 := ugetU64LE_eq_of_has _ _ (by rw [hsOff8]; exact hsHas.2.1)
    have hs2 : ugetU64LE chunk.scalarBytes (USize.ofNat (i * 32) + 16) (by omega) (by omega) =
        scalars[lo + i]!.toLimbs4.l2 := ugetU64LE_eq_of_has _ _ (by rw [hsOff16]; exact hsHas.2.2.1)
    have hs3 : ugetU64LE chunk.scalarBytes (USize.ofNat (i * 32) + 24) (by omega) (by omega) =
        scalars[lo + i]!.toLimbs4.l3 := ugetU64LE_eq_of_has _ _ (by rw [hsOff24]; exact hsHas.2.2.2)
    have hraw := extractWindowPre_eq_extractWindow4
      scalars[lo + i]!.toLimbs4.l0 scalars[lo + i]!.toLimbs4.l1
      scalars[lo + i]!.toLimbs4.l2 scalars[lo + i]!.toLimbs4.l3 c w (by omega) hc63
    have hbOff : (USize.ofNat (i * 64)).toNat = i * 64 := USize.toNat_ofNat_of_lt (by omega)
    have hbOff8 : (USize.ofNat (i * 64) + 8).toNat = i * 64 + 8 := usize_ofNat_add_toNat (i * 64) 8 (by omega)
    have hbOff16 : (USize.ofNat (i * 64) + 16).toNat = i * 64 + 16 := usize_ofNat_add_toNat (i * 64) 16 (by omega)
    have hbOff24 : (USize.ofNat (i * 64) + 24).toNat = i * 64 + 24 := usize_ofNat_add_toNat (i * 64) 24 (by omega)
    have hbOff32 : (USize.ofNat (i * 64) + 32).toNat = i * 64 + 32 := usize_ofNat_add_toNat (i * 64) 32 (by omega)
    have hbOff40 : (USize.ofNat (i * 64) + 40).toNat = i * 64 + 40 := usize_ofNat_add_toNat (i * 64) 40 (by omega)
    have hbOff48 : (USize.ofNat (i * 64) + 48).toNat = i * 64 + 48 := usize_ofNat_add_toNat (i * 64) 48 (by omega)
    have hbOff56 : (USize.ofNat (i * 64) + 56).toNat = i * 64 + 56 := usize_ofNat_add_toNat (i * 64) 56 (by omega)
    set qx := if bases[lo + i]!.isInf then Limbs4.zero else bases[lo + i]!.x.val
    set qy := if bases[lo + i]!.isInf then Limbs4.zero else bases[lo + i]!.y.val
    have hqxHas : ByteArrayHasLimbs4LE chunk.baseBytes (i * 64) qx := by
      unfold BaseEncodedAt at hbHas; dsimp only [qx]; split_ifs at hbHas ⊢ <;> exact hbHas.1
    have hqyHas : ByteArrayHasLimbs4LE chunk.baseBytes (i * 64 + 32) qy := by
      unfold BaseEncodedAt at hbHas; dsimp only [qy]; split_ifs at hbHas ⊢ <;> exact hbHas.2
    have hbx0 : ugetU64LE chunk.baseBytes (USize.ofNat (i * 64)) (by omega) (by omega) = qx.l0 :=
      ugetU64LE_eq_of_has _ _ (by rw [hbOff]; exact hqxHas.1)
    have hbx1 : ugetU64LE chunk.baseBytes (USize.ofNat (i * 64) + 8) (by omega) (by omega) = qx.l1 :=
      ugetU64LE_eq_of_has _ _ (by rw [hbOff8]; exact hqxHas.2.1)
    have hbx2 : ugetU64LE chunk.baseBytes (USize.ofNat (i * 64) + 16) (by omega) (by omega) = qx.l2 :=
      ugetU64LE_eq_of_has _ _ (by rw [hbOff16]; exact hqxHas.2.2.1)
    have hbx3 : ugetU64LE chunk.baseBytes (USize.ofNat (i * 64) + 24) (by omega) (by omega) = qx.l3 :=
      ugetU64LE_eq_of_has _ _ (by rw [hbOff24]; exact hqxHas.2.2.2)
    have hby0 : ugetU64LE chunk.baseBytes (USize.ofNat (i * 64) + 32) (by omega) (by omega) = qy.l0 :=
      ugetU64LE_eq_of_has _ _ (by rw [hbOff32]; exact hqyHas.1)
    have hby1 : ugetU64LE chunk.baseBytes (USize.ofNat (i * 64) + 40) (by omega) (by omega) = qy.l1 :=
      ugetU64LE_eq_of_has _ _ (by rw [hbOff40, show i * 64 + 40 = i * 64 + 32 + 8 by omega]; exact hqyHas.2.1)
    have hby2 : ugetU64LE chunk.baseBytes (USize.ofNat (i * 64) + 48) (by omega) (by omega) = qy.l2 :=
      ugetU64LE_eq_of_has _ _ (by rw [hbOff48, show i * 64 + 48 = i * 64 + 32 + 16 by omega]; exact hqyHas.2.2.1)
    have hby3 : ugetU64LE chunk.baseBytes (USize.ofNat (i * 64) + 56) (by omega) (by omega) = qy.l3 :=
      ugetU64LE_eq_of_has _ _ (by rw [hbOff56, show i * 64 + 56 = i * 64 + 32 + 24 by omega]; exact hqyHas.2.2.2)
    dsimp only [step]
    simp only [hs0, hs1, hs2, hs3, hraw, hbx0, hbx1, hbx2, hbx3, hby0, hby1, hby2, hby3,
      pure_yield_ite]
    by_cases hgt :
      extractWindow4 scalars[lo + i]!.toLimbs4.l0 scalars[lo + i]!.toLimbs4.l1
        scalars[lo + i]!.toLimbs4.l2 scalars[lo + i]!.toLimbs4.l3 c w +
      carryIntoWindow4 scalars[lo + i]!.toLimbs4.l0 scalars[lo + i]!.toLimbs4.l1
        scalars[lo + i]!.toLimbs4.l2 scalars[lo + i]!.toLimbs4.l3 c half w > half <;>
      (simp only [hgt, ↓reduceIte, decide_true, decide_false, Bool.false_eq_true]; rfl)
  rw [hloop]
  have hinv := foldl_range_inv len buckets step
    (fun k bkts =>
      ∃ (hszk : bkts.size = 1 <<< (c - 1))
        (hinvk : ∀ j (hj : j < 1 <<< (c - 1)), (bkts[j]'(hszk ▸ hj)).Valid),
        ∀ j (hj : j < 1 <<< (c - 1)),
          (bkts[j]'(hszk ▸ hj)).toWeierstrass (hinvk j hj) =
            (buckets[j]'(hsz ▸ hj)).toWeierstrass (hb_inv j hj) +
              ∑ i ∈ Finset.Ico lo (lo + k),
                if hi' : i < bases.size then
                  if (signedWindowDigit scalars[i]!.toLimbs4 c w).2 = j + 1 then
                    if (signedWindowDigit scalars[i]!.toLimbs4 c w).1 then
                      -(bases[i].toWeierstrass (hb_on i hi'))
                    else bases[i].toWeierstrass (hb_on i hi')
                  else 0
                else 0)
    ⟨hsz, hb_inv, fun j hj => by simp⟩
    (by
      intro k bkts hk ⟨hszk, hinvk, hvalk⟩
      have hidx_b : lo + k < bases.size := by omega
      have hp_eq : bases[lo + k]! = bases[lo + k] := getElem!_pos bases (lo + k) hidx_b
      have hp_on : bases[lo + k]!.isOnCurve = true := by rw [hp_eq]; exact hb_on (lo + k) hidx_b
      obtain ⟨hsz', hinv', hval'⟩ := bucket_point_step_spec bkts c w hc2 hc63 hszk hinvk
        bases[lo + k]! hp_on scalars[lo + k]!
      refine ⟨hsz', hinv', ?_⟩
      intro j hj
      rw [hval' j hj, hvalk j hj, add_assoc]
      congr 1
      have hIco : Finset.Ico lo (lo + (k + 1)) = insert (lo + k) (Finset.Ico lo (lo + k)) := by
        ext x; simp only [Finset.mem_Ico, Finset.mem_insert]; omega
      have hnotmem : lo + k ∉ Finset.Ico lo (lo + k) := by simp
      rw [hIco, Finset.sum_insert hnotmem, add_comm]
      congr 1
      simp only [hidx_b, ↓reduceDIte]
      have hpw : bases[lo + k]!.toWeierstrass hp_on = bases[lo + k].toWeierstrass (hb_on (lo + k) hidx_b) := by
        congr 1
      simp only [hpw])
  obtain ⟨hsz', hinv', hval'⟩ := hinv
  have hlo_len : lo + len = hi := by omega
  rw [hlo_len] at hval'
  exact ⟨hsz', hinv', hval'⟩

/-- Exact bucket accumulation invariant for `accumPrepackedChunkPallas`. -/
theorem accumPrepackedChunkPallas_spec
    (buckets : Array FlatXYZZ) (baseBytes : ByteArray)
    (bases : Array Affine) (scalars : Array VestaFp)
    (lo hi c w : Nat) (chunk : ScalarChunk)
    (hc2 : 2 ≤ c) (hc63 : c ≤ 63)
    (hlo_hi : lo ≤ hi) (hhi_b : hi ≤ bases.size) (_hhi_s : hi ≤ scalars.size)
    (hUS : hi * 64 < USize.size)
    (hb_on : ∀ i (hi' : i < bases.size), bases[i].isOnCurve = true)
    (hbase : BaseBytesMatch bases 0 bases.size baseBytes)
    (hch : ScalarChunkMatches scalars lo hi chunk)
    (hsz : buckets.size = 1 <<< (c - 1))
    (hb_inv : ∀ j (hj : j < 1 <<< (c - 1)), (buckets[j]'(hsz ▸ hj)).Valid) :
    let bitPos := w * c
    let limbIdx := bitPos / 64
    let bitOffNat := bitPos % 64
    let bitOff : UInt64 := bitOffNat.toUInt64
    let spans : Bool := bitOffNat + c > 64
    let hiShift : UInt64 := (64 - bitOffNat).toUInt64
    let mask : UInt64 := (1 <<< c.toUInt64) - 1
    let half : UInt64 := 1 <<< (c - 1).toUInt64
    let full : UInt64 := 1 <<< c.toUInt64
    let bkts' := accumPrepackedChunkPallas buckets baseBytes chunk c w limbIdx bitOff spans hiShift mask half full
    ∃ (hsz' : bkts'.size = 1 <<< (c - 1))
      (hb_inv' : ∀ j (hj : j < 1 <<< (c - 1)), (bkts'[j]'(hsz' ▸ hj)).Valid),
      ∀ j (hj : j < 1 <<< (c - 1)),
        (bkts'[j]'(hsz' ▸ hj)).toWeierstrass (hb_inv' j hj) =
          (buckets[j]'(hsz ▸ hj)).toWeierstrass (hb_inv j hj) +
            ∑ i ∈ Finset.Ico lo hi,
              if hi' : i < bases.size then
                if (signedWindowDigit scalars[i]!.toLimbs4 c w).2 = j + 1 then
                  if (signedWindowDigit scalars[i]!.toLimbs4 c w).1 then
                    -(bases[i].toWeierstrass (hb_on i hi'))
                  else bases[i].toWeierstrass (hb_on i hi')
                else 0
              else 0 := by
  dsimp only
  obtain ⟨hbsz, hbget⟩ := hbase
  obtain ⟨hstart, hlen, ⟨hssz, hsget⟩⟩ := hch
  set len := hi - lo
  have hBound : (chunk.baseStart + chunk.len) * 64 ≤ baseBytes.size ∧
      chunk.len * 32 ≤ chunk.scalarBytes.size ∧ (chunk.baseStart + chunk.len) * 64 < USize.size := by
    rw [hstart, hlen, hbsz, hssz, show lo + (hi - lo) = hi by omega]
    exact ⟨Nat.mul_le_mul_right 64 hhi_b, Nat.le_refl _, hUS⟩
  let half : UInt64 := 1 <<< (c - 1).toUInt64
  let full : UInt64 := 1 <<< c.toUInt64
  let step : Nat → Array FlatXYZZ → Array FlatXYZZ := fun i bkts =>
    let s := scalars[lo + i]!
    let p := bases[lo + i]!
    let raw := extractWindow4 s.toLimbs4.l0 s.toLimbs4.l1 s.toLimbs4.l2 s.toLimbs4.l3 c w
    let carry := carryIntoWindow4 s.toLimbs4.l0 s.toLimbs4.l1 s.toLimbs4.l2 s.toLimbs4.l3 c half w
    let val := raw + carry
    let isNeg : Bool := decide (val > half)
    let mag := if isNeg then full - val else val
    if mag != 0 then
      let qx := if p.isInf then Limbs4.zero else p.x.val
      let qy := if p.isInf then Limbs4.zero else p.y.val
      if (qx.l0 ||| qx.l1 ||| qx.l2 ||| qx.l3 ||| qy.l0 ||| qy.l1 ||| qy.l2 ||| qy.l3) != 0 then
        let idx := (mag - 1).toNat
        bkts.modify idx fun cur =>
          cur.addMixed qx.l0 qx.l1 qx.l2 qx.l3 qy.l0 qy.l1 qy.l2 qy.l3 isNeg
      else bkts
    else bkts
  have hloop :
      accumPrepackedChunkPallas buckets baseBytes chunk c w (w * c / 64) (w * c % 64).toUInt64
        (decide (w * c % 64 + c > 64)) (64 - w * c % 64).toUInt64
        ((1 <<< c.toUInt64) - 1) half full =
      (List.range len).foldl (fun bkts i => step i bkts) buckets := by
    unfold accumPrepackedChunkPallas
    rw [dite_eq_left_of_eq_true (eq_true hBound)]
    simp only [Id.run]
    rw [← hlen]
    refine forIn'_range_yield_eq chunk.len buckets _ step ?_
    intro i hiMem bkts
    have hiLt : i < len := hlen ▸ hiMem.2.1
    have hsHas := hsget i hiLt
    have hbHas : BaseEncodedAt baseBytes ((lo + i) * 64) bases[lo + i]! := by
      simpa using hbget (lo + i) (by omega)
    have hlo_i_eq : chunk.baseStart + i = lo + i := by rw [hstart]
    have hsUS : i * 32 + 32 < USize.size := by omega
    have hbUS : (chunk.baseStart + i) * 64 + 64 < USize.size := by rw [hlo_i_eq]; omega
    have hsOff : (USize.ofNat (i * 32)).toNat = i * 32 := USize.toNat_ofNat_of_lt (by omega)
    have hsOff8 : (USize.ofNat (i * 32) + 8).toNat = i * 32 + 8 := usize_ofNat_add_toNat (i * 32) 8 (by omega)
    have hsOff16 : (USize.ofNat (i * 32) + 16).toNat = i * 32 + 16 := usize_ofNat_add_toNat (i * 32) 16 (by omega)
    have hsOff24 : (USize.ofNat (i * 32) + 24).toNat = i * 32 + 24 := usize_ofNat_add_toNat (i * 32) 24 (by omega)
    have hs0 : ugetU64LE chunk.scalarBytes (USize.ofNat (i * 32)) (by omega) (by omega) =
        scalars[lo + i]!.toLimbs4.l0 := ugetU64LE_eq_of_has _ _ (by rw [hsOff]; exact hsHas.1)
    have hs1 : ugetU64LE chunk.scalarBytes (USize.ofNat (i * 32) + 8) (by omega) (by omega) =
        scalars[lo + i]!.toLimbs4.l1 := ugetU64LE_eq_of_has _ _ (by rw [hsOff8]; exact hsHas.2.1)
    have hs2 : ugetU64LE chunk.scalarBytes (USize.ofNat (i * 32) + 16) (by omega) (by omega) =
        scalars[lo + i]!.toLimbs4.l2 := ugetU64LE_eq_of_has _ _ (by rw [hsOff16]; exact hsHas.2.2.1)
    have hs3 : ugetU64LE chunk.scalarBytes (USize.ofNat (i * 32) + 24) (by omega) (by omega) =
        scalars[lo + i]!.toLimbs4.l3 := ugetU64LE_eq_of_has _ _ (by rw [hsOff24]; exact hsHas.2.2.2)
    have hraw := extractWindowPre_eq_extractWindow4
      scalars[lo + i]!.toLimbs4.l0 scalars[lo + i]!.toLimbs4.l1
      scalars[lo + i]!.toLimbs4.l2 scalars[lo + i]!.toLimbs4.l3 c w (by omega) hc63
    have hbOff : (USize.ofNat ((chunk.baseStart + i) * 64)).toNat = (lo + i) * 64 := by
      rw [hlo_i_eq]; exact USize.toNat_ofNat_of_lt (by omega)
    have hbOff8 : (USize.ofNat ((chunk.baseStart + i) * 64) + 8).toNat = (lo + i) * 64 + 8 := by
      rw [hlo_i_eq]; exact usize_ofNat_add_toNat ((lo + i) * 64) 8 (by omega)
    have hbOff16 : (USize.ofNat ((chunk.baseStart + i) * 64) + 16).toNat = (lo + i) * 64 + 16 := by
      rw [hlo_i_eq]; exact usize_ofNat_add_toNat ((lo + i) * 64) 16 (by omega)
    have hbOff24 : (USize.ofNat ((chunk.baseStart + i) * 64) + 24).toNat = (lo + i) * 64 + 24 := by
      rw [hlo_i_eq]; exact usize_ofNat_add_toNat ((lo + i) * 64) 24 (by omega)
    have hbOff32 : (USize.ofNat ((chunk.baseStart + i) * 64) + 32).toNat = (lo + i) * 64 + 32 := by
      rw [hlo_i_eq]; exact usize_ofNat_add_toNat ((lo + i) * 64) 32 (by omega)
    have hbOff40 : (USize.ofNat ((chunk.baseStart + i) * 64) + 40).toNat = (lo + i) * 64 + 40 := by
      rw [hlo_i_eq]; exact usize_ofNat_add_toNat ((lo + i) * 64) 40 (by omega)
    have hbOff48 : (USize.ofNat ((chunk.baseStart + i) * 64) + 48).toNat = (lo + i) * 64 + 48 := by
      rw [hlo_i_eq]; exact usize_ofNat_add_toNat ((lo + i) * 64) 48 (by omega)
    have hbOff56 : (USize.ofNat ((chunk.baseStart + i) * 64) + 56).toNat = (lo + i) * 64 + 56 := by
      rw [hlo_i_eq]; exact usize_ofNat_add_toNat ((lo + i) * 64) 56 (by omega)
    set qx := if bases[lo + i]!.isInf then Limbs4.zero else bases[lo + i]!.x.val
    set qy := if bases[lo + i]!.isInf then Limbs4.zero else bases[lo + i]!.y.val
    have hqxHas : ByteArrayHasLimbs4LE baseBytes ((lo + i) * 64) qx := by
      unfold BaseEncodedAt at hbHas; dsimp only [qx]; split_ifs at hbHas ⊢ <;> exact hbHas.1
    have hqyHas : ByteArrayHasLimbs4LE baseBytes ((lo + i) * 64 + 32) qy := by
      unfold BaseEncodedAt at hbHas; dsimp only [qy]; split_ifs at hbHas ⊢ <;> exact hbHas.2
    have hbx0 : ugetU64LE baseBytes (USize.ofNat ((chunk.baseStart + i) * 64)) (by omega) (by omega) = qx.l0 :=
      ugetU64LE_eq_of_has _ _ (by rw [hbOff]; exact hqxHas.1)
    have hbx1 : ugetU64LE baseBytes (USize.ofNat ((chunk.baseStart + i) * 64) + 8) (by omega) (by omega) = qx.l1 :=
      ugetU64LE_eq_of_has _ _ (by rw [hbOff8]; exact hqxHas.2.1)
    have hbx2 : ugetU64LE baseBytes (USize.ofNat ((chunk.baseStart + i) * 64) + 16) (by omega) (by omega) = qx.l2 :=
      ugetU64LE_eq_of_has _ _ (by rw [hbOff16]; exact hqxHas.2.2.1)
    have hbx3 : ugetU64LE baseBytes (USize.ofNat ((chunk.baseStart + i) * 64) + 24) (by omega) (by omega) = qx.l3 :=
      ugetU64LE_eq_of_has _ _ (by rw [hbOff24]; exact hqxHas.2.2.2)
    have hby0 : ugetU64LE baseBytes (USize.ofNat ((chunk.baseStart + i) * 64) + 32) (by omega) (by omega) = qy.l0 :=
      ugetU64LE_eq_of_has _ _ (by rw [hbOff32]; exact hqyHas.1)
    have hby1 : ugetU64LE baseBytes (USize.ofNat ((chunk.baseStart + i) * 64) + 40) (by omega) (by omega) = qy.l1 :=
      ugetU64LE_eq_of_has _ _ (by rw [hbOff40, show (lo + i) * 64 + 40 = (lo + i) * 64 + 32 + 8 by omega]; exact hqyHas.2.1)
    have hby2 : ugetU64LE baseBytes (USize.ofNat ((chunk.baseStart + i) * 64) + 48) (by omega) (by omega) = qy.l2 :=
      ugetU64LE_eq_of_has _ _ (by rw [hbOff48, show (lo + i) * 64 + 48 = (lo + i) * 64 + 32 + 16 by omega]; exact hqyHas.2.2.1)
    have hby3 : ugetU64LE baseBytes (USize.ofNat ((chunk.baseStart + i) * 64) + 56) (by omega) (by omega) = qy.l3 :=
      ugetU64LE_eq_of_has _ _ (by rw [hbOff56, show (lo + i) * 64 + 56 = (lo + i) * 64 + 32 + 24 by omega]; exact hqyHas.2.2.2)
    dsimp only [step]
    simp only [hs0, hs1, hs2, hs3, hraw, hbx0, hbx1, hbx2, hbx3, hby0, hby1, hby2, hby3,
      pure_yield_ite]
    by_cases hgt :
      extractWindow4 scalars[lo + i]!.toLimbs4.l0 scalars[lo + i]!.toLimbs4.l1
        scalars[lo + i]!.toLimbs4.l2 scalars[lo + i]!.toLimbs4.l3 c w +
      carryIntoWindow4 scalars[lo + i]!.toLimbs4.l0 scalars[lo + i]!.toLimbs4.l1
        scalars[lo + i]!.toLimbs4.l2 scalars[lo + i]!.toLimbs4.l3 c half w > half <;>
      (simp only [hgt, ↓reduceIte, decide_true, decide_false, Bool.false_eq_true]; rfl)
  rw [hloop]
  have hinv := foldl_range_inv len buckets step
    (fun k bkts =>
      ∃ (hszk : bkts.size = 1 <<< (c - 1))
        (hinvk : ∀ j (hj : j < 1 <<< (c - 1)), (bkts[j]'(hszk ▸ hj)).Valid),
        ∀ j (hj : j < 1 <<< (c - 1)),
          (bkts[j]'(hszk ▸ hj)).toWeierstrass (hinvk j hj) =
            (buckets[j]'(hsz ▸ hj)).toWeierstrass (hb_inv j hj) +
              ∑ i ∈ Finset.Ico lo (lo + k),
                if hi' : i < bases.size then
                  if (signedWindowDigit scalars[i]!.toLimbs4 c w).2 = j + 1 then
                    if (signedWindowDigit scalars[i]!.toLimbs4 c w).1 then
                      -(bases[i].toWeierstrass (hb_on i hi'))
                    else bases[i].toWeierstrass (hb_on i hi')
                  else 0
                else 0)
    ⟨hsz, hb_inv, fun j hj => by simp⟩
    (by
      intro k bkts hk ⟨hszk, hinvk, hvalk⟩
      have hidx_b : lo + k < bases.size := by omega
      have hp_eq : bases[lo + k]! = bases[lo + k] := getElem!_pos bases (lo + k) hidx_b
      have hp_on : bases[lo + k]!.isOnCurve = true := by rw [hp_eq]; exact hb_on (lo + k) hidx_b
      obtain ⟨hsz', hinv', hval'⟩ := bucket_point_step_spec bkts c w hc2 hc63 hszk hinvk
        bases[lo + k]! hp_on scalars[lo + k]!
      refine ⟨hsz', hinv', ?_⟩
      intro j hj
      rw [hval' j hj, hvalk j hj, add_assoc]
      congr 1
      have hIco : Finset.Ico lo (lo + (k + 1)) = insert (lo + k) (Finset.Ico lo (lo + k)) := by
        ext x; simp only [Finset.mem_Ico, Finset.mem_insert]; omega
      have hnotmem : lo + k ∉ Finset.Ico lo (lo + k) := by simp
      rw [hIco, Finset.sum_insert hnotmem, add_comm]
      congr 1
      simp only [hidx_b, ↓reduceDIte]
      have hpw : bases[lo + k]!.toWeierstrass hp_on = bases[lo + k].toWeierstrass (hb_on (lo + k) hidx_b) := by
        congr 1
      simp only [hpw])
  obtain ⟨hsz', hinv', hval'⟩ := hinv
  have hlo_len : lo + len = hi := by omega
  rw [hlo_len] at hval'
  exact ⟨hsz', hinv', hval'⟩

/-- Exact signed-digit window sum for `Pallas.msmWindowChunks`. -/
theorem msmWindowChunks_spec
    (bases : Array Affine) (scalars : Array VestaFp) (chunks : Array PackedChunk)
    (bounds : Nat → Nat) (c w : Nat)
    (hc2 : 2 ≤ c) (hc63 : c ≤ 63)
    (hb_end : bounds chunks.size ≤ bases.size)
    (hs_end : bounds chunks.size ≤ scalars.size)
    (hUS : bounds chunks.size * 64 < USize.size)
    (hb_on : ∀ i (hi : i < bases.size), bases[i].isOnCurve = true)
    (hchunks : ∀ t (ht : t < chunks.size),
      bounds t ≤ bounds (t + 1) ∧ PackedChunkMatches bases scalars (bounds t) (bounds (t + 1)) chunks[t]) :
    ∃ (hon : (msmWindowChunks chunks c w).isOnCurve = true),
      (msmWindowChunks chunks c w).toWeierstrass hon =
        ∑ i ∈ Finset.Ico (bounds 0) (bounds chunks.size),
          if hi : i < bases.size then
            signedDigitInt scalars[i]!.toLimbs4 c w • bases[i].toWeierstrass (hb_on i hi)
          else 0 := by
  have hbounds_mono : ∀ a b, a ≤ b → b ≤ chunks.size → bounds a ≤ bounds b := by
    intro a b hab hb
    induction hab with
    | refl => exact Nat.le_refl _
    | @step m _ ih =>
      exact Nat.le_trans (ih (by omega)) (hchunks m (by omega)).1
  let numBuckets := 1 <<< (c - 1)
  let bitPos := w * c
  let limbIdx := bitPos / 64
  let bitOffNat := bitPos % 64
  let bitOff : UInt64 := bitOffNat.toUInt64
  let spans : Bool := bitOffNat + c > 64
  let hiShift : UInt64 := (64 - bitOffNat).toUInt64
  let mask : UInt64 := (1 <<< c.toUInt64) - 1
  let half : UInt64 := 1 <<< (c - 1).toUInt64
  let full : UInt64 := 1 <<< c.toUInt64
  let _ : Inhabited PackedChunk := ⟨⟨ByteArray.empty, ByteArray.empty, 0⟩⟩
  let accumStep : Nat → Array FlatXYZZ → Array FlatXYZZ := fun t bkts =>
    accumChunkPallas bkts chunks[t]! c w limbIdx bitOff spans hiShift mask half full
  let bktsEnd : Array FlatXYZZ :=
    (List.range chunks.size).foldl (fun bkts t => accumStep t bkts)
      (Array.replicate numBuckets FlatXYZZ.inf)
  have hbkts_loop :
      (Id.run do
        let mut buckets : Array FlatXYZZ := Array.replicate numBuckets FlatXYZZ.inf
        for chunk in chunks do
          buckets := accumChunkPallas buckets chunk c w limbIdx bitOff spans hiShift mask half full
        return buckets) = bktsEnd := by
    have h1 :
        (Id.run do
          let mut buckets : Array FlatXYZZ := Array.replicate numBuckets FlatXYZZ.inf
          for chunk in chunks do
            buckets := accumChunkPallas buckets chunk c w limbIdx bitOff spans hiShift mask half full
          return buckets) =
        chunks.toList.foldl (fun bkts ch =>
          accumChunkPallas bkts ch c w limbIdx bitOff spans hiShift mask half full)
          (Array.replicate numBuckets FlatXYZZ.inf) := by
      rw [← forIn_array_yield]; rfl
    rw [h1]
    have hlist : chunks.toList = (List.range chunks.size).map (fun t => chunks[t]!) := by
      apply List.ext_getElem
      · simp
      · intro i h1 h2
        simp only [List.getElem_map, List.getElem_range]
        rw [getElem!_pos chunks i (by simpa using h1)]; rfl
    rw [hlist, List.foldl_map]
  have hbkts_inv := foldl_range_inv chunks.size (Array.replicate numBuckets FlatXYZZ.inf) accumStep
    (fun k bkts =>
      ∃ (hszk : bkts.size = numBuckets)
        (hinvk : ∀ j (hj : j < numBuckets), (bkts[j]'(hszk ▸ hj)).Valid),
        ∀ j (hj : j < numBuckets),
          (bkts[j]'(hszk ▸ hj)).toWeierstrass (hinvk j hj) =
            ∑ i ∈ Finset.Ico (bounds 0) (bounds k),
              if hi : i < bases.size then
                if (signedWindowDigit scalars[i]!.toLimbs4 c w).2 = j + 1 then
                  if (signedWindowDigit scalars[i]!.toLimbs4 c w).1 then
                    -(bases[i].toWeierstrass (hb_on i hi))
                  else bases[i].toWeierstrass (hb_on i hi)
                else 0
              else 0)
    ⟨by simp, fun j hj => by simpa using FlatXYZZ.valid_inf, fun j hj => by
      simp [FlatXYZZ.toWeierstrass_inf]⟩
    (by
      intro t bkts ht ⟨hszt, hinvt, hvalt⟩
      dsimp only [accumStep]
      have hch_eq : chunks[t]! = chunks[t] := getElem!_pos chunks t ht
      obtain ⟨hbt_le, hch_t⟩ := hchunks t ht
      have hch_t' : PackedChunkMatches bases scalars (bounds t) (bounds (t + 1)) chunks[t]! := by
        rw [hch_eq]; exact hch_t
      have hbt1_le_end : bounds (t + 1) ≤ bounds chunks.size := hbounds_mono (t + 1) chunks.size ht (Nat.le_refl _)
      have hbt0_le_t : bounds 0 ≤ bounds t := hbounds_mono 0 t (Nat.zero_le t) (by omega)
      have hUS_t : (bounds (t + 1) - bounds t) * 64 < USize.size := by
        have : (bounds (t + 1) - bounds t) * 64 ≤ bounds chunks.size * 64 :=
          Nat.mul_le_mul_right 64 (by omega)
        omega
      obtain ⟨hsz', hinv', hval'⟩ := accumChunkPallas_spec bkts bases scalars
        (bounds t) (bounds (t + 1)) c w chunks[t]! hc2 hc63 hbt_le
        (by omega) (by omega) hUS_t hb_on hch_t' hszt hinvt
      refine ⟨hsz', hinv', ?_⟩
      intro j hj
      rw [hval' j hj, hvalt j hj, Finset.sum_Ico_consecutive _ hbt0_le_t hbt_le])
  obtain ⟨hsz_end, hinv_end, hval_end⟩ := hbkts_inv
  have hred := bucketReduceLoop_spec
    FlatXYZZ.Valid FlatXYZZ.toWeierstrass
    FlatXYZZ.inf FlatXYZZ.isInf FlatXYZZ.add
    FlatXYZZ.valid_inf FlatXYZZ.toWeierstrass_inf
    (fun x hx hinf => FlatXYZZ.toWeierstrass_eq_zero_of_isInf hx hinf)
    (fun x y hx hy => FlatXYZZ.valid_add hx hy)
    (fun x y hx hy => FlatXYZZ.toWeierstrass_add hx hy)
    numBuckets bktsEnd hsz_end hinv_end
  have hwin_eq :
      msmWindowChunks chunks c w =
        (Id.run do
          let mut running := FlatXYZZ.inf
          let mut windowSum := FlatXYZZ.inf
          for k in [:numBuckets] do
            let idx := numBuckets - 1 - k
            let bkt := bktsEnd[idx]!
            if !bkt.isInf then
              running := running.add bkt
            if !running.isInf then
              windowSum := windowSum.add running
          return windowSum).toJacobian := by
    unfold msmWindowChunks
    exact congrArg (fun (b : Array FlatXYZZ) =>
      (Id.run do
        let mut running := FlatXYZZ.inf
        let mut windowSum := FlatXYZZ.inf
        for k in [:numBuckets] do
          let idx := numBuckets - 1 - k
          let bkt := b[idx]!
          if !bkt.isInf then
            running := running.add bkt
          if !running.isInf then
            windowSum := windowSum.add running
        return windowSum).toJacobian) hbkts_loop
  obtain ⟨hws_valid, hws_val⟩ := hred
  refine ⟨by rw [hwin_eq]; exact FlatXYZZ.isOnCurve_toJacobian hws_valid, ?_⟩
  have htw : (msmWindowChunks chunks c w).toWeierstrass
      (by rw [hwin_eq]; exact FlatXYZZ.isOnCurve_toJacobian hws_valid) =
      (Id.run do
        let mut running := FlatXYZZ.inf
        let mut windowSum := FlatXYZZ.inf
        for k in [:numBuckets] do
          let idx := numBuckets - 1 - k
          let bkt := bktsEnd[idx]!
          if !bkt.isInf then
            running := running.add bkt
          if !running.isInf then
            windowSum := windowSum.add running
        return windowSum).toWeierstrass hws_valid := by
    simp only [hwin_eq]; rfl
  rw [htw, hws_val]
  let P : Nat → (shortWeierstrass Pallas.b).toAffine.Point := fun i =>
    if hi : i < bases.size then bases[i].toWeierstrass (hb_on i hi) else 0
  let sFn : Nat → Limbs4 := fun i => scalars[i]!.toLimbs4
  have hconv :
      (∑ j ∈ Finset.range numBuckets,
        if hj : j < numBuckets then (j + 1) • (bktsEnd[j]'(hsz_end ▸ hj)).toWeierstrass (hinv_end j hj) else 0) =
      ∑ j ∈ Finset.range numBuckets,
        (j + 1) • (∑ i ∈ Finset.Ico (bounds 0) (bounds chunks.size),
          if (signedWindowDigit (sFn i) c w).2 = j + 1 then
            if (signedWindowDigit (sFn i) c w).1 then -(P i) else P i
          else 0) := by
    apply Finset.sum_congr rfl
    intro j hj
    have hjlt : j < numBuckets := Finset.mem_range.mp hj
    simp only [hjlt, ↓reduceDIte]
    rw [hval_end j hjlt]
    congr 1
    apply Finset.sum_congr rfl
    intro i _
    dsimp only [P, sFn]
    by_cases hi : i < bases.size
    · simp only [hi, ↓reduceDIte]
    · simp [hi]
  rw [hconv, bucket_sum_eq_window_sum c w (bounds 0) (bounds chunks.size) hc2 hc63 P sFn]
  apply Finset.sum_congr rfl
  intro i _
  dsimp only [P, sFn]
  by_cases hi : i < bases.size
  · simp [hi]
  · simp [hi]

/-- Exact signed-digit window sum for `Pallas.msmWindowPrepacked`. -/
theorem msmWindowPrepacked_spec
    (baseBytes : ByteArray) (bases : Array Affine) (scalars : Array VestaFp)
    (chunks : Array ScalarChunk) (bounds : Nat → Nat) (c w : Nat)
    (hc2 : 2 ≤ c) (hc63 : c ≤ 63)
    (hb_end : bounds chunks.size ≤ bases.size)
    (hs_end : bounds chunks.size ≤ scalars.size)
    (hUS : bounds chunks.size * 64 < USize.size)
    (hb_on : ∀ i (hi : i < bases.size), bases[i].isOnCurve = true)
    (hbase : BaseBytesMatch bases 0 bases.size baseBytes)
    (hchunks : ∀ t (ht : t < chunks.size),
      bounds t ≤ bounds (t + 1) ∧ ScalarChunkMatches scalars (bounds t) (bounds (t + 1)) chunks[t]) :
    ∃ (hon : (msmWindowPrepacked baseBytes chunks c w).isOnCurve = true),
      (msmWindowPrepacked baseBytes chunks c w).toWeierstrass hon =
        ∑ i ∈ Finset.Ico (bounds 0) (bounds chunks.size),
          if hi : i < bases.size then
            signedDigitInt scalars[i]!.toLimbs4 c w • bases[i].toWeierstrass (hb_on i hi)
          else 0 := by
  have hbounds_mono : ∀ a b, a ≤ b → b ≤ chunks.size → bounds a ≤ bounds b := by
    intro a b hab hb
    induction hab with
    | refl => exact Nat.le_refl _
    | @step m _ ih =>
      exact Nat.le_trans (ih (by omega)) (hchunks m (by omega)).1
  let numBuckets := 1 <<< (c - 1)
  let bitPos := w * c
  let limbIdx := bitPos / 64
  let bitOffNat := bitPos % 64
  let bitOff : UInt64 := bitOffNat.toUInt64
  let spans : Bool := bitOffNat + c > 64
  let hiShift : UInt64 := (64 - bitOffNat).toUInt64
  let mask : UInt64 := (1 <<< c.toUInt64) - 1
  let half : UInt64 := 1 <<< (c - 1).toUInt64
  let full : UInt64 := 1 <<< c.toUInt64
  let _ : Inhabited ScalarChunk := ⟨⟨ByteArray.empty, 0, 0⟩⟩
  let accumStep : Nat → Array FlatXYZZ → Array FlatXYZZ := fun t bkts =>
    accumPrepackedChunkPallas bkts baseBytes chunks[t]! c w limbIdx bitOff spans hiShift mask half full
  let bktsEnd : Array FlatXYZZ :=
    (List.range chunks.size).foldl (fun bkts t => accumStep t bkts)
      (Array.replicate numBuckets FlatXYZZ.inf)
  have hbkts_loop :
      (Id.run do
        let mut buckets : Array FlatXYZZ := Array.replicate numBuckets FlatXYZZ.inf
        for chunk in chunks do
          buckets := accumPrepackedChunkPallas buckets baseBytes chunk c w limbIdx bitOff spans hiShift mask half full
        return buckets) = bktsEnd := by
    have h1 :
        (Id.run do
          let mut buckets : Array FlatXYZZ := Array.replicate numBuckets FlatXYZZ.inf
          for chunk in chunks do
            buckets := accumPrepackedChunkPallas buckets baseBytes chunk c w limbIdx bitOff spans hiShift mask half full
          return buckets) =
        chunks.toList.foldl (fun bkts ch =>
          accumPrepackedChunkPallas bkts baseBytes ch c w limbIdx bitOff spans hiShift mask half full)
          (Array.replicate numBuckets FlatXYZZ.inf) := by
      rw [← forIn_array_yield]; rfl
    rw [h1]
    have hlist : chunks.toList = (List.range chunks.size).map (fun t => chunks[t]!) := by
      apply List.ext_getElem
      · simp
      · intro i h1 h2
        simp only [List.getElem_map, List.getElem_range]
        rw [getElem!_pos chunks i (by simpa using h1)]; rfl
    rw [hlist, List.foldl_map]
  have hbkts_inv := foldl_range_inv chunks.size (Array.replicate numBuckets FlatXYZZ.inf) accumStep
    (fun k bkts =>
      ∃ (hszk : bkts.size = numBuckets)
        (hinvk : ∀ j (hj : j < numBuckets), (bkts[j]'(hszk ▸ hj)).Valid),
        ∀ j (hj : j < numBuckets),
          (bkts[j]'(hszk ▸ hj)).toWeierstrass (hinvk j hj) =
            ∑ i ∈ Finset.Ico (bounds 0) (bounds k),
              if hi : i < bases.size then
                if (signedWindowDigit scalars[i]!.toLimbs4 c w).2 = j + 1 then
                  if (signedWindowDigit scalars[i]!.toLimbs4 c w).1 then
                    -(bases[i].toWeierstrass (hb_on i hi))
                  else bases[i].toWeierstrass (hb_on i hi)
                else 0
              else 0)
    ⟨by simp, fun j hj => by simpa using FlatXYZZ.valid_inf, fun j hj => by
      simp [FlatXYZZ.toWeierstrass_inf]⟩
    (by
      intro t bkts ht ⟨hszt, hinvt, hvalt⟩
      dsimp only [accumStep]
      have hch_eq : chunks[t]! = chunks[t] := getElem!_pos chunks t ht
      obtain ⟨hbt_le, hch_t⟩ := hchunks t ht
      have hch_t' : ScalarChunkMatches scalars (bounds t) (bounds (t + 1)) chunks[t]! := by
        rw [hch_eq]; exact hch_t
      have hbt1_le_end : bounds (t + 1) ≤ bounds chunks.size := hbounds_mono (t + 1) chunks.size ht (Nat.le_refl _)
      have hbt0_le_t : bounds 0 ≤ bounds t := hbounds_mono 0 t (Nat.zero_le t) (by omega)
      have hUS_t : bounds (t + 1) * 64 < USize.size := by
        have : bounds (t + 1) * 64 ≤ bounds chunks.size * 64 := Nat.mul_le_mul_right 64 hbt1_le_end
        omega
      obtain ⟨hsz', hinv', hval'⟩ := accumPrepackedChunkPallas_spec bkts baseBytes bases scalars
        (bounds t) (bounds (t + 1)) c w chunks[t]! hc2 hc63 hbt_le
        (by omega) (by omega) hUS_t hb_on hbase hch_t' hszt hinvt
      refine ⟨hsz', hinv', ?_⟩
      intro j hj
      rw [hval' j hj, hvalt j hj, Finset.sum_Ico_consecutive _ hbt0_le_t hbt_le])
  obtain ⟨hsz_end, hinv_end, hval_end⟩ := hbkts_inv
  have hred := bucketReduceLoop_spec
    FlatXYZZ.Valid FlatXYZZ.toWeierstrass
    FlatXYZZ.inf FlatXYZZ.isInf FlatXYZZ.add
    FlatXYZZ.valid_inf FlatXYZZ.toWeierstrass_inf
    (fun x hx hinf => FlatXYZZ.toWeierstrass_eq_zero_of_isInf hx hinf)
    (fun x y hx hy => FlatXYZZ.valid_add hx hy)
    (fun x y hx hy => FlatXYZZ.toWeierstrass_add hx hy)
    numBuckets bktsEnd hsz_end hinv_end
  have hwin_eq :
      msmWindowPrepacked baseBytes chunks c w =
        (Id.run do
          let mut running := FlatXYZZ.inf
          let mut windowSum := FlatXYZZ.inf
          for k in [:numBuckets] do
            let idx := numBuckets - 1 - k
            let bkt := bktsEnd[idx]!
            if !bkt.isInf then
              running := running.add bkt
            if !running.isInf then
              windowSum := windowSum.add running
          return windowSum).toJacobian := by
    unfold msmWindowPrepacked
    exact congrArg (fun (b : Array FlatXYZZ) =>
      (Id.run do
        let mut running := FlatXYZZ.inf
        let mut windowSum := FlatXYZZ.inf
        for k in [:numBuckets] do
          let idx := numBuckets - 1 - k
          let bkt := b[idx]!
          if !bkt.isInf then
            running := running.add bkt
          if !running.isInf then
            windowSum := windowSum.add running
        return windowSum).toJacobian) hbkts_loop
  obtain ⟨hws_valid, hws_val⟩ := hred
  refine ⟨by rw [hwin_eq]; exact FlatXYZZ.isOnCurve_toJacobian hws_valid, ?_⟩
  have htw : (msmWindowPrepacked baseBytes chunks c w).toWeierstrass
      (by rw [hwin_eq]; exact FlatXYZZ.isOnCurve_toJacobian hws_valid) =
      (Id.run do
        let mut running := FlatXYZZ.inf
        let mut windowSum := FlatXYZZ.inf
        for k in [:numBuckets] do
          let idx := numBuckets - 1 - k
          let bkt := bktsEnd[idx]!
          if !bkt.isInf then
            running := running.add bkt
          if !running.isInf then
            windowSum := windowSum.add running
        return windowSum).toWeierstrass hws_valid := by
    simp only [hwin_eq]; rfl
  rw [htw, hws_val]
  let P : Nat → (shortWeierstrass Pallas.b).toAffine.Point := fun i =>
    if hi : i < bases.size then bases[i].toWeierstrass (hb_on i hi) else 0
  let sFn : Nat → Limbs4 := fun i => scalars[i]!.toLimbs4
  have hconv :
      (∑ j ∈ Finset.range numBuckets,
        if hj : j < numBuckets then (j + 1) • (bktsEnd[j]'(hsz_end ▸ hj)).toWeierstrass (hinv_end j hj) else 0) =
      ∑ j ∈ Finset.range numBuckets,
        (j + 1) • (∑ i ∈ Finset.Ico (bounds 0) (bounds chunks.size),
          if (signedWindowDigit (sFn i) c w).2 = j + 1 then
            if (signedWindowDigit (sFn i) c w).1 then -(P i) else P i
          else 0) := by
    apply Finset.sum_congr rfl
    intro j hj
    have hjlt : j < numBuckets := Finset.mem_range.mp hj
    simp only [hjlt, ↓reduceDIte]
    rw [hval_end j hjlt]
    congr 1
    apply Finset.sum_congr rfl
    intro i _
    dsimp only [P, sFn]
    by_cases hi : i < bases.size
    · simp only [hi, ↓reduceDIte]
    · simp [hi]
  rw [hconv, bucket_sum_eq_window_sum c w (bounds 0) (bounds chunks.size) hc2 hc63 P sFn]
  apply Finset.sum_congr rfl
  intro i _
  dsimp only [P, sFn]
  by_cases hi : i < bases.size
  · simp [hi]
  · simp [hi]

theorem combineWindows_spec (windowSums : Array Jacobian) (c : Nat)
    (hws : ∀ w (hw : w < windowSums.size), windowSums[w].isOnCurve = true) :
    ∃ (hon : (combineWindows windowSums c).isOnCurve = true),
      (combineWindows windowSums c).toWeierstrass hon =
        ∑ w ∈ Finset.range windowSums.size,
          if hw : w < windowSums.size then (2 ^ (w * c)) • windowSums[w].toWeierstrass (hws w hw) else 0 :=
  combineWindowsLoop_spec
    (fun x => x.isOnCurve = true) Jacobian.toWeierstrass
    Jacobian.inf Jacobian.double Jacobian.add
    Jacobian.isOnCurve_inf Jacobian.toWeierstrass_inf
    (fun _ hx => Jacobian.isOnCurve_double hx)
    (fun x hx => Jacobian.toWeierstrass_double x hx)
    (fun _ _ hx hy => Jacobian.isOnCurve_add hx hy)
    (fun _ _ hx hy => Jacobian.toWeierstrass_add hx hy)
    windowSums c hws

/-! ### 5.4 `Pallas` top-level MSM, pre-packed MSM, and Pedersen commitments -/

private theorem vestaFp_toLimbs4_toNat_eq (s : VestaFp) : s.toLimbs4.toNat = s.toNat := rfl

private theorem vestaFp_toZMod_cast_toNat (x : VestaFp) :
    (x.toNat : ZMod Pasta.q) = x.toZMod := by
  rw [← VestaFp.toZMod_ofNat, VestaFp.cast_toNat]

private theorem vestaFp_toNat_add (a b : VestaFp) :
    (a + b).toNat = (a.toNat + b.toNat) % Pasta.q := by
  have hz : ((a + b).toNat : ZMod Pasta.q) = ((a.toNat + b.toNat : Nat) : ZMod Pasta.q) := by
    rw [Nat.cast_add, vestaFp_toZMod_cast_toNat, vestaFp_toZMod_cast_toNat, vestaFp_toZMod_cast_toNat]
    exact VestaFp.toZMod_add a b
  have hv := congrArg ZMod.val hz
  rw [ZMod.val_natCast, ZMod.val_natCast, Nat.mod_eq_of_lt (a + b).toNat_lt] at hv
  exact hv

private theorem vestaFp_toNat_mul (a b : VestaFp) :
    (a * b).toNat = (a.toNat * b.toNat) % Pasta.q := by
  have hz : ((a * b).toNat : ZMod Pasta.q) = ((a.toNat * b.toNat : Nat) : ZMod Pasta.q) := by
    rw [Nat.cast_mul, vestaFp_toZMod_cast_toNat, vestaFp_toZMod_cast_toNat, vestaFp_toZMod_cast_toNat]
    exact VestaFp.toZMod_mul a b
  have hv := congrArg ZMod.val hz
  rw [ZMod.val_natCast, ZMod.val_natCast, Nat.mod_eq_of_lt (a * b).toNat_lt] at hv
  exact hv

/-- Reference Mathlib Weierstrass sum `∑_{i < min |B| |S|} s_i.toNat • toWeierstrass B_i` on Pallas. -/
def msmSpecSum (bases : Array Affine) (scalars : Array VestaFp)
    (hb_on : ∀ i (hi : i < bases.size), bases[i].isOnCurve = true) :
    (shortWeierstrass Pallas.b).toAffine.Point :=
  ∑ i : Fin (min bases.size scalars.size),
    (scalars[i.val]'(lt_of_lt_of_le i.isLt (Nat.min_le_right _ _))).toNat •
      (bases[i.val]'(lt_of_lt_of_le i.isLt (Nat.min_le_left _ _))).toWeierstrass
        (hb_on i.val (lt_of_lt_of_le i.isLt (Nat.min_le_left _ _)))

private theorem msmSpecSum_eq_sum_range (bases : Array Affine) (scalars : Array VestaFp)
    (hb_on : ∀ i (hi : i < bases.size), bases[i].isOnCurve = true) :
    msmSpecSum bases scalars hb_on =
      ∑ i ∈ Finset.range (min bases.size scalars.size),
        if hi : i < bases.size then
          scalars[i]!.toLimbs4.toNat • bases[i].toWeierstrass (hb_on i hi)
        else 0 := by
  unfold msmSpecSum
  let f : Nat → (shortWeierstrass Pallas.b).toAffine.Point := fun i =>
    if hi : i < bases.size then
      scalars[i]!.toLimbs4.toNat • bases[i].toWeierstrass (hb_on i hi)
    else 0
  have hfin :
      (∑ i : Fin (min bases.size scalars.size),
        (scalars[i.val]'(lt_of_lt_of_le i.isLt (Nat.min_le_right _ _))).toNat •
          (bases[i.val]'(lt_of_lt_of_le i.isLt (Nat.min_le_left _ _))).toWeierstrass
            (hb_on i.val (lt_of_lt_of_le i.isLt (Nat.min_le_left _ _)))) =
      ∑ i : Fin (min bases.size scalars.size), f i.val := by
    apply Finset.sum_congr rfl
    intro i _
    have hib : i.val < bases.size := lt_of_lt_of_le i.isLt (Nat.min_le_left _ _)
    have his : i.val < scalars.size := lt_of_lt_of_le i.isLt (Nat.min_le_right _ _)
    simp only [f, hib, ↓reduceDIte, vestaFp_toLimbs4_toNat_eq]
    rw [getElem!_pos scalars i.val his]
  rw [hfin, Fin.sum_univ_eq_sum_range]

/-- Naive scalar-multiplication oracle `Pallas.msmNaive` stays on Pallas and equals `msmSpecSum`. -/
theorem msmNaive_spec (bases : Array Affine) (scalars : Array VestaFp)
    (hb_on : ∀ i (hi : i < bases.size), bases[i].isOnCurve = true) :
    ∃ (hon : (msmNaive bases scalars).isOnCurve = true),
      (msmNaive bases scalars).toWeierstrass hon = msmSpecSum bases scalars hb_on := by
  unfold msmNaive
  set n := min bases.size scalars.size
  have hloop :
      (Id.run do
        let mut acc := Jacobian.inf
        for i in [:n] do
          acc := acc.add (bases[i]!.scalarMul scalars[i]!)
        return acc) =
      (List.range n).foldl (fun acc i => acc.add (bases[i]!.scalarMul scalars[i]!)) Jacobian.inf :=
    forIn_range_yield n Jacobian.inf (fun i acc => acc.add (bases[i]!.scalarMul scalars[i]!))
  dsimp only
  rw [hloop]
  have hinv := foldl_range_inv n Jacobian.inf
    (fun i acc => acc.add (bases[i]!.scalarMul scalars[i]!))
    (fun k acc =>
      ∃ (hon : acc.isOnCurve = true),
        acc.toWeierstrass hon =
          ∑ i ∈ Finset.range k,
            if hi : i < bases.size then
              scalars[i]!.toLimbs4.toNat • bases[i].toWeierstrass (hb_on i hi)
            else 0)
    ⟨Jacobian.isOnCurve_inf, by simp [Jacobian.toWeierstrass_inf]⟩
    (by
      intro k acc hk ⟨hacc, hval⟩
      have hkb : k < bases.size := lt_of_lt_of_le hk (Nat.min_le_left _ _)
      have hbk : bases[k]! = bases[k] := getElem!_pos bases k hkb
      have hterm_on : (bases[k]!.scalarMul scalars[k]!).isOnCurve = true := by
        rw [hbk]; exact Affine.isOnCurve_scalarMul (hb_on k hkb) scalars[k]!
      refine ⟨Jacobian.isOnCurve_add hacc hterm_on, ?_⟩
      rw [Jacobian.toWeierstrass_add hacc hterm_on, hval, Finset.sum_range_succ]
      simp only [hkb, ↓reduceDIte]
      congr 1
      have htw : (bases[k]!.scalarMul scalars[k]!).toWeierstrass hterm_on =
          (bases[k].scalarMul scalars[k]!).toWeierstrass (Affine.isOnCurve_scalarMul (hb_on k hkb) scalars[k]!) := by
        simp only [hbk]
      rw [htw, Affine.toWeierstrass_scalarMul]
      rfl)
  obtain ⟨hon, hval⟩ := hinv
  exact ⟨hon, by rw [hval, msmSpecSum_eq_sum_range]⟩

theorem msmNaive_isOnCurve (bases : Array Affine) (scalars : Array VestaFp)
    (hb_on : ∀ i (hi : i < bases.size), bases[i].isOnCurve = true) :
    (msmNaive bases scalars).isOnCurve = true :=
  (msmNaive_spec bases scalars hb_on).1

theorem msmNaive_toWeierstrass (bases : Array Affine) (scalars : Array VestaFp)
    (hb_on : ∀ i (hi : i < bases.size), bases[i].isOnCurve = true) :
    (msmNaive bases scalars).toWeierstrass (msmNaive_isOnCurve bases scalars hb_on) =
      msmSpecSum bases scalars hb_on :=
  (msmNaive_spec bases scalars hb_on).2

private theorem combine_recombine_pallas
    (bases : Array Affine) (scalars : Array VestaFp) (c : Nat) (sums : Array Jacobian)
    (hc2 : 2 ≤ c) (hc63 : c ≤ 63)
    (hb_on : ∀ i (hi : i < bases.size), bases[i].isOnCurve = true)
    (hsz : sums.size = numWindows c)
    (hwin : ∀ w (hw : w < numWindows c),
      ∃ (hon : (sums[w]'(hsz ▸ hw)).isOnCurve = true),
        (sums[w]'(hsz ▸ hw)).toWeierstrass hon =
          ∑ i ∈ Finset.Ico 0 (min bases.size scalars.size),
            if hi : i < bases.size then
              signedDigitInt scalars[i]!.toLimbs4 c w • bases[i].toWeierstrass (hb_on i hi)
            else 0) :
    ∃ (hon : (combineWindows sums c).isOnCurve = true),
      (combineWindows sums c).toWeierstrass hon = msmSpecSum bases scalars hb_on := by
  have hws : ∀ w (hw : w < sums.size), sums[w].isOnCurve = true := fun w hw =>
    (hwin w (hsz ▸ hw)).1
  obtain ⟨hon, hcomb⟩ := combineWindows_spec sums c hws
  refine ⟨hon, ?_⟩
  rw [hcomb, msmSpecSum_eq_sum_range]
  set n := min bases.size scalars.size
  let P : Nat → (shortWeierstrass Pallas.b).toAffine.Point := fun i =>
    if hi : i < bases.size then bases[i].toWeierstrass (hb_on i hi) else 0
  let sFn : Nat → Limbs4 := fun i => scalars[i]!.toLimbs4
  have h1 :
      (∑ w ∈ Finset.range sums.size,
        if hw : w < sums.size then (2 ^ (w * c)) • sums[w].toWeierstrass (hws w hw) else 0) =
      ∑ w ∈ Finset.range (numWindows c),
        (2 ^ (w * c)) • (∑ i ∈ Finset.range n, signedDigitInt (sFn i) c w • P i) := by
    apply Finset.sum_congr (by rw [hsz])
    intro w hw
    have hwlt : w < numWindows c := Finset.mem_range.mp hw
    have hwlt' : w < sums.size := hsz ▸ hwlt
    simp only [hwlt', ↓reduceDIte]
    rw [(hwin w hwlt).2, Nat.Ico_zero_eq_range]
    congr 1
    apply Finset.sum_congr rfl
    intro i _
    dsimp only [P, sFn]
    by_cases hi : i < bases.size <;> simp [hi]
  rw [h1, msm_window_recombine n c hc2 hc63 P sFn (fun i _ => vestaFp_toLimbs4_toNat_lt scalars[i]!)]
  apply Finset.sum_congr rfl
  intro i _
  dsimp only [P, sFn]
  by_cases hi : i < bases.size <;> simp [hi]

private theorem jacobian_toWeierstrass_congr {x y : Jacobian} (hxy : x = y) (hy : y.isOnCurve = true) :
    x.toWeierstrass (hxy ▸ hy) = y.toWeierstrass hy := by
  subst hxy; rfl

/-- Sequential signed-bucket Pippenger MSM `Pallas.msmSeqWithWindow` stays on Pallas and equals
`msmSpecSum` for any window width `c`. -/
theorem msmSeqWithWindow_spec (c : Nat) (bases : Array Affine) (scalars : Array VestaFp)
    (hUS : min bases.size scalars.size * 64 < USize.size)
    (hb_on : ∀ i (hi : i < bases.size), bases[i].isOnCurve = true) :
    ∃ (hon : (msmSeqWithWindow c bases scalars).isOnCurve = true),
      (msmSeqWithWindow c bases scalars).toWeierstrass hon = msmSpecSum bases scalars hb_on := by
  by_cases hn0 : min bases.size scalars.size = 0
  · have hb : (min bases.size scalars.size == 0) = true := beq_iff_eq.mpr hn0
    have hres : msmSeqWithWindow c bases scalars = Jacobian.inf := by
      unfold msmSeqWithWindow; simp only [Id.run, hb, ↓reduceIte, pure]
    rw [hres]
    refine ⟨Jacobian.isOnCurve_inf, ?_⟩
    rw [Jacobian.toWeierstrass_inf, msmSpecSum_eq_sum_range, hn0]; simp
  · have hb0 : (min bases.size scalars.size == 0) = false := beq_eq_false_iff_ne.mpr hn0
    by_cases hn1 : min bases.size scalars.size = 1
    · have hb1 : (min bases.size scalars.size == 1) = true := beq_iff_eq.mpr hn1
      have h0b : 0 < bases.size := by omega
      have hb_eq : bases[0]! = bases[0] := getElem!_pos bases 0 h0b
      have hres : msmSeqWithWindow c bases scalars = bases[0].scalarMul scalars[0]! := by
        unfold msmSeqWithWindow; simp only [Id.run, hb0, hb1, Bool.false_eq_true, ↓reduceIte, pure, hb_eq]
      rw [hres]
      refine ⟨Affine.isOnCurve_scalarMul (hb_on 0 h0b) scalars[0]!, ?_⟩
      rw [Affine.toWeierstrass_scalarMul (hb_on 0 h0b), msmSpecSum_eq_sum_range, hn1]
      simp [h0b, vestaFp_toLimbs4_toNat_eq]
    · have hb1 : (min bases.size scalars.size == 1) = false := beq_eq_false_iff_ne.mpr hn1
      set n := min bases.size scalars.size
      set c' := clampWindowBits c
      have hc2 : 2 ≤ c' := clampWindowBits_ge_two c
      have hc63 : c' ≤ 63 := le_trans (clampWindowBits_le_18 c) (by omega)
      set chunks : Array PackedChunk := #[packChunk bases scalars 0 n]
      have hres : msmSeqWithWindow c bases scalars =
          combineWindows
            (forIn (m := Id) [:numWindows c'] (Array.mkEmpty (numWindows c')) fun w acc =>
              pure (ForInStep.yield (acc.push (msmWindowChunks chunks c' w))))
            c' := by
        unfold msmSeqWithWindow
        dsimp only [Id.run]
        simp only [show (min bases.size scalars.size == 0) = false from hb0,
          show (min bases.size scalars.size == 1) = false from hb1, Bool.false_eq_true, ↓reduceIte]
        rfl
      rw [hres]
      have hsums := seqWindowArray_spec (numWindows c') (fun w => msmWindowChunks chunks c' w)
      obtain ⟨hsz, hget⟩ := hsums
      refine combine_recombine_pallas bases scalars c' _ hc2 hc63 hb_on hsz ?_
      intro w hw
      have hwin_eq := hget w hw
      have hspec := msmWindowChunks_spec bases scalars chunks (fun t => if t = 0 then 0 else n) c' w
        hc2 hc63 (by simp [chunks]; exact Nat.min_le_left _ _) (by simp [chunks]; exact Nat.min_le_right _ _)
        (by simpa [chunks] using hUS) hb_on
        (fun t ht => by
          have ht0 : t = 0 := by simp [chunks] at ht; omega
          subst ht0
          refine ⟨Nat.zero_le _, ?_⟩
          simpa [chunks] using packChunk_spec bases scalars 0 n)
      obtain ⟨hon_w, hval_w⟩ := hspec
      refine ⟨hwin_eq ▸ hon_w, ?_⟩
      rw [jacobian_toWeierstrass_congr hwin_eq hon_w, hval_w]
      simp [chunks]; rfl

theorem msmSeqWithWindow_isOnCurve (c : Nat) (bases : Array Affine) (scalars : Array VestaFp)
    (hUS : min bases.size scalars.size * 64 < USize.size)
    (hb_on : ∀ i (hi : i < bases.size), bases[i].isOnCurve = true) :
    (msmSeqWithWindow c bases scalars).isOnCurve = true :=
  (msmSeqWithWindow_spec c bases scalars hUS hb_on).1

theorem msmSeqWithWindow_toWeierstrass (c : Nat) (bases : Array Affine) (scalars : Array VestaFp)
    (hUS : min bases.size scalars.size * 64 < USize.size)
    (hb_on : ∀ i (hi : i < bases.size), bases[i].isOnCurve = true) :
    (msmSeqWithWindow c bases scalars).toWeierstrass
      (msmSeqWithWindow_isOnCurve c bases scalars hUS hb_on) =
      msmSpecSum bases scalars hb_on :=
  (msmSeqWithWindow_spec c bases scalars hUS hb_on).2

/-- Parallel signed-bucket Pippenger MSM `Pallas.msmWithWindowSplits` (covering both unsplit
`s = 1` and sub-window split `s > 1`, including the 3-way split for `n ≥ 32768`) stays on Pallas
and equals `msmSpecSum`. -/
theorem msmWithWindowSplits_spec (c splits : Nat) (bases : Array Affine) (scalars : Array VestaFp)
    (hUS : min bases.size scalars.size * 64 < USize.size)
    (hb_on : ∀ i (hi : i < bases.size), bases[i].isOnCurve = true) :
    ∃ (hon : (msmWithWindowSplits c splits bases scalars).isOnCurve = true),
      (msmWithWindowSplits c splits bases scalars).toWeierstrass hon =
        msmSpecSum bases scalars hb_on := by
  by_cases hn0 : min bases.size scalars.size = 0
  · have hb : (min bases.size scalars.size == 0) = true := beq_iff_eq.mpr hn0
    have hres : msmWithWindowSplits c splits bases scalars = Jacobian.inf := by
      unfold msmWithWindowSplits; simp only [Id.run, hb, ↓reduceIte, pure]
    rw [hres]
    refine ⟨Jacobian.isOnCurve_inf, ?_⟩
    rw [Jacobian.toWeierstrass_inf, msmSpecSum_eq_sum_range, hn0]; simp
  · have hb0 : (min bases.size scalars.size == 0) = false := beq_eq_false_iff_ne.mpr hn0
    by_cases hn1 : min bases.size scalars.size = 1
    · have hb1 : (min bases.size scalars.size == 1) = true := beq_iff_eq.mpr hn1
      have h0b : 0 < bases.size := by omega
      have hb_eq : bases[0]! = bases[0] := getElem!_pos bases 0 h0b
      have hres : msmWithWindowSplits c splits bases scalars = bases[0].scalarMul scalars[0]! := by
        unfold msmWithWindowSplits
        simp only [Id.run, hb0, hb1, Bool.false_eq_true, ↓reduceIte, pure, hb_eq]
      rw [hres]
      refine ⟨Affine.isOnCurve_scalarMul (hb_on 0 h0b) scalars[0]!, ?_⟩
      rw [Affine.toWeierstrass_scalarMul (hb_on 0 h0b), msmSpecSum_eq_sum_range, hn1]
      simp [h0b, vestaFp_toLimbs4_toNat_eq]
    · have hb1 : (min bases.size scalars.size == 1) = false := beq_eq_false_iff_ne.mpr hn1
      set n := min bases.size scalars.size
      set c' := clampWindowBits c
      have hc2 : 2 ≤ c' := clampWindowBits_ge_two c
      have hc63 : c' ≤ 63 := le_trans (clampWindowBits_le_18 c) (by omega)
      set s := if (decide (splits ≤ 1) || decide (n < 2048)) = true then 1 else splits
      have hs_pos : 0 < s := by
        dsimp only [s]; split_ifs with h
        · omega
        · simp only [Bool.or_eq_true, decide_eq_true_eq, not_or] at h; omega
      set numChunks := max 16 s
      let chunks := packChunksPar bases scalars n numChunks
      obtain ⟨bounds, hb0_eq, hbn_eq, hchunks⟩ :=
        packChunksPar_spec bases scalars n numChunks (by omega) (by omega)
      change bounds chunks.size = n at hbn_eq
      change ∀ t (ht : t < chunks.size), bounds t < bounds (t + 1) ∧
        PackedChunkMatches bases scalars (bounds t) (bounds (t + 1)) chunks[t] at hchunks
      have hbounds_mono : ∀ a b, a ≤ b → b ≤ chunks.size → bounds a ≤ bounds b := by
        intro a b hab hb
        induction hab with
        | refl => exact Nat.le_refl _
        | @step m _ ih => exact Nat.le_trans (ih (by omega)) (Nat.le_of_lt (hchunks m (by omega)).1)
      by_cases hs1 : s = 1
      · have hbs : (s == 1) = true := beq_iff_eq.mpr hs1
        have hres_eq : msmWithWindowSplits c splits bases scalars =
            combineWindows
              ((forIn (m := Id) [:numWindows c'] (Array.mkEmpty (numWindows c')) fun w acc =>
                pure (ForInStep.yield (acc.push (Task.spawn fun _ => msmWindowChunks chunks c' w)))).map Task.get)
              c' := by
          unfold msmWithWindowSplits
          dsimp only [Id.run]
          simp only [show (min bases.size scalars.size == 0) = false from hb0,
            show (min bases.size scalars.size == 1) = false from hb1, Bool.false_eq_true, ↓reduceIte]
          change (if (s == 1) = true then _ else _) = _
          rw [hbs]; rfl
        rw [hres_eq]
        have hsums := parWindowArray_spec (numWindows c') (fun w => msmWindowChunks chunks c' w)
        obtain ⟨hsz, hget⟩ := hsums
        refine combine_recombine_pallas bases scalars c' _ hc2 hc63 hb_on hsz ?_
        intro w hw
        have hwin_eq := hget w hw
        have hspec := msmWindowChunks_spec bases scalars chunks bounds c' w hc2 hc63
          (hbn_eq ▸ Nat.min_le_left _ _) (hbn_eq ▸ Nat.min_le_right _ _) (hbn_eq ▸ hUS) hb_on
          (fun t ht => ⟨Nat.le_of_lt (hchunks t ht).1, (hchunks t ht).2⟩)
        obtain ⟨hon_w, hval_w⟩ := hspec
        refine ⟨hwin_eq ▸ hon_w, ?_⟩
        rw [jacobian_toWeierstrass_congr hwin_eq hon_w, hval_w, hb0_eq, hbn_eq]
      · have hbs : (s == 1) = false := beq_eq_false_iff_ne.mpr hs1
        let splitSums : Array Jacobian := Id.run do
          let nc := chunks.size
          let mut tasks : Array (Task Jacobian) := Array.mkEmpty (numWindows c' * s)
          for w in [:numWindows c'] do
            for j in [:s] do
              let lo := j * nc / s
              let hi := (j + 1) * nc / s
              if lo < hi then
                let sub := chunks.extract lo hi
                tasks := tasks.push (Task.spawn fun _ => msmWindowChunks sub c' w)
          let partials := tasks.map Task.get
          let mut sums : Array Jacobian := Array.mkEmpty (numWindows c')
          let mut idx := 0
          for _ in [:numWindows c'] do
            let mut acc := Jacobian.inf
            for j in [:s] do
              let lo := j * nc / s
              let hi := (j + 1) * nc / s
              if lo < hi then
                acc := acc.add partials[idx]!
                idx := idx + 1
            sums := sums.push acc
          return sums
        have hres_eq : msmWithWindowSplits c splits bases scalars = combineWindows splitSums c' := by
          unfold msmWithWindowSplits
          dsimp only [Id.run]
          simp only [show (min bases.size scalars.size == 0) = false from hb0,
            show (min bases.size scalars.size == 1) = false from hb1, Bool.false_eq_true, ↓reduceIte]
          change (if (s == 1) = true then _ else _) = _
          rw [hbs]; rfl
        rw [hres_eq]
        have hsplit := splitSubWindow_spec
          (fun x => x.isOnCurve = true) Jacobian.toWeierstrass
          Jacobian.inf Jacobian.add
          Jacobian.isOnCurve_inf Jacobian.toWeierstrass_inf
          (fun _ _ hx hy => Jacobian.isOnCurve_add hx hy)
          (fun _ _ hx hy => Jacobian.toWeierstrass_add hx hy)
          chunks (numWindows c') s hs_pos (fun sub w => msmWindowChunks sub c' w)
          (fun t w =>
            ∑ i ∈ Finset.Ico (bounds t) (bounds (t + 1)),
              if hbi : i < bases.size then
                signedDigitInt scalars[i]!.toLimbs4 c' w • bases[i].toWeierstrass (hb_on i hbi)
              else 0)
          (fun w lo hi _ hlo_hi hhi_nc => by
            have hsz_e : (chunks.extract lo hi).size = hi - lo := by
              rw [Array.size_extract]; omega
            have hsub := msmWindowChunks_spec bases scalars (chunks.extract lo hi)
              (fun t => bounds (lo + t)) c' w hc2 hc63
              (by
                rw [hsz_e, show lo + (hi - lo) = hi by omega]
                exact le_trans (hbounds_mono hi chunks.size hhi_nc (Nat.le_refl _))
                  (hbn_eq ▸ Nat.min_le_left _ _))
              (by
                rw [hsz_e, show lo + (hi - lo) = hi by omega]
                exact le_trans (hbounds_mono hi chunks.size hhi_nc (Nat.le_refl _))
                  (hbn_eq ▸ Nat.min_le_right _ _))
              (by
                rw [hsz_e, show lo + (hi - lo) = hi by omega]
                have hle := hbounds_mono hi chunks.size hhi_nc (Nat.le_refl _)
                have hmul : bounds hi * 64 ≤ bounds chunks.size * 64 := Nat.mul_le_mul_right 64 hle
                omega)
              hb_on
              (fun t ht => by
                rw [hsz_e] at ht
                have hlt_nc : lo + t < chunks.size := by omega
                have hget_e : (chunks.extract lo hi)[t]'(by rw [hsz_e]; exact ht) = chunks[lo + t] := by
                  rw [Array.getElem_extract]
                rw [hget_e]
                have hlt := hchunks (lo + t) hlt_nc
                simpa [Nat.add_assoc] using ⟨Nat.le_of_lt hlt.1, hlt.2⟩)
            obtain ⟨hon_s, hval_s⟩ := hsub
            refine ⟨hon_s, ?_⟩
            rw [hval_s, hsz_e, Nat.add_zero, show lo + (hi - lo) = hi by omega]
            exact (sum_Ico_chunk_telescope bounds
              (fun i => if hbi : i < bases.size then
                signedDigitInt scalars[i]!.toLimbs4 c' w • bases[i].toWeierstrass (hb_on i hbi)
              else 0)
              lo hi (fun t _ ht => Nat.le_of_lt (hchunks t (by omega)).1) (Nat.le_of_lt hlo_hi)).symm)
        obtain ⟨hsz, hget⟩ := hsplit
        refine combine_recombine_pallas bases scalars c' splitSums hc2 hc63 hb_on hsz ?_
        intro w hw
        obtain ⟨hon_w, hval_w⟩ := hget w hw
        refine ⟨hon_w, ?_⟩
        rw [hval_w, ← Nat.Ico_zero_eq_range,
          sum_Ico_chunk_telescope bounds _ 0 chunks.size
            (fun t _ ht => Nat.le_of_lt (hchunks t ht).1) (Nat.zero_le _),
          hb0_eq, hbn_eq]

theorem msmWithWindowSplits_isOnCurve (c splits : Nat) (bases : Array Affine)
    (scalars : Array VestaFp)
    (hUS : min bases.size scalars.size * 64 < USize.size)
    (hb_on : ∀ i (hi : i < bases.size), bases[i].isOnCurve = true) :
    (msmWithWindowSplits c splits bases scalars).isOnCurve = true :=
  (msmWithWindowSplits_spec c splits bases scalars hUS hb_on).1

theorem msmWithWindowSplits_toWeierstrass (c splits : Nat) (bases : Array Affine)
    (scalars : Array VestaFp)
    (hUS : min bases.size scalars.size * 64 < USize.size)
    (hb_on : ∀ i (hi : i < bases.size), bases[i].isOnCurve = true) :
    (msmWithWindowSplits c splits bases scalars).toWeierstrass
      (msmWithWindowSplits_isOnCurve c splits bases scalars hUS hb_on) =
      msmSpecSum bases scalars hb_on :=
  (msmWithWindowSplits_spec c splits bases scalars hUS hb_on).2

theorem msmWithWindow_isOnCurve (c : Nat) (bases : Array Affine) (scalars : Array VestaFp)
    (hUS : min bases.size scalars.size * 64 < USize.size)
    (hb_on : ∀ i (hi : i < bases.size), bases[i].isOnCurve = true) :
    (msmWithWindow c bases scalars).isOnCurve = true :=
  msmWithWindowSplits_isOnCurve c _ bases scalars hUS hb_on

theorem msmWithWindow_toWeierstrass (c : Nat) (bases : Array Affine) (scalars : Array VestaFp)
    (hUS : min bases.size scalars.size * 64 < USize.size)
    (hb_on : ∀ i (hi : i < bases.size), bases[i].isOnCurve = true) :
    (msmWithWindow c bases scalars).toWeierstrass
      (msmWithWindow_isOnCurve c bases scalars hUS hb_on) =
      msmSpecSum bases scalars hb_on :=
  msmWithWindowSplits_toWeierstrass c _ bases scalars hUS hb_on

/-- Full automatic parallel signed-bucket Pippenger MSM `Pallas.msm` stays on Pallas. -/
theorem msm_isOnCurve (bases : Array Affine) (scalars : Array VestaFp)
    (hUS : min bases.size scalars.size * 64 < USize.size)
    (hb_on : ∀ i (hi : i < bases.size), bases[i].isOnCurve = true) :
    (msm bases scalars).isOnCurve = true := by
  unfold msm; dsimp only
  split_ifs
  · exact msmSeqWithWindow_isOnCurve _ bases scalars hUS hb_on
  · exact msmWithWindow_isOnCurve _ bases scalars hUS hb_on

/-- Full automatic parallel signed-bucket Pippenger MSM `Pallas.msm` computes the exact Mathlib
Weierstrass sum `∑_{i < min |B| |S|} s_i.toNat • toWeierstrass B_i`. -/
theorem msm_toWeierstrass (bases : Array Affine) (scalars : Array VestaFp)
    (hUS : min bases.size scalars.size * 64 < USize.size)
    (hb_on : ∀ i (hi : i < bases.size), bases[i].isOnCurve = true) :
    (msm bases scalars).toWeierstrass (msm_isOnCurve bases scalars hUS hb_on) =
      msmSpecSum bases scalars hb_on := by
  unfold msm; dsimp only
  split_ifs
  · exact msmSeqWithWindow_toWeierstrass _ bases scalars hUS hb_on
  · exact msmWithWindow_toWeierstrass _ bases scalars hUS hb_on

theorem msm_toAffine_eq_msmNaive (bases : Array Affine) (scalars : Array VestaFp)
    (hUS : min bases.size scalars.size * 64 < USize.size)
    (hb_on : ∀ i (hi : i < bases.size), bases[i].isOnCurve = true) :
    (msm bases scalars).toAffine = (msmNaive bases scalars).toAffine := by
  have h1 := msm_isOnCurve bases scalars hUS hb_on
  have h2 := msmNaive_isOnCurve bases scalars hb_on
  exact Affine.toWeierstrass_injective (Jacobian.isOnCurve_toAffine h1) (Jacobian.isOnCurve_toAffine h2)
    (by rw [Jacobian.toWeierstrass_toAffine _ h1, Jacobian.toWeierstrass_toAffine _ h2,
      msm_toWeierstrass bases scalars hUS hb_on, msmNaive_toWeierstrass bases scalars hb_on])

theorem msm_eq_msmNaive (bases : Array Affine) (scalars : Array VestaFp)
    (hUS : min bases.size scalars.size * 64 < USize.size)
    (hb_on : ∀ i (hi : i < bases.size), bases[i].isOnCurve = true) :
    (msm bases scalars).eq (msmNaive bases scalars) = true :=
  (Jacobian.eq_iff_toAffine _ _).mpr (msm_toAffine_eq_msmNaive bases scalars hUS hb_on)

/-- Pre-packed parallel signed-bucket Pippenger MSM `Pallas.msmPrepacked` stays on Pallas and
equals `msmSpecSum` whenever `baseBytes` faithfully encodes `bases` (in particular
`baseBytes = packBases bases`). -/
theorem msmPrepacked_spec_of_match (baseBytes : ByteArray) (bases : Array Affine)
    (scalars : Array VestaFp)
    (hUS : min bases.size scalars.size * 64 < USize.size)
    (hb_on : ∀ i (hi : i < bases.size), bases[i].isOnCurve = true)
    (hbase : BaseBytesMatch bases 0 bases.size baseBytes) :
    ∃ (hon : (msmPrepacked baseBytes scalars).isOnCurve = true),
      (msmPrepacked baseBytes scalars).toWeierstrass hon = msmSpecSum bases scalars hb_on := by
  have hdiv : baseBytes.size / 64 = bases.size := by
    have hsz : baseBytes.size = bases.size * 64 := by simpa using hbase.1
    rw [hsz]; omega
  by_cases hn0 : min bases.size scalars.size = 0
  · have hb : (min bases.size scalars.size == 0) = true := beq_iff_eq.mpr hn0
    have hres : msmPrepacked baseBytes scalars = Jacobian.inf := by
      unfold msmPrepacked; rw [hdiv]; simp only [Id.run, hb, ↓reduceIte, pure]
    rw [hres]
    refine ⟨Jacobian.isOnCurve_inf, ?_⟩
    rw [Jacobian.toWeierstrass_inf, msmSpecSum_eq_sum_range, hn0]; simp
  · have hb0 : (min bases.size scalars.size == 0) = false := beq_eq_false_iff_ne.mpr hn0
    set n := min bases.size scalars.size
    set c' := clampWindowBits (optimalWindowBits n)
    have hc2 : 2 ≤ c' := clampWindowBits_ge_two _
    have hc63 : c' ≤ 63 := le_trans (clampWindowBits_le_18 _) (by omega)
    by_cases hn64 : n < 64
    · set chunks : Array ScalarChunk := #[packScalarsChunk scalars 0 n]
      have hres_eq : msmPrepacked baseBytes scalars =
          combineWindows
            (forIn (m := Id) [:numWindows c'] (Array.mkEmpty (numWindows c')) fun w acc =>
              pure (ForInStep.yield (acc.push (msmWindowPrepacked baseBytes chunks c' w))))
            c' := by
        unfold msmPrepacked
        rw [hdiv]
        dsimp only [Id.run]
        simp only [show (min bases.size scalars.size == 0) = false from hb0, Bool.false_eq_true, ↓reduceIte]
        change (if n < 64 then _ else _) = _
        simp only [hn64, ↓reduceIte]; rfl
      rw [hres_eq]
      have hsums := seqWindowArray_spec (numWindows c') (fun w => msmWindowPrepacked baseBytes chunks c' w)
      obtain ⟨hsz, hget⟩ := hsums
      refine combine_recombine_pallas bases scalars c' _ hc2 hc63 hb_on hsz ?_
      intro w hw
      have hwin_eq := hget w hw
      have hspec := msmWindowPrepacked_spec baseBytes bases scalars chunks
        (fun t => if t = 0 then 0 else n) c' w hc2 hc63
        (by simp [chunks]; exact Nat.min_le_left _ _) (by simp [chunks]; exact Nat.min_le_right _ _)
        (by simpa [chunks] using hUS) hb_on hbase
        (fun t ht => by
          have ht0 : t = 0 := by simp [chunks] at ht; omega
          subst ht0
          refine ⟨Nat.zero_le _, ?_⟩
          simpa [chunks] using packScalarsChunk_spec scalars 0 n)
      obtain ⟨hon_w, hval_w⟩ := hspec
      refine ⟨hwin_eq ▸ hon_w, ?_⟩
      rw [jacobian_toWeierstrass_congr hwin_eq hon_w, hval_w]
      simp [chunks]; rfl
    · set s := if n ≥ 32768 then 3 else 1
      have hs_pos : 0 < s := by dsimp only [s]; split_ifs <;> omega
      set numChunks := max 16 s
      let chunks := packScalarsPar scalars n numChunks
      obtain ⟨bounds, hb0_eq, hbn_eq, hchunks⟩ :=
        packScalarsPar_spec scalars n numChunks (by omega) (by omega)
      change bounds chunks.size = n at hbn_eq
      change ∀ t (ht : t < chunks.size), bounds t < bounds (t + 1) ∧
        ScalarChunkMatches scalars (bounds t) (bounds (t + 1)) chunks[t] at hchunks
      have hbounds_mono : ∀ a b, a ≤ b → b ≤ chunks.size → bounds a ≤ bounds b := by
        intro a b hab hb
        induction hab with
        | refl => exact Nat.le_refl _
        | @step m _ ih => exact Nat.le_trans (ih (by omega)) (Nat.le_of_lt (hchunks m (by omega)).1)
      by_cases hs1 : s = 1
      · have hbs : (s == 1) = true := beq_iff_eq.mpr hs1
        have hres_eq : msmPrepacked baseBytes scalars =
            combineWindows
              ((forIn (m := Id) [:numWindows c'] (Array.mkEmpty (numWindows c')) fun w acc =>
                pure (ForInStep.yield (acc.push (Task.spawn fun _ => msmWindowPrepacked baseBytes chunks c' w)))).map Task.get)
              c' := by
          unfold msmPrepacked
          rw [hdiv]
          dsimp only [Id.run]
          simp only [show (min bases.size scalars.size == 0) = false from hb0, Bool.false_eq_true, ↓reduceIte]
          change (if n < 64 then _ else if (s == 1) = true then _ else _) = _
          simp only [hn64, hbs, ↓reduceIte]; rfl
        rw [hres_eq]
        have hsums := parWindowArray_spec (numWindows c') (fun w => msmWindowPrepacked baseBytes chunks c' w)
        obtain ⟨hsz, hget⟩ := hsums
        refine combine_recombine_pallas bases scalars c' _ hc2 hc63 hb_on hsz ?_
        intro w hw
        have hwin_eq := hget w hw
        have hspec := msmWindowPrepacked_spec baseBytes bases scalars chunks bounds c' w hc2 hc63
          (hbn_eq ▸ Nat.min_le_left _ _) (hbn_eq ▸ Nat.min_le_right _ _) (hbn_eq ▸ hUS) hb_on hbase
          (fun t ht => ⟨Nat.le_of_lt (hchunks t ht).1, (hchunks t ht).2⟩)
        obtain ⟨hon_w, hval_w⟩ := hspec
        refine ⟨hwin_eq ▸ hon_w, ?_⟩
        rw [jacobian_toWeierstrass_congr hwin_eq hon_w, hval_w, hb0_eq, hbn_eq]
      · have hbs : (s == 1) = false := beq_eq_false_iff_ne.mpr hs1
        let splitSums : Array Jacobian := Id.run do
          let nc := chunks.size
          let mut tasks : Array (Task Jacobian) := Array.mkEmpty (numWindows c' * s)
          for w in [:numWindows c'] do
            for j in [:s] do
              let lo := j * nc / s
              let hi := (j + 1) * nc / s
              if lo < hi then
                let sub := chunks.extract lo hi
                tasks := tasks.push (Task.spawn fun _ => msmWindowPrepacked baseBytes sub c' w)
          let partials := tasks.map Task.get
          let mut sums : Array Jacobian := Array.mkEmpty (numWindows c')
          let mut idx := 0
          for _ in [:numWindows c'] do
            let mut acc := Jacobian.inf
            for j in [:s] do
              let lo := j * nc / s
              let hi := (j + 1) * nc / s
              if lo < hi then
                acc := acc.add partials[idx]!
                idx := idx + 1
            sums := sums.push acc
          return sums
        have hres_eq : msmPrepacked baseBytes scalars = combineWindows splitSums c' := by
          unfold msmPrepacked
          rw [hdiv]
          dsimp only [Id.run]
          simp only [show (min bases.size scalars.size == 0) = false from hb0, Bool.false_eq_true, ↓reduceIte]
          change (if n < 64 then _ else if (s == 1) = true then _ else _) = _
          simp only [hn64, hbs, Bool.false_eq_true, ↓reduceIte]; rfl
        rw [hres_eq]
        have hsplit := splitSubWindow_spec
          (fun x => x.isOnCurve = true) Jacobian.toWeierstrass
          Jacobian.inf Jacobian.add
          Jacobian.isOnCurve_inf Jacobian.toWeierstrass_inf
          (fun _ _ hx hy => Jacobian.isOnCurve_add hx hy)
          (fun _ _ hx hy => Jacobian.toWeierstrass_add hx hy)
          chunks (numWindows c') s hs_pos (fun sub w => msmWindowPrepacked baseBytes sub c' w)
          (fun t w =>
            ∑ i ∈ Finset.Ico (bounds t) (bounds (t + 1)),
              if hbi : i < bases.size then
                signedDigitInt scalars[i]!.toLimbs4 c' w • bases[i].toWeierstrass (hb_on i hbi)
              else 0)
          (fun w lo hi _ hlo_hi hhi_nc => by
            have hsz_e : (chunks.extract lo hi).size = hi - lo := by
              rw [Array.size_extract]; omega
            have hsub := msmWindowPrepacked_spec baseBytes bases scalars (chunks.extract lo hi)
              (fun t => bounds (lo + t)) c' w hc2 hc63
              (by
                rw [hsz_e, show lo + (hi - lo) = hi by omega]
                exact le_trans (hbounds_mono hi chunks.size hhi_nc (Nat.le_refl _))
                  (hbn_eq ▸ Nat.min_le_left _ _))
              (by
                rw [hsz_e, show lo + (hi - lo) = hi by omega]
                exact le_trans (hbounds_mono hi chunks.size hhi_nc (Nat.le_refl _))
                  (hbn_eq ▸ Nat.min_le_right _ _))
              (by
                rw [hsz_e, show lo + (hi - lo) = hi by omega]
                have hle := hbounds_mono hi chunks.size hhi_nc (Nat.le_refl _)
                have hmul : bounds hi * 64 ≤ bounds chunks.size * 64 := Nat.mul_le_mul_right 64 hle
                omega)
              hb_on hbase
              (fun t ht => by
                rw [hsz_e] at ht
                have hlt_nc : lo + t < chunks.size := by omega
                have hget_e : (chunks.extract lo hi)[t]'(by rw [hsz_e]; exact ht) = chunks[lo + t] := by
                  rw [Array.getElem_extract]
                rw [hget_e]
                have hlt := hchunks (lo + t) hlt_nc
                simpa [Nat.add_assoc] using ⟨Nat.le_of_lt hlt.1, hlt.2⟩)
            obtain ⟨hon_s, hval_s⟩ := hsub
            refine ⟨hon_s, ?_⟩
            rw [hval_s, hsz_e, Nat.add_zero, show lo + (hi - lo) = hi by omega]
            exact (sum_Ico_chunk_telescope bounds
              (fun i => if hbi : i < bases.size then
                signedDigitInt scalars[i]!.toLimbs4 c' w • bases[i].toWeierstrass (hb_on i hbi)
              else 0)
              lo hi (fun t _ ht => Nat.le_of_lt (hchunks t (by omega)).1) (Nat.le_of_lt hlo_hi)).symm)
        obtain ⟨hsz, hget⟩ := hsplit
        refine combine_recombine_pallas bases scalars c' splitSums hc2 hc63 hb_on hsz ?_
        intro w hw
        obtain ⟨hon_w, hval_w⟩ := hget w hw
        refine ⟨hon_w, ?_⟩
        rw [hval_w, ← Nat.Ico_zero_eq_range,
          sum_Ico_chunk_telescope bounds _ 0 chunks.size
            (fun t _ ht => Nat.le_of_lt (hchunks t ht).1) (Nat.zero_le _),
          hb0_eq, hbn_eq]

theorem msmPrepacked_isOnCurve (bases : Array Affine) (scalars : Array VestaFp)
    (hUS : min bases.size scalars.size * 64 < USize.size)
    (hb_on : ∀ i (hi : i < bases.size), bases[i].isOnCurve = true) :
    (msmPrepacked (packBases bases) scalars).isOnCurve = true :=
  (msmPrepacked_spec_of_match (packBases bases) bases scalars hUS hb_on (packBases_spec bases)).1

theorem msmPrepacked_toWeierstrass (bases : Array Affine) (scalars : Array VestaFp)
    (hUS : min bases.size scalars.size * 64 < USize.size)
    (hb_on : ∀ i (hi : i < bases.size), bases[i].isOnCurve = true) :
    (msmPrepacked (packBases bases) scalars).toWeierstrass
      (msmPrepacked_isOnCurve bases scalars hUS hb_on) =
      msmSpecSum bases scalars hb_on :=
  (msmPrepacked_spec_of_match (packBases bases) bases scalars hUS hb_on (packBases_spec bases)).2

/-- `msmPrepacked (packBases bases) scalars` and `msm bases scalars` represent the exact same
affine point on Pallas. -/
theorem msmPrepacked_toAffine_eq_msm (bases : Array Affine) (scalars : Array VestaFp)
    (hUS : min bases.size scalars.size * 64 < USize.size)
    (hb_on : ∀ i (hi : i < bases.size), bases[i].isOnCurve = true) :
    (msmPrepacked (packBases bases) scalars).toAffine = (msm bases scalars).toAffine := by
  have h1 := msmPrepacked_isOnCurve bases scalars hUS hb_on
  have h2 := msm_isOnCurve bases scalars hUS hb_on
  exact Affine.toWeierstrass_injective (Jacobian.isOnCurve_toAffine h1) (Jacobian.isOnCurve_toAffine h2)
    (by rw [Jacobian.toWeierstrass_toAffine _ h1, Jacobian.toWeierstrass_toAffine _ h2,
      msmPrepacked_toWeierstrass bases scalars hUS hb_on, msm_toWeierstrass bases scalars hUS hb_on])

theorem msmPrepacked_eq_msm (bases : Array Affine) (scalars : Array VestaFp)
    (hUS : min bases.size scalars.size * 64 < USize.size)
    (hb_on : ∀ i (hi : i < bases.size), bases[i].isOnCurve = true) :
    (msmPrepacked (packBases bases) scalars).eq (msm bases scalars) = true :=
  (Jacobian.eq_iff_toAffine _ _).mpr (msmPrepacked_toAffine_eq_msm bases scalars hUS hb_on)

theorem msmSeqWithWindowChecked_eq (c : Nat) (bases : Array Affine) (scalars : Array VestaFp)
    (hle : scalars.size ≤ bases.size) :
    msmSeqWithWindowChecked c bases scalars = .ok (msmSeqWithWindow c bases scalars) := by
  unfold msmSeqWithWindowChecked
  have hng : ¬(scalars.size > bases.size) := Nat.not_lt.mpr hle
  simp only [hng, ↓reduceIte]; rfl

theorem msmWithWindowChecked_eq (c : Nat) (bases : Array Affine) (scalars : Array VestaFp)
    (hle : scalars.size ≤ bases.size) :
    msmWithWindowChecked c bases scalars = .ok (msmWithWindow c bases scalars) := by
  unfold msmWithWindowChecked
  have hng : ¬(scalars.size > bases.size) := Nat.not_lt.mpr hle
  simp only [hng, ↓reduceIte]; rfl

theorem msmChecked_eq (bases : Array Affine) (scalars : Array VestaFp)
    (hle : scalars.size ≤ bases.size) :
    msmChecked bases scalars = .ok (msm bases scalars) := by
  unfold msmChecked
  have hng : ¬(scalars.size > bases.size) := Nat.not_lt.mpr hle
  simp only [hng, ↓reduceIte]; rfl

theorem msmPrepackedChecked_eq (bases : Array Affine) (scalars : Array VestaFp)
    (hle : scalars.size ≤ bases.size) :
    msmPrepackedChecked (packBases bases) scalars = .ok (msmPrepacked (packBases bases) scalars) := by
  unfold msmPrepackedChecked
  have hsz : (packBases bases).size = bases.size * 64 := packBases_size bases
  have hmod : ((packBases bases).size % 64 != 0) = false := by
    have : (packBases bases).size % 64 = 0 := by rw [hsz]; omega
    simp [this]
  have hdiv : (packBases bases).size / 64 = bases.size := by rw [hsz]; omega
  have hng : ¬(scalars.size > bases.size) := Nat.not_lt.mpr hle
  simp only [hmod, Bool.false_eq_true, ↓reduceIte, hdiv, hng]; rfl

/-! ### 5.5 `Pallas` Pedersen commitment correctness & homomorphism -/

/-- Validity invariant for `Pallas.GeneratorParams`: all message generators `gens` and the blinding
generator `h` lie on Pallas, and if `packedBases` has length `gens.size * 64` (activating the
`msmPrepacked` fast path in `commit`), it matches `packBases gens`. -/
def GeneratorParams.Valid (params : GeneratorParams) : Prop :=
  (∀ i (hi : i < params.gens.size), params.gens[i].isOnCurve = true) ∧
  params.h.isOnCurve = true ∧
  (params.packedBases.size = params.gens.size * 64 → params.packedBases = packBases params.gens)

theorem GeneratorParams.valid_of_packBases (params : GeneratorParams)
    (hgens : ∀ i (hi : i < params.gens.size), params.gens[i].isOnCurve = true)
    (hh : params.h.isOnCurve = true)
    (hp : params.packedBases = packBases params.gens) :
    params.Valid :=
  ⟨hgens, hh, fun _ => hp⟩

theorem GeneratorParams.valid_of_packBases_beq (params : GeneratorParams)
    (hgens : ∀ i (hi : i < params.gens.size), params.gens[i].isOnCurve = true)
    (hh : params.h.isOnCurve = true)
    (hp : (params.packedBases == packBases params.gens) = true) :
    params.Valid :=
  ⟨hgens, hh, fun _ => beq_iff_eq.mp hp⟩

theorem commit_isOnCurve (params : GeneratorParams) (vals : Array VestaFp)
    (hv : params.Valid) (hlen : vals.size ≤ params.gens.size)
    (hUS : vals.size * 64 < USize.size) :
    (commit params vals).isOnCurve = true := by
  have hmin : min params.gens.size vals.size = vals.size := Nat.min_eq_right hlen
  have hUS' : min params.gens.size vals.size * 64 < USize.size := by rw [hmin]; exact hUS
  unfold commit
  by_cases hp : params.packedBases.size = params.gens.size * 64
  · have hbp : (params.packedBases.size == params.gens.size * 64) = true := beq_iff_eq.mpr hp
    rw [hbp]; simp only [↓reduceIte, hv.2.2 hp]
    exact msmPrepacked_isOnCurve params.gens vals hUS' hv.1
  · have hbp : (params.packedBases.size == params.gens.size * 64) = false := beq_eq_false_iff_ne.mpr hp
    rw [hbp]; simp only [Bool.false_eq_true, ↓reduceIte]
    exact msm_isOnCurve params.gens vals hUS' hv.1

theorem commit_toWeierstrass (params : GeneratorParams) (vals : Array VestaFp)
    (hv : params.Valid) (hlen : vals.size ≤ params.gens.size)
    (hUS : vals.size * 64 < USize.size) :
    (commit params vals).toWeierstrass (commit_isOnCurve params vals hv hlen hUS) =
      ∑ i : Fin vals.size,
        vals[i.val].toNat •
          (params.gens[i.val]'(lt_of_lt_of_le i.isLt hlen)).toWeierstrass
            (hv.1 i.val (lt_of_lt_of_le i.isLt hlen)) := by
  have hmin : min params.gens.size vals.size = vals.size := Nat.min_eq_right hlen
  have hUS' : min params.gens.size vals.size * 64 < USize.size := by rw [hmin]; exact hUS
  have hspec_eq :
      msmSpecSum params.gens vals hv.1 =
        ∑ i : Fin vals.size,
          vals[i.val].toNat •
            (params.gens[i.val]'(lt_of_lt_of_le i.isLt hlen)).toWeierstrass
              (hv.1 i.val (lt_of_lt_of_le i.isLt hlen)) := by
    let f : Nat → (shortWeierstrass Pallas.b).toAffine.Point := fun i =>
      if hi : i < vals.size then
        vals[i].toNat •
          (params.gens[i]'(lt_of_lt_of_le hi hlen)).toWeierstrass
            (hv.1 i (lt_of_lt_of_le hi hlen))
      else 0
    have hfin :
        (∑ i : Fin vals.size,
          vals[i.val].toNat •
            (params.gens[i.val]'(lt_of_lt_of_le i.isLt hlen)).toWeierstrass
              (hv.1 i.val (lt_of_lt_of_le i.isLt hlen))) =
        ∑ i : Fin vals.size, f i.val := by
      apply Finset.sum_congr rfl; intro i _; simp [f, i.isLt]
    rw [msmSpecSum_eq_sum_range, hmin, hfin, Fin.sum_univ_eq_sum_range]
    apply Finset.sum_congr rfl
    intro i hi
    have hilt : i < vals.size := Finset.mem_range.mp hi
    have hig : i < params.gens.size := lt_of_lt_of_le hilt hlen
    simp only [f, hilt, hig, ↓reduceDIte, vestaFp_toLimbs4_toNat_eq]
    rw [getElem!_pos vals i hilt]
  rw [← hspec_eq]
  unfold commit
  by_cases hp : params.packedBases.size = params.gens.size * 64
  · have hbp : (params.packedBases.size == params.gens.size * 64) = true := beq_iff_eq.mpr hp
    have hpeq : params.packedBases = packBases params.gens := hv.2.2 hp
    have hEq : (if (params.packedBases.size == params.gens.size * 64) = true then
        msmPrepacked params.packedBases vals else msm params.gens vals) =
      msmPrepacked (packBases params.gens) vals := by rw [hbp]; simp only [↓reduceIte, hpeq]
    have htw := msmPrepacked_toWeierstrass params.gens vals hUS' hv.1
    simpa only [hEq] using htw
  · have hbp : (params.packedBases.size == params.gens.size * 64) = false := beq_eq_false_iff_ne.mpr hp
    have hEq : (if (params.packedBases.size == params.gens.size * 64) = true then
        msmPrepacked params.packedBases vals else msm params.gens vals) =
      msm params.gens vals := by rw [hbp]; simp only [Bool.false_eq_true, ↓reduceIte]
    have htw := msm_toWeierstrass params.gens vals hUS' hv.1
    simpa only [hEq] using htw

theorem commitBlinded_isOnCurve (params : GeneratorParams) (vals : Array VestaFp) (r : VestaFp)
    (hv : params.Valid) (hlen : vals.size ≤ params.gens.size)
    (hUS : vals.size * 64 < USize.size) :
    (commitBlinded params vals r).isOnCurve = true :=
  Jacobian.isOnCurve_add (commit_isOnCurve params vals hv hlen hUS)
    (Affine.isOnCurve_scalarMul hv.2.1 r)

theorem commitBlinded_toWeierstrass (params : GeneratorParams) (vals : Array VestaFp) (r : VestaFp)
    (hv : params.Valid) (hlen : vals.size ≤ params.gens.size)
    (hUS : vals.size * 64 < USize.size) :
    (commitBlinded params vals r).toWeierstrass (commitBlinded_isOnCurve params vals r hv hlen hUS) =
      (∑ i : Fin vals.size,
        vals[i.val].toNat •
          (params.gens[i.val]'(lt_of_lt_of_le i.isLt hlen)).toWeierstrass
            (hv.1 i.val (lt_of_lt_of_le i.isLt hlen))) +
      r.toNat • params.h.toWeierstrass hv.2.1 := by
  unfold commitBlinded
  rw [Jacobian.toWeierstrass_add (commit_isOnCurve params vals hv hlen hUS)
      (Affine.isOnCurve_scalarMul hv.2.1 r),
    commit_toWeierstrass params vals hv hlen hUS,
    Affine.toWeierstrass_scalarMul]

theorem commitAffine_isOnCurve (params : GeneratorParams) (vals : Array VestaFp)
    (hv : params.Valid) (hlen : vals.size ≤ params.gens.size)
    (hUS : vals.size * 64 < USize.size) :
    (commitAffine params vals).isOnCurve = true :=
  Jacobian.isOnCurve_toAffine (commit_isOnCurve params vals hv hlen hUS)

theorem commitAffine_toWeierstrass (params : GeneratorParams) (vals : Array VestaFp)
    (hv : params.Valid) (hlen : vals.size ≤ params.gens.size)
    (hUS : vals.size * 64 < USize.size) :
    (commitAffine params vals).toWeierstrass (commitAffine_isOnCurve params vals hv hlen hUS) =
      ∑ i : Fin vals.size,
        vals[i.val].toNat •
          (params.gens[i.val]'(lt_of_lt_of_le i.isLt hlen)).toWeierstrass
            (hv.1 i.val (lt_of_lt_of_le i.isLt hlen)) :=
  commit_toWeierstrass params vals hv hlen hUS

theorem commitBlindedAffine_isOnCurve (params : GeneratorParams) (vals : Array VestaFp) (r : VestaFp)
    (hv : params.Valid) (hlen : vals.size ≤ params.gens.size)
    (hUS : vals.size * 64 < USize.size) :
    (commitBlindedAffine params vals r).isOnCurve = true :=
  Jacobian.isOnCurve_toAffine (commitBlinded_isOnCurve params vals r hv hlen hUS)

/-- Exact Pedersen commitment evaluation theorem for `Pallas.commitBlindedAffine` (unconditional,
requiring no curve-order assumption). -/
theorem commitBlindedAffine_toWeierstrass (params : GeneratorParams) (vals : Array VestaFp)
    (r : VestaFp) (hv : params.Valid) (hlen : vals.size ≤ params.gens.size)
    (hUS : vals.size * 64 < USize.size) :
    (commitBlindedAffine params vals r).toWeierstrass
      (commitBlindedAffine_isOnCurve params vals r hv hlen hUS) =
      (∑ i : Fin vals.size,
        vals[i.val].toNat •
          (params.gens[i.val]'(lt_of_lt_of_le i.isLt hlen)).toWeierstrass
            (hv.1 i.val (lt_of_lt_of_le i.isLt hlen))) +
      r.toNat • params.h.toWeierstrass hv.2.1 :=
  commitBlinded_toWeierstrass params vals r hv hlen hUS

/-- Additive homomorphism of `Pallas.commitBlindedAffine`:
`commit(v1 + r · v2, r1 + r · r2) = commit(v1, r1) + r · commit(v2, r2)` in Mathlib's
`(shortWeierstrass Pallas.b).toAffine.Point` group, under the generator order hypotheses
`Pasta.q • G_i = 0` and `Pasta.q • H = 0`. -/
theorem commitBlindedAffine_homomorphic
    (params : GeneratorParams) (v1 v2 vFold : Array VestaFp) (r1 r2 r : VestaFp)
    (hv : params.Valid)
    (heq : v1.size = v2.size)
    (hfold_sz : vFold.size = v1.size)
    (hfold_get : ∀ i (hi : i < v1.size),
      vFold[i]'(hfold_sz ▸ hi) = v1[i] + r * v2[i]'(heq ▸ hi))
    (hlen : v1.size ≤ params.gens.size)
    (hUS : v1.size * 64 < USize.size)
    (hOrderG : ∀ i (hi : i < v1.size),
      Pasta.q • (params.gens[i]'(lt_of_lt_of_le hi hlen)).toWeierstrass
        (hv.1 i (lt_of_lt_of_le hi hlen)) = 0)
    (hOrderH : Pasta.q • params.h.toWeierstrass hv.2.1 = 0) :
    (commitBlindedAffine params vFold (r1 + r * r2)).toWeierstrass
      (commitBlindedAffine_isOnCurve params vFold (r1 + r * r2) hv (hfold_sz ▸ hlen) (hfold_sz ▸ hUS)) =
    (commitBlindedAffine params v1 r1).toWeierstrass
      (commitBlindedAffine_isOnCurve params v1 r1 hv hlen hUS) +
    r.toNat • (commitBlindedAffine params v2 r2).toWeierstrass
      (commitBlindedAffine_isOnCurve params v2 r2 hv (heq ▸ hlen) (heq ▸ hUS)) := by
  rw [commitBlindedAffine_toWeierstrass params vFold (r1 + r * r2) hv (hfold_sz ▸ hlen) (hfold_sz ▸ hUS),
    commitBlindedAffine_toWeierstrass params v1 r1 hv hlen hUS,
    commitBlindedAffine_toWeierstrass params v2 r2 hv (heq ▸ hlen) (heq ▸ hUS)]
  rw [smul_add, Finset.smul_sum]
  have hsum_fold :
      (∑ i : Fin vFold.size,
        vFold[i.val].toNat •
          (params.gens[i.val]'(lt_of_lt_of_le i.isLt (hfold_sz ▸ hlen))).toWeierstrass
            (hv.1 i.val (lt_of_lt_of_le i.isLt (hfold_sz ▸ hlen)))) =
      ∑ i : Fin v1.size,
        (v1[i.val].toNat •
          (params.gens[i.val]'(lt_of_lt_of_le i.isLt hlen)).toWeierstrass
            (hv.1 i.val (lt_of_lt_of_le i.isLt hlen)) +
         r.toNat • (v2[i.val]'(heq ▸ i.isLt)).toNat •
          (params.gens[i.val]'(lt_of_lt_of_le i.isLt hlen)).toWeierstrass
            (hv.1 i.val (lt_of_lt_of_le i.isLt hlen))) := by
    let f1 : Nat → (shortWeierstrass Pallas.b).toAffine.Point := fun i =>
      if hi : i < vFold.size then
        vFold[i].toNat •
          (params.gens[i]'(lt_of_lt_of_le hi (hfold_sz ▸ hlen))).toWeierstrass
            (hv.1 i (lt_of_lt_of_le hi (hfold_sz ▸ hlen)))
      else 0
    let f2 : Nat → (shortWeierstrass Pallas.b).toAffine.Point := fun i =>
      if hi : i < v1.size then
        v1[i].toNat •
          (params.gens[i]'(lt_of_lt_of_le hi hlen)).toWeierstrass
            (hv.1 i (lt_of_lt_of_le hi hlen)) +
        r.toNat • (v2[i]'(heq ▸ hi)).toNat •
          (params.gens[i]'(lt_of_lt_of_le hi hlen)).toWeierstrass
            (hv.1 i (lt_of_lt_of_le hi hlen))
      else 0
    have hl : (∑ i : Fin vFold.size,
        vFold[i.val].toNat •
          (params.gens[i.val]'(lt_of_lt_of_le i.isLt (hfold_sz ▸ hlen))).toWeierstrass
            (hv.1 i.val (lt_of_lt_of_le i.isLt (hfold_sz ▸ hlen)))) =
        ∑ i : Fin vFold.size, f1 i.val :=
      Finset.sum_congr rfl (fun i _ => by simp [f1, i.isLt])
    have hr : (∑ i : Fin v1.size,
        (v1[i.val].toNat •
          (params.gens[i.val]'(lt_of_lt_of_le i.isLt hlen)).toWeierstrass
            (hv.1 i.val (lt_of_lt_of_le i.isLt hlen)) +
         r.toNat • (v2[i.val]'(heq ▸ i.isLt)).toNat •
          (params.gens[i.val]'(lt_of_lt_of_le i.isLt hlen)).toWeierstrass
            (hv.1 i.val (lt_of_lt_of_le i.isLt hlen)))) =
        ∑ i : Fin v1.size, f2 i.val :=
      Finset.sum_congr rfl (fun i _ => by simp [f2, i.isLt])
    rw [hl, hr, Fin.sum_univ_eq_sum_range, Fin.sum_univ_eq_sum_range, hfold_sz]
    apply Finset.sum_congr rfl
    intro i hi
    have hilt : i < v1.size := Finset.mem_range.mp hi
    have hilt' : i < vFold.size := hfold_sz ▸ hilt
    simp only [f1, f2, hilt, hilt', ↓reduceDIte]
    rw [hfold_get i hilt, vestaFp_toNat_add,
      nsmul_mod_eq_of_order_zero (hOrderG i hilt), add_nsmul,
      vestaFp_toNat_mul, nsmul_mod_eq_of_order_zero (hOrderG i hilt), mul_nsmul']
  have hsum_v2 :
      (∑ i : Fin v2.size,
        r.toNat • v2[i.val].toNat •
          (params.gens[i.val]'(lt_of_lt_of_le i.isLt (heq ▸ hlen))).toWeierstrass
            (hv.1 i.val (lt_of_lt_of_le i.isLt (heq ▸ hlen)))) =
      ∑ i : Fin v1.size,
        r.toNat • (v2[i.val]'(heq ▸ i.isLt)).toNat •
          (params.gens[i.val]'(lt_of_lt_of_le i.isLt hlen)).toWeierstrass
            (hv.1 i.val (lt_of_lt_of_le i.isLt hlen)) := by
    let g1 : Nat → (shortWeierstrass Pallas.b).toAffine.Point := fun i =>
      if hi : i < v2.size then
        r.toNat • v2[i].toNat •
          (params.gens[i]'(lt_of_lt_of_le hi (heq ▸ hlen))).toWeierstrass
            (hv.1 i (lt_of_lt_of_le hi (heq ▸ hlen)))
      else 0
    let g2 : Nat → (shortWeierstrass Pallas.b).toAffine.Point := fun i =>
      if hi : i < v1.size then
        r.toNat • (v2[i]'(heq ▸ hi)).toNat •
          (params.gens[i]'(lt_of_lt_of_le hi hlen)).toWeierstrass
            (hv.1 i (lt_of_lt_of_le hi hlen))
      else 0
    have hl : (∑ i : Fin v2.size,
        r.toNat • v2[i.val].toNat •
          (params.gens[i.val]'(lt_of_lt_of_le i.isLt (heq ▸ hlen))).toWeierstrass
            (hv.1 i.val (lt_of_lt_of_le i.isLt (heq ▸ hlen)))) =
        ∑ i : Fin v2.size, g1 i.val :=
      Finset.sum_congr rfl (fun i _ => by simp [g1, i.isLt])
    have hr : (∑ i : Fin v1.size,
        r.toNat • (v2[i.val]'(heq ▸ i.isLt)).toNat •
          (params.gens[i.val]'(lt_of_lt_of_le i.isLt hlen)).toWeierstrass
            (hv.1 i.val (lt_of_lt_of_le i.isLt hlen))) =
        ∑ i : Fin v1.size, g2 i.val :=
      Finset.sum_congr rfl (fun i _ => by simp [g2, i.isLt])
    rw [hl, hr, Fin.sum_univ_eq_sum_range, Fin.sum_univ_eq_sum_range, ← heq]
    apply Finset.sum_congr rfl
    intro i hi
    have hilt : i < v1.size := Finset.mem_range.mp hi
    have hilt2 : i < v2.size := heq ▸ hilt
    simp only [g1, g2, hilt, hilt2, ↓reduceDIte]
  have hblind :
      (r1 + r * r2).toNat • params.h.toWeierstrass hv.2.1 =
        r1.toNat • params.h.toWeierstrass hv.2.1 +
        r.toNat • r2.toNat • params.h.toWeierstrass hv.2.1 := by
    rw [vestaFp_toNat_add, nsmul_mod_eq_of_order_zero hOrderH, add_nsmul,
      vestaFp_toNat_mul, nsmul_mod_eq_of_order_zero hOrderH, mul_nsmul']
  rw [hsum_fold, Finset.sum_add_distrib, hsum_v2, hblind]
  abel

/-- Runtime `Affine` equality form of `commitBlindedAffine_homomorphic`. -/
theorem commitBlindedAffine_homomorphic_affine
    (params : GeneratorParams) (v1 v2 vFold : Array VestaFp) (r1 r2 r : VestaFp)
    (hv : params.Valid)
    (heq : v1.size = v2.size)
    (hfold_sz : vFold.size = v1.size)
    (hfold_get : ∀ i (hi : i < v1.size),
      vFold[i]'(hfold_sz ▸ hi) = v1[i] + r * v2[i]'(heq ▸ hi))
    (hlen : v1.size ≤ params.gens.size)
    (hUS : v1.size * 64 < USize.size)
    (hOrderG : ∀ i (hi : i < v1.size),
      Pasta.q • (params.gens[i]'(lt_of_lt_of_le hi hlen)).toWeierstrass
        (hv.1 i (lt_of_lt_of_le hi hlen)) = 0)
    (hOrderH : Pasta.q • params.h.toWeierstrass hv.2.1 = 0) :
    commitBlindedAffine params vFold (r1 + r * r2) =
      ((commitBlindedAffine params v1 r1).toJacobian.add
        ((commitBlindedAffine params v2 r2).scalarMul r)).toAffine := by
  have hc1 := commitBlindedAffine_isOnCurve params v1 r1 hv hlen hUS
  have hc2 := commitBlindedAffine_isOnCurve params v2 r2 hv (heq ▸ hlen) (heq ▸ hUS)
  have hcf := commitBlindedAffine_isOnCurve params vFold (r1 + r * r2) hv
    (hfold_sz ▸ hlen) (hfold_sz ▸ hUS)
  have hrhs_on : ((commitBlindedAffine params v1 r1).toJacobian.add
      ((commitBlindedAffine params v2 r2).scalarMul r)).isOnCurve = true :=
    Jacobian.isOnCurve_add (Jacobian.isOnCurve_ofAffine hc1) (Affine.isOnCurve_scalarMul hc2 r)
  apply Affine.toWeierstrass_injective hcf (Jacobian.isOnCurve_toAffine hrhs_on)
  rw [Jacobian.toWeierstrass_toAffine _ hrhs_on,
    Jacobian.toWeierstrass_add (Jacobian.isOnCurve_ofAffine hc1) (Affine.isOnCurve_scalarMul hc2 r),
    Affine.toWeierstrass_scalarMul hc2]
  have hof : (commitBlindedAffine params v1 r1).toJacobian.toWeierstrass
      (Jacobian.isOnCurve_ofAffine hc1) =
      (commitBlindedAffine params v1 r1).toWeierstrass hc1 := by
    change (commitBlindedAffine params v1 r1).toJacobian.toAffine.toWeierstrass _ = _
    simp only [Jacobian.toAffine_ofAffine hc1]
  rw [hof]
  exact commitBlindedAffine_homomorphic params v1 v2 vFold r1 r2 r hv heq hfold_sz hfold_get
    hlen hUS hOrderG hOrderH

/-- Corollary of `commitBlindedAffine_homomorphic` given a uniform curve-order hypothesis
`∀ P, Pasta.q • P = 0` on `(shortWeierstrass Pallas.b).toAffine.Point`. -/
theorem commitBlindedAffine_homomorphic_of_order
    (params : GeneratorParams) (v1 v2 vFold : Array VestaFp) (r1 r2 r : VestaFp)
    (hv : params.Valid)
    (heq : v1.size = v2.size)
    (hfold_sz : vFold.size = v1.size)
    (hfold_get : ∀ i (hi : i < v1.size),
      vFold[i]'(hfold_sz ▸ hi) = v1[i] + r * v2[i]'(heq ▸ hi))
    (hlen : v1.size ≤ params.gens.size)
    (hUS : v1.size * 64 < USize.size)
    (hOrder : ∀ P : (shortWeierstrass Pallas.b).toAffine.Point, Pasta.q • P = 0) :
    (commitBlindedAffine params vFold (r1 + r * r2)).toWeierstrass
      (commitBlindedAffine_isOnCurve params vFold (r1 + r * r2) hv (hfold_sz ▸ hlen) (hfold_sz ▸ hUS)) =
    (commitBlindedAffine params v1 r1).toWeierstrass
      (commitBlindedAffine_isOnCurve params v1 r1 hv hlen hUS) +
    r.toNat • (commitBlindedAffine params v2 r2).toWeierstrass
      (commitBlindedAffine_isOnCurve params v2 r2 hv (heq ▸ hlen) (heq ▸ hUS)) :=
  commitBlindedAffine_homomorphic params v1 v2 vFold r1 r2 r hv heq hfold_sz hfold_get
    hlen hUS (fun _ _ => hOrder _) (hOrder _)

theorem commitChecked_eq (params : GeneratorParams) (vals : Array VestaFp)
    (hv : params.Valid) (hlen : vals.size ≤ params.gens.size) :
    commitChecked params vals = .ok (commit params vals) := by
  unfold commitChecked commit
  have hng : ¬(vals.size > params.gens.size) := Nat.not_lt.mpr hlen
  simp only [hng, ↓reduceIte]
  by_cases hp : params.packedBases.size = params.gens.size * 64
  · have hbp : (params.packedBases.size == params.gens.size * 64) = true := beq_iff_eq.mpr hp
    rw [hbp]; simp only [↓reduceIte, hv.2.2 hp]
    exact msmPrepackedChecked_eq params.gens vals hlen
  · have hbp : (params.packedBases.size == params.gens.size * 64) = false := beq_eq_false_iff_ne.mpr hp
    rw [hbp]; simp only [Bool.false_eq_true, ↓reduceIte]
    exact msmChecked_eq params.gens vals hlen

theorem commitBlindedChecked_eq (params : GeneratorParams) (vals : Array VestaFp) (r : VestaFp)
    (hv : params.Valid) (hlen : vals.size ≤ params.gens.size) :
    commitBlindedChecked params vals r = .ok (commitBlinded params vals r) := by
  unfold commitBlindedChecked commitBlinded
  rw [commitChecked_eq params vals hv hlen]
  rfl

theorem commitAffineChecked_eq (params : GeneratorParams) (vals : Array VestaFp)
    (hv : params.Valid) (hlen : vals.size ≤ params.gens.size) :
    commitAffineChecked params vals = .ok (commitAffine params vals) := by
  unfold commitAffineChecked commitAffine
  rw [commitChecked_eq params vals hv hlen]
  rfl

theorem commitBlindedAffineChecked_eq (params : GeneratorParams) (vals : Array VestaFp)
    (r : VestaFp) (hv : params.Valid) (hlen : vals.size ≤ params.gens.size) :
    commitBlindedAffineChecked params vals r = .ok (commitBlindedAffine params vals r) := by
  unfold commitBlindedAffineChecked commitBlindedAffine
  rw [commitBlindedChecked_eq params vals r hv hlen]
  rfl

end Pallas

/-! ## Section 6: `Lurk.Vesta` `FlatXYZZ`, MSM, and Pedersen proofs -/

namespace Vesta

open Lurk.MSM

/-! ### 6.1 `Vesta.FlatXYZZ` group-law equivalence -/

namespace FlatXYZZ

/-- Construct a `Vesta.FlatXYZZ` from four canonical `VestaFp` coordinates `(X, Y, ZZ, ZZZ)`. -/
def ofFp (X Y ZZ ZZZ : VestaFp) : FlatXYZZ :=
  ⟨X.val.l0, X.val.l1, X.val.l2, X.val.l3,
   Y.val.l0, Y.val.l1, Y.val.l2, Y.val.l3,
   ZZ.val.l0, ZZ.val.l1, ZZ.val.l2, ZZ.val.l3,
   ZZZ.val.l0, ZZZ.val.l1, ZZZ.val.l2, ZZZ.val.l3⟩

private abbrev ofQuad (t : VestaFp × VestaFp × VestaFp × VestaFp) : FlatXYZZ :=
  ofFp t.1 t.2.1 t.2.2.1 t.2.2.2

private theorem limbs4_eta (v : Limbs4) : (⟨v.l0, v.l1, v.l2, v.l3⟩ : Limbs4) = v := by
  cases v; rfl

private theorem vestaFp_or_zero_iff (a : VestaFp) :
    ((a.val.l0 ||| a.val.l1 ||| a.val.l2 ||| a.val.l3) == 0) = true ↔ a = 0 :=
  VestaFp.limbs4IsZero_val_iff a

/-- Valid `Vesta.FlatXYZZ` invariant: canonical `VestaFp` limbs `(X, Y, ZZ, ZZZ)` satisfying
`ZZ = Z²`, `ZZZ = Z³`, and on-curve `(X / ZZ, Y / ZZZ)`. -/
def Valid (p : FlatXYZZ) : Prop :=
  ∃ X Y ZZ ZZZ : VestaFp, p = ofFp X Y ZZ ZZZ ∧ xyzzValid Vesta.b X Y ZZ ZZZ

theorem inf_eq_ofFp : FlatXYZZ.inf = ofFp 0 0 0 0 := rfl

theorem valid_inf : FlatXYZZ.inf.Valid :=
  ⟨0, 0, 0, 0, inf_eq_ofFp, xyzzValid_inf Vesta.b⟩

theorem isInf_ofFp_iff (X Y ZZ ZZZ : VestaFp) :
    (ofFp X Y ZZ ZZZ).isInf = true ↔ ZZ = 0 := by
  have h : (ofFp X Y ZZ ZZZ).isInf = limbs4IsZero ZZ.val := by
    cases ZZ with | mk v hlt => cases v; rfl
  rw [h, VestaFp.limbs4IsZero_val_iff]

private theorem fAdd_val (a b : VestaFp) : fAdd a.val b.val = (a + b).val := rfl
private theorem fSub_val (a b : VestaFp) : fSub a.val b.val = (a - b).val := rfl
private theorem fMul_val (a b : VestaFp) : fMul a.val b.val = (a * b).val := rfl
private theorem fDbl_val (a : VestaFp) : fDbl a.val = (a + a).val := rfl
private theorem fSqr_val (a : VestaFp) : fSqr a.val = (a * a).val :=
  congrArg VestaFp.val (VestaFp.sqr_eq_mul a)
private theorem fIsZero_val_iff (a : VestaFp) : fIsZero a.val = true ↔ a = 0 :=
  VestaFp.limbs4IsZero_val_iff a

private theorem ite_ofQuad_congr {c : Prop} {d1 d2 : Decidable c}
    {a1 b1 : FlatXYZZ} {a2 b2 : VestaFp × VestaFp × VestaFp × VestaFp}
    (ha : a1 = ofQuad a2) (hb : b1 = ofQuad b2) :
    @ite _ c d1 a1 b1 = ofQuad (@ite _ c d2 a2 b2) := by
  by_cases h : c <;> simp only [h, ↓reduceIte, ha, hb]

private theorem double_ofFp (X Y ZZ ZZZ : VestaFp) :
    (ofFp X Y ZZ ZZZ).double = ofQuad (xyzzDouble X Y ZZ ZZZ) := by
  unfold FlatXYZZ.double xyzzDouble
  dsimp (config := { zeta := false }) only [ofFp]
  have hcond_iff :
      ((ZZ.val.l0 ||| ZZ.val.l1 ||| ZZ.val.l2 ||| ZZ.val.l3) == 0 ||
       (Y.val.l0 ||| Y.val.l1 ||| Y.val.l2 ||| Y.val.l3) == 0) = true ↔
      ZZ = 0 ∨ Y = 0 := by
    rw [Bool.or_eq_true, vestaFp_or_zero_iff ZZ, vestaFp_or_zero_iff Y]
  by_cases hcond : ZZ = 0 ∨ Y = 0
  · have hb : ((ZZ.val.l0 ||| ZZ.val.l1 ||| ZZ.val.l2 ||| ZZ.val.l3) == 0 ||
       (Y.val.l0 ||| Y.val.l1 ||| Y.val.l2 ||| Y.val.l3) == 0) = true := hcond_iff.mpr hcond
    rw [hb]; simp (config := { zeta := false }) only [hcond, ↓reduceIte, ofQuad, inf_eq_ofFp]
  · have hb : ((ZZ.val.l0 ||| ZZ.val.l1 ||| ZZ.val.l2 ||| ZZ.val.l3) == 0 ||
       (Y.val.l0 ||| Y.val.l1 ||| Y.val.l2 ||| Y.val.l3) == 0) = false :=
      Bool.eq_false_iff.mpr (fun h => hcond (hcond_iff.mp h))
    rw [hb]; simp (config := { zeta := false }) only [hcond, Bool.false_eq_true, ↓reduceIte]
    dsimp only [ofFp, ofQuad]
    simp only [limbs4_eta, fAdd_val, fSub_val, fMul_val, fDbl_val, fSqr_val]

private theorem addMixed_ofFp (X Y ZZ ZZZ qx qy : VestaFp) (isNeg : Bool) :
    (ofFp X Y ZZ ZZZ).addMixed
      qx.val.l0 qx.val.l1 qx.val.l2 qx.val.l3
      qy.val.l0 qy.val.l1 qy.val.l2 qy.val.l3 isNeg =
    ofQuad (xyzzAddMixed X Y ZZ ZZZ qx qy isNeg) := by
  unfold FlatXYZZ.addMixed xyzzAddMixed
  dsimp (config := { zeta := false }) only [ofFp]
  have hqy'_val :
      (if isNeg then Limbs4.negMod Pasta.qLimbs qy.val else qy.val) =
        (if isNeg then -qy else qy).val := by
    cases isNeg <;> rfl
  by_cases hZZ0 : ZZ = 0
  · have hb : ((ZZ.val.l0 ||| ZZ.val.l1 ||| ZZ.val.l2 ||| ZZ.val.l3) == 0) = true :=
      (vestaFp_or_zero_iff ZZ).mpr hZZ0
    dsimp only [ofQuad]
    rw [hb]; simp only [hZZ0, ↓reduceIte, limbs4_eta, hqy'_val]
    rfl
  · have hb : ((ZZ.val.l0 ||| ZZ.val.l1 ||| ZZ.val.l2 ||| ZZ.val.l3) == 0) = false :=
      Bool.eq_false_iff.mpr (fun h => hZZ0 ((vestaFp_or_zero_iff ZZ).mp h))
    dsimp only [ofQuad]
    rw [hb]; simp only [hZZ0, Bool.false_eq_true, ↓reduceIte, limbs4_eta, hqy'_val,
      fSub_val, fMul_val, fDbl_val, fSqr_val]
    set pQy' : VestaFp := if isNeg then -qy else qy
    set pL : VestaFp := qx * ZZ - X
    set rL : VestaFp := pQy' * ZZZ - Y
    by_cases hp0 : pL = 0
    · have hpb : fIsZero pL.val = true := (fIsZero_val_iff pL).mpr hp0
      rw [hpb]; simp only [hp0, ↓reduceIte]
      by_cases hr0 : rL = 0
      · have hrb : fIsZero rL.val = true := (fIsZero_val_iff rL).mpr hr0
        rw [hrb]; simp only [hr0, ↓reduceIte]
        exact double_ofFp X Y ZZ ZZZ
      · have hrb : fIsZero rL.val = false := Bool.eq_false_iff.mpr (fun h => hr0 ((fIsZero_val_iff rL).mp h))
        rw [hrb]; simp only [hr0, Bool.false_eq_true, ↓reduceIte, inf_eq_ofFp]
    · have hpb : fIsZero pL.val = false := Bool.eq_false_iff.mpr (fun h => hp0 ((fIsZero_val_iff pL).mp h))
      rw [hpb]; simp only [hp0, Bool.false_eq_true, ↓reduceIte, ofFp]

private theorem add_ofFp (X1 Y1 ZZ1 ZZZ1 X2 Y2 ZZ2 ZZZ2 : VestaFp) :
    (ofFp X1 Y1 ZZ1 ZZZ1).add (ofFp X2 Y2 ZZ2 ZZZ2) =
    ofQuad (xyzzAdd X1 Y1 ZZ1 ZZZ1 X2 Y2 ZZ2 ZZZ2) := by
  unfold FlatXYZZ.add xyzzAdd
  by_cases hZZ2_0 : ZZ2 = 0
  · have hb2 : (ofFp X2 Y2 ZZ2 ZZZ2).isInf = true := (isInf_ofFp_iff ..).mpr hZZ2_0
    rw [hb2]; simp (config := { zeta := false }) only [hZZ2_0, ↓reduceIte, ofQuad]
  · have hb2 : (ofFp X2 Y2 ZZ2 ZZZ2).isInf = false :=
      Bool.eq_false_iff.mpr (fun h => hZZ2_0 ((isInf_ofFp_iff ..).mp h))
    rw [hb2]; simp (config := { zeta := false }) only [hZZ2_0, Bool.false_eq_true, ↓reduceIte]
    dsimp (config := { zeta := false }) only [ofFp]
    by_cases hZZ1_0 : ZZ1 = 0
    · have hb1 : ((ZZ1.val.l0 ||| ZZ1.val.l1 ||| ZZ1.val.l2 ||| ZZ1.val.l3) == 0) = true :=
        (vestaFp_or_zero_iff ZZ1).mpr hZZ1_0
      dsimp only [ofQuad]
      simp (config := { zeta := false }) only [hb1, ↓reduceIte]
      simp only [hZZ1_0, ↓reduceIte, ofFp]
    · have hb1 : ((ZZ1.val.l0 ||| ZZ1.val.l1 ||| ZZ1.val.l2 ||| ZZ1.val.l3) == 0) = false :=
        Bool.eq_false_iff.mpr (fun h => hZZ1_0 ((vestaFp_or_zero_iff ZZ1).mp h))
      dsimp only [ofQuad]
      simp (config := { zeta := false }) only [hb1, Bool.false_eq_true, ↓reduceIte]
      simp only [hZZ1_0, ↓reduceIte, limbs4_eta,
        fSub_val, fMul_val, fDbl_val, fSqr_val]
      set u1 : VestaFp := X1 * ZZ2
      set s1 : VestaFp := Y1 * ZZZ2
      set pL : VestaFp := X2 * ZZ1 - u1
      set rL : VestaFp := Y2 * ZZZ1 - s1
      by_cases hp0 : pL = 0
      · have hpb : fIsZero pL.val = true := (fIsZero_val_iff pL).mpr hp0
        rw [hpb]; simp only [hp0, ↓reduceIte]
        by_cases hr0 : rL = 0
        · have hrb : fIsZero rL.val = true := (fIsZero_val_iff rL).mpr hr0
          rw [hrb]; simp only [hr0, ↓reduceIte]
          exact double_ofFp X1 Y1 ZZ1 ZZZ1
        · have hrb : fIsZero rL.val = false := Bool.eq_false_iff.mpr (fun h => hr0 ((fIsZero_val_iff rL).mp h))
          rw [hrb]; simp only [hr0, Bool.false_eq_true, ↓reduceIte, inf_eq_ofFp]
      · have hpb : fIsZero pL.val = false := Bool.eq_false_iff.mpr (fun h => hp0 ((fIsZero_val_iff pL).mp h))
        rw [hpb]; simp only [hp0, Bool.false_eq_true, ↓reduceIte, ofFp]

/-- Under canonical limbs `ofFp X Y ZZ ZZZ`, all three `Limbs4.lt ... Pasta.qLimbs` guards in
`FlatXYZZ.toJacobian` hold (proving the AUD-37 fallback branch is unreachable) and `toJacobian`
equals `Jacobian.mkFp (X·ZZ²) (Y·ZZZ²) ZZZ` (or `Jacobian.inf` when `ZZ = 0`). -/
theorem toJacobian_ofFp (X Y ZZ ZZZ : VestaFp) :
    (ofFp X Y ZZ ZZZ).toJacobian =
      let r := xyzzToJac X Y ZZ ZZZ
      Jacobian.mkFp r.1 r.2.1 r.2.2 := by
  unfold FlatXYZZ.toJacobian xyzzToJac
  by_cases hZZ0 : ZZ = 0
  · have hb : (ofFp X Y ZZ ZZZ).isInf = true := (isInf_ofFp_iff ..).mpr hZZ0
    rw [hb]
    simp only [hZZ0, ↓reduceIte]
    rfl
  · have hb : (ofFp X Y ZZ ZZZ).isInf = false :=
      Bool.eq_false_iff.mpr (fun h => hZZ0 ((isInf_ofFp_iff ..).mp h))
    simp only [hb, Bool.false_eq_true, hZZ0, ↓reduceIte]
    have hxL : (⟨(ofFp X Y ZZ ZZZ).x0, (ofFp X Y ZZ ZZZ).x1, (ofFp X Y ZZ ZZZ).x2, (ofFp X Y ZZ ZZZ).x3⟩ : Limbs4) = X.val := by
      cases X with | mk v _ => cases v; rfl
    have hyL : (⟨(ofFp X Y ZZ ZZZ).y0, (ofFp X Y ZZ ZZZ).y1, (ofFp X Y ZZ ZZZ).y2, (ofFp X Y ZZ ZZZ).y3⟩ : Limbs4) = Y.val := by
      cases Y with | mk v _ => cases v; rfl
    have hzzL : (⟨(ofFp X Y ZZ ZZZ).zz0, (ofFp X Y ZZ ZZZ).zz1, (ofFp X Y ZZ ZZZ).zz2, (ofFp X Y ZZ ZZZ).zz3⟩ : Limbs4) = ZZ.val := by
      cases ZZ with | mk v _ => cases v; rfl
    have hzzzL : (⟨(ofFp X Y ZZ ZZZ).zzz0, (ofFp X Y ZZ ZZZ).zzz1, (ofFp X Y ZZ ZZZ).zzz2, (ofFp X Y ZZ ZZZ).zzz3⟩ : Limbs4) = ZZZ.val := by
      cases ZZZ with | mk v _ => cases v; rfl
    simp only [hxL, hyL, hzzL, hzzzL, fSqr_val, fMul_val]
    have hltX : Limbs4.lt (X * (ZZ * ZZ)).val Pasta.qLimbs = true :=
      (Limbs4.lt_iff _ _).mpr (Pasta.qLimbs_toNat.symm ▸ (X * (ZZ * ZZ)).isLt)
    have hltY : Limbs4.lt (Y * (ZZZ * ZZZ)).val Pasta.qLimbs = true :=
      (Limbs4.lt_iff _ _).mpr (Pasta.qLimbs_toNat.symm ▸ (Y * (ZZZ * ZZZ)).isLt)
    have hltZ : Limbs4.lt ZZZ.val Pasta.qLimbs = true :=
      (Limbs4.lt_iff _ _).mpr (Pasta.qLimbs_toNat.symm ▸ ZZZ.isLt)
    simp only [hltX, hltY, hltZ, ↓reduceDIte]

theorem isOnCurve_toJacobian {p : FlatXYZZ} (hp : p.Valid) :
    p.toJacobian.isOnCurve = true := by
  rcases hp with ⟨X, Y, ZZ, ZZZ, rfl, hval⟩
  rw [toJacobian_ofFp, Jacobian.isOnCurve_iff, Jacobian.mkFp_x, Jacobian.mkFp_y, Jacobian.mkFp_z]
  exact (xyzzToJac_spec X Y ZZ ZZZ hval).2

/-- Map a valid `Vesta.FlatXYZZ` point to Mathlib's `(shortWeierstrass Vesta.b).toAffine.Point`. -/
def toWeierstrass (p : FlatXYZZ) (hp : p.Valid) :
    (shortWeierstrass Vesta.b).toAffine.Point :=
  p.toJacobian.toWeierstrass (isOnCurve_toJacobian hp)

@[simp] theorem toWeierstrass_toJacobian (p : FlatXYZZ) (hp : p.Valid) :
    p.toJacobian.toWeierstrass (isOnCurve_toJacobian hp) = p.toWeierstrass hp := rfl

private theorem toWeierstrass_ofFp_eq (X Y ZZ ZZZ : VestaFp) (hval : xyzzValid Vesta.b X Y ZZ ZZZ) :
    (ofFp X Y ZZ ZZZ).toWeierstrass ⟨X, Y, ZZ, ZZZ, rfl, hval⟩ =
      toWeierstrassPoint Pasta.three_lt_q Vesta.b_ne_zero (xyzzToCurvePoint X Y ZZ ZZZ) hval.2 := by
  unfold toWeierstrass Jacobian.toWeierstrass Affine.toWeierstrass
  have hcp : (ofFp X Y ZZ ZZZ).toJacobian.toAffine.toCurvePoint = xyzzToCurvePoint X Y ZZ ZZZ := by
    rw [Jacobian.toCurvePoint_toAffine, toJacobian_ofFp, Jacobian.mkFp_x, Jacobian.mkFp_y,
      Jacobian.mkFp_z]
    exact (xyzzToJac_spec X Y ZZ ZZZ hval).1
  simp only [hcp]

@[simp] theorem toWeierstrass_inf :
    FlatXYZZ.inf.toWeierstrass valid_inf = 0 := by
  unfold toWeierstrass
  have h : FlatXYZZ.inf.toJacobian = Jacobian.inf := by simp [FlatXYZZ.toJacobian, FlatXYZZ.isInf, FlatXYZZ.inf]
  simp only [h, Jacobian.toWeierstrass_inf]

theorem toWeierstrass_eq_zero_of_isInf {p : FlatXYZZ} (hp : p.Valid) (hinf : p.isInf = true) :
    p.toWeierstrass hp = 0 := by
  unfold toWeierstrass
  have h : p.toJacobian = Jacobian.inf := by simp [FlatXYZZ.toJacobian, hinf]
  simp only [h, Jacobian.toWeierstrass_inf]

theorem valid_double {p : FlatXYZZ} (hp : p.Valid) : p.double.Valid := by
  rcases hp with ⟨X, Y, ZZ, ZZZ, rfl, hval⟩
  rw [double_ofFp]
  exact ⟨_, _, _, _, rfl, (xyzzDouble_spec Pasta.three_lt_q X Y ZZ ZZZ hval).1⟩

theorem toWeierstrass_double {p : FlatXYZZ} (hp : p.Valid) :
    p.double.toWeierstrass (valid_double hp) = p.toWeierstrass hp + p.toWeierstrass hp := by
  rcases hp with ⟨X, Y, ZZ, ZZZ, rfl, hval⟩
  have hspec := xyzzDouble_spec Pasta.three_lt_q X Y ZZ ZZZ hval
  have h1 : (ofFp X Y ZZ ZZZ).double = ofQuad (xyzzDouble X Y ZZ ZZZ) := double_ofFp X Y ZZ ZZZ
  have h2 : (ofQuad (xyzzDouble X Y ZZ ZZZ)).toWeierstrass ⟨_, _, _, _, rfl, hspec.1⟩ =
      toWeierstrassPoint Pasta.three_lt_q Vesta.b_ne_zero (pointDouble (xyzzToCurvePoint X Y ZZ ZZZ))
        (onCurve_pointDouble hval.2) := by
    rw [toWeierstrass_ofFp_eq _ _ _ _ hspec.1]
    simp only [hspec.2]
  simp only [h1, h2, toWeierstrass_ofFp_eq X Y ZZ ZZZ hval]
  exact toWeierstrassPoint_double Pasta.three_lt_q Vesta.b_ne_zero _ hval.2

theorem valid_addMixed {p : FlatXYZZ} (hp : p.Valid) {q : Affine}
    (hq : q.isOnCurve = true) (hqf : q.isInf = false) (isNeg : Bool) :
    (p.addMixed q.x.val.l0 q.x.val.l1 q.x.val.l2 q.x.val.l3
      q.y.val.l0 q.y.val.l1 q.y.val.l2 q.y.val.l3 isNeg).Valid := by
  rcases hp with ⟨X, Y, ZZ, ZZZ, rfl, hval⟩
  rw [addMixed_ofFp]
  have hqEq : q.y * q.y = q.x * q.x * q.x + Vesta.b := ((Affine.isOnCurve_iff q).mp hq).2 hqf
  exact ⟨_, _, _, _, rfl, (xyzzAddMixed_spec Pasta.three_lt_q X Y ZZ ZZZ q.x q.y isNeg hval hqEq).1⟩

theorem toWeierstrass_addMixed {p : FlatXYZZ} (hp : p.Valid) {q : Affine}
    (hq : q.isOnCurve = true) (hqf : q.isInf = false) (isNeg : Bool) :
    (p.addMixed q.x.val.l0 q.x.val.l1 q.x.val.l2 q.x.val.l3
      q.y.val.l0 q.y.val.l1 q.y.val.l2 q.y.val.l3 isNeg).toWeierstrass
      (valid_addMixed hp hq hqf isNeg) =
    p.toWeierstrass hp + (if isNeg then -(q.toWeierstrass hq) else q.toWeierstrass hq) := by
  rcases hp with ⟨X, Y, ZZ, ZZZ, rfl, hval⟩
  have hqEq : q.y * q.y = q.x * q.x * q.x + Vesta.b := ((Affine.isOnCurve_iff q).mp hq).2 hqf
  have hspec := xyzzAddMixed_spec Pasta.three_lt_q X Y ZZ ZZZ q.x q.y isNeg hval hqEq
  have h1 := addMixed_ofFp X Y ZZ ZZZ q.x q.y isNeg
  have hqcp : q.toCurvePoint = ⟨q.x, q.y, 0⟩ := by simp [Affine.toCurvePoint, hqf]
  have hqOn : onCurve Vesta.b (⟨q.x, q.y, 0⟩ : CurvePoint VestaFp) := by
    rw [← hqcp]; exact Affine.onCurve_toCurvePoint hq
  have h2 : (ofQuad (xyzzAddMixed X Y ZZ ZZZ q.x q.y isNeg)).toWeierstrass ⟨_, _, _, _, rfl, hspec.1⟩ =
      toWeierstrassPoint Pasta.three_lt_q Vesta.b_ne_zero (xyzzToCurvePoint X Y ZZ ZZZ) hval.2 +
        (if isNeg then -(toWeierstrassPoint Pasta.three_lt_q Vesta.b_ne_zero ⟨q.x, q.y, 0⟩ hqOn)
         else toWeierstrassPoint Pasta.three_lt_q Vesta.b_ne_zero ⟨q.x, q.y, 0⟩ hqOn) := by
    rw [toWeierstrass_ofFp_eq _ _ _ _ hspec.1]
    cases isNeg
    · simp only [Bool.false_eq_true, ↓reduceIte] at hspec ⊢
      have hcongr :
          toWeierstrassPoint Pasta.three_lt_q Vesta.b_ne_zero
            (xyzzToCurvePoint (xyzzAddMixed X Y ZZ ZZZ q.x q.y false).1
              (xyzzAddMixed X Y ZZ ZZZ q.x q.y false).2.1
              (xyzzAddMixed X Y ZZ ZZZ q.x q.y false).2.2.1
              (xyzzAddMixed X Y ZZ ZZZ q.x q.y false).2.2.2) hspec.1.2 =
          toWeierstrassPoint Pasta.three_lt_q Vesta.b_ne_zero
            (pointAdd (xyzzToCurvePoint X Y ZZ ZZZ) ⟨q.x, q.y, 0⟩)
            (onCurve_pointAdd hval.2 hqOn) := by
        simp only [hspec.2]
      rw [hcongr, toWeierstrassPoint_add]
    · simp only [↓reduceIte] at hspec ⊢
      have hqNegOn : onCurve Vesta.b (pointNeg (⟨q.x, q.y, 0⟩ : CurvePoint VestaFp)) :=
        onCurve_pointNeg hqOn
      have hcongr :
          toWeierstrassPoint Pasta.three_lt_q Vesta.b_ne_zero
            (xyzzToCurvePoint (xyzzAddMixed X Y ZZ ZZZ q.x q.y true).1
              (xyzzAddMixed X Y ZZ ZZZ q.x q.y true).2.1
              (xyzzAddMixed X Y ZZ ZZZ q.x q.y true).2.2.1
              (xyzzAddMixed X Y ZZ ZZZ q.x q.y true).2.2.2) hspec.1.2 =
          toWeierstrassPoint Pasta.three_lt_q Vesta.b_ne_zero
            (pointAdd (xyzzToCurvePoint X Y ZZ ZZZ) (pointNeg ⟨q.x, q.y, 0⟩))
            (onCurve_pointAdd hval.2 hqNegOn) := by
        simp only [hspec.2]
      rw [hcongr, toWeierstrassPoint_add Pasta.three_lt_q Vesta.b_ne_zero hval.2 hqNegOn,
        toWeierstrassPoint_neg]
  have hqw : q.toWeierstrass hq =
      toWeierstrassPoint Pasta.three_lt_q Vesta.b_ne_zero ⟨q.x, q.y, 0⟩ hqOn := by
    unfold Affine.toWeierstrass; simp only [hqcp]
  simp only [h1, h2, toWeierstrass_ofFp_eq X Y ZZ ZZZ hval, hqw]

theorem valid_add {p q : FlatXYZZ} (hp : p.Valid) (hq : q.Valid) : (p.add q).Valid := by
  rcases hp with ⟨X1, Y1, ZZ1, ZZZ1, rfl, hval1⟩
  rcases hq with ⟨X2, Y2, ZZ2, ZZZ2, rfl, hval2⟩
  rw [add_ofFp]
  exact ⟨_, _, _, _, rfl, (xyzzAdd_spec Pasta.three_lt_q X1 Y1 ZZ1 ZZZ1 X2 Y2 ZZ2 ZZZ2 hval1 hval2).1⟩

theorem toWeierstrass_add {p q : FlatXYZZ} (hp : p.Valid) (hq : q.Valid) :
    (p.add q).toWeierstrass (valid_add hp hq) = p.toWeierstrass hp + q.toWeierstrass hq := by
  rcases hp with ⟨X1, Y1, ZZ1, ZZZ1, rfl, hval1⟩
  rcases hq with ⟨X2, Y2, ZZ2, ZZZ2, rfl, hval2⟩
  have hspec := xyzzAdd_spec Pasta.three_lt_q X1 Y1 ZZ1 ZZZ1 X2 Y2 ZZ2 ZZZ2 hval1 hval2
  have h1 := add_ofFp X1 Y1 ZZ1 ZZZ1 X2 Y2 ZZ2 ZZZ2
  have h2 : (ofQuad (xyzzAdd X1 Y1 ZZ1 ZZZ1 X2 Y2 ZZ2 ZZZ2)).toWeierstrass ⟨_, _, _, _, rfl, hspec.1⟩ =
      toWeierstrassPoint Pasta.three_lt_q Vesta.b_ne_zero (xyzzToCurvePoint X1 Y1 ZZ1 ZZZ1) hval1.2 +
      toWeierstrassPoint Pasta.three_lt_q Vesta.b_ne_zero (xyzzToCurvePoint X2 Y2 ZZ2 ZZZ2) hval2.2 := by
    rw [toWeierstrass_ofFp_eq _ _ _ _ hspec.1]
    have hcongr :
        toWeierstrassPoint Pasta.three_lt_q Vesta.b_ne_zero
          (xyzzToCurvePoint (xyzzAdd X1 Y1 ZZ1 ZZZ1 X2 Y2 ZZ2 ZZZ2).1
            (xyzzAdd X1 Y1 ZZ1 ZZZ1 X2 Y2 ZZ2 ZZZ2).2.1
            (xyzzAdd X1 Y1 ZZ1 ZZZ1 X2 Y2 ZZ2 ZZZ2).2.2.1
            (xyzzAdd X1 Y1 ZZ1 ZZZ1 X2 Y2 ZZ2 ZZZ2).2.2.2) hspec.1.2 =
        toWeierstrassPoint Pasta.three_lt_q Vesta.b_ne_zero
          (pointAdd (xyzzToCurvePoint X1 Y1 ZZ1 ZZZ1) (xyzzToCurvePoint X2 Y2 ZZ2 ZZZ2))
          (onCurve_pointAdd hval1.2 hval2.2) := by
      simp only [hspec.2]
    rw [hcongr, toWeierstrassPoint_add]
  simp only [h1, h2, toWeierstrass_ofFp_eq X1 Y1 ZZ1 ZZZ1 hval1,
    toWeierstrass_ofFp_eq X2 Y2 ZZ2 ZZZ2 hval2]

end FlatXYZZ

/-! ### 6.2 `Vesta` byte-packing, `packBases`, and chunk invariants -/

/-- A finite on-curve Vesta point `(x, y)` cannot have all 8 limbs equal to `0` since `0² ≠ 0³ + 5`. -/
theorem Affine.or_limbs_ne_zero_of_isOnCurve {p : Affine}
    (hp : p.isOnCurve = true) (hf : p.isInf = false) :
    ((p.x.val.l0 ||| p.x.val.l1 ||| p.x.val.l2 ||| p.x.val.l3 |||
      p.y.val.l0 ||| p.y.val.l1 ||| p.y.val.l2 ||| p.y.val.l3) != 0) = true := by
  rw [bne_iff_ne]
  intro h0
  have h1 : ∀ a b : UInt64, (a ||| b) = 0 → a = 0 ∧ b = 0 := fun a b h => by
    have hn : (a ||| b).toNat = 0 := by rw [h]; rfl
    rw [UInt64.toNat_or] at hn
    have hb := Nat.or_eq_zero_iff.mp hn
    exact ⟨UInt64.toNat_inj.mp hb.1, UInt64.toNat_inj.mp hb.2⟩
  have ⟨h06, hy3⟩ := h1 _ _ h0
  have ⟨h05, hy2⟩ := h1 _ _ h06
  have ⟨h04, hy1⟩ := h1 _ _ h05
  have ⟨h03, hy0⟩ := h1 _ _ h04
  have ⟨h02, hx3⟩ := h1 _ _ h03
  have ⟨h01, hx2⟩ := h1 _ _ h02
  have ⟨hx0, hx1⟩ := h1 _ _ h01
  have hx : p.x = 0 := VestaFp.ext (by
    change p.x.val = ⟨0, 0, 0, 0⟩
    cases hv : p.x.val; rw [hv] at hx0 hx1 hx2 hx3; dsimp at hx0 hx1 hx2 hx3; subst_vars; rfl)
  have hy : p.y = 0 := VestaFp.ext (by
    change p.y.val = ⟨0, 0, 0, 0⟩
    cases hv : p.y.val; rw [hv] at hy0 hy1 hy2 hy3; dsimp at hy0 hy1 hy2 hy3; subst_vars; rfl)
  have heq := ((Affine.isOnCurve_iff p).mp hp).2 hf
  rw [hx, hy] at heq
  simp only [mul_zero, zero_add] at heq
  exact Vesta.b_ne_zero heq.symm

/-- Predicate asserting that `ba` encodes Vesta affine point `p` at byte offset `off` (64 bytes,
all zeros for infinity, little-endian Montgomery `(p.x.val, p.y.val)` for finite points). -/
def BaseEncodedAt (ba : ByteArray) (off : Nat) (p : Affine) : Prop :=
  if p.isInf then
    ByteArrayHasLimbs4LE ba off Limbs4.zero ∧ ByteArrayHasLimbs4LE ba (off + 32) Limbs4.zero
  else
    ByteArrayHasLimbs4LE ba off p.x.val ∧ ByteArrayHasLimbs4LE ba (off + 32) p.y.val

/-- Predicate asserting that `baseBytes` faithfully encodes `bases[lo..hi)` (`(hi - lo) * 64` bytes). -/
def BaseBytesMatch (bases : Array Affine) (lo hi : Nat) (baseBytes : ByteArray) : Prop :=
  baseBytes.size = (hi - lo) * 64 ∧
  ∀ i, i < hi - lo → BaseEncodedAt baseBytes (i * 64) bases[lo + i]!

/-- Predicate asserting that `scalarBytes` faithfully encodes `scalars[lo..hi)` (`(hi - lo) * 32` bytes). -/
def ScalarBytesMatch (scalars : Array PallasFp) (lo hi : Nat) (scalarBytes : ByteArray) : Prop :=
  scalarBytes.size = (hi - lo) * 32 ∧
  ∀ i, i < hi - lo → ByteArrayHasLimbs4LE scalarBytes (i * 32) scalars[lo + i]!.toLimbs4

/-- Predicate asserting that `ch : PackedChunk` faithfully encodes `(bases[lo..hi), scalars[lo..hi))`. -/
def PackedChunkMatches (bases : Array Affine) (scalars : Array PallasFp) (lo hi : Nat)
    (ch : PackedChunk) : Prop :=
  ch.len = hi - lo ∧
  BaseBytesMatch bases lo hi ch.baseBytes ∧
  ScalarBytesMatch scalars lo hi ch.scalarBytes

/-- Predicate asserting that `ch : ScalarChunk` faithfully encodes `scalars[lo..hi)` starting at `lo`. -/
def ScalarChunkMatches (scalars : Array PallasFp) (lo hi : Nat) (ch : ScalarChunk) : Prop :=
  ch.baseStart = lo ∧ ch.len = hi - lo ∧ ScalarBytesMatch scalars lo hi ch.scalarBytes

private theorem baseEncodedAt_pushLimbs4LE_old {ba : ByteArray} {off : Nat} {p : Affine}
    (h : BaseEncodedAt ba off p) (v : Limbs4) :
    BaseEncodedAt (pushLimbs4LE ba v) off p := by
  unfold BaseEncodedAt at h ⊢
  cases hp : p.isInf <;> simp only [hp, ↓reduceIte, Bool.false_eq_true] at h ⊢
  · exact ⟨byteArrayHasLimbs4LE_pushLimbs4LE_old h.1 v,
      byteArrayHasLimbs4LE_pushLimbs4LE_old h.2 v⟩
  · exact ⟨byteArrayHasLimbs4LE_pushLimbs4LE_old h.1 v,
      byteArrayHasLimbs4LE_pushLimbs4LE_old h.2 v⟩

private theorem baseEncodedAt_push_pair (ba : ByteArray) (p : Affine) :
    BaseEncodedAt
      (if p.isInf then pushLimbs4LE (pushLimbs4LE ba Limbs4.zero) Limbs4.zero
       else pushLimbs4LE (pushLimbs4LE ba p.x.val) p.y.val)
      ba.size p := by
  unfold BaseEncodedAt
  cases hinf : p.isInf
  · simp only [Bool.false_eq_true, ↓reduceIte]
    refine ⟨byteArrayHasLimbs4LE_pushLimbs4LE_old (byteArrayHasLimbs4LE_pushLimbs4LE_self ba p.x.val) p.y.val, ?_⟩
    simpa [pushLimbs4LE_size] using byteArrayHasLimbs4LE_pushLimbs4LE_self (pushLimbs4LE ba p.x.val) p.y.val
  · simp only [↓reduceIte]
    refine ⟨byteArrayHasLimbs4LE_pushLimbs4LE_old (byteArrayHasLimbs4LE_pushLimbs4LE_self ba Limbs4.zero) Limbs4.zero, ?_⟩
    simpa [pushLimbs4LE_size] using byteArrayHasLimbs4LE_pushLimbs4LE_self (pushLimbs4LE ba Limbs4.zero) Limbs4.zero

theorem packChunk_spec (bases : Array Affine) (scalars : Array PallasFp) (lo hi : Nat) :
    PackedChunkMatches bases scalars lo hi (packChunk bases scalars lo hi) := by
  unfold packChunk
  let step : Nat → ByteArray × ByteArray → ByteArray × ByteArray := fun idx st =>
    let p := bases[idx]!
    let bBa :=
      if p.isInf then pushLimbs4LE (pushLimbs4LE st.1 Limbs4.zero) Limbs4.zero
      else pushLimbs4LE (pushLimbs4LE st.1 p.x.val) p.y.val
    let sBa := pushLimbs4LE st.2 scalars[idx]!.toLimbs4
    (bBa, sBa)
  have hloop :
      (Id.run do
        let len := hi - lo
        let mut bBa := ByteArray.emptyWithCapacity (len * 64)
        let mut sBa := ByteArray.emptyWithCapacity (len * 32)
        for idx in [lo:hi] do
          let p := bases[idx]!
          if p.isInf then
            bBa := pushLimbs4LE (pushLimbs4LE bBa Limbs4.zero) Limbs4.zero
          else
            bBa := pushLimbs4LE (pushLimbs4LE bBa p.x.val) p.y.val
          sBa := pushLimbs4LE sBa scalars[idx]!.toLimbs4
        return (⟨bBa, sBa, len⟩ : PackedChunk)) =
      let r := (List.range' lo (hi - lo)).foldl (fun st idx => step idx st)
        (ByteArray.emptyWithCapacity ((hi - lo) * 64), ByteArray.emptyWithCapacity ((hi - lo) * 32))
      ⟨r.1, r.2, hi - lo⟩ := by
    dsimp only
    rw [← forIn_range_lo_hi_yield]
    refine congrArg (fun p : ByteArray × ByteArray => (⟨p.1, p.2, hi - lo⟩ : PackedChunk)) ?_
    change forIn (m := Id) [lo:hi] _ _ = _
    congr 1; funext idx st; dsimp only [step]; split_ifs <;> rfl
  rw [hloop]
  have hinv := foldl_range'_inv lo (hi - lo)
    (ByteArray.emptyWithCapacity ((hi - lo) * 64), ByteArray.emptyWithCapacity ((hi - lo) * 32))
    step
    (fun k st =>
      st.1.size = k * 64 ∧
      (∀ i, i < k → BaseEncodedAt st.1 (i * 64) bases[lo + i]!) ∧
      st.2.size = k * 32 ∧
      (∀ i, i < k → ByteArrayHasLimbs4LE st.2 (i * 32) scalars[lo + i]!.toLimbs4))
    ⟨rfl, fun i hi => by omega,
     rfl, fun i hi => by omega⟩
    (by
      intro k st _ ⟨hbsz, hbget, hssz, hsget⟩
      dsimp only [step]
      refine ⟨?_, ?_, ?_, ?_⟩
      · split_ifs <;> simp only [pushLimbs4LE_size, hbsz] <;> omega
      · intro i hi'
        by_cases hlt : i < k
        · split_ifs
          · exact baseEncodedAt_pushLimbs4LE_old (baseEncodedAt_pushLimbs4LE_old (hbget i hlt) _) _
          · exact baseEncodedAt_pushLimbs4LE_old (baseEncodedAt_pushLimbs4LE_old (hbget i hlt) _) _
        · have hik : i = k := by omega
          subst i
          simpa [hbsz] using baseEncodedAt_push_pair st.1 bases[lo + k]!
      · rw [pushLimbs4LE_size, hssz]; omega
      · intro i hi'
        by_cases hlt : i < k
        · exact byteArrayHasLimbs4LE_pushLimbs4LE_old (hsget i hlt) _
        · have hik : i = k := by omega
          subst i
          simpa [hssz] using byteArrayHasLimbs4LE_pushLimbs4LE_self st.2 scalars[lo + k]!.toLimbs4)
  obtain ⟨hbsz, hbget, hssz, hsget⟩ := hinv
  exact ⟨rfl, ⟨hbsz, hbget⟩, ⟨hssz, hsget⟩⟩

/-- `packBases` faithfully packs all `bases` into `64 * bases.size` bytes. -/
theorem packBases_spec (bases : Array Affine) :
    BaseBytesMatch bases 0 bases.size (packBases bases) := by
  unfold packBases
  let step : Affine → ByteArray → ByteArray := fun p bBa =>
    if p.isInf then pushLimbs4LE (pushLimbs4LE bBa Limbs4.zero) Limbs4.zero
    else pushLimbs4LE (pushLimbs4LE bBa p.x.val) p.y.val
  have hloop :
      (Id.run do
        let n := bases.size
        let mut bBa := ByteArray.emptyWithCapacity (n * 64)
        for p in bases do
          if p.isInf then
            bBa := pushLimbs4LE (pushLimbs4LE bBa Limbs4.zero) Limbs4.zero
          else
            bBa := pushLimbs4LE (pushLimbs4LE bBa p.x.val) p.y.val
        return bBa) =
      (List.range bases.size).foldl (fun bBa i => step bases[i]! bBa)
        (ByteArray.emptyWithCapacity (bases.size * 64)) := by
    have h1 :
        (Id.run do
          let n := bases.size
          let mut bBa := ByteArray.emptyWithCapacity (n * 64)
          for p in bases do
            if p.isInf then
              bBa := pushLimbs4LE (pushLimbs4LE bBa Limbs4.zero) Limbs4.zero
            else
              bBa := pushLimbs4LE (pushLimbs4LE bBa p.x.val) p.y.val
          return bBa) =
        bases.toList.foldl (fun bBa p => step p bBa)
          (ByteArray.emptyWithCapacity (bases.size * 64)) := by
      rw [← forIn_array_yield]
      change forIn (m := Id) bases _ _ = _
      congr 1; funext p bBa; dsimp only [step]; split_ifs <;> rfl
    rw [h1]
    have hlist : bases.toList = (List.range bases.size).map (fun i => bases[i]!) := by
      apply List.ext_getElem
      · simp
      · intro i h1 h2
        simp only [List.getElem_map, List.getElem_range]
        rw [getElem!_pos bases i (by simpa using h1)]
        rfl
    rw [hlist, List.foldl_map]
  rw [hloop]
  have hinv := foldl_range_inv bases.size (ByteArray.emptyWithCapacity (bases.size * 64))
    (fun i bBa => step bases[i]! bBa)
    (fun k bBa =>
      bBa.size = k * 64 ∧ ∀ i, i < k → BaseEncodedAt bBa (i * 64) bases[i]!)
    ⟨rfl, fun i hi => by omega⟩
    (by
      intro k bBa _ ⟨hsz, hget⟩
      dsimp only [step]
      refine ⟨?_, ?_⟩
      · split_ifs <;> simp only [pushLimbs4LE_size, hsz] <;> omega
      · intro i hi
        by_cases hlt : i < k
        · split_ifs
          · exact baseEncodedAt_pushLimbs4LE_old (baseEncodedAt_pushLimbs4LE_old (hget i hlt) _) _
          · exact baseEncodedAt_pushLimbs4LE_old (baseEncodedAt_pushLimbs4LE_old (hget i hlt) _) _
        · have hik : i = k := by omega
          subst i
          simpa [hsz] using baseEncodedAt_push_pair bBa bases[k]!)
  simpa [BaseBytesMatch] using hinv

theorem packBases_size (bases : Array Affine) : (packBases bases).size = bases.size * 64 := by
  simpa using (packBases_spec bases).1

theorem packScalarsChunk_spec (scalars : Array PallasFp) (lo hi : Nat) :
    ScalarChunkMatches scalars lo hi (packScalarsChunk scalars lo hi) := by
  unfold packScalarsChunk
  let step : Nat → ByteArray → ByteArray := fun idx sBa =>
    pushLimbs4LE sBa scalars[idx]!.toLimbs4
  have hloop :
      (Id.run do
        let len := hi - lo
        let mut sBa := ByteArray.emptyWithCapacity (len * 32)
        for idx in [lo:hi] do
          sBa := pushLimbs4LE sBa scalars[idx]!.toLimbs4
        return (⟨sBa, lo, len⟩ : ScalarChunk)) =
      ⟨(List.range' lo (hi - lo)).foldl (fun sBa idx => step idx sBa)
        (ByteArray.emptyWithCapacity ((hi - lo) * 32)), lo, hi - lo⟩ := by
    rw [← forIn_range_lo_hi_yield]
    rfl
  rw [hloop]
  have hinv := foldl_range'_inv lo (hi - lo) (ByteArray.emptyWithCapacity ((hi - lo) * 32)) step
    (fun k sBa =>
      sBa.size = k * 32 ∧ ∀ i, i < k → ByteArrayHasLimbs4LE sBa (i * 32) scalars[lo + i]!.toLimbs4)
    ⟨rfl, fun i hi => by omega⟩
    (by
      intro k sBa _ ⟨hsz, hget⟩
      dsimp only [step]
      refine ⟨by rw [pushLimbs4LE_size, hsz]; omega, ?_⟩
      intro i hi'
      by_cases hlt : i < k
      · exact byteArrayHasLimbs4LE_pushLimbs4LE_old (hget i hlt) _
      · have hik : i = k := by omega
        subst i
        simpa [hsz] using byteArrayHasLimbs4LE_pushLimbs4LE_self sBa scalars[lo + k]!.toLimbs4)
  exact ⟨rfl, rfl, hinv⟩

theorem packChunksPar_spec (bases : Array Affine) (scalars : Array PallasFp)
    (n numChunks : Nat) (hn0 : 0 < n) (hnc : 1 ≤ numChunks) :
    let chunks := packChunksPar bases scalars n numChunks
    ∃ bounds : Nat → Nat,
      bounds 0 = 0 ∧
      bounds chunks.size = n ∧
      ∀ t (ht : t < chunks.size),
        bounds t < bounds (t + 1) ∧ PackedChunkMatches bases scalars (bounds t) (bounds (t + 1)) chunks[t] :=
  packPar_partition_spec (packChunk bases scalars) (PackedChunkMatches bases scalars) n numChunks hnc
    (fun lo hi _ _ => packChunk_spec bases scalars lo hi) hn0

theorem packScalarsPar_spec (scalars : Array PallasFp)
    (n numChunks : Nat) (hn0 : 0 < n) (hnc : 1 ≤ numChunks) :
    let chunks := packScalarsPar scalars n numChunks
    ∃ bounds : Nat → Nat,
      bounds 0 = 0 ∧
      bounds chunks.size = n ∧
      ∀ t (ht : t < chunks.size),
        bounds t < bounds (t + 1) ∧ ScalarChunkMatches scalars (bounds t) (bounds (t + 1)) chunks[t] :=
  packPar_partition_spec (packScalarsChunk scalars) (ScalarChunkMatches scalars) n numChunks hnc
    (fun lo hi _ _ => packScalarsChunk_spec scalars lo hi) hn0

/-! ### 6.3 `Vesta` bucket accumulation, window reduction, and Horner folding -/

private theorem pallasFp_toLimbs4_toNat_lt (s : PallasFp) : s.toLimbs4.toNat < 2 ^ 255 := by
  have h1 : s.toLimbs4.toNat = s.toNat := rfl
  have h2 : s.toNat < Pasta.p := PallasFp.toNat_lt s
  have h3 : Pasta.p < 2 ^ 255 := by decide
  omega

/-- Helper evaluating one signed-digit bucket update for a single point `(p, s)`. -/
private theorem bucket_point_step_spec
    (buckets : Array FlatXYZZ) (c w : Nat) (hc2 : 2 ≤ c) (hc63 : c ≤ 63)
    (hsz : buckets.size = 1 <<< (c - 1))
    (hb_inv : ∀ j (hj : j < 1 <<< (c - 1)), (buckets[j]'(hsz ▸ hj)).Valid)
    (p : Affine) (hp : p.isOnCurve = true) (s : PallasFp) :
    let raw := extractWindow4 s.toLimbs4.l0 s.toLimbs4.l1 s.toLimbs4.l2 s.toLimbs4.l3 c w
    let half : UInt64 := 1 <<< (c - 1).toUInt64
    let full : UInt64 := 1 <<< c.toUInt64
    let carry := carryIntoWindow4 s.toLimbs4.l0 s.toLimbs4.l1 s.toLimbs4.l2 s.toLimbs4.l3 c half w
    let val := raw + carry
    let isNeg : Bool := decide (val > half)
    let mag := if isNeg then full - val else val
    let bkts' : Array FlatXYZZ :=
      if mag != 0 then
        let qx := if p.isInf then Limbs4.zero else p.x.val
        let qy := if p.isInf then Limbs4.zero else p.y.val
        if (qx.l0 ||| qx.l1 ||| qx.l2 ||| qx.l3 ||| qy.l0 ||| qy.l1 ||| qy.l2 ||| qy.l3) != 0 then
          let idx := (mag - 1).toNat
          buckets.modify idx fun cur =>
            cur.addMixed qx.l0 qx.l1 qx.l2 qx.l3 qy.l0 qy.l1 qy.l2 qy.l3 isNeg
        else buckets
      else buckets
    ∃ (hsz' : bkts'.size = 1 <<< (c - 1))
      (hb_inv' : ∀ j (hj : j < 1 <<< (c - 1)), (bkts'[j]'(hsz' ▸ hj)).Valid),
      ∀ j (hj : j < 1 <<< (c - 1)),
        (bkts'[j]'(hsz' ▸ hj)).toWeierstrass (hb_inv' j hj) =
          (buckets[j]'(hsz ▸ hj)).toWeierstrass (hb_inv j hj) +
            if (signedWindowDigit s.toLimbs4 c w).2 = j + 1 then
              if (signedWindowDigit s.toLimbs4 c w).1 then -(p.toWeierstrass hp) else p.toWeierstrass hp
            else 0 := by
  dsimp only
  set sL := s.toLimbs4
  set raw := extractWindow4 sL.l0 sL.l1 sL.l2 sL.l3 c w
  set half : UInt64 := 1 <<< (c - 1).toUInt64
  set full : UInt64 := 1 <<< c.toUInt64
  set carry := carryIntoWindow4 sL.l0 sL.l1 sL.l2 sL.l3 c half w
  set val := raw + carry
  set isNeg : Bool := decide (val > half)
  set mag : UInt64 := if isNeg then full - val else val
  have hdig : signedWindowDigit sL c w = (isNeg, mag.toNat) := by
    unfold signedWindowDigit
    change (if val ≤ half then (false, val.toNat) else (true, (full - val).toNat)) = (isNeg, mag.toNat)
    by_cases hle : val ≤ half
    · have hgt : ¬(val > half) := fun h =>
        not_lt_of_ge (UInt64.le_iff_toNat_le.mp hle) (UInt64.lt_iff_toNat_lt.mp h)
      have hisNeg : isNeg = false := decide_eq_false hgt
      simp only [hle, ↓reduceIte, mag, hisNeg, Bool.false_eq_true]
    · have hgt : val > half := by
        apply UInt64.lt_iff_toNat_lt.mpr
        have hnot : ¬(val.toNat ≤ half.toNat) := fun h => hle (UInt64.le_iff_toNat_le.mpr h)
        omega
      have hisNeg : isNeg = true := decide_eq_true hgt
      simp only [hle, ↓reduceIte, mag, hisNeg]
  have hspec := signedWindowDigit_spec sL c w hc2 hc63
  rw [hdig] at hspec
  dsimp only at hspec
  have hnb : 1 <<< (c - 1) = 2 ^ (c - 1) := by rw [Nat.shiftLeft_eq, Nat.one_mul]
  by_cases hmag0 : mag = 0
  · have hb : (mag != 0) = false := by simp [hmag0]
    simp only [hb, Bool.false_eq_true, ↓reduceIte]
    refine ⟨hsz, hb_inv, ?_⟩
    intro j hj
    rw [hdig]
    have hm0 : mag.toNat = 0 := by rw [hmag0]; rfl
    have hne : mag.toNat ≠ j + 1 := by omega
    simp [hne]
  · have hb : (mag != 0) = true := bne_iff_ne.mpr hmag0
    have hmag_pos : 0 < mag.toNat := by
      by_contra h0
      have h0' : mag.toNat = 0 := by omega
      exact hmag0 (UInt64.toNat_inj.mp h0')
    have hsub1 : (mag - 1).toNat = mag.toNat - 1 := by
      have hle1 : (1 : UInt64) ≤ mag := UInt64.le_iff_toNat_le.mpr hmag_pos
      rw [UInt64.toNat_sub_of_le _ _ hle1]; rfl
    have hidx_lt : (mag - 1).toNat < 1 <<< (c - 1) := by rw [hsub1, hnb]; omega
    cases hpInf : p.isInf
    · -- finite on-curve point
      have hor := Affine.or_limbs_ne_zero_of_isOnCurve hp hpInf
      simp only [hb, Bool.false_eq_true, ↓reduceIte, hor]
      have hsz' : (buckets.modify (mag - 1).toNat fun cur =>
          cur.addMixed p.x.val.l0 p.x.val.l1 p.x.val.l2 p.x.val.l3
            p.y.val.l0 p.y.val.l1 p.y.val.l2 p.y.val.l3 isNeg).size = 1 <<< (c - 1) := by
        rw [Array.size_modify, hsz]
      have hb_inv' : ∀ j (hj : j < 1 <<< (c - 1)),
          ((buckets.modify (mag - 1).toNat fun cur =>
            cur.addMixed p.x.val.l0 p.x.val.l1 p.x.val.l2 p.x.val.l3
              p.y.val.l0 p.y.val.l1 p.y.val.l2 p.y.val.l3 isNeg)[j]'(hsz' ▸ hj)).Valid := by
        intro j hj
        rw [Array.getElem_modify]
        split_ifs
        · exact FlatXYZZ.valid_addMixed (hb_inv j hj) hp hpInf isNeg
        · exact hb_inv j hj
      refine ⟨hsz', hb_inv', ?_⟩
      intro j hj
      rw [hdig]
      dsimp only
      by_cases hjeq : (mag - 1).toNat = j
      · have hmag_eq : mag.toNat = j + 1 := by omega
        have heq_get :
            (buckets.modify (mag - 1).toNat fun cur =>
              cur.addMixed p.x.val.l0 p.x.val.l1 p.x.val.l2 p.x.val.l3
                p.y.val.l0 p.y.val.l1 p.y.val.l2 p.y.val.l3 isNeg)[j]'(hsz' ▸ hj) =
            (buckets[j]'(hsz ▸ hj)).addMixed p.x.val.l0 p.x.val.l1 p.x.val.l2 p.x.val.l3
              p.y.val.l0 p.y.val.l1 p.y.val.l2 p.y.val.l3 isNeg := by
          rw [Array.getElem_modify]; simp [hjeq]
        simp only [heq_get, hmag_eq, ↓reduceIte]
        exact FlatXYZZ.toWeierstrass_addMixed (hb_inv j hj) hp hpInf isNeg
      · have hmag_ne : mag.toNat ≠ j + 1 := by omega
        have heq_get :
            (buckets.modify (mag - 1).toNat fun cur =>
              cur.addMixed p.x.val.l0 p.x.val.l1 p.x.val.l2 p.x.val.l3
                p.y.val.l0 p.y.val.l1 p.y.val.l2 p.y.val.l3 isNeg)[j]'(hsz' ▸ hj) =
            buckets[j]'(hsz ▸ hj) := by
          rw [Array.getElem_modify]; simp [hjeq]
        simp only [heq_get, hmag_ne, ↓reduceIte, add_zero]
    · -- infinity point (encoded as all zeros)
      have hor0 : ((Limbs4.zero.l0 ||| Limbs4.zero.l1 ||| Limbs4.zero.l2 ||| Limbs4.zero.l3 |||
          Limbs4.zero.l0 ||| Limbs4.zero.l1 ||| Limbs4.zero.l2 ||| Limbs4.zero.l3) != 0) = false := by
        decide
      simp only [hb, ↓reduceIte, hor0, Bool.false_eq_true]
      refine ⟨hsz, hb_inv, ?_⟩
      intro j hj
      have hpEq : p = Affine.inf := ((Affine.isOnCurve_iff_onCurve p).mp hp).1 hpInf
      have hp0 : p.toWeierstrass hp = 0 := by subst hpEq; exact Affine.toWeierstrass_inf
      simp [hp0]

/-- Exact bucket accumulation invariant for `accumChunkVesta`. -/
theorem accumChunkVesta_spec
    (buckets : Array FlatXYZZ) (bases : Array Affine) (scalars : Array PallasFp)
    (lo hi c w : Nat) (chunk : PackedChunk)
    (hc2 : 2 ≤ c) (hc63 : c ≤ 63)
    (hlo_hi : lo ≤ hi) (hhi_b : hi ≤ bases.size) (_hhi_s : hi ≤ scalars.size)
    (hUS : (hi - lo) * 64 < USize.size)
    (hb_on : ∀ i (hi' : i < bases.size), bases[i].isOnCurve = true)
    (hch : PackedChunkMatches bases scalars lo hi chunk)
    (hsz : buckets.size = 1 <<< (c - 1))
    (hb_inv : ∀ j (hj : j < 1 <<< (c - 1)), (buckets[j]'(hsz ▸ hj)).Valid) :
    let bitPos := w * c
    let limbIdx := bitPos / 64
    let bitOffNat := bitPos % 64
    let bitOff : UInt64 := bitOffNat.toUInt64
    let spans : Bool := bitOffNat + c > 64
    let hiShift : UInt64 := (64 - bitOffNat).toUInt64
    let mask : UInt64 := (1 <<< c.toUInt64) - 1
    let half : UInt64 := 1 <<< (c - 1).toUInt64
    let full : UInt64 := 1 <<< c.toUInt64
    let bkts' := accumChunkVesta buckets chunk c w limbIdx bitOff spans hiShift mask half full
    ∃ (hsz' : bkts'.size = 1 <<< (c - 1))
      (hb_inv' : ∀ j (hj : j < 1 <<< (c - 1)), (bkts'[j]'(hsz' ▸ hj)).Valid),
      ∀ j (hj : j < 1 <<< (c - 1)),
        (bkts'[j]'(hsz' ▸ hj)).toWeierstrass (hb_inv' j hj) =
          (buckets[j]'(hsz ▸ hj)).toWeierstrass (hb_inv j hj) +
            ∑ i ∈ Finset.Ico lo hi,
              if hi' : i < bases.size then
                if (signedWindowDigit scalars[i]!.toLimbs4 c w).2 = j + 1 then
                  if (signedWindowDigit scalars[i]!.toLimbs4 c w).1 then
                    -(bases[i].toWeierstrass (hb_on i hi'))
                  else bases[i].toWeierstrass (hb_on i hi')
                else 0
              else 0 := by
  dsimp only
  obtain ⟨hlen, ⟨hbsz, hbget⟩, ⟨hssz, hsget⟩⟩ := hch
  set len := hi - lo
  have hBound : chunk.len * 64 ≤ chunk.baseBytes.size ∧
      chunk.len * 32 ≤ chunk.scalarBytes.size ∧ chunk.len * 64 < USize.size := by
    rw [hlen, hbsz, hssz]; exact ⟨Nat.le_refl _, Nat.le_refl _, hUS⟩
  let half : UInt64 := 1 <<< (c - 1).toUInt64
  let full : UInt64 := 1 <<< c.toUInt64
  let step : Nat → Array FlatXYZZ → Array FlatXYZZ := fun i bkts =>
    let s := scalars[lo + i]!
    let p := bases[lo + i]!
    let raw := extractWindow4 s.toLimbs4.l0 s.toLimbs4.l1 s.toLimbs4.l2 s.toLimbs4.l3 c w
    let carry := carryIntoWindow4 s.toLimbs4.l0 s.toLimbs4.l1 s.toLimbs4.l2 s.toLimbs4.l3 c half w
    let val := raw + carry
    let isNeg : Bool := decide (val > half)
    let mag := if isNeg then full - val else val
    if mag != 0 then
      let qx := if p.isInf then Limbs4.zero else p.x.val
      let qy := if p.isInf then Limbs4.zero else p.y.val
      if (qx.l0 ||| qx.l1 ||| qx.l2 ||| qx.l3 ||| qy.l0 ||| qy.l1 ||| qy.l2 ||| qy.l3) != 0 then
        let idx := (mag - 1).toNat
        bkts.modify idx fun cur =>
          cur.addMixed qx.l0 qx.l1 qx.l2 qx.l3 qy.l0 qy.l1 qy.l2 qy.l3 isNeg
      else bkts
    else bkts
  have hloop :
      accumChunkVesta buckets chunk c w (w * c / 64) (w * c % 64).toUInt64
        (decide (w * c % 64 + c > 64)) (64 - w * c % 64).toUInt64
        ((1 <<< c.toUInt64) - 1) half full =
      (List.range len).foldl (fun bkts i => step i bkts) buckets := by
    unfold accumChunkVesta
    rw [dite_eq_left_of_eq_true (eq_true hBound)]
    simp only [Id.run]
    rw [← hlen]
    refine forIn'_range_yield_eq chunk.len buckets _ step ?_
    intro i hiMem bkts
    have hiLt : i < len := hlen ▸ hiMem.2.1
    have hsHas := hsget i hiLt
    have hbHas := hbget i hiLt
    have hsUS : i * 32 + 32 < USize.size := by omega
    have hbUS : i * 64 + 64 < USize.size := by omega
    have hsOff : (USize.ofNat (i * 32)).toNat = i * 32 := USize.toNat_ofNat_of_lt (by omega)
    have hsOff8 : (USize.ofNat (i * 32) + 8).toNat = i * 32 + 8 := usize_ofNat_add_toNat (i * 32) 8 (by omega)
    have hsOff16 : (USize.ofNat (i * 32) + 16).toNat = i * 32 + 16 := usize_ofNat_add_toNat (i * 32) 16 (by omega)
    have hsOff24 : (USize.ofNat (i * 32) + 24).toNat = i * 32 + 24 := usize_ofNat_add_toNat (i * 32) 24 (by omega)
    have hs0 : ugetU64LE chunk.scalarBytes (USize.ofNat (i * 32)) (by omega) (by omega) =
        scalars[lo + i]!.toLimbs4.l0 := ugetU64LE_eq_of_has _ _ (by rw [hsOff]; exact hsHas.1)
    have hs1 : ugetU64LE chunk.scalarBytes (USize.ofNat (i * 32) + 8) (by omega) (by omega) =
        scalars[lo + i]!.toLimbs4.l1 := ugetU64LE_eq_of_has _ _ (by rw [hsOff8]; exact hsHas.2.1)
    have hs2 : ugetU64LE chunk.scalarBytes (USize.ofNat (i * 32) + 16) (by omega) (by omega) =
        scalars[lo + i]!.toLimbs4.l2 := ugetU64LE_eq_of_has _ _ (by rw [hsOff16]; exact hsHas.2.2.1)
    have hs3 : ugetU64LE chunk.scalarBytes (USize.ofNat (i * 32) + 24) (by omega) (by omega) =
        scalars[lo + i]!.toLimbs4.l3 := ugetU64LE_eq_of_has _ _ (by rw [hsOff24]; exact hsHas.2.2.2)
    have hraw := extractWindowPre_eq_extractWindow4
      scalars[lo + i]!.toLimbs4.l0 scalars[lo + i]!.toLimbs4.l1
      scalars[lo + i]!.toLimbs4.l2 scalars[lo + i]!.toLimbs4.l3 c w (by omega) hc63
    have hbOff : (USize.ofNat (i * 64)).toNat = i * 64 := USize.toNat_ofNat_of_lt (by omega)
    have hbOff8 : (USize.ofNat (i * 64) + 8).toNat = i * 64 + 8 := usize_ofNat_add_toNat (i * 64) 8 (by omega)
    have hbOff16 : (USize.ofNat (i * 64) + 16).toNat = i * 64 + 16 := usize_ofNat_add_toNat (i * 64) 16 (by omega)
    have hbOff24 : (USize.ofNat (i * 64) + 24).toNat = i * 64 + 24 := usize_ofNat_add_toNat (i * 64) 24 (by omega)
    have hbOff32 : (USize.ofNat (i * 64) + 32).toNat = i * 64 + 32 := usize_ofNat_add_toNat (i * 64) 32 (by omega)
    have hbOff40 : (USize.ofNat (i * 64) + 40).toNat = i * 64 + 40 := usize_ofNat_add_toNat (i * 64) 40 (by omega)
    have hbOff48 : (USize.ofNat (i * 64) + 48).toNat = i * 64 + 48 := usize_ofNat_add_toNat (i * 64) 48 (by omega)
    have hbOff56 : (USize.ofNat (i * 64) + 56).toNat = i * 64 + 56 := usize_ofNat_add_toNat (i * 64) 56 (by omega)
    set qx := if bases[lo + i]!.isInf then Limbs4.zero else bases[lo + i]!.x.val
    set qy := if bases[lo + i]!.isInf then Limbs4.zero else bases[lo + i]!.y.val
    have hqxHas : ByteArrayHasLimbs4LE chunk.baseBytes (i * 64) qx := by
      unfold BaseEncodedAt at hbHas; dsimp only [qx]; split_ifs at hbHas ⊢ <;> exact hbHas.1
    have hqyHas : ByteArrayHasLimbs4LE chunk.baseBytes (i * 64 + 32) qy := by
      unfold BaseEncodedAt at hbHas; dsimp only [qy]; split_ifs at hbHas ⊢ <;> exact hbHas.2
    have hbx0 : ugetU64LE chunk.baseBytes (USize.ofNat (i * 64)) (by omega) (by omega) = qx.l0 :=
      ugetU64LE_eq_of_has _ _ (by rw [hbOff]; exact hqxHas.1)
    have hbx1 : ugetU64LE chunk.baseBytes (USize.ofNat (i * 64) + 8) (by omega) (by omega) = qx.l1 :=
      ugetU64LE_eq_of_has _ _ (by rw [hbOff8]; exact hqxHas.2.1)
    have hbx2 : ugetU64LE chunk.baseBytes (USize.ofNat (i * 64) + 16) (by omega) (by omega) = qx.l2 :=
      ugetU64LE_eq_of_has _ _ (by rw [hbOff16]; exact hqxHas.2.2.1)
    have hbx3 : ugetU64LE chunk.baseBytes (USize.ofNat (i * 64) + 24) (by omega) (by omega) = qx.l3 :=
      ugetU64LE_eq_of_has _ _ (by rw [hbOff24]; exact hqxHas.2.2.2)
    have hby0 : ugetU64LE chunk.baseBytes (USize.ofNat (i * 64) + 32) (by omega) (by omega) = qy.l0 :=
      ugetU64LE_eq_of_has _ _ (by rw [hbOff32]; exact hqyHas.1)
    have hby1 : ugetU64LE chunk.baseBytes (USize.ofNat (i * 64) + 40) (by omega) (by omega) = qy.l1 :=
      ugetU64LE_eq_of_has _ _ (by rw [hbOff40, show i * 64 + 40 = i * 64 + 32 + 8 by omega]; exact hqyHas.2.1)
    have hby2 : ugetU64LE chunk.baseBytes (USize.ofNat (i * 64) + 48) (by omega) (by omega) = qy.l2 :=
      ugetU64LE_eq_of_has _ _ (by rw [hbOff48, show i * 64 + 48 = i * 64 + 32 + 16 by omega]; exact hqyHas.2.2.1)
    have hby3 : ugetU64LE chunk.baseBytes (USize.ofNat (i * 64) + 56) (by omega) (by omega) = qy.l3 :=
      ugetU64LE_eq_of_has _ _ (by rw [hbOff56, show i * 64 + 56 = i * 64 + 32 + 24 by omega]; exact hqyHas.2.2.2)
    dsimp only [step]
    simp only [hs0, hs1, hs2, hs3, hraw, hbx0, hbx1, hbx2, hbx3, hby0, hby1, hby2, hby3,
      pure_yield_ite]
    by_cases hgt :
      extractWindow4 scalars[lo + i]!.toLimbs4.l0 scalars[lo + i]!.toLimbs4.l1
        scalars[lo + i]!.toLimbs4.l2 scalars[lo + i]!.toLimbs4.l3 c w +
      carryIntoWindow4 scalars[lo + i]!.toLimbs4.l0 scalars[lo + i]!.toLimbs4.l1
        scalars[lo + i]!.toLimbs4.l2 scalars[lo + i]!.toLimbs4.l3 c half w > half <;>
      (simp only [hgt, ↓reduceIte, decide_true, decide_false, Bool.false_eq_true]; rfl)
  rw [hloop]
  have hinv := foldl_range_inv len buckets step
    (fun k bkts =>
      ∃ (hszk : bkts.size = 1 <<< (c - 1))
        (hinvk : ∀ j (hj : j < 1 <<< (c - 1)), (bkts[j]'(hszk ▸ hj)).Valid),
        ∀ j (hj : j < 1 <<< (c - 1)),
          (bkts[j]'(hszk ▸ hj)).toWeierstrass (hinvk j hj) =
            (buckets[j]'(hsz ▸ hj)).toWeierstrass (hb_inv j hj) +
              ∑ i ∈ Finset.Ico lo (lo + k),
                if hi' : i < bases.size then
                  if (signedWindowDigit scalars[i]!.toLimbs4 c w).2 = j + 1 then
                    if (signedWindowDigit scalars[i]!.toLimbs4 c w).1 then
                      -(bases[i].toWeierstrass (hb_on i hi'))
                    else bases[i].toWeierstrass (hb_on i hi')
                  else 0
                else 0)
    ⟨hsz, hb_inv, fun j hj => by simp⟩
    (by
      intro k bkts hk ⟨hszk, hinvk, hvalk⟩
      have hidx_b : lo + k < bases.size := by omega
      have hp_eq : bases[lo + k]! = bases[lo + k] := getElem!_pos bases (lo + k) hidx_b
      have hp_on : bases[lo + k]!.isOnCurve = true := by rw [hp_eq]; exact hb_on (lo + k) hidx_b
      obtain ⟨hsz', hinv', hval'⟩ := bucket_point_step_spec bkts c w hc2 hc63 hszk hinvk
        bases[lo + k]! hp_on scalars[lo + k]!
      refine ⟨hsz', hinv', ?_⟩
      intro j hj
      rw [hval' j hj, hvalk j hj, add_assoc]
      congr 1
      have hIco : Finset.Ico lo (lo + (k + 1)) = insert (lo + k) (Finset.Ico lo (lo + k)) := by
        ext x; simp only [Finset.mem_Ico, Finset.mem_insert]; omega
      have hnotmem : lo + k ∉ Finset.Ico lo (lo + k) := by simp
      rw [hIco, Finset.sum_insert hnotmem, add_comm]
      congr 1
      simp only [hidx_b, ↓reduceDIte]
      have hpw : bases[lo + k]!.toWeierstrass hp_on = bases[lo + k].toWeierstrass (hb_on (lo + k) hidx_b) := by
        congr 1
      simp only [hpw])
  obtain ⟨hsz', hinv', hval'⟩ := hinv
  have hlo_len : lo + len = hi := by omega
  rw [hlo_len] at hval'
  exact ⟨hsz', hinv', hval'⟩

/-- Exact bucket accumulation invariant for `accumPrepackedChunkVesta`. -/
theorem accumPrepackedChunkVesta_spec
    (buckets : Array FlatXYZZ) (baseBytes : ByteArray)
    (bases : Array Affine) (scalars : Array PallasFp)
    (lo hi c w : Nat) (chunk : ScalarChunk)
    (hc2 : 2 ≤ c) (hc63 : c ≤ 63)
    (hlo_hi : lo ≤ hi) (hhi_b : hi ≤ bases.size) (_hhi_s : hi ≤ scalars.size)
    (hUS : hi * 64 < USize.size)
    (hb_on : ∀ i (hi' : i < bases.size), bases[i].isOnCurve = true)
    (hbase : BaseBytesMatch bases 0 bases.size baseBytes)
    (hch : ScalarChunkMatches scalars lo hi chunk)
    (hsz : buckets.size = 1 <<< (c - 1))
    (hb_inv : ∀ j (hj : j < 1 <<< (c - 1)), (buckets[j]'(hsz ▸ hj)).Valid) :
    let bitPos := w * c
    let limbIdx := bitPos / 64
    let bitOffNat := bitPos % 64
    let bitOff : UInt64 := bitOffNat.toUInt64
    let spans : Bool := bitOffNat + c > 64
    let hiShift : UInt64 := (64 - bitOffNat).toUInt64
    let mask : UInt64 := (1 <<< c.toUInt64) - 1
    let half : UInt64 := 1 <<< (c - 1).toUInt64
    let full : UInt64 := 1 <<< c.toUInt64
    let bkts' := accumPrepackedChunkVesta buckets baseBytes chunk c w limbIdx bitOff spans hiShift mask half full
    ∃ (hsz' : bkts'.size = 1 <<< (c - 1))
      (hb_inv' : ∀ j (hj : j < 1 <<< (c - 1)), (bkts'[j]'(hsz' ▸ hj)).Valid),
      ∀ j (hj : j < 1 <<< (c - 1)),
        (bkts'[j]'(hsz' ▸ hj)).toWeierstrass (hb_inv' j hj) =
          (buckets[j]'(hsz ▸ hj)).toWeierstrass (hb_inv j hj) +
            ∑ i ∈ Finset.Ico lo hi,
              if hi' : i < bases.size then
                if (signedWindowDigit scalars[i]!.toLimbs4 c w).2 = j + 1 then
                  if (signedWindowDigit scalars[i]!.toLimbs4 c w).1 then
                    -(bases[i].toWeierstrass (hb_on i hi'))
                  else bases[i].toWeierstrass (hb_on i hi')
                else 0
              else 0 := by
  dsimp only
  obtain ⟨hbsz, hbget⟩ := hbase
  obtain ⟨hstart, hlen, ⟨hssz, hsget⟩⟩ := hch
  set len := hi - lo
  have hBound : (chunk.baseStart + chunk.len) * 64 ≤ baseBytes.size ∧
      chunk.len * 32 ≤ chunk.scalarBytes.size ∧ (chunk.baseStart + chunk.len) * 64 < USize.size := by
    rw [hstart, hlen, hbsz, hssz, show lo + (hi - lo) = hi by omega]
    exact ⟨Nat.mul_le_mul_right 64 hhi_b, Nat.le_refl _, hUS⟩
  let half : UInt64 := 1 <<< (c - 1).toUInt64
  let full : UInt64 := 1 <<< c.toUInt64
  let step : Nat → Array FlatXYZZ → Array FlatXYZZ := fun i bkts =>
    let s := scalars[lo + i]!
    let p := bases[lo + i]!
    let raw := extractWindow4 s.toLimbs4.l0 s.toLimbs4.l1 s.toLimbs4.l2 s.toLimbs4.l3 c w
    let carry := carryIntoWindow4 s.toLimbs4.l0 s.toLimbs4.l1 s.toLimbs4.l2 s.toLimbs4.l3 c half w
    let val := raw + carry
    let isNeg : Bool := decide (val > half)
    let mag := if isNeg then full - val else val
    if mag != 0 then
      let qx := if p.isInf then Limbs4.zero else p.x.val
      let qy := if p.isInf then Limbs4.zero else p.y.val
      if (qx.l0 ||| qx.l1 ||| qx.l2 ||| qx.l3 ||| qy.l0 ||| qy.l1 ||| qy.l2 ||| qy.l3) != 0 then
        let idx := (mag - 1).toNat
        bkts.modify idx fun cur =>
          cur.addMixed qx.l0 qx.l1 qx.l2 qx.l3 qy.l0 qy.l1 qy.l2 qy.l3 isNeg
      else bkts
    else bkts
  have hloop :
      accumPrepackedChunkVesta buckets baseBytes chunk c w (w * c / 64) (w * c % 64).toUInt64
        (decide (w * c % 64 + c > 64)) (64 - w * c % 64).toUInt64
        ((1 <<< c.toUInt64) - 1) half full =
      (List.range len).foldl (fun bkts i => step i bkts) buckets := by
    unfold accumPrepackedChunkVesta
    rw [dite_eq_left_of_eq_true (eq_true hBound)]
    simp only [Id.run]
    rw [← hlen]
    refine forIn'_range_yield_eq chunk.len buckets _ step ?_
    intro i hiMem bkts
    have hiLt : i < len := hlen ▸ hiMem.2.1
    have hsHas := hsget i hiLt
    have hbHas : BaseEncodedAt baseBytes ((lo + i) * 64) bases[lo + i]! := by
      simpa using hbget (lo + i) (by omega)
    have hlo_i_eq : chunk.baseStart + i = lo + i := by rw [hstart]
    have hsUS : i * 32 + 32 < USize.size := by omega
    have hbUS : (chunk.baseStart + i) * 64 + 64 < USize.size := by rw [hlo_i_eq]; omega
    have hsOff : (USize.ofNat (i * 32)).toNat = i * 32 := USize.toNat_ofNat_of_lt (by omega)
    have hsOff8 : (USize.ofNat (i * 32) + 8).toNat = i * 32 + 8 := usize_ofNat_add_toNat (i * 32) 8 (by omega)
    have hsOff16 : (USize.ofNat (i * 32) + 16).toNat = i * 32 + 16 := usize_ofNat_add_toNat (i * 32) 16 (by omega)
    have hsOff24 : (USize.ofNat (i * 32) + 24).toNat = i * 32 + 24 := usize_ofNat_add_toNat (i * 32) 24 (by omega)
    have hs0 : ugetU64LE chunk.scalarBytes (USize.ofNat (i * 32)) (by omega) (by omega) =
        scalars[lo + i]!.toLimbs4.l0 := ugetU64LE_eq_of_has _ _ (by rw [hsOff]; exact hsHas.1)
    have hs1 : ugetU64LE chunk.scalarBytes (USize.ofNat (i * 32) + 8) (by omega) (by omega) =
        scalars[lo + i]!.toLimbs4.l1 := ugetU64LE_eq_of_has _ _ (by rw [hsOff8]; exact hsHas.2.1)
    have hs2 : ugetU64LE chunk.scalarBytes (USize.ofNat (i * 32) + 16) (by omega) (by omega) =
        scalars[lo + i]!.toLimbs4.l2 := ugetU64LE_eq_of_has _ _ (by rw [hsOff16]; exact hsHas.2.2.1)
    have hs3 : ugetU64LE chunk.scalarBytes (USize.ofNat (i * 32) + 24) (by omega) (by omega) =
        scalars[lo + i]!.toLimbs4.l3 := ugetU64LE_eq_of_has _ _ (by rw [hsOff24]; exact hsHas.2.2.2)
    have hraw := extractWindowPre_eq_extractWindow4
      scalars[lo + i]!.toLimbs4.l0 scalars[lo + i]!.toLimbs4.l1
      scalars[lo + i]!.toLimbs4.l2 scalars[lo + i]!.toLimbs4.l3 c w (by omega) hc63
    have hbOff : (USize.ofNat ((chunk.baseStart + i) * 64)).toNat = (lo + i) * 64 := by
      rw [hlo_i_eq]; exact USize.toNat_ofNat_of_lt (by omega)
    have hbOff8 : (USize.ofNat ((chunk.baseStart + i) * 64) + 8).toNat = (lo + i) * 64 + 8 := by
      rw [hlo_i_eq]; exact usize_ofNat_add_toNat ((lo + i) * 64) 8 (by omega)
    have hbOff16 : (USize.ofNat ((chunk.baseStart + i) * 64) + 16).toNat = (lo + i) * 64 + 16 := by
      rw [hlo_i_eq]; exact usize_ofNat_add_toNat ((lo + i) * 64) 16 (by omega)
    have hbOff24 : (USize.ofNat ((chunk.baseStart + i) * 64) + 24).toNat = (lo + i) * 64 + 24 := by
      rw [hlo_i_eq]; exact usize_ofNat_add_toNat ((lo + i) * 64) 24 (by omega)
    have hbOff32 : (USize.ofNat ((chunk.baseStart + i) * 64) + 32).toNat = (lo + i) * 64 + 32 := by
      rw [hlo_i_eq]; exact usize_ofNat_add_toNat ((lo + i) * 64) 32 (by omega)
    have hbOff40 : (USize.ofNat ((chunk.baseStart + i) * 64) + 40).toNat = (lo + i) * 64 + 40 := by
      rw [hlo_i_eq]; exact usize_ofNat_add_toNat ((lo + i) * 64) 40 (by omega)
    have hbOff48 : (USize.ofNat ((chunk.baseStart + i) * 64) + 48).toNat = (lo + i) * 64 + 48 := by
      rw [hlo_i_eq]; exact usize_ofNat_add_toNat ((lo + i) * 64) 48 (by omega)
    have hbOff56 : (USize.ofNat ((chunk.baseStart + i) * 64) + 56).toNat = (lo + i) * 64 + 56 := by
      rw [hlo_i_eq]; exact usize_ofNat_add_toNat ((lo + i) * 64) 56 (by omega)
    set qx := if bases[lo + i]!.isInf then Limbs4.zero else bases[lo + i]!.x.val
    set qy := if bases[lo + i]!.isInf then Limbs4.zero else bases[lo + i]!.y.val
    have hqxHas : ByteArrayHasLimbs4LE baseBytes ((lo + i) * 64) qx := by
      unfold BaseEncodedAt at hbHas; dsimp only [qx]; split_ifs at hbHas ⊢ <;> exact hbHas.1
    have hqyHas : ByteArrayHasLimbs4LE baseBytes ((lo + i) * 64 + 32) qy := by
      unfold BaseEncodedAt at hbHas; dsimp only [qy]; split_ifs at hbHas ⊢ <;> exact hbHas.2
    have hbx0 : ugetU64LE baseBytes (USize.ofNat ((chunk.baseStart + i) * 64)) (by omega) (by omega) = qx.l0 :=
      ugetU64LE_eq_of_has _ _ (by rw [hbOff]; exact hqxHas.1)
    have hbx1 : ugetU64LE baseBytes (USize.ofNat ((chunk.baseStart + i) * 64) + 8) (by omega) (by omega) = qx.l1 :=
      ugetU64LE_eq_of_has _ _ (by rw [hbOff8]; exact hqxHas.2.1)
    have hbx2 : ugetU64LE baseBytes (USize.ofNat ((chunk.baseStart + i) * 64) + 16) (by omega) (by omega) = qx.l2 :=
      ugetU64LE_eq_of_has _ _ (by rw [hbOff16]; exact hqxHas.2.2.1)
    have hbx3 : ugetU64LE baseBytes (USize.ofNat ((chunk.baseStart + i) * 64) + 24) (by omega) (by omega) = qx.l3 :=
      ugetU64LE_eq_of_has _ _ (by rw [hbOff24]; exact hqxHas.2.2.2)
    have hby0 : ugetU64LE baseBytes (USize.ofNat ((chunk.baseStart + i) * 64) + 32) (by omega) (by omega) = qy.l0 :=
      ugetU64LE_eq_of_has _ _ (by rw [hbOff32]; exact hqyHas.1)
    have hby1 : ugetU64LE baseBytes (USize.ofNat ((chunk.baseStart + i) * 64) + 40) (by omega) (by omega) = qy.l1 :=
      ugetU64LE_eq_of_has _ _ (by rw [hbOff40, show (lo + i) * 64 + 40 = (lo + i) * 64 + 32 + 8 by omega]; exact hqyHas.2.1)
    have hby2 : ugetU64LE baseBytes (USize.ofNat ((chunk.baseStart + i) * 64) + 48) (by omega) (by omega) = qy.l2 :=
      ugetU64LE_eq_of_has _ _ (by rw [hbOff48, show (lo + i) * 64 + 48 = (lo + i) * 64 + 32 + 16 by omega]; exact hqyHas.2.2.1)
    have hby3 : ugetU64LE baseBytes (USize.ofNat ((chunk.baseStart + i) * 64) + 56) (by omega) (by omega) = qy.l3 :=
      ugetU64LE_eq_of_has _ _ (by rw [hbOff56, show (lo + i) * 64 + 56 = (lo + i) * 64 + 32 + 24 by omega]; exact hqyHas.2.2.2)
    dsimp only [step]
    simp only [hs0, hs1, hs2, hs3, hraw, hbx0, hbx1, hbx2, hbx3, hby0, hby1, hby2, hby3,
      pure_yield_ite]
    by_cases hgt :
      extractWindow4 scalars[lo + i]!.toLimbs4.l0 scalars[lo + i]!.toLimbs4.l1
        scalars[lo + i]!.toLimbs4.l2 scalars[lo + i]!.toLimbs4.l3 c w +
      carryIntoWindow4 scalars[lo + i]!.toLimbs4.l0 scalars[lo + i]!.toLimbs4.l1
        scalars[lo + i]!.toLimbs4.l2 scalars[lo + i]!.toLimbs4.l3 c half w > half <;>
      (simp only [hgt, ↓reduceIte, decide_true, decide_false, Bool.false_eq_true]; rfl)
  rw [hloop]
  have hinv := foldl_range_inv len buckets step
    (fun k bkts =>
      ∃ (hszk : bkts.size = 1 <<< (c - 1))
        (hinvk : ∀ j (hj : j < 1 <<< (c - 1)), (bkts[j]'(hszk ▸ hj)).Valid),
        ∀ j (hj : j < 1 <<< (c - 1)),
          (bkts[j]'(hszk ▸ hj)).toWeierstrass (hinvk j hj) =
            (buckets[j]'(hsz ▸ hj)).toWeierstrass (hb_inv j hj) +
              ∑ i ∈ Finset.Ico lo (lo + k),
                if hi' : i < bases.size then
                  if (signedWindowDigit scalars[i]!.toLimbs4 c w).2 = j + 1 then
                    if (signedWindowDigit scalars[i]!.toLimbs4 c w).1 then
                      -(bases[i].toWeierstrass (hb_on i hi'))
                    else bases[i].toWeierstrass (hb_on i hi')
                  else 0
                else 0)
    ⟨hsz, hb_inv, fun j hj => by simp⟩
    (by
      intro k bkts hk ⟨hszk, hinvk, hvalk⟩
      have hidx_b : lo + k < bases.size := by omega
      have hp_eq : bases[lo + k]! = bases[lo + k] := getElem!_pos bases (lo + k) hidx_b
      have hp_on : bases[lo + k]!.isOnCurve = true := by rw [hp_eq]; exact hb_on (lo + k) hidx_b
      obtain ⟨hsz', hinv', hval'⟩ := bucket_point_step_spec bkts c w hc2 hc63 hszk hinvk
        bases[lo + k]! hp_on scalars[lo + k]!
      refine ⟨hsz', hinv', ?_⟩
      intro j hj
      rw [hval' j hj, hvalk j hj, add_assoc]
      congr 1
      have hIco : Finset.Ico lo (lo + (k + 1)) = insert (lo + k) (Finset.Ico lo (lo + k)) := by
        ext x; simp only [Finset.mem_Ico, Finset.mem_insert]; omega
      have hnotmem : lo + k ∉ Finset.Ico lo (lo + k) := by simp
      rw [hIco, Finset.sum_insert hnotmem, add_comm]
      congr 1
      simp only [hidx_b, ↓reduceDIte]
      have hpw : bases[lo + k]!.toWeierstrass hp_on = bases[lo + k].toWeierstrass (hb_on (lo + k) hidx_b) := by
        congr 1
      simp only [hpw])
  obtain ⟨hsz', hinv', hval'⟩ := hinv
  have hlo_len : lo + len = hi := by omega
  rw [hlo_len] at hval'
  exact ⟨hsz', hinv', hval'⟩

/-- Exact signed-digit window sum for `Vesta.msmWindowChunks`. -/
theorem msmWindowChunks_spec
    (bases : Array Affine) (scalars : Array PallasFp) (chunks : Array PackedChunk)
    (bounds : Nat → Nat) (c w : Nat)
    (hc2 : 2 ≤ c) (hc63 : c ≤ 63)
    (hb_end : bounds chunks.size ≤ bases.size)
    (hs_end : bounds chunks.size ≤ scalars.size)
    (hUS : bounds chunks.size * 64 < USize.size)
    (hb_on : ∀ i (hi : i < bases.size), bases[i].isOnCurve = true)
    (hchunks : ∀ t (ht : t < chunks.size),
      bounds t ≤ bounds (t + 1) ∧ PackedChunkMatches bases scalars (bounds t) (bounds (t + 1)) chunks[t]) :
    ∃ (hon : (msmWindowChunks chunks c w).isOnCurve = true),
      (msmWindowChunks chunks c w).toWeierstrass hon =
        ∑ i ∈ Finset.Ico (bounds 0) (bounds chunks.size),
          if hi : i < bases.size then
            signedDigitInt scalars[i]!.toLimbs4 c w • bases[i].toWeierstrass (hb_on i hi)
          else 0 := by
  have hbounds_mono : ∀ a b, a ≤ b → b ≤ chunks.size → bounds a ≤ bounds b := by
    intro a b hab hb
    induction hab with
    | refl => exact Nat.le_refl _
    | @step m _ ih =>
      exact Nat.le_trans (ih (by omega)) (hchunks m (by omega)).1
  let numBuckets := 1 <<< (c - 1)
  let bitPos := w * c
  let limbIdx := bitPos / 64
  let bitOffNat := bitPos % 64
  let bitOff : UInt64 := bitOffNat.toUInt64
  let spans : Bool := bitOffNat + c > 64
  let hiShift : UInt64 := (64 - bitOffNat).toUInt64
  let mask : UInt64 := (1 <<< c.toUInt64) - 1
  let half : UInt64 := 1 <<< (c - 1).toUInt64
  let full : UInt64 := 1 <<< c.toUInt64
  let _ : Inhabited PackedChunk := ⟨⟨ByteArray.empty, ByteArray.empty, 0⟩⟩
  let accumStep : Nat → Array FlatXYZZ → Array FlatXYZZ := fun t bkts =>
    accumChunkVesta bkts chunks[t]! c w limbIdx bitOff spans hiShift mask half full
  let bktsEnd : Array FlatXYZZ :=
    (List.range chunks.size).foldl (fun bkts t => accumStep t bkts)
      (Array.replicate numBuckets FlatXYZZ.inf)
  have hbkts_loop :
      (Id.run do
        let mut buckets : Array FlatXYZZ := Array.replicate numBuckets FlatXYZZ.inf
        for chunk in chunks do
          buckets := accumChunkVesta buckets chunk c w limbIdx bitOff spans hiShift mask half full
        return buckets) = bktsEnd := by
    have h1 :
        (Id.run do
          let mut buckets : Array FlatXYZZ := Array.replicate numBuckets FlatXYZZ.inf
          for chunk in chunks do
            buckets := accumChunkVesta buckets chunk c w limbIdx bitOff spans hiShift mask half full
          return buckets) =
        chunks.toList.foldl (fun bkts ch =>
          accumChunkVesta bkts ch c w limbIdx bitOff spans hiShift mask half full)
          (Array.replicate numBuckets FlatXYZZ.inf) := by
      rw [← forIn_array_yield]; rfl
    rw [h1]
    have hlist : chunks.toList = (List.range chunks.size).map (fun t => chunks[t]!) := by
      apply List.ext_getElem
      · simp
      · intro i h1 h2
        simp only [List.getElem_map, List.getElem_range]
        rw [getElem!_pos chunks i (by simpa using h1)]; rfl
    rw [hlist, List.foldl_map]
  have hbkts_inv := foldl_range_inv chunks.size (Array.replicate numBuckets FlatXYZZ.inf) accumStep
    (fun k bkts =>
      ∃ (hszk : bkts.size = numBuckets)
        (hinvk : ∀ j (hj : j < numBuckets), (bkts[j]'(hszk ▸ hj)).Valid),
        ∀ j (hj : j < numBuckets),
          (bkts[j]'(hszk ▸ hj)).toWeierstrass (hinvk j hj) =
            ∑ i ∈ Finset.Ico (bounds 0) (bounds k),
              if hi : i < bases.size then
                if (signedWindowDigit scalars[i]!.toLimbs4 c w).2 = j + 1 then
                  if (signedWindowDigit scalars[i]!.toLimbs4 c w).1 then
                    -(bases[i].toWeierstrass (hb_on i hi))
                  else bases[i].toWeierstrass (hb_on i hi)
                else 0
              else 0)
    ⟨by simp, fun j hj => by simpa using FlatXYZZ.valid_inf, fun j hj => by
      simp [FlatXYZZ.toWeierstrass_inf]⟩
    (by
      intro t bkts ht ⟨hszt, hinvt, hvalt⟩
      dsimp only [accumStep]
      have hch_eq : chunks[t]! = chunks[t] := getElem!_pos chunks t ht
      obtain ⟨hbt_le, hch_t⟩ := hchunks t ht
      have hch_t' : PackedChunkMatches bases scalars (bounds t) (bounds (t + 1)) chunks[t]! := by
        rw [hch_eq]; exact hch_t
      have hbt1_le_end : bounds (t + 1) ≤ bounds chunks.size := hbounds_mono (t + 1) chunks.size ht (Nat.le_refl _)
      have hbt0_le_t : bounds 0 ≤ bounds t := hbounds_mono 0 t (Nat.zero_le t) (by omega)
      have hUS_t : (bounds (t + 1) - bounds t) * 64 < USize.size := by
        have : (bounds (t + 1) - bounds t) * 64 ≤ bounds chunks.size * 64 :=
          Nat.mul_le_mul_right 64 (by omega)
        omega
      obtain ⟨hsz', hinv', hval'⟩ := accumChunkVesta_spec bkts bases scalars
        (bounds t) (bounds (t + 1)) c w chunks[t]! hc2 hc63 hbt_le
        (by omega) (by omega) hUS_t hb_on hch_t' hszt hinvt
      refine ⟨hsz', hinv', ?_⟩
      intro j hj
      rw [hval' j hj, hvalt j hj, Finset.sum_Ico_consecutive _ hbt0_le_t hbt_le])
  obtain ⟨hsz_end, hinv_end, hval_end⟩ := hbkts_inv
  have hred := bucketReduceLoop_spec
    FlatXYZZ.Valid FlatXYZZ.toWeierstrass
    FlatXYZZ.inf FlatXYZZ.isInf FlatXYZZ.add
    FlatXYZZ.valid_inf FlatXYZZ.toWeierstrass_inf
    (fun x hx hinf => FlatXYZZ.toWeierstrass_eq_zero_of_isInf hx hinf)
    (fun x y hx hy => FlatXYZZ.valid_add hx hy)
    (fun x y hx hy => FlatXYZZ.toWeierstrass_add hx hy)
    numBuckets bktsEnd hsz_end hinv_end
  have hwin_eq :
      msmWindowChunks chunks c w =
        (Id.run do
          let mut running := FlatXYZZ.inf
          let mut windowSum := FlatXYZZ.inf
          for k in [:numBuckets] do
            let idx := numBuckets - 1 - k
            let bkt := bktsEnd[idx]!
            if !bkt.isInf then
              running := running.add bkt
            if !running.isInf then
              windowSum := windowSum.add running
          return windowSum).toJacobian := by
    unfold msmWindowChunks
    exact congrArg (fun (b : Array FlatXYZZ) =>
      (Id.run do
        let mut running := FlatXYZZ.inf
        let mut windowSum := FlatXYZZ.inf
        for k in [:numBuckets] do
          let idx := numBuckets - 1 - k
          let bkt := b[idx]!
          if !bkt.isInf then
            running := running.add bkt
          if !running.isInf then
            windowSum := windowSum.add running
        return windowSum).toJacobian) hbkts_loop
  obtain ⟨hws_valid, hws_val⟩ := hred
  refine ⟨by rw [hwin_eq]; exact FlatXYZZ.isOnCurve_toJacobian hws_valid, ?_⟩
  have htw : (msmWindowChunks chunks c w).toWeierstrass
      (by rw [hwin_eq]; exact FlatXYZZ.isOnCurve_toJacobian hws_valid) =
      (Id.run do
        let mut running := FlatXYZZ.inf
        let mut windowSum := FlatXYZZ.inf
        for k in [:numBuckets] do
          let idx := numBuckets - 1 - k
          let bkt := bktsEnd[idx]!
          if !bkt.isInf then
            running := running.add bkt
          if !running.isInf then
            windowSum := windowSum.add running
        return windowSum).toWeierstrass hws_valid := by
    simp only [hwin_eq]; rfl
  rw [htw, hws_val]
  let P : Nat → (shortWeierstrass Vesta.b).toAffine.Point := fun i =>
    if hi : i < bases.size then bases[i].toWeierstrass (hb_on i hi) else 0
  let sFn : Nat → Limbs4 := fun i => scalars[i]!.toLimbs4
  have hconv :
      (∑ j ∈ Finset.range numBuckets,
        if hj : j < numBuckets then (j + 1) • (bktsEnd[j]'(hsz_end ▸ hj)).toWeierstrass (hinv_end j hj) else 0) =
      ∑ j ∈ Finset.range numBuckets,
        (j + 1) • (∑ i ∈ Finset.Ico (bounds 0) (bounds chunks.size),
          if (signedWindowDigit (sFn i) c w).2 = j + 1 then
            if (signedWindowDigit (sFn i) c w).1 then -(P i) else P i
          else 0) := by
    apply Finset.sum_congr rfl
    intro j hj
    have hjlt : j < numBuckets := Finset.mem_range.mp hj
    simp only [hjlt, ↓reduceDIte]
    rw [hval_end j hjlt]
    congr 1
    apply Finset.sum_congr rfl
    intro i _
    dsimp only [P, sFn]
    by_cases hi : i < bases.size
    · simp only [hi, ↓reduceDIte]
    · simp [hi]
  rw [hconv, bucket_sum_eq_window_sum c w (bounds 0) (bounds chunks.size) hc2 hc63 P sFn]
  apply Finset.sum_congr rfl
  intro i _
  dsimp only [P, sFn]
  by_cases hi : i < bases.size
  · simp [hi]
  · simp [hi]

/-- Exact signed-digit window sum for `Vesta.msmWindowPrepacked`. -/
theorem msmWindowPrepacked_spec
    (baseBytes : ByteArray) (bases : Array Affine) (scalars : Array PallasFp)
    (chunks : Array ScalarChunk) (bounds : Nat → Nat) (c w : Nat)
    (hc2 : 2 ≤ c) (hc63 : c ≤ 63)
    (hb_end : bounds chunks.size ≤ bases.size)
    (hs_end : bounds chunks.size ≤ scalars.size)
    (hUS : bounds chunks.size * 64 < USize.size)
    (hb_on : ∀ i (hi : i < bases.size), bases[i].isOnCurve = true)
    (hbase : BaseBytesMatch bases 0 bases.size baseBytes)
    (hchunks : ∀ t (ht : t < chunks.size),
      bounds t ≤ bounds (t + 1) ∧ ScalarChunkMatches scalars (bounds t) (bounds (t + 1)) chunks[t]) :
    ∃ (hon : (msmWindowPrepacked baseBytes chunks c w).isOnCurve = true),
      (msmWindowPrepacked baseBytes chunks c w).toWeierstrass hon =
        ∑ i ∈ Finset.Ico (bounds 0) (bounds chunks.size),
          if hi : i < bases.size then
            signedDigitInt scalars[i]!.toLimbs4 c w • bases[i].toWeierstrass (hb_on i hi)
          else 0 := by
  have hbounds_mono : ∀ a b, a ≤ b → b ≤ chunks.size → bounds a ≤ bounds b := by
    intro a b hab hb
    induction hab with
    | refl => exact Nat.le_refl _
    | @step m _ ih =>
      exact Nat.le_trans (ih (by omega)) (hchunks m (by omega)).1
  let numBuckets := 1 <<< (c - 1)
  let bitPos := w * c
  let limbIdx := bitPos / 64
  let bitOffNat := bitPos % 64
  let bitOff : UInt64 := bitOffNat.toUInt64
  let spans : Bool := bitOffNat + c > 64
  let hiShift : UInt64 := (64 - bitOffNat).toUInt64
  let mask : UInt64 := (1 <<< c.toUInt64) - 1
  let half : UInt64 := 1 <<< (c - 1).toUInt64
  let full : UInt64 := 1 <<< c.toUInt64
  let _ : Inhabited ScalarChunk := ⟨⟨ByteArray.empty, 0, 0⟩⟩
  let accumStep : Nat → Array FlatXYZZ → Array FlatXYZZ := fun t bkts =>
    accumPrepackedChunkVesta bkts baseBytes chunks[t]! c w limbIdx bitOff spans hiShift mask half full
  let bktsEnd : Array FlatXYZZ :=
    (List.range chunks.size).foldl (fun bkts t => accumStep t bkts)
      (Array.replicate numBuckets FlatXYZZ.inf)
  have hbkts_loop :
      (Id.run do
        let mut buckets : Array FlatXYZZ := Array.replicate numBuckets FlatXYZZ.inf
        for chunk in chunks do
          buckets := accumPrepackedChunkVesta buckets baseBytes chunk c w limbIdx bitOff spans hiShift mask half full
        return buckets) = bktsEnd := by
    have h1 :
        (Id.run do
          let mut buckets : Array FlatXYZZ := Array.replicate numBuckets FlatXYZZ.inf
          for chunk in chunks do
            buckets := accumPrepackedChunkVesta buckets baseBytes chunk c w limbIdx bitOff spans hiShift mask half full
          return buckets) =
        chunks.toList.foldl (fun bkts ch =>
          accumPrepackedChunkVesta bkts baseBytes ch c w limbIdx bitOff spans hiShift mask half full)
          (Array.replicate numBuckets FlatXYZZ.inf) := by
      rw [← forIn_array_yield]; rfl
    rw [h1]
    have hlist : chunks.toList = (List.range chunks.size).map (fun t => chunks[t]!) := by
      apply List.ext_getElem
      · simp
      · intro i h1 h2
        simp only [List.getElem_map, List.getElem_range]
        rw [getElem!_pos chunks i (by simpa using h1)]; rfl
    rw [hlist, List.foldl_map]
  have hbkts_inv := foldl_range_inv chunks.size (Array.replicate numBuckets FlatXYZZ.inf) accumStep
    (fun k bkts =>
      ∃ (hszk : bkts.size = numBuckets)
        (hinvk : ∀ j (hj : j < numBuckets), (bkts[j]'(hszk ▸ hj)).Valid),
        ∀ j (hj : j < numBuckets),
          (bkts[j]'(hszk ▸ hj)).toWeierstrass (hinvk j hj) =
            ∑ i ∈ Finset.Ico (bounds 0) (bounds k),
              if hi : i < bases.size then
                if (signedWindowDigit scalars[i]!.toLimbs4 c w).2 = j + 1 then
                  if (signedWindowDigit scalars[i]!.toLimbs4 c w).1 then
                    -(bases[i].toWeierstrass (hb_on i hi))
                  else bases[i].toWeierstrass (hb_on i hi)
                else 0
              else 0)
    ⟨by simp, fun j hj => by simpa using FlatXYZZ.valid_inf, fun j hj => by
      simp [FlatXYZZ.toWeierstrass_inf]⟩
    (by
      intro t bkts ht ⟨hszt, hinvt, hvalt⟩
      dsimp only [accumStep]
      have hch_eq : chunks[t]! = chunks[t] := getElem!_pos chunks t ht
      obtain ⟨hbt_le, hch_t⟩ := hchunks t ht
      have hch_t' : ScalarChunkMatches scalars (bounds t) (bounds (t + 1)) chunks[t]! := by
        rw [hch_eq]; exact hch_t
      have hbt1_le_end : bounds (t + 1) ≤ bounds chunks.size := hbounds_mono (t + 1) chunks.size ht (Nat.le_refl _)
      have hbt0_le_t : bounds 0 ≤ bounds t := hbounds_mono 0 t (Nat.zero_le t) (by omega)
      have hUS_t : bounds (t + 1) * 64 < USize.size := by
        have : bounds (t + 1) * 64 ≤ bounds chunks.size * 64 := Nat.mul_le_mul_right 64 hbt1_le_end
        omega
      obtain ⟨hsz', hinv', hval'⟩ := accumPrepackedChunkVesta_spec bkts baseBytes bases scalars
        (bounds t) (bounds (t + 1)) c w chunks[t]! hc2 hc63 hbt_le
        (by omega) (by omega) hUS_t hb_on hbase hch_t' hszt hinvt
      refine ⟨hsz', hinv', ?_⟩
      intro j hj
      rw [hval' j hj, hvalt j hj, Finset.sum_Ico_consecutive _ hbt0_le_t hbt_le])
  obtain ⟨hsz_end, hinv_end, hval_end⟩ := hbkts_inv
  have hred := bucketReduceLoop_spec
    FlatXYZZ.Valid FlatXYZZ.toWeierstrass
    FlatXYZZ.inf FlatXYZZ.isInf FlatXYZZ.add
    FlatXYZZ.valid_inf FlatXYZZ.toWeierstrass_inf
    (fun x hx hinf => FlatXYZZ.toWeierstrass_eq_zero_of_isInf hx hinf)
    (fun x y hx hy => FlatXYZZ.valid_add hx hy)
    (fun x y hx hy => FlatXYZZ.toWeierstrass_add hx hy)
    numBuckets bktsEnd hsz_end hinv_end
  have hwin_eq :
      msmWindowPrepacked baseBytes chunks c w =
        (Id.run do
          let mut running := FlatXYZZ.inf
          let mut windowSum := FlatXYZZ.inf
          for k in [:numBuckets] do
            let idx := numBuckets - 1 - k
            let bkt := bktsEnd[idx]!
            if !bkt.isInf then
              running := running.add bkt
            if !running.isInf then
              windowSum := windowSum.add running
          return windowSum).toJacobian := by
    unfold msmWindowPrepacked
    exact congrArg (fun (b : Array FlatXYZZ) =>
      (Id.run do
        let mut running := FlatXYZZ.inf
        let mut windowSum := FlatXYZZ.inf
        for k in [:numBuckets] do
          let idx := numBuckets - 1 - k
          let bkt := b[idx]!
          if !bkt.isInf then
            running := running.add bkt
          if !running.isInf then
            windowSum := windowSum.add running
        return windowSum).toJacobian) hbkts_loop
  obtain ⟨hws_valid, hws_val⟩ := hred
  refine ⟨by rw [hwin_eq]; exact FlatXYZZ.isOnCurve_toJacobian hws_valid, ?_⟩
  have htw : (msmWindowPrepacked baseBytes chunks c w).toWeierstrass
      (by rw [hwin_eq]; exact FlatXYZZ.isOnCurve_toJacobian hws_valid) =
      (Id.run do
        let mut running := FlatXYZZ.inf
        let mut windowSum := FlatXYZZ.inf
        for k in [:numBuckets] do
          let idx := numBuckets - 1 - k
          let bkt := bktsEnd[idx]!
          if !bkt.isInf then
            running := running.add bkt
          if !running.isInf then
            windowSum := windowSum.add running
        return windowSum).toWeierstrass hws_valid := by
    simp only [hwin_eq]; rfl
  rw [htw, hws_val]
  let P : Nat → (shortWeierstrass Vesta.b).toAffine.Point := fun i =>
    if hi : i < bases.size then bases[i].toWeierstrass (hb_on i hi) else 0
  let sFn : Nat → Limbs4 := fun i => scalars[i]!.toLimbs4
  have hconv :
      (∑ j ∈ Finset.range numBuckets,
        if hj : j < numBuckets then (j + 1) • (bktsEnd[j]'(hsz_end ▸ hj)).toWeierstrass (hinv_end j hj) else 0) =
      ∑ j ∈ Finset.range numBuckets,
        (j + 1) • (∑ i ∈ Finset.Ico (bounds 0) (bounds chunks.size),
          if (signedWindowDigit (sFn i) c w).2 = j + 1 then
            if (signedWindowDigit (sFn i) c w).1 then -(P i) else P i
          else 0) := by
    apply Finset.sum_congr rfl
    intro j hj
    have hjlt : j < numBuckets := Finset.mem_range.mp hj
    simp only [hjlt, ↓reduceDIte]
    rw [hval_end j hjlt]
    congr 1
    apply Finset.sum_congr rfl
    intro i _
    dsimp only [P, sFn]
    by_cases hi : i < bases.size
    · simp only [hi, ↓reduceDIte]
    · simp [hi]
  rw [hconv, bucket_sum_eq_window_sum c w (bounds 0) (bounds chunks.size) hc2 hc63 P sFn]
  apply Finset.sum_congr rfl
  intro i _
  dsimp only [P, sFn]
  by_cases hi : i < bases.size
  · simp [hi]
  · simp [hi]

theorem combineWindows_spec (windowSums : Array Jacobian) (c : Nat)
    (hws : ∀ w (hw : w < windowSums.size), windowSums[w].isOnCurve = true) :
    ∃ (hon : (combineWindows windowSums c).isOnCurve = true),
      (combineWindows windowSums c).toWeierstrass hon =
        ∑ w ∈ Finset.range windowSums.size,
          if hw : w < windowSums.size then (2 ^ (w * c)) • windowSums[w].toWeierstrass (hws w hw) else 0 :=
  combineWindowsLoop_spec
    (fun x => x.isOnCurve = true) Jacobian.toWeierstrass
    Jacobian.inf Jacobian.double Jacobian.add
    Jacobian.isOnCurve_inf Jacobian.toWeierstrass_inf
    (fun _ hx => Jacobian.isOnCurve_double hx)
    (fun x hx => Jacobian.toWeierstrass_double x hx)
    (fun _ _ hx hy => Jacobian.isOnCurve_add hx hy)
    (fun _ _ hx hy => Jacobian.toWeierstrass_add hx hy)
    windowSums c hws

/-! ### 6.4 `Vesta` top-level MSM, pre-packed MSM, and Pedersen commitments -/

private theorem pallasFp_toLimbs4_toNat_eq (s : PallasFp) : s.toLimbs4.toNat = s.toNat := rfl

private theorem pallasFp_toZMod_cast_toNat (x : PallasFp) :
    (x.toNat : ZMod Pasta.p) = x.toZMod := by
  rw [← PallasFp.toZMod_ofNat, PallasFp.cast_toNat]

private theorem pallasFp_toNat_add (a b : PallasFp) :
    (a + b).toNat = (a.toNat + b.toNat) % Pasta.p := by
  have hz : ((a + b).toNat : ZMod Pasta.p) = ((a.toNat + b.toNat : Nat) : ZMod Pasta.p) := by
    rw [Nat.cast_add, pallasFp_toZMod_cast_toNat, pallasFp_toZMod_cast_toNat, pallasFp_toZMod_cast_toNat]
    exact PallasFp.toZMod_add a b
  have hv := congrArg ZMod.val hz
  rw [ZMod.val_natCast, ZMod.val_natCast, Nat.mod_eq_of_lt (a + b).toNat_lt] at hv
  exact hv

private theorem pallasFp_toNat_mul (a b : PallasFp) :
    (a * b).toNat = (a.toNat * b.toNat) % Pasta.p := by
  have hz : ((a * b).toNat : ZMod Pasta.p) = ((a.toNat * b.toNat : Nat) : ZMod Pasta.p) := by
    rw [Nat.cast_mul, pallasFp_toZMod_cast_toNat, pallasFp_toZMod_cast_toNat, pallasFp_toZMod_cast_toNat]
    exact PallasFp.toZMod_mul a b
  have hv := congrArg ZMod.val hz
  rw [ZMod.val_natCast, ZMod.val_natCast, Nat.mod_eq_of_lt (a * b).toNat_lt] at hv
  exact hv

/-- Reference Mathlib Weierstrass sum `∑_{i < min |B| |S|} s_i.toNat • toWeierstrass B_i` on Vesta. -/
def msmSpecSum (bases : Array Affine) (scalars : Array PallasFp)
    (hb_on : ∀ i (hi : i < bases.size), bases[i].isOnCurve = true) :
    (shortWeierstrass Vesta.b).toAffine.Point :=
  ∑ i : Fin (min bases.size scalars.size),
    (scalars[i.val]'(lt_of_lt_of_le i.isLt (Nat.min_le_right _ _))).toNat •
      (bases[i.val]'(lt_of_lt_of_le i.isLt (Nat.min_le_left _ _))).toWeierstrass
        (hb_on i.val (lt_of_lt_of_le i.isLt (Nat.min_le_left _ _)))

private theorem msmSpecSum_eq_sum_range (bases : Array Affine) (scalars : Array PallasFp)
    (hb_on : ∀ i (hi : i < bases.size), bases[i].isOnCurve = true) :
    msmSpecSum bases scalars hb_on =
      ∑ i ∈ Finset.range (min bases.size scalars.size),
        if hi : i < bases.size then
          scalars[i]!.toLimbs4.toNat • bases[i].toWeierstrass (hb_on i hi)
        else 0 := by
  unfold msmSpecSum
  let f : Nat → (shortWeierstrass Vesta.b).toAffine.Point := fun i =>
    if hi : i < bases.size then
      scalars[i]!.toLimbs4.toNat • bases[i].toWeierstrass (hb_on i hi)
    else 0
  have hfin :
      (∑ i : Fin (min bases.size scalars.size),
        (scalars[i.val]'(lt_of_lt_of_le i.isLt (Nat.min_le_right _ _))).toNat •
          (bases[i.val]'(lt_of_lt_of_le i.isLt (Nat.min_le_left _ _))).toWeierstrass
            (hb_on i.val (lt_of_lt_of_le i.isLt (Nat.min_le_left _ _)))) =
      ∑ i : Fin (min bases.size scalars.size), f i.val := by
    apply Finset.sum_congr rfl
    intro i _
    have hib : i.val < bases.size := lt_of_lt_of_le i.isLt (Nat.min_le_left _ _)
    have his : i.val < scalars.size := lt_of_lt_of_le i.isLt (Nat.min_le_right _ _)
    simp only [f, hib, ↓reduceDIte, pallasFp_toLimbs4_toNat_eq]
    rw [getElem!_pos scalars i.val his]
  rw [hfin, Fin.sum_univ_eq_sum_range]

/-- Naive scalar-multiplication oracle `Vesta.msmNaive` stays on Vesta and equals `msmSpecSum`. -/
theorem msmNaive_spec (bases : Array Affine) (scalars : Array PallasFp)
    (hb_on : ∀ i (hi : i < bases.size), bases[i].isOnCurve = true) :
    ∃ (hon : (msmNaive bases scalars).isOnCurve = true),
      (msmNaive bases scalars).toWeierstrass hon = msmSpecSum bases scalars hb_on := by
  unfold msmNaive
  set n := min bases.size scalars.size
  have hloop :
      (Id.run do
        let mut acc := Jacobian.inf
        for i in [:n] do
          acc := acc.add (bases[i]!.scalarMul scalars[i]!)
        return acc) =
      (List.range n).foldl (fun acc i => acc.add (bases[i]!.scalarMul scalars[i]!)) Jacobian.inf :=
    forIn_range_yield n Jacobian.inf (fun i acc => acc.add (bases[i]!.scalarMul scalars[i]!))
  dsimp only
  rw [hloop]
  have hinv := foldl_range_inv n Jacobian.inf
    (fun i acc => acc.add (bases[i]!.scalarMul scalars[i]!))
    (fun k acc =>
      ∃ (hon : acc.isOnCurve = true),
        acc.toWeierstrass hon =
          ∑ i ∈ Finset.range k,
            if hi : i < bases.size then
              scalars[i]!.toLimbs4.toNat • bases[i].toWeierstrass (hb_on i hi)
            else 0)
    ⟨Jacobian.isOnCurve_inf, by simp [Jacobian.toWeierstrass_inf]⟩
    (by
      intro k acc hk ⟨hacc, hval⟩
      have hkb : k < bases.size := lt_of_lt_of_le hk (Nat.min_le_left _ _)
      have hbk : bases[k]! = bases[k] := getElem!_pos bases k hkb
      have hterm_on : (bases[k]!.scalarMul scalars[k]!).isOnCurve = true := by
        rw [hbk]; exact Affine.isOnCurve_scalarMul (hb_on k hkb) scalars[k]!
      refine ⟨Jacobian.isOnCurve_add hacc hterm_on, ?_⟩
      rw [Jacobian.toWeierstrass_add hacc hterm_on, hval, Finset.sum_range_succ]
      simp only [hkb, ↓reduceDIte]
      congr 1
      have htw : (bases[k]!.scalarMul scalars[k]!).toWeierstrass hterm_on =
          (bases[k].scalarMul scalars[k]!).toWeierstrass (Affine.isOnCurve_scalarMul (hb_on k hkb) scalars[k]!) := by
        simp only [hbk]
      rw [htw, Affine.toWeierstrass_scalarMul]
      rfl)
  obtain ⟨hon, hval⟩ := hinv
  exact ⟨hon, by rw [hval, msmSpecSum_eq_sum_range]⟩

theorem msmNaive_isOnCurve (bases : Array Affine) (scalars : Array PallasFp)
    (hb_on : ∀ i (hi : i < bases.size), bases[i].isOnCurve = true) :
    (msmNaive bases scalars).isOnCurve = true :=
  (msmNaive_spec bases scalars hb_on).1

theorem msmNaive_toWeierstrass (bases : Array Affine) (scalars : Array PallasFp)
    (hb_on : ∀ i (hi : i < bases.size), bases[i].isOnCurve = true) :
    (msmNaive bases scalars).toWeierstrass (msmNaive_isOnCurve bases scalars hb_on) =
      msmSpecSum bases scalars hb_on :=
  (msmNaive_spec bases scalars hb_on).2

private theorem combine_recombine_vesta
    (bases : Array Affine) (scalars : Array PallasFp) (c : Nat) (sums : Array Jacobian)
    (hc2 : 2 ≤ c) (hc63 : c ≤ 63)
    (hb_on : ∀ i (hi : i < bases.size), bases[i].isOnCurve = true)
    (hsz : sums.size = numWindows c)
    (hwin : ∀ w (hw : w < numWindows c),
      ∃ (hon : (sums[w]'(hsz ▸ hw)).isOnCurve = true),
        (sums[w]'(hsz ▸ hw)).toWeierstrass hon =
          ∑ i ∈ Finset.Ico 0 (min bases.size scalars.size),
            if hi : i < bases.size then
              signedDigitInt scalars[i]!.toLimbs4 c w • bases[i].toWeierstrass (hb_on i hi)
            else 0) :
    ∃ (hon : (combineWindows sums c).isOnCurve = true),
      (combineWindows sums c).toWeierstrass hon = msmSpecSum bases scalars hb_on := by
  have hws : ∀ w (hw : w < sums.size), sums[w].isOnCurve = true := fun w hw =>
    (hwin w (hsz ▸ hw)).1
  obtain ⟨hon, hcomb⟩ := combineWindows_spec sums c hws
  refine ⟨hon, ?_⟩
  rw [hcomb, msmSpecSum_eq_sum_range]
  set n := min bases.size scalars.size
  let P : Nat → (shortWeierstrass Vesta.b).toAffine.Point := fun i =>
    if hi : i < bases.size then bases[i].toWeierstrass (hb_on i hi) else 0
  let sFn : Nat → Limbs4 := fun i => scalars[i]!.toLimbs4
  have h1 :
      (∑ w ∈ Finset.range sums.size,
        if hw : w < sums.size then (2 ^ (w * c)) • sums[w].toWeierstrass (hws w hw) else 0) =
      ∑ w ∈ Finset.range (numWindows c),
        (2 ^ (w * c)) • (∑ i ∈ Finset.range n, signedDigitInt (sFn i) c w • P i) := by
    apply Finset.sum_congr (by rw [hsz])
    intro w hw
    have hwlt : w < numWindows c := Finset.mem_range.mp hw
    have hwlt' : w < sums.size := hsz ▸ hwlt
    simp only [hwlt', ↓reduceDIte]
    rw [(hwin w hwlt).2, Nat.Ico_zero_eq_range]
    congr 1
    apply Finset.sum_congr rfl
    intro i _
    dsimp only [P, sFn]
    by_cases hi : i < bases.size <;> simp [hi]
  rw [h1, msm_window_recombine n c hc2 hc63 P sFn (fun i _ => pallasFp_toLimbs4_toNat_lt scalars[i]!)]
  apply Finset.sum_congr rfl
  intro i _
  dsimp only [P, sFn]
  by_cases hi : i < bases.size <;> simp [hi]

private theorem jacobian_toWeierstrass_congr {x y : Jacobian} (hxy : x = y) (hy : y.isOnCurve = true) :
    x.toWeierstrass (hxy ▸ hy) = y.toWeierstrass hy := by
  subst hxy; rfl

/-- Sequential signed-bucket Pippenger MSM `Vesta.msmSeqWithWindow` stays on Vesta and equals
`msmSpecSum` for any window width `c`. -/
theorem msmSeqWithWindow_spec (c : Nat) (bases : Array Affine) (scalars : Array PallasFp)
    (hUS : min bases.size scalars.size * 64 < USize.size)
    (hb_on : ∀ i (hi : i < bases.size), bases[i].isOnCurve = true) :
    ∃ (hon : (msmSeqWithWindow c bases scalars).isOnCurve = true),
      (msmSeqWithWindow c bases scalars).toWeierstrass hon = msmSpecSum bases scalars hb_on := by
  by_cases hn0 : min bases.size scalars.size = 0
  · have hb : (min bases.size scalars.size == 0) = true := beq_iff_eq.mpr hn0
    have hres : msmSeqWithWindow c bases scalars = Jacobian.inf := by
      unfold msmSeqWithWindow; simp only [Id.run, hb, ↓reduceIte, pure]
    rw [hres]
    refine ⟨Jacobian.isOnCurve_inf, ?_⟩
    rw [Jacobian.toWeierstrass_inf, msmSpecSum_eq_sum_range, hn0]; simp
  · have hb0 : (min bases.size scalars.size == 0) = false := beq_eq_false_iff_ne.mpr hn0
    by_cases hn1 : min bases.size scalars.size = 1
    · have hb1 : (min bases.size scalars.size == 1) = true := beq_iff_eq.mpr hn1
      have h0b : 0 < bases.size := by omega
      have hb_eq : bases[0]! = bases[0] := getElem!_pos bases 0 h0b
      have hres : msmSeqWithWindow c bases scalars = bases[0].scalarMul scalars[0]! := by
        unfold msmSeqWithWindow; simp only [Id.run, hb0, hb1, Bool.false_eq_true, ↓reduceIte, pure, hb_eq]
      rw [hres]
      refine ⟨Affine.isOnCurve_scalarMul (hb_on 0 h0b) scalars[0]!, ?_⟩
      rw [Affine.toWeierstrass_scalarMul (hb_on 0 h0b), msmSpecSum_eq_sum_range, hn1]
      simp [h0b, pallasFp_toLimbs4_toNat_eq]
    · have hb1 : (min bases.size scalars.size == 1) = false := beq_eq_false_iff_ne.mpr hn1
      set n := min bases.size scalars.size
      set c' := clampWindowBits c
      have hc2 : 2 ≤ c' := clampWindowBits_ge_two c
      have hc63 : c' ≤ 63 := le_trans (clampWindowBits_le_18 c) (by omega)
      set chunks : Array PackedChunk := #[packChunk bases scalars 0 n]
      have hres : msmSeqWithWindow c bases scalars =
          combineWindows
            (forIn (m := Id) [:numWindows c'] (Array.mkEmpty (numWindows c')) fun w acc =>
              pure (ForInStep.yield (acc.push (msmWindowChunks chunks c' w))))
            c' := by
        unfold msmSeqWithWindow
        dsimp only [Id.run]
        simp only [show (min bases.size scalars.size == 0) = false from hb0,
          show (min bases.size scalars.size == 1) = false from hb1, Bool.false_eq_true, ↓reduceIte]
        rfl
      rw [hres]
      have hsums := seqWindowArray_spec (numWindows c') (fun w => msmWindowChunks chunks c' w)
      obtain ⟨hsz, hget⟩ := hsums
      refine combine_recombine_vesta bases scalars c' _ hc2 hc63 hb_on hsz ?_
      intro w hw
      have hwin_eq := hget w hw
      have hspec := msmWindowChunks_spec bases scalars chunks (fun t => if t = 0 then 0 else n) c' w
        hc2 hc63 (by simp [chunks]; exact Nat.min_le_left _ _) (by simp [chunks]; exact Nat.min_le_right _ _)
        (by simpa [chunks] using hUS) hb_on
        (fun t ht => by
          have ht0 : t = 0 := by simp [chunks] at ht; omega
          subst ht0
          refine ⟨Nat.zero_le _, ?_⟩
          simpa [chunks] using packChunk_spec bases scalars 0 n)
      obtain ⟨hon_w, hval_w⟩ := hspec
      refine ⟨hwin_eq ▸ hon_w, ?_⟩
      rw [jacobian_toWeierstrass_congr hwin_eq hon_w, hval_w]
      simp [chunks]; rfl

theorem msmSeqWithWindow_isOnCurve (c : Nat) (bases : Array Affine) (scalars : Array PallasFp)
    (hUS : min bases.size scalars.size * 64 < USize.size)
    (hb_on : ∀ i (hi : i < bases.size), bases[i].isOnCurve = true) :
    (msmSeqWithWindow c bases scalars).isOnCurve = true :=
  (msmSeqWithWindow_spec c bases scalars hUS hb_on).1

theorem msmSeqWithWindow_toWeierstrass (c : Nat) (bases : Array Affine) (scalars : Array PallasFp)
    (hUS : min bases.size scalars.size * 64 < USize.size)
    (hb_on : ∀ i (hi : i < bases.size), bases[i].isOnCurve = true) :
    (msmSeqWithWindow c bases scalars).toWeierstrass
      (msmSeqWithWindow_isOnCurve c bases scalars hUS hb_on) =
      msmSpecSum bases scalars hb_on :=
  (msmSeqWithWindow_spec c bases scalars hUS hb_on).2

/-- Parallel signed-bucket Pippenger MSM `Vesta.msmWithWindowSplits` (covering both unsplit
`s = 1` and sub-window split `s > 1`, including the 3-way split for `n ≥ 32768`) stays on Vesta
and equals `msmSpecSum`. -/
theorem msmWithWindowSplits_spec (c splits : Nat) (bases : Array Affine) (scalars : Array PallasFp)
    (hUS : min bases.size scalars.size * 64 < USize.size)
    (hb_on : ∀ i (hi : i < bases.size), bases[i].isOnCurve = true) :
    ∃ (hon : (msmWithWindowSplits c splits bases scalars).isOnCurve = true),
      (msmWithWindowSplits c splits bases scalars).toWeierstrass hon =
        msmSpecSum bases scalars hb_on := by
  by_cases hn0 : min bases.size scalars.size = 0
  · have hb : (min bases.size scalars.size == 0) = true := beq_iff_eq.mpr hn0
    have hres : msmWithWindowSplits c splits bases scalars = Jacobian.inf := by
      unfold msmWithWindowSplits; simp only [Id.run, hb, ↓reduceIte, pure]
    rw [hres]
    refine ⟨Jacobian.isOnCurve_inf, ?_⟩
    rw [Jacobian.toWeierstrass_inf, msmSpecSum_eq_sum_range, hn0]; simp
  · have hb0 : (min bases.size scalars.size == 0) = false := beq_eq_false_iff_ne.mpr hn0
    by_cases hn1 : min bases.size scalars.size = 1
    · have hb1 : (min bases.size scalars.size == 1) = true := beq_iff_eq.mpr hn1
      have h0b : 0 < bases.size := by omega
      have hb_eq : bases[0]! = bases[0] := getElem!_pos bases 0 h0b
      have hres : msmWithWindowSplits c splits bases scalars = bases[0].scalarMul scalars[0]! := by
        unfold msmWithWindowSplits
        simp only [Id.run, hb0, hb1, Bool.false_eq_true, ↓reduceIte, pure, hb_eq]
      rw [hres]
      refine ⟨Affine.isOnCurve_scalarMul (hb_on 0 h0b) scalars[0]!, ?_⟩
      rw [Affine.toWeierstrass_scalarMul (hb_on 0 h0b), msmSpecSum_eq_sum_range, hn1]
      simp [h0b, pallasFp_toLimbs4_toNat_eq]
    · have hb1 : (min bases.size scalars.size == 1) = false := beq_eq_false_iff_ne.mpr hn1
      set n := min bases.size scalars.size
      set c' := clampWindowBits c
      have hc2 : 2 ≤ c' := clampWindowBits_ge_two c
      have hc63 : c' ≤ 63 := le_trans (clampWindowBits_le_18 c) (by omega)
      set s := if (decide (splits ≤ 1) || decide (n < 2048)) = true then 1 else splits
      have hs_pos : 0 < s := by
        dsimp only [s]; split_ifs with h
        · omega
        · simp only [Bool.or_eq_true, decide_eq_true_eq, not_or] at h; omega
      set numChunks := max 16 s
      let chunks := packChunksPar bases scalars n numChunks
      obtain ⟨bounds, hb0_eq, hbn_eq, hchunks⟩ :=
        packChunksPar_spec bases scalars n numChunks (by omega) (by omega)
      change bounds chunks.size = n at hbn_eq
      change ∀ t (ht : t < chunks.size), bounds t < bounds (t + 1) ∧
        PackedChunkMatches bases scalars (bounds t) (bounds (t + 1)) chunks[t] at hchunks
      have hbounds_mono : ∀ a b, a ≤ b → b ≤ chunks.size → bounds a ≤ bounds b := by
        intro a b hab hb
        induction hab with
        | refl => exact Nat.le_refl _
        | @step m _ ih => exact Nat.le_trans (ih (by omega)) (Nat.le_of_lt (hchunks m (by omega)).1)
      by_cases hs1 : s = 1
      · have hbs : (s == 1) = true := beq_iff_eq.mpr hs1
        have hres_eq : msmWithWindowSplits c splits bases scalars =
            combineWindows
              ((forIn (m := Id) [:numWindows c'] (Array.mkEmpty (numWindows c')) fun w acc =>
                pure (ForInStep.yield (acc.push (Task.spawn fun _ => msmWindowChunks chunks c' w)))).map Task.get)
              c' := by
          unfold msmWithWindowSplits
          dsimp only [Id.run]
          simp only [show (min bases.size scalars.size == 0) = false from hb0,
            show (min bases.size scalars.size == 1) = false from hb1, Bool.false_eq_true, ↓reduceIte]
          change (if (s == 1) = true then _ else _) = _
          rw [hbs]; rfl
        rw [hres_eq]
        have hsums := parWindowArray_spec (numWindows c') (fun w => msmWindowChunks chunks c' w)
        obtain ⟨hsz, hget⟩ := hsums
        refine combine_recombine_vesta bases scalars c' _ hc2 hc63 hb_on hsz ?_
        intro w hw
        have hwin_eq := hget w hw
        have hspec := msmWindowChunks_spec bases scalars chunks bounds c' w hc2 hc63
          (hbn_eq ▸ Nat.min_le_left _ _) (hbn_eq ▸ Nat.min_le_right _ _) (hbn_eq ▸ hUS) hb_on
          (fun t ht => ⟨Nat.le_of_lt (hchunks t ht).1, (hchunks t ht).2⟩)
        obtain ⟨hon_w, hval_w⟩ := hspec
        refine ⟨hwin_eq ▸ hon_w, ?_⟩
        rw [jacobian_toWeierstrass_congr hwin_eq hon_w, hval_w, hb0_eq, hbn_eq]
      · have hbs : (s == 1) = false := beq_eq_false_iff_ne.mpr hs1
        let splitSums : Array Jacobian := Id.run do
          let nc := chunks.size
          let mut tasks : Array (Task Jacobian) := Array.mkEmpty (numWindows c' * s)
          for w in [:numWindows c'] do
            for j in [:s] do
              let lo := j * nc / s
              let hi := (j + 1) * nc / s
              if lo < hi then
                let sub := chunks.extract lo hi
                tasks := tasks.push (Task.spawn fun _ => msmWindowChunks sub c' w)
          let partials := tasks.map Task.get
          let mut sums : Array Jacobian := Array.mkEmpty (numWindows c')
          let mut idx := 0
          for _ in [:numWindows c'] do
            let mut acc := Jacobian.inf
            for j in [:s] do
              let lo := j * nc / s
              let hi := (j + 1) * nc / s
              if lo < hi then
                acc := acc.add partials[idx]!
                idx := idx + 1
            sums := sums.push acc
          return sums
        have hres_eq : msmWithWindowSplits c splits bases scalars = combineWindows splitSums c' := by
          unfold msmWithWindowSplits
          dsimp only [Id.run]
          simp only [show (min bases.size scalars.size == 0) = false from hb0,
            show (min bases.size scalars.size == 1) = false from hb1, Bool.false_eq_true, ↓reduceIte]
          change (if (s == 1) = true then _ else _) = _
          rw [hbs]; rfl
        rw [hres_eq]
        have hsplit := splitSubWindow_spec
          (fun x => x.isOnCurve = true) Jacobian.toWeierstrass
          Jacobian.inf Jacobian.add
          Jacobian.isOnCurve_inf Jacobian.toWeierstrass_inf
          (fun _ _ hx hy => Jacobian.isOnCurve_add hx hy)
          (fun _ _ hx hy => Jacobian.toWeierstrass_add hx hy)
          chunks (numWindows c') s hs_pos (fun sub w => msmWindowChunks sub c' w)
          (fun t w =>
            ∑ i ∈ Finset.Ico (bounds t) (bounds (t + 1)),
              if hbi : i < bases.size then
                signedDigitInt scalars[i]!.toLimbs4 c' w • bases[i].toWeierstrass (hb_on i hbi)
              else 0)
          (fun w lo hi _ hlo_hi hhi_nc => by
            have hsz_e : (chunks.extract lo hi).size = hi - lo := by
              rw [Array.size_extract]; omega
            have hsub := msmWindowChunks_spec bases scalars (chunks.extract lo hi)
              (fun t => bounds (lo + t)) c' w hc2 hc63
              (by
                rw [hsz_e, show lo + (hi - lo) = hi by omega]
                exact le_trans (hbounds_mono hi chunks.size hhi_nc (Nat.le_refl _))
                  (hbn_eq ▸ Nat.min_le_left _ _))
              (by
                rw [hsz_e, show lo + (hi - lo) = hi by omega]
                exact le_trans (hbounds_mono hi chunks.size hhi_nc (Nat.le_refl _))
                  (hbn_eq ▸ Nat.min_le_right _ _))
              (by
                rw [hsz_e, show lo + (hi - lo) = hi by omega]
                have hle := hbounds_mono hi chunks.size hhi_nc (Nat.le_refl _)
                have hmul : bounds hi * 64 ≤ bounds chunks.size * 64 := Nat.mul_le_mul_right 64 hle
                omega)
              hb_on
              (fun t ht => by
                rw [hsz_e] at ht
                have hlt_nc : lo + t < chunks.size := by omega
                have hget_e : (chunks.extract lo hi)[t]'(by rw [hsz_e]; exact ht) = chunks[lo + t] := by
                  rw [Array.getElem_extract]
                rw [hget_e]
                have hlt := hchunks (lo + t) hlt_nc
                simpa [Nat.add_assoc] using ⟨Nat.le_of_lt hlt.1, hlt.2⟩)
            obtain ⟨hon_s, hval_s⟩ := hsub
            refine ⟨hon_s, ?_⟩
            rw [hval_s, hsz_e, Nat.add_zero, show lo + (hi - lo) = hi by omega]
            exact (sum_Ico_chunk_telescope bounds
              (fun i => if hbi : i < bases.size then
                signedDigitInt scalars[i]!.toLimbs4 c' w • bases[i].toWeierstrass (hb_on i hbi)
              else 0)
              lo hi (fun t _ ht => Nat.le_of_lt (hchunks t (by omega)).1) (Nat.le_of_lt hlo_hi)).symm)
        obtain ⟨hsz, hget⟩ := hsplit
        refine combine_recombine_vesta bases scalars c' splitSums hc2 hc63 hb_on hsz ?_
        intro w hw
        obtain ⟨hon_w, hval_w⟩ := hget w hw
        refine ⟨hon_w, ?_⟩
        rw [hval_w, ← Nat.Ico_zero_eq_range,
          sum_Ico_chunk_telescope bounds _ 0 chunks.size
            (fun t _ ht => Nat.le_of_lt (hchunks t ht).1) (Nat.zero_le _),
          hb0_eq, hbn_eq]

theorem msmWithWindowSplits_isOnCurve (c splits : Nat) (bases : Array Affine)
    (scalars : Array PallasFp)
    (hUS : min bases.size scalars.size * 64 < USize.size)
    (hb_on : ∀ i (hi : i < bases.size), bases[i].isOnCurve = true) :
    (msmWithWindowSplits c splits bases scalars).isOnCurve = true :=
  (msmWithWindowSplits_spec c splits bases scalars hUS hb_on).1

theorem msmWithWindowSplits_toWeierstrass (c splits : Nat) (bases : Array Affine)
    (scalars : Array PallasFp)
    (hUS : min bases.size scalars.size * 64 < USize.size)
    (hb_on : ∀ i (hi : i < bases.size), bases[i].isOnCurve = true) :
    (msmWithWindowSplits c splits bases scalars).toWeierstrass
      (msmWithWindowSplits_isOnCurve c splits bases scalars hUS hb_on) =
      msmSpecSum bases scalars hb_on :=
  (msmWithWindowSplits_spec c splits bases scalars hUS hb_on).2

theorem msmWithWindow_isOnCurve (c : Nat) (bases : Array Affine) (scalars : Array PallasFp)
    (hUS : min bases.size scalars.size * 64 < USize.size)
    (hb_on : ∀ i (hi : i < bases.size), bases[i].isOnCurve = true) :
    (msmWithWindow c bases scalars).isOnCurve = true :=
  msmWithWindowSplits_isOnCurve c _ bases scalars hUS hb_on

theorem msmWithWindow_toWeierstrass (c : Nat) (bases : Array Affine) (scalars : Array PallasFp)
    (hUS : min bases.size scalars.size * 64 < USize.size)
    (hb_on : ∀ i (hi : i < bases.size), bases[i].isOnCurve = true) :
    (msmWithWindow c bases scalars).toWeierstrass
      (msmWithWindow_isOnCurve c bases scalars hUS hb_on) =
      msmSpecSum bases scalars hb_on :=
  msmWithWindowSplits_toWeierstrass c _ bases scalars hUS hb_on

/-- Full automatic parallel signed-bucket Pippenger MSM `Vesta.msm` stays on Vesta. -/
theorem msm_isOnCurve (bases : Array Affine) (scalars : Array PallasFp)
    (hUS : min bases.size scalars.size * 64 < USize.size)
    (hb_on : ∀ i (hi : i < bases.size), bases[i].isOnCurve = true) :
    (msm bases scalars).isOnCurve = true := by
  unfold msm; dsimp only
  split_ifs
  · exact msmSeqWithWindow_isOnCurve _ bases scalars hUS hb_on
  · exact msmWithWindow_isOnCurve _ bases scalars hUS hb_on

/-- Full automatic parallel signed-bucket Pippenger MSM `Vesta.msm` computes the exact Mathlib
Weierstrass sum `∑_{i < min |B| |S|} s_i.toNat • toWeierstrass B_i`. -/
theorem msm_toWeierstrass (bases : Array Affine) (scalars : Array PallasFp)
    (hUS : min bases.size scalars.size * 64 < USize.size)
    (hb_on : ∀ i (hi : i < bases.size), bases[i].isOnCurve = true) :
    (msm bases scalars).toWeierstrass (msm_isOnCurve bases scalars hUS hb_on) =
      msmSpecSum bases scalars hb_on := by
  unfold msm; dsimp only
  split_ifs
  · exact msmSeqWithWindow_toWeierstrass _ bases scalars hUS hb_on
  · exact msmWithWindow_toWeierstrass _ bases scalars hUS hb_on

theorem msm_toAffine_eq_msmNaive (bases : Array Affine) (scalars : Array PallasFp)
    (hUS : min bases.size scalars.size * 64 < USize.size)
    (hb_on : ∀ i (hi : i < bases.size), bases[i].isOnCurve = true) :
    (msm bases scalars).toAffine = (msmNaive bases scalars).toAffine := by
  have h1 := msm_isOnCurve bases scalars hUS hb_on
  have h2 := msmNaive_isOnCurve bases scalars hb_on
  exact Affine.toWeierstrass_injective (Jacobian.isOnCurve_toAffine h1) (Jacobian.isOnCurve_toAffine h2)
    (by rw [Jacobian.toWeierstrass_toAffine _ h1, Jacobian.toWeierstrass_toAffine _ h2,
      msm_toWeierstrass bases scalars hUS hb_on, msmNaive_toWeierstrass bases scalars hb_on])

theorem msm_eq_msmNaive (bases : Array Affine) (scalars : Array PallasFp)
    (hUS : min bases.size scalars.size * 64 < USize.size)
    (hb_on : ∀ i (hi : i < bases.size), bases[i].isOnCurve = true) :
    (msm bases scalars).eq (msmNaive bases scalars) = true :=
  (Jacobian.eq_iff_toAffine _ _).mpr (msm_toAffine_eq_msmNaive bases scalars hUS hb_on)

/-- Pre-packed parallel signed-bucket Pippenger MSM `Vesta.msmPrepacked` stays on Vesta and
equals `msmSpecSum` whenever `baseBytes` faithfully encodes `bases` (in particular
`baseBytes = packBases bases`). -/
theorem msmPrepacked_spec_of_match (baseBytes : ByteArray) (bases : Array Affine)
    (scalars : Array PallasFp)
    (hUS : min bases.size scalars.size * 64 < USize.size)
    (hb_on : ∀ i (hi : i < bases.size), bases[i].isOnCurve = true)
    (hbase : BaseBytesMatch bases 0 bases.size baseBytes) :
    ∃ (hon : (msmPrepacked baseBytes scalars).isOnCurve = true),
      (msmPrepacked baseBytes scalars).toWeierstrass hon = msmSpecSum bases scalars hb_on := by
  have hdiv : baseBytes.size / 64 = bases.size := by
    have hsz : baseBytes.size = bases.size * 64 := by simpa using hbase.1
    rw [hsz]; omega
  by_cases hn0 : min bases.size scalars.size = 0
  · have hb : (min bases.size scalars.size == 0) = true := beq_iff_eq.mpr hn0
    have hres : msmPrepacked baseBytes scalars = Jacobian.inf := by
      unfold msmPrepacked; rw [hdiv]; simp only [Id.run, hb, ↓reduceIte, pure]
    rw [hres]
    refine ⟨Jacobian.isOnCurve_inf, ?_⟩
    rw [Jacobian.toWeierstrass_inf, msmSpecSum_eq_sum_range, hn0]; simp
  · have hb0 : (min bases.size scalars.size == 0) = false := beq_eq_false_iff_ne.mpr hn0
    set n := min bases.size scalars.size
    set c' := clampWindowBits (optimalWindowBits n)
    have hc2 : 2 ≤ c' := clampWindowBits_ge_two _
    have hc63 : c' ≤ 63 := le_trans (clampWindowBits_le_18 _) (by omega)
    by_cases hn64 : n < 64
    · set chunks : Array ScalarChunk := #[packScalarsChunk scalars 0 n]
      have hres_eq : msmPrepacked baseBytes scalars =
          combineWindows
            (forIn (m := Id) [:numWindows c'] (Array.mkEmpty (numWindows c')) fun w acc =>
              pure (ForInStep.yield (acc.push (msmWindowPrepacked baseBytes chunks c' w))))
            c' := by
        unfold msmPrepacked
        rw [hdiv]
        dsimp only [Id.run]
        simp only [show (min bases.size scalars.size == 0) = false from hb0, Bool.false_eq_true, ↓reduceIte]
        change (if n < 64 then _ else _) = _
        simp only [hn64, ↓reduceIte]; rfl
      rw [hres_eq]
      have hsums := seqWindowArray_spec (numWindows c') (fun w => msmWindowPrepacked baseBytes chunks c' w)
      obtain ⟨hsz, hget⟩ := hsums
      refine combine_recombine_vesta bases scalars c' _ hc2 hc63 hb_on hsz ?_
      intro w hw
      have hwin_eq := hget w hw
      have hspec := msmWindowPrepacked_spec baseBytes bases scalars chunks
        (fun t => if t = 0 then 0 else n) c' w hc2 hc63
        (by simp [chunks]; exact Nat.min_le_left _ _) (by simp [chunks]; exact Nat.min_le_right _ _)
        (by simpa [chunks] using hUS) hb_on hbase
        (fun t ht => by
          have ht0 : t = 0 := by simp [chunks] at ht; omega
          subst ht0
          refine ⟨Nat.zero_le _, ?_⟩
          simpa [chunks] using packScalarsChunk_spec scalars 0 n)
      obtain ⟨hon_w, hval_w⟩ := hspec
      refine ⟨hwin_eq ▸ hon_w, ?_⟩
      rw [jacobian_toWeierstrass_congr hwin_eq hon_w, hval_w]
      simp [chunks]; rfl
    · set s := if n ≥ 32768 then 3 else 1
      have hs_pos : 0 < s := by dsimp only [s]; split_ifs <;> omega
      set numChunks := max 16 s
      let chunks := packScalarsPar scalars n numChunks
      obtain ⟨bounds, hb0_eq, hbn_eq, hchunks⟩ :=
        packScalarsPar_spec scalars n numChunks (by omega) (by omega)
      change bounds chunks.size = n at hbn_eq
      change ∀ t (ht : t < chunks.size), bounds t < bounds (t + 1) ∧
        ScalarChunkMatches scalars (bounds t) (bounds (t + 1)) chunks[t] at hchunks
      have hbounds_mono : ∀ a b, a ≤ b → b ≤ chunks.size → bounds a ≤ bounds b := by
        intro a b hab hb
        induction hab with
        | refl => exact Nat.le_refl _
        | @step m _ ih => exact Nat.le_trans (ih (by omega)) (Nat.le_of_lt (hchunks m (by omega)).1)
      by_cases hs1 : s = 1
      · have hbs : (s == 1) = true := beq_iff_eq.mpr hs1
        have hres_eq : msmPrepacked baseBytes scalars =
            combineWindows
              ((forIn (m := Id) [:numWindows c'] (Array.mkEmpty (numWindows c')) fun w acc =>
                pure (ForInStep.yield (acc.push (Task.spawn fun _ => msmWindowPrepacked baseBytes chunks c' w)))).map Task.get)
              c' := by
          unfold msmPrepacked
          rw [hdiv]
          dsimp only [Id.run]
          simp only [show (min bases.size scalars.size == 0) = false from hb0, Bool.false_eq_true, ↓reduceIte]
          change (if n < 64 then _ else if (s == 1) = true then _ else _) = _
          simp only [hn64, hbs, ↓reduceIte]; rfl
        rw [hres_eq]
        have hsums := parWindowArray_spec (numWindows c') (fun w => msmWindowPrepacked baseBytes chunks c' w)
        obtain ⟨hsz, hget⟩ := hsums
        refine combine_recombine_vesta bases scalars c' _ hc2 hc63 hb_on hsz ?_
        intro w hw
        have hwin_eq := hget w hw
        have hspec := msmWindowPrepacked_spec baseBytes bases scalars chunks bounds c' w hc2 hc63
          (hbn_eq ▸ Nat.min_le_left _ _) (hbn_eq ▸ Nat.min_le_right _ _) (hbn_eq ▸ hUS) hb_on hbase
          (fun t ht => ⟨Nat.le_of_lt (hchunks t ht).1, (hchunks t ht).2⟩)
        obtain ⟨hon_w, hval_w⟩ := hspec
        refine ⟨hwin_eq ▸ hon_w, ?_⟩
        rw [jacobian_toWeierstrass_congr hwin_eq hon_w, hval_w, hb0_eq, hbn_eq]
      · have hbs : (s == 1) = false := beq_eq_false_iff_ne.mpr hs1
        let splitSums : Array Jacobian := Id.run do
          let nc := chunks.size
          let mut tasks : Array (Task Jacobian) := Array.mkEmpty (numWindows c' * s)
          for w in [:numWindows c'] do
            for j in [:s] do
              let lo := j * nc / s
              let hi := (j + 1) * nc / s
              if lo < hi then
                let sub := chunks.extract lo hi
                tasks := tasks.push (Task.spawn fun _ => msmWindowPrepacked baseBytes sub c' w)
          let partials := tasks.map Task.get
          let mut sums : Array Jacobian := Array.mkEmpty (numWindows c')
          let mut idx := 0
          for _ in [:numWindows c'] do
            let mut acc := Jacobian.inf
            for j in [:s] do
              let lo := j * nc / s
              let hi := (j + 1) * nc / s
              if lo < hi then
                acc := acc.add partials[idx]!
                idx := idx + 1
            sums := sums.push acc
          return sums
        have hres_eq : msmPrepacked baseBytes scalars = combineWindows splitSums c' := by
          unfold msmPrepacked
          rw [hdiv]
          dsimp only [Id.run]
          simp only [show (min bases.size scalars.size == 0) = false from hb0, Bool.false_eq_true, ↓reduceIte]
          change (if n < 64 then _ else if (s == 1) = true then _ else _) = _
          simp only [hn64, hbs, Bool.false_eq_true, ↓reduceIte]; rfl
        rw [hres_eq]
        have hsplit := splitSubWindow_spec
          (fun x => x.isOnCurve = true) Jacobian.toWeierstrass
          Jacobian.inf Jacobian.add
          Jacobian.isOnCurve_inf Jacobian.toWeierstrass_inf
          (fun _ _ hx hy => Jacobian.isOnCurve_add hx hy)
          (fun _ _ hx hy => Jacobian.toWeierstrass_add hx hy)
          chunks (numWindows c') s hs_pos (fun sub w => msmWindowPrepacked baseBytes sub c' w)
          (fun t w =>
            ∑ i ∈ Finset.Ico (bounds t) (bounds (t + 1)),
              if hbi : i < bases.size then
                signedDigitInt scalars[i]!.toLimbs4 c' w • bases[i].toWeierstrass (hb_on i hbi)
              else 0)
          (fun w lo hi _ hlo_hi hhi_nc => by
            have hsz_e : (chunks.extract lo hi).size = hi - lo := by
              rw [Array.size_extract]; omega
            have hsub := msmWindowPrepacked_spec baseBytes bases scalars (chunks.extract lo hi)
              (fun t => bounds (lo + t)) c' w hc2 hc63
              (by
                rw [hsz_e, show lo + (hi - lo) = hi by omega]
                exact le_trans (hbounds_mono hi chunks.size hhi_nc (Nat.le_refl _))
                  (hbn_eq ▸ Nat.min_le_left _ _))
              (by
                rw [hsz_e, show lo + (hi - lo) = hi by omega]
                exact le_trans (hbounds_mono hi chunks.size hhi_nc (Nat.le_refl _))
                  (hbn_eq ▸ Nat.min_le_right _ _))
              (by
                rw [hsz_e, show lo + (hi - lo) = hi by omega]
                have hle := hbounds_mono hi chunks.size hhi_nc (Nat.le_refl _)
                have hmul : bounds hi * 64 ≤ bounds chunks.size * 64 := Nat.mul_le_mul_right 64 hle
                omega)
              hb_on hbase
              (fun t ht => by
                rw [hsz_e] at ht
                have hlt_nc : lo + t < chunks.size := by omega
                have hget_e : (chunks.extract lo hi)[t]'(by rw [hsz_e]; exact ht) = chunks[lo + t] := by
                  rw [Array.getElem_extract]
                rw [hget_e]
                have hlt := hchunks (lo + t) hlt_nc
                simpa [Nat.add_assoc] using ⟨Nat.le_of_lt hlt.1, hlt.2⟩)
            obtain ⟨hon_s, hval_s⟩ := hsub
            refine ⟨hon_s, ?_⟩
            rw [hval_s, hsz_e, Nat.add_zero, show lo + (hi - lo) = hi by omega]
            exact (sum_Ico_chunk_telescope bounds
              (fun i => if hbi : i < bases.size then
                signedDigitInt scalars[i]!.toLimbs4 c' w • bases[i].toWeierstrass (hb_on i hbi)
              else 0)
              lo hi (fun t _ ht => Nat.le_of_lt (hchunks t (by omega)).1) (Nat.le_of_lt hlo_hi)).symm)
        obtain ⟨hsz, hget⟩ := hsplit
        refine combine_recombine_vesta bases scalars c' splitSums hc2 hc63 hb_on hsz ?_
        intro w hw
        obtain ⟨hon_w, hval_w⟩ := hget w hw
        refine ⟨hon_w, ?_⟩
        rw [hval_w, ← Nat.Ico_zero_eq_range,
          sum_Ico_chunk_telescope bounds _ 0 chunks.size
            (fun t _ ht => Nat.le_of_lt (hchunks t ht).1) (Nat.zero_le _),
          hb0_eq, hbn_eq]

theorem msmPrepacked_isOnCurve (bases : Array Affine) (scalars : Array PallasFp)
    (hUS : min bases.size scalars.size * 64 < USize.size)
    (hb_on : ∀ i (hi : i < bases.size), bases[i].isOnCurve = true) :
    (msmPrepacked (packBases bases) scalars).isOnCurve = true :=
  (msmPrepacked_spec_of_match (packBases bases) bases scalars hUS hb_on (packBases_spec bases)).1

theorem msmPrepacked_toWeierstrass (bases : Array Affine) (scalars : Array PallasFp)
    (hUS : min bases.size scalars.size * 64 < USize.size)
    (hb_on : ∀ i (hi : i < bases.size), bases[i].isOnCurve = true) :
    (msmPrepacked (packBases bases) scalars).toWeierstrass
      (msmPrepacked_isOnCurve bases scalars hUS hb_on) =
      msmSpecSum bases scalars hb_on :=
  (msmPrepacked_spec_of_match (packBases bases) bases scalars hUS hb_on (packBases_spec bases)).2

/-- `msmPrepacked (packBases bases) scalars` and `msm bases scalars` represent the exact same
affine point on Vesta. -/
theorem msmPrepacked_toAffine_eq_msm (bases : Array Affine) (scalars : Array PallasFp)
    (hUS : min bases.size scalars.size * 64 < USize.size)
    (hb_on : ∀ i (hi : i < bases.size), bases[i].isOnCurve = true) :
    (msmPrepacked (packBases bases) scalars).toAffine = (msm bases scalars).toAffine := by
  have h1 := msmPrepacked_isOnCurve bases scalars hUS hb_on
  have h2 := msm_isOnCurve bases scalars hUS hb_on
  exact Affine.toWeierstrass_injective (Jacobian.isOnCurve_toAffine h1) (Jacobian.isOnCurve_toAffine h2)
    (by rw [Jacobian.toWeierstrass_toAffine _ h1, Jacobian.toWeierstrass_toAffine _ h2,
      msmPrepacked_toWeierstrass bases scalars hUS hb_on, msm_toWeierstrass bases scalars hUS hb_on])

theorem msmPrepacked_eq_msm (bases : Array Affine) (scalars : Array PallasFp)
    (hUS : min bases.size scalars.size * 64 < USize.size)
    (hb_on : ∀ i (hi : i < bases.size), bases[i].isOnCurve = true) :
    (msmPrepacked (packBases bases) scalars).eq (msm bases scalars) = true :=
  (Jacobian.eq_iff_toAffine _ _).mpr (msmPrepacked_toAffine_eq_msm bases scalars hUS hb_on)

theorem msmSeqWithWindowChecked_eq (c : Nat) (bases : Array Affine) (scalars : Array PallasFp)
    (hle : scalars.size ≤ bases.size) :
    msmSeqWithWindowChecked c bases scalars = .ok (msmSeqWithWindow c bases scalars) := by
  unfold msmSeqWithWindowChecked
  have hng : ¬(scalars.size > bases.size) := Nat.not_lt.mpr hle
  simp only [hng, ↓reduceIte]; rfl

theorem msmWithWindowChecked_eq (c : Nat) (bases : Array Affine) (scalars : Array PallasFp)
    (hle : scalars.size ≤ bases.size) :
    msmWithWindowChecked c bases scalars = .ok (msmWithWindow c bases scalars) := by
  unfold msmWithWindowChecked
  have hng : ¬(scalars.size > bases.size) := Nat.not_lt.mpr hle
  simp only [hng, ↓reduceIte]; rfl

theorem msmChecked_eq (bases : Array Affine) (scalars : Array PallasFp)
    (hle : scalars.size ≤ bases.size) :
    msmChecked bases scalars = .ok (msm bases scalars) := by
  unfold msmChecked
  have hng : ¬(scalars.size > bases.size) := Nat.not_lt.mpr hle
  simp only [hng, ↓reduceIte]; rfl

theorem msmPrepackedChecked_eq (bases : Array Affine) (scalars : Array PallasFp)
    (hle : scalars.size ≤ bases.size) :
    msmPrepackedChecked (packBases bases) scalars = .ok (msmPrepacked (packBases bases) scalars) := by
  unfold msmPrepackedChecked
  have hsz : (packBases bases).size = bases.size * 64 := packBases_size bases
  have hmod : ((packBases bases).size % 64 != 0) = false := by
    have : (packBases bases).size % 64 = 0 := by rw [hsz]; omega
    simp [this]
  have hdiv : (packBases bases).size / 64 = bases.size := by rw [hsz]; omega
  have hng : ¬(scalars.size > bases.size) := Nat.not_lt.mpr hle
  simp only [hmod, Bool.false_eq_true, ↓reduceIte, hdiv, hng]; rfl

/-! ### 6.5 `Vesta` Pedersen commitment correctness & homomorphism -/

/-- Validity invariant for `Vesta.GeneratorParams`: all message generators `gens` and the blinding
generator `h` lie on Vesta, and if `packedBases` has length `gens.size * 64` (activating the
`msmPrepacked` fast path in `commit`), it matches `packBases gens`. -/
def GeneratorParams.Valid (params : GeneratorParams) : Prop :=
  (∀ i (hi : i < params.gens.size), params.gens[i].isOnCurve = true) ∧
  params.h.isOnCurve = true ∧
  (params.packedBases.size = params.gens.size * 64 → params.packedBases = packBases params.gens)

theorem GeneratorParams.valid_of_packBases (params : GeneratorParams)
    (hgens : ∀ i (hi : i < params.gens.size), params.gens[i].isOnCurve = true)
    (hh : params.h.isOnCurve = true)
    (hp : params.packedBases = packBases params.gens) :
    params.Valid :=
  ⟨hgens, hh, fun _ => hp⟩

theorem GeneratorParams.valid_of_packBases_beq (params : GeneratorParams)
    (hgens : ∀ i (hi : i < params.gens.size), params.gens[i].isOnCurve = true)
    (hh : params.h.isOnCurve = true)
    (hp : (params.packedBases == packBases params.gens) = true) :
    params.Valid :=
  ⟨hgens, hh, fun _ => beq_iff_eq.mp hp⟩

theorem commit_isOnCurve (params : GeneratorParams) (vals : Array PallasFp)
    (hv : params.Valid) (hlen : vals.size ≤ params.gens.size)
    (hUS : vals.size * 64 < USize.size) :
    (commit params vals).isOnCurve = true := by
  have hmin : min params.gens.size vals.size = vals.size := Nat.min_eq_right hlen
  have hUS' : min params.gens.size vals.size * 64 < USize.size := by rw [hmin]; exact hUS
  unfold commit
  by_cases hp : params.packedBases.size = params.gens.size * 64
  · have hbp : (params.packedBases.size == params.gens.size * 64) = true := beq_iff_eq.mpr hp
    rw [hbp]; simp only [↓reduceIte, hv.2.2 hp]
    exact msmPrepacked_isOnCurve params.gens vals hUS' hv.1
  · have hbp : (params.packedBases.size == params.gens.size * 64) = false := beq_eq_false_iff_ne.mpr hp
    rw [hbp]; simp only [Bool.false_eq_true, ↓reduceIte]
    exact msm_isOnCurve params.gens vals hUS' hv.1

theorem commit_toWeierstrass (params : GeneratorParams) (vals : Array PallasFp)
    (hv : params.Valid) (hlen : vals.size ≤ params.gens.size)
    (hUS : vals.size * 64 < USize.size) :
    (commit params vals).toWeierstrass (commit_isOnCurve params vals hv hlen hUS) =
      ∑ i : Fin vals.size,
        vals[i.val].toNat •
          (params.gens[i.val]'(lt_of_lt_of_le i.isLt hlen)).toWeierstrass
            (hv.1 i.val (lt_of_lt_of_le i.isLt hlen)) := by
  have hmin : min params.gens.size vals.size = vals.size := Nat.min_eq_right hlen
  have hUS' : min params.gens.size vals.size * 64 < USize.size := by rw [hmin]; exact hUS
  have hspec_eq :
      msmSpecSum params.gens vals hv.1 =
        ∑ i : Fin vals.size,
          vals[i.val].toNat •
            (params.gens[i.val]'(lt_of_lt_of_le i.isLt hlen)).toWeierstrass
              (hv.1 i.val (lt_of_lt_of_le i.isLt hlen)) := by
    let f : Nat → (shortWeierstrass Vesta.b).toAffine.Point := fun i =>
      if hi : i < vals.size then
        vals[i].toNat •
          (params.gens[i]'(lt_of_lt_of_le hi hlen)).toWeierstrass
            (hv.1 i (lt_of_lt_of_le hi hlen))
      else 0
    have hfin :
        (∑ i : Fin vals.size,
          vals[i.val].toNat •
            (params.gens[i.val]'(lt_of_lt_of_le i.isLt hlen)).toWeierstrass
              (hv.1 i.val (lt_of_lt_of_le i.isLt hlen))) =
        ∑ i : Fin vals.size, f i.val := by
      apply Finset.sum_congr rfl; intro i _; simp [f, i.isLt]
    rw [msmSpecSum_eq_sum_range, hmin, hfin, Fin.sum_univ_eq_sum_range]
    apply Finset.sum_congr rfl
    intro i hi
    have hilt : i < vals.size := Finset.mem_range.mp hi
    have hig : i < params.gens.size := lt_of_lt_of_le hilt hlen
    simp only [f, hilt, hig, ↓reduceDIte, pallasFp_toLimbs4_toNat_eq]
    rw [getElem!_pos vals i hilt]
  rw [← hspec_eq]
  unfold commit
  by_cases hp : params.packedBases.size = params.gens.size * 64
  · have hbp : (params.packedBases.size == params.gens.size * 64) = true := beq_iff_eq.mpr hp
    have hpeq : params.packedBases = packBases params.gens := hv.2.2 hp
    have hEq : (if (params.packedBases.size == params.gens.size * 64) = true then
        msmPrepacked params.packedBases vals else msm params.gens vals) =
      msmPrepacked (packBases params.gens) vals := by rw [hbp]; simp only [↓reduceIte, hpeq]
    have htw := msmPrepacked_toWeierstrass params.gens vals hUS' hv.1
    simpa only [hEq] using htw
  · have hbp : (params.packedBases.size == params.gens.size * 64) = false := beq_eq_false_iff_ne.mpr hp
    have hEq : (if (params.packedBases.size == params.gens.size * 64) = true then
        msmPrepacked params.packedBases vals else msm params.gens vals) =
      msm params.gens vals := by rw [hbp]; simp only [Bool.false_eq_true, ↓reduceIte]
    have htw := msm_toWeierstrass params.gens vals hUS' hv.1
    simpa only [hEq] using htw

theorem commitBlinded_isOnCurve (params : GeneratorParams) (vals : Array PallasFp) (r : PallasFp)
    (hv : params.Valid) (hlen : vals.size ≤ params.gens.size)
    (hUS : vals.size * 64 < USize.size) :
    (commitBlinded params vals r).isOnCurve = true :=
  Jacobian.isOnCurve_add (commit_isOnCurve params vals hv hlen hUS)
    (Affine.isOnCurve_scalarMul hv.2.1 r)

theorem commitBlinded_toWeierstrass (params : GeneratorParams) (vals : Array PallasFp) (r : PallasFp)
    (hv : params.Valid) (hlen : vals.size ≤ params.gens.size)
    (hUS : vals.size * 64 < USize.size) :
    (commitBlinded params vals r).toWeierstrass (commitBlinded_isOnCurve params vals r hv hlen hUS) =
      (∑ i : Fin vals.size,
        vals[i.val].toNat •
          (params.gens[i.val]'(lt_of_lt_of_le i.isLt hlen)).toWeierstrass
            (hv.1 i.val (lt_of_lt_of_le i.isLt hlen))) +
      r.toNat • params.h.toWeierstrass hv.2.1 := by
  unfold commitBlinded
  rw [Jacobian.toWeierstrass_add (commit_isOnCurve params vals hv hlen hUS)
      (Affine.isOnCurve_scalarMul hv.2.1 r),
    commit_toWeierstrass params vals hv hlen hUS,
    Affine.toWeierstrass_scalarMul]

theorem commitAffine_isOnCurve (params : GeneratorParams) (vals : Array PallasFp)
    (hv : params.Valid) (hlen : vals.size ≤ params.gens.size)
    (hUS : vals.size * 64 < USize.size) :
    (commitAffine params vals).isOnCurve = true :=
  Jacobian.isOnCurve_toAffine (commit_isOnCurve params vals hv hlen hUS)

theorem commitAffine_toWeierstrass (params : GeneratorParams) (vals : Array PallasFp)
    (hv : params.Valid) (hlen : vals.size ≤ params.gens.size)
    (hUS : vals.size * 64 < USize.size) :
    (commitAffine params vals).toWeierstrass (commitAffine_isOnCurve params vals hv hlen hUS) =
      ∑ i : Fin vals.size,
        vals[i.val].toNat •
          (params.gens[i.val]'(lt_of_lt_of_le i.isLt hlen)).toWeierstrass
            (hv.1 i.val (lt_of_lt_of_le i.isLt hlen)) :=
  commit_toWeierstrass params vals hv hlen hUS

theorem commitBlindedAffine_isOnCurve (params : GeneratorParams) (vals : Array PallasFp) (r : PallasFp)
    (hv : params.Valid) (hlen : vals.size ≤ params.gens.size)
    (hUS : vals.size * 64 < USize.size) :
    (commitBlindedAffine params vals r).isOnCurve = true :=
  Jacobian.isOnCurve_toAffine (commitBlinded_isOnCurve params vals r hv hlen hUS)

/-- Exact Pedersen commitment evaluation theorem for `Vesta.commitBlindedAffine` (unconditional,
requiring no curve-order assumption). -/
theorem commitBlindedAffine_toWeierstrass (params : GeneratorParams) (vals : Array PallasFp)
    (r : PallasFp) (hv : params.Valid) (hlen : vals.size ≤ params.gens.size)
    (hUS : vals.size * 64 < USize.size) :
    (commitBlindedAffine params vals r).toWeierstrass
      (commitBlindedAffine_isOnCurve params vals r hv hlen hUS) =
      (∑ i : Fin vals.size,
        vals[i.val].toNat •
          (params.gens[i.val]'(lt_of_lt_of_le i.isLt hlen)).toWeierstrass
            (hv.1 i.val (lt_of_lt_of_le i.isLt hlen))) +
      r.toNat • params.h.toWeierstrass hv.2.1 :=
  commitBlinded_toWeierstrass params vals r hv hlen hUS

/-- Additive homomorphism of `Vesta.commitBlindedAffine`:
`commit(v1 + r · v2, r1 + r · r2) = commit(v1, r1) + r · commit(v2, r2)` in Mathlib's
`(shortWeierstrass Vesta.b).toAffine.Point` group, under the generator order hypotheses
`Pasta.p • G_i = 0` and `Pasta.p • H = 0`. -/
theorem commitBlindedAffine_homomorphic
    (params : GeneratorParams) (v1 v2 vFold : Array PallasFp) (r1 r2 r : PallasFp)
    (hv : params.Valid)
    (heq : v1.size = v2.size)
    (hfold_sz : vFold.size = v1.size)
    (hfold_get : ∀ i (hi : i < v1.size),
      vFold[i]'(hfold_sz ▸ hi) = v1[i] + r * v2[i]'(heq ▸ hi))
    (hlen : v1.size ≤ params.gens.size)
    (hUS : v1.size * 64 < USize.size)
    (hOrderG : ∀ i (hi : i < v1.size),
      Pasta.p • (params.gens[i]'(lt_of_lt_of_le hi hlen)).toWeierstrass
        (hv.1 i (lt_of_lt_of_le hi hlen)) = 0)
    (hOrderH : Pasta.p • params.h.toWeierstrass hv.2.1 = 0) :
    (commitBlindedAffine params vFold (r1 + r * r2)).toWeierstrass
      (commitBlindedAffine_isOnCurve params vFold (r1 + r * r2) hv (hfold_sz ▸ hlen) (hfold_sz ▸ hUS)) =
    (commitBlindedAffine params v1 r1).toWeierstrass
      (commitBlindedAffine_isOnCurve params v1 r1 hv hlen hUS) +
    r.toNat • (commitBlindedAffine params v2 r2).toWeierstrass
      (commitBlindedAffine_isOnCurve params v2 r2 hv (heq ▸ hlen) (heq ▸ hUS)) := by
  rw [commitBlindedAffine_toWeierstrass params vFold (r1 + r * r2) hv (hfold_sz ▸ hlen) (hfold_sz ▸ hUS),
    commitBlindedAffine_toWeierstrass params v1 r1 hv hlen hUS,
    commitBlindedAffine_toWeierstrass params v2 r2 hv (heq ▸ hlen) (heq ▸ hUS)]
  rw [smul_add, Finset.smul_sum]
  have hsum_fold :
      (∑ i : Fin vFold.size,
        vFold[i.val].toNat •
          (params.gens[i.val]'(lt_of_lt_of_le i.isLt (hfold_sz ▸ hlen))).toWeierstrass
            (hv.1 i.val (lt_of_lt_of_le i.isLt (hfold_sz ▸ hlen)))) =
      ∑ i : Fin v1.size,
        (v1[i.val].toNat •
          (params.gens[i.val]'(lt_of_lt_of_le i.isLt hlen)).toWeierstrass
            (hv.1 i.val (lt_of_lt_of_le i.isLt hlen)) +
         r.toNat • (v2[i.val]'(heq ▸ i.isLt)).toNat •
          (params.gens[i.val]'(lt_of_lt_of_le i.isLt hlen)).toWeierstrass
            (hv.1 i.val (lt_of_lt_of_le i.isLt hlen))) := by
    let f1 : Nat → (shortWeierstrass Vesta.b).toAffine.Point := fun i =>
      if hi : i < vFold.size then
        vFold[i].toNat •
          (params.gens[i]'(lt_of_lt_of_le hi (hfold_sz ▸ hlen))).toWeierstrass
            (hv.1 i (lt_of_lt_of_le hi (hfold_sz ▸ hlen)))
      else 0
    let f2 : Nat → (shortWeierstrass Vesta.b).toAffine.Point := fun i =>
      if hi : i < v1.size then
        v1[i].toNat •
          (params.gens[i]'(lt_of_lt_of_le hi hlen)).toWeierstrass
            (hv.1 i (lt_of_lt_of_le hi hlen)) +
        r.toNat • (v2[i]'(heq ▸ hi)).toNat •
          (params.gens[i]'(lt_of_lt_of_le hi hlen)).toWeierstrass
            (hv.1 i (lt_of_lt_of_le hi hlen))
      else 0
    have hl : (∑ i : Fin vFold.size,
        vFold[i.val].toNat •
          (params.gens[i.val]'(lt_of_lt_of_le i.isLt (hfold_sz ▸ hlen))).toWeierstrass
            (hv.1 i.val (lt_of_lt_of_le i.isLt (hfold_sz ▸ hlen)))) =
        ∑ i : Fin vFold.size, f1 i.val :=
      Finset.sum_congr rfl (fun i _ => by simp [f1, i.isLt])
    have hr : (∑ i : Fin v1.size,
        (v1[i.val].toNat •
          (params.gens[i.val]'(lt_of_lt_of_le i.isLt hlen)).toWeierstrass
            (hv.1 i.val (lt_of_lt_of_le i.isLt hlen)) +
         r.toNat • (v2[i.val]'(heq ▸ i.isLt)).toNat •
          (params.gens[i.val]'(lt_of_lt_of_le i.isLt hlen)).toWeierstrass
            (hv.1 i.val (lt_of_lt_of_le i.isLt hlen)))) =
        ∑ i : Fin v1.size, f2 i.val :=
      Finset.sum_congr rfl (fun i _ => by simp [f2, i.isLt])
    rw [hl, hr, Fin.sum_univ_eq_sum_range, Fin.sum_univ_eq_sum_range, hfold_sz]
    apply Finset.sum_congr rfl
    intro i hi
    have hilt : i < v1.size := Finset.mem_range.mp hi
    have hilt' : i < vFold.size := hfold_sz ▸ hilt
    simp only [f1, f2, hilt, hilt', ↓reduceDIte]
    rw [hfold_get i hilt, pallasFp_toNat_add,
      nsmul_mod_eq_of_order_zero (hOrderG i hilt), add_nsmul,
      pallasFp_toNat_mul, nsmul_mod_eq_of_order_zero (hOrderG i hilt), mul_nsmul']
  have hsum_v2 :
      (∑ i : Fin v2.size,
        r.toNat • v2[i.val].toNat •
          (params.gens[i.val]'(lt_of_lt_of_le i.isLt (heq ▸ hlen))).toWeierstrass
            (hv.1 i.val (lt_of_lt_of_le i.isLt (heq ▸ hlen)))) =
      ∑ i : Fin v1.size,
        r.toNat • (v2[i.val]'(heq ▸ i.isLt)).toNat •
          (params.gens[i.val]'(lt_of_lt_of_le i.isLt hlen)).toWeierstrass
            (hv.1 i.val (lt_of_lt_of_le i.isLt hlen)) := by
    let g1 : Nat → (shortWeierstrass Vesta.b).toAffine.Point := fun i =>
      if hi : i < v2.size then
        r.toNat • v2[i].toNat •
          (params.gens[i]'(lt_of_lt_of_le hi (heq ▸ hlen))).toWeierstrass
            (hv.1 i (lt_of_lt_of_le hi (heq ▸ hlen)))
      else 0
    let g2 : Nat → (shortWeierstrass Vesta.b).toAffine.Point := fun i =>
      if hi : i < v1.size then
        r.toNat • (v2[i]'(heq ▸ hi)).toNat •
          (params.gens[i]'(lt_of_lt_of_le hi hlen)).toWeierstrass
            (hv.1 i (lt_of_lt_of_le hi hlen))
      else 0
    have hl : (∑ i : Fin v2.size,
        r.toNat • v2[i.val].toNat •
          (params.gens[i.val]'(lt_of_lt_of_le i.isLt (heq ▸ hlen))).toWeierstrass
            (hv.1 i.val (lt_of_lt_of_le i.isLt (heq ▸ hlen)))) =
        ∑ i : Fin v2.size, g1 i.val :=
      Finset.sum_congr rfl (fun i _ => by simp [g1, i.isLt])
    have hr : (∑ i : Fin v1.size,
        r.toNat • (v2[i.val]'(heq ▸ i.isLt)).toNat •
          (params.gens[i.val]'(lt_of_lt_of_le i.isLt hlen)).toWeierstrass
            (hv.1 i.val (lt_of_lt_of_le i.isLt hlen))) =
        ∑ i : Fin v1.size, g2 i.val :=
      Finset.sum_congr rfl (fun i _ => by simp [g2, i.isLt])
    rw [hl, hr, Fin.sum_univ_eq_sum_range, Fin.sum_univ_eq_sum_range, ← heq]
    apply Finset.sum_congr rfl
    intro i hi
    have hilt : i < v1.size := Finset.mem_range.mp hi
    have hilt2 : i < v2.size := heq ▸ hilt
    simp only [g1, g2, hilt, hilt2, ↓reduceDIte]
  have hblind :
      (r1 + r * r2).toNat • params.h.toWeierstrass hv.2.1 =
        r1.toNat • params.h.toWeierstrass hv.2.1 +
        r.toNat • r2.toNat • params.h.toWeierstrass hv.2.1 := by
    rw [pallasFp_toNat_add, nsmul_mod_eq_of_order_zero hOrderH, add_nsmul,
      pallasFp_toNat_mul, nsmul_mod_eq_of_order_zero hOrderH, mul_nsmul']
  rw [hsum_fold, Finset.sum_add_distrib, hsum_v2, hblind]
  abel

/-- Runtime `Affine` equality form of `commitBlindedAffine_homomorphic`. -/
theorem commitBlindedAffine_homomorphic_affine
    (params : GeneratorParams) (v1 v2 vFold : Array PallasFp) (r1 r2 r : PallasFp)
    (hv : params.Valid)
    (heq : v1.size = v2.size)
    (hfold_sz : vFold.size = v1.size)
    (hfold_get : ∀ i (hi : i < v1.size),
      vFold[i]'(hfold_sz ▸ hi) = v1[i] + r * v2[i]'(heq ▸ hi))
    (hlen : v1.size ≤ params.gens.size)
    (hUS : v1.size * 64 < USize.size)
    (hOrderG : ∀ i (hi : i < v1.size),
      Pasta.p • (params.gens[i]'(lt_of_lt_of_le hi hlen)).toWeierstrass
        (hv.1 i (lt_of_lt_of_le hi hlen)) = 0)
    (hOrderH : Pasta.p • params.h.toWeierstrass hv.2.1 = 0) :
    commitBlindedAffine params vFold (r1 + r * r2) =
      ((commitBlindedAffine params v1 r1).toJacobian.add
        ((commitBlindedAffine params v2 r2).scalarMul r)).toAffine := by
  have hc1 := commitBlindedAffine_isOnCurve params v1 r1 hv hlen hUS
  have hc2 := commitBlindedAffine_isOnCurve params v2 r2 hv (heq ▸ hlen) (heq ▸ hUS)
  have hcf := commitBlindedAffine_isOnCurve params vFold (r1 + r * r2) hv
    (hfold_sz ▸ hlen) (hfold_sz ▸ hUS)
  have hrhs_on : ((commitBlindedAffine params v1 r1).toJacobian.add
      ((commitBlindedAffine params v2 r2).scalarMul r)).isOnCurve = true :=
    Jacobian.isOnCurve_add (Jacobian.isOnCurve_ofAffine hc1) (Affine.isOnCurve_scalarMul hc2 r)
  apply Affine.toWeierstrass_injective hcf (Jacobian.isOnCurve_toAffine hrhs_on)
  rw [Jacobian.toWeierstrass_toAffine _ hrhs_on,
    Jacobian.toWeierstrass_add (Jacobian.isOnCurve_ofAffine hc1) (Affine.isOnCurve_scalarMul hc2 r),
    Affine.toWeierstrass_scalarMul hc2]
  have hof : (commitBlindedAffine params v1 r1).toJacobian.toWeierstrass
      (Jacobian.isOnCurve_ofAffine hc1) =
      (commitBlindedAffine params v1 r1).toWeierstrass hc1 := by
    change (commitBlindedAffine params v1 r1).toJacobian.toAffine.toWeierstrass _ = _
    simp only [Jacobian.toAffine_ofAffine hc1]
  rw [hof]
  exact commitBlindedAffine_homomorphic params v1 v2 vFold r1 r2 r hv heq hfold_sz hfold_get
    hlen hUS hOrderG hOrderH

/-- Corollary of `commitBlindedAffine_homomorphic` given a uniform curve-order hypothesis
`∀ P, Pasta.p • P = 0` on `(shortWeierstrass Vesta.b).toAffine.Point`. -/
theorem commitBlindedAffine_homomorphic_of_order
    (params : GeneratorParams) (v1 v2 vFold : Array PallasFp) (r1 r2 r : PallasFp)
    (hv : params.Valid)
    (heq : v1.size = v2.size)
    (hfold_sz : vFold.size = v1.size)
    (hfold_get : ∀ i (hi : i < v1.size),
      vFold[i]'(hfold_sz ▸ hi) = v1[i] + r * v2[i]'(heq ▸ hi))
    (hlen : v1.size ≤ params.gens.size)
    (hUS : v1.size * 64 < USize.size)
    (hOrder : ∀ P : (shortWeierstrass Vesta.b).toAffine.Point, Pasta.p • P = 0) :
    (commitBlindedAffine params vFold (r1 + r * r2)).toWeierstrass
      (commitBlindedAffine_isOnCurve params vFold (r1 + r * r2) hv (hfold_sz ▸ hlen) (hfold_sz ▸ hUS)) =
    (commitBlindedAffine params v1 r1).toWeierstrass
      (commitBlindedAffine_isOnCurve params v1 r1 hv hlen hUS) +
    r.toNat • (commitBlindedAffine params v2 r2).toWeierstrass
      (commitBlindedAffine_isOnCurve params v2 r2 hv (heq ▸ hlen) (heq ▸ hUS)) :=
  commitBlindedAffine_homomorphic params v1 v2 vFold r1 r2 r hv heq hfold_sz hfold_get
    hlen hUS (fun _ _ => hOrder _) (hOrder _)

theorem commitChecked_eq (params : GeneratorParams) (vals : Array PallasFp)
    (hv : params.Valid) (hlen : vals.size ≤ params.gens.size) :
    commitChecked params vals = .ok (commit params vals) := by
  unfold commitChecked commit
  have hng : ¬(vals.size > params.gens.size) := Nat.not_lt.mpr hlen
  simp only [hng, ↓reduceIte]
  by_cases hp : params.packedBases.size = params.gens.size * 64
  · have hbp : (params.packedBases.size == params.gens.size * 64) = true := beq_iff_eq.mpr hp
    rw [hbp]; simp only [↓reduceIte, hv.2.2 hp]
    exact msmPrepackedChecked_eq params.gens vals hlen
  · have hbp : (params.packedBases.size == params.gens.size * 64) = false := beq_eq_false_iff_ne.mpr hp
    rw [hbp]; simp only [Bool.false_eq_true, ↓reduceIte]
    exact msmChecked_eq params.gens vals hlen

theorem commitBlindedChecked_eq (params : GeneratorParams) (vals : Array PallasFp) (r : PallasFp)
    (hv : params.Valid) (hlen : vals.size ≤ params.gens.size) :
    commitBlindedChecked params vals r = .ok (commitBlinded params vals r) := by
  unfold commitBlindedChecked commitBlinded
  rw [commitChecked_eq params vals hv hlen]
  rfl

theorem commitAffineChecked_eq (params : GeneratorParams) (vals : Array PallasFp)
    (hv : params.Valid) (hlen : vals.size ≤ params.gens.size) :
    commitAffineChecked params vals = .ok (commitAffine params vals) := by
  unfold commitAffineChecked commitAffine
  rw [commitChecked_eq params vals hv hlen]
  rfl

theorem commitBlindedAffineChecked_eq (params : GeneratorParams) (vals : Array PallasFp)
    (r : PallasFp) (hv : params.Valid) (hlen : vals.size ≤ params.gens.size) :
    commitBlindedAffineChecked params vals r = .ok (commitBlindedAffine params vals r) := by
  unfold commitBlindedAffineChecked commitBlindedAffine
  rw [commitBlindedChecked_eq params vals r hv hlen]
  rfl

end Vesta

end Lurk
