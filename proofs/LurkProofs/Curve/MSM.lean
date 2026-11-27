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

set_option experimental.vcgen true

open scoped Std.WP

namespace Lurk

/-! ## Section 1: Little-endian `ByteArray` packing & `USize` reading -/

namespace MSM

private theorem byteArray_size_eq (ba : ByteArray) : ba.size = ba.data.size := rfl
private theorem byteArray_uget_eq (ba : ByteArray) (i : USize) (h : i.toNat < ba.size) :
    ba.uget i h = ba.data[i.toNat] := rfl
private theorem byteArray_push_size (ba : ByteArray) (b : UInt8) : (ba.push b).size = ba.size + 1 :=
  Array.size_push (v := b)
private theorem byteArray_push_get_lt (ba : ByteArray) (b : UInt8) {i : Nat}
    (h1 : i < (ba.push b).data.size) (hi : i < ba.size) : (ba.push b).data[i]'h1 = ba.data[i] :=
  Array.getElem_push_lt hi
private theorem byteArray_push_get_eq (ba : ByteArray) (b : UInt8) {i : Nat}
    (h1 : i < (ba.push b).data.size) (hi : i = ba.size) : (ba.push b).data[i]'h1 = b := by
  subst hi; exact Array.getElem_push_eq

theorem pushU64LE_size (ba : ByteArray) (v : UInt64) : (pushU64LE ba v).size = ba.size + 8 := by
  unfold pushU64LE; simp only [byteArray_push_size]

theorem pushU64LE_get_lt (ba : ByteArray) (v : UInt64) {i : Nat} (hi : i < ba.size) :
    (pushU64LE ba v).data[i]'(by rw [← byteArray_size_eq, pushU64LE_size]; omega) = ba.data[i] := by
  generalize_proofs hlt
  dsimp only [pushU64LE] at hlt ⊢
  rw [byteArray_push_get_lt _ _ _ (by simp only [byteArray_push_size]; omega),
      byteArray_push_get_lt _ _ _ (by simp only [byteArray_push_size]; omega),
      byteArray_push_get_lt _ _ _ (by simp only [byteArray_push_size]; omega),
      byteArray_push_get_lt _ _ _ (by simp only [byteArray_push_size]; omega),
      byteArray_push_get_lt _ _ _ (by simp only [byteArray_push_size]; omega),
      byteArray_push_get_lt _ _ _ (by simp only [byteArray_push_size]; omega),
      byteArray_push_get_lt _ _ _ (by simp only [byteArray_push_size]; omega),
      byteArray_push_get_lt _ _ _ hi]

private theorem pushU64LE_get_offset (ba : ByteArray) (v : UInt64) :
    let ba' := pushU64LE ba v; have hs : ba'.data.size = ba.size + 8 := pushU64LE_size ba v
    (ba'.data[ba.size]'(by omega) = v.toUInt8) ∧ (ba'.data[ba.size + 1]'(by omega) = (v >>> 8).toUInt8) ∧
    (ba'.data[ba.size + 2]'(by omega) = (v >>> 16).toUInt8) ∧ (ba'.data[ba.size + 3]'(by omega) = (v >>> 24).toUInt8) ∧
    (ba'.data[ba.size + 4]'(by omega) = (v >>> 32).toUInt8) ∧ (ba'.data[ba.size + 5]'(by omega) = (v >>> 40).toUInt8) ∧
    (ba'.data[ba.size + 6]'(by omega) = (v >>> 48).toUInt8) ∧ (ba'.data[ba.size + 7]'(by omega) = (v >>> 56).toUInt8) := by
  dsimp only [pushU64LE]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    (repeat rw [byteArray_push_get_lt _ _ _ (by simp only [byteArray_push_size]; omega)];
     exact byteArray_push_get_eq _ _ _ (by simp only [byteArray_push_size]))

private theorem uint64_toNat_ofNat_lt64 {k : Nat} (hk : k < 64) : k.toUInt64.toNat % 64 = k := by
  rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega : k < 2 ^ 64), Nat.mod_eq_of_lt hk]

/-- Little-endian 8-byte reconstruction of a `UInt64`, proved via kernel-only `bv_normalize`
and `grind` (zero `Lean.ofReduceBool`, `D41`). -/
private theorem uint64_reconstruct_le (v : UInt64) :
    v.toUInt8.toUInt64 ||| ((v >>> 8).toUInt8.toUInt64 <<< 8) ||| ((v >>> 16).toUInt8.toUInt64 <<< 16) |||
      ((v >>> 24).toUInt8.toUInt64 <<< 24) ||| ((v >>> 32).toUInt8.toUInt64 <<< 32) |||
      ((v >>> 40).toUInt8.toUInt64 <<< 40) ||| ((v >>> 48).toUInt8.toUInt64 <<< 48) |||
      ((v >>> 56).toUInt8.toUInt64 <<< 56) = v := by
  apply UInt64.eq_of_toBitVec_eq; bv_normalize
  rename_i h1 h2; clear h1; simp only [Bool.not_eq_true', beq_eq_false_iff_ne] at h2
  exfalso; apply h2; clear h2
  ext i hi; simp only [BitVec.getElem_not, BitVec.getElem_and]; grind (splits := 16)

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
  ByteArrayHasU64LE ba off v.l0 ∧ ByteArrayHasU64LE ba (off + 8) v.l1 ∧
  ByteArrayHasU64LE ba (off + 16) v.l2 ∧ ByteArrayHasU64LE ba (off + 24) v.l3

theorem byteArrayHasU64LE_pushU64LE_self (ba : ByteArray) (v : UInt64) :
    ByteArrayHasU64LE (pushU64LE ba v) ba.size v :=
  ⟨by rw [pushU64LE_size], pushU64LE_get_offset ba v⟩

theorem byteArrayHasU64LE_pushU64LE_old {ba : ByteArray} {off : Nat} {u : UInt64}
    (h : ByteArrayHasU64LE ba off u) (v : UInt64) :
    ByteArrayHasU64LE (pushU64LE ba v) off u := by
  obtain ⟨hsz, h0, h1, h2, h3, h4, h5, h6, h7⟩ := h
  refine ⟨by rw [pushU64LE_size]; omega, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    rwa [pushU64LE_get_lt ba v (by omega)]

theorem pushLimbs4LE_size (ba : ByteArray) (v : Limbs4) : (pushLimbs4LE ba v).size = ba.size + 32 := by
  unfold pushLimbs4LE; simp only [pushU64LE_size]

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
    simp only [pushU64LE_size, show ba.size + 8 + 8 = ba.size + 16 by omega] at h
    exact byteArrayHasU64LE_pushU64LE_old h v.l3
  · have h := byteArrayHasU64LE_pushU64LE_self
      (pushU64LE (pushU64LE (pushU64LE ba v.l0) v.l1) v.l2) v.l3
    simpa only [pushU64LE_size, show ba.size + 8 + 8 + 8 = ba.size + 24 by omega] using h

theorem byteArrayHasLimbs4LE_pushLimbs4LE_old {ba : ByteArray} {off : Nat} {u : Limbs4}
    (h : ByteArrayHasLimbs4LE ba off u) (v : Limbs4) :
    ByteArrayHasLimbs4LE (pushLimbs4LE ba v) off u := by
  obtain ⟨_, _, _, _⟩ := h; unfold pushLimbs4LE
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
    exact byteArrayHasU64LE_pushU64LE_old (byteArrayHasU64LE_pushU64LE_old
      (byteArrayHasU64LE_pushU64LE_old (byteArrayHasU64LE_pushU64LE_old ‹_› v.l0) v.l1) v.l2) v.l3

private theorem usize_toNat_ofNat_lt {a : Nat} (h : a < USize.size) : (USize.ofNat a).toNat = a :=
  USize.toNat_ofNat_of_lt h

theorem ugetU64LE_eq_of_has {ba : ByteArray} {off : USize} {v : UInt64}
    (h1 : off.toNat + 8 ≤ ba.size) (h2 : off.toNat + 8 < USize.size)
    (hhas : ByteArrayHasU64LE ba off.toNat v) :
    ugetU64LE ba off h1 h2 = v := by
  obtain ⟨_, b0, b1, b2, b3, b4, b5, b6, b7⟩ := hhas
  have hg : ∀ (idx : USize) (h : idx.toNat < ba.size) (k : Nat) (hk : idx.toNat = off.toNat + k)
      (b : UInt8) (hb : ba.data[off.toNat + k]'(by rw [← byteArray_size_eq]; omega) = b),
      ba.uget idx h = b := fun idx h k hk b hb => by
    rw [byteArray_uget_eq]; simpa only [hk] using hb
  unfold ugetU64LE
  rw [hg off _ 0 (by omega) _ b0,
      hg (off + 1) _ 1 (usize_add_toNat (off := off) (k := 1) (by omega)) _ b1,
      hg (off + 2) _ 2 (usize_add_toNat (off := off) (k := 2) (by omega)) _ b2,
      hg (off + 3) _ 3 (usize_add_toNat (off := off) (k := 3) (by omega)) _ b3,
      hg (off + 4) _ 4 (usize_add_toNat (off := off) (k := 4) (by omega)) _ b4,
      hg (off + 5) _ 5 (usize_add_toNat (off := off) (k := 5) (by omega)) _ b5,
      hg (off + 6) _ 6 (usize_add_toNat (off := off) (k := 6) (by omega)) _ b6,
      hg (off + 7) _ 7 (usize_add_toNat (off := off) (k := 7) (by omega)) _ b7]
  exact uint64_reconstruct_le v

private theorem ugetU64LE_ofNat {ba : ByteArray} {a : Nat} {v : UInt64}
    (ha : a + 8 ≤ ba.size) (hUS : a + 8 < USize.size) (hhas : ByteArrayHasU64LE ba a v) :
    ugetU64LE ba (USize.ofNat a)
      (by rw [usize_toNat_ofNat_lt (by omega)]; exact ha)
      (by rw [usize_toNat_ofNat_lt (by omega)]; exact hUS) = v :=
  ugetU64LE_eq_of_has _ _ (by rw [usize_toNat_ofNat_lt (by omega)]; exact hhas)

private theorem ugetU64LE_ofNat_add {ba : ByteArray} {a kn : Nat} (k : USize) {v : UInt64}
    (hk : k.toNat = kn) (ha : a + kn + 8 ≤ ba.size) (hUS : a + kn + 8 < USize.size)
    (hhas : ByteArrayHasU64LE ba (a + kn) v) :
    ugetU64LE ba (USize.ofNat a + k)
      (by have hlt : a + kn < 2 ^ System.Platform.numBits := by simpa [USize.size] using (by omega : a + kn < USize.size)
          rw [USize.toNat_add, usize_toNat_ofNat_lt (by omega), hk, Nat.mod_eq_of_lt hlt]; exact ha)
      (by have hlt : a + kn < 2 ^ System.Platform.numBits := by simpa [USize.size] using (by omega : a + kn < USize.size)
          rw [USize.toNat_add, usize_toNat_ofNat_lt (by omega), hk, Nat.mod_eq_of_lt hlt]; exact hUS) = v :=
  ugetU64LE_eq_of_has _ _
    (by have hlt : a + kn < 2 ^ System.Platform.numBits := by simpa [USize.size] using (by omega : a + kn < USize.size)
        rw [USize.toNat_add, usize_toNat_ofNat_lt (by omega), hk, Nat.mod_eq_of_lt hlt]; exact hhas)

/-! ## Section 2: Signed-digit window recoding -/

private theorem nat_testBit_add_mul_pow {a b n k : Nat} (ha : a < 2 ^ n) :
    (a + 2 ^ n * b).testBit k = if k < n then a.testBit k else b.testBit (k - n) := by
  rw [Nat.add_comm]; by_cases hk : k < n <;> simp only [hk, ↓reduceIte, Nat.testBit_eq_decide_div_mod_eq]
  · have hpow : 2 ^ n * b = 2 ^ k * (2 ^ (n - k) * b) := by
      rw [← Nat.mul_assoc, ← Nat.pow_add, show k + (n - k) = n by omega]
    rw [hpow, Nat.mul_add_div (Nat.pow_pos (by omega : 0 < 2))]
    rcases dvd_pow_self 2 (by omega : n - k ≠ 0) with ⟨t, ht⟩
    rw [ht, Nat.mul_assoc, Nat.mul_add_mod]
  · have hpow : 2 ^ k = 2 ^ n * 2 ^ (k - n) := by rw [← Nat.pow_add, show n + (k - n) = k by omega]
    rw [hpow, ← Nat.div_div_eq_div_mul, Nat.mul_add_div (Nat.pow_pos (by omega : 0 < 2)),
      Nat.div_eq_of_lt ha, Nat.add_zero]

private theorem limbs4_toNat_testBit (s : Limbs4) (k : Nat) :
    s.toNat.testBit k =
      if k < 64 then s.l0.toNat.testBit k
      else if k < 128 then s.l1.toNat.testBit (k - 64)
      else if k < 192 then s.l2.toNat.testBit (k - 128)
      else if k < 256 then s.l3.toNat.testBit (k - 192)
      else false := by
  have hto : s.toNat =
      s.l0.toNat + 2 ^ 64 * (s.l1.toNat + 2 ^ 64 * (s.l2.toNat + 2 ^ 64 * s.l3.toNat)) := by
    unfold Limbs4.toNat; ring
  rw [hto, nat_testBit_add_mul_pow s.l0.toNat_lt_size]
  split_ifs with h0 h1 h2 h3
  · rfl
  · rw [nat_testBit_add_mul_pow s.l1.toNat_lt_size]; simp [show k - 64 < 64 by omega]
  · rw [nat_testBit_add_mul_pow s.l1.toNat_lt_size]; simp only [show ¬(k - 64 < 64) by omega, ↓reduceIte,
      show k - 64 - 64 = k - 128 by omega]
    rw [nat_testBit_add_mul_pow s.l2.toNat_lt_size]; simp only [show k - 128 < 64 by omega, ↓reduceIte]
  · rw [nat_testBit_add_mul_pow s.l1.toNat_lt_size]; simp only [show ¬(k - 64 < 64) by omega, ↓reduceIte,
      show k - 64 - 64 = k - 128 by omega]
    rw [nat_testBit_add_mul_pow s.l2.toNat_lt_size]; simp only [show ¬(k - 128 < 64) by omega, ↓reduceIte,
      show k - 128 - 64 = k - 192 by omega]
  · rw [nat_testBit_add_mul_pow s.l1.toNat_lt_size]; simp only [show ¬(k - 64 < 64) by omega, ↓reduceIte,
      show k - 64 - 64 = k - 128 by omega]
    rw [nat_testBit_add_mul_pow s.l2.toNat_lt_size]; simp only [show ¬(k - 128 < 64) by omega, ↓reduceIte,
      show k - 128 - 64 = k - 192 by omega]
    exact Nat.testBit_lt_two_pow
      (lt_of_lt_of_le s.l3.toNat_lt_size (Nat.pow_le_pow_right (by omega : 0 < 2) (show 64 ≤ k - 192 by omega)))

private theorem selectLimb4_toNat_testBit (s : Limbs4) (idx j : Nat) (hj : j < 64) :
    (selectLimb4 s.l0 s.l1 s.l2 s.l3 idx).toNat.testBit j = s.toNat.testBit (64 * idx + j) := by
  rw [limbs4_toNat_testBit]
  match idx with
  | 0 => simp [selectLimb4, hj]
  | 1 => simp [selectLimb4, show ¬(64 * 1 + j < 64) by omega, show 64 * 1 + j < 128 by omega]
  | 2 => simp [selectLimb4, show ¬(64 * 2 + j < 64) by omega, show ¬(64 * 2 + j < 128) by omega,
      show 64 * 2 + j < 192 by omega]
  | 3 => simp [selectLimb4, show ¬(64 * 3 + j < 64) by omega, show ¬(64 * 3 + j < 128) by omega,
      show ¬(64 * 3 + j < 192) by omega, show 64 * 3 + j < 256 by omega]
  | idx + 4 =>
    simp [selectLimb4, show ¬(64 * (idx + 4) + j < 64) by omega, show ¬(64 * (idx + 4) + j < 128) by omega,
      show ¬(64 * (idx + 4) + j < 192) by omega, show ¬(64 * (idx + 4) + j < 256) by omega]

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
  have hguard : (c == 0 || c > 63) = false := by simp; omega
  rw [hguard]; simp only [Bool.false_eq_true, ↓reduceIte]
  by_cases hsp : w * c % 64 + c ≤ 64 <;> simp [hsp, show ¬(w * c % 64 + c > 64) ↔ w * c % 64 + c ≤ 64 by omega]

private theorem uint64_one_shiftLeft_toNat (k : Nat) (hk : k < 64) :
    ((1 : UInt64) <<< k.toUInt64).toNat = 2 ^ k := by
  rw [UInt64.toNat_shiftLeft, uint64_toNat_ofNat_lt64 hk, show (1 : UInt64).toNat = 1 from rfl,
    Nat.shiftLeft_eq, Nat.one_mul, Nat.mod_eq_of_lt (Nat.pow_lt_pow_right (by omega) hk)]

private theorem uint64_mask_toNat (c : Nat) (hc : c < 64) :
    (((1 : UInt64) <<< c.toUInt64) - 1).toNat = 2 ^ c - 1 := by
  have h1 := uint64_one_shiftLeft_toNat c hc
  rw [UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr (by rw [h1]; exact Nat.one_le_pow c 2 (by omega))), h1]
  rfl

/-- `extractWindow s c w` extracts exact bits `[w*c, (w+1)*c)` of `s.toNat` for `1 ≤ c ≤ 63`. -/
theorem extractWindow_eq (s : Limbs4) (c w : Nat) (hc1 : 1 ≤ c) (hc63 : c ≤ 63) :
    extractWindow s c w = (s.toNat / 2 ^ (w * c)) % 2 ^ c := by
  unfold extractWindow extractWindow4
  have hguard : (c == 0 || c > 63) = false := by simp; omega
  rw [hguard]; simp only [Bool.false_eq_true, ↓reduceIte]
  set bitPos := w * c; set limbIdx := bitPos / 64; set bitOff := bitPos % 64
  have hbitOff_lt : bitOff < 64 := Nat.mod_lt bitPos (by omega)
  have hbitPos_eq : 64 * limbIdx + bitOff = bitPos := Nat.div_add_mod bitPos 64
  have hbitOff_mod := uint64_toNat_ofNat_lt64 hbitOff_lt
  have hmask_tb : ∀ j, ((((1 : UInt64) <<< c.toUInt64) - 1).toNat).testBit j = decide (j < c) := fun j => by
    rw [uint64_mask_toNat c (by omega), Nat.testBit_two_pow_sub_one]
  apply Nat.eq_of_testBit_eq; intro j
  rw [Nat.testBit_mod_two_pow, Nat.testBit_div_two_pow]
  by_cases hsp : bitOff + c ≤ 64
  · simp only [hsp, ↓reduceIte, UInt64.toNat_and, Nat.testBit_and, hmask_tb]
    by_cases hj : j < c
    · simp only [hj, decide_true, Bool.and_true, Bool.true_and, UInt64.toNat_shiftRight, hbitOff_mod,
        Nat.shiftRight_eq_div_pow, Nat.testBit_div_two_pow, Nat.add_comm j bitOff,
        selectLimb4_toNat_testBit s limbIdx (bitOff + j) (by omega)]
      congr 1; omega
    · simp [hj]
  · simp only [hsp, ↓reduceIte, UInt64.toNat_and, UInt64.toNat_or, Nat.testBit_and, Nat.testBit_or, hmask_tb]
    by_cases hj : j < c
    · simp only [hj, decide_true, Bool.and_true, Bool.true_and]
      have hhi_mod := uint64_toNat_ofNat_lt64 (by omega : 64 - bitOff < 64)
      have hlo_tb : ((selectLimb4 s.l0 s.l1 s.l2 s.l3 limbIdx >>> bitOff.toUInt64).toNat).testBit j =
          if bitOff + j < 64 then s.toNat.testBit (bitPos + j) else false := by
        rw [UInt64.toNat_shiftRight, hbitOff_mod, Nat.shiftRight_eq_div_pow, Nat.testBit_div_two_pow]
        split_ifs with hbj
        · rw [show j + bitOff = bitOff + j by omega, selectLimb4_toNat_testBit s limbIdx (bitOff + j) hbj]
          congr 1; omega
        · exact Nat.testBit_lt_two_pow (lt_of_lt_of_le (selectLimb4 ..).toNat_lt_size
            (Nat.pow_le_pow_right (by omega : 0 < 2) (show 64 ≤ j + bitOff by omega)))
      have hhi_tb : ((selectLimb4 s.l0 s.l1 s.l2 s.l3 (limbIdx + 1) <<< (64 - bitOff).toUInt64).toNat).testBit j =
          if 64 - bitOff ≤ j then s.toNat.testBit (bitPos + j) else false := by
        rw [UInt64.toNat_shiftLeft, hhi_mod, Nat.shiftLeft_eq, Nat.testBit_mod_two_pow,
          decide_eq_true (by omega : j < 64), Bool.true_and, Nat.mul_comm, Nat.testBit_two_pow_mul]
        split_ifs with hge
        · simp only [hge, decide_true, Bool.true_and]
          rw [selectLimb4_toNat_testBit s (limbIdx + 1) (j - (64 - bitOff)) (by omega)]
          congr 1; omega
        · simp [hge]
      rw [hlo_tb, hhi_tb, show j + bitPos = bitPos + j by omega]
      by_cases hbj : bitOff + j < 64 <;> simp [hbj, show 64 - bitOff ≤ j ↔ ¬(bitOff + j < 64) by omega]
    · simp [hj]

theorem extractWindow_lt (s : Limbs4) (c w : Nat) (hc1 : 1 ≤ c) (hc63 : c ≤ 63) :
    extractWindow s c w < 2 ^ c := by
  rw [extractWindow_eq s c w hc1 hc63]; exact Nat.mod_lt _ (by positivity)

theorem carryIntoWindow4_le_one (s0 s1 s2 s3 : UInt64) (c : Nat) (half : UInt64) (w : Nat) :
    (carryIntoWindow4 s0 s1 s2 s3 c half w).toNat ≤ 1 := by
  induction w with
  | zero => simp [carryIntoWindow4]
  | succ w ih => unfold carryIntoWindow4; dsimp only; split_ifs <;> simp [ih]

theorem carryIntoWindow_le_one (s : Limbs4) (c w : Nat) : carryIntoWindow s c w ≤ 1 :=
  carryIntoWindow4_le_one s.l0 s.l1 s.l2 s.l3 c (1 <<< (c - 1).toUInt64) w

/-- Exact signed-digit carry recurrence: `carry(w+1) = 1` iff `raw(w) + carry(w) > 2^(c-1)`. -/
theorem carryIntoWindow_succ (s : Limbs4) (c w : Nat) (hc2 : 2 ≤ c) (hc63 : c ≤ 63) :
    carryIntoWindow s c (w + 1) =
      if extractWindow s c w + carryIntoWindow s c w > 2 ^ (c - 1) then 1 else 0 := by
  unfold carryIntoWindow extractWindow; conv_lhs => unfold carryIntoWindow4
  dsimp only
  set half : UInt64 := 1 <<< (c - 1).toUInt64
  have hhalf : half.toNat = 2 ^ (c - 1) := uint64_one_shiftLeft_toNat (c - 1) (by omega)
  set raw := extractWindow4 s.l0 s.l1 s.l2 s.l3 c w
  set cy := carryIntoWindow4 s.l0 s.l1 s.l2 s.l3 c half w
  have hcy : cy.toNat ≤ 1 := carryIntoWindow4_le_one s.l0 s.l1 s.l2 s.l3 c half w
  by_cases hgt : raw > half
  · have : raw.toNat > 2 ^ (c - 1) := hhalf ▸ UInt64.lt_iff_toNat_lt.mp hgt
    simp [hgt, show raw.toNat + cy.toNat > 2 ^ (c - 1) by omega]
  · by_cases hlt : raw < half
    · have : raw.toNat < 2 ^ (c - 1) := hhalf ▸ UInt64.lt_iff_toNat_lt.mp hlt
      simp [hgt, hlt, show ¬(raw.toNat + cy.toNat > 2 ^ (c - 1)) by omega]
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
    mag ≤ 2 ^ (c - 1) ∧ (isNeg = true → mag < 2 ^ (c - 1)) ∧
    (if isNeg then -(mag : Int) else (mag : Int)) +
      (carryIntoWindow s c (w + 1) : Int) * (2 ^ c : Int) =
      (extractWindow s c w : Int) + (carryIntoWindow s c w : Int) := by
  have hraw_lt := extractWindow_lt s c w (by omega) hc63
  have hcy_le := carryIntoWindow_le_one s c w
  have hhalf := uint64_one_shiftLeft_toNat (c - 1) (by omega)
  have hfull := uint64_one_shiftLeft_toNat c (by omega)
  have h2c : 2 ^ c = 2 * 2 ^ (c - 1) := by conv_lhs => rw [show c = (c - 1) + 1 by omega, Nat.pow_succ']
  have h2c64 : 2 ^ c < 2 ^ 64 := Nat.pow_lt_pow_right (by omega) (by omega)
  have hval_lt : extractWindow s c w + carryIntoWindow s c w ≤ 2 ^ c := by omega
  rw [carryIntoWindow_succ s c w hc2 hc63]; unfold signedWindowDigit; dsimp only
  set halfU : UInt64 := 1 <<< (c - 1).toUInt64; set fullU : UInt64 := 1 <<< c.toUInt64
  set rawU := extractWindow4 s.l0 s.l1 s.l2 s.l3 c w
  set cyU := carryIntoWindow4 s.l0 s.l1 s.l2 s.l3 c halfU w
  have hvalU_nat : (rawU + cyU).toNat = extractWindow s c w + carryIntoWindow s c w := by
    rw [UInt64.toNat_add]; exact Nat.mod_eq_of_lt (lt_of_le_of_lt hval_lt h2c64)
  by_cases hle : rawU + cyU ≤ halfU
  · have hleN : extractWindow s c w + carryIntoWindow s c w ≤ 2 ^ (c - 1) :=
      hvalU_nat ▸ hhalf ▸ UInt64.le_iff_toNat_le.mp hle
    simp [hle, show ¬(extractWindow s c w + carryIntoWindow s c w > 2 ^ (c - 1)) by omega, hvalU_nat, hleN]
  · have hgtN : extractWindow s c w + carryIntoWindow s c w > 2 ^ (c - 1) := by
      have : ¬((rawU + cyU).toNat ≤ halfU.toNat) := fun h => hle (UInt64.le_iff_toNat_le.mpr h)
      omega
    have hsub_nat : (fullU - (rawU + cyU)).toNat = 2 ^ c - (extractWindow s c w + carryIntoWindow s c w) := by
      rw [UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr (by rw [hvalU_nat, hfull]; exact hval_lt)),
        hfull, hvalU_nat]
    simp only [hle, ↓reduceIte, hgtN, true_implies, hsub_nat]
    refine ⟨by omega, by omega, ?_⟩
    have hsub_int := Int.ofNat_sub hval_lt; push_cast at hsub_int; rw [hsub_int]; ring

/-- Signed digit lower bound: `-(2^(c-1) - 1) ≤ signedDigitInt s c w`. -/
theorem signedDigitInt_ge (s : Limbs4) (c w : Nat) (hc2 : 2 ≤ c) (hc63 : c ≤ 63) :
    -((2 ^ (c - 1) : Int) - 1) ≤ signedDigitInt s c w := by
  have hspec := signedWindowDigit_spec s c w hc2 hc63
  unfold signedDigitInt; rcases h : signedWindowDigit s c w with ⟨isNeg, mag⟩
  rw [h] at hspec; dsimp only at hspec ⊢
  cases isNeg
  · have : (1 : Int) ≤ 2 ^ (c - 1) := by exact_mod_cast Nat.one_le_pow (c - 1) 2 (by omega)
    simp only [Bool.false_eq_true, ↓reduceIte]; omega
  · have : (mag : Int) < (2 ^ (c - 1) : Int) := by exact_mod_cast hspec.2.1 rfl
    simp only [↓reduceIte]; omega

/-- Exact telescoping identity over the first `k` signed windows. -/
theorem signedDigitInt_telescope (s : Limbs4) (c k : Nat) (hc2 : 2 ≤ c) (hc63 : c ≤ 63) :
    (∑ w ∈ Finset.range k, signedDigitInt s c w * (2 ^ (w * c) : Int)) +
      (carryIntoWindow s c k : Int) * (2 ^ (k * c) : Int) = ((s.toNat % 2 ^ (k * c) : Nat) : Int) := by
  induction k with
  | zero => simp [carryIntoWindow, carryIntoWindow4]
  | succ k ih =>
    rw [Finset.sum_range_succ]
    have hdig : signedDigitInt s c k + (carryIntoWindow s c (k + 1) : Int) * (2 ^ c : Int) =
        (extractWindow s c k : Int) + (carryIntoWindow s c k : Int) :=
      (signedWindowDigit_spec s c k hc2 hc63).2.2
    have hpow : (2 ^ ((k + 1) * c) : Int) = (2 ^ c : Int) * (2 ^ (k * c) : Int) := by
      rw [Nat.succ_mul, Nat.add_comm, pow_add]
    have hmod : s.toNat % 2 ^ ((k + 1) * c) =
        s.toNat % 2 ^ (k * c) + ((s.toNat / 2 ^ (k * c)) % 2 ^ c) * 2 ^ (k * c) := by
      rw [Nat.succ_mul, pow_add, Nat.mod_mul, Nat.mul_comm (2 ^ (k * c))]
    have hraw := extractWindow_eq s c k (by omega) hc63
    have hraw_int : (extractWindow s c k : Int) = ((s.toNat / 2 ^ (k * c) % 2 ^ c : Nat) : Int) := by
      exact_mod_cast hraw
    rw [hmod, Nat.cast_add, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
    linear_combination ih + (2 ^ (k * c) : Int) * hdig +
      (carryIntoWindow s c (k + 1) : Int) * hpow + (2 ^ (k * c) : Int) * hraw_int

private theorem geom_sum_pow_two (c k : Nat) :
    ((2 ^ c : Int) - 1) * (∑ w ∈ Finset.range k, (2 ^ (w * c) : Int)) + 1 = (2 ^ (k * c) : Int) := by
  induction k with
  | zero => simp
  | succ k ih => rw [Finset.sum_range_succ, mul_add, add_right_comm, ih, Nat.succ_mul, pow_add]; ring

theorem numWindows_mul_ge (c : Nat) (hc : 1 ≤ c) : 256 ≤ numWindows c * c := by
  unfold numWindows
  have hdiv := Nat.div_add_mod (255 + c) c
  have hmod := Nat.mod_lt (255 + c) (by omega : 0 < c)
  rw [Nat.mul_comm] at hdiv; omega

theorem numWindows_pos (c : Nat) (hc : 1 ≤ c) : 0 < numWindows c := by
  have h := numWindows_mul_ge c hc
  by_contra h0; rw [show numWindows c = 0 by omega, Nat.zero_mul] at h; omega

/-- For any canonical 255-bit scalar (`s.toNat < 2^255`) and `2 ≤ c ≤ 63`, the carry out of the
top window `numWindows c` is strictly `0`. -/
theorem carryIntoWindow_numWindows_eq_zero (s : Limbs4) (c : Nat)
    (hs : s.toNat < 2 ^ 255) (hc2 : 2 ≤ c) (hc63 : c ≤ 63) :
    carryIntoWindow s c (numWindows c) = 0 := by
  set nw := numWindows c
  have hge : 256 ≤ nw * c := numWindows_mul_ge c (by omega)
  have hcy_le := carryIntoWindow_le_one s c nw
  by_contra hne
  have hcy1 : carryIntoWindow s c nw = 1 := by omega
  have htel := signedDigitInt_telescope s c nw hc2 hc63
  have hs_lt_pow : s.toNat < 2 ^ (nw * c) := lt_of_lt_of_le hs (Nat.pow_le_pow_right (by omega) (by omega))
  rw [hcy1, Nat.mod_eq_of_lt hs_lt_pow] at htel; simp only [Nat.cast_one, one_mul] at htel
  have hsum_ge : -((2 ^ (c - 1) : Int) - 1) * (∑ w ∈ Finset.range nw, (2 ^ (w * c) : Int)) ≤
      ∑ w ∈ Finset.range nw, signedDigitInt s c w * (2 ^ (w * c) : Int) := by
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun w _ => mul_le_mul_of_nonneg_right (signedDigitInt_ge s c w hc2 hc63) (by positivity)
  have hgeom := geom_sum_pow_two c nw
  have h2c : (2 ^ c : Int) = 2 * (2 ^ (c - 1) : Int) := by
    exact_mod_cast (show 2 ^ c = 2 * 2 ^ (c - 1) by conv_lhs => rw [show c = (c - 1) + 1 by omega, Nat.pow_succ'])
  have hS_nn : (0 : Int) ≤ ∑ w ∈ Finset.range nw, (2 ^ (w * c) : Int) :=
    Finset.sum_nonneg fun _ _ => by positivity
  have hpow256 : (2 ^ 256 : Int) ≤ (2 ^ (nw * c) : Int) := by
    exact_mod_cast Nat.pow_le_pow_right (by omega : 0 < 2) hge
  have hs_int : (s.toNat : Int) < (2 ^ 255 : Int) := by exact_mod_cast hs
  nlinarith

/-- Exact signed-digit telescoping sum identity: for every canonical scalar `s.toNat < 2^255` and
window width `2 ≤ c ≤ 63`, `∑_{w < numWindows c} signedDigitInt s c w * 2^(w*c) = s.toNat`. -/
theorem signedDigitInt_sum_eq (s : Limbs4) (c : Nat)
    (hs : s.toNat < 2 ^ 255) (hc2 : 2 ≤ c) (hc63 : c ≤ 63) :
    ∑ w ∈ Finset.range (numWindows c), signedDigitInt s c w * (2 ^ (w * c) : Int) = (s.toNat : Int) := by
  have htel := signedDigitInt_telescope s c (numWindows c) hc2 hc63
  have hge := numWindows_mul_ge c (by omega)
  rw [carryIntoWindow_numWindows_eq_zero s c hs hc2 hc63,
    Nat.mod_eq_of_lt (lt_of_lt_of_le hs (Nat.pow_le_pow_right (by omega) (by omega)))] at htel
  simpa using htel

theorem clampWindowBits_ge_two (c : Nat) : 2 ≤ clampWindowBits c := by unfold clampWindowBits; split_ifs <;> omega
theorem clampWindowBits_le_18 (c : Nat) : clampWindowBits c ≤ 18 := by unfold clampWindowBits; split_ifs <;> omega

end MSM

/-! ## Section 3: Generic imperative loops, bucket-reduction, Horner, and parallel-split theorems -/

section GenericMSMLoops

open Lurk.MSM

private theorem task_get_spawn {α : Type} (f : Unit → α) : (Task.spawn f).get = f () := rfl
private theorem of_triple {α : Type} {x : Id α} {Q : α → Prop}
    (h : Std.WP.Triple x True Q Std.WP.EStackEnd.mk) : Q (Id.run x) := h.le_wp trivial

private theorem range_lo_hi_toList (lo hi : Nat) :
    ForIn.toList ([lo:hi] : Std.Legacy.Range) = List.range' lo (hi - lo) := by simp

private theorem range_lo_hi_split_elem {lo hi k : Nat} {pref suff : List Nat}
    (h : ForIn.toList [lo:hi] = pref ++ k :: suff) :
    k = lo + pref.length ∧ pref.length < hi - lo := by
  rw [range_lo_hi_toList] at h
  have hlt : pref.length < hi - lo := by have := congrArg List.length h; simp at this; omega
  have hget := congrArg (fun l => l[pref.length]?) h
  rw [List.getElem?_range' hlt, List.getElem?_append_right (Nat.le_refl _)] at hget
  simp only [Nat.sub_self, List.getElem?_cons_zero, Option.some.injEq] at hget
  exact ⟨by omega, hlt⟩

private theorem array_split_elem {α : Type} {arr : Array α} {x : α} {pref suff : List α}
    (h : arr.toList = pref ++ x :: suff) :
    ∃ (hlt : pref.length < arr.size), x = arr[pref.length]'hlt := by
  have hlt : pref.length < arr.size := by have := congrArg List.length h; simp at this; omega
  have hget := congrArg (fun l => l[pref.length]?) h
  rw [List.getElem?_eq_getElem (by simpa using hlt), List.getElem?_append_right (Nat.le_refl _)] at hget
  simp only [Nat.sub_self, List.getElem?_cons_zero, Option.some.injEq] at hget
  exact ⟨hlt, hget.symm⟩

private theorem forIn_list_yield {α β : Type} (xs : List β) (init : α) (f : β → α → α) :
    (forIn (m := Id) xs init fun x acc => pure (ForInStep.yield (f x acc))) =
      xs.foldl (fun acc x => f x acc) init := by
  induction xs generalizing init with
  | nil => rfl
  | cons x xs ih => rw [List.forIn_cons]; exact ih (f x init)

private theorem forIn'_range_yield_eq {α : Type} (n : Nat) (init : α)
    (f : (i : Nat) → i ∈ [:n] → α → Id (ForInStep α)) (g : Nat → α → α)
    (hfg : ∀ (i : Nat) (hi : i ∈ [:n]) (acc : α), f i hi acc = pure (ForInStep.yield (g i acc))) :
    forIn' (m := Id) [:n] init f = (List.range n).foldl (fun acc i => g i acc) init := by
  have heq : f = fun i _ acc => pure (ForInStep.yield (g i acc)) := by funext i hi acc; exact hfg i hi acc
  rw [heq]
  have : (forIn' (m := Id) [:n] init fun i _ acc => pure (ForInStep.yield (g i acc))) =
      (forIn (m := Id) [:n] init fun i acc => pure (ForInStep.yield (g i acc))) := by
    simp [Std.Legacy.Range.forIn_eq_forIn_range']
  rw [this, Std.Legacy.Range.forIn_eq_forIn_range', forIn_list_yield]
  simp [Std.Legacy.Range.size, List.range_eq_range']

private theorem foldl_range_inv {α : Type} (n : Nat) (init : α) (f : Nat → α → α)
    (P : Nat → α → Prop) (h0 : P 0 init)
    (hstep : ∀ i acc, i < n → P i acc → P (i + 1) (f i acc)) :
    P n ((List.range n).foldl (fun acc i => f i acc) init) := by
  have hgen : ∀ k, k ≤ n → P k ((List.range k).foldl (fun acc i => f i acc) init) := fun k => by
    induction k with
    | zero => intro _; simpa using h0
    | succ k ih =>
      intro hk; rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
      exact hstep k _ hk (ih (Nat.le_of_succ_le hk))
  exact hgen n (Nat.le_refl n)

private theorem pure_yield_ite {α : Type} (c : Bool) (a b : α) :
    (if c = true then (pure (ForInStep.yield a) : Id (ForInStep α)) else pure (ForInStep.yield b)) =
    pure (ForInStep.yield (if c = true then a else b)) := by cases c <;> rfl

private theorem nsmul_mod_eq_of_order_zero {G : Type*} [AddCommGroup G] {q : Nat} {P : G}
    (hq : q • P = 0) (k : Nat) : (k % q) • P = k • P := by
  conv_rhs => rw [← Nat.div_add_mod k q]
  rw [add_nsmul, Nat.mul_comm, mul_nsmul', hq, smul_zero, zero_add]

private theorem bounds_mono_of_step {bounds : Nat → Nat} {m : Nat}
    (hmono : ∀ t, t < m → bounds t ≤ bounds (t + 1)) {a b : Nat} (hab : a ≤ b) (hb : b ≤ m) :
    bounds a ≤ bounds b := by
  induction hab with
  | refl => exact Nat.le_refl _
  | @step k _ ih => exact le_trans (ih (by omega)) (hmono k (by omega))

private theorem sum_Ico_chunk_telescope {G : Type*} [AddCommGroup G]
    (bounds : Nat → Nat) (f : Nat → G) (lo hi : Nat)
    (hmono : ∀ t, lo ≤ t → t < hi → bounds t ≤ bounds (t + 1)) (hlo_hi : lo ≤ hi) :
    ∑ t ∈ Finset.Ico lo hi, ∑ i ∈ Finset.Ico (bounds t) (bounds (t + 1)), f i =
      ∑ i ∈ Finset.Ico (bounds lo) (bounds hi), f i := by
  have hle : ∀ m, lo ≤ m → m ≤ hi → bounds lo ≤ bounds m := fun m h1 h2 => by
    induction h1 with
    | refl => exact Nat.le_refl _
    | @step k hk ih => exact le_trans (ih (by omega)) (hmono k hk (by omega))
  induction hlo_hi with
  | refl => simp
  | @step k hk ih =>
    have hIco : Finset.Ico lo (k + 1) = insert k (Finset.Ico lo k) := by
      ext t; simp only [Finset.mem_Ico, Finset.mem_insert]; have : lo ≤ k := hk; omega
    rw [hIco, Finset.sum_insert (by simp),
      ih (fun t ht1 ht2 => hmono t ht1 (by omega)) (fun m h1 h2 => hle m h1 (by omega)),
      add_comm, Finset.sum_Ico_consecutive f (hle k hk (by omega)) (hmono k hk (by omega))]

/-! ### Transparent named loop helpers (definitionally equal to runtime `Id.run do` loops) -/

def packParLoop {C : Type} (mkChunk : Nat → Nat → C) (n numChunks : Nat) : Array C :=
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

def bucketReduceLoop {X : Type} [Inhabited X] (infX : X) (isInfX : X → Bool) (addX : X → X → X)
    (numBuckets : Nat) (buckets : Array X) : X := Id.run do
  let mut running := infX
  let mut windowSum := infX
  for k in [:numBuckets] do
    let idx := numBuckets - 1 - k
    let bkt := buckets[idx]!
    if !isInfX bkt then running := addX running bkt
    if !isInfX running then windowSum := addX windowSum running
  return windowSum

def combineWindowsLoop {J : Type} [Inhabited J] (infJ : J) (dbl : J → J) (addJ : J → J → J)
    (windowSums : Array J) (c : Nat) : J := Id.run do
  let nw := windowSums.size
  if nw == 0 then return infJ
  let mut acc := windowSums[nw - 1]!
  for k in [1:nw] do
    let w := nw - 1 - k
    for _ in [:c] do
      acc := dbl acc
    acc := addJ acc windowSums[w]!
  return acc

def seqWindowLoop {J : Type} (nw : Nat) (mkWin : Nat → J) : Array J := Id.run do
  let mut sums : Array J := Array.mkEmpty nw
  for w in [:nw] do
    sums := sums.push (mkWin w)
  return sums

def parWindowLoop {J : Type} (nw : Nat) (mkWin : Nat → J) : Array J := Id.run do
  let mut tasks : Array (Task J) := Array.mkEmpty nw
  for w in [:nw] do
    tasks := tasks.push (Task.spawn fun _ => mkWin w)
  return tasks.map Task.get

def splitSubWindowLoop {C J : Type} [Inhabited J] (infJ : J) (addJ : J → J → J)
    (chunks : Array C) (nw s : Nat) (runWindow : Array C → Nat → J) : Array J := Id.run do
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

def parOrSplitWindowsLoop {C J : Type} [Inhabited J] (infJ : J) (addJ : J → J → J)
    (combine : Array J → Nat → J) (chunks : Array C) (c s : Nat)
    (runWin : Array C → Nat → J) : J :=
  let nw := numWindows c
  if s == 1 then combine (parWindowLoop nw (runWin chunks)) c
  else combine (splitSubWindowLoop infJ addJ chunks nw s runWin) c

/-- Generic correctness of Pippenger's running-sum bucket reduction loop over any `[AddCommGroup G]`. -/
theorem bucketReduceLoop_spec {X G : Type} [AddCommGroup G] [Inhabited X]
    (inv : X → Prop) (toG : (x : X) → inv x → G)
    (infX : X) (isInfX : X → Bool) (addX : X → X → X)
    (hinf_inv : inv infX) (hinf_val : toG infX hinf_inv = 0)
    (hisInf : ∀ x (hx : inv x), isInfX x = true → toG x hx = 0)
    (hadd_inv : ∀ x y, inv x → inv y → inv (addX x y))
    (hadd_val : ∀ x y (hx : inv x) (hy : inv y),
      toG (addX x y) (hadd_inv x y hx hy) = toG x hx + toG y hy)
    (numBuckets : Nat) (buckets : Array X) (hsz : buckets.size = numBuckets)
    (hb_inv : ∀ j (hj : j < numBuckets), inv (buckets[j]'(hsz ▸ hj))) :
    let res : X := bucketReduceLoop infX isInfX addX numBuckets buckets
    ∃ (hres : inv res),
      toG res hres = ∑ j ∈ Finset.range numBuckets,
        if hj : j < numBuckets then (j + 1) • toG (buckets[j]'(hsz ▸ hj)) (hb_inv j hj) else 0 := by
  let bVal : Nat → G := fun j => if hj : j < numBuckets then toG (buckets[j]'(hsz ▸ hj)) (hb_inv j hj) else 0
  have hstep_run : ∀ (k : Nat) (_hk : k < numBuckets) (r1 : X) (hr : inv r1),
      toG r1 hr = ∑ j ∈ Finset.Ico (numBuckets - k) numBuckets, bVal j →
      let m := numBuckets - 1 - k
      let run' := if !isInfX buckets[m]! then addX r1 buckets[m]! else r1
      ∃ hr' : inv run', toG run' hr' = ∑ j ∈ Finset.Ico m numBuckets, bVal j := by
    intro k hk r1 hr hrVal; set m := numBuckets - 1 - k
    have hm_lt : m < numBuckets := by omega
    have hbkt_eq : buckets[m]! = buckets[m]'(hsz ▸ hm_lt) := getElem!_pos buckets m (hsz ▸ hm_lt)
    have hbkt_inv : inv buckets[m]! := hbkt_eq ▸ hb_inv m hm_lt
    have hbkt_val : toG buckets[m]! hbkt_inv = bVal m := by simp only [bVal, hm_lt, ↓reduceDIte]; congr 1
    have hIco : Finset.Ico m numBuckets = insert m (Finset.Ico (m + 1) numBuckets) := by ext j; simp; omega
    have hnk : numBuckets - k = m + 1 := by omega
    dsimp only; by_cases hbi : isInfX buckets[m]! = true
    · simp only [hbi, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
      exact ⟨hr, by rw [hIco, Finset.sum_insert (by simp), ← hbkt_val, hisInf _ hbkt_inv hbi, zero_add, ← hnk, ← hrVal]⟩
    · simp only [Bool.eq_false_iff.mpr hbi, Bool.not_false, ↓reduceIte]
      exact ⟨hadd_inv r1 _ hr hbkt_inv, by
        rw [hadd_val r1 _ hr hbkt_inv, hbkt_val, hIco, Finset.sum_insert (by simp), ← hnk, ← hrVal, add_comm]⟩
  have hstep_ws : ∀ (k : Nat) (_hk : k < numBuckets) (run' w1 : X) (hr' : inv run') (hw : inv w1),
      toG run' hr' = ∑ j ∈ Finset.Ico (numBuckets - 1 - k) numBuckets, bVal j →
      toG w1 hw = ∑ j ∈ Finset.Ico (numBuckets - k) numBuckets, (j + 1 - (numBuckets - k)) • bVal j →
      let ws' := if !isInfX run' then addX w1 run' else w1
      ∃ hw' : inv ws', toG ws' hw' =
        ∑ j ∈ Finset.Ico (numBuckets - 1 - k) numBuckets, (j + 1 - (numBuckets - 1 - k)) • bVal j := by
    intro k hk run' w1 hr' hw hr'_val hwVal; set m := numBuckets - 1 - k
    have hsum : toG w1 hw + toG run' hr' = ∑ j ∈ Finset.Ico m numBuckets, (j + 1 - m) • bVal j := by
      rw [hwVal, hr'_val, show numBuckets - k = m + 1 by omega]
      have hIco : Finset.Ico m numBuckets = insert m (Finset.Ico (m + 1) numBuckets) := by ext j; simp; omega
      rw [hIco, Finset.sum_insert (by simp), Finset.sum_insert (by simp),
        show m + 1 - m = 1 by omega, one_nsmul, add_left_comm, ← Finset.sum_add_distrib]
      congr 1; apply Finset.sum_congr rfl; intro j hj; simp only [Finset.mem_Ico] at hj
      rw [← succ_nsmul]; congr 1; omega
    dsimp only; by_cases hri : isInfX run' = true
    · simp only [hri, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
      exact ⟨hw, by rw [← hsum, hisInf run' hr' hri, add_zero]⟩
    · simp only [Bool.eq_false_iff.mpr hri, Bool.not_false, ↓reduceIte]
      exact ⟨hadd_inv w1 run' hw hr', by rw [hadd_val w1 run' hw hr', hsum]⟩
  dsimp only [bucketReduceLoop]
  refine of_triple (Q := fun res =>
    ∃ (hres : inv res), toG res hres = ∑ j ∈ Finset.range numBuckets,
      if hj : j < numBuckets then (j + 1) • toG (buckets[j]'(hsz ▸ hj)) (hb_inv j hj) else 0) ?_
  vcgen invariants
    · fun pref _suff st =>
        ∃ (hr : inv st.1) (hw : inv st.2),
          toG st.1 hr = ∑ j ∈ Finset.Ico (numBuckets - pref.length) numBuckets, bVal j ∧
          toG st.2 hw = ∑ j ∈ Finset.Ico (numBuckets - pref.length) numBuckets,
            (j + 1 - (numBuckets - pref.length)) • bVal j
  · exact hinf_inv
  · exact hinf_inv
  · simp [hinf_val]
  · simp [hinf_val]
  · rename_i r w hinv; exact hinv.2.1
  · rename_i r w hinv _
    obtain ⟨_, _, _, hwVal⟩ := hinv
    rw [hwVal, range_toList_length, Nat.sub_self, Nat.Ico_zero_eq_range]
    exact Finset.sum_congr rfl fun j hj => by simp [bVal, Finset.mem_range.mp hj]
  all_goals
    rename_i pref k suff hsplit r w hinv hcond1 hcond2
    obtain ⟨hr, hw, hrVal, hwVal⟩ := hinv
    obtain ⟨hk_eq, hk_lt⟩ := range_split_elem hsplit
    have hrun := hstep_run pref.length hk_lt r hr hrVal
    dsimp only at hrun hcond1 hcond2 ⊢
    have hws := hstep_ws pref.length hk_lt _ w hrun.1 hw hrun.2 hwVal; dsimp only at hws
    simp only [List.length_append, List.length_singleton,
      show numBuckets - (pref.length + 1) = numBuckets - 1 - pref.length by omega, hk_eq] at hcond1 hcond2 ⊢
    simp only [hcond1, hcond2, Bool.false_eq_true, ↓reduceIte] at hrun hws
    exact ⟨hrun.1, hws.1, hrun.2, hws.2⟩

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
    let res : J := combineWindowsLoop infJ dbl addJ windowSums c
    ∃ (hres : inv res),
      toG res hres = ∑ w ∈ Finset.range windowSums.size,
        if hw : w < windowSums.size then (2 ^ (w * c)) • toG windowSums[w] (hws_inv w hw) else 0 := by
  let wVal : Nat → G := fun w => if hw : w < windowSums.size then toG windowSums[w] (hws_inv w hw) else 0
  have hdblN : ∀ (acc0 : J) (hacc0 : inv acc0),
      Std.WP.Triple (forIn (m := Id) [:c] acc0 (fun _ acc => pure (ForInStep.yield (dbl acc)))) True
        (fun acc' => ∃ h : inv acc', toG acc' h = (2 ^ c) • toG acc0 hacc0) Std.WP.EStackEnd.mk := by
    intro acc0 hacc0
    vcgen invariants
      · fun pref _suff acc => ∃ h : inv acc, toG acc h = (2 ^ pref.length) • toG acc0 hacc0
    · exact hacc0
    · simp
    · rename_i acc hinv; exact hinv.1
    · rename_i acc hinv _; rw [hinv.2, range_toList_length]
    · rename_i pref _ _ _ acc hinv; obtain ⟨h, hval⟩ := hinv
      exact ⟨hdbl_inv acc h, by simp only [List.length_append, List.length_singleton]; rw [hdbl_val acc h, hval, ← two_nsmul, ← mul_nsmul', ← Nat.pow_succ']⟩
  dsimp only [combineWindowsLoop]
  refine of_triple (Q := fun res =>
    ∃ (hres : inv res), toG res hres = ∑ w ∈ Finset.range windowSums.size,
      if hw : w < windowSums.size then (2 ^ (w * c)) • toG windowSums[w] (hws_inv w hw) else 0) ?_
  vcgen [hdblN] invariants
    · fun pref _suff acc =>
        ∃ h : inv acc, toG acc h =
          ∑ w ∈ Finset.Ico (windowSums.size - 1 - pref.length) windowSums.size,
            (2 ^ ((w - (windowSums.size - 1 - pref.length)) * c)) • wVal w
  · exact hinf_inv
  · rename_i hnw _; simp [hinf_val, show windowSums.size = 0 by simpa using hnw]
  · rename_i hnw
    have hne : windowSums.size ≠ 0 := by simpa using hnw
    have hlt : windowSums.size - 1 < windowSums.size := by omega
    rw [getElem!_pos windowSums (windowSums.size - 1) hlt]; exact hws_inv _ hlt
  · rename_i hnw _
    have hne : windowSums.size ≠ 0 := by simpa using hnw
    have hlt : windowSums.size - 1 < windowSums.size := by omega
    have hIco : Finset.Ico (windowSums.size - 1) windowSums.size = {windowSums.size - 1} := by ext w; simp; omega
    simp only [List.length_nil, Nat.sub_zero, hIco, Finset.sum_singleton, Nat.sub_self, Nat.zero_mul,
      pow_zero, one_nsmul, wVal, hlt, ↓reduceDIte, getElem!_pos windowSums (windowSums.size - 1) hlt]
  · rename_i _ acc hinv; exact hinv.1
  · rename_i hnw acc hinv _
    rw [hinv.2, show (ForIn.toList [1:windowSums.size]).length = windowSums.size - 1 by simp,
      Nat.sub_self, Nat.Ico_zero_eq_range]
    exact Finset.sum_congr rfl fun w hw => by simp [wVal, Finset.mem_range.mp hw]
  · rename_i hnw pref k suff hsplit acc hinv accD haccD
    obtain ⟨_, hval⟩ := hinv; obtain ⟨hd, hdv⟩ := haccD
    obtain ⟨hk_eq, hk_lt⟩ := range_lo_hi_split_elem hsplit
    set wNew := windowSums.size - 1 - k
    have hwNew_lt : wNew < windowSums.size := by dsimp only [wNew]; omega
    have hw_eq : windowSums[wNew]! = windowSums[wNew] := getElem!_pos windowSums wNew hwNew_lt
    have hw_inv : inv windowSums[wNew]! := hw_eq ▸ hws_inv wNew hwNew_lt
    refine ⟨hadd_inv _ _ hd hw_inv, ?_⟩
    simp only [List.length_append, List.length_singleton,
      show windowSums.size - 1 - (pref.length + 1) = wNew by dsimp only [wNew]; omega]
    rw [hadd_val _ _ hd hw_inv, hdv, hval,
      show windowSums.size - 1 - pref.length = wNew + 1 by dsimp only [wNew]; omega, Finset.smul_sum]
    have hIco : Finset.Ico wNew windowSums.size = insert wNew (Finset.Ico (wNew + 1) windowSums.size) := by
      ext j; simp; omega
    rw [hIco, Finset.sum_insert (by simp), Nat.sub_self, Nat.zero_mul, pow_zero, one_nsmul, add_comm]
    congr 1
    · simp only [wVal, hwNew_lt, ↓reduceDIte]; congr 1
    · refine Finset.sum_congr rfl fun j hj => ?_
      simp only [Finset.mem_Ico] at hj
      rw [← mul_nsmul', ← Nat.pow_add]; congr 2
      rw [show j - wNew = (j - (wNew + 1)) + 1 by omega, Nat.succ_mul, Nat.add_comm]
  · rename_i _ _ _ _ _ _ hinv; exact hinv.1

/-- Signed-digit bucket sum equals the direct window signed-digit linear combination. -/
theorem bucket_sum_eq_window_sum {G : Type} [AddCommGroup G]
    (c w lo hi : Nat) (hc2 : 2 ≤ c) (hc63 : c ≤ 63) (P : Nat → G) (s : Nat → Limbs4) :
    let numBuckets := 1 <<< (c - 1)
    (∑ j ∈ Finset.range numBuckets,
      (j + 1) • (∑ i ∈ Finset.Ico lo hi,
        if (signedWindowDigit (s i) c w).2 = j + 1 then
          (if (signedWindowDigit (s i) c w).1 then -(P i) else P i)
        else 0)) =
    ∑ i ∈ Finset.Ico lo hi, signedDigitInt (s i) c w • P i := by
  dsimp only; rw [Nat.shiftLeft_eq, Nat.one_mul]
  conv_lhs => arg 2; ext j; rw [Finset.smul_sum]
  rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun i _ => ?_
  have hspec := signedWindowDigit_spec (s i) c w hc2 hc63
  unfold signedDigitInt; rcases hdig : signedWindowDigit (s i) c w with ⟨isNeg, mag⟩
  rw [hdig] at hspec; dsimp only at hspec ⊢
  by_cases hmag0 : mag = 0
  · subst hmag0; simp
  · rw [Finset.sum_eq_single (mag - 1)]
    · have h1 : mag - 1 + 1 = mag := by omega
      rw [h1]; simp only [↓reduceIte]
      cases isNeg <;> simp [natCast_zsmul]
    · intro j _ hne; simp [show mag ≠ j + 1 by omega]
    · intro hnot; exact absurd (Finset.mem_range.mpr (by omega)) hnot

/-- Recombining signed window sums via `2^(w*c)` recovers `∑_{i < n} s_i.toNat • P_i`. -/
theorem msm_window_recombine {G : Type} [AddCommGroup G]
    (n c : Nat) (hc2 : 2 ≤ c) (hc63 : c ≤ 63)
    (P : Nat → G) (s : Nat → Limbs4) (hs : ∀ i, i < n → (s i).toNat < 2 ^ 255) :
    ∑ w ∈ Finset.range (numWindows c),
      (2 ^ (w * c)) • (∑ i ∈ Finset.range n, signedDigitInt (s i) c w • P i) =
    ∑ i ∈ Finset.range n, (s i).toNat • P i := by
  conv_lhs => arg 2; ext w; rw [Finset.smul_sum]
  rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun i hi => ?_
  have h1 : ∀ w, (2 ^ (w * c)) • (signedDigitInt (s i) c w • P i) =
      (signedDigitInt (s i) c w * (2 ^ (w * c) : Int)) • P i := fun w => by
    rw [← natCast_zsmul _ (2 ^ (w * c)), ← mul_zsmul, mul_comm]; norm_cast
  simp_rw [h1]
  rw [← Finset.sum_smul, signedDigitInt_sum_eq (s i) c (hs i (Finset.mem_range.mp hi)) hc2 hc63,
    natCast_zsmul]

/-- Contiguous interval partition property for `packChunksPar` / `packScalarsPar`. -/
theorem packPar_partition_spec {C : Type}
    (mkChunk : Nat → Nat → C) (P : Nat → Nat → C → Prop)
    (n numChunks : Nat) (hnc : 1 ≤ numChunks)
    (hmk : ∀ lo hi, lo < hi → hi ≤ n → P lo hi (mkChunk lo hi)) :
    let chunks : Array C := packParLoop mkChunk n numChunks
    0 < n → ∃ bounds : Nat → Nat,
      bounds 0 = 0 ∧ bounds chunks.size = n ∧
      ∀ t (ht : t < chunks.size), bounds t < bounds (t + 1) ∧ P (bounds t) (bounds (t + 1)) chunks[t] := by
  dsimp only [packParLoop]; intro hn0
  by_cases hn : n < 2048
  · simp only [hn, ↓reduceIte]
    refine ⟨fun t => if t = 0 then 0 else n, rfl, by simp, fun t ht => ?_⟩
    have : t = 0 := by simp at ht; omega
    subst this; simpa using ⟨hn0, hmk 0 n hn0 (Nat.le_refl n)⟩
  · simp only [hn, ↓reduceIte]
    set kMax := min numChunks n; set step := (n + kMax - 1) / kMax
    have hstep_pos : 0 < step := Nat.div_pos (by omega) (by omega)
    have hcover : n ≤ kMax * step := by
      have hdiv := Nat.div_add_mod (n + kMax - 1) kMax
      have hmod := Nat.mod_lt (n + kMax - 1) (by omega : 0 < kMax)
      dsimp only [step]; omega
    refine of_triple (Q := fun (chunks : Array C) =>
      ∃ bounds : Nat → Nat, bounds 0 = 0 ∧ bounds chunks.size = n ∧
        ∀ t (ht : t < chunks.size), bounds t < bounds (t + 1) ∧ P (bounds t) (bounds (t + 1)) chunks[t]) ?_
    vcgen invariants
      · fun pref _suff tasks =>
          min (pref.length * step) n = min (tasks.size * step) n ∧
          (tasks.size * step ≤ n ∨ (tasks.size - 1) * step < n) ∧
          ∀ t (ht : t < tasks.size), t * step < n ∧ P (t * step) (min ((t + 1) * step) n) tasks[t].get
    · simp
    · left; simp
    · rename_i hlt; simp at hlt
    · rename_i hlt; simp at hlt
    · rename_i tasks hinv; obtain ⟨hmin, _, hget⟩ := hinv
      rw [range_toList_length] at hmin
      refine ⟨fun t => min (t * step) n, by simp, by simp [← hmin, Nat.min_eq_right hcover], fun t ht => ?_⟩
      rw [Array.size_map] at ht; obtain ⟨htlt, hP⟩ := hget t ht
      dsimp only; rw [Array.getElem_map, Nat.min_eq_left (Nat.le_of_lt htlt)]
      exact ⟨lt_min (by nlinarith) htlt, hP⟩
    · rename_i pref k suff hsplit tasks hinv hlt
      obtain ⟨hmin, _, hget⟩ := hinv; obtain ⟨hk_eq, _⟩ := range_split_elem hsplit
      have hlt' : pref.length * step < n := by simpa [hk_eq] using hlt
      have hsz_eq : tasks.size = pref.length := by
        rw [Nat.min_eq_left (Nat.le_of_lt hlt')] at hmin
        have hts : tasks.size * step = pref.length * step := by
          by_cases hle : tasks.size * step ≤ n
          · rw [Nat.min_eq_left hle] at hmin; exact hmin.symm
          · rw [Nat.min_eq_right (by omega)] at hmin; omega
        exact Nat.eq_of_mul_eq_mul_right hstep_pos hts
      simp only [List.length_append, List.length_singleton]
      refine ⟨by simp [hsz_eq], Or.inr (by simp [hsz_eq, hlt']), fun t ht => ?_⟩
      simp only [Array.size_push] at ht
      by_cases htk : t < tasks.size
      · rw [Array.getElem_push_lt htk]; exact hget t htk
      · have : t = tasks.size := by omega
        subst this
        rw [Array.getElem_push_eq, task_get_spawn, hsz_eq, hk_eq,
          show pref.length * step + step = (pref.length + 1) * step by ring]
        exact ⟨hlt', hmk _ _ (lt_min (by nlinarith) hlt') (Nat.min_le_right _ _)⟩
    · rename_i pref k suff hsplit tasks hinv hge
      obtain ⟨hmin, hszB, hget⟩ := hinv; obtain ⟨hk_eq, _⟩ := range_split_elem hsplit
      have hge' : ¬(pref.length * step < n) := by simpa [hk_eq] using hge
      rw [Nat.min_eq_right (Nat.le_of_not_lt hge')] at hmin
      simp only [List.length_append, List.length_singleton]
      refine ⟨?_, hszB, hget⟩
      rw [Nat.min_eq_right (le_trans (Nat.le_of_not_lt hge') (Nat.mul_le_mul_right step (Nat.le_succ _))), ← hmin]

private def splitCount (nc s : Nat) : Nat → Nat
  | 0 => 0
  | j + 1 => if j * nc / s < (j + 1) * nc / s then splitCount nc s j + 1 else splitCount nc s j

private theorem splitCount_succ (nc s j : Nat) :
    splitCount nc s (j + 1) = if j * nc / s < (j + 1) * nc / s then splitCount nc s j + 1 else splitCount nc s j := rfl

private theorem splitCount_mono (nc s : Nat) {a b : Nat} (hab : a ≤ b) :
    splitCount nc s a ≤ splitCount nc s b := by
  induction hab with
  | refl => exact Nat.le_refl _
  | @step m _ ih => rw [splitCount_succ]; split_ifs <;> omega

private theorem splitCount_lt_of_act (nc s j k : Nat) (hj : j < k)
    (hact : j * nc / s < (j + 1) * nc / s) :
    splitCount nc s j + 1 ≤ splitCount nc s k :=
  le_trans (by rw [splitCount_succ]; simp [hact]) (splitCount_mono nc s hj)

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
    (runWindow : Array C → Nat → J) (chunkSum : Nat → Nat → G)
    (hrun : ∀ w lo hi, w < nw → lo < hi → hi ≤ chunks.size →
      ∃ h : inv (runWindow (chunks.extract lo hi) w),
        toG (runWindow (chunks.extract lo hi) w) h = ∑ t ∈ Finset.Ico lo hi, chunkSum t w) :
    let res : Array J := splitSubWindowLoop infJ addJ chunks nw s runWindow
    ∃ (hsz : res.size = nw), ∀ w (hw : w < nw),
      ∃ (h : inv (res[w]'(hsz ▸ hw))),
        toG (res[w]'(hsz ▸ hw)) h = ∑ t ∈ Finset.range chunks.size, chunkSum t w := by
  set nc := chunks.size
  have hdiv_le : ∀ j, j * nc / s ≤ (j + 1) * nc / s := fun j =>
    Nat.div_le_div_right (Nat.mul_le_mul_right nc (Nat.le_succ j))
  have hdiv_le_nc : ∀ j, j ≤ s → j * nc / s ≤ nc := fun j hj =>
    le_trans (Nat.div_le_div_right (Nat.mul_le_mul_right nc hj)) (by rw [Nat.mul_div_cancel_left _ (by omega)])
  have hinner_tasks : ∀ (w : Nat) (tasks0 : Array (Task J)),
      Std.WP.Triple
        (forIn (m := Id) [:s] tasks0 fun j t =>
          if j * nc / s < (j + 1) * nc / s then
            pure (ForInStep.yield (t.push (Task.spawn fun _ => runWindow (chunks.extract (j * nc / s) ((j + 1) * nc / s)) w)))
          else pure (ForInStep.yield t))
        True
        (fun t1 => ∃ (hsz : t1.size = tasks0.size + splitCount nc s s),
          (∀ i (hi : i < tasks0.size), t1[i]'(by omega) = tasks0[i]) ∧
          ∀ j (hj : j < s) (hact : j * nc / s < (j + 1) * nc / s),
            (t1[tasks0.size + splitCount nc s j]'(by have := splitCount_lt_of_act nc s j s hj hact; omega)).get =
              runWindow (chunks.extract (j * nc / s) ((j + 1) * nc / s)) w)
        Std.WP.EStackEnd.mk := by
    intro w tasks0
    vcgen invariants
      · fun pref _suff (t : Array (Task J)) =>
          ∃ (hsz : t.size = tasks0.size + splitCount nc s pref.length),
            (∀ i (hi : i < tasks0.size), t[i]'(by omega) = tasks0[i]) ∧
            ∀ j (hj : j < pref.length) (hact : j * nc / s < (j + 1) * nc / s),
              (t[tasks0.size + splitCount nc s j]'(by have := splitCount_lt_of_act nc s j pref.length hj hact; omega)).get =
                runWindow (chunks.extract (j * nc / s) ((j + 1) * nc / s)) w
    · simp [splitCount]
    · rename_i _ hlt _; simp at hlt
    · rename_i t hinv; simpa [range_toList_length] using hinv.1
    · rename_i t hinv _ _ _; exact hinv.2.1 _ _
    · rename_i t hinv _ j hj hact; exact hinv.2.2 j (by simpa [range_toList_length] using hj) hact
    · rename_i pref j suff hsplit t hinv hact
      obtain ⟨hsz, hold, hnew⟩ := hinv; obtain ⟨hj_eq, _⟩ := range_split_elem hsplit; rw [hj_eq] at hact
      simp only [List.length_append, List.length_singleton]
      refine ⟨by rw [Array.size_push, hsz, splitCount_succ]; simp [hact]; omega,
        fun i hi => by rw [Array.getElem_push_lt (by omega)]; exact hold i hi, fun j' hj' hact' => ?_⟩
      by_cases hlt' : j' < pref.length
      · rw [Array.getElem_push_lt (by have := splitCount_lt_of_act nc s j' pref.length hlt' hact'; omega)]; exact hnew j' hlt' hact'
      · have hj'eq : j' = pref.length := by omega
        subst hj'eq; simp only [← hsz, Array.getElem_push_eq, task_get_spawn, hj_eq]
    · rename_i pref j suff hsplit t hinv hact
      obtain ⟨hsz, hold, hnew⟩ := hinv; obtain ⟨hj_eq, _⟩ := range_split_elem hsplit; rw [hj_eq] at hact
      simp only [List.length_append, List.length_singleton]
      refine ⟨by rw [hsz, splitCount_succ]; simp [hact], hold, fun j' hj' hact' => ?_⟩
      by_cases hlt' : j' < pref.length
      · exact hnew j' hlt' hact'
      · have hj'eq : j' = pref.length := by omega
        subst hj'eq; exact absurd hact' hact
  have hinner_sum : ∀ (partials : Array J) (idx0 : Nat),
      Std.WP.Triple
        (forIn (m := Id) [:s] (idx0, infJ) fun j st =>
          if j * nc / s < (j + 1) * nc / s then pure (ForInStep.yield (st.1 + 1, addJ st.2 partials[st.1]!))
          else pure (ForInStep.yield (st.1, st.2)))
        True
        (fun r => r.1 = idx0 + splitCount nc s s ∧
          ∀ w, w < nw →
            (∀ j (hj : j < s) (hact : j * nc / s < (j + 1) * nc / s),
              partials[idx0 + splitCount nc s j]! = runWindow (chunks.extract (j * nc / s) ((j + 1) * nc / s)) w) →
            ∃ h : inv r.2, toG r.2 h = ∑ t ∈ Finset.range chunks.size, chunkSum t w)
        Std.WP.EStackEnd.mk := by
    intro partials idx0
    vcgen invariants
      · fun pref _suff st =>
          st.1 = idx0 + splitCount nc s pref.length ∧
          ∀ w, w < nw →
            (∀ j (hj : j < s) (hact : j * nc / s < (j + 1) * nc / s),
              partials[idx0 + splitCount nc s j]! = runWindow (chunks.extract (j * nc / s) ((j + 1) * nc / s)) w) →
            ∃ h : inv st.2, toG st.2 h = ∑ t ∈ Finset.range (pref.length * nc / s), chunkSum t w
    · simp [splitCount]
    · exact hinf_inv
    · simp [hinf_val]
    · rename_i _ _ hinv; simpa [range_toList_length] using hinv.1
    · rename_i _ _ hinv w hw hpart; exact (hinv.2 w hw hpart).1
    · rename_i _ _ hinv w hw hpart _
      simpa [range_toList_length, Nat.mul_div_cancel_left nc (by omega : 0 < s)] using (hinv.2 w hw hpart).2
    · rename_i pref j suff hsplit r1 r2 hinv hact
      obtain ⟨hidx, hfn⟩ := hinv; dsimp only at hidx hfn
      obtain ⟨hj_eq, hj_lt⟩ := range_split_elem hsplit; rw [hj_eq] at hact
      simp only [List.length_append, List.length_singleton]
      refine ⟨by rw [hidx, splitCount_succ]; simp [hact]; omega, fun w hw hpart => ?_⟩
      obtain ⟨hacc, hval⟩ := hfn w hw hpart
      have hp_eq : partials[r1]! = runWindow (chunks.extract (pref.length * nc / s) ((pref.length + 1) * nc / s)) w :=
        hidx ▸ hpart pref.length hj_lt hact
      obtain ⟨hr_inv, hr_val⟩ := hrun w _ _ hw hact (hdiv_le_nc (pref.length + 1) hj_lt)
      have hp_inv : inv partials[r1]! := hp_eq ▸ hr_inv
      refine ⟨hadd_inv r2 _ hacc hp_inv, ?_⟩
      rw [hadd_val r2 _ hacc hp_inv, hval, show toG partials[r1]! hp_inv = toG _ hr_inv by congr 1, hr_val,
        Finset.sum_range_add_sum_Ico _ (Nat.le_of_lt hact)]
    · rename_i pref j suff hsplit r1 r2 hinv hact
      obtain ⟨hidx, hfn⟩ := hinv; dsimp only at hidx hfn
      obtain ⟨hj_eq, _⟩ := range_split_elem hsplit; rw [hj_eq] at hact
      have hdiv_eq : (pref.length + 1) * nc / s = pref.length * nc / s := by have := hdiv_le pref.length; omega
      simp only [List.length_append, List.length_singleton]
      refine ⟨by rw [hidx, splitCount_succ]; simp [hact], fun w hw hpart => ?_⟩
      obtain ⟨hacc, hval⟩ := hfn w hw hpart; exact ⟨hacc, hval.trans (by rw [hdiv_eq])⟩
  dsimp only [splitSubWindowLoop]
  refine of_triple (Q := fun (res : Array J) =>
    ∃ (hsz : res.size = nw), ∀ w (hw : w < nw),
      ∃ (h : inv (res[w]'(hsz ▸ hw))), toG (res[w]'(hsz ▸ hw)) h = ∑ t ∈ Finset.range chunks.size, chunkSum t w) ?_
  vcgen [hinner_tasks, hinner_sum] invariants
    · fun pref _suff (t : Array (Task J)) =>
        ∃ (hsz : t.size = pref.length * splitCount nc s s),
          ∀ w (hw : w < pref.length) j (hj : j < s) (hact : j * nc / s < (j + 1) * nc / s),
            (t[w * splitCount nc s s + splitCount nc s j]'(by
              have := splitCount_lt_of_act nc s j s hj hact
              have h1 := Nat.mul_le_mul_right (splitCount nc s s) hw; rw [Nat.succ_mul] at h1; omega)).get =
              runWindow (chunks.extract (j * nc / s) ((j + 1) * nc / s)) w
    · fun pref _suff st =>
        ∃ (hsz : st.1.size = pref.length), st.2 = pref.length * splitCount nc s s ∧
          ∀ w (hw : w < pref.length),
            ∃ h : inv (st.1[w]'(by omega)), toG (st.1[w]'(by omega)) h = ∑ t ∈ Finset.range chunks.size, chunkSum t w
  · simp
  · rename_i _ hlt _ _ _; simp at hlt
  · simp
  · simp
  · rename_i _ _ _ _ _ hlt; simp at hlt
  · rename_i _ _ _ _ _ hlt _; simp at hlt
  · rename_i _ _ _ _ hinv; simpa [range_toList_length] using hinv.1
  · rename_i _ _ _ _ hinv _ w hw; exact (hinv.2.2 w (by simpa [range_toList_length] using hw)).1
  · rename_i _ _ _ _ hinv _ w hw _; exact (hinv.2.2 w (by simpa [range_toList_length] using hw)).2
  · rename_i tasks htinv pref k suff hsplit sums idx hinv r1 r2 hr
    obtain ⟨htsz, htget⟩ := htinv; obtain ⟨hsz, hidx, hget⟩ := hinv; obtain ⟨hidx', hfn⟩ := hr
    dsimp only at hsz hidx hget hidx' hfn; obtain ⟨_, hk_lt⟩ := range_split_elem hsplit
    rw [range_toList_length] at htsz
    have hpart : ∀ j (hj : j < s) (hact : j * nc / s < (j + 1) * nc / s),
        (tasks.map Task.get)[idx + splitCount nc s j]! =
          runWindow (chunks.extract (j * nc / s) ((j + 1) * nc / s)) pref.length := fun j hj hact => by
      rw [hidx, getElem!_pos (tasks.map Task.get) _ (by
        rw [Array.size_map, htsz]; have := splitCount_lt_of_act nc s j s hj hact
        have h1 := Nat.mul_le_mul_right (splitCount nc s s) hk_lt; rw [Nat.succ_mul] at h1; omega), Array.getElem_map]
      exact htget pref.length (by simpa [range_toList_length] using hk_lt) j hj hact
    obtain ⟨hr_inv, hr_val⟩ := hfn pref.length hk_lt hpart
    simp only [List.length_append, List.length_singleton]
    refine ⟨by rw [Array.size_push, hsz], by rw [hidx', hidx, Nat.succ_mul], fun w hw => ?_⟩
    by_cases hlt : w < pref.length
    · obtain ⟨hw_inv, hw_val⟩ := hget w hlt
      have heq : (sums.push r2)[w]'(by rw [Array.size_push, hsz]; omega) = sums[w]'(by omega) := Array.getElem_push_lt (by omega)
      exact ⟨heq ▸ hw_inv, by simpa only [heq] using hw_val⟩
    · have hweq : w = pref.length := by omega
      subst hweq
      have heq : (sums.push r2)[pref.length]'(by rw [Array.size_push, hsz]; omega) = r2 := by simp only [← hsz, Array.getElem_push_eq]
      exact ⟨by rw [heq]; exact hr_inv, by simpa only [heq] using hr_val⟩
  · rename_i pref w suff hsplit t htinv t1 ht1
    obtain ⟨htsz, htget⟩ := htinv; obtain ⟨hsz1, hold1, hnew1⟩ := ht1
    obtain ⟨hw_eq, _⟩ := range_split_elem hsplit
    simp only [List.length_append, List.length_singleton]
    refine ⟨by rw [hsz1, htsz, Nat.succ_mul], fun w' hw' j hj hact => ?_⟩
    by_cases hlt' : w' < pref.length
    · rw [hold1 _ (by have := splitCount_lt_of_act nc s j s hj hact
                      have h1 := Nat.mul_le_mul_right (splitCount nc s s) hlt'; rw [Nat.succ_mul] at h1; omega)]
      exact htget w' hlt' j hj hact
    · have hw'eq : w' = pref.length := by omega
      subst hw'eq; simpa only [htsz, hw_eq] using hnew1 j hj hact

private theorem seqWindowLoop_spec {J : Type} (nw : Nat) (mkWin : Nat → J) :
    let sums := seqWindowLoop nw mkWin
    ∃ (hsz : sums.size = nw), ∀ w (hw : w < nw), sums[w]'(hsz ▸ hw) = mkWin w := by
  dsimp only [seqWindowLoop]
  refine of_triple (Q := fun (sums : Array J) =>
    ∃ (hsz : sums.size = nw), ∀ w (hw : w < nw), sums[w]'(hsz ▸ hw) = mkWin w) ?_
  vcgen invariants
    · fun pref _suff sums =>
        ∃ hsz : sums.size = pref.length, ∀ w (hw : w < pref.length), sums[w]'(hsz ▸ hw) = mkWin w
  · simp
  · rename_i hlt; simp at hlt
  · rename_i _ hinv; simpa [range_toList_length] using hinv.1
  · rename_i _ hinv _ w hw; exact hinv.2 w (by simpa [range_toList_length] using hw)
  · rename_i pref w suff hsplit sums hinv
    obtain ⟨hsz, hget⟩ := hinv; obtain ⟨hw_eq, _⟩ := range_split_elem hsplit
    simp only [List.length_append, List.length_singleton]
    refine ⟨by simp [hsz], fun j hj => ?_⟩
    by_cases hlt : j < pref.length
    · rw [Array.getElem_push_lt (hsz ▸ hlt)]; exact hget j hlt
    · have : j = pref.length := by omega
      subst this; simp [Array.getElem_push, hsz, hw_eq]

private theorem parWindowLoop_spec {J : Type} (nw : Nat) (mkWin : Nat → J) :
    let sums := parWindowLoop nw mkWin
    ∃ (hsz : sums.size = nw), ∀ w (hw : w < nw), sums[w]'(hsz ▸ hw) = mkWin w := by
  obtain ⟨hsz, hget⟩ := seqWindowLoop_spec nw (fun w => Task.spawn fun _ => mkWin w)
  have heq : parWindowLoop nw mkWin = (seqWindowLoop nw (fun w => Task.spawn fun _ => mkWin w)).map Task.get := rfl
  rw [heq]; refine ⟨by simp [hsz], fun w hw => ?_⟩
  rw [Array.getElem_map, hget w hw]; rfl

end GenericMSMLoops

/-! ## Section 4: Proof-side `FlatMSMModel` (unified Pippenger MSM & Pedersen verification) -/

section FlatMSMModelSection

open Lurk.MSM

private theorem ugetU64LE_ofNat_zero_add (ba : ByteArray) (i : Nat) (h1 h2) :
    ugetU64LE ba (USize.ofNat ((0 + i) * 64)) h1 h2 =
    ugetU64LE ba (USize.ofNat (i * 64))
      (by simpa only [Nat.zero_add] using h1) (by simpa only [Nat.zero_add] using h2) := by
  have h : ∀ (m : Nat) (hm : m = i) (h1' h2'),
      ugetU64LE ba (USize.ofNat (m * 64)) h1' h2' =
      ugetU64LE ba (USize.ofNat (i * 64)) (hm ▸ h1') (hm ▸ h2') := by rintro m rfl _ _; rfl
  exact h (0 + i) (Nat.zero_add i) h1 h2

private theorem ugetU64LE_ofNat_zero_add_off (ba : ByteArray) (i : Nat) (k : USize) (h1 h2) :
    ugetU64LE ba (USize.ofNat ((0 + i) * 64) + k) h1 h2 =
    ugetU64LE ba (USize.ofNat (i * 64) + k)
      (by simpa only [Nat.zero_add] using h1) (by simpa only [Nat.zero_add] using h2) := by
  have h : ∀ (m : Nat) (hm : m = i) (h1' h2'),
      ugetU64LE ba (USize.ofNat (m * 64) + k) h1' h2' =
      ugetU64LE ba (USize.ofNat (i * 64) + k) (hm ▸ h1') (hm ▸ h2') := by rintro m rfl _ _; rfl
  exact h (0 + i) (Nat.zero_add i) h1 h2

/-- Unified inner byte-buffer bucket-accumulation loop shared between `accumChunk*` (`baseStart = 0`)
and `accumPrepackedChunk*` (`baseStart = chunk.baseStart`). -/
def accumBytesLoop {X : Type}
    (addMixed : X → UInt64 → UInt64 → UInt64 → UInt64 →
      UInt64 → UInt64 → UInt64 → UInt64 → Bool → X)
    (buckets : Array X) (baseBytes scalarBytes : ByteArray)
    (baseStart len c w limbIdx : Nat) (bitOff : UInt64) (spans : Bool)
    (hiShift mask half full : UInt64) : Array X := Id.run do
  let mut bkts := buckets
  if hBound : (baseStart + len) * 64 ≤ baseBytes.size ∧ len * 32 ≤ scalarBytes.size ∧
      (baseStart + len) * 64 < USize.size then
    for hi : i in [:len] do
      let hiLt : i < len := hi.2.1
      let sOffN := i * 32
      let bOffN := (baseStart + i) * 64
      have hsUS : sOffN + 32 < USize.size := by omega
      have hbUS : bOffN + 64 < USize.size := by omega
      let sOff : USize := USize.ofNat sOffN
      have hsOff : sOff.toNat = sOffN := USize.toNat_ofNat_of_lt (by omega)
      have hsOff8 : (sOff + 8).toNat = sOffN + 8 := by simpa [hsOff] using usize_add_toNat (off := sOff) (k := 8) (by omega)
      have hsOff16 : (sOff + 16).toNat = sOffN + 16 := by simpa [hsOff] using usize_add_toNat (off := sOff) (k := 16) (by omega)
      have hsOff24 : (sOff + 24).toNat = sOffN + 24 := by simpa [hsOff] using usize_add_toNat (off := sOff) (k := 24) (by omega)
      let s0 := ugetU64LE scalarBytes sOff (by omega) (by omega)
      let s1 := ugetU64LE scalarBytes (sOff + 8) (by omega) (by omega)
      let s2 := ugetU64LE scalarBytes (sOff + 16) (by omega) (by omega)
      let s3 := ugetU64LE scalarBytes (sOff + 24) (by omega) (by omega)
      let raw := extractWindowPre s0 s1 s2 s3 limbIdx bitOff spans hiShift mask
      let carry := carryIntoWindow4 s0 s1 s2 s3 c half w
      let val := raw + carry
      let isNeg := val > half
      let mag := if isNeg then full - val else val
      if mag != 0 then
        let bOff : USize := USize.ofNat bOffN
        have hbOff : bOff.toNat = bOffN := USize.toNat_ofNat_of_lt (by omega)
        have hbOff8 : (bOff + 8).toNat = bOffN + 8 := by simpa [hbOff] using usize_add_toNat (off := bOff) (k := 8) (by omega)
        have hbOff16 : (bOff + 16).toNat = bOffN + 16 := by simpa [hbOff] using usize_add_toNat (off := bOff) (k := 16) (by omega)
        have hbOff24 : (bOff + 24).toNat = bOffN + 24 := by simpa [hbOff] using usize_add_toNat (off := bOff) (k := 24) (by omega)
        have hbOff32 : (bOff + 32).toNat = bOffN + 32 := by simpa [hbOff] using usize_add_toNat (off := bOff) (k := 32) (by omega)
        have hbOff40 : (bOff + 40).toNat = bOffN + 40 := by simpa [hbOff] using usize_add_toNat (off := bOff) (k := 40) (by omega)
        have hbOff48 : (bOff + 48).toNat = bOffN + 48 := by simpa [hbOff] using usize_add_toNat (off := bOff) (k := 48) (by omega)
        have hbOff56 : (bOff + 56).toNat = bOffN + 56 := by simpa [hbOff] using usize_add_toNat (off := bOff) (k := 56) (by omega)
        let qx0 := ugetU64LE baseBytes bOff (by omega) (by omega)
        let qx1 := ugetU64LE baseBytes (bOff + 8) (by omega) (by omega)
        let qx2 := ugetU64LE baseBytes (bOff + 16) (by omega) (by omega)
        let qx3 := ugetU64LE baseBytes (bOff + 24) (by omega) (by omega)
        let qy0 := ugetU64LE baseBytes (bOff + 32) (by omega) (by omega)
        let qy1 := ugetU64LE baseBytes (bOff + 40) (by omega) (by omega)
        let qy2 := ugetU64LE baseBytes (bOff + 48) (by omega) (by omega)
        let qy3 := ugetU64LE baseBytes (bOff + 56) (by omega) (by omega)
        if (qx0 ||| qx1 ||| qx2 ||| qx3 ||| qy0 ||| qy1 ||| qy2 ||| qy3) != 0 then
          let idx := (mag - 1).toNat
          bkts := bkts.modify idx fun cur =>
            addMixed cur qx0 qx1 qx2 qx3 qy0 qy1 qy2 qy3 isNeg
  return bkts

/-- Unified window-accumulation + bucket-reduction loop shared between `msmWindowChunks` and
`msmWindowPrepacked`. -/
def msmWindowLoop {X J C : Type} [Inhabited X]
    (xyzzInf : X) (xyzzIsInf : X → Bool) (xyzzAdd : X → X → X) (xyzzToJac : X → J)
    (accumOne : Array X → C → Nat → Nat → Nat → UInt64 → Bool → UInt64 → UInt64 → UInt64 → UInt64 → Array X)
    (chunks : Array C) (c w : Nat) : J := Id.run do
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
  let mut buckets : Array X := Array.replicate numBuckets xyzzInf
  for chunk in chunks do
    buckets := accumOne buckets chunk c w limbIdx bitOff spans hiShift mask half full
  return xyzzToJac (bucketReduceLoop xyzzInf xyzzIsInf xyzzAdd numBuckets buckets)

/-- Proof-side abstraction of Pippenger MSM and Pedersen commitment operations extending
`FlatXYZZModel`, proving all MSM and Pedersen theorems once for both `Pallas` and `Vesta`. -/
structure FlatMSMModel (F S A J X G : Type)
    [FieldModel F] [BEq F] [LawfulBEq F]
    [FieldModel S] [BEq S] [LawfulBEq S] [Inhabited S]
    [Inhabited A] [Inhabited J] [Inhabited X]
    extends FlatXYZZModel F S A J X where
  s_modulus_lt : FieldModel.modulus S < 2 ^ 255
  packChunk : Array A → Array S → Nat → Nat → PackedChunk
  packChunk_eq : ∀ bases scalars lo hi, packChunk bases scalars lo hi = Id.run do
    let len := hi - lo
    let mut bBa := ByteArray.emptyWithCapacity (len * 64)
    let mut sBa := ByteArray.emptyWithCapacity (len * 32)
    for idx in [lo:hi] do
      let p := bases[idx]!
      if affIsInf p then bBa := pushLimbs4LE (pushLimbs4LE bBa Limbs4.zero) Limbs4.zero
      else bBa := pushLimbs4LE (pushLimbs4LE bBa (bridge.val (affX p))) (bridge.val (affY p))
      sBa := pushLimbs4LE sBa (sToLimbs4 scalars[idx]!)
    return ⟨bBa, sBa, len⟩
  packChunksPar : Array A → Array S → Nat → Nat → Array PackedChunk
  packChunksPar_eq : ∀ bases scalars n numChunks,
    packChunksPar bases scalars n numChunks = packParLoop (packChunk bases scalars) n numChunks
  packBases : Array A → ByteArray
  packBases_eq : ∀ bases, packBases bases = Id.run do
    let n := bases.size
    let mut bBa := ByteArray.emptyWithCapacity (n * 64)
    for p in bases do
      if affIsInf p then bBa := pushLimbs4LE (pushLimbs4LE bBa Limbs4.zero) Limbs4.zero
      else bBa := pushLimbs4LE (pushLimbs4LE bBa (bridge.val (affX p))) (bridge.val (affY p))
    return bBa
  packScalarsChunk : Array S → Nat → Nat → ScalarChunk
  packScalarsChunk_eq : ∀ scalars lo hi, packScalarsChunk scalars lo hi = Id.run do
    let len := hi - lo
    let mut sBa := ByteArray.emptyWithCapacity (len * 32)
    for idx in [lo:hi] do
      sBa := pushLimbs4LE sBa (sToLimbs4 scalars[idx]!)
    return ⟨sBa, lo, len⟩
  packScalarsPar : Array S → Nat → Nat → Array ScalarChunk
  packScalarsPar_eq : ∀ scalars n numChunks,
    packScalarsPar scalars n numChunks = packParLoop (packScalarsChunk scalars) n numChunks
  accumChunk : Array X → PackedChunk → Nat → Nat → Nat → UInt64 → Bool →
    UInt64 → UInt64 → UInt64 → UInt64 → Array X
  accumChunk_eq : ∀ b ch c w li bo sp hs m ha fu,
    accumChunk b ch c w li bo sp hs m ha fu =
    accumBytesLoop xyzzAddMixedRaw b ch.baseBytes ch.scalarBytes 0 ch.len c w li bo sp hs m ha fu
  accumPrepackedChunk : Array X → ByteArray → ScalarChunk → Nat → Nat → Nat → UInt64 → Bool →
    UInt64 → UInt64 → UInt64 → UInt64 → Array X
  accumPrepackedChunk_eq : ∀ b bb ch c w li bo sp hs m ha fu,
    accumPrepackedChunk b bb ch c w li bo sp hs m ha fu =
    accumBytesLoop xyzzAddMixedRaw b bb ch.scalarBytes ch.baseStart ch.len c w li bo sp hs m ha fu
  msmWindowChunks : Array PackedChunk → Nat → Nat → J
  msmWindowChunks_eq : ∀ chunks c w, msmWindowChunks chunks c w =
    msmWindowLoop xyzzInf xyzzIsInf xyzzAdd xyzzToJacobian accumChunk chunks c w
  msmWindowPrepacked : ByteArray → Array ScalarChunk → Nat → Nat → J
  msmWindowPrepacked_eq : ∀ baseBytes chunks c w, msmWindowPrepacked baseBytes chunks c w =
    msmWindowLoop xyzzInf xyzzIsInf xyzzAdd xyzzToJacobian (fun b ch => accumPrepackedChunk b baseBytes ch) chunks c w
  combineWindows : Array J → Nat → J
  combineWindows_eq : ∀ windowSums c, combineWindows windowSums c =
    combineWindowsLoop jacInf jacDouble jacAdd windowSums c
  msmNaive : Array A → Array S → J
  msmNaive_eq : ∀ bases scalars, msmNaive bases scalars = Id.run do
    let n := min bases.size scalars.size
    let mut acc := jacInf
    for i in [:n] do acc := jacAdd acc (affScalarMul bases[i]! scalars[i]!)
    return acc
  msmSeqWithWindow : Nat → Array A → Array S → J
  msmSeqWithWindow_eq : ∀ c bases scalars, msmSeqWithWindow c bases scalars =
    let n := min bases.size scalars.size
    if n == 0 then jacInf
    else if n == 1 then affScalarMul bases[0]! scalars[0]!
    else
      let c := clampWindowBits c
      combineWindows (seqWindowLoop (numWindows c) (msmWindowChunks #[packChunk bases scalars 0 n] c)) c
  msmWithWindowSplits : Nat → Nat → Array A → Array S → J
  msmWithWindowSplits_eq : ∀ c splits bases scalars, msmWithWindowSplits c splits bases scalars =
    let n := min bases.size scalars.size
    if n == 0 then jacInf
    else if n == 1 then affScalarMul bases[0]! scalars[0]!
    else
      let c := clampWindowBits c
      let s := if splits ≤ 1 || n < 2048 then 1 else splits
      let chunks := packChunksPar bases scalars n (max 16 s)
      parOrSplitWindowsLoop jacInf jacAdd combineWindows chunks c s (fun sub w => msmWindowChunks sub c w)
  msmWithWindow : Nat → Array A → Array S → J
  msmWithWindow_eq : ∀ c bases scalars, msmWithWindow c bases scalars =
    msmWithWindowSplits c (if min bases.size scalars.size >= 32768 then 3 else 1) bases scalars
  msm : Array A → Array S → J
  msm_eq : ∀ bases scalars, msm bases scalars =
    let n := min bases.size scalars.size
    let c := optimalWindowBits n
    if n < 64 then msmSeqWithWindow c bases scalars else msmWithWindow c bases scalars
  msmPrepacked : ByteArray → Array S → J
  msmPrepacked_eq : ∀ baseBytes scalars, msmPrepacked baseBytes scalars =
    let n := min (baseBytes.size / 64) scalars.size
    if n == 0 then jacInf
    else
      let c := clampWindowBits (optimalWindowBits n)
      if n < 64 then
        combineWindows (seqWindowLoop (numWindows c) (msmWindowPrepacked baseBytes #[packScalarsChunk scalars 0 n] c)) c
      else
        let s := if n >= 32768 then 3 else 1
        let chunks := packScalarsPar scalars n (max 16 s)
        parOrSplitWindowsLoop jacInf jacAdd combineWindows chunks c s (fun sub w => msmWindowPrepacked baseBytes sub c w)
  msmSeqWithWindowChecked : Nat → Array A → Array S → Except String J
  msmSeqWithWindowChecked_ok : ∀ c bases scalars, scalars.size ≤ bases.size →
    msmSeqWithWindowChecked c bases scalars = .ok (msmSeqWithWindow c bases scalars)
  msmWithWindowChecked : Nat → Array A → Array S → Except String J
  msmWithWindowChecked_ok : ∀ c bases scalars, scalars.size ≤ bases.size →
    msmWithWindowChecked c bases scalars = .ok (msmWithWindow c bases scalars)
  msmChecked : Array A → Array S → Except String J
  msmChecked_ok : ∀ bases scalars, scalars.size ≤ bases.size →
    msmChecked bases scalars = .ok (msm bases scalars)
  msmPrepackedChecked : ByteArray → Array S → Except String J
  msmPrepackedChecked_ok : ∀ baseBytes scalars,
    baseBytes.size % 64 = 0 → scalars.size ≤ baseBytes.size / 64 →
    msmPrepackedChecked baseBytes scalars = .ok (msmPrepacked baseBytes scalars)
  -- Pedersen GeneratorParams & commitments
  gpGens : G → Array A
  gpH : G → A
  gpPackedBases : G → ByteArray
  commit : G → Array S → J
  commit_eq : ∀ params vals, commit params vals =
    if (gpPackedBases params).size == (gpGens params).size * 64 then msmPrepacked (gpPackedBases params) vals
    else msm (gpGens params) vals
  commitBlinded : G → Array S → S → J
  commitBlinded_eq : ∀ params vals r, commitBlinded params vals r =
    jacAdd (commit params vals) (affScalarMul (gpH params) r)
  commitAffine : G → Array S → A
  commitAffine_eq : ∀ params vals, commitAffine params vals = jacToAffine (commit params vals)
  commitBlindedAffine : G → Array S → S → A
  commitBlindedAffine_eq : ∀ params vals r, commitBlindedAffine params vals r =
    jacToAffine (commitBlinded params vals r)
  commitChecked : G → Array S → Except String J
  commitChecked_eq_branch : ∀ params vals, vals.size ≤ (gpGens params).size →
    commitChecked params vals =
      if (gpPackedBases params).size == (gpGens params).size * 64 then msmPrepackedChecked (gpPackedBases params) vals
      else msmChecked (gpGens params) vals
  commitBlindedChecked : G → Array S → S → Except String J
  commitBlindedChecked_def : ∀ params vals r, commitBlindedChecked params vals r =
    (commitChecked params vals).map (fun c => jacAdd c (affScalarMul (gpH params) r))
  commitAffineChecked : G → Array S → Except String A
  commitAffineChecked_def : ∀ params vals, commitAffineChecked params vals =
    (commitChecked params vals).map jacToAffine
  commitBlindedAffineChecked : G → Array S → S → Except String A
  commitBlindedAffineChecked_def : ∀ params vals r, commitBlindedAffineChecked params vals r =
    (commitBlindedChecked params vals r).map jacToAffine

namespace FlatMSMModel

variable {F S A J X G : Type}
  [FieldModel F] [BEq F] [LawfulBEq F]
  [FieldModel S] [BEq S] [LawfulBEq S] [Inhabited S]
  [Inhabited A] [Inhabited J] [Inhabited X]
  (M : FlatMSMModel F S A J X G)

private theorem sToLimbs4_toNat_lt (s : S) : (M.sToLimbs4 s).toNat < 2 ^ 255 := by
  rw [M.sToLimbs4_toNat]; exact lt_trans (FieldModel.toNat_lt s) M.s_modulus_lt

theorem aff_or_limbs_ne_zero_of_isOnCurve {p : A}
    (hp : M.affIsOnCurve p = true) (hf : M.affIsInf p = false) :
    (((M.bridge.val (M.affX p)).l0 ||| (M.bridge.val (M.affX p)).l1 |||
      (M.bridge.val (M.affX p)).l2 ||| (M.bridge.val (M.affX p)).l3 |||
      (M.bridge.val (M.affY p)).l0 ||| (M.bridge.val (M.affY p)).l1 |||
      (M.bridge.val (M.affY p)).l2 ||| (M.bridge.val (M.affY p)).l3) != 0) = true := by
  rw [bne_iff_ne]; intro h0
  simp only [uint64_or_eq_zero_iff] at h0
  rcases h0 with ⟨⟨⟨⟨⟨⟨⟨hx0, hx1⟩, hx2⟩, hx3⟩, hy0⟩, hy1⟩, hy2⟩, hy3⟩
  have hx : M.affX p = 0 := (M.bridge.limbs4IsZero_val_iff _).mp (by
    change (((M.bridge.val (M.affX p)).l0 ||| _ ||| _ ||| _) == 0) = true; simp [hx0, hx1, hx2, hx3])
  have hy : M.affY p = 0 := (M.bridge.limbs4IsZero_val_iff _).mp (by
    change (((M.bridge.val (M.affY p)).l0 ||| _ ||| _ ||| _) == 0) = true; simp [hy0, hy1, hy2, hy3])
  have heq := ((M.affIsOnCurve_iff p).mp hp).2 hf
  rw [hx, hy] at heq; simp only [mul_zero, zero_add] at heq; exact M.b_ne_zero heq.symm

def baseEncodedAt (ba : ByteArray) (off : Nat) (p : A) : Prop :=
  if M.affIsInf p then
    ByteArrayHasLimbs4LE ba off Limbs4.zero ∧ ByteArrayHasLimbs4LE ba (off + 32) Limbs4.zero
  else
    ByteArrayHasLimbs4LE ba off (M.bridge.val (M.affX p)) ∧
    ByteArrayHasLimbs4LE ba (off + 32) (M.bridge.val (M.affY p))

def baseBytesMatch (bases : Array A) (lo hi : Nat) (baseBytes : ByteArray) : Prop :=
  baseBytes.size = (hi - lo) * 64 ∧ ∀ i, i < hi - lo → M.baseEncodedAt baseBytes (i * 64) bases[lo + i]!

def scalarBytesMatch (scalars : Array S) (lo hi : Nat) (scalarBytes : ByteArray) : Prop :=
  scalarBytes.size = (hi - lo) * 32 ∧ ∀ i, i < hi - lo → ByteArrayHasLimbs4LE scalarBytes (i * 32) (M.sToLimbs4 scalars[lo + i]!)

def packedChunkMatches (bases : Array A) (scalars : Array S) (lo hi : Nat) (ch : PackedChunk) : Prop :=
  ch.len = hi - lo ∧ M.baseBytesMatch bases lo hi ch.baseBytes ∧ M.scalarBytesMatch scalars lo hi ch.scalarBytes

def scalarChunkMatches (scalars : Array S) (lo hi : Nat) (ch : ScalarChunk) : Prop :=
  ch.baseStart = lo ∧ ch.len = hi - lo ∧ M.scalarBytesMatch scalars lo hi ch.scalarBytes

private theorem baseEncodedAt_pushLimbs4LE_old {ba : ByteArray} {off : Nat} {p : A}
    (h : M.baseEncodedAt ba off p) (v : Limbs4) : M.baseEncodedAt (pushLimbs4LE ba v) off p := by
  unfold baseEncodedAt at h ⊢
  cases hp : M.affIsInf p <;> simp only [hp, ↓reduceIte, Bool.false_eq_true] at h ⊢ <;>
    exact ⟨byteArrayHasLimbs4LE_pushLimbs4LE_old h.1 v, byteArrayHasLimbs4LE_pushLimbs4LE_old h.2 v⟩

private theorem baseEncodedAt_push_pair (ba : ByteArray) (p : A) :
    M.baseEncodedAt
      (if M.affIsInf p then pushLimbs4LE (pushLimbs4LE ba Limbs4.zero) Limbs4.zero
       else pushLimbs4LE (pushLimbs4LE ba (M.bridge.val (M.affX p))) (M.bridge.val (M.affY p)))
      ba.size p := by
  unfold baseEncodedAt
  cases M.affIsInf p <;> simp only [Bool.false_eq_true, ↓reduceIte] <;>
    exact ⟨byteArrayHasLimbs4LE_pushLimbs4LE_old (byteArrayHasLimbs4LE_pushLimbs4LE_self ba _) _,
      by simpa [pushLimbs4LE_size] using byteArrayHasLimbs4LE_pushLimbs4LE_self (pushLimbs4LE ba _) _⟩

theorem packChunk_spec (bases : Array A) (scalars : Array S) (lo hi : Nat) :
    M.packedChunkMatches bases scalars lo hi (M.packChunk bases scalars lo hi) := by
  rw [M.packChunk_eq]; generalize hpush : pushLimbs4LE = pushL
  refine of_triple (Q := fun ch => M.packedChunkMatches bases scalars lo hi ch) ?_
  vcgen invariants
    · fun pref _suff st =>
        st.1.size = pref.length * 64 ∧ (∀ i, i < pref.length → M.baseEncodedAt st.1 (i * 64) bases[lo + i]!) ∧
        st.2.size = pref.length * 32 ∧ (∀ i, i < pref.length → ByteArrayHasLimbs4LE st.2 (i * 32) (M.sToLimbs4 scalars[lo + i]!))
  · rfl
  · rename_i hlt; simp at hlt
  · rfl
  · rename_i hlt; simp at hlt
  · rename_i _ _ hinv; obtain ⟨hbsz, hbget, hssz, hsget⟩ := hinv
    rw [range_lo_hi_toList, List.length_range'] at hbsz hbget hssz hsget
    exact ⟨rfl, ⟨hbsz, hbget⟩, ⟨hssz, hsget⟩⟩
  all_goals
    rename_i pref idx suff hsplit bBa0 sBa0 hinv hcond
    obtain ⟨hbsz, hbget, hssz, hsget⟩ := hinv
    dsimp only [p, bBa, sBa] at hbsz hbget hssz hsget hcond ⊢
    obtain ⟨hidx_eq, _⟩ := range_lo_hi_split_elem hsplit; subst hpush
    rw [List.length_append, List.length_singleton]
    refine ⟨by simp only [pushLimbs4LE_size, hbsz]; omega, fun i hi' => ?_,
      by rw [pushLimbs4LE_size, hssz]; omega, fun i hi' => ?_⟩
    · by_cases hlt : i < pref.length
      · exact M.baseEncodedAt_pushLimbs4LE_old (M.baseEncodedAt_pushLimbs4LE_old (hbget i hlt) _) _
      · have : i = pref.length := by omega
        subst this
        have hp := M.baseEncodedAt_push_pair bBa0 bases[lo + pref.length]!
        rw [hbsz] at hp; rw [hidx_eq] at hcond
        simp only [hcond, Bool.false_eq_true, ↓reduceIte] at hp; try rw [hidx_eq]
        exact hp
    · by_cases hlt : i < pref.length
      · exact byteArrayHasLimbs4LE_pushLimbs4LE_old (hsget i hlt) _
      · have : i = pref.length := by omega
        subst this
        have hs := byteArrayHasLimbs4LE_pushLimbs4LE_self sBa0 (M.sToLimbs4 scalars[lo + pref.length]!)
        rw [hssz] at hs; rw [hidx_eq]; exact hs

theorem packBases_spec (bases : Array A) :
    M.baseBytesMatch bases 0 bases.size (M.packBases bases) := by
  rw [M.packBases_eq]; generalize hpush : pushLimbs4LE = pushL
  refine of_triple (Q := fun bBa => M.baseBytesMatch bases 0 bases.size bBa) ?_
  vcgen invariants
    · fun pref _suff bBa => bBa.size = pref.length * 64 ∧ ∀ i, i < pref.length → M.baseEncodedAt bBa (i * 64) bases[i]!
  · rfl
  · rename_i hlt; simp at hlt
  · rename_i _ hinv; obtain ⟨hsz, hget⟩ := hinv
    have hlen : (ForIn.toList bases).length = bases.size := by simp
    rw [hlen] at hsz hget
    exact ⟨by simpa using hsz, fun i hi => by simpa using hget i (by simpa using hi)⟩
  all_goals
    rename_i pref p suff hsplit bBa0 hinv hcond
    obtain ⟨hsz, hget⟩ := hinv; dsimp only [bBa] at hsz hget hcond ⊢
    obtain ⟨hlt_arr, hp_eq⟩ := array_split_elem (by simpa using hsplit)
    have hp_bang : bases[pref.length]! = p := by rw [getElem!_pos bases pref.length hlt_arr, hp_eq]
    subst hpush; rw [List.length_append, List.length_singleton]
    refine ⟨by simp only [pushLimbs4LE_size, hsz]; omega, fun i hi => ?_⟩
    by_cases hlt : i < pref.length
    · exact M.baseEncodedAt_pushLimbs4LE_old (M.baseEncodedAt_pushLimbs4LE_old (hget i hlt) _) _
    · have : i = pref.length := by omega
      subst this; have hp := M.baseEncodedAt_push_pair bBa0 p
      rw [hsz] at hp; simp only [hcond, Bool.false_eq_true, ↓reduceIte] at hp; rwa [hp_bang]

theorem packBases_size (bases : Array A) : (M.packBases bases).size = bases.size * 64 := by
  simpa using (M.packBases_spec bases).1

theorem packScalarsChunk_spec (scalars : Array S) (lo hi : Nat) :
    M.scalarChunkMatches scalars lo hi (M.packScalarsChunk scalars lo hi) := by
  rw [M.packScalarsChunk_eq]; generalize hpush : pushLimbs4LE = pushL
  refine of_triple (Q := fun ch => M.scalarChunkMatches scalars lo hi ch) ?_
  vcgen invariants
    · fun pref _suff sBa => sBa.size = pref.length * 32 ∧
        ∀ i, i < pref.length → ByteArrayHasLimbs4LE sBa (i * 32) (M.sToLimbs4 scalars[lo + i]!)
  · rfl
  · rename_i hlt; simp at hlt
  · rename_i _ hinv; obtain ⟨hsz, hget⟩ := hinv
    rw [range_lo_hi_toList, List.length_range'] at hsz hget
    exact ⟨rfl, rfl, hsz, hget⟩
  · rename_i pref idx suff hsplit sBa0 hinv
    obtain ⟨hsz, hget⟩ := hinv; dsimp only [sBa] at hsz hget ⊢
    obtain ⟨hidx_eq, _⟩ := range_lo_hi_split_elem hsplit; subst hpush
    rw [List.length_append, List.length_singleton]
    refine ⟨by rw [pushLimbs4LE_size, hsz]; omega, fun i hi' => ?_⟩
    by_cases hlt : i < pref.length
    · exact byteArrayHasLimbs4LE_pushLimbs4LE_old (hget i hlt) _
    · have : i = pref.length := by omega
      subst this
      have hs := byteArrayHasLimbs4LE_pushLimbs4LE_self sBa0 (M.sToLimbs4 scalars[lo + pref.length]!)
      rw [hsz] at hs; rw [hidx_eq]; exact hs

theorem packChunksPar_spec (bases : Array A) (scalars : Array S)
    (n numChunks : Nat) (hn0 : 0 < n) (hnc : 1 ≤ numChunks) :
    let chunks := M.packChunksPar bases scalars n numChunks
    ∃ bounds : Nat → Nat, bounds 0 = 0 ∧ bounds chunks.size = n ∧
      ∀ t (ht : t < chunks.size), bounds t < bounds (t + 1) ∧ M.packedChunkMatches bases scalars (bounds t) (bounds (t + 1)) chunks[t] := by
  dsimp only; rw [M.packChunksPar_eq]
  exact packPar_partition_spec (M.packChunk bases scalars) (M.packedChunkMatches bases scalars)
    n numChunks hnc (fun lo hi _ _ => M.packChunk_spec bases scalars lo hi) hn0

theorem packScalarsPar_spec (scalars : Array S)
    (n numChunks : Nat) (hn0 : 0 < n) (hnc : 1 ≤ numChunks) :
    let chunks := M.packScalarsPar scalars n numChunks
    ∃ bounds : Nat → Nat, bounds 0 = 0 ∧ bounds chunks.size = n ∧
      ∀ t (ht : t < chunks.size), bounds t < bounds (t + 1) ∧ M.scalarChunkMatches scalars (bounds t) (bounds (t + 1)) chunks[t] := by
  dsimp only; rw [M.packScalarsPar_eq]
  exact packPar_partition_spec (M.packScalarsChunk scalars) (M.scalarChunkMatches scalars)
    n numChunks hnc (fun lo hi _ _ => M.packScalarsChunk_spec scalars lo hi) hn0

private theorem bucket_point_step_spec
    (buckets : Array X) (c w : Nat) (hc2 : 2 ≤ c) (hc63 : c ≤ 63)
    (hsz : buckets.size = 1 <<< (c - 1))
    (hb_inv : ∀ j (hj : j < 1 <<< (c - 1)), M.xyzzValidP (buckets[j]'(hsz ▸ hj)))
    (p : A) (hp : M.affIsOnCurve p = true) (s : S) :
    let sL := M.sToLimbs4 s
    let raw := extractWindow4 sL.l0 sL.l1 sL.l2 sL.l3 c w
    let half : UInt64 := 1 <<< (c - 1).toUInt64
    let full : UInt64 := 1 <<< c.toUInt64
    let carry := carryIntoWindow4 sL.l0 sL.l1 sL.l2 sL.l3 c half w
    let val := raw + carry
    let isNeg := val > half
    let mag := if isNeg then full - val else val
    let bkts' : Array X :=
      if mag != 0 then
        let qx := if M.affIsInf p then Limbs4.zero else M.bridge.val (M.affX p)
        let qy := if M.affIsInf p then Limbs4.zero else M.bridge.val (M.affY p)
        if (qx.l0 ||| qx.l1 ||| qx.l2 ||| qx.l3 ||| qy.l0 ||| qy.l1 ||| qy.l2 ||| qy.l3) != 0 then
          buckets.modify (mag - 1).toNat fun cur =>
            M.xyzzAddMixedRaw cur qx.l0 qx.l1 qx.l2 qx.l3 qy.l0 qy.l1 qy.l2 qy.l3 isNeg
        else buckets
      else buckets
    ∃ (hsz' : bkts'.size = 1 <<< (c - 1))
      (hb_inv' : ∀ j (hj : j < 1 <<< (c - 1)), M.xyzzValidP (bkts'[j]'(hsz' ▸ hj))),
      ∀ j (hj : j < 1 <<< (c - 1)),
        M.xyzzToWeierstrass (bkts'[j]'(hsz' ▸ hj)) (hb_inv' j hj) =
          M.xyzzToWeierstrass (buckets[j]'(hsz ▸ hj)) (hb_inv j hj) +
            if (signedWindowDigit sL c w).2 = j + 1 then
              if (signedWindowDigit sL c w).1 then -(M.affToWeierstrass p hp) else M.affToWeierstrass p hp
            else 0 := by
  dsimp only
  set sL := M.sToLimbs4 s; set half : UInt64 := 1 <<< (c - 1).toUInt64; set full : UInt64 := 1 <<< c.toUInt64
  set val := extractWindow4 sL.l0 sL.l1 sL.l2 sL.l3 c w + carryIntoWindow4 sL.l0 sL.l1 sL.l2 sL.l3 c half w
  set isNeg : Bool := decide (val > half); set mag : UInt64 := if val > half then full - val else val
  have hdig : signedWindowDigit sL c w = (isNeg, mag.toNat) := by
    unfold signedWindowDigit
    change (if val ≤ half then (false, val.toNat) else (true, (full - val).toNat)) = (isNeg, mag.toNat)
    by_cases hle : val ≤ half
    · have hgt : ¬(val > half) := fun h => not_lt_of_ge (UInt64.le_iff_toNat_le.mp hle) (UInt64.lt_iff_toNat_lt.mp h)
      simp [hle, hgt, mag, isNeg]
    · have hgt : val > half := UInt64.lt_iff_toNat_lt.mpr (by
        have : ¬(val.toNat ≤ half.toNat) := fun h => hle (UInt64.le_iff_toNat_le.mpr h); omega)
      simp [hle, hgt, mag, isNeg]
  have hspec := signedWindowDigit_spec sL c w hc2 hc63; rw [hdig] at hspec; dsimp only at hspec
  have hnb : 1 <<< (c - 1) = 2 ^ (c - 1) := by rw [Nat.shiftLeft_eq, Nat.one_mul]
  by_cases hmag0 : mag = 0
  · simp only [show (mag != 0) = false by simp [hmag0], Bool.false_eq_true, ↓reduceIte]
    refine ⟨hsz, hb_inv, fun j hj => ?_⟩
    rw [hdig]; simp [show mag.toNat ≠ j + 1 by rw [hmag0]; simp]
  · have hb : (mag != 0) = true := bne_iff_ne.mpr hmag0
    have hmag_pos : 0 < mag.toNat := by
      by_contra h0; exact hmag0 (UInt64.toNat_inj.mp (by rw [UInt64.toNat_zero]; omega))
    have hsub1 : (mag - 1).toNat = mag.toNat - 1 := by
      rw [UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr (by rw [UInt64.toNat_one]; omega))]; rfl
    cases hpInf : M.affIsInf p
    · have hor := M.aff_or_limbs_ne_zero_of_isOnCurve hp hpInf
      simp only [hb, Bool.false_eq_true, ↓reduceIte, hor]
      set addF : X → X := fun cur => M.xyzzAddMixedRaw cur
        (M.bridge.val (M.affX p)).l0 (M.bridge.val (M.affX p)).l1
        (M.bridge.val (M.affX p)).l2 (M.bridge.val (M.affX p)).l3
        (M.bridge.val (M.affY p)).l0 (M.bridge.val (M.affY p)).l1
        (M.bridge.val (M.affY p)).l2 (M.bridge.val (M.affY p)).l3 isNeg
      have hsz' : (buckets.modify (mag - 1).toNat addF).size = 1 <<< (c - 1) := by rw [Array.size_modify, hsz]
      have hb_inv' : ∀ j (hj : j < 1 <<< (c - 1)), M.xyzzValidP ((buckets.modify (mag - 1).toNat addF)[j]'(hsz' ▸ hj)) :=
        fun j hj => by rw [Array.getElem_modify]; split_ifs; exact M.valid_addMixed (hb_inv j hj) hp hpInf isNeg; exact hb_inv j hj
      refine ⟨hsz', hb_inv', fun j hj => ?_⟩
      rw [hdig]; dsimp only
      by_cases hjeq : (mag - 1).toNat = j
      · have heq_get : (buckets.modify (mag - 1).toNat addF)[j]'(hsz' ▸ hj) = addF (buckets[j]'(hsz ▸ hj)) := by
          rw [Array.getElem_modify]; simp [hjeq]
        simp only [show mag.toNat = j + 1 by omega, ↓reduceIte]
        trans M.xyzzToWeierstrass (addF (buckets[j]'(hsz ▸ hj))) (M.valid_addMixed (hb_inv j hj) hp hpInf isNeg)
        · congr 1
        · exact M.toWeierstrass_addMixed (hb_inv j hj) hp hpInf isNeg
      · have heq_get : (buckets.modify (mag - 1).toNat addF)[j]'(hsz' ▸ hj) = buckets[j]'(hsz ▸ hj) := by
          rw [Array.getElem_modify]; simp [hjeq]
        simp only [show mag.toNat ≠ j + 1 by omega, ↓reduceIte, add_zero]; congr 1
    · have hor0 : ((Limbs4.zero.l0 ||| Limbs4.zero.l1 ||| Limbs4.zero.l2 ||| Limbs4.zero.l3 |||
          Limbs4.zero.l0 ||| Limbs4.zero.l1 ||| Limbs4.zero.l2 ||| Limbs4.zero.l3) != 0) = false := by decide
      simp only [hb, ↓reduceIte, hor0, Bool.false_eq_true]
      refine ⟨hsz, hb_inv, fun j hj => ?_⟩
      have hpEq : p = M.affInf := ((M.affIsOnCurve_iff_onCurve p).mp hp).1 hpInf
      have hp0 : M.affToWeierstrass p hp = 0 := by subst hpEq; exact M.affToWeierstrass_inf
      simp [hp0]

abbrev signedBucketTerm (bases : Array A) (scalars : Array S)
    (hb_on : ∀ i (hi : i < bases.size), M.affIsOnCurve bases[i] = true) (c w j i : Nat) :
    (shortWeierstrass M.b).toAffine.Point :=
  if hi' : i < bases.size then
    if (signedWindowDigit (M.sToLimbs4 scalars[i]!) c w).2 = j + 1 then
      if (signedWindowDigit (M.sToLimbs4 scalars[i]!) c w).1 then -(M.affToWeierstrass bases[i] (hb_on i hi'))
      else M.affToWeierstrass bases[i] (hb_on i hi')
    else 0
  else 0

abbrev signedWindowTerm (bases : Array A) (scalars : Array S)
    (hb_on : ∀ i (hi : i < bases.size), M.affIsOnCurve bases[i] = true) (c w i : Nat) :
    (shortWeierstrass M.b).toAffine.Point :=
  if hi : i < bases.size then
    signedDigitInt (M.sToLimbs4 scalars[i]!) c w • M.affToWeierstrass bases[i] (hb_on i hi)
  else 0

/-- Unified bucket-accumulation specification covering BOTH `accumChunk` (`baseStart = 0`) and
`accumPrepackedChunk` (`baseStart = lo`) across both Pasta curves. -/
theorem accumBytesLoop_spec
    (buckets : Array X) (baseBytes scalarBytes : ByteArray) (bases : Array A) (scalars : Array S)
    (baseStart lo hi c w : Nat) (hc2 : 2 ≤ c) (hc63 : c ≤ 63) (hlo_hi : lo ≤ hi) (hhi_b : hi ≤ bases.size)
    (hb_size : (baseStart + (hi - lo)) * 64 ≤ baseBytes.size) (hs_size : (hi - lo) * 32 ≤ scalarBytes.size)
    (hUS : (baseStart + (hi - lo)) * 64 < USize.size)
    (hb_on : ∀ i (hi' : i < bases.size), M.affIsOnCurve bases[i] = true)
    (hb_enc : ∀ i, i < hi - lo → M.baseEncodedAt baseBytes ((baseStart + i) * 64) bases[lo + i]!)
    (hs_enc : ∀ i, i < hi - lo → ByteArrayHasLimbs4LE scalarBytes (i * 32) (M.sToLimbs4 scalars[lo + i]!))
    (hsz : buckets.size = 1 <<< (c - 1))
    (hb_inv : ∀ j (hj : j < 1 <<< (c - 1)), M.xyzzValidP (buckets[j]'(hsz ▸ hj))) :
    let bitPos := w * c; let limbIdx := bitPos / 64; let bitOffNat := bitPos % 64
    let bkts' := accumBytesLoop M.xyzzAddMixedRaw buckets baseBytes scalarBytes baseStart (hi - lo)
      c w limbIdx bitOffNat.toUInt64 (bitOffNat + c > 64) (64 - bitOffNat).toUInt64
      ((1 <<< c.toUInt64) - 1) (1 <<< (c - 1).toUInt64) (1 <<< c.toUInt64)
    ∃ (hsz' : bkts'.size = 1 <<< (c - 1))
      (hb_inv' : ∀ j (hj : j < 1 <<< (c - 1)), M.xyzzValidP (bkts'[j]'(hsz' ▸ hj))),
      ∀ j (hj : j < 1 <<< (c - 1)),
        M.xyzzToWeierstrass (bkts'[j]'(hsz' ▸ hj)) (hb_inv' j hj) =
          M.xyzzToWeierstrass (buckets[j]'(hsz ▸ hj)) (hb_inv j hj) +
            ∑ i ∈ Finset.Ico lo hi, M.signedBucketTerm bases scalars hb_on c w j i := by
  dsimp only; set len := hi - lo
  let half : UInt64 := 1 <<< (c - 1).toUInt64; let full : UInt64 := 1 <<< c.toUInt64
  let step : Nat → Array X → Array X := fun i bkts =>
    let sL := M.sToLimbs4 scalars[lo + i]!; let p := bases[lo + i]!
    let val := extractWindow4 sL.l0 sL.l1 sL.l2 sL.l3 c w + carryIntoWindow4 sL.l0 sL.l1 sL.l2 sL.l3 c half w
    let isNeg := val > half; let mag := if isNeg then full - val else val
    if mag != 0 then
      let qx := if M.affIsInf p then Limbs4.zero else M.bridge.val (M.affX p)
      let qy := if M.affIsInf p then Limbs4.zero else M.bridge.val (M.affY p)
      if (qx.l0 ||| qx.l1 ||| qx.l2 ||| qx.l3 ||| qy.l0 ||| qy.l1 ||| qy.l2 ||| qy.l3) != 0 then
        bkts.modify (mag - 1).toNat fun cur =>
          M.xyzzAddMixedRaw cur qx.l0 qx.l1 qx.l2 qx.l3 qy.l0 qy.l1 qy.l2 qy.l3 isNeg
      else bkts
    else bkts
  have hloop : accumBytesLoop M.xyzzAddMixedRaw buckets baseBytes scalarBytes baseStart len
      c w (w * c / 64) (w * c % 64).toUInt64 (decide (w * c % 64 + c > 64))
      (64 - w * c % 64).toUInt64 ((1 <<< c.toUInt64) - 1) half full =
      (List.range len).foldl (fun bkts i => step i bkts) buckets := by
    unfold accumBytesLoop
    rw [dite_eq_left_of_eq_true (eq_true ⟨hb_size, hs_size, hUS⟩)]; simp only [Id.run]
    refine forIn'_range_yield_eq len buckets _ step fun i hiMem bkts => ?_
    have hiLt : i < len := hiMem.2.1; have hsHas := hs_enc i hiLt; have hbHas := hb_enc i hiLt
    set sL := M.sToLimbs4 scalars[lo + i]!
    set qx := if M.affIsInf bases[lo + i]! then Limbs4.zero else M.bridge.val (M.affX bases[lo + i]!)
    set qy := if M.affIsInf bases[lo + i]! then Limbs4.zero else M.bridge.val (M.affY bases[lo + i]!)
    have hqx : ByteArrayHasLimbs4LE baseBytes ((baseStart + i) * 64) qx := by
      unfold baseEncodedAt at hbHas; dsimp only [qx]; split_ifs at hbHas ⊢ <;> exact hbHas.1
    have hqy : ByteArrayHasLimbs4LE baseBytes ((baseStart + i) * 64 + 32) qy := by
      unfold baseEncodedAt at hbHas; dsimp only [qy]; split_ifs at hbHas ⊢ <;> exact hbHas.2
    have hraw := extractWindowPre_eq_extractWindow4 sL.l0 sL.l1 sL.l2 sL.l3 c w (by omega) hc63
    have hUS_bits : (baseStart + len) * 64 < 2 ^ System.Platform.numBits := by simpa [USize.size] using hUS
    have hkn : ∀ m : Nat, m < 64 → (USize.ofNat m).toNat = m := fun m hm => USize.toNat_ofNat_of_lt (by omega)
    have hs0 := ugetU64LE_ofNat (a := i * 32) (by omega) (by omega) hsHas.1
    have hs1 := ugetU64LE_ofNat_add (a := i * 32) (kn := 8) 8 (hkn 8 (by omega)) (by omega) (by omega) hsHas.2.1
    have hs2 := ugetU64LE_ofNat_add (a := i * 32) (kn := 16) 16 (hkn 16 (by omega)) (by omega) (by omega) hsHas.2.2.1
    have hs3 := ugetU64LE_ofNat_add (a := i * 32) (kn := 24) 24 (hkn 24 (by omega)) (by omega) (by omega) hsHas.2.2.2
    have hbx0 := ugetU64LE_ofNat (a := (baseStart + i) * 64) (by omega) (by omega) hqx.1
    have hbx1 := ugetU64LE_ofNat_add (a := (baseStart + i) * 64) (kn := 8) 8 (hkn 8 (by omega)) (by omega) (by omega) hqx.2.1
    have hbx2 := ugetU64LE_ofNat_add (a := (baseStart + i) * 64) (kn := 16) 16 (hkn 16 (by omega)) (by omega) (by omega) hqx.2.2.1
    have hbx3 := ugetU64LE_ofNat_add (a := (baseStart + i) * 64) (kn := 24) 24 (hkn 24 (by omega)) (by omega) (by omega) hqx.2.2.2
    have hby0 := ugetU64LE_ofNat_add (a := (baseStart + i) * 64) (kn := 32) 32 (hkn 32 (by omega)) (by omega) (by omega) hqy.1
    have hby1 := ugetU64LE_ofNat_add (ba := baseBytes) (a := (baseStart + i) * 64) (kn := 40) 40
      (hkn 40 (by omega)) (by omega) (by omega) (by simpa [Nat.add_assoc] using hqy.2.1)
    have hby2 := ugetU64LE_ofNat_add (ba := baseBytes) (a := (baseStart + i) * 64) (kn := 48) 48
      (hkn 48 (by omega)) (by omega) (by omega) (by simpa [Nat.add_assoc] using hqy.2.2.1)
    have hby3 := ugetU64LE_ofNat_add (ba := baseBytes) (a := (baseStart + i) * 64) (kn := 56) 56
      (hkn 56 (by omega)) (by omega) (by omega) (by simpa [Nat.add_assoc] using hqy.2.2.2)
    dsimp only [step]
    simp only [hs0, hs1, hs2, hs3, hraw, hbx0, hbx1, hbx2, hbx3, hby0, hby1, hby2, hby3, pure_yield_ite]; rfl
  rw [hloop]
  have hinv := foldl_range_inv len buckets step
    (fun k bkts => ∃ (hszk : bkts.size = 1 <<< (c - 1))
      (hinvk : ∀ j (hj : j < 1 <<< (c - 1)), M.xyzzValidP (bkts[j]'(hszk ▸ hj))),
      ∀ j (hj : j < 1 <<< (c - 1)),
        M.xyzzToWeierstrass (bkts[j]'(hszk ▸ hj)) (hinvk j hj) =
          M.xyzzToWeierstrass (buckets[j]'(hsz ▸ hj)) (hb_inv j hj) +
            ∑ i ∈ Finset.Ico lo (lo + k), M.signedBucketTerm bases scalars hb_on c w j i)
    ⟨hsz, hb_inv, fun j hj => by simp⟩
    (fun k bkts hk ⟨hszk, hinvk, hvalk⟩ => by
      have hidx_b : lo + k < bases.size := by omega
      have hp_eq : bases[lo + k]! = bases[lo + k] := getElem!_pos bases (lo + k) hidx_b
      have hp_on : M.affIsOnCurve bases[lo + k]! = true := hp_eq ▸ hb_on (lo + k) hidx_b
      obtain ⟨hsz', hinv', hval'⟩ := M.bucket_point_step_spec bkts c w hc2 hc63 hszk hinvk
        bases[lo + k]! hp_on scalars[lo + k]!
      refine ⟨hsz', hinv', fun j hj => ?_⟩
      rw [hval' j hj, hvalk j hj, add_assoc]; congr 1
      have hIco : Finset.Ico lo (lo + (k + 1)) = insert (lo + k) (Finset.Ico lo (lo + k)) := by ext x; simp; omega
      rw [hIco, Finset.sum_insert (by simp), add_comm]; congr 1
      simp only [signedBucketTerm, hidx_b, ↓reduceDIte]
      have hpw : M.affToWeierstrass bases[lo + k]! hp_on = M.affToWeierstrass bases[lo + k] (hb_on (lo + k) hidx_b) := by congr 1
      simp only [hpw])
  simpa only [show lo + len = hi by omega] using hinv

theorem accumChunk_spec
    (buckets : Array X) (bases : Array A) (scalars : Array S) (lo hi c w : Nat) (chunk : PackedChunk)
    (hc2 : 2 ≤ c) (hc63 : c ≤ 63) (hlo_hi : lo ≤ hi) (hhi_b : hi ≤ bases.size) (_hhi_s : hi ≤ scalars.size)
    (hUS : (hi - lo) * 64 < USize.size) (hb_on : ∀ i (hi' : i < bases.size), M.affIsOnCurve bases[i] = true)
    (hch : M.packedChunkMatches bases scalars lo hi chunk) (hsz : buckets.size = 1 <<< (c - 1))
    (hb_inv : ∀ j (hj : j < 1 <<< (c - 1)), M.xyzzValidP (buckets[j]'(hsz ▸ hj))) :
    let bitPos := w * c; let limbIdx := bitPos / 64; let bitOffNat := bitPos % 64
    let bkts' := M.accumChunk buckets chunk c w limbIdx bitOffNat.toUInt64 (bitOffNat + c > 64)
      (64 - bitOffNat).toUInt64 ((1 <<< c.toUInt64) - 1) (1 <<< (c - 1).toUInt64) (1 <<< c.toUInt64)
    ∃ (hsz' : bkts'.size = 1 <<< (c - 1))
      (hb_inv' : ∀ j (hj : j < 1 <<< (c - 1)), M.xyzzValidP (bkts'[j]'(hsz' ▸ hj))),
      ∀ j (hj : j < 1 <<< (c - 1)),
        M.xyzzToWeierstrass (bkts'[j]'(hsz' ▸ hj)) (hb_inv' j hj) =
          M.xyzzToWeierstrass (buckets[j]'(hsz ▸ hj)) (hb_inv j hj) +
            ∑ i ∈ Finset.Ico lo hi, M.signedBucketTerm bases scalars hb_on c w j i := by
  dsimp only; obtain ⟨hlen, ⟨hbsz, hbget⟩, ⟨hssz, hsget⟩⟩ := hch
  rw [M.accumChunk_eq, hlen]
  exact M.accumBytesLoop_spec buckets chunk.baseBytes chunk.scalarBytes bases scalars
    0 lo hi c w hc2 hc63 hlo_hi hhi_b (by omega) (by omega) (by omega)
    hb_on (fun i hi' => by simpa using hbget i hi') hsget hsz hb_inv

theorem accumPrepackedChunk_spec
    (buckets : Array X) (baseBytes : ByteArray) (bases : Array A) (scalars : Array S)
    (lo hi c w : Nat) (chunk : ScalarChunk)
    (hc2 : 2 ≤ c) (hc63 : c ≤ 63) (hlo_hi : lo ≤ hi) (hhi_b : hi ≤ bases.size) (_hhi_s : hi ≤ scalars.size)
    (hUS : hi * 64 < USize.size) (hb_on : ∀ i (hi' : i < bases.size), M.affIsOnCurve bases[i] = true)
    (hbase : M.baseBytesMatch bases 0 bases.size baseBytes) (hch : M.scalarChunkMatches scalars lo hi chunk)
    (hsz : buckets.size = 1 <<< (c - 1))
    (hb_inv : ∀ j (hj : j < 1 <<< (c - 1)), M.xyzzValidP (buckets[j]'(hsz ▸ hj))) :
    let bitPos := w * c; let limbIdx := bitPos / 64; let bitOffNat := bitPos % 64
    let bkts' := M.accumPrepackedChunk buckets baseBytes chunk c w limbIdx bitOffNat.toUInt64 (bitOffNat + c > 64)
      (64 - bitOffNat).toUInt64 ((1 <<< c.toUInt64) - 1) (1 <<< (c - 1).toUInt64) (1 <<< c.toUInt64)
    ∃ (hsz' : bkts'.size = 1 <<< (c - 1))
      (hb_inv' : ∀ j (hj : j < 1 <<< (c - 1)), M.xyzzValidP (bkts'[j]'(hsz' ▸ hj))),
      ∀ j (hj : j < 1 <<< (c - 1)),
        M.xyzzToWeierstrass (bkts'[j]'(hsz' ▸ hj)) (hb_inv' j hj) =
          M.xyzzToWeierstrass (buckets[j]'(hsz ▸ hj)) (hb_inv j hj) +
            ∑ i ∈ Finset.Ico lo hi, M.signedBucketTerm bases scalars hb_on c w j i := by
  dsimp only; obtain ⟨hbsz, hbget⟩ := hbase; obtain ⟨hstart, hlen, ⟨hssz, hsget⟩⟩ := hch
  rw [M.accumPrepackedChunk_eq, hstart, hlen]
  have hlo_hi' : lo + (hi - lo) = hi := by omega
  exact M.accumBytesLoop_spec buckets baseBytes chunk.scalarBytes bases scalars
    lo lo hi c w hc2 hc63 hlo_hi hhi_b (by rw [hlo_hi', hbsz]; exact Nat.mul_le_mul_right 64 hhi_b)
    (by omega) (by rw [hlo_hi']; exact hUS)
    hb_on (fun i hi' => by simpa using hbget (lo + i) (by omega)) hsget hsz hb_inv

/-- Unified window-accumulation + bucket-reduction specification covering BOTH `msmWindowChunks`
and `msmWindowPrepacked` across both Pasta curves. -/
private theorem msmWindowLoop_spec {C : Type}
    (bases : Array A) (scalars : Array S) (chunks : Array C) (bounds : Nat → Nat) (c w : Nat)
    (hc2 : 2 ≤ c) (hc63 : c ≤ 63) (hb_on : ∀ i (hi : i < bases.size), M.affIsOnCurve bases[i] = true)
    (accumOne : Array X → C → Array X) (hmono : ∀ t, t < chunks.size → bounds t ≤ bounds (t + 1))
    (haccum : ∀ t (ht : t < chunks.size) (bkts : Array X) (hsz : bkts.size = 1 <<< (c - 1))
      (hinv : ∀ j (hj : j < 1 <<< (c - 1)), M.xyzzValidP (bkts[j]'(hsz ▸ hj))),
      let bkts' := accumOne bkts chunks[t]
      ∃ (hsz' : bkts'.size = 1 <<< (c - 1))
        (hinv' : ∀ j (hj : j < 1 <<< (c - 1)), M.xyzzValidP (bkts'[j]'(hsz' ▸ hj))),
        ∀ j (hj : j < 1 <<< (c - 1)),
          M.xyzzToWeierstrass (bkts'[j]'(hsz' ▸ hj)) (hinv' j hj) =
            M.xyzzToWeierstrass (bkts[j]'(hsz ▸ hj)) (hinv j hj) +
              ∑ i ∈ Finset.Ico (bounds t) (bounds (t + 1)), M.signedBucketTerm bases scalars hb_on c w j i) :
    let numBuckets := 1 <<< (c - 1)
    let res : J := Id.run do
      let mut buckets : Array X := Array.replicate numBuckets M.xyzzInf
      for chunk in chunks do buckets := accumOne buckets chunk
      return M.xyzzToJacobian (bucketReduceLoop M.xyzzInf M.xyzzIsInf M.xyzzAdd numBuckets buckets)
    ∃ (hon : M.jacIsOnCurve res = true),
      M.jacToWeierstrass res hon = ∑ i ∈ Finset.Ico (bounds 0) (bounds chunks.size),
        M.signedWindowTerm bases scalars hb_on c w i := by
  set numBuckets := 1 <<< (c - 1)
  let P : Nat → (shortWeierstrass M.b).toAffine.Point := fun i =>
    if hi : i < bases.size then M.affToWeierstrass bases[i] (hb_on i hi) else 0
  let sFn : Nat → Limbs4 := fun i => M.sToLimbs4 scalars[i]!
  set bktsEnd : Array X := Id.run do
    let mut buckets : Array X := Array.replicate numBuckets M.xyzzInf
    for chunk in chunks do buckets := accumOne buckets chunk
    return buckets
  have hbkts : ∃ (hsz_end : bktsEnd.size = numBuckets)
      (hinv_end : ∀ j (hj : j < numBuckets), M.xyzzValidP (bktsEnd[j]'(hsz_end ▸ hj))),
      ∀ j (hj : j < numBuckets),
        M.xyzzToWeierstrass (bktsEnd[j]'(hsz_end ▸ hj)) (hinv_end j hj) =
          ∑ i ∈ Finset.Ico (bounds 0) (bounds chunks.size), M.signedBucketTerm bases scalars hb_on c w j i := by
    refine of_triple (Q := fun (bkts : Array X) =>
      ∃ (hszk : bkts.size = numBuckets) (hinvk : ∀ j (hj : j < numBuckets), M.xyzzValidP (bkts[j]'(hszk ▸ hj))),
        ∀ j (hj : j < numBuckets), M.xyzzToWeierstrass (bkts[j]'(hszk ▸ hj)) (hinvk j hj) =
          ∑ i ∈ Finset.Ico (bounds 0) (bounds chunks.size), M.signedBucketTerm bases scalars hb_on c w j i) ?_
    vcgen invariants
      · fun pref _suff (bkts : Array X) =>
          ∃ (hszk : bkts.size = numBuckets) (hinvk : ∀ j (hj : j < numBuckets), M.xyzzValidP (bkts[j]'(hszk ▸ hj))),
            ∀ j (hj : j < numBuckets), M.xyzzToWeierstrass (bkts[j]'(hszk ▸ hj)) (hinvk j hj) =
              ∑ i ∈ Finset.Ico (bounds 0) (bounds pref.length), M.signedBucketTerm bases scalars hb_on c w j i
    · simp [buckets]
    · simp [buckets, M.valid_inf]
    · simp [buckets, M.toWeierstrass_inf]
    · rename_i _ hinv; exact hinv.1
    · rename_i _ hinv _ j hj; exact hinv.2.1 j hj
    · rename_i _ hinv _ _ j hj
      have hlen : (ForIn.toList chunks).length = chunks.size := by simp
      simpa only [hlen] using hinv.2.2 j hj
    · rename_i pref ch suff hsplit bkts hinv
      obtain ⟨hszt, hinvt, hvalt⟩ := hinv
      obtain ⟨ht_lt, hch_eq⟩ := array_split_elem (by simpa using hsplit)
      obtain ⟨hsz', hinv', hval'⟩ := haccum pref.length ht_lt bkts hszt hinvt
      dsimp only [buckets]; simp only [List.length_append, List.length_singleton, hch_eq]
      refine ⟨hsz', hinv', fun j hj => ?_⟩
      rw [hval' j hj, hvalt j hj,
        Finset.sum_Ico_consecutive _ (bounds_mono_of_step hmono (Nat.zero_le _) (by omega)) (hmono pref.length ht_lt)]
  obtain ⟨hsz_end, hinv_end, hval_end⟩ := hbkts
  obtain ⟨hws_valid, hws_val⟩ := bucketReduceLoop_spec M.xyzzValidP M.xyzzToWeierstrass
    M.xyzzInf M.xyzzIsInf M.xyzzAdd M.valid_inf M.toWeierstrass_inf
    (fun _ hx hinf => M.toWeierstrass_eq_zero_of_isInf hx hinf)
    (fun _ _ hx hy => M.valid_add hx hy) (fun _ _ hx hy => M.toWeierstrass_add hx hy)
    numBuckets bktsEnd hsz_end hinv_end
  refine ⟨M.isOnCurve_toJacobian hws_valid, ?_⟩
  change M.xyzzToWeierstrass _ hws_valid = _
  rw [hws_val]
  have hconv : (∑ j ∈ Finset.range numBuckets,
      if hj : j < numBuckets then (j + 1) • M.xyzzToWeierstrass (bktsEnd[j]'(hsz_end ▸ hj)) (hinv_end j hj) else 0) =
      ∑ j ∈ Finset.range numBuckets, (j + 1) • ∑ i ∈ Finset.Ico (bounds 0) (bounds chunks.size),
        if (signedWindowDigit (sFn i) c w).2 = j + 1 then
          if (signedWindowDigit (sFn i) c w).1 then -(P i) else P i
        else 0 := by
    refine Finset.sum_congr rfl fun j hj => ?_
    have hjlt := Finset.mem_range.mp hj
    simp only [hjlt, ↓reduceDIte, hval_end j hjlt]; congr 1
    exact Finset.sum_congr rfl fun i _ => by dsimp only [signedBucketTerm, P, sFn]; by_cases hi : i < bases.size <;> simp [hi]
  rw [hconv, bucket_sum_eq_window_sum c w (bounds 0) (bounds chunks.size) hc2 hc63 P sFn]
  exact Finset.sum_congr rfl fun i _ => by dsimp only [signedWindowTerm, P, sFn]; by_cases hi : i < bases.size <;> simp [hi]

theorem msmWindowChunks_spec
    (bases : Array A) (scalars : Array S) (chunks : Array PackedChunk) (bounds : Nat → Nat) (c w : Nat)
    (hc2 : 2 ≤ c) (hc63 : c ≤ 63) (hb_end : bounds chunks.size ≤ bases.size)
    (hs_end : bounds chunks.size ≤ scalars.size) (hUS : bounds chunks.size * 64 < USize.size)
    (hb_on : ∀ i (hi : i < bases.size), M.affIsOnCurve bases[i] = true)
    (hchunks : ∀ t (ht : t < chunks.size),
      bounds t ≤ bounds (t + 1) ∧ M.packedChunkMatches bases scalars (bounds t) (bounds (t + 1)) chunks[t]) :
    ∃ (hon : M.jacIsOnCurve (M.msmWindowChunks chunks c w) = true),
      M.jacToWeierstrass (M.msmWindowChunks chunks c w) hon =
        ∑ i ∈ Finset.Ico (bounds 0) (bounds chunks.size), M.signedWindowTerm bases scalars hb_on c w i := by
  rw [M.msmWindowChunks_eq]; unfold msmWindowLoop
  exact M.msmWindowLoop_spec bases scalars chunks bounds c w hc2 hc63 hb_on _ (fun t ht => (hchunks t ht).1)
    (fun t ht bkts hsz hinv => by
      have hbt1_le : bounds (t + 1) ≤ bounds chunks.size :=
        bounds_mono_of_step (fun k hk => (hchunks k hk).1) (by omega : t + 1 ≤ chunks.size) (Nat.le_refl _)
      have hUS_t : (bounds (t + 1) - bounds t) * 64 < USize.size :=
        lt_of_le_of_lt (Nat.mul_le_mul_right 64 (by omega)) hUS
      exact M.accumChunk_spec bkts bases scalars (bounds t) (bounds (t + 1)) c w chunks[t]
        hc2 hc63 (hchunks t ht).1 (by omega) (by omega) hUS_t hb_on (hchunks t ht).2 hsz hinv)

theorem msmWindowPrepacked_spec
    (baseBytes : ByteArray) (bases : Array A) (scalars : Array S)
    (chunks : Array ScalarChunk) (bounds : Nat → Nat) (c w : Nat)
    (hc2 : 2 ≤ c) (hc63 : c ≤ 63) (hb_end : bounds chunks.size ≤ bases.size)
    (hs_end : bounds chunks.size ≤ scalars.size) (hUS : bounds chunks.size * 64 < USize.size)
    (hb_on : ∀ i (hi : i < bases.size), M.affIsOnCurve bases[i] = true)
    (hbase : M.baseBytesMatch bases 0 bases.size baseBytes)
    (hchunks : ∀ t (ht : t < chunks.size),
      bounds t ≤ bounds (t + 1) ∧ M.scalarChunkMatches scalars (bounds t) (bounds (t + 1)) chunks[t]) :
    ∃ (hon : M.jacIsOnCurve (M.msmWindowPrepacked baseBytes chunks c w) = true),
      M.jacToWeierstrass (M.msmWindowPrepacked baseBytes chunks c w) hon =
        ∑ i ∈ Finset.Ico (bounds 0) (bounds chunks.size), M.signedWindowTerm bases scalars hb_on c w i := by
  rw [M.msmWindowPrepacked_eq]; unfold msmWindowLoop
  exact M.msmWindowLoop_spec bases scalars chunks bounds c w hc2 hc63 hb_on _ (fun t ht => (hchunks t ht).1)
    (fun t ht bkts hsz hinv => by
      have hbt1_le : bounds (t + 1) ≤ bounds chunks.size :=
        bounds_mono_of_step (fun k hk => (hchunks k hk).1) (by omega : t + 1 ≤ chunks.size) (Nat.le_refl _)
      have hUS_t : bounds (t + 1) * 64 < USize.size :=
        lt_of_le_of_lt (Nat.mul_le_mul_right 64 hbt1_le) hUS
      exact M.accumPrepackedChunk_spec bkts baseBytes bases scalars (bounds t) (bounds (t + 1)) c w chunks[t]
        hc2 hc63 (hchunks t ht).1 (by omega) (by omega) hUS_t hb_on hbase (hchunks t ht).2 hsz hinv)

theorem combineWindows_spec (windowSums : Array J) (c : Nat)
    (hws : ∀ w (hw : w < windowSums.size), M.jacIsOnCurve windowSums[w] = true) :
    ∃ (hon : M.jacIsOnCurve (M.combineWindows windowSums c) = true),
      M.jacToWeierstrass (M.combineWindows windowSums c) hon =
        ∑ w ∈ Finset.range windowSums.size,
          if hw : w < windowSums.size then (2 ^ (w * c)) • M.jacToWeierstrass windowSums[w] (hws w hw) else 0 := by
  rw [M.combineWindows_eq]
  exact combineWindowsLoop_spec (fun x => M.jacIsOnCurve x = true) M.jacToWeierstrass
    M.jacInf M.jacDouble M.jacAdd M.jacIsOnCurve_inf M.jacToWeierstrass_inf
    (fun _ hx => M.jacIsOnCurve_double hx) (fun x hx => M.jacToWeierstrass_double x hx)
    (fun _ _ hx hy => M.jacIsOnCurve_add hx hy) (fun _ _ hx hy => M.jacToWeierstrass_add hx hy)
    windowSums c hws

def msmSpecSum (bases : Array A) (scalars : Array S)
    (hb_on : ∀ i (hi : i < bases.size), M.affIsOnCurve bases[i] = true) :
    (shortWeierstrass M.b).toAffine.Point :=
  ∑ i : Fin (min bases.size scalars.size),
    FieldModel.toNat (scalars[i.val]'(lt_of_lt_of_le i.isLt (Nat.min_le_right _ _))) •
      M.affToWeierstrass (bases[i.val]'(lt_of_lt_of_le i.isLt (Nat.min_le_left _ _)))
        (hb_on i.val (lt_of_lt_of_le i.isLt (Nat.min_le_left _ _)))

private theorem msmSpecSum_eq_sum_range (bases : Array A) (scalars : Array S)
    (hb_on : ∀ i (hi : i < bases.size), M.affIsOnCurve bases[i] = true) :
    M.msmSpecSum bases scalars hb_on =
      ∑ i ∈ Finset.range (min bases.size scalars.size),
        if hi : i < bases.size then
          (M.sToLimbs4 scalars[i]!).toNat • M.affToWeierstrass bases[i] (hb_on i hi)
        else 0 := by
  unfold msmSpecSum
  let f (i : Nat) : (shortWeierstrass M.b).toAffine.Point :=
    if hi : i < bases.size then (M.sToLimbs4 scalars[i]!).toNat • M.affToWeierstrass bases[i] (hb_on i hi) else 0
  rw [show (∑ i : Fin (min bases.size scalars.size), _) = ∑ i : Fin (min bases.size scalars.size), f i.val from
    Finset.sum_congr rfl fun i _ => by
      have hib := lt_of_lt_of_le i.isLt (Nat.min_le_left _ _)
      have his := lt_of_lt_of_le i.isLt (Nat.min_le_right _ _)
      simp only [f, hib, ↓reduceDIte, M.sToLimbs4_toNat, getElem!_pos scalars i.val his],
    Fin.sum_univ_eq_sum_range]

theorem msmNaive_spec (bases : Array A) (scalars : Array S)
    (hb_on : ∀ i (hi : i < bases.size), M.affIsOnCurve bases[i] = true) :
    ∃ (hon : M.jacIsOnCurve (M.msmNaive bases scalars) = true),
      M.jacToWeierstrass (M.msmNaive bases scalars) hon = M.msmSpecSum bases scalars hb_on := by
  rw [M.msmNaive_eq]
  refine of_triple (Q := fun res =>
    ∃ (hon : M.jacIsOnCurve res = true), M.jacToWeierstrass res hon = M.msmSpecSum bases scalars hb_on) ?_
  vcgen invariants
    · fun pref _suff acc => ∃ (hon : M.jacIsOnCurve acc = true),
        M.jacToWeierstrass acc hon = ∑ i ∈ Finset.range pref.length,
          if hi : i < bases.size then (M.sToLimbs4 scalars[i]!).toNat • M.affToWeierstrass bases[i] (hb_on i hi) else 0
  · exact M.jacIsOnCurve_inf
  · simp [acc, M.jacToWeierstrass_inf]
  · rename_i _ hinv; exact hinv.1
  · rename_i _ hinv _; rw [hinv.2, range_toList_length, M.msmSpecSum_eq_sum_range]
  · rename_i pref k suff hsplit acc0 hinv
    obtain ⟨hacc, hval⟩ := hinv; obtain ⟨hk_eq, hk_lt⟩ := range_split_elem hsplit
    have hkb : pref.length < bases.size := lt_of_lt_of_le hk_lt (Nat.min_le_left _ _)
    have hbk : bases[pref.length]! = bases[pref.length] := getElem!_pos bases pref.length hkb
    have hterm_on : M.jacIsOnCurve (M.affScalarMul bases[pref.length]! scalars[pref.length]!) = true :=
      hbk ▸ M.affIsOnCurve_scalarMul (hb_on pref.length hkb) scalars[pref.length]!
    simp only [acc, List.length_append, List.length_singleton, hk_eq]
    refine ⟨M.jacIsOnCurve_add hacc hterm_on, ?_⟩
    rw [M.jacToWeierstrass_add hacc hterm_on, hval, Finset.sum_range_succ]
    simp only [hkb, ↓reduceDIte]; congr 1
    simpa only [hbk, M.sToLimbs4_toNat] using M.affToWeierstrass_scalarMul (hb_on pref.length hkb) scalars[pref.length]!

theorem msmNaive_isOnCurve (bases : Array A) (scalars : Array S)
    (hb_on : ∀ i (hi : i < bases.size), M.affIsOnCurve bases[i] = true) :
    M.jacIsOnCurve (M.msmNaive bases scalars) = true := (M.msmNaive_spec bases scalars hb_on).1

theorem msmNaive_toWeierstrass (bases : Array A) (scalars : Array S)
    (hb_on : ∀ i (hi : i < bases.size), M.affIsOnCurve bases[i] = true) :
    M.jacToWeierstrass (M.msmNaive bases scalars) (M.msmNaive_isOnCurve bases scalars hb_on) =
      M.msmSpecSum bases scalars hb_on := (M.msmNaive_spec bases scalars hb_on).2

private theorem combine_recombine (bases : Array A) (scalars : Array S) (c : Nat) (sums : Array J)
    (hc2 : 2 ≤ c) (hc63 : c ≤ 63) (hb_on : ∀ i (hi : i < bases.size), M.affIsOnCurve bases[i] = true)
    (hsz : sums.size = numWindows c)
    (hwin : ∀ w (hw : w < numWindows c), ∃ (hon : M.jacIsOnCurve (sums[w]'(hsz ▸ hw)) = true),
      M.jacToWeierstrass (sums[w]'(hsz ▸ hw)) hon =
        ∑ i ∈ Finset.Ico 0 (min bases.size scalars.size), M.signedWindowTerm bases scalars hb_on c w i) :
    ∃ (hon : M.jacIsOnCurve (M.combineWindows sums c) = true),
      M.jacToWeierstrass (M.combineWindows sums c) hon = M.msmSpecSum bases scalars hb_on := by
  have hws : ∀ w (hw : w < sums.size), M.jacIsOnCurve sums[w] = true := fun w hw => (hwin w (hsz ▸ hw)).1
  obtain ⟨hon, hcomb⟩ := M.combineWindows_spec sums c hws
  refine ⟨hon, ?_⟩; rw [hcomb, M.msmSpecSum_eq_sum_range]
  let P (i : Nat) : (shortWeierstrass M.b).toAffine.Point :=
    if hi : i < bases.size then M.affToWeierstrass bases[i] (hb_on i hi) else 0
  let sFn (i : Nat) : Limbs4 := M.sToLimbs4 scalars[i]!
  have h1 : (∑ w ∈ Finset.range sums.size,
      if hw : w < sums.size then (2 ^ (w * c)) • M.jacToWeierstrass sums[w] (hws w hw) else 0) =
      ∑ w ∈ Finset.range (numWindows c), (2 ^ (w * c)) • (∑ i ∈ Finset.range (min bases.size scalars.size),
        signedDigitInt (sFn i) c w • P i) := by
    refine Finset.sum_congr (congrArg Finset.range hsz) fun w hw => ?_
    have hwlt := Finset.mem_range.mp hw
    simp only [hsz ▸ hwlt, ↓reduceDIte, (hwin w hwlt).2, Nat.Ico_zero_eq_range]; congr 1
    exact Finset.sum_congr rfl fun i _ => by dsimp only [signedWindowTerm, P, sFn]; by_cases hi : i < bases.size <;> simp [hi]
  rw [h1, msm_window_recombine _ c hc2 hc63 P sFn (fun i _ => M.sToLimbs4_toNat_lt scalars[i]!)]
  exact Finset.sum_congr rfl fun i _ => by dsimp only [P, sFn]; by_cases hi : i < bases.size <;> simp [hi]

private theorem jacToWeierstrass_congr {x y : J} (hxy : x = y) (hy : M.jacIsOnCurve y = true) :
    M.jacToWeierstrass x (hxy ▸ hy) = M.jacToWeierstrass y hy := by subst hxy; rfl

private theorem msm_zero_spec (bases : Array A) (scalars : Array S)
    (hb_on : ∀ i (hi : i < bases.size), M.affIsOnCurve bases[i] = true) (hn0 : min bases.size scalars.size = 0) :
    ∃ (hon : M.jacIsOnCurve M.jacInf = true), M.jacToWeierstrass M.jacInf hon = M.msmSpecSum bases scalars hb_on :=
  ⟨M.jacIsOnCurve_inf, by rw [M.jacToWeierstrass_inf, M.msmSpecSum_eq_sum_range, hn0]; simp⟩

private theorem msm_one_spec (bases : Array A) (scalars : Array S)
    (hb_on : ∀ i (hi : i < bases.size), M.affIsOnCurve bases[i] = true) (hn1 : min bases.size scalars.size = 1) :
    ∃ (hon : M.jacIsOnCurve (M.affScalarMul bases[0]! scalars[0]!) = true),
      M.jacToWeierstrass (M.affScalarMul bases[0]! scalars[0]!) hon = M.msmSpecSum bases scalars hb_on := by
  have h0b : 0 < bases.size := by omega
  simp only [getElem!_pos bases 0 h0b]
  refine ⟨M.affIsOnCurve_scalarMul (hb_on 0 h0b) scalars[0]!, ?_⟩
  rw [M.affToWeierstrass_scalarMul (hb_on 0 h0b), M.msmSpecSum_eq_sum_range, hn1]; simp [h0b, M.sToLimbs4_toNat]

/-- Shared proof for `parOrSplitWindowsLoop` used by BOTH `msmWithWindowSplits` and `msmPrepacked`. -/
private theorem parOrSplitWindows_spec {C : Type}
    (bases : Array A) (scalars : Array S) (chunks : Array C) (bounds : Nat → Nat) (c' s : Nat)
    (hc2 : 2 ≤ c') (hc63 : c' ≤ 63) (hs_pos : 1 ≤ s)
    (hb_on : ∀ i (hi : i < bases.size), M.affIsOnCurve bases[i] = true)
    (hb0_eq : bounds 0 = 0) (hbn_eq : bounds chunks.size = min bases.size scalars.size)
    (hmono : ∀ t, t < chunks.size → bounds t ≤ bounds (t + 1)) (runWin : Array C → Nat → J)
    (hrun : ∀ (lo hi w : Nat), lo ≤ hi → hi ≤ chunks.size → w < numWindows c' →
      ∃ (hon : M.jacIsOnCurve (runWin (chunks.extract lo hi) w) = true),
        M.jacToWeierstrass (runWin (chunks.extract lo hi) w) hon =
          ∑ i ∈ Finset.Ico (bounds lo) (bounds hi), M.signedWindowTerm bases scalars hb_on c' w i) :
    let res := parOrSplitWindowsLoop M.jacInf M.jacAdd M.combineWindows chunks c' s runWin
    ∃ (hon : M.jacIsOnCurve res = true), M.jacToWeierstrass res hon = M.msmSpecSum bases scalars hb_on := by
  dsimp only [parOrSplitWindowsLoop]
  by_cases hs1 : s = 1
  · simp only [beq_iff_eq.mpr hs1, ↓reduceIte]
    obtain ⟨hsz, hget⟩ := parWindowLoop_spec (numWindows c') (runWin chunks)
    refine M.combine_recombine bases scalars c' _ hc2 hc63 hb_on hsz fun w hw => ?_
    have hex : chunks.extract 0 chunks.size = chunks := Array.ext (by simp) (fun _ _ _ => by simp)
    obtain ⟨hon_w, hval_w⟩ := hrun 0 chunks.size w (Nat.zero_le _) (Nat.le_refl _) hw
    have hon_w' : M.jacIsOnCurve (runWin chunks w) = true := hex ▸ hon_w
    refine ⟨hget w hw ▸ hon_w', ?_⟩
    rw [M.jacToWeierstrass_congr (hget w hw) hon_w',
      show M.jacToWeierstrass (runWin chunks w) hon_w' = _ by simpa only [hex] using hval_w, hb0_eq, hbn_eq]
  · simp only [beq_eq_false_iff_ne.mpr hs1, Bool.false_eq_true, ↓reduceIte]
    obtain ⟨hsz, hget⟩ := splitSubWindow_spec (fun x => M.jacIsOnCurve x = true) M.jacToWeierstrass
      M.jacInf M.jacAdd M.jacIsOnCurve_inf M.jacToWeierstrass_inf
      (fun _ _ hx hy => M.jacIsOnCurve_add hx hy) (fun _ _ hx hy => M.jacToWeierstrass_add hx hy)
      chunks (numWindows c') s hs_pos runWin
      (fun t w => ∑ i ∈ Finset.Ico (bounds t) (bounds (t + 1)), M.signedWindowTerm bases scalars hb_on c' w i)
      (fun w lo hi hw hlo_hi hhi_nc => by
        obtain ⟨hon_s, hval_s⟩ := hrun lo hi w (Nat.le_of_lt hlo_hi) hhi_nc hw
        exact ⟨hon_s, hval_s.trans (sum_Ico_chunk_telescope bounds _ lo hi
          (fun t _ ht => hmono t (by omega)) (Nat.le_of_lt hlo_hi)).symm⟩)
    refine M.combine_recombine bases scalars c' _ hc2 hc63 hb_on hsz fun w hw => ?_
    obtain ⟨hon_w, hval_w⟩ := hget w hw
    exact ⟨hon_w, by rw [hval_w, ← Nat.Ico_zero_eq_range,
      sum_Ico_chunk_telescope bounds _ 0 chunks.size (fun t _ ht => hmono t ht) (Nat.zero_le _), hb0_eq, hbn_eq]⟩

theorem msmSeqWithWindow_spec (c : Nat) (bases : Array A) (scalars : Array S)
    (hUS : min bases.size scalars.size * 64 < USize.size)
    (hb_on : ∀ i (hi : i < bases.size), M.affIsOnCurve bases[i] = true) :
    ∃ (hon : M.jacIsOnCurve (M.msmSeqWithWindow c bases scalars) = true),
      M.jacToWeierstrass (M.msmSeqWithWindow c bases scalars) hon = M.msmSpecSum bases scalars hb_on := by
  rw [M.msmSeqWithWindow_eq]; dsimp only
  by_cases hn0 : min bases.size scalars.size = 0
  · simp only [beq_iff_eq.mpr hn0, ↓reduceIte]; exact M.msm_zero_spec bases scalars hb_on hn0
  · simp only [beq_eq_false_iff_ne.mpr hn0, Bool.false_eq_true, ↓reduceIte]
    by_cases hn1 : min bases.size scalars.size = 1
    · simp only [beq_iff_eq.mpr hn1, ↓reduceIte]; exact M.msm_one_spec bases scalars hb_on hn1
    · simp only [beq_eq_false_iff_ne.mpr hn1, Bool.false_eq_true, ↓reduceIte]
      set n := min bases.size scalars.size; set c' := clampWindowBits c
      have hc2 := clampWindowBits_ge_two c; have hc63 : c' ≤ 63 := le_trans (clampWindowBits_le_18 c) (by omega)
      set chunks : Array PackedChunk := #[M.packChunk bases scalars 0 n]
      obtain ⟨hsz, hget⟩ := seqWindowLoop_spec (numWindows c') (M.msmWindowChunks chunks c')
      refine M.combine_recombine bases scalars c' _ hc2 hc63 hb_on hsz fun w hw => ?_
      obtain ⟨hon_w, hval_w⟩ := M.msmWindowChunks_spec bases scalars chunks (fun t => if t = 0 then 0 else n)
        c' w hc2 hc63 (by simp [chunks]; exact Nat.min_le_left _ _) (by simp [chunks]; exact Nat.min_le_right _ _)
        (by simpa [chunks] using hUS) hb_on (fun t ht => by
          have : t = 0 := by simp [chunks] at ht; omega
          subst this; exact ⟨by simp, by simpa [chunks] using M.packChunk_spec bases scalars 0 n⟩)
      exact ⟨hget w hw ▸ hon_w, by rw [M.jacToWeierstrass_congr (hget w hw) hon_w, hval_w]; simp [chunks]; rfl⟩

theorem msmSeqWithWindow_isOnCurve (c : Nat) (bases : Array A) (scalars : Array S)
    (hUS : min bases.size scalars.size * 64 < USize.size) (hb_on : ∀ i (hi : i < bases.size), M.affIsOnCurve bases[i] = true) :
    M.jacIsOnCurve (M.msmSeqWithWindow c bases scalars) = true := (M.msmSeqWithWindow_spec c bases scalars hUS hb_on).1

theorem msmSeqWithWindow_toWeierstrass (c : Nat) (bases : Array A) (scalars : Array S)
    (hUS : min bases.size scalars.size * 64 < USize.size) (hb_on : ∀ i (hi : i < bases.size), M.affIsOnCurve bases[i] = true) :
    M.jacToWeierstrass (M.msmSeqWithWindow c bases scalars) (M.msmSeqWithWindow_isOnCurve c bases scalars hUS hb_on) =
      M.msmSpecSum bases scalars hb_on := (M.msmSeqWithWindow_spec c bases scalars hUS hb_on).2

theorem msmWithWindowSplits_spec (c splits : Nat) (bases : Array A) (scalars : Array S)
    (hUS : min bases.size scalars.size * 64 < USize.size)
    (hb_on : ∀ i (hi : i < bases.size), M.affIsOnCurve bases[i] = true) :
    ∃ (hon : M.jacIsOnCurve (M.msmWithWindowSplits c splits bases scalars) = true),
      M.jacToWeierstrass (M.msmWithWindowSplits c splits bases scalars) hon = M.msmSpecSum bases scalars hb_on := by
  rw [M.msmWithWindowSplits_eq]; dsimp only
  by_cases hn0 : min bases.size scalars.size = 0
  · simp only [beq_iff_eq.mpr hn0, ↓reduceIte]; exact M.msm_zero_spec bases scalars hb_on hn0
  · simp only [beq_eq_false_iff_ne.mpr hn0, Bool.false_eq_true, ↓reduceIte]
    by_cases hn1 : min bases.size scalars.size = 1
    · simp only [beq_iff_eq.mpr hn1, ↓reduceIte]; exact M.msm_one_spec bases scalars hb_on hn1
    · simp only [beq_eq_false_iff_ne.mpr hn1, Bool.false_eq_true, ↓reduceIte]
      set n := min bases.size scalars.size; set c' := clampWindowBits c
      have hc2 := clampWindowBits_ge_two c; have hc63 : c' ≤ 63 := le_trans (clampWindowBits_le_18 c) (by omega)
      set s := if (decide (splits ≤ 1) || decide (n < 2048)) = true then 1 else splits
      have hs_pos : 1 ≤ s := by dsimp only [s]; split_ifs with h; omega; simp at h; omega
      set chunks := M.packChunksPar bases scalars n (max 16 s)
      obtain ⟨bounds, hb0_eq, hbn_eq, hchunks⟩ := M.packChunksPar_spec bases scalars n (max 16 s) (by omega) (by omega)
      exact M.parOrSplitWindows_spec bases scalars chunks bounds c' s hc2 hc63 hs_pos
        hb_on hb0_eq hbn_eq (fun t ht => Nat.le_of_lt (hchunks t ht).1) (fun sub w => M.msmWindowChunks sub c' w)
        (fun lo hi w hlo_hi hhi_nc _ => by
          have hsz_e : (chunks.extract lo hi).size = hi - lo := by rw [Array.size_extract]; omega
          have hle := bounds_mono_of_step (fun t ht => Nat.le_of_lt (hchunks t ht).1) hhi_nc (Nat.le_refl _)
          have hhi_eq : lo + (hi - lo) = hi := by omega
          obtain ⟨hon_s, hval_s⟩ := M.msmWindowChunks_spec bases scalars (chunks.extract lo hi)
            (fun t => bounds (lo + t)) c' w hc2 hc63
            (by rw [hsz_e, hhi_eq]; exact le_trans hle (hbn_eq ▸ Nat.min_le_left _ _))
            (by rw [hsz_e, hhi_eq]; exact le_trans hle (hbn_eq ▸ Nat.min_le_right _ _))
            (by rw [hsz_e, hhi_eq]; exact lt_of_le_of_lt (Nat.mul_le_mul_right 64 hle) (hbn_eq ▸ hUS))
            hb_on (fun t ht => by
              rw [hsz_e] at ht; rw [Array.getElem_extract]
              have hlt := hchunks (lo + t) (by dsimp only [chunks] at *; omega)
              simpa [Nat.add_assoc] using ⟨Nat.le_of_lt hlt.1, hlt.2⟩)
          exact ⟨hon_s, by simpa only [hsz_e, Nat.add_zero, hhi_eq] using hval_s⟩)

theorem msmWithWindowSplits_isOnCurve (c splits : Nat) (bases : Array A) (scalars : Array S)
    (hUS : min bases.size scalars.size * 64 < USize.size)
    (hb_on : ∀ i (hi : i < bases.size), M.affIsOnCurve bases[i] = true) :
    M.jacIsOnCurve (M.msmWithWindowSplits c splits bases scalars) = true :=
  (M.msmWithWindowSplits_spec c splits bases scalars hUS hb_on).1

theorem msmWithWindowSplits_toWeierstrass (c splits : Nat) (bases : Array A) (scalars : Array S)
    (hUS : min bases.size scalars.size * 64 < USize.size)
    (hb_on : ∀ i (hi : i < bases.size), M.affIsOnCurve bases[i] = true) :
    M.jacToWeierstrass (M.msmWithWindowSplits c splits bases scalars)
      (M.msmWithWindowSplits_isOnCurve c splits bases scalars hUS hb_on) = M.msmSpecSum bases scalars hb_on :=
  (M.msmWithWindowSplits_spec c splits bases scalars hUS hb_on).2

theorem msmWithWindow_isOnCurve (c : Nat) (bases : Array A) (scalars : Array S)
    (hUS : min bases.size scalars.size * 64 < USize.size)
    (hb_on : ∀ i (hi : i < bases.size), M.affIsOnCurve bases[i] = true) :
    M.jacIsOnCurve (M.msmWithWindow c bases scalars) = true := by
  rw [M.msmWithWindow_eq]; exact M.msmWithWindowSplits_isOnCurve c _ bases scalars hUS hb_on

theorem msmWithWindow_toWeierstrass (c : Nat) (bases : Array A) (scalars : Array S)
    (hUS : min bases.size scalars.size * 64 < USize.size)
    (hb_on : ∀ i (hi : i < bases.size), M.affIsOnCurve bases[i] = true) :
    M.jacToWeierstrass (M.msmWithWindow c bases scalars) (M.msmWithWindow_isOnCurve c bases scalars hUS hb_on) =
      M.msmSpecSum bases scalars hb_on := by
  simpa only [M.msmWithWindow_eq c bases scalars] using
    M.msmWithWindowSplits_toWeierstrass c (if min bases.size scalars.size ≥ 32768 then 3 else 1) bases scalars hUS hb_on

theorem msm_isOnCurve (bases : Array A) (scalars : Array S)
    (hUS : min bases.size scalars.size * 64 < USize.size)
    (hb_on : ∀ i (hi : i < bases.size), M.affIsOnCurve bases[i] = true) :
    M.jacIsOnCurve (M.msm bases scalars) = true := by
  rw [M.msm_eq]; dsimp only; split_ifs
  · exact M.msmSeqWithWindow_isOnCurve _ bases scalars hUS hb_on
  · exact M.msmWithWindow_isOnCurve _ bases scalars hUS hb_on

theorem msm_toWeierstrass (bases : Array A) (scalars : Array S)
    (hUS : min bases.size scalars.size * 64 < USize.size)
    (hb_on : ∀ i (hi : i < bases.size), M.affIsOnCurve bases[i] = true) :
    M.jacToWeierstrass (M.msm bases scalars) (M.msm_isOnCurve bases scalars hUS hb_on) =
      M.msmSpecSum bases scalars hb_on := by
  have heq := M.msm_eq bases scalars; dsimp only at heq; split_ifs at heq
  · simpa only [heq] using M.msmSeqWithWindow_toWeierstrass _ bases scalars hUS hb_on
  · simpa only [heq] using M.msmWithWindow_toWeierstrass _ bases scalars hUS hb_on

theorem msm_toAffine_eq_msmNaive (bases : Array A) (scalars : Array S)
    (hUS : min bases.size scalars.size * 64 < USize.size)
    (hb_on : ∀ i (hi : i < bases.size), M.affIsOnCurve bases[i] = true) :
    M.jacToAffine (M.msm bases scalars) = M.jacToAffine (M.msmNaive bases scalars) :=
  M.affToWeierstrass_injective (M.jacIsOnCurve_toAffine (M.msm_isOnCurve bases scalars hUS hb_on))
    (M.jacIsOnCurve_toAffine (M.msmNaive_isOnCurve bases scalars hb_on))
    ((M.msm_toWeierstrass bases scalars hUS hb_on).trans (M.msmNaive_toWeierstrass bases scalars hb_on).symm)

theorem msm_eq_msmNaive (bases : Array A) (scalars : Array S)
    (hUS : min bases.size scalars.size * 64 < USize.size)
    (hb_on : ∀ i (hi : i < bases.size), M.affIsOnCurve bases[i] = true) :
    M.jacEq (M.msm bases scalars) (M.msmNaive bases scalars) = true :=
  (M.jacEq_iff_toAffine _ _).mpr (M.msm_toAffine_eq_msmNaive bases scalars hUS hb_on)

theorem msmPrepacked_spec_of_match (baseBytes : ByteArray) (bases : Array A) (scalars : Array S)
    (hUS : min bases.size scalars.size * 64 < USize.size)
    (hb_on : ∀ i (hi : i < bases.size), M.affIsOnCurve bases[i] = true)
    (hbase : M.baseBytesMatch bases 0 bases.size baseBytes) :
    ∃ (hon : M.jacIsOnCurve (M.msmPrepacked baseBytes scalars) = true),
      M.jacToWeierstrass (M.msmPrepacked baseBytes scalars) hon = M.msmSpecSum bases scalars hb_on := by
  have hbsz : baseBytes.size = bases.size * 64 := by simpa using hbase.1
  have hdiv : baseBytes.size / 64 = bases.size := by omega
  rw [M.msmPrepacked_eq, hdiv]; dsimp only
  by_cases hn0 : min bases.size scalars.size = 0
  · simp only [beq_iff_eq.mpr hn0, ↓reduceIte]; exact M.msm_zero_spec bases scalars hb_on hn0
  · simp only [beq_eq_false_iff_ne.mpr hn0, Bool.false_eq_true, ↓reduceIte]
    set n := min bases.size scalars.size; set c' := clampWindowBits (optimalWindowBits n)
    have hc2 := clampWindowBits_ge_two (optimalWindowBits n)
    have hc63 : c' ≤ 63 := le_trans (clampWindowBits_le_18 (optimalWindowBits n)) (by omega)
    by_cases hn64 : min bases.size scalars.size < 64
    · simp only [hn64, ↓reduceIte]
      set chunks : Array ScalarChunk := #[M.packScalarsChunk scalars 0 n]
      obtain ⟨hsz, hget⟩ := seqWindowLoop_spec (numWindows c') (M.msmWindowPrepacked baseBytes chunks c')
      refine M.combine_recombine bases scalars c' _ hc2 hc63 hb_on hsz fun w hw => ?_
      obtain ⟨hon_w, hval_w⟩ := M.msmWindowPrepacked_spec baseBytes bases scalars chunks
        (fun t => if t = 0 then 0 else n) c' w hc2 hc63
        (by simp [chunks]; exact Nat.min_le_left _ _) (by simp [chunks]; exact Nat.min_le_right _ _)
        (by simpa [chunks] using hUS) hb_on hbase (fun t ht => by
          have : t = 0 := by simp [chunks] at ht; omega
          subst this; exact ⟨by simp, by simpa [chunks] using M.packScalarsChunk_spec scalars 0 n⟩)
      exact ⟨hget w hw ▸ hon_w, by rw [M.jacToWeierstrass_congr (hget w hw) hon_w, hval_w]; simp [chunks]; rfl⟩
    · simp only [hn64, ↓reduceIte]
      set s := if n ≥ 32768 then 3 else 1; have hs_pos : 1 ≤ s := by dsimp only [s]; split_ifs <;> omega
      set chunks := M.packScalarsPar scalars n (max 16 s)
      obtain ⟨bounds, hb0_eq, hbn_eq, hchunks⟩ := M.packScalarsPar_spec scalars n (max 16 s) (by omega) (by omega)
      exact M.parOrSplitWindows_spec bases scalars chunks bounds c' s hc2 hc63 hs_pos
        hb_on hb0_eq hbn_eq (fun t ht => Nat.le_of_lt (hchunks t ht).1) (fun sub w => M.msmWindowPrepacked baseBytes sub c' w)
        (fun lo hi w hlo_hi hhi_nc _ => by
          have hsz_e : (chunks.extract lo hi).size = hi - lo := by rw [Array.size_extract]; omega
          have hle := bounds_mono_of_step (fun t ht => Nat.le_of_lt (hchunks t ht).1) hhi_nc (Nat.le_refl _)
          have hhi_eq : lo + (hi - lo) = hi := by omega
          obtain ⟨hon_s, hval_s⟩ := M.msmWindowPrepacked_spec baseBytes bases scalars (chunks.extract lo hi)
            (fun t => bounds (lo + t)) c' w hc2 hc63
            (by rw [hsz_e, hhi_eq]; exact le_trans hle (hbn_eq ▸ Nat.min_le_left _ _))
            (by rw [hsz_e, hhi_eq]; exact le_trans hle (hbn_eq ▸ Nat.min_le_right _ _))
            (by rw [hsz_e, hhi_eq]; exact lt_of_le_of_lt (Nat.mul_le_mul_right 64 hle) (hbn_eq ▸ hUS))
            hb_on hbase (fun t ht => by
              rw [hsz_e] at ht; rw [Array.getElem_extract]
              have hlt := hchunks (lo + t) (by dsimp only [chunks] at *; omega)
              simpa [Nat.add_assoc] using ⟨Nat.le_of_lt hlt.1, hlt.2⟩)
          exact ⟨hon_s, by simpa only [hsz_e, Nat.add_zero, hhi_eq] using hval_s⟩)

theorem msmPrepacked_isOnCurve (bases : Array A) (scalars : Array S) (hUS : min bases.size scalars.size * 64 < USize.size)
    (hb_on : ∀ i (hi : i < bases.size), M.affIsOnCurve bases[i] = true) :
    M.jacIsOnCurve (M.msmPrepacked (M.packBases bases) scalars) = true :=
  (M.msmPrepacked_spec_of_match (M.packBases bases) bases scalars hUS hb_on (M.packBases_spec bases)).1

theorem msmPrepacked_toWeierstrass (bases : Array A) (scalars : Array S) (hUS : min bases.size scalars.size * 64 < USize.size)
    (hb_on : ∀ i (hi : i < bases.size), M.affIsOnCurve bases[i] = true) :
    M.jacToWeierstrass (M.msmPrepacked (M.packBases bases) scalars)
      (M.msmPrepacked_isOnCurve bases scalars hUS hb_on) = M.msmSpecSum bases scalars hb_on :=
  (M.msmPrepacked_spec_of_match (M.packBases bases) bases scalars hUS hb_on (M.packBases_spec bases)).2

theorem msmPrepacked_toAffine_eq_msm (bases : Array A) (scalars : Array S) (hUS : min bases.size scalars.size * 64 < USize.size)
    (hb_on : ∀ i (hi : i < bases.size), M.affIsOnCurve bases[i] = true) :
    M.jacToAffine (M.msmPrepacked (M.packBases bases) scalars) = M.jacToAffine (M.msm bases scalars) :=
  M.affToWeierstrass_injective (M.jacIsOnCurve_toAffine (M.msmPrepacked_isOnCurve bases scalars hUS hb_on))
    (M.jacIsOnCurve_toAffine (M.msm_isOnCurve bases scalars hUS hb_on))
    ((M.msmPrepacked_toWeierstrass bases scalars hUS hb_on).trans (M.msm_toWeierstrass bases scalars hUS hb_on).symm)

theorem msmPrepacked_eq_msm (bases : Array A) (scalars : Array S) (hUS : min bases.size scalars.size * 64 < USize.size)
    (hb_on : ∀ i (hi : i < bases.size), M.affIsOnCurve bases[i] = true) :
    M.jacEq (M.msmPrepacked (M.packBases bases) scalars) (M.msm bases scalars) = true :=
  (M.jacEq_iff_toAffine _ _).mpr (M.msmPrepacked_toAffine_eq_msm bases scalars hUS hb_on)

theorem msmPrepackedChecked_eq (bases : Array A) (scalars : Array S) (hle : scalars.size ≤ bases.size) :
    M.msmPrepackedChecked (M.packBases bases) scalars = .ok (M.msmPrepacked (M.packBases bases) scalars) := by
  have hsz := M.packBases_size bases
  exact M.msmPrepackedChecked_ok (M.packBases bases) scalars (by rw [hsz]; omega) (by rw [hsz]; omega)

/-! ### Pedersen commitments & homomorphism -/

def gpValid (params : G) : Prop :=
  (∀ i (hi : i < (M.gpGens params).size), M.affIsOnCurve (M.gpGens params)[i] = true) ∧
  M.affIsOnCurve (M.gpH params) = true ∧
  ((M.gpPackedBases params).size = (M.gpGens params).size * 64 → M.gpPackedBases params = M.packBases (M.gpGens params))

abbrev commitSpecSum (params : G) (vals : Array S) (hv : M.gpValid params) (hlen : vals.size ≤ (M.gpGens params).size) :
    (shortWeierstrass M.b).toAffine.Point :=
  ∑ i : Fin vals.size, FieldModel.toNat vals[i.val] •
    M.affToWeierstrass ((M.gpGens params)[i.val]'(lt_of_lt_of_le i.isLt hlen)) (hv.1 i.val (lt_of_lt_of_le i.isLt hlen))

theorem commit_isOnCurve (params : G) (vals : Array S) (hv : M.gpValid params)
    (hlen : vals.size ≤ (M.gpGens params).size) (hUS : vals.size * 64 < USize.size) :
    M.jacIsOnCurve (M.commit params vals) = true := by
  have hUS' : min (M.gpGens params).size vals.size * 64 < USize.size := by rwa [Nat.min_eq_right hlen]
  rw [M.commit_eq]
  by_cases hp : (M.gpPackedBases params).size = (M.gpGens params).size * 64
  · rw [beq_iff_eq.mpr hp]; simp only [↓reduceIte, hv.2.2 hp]; exact M.msmPrepacked_isOnCurve _ vals hUS' hv.1
  · rw [beq_eq_false_iff_ne.mpr hp]; simp only [Bool.false_eq_true, ↓reduceIte]; exact M.msm_isOnCurve _ vals hUS' hv.1

theorem commit_toWeierstrass (params : G) (vals : Array S) (hv : M.gpValid params)
    (hlen : vals.size ≤ (M.gpGens params).size) (hUS : vals.size * 64 < USize.size) :
    M.jacToWeierstrass (M.commit params vals) (M.commit_isOnCurve params vals hv hlen hUS) =
      M.commitSpecSum params vals hv hlen := by
  have hmin : min (M.gpGens params).size vals.size = vals.size := Nat.min_eq_right hlen
  have hUS' : min (M.gpGens params).size vals.size * 64 < USize.size := by rwa [hmin]
  have hspec_eq : M.msmSpecSum (M.gpGens params) vals hv.1 = M.commitSpecSum params vals hv hlen := by
    unfold msmSpecSum commitSpecSum; exact Fintype.sum_equiv (finCongr hmin) _ _ fun _ => rfl
  rw [← hspec_eq]
  have hceq := M.commit_eq params vals
  by_cases hp : (M.gpPackedBases params).size = (M.gpGens params).size * 64
  · have hEq : M.commit params vals = M.msmPrepacked (M.packBases (M.gpGens params)) vals := by
      rw [hceq, beq_iff_eq.mpr hp]; simp only [↓reduceIte, hv.2.2 hp]
    simpa only [hEq] using M.msmPrepacked_toWeierstrass (M.gpGens params) vals hUS' hv.1
  · have hEq : M.commit params vals = M.msm (M.gpGens params) vals := by
      rw [hceq, beq_eq_false_iff_ne.mpr hp]; simp only [Bool.false_eq_true, ↓reduceIte]
    simpa only [hEq] using M.msm_toWeierstrass (M.gpGens params) vals hUS' hv.1

theorem commitBlinded_isOnCurve (params : G) (vals : Array S) (r : S) (hv : M.gpValid params)
    (hlen : vals.size ≤ (M.gpGens params).size) (hUS : vals.size * 64 < USize.size) :
    M.jacIsOnCurve (M.commitBlinded params vals r) = true := by
  rw [M.commitBlinded_eq]
  exact M.jacIsOnCurve_add (M.commit_isOnCurve params vals hv hlen hUS) (M.affIsOnCurve_scalarMul hv.2.1 r)

theorem commitBlinded_toWeierstrass (params : G) (vals : Array S) (r : S) (hv : M.gpValid params)
    (hlen : vals.size ≤ (M.gpGens params).size) (hUS : vals.size * 64 < USize.size) :
    M.jacToWeierstrass (M.commitBlinded params vals r) (M.commitBlinded_isOnCurve params vals r hv hlen hUS) =
      M.commitSpecSum params vals hv hlen + FieldModel.toNat r • M.affToWeierstrass (M.gpH params) hv.2.1 := by
  have h1 := M.jacToWeierstrass_add (M.commit_isOnCurve params vals hv hlen hUS) (M.affIsOnCurve_scalarMul hv.2.1 r)
  rw [M.commit_toWeierstrass params vals hv hlen hUS, M.affToWeierstrass_scalarMul] at h1
  simpa only [M.commitBlinded_eq params vals r] using h1

theorem commitAffine_isOnCurve (params : G) (vals : Array S) (hv : M.gpValid params)
    (hlen : vals.size ≤ (M.gpGens params).size) (hUS : vals.size * 64 < USize.size) :
    M.affIsOnCurve (M.commitAffine params vals) = true := by
  rw [M.commitAffine_eq]; exact M.jacIsOnCurve_toAffine (M.commit_isOnCurve params vals hv hlen hUS)

theorem commitAffine_toWeierstrass (params : G) (vals : Array S) (hv : M.gpValid params)
    (hlen : vals.size ≤ (M.gpGens params).size) (hUS : vals.size * 64 < USize.size) :
    M.affToWeierstrass (M.commitAffine params vals) (M.commitAffine_isOnCurve params vals hv hlen hUS) =
      M.commitSpecSum params vals hv hlen := by
  have h1 : M.affToWeierstrass (M.jacToAffine (M.commit params vals))
      (M.jacIsOnCurve_toAffine (M.commit_isOnCurve params vals hv hlen hUS)) = _ :=
    M.commit_toWeierstrass params vals hv hlen hUS
  simpa only [M.commitAffine_eq params vals] using h1

theorem commitBlindedAffine_isOnCurve (params : G) (vals : Array S) (r : S) (hv : M.gpValid params)
    (hlen : vals.size ≤ (M.gpGens params).size) (hUS : vals.size * 64 < USize.size) :
    M.affIsOnCurve (M.commitBlindedAffine params vals r) = true := by
  rw [M.commitBlindedAffine_eq]
  exact M.jacIsOnCurve_toAffine (M.commitBlinded_isOnCurve params vals r hv hlen hUS)

theorem commitBlindedAffine_toWeierstrass (params : G) (vals : Array S) (r : S) (hv : M.gpValid params)
    (hlen : vals.size ≤ (M.gpGens params).size) (hUS : vals.size * 64 < USize.size) :
    M.affToWeierstrass (M.commitBlindedAffine params vals r)
      (M.commitBlindedAffine_isOnCurve params vals r hv hlen hUS) =
      M.commitSpecSum params vals hv hlen + FieldModel.toNat r • M.affToWeierstrass (M.gpH params) hv.2.1 := by
  have h1 : M.affToWeierstrass (M.jacToAffine (M.commitBlinded params vals r))
      (M.jacIsOnCurve_toAffine (M.commitBlinded_isOnCurve params vals r hv hlen hUS)) = _ :=
    M.commitBlinded_toWeierstrass params vals r hv hlen hUS
  simpa only [M.commitBlindedAffine_eq params vals r] using h1

private theorem scalar_lincomb_nsmul {P : (shortWeierstrass M.b).toAffine.Point}
    (hord : FieldModel.modulus S • P = 0) (a b r : S) :
    FieldModel.toNat (a + r * b) • P = FieldModel.toNat a • P + FieldModel.toNat r • FieldModel.toNat b • P := by
  rw [FieldModel.toNat_add, nsmul_mod_eq_of_order_zero hord, add_nsmul,
    FieldModel.toNat_mul, nsmul_mod_eq_of_order_zero hord, mul_nsmul']

theorem commitBlindedAffine_homomorphic (params : G) (v1 v2 vFold : Array S) (r1 r2 r : S) (hv : M.gpValid params)
    (heq : v1.size = v2.size) (hfold_sz : vFold.size = v1.size)
    (hfold_get : ∀ i (hi : i < v1.size), vFold[i]'(hfold_sz ▸ hi) = v1[i] + r * v2[i]'(heq ▸ hi))
    (hlen : v1.size ≤ (M.gpGens params).size) (hUS : v1.size * 64 < USize.size)
    (hOrderG : ∀ i (hi : i < v1.size),
      FieldModel.modulus S • M.affToWeierstrass ((M.gpGens params)[i]'(lt_of_lt_of_le hi hlen)) (hv.1 i (lt_of_lt_of_le hi hlen)) = 0)
    (hOrderH : FieldModel.modulus S • M.affToWeierstrass (M.gpH params) hv.2.1 = 0) :
    M.affToWeierstrass (M.commitBlindedAffine params vFold (r1 + r * r2))
      (M.commitBlindedAffine_isOnCurve params vFold (r1 + r * r2) hv (hfold_sz ▸ hlen) (hfold_sz ▸ hUS)) =
    M.affToWeierstrass (M.commitBlindedAffine params v1 r1) (M.commitBlindedAffine_isOnCurve params v1 r1 hv hlen hUS) +
    FieldModel.toNat r • M.affToWeierstrass (M.commitBlindedAffine params v2 r2)
      (M.commitBlindedAffine_isOnCurve params v2 r2 hv (heq ▸ hlen) (heq ▸ hUS)) := by
  rw [M.commitBlindedAffine_toWeierstrass params vFold _ hv (hfold_sz ▸ hlen) (hfold_sz ▸ hUS),
    M.commitBlindedAffine_toWeierstrass params v1 _ hv hlen hUS,
    M.commitBlindedAffine_toWeierstrass params v2 _ hv (heq ▸ hlen) (heq ▸ hUS), smul_add, Finset.smul_sum]
  have hsum_fold : M.commitSpecSum params vFold hv (hfold_sz ▸ hlen) =
      ∑ i : Fin v1.size, (FieldModel.toNat v1[i.val] •
        M.affToWeierstrass ((M.gpGens params)[i.val]'(lt_of_lt_of_le i.isLt hlen)) (hv.1 i.val (lt_of_lt_of_le i.isLt hlen)) +
        FieldModel.toNat r • FieldModel.toNat (v2[i.val]'(heq ▸ i.isLt)) •
        M.affToWeierstrass ((M.gpGens params)[i.val]'(lt_of_lt_of_le i.isLt hlen)) (hv.1 i.val (lt_of_lt_of_le i.isLt hlen))) := by
    refine Fintype.sum_equiv (finCongr hfold_sz) _ _ fun i => ?_
    have hi1 : i.val < v1.size := hfold_sz ▸ i.isLt
    simp only [finCongr_apply, Fin.val_cast]
    rw [hfold_get i.val hi1, M.scalar_lincomb_nsmul (hOrderG i.val hi1)]
  have hsum_v2 : (∑ i : Fin v2.size, FieldModel.toNat r • FieldModel.toNat v2[i.val] •
      M.affToWeierstrass ((M.gpGens params)[i.val]'(lt_of_lt_of_le i.isLt (heq ▸ hlen))) (hv.1 i.val (lt_of_lt_of_le i.isLt (heq ▸ hlen)))) =
      ∑ i : Fin v1.size, FieldModel.toNat r • FieldModel.toNat (v2[i.val]'(heq ▸ i.isLt)) •
        M.affToWeierstrass ((M.gpGens params)[i.val]'(lt_of_lt_of_le i.isLt hlen)) (hv.1 i.val (lt_of_lt_of_le i.isLt hlen)) :=
    Fintype.sum_equiv (finCongr heq.symm) _ _ fun _ => rfl
  rw [hsum_fold, Finset.sum_add_distrib, hsum_v2, M.scalar_lincomb_nsmul hOrderH]; abel

theorem commitBlindedAffine_homomorphic_affine (params : G) (v1 v2 vFold : Array S) (r1 r2 r : S) (hv : M.gpValid params)
    (heq : v1.size = v2.size) (hfold_sz : vFold.size = v1.size)
    (hfold_get : ∀ i (hi : i < v1.size), vFold[i]'(hfold_sz ▸ hi) = v1[i] + r * v2[i]'(heq ▸ hi))
    (hlen : v1.size ≤ (M.gpGens params).size) (hUS : v1.size * 64 < USize.size)
    (hOrderG : ∀ i (hi : i < v1.size),
      FieldModel.modulus S • M.affToWeierstrass ((M.gpGens params)[i]'(lt_of_lt_of_le hi hlen)) (hv.1 i (lt_of_lt_of_le hi hlen)) = 0)
    (hOrderH : FieldModel.modulus S • M.affToWeierstrass (M.gpH params) hv.2.1 = 0) :
    M.commitBlindedAffine params vFold (r1 + r * r2) =
      M.jacToAffine (M.jacAdd (M.affToJacobian (M.commitBlindedAffine params v1 r1))
        (M.affScalarMul (M.commitBlindedAffine params v2 r2) r)) := by
  have hc1 := M.commitBlindedAffine_isOnCurve params v1 r1 hv hlen hUS
  have hc2 := M.commitBlindedAffine_isOnCurve params v2 r2 hv (heq ▸ hlen) (heq ▸ hUS)
  have hcf := M.commitBlindedAffine_isOnCurve params vFold (r1 + r * r2) hv (hfold_sz ▸ hlen) (hfold_sz ▸ hUS)
  have hrhs_on := M.jacIsOnCurve_add (M.jacIsOnCurve_ofAffine hc1) (M.affIsOnCurve_scalarMul hc2 r)
  apply M.affToWeierstrass_injective hcf (M.jacIsOnCurve_toAffine hrhs_on)
  change M.affToWeierstrass _ hcf = M.jacToWeierstrass _ hrhs_on
  rw [M.jacToWeierstrass_add (M.jacIsOnCurve_ofAffine hc1) (M.affIsOnCurve_scalarMul hc2 r),
    M.jacToWeierstrass_ofAffine _ hc1, M.affToWeierstrass_scalarMul hc2]
  exact M.commitBlindedAffine_homomorphic params v1 v2 vFold r1 r2 r hv heq hfold_sz hfold_get hlen hUS hOrderG hOrderH

theorem commitChecked_eq (params : G) (vals : Array S)
    (hv : M.gpValid params) (hlen : vals.size ≤ (M.gpGens params).size) :
    M.commitChecked params vals = .ok (M.commit params vals) := by
  rw [M.commitChecked_eq_branch params vals hlen, M.commit_eq]
  by_cases hp : (M.gpPackedBases params).size = (M.gpGens params).size * 64
  · rw [beq_iff_eq.mpr hp]; simp only [↓reduceIte, hv.2.2 hp]; exact M.msmPrepackedChecked_eq _ vals hlen
  · rw [beq_eq_false_iff_ne.mpr hp]; simp only [Bool.false_eq_true, ↓reduceIte]; exact M.msmChecked_ok _ vals hlen

theorem commitBlindedChecked_eq (params : G) (vals : Array S) (r : S)
    (hv : M.gpValid params) (hlen : vals.size ≤ (M.gpGens params).size) :
    M.commitBlindedChecked params vals r = .ok (M.commitBlinded params vals r) := by
  rw [M.commitBlindedChecked_def, M.commitChecked_eq params vals hv hlen, M.commitBlinded_eq]; rfl

theorem commitAffineChecked_eq (params : G) (vals : Array S)
    (hv : M.gpValid params) (hlen : vals.size ≤ (M.gpGens params).size) :
    M.commitAffineChecked params vals = .ok (M.commitAffine params vals) := by
  rw [M.commitAffineChecked_def, M.commitChecked_eq params vals hv hlen, M.commitAffine_eq]; rfl

theorem commitBlindedAffineChecked_eq (params : G) (vals : Array S) (r : S)
    (hv : M.gpValid params) (hlen : vals.size ≤ (M.gpGens params).size) :
    M.commitBlindedAffineChecked params vals r = .ok (M.commitBlindedAffine params vals r) := by
  rw [M.commitBlindedAffineChecked_def, M.commitBlindedChecked_eq params vals r hv hlen, M.commitBlindedAffine_eq]; rfl

end FlatMSMModel

end FlatMSMModelSection

/-! ## Section 5: `Lurk.Pallas` — `FlatXYZZ`, Pippenger MSM, and Pedersen commitments -/

namespace Pallas

open Lurk.MSM

namespace FlatXYZZ

/-- Construct a `Pallas.FlatXYZZ` from four canonical `PallasFp` coordinates `(X, Y, ZZ, ZZZ)`. -/
def ofFp (X Y ZZ ZZZ : PallasFp) : FlatXYZZ :=
  ⟨X.val.l0, X.val.l1, X.val.l2, X.val.l3, Y.val.l0, Y.val.l1, Y.val.l2, Y.val.l3,
   ZZ.val.l0, ZZ.val.l1, ZZ.val.l2, ZZ.val.l3, ZZZ.val.l0, ZZZ.val.l1, ZZZ.val.l2, ZZZ.val.l3⟩

abbrev ofQuad (t : PallasFp × PallasFp × PallasFp × PallasFp) : FlatXYZZ := ofFp t.1 t.2.1 t.2.2.1 t.2.2.2

private theorem limbs4_eta (v : Limbs4) : (⟨v.l0, v.l1, v.l2, v.l3⟩ : Limbs4) = v := by cases v; rfl
private theorem pallasFp_or_zero_iff (a : PallasFp) :
    ((a.val.l0 ||| a.val.l1 ||| a.val.l2 ||| a.val.l3) == 0) = true ↔ a = 0 := PallasFp.limbs4IsZero_val_iff a

/-- Valid `Pallas.FlatXYZZ` invariant: canonical `PallasFp` limbs `(X, Y, ZZ, ZZZ)` satisfying
`ZZ = Z²`, `ZZZ = Z³`, and on-curve `(X / ZZ, Y / ZZZ)`. -/
def Valid (p : FlatXYZZ) : Prop :=
  ∃ X Y ZZ ZZZ : PallasFp, p = ofFp X Y ZZ ZZZ ∧ xyzzValid Pallas.b X Y ZZ ZZZ

theorem inf_eq_ofFp : FlatXYZZ.inf = ofFp 0 0 0 0 := rfl

theorem isInf_ofFp_iff (X Y ZZ ZZZ : PallasFp) : (ofFp X Y ZZ ZZZ).isInf = true ↔ ZZ = 0 := by
  have h : (ofFp X Y ZZ ZZZ).isInf = limbs4IsZero ZZ.val := by cases ZZ with | mk v _ => cases v; rfl
  rw [h, PallasFp.limbs4IsZero_val_iff]

private theorem fAdd_val (a b : PallasFp) : fAdd a.val b.val = (a + b).val := rfl
private theorem fSub_val (a b : PallasFp) : fSub a.val b.val = (a - b).val := rfl
private theorem fMul_val (a b : PallasFp) : fMul a.val b.val = (a * b).val := rfl
private theorem fDbl_val (a : PallasFp) : fDbl a.val = (a + a).val := rfl
private theorem fSqr_val (a : PallasFp) : fSqr a.val = (a * a).val := congrArg PallasFp.val (PallasFp.sqr_eq_mul a)
private theorem fIsZero_val_iff (a : PallasFp) : fIsZero a.val = true ↔ a = 0 := PallasFp.limbs4IsZero_val_iff a

theorem double_ofFp (X Y ZZ ZZZ : PallasFp) : (ofFp X Y ZZ ZZZ).double = ofQuad (xyzzDouble X Y ZZ ZZZ) := by
  unfold FlatXYZZ.double xyzzDouble; dsimp only [ofFp]
  have hcond_iff : ((ZZ.val.l0 ||| ZZ.val.l1 ||| ZZ.val.l2 ||| ZZ.val.l3) == 0 ||
      (Y.val.l0 ||| Y.val.l1 ||| Y.val.l2 ||| Y.val.l3) == 0) = true ↔ ZZ = 0 ∨ Y = 0 :=
    (Bool.or_eq_true _ _).to_iff.trans (or_congr (pallasFp_or_zero_iff ZZ) (pallasFp_or_zero_iff Y))
  by_cases hcond : ZZ = 0 ∨ Y = 0
  · simp only [hcond_iff.mpr hcond, hcond, ↓reduceIte, ofQuad, inf_eq_ofFp]
  · simp only [Bool.eq_false_iff.mpr (fun h => hcond (hcond_iff.mp h)), hcond, Bool.false_eq_true, ↓reduceIte]
    sym_lift_lets; simp only [ofFp, limbs4_eta, fAdd_val, fSub_val, fMul_val, fDbl_val, fSqr_val]

private theorem xyzz_body_eq (u1 s1 zz zzz p r : PallasFp) :
    (let pp := fSqr p.val; let ppp := fMul p.val pp; let qL := fMul u1.val pp
     let x3 := fSub (fSub (fSqr r.val) ppp) (fDbl qL)
     let y3 := fSub (fMul r.val (fSub qL x3)) (fMul s1.val ppp)
     let zz3 := fMul zz.val pp; let zzz3 := fMul zzz.val ppp
     (⟨x3.l0, x3.l1, x3.l2, x3.l3, y3.l0, y3.l1, y3.l2, y3.l3,
       zz3.l0, zz3.l1, zz3.l2, zz3.l3, zzz3.l0, zzz3.l1, zzz3.l2, zzz3.l3⟩ : FlatXYZZ)) =
    (let pp := p * p; let ppp := p * pp; let qL := u1 * pp
     let x3 := r * r - ppp - (qL + qL)
     let y3 := r * (qL - x3) - s1 * ppp
     let zz3 := zz * pp; let zzz3 := zzz * ppp
     ofFp x3 y3 zz3 zzz3) := by
  set pp := p * p; set ppp := p * pp; set qL := u1 * pp; set x3 := r * r - ppp - (qL + qL)
  set y3 := r * (qL - x3) - s1 * ppp; set zz3 := zz * pp; set zzz3 := zzz * ppp
  have hpp : fSqr p.val = pp.val := fSqr_val p; have hr2 : fSqr r.val = (r * r).val := fSqr_val r
  have hppp : fMul p.val pp.val = ppp.val := fMul_val p pp; have hq : fMul u1.val pp.val = qL.val := fMul_val u1 pp
  have hx3 : fSub (fSub (r * r).val ppp.val) (fDbl qL.val) = x3.val := by rw [fSub_val, fDbl_val, fSub_val]
  have hy3 : fSub (fMul r.val (fSub qL.val x3.val)) (fMul s1.val ppp.val) = y3.val := by rw [fSub_val, fMul_val, fMul_val, fSub_val]
  have hzz3 : fMul zz.val pp.val = zz3.val := fMul_val zz pp; have hzzz3 : fMul zzz.val ppp.val = zzz3.val := fMul_val zzz ppp
  simp only [hpp, hr2, hppp, hq, hx3, hy3, hzz3, hzzz3]; rfl

theorem addMixed_ofFp (X Y ZZ ZZZ qx qy : PallasFp) (isNeg : Bool) :
    (ofFp X Y ZZ ZZZ).addMixed qx.val.l0 qx.val.l1 qx.val.l2 qx.val.l3
      qy.val.l0 qy.val.l1 qy.val.l2 qy.val.l3 isNeg = ofQuad (xyzzAddMixed X Y ZZ ZZZ qx qy isNeg) := by
  unfold FlatXYZZ.addMixed xyzzAddMixed; dsimp only [ofFp, ofQuad]
  have hqy'_val : (if isNeg then Limbs4.negMod Pasta.pLimbs qy.val else qy.val) = (if isNeg then -qy else qy).val := by
    cases isNeg <;> rfl
  by_cases hZZ0 : ZZ = 0
  · rw [(pallasFp_or_zero_iff ZZ).mpr hZZ0]; simp only [hZZ0, ↓reduceIte, limbs4_eta, hqy'_val]; rfl
  · rw [Bool.eq_false_iff.mpr (fun h => hZZ0 ((pallasFp_or_zero_iff ZZ).mp h))]
    simp only [hZZ0, Bool.false_eq_true, ↓reduceIte, limbs4_eta, hqy'_val]
    set qy' : PallasFp := if isNeg then -qy else qy; set pF : PallasFp := qx * ZZ - X; set rF : PallasFp := qy' * ZZZ - Y
    have hpL : fSub (fMul qx.val ZZ.val) X.val = pF.val := rfl; have hrL : fSub (fMul qy'.val ZZZ.val) Y.val = rF.val := rfl
    by_cases hp0 : pF = 0
    · rw [hpL, hrL, (fIsZero_val_iff pF).mpr hp0]; simp only [hp0, ↓reduceIte]
      by_cases hr0 : rF = 0
      · rw [(fIsZero_val_iff rF).mpr hr0]; simp only [hr0, ↓reduceIte]; exact double_ofFp X Y ZZ ZZZ
      · rw [Bool.eq_false_iff.mpr (fun h => hr0 ((fIsZero_val_iff rF).mp h))]; simp only [hr0, Bool.false_eq_true, ↓reduceIte]; rfl
    · rw [hpL, hrL, Bool.eq_false_iff.mpr (fun h => hp0 ((fIsZero_val_iff pF).mp h))]
      simp only [hp0, Bool.false_eq_true, ↓reduceIte]; exact xyzz_body_eq X Y ZZ ZZZ pF rF

theorem add_ofFp (X1 Y1 ZZ1 ZZZ1 X2 Y2 ZZ2 ZZZ2 : PallasFp) :
    (ofFp X1 Y1 ZZ1 ZZZ1).add (ofFp X2 Y2 ZZ2 ZZZ2) = ofQuad (xyzzAdd X1 Y1 ZZ1 ZZZ1 X2 Y2 ZZ2 ZZZ2) := by
  unfold FlatXYZZ.add xyzzAdd
  by_cases hZZ2_0 : ZZ2 = 0
  · rw [(isInf_ofFp_iff X2 Y2 ZZ2 ZZZ2).mpr hZZ2_0]; simp only [hZZ2_0, ↓reduceIte, ofQuad]
  · rw [Bool.eq_false_iff.mpr (fun h => hZZ2_0 ((isInf_ofFp_iff X2 Y2 ZZ2 ZZZ2).mp h))]
    simp only [hZZ2_0, Bool.false_eq_true, ↓reduceIte, ofFp, ofQuad]
    by_cases hZZ1_0 : ZZ1 = 0
    · simp only [pallasFp_or_zero_iff, hZZ1_0, ↓reduceIte]
    · simp only [pallasFp_or_zero_iff, hZZ1_0, ↓reduceIte, limbs4_eta]
      set u1F : PallasFp := X1 * ZZ2; set s1F : PallasFp := Y1 * ZZZ2
      set pF : PallasFp := X2 * ZZ1 - u1F; set rF : PallasFp := Y2 * ZZZ1 - s1F
      have hu1 : fMul X1.val ZZ2.val = u1F.val := rfl; have hs1 : fMul Y1.val ZZZ2.val = s1F.val := rfl
      have hpL : fSub (fMul X2.val ZZ1.val) u1F.val = pF.val := rfl; have hrL : fSub (fMul Y2.val ZZZ1.val) s1F.val = rF.val := rfl
      by_cases hp0 : pF = 0
      · rw [hu1, hs1, hpL, hrL, (fIsZero_val_iff pF).mpr hp0]; simp only [hp0, ↓reduceIte]
        by_cases hr0 : rF = 0
        · rw [(fIsZero_val_iff rF).mpr hr0]; simp only [hr0, ↓reduceIte]; exact double_ofFp X1 Y1 ZZ1 ZZZ1
        · rw [Bool.eq_false_iff.mpr (fun h => hr0 ((fIsZero_val_iff rF).mp h))]; simp only [hr0, Bool.false_eq_true, ↓reduceIte]; rfl
      · rw [hu1, hs1, hpL, hrL, Bool.eq_false_iff.mpr (fun h => hp0 ((fIsZero_val_iff pF).mp h))]
        simp only [hp0, Bool.false_eq_true, ↓reduceIte]
        have hzz : fMul ZZ1.val ZZ2.val = (ZZ1 * ZZ2).val := rfl; have hzzz : fMul ZZZ1.val ZZZ2.val = (ZZZ1 * ZZZ2).val := rfl
        rw [hzz, hzzz]; exact xyzz_body_eq u1F s1F (ZZ1 * ZZ2) (ZZZ1 * ZZZ2) pF rF

/-- Under canonical limbs `ofFp X Y ZZ ZZZ`, all three `Limbs4.lt ... Pasta.pLimbs` guards in
`FlatXYZZ.toJacobian` hold (proving the AUD-37 fallback branch is unreachable). -/
theorem toJacobian_ofFp (X Y ZZ ZZZ : PallasFp) :
    (ofFp X Y ZZ ZZZ).toJacobian = let r := xyzzToJac X Y ZZ ZZZ; Jacobian.mkFp r.1 r.2.1 r.2.2 := by
  unfold FlatXYZZ.toJacobian xyzzToJac
  by_cases hZZ0 : ZZ = 0
  · rw [(isInf_ofFp_iff X Y ZZ ZZZ).mpr hZZ0]; simp only [hZZ0, ↓reduceIte]; rfl
  · rw [Bool.eq_false_iff.mpr (fun h => hZZ0 ((isInf_ofFp_iff X Y ZZ ZZZ).mp h))]
    have hlt : ∀ a : PallasFp, Limbs4.lt a.val Pasta.pLimbs = true := fun a =>
      (Limbs4.lt_iff _ _).mpr (Pasta.pLimbs_toNat.symm ▸ a.isLt)
    simp only [Bool.false_eq_true, hZZ0, ↓reduceIte, ofFp, limbs4_eta, fSqr_val, fMul_val, hlt, ↓reduceDIte]

end FlatXYZZ

/-- Proof-side `FlatXYZZModel` instance for `Lurk.Pallas`. -/
def xyzzModel : FlatXYZZModel PallasFp VestaFp Affine Jacobian FlatXYZZ where
  toFlatCurveModel := Pallas.curveModel
  xyzzOfFp := FlatXYZZ.ofFp; xyzzInf := FlatXYZZ.inf; xyzzInf_eq := FlatXYZZ.inf_eq_ofFp
  xyzzIsInf := FlatXYZZ.isInf; xyzzIsInf_ofFp_iff := FlatXYZZ.isInf_ofFp_iff
  xyzzDouble := FlatXYZZ.double; xyzzDouble_ofFp := FlatXYZZ.double_ofFp
  xyzzAddMixedRaw := FlatXYZZ.addMixed; xyzzAddMixed_ofFp := FlatXYZZ.addMixed_ofFp
  xyzzAdd := FlatXYZZ.add; xyzzAdd_ofFp := FlatXYZZ.add_ofFp
  xyzzToJacobian := FlatXYZZ.toJacobian; xyzzToJacobian_ofFp := FlatXYZZ.toJacobian_ofFp
  xyzzToJacobian_of_isInf := fun p h => by simp [FlatXYZZ.toJacobian, h]; rfl

/-- Proof-side `FlatMSMModel` instance for `Lurk.Pallas`. -/
def msmModel : FlatMSMModel PallasFp VestaFp Affine Jacobian FlatXYZZ GeneratorParams where
  toFlatXYZZModel := Pallas.xyzzModel; s_modulus_lt := by decide
  packChunk := Pallas.packChunk; packChunk_eq _ _ _ _ := rfl
  packChunksPar := fun b s n nc => Pallas.packChunksPar b s n nc; packChunksPar_eq _ _ _ _ := rfl
  packBases := Pallas.packBases; packBases_eq _ := rfl
  packScalarsChunk := Pallas.packScalarsChunk; packScalarsChunk_eq _ _ _ := rfl
  packScalarsPar := fun s n nc => Pallas.packScalarsPar s n nc; packScalarsPar_eq _ _ _ := rfl
  accumChunk := Pallas.accumChunkPallas
  accumChunk_eq := fun b ch c w li bo sp hs m ha fu => by
    unfold Pallas.accumChunkPallas accumBytesLoop
    by_cases hBound : ch.len * 64 ≤ ch.baseBytes.size ∧ ch.len * 32 ≤ ch.scalarBytes.size ∧ ch.len * 64 < USize.size
    · rw [dite_eq_left hBound, dite_eq_left (by simpa only [Nat.zero_add] using hBound)]
      exact congrArg (fun f => Id.run (forIn' (m := Id) [:ch.len] b f))
        (funext fun i => funext fun hi => funext fun bkts => by simp only [ugetU64LE_ofNat_zero_add, ugetU64LE_ofNat_zero_add_off]; rfl)
    · rw [dite_eq_right hBound, dite_eq_right (by simpa only [Nat.zero_add] using hBound)]
  accumPrepackedChunk := Pallas.accumPrepackedChunkPallas; accumPrepackedChunk_eq _ _ _ _ _ _ _ _ _ _ _ _ := rfl
  msmWindowChunks := Pallas.msmWindowChunks; msmWindowChunks_eq _ _ _ := rfl
  msmWindowPrepacked := Pallas.msmWindowPrepacked; msmWindowPrepacked_eq _ _ _ _ := rfl
  combineWindows := Pallas.combineWindows; combineWindows_eq _ _ := rfl
  msmNaive := Pallas.msmNaive; msmNaive_eq _ _ := rfl
  msmSeqWithWindow := Pallas.msmSeqWithWindow; msmSeqWithWindow_eq _ _ _ := rfl
  msmWithWindowSplits := Pallas.msmWithWindowSplits; msmWithWindowSplits_eq _ _ _ _ := rfl
  msmWithWindow := Pallas.msmWithWindow; msmWithWindow_eq _ _ _ := rfl
  msm := Pallas.msm; msm_eq _ _ := rfl
  msmPrepacked := Pallas.msmPrepacked; msmPrepacked_eq _ _ := rfl
  msmSeqWithWindowChecked := Pallas.msmSeqWithWindowChecked; msmSeqWithWindowChecked_ok _ _ _ hle := by unfold Pallas.msmSeqWithWindowChecked; simp [Nat.not_lt.mpr hle]; rfl
  msmWithWindowChecked := Pallas.msmWithWindowChecked; msmWithWindowChecked_ok _ _ _ hle := by unfold Pallas.msmWithWindowChecked; simp [Nat.not_lt.mpr hle]; rfl
  msmChecked := Pallas.msmChecked; msmChecked_ok _ _ hle := by unfold Pallas.msmChecked; simp [Nat.not_lt.mpr hle]; rfl
  msmPrepackedChecked := Pallas.msmPrepackedChecked; msmPrepackedChecked_ok _ _ hmod0 hle := by unfold Pallas.msmPrepackedChecked; simp [hmod0, Nat.not_lt.mpr hle]; rfl
  gpGens := GeneratorParams.gens; gpH := GeneratorParams.h; gpPackedBases := GeneratorParams.packedBases
  commit := Pallas.commit; commit_eq _ _ := rfl
  commitBlinded := Pallas.commitBlinded; commitBlinded_eq _ _ _ := rfl
  commitAffine := Pallas.commitAffine; commitAffine_eq _ _ := rfl
  commitBlindedAffine := Pallas.commitBlindedAffine; commitBlindedAffine_eq _ _ _ := rfl
  commitChecked := Pallas.commitChecked; commitChecked_eq_branch _ _ hle := by unfold Pallas.commitChecked; simp [Nat.not_lt.mpr hle]
  commitBlindedChecked := Pallas.commitBlindedChecked; commitBlindedChecked_def params vals _ := by unfold Pallas.commitBlindedChecked; cases Pallas.commitChecked params vals <;> rfl
  commitAffineChecked := Pallas.commitAffineChecked; commitAffineChecked_def params vals := by unfold Pallas.commitAffineChecked; cases Pallas.commitChecked params vals <;> rfl
  commitBlindedAffineChecked := Pallas.commitBlindedAffineChecked; commitBlindedAffineChecked_def params vals r := by unfold Pallas.commitBlindedAffineChecked; cases Pallas.commitBlindedChecked params vals r <;> rfl

namespace FlatXYZZ
theorem valid_inf : FlatXYZZ.inf.Valid := Pallas.xyzzModel.valid_inf
theorem isOnCurve_toJacobian {p : FlatXYZZ} (hp : p.Valid) : p.toJacobian.isOnCurve = true := Pallas.xyzzModel.isOnCurve_toJacobian hp
/-- Map a valid `Pallas.FlatXYZZ` point to Mathlib's `(shortWeierstrass Pallas.b).toAffine.Point`. -/
def toWeierstrass (p : FlatXYZZ) (hp : p.Valid) : (shortWeierstrass Pallas.b).toAffine.Point := p.toJacobian.toWeierstrass (isOnCurve_toJacobian hp)
@[simp] theorem toWeierstrass_toJacobian (p : FlatXYZZ) (hp : p.Valid) : p.toJacobian.toWeierstrass (isOnCurve_toJacobian hp) = p.toWeierstrass hp := rfl
@[simp] theorem toWeierstrass_inf : FlatXYZZ.inf.toWeierstrass valid_inf = 0 := Pallas.xyzzModel.toWeierstrass_inf
theorem toWeierstrass_eq_zero_of_isInf {p : FlatXYZZ} (hp : p.Valid) (hinf : p.isInf = true) : p.toWeierstrass hp = 0 := Pallas.xyzzModel.toWeierstrass_eq_zero_of_isInf hp hinf
theorem valid_double {p : FlatXYZZ} (hp : p.Valid) : p.double.Valid := Pallas.xyzzModel.valid_double hp
theorem toWeierstrass_double {p : FlatXYZZ} (hp : p.Valid) : p.double.toWeierstrass (valid_double hp) = p.toWeierstrass hp + p.toWeierstrass hp := Pallas.xyzzModel.toWeierstrass_double hp
theorem valid_addMixed {p : FlatXYZZ} (hp : p.Valid) {q : Affine} (hq : q.isOnCurve = true) (hqf : q.isInf = false) (isNeg : Bool) : (p.addMixed q.x.val.l0 q.x.val.l1 q.x.val.l2 q.x.val.l3 q.y.val.l0 q.y.val.l1 q.y.val.l2 q.y.val.l3 isNeg).Valid := Pallas.xyzzModel.valid_addMixed hp hq hqf isNeg
theorem toWeierstrass_addMixed {p : FlatXYZZ} (hp : p.Valid) {q : Affine} (hq : q.isOnCurve = true) (hqf : q.isInf = false) (isNeg : Bool) : (p.addMixed q.x.val.l0 q.x.val.l1 q.x.val.l2 q.x.val.l3 q.y.val.l0 q.y.val.l1 q.y.val.l2 q.y.val.l3 isNeg).toWeierstrass (valid_addMixed hp hq hqf isNeg) = p.toWeierstrass hp + (if isNeg then -(q.toWeierstrass hq) else q.toWeierstrass hq) := Pallas.xyzzModel.toWeierstrass_addMixed hp hq hqf isNeg
theorem valid_add {p q : FlatXYZZ} (hp : p.Valid) (hq : q.Valid) : (p.add q).Valid := Pallas.xyzzModel.valid_add hp hq
theorem toWeierstrass_add {p q : FlatXYZZ} (hp : p.Valid) (hq : q.Valid) : (p.add q).toWeierstrass (valid_add hp hq) = p.toWeierstrass hp + q.toWeierstrass hq := Pallas.xyzzModel.toWeierstrass_add hp hq
end FlatXYZZ

def msmSpecSum (bases : Array Affine) (scalars : Array VestaFp)
    (hb_on : ∀ i (hi : i < bases.size), bases[i].isOnCurve = true) :
    (shortWeierstrass Pallas.b).toAffine.Point :=
  ∑ i : Fin (min bases.size scalars.size),
    (scalars[i.val]'(lt_of_lt_of_le i.isLt (Nat.min_le_right _ _))).toNat •
      (bases[i.val]'(lt_of_lt_of_le i.isLt (Nat.min_le_left _ _))).toWeierstrass
        (hb_on i.val (lt_of_lt_of_le i.isLt (Nat.min_le_left _ _)))

theorem msmNaive_spec (bases : Array Affine) (scalars : Array VestaFp) (hb_on : ∀ i (hi : i < bases.size), bases[i].isOnCurve = true) : ∃ (hon : (msmNaive bases scalars).isOnCurve = true), (msmNaive bases scalars).toWeierstrass hon = msmSpecSum bases scalars hb_on := Pallas.msmModel.msmNaive_spec bases scalars hb_on
theorem msmNaive_isOnCurve (bases : Array Affine) (scalars : Array VestaFp) (hb_on : ∀ i (hi : i < bases.size), bases[i].isOnCurve = true) : (msmNaive bases scalars).isOnCurve = true := Pallas.msmModel.msmNaive_isOnCurve bases scalars hb_on
theorem msmNaive_toWeierstrass (bases : Array Affine) (scalars : Array VestaFp) (hb_on : ∀ i (hi : i < bases.size), bases[i].isOnCurve = true) : (msmNaive bases scalars).toWeierstrass (msmNaive_isOnCurve bases scalars hb_on) = msmSpecSum bases scalars hb_on := Pallas.msmModel.msmNaive_toWeierstrass bases scalars hb_on
theorem msmSeqWithWindow_spec (c : Nat) (bases : Array Affine) (scalars : Array VestaFp) (hUS : min bases.size scalars.size * 64 < USize.size) (hb_on : ∀ i (hi : i < bases.size), bases[i].isOnCurve = true) : ∃ (hon : (msmSeqWithWindow c bases scalars).isOnCurve = true), (msmSeqWithWindow c bases scalars).toWeierstrass hon = msmSpecSum bases scalars hb_on := Pallas.msmModel.msmSeqWithWindow_spec c bases scalars hUS hb_on
theorem msmSeqWithWindow_isOnCurve (c : Nat) (bases : Array Affine) (scalars : Array VestaFp) (hUS : min bases.size scalars.size * 64 < USize.size) (hb_on : ∀ i (hi : i < bases.size), bases[i].isOnCurve = true) : (msmSeqWithWindow c bases scalars).isOnCurve = true := Pallas.msmModel.msmSeqWithWindow_isOnCurve c bases scalars hUS hb_on
theorem msmSeqWithWindow_toWeierstrass (c : Nat) (bases : Array Affine) (scalars : Array VestaFp) (hUS : min bases.size scalars.size * 64 < USize.size) (hb_on : ∀ i (hi : i < bases.size), bases[i].isOnCurve = true) : (msmSeqWithWindow c bases scalars).toWeierstrass (msmSeqWithWindow_isOnCurve c bases scalars hUS hb_on) = msmSpecSum bases scalars hb_on := Pallas.msmModel.msmSeqWithWindow_toWeierstrass c bases scalars hUS hb_on
theorem msmWithWindowSplits_spec (c splits : Nat) (bases : Array Affine) (scalars : Array VestaFp) (hUS : min bases.size scalars.size * 64 < USize.size) (hb_on : ∀ i (hi : i < bases.size), bases[i].isOnCurve = true) : ∃ (hon : (msmWithWindowSplits c splits bases scalars).isOnCurve = true), (msmWithWindowSplits c splits bases scalars).toWeierstrass hon = msmSpecSum bases scalars hb_on := Pallas.msmModel.msmWithWindowSplits_spec c splits bases scalars hUS hb_on
theorem msmWithWindowSplits_isOnCurve (c splits : Nat) (bases : Array Affine) (scalars : Array VestaFp) (hUS : min bases.size scalars.size * 64 < USize.size) (hb_on : ∀ i (hi : i < bases.size), bases[i].isOnCurve = true) : (msmWithWindowSplits c splits bases scalars).isOnCurve = true := Pallas.msmModel.msmWithWindowSplits_isOnCurve c splits bases scalars hUS hb_on
theorem msmWithWindowSplits_toWeierstrass (c splits : Nat) (bases : Array Affine) (scalars : Array VestaFp) (hUS : min bases.size scalars.size * 64 < USize.size) (hb_on : ∀ i (hi : i < bases.size), bases[i].isOnCurve = true) : (msmWithWindowSplits c splits bases scalars).toWeierstrass (msmWithWindowSplits_isOnCurve c splits bases scalars hUS hb_on) = msmSpecSum bases scalars hb_on := Pallas.msmModel.msmWithWindowSplits_toWeierstrass c splits bases scalars hUS hb_on
theorem msmWithWindow_isOnCurve (c : Nat) (bases : Array Affine) (scalars : Array VestaFp) (hUS : min bases.size scalars.size * 64 < USize.size) (hb_on : ∀ i (hi : i < bases.size), bases[i].isOnCurve = true) : (msmWithWindow c bases scalars).isOnCurve = true := Pallas.msmModel.msmWithWindow_isOnCurve c bases scalars hUS hb_on
theorem msmWithWindow_toWeierstrass (c : Nat) (bases : Array Affine) (scalars : Array VestaFp) (hUS : min bases.size scalars.size * 64 < USize.size) (hb_on : ∀ i (hi : i < bases.size), bases[i].isOnCurve = true) : (msmWithWindow c bases scalars).toWeierstrass (msmWithWindow_isOnCurve c bases scalars hUS hb_on) = msmSpecSum bases scalars hb_on := Pallas.msmModel.msmWithWindow_toWeierstrass c bases scalars hUS hb_on
theorem msm_isOnCurve (bases : Array Affine) (scalars : Array VestaFp) (hUS : min bases.size scalars.size * 64 < USize.size) (hb_on : ∀ i (hi : i < bases.size), bases[i].isOnCurve = true) : (msm bases scalars).isOnCurve = true := Pallas.msmModel.msm_isOnCurve bases scalars hUS hb_on
theorem msm_toWeierstrass (bases : Array Affine) (scalars : Array VestaFp) (hUS : min bases.size scalars.size * 64 < USize.size) (hb_on : ∀ i (hi : i < bases.size), bases[i].isOnCurve = true) : (msm bases scalars).toWeierstrass (msm_isOnCurve bases scalars hUS hb_on) = msmSpecSum bases scalars hb_on := Pallas.msmModel.msm_toWeierstrass bases scalars hUS hb_on
theorem msm_toAffine_eq_msmNaive (bases : Array Affine) (scalars : Array VestaFp) (hUS : min bases.size scalars.size * 64 < USize.size) (hb_on : ∀ i (hi : i < bases.size), bases[i].isOnCurve = true) : (msm bases scalars).toAffine = (msmNaive bases scalars).toAffine := Pallas.msmModel.msm_toAffine_eq_msmNaive bases scalars hUS hb_on
theorem msm_eq_msmNaive (bases : Array Affine) (scalars : Array VestaFp) (hUS : min bases.size scalars.size * 64 < USize.size) (hb_on : ∀ i (hi : i < bases.size), bases[i].isOnCurve = true) : (msm bases scalars).eq (msmNaive bases scalars) = true := Pallas.msmModel.msm_eq_msmNaive bases scalars hUS hb_on
theorem msmPrepacked_isOnCurve (bases : Array Affine) (scalars : Array VestaFp) (hUS : min bases.size scalars.size * 64 < USize.size) (hb_on : ∀ i (hi : i < bases.size), bases[i].isOnCurve = true) : (msmPrepacked (packBases bases) scalars).isOnCurve = true := Pallas.msmModel.msmPrepacked_isOnCurve bases scalars hUS hb_on
theorem msmPrepacked_toWeierstrass (bases : Array Affine) (scalars : Array VestaFp) (hUS : min bases.size scalars.size * 64 < USize.size) (hb_on : ∀ i (hi : i < bases.size), bases[i].isOnCurve = true) : (msmPrepacked (packBases bases) scalars).toWeierstrass (msmPrepacked_isOnCurve bases scalars hUS hb_on) = msmSpecSum bases scalars hb_on := Pallas.msmModel.msmPrepacked_toWeierstrass bases scalars hUS hb_on
theorem msmPrepacked_toAffine_eq_msm (bases : Array Affine) (scalars : Array VestaFp) (hUS : min bases.size scalars.size * 64 < USize.size) (hb_on : ∀ i (hi : i < bases.size), bases[i].isOnCurve = true) : (msmPrepacked (packBases bases) scalars).toAffine = (msm bases scalars).toAffine := Pallas.msmModel.msmPrepacked_toAffine_eq_msm bases scalars hUS hb_on
theorem msmPrepacked_eq_msm (bases : Array Affine) (scalars : Array VestaFp) (hUS : min bases.size scalars.size * 64 < USize.size) (hb_on : ∀ i (hi : i < bases.size), bases[i].isOnCurve = true) : (msmPrepacked (packBases bases) scalars).eq (msm bases scalars) = true := Pallas.msmModel.msmPrepacked_eq_msm bases scalars hUS hb_on
theorem msmSeqWithWindowChecked_eq (c : Nat) (bases : Array Affine) (scalars : Array VestaFp) (hle : scalars.size ≤ bases.size) : msmSeqWithWindowChecked c bases scalars = .ok (msmSeqWithWindow c bases scalars) := Pallas.msmModel.msmSeqWithWindowChecked_ok c bases scalars hle
theorem msmWithWindowChecked_eq (c : Nat) (bases : Array Affine) (scalars : Array VestaFp) (hle : scalars.size ≤ bases.size) : msmWithWindowChecked c bases scalars = .ok (msmWithWindow c bases scalars) := Pallas.msmModel.msmWithWindowChecked_ok c bases scalars hle
theorem msmChecked_eq (bases : Array Affine) (scalars : Array VestaFp) (hle : scalars.size ≤ bases.size) : msmChecked bases scalars = .ok (msm bases scalars) := Pallas.msmModel.msmChecked_ok bases scalars hle
theorem msmPrepackedChecked_eq (bases : Array Affine) (scalars : Array VestaFp) (hle : scalars.size ≤ bases.size) : msmPrepackedChecked (packBases bases) scalars = .ok (msmPrepacked (packBases bases) scalars) := Pallas.msmModel.msmPrepackedChecked_eq bases scalars hle

def GeneratorParams.Valid (params : GeneratorParams) : Prop :=
  (∀ i (hi : i < params.gens.size), params.gens[i].isOnCurve = true) ∧
  params.h.isOnCurve = true ∧
  (params.packedBases.size = params.gens.size * 64 → params.packedBases = packBases params.gens)

theorem GeneratorParams.valid_of_packBases (params : GeneratorParams) (hgens : ∀ i (hi : i < params.gens.size), params.gens[i].isOnCurve = true) (hh : params.h.isOnCurve = true) (hp : params.packedBases = packBases params.gens) : params.Valid := ⟨hgens, hh, fun _ => hp⟩
theorem GeneratorParams.valid_of_packBases_beq (params : GeneratorParams) (hgens : ∀ i (hi : i < params.gens.size), params.gens[i].isOnCurve = true) (hh : params.h.isOnCurve = true) (hp : (params.packedBases == packBases params.gens) = true) : params.Valid := ⟨hgens, hh, fun _ => beq_iff_eq.mp hp⟩
theorem commit_isOnCurve (params : GeneratorParams) (vals : Array VestaFp) (hv : params.Valid) (hlen : vals.size ≤ params.gens.size) (hUS : vals.size * 64 < USize.size) : (commit params vals).isOnCurve = true := Pallas.msmModel.commit_isOnCurve params vals hv hlen hUS
theorem commit_toWeierstrass (params : GeneratorParams) (vals : Array VestaFp) (hv : params.Valid) (hlen : vals.size ≤ params.gens.size) (hUS : vals.size * 64 < USize.size) : (commit params vals).toWeierstrass (commit_isOnCurve params vals hv hlen hUS) = ∑ i : Fin vals.size, vals[i.val].toNat • (params.gens[i.val]'(lt_of_lt_of_le i.isLt hlen)).toWeierstrass (hv.1 i.val (lt_of_lt_of_le i.isLt hlen)) := Pallas.msmModel.commit_toWeierstrass params vals hv hlen hUS
theorem commitBlinded_isOnCurve (params : GeneratorParams) (vals : Array VestaFp) (r : VestaFp) (hv : params.Valid) (hlen : vals.size ≤ params.gens.size) (hUS : vals.size * 64 < USize.size) : (commitBlinded params vals r).isOnCurve = true := Pallas.msmModel.commitBlinded_isOnCurve params vals r hv hlen hUS
theorem commitBlinded_toWeierstrass (params : GeneratorParams) (vals : Array VestaFp) (r : VestaFp) (hv : params.Valid) (hlen : vals.size ≤ params.gens.size) (hUS : vals.size * 64 < USize.size) : (commitBlinded params vals r).toWeierstrass (commitBlinded_isOnCurve params vals r hv hlen hUS) = (∑ i : Fin vals.size, vals[i.val].toNat • (params.gens[i.val]'(lt_of_lt_of_le i.isLt hlen)).toWeierstrass (hv.1 i.val (lt_of_lt_of_le i.isLt hlen))) + r.toNat • params.h.toWeierstrass hv.2.1 := Pallas.msmModel.commitBlinded_toWeierstrass params vals r hv hlen hUS
theorem commitAffine_isOnCurve (params : GeneratorParams) (vals : Array VestaFp) (hv : params.Valid) (hlen : vals.size ≤ params.gens.size) (hUS : vals.size * 64 < USize.size) : (commitAffine params vals).isOnCurve = true := Pallas.msmModel.commitAffine_isOnCurve params vals hv hlen hUS
theorem commitAffine_toWeierstrass (params : GeneratorParams) (vals : Array VestaFp) (hv : params.Valid) (hlen : vals.size ≤ params.gens.size) (hUS : vals.size * 64 < USize.size) : (commitAffine params vals).toWeierstrass (commitAffine_isOnCurve params vals hv hlen hUS) = ∑ i : Fin vals.size, vals[i.val].toNat • (params.gens[i.val]'(lt_of_lt_of_le i.isLt hlen)).toWeierstrass (hv.1 i.val (lt_of_lt_of_le i.isLt hlen)) := Pallas.msmModel.commitAffine_toWeierstrass params vals hv hlen hUS
theorem commitBlindedAffine_isOnCurve (params : GeneratorParams) (vals : Array VestaFp) (r : VestaFp) (hv : params.Valid) (hlen : vals.size ≤ params.gens.size) (hUS : vals.size * 64 < USize.size) : (commitBlindedAffine params vals r).isOnCurve = true := Pallas.msmModel.commitBlindedAffine_isOnCurve params vals r hv hlen hUS
theorem commitBlindedAffine_toWeierstrass (params : GeneratorParams) (vals : Array VestaFp) (r : VestaFp) (hv : params.Valid) (hlen : vals.size ≤ params.gens.size) (hUS : vals.size * 64 < USize.size) : (commitBlindedAffine params vals r).toWeierstrass (commitBlindedAffine_isOnCurve params vals r hv hlen hUS) = (∑ i : Fin vals.size, vals[i.val].toNat • (params.gens[i.val]'(lt_of_lt_of_le i.isLt hlen)).toWeierstrass (hv.1 i.val (lt_of_lt_of_le i.isLt hlen))) + r.toNat • params.h.toWeierstrass hv.2.1 := Pallas.msmModel.commitBlindedAffine_toWeierstrass params vals r hv hlen hUS
theorem commitBlindedAffine_homomorphic (params : GeneratorParams) (v1 v2 vFold : Array VestaFp) (r1 r2 r : VestaFp) (hv : params.Valid) (heq : v1.size = v2.size) (hfold_sz : vFold.size = v1.size) (hfold_get : ∀ i (hi : i < v1.size), vFold[i]'(hfold_sz ▸ hi) = v1[i] + r * v2[i]'(heq ▸ hi)) (hlen : v1.size ≤ params.gens.size) (hUS : v1.size * 64 < USize.size) (hOrderG : ∀ i (hi : i < v1.size), Pasta.q • (params.gens[i]'(lt_of_lt_of_le hi hlen)).toWeierstrass (hv.1 i (lt_of_lt_of_le hi hlen)) = 0) (hOrderH : Pasta.q • params.h.toWeierstrass hv.2.1 = 0) : (commitBlindedAffine params vFold (r1 + r * r2)).toWeierstrass (commitBlindedAffine_isOnCurve params vFold (r1 + r * r2) hv (hfold_sz ▸ hlen) (hfold_sz ▸ hUS)) = (commitBlindedAffine params v1 r1).toWeierstrass (commitBlindedAffine_isOnCurve params v1 r1 hv hlen hUS) + r.toNat • (commitBlindedAffine params v2 r2).toWeierstrass (commitBlindedAffine_isOnCurve params v2 r2 hv (heq ▸ hlen) (heq ▸ hUS)) := Pallas.msmModel.commitBlindedAffine_homomorphic params v1 v2 vFold r1 r2 r hv heq hfold_sz hfold_get hlen hUS hOrderG hOrderH
theorem commitBlindedAffine_homomorphic_affine (params : GeneratorParams) (v1 v2 vFold : Array VestaFp) (r1 r2 r : VestaFp) (hv : params.Valid) (heq : v1.size = v2.size) (hfold_sz : vFold.size = v1.size) (hfold_get : ∀ i (hi : i < v1.size), vFold[i]'(hfold_sz ▸ hi) = v1[i] + r * v2[i]'(heq ▸ hi)) (hlen : v1.size ≤ params.gens.size) (hUS : v1.size * 64 < USize.size) (hOrderG : ∀ i (hi : i < v1.size), Pasta.q • (params.gens[i]'(lt_of_lt_of_le hi hlen)).toWeierstrass (hv.1 i (lt_of_lt_of_le hi hlen)) = 0) (hOrderH : Pasta.q • params.h.toWeierstrass hv.2.1 = 0) : commitBlindedAffine params vFold (r1 + r * r2) = ((commitBlindedAffine params v1 r1).toJacobian.add ((commitBlindedAffine params v2 r2).scalarMul r)).toAffine := Pallas.msmModel.commitBlindedAffine_homomorphic_affine params v1 v2 vFold r1 r2 r hv heq hfold_sz hfold_get hlen hUS hOrderG hOrderH
theorem commitBlindedAffine_homomorphic_of_order (params : GeneratorParams) (v1 v2 vFold : Array VestaFp) (r1 r2 r : VestaFp) (hv : params.Valid) (heq : v1.size = v2.size) (hfold_sz : vFold.size = v1.size) (hfold_get : ∀ i (hi : i < v1.size), vFold[i]'(hfold_sz ▸ hi) = v1[i] + r * v2[i]'(heq ▸ hi)) (hlen : v1.size ≤ params.gens.size) (hUS : v1.size * 64 < USize.size) (hOrder : ∀ P : (shortWeierstrass Pallas.b).toAffine.Point, Pasta.q • P = 0) : (commitBlindedAffine params vFold (r1 + r * r2)).toWeierstrass (commitBlindedAffine_isOnCurve params vFold (r1 + r * r2) hv (hfold_sz ▸ hlen) (hfold_sz ▸ hUS)) = (commitBlindedAffine params v1 r1).toWeierstrass (commitBlindedAffine_isOnCurve params v1 r1 hv hlen hUS) + r.toNat • (commitBlindedAffine params v2 r2).toWeierstrass (commitBlindedAffine_isOnCurve params v2 r2 hv (heq ▸ hlen) (heq ▸ hUS)) := commitBlindedAffine_homomorphic params v1 v2 vFold r1 r2 r hv heq hfold_sz hfold_get hlen hUS (fun _ _ => hOrder _) (hOrder _)
theorem commitChecked_eq (params : GeneratorParams) (vals : Array VestaFp) (hv : params.Valid) (hlen : vals.size ≤ params.gens.size) : commitChecked params vals = .ok (commit params vals) := Pallas.msmModel.commitChecked_eq params vals hv hlen
theorem commitBlindedChecked_eq (params : GeneratorParams) (vals : Array VestaFp) (r : VestaFp) (hv : params.Valid) (hlen : vals.size ≤ params.gens.size) : commitBlindedChecked params vals r = .ok (commitBlinded params vals r) := Pallas.msmModel.commitBlindedChecked_eq params vals r hv hlen
theorem commitAffineChecked_eq (params : GeneratorParams) (vals : Array VestaFp) (hv : params.Valid) (hlen : vals.size ≤ params.gens.size) : commitAffineChecked params vals = .ok (commitAffine params vals) := Pallas.msmModel.commitAffineChecked_eq params vals hv hlen
theorem commitBlindedAffineChecked_eq (params : GeneratorParams) (vals : Array VestaFp) (r : VestaFp) (hv : params.Valid) (hlen : vals.size ≤ params.gens.size) : commitBlindedAffineChecked params vals r = .ok (commitBlindedAffine params vals r) := Pallas.msmModel.commitBlindedAffineChecked_eq params vals r hv hlen

end Pallas

/-! ## Section 6: `Lurk.Vesta` — `FlatXYZZ`, Pippenger MSM, and Pedersen commitments -/

namespace Vesta

open Lurk.MSM

namespace FlatXYZZ

/-- Construct a `Vesta.FlatXYZZ` from four canonical `VestaFp` coordinates `(X, Y, ZZ, ZZZ)`. -/
def ofFp (X Y ZZ ZZZ : VestaFp) : FlatXYZZ :=
  ⟨X.val.l0, X.val.l1, X.val.l2, X.val.l3, Y.val.l0, Y.val.l1, Y.val.l2, Y.val.l3,
   ZZ.val.l0, ZZ.val.l1, ZZ.val.l2, ZZ.val.l3, ZZZ.val.l0, ZZZ.val.l1, ZZZ.val.l2, ZZZ.val.l3⟩

abbrev ofQuad (t : VestaFp × VestaFp × VestaFp × VestaFp) : FlatXYZZ := ofFp t.1 t.2.1 t.2.2.1 t.2.2.2

private theorem limbs4_eta (v : Limbs4) : (⟨v.l0, v.l1, v.l2, v.l3⟩ : Limbs4) = v := by cases v; rfl
private theorem vestaFp_or_zero_iff (a : VestaFp) :
    ((a.val.l0 ||| a.val.l1 ||| a.val.l2 ||| a.val.l3) == 0) = true ↔ a = 0 := VestaFp.limbs4IsZero_val_iff a

/-- Valid `Vesta.FlatXYZZ` invariant: canonical `VestaFp` limbs `(X, Y, ZZ, ZZZ)` satisfying
`ZZ = Z²`, `ZZZ = Z³`, and on-curve `(X / ZZ, Y / ZZZ)`. -/
def Valid (p : FlatXYZZ) : Prop :=
  ∃ X Y ZZ ZZZ : VestaFp, p = ofFp X Y ZZ ZZZ ∧ xyzzValid Vesta.b X Y ZZ ZZZ

theorem inf_eq_ofFp : FlatXYZZ.inf = ofFp 0 0 0 0 := rfl

theorem isInf_ofFp_iff (X Y ZZ ZZZ : VestaFp) : (ofFp X Y ZZ ZZZ).isInf = true ↔ ZZ = 0 := by
  have h : (ofFp X Y ZZ ZZZ).isInf = limbs4IsZero ZZ.val := by cases ZZ with | mk v _ => cases v; rfl
  rw [h, VestaFp.limbs4IsZero_val_iff]

private theorem fAdd_val (a b : VestaFp) : fAdd a.val b.val = (a + b).val := rfl
private theorem fSub_val (a b : VestaFp) : fSub a.val b.val = (a - b).val := rfl
private theorem fMul_val (a b : VestaFp) : fMul a.val b.val = (a * b).val := rfl
private theorem fDbl_val (a : VestaFp) : fDbl a.val = (a + a).val := rfl
private theorem fSqr_val (a : VestaFp) : fSqr a.val = (a * a).val := congrArg VestaFp.val (VestaFp.sqr_eq_mul a)
private theorem fIsZero_val_iff (a : VestaFp) : fIsZero a.val = true ↔ a = 0 := VestaFp.limbs4IsZero_val_iff a

theorem double_ofFp (X Y ZZ ZZZ : VestaFp) : (ofFp X Y ZZ ZZZ).double = ofQuad (xyzzDouble X Y ZZ ZZZ) := by
  unfold FlatXYZZ.double xyzzDouble; dsimp only [ofFp]
  have hcond_iff : ((ZZ.val.l0 ||| ZZ.val.l1 ||| ZZ.val.l2 ||| ZZ.val.l3) == 0 ||
      (Y.val.l0 ||| Y.val.l1 ||| Y.val.l2 ||| Y.val.l3) == 0) = true ↔ ZZ = 0 ∨ Y = 0 :=
    (Bool.or_eq_true _ _).to_iff.trans (or_congr (vestaFp_or_zero_iff ZZ) (vestaFp_or_zero_iff Y))
  by_cases hcond : ZZ = 0 ∨ Y = 0
  · simp only [hcond_iff.mpr hcond, hcond, ↓reduceIte, ofQuad, inf_eq_ofFp]
  · simp only [Bool.eq_false_iff.mpr (fun h => hcond (hcond_iff.mp h)), hcond, Bool.false_eq_true, ↓reduceIte]
    sym_lift_lets; simp only [ofFp, limbs4_eta, fAdd_val, fSub_val, fMul_val, fDbl_val, fSqr_val]

private theorem xyzz_body_eq (u1 s1 zz zzz p r : VestaFp) :
    (let pp := fSqr p.val; let ppp := fMul p.val pp; let qL := fMul u1.val pp
     let x3 := fSub (fSub (fSqr r.val) ppp) (fDbl qL)
     let y3 := fSub (fMul r.val (fSub qL x3)) (fMul s1.val ppp)
     let zz3 := fMul zz.val pp; let zzz3 := fMul zzz.val ppp
     (⟨x3.l0, x3.l1, x3.l2, x3.l3, y3.l0, y3.l1, y3.l2, y3.l3,
       zz3.l0, zz3.l1, zz3.l2, zz3.l3, zzz3.l0, zzz3.l1, zzz3.l2, zzz3.l3⟩ : FlatXYZZ)) =
    (let pp := p * p; let ppp := p * pp; let qL := u1 * pp
     let x3 := r * r - ppp - (qL + qL)
     let y3 := r * (qL - x3) - s1 * ppp
     let zz3 := zz * pp; let zzz3 := zzz * ppp
     ofFp x3 y3 zz3 zzz3) := by
  set pp := p * p; set ppp := p * pp; set qL := u1 * pp; set x3 := r * r - ppp - (qL + qL)
  set y3 := r * (qL - x3) - s1 * ppp; set zz3 := zz * pp; set zzz3 := zzz * ppp
  have hpp : fSqr p.val = pp.val := fSqr_val p; have hr2 : fSqr r.val = (r * r).val := fSqr_val r
  have hppp : fMul p.val pp.val = ppp.val := fMul_val p pp; have hq : fMul u1.val pp.val = qL.val := fMul_val u1 pp
  have hx3 : fSub (fSub (r * r).val ppp.val) (fDbl qL.val) = x3.val := by rw [fSub_val, fDbl_val, fSub_val]
  have hy3 : fSub (fMul r.val (fSub qL.val x3.val)) (fMul s1.val ppp.val) = y3.val := by rw [fSub_val, fMul_val, fMul_val, fSub_val]
  have hzz3 : fMul zz.val pp.val = zz3.val := fMul_val zz pp; have hzzz3 : fMul zzz.val ppp.val = zzz3.val := fMul_val zzz ppp
  simp only [hpp, hr2, hppp, hq, hx3, hy3, hzz3, hzzz3]; rfl

theorem addMixed_ofFp (X Y ZZ ZZZ qx qy : VestaFp) (isNeg : Bool) :
    (ofFp X Y ZZ ZZZ).addMixed qx.val.l0 qx.val.l1 qx.val.l2 qx.val.l3
      qy.val.l0 qy.val.l1 qy.val.l2 qy.val.l3 isNeg = ofQuad (xyzzAddMixed X Y ZZ ZZZ qx qy isNeg) := by
  unfold FlatXYZZ.addMixed xyzzAddMixed; dsimp only [ofFp, ofQuad]
  have hqy'_val : (if isNeg then Limbs4.negMod Pasta.qLimbs qy.val else qy.val) = (if isNeg then -qy else qy).val := by
    cases isNeg <;> rfl
  by_cases hZZ0 : ZZ = 0
  · rw [(vestaFp_or_zero_iff ZZ).mpr hZZ0]; simp only [hZZ0, ↓reduceIte, limbs4_eta, hqy'_val]; rfl
  · rw [Bool.eq_false_iff.mpr (fun h => hZZ0 ((vestaFp_or_zero_iff ZZ).mp h))]
    simp only [hZZ0, Bool.false_eq_true, ↓reduceIte, limbs4_eta, hqy'_val]
    set qy' : VestaFp := if isNeg then -qy else qy; set pF : VestaFp := qx * ZZ - X; set rF : VestaFp := qy' * ZZZ - Y
    have hpL : fSub (fMul qx.val ZZ.val) X.val = pF.val := rfl; have hrL : fSub (fMul qy'.val ZZZ.val) Y.val = rF.val := rfl
    by_cases hp0 : pF = 0
    · rw [hpL, hrL, (fIsZero_val_iff pF).mpr hp0]; simp only [hp0, ↓reduceIte]
      by_cases hr0 : rF = 0
      · rw [(fIsZero_val_iff rF).mpr hr0]; simp only [hr0, ↓reduceIte]; exact double_ofFp X Y ZZ ZZZ
      · rw [Bool.eq_false_iff.mpr (fun h => hr0 ((fIsZero_val_iff rF).mp h))]; simp only [hr0, Bool.false_eq_true, ↓reduceIte]; rfl
    · rw [hpL, hrL, Bool.eq_false_iff.mpr (fun h => hp0 ((fIsZero_val_iff pF).mp h))]
      simp only [hp0, Bool.false_eq_true, ↓reduceIte]; exact xyzz_body_eq X Y ZZ ZZZ pF rF

theorem add_ofFp (X1 Y1 ZZ1 ZZZ1 X2 Y2 ZZ2 ZZZ2 : VestaFp) :
    (ofFp X1 Y1 ZZ1 ZZZ1).add (ofFp X2 Y2 ZZ2 ZZZ2) = ofQuad (xyzzAdd X1 Y1 ZZ1 ZZZ1 X2 Y2 ZZ2 ZZZ2) := by
  unfold FlatXYZZ.add xyzzAdd
  by_cases hZZ2_0 : ZZ2 = 0
  · rw [(isInf_ofFp_iff X2 Y2 ZZ2 ZZZ2).mpr hZZ2_0]; simp only [hZZ2_0, ↓reduceIte, ofQuad]
  · rw [Bool.eq_false_iff.mpr (fun h => hZZ2_0 ((isInf_ofFp_iff X2 Y2 ZZ2 ZZZ2).mp h))]
    simp only [hZZ2_0, Bool.false_eq_true, ↓reduceIte, ofFp, ofQuad]
    by_cases hZZ1_0 : ZZ1 = 0
    · simp only [vestaFp_or_zero_iff, hZZ1_0, ↓reduceIte]
    · simp only [vestaFp_or_zero_iff, hZZ1_0, ↓reduceIte, limbs4_eta]
      set u1F : VestaFp := X1 * ZZ2; set s1F : VestaFp := Y1 * ZZZ2
      set pF : VestaFp := X2 * ZZ1 - u1F; set rF : VestaFp := Y2 * ZZZ1 - s1F
      have hu1 : fMul X1.val ZZ2.val = u1F.val := rfl; have hs1 : fMul Y1.val ZZZ2.val = s1F.val := rfl
      have hpL : fSub (fMul X2.val ZZ1.val) u1F.val = pF.val := rfl; have hrL : fSub (fMul Y2.val ZZZ1.val) s1F.val = rF.val := rfl
      by_cases hp0 : pF = 0
      · rw [hu1, hs1, hpL, hrL, (fIsZero_val_iff pF).mpr hp0]; simp only [hp0, ↓reduceIte]
        by_cases hr0 : rF = 0
        · rw [(fIsZero_val_iff rF).mpr hr0]; simp only [hr0, ↓reduceIte]; exact double_ofFp X1 Y1 ZZ1 ZZZ1
        · rw [Bool.eq_false_iff.mpr (fun h => hr0 ((fIsZero_val_iff rF).mp h))]; simp only [hr0, Bool.false_eq_true, ↓reduceIte]; rfl
      · rw [hu1, hs1, hpL, hrL, Bool.eq_false_iff.mpr (fun h => hp0 ((fIsZero_val_iff pF).mp h))]
        simp only [hp0, Bool.false_eq_true, ↓reduceIte]
        have hzz : fMul ZZ1.val ZZ2.val = (ZZ1 * ZZ2).val := rfl; have hzzz : fMul ZZZ1.val ZZZ2.val = (ZZZ1 * ZZZ2).val := rfl
        rw [hzz, hzzz]; exact xyzz_body_eq u1F s1F (ZZ1 * ZZ2) (ZZZ1 * ZZZ2) pF rF

/-- Under canonical limbs `ofFp X Y ZZ ZZZ`, all three `Limbs4.lt ... Pasta.qLimbs` guards in
`FlatXYZZ.toJacobian` hold (proving the AUD-37 fallback branch is unreachable). -/
theorem toJacobian_ofFp (X Y ZZ ZZZ : VestaFp) :
    (ofFp X Y ZZ ZZZ).toJacobian = let r := xyzzToJac X Y ZZ ZZZ; Jacobian.mkFp r.1 r.2.1 r.2.2 := by
  unfold FlatXYZZ.toJacobian xyzzToJac
  by_cases hZZ0 : ZZ = 0
  · rw [(isInf_ofFp_iff X Y ZZ ZZZ).mpr hZZ0]; simp only [hZZ0, ↓reduceIte]; rfl
  · rw [Bool.eq_false_iff.mpr (fun h => hZZ0 ((isInf_ofFp_iff X Y ZZ ZZZ).mp h))]
    have hlt : ∀ a : VestaFp, Limbs4.lt a.val Pasta.qLimbs = true := fun a =>
      (Limbs4.lt_iff _ _).mpr (Pasta.qLimbs_toNat.symm ▸ a.isLt)
    simp only [Bool.false_eq_true, hZZ0, ↓reduceIte, ofFp, limbs4_eta, fSqr_val, fMul_val, hlt, ↓reduceDIte]

end FlatXYZZ

/-- Proof-side `FlatXYZZModel` instance for `Lurk.Vesta`. -/
def xyzzModel : FlatXYZZModel VestaFp PallasFp Affine Jacobian FlatXYZZ where
  toFlatCurveModel := Vesta.curveModel
  xyzzOfFp := FlatXYZZ.ofFp; xyzzInf := FlatXYZZ.inf; xyzzInf_eq := FlatXYZZ.inf_eq_ofFp
  xyzzIsInf := FlatXYZZ.isInf; xyzzIsInf_ofFp_iff := FlatXYZZ.isInf_ofFp_iff
  xyzzDouble := FlatXYZZ.double; xyzzDouble_ofFp := FlatXYZZ.double_ofFp
  xyzzAddMixedRaw := FlatXYZZ.addMixed; xyzzAddMixed_ofFp := FlatXYZZ.addMixed_ofFp
  xyzzAdd := FlatXYZZ.add; xyzzAdd_ofFp := FlatXYZZ.add_ofFp
  xyzzToJacobian := FlatXYZZ.toJacobian; xyzzToJacobian_ofFp := FlatXYZZ.toJacobian_ofFp
  xyzzToJacobian_of_isInf := fun p h => by simp [FlatXYZZ.toJacobian, h]; rfl

/-- Proof-side `FlatMSMModel` instance for `Lurk.Vesta`. -/
def msmModel : FlatMSMModel VestaFp PallasFp Affine Jacobian FlatXYZZ GeneratorParams where
  toFlatXYZZModel := Vesta.xyzzModel; s_modulus_lt := by decide
  packChunk := Vesta.packChunk; packChunk_eq _ _ _ _ := rfl
  packChunksPar := fun b s n nc => Vesta.packChunksPar b s n nc; packChunksPar_eq _ _ _ _ := rfl
  packBases := Vesta.packBases; packBases_eq _ := rfl
  packScalarsChunk := Vesta.packScalarsChunk; packScalarsChunk_eq _ _ _ := rfl
  packScalarsPar := fun s n nc => Vesta.packScalarsPar s n nc; packScalarsPar_eq _ _ _ := rfl
  accumChunk := Vesta.accumChunkVesta
  accumChunk_eq := fun b ch c w li bo sp hs m ha fu => by
    unfold Vesta.accumChunkVesta accumBytesLoop
    by_cases hBound : ch.len * 64 ≤ ch.baseBytes.size ∧ ch.len * 32 ≤ ch.scalarBytes.size ∧ ch.len * 64 < USize.size
    · rw [dite_eq_left hBound, dite_eq_left (by simpa only [Nat.zero_add] using hBound)]
      exact congrArg (fun f => Id.run (forIn' (m := Id) [:ch.len] b f))
        (funext fun i => funext fun hi => funext fun bkts => by simp only [ugetU64LE_ofNat_zero_add, ugetU64LE_ofNat_zero_add_off]; rfl)
    · rw [dite_eq_right hBound, dite_eq_right (by simpa only [Nat.zero_add] using hBound)]
  accumPrepackedChunk := Vesta.accumPrepackedChunkVesta; accumPrepackedChunk_eq _ _ _ _ _ _ _ _ _ _ _ _ := rfl
  msmWindowChunks := Vesta.msmWindowChunks; msmWindowChunks_eq _ _ _ := rfl
  msmWindowPrepacked := Vesta.msmWindowPrepacked; msmWindowPrepacked_eq _ _ _ _ := rfl
  combineWindows := Vesta.combineWindows; combineWindows_eq _ _ := rfl
  msmNaive := Vesta.msmNaive; msmNaive_eq _ _ := rfl
  msmSeqWithWindow := Vesta.msmSeqWithWindow; msmSeqWithWindow_eq _ _ _ := rfl
  msmWithWindowSplits := Vesta.msmWithWindowSplits; msmWithWindowSplits_eq _ _ _ _ := rfl
  msmWithWindow := Vesta.msmWithWindow; msmWithWindow_eq _ _ _ := rfl
  msm := Vesta.msm; msm_eq _ _ := rfl
  msmPrepacked := Vesta.msmPrepacked; msmPrepacked_eq _ _ := rfl
  msmSeqWithWindowChecked := Vesta.msmSeqWithWindowChecked; msmSeqWithWindowChecked_ok _ _ _ hle := by unfold Vesta.msmSeqWithWindowChecked; simp [Nat.not_lt.mpr hle]; rfl
  msmWithWindowChecked := Vesta.msmWithWindowChecked; msmWithWindowChecked_ok _ _ _ hle := by unfold Vesta.msmWithWindowChecked; simp [Nat.not_lt.mpr hle]; rfl
  msmChecked := Vesta.msmChecked; msmChecked_ok _ _ hle := by unfold Vesta.msmChecked; simp [Nat.not_lt.mpr hle]; rfl
  msmPrepackedChecked := Vesta.msmPrepackedChecked; msmPrepackedChecked_ok _ _ hmod0 hle := by unfold Vesta.msmPrepackedChecked; simp [hmod0, Nat.not_lt.mpr hle]; rfl
  gpGens := GeneratorParams.gens; gpH := GeneratorParams.h; gpPackedBases := GeneratorParams.packedBases
  commit := Vesta.commit; commit_eq _ _ := rfl
  commitBlinded := Vesta.commitBlinded; commitBlinded_eq _ _ _ := rfl
  commitAffine := Vesta.commitAffine; commitAffine_eq _ _ := rfl
  commitBlindedAffine := Vesta.commitBlindedAffine; commitBlindedAffine_eq _ _ _ := rfl
  commitChecked := Vesta.commitChecked; commitChecked_eq_branch _ _ hle := by unfold Vesta.commitChecked; simp [Nat.not_lt.mpr hle]
  commitBlindedChecked := Vesta.commitBlindedChecked; commitBlindedChecked_def params vals _ := by unfold Vesta.commitBlindedChecked; cases Vesta.commitChecked params vals <;> rfl
  commitAffineChecked := Vesta.commitAffineChecked; commitAffineChecked_def params vals := by unfold Vesta.commitAffineChecked; cases Vesta.commitChecked params vals <;> rfl
  commitBlindedAffineChecked := Vesta.commitBlindedAffineChecked; commitBlindedAffineChecked_def params vals r := by unfold Vesta.commitBlindedAffineChecked; cases Vesta.commitBlindedChecked params vals r <;> rfl

namespace FlatXYZZ
theorem valid_inf : FlatXYZZ.inf.Valid := Vesta.xyzzModel.valid_inf
theorem isOnCurve_toJacobian {p : FlatXYZZ} (hp : p.Valid) : p.toJacobian.isOnCurve = true := Vesta.xyzzModel.isOnCurve_toJacobian hp
/-- Map a valid `Vesta.FlatXYZZ` point to Mathlib's `(shortWeierstrass Vesta.b).toAffine.Point`. -/
def toWeierstrass (p : FlatXYZZ) (hp : p.Valid) : (shortWeierstrass Vesta.b).toAffine.Point := p.toJacobian.toWeierstrass (isOnCurve_toJacobian hp)
@[simp] theorem toWeierstrass_toJacobian (p : FlatXYZZ) (hp : p.Valid) : p.toJacobian.toWeierstrass (isOnCurve_toJacobian hp) = p.toWeierstrass hp := rfl
@[simp] theorem toWeierstrass_inf : FlatXYZZ.inf.toWeierstrass valid_inf = 0 := Vesta.xyzzModel.toWeierstrass_inf
theorem toWeierstrass_eq_zero_of_isInf {p : FlatXYZZ} (hp : p.Valid) (hinf : p.isInf = true) : p.toWeierstrass hp = 0 := Vesta.xyzzModel.toWeierstrass_eq_zero_of_isInf hp hinf
theorem valid_double {p : FlatXYZZ} (hp : p.Valid) : p.double.Valid := Vesta.xyzzModel.valid_double hp
theorem toWeierstrass_double {p : FlatXYZZ} (hp : p.Valid) : p.double.toWeierstrass (valid_double hp) = p.toWeierstrass hp + p.toWeierstrass hp := Vesta.xyzzModel.toWeierstrass_double hp
theorem valid_addMixed {p : FlatXYZZ} (hp : p.Valid) {q : Affine} (hq : q.isOnCurve = true) (hqf : q.isInf = false) (isNeg : Bool) : (p.addMixed q.x.val.l0 q.x.val.l1 q.x.val.l2 q.x.val.l3 q.y.val.l0 q.y.val.l1 q.y.val.l2 q.y.val.l3 isNeg).Valid := Vesta.xyzzModel.valid_addMixed hp hq hqf isNeg
theorem toWeierstrass_addMixed {p : FlatXYZZ} (hp : p.Valid) {q : Affine} (hq : q.isOnCurve = true) (hqf : q.isInf = false) (isNeg : Bool) : (p.addMixed q.x.val.l0 q.x.val.l1 q.x.val.l2 q.x.val.l3 q.y.val.l0 q.y.val.l1 q.y.val.l2 q.y.val.l3 isNeg).toWeierstrass (valid_addMixed hp hq hqf isNeg) = p.toWeierstrass hp + (if isNeg then -(q.toWeierstrass hq) else q.toWeierstrass hq) := Vesta.xyzzModel.toWeierstrass_addMixed hp hq hqf isNeg
theorem valid_add {p q : FlatXYZZ} (hp : p.Valid) (hq : q.Valid) : (p.add q).Valid := Vesta.xyzzModel.valid_add hp hq
theorem toWeierstrass_add {p q : FlatXYZZ} (hp : p.Valid) (hq : q.Valid) : (p.add q).toWeierstrass (valid_add hp hq) = p.toWeierstrass hp + q.toWeierstrass hq := Vesta.xyzzModel.toWeierstrass_add hp hq
end FlatXYZZ

def msmSpecSum (bases : Array Affine) (scalars : Array PallasFp)
    (hb_on : ∀ i (hi : i < bases.size), bases[i].isOnCurve = true) :
    (shortWeierstrass Vesta.b).toAffine.Point :=
  ∑ i : Fin (min bases.size scalars.size),
    (scalars[i.val]'(lt_of_lt_of_le i.isLt (Nat.min_le_right _ _))).toNat •
      (bases[i.val]'(lt_of_lt_of_le i.isLt (Nat.min_le_left _ _))).toWeierstrass
        (hb_on i.val (lt_of_lt_of_le i.isLt (Nat.min_le_left _ _)))

theorem msmNaive_spec (bases : Array Affine) (scalars : Array PallasFp) (hb_on : ∀ i (hi : i < bases.size), bases[i].isOnCurve = true) : ∃ (hon : (msmNaive bases scalars).isOnCurve = true), (msmNaive bases scalars).toWeierstrass hon = msmSpecSum bases scalars hb_on := Vesta.msmModel.msmNaive_spec bases scalars hb_on
theorem msmNaive_isOnCurve (bases : Array Affine) (scalars : Array PallasFp) (hb_on : ∀ i (hi : i < bases.size), bases[i].isOnCurve = true) : (msmNaive bases scalars).isOnCurve = true := Vesta.msmModel.msmNaive_isOnCurve bases scalars hb_on
theorem msmNaive_toWeierstrass (bases : Array Affine) (scalars : Array PallasFp) (hb_on : ∀ i (hi : i < bases.size), bases[i].isOnCurve = true) : (msmNaive bases scalars).toWeierstrass (msmNaive_isOnCurve bases scalars hb_on) = msmSpecSum bases scalars hb_on := Vesta.msmModel.msmNaive_toWeierstrass bases scalars hb_on
theorem msmSeqWithWindow_spec (c : Nat) (bases : Array Affine) (scalars : Array PallasFp) (hUS : min bases.size scalars.size * 64 < USize.size) (hb_on : ∀ i (hi : i < bases.size), bases[i].isOnCurve = true) : ∃ (hon : (msmSeqWithWindow c bases scalars).isOnCurve = true), (msmSeqWithWindow c bases scalars).toWeierstrass hon = msmSpecSum bases scalars hb_on := Vesta.msmModel.msmSeqWithWindow_spec c bases scalars hUS hb_on
theorem msmSeqWithWindow_isOnCurve (c : Nat) (bases : Array Affine) (scalars : Array PallasFp) (hUS : min bases.size scalars.size * 64 < USize.size) (hb_on : ∀ i (hi : i < bases.size), bases[i].isOnCurve = true) : (msmSeqWithWindow c bases scalars).isOnCurve = true := Vesta.msmModel.msmSeqWithWindow_isOnCurve c bases scalars hUS hb_on
theorem msmSeqWithWindow_toWeierstrass (c : Nat) (bases : Array Affine) (scalars : Array PallasFp) (hUS : min bases.size scalars.size * 64 < USize.size) (hb_on : ∀ i (hi : i < bases.size), bases[i].isOnCurve = true) : (msmSeqWithWindow c bases scalars).toWeierstrass (msmSeqWithWindow_isOnCurve c bases scalars hUS hb_on) = msmSpecSum bases scalars hb_on := Vesta.msmModel.msmSeqWithWindow_toWeierstrass c bases scalars hUS hb_on
theorem msmWithWindowSplits_spec (c splits : Nat) (bases : Array Affine) (scalars : Array PallasFp) (hUS : min bases.size scalars.size * 64 < USize.size) (hb_on : ∀ i (hi : i < bases.size), bases[i].isOnCurve = true) : ∃ (hon : (msmWithWindowSplits c splits bases scalars).isOnCurve = true), (msmWithWindowSplits c splits bases scalars).toWeierstrass hon = msmSpecSum bases scalars hb_on := Vesta.msmModel.msmWithWindowSplits_spec c splits bases scalars hUS hb_on
theorem msmWithWindowSplits_isOnCurve (c splits : Nat) (bases : Array Affine) (scalars : Array PallasFp) (hUS : min bases.size scalars.size * 64 < USize.size) (hb_on : ∀ i (hi : i < bases.size), bases[i].isOnCurve = true) : (msmWithWindowSplits c splits bases scalars).isOnCurve = true := Vesta.msmModel.msmWithWindowSplits_isOnCurve c splits bases scalars hUS hb_on
theorem msmWithWindowSplits_toWeierstrass (c splits : Nat) (bases : Array Affine) (scalars : Array PallasFp) (hUS : min bases.size scalars.size * 64 < USize.size) (hb_on : ∀ i (hi : i < bases.size), bases[i].isOnCurve = true) : (msmWithWindowSplits c splits bases scalars).toWeierstrass (msmWithWindowSplits_isOnCurve c splits bases scalars hUS hb_on) = msmSpecSum bases scalars hb_on := Vesta.msmModel.msmWithWindowSplits_toWeierstrass c splits bases scalars hUS hb_on
theorem msmWithWindow_isOnCurve (c : Nat) (bases : Array Affine) (scalars : Array PallasFp) (hUS : min bases.size scalars.size * 64 < USize.size) (hb_on : ∀ i (hi : i < bases.size), bases[i].isOnCurve = true) : (msmWithWindow c bases scalars).isOnCurve = true := Vesta.msmModel.msmWithWindow_isOnCurve c bases scalars hUS hb_on
theorem msmWithWindow_toWeierstrass (c : Nat) (bases : Array Affine) (scalars : Array PallasFp) (hUS : min bases.size scalars.size * 64 < USize.size) (hb_on : ∀ i (hi : i < bases.size), bases[i].isOnCurve = true) : (msmWithWindow c bases scalars).toWeierstrass (msmWithWindow_isOnCurve c bases scalars hUS hb_on) = msmSpecSum bases scalars hb_on := Vesta.msmModel.msmWithWindow_toWeierstrass c bases scalars hUS hb_on
theorem msm_isOnCurve (bases : Array Affine) (scalars : Array PallasFp) (hUS : min bases.size scalars.size * 64 < USize.size) (hb_on : ∀ i (hi : i < bases.size), bases[i].isOnCurve = true) : (msm bases scalars).isOnCurve = true := Vesta.msmModel.msm_isOnCurve bases scalars hUS hb_on
theorem msm_toWeierstrass (bases : Array Affine) (scalars : Array PallasFp) (hUS : min bases.size scalars.size * 64 < USize.size) (hb_on : ∀ i (hi : i < bases.size), bases[i].isOnCurve = true) : (msm bases scalars).toWeierstrass (msm_isOnCurve bases scalars hUS hb_on) = msmSpecSum bases scalars hb_on := Vesta.msmModel.msm_toWeierstrass bases scalars hUS hb_on
theorem msm_toAffine_eq_msmNaive (bases : Array Affine) (scalars : Array PallasFp) (hUS : min bases.size scalars.size * 64 < USize.size) (hb_on : ∀ i (hi : i < bases.size), bases[i].isOnCurve = true) : (msm bases scalars).toAffine = (msmNaive bases scalars).toAffine := Vesta.msmModel.msm_toAffine_eq_msmNaive bases scalars hUS hb_on
theorem msm_eq_msmNaive (bases : Array Affine) (scalars : Array PallasFp) (hUS : min bases.size scalars.size * 64 < USize.size) (hb_on : ∀ i (hi : i < bases.size), bases[i].isOnCurve = true) : (msm bases scalars).eq (msmNaive bases scalars) = true := Vesta.msmModel.msm_eq_msmNaive bases scalars hUS hb_on
theorem msmPrepacked_isOnCurve (bases : Array Affine) (scalars : Array PallasFp) (hUS : min bases.size scalars.size * 64 < USize.size) (hb_on : ∀ i (hi : i < bases.size), bases[i].isOnCurve = true) : (msmPrepacked (packBases bases) scalars).isOnCurve = true := Vesta.msmModel.msmPrepacked_isOnCurve bases scalars hUS hb_on
theorem msmPrepacked_toWeierstrass (bases : Array Affine) (scalars : Array PallasFp) (hUS : min bases.size scalars.size * 64 < USize.size) (hb_on : ∀ i (hi : i < bases.size), bases[i].isOnCurve = true) : (msmPrepacked (packBases bases) scalars).toWeierstrass (msmPrepacked_isOnCurve bases scalars hUS hb_on) = msmSpecSum bases scalars hb_on := Vesta.msmModel.msmPrepacked_toWeierstrass bases scalars hUS hb_on
theorem msmPrepacked_toAffine_eq_msm (bases : Array Affine) (scalars : Array PallasFp) (hUS : min bases.size scalars.size * 64 < USize.size) (hb_on : ∀ i (hi : i < bases.size), bases[i].isOnCurve = true) : (msmPrepacked (packBases bases) scalars).toAffine = (msm bases scalars).toAffine := Vesta.msmModel.msmPrepacked_toAffine_eq_msm bases scalars hUS hb_on
theorem msmPrepacked_eq_msm (bases : Array Affine) (scalars : Array PallasFp) (hUS : min bases.size scalars.size * 64 < USize.size) (hb_on : ∀ i (hi : i < bases.size), bases[i].isOnCurve = true) : (msmPrepacked (packBases bases) scalars).eq (msm bases scalars) = true := Vesta.msmModel.msmPrepacked_eq_msm bases scalars hUS hb_on
theorem msmSeqWithWindowChecked_eq (c : Nat) (bases : Array Affine) (scalars : Array PallasFp) (hle : scalars.size ≤ bases.size) : msmSeqWithWindowChecked c bases scalars = .ok (msmSeqWithWindow c bases scalars) := Vesta.msmModel.msmSeqWithWindowChecked_ok c bases scalars hle
theorem msmWithWindowChecked_eq (c : Nat) (bases : Array Affine) (scalars : Array PallasFp) (hle : scalars.size ≤ bases.size) : msmWithWindowChecked c bases scalars = .ok (msmWithWindow c bases scalars) := Vesta.msmModel.msmWithWindowChecked_ok c bases scalars hle
theorem msmChecked_eq (bases : Array Affine) (scalars : Array PallasFp) (hle : scalars.size ≤ bases.size) : msmChecked bases scalars = .ok (msm bases scalars) := Vesta.msmModel.msmChecked_ok bases scalars hle
theorem msmPrepackedChecked_eq (bases : Array Affine) (scalars : Array PallasFp) (hle : scalars.size ≤ bases.size) : msmPrepackedChecked (packBases bases) scalars = .ok (msmPrepacked (packBases bases) scalars) := Vesta.msmModel.msmPrepackedChecked_eq bases scalars hle

def GeneratorParams.Valid (params : GeneratorParams) : Prop :=
  (∀ i (hi : i < params.gens.size), params.gens[i].isOnCurve = true) ∧
  params.h.isOnCurve = true ∧
  (params.packedBases.size = params.gens.size * 64 → params.packedBases = packBases params.gens)

theorem GeneratorParams.valid_of_packBases (params : GeneratorParams) (hgens : ∀ i (hi : i < params.gens.size), params.gens[i].isOnCurve = true) (hh : params.h.isOnCurve = true) (hp : params.packedBases = packBases params.gens) : params.Valid := ⟨hgens, hh, fun _ => hp⟩
theorem GeneratorParams.valid_of_packBases_beq (params : GeneratorParams) (hgens : ∀ i (hi : i < params.gens.size), params.gens[i].isOnCurve = true) (hh : params.h.isOnCurve = true) (hp : (params.packedBases == packBases params.gens) = true) : params.Valid := ⟨hgens, hh, fun _ => beq_iff_eq.mp hp⟩
theorem commit_isOnCurve (params : GeneratorParams) (vals : Array PallasFp) (hv : params.Valid) (hlen : vals.size ≤ params.gens.size) (hUS : vals.size * 64 < USize.size) : (commit params vals).isOnCurve = true := Vesta.msmModel.commit_isOnCurve params vals hv hlen hUS
theorem commit_toWeierstrass (params : GeneratorParams) (vals : Array PallasFp) (hv : params.Valid) (hlen : vals.size ≤ params.gens.size) (hUS : vals.size * 64 < USize.size) : (commit params vals).toWeierstrass (commit_isOnCurve params vals hv hlen hUS) = ∑ i : Fin vals.size, vals[i.val].toNat • (params.gens[i.val]'(lt_of_lt_of_le i.isLt hlen)).toWeierstrass (hv.1 i.val (lt_of_lt_of_le i.isLt hlen)) := Vesta.msmModel.commit_toWeierstrass params vals hv hlen hUS
theorem commitBlinded_isOnCurve (params : GeneratorParams) (vals : Array PallasFp) (r : PallasFp) (hv : params.Valid) (hlen : vals.size ≤ params.gens.size) (hUS : vals.size * 64 < USize.size) : (commitBlinded params vals r).isOnCurve = true := Vesta.msmModel.commitBlinded_isOnCurve params vals r hv hlen hUS
theorem commitBlinded_toWeierstrass (params : GeneratorParams) (vals : Array PallasFp) (r : PallasFp) (hv : params.Valid) (hlen : vals.size ≤ params.gens.size) (hUS : vals.size * 64 < USize.size) : (commitBlinded params vals r).toWeierstrass (commitBlinded_isOnCurve params vals r hv hlen hUS) = (∑ i : Fin vals.size, vals[i.val].toNat • (params.gens[i.val]'(lt_of_lt_of_le i.isLt hlen)).toWeierstrass (hv.1 i.val (lt_of_lt_of_le i.isLt hlen))) + r.toNat • params.h.toWeierstrass hv.2.1 := Vesta.msmModel.commitBlinded_toWeierstrass params vals r hv hlen hUS
theorem commitAffine_isOnCurve (params : GeneratorParams) (vals : Array PallasFp) (hv : params.Valid) (hlen : vals.size ≤ params.gens.size) (hUS : vals.size * 64 < USize.size) : (commitAffine params vals).isOnCurve = true := Vesta.msmModel.commitAffine_isOnCurve params vals hv hlen hUS
theorem commitAffine_toWeierstrass (params : GeneratorParams) (vals : Array PallasFp) (hv : params.Valid) (hlen : vals.size ≤ params.gens.size) (hUS : vals.size * 64 < USize.size) : (commitAffine params vals).toWeierstrass (commitAffine_isOnCurve params vals hv hlen hUS) = ∑ i : Fin vals.size, vals[i.val].toNat • (params.gens[i.val]'(lt_of_lt_of_le i.isLt hlen)).toWeierstrass (hv.1 i.val (lt_of_lt_of_le i.isLt hlen)) := Vesta.msmModel.commitAffine_toWeierstrass params vals hv hlen hUS
theorem commitBlindedAffine_isOnCurve (params : GeneratorParams) (vals : Array PallasFp) (r : PallasFp) (hv : params.Valid) (hlen : vals.size ≤ params.gens.size) (hUS : vals.size * 64 < USize.size) : (commitBlindedAffine params vals r).isOnCurve = true := Vesta.msmModel.commitBlindedAffine_isOnCurve params vals r hv hlen hUS
theorem commitBlindedAffine_toWeierstrass (params : GeneratorParams) (vals : Array PallasFp) (r : PallasFp) (hv : params.Valid) (hlen : vals.size ≤ params.gens.size) (hUS : vals.size * 64 < USize.size) : (commitBlindedAffine params vals r).toWeierstrass (commitBlindedAffine_isOnCurve params vals r hv hlen hUS) = (∑ i : Fin vals.size, vals[i.val].toNat • (params.gens[i.val]'(lt_of_lt_of_le i.isLt hlen)).toWeierstrass (hv.1 i.val (lt_of_lt_of_le i.isLt hlen))) + r.toNat • params.h.toWeierstrass hv.2.1 := Vesta.msmModel.commitBlindedAffine_toWeierstrass params vals r hv hlen hUS
theorem commitBlindedAffine_homomorphic (params : GeneratorParams) (v1 v2 vFold : Array PallasFp) (r1 r2 r : PallasFp) (hv : params.Valid) (heq : v1.size = v2.size) (hfold_sz : vFold.size = v1.size) (hfold_get : ∀ i (hi : i < v1.size), vFold[i]'(hfold_sz ▸ hi) = v1[i] + r * v2[i]'(heq ▸ hi)) (hlen : v1.size ≤ params.gens.size) (hUS : v1.size * 64 < USize.size) (hOrderG : ∀ i (hi : i < v1.size), Pasta.p • (params.gens[i]'(lt_of_lt_of_le hi hlen)).toWeierstrass (hv.1 i (lt_of_lt_of_le hi hlen)) = 0) (hOrderH : Pasta.p • params.h.toWeierstrass hv.2.1 = 0) : (commitBlindedAffine params vFold (r1 + r * r2)).toWeierstrass (commitBlindedAffine_isOnCurve params vFold (r1 + r * r2) hv (hfold_sz ▸ hlen) (hfold_sz ▸ hUS)) = (commitBlindedAffine params v1 r1).toWeierstrass (commitBlindedAffine_isOnCurve params v1 r1 hv hlen hUS) + r.toNat • (commitBlindedAffine params v2 r2).toWeierstrass (commitBlindedAffine_isOnCurve params v2 r2 hv (heq ▸ hlen) (heq ▸ hUS)) := Vesta.msmModel.commitBlindedAffine_homomorphic params v1 v2 vFold r1 r2 r hv heq hfold_sz hfold_get hlen hUS hOrderG hOrderH
theorem commitBlindedAffine_homomorphic_affine (params : GeneratorParams) (v1 v2 vFold : Array PallasFp) (r1 r2 r : PallasFp) (hv : params.Valid) (heq : v1.size = v2.size) (hfold_sz : vFold.size = v1.size) (hfold_get : ∀ i (hi : i < v1.size), vFold[i]'(hfold_sz ▸ hi) = v1[i] + r * v2[i]'(heq ▸ hi)) (hlen : v1.size ≤ params.gens.size) (hUS : v1.size * 64 < USize.size) (hOrderG : ∀ i (hi : i < v1.size), Pasta.p • (params.gens[i]'(lt_of_lt_of_le hi hlen)).toWeierstrass (hv.1 i (lt_of_lt_of_le hi hlen)) = 0) (hOrderH : Pasta.p • params.h.toWeierstrass hv.2.1 = 0) : commitBlindedAffine params vFold (r1 + r * r2) = ((commitBlindedAffine params v1 r1).toJacobian.add ((commitBlindedAffine params v2 r2).scalarMul r)).toAffine := Vesta.msmModel.commitBlindedAffine_homomorphic_affine params v1 v2 vFold r1 r2 r hv heq hfold_sz hfold_get hlen hUS hOrderG hOrderH
theorem commitBlindedAffine_homomorphic_of_order (params : GeneratorParams) (v1 v2 vFold : Array PallasFp) (r1 r2 r : PallasFp) (hv : params.Valid) (heq : v1.size = v2.size) (hfold_sz : vFold.size = v1.size) (hfold_get : ∀ i (hi : i < v1.size), vFold[i]'(hfold_sz ▸ hi) = v1[i] + r * v2[i]'(heq ▸ hi)) (hlen : v1.size ≤ params.gens.size) (hUS : v1.size * 64 < USize.size) (hOrder : ∀ P : (shortWeierstrass Vesta.b).toAffine.Point, Pasta.p • P = 0) : (commitBlindedAffine params vFold (r1 + r * r2)).toWeierstrass (commitBlindedAffine_isOnCurve params vFold (r1 + r * r2) hv (hfold_sz ▸ hlen) (hfold_sz ▸ hUS)) = (commitBlindedAffine params v1 r1).toWeierstrass (commitBlindedAffine_isOnCurve params v1 r1 hv hlen hUS) + r.toNat • (commitBlindedAffine params v2 r2).toWeierstrass (commitBlindedAffine_isOnCurve params v2 r2 hv (heq ▸ hlen) (heq ▸ hUS)) := commitBlindedAffine_homomorphic params v1 v2 vFold r1 r2 r hv heq hfold_sz hfold_get hlen hUS (fun _ _ => hOrder _) (hOrder _)
theorem commitChecked_eq (params : GeneratorParams) (vals : Array PallasFp) (hv : params.Valid) (hlen : vals.size ≤ params.gens.size) : commitChecked params vals = .ok (commit params vals) := Vesta.msmModel.commitChecked_eq params vals hv hlen
theorem commitBlindedChecked_eq (params : GeneratorParams) (vals : Array PallasFp) (r : PallasFp) (hv : params.Valid) (hlen : vals.size ≤ params.gens.size) : commitBlindedChecked params vals r = .ok (commitBlinded params vals r) := Vesta.msmModel.commitBlindedChecked_eq params vals r hv hlen
theorem commitAffineChecked_eq (params : GeneratorParams) (vals : Array PallasFp) (hv : params.Valid) (hlen : vals.size ≤ params.gens.size) : commitAffineChecked params vals = .ok (commitAffine params vals) := Vesta.msmModel.commitAffineChecked_eq params vals hv hlen
theorem commitBlindedAffineChecked_eq (params : GeneratorParams) (vals : Array PallasFp) (r : PallasFp) (hv : params.Valid) (hlen : vals.size ≤ params.gens.size) : commitBlindedAffineChecked params vals r = .ok (commitBlindedAffine params vals r) := Vesta.msmModel.commitBlindedAffineChecked_eq params vals r hv hlen

end Vesta

end Lurk
