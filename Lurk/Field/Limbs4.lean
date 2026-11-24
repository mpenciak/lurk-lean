module

/-!
# 4-limb `UInt64` arithmetic and CIOS Montgomery multiplication

Fixed-width 256-bit unsigned integer arithmetic (`Limbs4`, four little-endian `UInt64` words)
and constant-modulus modular / Montgomery arithmetic for 255-bit primes (`m < 2^255`, which covers
both Pasta primes `Pasta.p` and `Pasta.q`).

## Trusted `@[extern]` boundary

This module uses a single `@[extern]` primitive, `mulHi`, which computes the upper 64 bits of a
`64 × 64 → 128`-bit unsigned product via GCC/Clang's `__uint128_t`. Its Lean fallback body is
`UInt64.ofNat ((a.toNat * b.toNat) >>> 64)`, matching the C implementation bit-for-bit on all
inputs. Every other operation (`adc`, `sbb`, `mac`, `addMod`, `subMod`, `negMod`, `montMul`,
`montReduce`, `montPow`) is pure Lean.
-/

@[expose] public section

namespace Lurk.Limbs4

/-! ## Word-level 64-bit primitives -/

/-- Upper 64 bits of the 128-bit unsigned product `a * b`. -/
@[extern c inline "((uint64_t)(((__uint128_t)(#1) * (__uint128_t)(#2)) >> 64))"]
def mulHi (a b : UInt64) : UInt64 :=
  UInt64.ofNat ((a.toNat * b.toNat) >>> 64)

/-- Add with carry: returns `(lo, co)` with `a + b + c = lo + co * 2^64`. -/
@[inline] def adc (a b c : UInt64) : UInt64 × UInt64 :=
  let s1 := a + b
  let c1 : UInt64 := (decide (s1 < a)).toUInt64
  let s2 := s1 + c
  let c2 : UInt64 := (decide (s2 < s1)).toUInt64
  (s2, c1 + c2)

/-- Subtract with borrow: returns `(lo, bo)` with `a + bo * 2^64 = b + borrow + lo`. -/
@[inline] def sbb (a b borrow : UInt64) : UInt64 × UInt64 :=
  let d1 := a - b
  let b1 : UInt64 := (decide (a < b)).toUInt64
  let d2 := d1 - borrow
  let b2 : UInt64 := (decide (d1 < borrow)).toUInt64
  (d2, b1 + b2)

/-- Multiply-accumulate: returns `(lo, hi)` with `acc + a * b + carry = lo + hi * 2^64`. -/
@[inline] def mac (acc a b carry : UInt64) : UInt64 × UInt64 :=
  let lo := a * b
  let hi := mulHi a b
  let (s1, c1) := adc acc lo carry
  (s1, hi + c1)

/-! ### Word-level specifications -/

theorem mulHi_toNat (a b : UInt64) :
    (mulHi a b).toNat = (a.toNat * b.toNat) / 2 ^ 64 := by
  have ha := a.toNat_lt_size
  have hb := b.toNat_lt_size
  have hsz : UInt64.size = 2 ^ 64 := rfl
  rw [hsz] at ha hb
  have hprod : a.toNat * b.toNat < 2 ^ 64 * 2 ^ 64 := Nat.mul_lt_mul'' ha hb
  have hdiv : a.toNat * b.toNat / 2 ^ 64 < 2 ^ 64 := by
    exact (Nat.div_lt_iff_lt_mul (by decide : 0 < 2 ^ 64)).mpr hprod
  unfold mulHi
  rw [UInt64.toNat_ofNat', Nat.shiftRight_eq_div_pow, Nat.mod_eq_of_lt (by simpa [hsz] using hdiv)]

theorem mul_split (a b : UInt64) :
    a.toNat * b.toNat = (a * b).toNat + (mulHi a b).toNat * 2 ^ 64 := by
  rw [UInt64.toNat_mul, mulHi_toNat]
  have := Nat.div_add_mod (a.toNat * b.toNat) (2 ^ 64)
  omega

theorem adc_spec (a b c : UInt64) :
    a.toNat + b.toNat + c.toNat = (adc a b c).1.toNat + (adc a b c).2.toNat * 2 ^ 64 := by
  unfold adc
  have ha := a.toNat_lt_size
  have hb := b.toNat_lt_size
  have hc := c.toNat_lt_size
  have hsz : UInt64.size = 2 ^ 64 := rfl
  rw [hsz] at ha hb hc
  simp only [UInt64.toNat_add, UInt64.lt_iff_toNat_lt, Bool.toUInt64]
  split <;> split <;> simp_all <;> omega

theorem adc_carry_le_one (a b c : UInt64) (hc : c.toNat ≤ 1) :
    (adc a b c).2.toNat ≤ 1 := by
  have h := adc_spec a b c
  have ha := a.toNat_lt_size
  have hb := b.toNat_lt_size
  have hsz : UInt64.size = 2 ^ 64 := rfl
  rw [hsz] at ha hb
  omega

theorem sbb_spec (a b borrow : UInt64) :
    a.toNat + (sbb a b borrow).2.toNat * 2 ^ 64 =
      b.toNat + borrow.toNat + (sbb a b borrow).1.toNat := by
  unfold sbb
  have ha := a.toNat_lt_size
  have hb := b.toNat_lt_size
  have hbr := borrow.toNat_lt_size
  have hsz : UInt64.size = 2 ^ 64 := rfl
  rw [hsz] at ha hb hbr
  simp only [UInt64.toNat_sub, UInt64.toNat_add, UInt64.lt_iff_toNat_lt, Bool.toUInt64]
  split <;> split <;> simp_all <;> omega

theorem sbb_borrow_le_one (a b borrow : UInt64) (hbr : borrow.toNat ≤ 1) :
    (sbb a b borrow).2.toNat ≤ 1 := by
  have h := sbb_spec a b borrow
  have ha := a.toNat_lt_size
  have hb := b.toNat_lt_size
  have hd := (sbb a b borrow).1.toNat_lt_size
  have hsz : UInt64.size = 2 ^ 64 := rfl
  rw [hsz] at ha hb hd
  omega

theorem mac_spec (acc a b carry : UInt64) :
    acc.toNat + a.toNat * b.toNat + carry.toNat =
      (mac acc a b carry).1.toNat + (mac acc a b carry).2.toNat * 2 ^ 64 := by
  unfold mac
  dsimp only
  have hmul := mul_split a b
  have hadc := adc_spec acc (a * b) carry
  have hacc := acc.toNat_lt_size
  have ha := a.toNat_lt_size
  have hb := b.toNat_lt_size
  have hc := carry.toNat_lt_size
  have hsz : UInt64.size = 2 ^ 64 := rfl
  rw [hsz] at hacc ha hb hc
  have hprod : a.toNat * b.toNat ≤ (2 ^ 64 - 1) * (2 ^ 64 - 1) :=
    Nat.mul_le_mul (Nat.le_sub_one_of_lt ha) (Nat.le_sub_one_of_lt hb)
  have htotal : acc.toNat + a.toNat * b.toNat + carry.toNat < 2 ^ 64 * 2 ^ 64 := by
    have : (2 ^ 64 - 1) + (2 ^ 64 - 1) * (2 ^ 64 - 1) + (2 ^ 64 - 1) < 2 ^ 64 * 2 ^ 64 := by
      decide
    omega
  have hsum_eq :
      acc.toNat + a.toNat * b.toNat + carry.toNat =
        (adc acc (a * b) carry).1.toNat +
          ((mulHi a b).toNat + (adc acc (a * b) carry).2.toNat) * 2 ^ 64 := by
    rw [Nat.add_mul]
    omega
  have hhi_lt : (mulHi a b).toNat + (adc acc (a * b) carry).2.toNat < 2 ^ 64 := by
    have h1 : ((mulHi a b).toNat + (adc acc (a * b) carry).2.toNat) * 2 ^ 64 < 2 ^ 64 * 2 ^ 64 := by
      omega
    exact Nat.lt_of_mul_lt_mul_right h1
  rw [UInt64.toNat_add, Nat.mod_eq_of_lt hhi_lt]
  exact hsum_eq

end Lurk.Limbs4

namespace Lurk

/-! ## 4-limb 256-bit unsigned integer -/

/-- A 256-bit unsigned integer stored as four little-endian `UInt64` limbs. -/
structure Limbs4 where
  l0 : UInt64
  l1 : UInt64
  l2 : UInt64
  l3 : UInt64
  deriving DecidableEq, Repr, Inhabited

namespace Limbs4

/-- The constant `0` as a 4-limb integer. -/
def zero : Limbs4 := ⟨0, 0, 0, 0⟩

/-- The constant `1` as a 4-limb integer. -/
def one : Limbs4 := ⟨1, 0, 0, 0⟩

/-- Convert a 4-limb little-endian integer to `Nat`. -/
@[inline] def toNat (x : Limbs4) : Nat :=
  x.l0.toNat + x.l1.toNat * 2 ^ 64 + x.l2.toNat * 2 ^ 128 + x.l3.toNat * 2 ^ 192

/-- Convert a `Nat` to `Limbs4` (mod `2^256`). -/
@[inline] def ofNat (n : Nat) : Limbs4 :=
  ⟨UInt64.ofNat n, UInt64.ofNat (n >>> 64), UInt64.ofNat (n >>> 128), UInt64.ofNat (n >>> 192)⟩

/-- Strict unsigned comparison `a < b`. -/
@[inline] def lt (a b : Limbs4) : Bool :=
  if a.l3 != b.l3 then a.l3 < b.l3
  else if a.l2 != b.l2 then a.l2 < b.l2
  else if a.l1 != b.l1 then a.l1 < b.l1
  else a.l0 < b.l0

/-- Non-strict unsigned comparison `a ≤ b`. -/
@[inline] def le (a b : Limbs4) : Bool :=
  !lt b a

theorem toNat_zero : zero.toNat = 0 := by
  decide

theorem toNat_one : one.toNat = 1 := by
  decide

theorem toNat_lt (x : Limbs4) : x.toNat < 2 ^ 256 := by
  unfold toNat
  have h0 := x.l0.toNat_lt_size
  have h1 := x.l1.toNat_lt_size
  have h2 := x.l2.toNat_lt_size
  have h3 := x.l3.toNat_lt_size
  have hsz : UInt64.size = 2 ^ 64 := rfl
  rw [hsz] at h0 h1 h2 h3
  omega

theorem toNat_ofNat (n : Nat) : (ofNat n).toNat = n % 2 ^ 256 := by
  unfold ofNat toNat
  simp only [UInt64.toNat_ofNat', Nat.shiftRight_eq_div_pow]
  omega

theorem toNat_ofNat_of_lt {n : Nat} (hn : n < 2 ^ 256) : (ofNat n).toNat = n := by
  rw [toNat_ofNat, Nat.mod_eq_of_lt hn]

theorem lt_iff (a b : Limbs4) : lt a b = true ↔ a.toNat < b.toNat := by
  unfold lt toNat
  have ha0 := a.l0.toNat_lt_size; have ha1 := a.l1.toNat_lt_size
  have ha2 := a.l2.toNat_lt_size; have ha3 := a.l3.toNat_lt_size
  have hb0 := b.l0.toNat_lt_size; have hb1 := b.l1.toNat_lt_size
  have hb2 := b.l2.toNat_lt_size; have hb3 := b.l3.toNat_lt_size
  have hsz : UInt64.size = 2 ^ 64 := rfl
  rw [hsz] at ha0 ha1 ha2 ha3 hb0 hb1 hb2 hb3
  simp only [bne_iff_ne, ne_eq, UInt64.lt_iff_toNat_lt, ← UInt64.toNat_inj]
  split
  · simp; omega
  · split
    · simp; omega
    · split
      · simp; omega
      · simp; omega

theorem le_iff (a b : Limbs4) : le a b = true ↔ a.toNat ≤ b.toNat := by
  unfold le
  simp only [Bool.not_eq_true', Bool.eq_false_iff, ne_eq, lt_iff]
  omega

/-! ## Multi-limb addition, subtraction, and modular arithmetic -/

/-- 4-limb addition returning `(sum, carry)` with `a + b = sum + carry * 2^256`. -/
@[inline] def addWithCarry (a b : Limbs4) : Limbs4 × UInt64 :=
  let (r0, c0) := adc a.l0 b.l0 0
  let (r1, c1) := adc a.l1 b.l1 c0
  let (r2, c2) := adc a.l2 b.l2 c1
  let (r3, c3) := adc a.l3 b.l3 c2
  (⟨r0, r1, r2, r3⟩, c3)

/-- 4-limb subtraction returning `(diff, borrow)` with `a + borrow * 2^256 = b + diff`. -/
@[inline] def subWithBorrow (a b : Limbs4) : Limbs4 × UInt64 :=
  let (r0, b0) := sbb a.l0 b.l0 0
  let (r1, b1) := sbb a.l1 b.l1 b0
  let (r2, b2) := sbb a.l2 b.l2 b1
  let (r3, b3) := sbb a.l3 b.l3 b2
  (⟨r0, r1, r2, r3⟩, b3)

theorem addWithCarry_spec (a b : Limbs4) :
    a.toNat + b.toNat = (addWithCarry a b).1.toNat + (addWithCarry a b).2.toNat * 2 ^ 256 := by
  unfold addWithCarry toNat
  dsimp only
  have h0 := adc_spec a.l0 b.l0 0
  have h1 := adc_spec a.l1 b.l1 (adc a.l0 b.l0 0).2
  have h2 := adc_spec a.l2 b.l2 (adc a.l1 b.l1 (adc a.l0 b.l0 0).2).2
  have h3 := adc_spec a.l3 b.l3 (adc a.l2 b.l2 (adc a.l1 b.l1 (adc a.l0 b.l0 0).2).2).2
  change a.l0.toNat + b.l0.toNat + 0 = _ at h0
  omega

theorem subWithBorrow_spec (a b : Limbs4) :
    a.toNat + (subWithBorrow a b).2.toNat * 2 ^ 256 =
      b.toNat + (subWithBorrow a b).1.toNat := by
  unfold subWithBorrow toNat
  dsimp only
  have h0 := sbb_spec a.l0 b.l0 0
  have h1 := sbb_spec a.l1 b.l1 (sbb a.l0 b.l0 0).2
  have h2 := sbb_spec a.l2 b.l2 (sbb a.l1 b.l1 (sbb a.l0 b.l0 0).2).2
  have h3 := sbb_spec a.l3 b.l3 (sbb a.l2 b.l2 (sbb a.l1 b.l1 (sbb a.l0 b.l0 0).2).2).2
  change a.l0.toNat + _ = b.l0.toNat + 0 + _ at h0
  omega

private theorem uint64_select_zero (d x : UInt64) :
    (d &&& ~~~(0 - (0 : UInt64))) ||| (x &&& (0 - (0 : UInt64))) = d := by
  apply UInt64.eq_of_toBitVec_eq
  change (d.toBitVec &&& ~~~(0#64 - 0#64)) ||| (x.toBitVec &&& (0#64 - 0#64)) = d.toBitVec
  have h1 : ~~~(0#64 - 0#64) = BitVec.allOnes 64 := rfl
  have h0 : (0#64 - 0#64) = 0#64 := rfl
  rw [h1, h0, BitVec.and_allOnes, BitVec.and_zero, BitVec.or_zero]

private theorem uint64_select_one (d x : UInt64) :
    (d &&& ~~~(0 - (1 : UInt64))) ||| (x &&& (0 - (1 : UInt64))) = x := by
  apply UInt64.eq_of_toBitVec_eq
  change (d.toBitVec &&& ~~~(0#64 - 1#64)) ||| (x.toBitVec &&& (0#64 - 1#64)) = x.toBitVec
  have h1 : (0#64 - 1#64) = BitVec.allOnes 64 := rfl
  have h0 : ~~~(0#64 - 1#64) = 0#64 := rfl
  rw [h0, h1, BitVec.and_zero, BitVec.and_allOnes, BitVec.zero_or]

private theorem uint64_and_mask_zero (x : UInt64) : x &&& (0 - (0 : UInt64)) = 0 := by
  apply UInt64.eq_of_toBitVec_eq
  change x.toBitVec &&& (0#64 - 0#64) = 0#64
  simp

private theorem uint64_and_mask_one (x : UInt64) : x &&& (0 - (1 : UInt64)) = x := by
  apply UInt64.eq_of_toBitVec_eq
  change x.toBitVec &&& (0#64 - 1#64) = x.toBitVec
  have h1 : (0#64 - 1#64) = BitVec.allOnes 64 := rfl
  rw [h1, BitVec.and_allOnes]

/-- Branchless conditional subtraction: if `x ≥ m` then `x - m` else `x`.
Avoids `if` returning `Limbs4` so Lean's LCNF compiler keeps all 4 limbs unboxed in registers
with zero heap allocations. -/
@[inline] def condSub (m x : Limbs4) : Limbs4 :=
  let (d0, b0) := sbb x.l0 m.l0 0
  let (d1, b1) := sbb x.l1 m.l1 b0
  let (d2, b2) := sbb x.l2 m.l2 b1
  let (d3, b3) := sbb x.l3 m.l3 b2
  let mask := 0 - b3
  let invMask := ~~~mask
  ⟨(d0 &&& invMask) ||| (x.l0 &&& mask),
   (d1 &&& invMask) ||| (x.l1 &&& mask),
   (d2 &&& invMask) ||| (x.l2 &&& mask),
   (d3 &&& invMask) ||| (x.l3 &&& mask)⟩

theorem condSub_toNat (m x : Limbs4) :
    (condSub m x).toNat = if x.toNat < m.toNat then x.toNat else x.toNat - m.toNat := by
  unfold condSub
  have hspec := subWithBorrow_spec x m
  have hb0 : (sbb x.l0 m.l0 0).2.toNat ≤ 1 := sbb_borrow_le_one _ _ _ (by decide)
  have hb1 : (sbb x.l1 m.l1 (sbb x.l0 m.l0 0).2).2.toNat ≤ 1 := sbb_borrow_le_one _ _ _ hb0
  have hb2 : (sbb x.l2 m.l2 (sbb x.l1 m.l1 (sbb x.l0 m.l0 0).2).2).2.toNat ≤ 1 :=
    sbb_borrow_le_one _ _ _ hb1
  have hb3 : (subWithBorrow x m).2.toNat ≤ 1 := sbb_borrow_le_one _ _ _ hb2
  have hx := x.toNat_lt
  have hm := m.toNat_lt
  have hd := (subWithBorrow x m).1.toNat_lt
  have hx_eta : (⟨x.l0, x.l1, x.l2, x.l3⟩ : Limbs4) = x := by cases x; rfl
  dsimp only
  rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hb3 with hbr0 | hbr1
  · have hbeq : (sbb x.l3 m.l3 (sbb x.l2 m.l2 (sbb x.l1 m.l1 (sbb x.l0 m.l0 0).2).2).2).2 = 0 :=
      UInt64.toNat_inj.mp hbr0
    rw [hbeq, uint64_select_zero, uint64_select_zero, uint64_select_zero, uint64_select_zero]
    rw [hbr0] at hspec
    change (subWithBorrow x m).1.toNat = _
    split <;> omega
  · have hbeq : (sbb x.l3 m.l3 (sbb x.l2 m.l2 (sbb x.l1 m.l1 (sbb x.l0 m.l0 0).2).2).2).2 = 1 :=
      UInt64.toNat_inj.mp hbr1
    rw [hbeq, uint64_select_one, uint64_select_one, uint64_select_one, uint64_select_one, hx_eta]
    rw [hbr1] at hspec
    split <;> omega

theorem condSub_toNat_lt {m x : Limbs4} (hx : x.toNat < 2 * m.toNat) :
    (condSub m x).toNat < m.toNat := by
  rw [condSub_toNat]
  split <;> omega

/-- Modular addition `(a + b) mod m`, assuming `a, b < m < 2^255`. -/
@[inline] def addMod (m a b : Limbs4) : Limbs4 :=
  let (s, _) := addWithCarry a b
  condSub m s

theorem addMod_toNat {m a b : Limbs4} (hm : m.toNat < 2 ^ 255)
    (ha : a.toNat < m.toNat) (hb : b.toNat < m.toNat) :
    (addMod m a b).toNat = (a.toNat + b.toNat) % m.toNat := by
  unfold addMod
  dsimp only
  have hadd := addWithCarry_spec a b
  have hs_eq : (addWithCarry a b).1.toNat = a.toNat + b.toNat := by omega
  rw [condSub_toNat, hs_eq]
  split
  · exact (Nat.mod_eq_of_lt ‹_›).symm
  · have hge : m.toNat ≤ a.toNat + b.toNat := by omega
    have hlt : a.toNat + b.toNat - m.toNat < m.toNat := by omega
    rw [Nat.mod_eq_sub_mod hge, Nat.mod_eq_of_lt hlt]

theorem addMod_toNat_lt {m a b : Limbs4} (hm : m.toNat < 2 ^ 255)
    (ha : a.toNat < m.toNat) (hb : b.toNat < m.toNat) :
    (addMod m a b).toNat < m.toNat := by
  rw [addMod_toNat hm ha hb]
  exact Nat.mod_lt _ (by omega)

/-- Branchless modular subtraction `(a - b) mod m`, assuming `a, b < m`.
Avoids `if` returning `Limbs4` so Lean's LCNF compiler keeps all 4 limbs unboxed in registers. -/
@[inline] def subMod (m a b : Limbs4) : Limbs4 :=
  let (d, borrow) := subWithBorrow a b
  let mask := 0 - borrow
  let (r0, c0) := adc d.l0 (m.l0 &&& mask) 0
  let (r1, c1) := adc d.l1 (m.l1 &&& mask) c0
  let (r2, c2) := adc d.l2 (m.l2 &&& mask) c1
  let (r3, _) := adc d.l3 (m.l3 &&& mask) c2
  ⟨r0, r1, r2, r3⟩

theorem subMod_toNat {m a b : Limbs4} (ha : a.toNat < m.toNat) (hb : b.toNat < m.toNat) :
    (subMod m a b).toNat = (a.toNat + (m.toNat - b.toNat)) % m.toNat := by
  unfold subMod
  dsimp only
  have hsub := subWithBorrow_spec a b
  have hb0 : (sbb a.l0 b.l0 0).2.toNat ≤ 1 := sbb_borrow_le_one _ _ _ (by decide)
  have hb1 : (sbb a.l1 b.l1 (sbb a.l0 b.l0 0).2).2.toNat ≤ 1 := sbb_borrow_le_one _ _ _ hb0
  have hb2 : (sbb a.l2 b.l2 (sbb a.l1 b.l1 (sbb a.l0 b.l0 0).2).2).2.toNat ≤ 1 :=
    sbb_borrow_le_one _ _ _ hb1
  have hb3 : (subWithBorrow a b).2.toNat ≤ 1 := sbb_borrow_le_one _ _ _ hb2
  have hd := (subWithBorrow a b).1.toNat_lt
  have hm := m.toNat_lt
  rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hb3 with hbr0 | hbr1
  · have hbeq : (subWithBorrow a b).2 = 0 := UInt64.toNat_inj.mp hbr0
    rw [hbeq, uint64_and_mask_zero, uint64_and_mask_zero, uint64_and_mask_zero, uint64_and_mask_zero]
    have hadd := addWithCarry_spec (subWithBorrow a b).1 zero
    have hres : (⟨(adc (subWithBorrow a b).1.l0 0 0).1,
      (adc (subWithBorrow a b).1.l1 0 (adc (subWithBorrow a b).1.l0 0 0).2).1,
      (adc (subWithBorrow a b).1.l2 0 (adc (subWithBorrow a b).1.l1 0 (adc (subWithBorrow a b).1.l0 0 0).2).2).1,
      (adc (subWithBorrow a b).1.l3 0 (adc (subWithBorrow a b).1.l2 0 (adc (subWithBorrow a b).1.l1 0 (adc (subWithBorrow a b).1.l0 0 0).2).2).2).1⟩ : Limbs4) =
      (addWithCarry (subWithBorrow a b).1 zero).1 := rfl
    rw [hres]
    rw [toNat_zero, Nat.add_zero] at hadd
    have hc0 : (addWithCarry (subWithBorrow a b).1 zero).2.toNat = 0 := by omega
    rw [hc0, Nat.zero_mul, Nat.add_zero] at hadd
    rw [← hadd]
    rw [hbr0] at hsub
    have hge : b.toNat ≤ a.toNat := by omega
    have h1 : a.toNat + (m.toNat - b.toNat) = (a.toNat - b.toNat) + m.toNat := by
      clear hsub hb0 hb1 hb2 hb3 hd hm hbr0 hbeq hadd hres hc0; omega
    have hlt : a.toNat - b.toNat < m.toNat := by
      clear hsub hb0 hb1 hb2 hb3 hd hm hbr0 hbeq hadd hres hc0 h1; omega
    rw [h1, Nat.add_mod_right, Nat.mod_eq_of_lt hlt]
    omega
  · have hbeq : (subWithBorrow a b).2 = 1 := UInt64.toNat_inj.mp hbr1
    rw [hbeq, uint64_and_mask_one, uint64_and_mask_one, uint64_and_mask_one, uint64_and_mask_one]
    have hres : (⟨(adc (subWithBorrow a b).1.l0 m.l0 0).1,
      (adc (subWithBorrow a b).1.l1 m.l1 (adc (subWithBorrow a b).1.l0 m.l0 0).2).1,
      (adc (subWithBorrow a b).1.l2 m.l2 (adc (subWithBorrow a b).1.l1 m.l1 (adc (subWithBorrow a b).1.l0 m.l0 0).2).2).1,
      (adc (subWithBorrow a b).1.l3 m.l3 (adc (subWithBorrow a b).1.l2 m.l2 (adc (subWithBorrow a b).1.l1 m.l1 (adc (subWithBorrow a b).1.l0 m.l0 0).2).2).2).1⟩ : Limbs4) =
      (addWithCarry (subWithBorrow a b).1 m).1 := rfl
    rw [hres]
    rw [hbr1] at hsub
    have hadd := addWithCarry_spec (subWithBorrow a b).1 m
    have hr_lt := (addWithCarry (subWithBorrow a b).1 m).1.toNat_lt
    have hlt : a.toNat + (m.toNat - b.toNat) < m.toNat := by omega
    rw [Nat.mod_eq_of_lt hlt]
    omega

theorem subMod_toNat_lt {m a b : Limbs4} (ha : a.toNat < m.toNat) (hb : b.toNat < m.toNat) :
    (subMod m a b).toNat < m.toNat := by
  rw [subMod_toNat ha hb]
  exact Nat.mod_lt _ (by omega)

/-- Branchless modular negation `(-a) mod m`, assuming `a < m`.
Avoids `if` returning `Limbs4` so Lean's LCNF compiler keeps all 4 limbs unboxed in registers. -/
@[inline] def negMod (m a : Limbs4) : Limbs4 :=
  let (d, _) := subWithBorrow m a
  let nz := a.l0 ||| a.l1 ||| a.l2 ||| a.l3
  let mask : UInt64 := 0 - (decide (nz != 0)).toUInt64
  ⟨d.l0 &&& mask, d.l1 &&& mask, d.l2 &&& mask, d.l3 &&& mask⟩

theorem negMod_toNat {m a : Limbs4} (ha : a.toNat < m.toNat) :
    (negMod m a).toNat = (m.toNat - a.toNat) % m.toNat := by
  unfold negMod
  dsimp only
  by_cases hnz : (a.l0 ||| a.l1 ||| a.l2 ||| a.l3) = 0
  · have hdec : (decide ((a.l0 ||| a.l1 ||| a.l2 ||| a.l3) != 0)).toUInt64 = 0 := by
      simp [hnz, Bool.toUInt64]
    rw [hdec, uint64_and_mask_zero, uint64_and_mask_zero, uint64_and_mask_zero, uint64_and_mask_zero]
    have hall : a.l0 = 0 ∧ a.l1 = 0 ∧ a.l2 = 0 ∧ a.l3 = 0 := by
      have hbv : a.l0.toBitVec ||| a.l1.toBitVec ||| a.l2.toBitVec ||| a.l3.toBitVec = 0#64 :=
        congrArg UInt64.toBitVec hnz
      simp only [BitVec.or_eq_zero_iff] at hbv
      rcases hbv with ⟨⟨⟨h0, h1⟩, h2⟩, h3⟩
      exact ⟨UInt64.eq_of_toBitVec_eq h0, UInt64.eq_of_toBitVec_eq h1,
             UInt64.eq_of_toBitVec_eq h2, UInt64.eq_of_toBitVec_eq h3⟩
    rcases hall with ⟨hl0, hl1, hl2, hl3⟩
    have ha0 : a.toNat = 0 := by unfold toNat; simp [hl0, hl1, hl2, hl3]
    rw [ha0, Nat.sub_zero, Nat.mod_self]
    decide
  · have hdec : (decide ((a.l0 ||| a.l1 ||| a.l2 ||| a.l3) != 0)).toUInt64 = 1 := by
      simp [hnz, Bool.toUInt64]
    rw [hdec, uint64_and_mask_one, uint64_and_mask_one, uint64_and_mask_one, uint64_and_mask_one]
    have hne : a.toNat ≠ 0 := by
      intro h0
      apply hnz
      unfold toNat at h0
      have : a.l0.toNat = 0 ∧ a.l1.toNat = 0 ∧ a.l2.toNat = 0 ∧ a.l3.toNat = 0 := by omega
      rcases this with ⟨h0, h1, h2, h3⟩
      have hl0 : a.l0 = 0 := UInt64.toNat_inj.mp h0
      have hl1 : a.l1 = 0 := UInt64.toNat_inj.mp h1
      have hl2 : a.l2 = 0 := UInt64.toNat_inj.mp h2
      have hl3 : a.l3 = 0 := UInt64.toNat_inj.mp h3
      simp [hl0, hl1, hl2, hl3]
    have hsub := subWithBorrow_spec m a
    have hd := (subWithBorrow m a).1.toNat_lt
    have hm := m.toNat_lt
    have hbr0 : (subWithBorrow m a).2.toNat = 0 := by omega
    rw [hbr0] at hsub
    have heta : (⟨(subWithBorrow m a).1.l0, (subWithBorrow m a).1.l1,
        (subWithBorrow m a).1.l2, (subWithBorrow m a).1.l3⟩ : Limbs4) = (subWithBorrow m a).1 := by
      cases (subWithBorrow m a).1; rfl
    rw [heta, Nat.mod_eq_of_lt (by omega)]
    omega

theorem negMod_toNat_lt {m a : Limbs4} (ha : a.toNat < m.toNat) :
    (negMod m a).toNat < m.toNat := by
  rw [negMod_toNat ha]
  exact Nat.mod_lt _ (by omega)

/-! ## CIOS Montgomery multiplication and reduction -/

/-- One outer iteration of 4-limb CIOS Montgomery multiplication:
computes `t' = (t + ai * b + k * m) / 2^64` where `k = ((t.l0 + ai * b.l0) * negInv) mod 2^64`.
Requires `t < 2 * m`, `b < m`, and `m < 2^255`, under which `t' < 2 * m` and `c3 + r3 < 2^64`. -/
@[inline] def montMulStep (m : Limbs4) (negInv : UInt64) (t b : Limbs4) (ai : UInt64) : Limbs4 :=
  let (u0, c0) := mac t.l0 ai b.l0 0
  let (u1, c1) := mac t.l1 ai b.l1 c0
  let (u2, c2) := mac t.l2 ai b.l2 c1
  let (u3, c3) := mac t.l3 ai b.l3 c2
  let k := u0 * negInv
  let (_, r0) := mac u0 k m.l0 0
  let (t0, r1) := mac u1 k m.l1 r0
  let (t1, r2) := mac u2 k m.l2 r1
  let (t2, r3) := mac u3 k m.l3 r2
  let t3 := c3 + r3
  ⟨t0, t1, t2, t3⟩

/-- Exact arithmetic identity and bound for one CIOS step. -/
theorem montMulStep_spec {m : Limbs4} {negInv : UInt64} {t b : Limbs4} {ai : UInt64}
    (hm : m.toNat < 2 ^ 255) (ht : t.toNat < 2 * m.toNat) (hb : b.toNat < m.toNat) :
    let u0 := (mac t.l0 ai b.l0 0).1
    let k := u0 * negInv
    let z0 := (mac u0 k m.l0 0).1
    t.toNat + ai.toNat * b.toNat + k.toNat * m.toNat =
      z0.toNat + (montMulStep m negInv t b ai).toNat * 2 ^ 64 ∧
    (montMulStep m negInv t b ai).toNat < 2 * m.toNat := by
  dsimp only
  let p0 := mac t.l0 ai b.l0 0
  let p1 := mac t.l1 ai b.l1 p0.2
  let p2 := mac t.l2 ai b.l2 p1.2
  let p3 := mac t.l3 ai b.l3 p2.2
  let k := p0.1 * negInv
  let q0 := mac p0.1 k m.l0 0
  let q1 := mac p1.1 k m.l1 q0.2
  let q2 := mac p2.1 k m.l2 q1.2
  let q3 := mac p3.1 k m.l3 q2.2
  have hp0 := mac_spec t.l0 ai b.l0 0
  have hp1 := mac_spec t.l1 ai b.l1 p0.2
  have hp2 := mac_spec t.l2 ai b.l2 p1.2
  have hp3 := mac_spec t.l3 ai b.l3 p2.2
  have hq0 := mac_spec p0.1 k m.l0 0
  have hq1 := mac_spec p1.1 k m.l1 q0.2
  have hq2 := mac_spec p2.1 k m.l2 q1.2
  have hq3 := mac_spec p3.1 k m.l3 q2.2
  have hstep1 :
      t.toNat + ai.toNat * b.toNat =
        p0.1.toNat + p1.1.toNat * 2 ^ 64 + p2.1.toNat * 2 ^ 128 +
          p3.1.toNat * 2 ^ 192 + p3.2.toNat * 2 ^ 256 := by
    unfold toNat
    have h0 : t.l0.toNat + ai.toNat * b.l0.toNat = p0.1.toNat + p0.2.toNat * 2 ^ 64 := by
      simpa [p0] using hp0
    have h1 : t.l1.toNat + ai.toNat * b.l1.toNat + p0.2.toNat = p1.1.toNat + p1.2.toNat * 2 ^ 64 := by
      simpa [p1] using hp1
    have h2 : t.l2.toNat + ai.toNat * b.l2.toNat + p1.2.toNat = p2.1.toNat + p2.2.toNat * 2 ^ 64 := by
      simpa [p2] using hp2
    have h3 : t.l3.toNat + ai.toNat * b.l3.toNat + p2.2.toNat = p3.1.toNat + p3.2.toNat * 2 ^ 64 := by
      simpa [p3] using hp3
    have hmul : ai.toNat * (b.l0.toNat + b.l1.toNat * 2 ^ 64 + b.l2.toNat * 2 ^ 128 + b.l3.toNat * 2 ^ 192) =
        ai.toNat * b.l0.toNat + (ai.toNat * b.l1.toNat) * 2 ^ 64 +
          (ai.toNat * b.l2.toNat) * 2 ^ 128 + (ai.toNat * b.l3.toNat) * 2 ^ 192 := by
      simp only [Nat.mul_add, Nat.mul_assoc]
    rw [hmul]
    omega
  have hstep2 :
      (p0.1.toNat + p1.1.toNat * 2 ^ 64 + p2.1.toNat * 2 ^ 128 + p3.1.toNat * 2 ^ 192) +
          k.toNat * m.toNat =
        q0.1.toNat + (q1.1.toNat + q2.1.toNat * 2 ^ 64 + q3.1.toNat * 2 ^ 128 +
          q3.2.toNat * 2 ^ 192) * 2 ^ 64 := by
    unfold toNat
    have h0 : p0.1.toNat + k.toNat * m.l0.toNat = q0.1.toNat + q0.2.toNat * 2 ^ 64 := by
      simpa [q0] using hq0
    have h1 : p1.1.toNat + k.toNat * m.l1.toNat + q0.2.toNat = q1.1.toNat + q1.2.toNat * 2 ^ 64 := by
      simpa [q1] using hq1
    have h2 : p2.1.toNat + k.toNat * m.l2.toNat + q1.2.toNat = q2.1.toNat + q2.2.toNat * 2 ^ 64 := by
      simpa [q2] using hq2
    have h3 : p3.1.toNat + k.toNat * m.l3.toNat + q2.2.toNat = q3.1.toNat + q3.2.toNat * 2 ^ 64 := by
      simpa [q3] using hq3
    have hmul : k.toNat * (m.l0.toNat + m.l1.toNat * 2 ^ 64 + m.l2.toNat * 2 ^ 128 + m.l3.toNat * 2 ^ 192) =
        k.toNat * m.l0.toNat + (k.toNat * m.l1.toNat) * 2 ^ 64 +
          (k.toNat * m.l2.toNat) * 2 ^ 128 + (k.toNat * m.l3.toNat) * 2 ^ 192 := by
      simp only [Nat.mul_add, Nat.mul_assoc]
    rw [hmul]
    omega
  have hcomb :
      t.toNat + ai.toNat * b.toNat + k.toNat * m.toNat =
        q0.1.toNat + (q1.1.toNat + q2.1.toNat * 2 ^ 64 + q3.1.toNat * 2 ^ 128 +
          (p3.2.toNat + q3.2.toNat) * 2 ^ 192) * 2 ^ 64 := by
    omega
  have hai : ai.toNat < 2 ^ 64 := ai.toNat_lt_size
  have hk : k.toNat < 2 ^ 64 := k.toNat_lt_size
  have hbound : t.toNat + ai.toNat * b.toNat + k.toNat * m.toNat < 2 * m.toNat * 2 ^ 64 := by
    have h1 : ai.toNat * b.toNat ≤ (2 ^ 64 - 1) * (m.toNat - 1) :=
      Nat.mul_le_mul (Nat.le_sub_one_of_lt hai) (Nat.le_sub_one_of_lt hb)
    have h2 : k.toNat * m.toNat ≤ (2 ^ 64 - 1) * m.toNat :=
      Nat.mul_le_mul (Nat.le_sub_one_of_lt hk) (Nat.le_refl _)
    have h3 : (2 ^ 64 - 1) * (m.toNat - 1) ≤ (2 ^ 64 - 1) * m.toNat :=
      Nat.mul_le_mul_left _ (Nat.sub_le _ _)
    have h4 : (2 ^ 64 - 1) * m.toNat + (2 ^ 64 - 1) * m.toNat = 2 * ((2 ^ 64 - 1) * m.toNat) := by
      omega
    have h5 : (2 ^ 64 - 1) * m.toNat + m.toNat = 2 ^ 64 * m.toNat := by
      rw [Nat.sub_mul, Nat.one_mul]
      exact Nat.sub_add_cancel (Nat.le_mul_of_pos_left m.toNat (by decide))
    omega
  have htop_lt : p3.2.toNat + q3.2.toNat < 2 ^ 64 := by
    have h1 : (p3.2.toNat + q3.2.toNat) * 2 ^ 256 < 2 * m.toNat * 2 ^ 64 := by
      clear hp0 hp1 hp2 hp3 hq0 hq1 hq2 hq3 hstep1 hstep2 hai hk
      omega
    have h2 : 2 * m.toNat * 2 ^ 64 < 2 ^ 64 * 2 ^ 256 := by
      clear hp0 hp1 hp2 hp3 hq0 hq1 hq2 hq3 hstep1 hstep2 hcomb hai hk hbound h1
      omega
    exact Nat.lt_of_mul_lt_mul_right (Nat.lt_trans h1 h2)
  have hres_toNat :
      (montMulStep m negInv t b ai).toNat =
        q1.1.toNat + q2.1.toNat * 2 ^ 64 + q3.1.toNat * 2 ^ 128 +
          (p3.2.toNat + q3.2.toNat) * 2 ^ 192 := by
    unfold montMulStep toNat
    dsimp only [p0, p1, p2, p3, k, q0, q1, q2, q3]
    rw [UInt64.toNat_add, Nat.mod_eq_of_lt htop_lt]
  refine ⟨?_, ?_⟩
  · rw [hres_toNat]
    exact hcomb
  · rw [hres_toNat]
    omega

/-- 4-limb CIOS Montgomery multiplication: computes `a * b * 2^(-256) mod m`.
Requires `b < m < 2^255` and `(m.l0 * negInv + 1) mod 2^64 = 0`. -/
@[inline] def montMul (m : Limbs4) (negInv : UInt64) (a b : Limbs4) : Limbs4 :=
  let t1 := montMulStep m negInv zero b a.l0
  let t2 := montMulStep m negInv t1 b a.l1
  let t3 := montMulStep m negInv t2 b a.l2
  let t4 := montMulStep m negInv t3 b a.l3
  condSub m t4

theorem montMul_toNat_lt {m : Limbs4} {negInv : UInt64} {a b : Limbs4}
    (hm : m.toNat < 2 ^ 255) (hb : b.toNat < m.toNat) :
    (montMul m negInv a b).toNat < m.toNat := by
  unfold montMul
  have h0 : zero.toNat < 2 * m.toNat := by rw [toNat_zero]; omega
  have h1 := (montMulStep_spec (negInv := negInv) (ai := a.l0) hm h0 hb).2
  have h2 := (montMulStep_spec (negInv := negInv) (ai := a.l1) hm h1 hb).2
  have h3 := (montMulStep_spec (negInv := negInv) (ai := a.l2) hm h2 hb).2
  have h4 := (montMulStep_spec (negInv := negInv) (ai := a.l3) hm h3 hb).2
  exact condSub_toNat_lt h4

/-! ## Dedicated 4-limb squaring and 8-limb Montgomery reduction -/

/-- Exact 512-bit square `a * a = lo + hi * 2^256`, exploiting limb symmetry (10 multiplies
instead of 16). -/
@[inline] def sqrWide (a : Limbs4) : Limbs4 × Limbs4 :=
  -- Off-diagonal products: a0*a1, a0*a2, a0*a3, a1*a2, a1*a3, a2*a3
  let (r1, c) := mac 0 a.l0 a.l1 0
  let (r2, c) := mac 0 a.l0 a.l2 c
  let (r3, r4) := mac 0 a.l0 a.l3 c
  let (r3, c) := mac r3 a.l1 a.l2 0
  let (r4, r5) := mac r4 a.l1 a.l3 c
  let (r5, r6) := mac r5 a.l2 a.l3 0
  -- Double the off-diagonals
  let (r1, c) := adc r1 r1 0
  let (r2, c) := adc r2 r2 c
  let (r3, c) := adc r3 r3 c
  let (r4, c) := adc r4 r4 c
  let (r5, c) := adc r5 r5 c
  let (r6, r7) := adc r6 r6 c
  -- Add diagonal squares a0^2, a1^2, a2^2, a3^2
  let r0 := a.l0 * a.l0
  let c := mulHi a.l0 a.l0
  let (r1, c) := adc r1 c 0
  let (r2, c) := mac r2 a.l1 a.l1 c
  let (r3, c) := adc r3 c 0
  let (r4, c) := mac r4 a.l2 a.l2 c
  let (r5, c) := adc r5 c 0
  let (r6, c) := mac r6 a.l3 a.l3 c
  let r7 := r7 + c
  (⟨r0, r1, r2, r3⟩, ⟨r4, r5, r6, r7⟩)

theorem sqrWide_spec (a : Limbs4) :
    (sqrWide a).1.toNat + (sqrWide a).2.toNat * 2 ^ 256 = a.toNat * a.toNat := by
  unfold sqrWide toNat
  dsimp only
  -- Off-diagonals
  have ho1 := mac_spec 0 a.l0 a.l1 0
  generalize mac 0 a.l0 a.l1 0 = o1 at ho1 ⊢
  have ho2 := mac_spec 0 a.l0 a.l2 o1.2
  generalize mac 0 a.l0 a.l2 o1.2 = o2 at ho2 ⊢
  have ho3 := mac_spec 0 a.l0 a.l3 o2.2
  generalize mac 0 a.l0 a.l3 o2.2 = o3 at ho3 ⊢
  have ho4 := mac_spec o3.1 a.l1 a.l2 0
  generalize mac o3.1 a.l1 a.l2 0 = o4 at ho4 ⊢
  have ho5 := mac_spec o3.2 a.l1 a.l3 o4.2
  generalize mac o3.2 a.l1 a.l3 o4.2 = o5 at ho5 ⊢
  have ho6 := mac_spec o5.2 a.l2 a.l3 0
  generalize mac o5.2 a.l2 a.l3 0 = o6 at ho6 ⊢
  -- Doubling
  have hd1 := adc_spec o1.1 o1.1 0
  generalize adc o1.1 o1.1 0 = d1 at hd1 ⊢
  have hd2 := adc_spec o2.1 o2.1 d1.2
  generalize adc o2.1 o2.1 d1.2 = d2 at hd2 ⊢
  have hd3 := adc_spec o4.1 o4.1 d2.2
  generalize adc o4.1 o4.1 d2.2 = d3 at hd3 ⊢
  have hd4 := adc_spec o5.1 o5.1 d3.2
  generalize adc o5.1 o5.1 d3.2 = d4 at hd4 ⊢
  have hd5 := adc_spec o6.1 o6.1 d4.2
  generalize adc o6.1 o6.1 d4.2 = d5 at hd5 ⊢
  have hd6 := adc_spec o6.2 o6.2 d5.2
  generalize adc o6.2 o6.2 d5.2 = d6 at hd6 ⊢
  -- Diagonals
  have hsq0 := mul_split a.l0 a.l0
  have hs1 := adc_spec d1.1 (mulHi a.l0 a.l0) 0
  generalize adc d1.1 (mulHi a.l0 a.l0) 0 = s1 at hs1 ⊢
  have hs2 := mac_spec d2.1 a.l1 a.l1 s1.2
  generalize mac d2.1 a.l1 a.l1 s1.2 = s2 at hs2 ⊢
  have hs3 := adc_spec d3.1 s2.2 0
  generalize adc d3.1 s2.2 0 = s3 at hs3 ⊢
  have hs4 := mac_spec d4.1 a.l2 a.l2 s3.2
  generalize mac d4.1 a.l2 a.l2 s3.2 = s4 at hs4 ⊢
  have hs5 := adc_spec d5.1 s4.2 0
  generalize adc d5.1 s4.2 0 = s5 at hs5 ⊢
  have hs6 := mac_spec d6.1 a.l3 a.l3 s5.2
  generalize mac d6.1 a.l3 a.l3 s5.2 = s6 at hs6 ⊢
  have h0_zero : (0 : UInt64).toNat = 0 := rfl
  rw [h0_zero] at ho1 ho2 ho3 ho4 ho6 hd1 hs1 hs3 hs5
  have hsum_exact :
      (a.l0 * a.l0).toNat + s1.1.toNat * 2 ^ 64 + s2.1.toNat * 2 ^ 128 + s3.1.toNat * 2 ^ 192 +
      (s4.1.toNat + s5.1.toNat * 2 ^ 64 + s6.1.toNat * 2 ^ 128 + (d6.2.toNat + s6.2.toNat) * 2 ^ 192) * 2 ^ 256 =
      (a.l0.toNat + a.l1.toNat * 2 ^ 64 + a.l2.toNat * 2 ^ 128 + a.l3.toNat * 2 ^ 192) *
      (a.l0.toNat + a.l1.toNat * 2 ^ 64 + a.l2.toNat * 2 ^ 128 + a.l3.toNat * 2 ^ 192) := by
    have hexpand :
        (a.l0.toNat + a.l1.toNat * 2 ^ 64 + a.l2.toNat * 2 ^ 128 + a.l3.toNat * 2 ^ 192) *
        (a.l0.toNat + a.l1.toNat * 2 ^ 64 + a.l2.toNat * 2 ^ 128 + a.l3.toNat * 2 ^ 192) =
        a.l0.toNat * a.l0.toNat +
        2 * (a.l0.toNat * a.l1.toNat) * 2 ^ 64 +
        (a.l1.toNat * a.l1.toNat + 2 * (a.l0.toNat * a.l2.toNat)) * 2 ^ 128 +
        (2 * (a.l0.toNat * a.l3.toNat) + 2 * (a.l1.toNat * a.l2.toNat)) * 2 ^ 192 +
        (a.l2.toNat * a.l2.toNat + 2 * (a.l1.toNat * a.l3.toNat)) * 2 ^ 256 +
        2 * (a.l2.toNat * a.l3.toNat) * 2 ^ 64 * 2 ^ 256 +
        a.l3.toNat * a.l3.toNat * 2 ^ 128 * 2 ^ 256 := by
      have hexp : ∀ x0 x1 x2 x3 : Nat,
          (x0 + x1 * 2 ^ 64 + x2 * 2 ^ 128 + x3 * 2 ^ 192) *
          (x0 + x1 * 2 ^ 64 + x2 * 2 ^ 128 + x3 * 2 ^ 192) =
          x0 * x0 +
          2 * (x0 * x1) * 2 ^ 64 +
          (x1 * x1 + 2 * (x0 * x2)) * 2 ^ 128 +
          (2 * (x0 * x3) + 2 * (x1 * x2)) * 2 ^ 192 +
          (x2 * x2 + 2 * (x1 * x3)) * 2 ^ 256 +
          2 * (x2 * x3) * 2 ^ 64 * 2 ^ 256 +
          x3 * x3 * 2 ^ 128 * 2 ^ 256 := by
        intro x0 x1 x2 x3
        simp only [Nat.add_mul, Nat.mul_add]
        have h10 : x1 * 2 ^ 64 * x0 = x0 * x1 * 2 ^ 64 := by rw [Nat.mul_right_comm, Nat.mul_comm x1 x0]
        have h01 : x0 * (x1 * 2 ^ 64) = x0 * x1 * 2 ^ 64 := (Nat.mul_assoc _ _ _).symm
        have h20 : x2 * 2 ^ 128 * x0 = x0 * x2 * 2 ^ 128 := by rw [Nat.mul_right_comm, Nat.mul_comm x2 x0]
        have h02 : x0 * (x2 * 2 ^ 128) = x0 * x2 * 2 ^ 128 := (Nat.mul_assoc _ _ _).symm
        have h30 : x3 * 2 ^ 192 * x0 = x0 * x3 * 2 ^ 192 := by rw [Nat.mul_right_comm, Nat.mul_comm x3 x0]
        have h03 : x0 * (x3 * 2 ^ 192) = x0 * x3 * 2 ^ 192 := (Nat.mul_assoc _ _ _).symm
        have h11 : x1 * 2 ^ 64 * (x1 * 2 ^ 64) = x1 * x1 * 2 ^ 128 := by
          calc x1 * 2 ^ 64 * (x1 * 2 ^ 64) = (x1 * x1) * (2 ^ 64 * 2 ^ 64) := by ac_rfl
            _ = x1 * x1 * 2 ^ 128 := rfl
        have h12 : x1 * 2 ^ 64 * (x2 * 2 ^ 128) = x1 * x2 * 2 ^ 192 := by
          calc x1 * 2 ^ 64 * (x2 * 2 ^ 128) = (x1 * x2) * (2 ^ 64 * 2 ^ 128) := by ac_rfl
            _ = x1 * x2 * 2 ^ 192 := rfl
        have h21 : x2 * 2 ^ 128 * (x1 * 2 ^ 64) = x1 * x2 * 2 ^ 192 := by
          calc x2 * 2 ^ 128 * (x1 * 2 ^ 64) = (x1 * x2) * (2 ^ 128 * 2 ^ 64) := by ac_rfl
            _ = x1 * x2 * 2 ^ 192 := rfl
        have h13 : x1 * 2 ^ 64 * (x3 * 2 ^ 192) = x1 * x3 * 2 ^ 256 := by
          calc x1 * 2 ^ 64 * (x3 * 2 ^ 192) = (x1 * x3) * (2 ^ 64 * 2 ^ 192) := by ac_rfl
            _ = x1 * x3 * 2 ^ 256 := rfl
        have h31 : x3 * 2 ^ 192 * (x1 * 2 ^ 64) = x1 * x3 * 2 ^ 256 := by
          calc x3 * 2 ^ 192 * (x1 * 2 ^ 64) = (x1 * x3) * (2 ^ 192 * 2 ^ 64) := by ac_rfl
            _ = x1 * x3 * 2 ^ 256 := rfl
        have h22 : x2 * 2 ^ 128 * (x2 * 2 ^ 128) = x2 * x2 * 2 ^ 256 := by
          calc x2 * 2 ^ 128 * (x2 * 2 ^ 128) = (x2 * x2) * (2 ^ 128 * 2 ^ 128) := by ac_rfl
            _ = x2 * x2 * 2 ^ 256 := rfl
        have hp128_192 : 2 ^ 128 * 2 ^ 192 = 2 ^ 64 * 2 ^ 256 := by
          have h192 : 2 ^ 192 = 2 ^ 128 * 2 ^ 64 := rfl
          have h256 : 2 ^ 128 * 2 ^ 128 = 2 ^ 256 := rfl
          rw [h192, ← Nat.mul_assoc, h256, Nat.mul_comm]
        have hp192_192 : 2 ^ 192 * 2 ^ 192 = 2 ^ 128 * 2 ^ 256 := by
          have h192 : 2 ^ 192 = 2 ^ 128 * 2 ^ 64 := rfl
          have h256 : 2 ^ 64 * 2 ^ 192 = 2 ^ 256 := rfl
          rw [h192, Nat.mul_assoc, h256]
        have h23 : x2 * 2 ^ 128 * (x3 * 2 ^ 192) = x2 * x3 * 2 ^ 64 * 2 ^ 256 := by
          calc x2 * 2 ^ 128 * (x3 * 2 ^ 192) = (x2 * x3) * (2 ^ 128 * 2 ^ 192) := by ac_rfl
            _ = (x2 * x3) * (2 ^ 64 * 2 ^ 256) := by rw [hp128_192]
            _ = x2 * x3 * 2 ^ 64 * 2 ^ 256 := by ac_rfl
        have h32 : x3 * 2 ^ 192 * (x2 * 2 ^ 128) = x2 * x3 * 2 ^ 64 * 2 ^ 256 := by
          calc x3 * 2 ^ 192 * (x2 * 2 ^ 128) = (x2 * x3) * (2 ^ 128 * 2 ^ 192) := by ac_rfl
            _ = (x2 * x3) * (2 ^ 64 * 2 ^ 256) := by rw [hp128_192]
            _ = x2 * x3 * 2 ^ 64 * 2 ^ 256 := by ac_rfl
        have h33 : x3 * 2 ^ 192 * (x3 * 2 ^ 192) = x3 * x3 * 2 ^ 128 * 2 ^ 256 := by
          calc x3 * 2 ^ 192 * (x3 * 2 ^ 192) = (x3 * x3) * (2 ^ 192 * 2 ^ 192) := by ac_rfl
            _ = (x3 * x3) * (2 ^ 128 * 2 ^ 256) := by rw [hp192_192]
            _ = x3 * x3 * 2 ^ 128 * 2 ^ 256 := by ac_rfl
        rw [h10, h01, h20, h02, h30, h03, h11, h12, h21, h13, h31, h22, h23, h32, h33]
        omega
      exact hexp a.l0.toNat a.l1.toNat a.l2.toNat a.l3.toNat
    rw [hexpand]
    omega
  have ha_lt : a.l0.toNat + a.l1.toNat * 2 ^ 64 + a.l2.toNat * 2 ^ 128 + a.l3.toNat * 2 ^ 192 < 2 ^ 256 := by
    have h0 := a.l0.toNat_lt_size; have h1 := a.l1.toNat_lt_size
    have h2 := a.l2.toNat_lt_size; have h3 := a.l3.toNat_lt_size
    have hsz : UInt64.size = 2 ^ 64 := rfl
    rw [hsz] at h0 h1 h2 h3
    omega
  have ha2_lt : (a.l0.toNat + a.l1.toNat * 2 ^ 64 + a.l2.toNat * 2 ^ 128 + a.l3.toNat * 2 ^ 192) *
      (a.l0.toNat + a.l1.toNat * 2 ^ 64 + a.l2.toNat * 2 ^ 128 + a.l3.toNat * 2 ^ 192) < 2 ^ 256 * 2 ^ 256 :=
    Nat.mul_lt_mul'' ha_lt ha_lt
  have htop_lt : d6.2.toNat + s6.2.toNat < 2 ^ 64 := by
    have h1 : (d6.2.toNat + s6.2.toNat) * (2 ^ 192 * 2 ^ 256) < 2 ^ 64 * (2 ^ 192 * 2 ^ 256) := by
      clear ho1 ho2 ho3 ho4 ho5 ho6 hd1 hd2 hd3 hd4 hd5 hd6 hsq0 hs1 hs2 hs3 hs4 hs5 hs6 ha_lt
      omega
    exact Nat.lt_of_mul_lt_mul_right h1
  rw [UInt64.toNat_add, Nat.mod_eq_of_lt htop_lt]
  exact hsum_exact

/-- One step of 8-limb Montgomery reduction: eliminates `r0` using `k = r0 * negInv`, returning
`(r1', r2', r3', r4', carryOut)`. -/
@[inline] def montReduceWideStep (m : Limbs4) (negInv : UInt64)
    (r0 r1 r2 r3 r4 carryIn : UInt64) : UInt64 × UInt64 × UInt64 × UInt64 × UInt64 :=
  let k := r0 * negInv
  let (_, c0) := mac r0 k m.l0 0
  let (u1, c1) := mac r1 k m.l1 c0
  let (u2, c2) := mac r2 k m.l2 c1
  let (u3, c3) := mac r3 k m.l3 c2
  let (u4, c4) := adc r4 c3 carryIn
  (u1, u2, u3, u4, c4)

theorem montReduceWideStep_spec (m : Limbs4) (negInv r0 r1 r2 r3 r4 carryIn : UInt64) :
    let k := r0 * negInv
    let z0 := (mac r0 k m.l0 0).1
    let res := montReduceWideStep m negInv r0 r1 r2 r3 r4 carryIn
    r0.toNat + r1.toNat * 2 ^ 64 + r2.toNat * 2 ^ 128 + r3.toNat * 2 ^ 192 +
      (r4.toNat + carryIn.toNat) * 2 ^ 256 + k.toNat * m.toNat =
      z0.toNat + (res.1.toNat + res.2.1.toNat * 2 ^ 64 + res.2.2.1.toNat * 2 ^ 128 +
        res.2.2.2.1.toNat * 2 ^ 192 + res.2.2.2.2.toNat * 2 ^ 256) * 2 ^ 64 := by
  dsimp only
  unfold montReduceWideStep toNat
  dsimp only
  let k := r0 * negInv
  let q0 := mac r0 k m.l0 0
  let q1 := mac r1 k m.l1 q0.2
  let q2 := mac r2 k m.l2 q1.2
  let q3 := mac r3 k m.l3 q2.2
  let q4 := adc r4 q3.2 carryIn
  have h0 : r0.toNat + k.toNat * m.l0.toNat = q0.1.toNat + q0.2.toNat * 2 ^ 64 := by
    simpa [q0] using mac_spec r0 k m.l0 0
  have h1 : r1.toNat + k.toNat * m.l1.toNat + q0.2.toNat = q1.1.toNat + q1.2.toNat * 2 ^ 64 := by
    simpa [q1] using mac_spec r1 k m.l1 q0.2
  have h2 : r2.toNat + k.toNat * m.l2.toNat + q1.2.toNat = q2.1.toNat + q2.2.toNat * 2 ^ 64 := by
    simpa [q2] using mac_spec r2 k m.l2 q1.2
  have h3 : r3.toNat + k.toNat * m.l3.toNat + q2.2.toNat = q3.1.toNat + q3.2.toNat * 2 ^ 64 := by
    simpa [q3] using mac_spec r3 k m.l3 q2.2
  have h4 : r4.toNat + q3.2.toNat + carryIn.toNat = q4.1.toNat + q4.2.toNat * 2 ^ 64 := by
    simpa [q4] using adc_spec r4 q3.2 carryIn
  have hmul : k.toNat * (m.l0.toNat + m.l1.toNat * 2 ^ 64 + m.l2.toNat * 2 ^ 128 + m.l3.toNat * 2 ^ 192) =
      k.toNat * m.l0.toNat + (k.toNat * m.l1.toNat) * 2 ^ 64 +
        (k.toNat * m.l2.toNat) * 2 ^ 128 + (k.toNat * m.l3.toNat) * 2 ^ 192 := by
    simp only [Nat.mul_add, Nat.mul_assoc]
  change r0.toNat + r1.toNat * 2 ^ 64 + r2.toNat * 2 ^ 128 + r3.toNat * 2 ^ 192 +
      (r4.toNat + carryIn.toNat) * 2 ^ 256 +
      k.toNat * (m.l0.toNat + m.l1.toNat * 2 ^ 64 + m.l2.toNat * 2 ^ 128 + m.l3.toNat * 2 ^ 192) =
      q0.1.toNat + (q1.1.toNat + q2.1.toNat * 2 ^ 64 + q3.1.toNat * 2 ^ 128 +
        q4.1.toNat * 2 ^ 192 + q4.2.toNat * 2 ^ 256) * 2 ^ 64
  rw [hmul]
  omega

/-- 8-limb Montgomery reduction: computes `(lo + hi * 2^256) * 2^(-256) mod m` assuming
`lo + hi * 2^256 < m * 2^256` and `m < 2^255`. -/
@[inline] def montReduceWide (m : Limbs4) (negInv : UInt64) (lo hi : Limbs4) : Limbs4 :=
  let (a1, a2, a3, a4, c1) := montReduceWideStep m negInv lo.l0 lo.l1 lo.l2 lo.l3 hi.l0 0
  let (b2, b3, b4, b5, c2) := montReduceWideStep m negInv a1 a2 a3 a4 hi.l1 c1
  let (d3, d4, d5, d6, c3) := montReduceWideStep m negInv b2 b3 b4 b5 hi.l2 c2
  let (e4, e5, e6, e7, _)  := montReduceWideStep m negInv d3 d4 d5 d6 hi.l3 c3
  condSub m ⟨e4, e5, e6, e7⟩

theorem montReduceWide_spec {m : Limbs4} {negInv : UInt64} {lo hi : Limbs4}
    (hm : m.toNat < 2 ^ 255) (hbound : lo.toNat + hi.toNat * 2 ^ 256 < m.toNat * 2 ^ 256) :
    let s1 := montReduceWideStep m negInv lo.l0 lo.l1 lo.l2 lo.l3 hi.l0 0
    let s2 := montReduceWideStep m negInv s1.1 s1.2.1 s1.2.2.1 s1.2.2.2.1 hi.l1 s1.2.2.2.2
    let s3 := montReduceWideStep m negInv s2.1 s2.2.1 s2.2.2.1 s2.2.2.2.1 hi.l2 s2.2.2.2.2
    let s4 := montReduceWideStep m negInv s3.1 s3.2.1 s3.2.2.1 s3.2.2.2.1 hi.l3 s3.2.2.2.2
    let k0 := lo.l0 * negInv
    let k1 := s1.1 * negInv
    let k2 := s2.1 * negInv
    let k3 := s3.1 * negInv
    let z0 := (mac lo.l0 k0 m.l0 0).1
    let z1 := (mac s1.1 k1 m.l0 0).1
    let z2 := (mac s2.1 k2 m.l0 0).1
    let z3 := (mac s3.1 k3 m.l0 0).1
    let t : Limbs4 := ⟨s4.1, s4.2.1, s4.2.2.1, s4.2.2.2.1⟩
    lo.toNat + hi.toNat * 2 ^ 256 +
      (k0.toNat + k1.toNat * 2 ^ 64 + k2.toNat * 2 ^ 128 + k3.toNat * 2 ^ 192) * m.toNat =
      z0.toNat + z1.toNat * 2 ^ 64 + z2.toNat * 2 ^ 128 + z3.toNat * 2 ^ 192 +
        t.toNat * 2 ^ 256 ∧
    t.toNat < 2 * m.toNat := by
  dsimp only
  have h1 := montReduceWideStep_spec m negInv lo.l0 lo.l1 lo.l2 lo.l3 hi.l0 0
  dsimp only at h1
  generalize montReduceWideStep m negInv lo.l0 lo.l1 lo.l2 lo.l3 hi.l0 0 = s1 at h1 ⊢
  have h2 := montReduceWideStep_spec m negInv s1.1 s1.2.1 s1.2.2.1 s1.2.2.2.1 hi.l1 s1.2.2.2.2
  dsimp only at h2
  generalize montReduceWideStep m negInv s1.1 s1.2.1 s1.2.2.1 s1.2.2.2.1 hi.l1 s1.2.2.2.2 = s2 at h2 ⊢
  have h3 := montReduceWideStep_spec m negInv s2.1 s2.2.1 s2.2.2.1 s2.2.2.2.1 hi.l2 s2.2.2.2.2
  dsimp only at h3
  generalize montReduceWideStep m negInv s2.1 s2.2.1 s2.2.2.1 s2.2.2.2.1 hi.l2 s2.2.2.2.2 = s3 at h3 ⊢
  have h4 := montReduceWideStep_spec m negInv s3.1 s3.2.1 s3.2.2.1 s3.2.2.2.1 hi.l3 s3.2.2.2.2
  dsimp only at h4
  generalize montReduceWideStep m negInv s3.1 s3.2.1 s3.2.2.1 s3.2.2.2.1 hi.l3 s3.2.2.2.2 = s4 at h4 ⊢
  have h0_zero : (0 : UInt64).toNat = 0 := rfl
  rw [h0_zero] at h1
  let k0 := lo.l0 * negInv
  let k1 := s1.1 * negInv
  let k2 := s2.1 * negInv
  let k3 := s3.1 * negInv
  let t : Limbs4 := ⟨s4.1, s4.2.1, s4.2.2.1, s4.2.2.2.1⟩
  have hcomb :
      lo.toNat + hi.toNat * 2 ^ 256 +
        (k0.toNat + k1.toNat * 2 ^ 64 + k2.toNat * 2 ^ 128 + k3.toNat * 2 ^ 192) * m.toNat =
      (mac lo.l0 k0 m.l0 0).1.toNat + (mac s1.1 k1 m.l0 0).1.toNat * 2 ^ 64 +
        (mac s2.1 k2 m.l0 0).1.toNat * 2 ^ 128 + (mac s3.1 k3 m.l0 0).1.toNat * 2 ^ 192 +
        (t.toNat + s4.2.2.2.2.toNat * 2 ^ 256) * 2 ^ 256 := by
    have hmul :
        (k0.toNat + k1.toNat * 2 ^ 64 + k2.toNat * 2 ^ 128 + k3.toNat * 2 ^ 192) * m.toNat =
        k0.toNat * m.toNat + (k1.toNat * m.toNat) * 2 ^ 64 +
          (k2.toNat * m.toNat) * 2 ^ 128 + (k3.toNat * m.toNat) * 2 ^ 192 := by
      simp only [Nat.add_mul, Nat.mul_right_comm _ _ m.toNat]
    rw [hmul]
    have hlo : lo.toNat = lo.l0.toNat + lo.l1.toNat * 2 ^ 64 + lo.l2.toNat * 2 ^ 128 + lo.l3.toNat * 2 ^ 192 := rfl
    have hhi : hi.toNat = hi.l0.toNat + hi.l1.toNat * 2 ^ 64 + hi.l2.toNat * 2 ^ 128 + hi.l3.toNat * 2 ^ 192 := rfl
    have ht : t.toNat = s4.1.toNat + s4.2.1.toNat * 2 ^ 64 + s4.2.2.1.toNat * 2 ^ 128 + s4.2.2.2.1.toNat * 2 ^ 192 := rfl
    rw [hlo, hhi, ht]
    dsimp only [k0, k1, k2, k3]
    clear hm hbound hlo hhi ht hmul
    have hc12 :
        lo.l0.toNat + lo.l1.toNat * 2 ^ 64 + lo.l2.toNat * 2 ^ 128 + lo.l3.toNat * 2 ^ 192 +
          hi.l0.toNat * 2 ^ 256 + hi.l1.toNat * 2 ^ 320 +
          k0.toNat * m.toNat + (k1.toNat * m.toNat) * 2 ^ 64 =
        (mac lo.l0 k0 m.l0 0).1.toNat + (mac s1.1 k1 m.l0 0).1.toNat * 2 ^ 64 +
          (s2.1.toNat + s2.2.1.toNat * 2 ^ 64 + s2.2.2.1.toNat * 2 ^ 128 +
            s2.2.2.2.1.toNat * 2 ^ 192 + s2.2.2.2.2.toNat * 2 ^ 256) * 2 ^ 128 := by
      dsimp only [k0, k1]; clear h3 h4; omega
    have hc123 :
        lo.l0.toNat + lo.l1.toNat * 2 ^ 64 + lo.l2.toNat * 2 ^ 128 + lo.l3.toNat * 2 ^ 192 +
          hi.l0.toNat * 2 ^ 256 + hi.l1.toNat * 2 ^ 320 + hi.l2.toNat * 2 ^ 384 +
          k0.toNat * m.toNat + (k1.toNat * m.toNat) * 2 ^ 64 + (k2.toNat * m.toNat) * 2 ^ 128 =
        (mac lo.l0 k0 m.l0 0).1.toNat + (mac s1.1 k1 m.l0 0).1.toNat * 2 ^ 64 +
          (mac s2.1 k2 m.l0 0).1.toNat * 2 ^ 128 +
          (s3.1.toNat + s3.2.1.toNat * 2 ^ 64 + s3.2.2.1.toNat * 2 ^ 128 +
            s3.2.2.2.1.toNat * 2 ^ 192 + s3.2.2.2.2.toNat * 2 ^ 256) * 2 ^ 192 := by
      dsimp only [k0, k1, k2] at hc12 ⊢; clear h1 h2 h4; omega
    dsimp only [k0, k1, k2, k3] at hc123 ⊢
    clear h1 h2 h3 hc12
    omega
  have hk0 : k0.toNat < 2 ^ 64 := k0.toNat_lt_size
  have hk1 : k1.toNat < 2 ^ 64 := k1.toNat_lt_size
  have hk2 : k2.toNat < 2 ^ 64 := k2.toNat_lt_size
  have hk3 : k3.toNat < 2 ^ 64 := k3.toNat_lt_size
  have hksum : k0.toNat + k1.toNat * 2 ^ 64 + k2.toNat * 2 ^ 128 + k3.toNat * 2 ^ 192 < 2 ^ 256 := by
    omega
  have hkm : (k0.toNat + k1.toNat * 2 ^ 64 + k2.toNat * 2 ^ 128 + k3.toNat * 2 ^ 192) * m.toNat ≤
      (2 ^ 256 - 1) * m.toNat :=
    Nat.mul_le_mul_right _ (Nat.le_sub_one_of_lt hksum)
  have hkm_lt : (k0.toNat + k1.toNat * 2 ^ 64 + k2.toNat * 2 ^ 128 + k3.toNat * 2 ^ 192) * m.toNat <
      m.toNat * 2 ^ 256 := by
    have h1' : (2 ^ 256 - 1) * m.toNat + m.toNat = 2 ^ 256 * m.toNat := by
      rw [Nat.sub_mul, Nat.one_mul]
      exact Nat.sub_add_cancel (Nat.le_mul_of_pos_left m.toNat (by decide))
    have hm_pos : 0 < m.toNat := by
      cases Nat.eq_zero_or_pos m.toNat with
      | inl h0 => rw [h0] at hbound; omega
      | inr hp => exact hp
    omega
  have hS4_lt : t.toNat + s4.2.2.2.2.toNat * 2 ^ 256 < 2 * m.toNat := by
    have hmul_lt : (t.toNat + s4.2.2.2.2.toNat * 2 ^ 256) * 2 ^ 256 < (2 * m.toNat) * 2 ^ 256 := by
      clear h1 h2 h3 h4 hk0 hk1 hk2 hk3 hksum hkm
      omega
    exact Nat.lt_of_mul_lt_mul_right hmul_lt
  have hc4_zero : s4.2.2.2.2.toNat = 0 := by omega
  rw [hc4_zero, Nat.zero_mul, Nat.add_zero] at hcomb hS4_lt
  exact ⟨hcomb, hS4_lt⟩

/-- Dedicated 4-limb Montgomery squaring: computes `a * a * 2^(-256) mod m` using limb symmetry
(10 product multiplies + 16 reduction multiplies instead of 32 in `montMul`).
Requires `a < m < 2^255` and `(m.l0 * negInv + 1) mod 2^64 = 0`. -/
@[inline] def montSqr (m : Limbs4) (negInv : UInt64) (a : Limbs4) : Limbs4 :=
  let sw := sqrWide a
  montReduceWide m negInv sw.1 sw.2

theorem montSqr_eq (m : Limbs4) (negInv : UInt64) (a : Limbs4) :
    montSqr m negInv a = montReduceWide m negInv (sqrWide a).1 (sqrWide a).2 := rfl

theorem montSqr_toNat_lt {m : Limbs4} {negInv : UInt64} {a : Limbs4}
    (hm : m.toNat < 2 ^ 255) (ha : a.toNat < m.toNat) :
    (montSqr m negInv a).toNat < m.toNat := by
  unfold montSqr montReduceWide
  dsimp only
  have hsq := sqrWide_spec a
  have hbound : (sqrWide a).1.toNat + (sqrWide a).2.toNat * 2 ^ 256 < m.toNat * 2 ^ 256 := by
    rw [hsq]
    exact Nat.mul_lt_mul'' ha (by omega)
  exact condSub_toNat_lt (montReduceWide_spec hm hbound).2

/-- One iteration of 4-limb Montgomery reduction:
computes `t' = (t + k * m) / 2^64` where `k = (t.l0 * negInv) mod 2^64`. -/
@[inline] def montReduceStep (m : Limbs4) (negInv : UInt64) (t : Limbs4) : Limbs4 :=
  let k := t.l0 * negInv
  let (_, r0) := mac t.l0 k m.l0 0
  let (t0, r1) := mac t.l1 k m.l1 r0
  let (t1, r2) := mac t.l2 k m.l2 r1
  let (t2, r3) := mac t.l3 k m.l3 r2
  ⟨t0, t1, t2, r3⟩

/-- Exact arithmetic identity for one Montgomery reduction step. -/
theorem montReduceStep_spec (m : Limbs4) (negInv : UInt64) (t : Limbs4) :
    let k := t.l0 * negInv
    let z0 := (mac t.l0 k m.l0 0).1
    t.toNat + k.toNat * m.toNat =
      z0.toNat + (montReduceStep m negInv t).toNat * 2 ^ 64 := by
  dsimp only
  let k := t.l0 * negInv
  let q0 := mac t.l0 k m.l0 0
  let q1 := mac t.l1 k m.l1 q0.2
  let q2 := mac t.l2 k m.l2 q1.2
  let q3 := mac t.l3 k m.l3 q2.2
  have hq0 := mac_spec t.l0 k m.l0 0
  have hq1 := mac_spec t.l1 k m.l1 q0.2
  have hq2 := mac_spec t.l2 k m.l2 q1.2
  have hq3 := mac_spec t.l3 k m.l3 q2.2
  unfold montReduceStep toNat
  have h0 : t.l0.toNat + k.toNat * m.l0.toNat = q0.1.toNat + q0.2.toNat * 2 ^ 64 := by
    simpa [q0] using hq0
  have h1 : t.l1.toNat + k.toNat * m.l1.toNat + q0.2.toNat = q1.1.toNat + q1.2.toNat * 2 ^ 64 := by
    simpa [q1] using hq1
  have h2 : t.l2.toNat + k.toNat * m.l2.toNat + q1.2.toNat = q2.1.toNat + q2.2.toNat * 2 ^ 64 := by
    simpa [q2] using hq2
  have h3 : t.l3.toNat + k.toNat * m.l3.toNat + q2.2.toNat = q3.1.toNat + q3.2.toNat * 2 ^ 64 := by
    simpa [q3] using hq3
  have hmul : k.toNat * (m.l0.toNat + m.l1.toNat * 2 ^ 64 + m.l2.toNat * 2 ^ 128 + m.l3.toNat * 2 ^ 192) =
      k.toNat * m.l0.toNat + (k.toNat * m.l1.toNat) * 2 ^ 64 +
        (k.toNat * m.l2.toNat) * 2 ^ 128 + (k.toNat * m.l3.toNat) * 2 ^ 192 := by
    simp only [Nat.mul_add, Nat.mul_assoc]
  change (t.l0.toNat + t.l1.toNat * 2 ^ 64 + t.l2.toNat * 2 ^ 128 + t.l3.toNat * 2 ^ 192) +
      k.toNat * (m.l0.toNat + m.l1.toNat * 2 ^ 64 + m.l2.toNat * 2 ^ 128 + m.l3.toNat * 2 ^ 192) =
    q0.1.toNat + (q1.1.toNat + q2.1.toNat * 2 ^ 64 + q3.1.toNat * 2 ^ 128 + q3.2.toNat * 2 ^ 192) * 2 ^ 64
  rw [hmul]
  omega

theorem montReduceStep_toNat_lt {m : Limbs4} {negInv : UInt64} {t : Limbs4}
    (ht : t.toNat < m.toNat) :
    (montReduceStep m negInv t).toNat < m.toNat := by
  have hspec := montReduceStep_spec m negInv t
  dsimp only at hspec
  have hk : (t.l0 * negInv).toNat < 2 ^ 64 := (t.l0 * negInv).toNat_lt_size
  have h1 : (t.l0 * negInv).toNat * m.toNat ≤ (2 ^ 64 - 1) * m.toNat :=
    Nat.mul_le_mul_right _ (Nat.le_sub_one_of_lt hk)
  have h2 : (2 ^ 64 - 1) * m.toNat + m.toNat = 2 ^ 64 * m.toNat := by
    rw [Nat.sub_mul, Nat.one_mul]
    exact Nat.sub_add_cancel (Nat.le_mul_of_pos_left m.toNat (by decide))
  omega

/-- 4-limb Montgomery reduction: computes `a * 2^(-256) mod m` for `a < m`. -/
@[inline] def montReduce (m : Limbs4) (negInv : UInt64) (a : Limbs4) : Limbs4 :=
  let t1 := montReduceStep m negInv a
  let t2 := montReduceStep m negInv t1
  let t3 := montReduceStep m negInv t2
  let t4 := montReduceStep m negInv t3
  condSub m t4

theorem montReduce_toNat_lt {m : Limbs4} {negInv : UInt64} {a : Limbs4}
    (ha : a.toNat < m.toNat) :
    (montReduce m negInv a).toNat < m.toNat := by
  unfold montReduce
  have h1 := montReduceStep_toNat_lt (negInv := negInv) ha
  have h2 := montReduceStep_toNat_lt (negInv := negInv) h1
  have h3 := montReduceStep_toNat_lt (negInv := negInv) h2
  have h4 := montReduceStep_toNat_lt (negInv := negInv) h3
  exact condSub_toNat_lt (by omega)

/-! ## Montgomery exponentiation -/

/-- Tail-recursive binary exponentiation helper in Montgomery form. -/
def montPowAux (m : Limbs4) (negInv : UInt64) (acc base : Limbs4) (exp : Nat) : Limbs4 :=
  if exp = 0 then acc
  else
    let acc' := if exp % 2 = 1 then montMul m negInv acc base else acc
    let base' := montMul m negInv base base
    montPowAux m negInv acc' base' (exp / 2)
termination_by exp
decreasing_by omega

theorem montPowAux_toNat_lt {m : Limbs4} {negInv : UInt64} {acc base : Limbs4} {exp : Nat}
    (hm : m.toNat < 2 ^ 255) (hacc : acc.toNat < m.toNat) (hbase : base.toNat < m.toNat) :
    (montPowAux m negInv acc base exp).toNat < m.toNat := by
  unfold montPowAux
  split
  · exact hacc
  · apply montPowAux_toNat_lt hm
    · split
      · exact montMul_toNat_lt hm hbase
      · exact hacc
    · exact montMul_toNat_lt hm hbase
termination_by exp
decreasing_by omega

/-- Repeated squaring in Montgomery form: computes `base ^ exp` in Montgomery representation,
where `oneMont` is `2^256 mod m`. -/
def montPow (m : Limbs4) (negInv : UInt64) (oneMont base : Limbs4) (exp : Nat) : Limbs4 :=
  montPowAux m negInv oneMont base exp

theorem montPow_toNat_lt {m : Limbs4} {negInv : UInt64} {oneMont base : Limbs4} {exp : Nat}
    (hm : m.toNat < 2 ^ 255) (hone : oneMont.toNat < m.toNat) (hbase : base.toNat < m.toNat) :
    (montPow m negInv oneMont base exp).toNat < m.toNat :=
  montPowAux_toNat_lt hm hone hbase

/-- Out-of-line Montgomery multiplication helper for loops (`montPowWord`) so the loop stays compact
while keeping `montMul` itself `@[inline]` for straight-line callers. -/
@[noinline] def montMulNoInline (m : Limbs4) (negInv : UInt64) (a b : Limbs4) : Limbs4 :=
  montMul m negInv a b

/-- Process `bits` least-significant bits of a 64-bit exponent word `w` in Montgomery form,
returning `(acc * base^(w mod 2^bits), base^(2^bits))` without any `Nat` bignum operations. -/
def montPowWord (m : Limbs4) (negInv : UInt64) (acc base : Limbs4) (w : UInt64) :
    Nat → Limbs4 × Limbs4
  | 0 => (acc, base)
  | bits + 1 =>
    let acc' := if (w &&& 1) == 1 then montMulNoInline m negInv acc base else acc
    let base' := montMulNoInline m negInv base base
    montPowWord m negInv acc' base' (w >>> 1) bits

theorem montPowWord_toNat_lt {m : Limbs4} {negInv : UInt64} {acc base : Limbs4} {w : UInt64}
    {bits : Nat} (hm : m.toNat < 2 ^ 255) (hacc : acc.toNat < m.toNat)
    (hbase : base.toNat < m.toNat) :
    (montPowWord m negInv acc base w bits).1.toNat < m.toNat ∧
    (montPowWord m negInv acc base w bits).2.toNat < m.toNat := by
  induction bits generalizing acc base w with
  | zero => exact ⟨hacc, hbase⟩
  | succ bits ih =>
    unfold montPowWord
    dsimp only
    apply ih
    · split
      · exact montMul_toNat_lt hm hbase
      · exact hacc
    · exact montMul_toNat_lt hm hbase

/-- Fixed-width 256-bit Montgomery exponentiation using a 4-limb exponent `exp`, avoiding all
`Nat` bignum division/modulo operations. -/
def montPowLimbs4 (m : Limbs4) (negInv : UInt64) (oneMont base exp : Limbs4) : Limbs4 :=
  let (acc1, base1) := montPowWord m negInv oneMont base exp.l0 64
  let (acc2, base2) := montPowWord m negInv acc1 base1 exp.l1 64
  let (acc3, base3) := montPowWord m negInv acc2 base2 exp.l2 64
  (montPowWord m negInv acc3 base3 exp.l3 64).1

theorem montPowLimbs4_toNat_lt {m : Limbs4} {negInv : UInt64} {oneMont base exp : Limbs4}
    (hm : m.toNat < 2 ^ 255) (hone : oneMont.toNat < m.toNat) (hbase : base.toNat < m.toNat) :
    (montPowLimbs4 m negInv oneMont base exp).toNat < m.toNat := by
  unfold montPowLimbs4
  generalize (64 : Nat) = n
  dsimp only
  have h1 := montPowWord_toNat_lt (negInv := negInv) (w := exp.l0) (bits := n) hm hone hbase
  have h2 := montPowWord_toNat_lt (negInv := negInv) (w := exp.l1) (bits := n) hm h1.1 h1.2
  have h3 := montPowWord_toNat_lt (negInv := negInv) (w := exp.l2) (bits := n) hm h2.1 h2.2
  exact (montPowWord_toNat_lt (negInv := negInv) (w := exp.l3) (bits := n) hm h3.1 h3.2).1

end Limbs4

end Lurk
