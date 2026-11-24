module

public import Lurk.Field.Basic
public import Lurk.Field.Reference
public import Lurk.Field.Limbs4

/-!
# Fast 4-limb Montgomery Pasta fields (`PallasFp` and `VestaFp`)

Implements `PallasFp` (modulus `Pasta.p`, the Pallas base field / Vesta scalar field) and
`VestaFp` (modulus `Pasta.q`, the Vesta base field / Pallas scalar field) using 4-limb
little-endian `UInt64` Montgomery representation (`Limbs4`, decision D1).

Each element `x` stores its canonical Montgomery representative `x.val` (`x.val.toNat < modulus`),
representing `x.val * 2^(-256) mod modulus`. The `isLt` invariant is a `Prop` field erased at
runtime, so `PallasFp` and `VestaFp` compile to bare 4-limb structs with zero proof overhead.
-/

@[expose] public section

namespace Lurk

namespace Pasta

/-! ## Montgomery constants for Pallas (`Pasta.p`) and Vesta (`Pasta.q`) -/

/-- Pallas base / Vesta scalar modulus `Pasta.p` in 4 little-endian `UInt64` limbs. -/
def pLimbs : Limbs4 :=
  ⟨0x992d30ed00000001, 0x224698fc094cf91b, 0x0000000000000000, 0x4000000000000000⟩

/-- Montgomery `1` for `Pasta.p`: `2^256 mod Pasta.p`. -/
def pRMod : Limbs4 :=
  ⟨0x34786d38fffffffd, 0x992c350be41914ad, 0xffffffffffffffff, 0x3fffffffffffffff⟩

/-- Montgomery conversion factor for `Pasta.p`: `(2^256)^2 mod Pasta.p`. -/
def pR2Mod : Limbs4 :=
  ⟨0x8c78ecb30000000f, 0xd7d30dbd8b0de0e7, 0x7797a99bc3c95d18, 0x096d41af7b9cb714⟩

/-- `-Pasta.p⁻¹ mod 2^64`. -/
def pNegInv : UInt64 := 0x992d30ecffffffff

/-- Fermat inversion exponent `Pasta.p - 2` in 4 little-endian `UInt64` limbs. -/
def pMinus2Limbs : Limbs4 :=
  ⟨0x992d30ecffffffff, 0x224698fc094cf91b, 0x0000000000000000, 0x4000000000000000⟩

/-- Tonelli-Shanks exponent `(t_p - 1) / 2` where `Pasta.p - 1 = 2^32 * t_p` (`t_p` odd). -/
def pTMinus1Div2Limbs : Limbs4 :=
  ⟨0x04a67c8dcc969876, 0x0000000011234c7e, 0x0000000000000000, 0x0000000020000000⟩

/-- Primitive `2^32`-th root of unity `5^t_p mod Pasta.p`, in Montgomery form (`* 2^256 mod p`). -/
def pRootOfUnityMont : Limbs4 :=
  ⟨0xa28db849bad6dbf0, 0x9083cd03d3b539df, 0xfba6b9ca9dc8448e, 0x3ec928747b89c6da⟩

/-- Vesta base / Pallas scalar modulus `Pasta.q` in 4 little-endian `UInt64` limbs. -/
def qLimbs : Limbs4 :=
  ⟨0x8c46eb2100000001, 0x224698fc0994a8dd, 0x0000000000000000, 0x4000000000000000⟩

/-- Montgomery `1` for `Pasta.q`: `2^256 mod Pasta.q`. -/
def qRMod : Limbs4 :=
  ⟨0x5b2b3e9cfffffffd, 0x992c350be3420567, 0xffffffffffffffff, 0x3fffffffffffffff⟩

/-- Montgomery conversion factor for `Pasta.q`: `(2^256)^2 mod Pasta.q`. -/
def qR2Mod : Limbs4 :=
  ⟨0xfc9678ff0000000f, 0x67bb433d891a16e3, 0x7fae231004ccf590, 0x096d41af7ccfdaa9⟩

/-- `-Pasta.q⁻¹ mod 2^64`. -/
def qNegInv : UInt64 := 0x8c46eb20ffffffff

/-- Fermat inversion exponent `Pasta.q - 2` in 4 little-endian `UInt64` limbs. -/
def qMinus2Limbs : Limbs4 :=
  ⟨0x8c46eb20ffffffff, 0x224698fc0994a8dd, 0x0000000000000000, 0x4000000000000000⟩

/-- Tonelli-Shanks exponent `(t_q - 1) / 2` where `Pasta.q - 1 = 2^32 * t_q` (`t_q` odd). -/
def qTMinus1Div2Limbs : Limbs4 :=
  ⟨0x04ca546ec6237590, 0x0000000011234c7e, 0x0000000000000000, 0x0000000020000000⟩

/-- Primitive `2^32`-th root of unity `5^t_q mod Pasta.q`, in Montgomery form (`* 2^256 mod q`). -/
def qRootOfUnityMont : Limbs4 :=
  ⟨0x218077428c9942de, 0xcc49578921b60494, 0xac2e5d27b2efbee2, 0x0b79fa897f2db056⟩

theorem pLimbs_toNat : pLimbs.toNat = Pasta.p := by decide
theorem pLimbs_lt : pLimbs.toNat < 2 ^ 255 := by decide
theorem pRMod_toNat : pRMod.toNat = 2 ^ 256 % Pasta.p := by decide
theorem pRMod_lt : pRMod.toNat < pLimbs.toNat := by decide
theorem pR2Mod_toNat : pR2Mod.toNat = (2 ^ 256 * 2 ^ 256) % Pasta.p := by decide
theorem pR2Mod_lt : pR2Mod.toNat < pLimbs.toNat := by decide
theorem pNegInv_spec : (pLimbs.l0.toNat * pNegInv.toNat + 1) % 2 ^ 64 = 0 := by decide
theorem pMinus2Limbs_toNat : pMinus2Limbs.toNat = Pasta.p - 2 := by decide
theorem pTMinus1Div2Limbs_toNat : pTMinus1Div2Limbs.toNat = ((Pasta.p - 1) / 2 ^ 32 - 1) / 2 := by
  decide
theorem pRootOfUnityMont_lt : pRootOfUnityMont.toNat < pLimbs.toNat := by decide

theorem qLimbs_toNat : qLimbs.toNat = Pasta.q := by decide
theorem qLimbs_lt : qLimbs.toNat < 2 ^ 255 := by decide
theorem qRMod_toNat : qRMod.toNat = 2 ^ 256 % Pasta.q := by decide
theorem qRMod_lt : qRMod.toNat < qLimbs.toNat := by decide
theorem qR2Mod_toNat : qR2Mod.toNat = (2 ^ 256 * 2 ^ 256) % Pasta.q := by decide
theorem qR2Mod_lt : qR2Mod.toNat < qLimbs.toNat := by decide
theorem qNegInv_spec : (qLimbs.l0.toNat * qNegInv.toNat + 1) % 2 ^ 64 = 0 := by decide
theorem qMinus2Limbs_toNat : qMinus2Limbs.toNat = Pasta.q - 2 := by decide
theorem qTMinus1Div2Limbs_toNat : qTMinus1Div2Limbs.toNat = ((Pasta.q - 1) / 2 ^ 32 - 1) / 2 := by
  decide
theorem qRootOfUnityMont_lt : qRootOfUnityMont.toNat < qLimbs.toNat := by decide

end Pasta

/-! ## `PallasFp` (modulus `Pasta.p`: Pallas base field / Vesta scalar field) -/

/-- Element of the prime field `𝔽_p` (`Pasta.p`, Pallas base / Vesta scalar), stored in canonical
4-limb Montgomery form. -/
structure PallasFp where
  val : Limbs4
  isLt : val.toNat < Pasta.p
  deriving DecidableEq

namespace PallasFp

/-- Additive identity `0`. -/
@[inline] def zero : PallasFp :=
  ⟨Limbs4.zero, by decide⟩

/-- Multiplicative identity `1` (stored as `2^256 mod Pasta.p`). -/
@[inline] def one : PallasFp :=
  ⟨Pasta.pRMod, Pasta.pLimbs_toNat ▸ Pasta.pRMod_lt⟩

/-- Convert a `Nat` to `PallasFp` (reduces modulo `Pasta.p` and enters Montgomery form). -/
@[noinline] def ofNat (n : Nat) : PallasFp :=
  ⟨Limbs4.montMul Pasta.pLimbs Pasta.pNegInv (Limbs4.ofNat (n % Pasta.p)) Pasta.pR2Mod,
    Pasta.pLimbs_toNat ▸ Limbs4.montMul_toNat_lt Pasta.pLimbs_lt Pasta.pR2Mod_lt⟩

/-- Canonical 4-limb representative in `[0, Pasta.p)` (exits Montgomery form without GMP `Nat`). -/
@[inline] def toLimbs4 (x : PallasFp) : Limbs4 :=
  Limbs4.montReduce Pasta.pLimbs Pasta.pNegInv x.val

/-- Canonical representative in `[0, Pasta.p)` (exits Montgomery form). -/
@[inline] def toNat (x : PallasFp) : Nat :=
  (Limbs4.montReduce Pasta.pLimbs Pasta.pNegInv x.val).toNat

/-- Whether the canonical representative in `[0, Pasta.p)` is odd. -/
@[inline] def isOdd (x : PallasFp) : Bool :=
  (x.toLimbs4.l0 &&& 1) != 0

/-- Whether the canonical representative in `[0, Pasta.p)` is even. -/
@[inline] def isEven (x : PallasFp) : Bool :=
  (x.toLimbs4.l0 &&& 1) == 0

theorem toNat_lt (x : PallasFp) : x.toNat < Pasta.p := by
  unfold toNat
  have hx : x.val.toNat < Pasta.pLimbs.toNat := Pasta.pLimbs_toNat.symm ▸ x.isLt
  exact Pasta.pLimbs_toNat ▸ Limbs4.montReduce_toNat_lt hx

/-- Field addition. -/
@[inline] def add (a b : PallasFp) : PallasFp :=
  ⟨Limbs4.addMod Pasta.pLimbs a.val b.val,
    Pasta.pLimbs_toNat ▸ Limbs4.addMod_toNat_lt Pasta.pLimbs_lt
      (Pasta.pLimbs_toNat.symm ▸ a.isLt) (Pasta.pLimbs_toNat.symm ▸ b.isLt)⟩

/-- Field doubling `2 * a`. -/
@[inline] def double (a : PallasFp) : PallasFp :=
  add a a

/-- Field subtraction. -/
@[inline] def sub (a b : PallasFp) : PallasFp :=
  ⟨Limbs4.subMod Pasta.pLimbs a.val b.val,
    Pasta.pLimbs_toNat ▸ Limbs4.subMod_toNat_lt
      (Pasta.pLimbs_toNat.symm ▸ a.isLt) (Pasta.pLimbs_toNat.symm ▸ b.isLt)⟩

/-- Field negation. -/
@[inline] def neg (a : PallasFp) : PallasFp :=
  ⟨Limbs4.negMod Pasta.pLimbs a.val,
    Pasta.pLimbs_toNat ▸ Limbs4.negMod_toNat_lt (Pasta.pLimbs_toNat.symm ▸ a.isLt)⟩

/-- Field multiplication (CIOS Montgomery). -/
@[inline] def mul (a b : PallasFp) : PallasFp :=
  ⟨Limbs4.montMul Pasta.pLimbs Pasta.pNegInv a.val b.val,
    Pasta.pLimbs_toNat ▸ Limbs4.montMul_toNat_lt Pasta.pLimbs_lt
      (Pasta.pLimbs_toNat.symm ▸ b.isLt)⟩

/-- Field squaring `a * a` (dedicated 4-limb Montgomery squaring). -/
@[inline] def sqr (a : PallasFp) : PallasFp :=
  ⟨Limbs4.montSqr Pasta.pLimbs Pasta.pNegInv a.val,
    Pasta.pLimbs_toNat ▸ Limbs4.montSqr_toNat_lt Pasta.pLimbs_lt
      (Pasta.pLimbs_toNat.symm ▸ a.isLt)⟩

/-- Out-of-line specialized multiplication for addition chains (`inv`, `powTMinus1Div2`) so
code size stays compact while keeping `Pasta.pLimbs` constant-folded. -/
@[noinline] def mulChain (a b : PallasFp) : PallasFp := mul a b

/-- Repeated squaring `x ^ (2^n)` using dedicated `sqr`. -/
@[noinline] def sqrN (x : PallasFp) : Nat → PallasFp
  | 0 => x
  | k + 1 => sqrN (sqr x) k

/-- Exponentiation `a ^ e` by repeated squaring in Montgomery form. -/
def pow (a : PallasFp) (e : Nat) : PallasFp :=
  ⟨Limbs4.montPow Pasta.pLimbs Pasta.pNegInv Pasta.pRMod a.val e,
    Pasta.pLimbs_toNat ▸ Limbs4.montPow_toNat_lt Pasta.pLimbs_lt Pasta.pRMod_lt
      (Pasta.pLimbs_toNat.symm ▸ a.isLt)⟩

/-- Zero-GMP exponentiation `a ^ e` for a 4-limb exponent `e`. -/
def powLimbs4 (a : PallasFp) (e : Limbs4) : PallasFp :=
  ⟨Limbs4.montPowLimbs4 Pasta.pLimbs Pasta.pNegInv Pasta.pRMod a.val e,
    Pasta.pLimbs_toNat ▸ Limbs4.montPowLimbs4_toNat_lt Pasta.pLimbs_lt Pasta.pRMod_lt
      (Pasta.pLimbs_toNat.symm ▸ a.isLt)⟩

end PallasFp
end Lurk
end

public section
namespace Lurk.PallasFp

/-- Multiplicative inverse via Fermat's little theorem `a ^ (Pasta.p - 2)` using a 4-bit
sliding-window addition chain (255 squarings + 32 multiplications) with a fast-zero check.
Sends `0` to `0`. Kept in a non-exposed `public section` so downstream kernels never zeta-reduce
the 27-step addition-chain DAG; use `inv_zero` and `inv_of_ne_zero` for equational proofs. -/
def inv (a : PallasFp) : PallasFp :=
  if a == zero then zero
  else
    let x2 := sqrN a 1
    let x3 := mulChain x2 a
    let x4 := sqrN x2 1
    let x7 := mulChain x4 x3
    let x9 := mulChain x7 x2
    let x13 := mulChain x9 x4
    let x15 := mulChain x13 x2
    let acc := a
    let acc := mulChain (sqrN acc 129) a
    let acc := mulChain (sqrN acc 7) x9
    let acc := mulChain (sqrN acc 7) x13
    let acc := mulChain (sqrN acc 4) x3
    let acc := mulChain (sqrN acc 7) x15
    let acc := mulChain (sqrN acc 2) x3
    let acc := mulChain (sqrN acc 10) x9
    let acc := mulChain (sqrN acc 5) x9
    let acc := mulChain (sqrN acc 4) x9
    let acc := mulChain (sqrN acc 4) x15
    let acc := mulChain (sqrN acc 3) a
    let acc := mulChain (sqrN acc 7) x13
    let acc := mulChain (sqrN acc 2) x3
    let acc := mulChain (sqrN acc 4) x3
    let acc := mulChain (sqrN acc 6) x9
    let acc := mulChain (sqrN acc 5) x13
    let acc := mulChain (sqrN acc 4) x3
    let acc := mulChain (sqrN acc 7) x7
    let acc := mulChain (sqrN acc 3) x3
    let acc := mulChain (sqrN acc 6) x15
    let acc := mulChain (sqrN acc 4) x15
    let acc := mulChain (sqrN acc 4) x15
    let acc := mulChain (sqrN acc 4) x15
    let acc := mulChain (sqrN acc 4) x15
    let acc := mulChain (sqrN acc 4) x15
    let acc := mulChain (sqrN acc 4) x15
    mulChain (sqrN acc 4) x15

/-- Equational lemma: `PallasFp.inv PallasFp.zero = PallasFp.zero`. -/
theorem inv_zero : inv zero = zero := by
  unfold inv
  simp only [beq_self_eq_true, ↓reduceIte]

/-- Equational lemma unfolding `PallasFp.inv` on non-zero elements. -/
theorem inv_of_ne_zero {a : PallasFp} (h : (a == zero) = false) :
    inv a =
      let x2 := sqrN a 1
      let x3 := mulChain x2 a
      let x4 := sqrN x2 1
      let x7 := mulChain x4 x3
      let x9 := mulChain x7 x2
      let x13 := mulChain x9 x4
      let x15 := mulChain x13 x2
      let acc := a
      let acc := mulChain (sqrN acc 129) a
      let acc := mulChain (sqrN acc 7) x9
      let acc := mulChain (sqrN acc 7) x13
      let acc := mulChain (sqrN acc 4) x3
      let acc := mulChain (sqrN acc 7) x15
      let acc := mulChain (sqrN acc 2) x3
      let acc := mulChain (sqrN acc 10) x9
      let acc := mulChain (sqrN acc 5) x9
      let acc := mulChain (sqrN acc 4) x9
      let acc := mulChain (sqrN acc 4) x15
      let acc := mulChain (sqrN acc 3) a
      let acc := mulChain (sqrN acc 7) x13
      let acc := mulChain (sqrN acc 2) x3
      let acc := mulChain (sqrN acc 4) x3
      let acc := mulChain (sqrN acc 6) x9
      let acc := mulChain (sqrN acc 5) x13
      let acc := mulChain (sqrN acc 4) x3
      let acc := mulChain (sqrN acc 7) x7
      let acc := mulChain (sqrN acc 3) x3
      let acc := mulChain (sqrN acc 6) x15
      let acc := mulChain (sqrN acc 4) x15
      let acc := mulChain (sqrN acc 4) x15
      let acc := mulChain (sqrN acc 4) x15
      let acc := mulChain (sqrN acc 4) x15
      let acc := mulChain (sqrN acc 4) x15
      let acc := mulChain (sqrN acc 4) x15
      mulChain (sqrN acc 4) x15 := by
  unfold inv
  simp only [h, Bool.false_eq_true, ↓reduceIte]

end Lurk.PallasFp
end

@[expose] public section
namespace Lurk
namespace PallasFp

/-- Primitive `2^32`-th root of unity `5^t_p` in `PallasFp`. -/
def rootOfUnity : PallasFp :=
  ⟨Pasta.pRootOfUnityMont, Pasta.pLimbs_toNat ▸ Pasta.pRootOfUnityMont_lt⟩

/-- Precomputed table `rootTable[k] = rootOfUnity ^ (2^k)` for `k = 0..31`. -/
def rootTable : Array PallasFp := Id.run do
  let mut arr := Array.mkEmpty 32
  let mut cur := rootOfUnity
  for _ in [:32] do
    arr := arr.push cur
    cur := sqr cur
  return arr

/-- Compute `a ^ ((t_p - 1) / 2)` via a 4-bit sliding-window addition chain (222 squarings + 24 muls). -/
def powTMinus1Div2 (a : PallasFp) : PallasFp :=
  let x2 := sqrN a 1
  let x3 := mulChain x2 a
  let x4 := sqrN x2 1
  let x7 := mulChain x4 x3
  let x9 := mulChain x7 x2
  let x13 := mulChain x9 x4
  let x15 := mulChain x13 x2
  let acc := a
  let acc := mulChain (sqrN acc 129) a
  let acc := mulChain (sqrN acc 7) x9
  let acc := mulChain (sqrN acc 7) x13
  let acc := mulChain (sqrN acc 4) x3
  let acc := mulChain (sqrN acc 7) x15
  let acc := mulChain (sqrN acc 2) x3
  let acc := mulChain (sqrN acc 10) x9
  let acc := mulChain (sqrN acc 5) x9
  let acc := mulChain (sqrN acc 4) x9
  let acc := mulChain (sqrN acc 4) x15
  let acc := mulChain (sqrN acc 3) a
  let acc := mulChain (sqrN acc 7) x13
  let acc := mulChain (sqrN acc 2) x3
  let acc := mulChain (sqrN acc 4) x3
  let acc := mulChain (sqrN acc 6) x9
  let acc := mulChain (sqrN acc 5) x13
  let acc := mulChain (sqrN acc 4) x3
  let acc := mulChain (sqrN acc 7) x7
  let acc := mulChain (sqrN acc 3) x3
  sqrN acc 1

/-- Multiply `acc` by `(rootOfUnity ^ (2^startIdx)) ^ e` for an `nBits`-bit integer `e`. -/
def mulRootPow (acc : PallasFp) (startIdx : Nat) (e : UInt32) (nBits : Nat) : PallasFp :=
  Id.run do
    let mut res := acc
    let mut bits := e
    let mut idx := startIdx
    for _ in [:nBits] do
      if bits == 0 then break
      if (bits &&& 1) != 0 then
        res := mul res (rootTable.getD idx one)
      bits := bits >>> 1
      idx := idx + 1
    return res

/-- Divide-and-conquer discrete logarithm in the `2^k`-torsion subgroup: given `b^(2^k) = 1`,
returns `e < 2^k` such that `b * (rootOfUnity ^ (2^(32 - k))) ^ e = 1` in `O(k log k)` squarings. -/
def tonelliDlog (b : PallasFp) (k : Nat) : UInt32 :=
  if _hk : k ≤ 1 then
    if k == 0 || b == one then 0 else 1
  else if b == one then 0
  else
    let m := k / 2
    let r := k - m
    let bHi := sqrN b r
    let eLo := tonelliDlog bHi m
    let b' := if eLo == 0 then b else mulRootPow b (32 - k) eLo m
    let eHi := tonelliDlog b' r
    eLo ||| (eHi <<< m.toUInt32)
termination_by k
decreasing_by all_goals omega

/-- Square root in `PallasFp` via divide-and-conquer Tonelli-Shanks (`2`-adicity `32`). Returns
`some y` with `y * y = a` if `a` is a quadratic residue (including `0 ↦ some 0`), or `none`. -/
def sqrt (a : PallasFp) : Option PallasFp :=
  if a == zero then some zero
  else
    let w := powTMinus1Div2 a
    let x := mul a w
    let b := mul x w
    if b == one then
      if sqr x == a then some x else none
    else
      let e := tonelliDlog b 31
      let y := mulRootPow x 0 e 31
      if sqr y == a then some y else none

/-- Canonical square root in `PallasFp`: returns the unique root `y` with `y.isEven = true`
(even canonical representative in `[0, Pasta.p)`), or `none` if `a` is a quadratic non-residue. -/
def sqrtCanonical (a : PallasFp) : Option PallasFp :=
  match sqrt a with
  | none => none
  | some y => some (if y.isEven then y else neg y)

/-- Whether `a` is a quadratic residue in `PallasFp` (including `0`). -/
def isSquare (a : PallasFp) : Bool :=
  (sqrt a).isSome

/-- Convert from reference `Fp Pasta.p`. -/
@[inline] def ofFp (x : Fp Pasta.p) : PallasFp :=
  ⟨Limbs4.montMul Pasta.pLimbs Pasta.pNegInv (Limbs4.ofNat x.val) Pasta.pR2Mod,
    Nat.lt_of_lt_of_eq (Limbs4.montMul_toNat_lt Pasta.pLimbs_lt Pasta.pR2Mod_lt) Pasta.pLimbs_toNat⟩

/-- Convert to reference `Fp Pasta.p`. -/
@[inline] def toFp (x : PallasFp) : Fp Pasta.p :=
  ⟨x.toNat, x.toNat_lt⟩

instance : PrimeField PallasFp where
  zero := zero
  one := one
  add := add
  sub := sub
  neg := neg
  mul := mul
  inv := inv
  natCast := ofNat
  modulus := Pasta.p
  toNat := toNat
  decEq := inferInstance

instance : ToString PallasFp := ⟨fun a => toString a.toNat⟩

instance : Repr PallasFp where
  reprPrec a _ := s!"PallasFp.ofNat {a.toNat}"

instance : Hashable PallasFp where
  hash a :=
    mixHash (hash a.val.l0) <|
    mixHash (hash a.val.l1) <|
    mixHash (hash a.val.l2) (hash a.val.l3)

end PallasFp

/-! ## `VestaFp` (modulus `Pasta.q`: Vesta base field / Pallas scalar field) -/

/-- Element of the prime field `𝔽_q` (`Pasta.q`, Vesta base / Pallas scalar), stored in canonical
4-limb Montgomery form. -/
structure VestaFp where
  val : Limbs4
  isLt : val.toNat < Pasta.q
  deriving DecidableEq

namespace VestaFp

/-- Additive identity `0`. -/
@[inline] def zero : VestaFp :=
  ⟨Limbs4.zero, by decide⟩

/-- Multiplicative identity `1` (stored as `2^256 mod Pasta.q`). -/
@[inline] def one : VestaFp :=
  ⟨Pasta.qRMod, Pasta.qLimbs_toNat ▸ Pasta.qRMod_lt⟩

/-- Convert a `Nat` to `VestaFp` (reduces modulo `Pasta.q` and enters Montgomery form). -/
@[noinline] def ofNat (n : Nat) : VestaFp :=
  ⟨Limbs4.montMul Pasta.qLimbs Pasta.qNegInv (Limbs4.ofNat (n % Pasta.q)) Pasta.qR2Mod,
    Pasta.qLimbs_toNat ▸ Limbs4.montMul_toNat_lt Pasta.qLimbs_lt Pasta.qR2Mod_lt⟩

/-- Canonical 4-limb representative in `[0, Pasta.q)` (exits Montgomery form without GMP `Nat`). -/
@[inline] def toLimbs4 (x : VestaFp) : Limbs4 :=
  Limbs4.montReduce Pasta.qLimbs Pasta.qNegInv x.val

/-- Canonical representative in `[0, Pasta.q)` (exits Montgomery form). -/
@[inline] def toNat (x : VestaFp) : Nat :=
  (Limbs4.montReduce Pasta.qLimbs Pasta.qNegInv x.val).toNat

/-- Whether the canonical representative in `[0, Pasta.q)` is odd. -/
@[inline] def isOdd (x : VestaFp) : Bool :=
  (x.toLimbs4.l0 &&& 1) != 0

/-- Whether the canonical representative in `[0, Pasta.q)` is even. -/
@[inline] def isEven (x : VestaFp) : Bool :=
  (x.toLimbs4.l0 &&& 1) == 0

theorem toNat_lt (x : VestaFp) : x.toNat < Pasta.q := by
  unfold toNat
  have hx : x.val.toNat < Pasta.qLimbs.toNat := Pasta.qLimbs_toNat.symm ▸ x.isLt
  exact Pasta.qLimbs_toNat ▸ Limbs4.montReduce_toNat_lt hx

/-- Field addition. -/
@[inline] def add (a b : VestaFp) : VestaFp :=
  ⟨Limbs4.addMod Pasta.qLimbs a.val b.val,
    Pasta.qLimbs_toNat ▸ Limbs4.addMod_toNat_lt Pasta.qLimbs_lt
      (Pasta.qLimbs_toNat.symm ▸ a.isLt) (Pasta.qLimbs_toNat.symm ▸ b.isLt)⟩

/-- Field doubling `2 * a`. -/
@[inline] def double (a : VestaFp) : VestaFp :=
  add a a

/-- Field subtraction. -/
@[inline] def sub (a b : VestaFp) : VestaFp :=
  ⟨Limbs4.subMod Pasta.qLimbs a.val b.val,
    Pasta.qLimbs_toNat ▸ Limbs4.subMod_toNat_lt
      (Pasta.qLimbs_toNat.symm ▸ a.isLt) (Pasta.qLimbs_toNat.symm ▸ b.isLt)⟩

/-- Field negation. -/
@[inline] def neg (a : VestaFp) : VestaFp :=
  ⟨Limbs4.negMod Pasta.qLimbs a.val,
    Pasta.qLimbs_toNat ▸ Limbs4.negMod_toNat_lt (Pasta.qLimbs_toNat.symm ▸ a.isLt)⟩

/-- Field multiplication (CIOS Montgomery). -/
@[inline] def mul (a b : VestaFp) : VestaFp :=
  ⟨Limbs4.montMul Pasta.qLimbs Pasta.qNegInv a.val b.val,
    Pasta.qLimbs_toNat ▸ Limbs4.montMul_toNat_lt Pasta.qLimbs_lt
      (Pasta.qLimbs_toNat.symm ▸ b.isLt)⟩

/-- Field squaring `a * a` (dedicated 4-limb Montgomery squaring). -/
@[inline] def sqr (a : VestaFp) : VestaFp :=
  ⟨Limbs4.montSqr Pasta.qLimbs Pasta.qNegInv a.val,
    Pasta.qLimbs_toNat ▸ Limbs4.montSqr_toNat_lt Pasta.qLimbs_lt
      (Pasta.qLimbs_toNat.symm ▸ a.isLt)⟩

/-- Out-of-line specialized multiplication for addition chains (`inv`, `powTMinus1Div2`) so
code size stays compact while keeping `Pasta.qLimbs` constant-folded. -/
@[noinline] def mulChain (a b : VestaFp) : VestaFp := mul a b

/-- Repeated squaring `x ^ (2^n)` using dedicated `sqr`. -/
@[noinline] def sqrN (x : VestaFp) : Nat → VestaFp
  | 0 => x
  | k + 1 => sqrN (sqr x) k

/-- Exponentiation `a ^ e` by repeated squaring in Montgomery form. -/
def pow (a : VestaFp) (e : Nat) : VestaFp :=
  ⟨Limbs4.montPow Pasta.qLimbs Pasta.qNegInv Pasta.qRMod a.val e,
    Pasta.qLimbs_toNat ▸ Limbs4.montPow_toNat_lt Pasta.qLimbs_lt Pasta.qRMod_lt
      (Pasta.qLimbs_toNat.symm ▸ a.isLt)⟩

/-- Zero-GMP exponentiation `a ^ e` for a 4-limb exponent `e`. -/
def powLimbs4 (a : VestaFp) (e : Limbs4) : VestaFp :=
  ⟨Limbs4.montPowLimbs4 Pasta.qLimbs Pasta.qNegInv Pasta.qRMod a.val e,
    Pasta.qLimbs_toNat ▸ Limbs4.montPowLimbs4_toNat_lt Pasta.qLimbs_lt Pasta.qRMod_lt
      (Pasta.qLimbs_toNat.symm ▸ a.isLt)⟩

end VestaFp
end Lurk
end

public section
namespace Lurk.VestaFp

/-- Multiplicative inverse via Fermat's little theorem `a ^ (Pasta.q - 2)` using a 4-bit
sliding-window addition chain (255 squarings + 32 multiplications) with a fast-zero check.
Sends `0` to `0`. Kept in a non-exposed `public section` so downstream kernels never zeta-reduce
the 27-step addition-chain DAG; use `inv_zero` and `inv_of_ne_zero` for equational proofs. -/
def inv (a : VestaFp) : VestaFp :=
  if a == zero then zero
  else
    let x2 := sqrN a 1
    let x3 := mulChain x2 a
    let x4 := sqrN x2 1
    let x5 := mulChain x4 a
    let x9 := mulChain x5 x4
    let x13 := mulChain x9 x4
    let x15 := mulChain x13 x2
    let acc := a
    let acc := mulChain (sqrN acc 129) a
    let acc := mulChain (sqrN acc 7) x9
    let acc := mulChain (sqrN acc 7) x13
    let acc := mulChain (sqrN acc 4) x3
    let acc := mulChain (sqrN acc 7) x15
    let acc := mulChain (sqrN acc 2) x3
    let acc := mulChain (sqrN acc 10) x9
    let acc := mulChain (sqrN acc 4) x9
    let acc := mulChain (sqrN acc 5) x9
    let acc := mulChain (sqrN acc 4) x5
    let acc := mulChain (sqrN acc 7) x13
    let acc := mulChain (sqrN acc 4) x13
    let acc := mulChain (sqrN acc 1) a
    let acc := mulChain (sqrN acc 5) x3
    let acc := mulChain (sqrN acc 4) a
    let acc := mulChain (sqrN acc 7) x13
    let acc := mulChain (sqrN acc 4) x13
    let acc := mulChain (sqrN acc 3) x3
    let acc := mulChain (sqrN acc 3) a
    let acc := mulChain (sqrN acc 9) x15
    let acc := mulChain (sqrN acc 4) x15
    let acc := mulChain (sqrN acc 4) x15
    let acc := mulChain (sqrN acc 4) x15
    let acc := mulChain (sqrN acc 4) x15
    let acc := mulChain (sqrN acc 4) x15
    let acc := mulChain (sqrN acc 4) x15
    mulChain (sqrN acc 4) x15

/-- Equational lemma: `VestaFp.inv VestaFp.zero = VestaFp.zero`. -/
theorem inv_zero : inv zero = zero := by
  unfold inv
  simp only [beq_self_eq_true, ↓reduceIte]

/-- Equational lemma unfolding `VestaFp.inv` on non-zero elements. -/
theorem inv_of_ne_zero {a : VestaFp} (h : (a == zero) = false) :
    inv a =
      let x2 := sqrN a 1
      let x3 := mulChain x2 a
      let x4 := sqrN x2 1
      let x5 := mulChain x4 a
      let x9 := mulChain x5 x4
      let x13 := mulChain x9 x4
      let x15 := mulChain x13 x2
      let acc := a
      let acc := mulChain (sqrN acc 129) a
      let acc := mulChain (sqrN acc 7) x9
      let acc := mulChain (sqrN acc 7) x13
      let acc := mulChain (sqrN acc 4) x3
      let acc := mulChain (sqrN acc 7) x15
      let acc := mulChain (sqrN acc 2) x3
      let acc := mulChain (sqrN acc 10) x9
      let acc := mulChain (sqrN acc 4) x9
      let acc := mulChain (sqrN acc 5) x9
      let acc := mulChain (sqrN acc 4) x5
      let acc := mulChain (sqrN acc 7) x13
      let acc := mulChain (sqrN acc 4) x13
      let acc := mulChain (sqrN acc 1) a
      let acc := mulChain (sqrN acc 5) x3
      let acc := mulChain (sqrN acc 4) a
      let acc := mulChain (sqrN acc 7) x13
      let acc := mulChain (sqrN acc 4) x13
      let acc := mulChain (sqrN acc 3) x3
      let acc := mulChain (sqrN acc 3) a
      let acc := mulChain (sqrN acc 9) x15
      let acc := mulChain (sqrN acc 4) x15
      let acc := mulChain (sqrN acc 4) x15
      let acc := mulChain (sqrN acc 4) x15
      let acc := mulChain (sqrN acc 4) x15
      let acc := mulChain (sqrN acc 4) x15
      let acc := mulChain (sqrN acc 4) x15
      mulChain (sqrN acc 4) x15 := by
  unfold inv
  simp only [h, Bool.false_eq_true, ↓reduceIte]

end Lurk.VestaFp
end

@[expose] public section
namespace Lurk
namespace VestaFp

/-- Primitive `2^32`-th root of unity `5^t_q` in `VestaFp`. -/
def rootOfUnity : VestaFp :=
  ⟨Pasta.qRootOfUnityMont, Pasta.qLimbs_toNat ▸ Pasta.qRootOfUnityMont_lt⟩

/-- Precomputed table `rootTable[k] = rootOfUnity ^ (2^k)` for `k = 0..31`. -/
def rootTable : Array VestaFp := Id.run do
  let mut arr := Array.mkEmpty 32
  let mut cur := rootOfUnity
  for _ in [:32] do
    arr := arr.push cur
    cur := sqr cur
  return arr

/-- Compute `a ^ ((t_q - 1) / 2)` via a 4-bit sliding-window addition chain (222 squarings + 24 muls). -/
def powTMinus1Div2 (a : VestaFp) : VestaFp :=
  let x2 := sqrN a 1
  let x3 := mulChain x2 a
  let x4 := sqrN x2 1
  let x5 := mulChain x4 a
  let x9 := mulChain x5 x4
  let x13 := mulChain x9 x4
  let x15 := mulChain x13 x2
  let acc := a
  let acc := mulChain (sqrN acc 129) a
  let acc := mulChain (sqrN acc 7) x9
  let acc := mulChain (sqrN acc 7) x13
  let acc := mulChain (sqrN acc 4) x3
  let acc := mulChain (sqrN acc 7) x15
  let acc := mulChain (sqrN acc 2) x3
  let acc := mulChain (sqrN acc 10) x9
  let acc := mulChain (sqrN acc 4) x9
  let acc := mulChain (sqrN acc 5) x9
  let acc := mulChain (sqrN acc 4) x5
  let acc := mulChain (sqrN acc 7) x13
  let acc := mulChain (sqrN acc 4) x13
  let acc := mulChain (sqrN acc 1) a
  let acc := mulChain (sqrN acc 5) x3
  let acc := mulChain (sqrN acc 4) a
  let acc := mulChain (sqrN acc 7) x13
  let acc := mulChain (sqrN acc 4) x13
  let acc := mulChain (sqrN acc 3) x3
  let acc := mulChain (sqrN acc 3) a
  sqrN acc 4

/-- Multiply `acc` by `(rootOfUnity ^ (2^startIdx)) ^ e` for an `nBits`-bit integer `e`. -/
def mulRootPow (acc : VestaFp) (startIdx : Nat) (e : UInt32) (nBits : Nat) : VestaFp :=
  Id.run do
    let mut res := acc
    let mut bits := e
    let mut idx := startIdx
    for _ in [:nBits] do
      if bits == 0 then break
      if (bits &&& 1) != 0 then
        res := mul res (rootTable.getD idx one)
      bits := bits >>> 1
      idx := idx + 1
    return res

/-- Divide-and-conquer discrete logarithm in the `2^k`-torsion subgroup: given `b^(2^k) = 1`,
returns `e < 2^k` such that `b * (rootOfUnity ^ (2^(32 - k))) ^ e = 1` in `O(k log k)` squarings. -/
def tonelliDlog (b : VestaFp) (k : Nat) : UInt32 :=
  if _hk : k ≤ 1 then
    if k == 0 || b == one then 0 else 1
  else if b == one then 0
  else
    let m := k / 2
    let r := k - m
    let bHi := sqrN b r
    let eLo := tonelliDlog bHi m
    let b' := if eLo == 0 then b else mulRootPow b (32 - k) eLo m
    let eHi := tonelliDlog b' r
    eLo ||| (eHi <<< m.toUInt32)
termination_by k
decreasing_by all_goals omega

/-- Square root in `VestaFp` via divide-and-conquer Tonelli-Shanks (`2`-adicity `32`). Returns
`some y` with `y * y = a` if `a` is a quadratic residue (including `0 ↦ some 0`), or `none`. -/
def sqrt (a : VestaFp) : Option VestaFp :=
  if a == zero then some zero
  else
    let w := powTMinus1Div2 a
    let x := mul a w
    let b := mul x w
    if b == one then
      if sqr x == a then some x else none
    else
      let e := tonelliDlog b 31
      let y := mulRootPow x 0 e 31
      if sqr y == a then some y else none

/-- Canonical square root in `VestaFp`: returns the unique root `y` with `y.isEven = true`
(even canonical representative in `[0, Pasta.q)`), or `none` if `a` is a quadratic non-residue. -/
def sqrtCanonical (a : VestaFp) : Option VestaFp :=
  match sqrt a with
  | none => none
  | some y => some (if y.isEven then y else neg y)

/-- Whether `a` is a quadratic residue in `VestaFp` (including `0`). -/
def isSquare (a : VestaFp) : Bool :=
  (sqrt a).isSome

/-- Convert from reference `Fp Pasta.q`. -/
@[inline] def ofFp (x : Fp Pasta.q) : VestaFp :=
  ⟨Limbs4.montMul Pasta.qLimbs Pasta.qNegInv (Limbs4.ofNat x.val) Pasta.qR2Mod,
    Nat.lt_of_lt_of_eq (Limbs4.montMul_toNat_lt Pasta.qLimbs_lt Pasta.qR2Mod_lt) Pasta.qLimbs_toNat⟩

/-- Convert to reference `Fp Pasta.q`. -/
@[inline] def toFp (x : VestaFp) : Fp Pasta.q :=
  ⟨x.toNat, x.toNat_lt⟩

instance : PrimeField VestaFp where
  zero := zero
  one := one
  add := add
  sub := sub
  neg := neg
  mul := mul
  inv := inv
  natCast := ofNat
  modulus := Pasta.q
  toNat := toNat
  decEq := inferInstance

instance : ToString VestaFp := ⟨fun a => toString a.toNat⟩

instance : Repr VestaFp where
  reprPrec a _ := s!"VestaFp.ofNat {a.toNat}"

instance : Hashable VestaFp where
  hash a :=
    mixHash (hash a.val.l0) <|
    mixHash (hash a.val.l1) <|
    mixHash (hash a.val.l2) (hash a.val.l3)

end VestaFp

end Lurk
