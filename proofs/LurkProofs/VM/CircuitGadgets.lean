module

public import Lurk.VM.CircuitGadgets
public import LurkProofs.Field
public import LurkProofs.Tactics
public import LurkProofs.Gadgets.Basic
public import LurkProofs.Gadgets.Bool
public import LurkProofs.Gadgets.Bits
public import LurkProofs.Gadgets.Poseidon
public import LurkProofs.Gadgets.NovaAugmented

/-!
# Verification of Conditional Pointer-VM Circuit Gadgets (`Lurk.VM.CircuitGadgets`)

Proves `Spec`, `Sound`, `Complete`, and `Implements` for every gadget in
`Lurk/VM/CircuitGadgets.lean`:

1. **Compacted width-5 Poseidon hashes**:
   - `poseidonHashPtrsCompact`: 4-to-1 pair hash matching `poseidonHashPtrs`.
   - `poseidonCommHashCompact`: commitment hash matching `poseidonCommHash`.
2. **Conditional advice-backed openings** (unconditional `Sound`; total `Complete` on inactive
   branches and matching preimage advice on active branches):
   - `condUnconsPair`
   - `condOpenComm`
3. **Zero-gated `U64` arithmetic and truncation gadgets**:
   - `u64Add` (`2 ^ 65 ≤ modulus F`)
   - `u64SubLt` (`2 ^ 65 ≤ modulus F`)
   - `u64Mul` (`2 ^ 128 ≤ modulus F`)
   - `u64DivRem` (`2 ^ 129 ≤ modulus F`)
   - `u64Truncate` (`64 ≤ fullBits`, `2 ^ 64 ≤ modulus F`, `modulus F ≤ 2 ^ fullBits`)
-/

@[expose] public section

namespace LurkProofs.VM

open Lurk Lurk.VM

/-! ## Native Commitment Hash Definition -/

/-- Native width-5 Poseidon commitment hash of `(secret, payload)` using `DomainTag.lurkCommTag`
in capacity lane 0, `[secret, payload.tag, payload.hash, 0]` in rate lanes 1..4, and returning
lane 1. -/
def poseidonCommHash {F : Type} [PrimeField F] (params : PoseidonParams F 5)
    (secret : F) (payload : Ptr F) : F :=
  (poseidonPerm params #v[((DomainTag.lurkCommTag : Nat) : F), secret, payload.tag, payload.hash, 0])[1]

/-! ## Private Bit & Arithmetic Helpers -/

section Helpers

variable {F : Type} [FieldModel F]

private theorem vector_getElem_take_eq {α : Type} {k n : Nat} (v : Vector α n)
    (i : Nat) (hi : i < min k n) :
    (v.take k)[i] = v[i]'(Nat.lt_of_lt_of_le hi (Nat.min_le_right k n)) := by
  cases v
  simp [Vector.take_eq_extract, Vector.extract]

private theorem vector_map_take {α β : Type} {k n : Nat} (f : α → β) (v : Vector α n) :
    (v.take k).map f = (v.map f).take k := by
  ext i hi
  rw [Vector.getElem_map, vector_getElem_take_eq, vector_getElem_take_eq, Vector.getElem_map]

private theorem vector_getElem_fin_take {α : Type} {k n : Nat} (v : Vector α n)
    (i : Fin (min k n)) :
    (v.take k)[i] = v[(⟨i.val, Nat.lt_of_lt_of_le i.isLt (Nat.min_le_right k n)⟩ : Fin n)] :=
  vector_getElem_take_eq v i.val i.isLt

private theorem bitsToNat_take {k n : Nat} (hk : k ≤ n) (x : Nat) (bits : Vector F n)
    (hbits : ∀ i : Fin n, bits[i] = if x.testBit i.val then 1 else 0) :
    bitsToNat (bits.take k) = x % 2 ^ k := by
  have htake : ∀ i (hi : i < min k n),
      (bits.take k)[i] = if x.testBit i then 1 else 0 := by
    intro i hi
    rw [vector_getElem_take_eq bits i hi]
    exact hbits ⟨i, Nat.lt_of_lt_of_le hi (Nat.min_le_right k n)⟩
  have h := bitsPrefixNat_of_testBit x (bits.take k) htake (min k n) (Nat.le_refl _)
  simpa [bitsToNat, Nat.min_eq_left hk] using h

private theorem toNat_add_of_lt {a b : F}
    (h : FieldModel.toNat a + FieldModel.toNat b < FieldModel.modulus F) :
    FieldModel.toNat (a + b) = FieldModel.toNat a + FieldModel.toNat b := by
  rw [FieldModel.toNat_add, Nat.mod_eq_of_lt h]

private theorem toNat_mul_of_lt {a b : F}
    (h : FieldModel.toNat a * FieldModel.toNat b < FieldModel.modulus F) :
    FieldModel.toNat (a * b) = FieldModel.toNat a * FieldModel.toNat b := by
  rw [FieldModel.toNat_mul, Nat.mod_eq_of_lt h]

private theorem diff_pow2_toNat (k : Nat) (hk : 2 ^ (k + 1) ≤ FieldModel.modulus F)
    {x y : F} (hx : FieldModel.toNat x < 2 ^ k) (hy : FieldModel.toNat y < 2 ^ k) :
    FieldModel.toNat (x + pow2 k - y) = FieldModel.toNat x + 2 ^ k - FieldModel.toNat y ∧
    FieldModel.toNat x + 2 ^ k - FieldModel.toNat y < 2 ^ (k + 1) := by
  set D := FieldModel.toNat x + 2 ^ k - FieldModel.toNat y
  have hD_lt : D < 2 ^ (k + 1) := by
    rw [Nat.pow_succ]
    omega
  have hD_add : D + FieldModel.toNat y = FieldModel.toNat x + 2 ^ k := by omega
  have hcast : ((D : Nat) : F) = x + pow2 k - y := by
    have h1 : ((D + FieldModel.toNat y : Nat) : F) = ((FieldModel.toNat x + 2 ^ k : Nat) : F) :=
      congrArg (Nat.cast (R := F)) hD_add
    simp only [Nat.cast_add, FieldModel.cast_toNat] at h1
    change ((D : Nat) : F) + y = x + pow2 k at h1
    linear_combination h1
  have htoNat : FieldModel.toNat (x + pow2 k - y) = D := by
    rw [← hcast, FieldModel.toNat_natCast_of_lt (Nat.lt_of_lt_of_le hD_lt hk)]
  exact ⟨htoNat, hD_lt⟩

private theorem testBit_top_of_diff (k : Nat) {a b : Nat} (ha : a < 2 ^ k) (hb : b < 2 ^ k) :
    (a + 2 ^ k - b).testBit k = decide (b ≤ a) := by
  rw [Nat.testBit_eq_decide_div_mod_eq]
  have hpos : 0 < 2 ^ k := Nat.two_pow_pos k
  set D := a + 2 ^ k - b
  by_cases hle : b ≤ a
  · have hD_ge : 2 ^ k ≤ D := by omega
    have hD_ub : D < 2 * 2 ^ k := by omega
    have hdiv1 : D / 2 ^ k = 1 := by
      have h1 : 1 ≤ D / 2 ^ k := (Nat.le_div_iff_mul_le hpos).mpr (by omega)
      have h2 : D / 2 ^ k < 2 := (Nat.div_lt_iff_lt_mul hpos).mpr (by omega)
      omega
    simp [hle, hdiv1]
  · have hD_small : D < 2 ^ k := by omega
    simp [hle, Nat.div_eq_of_lt hD_small]

private theorem two_pow_lt_two_pow_succ (k : Nat) : 2 ^ k < 2 ^ (k + 1) :=
  Nat.pow_lt_pow_right (by omega) (Nat.lt_succ_self k)

private theorem two_pow_64_le_129 : (2 : Nat) ^ 64 ≤ 2 ^ 129 :=
  Nat.pow_le_pow_right (by omega) (by omega)

end Helpers

/-! ## Compacted Poseidon Hash Gadgets -/

section PoseidonProofs

variable {F H : Type} [FieldModel F]

/-- Specification of `poseidonHashPtrsCompact`: exact agreement with native `poseidonHashPtrs`. -/
def poseidonHashPtrsCompactSpec (params : PoseidonParams F 5) :
    Spec F H (Both Ptr Ptr) Single where
  post ab out := out = poseidonHashPtrs params ab.1 ab.2

theorem poseidonHashPtrsCompact_sound (params : PoseidonParams F 5) :
    (poseidonHashPtrsCompactSpec (F := F) (H := H) params).Sound
      (fun ab => poseidonHashPtrsCompact (H := H) params ab.1 ab.2) := by
  intro n env ⟨a, b⟩ _ hc
  circuit_simp [poseidonHashPtrsCompact] at hc
  have hperm := poseidonPermCompactGadget_sound (F := F) (H := H) params
    n env #v[.const ((DomainTag.merkleArity4 : Nat) : F), a.tag, a.hash, b.tag, b.hash] trivial hc
  simp only [poseidonPermSpec, permSpec, evalShape_vec] at hperm
  simp only [poseidonHashPtrsCompactSpec, evalShape_both, evalShape_ptr, evalShape_single,
    poseidonHashPtrsCompact, poseidonHashPtrs, poseidonHash4]
  circuit_simp
  have h1 := congrArg (fun v : Vector F 5 => v[1]) hperm
  simpa using h1

theorem poseidonHashPtrsCompact_complete (params : PoseidonParams F 5) :
    (poseidonHashPtrsCompactSpec (F := F) (H := H) params).Complete
      (fun ab => poseidonHashPtrsCompact (H := H) params ab.1 ab.2) := by
  intro n h env ⟨a, b⟩ _ _ hh
  circuit_simp [poseidonHashPtrsCompact] at hh ⊢
  exact poseidonPermCompactGadget_complete (F := F) (H := H) params
    n h env #v[.const ((DomainTag.merkleArity4 : Nat) : F), a.tag, a.hash, b.tag, b.hash]
    trivial trivial hh

theorem poseidonHashPtrsCompact_implements (params : PoseidonParams F 5) :
    (poseidonHashPtrsCompactSpec (F := F) (H := H) params).Implements
      (fun ab => poseidonHashPtrsCompact (H := H) params ab.1 ab.2) :=
  ⟨poseidonHashPtrsCompact_sound params, poseidonHashPtrsCompact_complete params⟩

/-- Specification of `poseidonCommHashCompact`: exact agreement with native `poseidonCommHash`. -/
def poseidonCommHashCompactSpec (params : PoseidonParams F 5) :
    Spec F H (Both Single Ptr) Single where
  post sp out := out = poseidonCommHash params sp.1 sp.2

theorem poseidonCommHashCompact_sound (params : PoseidonParams F 5) :
    (poseidonCommHashCompactSpec (F := F) (H := H) params).Sound
      (fun sp => poseidonCommHashCompact (H := H) params sp.1 sp.2) := by
  intro n env ⟨secret, payload⟩ _ hc
  circuit_simp [poseidonCommHashCompact] at hc
  have hperm := poseidonPermCompactGadget_sound (F := F) (H := H) params
    n env #v[.const ((DomainTag.lurkCommTag : Nat) : F), secret, payload.tag, payload.hash, 0]
    trivial hc
  simp only [poseidonPermSpec, permSpec, evalShape_vec] at hperm
  simp only [poseidonCommHashCompactSpec, evalShape_both, evalShape_single, evalShape_ptr,
    poseidonCommHashCompact, poseidonCommHash]
  circuit_simp
  have h1 := congrArg (fun v : Vector F 5 => v[1]) hperm
  simpa using h1

theorem poseidonCommHashCompact_complete (params : PoseidonParams F 5) :
    (poseidonCommHashCompactSpec (F := F) (H := H) params).Complete
      (fun sp => poseidonCommHashCompact (H := H) params sp.1 sp.2) := by
  intro n h env ⟨secret, payload⟩ _ _ hh
  circuit_simp [poseidonCommHashCompact] at hh ⊢
  exact poseidonPermCompactGadget_complete (F := F) (H := H) params
    n h env #v[.const ((DomainTag.lurkCommTag : Nat) : F), secret, payload.tag, payload.hash, 0]
    trivial trivial hh

theorem poseidonCommHashCompact_implements (params : PoseidonParams F 5) :
    (poseidonCommHashCompactSpec (F := F) (H := H) params).Implements
      (fun sp => poseidonCommHashCompact (H := H) params sp.1 sp.2) :=
  ⟨poseidonCommHashCompact_sound params, poseidonCommHashCompact_complete params⟩

end PoseidonProofs

/-! ## Conditional Advice-Backed Opening Gadgets -/

section CondOpenProofs

variable {F H : Type} [FieldModel F]

/-- Specification of `condUnconsPair`:
- **Soundness** (unconditional): whenever `active = 1`, `p.tag = expectedTag` and
  `poseidonHashPtrs params out.1 out.2 = p.hash`.
- **Completeness**: succeeds whenever `active = 0`, or whenever `active = 1`, `p.tag = expectedTag`,
  and `consPreimage (proj h) p.hash = some (a, b)` with `poseidonHashPtrs params a b = p.hash`. -/
def condUnconsPairSpec {UserH : Type} [HasConsPreimage UserH F] (proj : H → UserH)
    (params : PoseidonParams F 5) (expectedTag : F) :
    Spec F H (Both Single Ptr) (Both Ptr Ptr) where
  advice h ap :=
    ap.1 = 0 ∨
    (ap.1 = 1 ∧ ap.2.tag = expectedTag ∧
      ∃ a b, HasConsPreimage.consPreimage (proj h) ap.2.hash = some (a, b) ∧
        poseidonHashPtrs params a b = ap.2.hash)
  post ap out :=
    ap.1 = 1 → ap.2.tag = expectedTag ∧ poseidonHashPtrs params out.1 out.2 = ap.2.hash

theorem condUnconsPair_sound {UserH : Type} [HasConsPreimage UserH F] (proj : H → UserH)
    (params : PoseidonParams F 5) (expectedTag : F) :
    (condUnconsPairSpec (F := F) (H := H) proj params expectedTag).Sound
      (fun ap => condUnconsPair (H := H) proj params ap.1 expectedTag ap.2) := by
  intro n env ⟨active, p⟩ _ hc
  simp only [condUnconsPairSpec, evalShape_both, evalShape_single, evalShape_ptr]
  intro hact
  circuit_simp [condUnconsPair] at hc ⊢
  obtain ⟨hcHash, hcTag, hcEq⟩ := hc
  set a : Ptr (Lin F) := ⟨.var (.aux n), .var (.aux (n + 1))⟩
  set b : Ptr (Lin F) := ⟨.var (.aux (n + 2)), .var (.aux (n + 3))⟩
  have hH := poseidonHashPtrsCompact_sound (F := F) (H := H) params (n + 4) env (a, b) trivial hcHash
  simp only [poseidonHashPtrsCompactSpec, evalShape_both, evalShape_ptr, evalShape_single,
    a, b, Lin.eval_var, Env.get] at hH
  have hT := condAssertEq_sound (F := F) (H := H) "condUnconsPair tag" _ env
    (active, (p.tag, .const expectedTag)) trivial hcTag
  have hE := condAssertEq_sound (F := F) (H := H) "condUnconsPair hash" _ env
    (active, ((poseidonHashPtrsCompact (H := H) params a b).output (n + 4), p.hash)) trivial hcEq
  simp only [condAssertEqSpec, evalShape_both, evalShape_single, Lin.eval_const] at hT hE
  have htag := eq_of_cond_one hT hact
  have heq := eq_of_cond_one hE hact
  refine ⟨htag, ?_⟩
  rw [← hH]
  exact heq

theorem condUnconsPair_complete {UserH : Type} [HasConsPreimage UserH F] (proj : H → UserH)
    (params : PoseidonParams F 5) (expectedTag : F) :
    (condUnconsPairSpec (F := F) (H := H) proj params expectedTag).Complete
      (fun ap => condUnconsPair (H := H) proj params ap.1 expectedTag ap.2) := by
  intro n h env ⟨active, p⟩ _ hadv hh
  simp only [condUnconsPairSpec, evalShape_both, evalShape_single, evalShape_ptr] at hadv
  circuit_simp [condUnconsPair, Circuit.allocCount_ops] at hh ⊢
  obtain ⟨hgen, hhHash, hhTag, hhEq⟩ := hh
  set a : Ptr (Lin F) := ⟨.var (.aux n), .var (.aux (n + 1))⟩
  set b : Ptr (Lin F) := ⟨.var (.aux (n + 2)), .var (.aux (n + 3))⟩
  have hcHash := poseidonHashPtrsCompact_complete (F := F) (H := H) params (n + 4) h env (a, b)
    trivial trivial hhHash
  have hH := poseidonHashPtrsCompact_sound (F := F) (H := H) params (n + 4) env (a, b) trivial hcHash
  simp only [poseidonHashPtrsCompactSpec, evalShape_both, evalShape_ptr, evalShape_single] at hH
  rcases hadv with h0 | ⟨h1, htag, a0, b0, hpre, hhash⟩
  · exact ⟨hcHash,
      condAssertEq_complete (F := F) (H := H) "condUnconsPair tag" _ h env
        (active, (p.tag, .const expectedTag)) trivial (Or.inl h0) trivial hhTag,
      condAssertEq_complete (F := F) (H := H) "condUnconsPair hash" _ h env
        (active, ((poseidonHashPtrsCompact (H := H) params a b).output (n + 4), p.hash))
        trivial (Or.inl h0) trivial hhEq⟩
  · have h0' : env.aux n = a0.tag := by simpa [h1, hpre] using hgen 0 (by omega)
    have h1' : env.aux (n + 1) = a0.hash := by simpa [h1, hpre] using hgen 1 (by omega)
    have h2' : env.aux (n + 2) = b0.tag := by simpa [h1, hpre] using hgen 2 (by omega)
    have h3' : env.aux (n + 3) = b0.hash := by simpa [h1, hpre] using hgen 3 (by omega)
    have ha_eq : (⟨a.tag.eval env, a.hash.eval env⟩ : Ptr F) = a0 := by
      cases a0; simp [a, h0', h1']
    have hb_eq : (⟨b.tag.eval env, b.hash.eval env⟩ : Ptr F) = b0 := by
      cases b0; simp [b, h2', h3']
    have hh_eq : ((poseidonHashPtrsCompact (H := H) params a b).output (n + 4)).eval env =
        p.hash.eval env := by
      rw [hH, ha_eq, hb_eq, hhash]
    exact ⟨hcHash,
      condAssertEq_complete (F := F) (H := H) "condUnconsPair tag" _ h env
        (active, (p.tag, .const expectedTag)) trivial (Or.inr htag) trivial hhTag,
      condAssertEq_complete (F := F) (H := H) "condUnconsPair hash" _ h env
        (active, ((poseidonHashPtrsCompact (H := H) params a b).output (n + 4), p.hash))
        trivial (Or.inr hh_eq) trivial hhEq⟩

theorem condUnconsPair_implements {UserH : Type} [HasConsPreimage UserH F] (proj : H → UserH)
    (params : PoseidonParams F 5) (expectedTag : F) :
    (condUnconsPairSpec (F := F) (H := H) proj params expectedTag).Implements
      (fun ap => condUnconsPair (H := H) proj params ap.1 expectedTag ap.2) :=
  ⟨condUnconsPair_sound proj params expectedTag, condUnconsPair_complete proj params expectedTag⟩

/-- Under an honest witness, when `active = 1` and `consPreimage (proj h) p.hash = some (a, b)`,
`condUnconsPair` outputs `(a, b)`. -/
theorem condUnconsPair_honest_output {UserH : Type} [HasConsPreimage UserH F] (proj : H → UserH)
    (params : PoseidonParams F 5) (expectedTag : F) (n : Nat) (h : H) (env : Env F)
    (active : Lin F) (p : Ptr (Lin F)) (a b : Ptr F)
    (hact : active.eval env = 1)
    (hpre : HasConsPreimage.consPreimage (proj h) (p.hash.eval env) = some (a, b))
    (hh : Honest h env n ((condUnconsPair (H := H) proj params active expectedTag p).ops n)) :
    evalShape (In := Both Ptr Ptr) env
      ((condUnconsPair (H := H) proj params active expectedTag p).output n) = (a, b) := by
  circuit_simp [condUnconsPair] at hh ⊢
  obtain ⟨hgen, _, _, _⟩ := hh
  have h0' : env.aux n = a.tag := by simpa [hact, hpre] using hgen 0 (by omega)
  have h1' : env.aux (n + 1) = a.hash := by simpa [hact, hpre] using hgen 1 (by omega)
  have h2' : env.aux (n + 2) = b.tag := by simpa [hact, hpre] using hgen 2 (by omega)
  have h3' : env.aux (n + 3) = b.hash := by simpa [hact, hpre] using hgen 3 (by omega)
  cases a; cases b
  simp [evalShape_ptr, h0', h1', h2', h3']

/-- Specification of `condOpenComm`:
- **Soundness** (unconditional): whenever `active = 1`,
  `poseidonCommHash params out.1 out.2 = digest`.
- **Completeness**: succeeds whenever `active = 0`, or whenever `active = 1` and
  `commPreimage (proj h) digest = some (s, v)` with `poseidonCommHash params s v = digest`. -/
def condOpenCommSpec {UserH : Type} [HasCommPreimage UserH F] (proj : H → UserH)
    (params : PoseidonParams F 5) :
    Spec F H Pair (Both Single Ptr) where
  advice h ad :=
    ad.1 = 0 ∨
    (ad.1 = 1 ∧
      ∃ s v, HasCommPreimage.commPreimage (proj h) ad.2 = some (s, v) ∧
        poseidonCommHash params s v = ad.2)
  post ad out :=
    ad.1 = 1 → poseidonCommHash params out.1 out.2 = ad.2

theorem condOpenComm_sound {UserH : Type} [HasCommPreimage UserH F] (proj : H → UserH)
    (params : PoseidonParams F 5) :
    (condOpenCommSpec (F := F) (H := H) proj params).Sound
      (fun ad => condOpenComm (H := H) proj params ad.1 ad.2) := by
  intro n env ⟨active, digest⟩ _ hc
  simp only [condOpenCommSpec, evalShape_both, evalShape_single, evalShape_ptr]
  intro hact
  circuit_simp [condOpenComm] at hc ⊢
  obtain ⟨hcHash, hcEq⟩ := hc
  set secret : Lin F := .var (.aux n)
  set payload : Ptr (Lin F) := ⟨.var (.aux (n + 1)), .var (.aux (n + 2))⟩
  have hH := poseidonCommHashCompact_sound (F := F) (H := H) params (n + 3) env (secret, payload)
    trivial hcHash
  simp only [poseidonCommHashCompactSpec, evalShape_both, evalShape_single, evalShape_ptr,
    secret, payload, Lin.eval_var, Env.get] at hH
  have hE := condAssertEq_sound (F := F) (H := H) "condOpenComm hash" _ env
    (active, ((poseidonCommHashCompact (H := H) params secret payload).output (n + 3), digest))
    trivial hcEq
  simp only [condAssertEqSpec, evalShape_both, evalShape_single] at hE
  have heq := eq_of_cond_one hE hact
  rw [← hH]
  exact heq

theorem condOpenComm_complete {UserH : Type} [HasCommPreimage UserH F] (proj : H → UserH)
    (params : PoseidonParams F 5) :
    (condOpenCommSpec (F := F) (H := H) proj params).Complete
      (fun ad => condOpenComm (H := H) proj params ad.1 ad.2) := by
  intro n h env ⟨active, digest⟩ _ hadv hh
  simp only [condOpenCommSpec, evalShape_both, evalShape_single] at hadv
  circuit_simp [condOpenComm, Circuit.allocCount_ops] at hh ⊢
  obtain ⟨hgen, hhHash, hhEq⟩ := hh
  set secret : Lin F := .var (.aux n)
  set payload : Ptr (Lin F) := ⟨.var (.aux (n + 1)), .var (.aux (n + 2))⟩
  have hcHash := poseidonCommHashCompact_complete (F := F) (H := H) params (n + 3) h env
    (secret, payload) trivial trivial hhHash
  have hH := poseidonCommHashCompact_sound (F := F) (H := H) params (n + 3) env (secret, payload)
    trivial hcHash
  simp only [poseidonCommHashCompactSpec, evalShape_both, evalShape_single, evalShape_ptr] at hH
  rcases hadv with h0 | ⟨h1, s0, v0, hpre, hhash⟩
  · exact ⟨hcHash,
      condAssertEq_complete (F := F) (H := H) "condOpenComm hash" _ h env
        (active, ((poseidonCommHashCompact (H := H) params secret payload).output (n + 3), digest))
        trivial (Or.inl h0) trivial hhEq⟩
  · have h0' : env.aux n = s0 := by simpa [h1, hpre] using hgen 0 (by omega)
    have h1' : env.aux (n + 1) = v0.tag := by simpa [h1, hpre] using hgen 1 (by omega)
    have h2' : env.aux (n + 2) = v0.hash := by simpa [h1, hpre] using hgen 2 (by omega)
    have hv_eq : (⟨payload.tag.eval env, payload.hash.eval env⟩ : Ptr F) = v0 := by
      cases v0; simp [payload, h1', h2']
    have hh_eq : ((poseidonCommHashCompact (H := H) params secret payload).output (n + 3)).eval env =
        digest.eval env := by
      rw [hH, show secret.eval env = s0 from h0', hv_eq, hhash]
    exact ⟨hcHash,
      condAssertEq_complete (F := F) (H := H) "condOpenComm hash" _ h env
        (active, ((poseidonCommHashCompact (H := H) params secret payload).output (n + 3), digest))
        trivial (Or.inr hh_eq) trivial hhEq⟩

theorem condOpenComm_implements {UserH : Type} [HasCommPreimage UserH F] (proj : H → UserH)
    (params : PoseidonParams F 5) :
    (condOpenCommSpec (F := F) (H := H) proj params).Implements
      (fun ad => condOpenComm (H := H) proj params ad.1 ad.2) :=
  ⟨condOpenComm_sound proj params, condOpenComm_complete proj params⟩

/-- Under an honest witness, when `active = 1` and `commPreimage (proj h) digest = some (s, v)`,
`condOpenComm` outputs `(s, v)`. -/
theorem condOpenComm_honest_output {UserH : Type} [HasCommPreimage UserH F] (proj : H → UserH)
    (params : PoseidonParams F 5) (n : Nat) (h : H) (env : Env F)
    (active digest : Lin F) (s : F) (v : Ptr F)
    (hact : active.eval env = 1)
    (hpre : HasCommPreimage.commPreimage (proj h) (digest.eval env) = some (s, v))
    (hh : Honest h env n ((condOpenComm (H := H) proj params active digest).ops n)) :
    evalShape (In := Both Single Ptr) env
      ((condOpenComm (H := H) proj params active digest).output n) = (s, v) := by
  circuit_simp [condOpenComm] at hh ⊢
  obtain ⟨hgen, _, _⟩ := hh
  have h0' : env.aux n = s := by simpa [hact, hpre] using hgen 0 (by omega)
  have h1' : env.aux (n + 1) = v.tag := by simpa [hact, hpre] using hgen 1 (by omega)
  have h2' : env.aux (n + 2) = v.hash := by simpa [hact, hpre] using hgen 2 (by omega)
  cases v
  exact Prod.ext h0' (Ptr.ext h1' h2')

end CondOpenProofs

/-! ## Zero-Gated `U64` Arithmetic and Truncation Gadgets -/

section U64Proofs

variable {F H : Type} [FieldModel F]

/-! ### `u64Add` -/

/-- Specification of `u64Add`: when `active = 0`, outputs `0` (for arbitrary `a, b`); when
`active = 1` and `toNat a, toNat b < 2 ^ 64`, outputs `((toNat a + toNat b) % 2 ^ 64 : F)`. -/
def u64AddSpec : Spec F H (Triple Single Single Single) Single where
  pre cab := IsBool cab.1 ∧
    (cab.1 = 1 → FieldModel.toNat cab.2.1 < 2 ^ 64 ∧ FieldModel.toNat cab.2.2 < 2 ^ 64)
  post cab out :=
    out = if cab.1 = 1 then
      (((FieldModel.toNat cab.2.1 + FieldModel.toNat cab.2.2) % 2 ^ 64 : Nat) : F)
    else 0

theorem u64Add_sound (hmod : 2 ^ 65 ≤ FieldModel.modulus F) :
    (u64AddSpec (F := F) (H := H)).Sound
      (fun cab => u64Add (H := H) cab.1 cab.2.1 cab.2.2) := by
  intro n env ⟨active, a, b⟩ hpre hc
  simp only [u64AddSpec, evalShape_both, evalShape_single] at hpre ⊢
  dsimp only [u64Add] at hc ⊢
  simp only [constraintsHold_scope, output_scope] at hc ⊢
  let P : Lin F → Prop := fun o =>
    o.eval env = if active.eval env = 1 then
      (((FieldModel.toNat (a.eval env) + FieldModel.toNat (b.eval env)) % 2 ^ 64 : Nat) : F)
    else 0
  refine bind_sound_step (P := P) (x := (active, a)) (mul_sound (F := F) (H := H)) hc trivial
    fun a' _ ha' hc => ?_
  refine bind_sound_step (P := P) (x := (active, b)) (mul_sound (F := F) (H := H)) hc trivial
    fun b' _ hb' hc => ?_
  refine bind_sound_step (P := P) (x := a' + b')
    (toBits_sound_canonical (F := F) (H := H) 65 hmod) hc trivial fun bits _ hbits hc => ?_
  simp only [mulSpec, toBitsCanonicalSpec, evalShape_both, evalShape_single, evalShape_vec]
    at ha' hb' hbits
  have hboolTake : ∀ i : Fin 64, IsBool (((bits.take 64).map (Lin.eval env))[i]) := fun i => by
    rw [vector_map_take, vector_getElem_fin_take]
    exact hbits.1 ⟨i.val, by omega⟩
  have hfb := fromBits_sound (F := F) (H := H) 64 _ env (bits.take 64) hboolTake hc
  simp only [fromBitsSpec, evalShape_vec, evalShape_single] at hfb
  have hnatTake : bitsToNat ((bits.take 64).map (Lin.eval env)) =
      FieldModel.toNat ((a' + b').eval env) % 2 ^ 64 := by
    rw [vector_map_take]
    exact bitsToNat_take (by omega) (FieldModel.toNat ((a' + b').eval env))
      (bits.map (Lin.eval env)) hbits.2.2.2
  simp only [P]
  rw [hfb, hnatTake, Lin.eval_add, ha', hb']
  rcases hpre.1 with h0 | h1
  · simp [h0]
  · simp only [h1, one_mul, ↓reduceIte]
    have ⟨ha64, hb64⟩ := hpre.2 h1
    have hsum_lt : FieldModel.toNat (a.eval env) + FieldModel.toNat (b.eval env) <
        FieldModel.modulus F :=
      Nat.lt_of_lt_of_le (by omega) hmod
    rw [toNat_add_of_lt hsum_lt]

theorem u64Add_complete (hmod : 2 ^ 65 ≤ FieldModel.modulus F) :
    (u64AddSpec (F := F) (H := H)).Complete
      (fun cab => u64Add (H := H) cab.1 cab.2.1 cab.2.2) := by
  intro n h env ⟨active, a, b⟩ hpre _ hh
  simp only [u64AddSpec, evalShape_both, evalShape_single] at hpre
  dsimp only [u64Add] at hh ⊢
  simp only [honest_scope, constraintsHold_scope] at hh ⊢
  refine bind_complete_step (x := (active, a)) (mul_implements (F := F) (H := H)) hh trivial
    trivial fun a' _ ha' hh => ?_
  refine bind_complete_step (x := (active, b)) (mul_implements (F := F) (H := H)) hh trivial
    trivial fun b' _ hb' hh => ?_
  simp only [mulSpec, evalShape_both, evalShape_single] at ha' hb'
  have hsum_lt65 : FieldModel.toNat ((a' + b').eval env) < 2 ^ 65 := by
    rw [Lin.eval_add, ha', hb']
    rcases hpre.1 with h0 | h1
    · simp [h0]
    · simp only [h1, one_mul]
      have ⟨ha64, hb64⟩ := hpre.2 h1
      rw [toNat_add_of_lt (Nat.lt_of_lt_of_le (by omega) hmod)]
      omega
  refine bind_complete_step (x := a' + b')
    (toBits_implements_canonical (F := F) (H := H) 65 hmod) hh trivial hsum_lt65
    fun bits _ hbits hh => ?_
  simp only [toBitsCanonicalSpec, evalShape_single, evalShape_vec] at hbits
  have hboolTake : ∀ i : Fin 64, IsBool (((bits.take 64).map (Lin.eval env))[i]) := fun i => by
    rw [vector_map_take, vector_getElem_fin_take]
    exact hbits.1 ⟨i.val, by omega⟩
  exact fromBits_complete (F := F) (H := H) 64 _ h env (bits.take 64) hboolTake trivial hh

theorem u64Add_implements (hmod : 2 ^ 65 ≤ FieldModel.modulus F) :
    (u64AddSpec (F := F) (H := H)).Implements
      (fun cab => u64Add (H := H) cab.1 cab.2.1 cab.2.2) :=
  ⟨u64Add_sound hmod, u64Add_complete hmod⟩

/-! ### `u64SubLt` -/

/-- Specification of `u64SubLt`: when `active = 0`, outputs `(0, 1)`; when `active = 1` and
`toNat a, toNat b < 2 ^ 64`, outputs `(((toNat a + 2^64 - toNat b) % 2^64 : F), if toNat b ≤ toNat a then 1 else 0)`. -/
def u64SubLtSpec : Spec F H (Triple Single Single Single) Pair where
  pre cab := IsBool cab.1 ∧
    (cab.1 = 1 → FieldModel.toNat cab.2.1 < 2 ^ 64 ∧ FieldModel.toNat cab.2.2 < 2 ^ 64)
  post cab out :=
    if cab.1 = 1 then
      out.1 = (((FieldModel.toNat cab.2.1 + 2 ^ 64 - FieldModel.toNat cab.2.2) % 2 ^ 64 : Nat) : F) ∧
      out.2 = (if FieldModel.toNat cab.2.2 ≤ FieldModel.toNat cab.2.1 then 1 else 0)
    else
      out = (0, 1)

theorem u64SubLt_sound (hmod : 2 ^ 65 ≤ FieldModel.modulus F) :
    (u64SubLtSpec (F := F) (H := H)).Sound
      (fun cab => u64SubLt (H := H) cab.1 cab.2.1 cab.2.2) := by
  intro n env ⟨active, a, b⟩ hpre hc
  simp only [u64SubLtSpec, evalShape_both, evalShape_single] at hpre ⊢
  dsimp only [u64SubLt] at hc ⊢
  simp only [constraintsHold_scope, output_scope] at hc ⊢
  let P : Lin F × Lin F → Prop := fun out =>
    if active.eval env = 1 then
      out.1.eval env =
        (((FieldModel.toNat (a.eval env) + 2 ^ 64 - FieldModel.toNat (b.eval env)) % 2 ^ 64 : Nat) : F) ∧
      out.2.eval env =
        (if FieldModel.toNat (b.eval env) ≤ FieldModel.toNat (a.eval env) then 1 else 0)
    else
      (out.1.eval env, out.2.eval env) = (0, 1)
  refine bind_sound_step (P := P) (x := (active, a)) (mul_sound (F := F) (H := H)) hc trivial
    fun a' _ ha' hc => ?_
  refine bind_sound_step (P := P) (x := (active, b)) (mul_sound (F := F) (H := H)) hc trivial
    fun b' _ hb' hc => ?_
  refine bind_sound_step (P := P)
    (toBits_sound_canonical (F := F) (H := H) 65 hmod) hc trivial fun bits _ hbits hc => ?_
  simp only [mulSpec, toBitsCanonicalSpec, evalShape_both, evalShape_single, evalShape_vec]
    at ha' hb' hbits
  have hboolTake : ∀ i : Fin 64, IsBool ((bits.take 64)[i].eval env) := fun i => by
    have hi := hbits.1 ⟨i.val, by omega⟩
    have hmap : ((bits.take 64).map (Lin.eval env))[i] = (bits.take 64)[i].eval env :=
      Vector.getElem_map ..
    rw [← hmap, vector_map_take, vector_getElem_fin_take]
    exact hi
  have hdiff : (fromBitsLin (bits.take 64)).eval env =
      ((bitsToNat ((bits.take 64).map (Lin.eval env)) : Nat) : F) :=
    fromBitsLin_eval env (bits.take 64) hboolTake
  have hnatTake := bitsToNat_take (by omega : 64 ≤ 65) _ (bits.map (Lin.eval env)) hbits.2.2.2
  have hbit64 := (Vector.getElem_map (xs := bits) (i := 64) (Lin.eval env) (by omega)).symm.trans
    (hbits.2.2.2 ⟨64, by omega⟩)
  simp only [P, fromBits, Circuit.output_bind_eq, Circuit.output_pure, Circuit.size_pure,
    Nat.add_zero]
  rw [hdiff, vector_map_take, hnatTake, hbit64]
  simp only [Lin.eval_sub, Lin.eval_add, Lin.eval_const, ha', hb']
  rcases hpre.1 with h0 | h1
  · have hpow : FieldModel.toNat (pow2 (F := F) 64) = 2 ^ 64 := by
      simp only [pow2]
      exact FieldModel.toNat_natCast_of_lt (Nat.lt_of_lt_of_le (two_pow_lt_two_pow_succ 64) hmod)
    have htb : (2 ^ 64 : Nat).testBit 64 = true := Nat.testBit_two_pow_self
    simp only [h0, zero_mul, zero_add, sub_zero, zero_ne_one, ↓reduceIte, hpow,
      Nat.mod_self, Nat.cast_zero, htb]
  · simp only [h1, one_mul, ↓reduceIte]
    have ⟨ha64, hb64⟩ := hpre.2 h1
    have ⟨hD_toNat, _⟩ := diff_pow2_toNat 64 hmod ha64 hb64
    rw [hD_toNat, testBit_top_of_diff 64 ha64 hb64]
    exact ⟨rfl, by by_cases hle : FieldModel.toNat (b.eval env) ≤ FieldModel.toNat (a.eval env) <;>
      simp [hle]⟩

theorem u64SubLt_complete (hmod : 2 ^ 65 ≤ FieldModel.modulus F) :
    (u64SubLtSpec (F := F) (H := H)).Complete
      (fun cab => u64SubLt (H := H) cab.1 cab.2.1 cab.2.2) := by
  intro n h env ⟨active, a, b⟩ hpre _ hh
  simp only [u64SubLtSpec, evalShape_both, evalShape_single] at hpre
  dsimp only [u64SubLt] at hh ⊢
  simp only [honest_scope, constraintsHold_scope] at hh ⊢
  refine bind_complete_step (x := (active, a)) (mul_implements (F := F) (H := H)) hh trivial
    trivial fun a' _ ha' hh => ?_
  refine bind_complete_step (x := (active, b)) (mul_implements (F := F) (H := H)) hh trivial
    trivial fun b' _ hb' hh => ?_
  simp only [mulSpec, evalShape_both, evalShape_single] at ha' hb'
  have hdiff_lt65 : FieldModel.toNat ((a' + .const (pow2 64) - b').eval env) < 2 ^ 65 := by
    simp only [Lin.eval_sub, Lin.eval_add, Lin.eval_const, ha', hb']
    rcases hpre.1 with h0 | h1
    · have hpow : FieldModel.toNat (0 + pow2 (F := F) 64 - 0) = 2 ^ 64 := by
        simp only [zero_add, sub_zero, pow2]
        exact FieldModel.toNat_natCast_of_lt (Nat.lt_of_lt_of_le (two_pow_lt_two_pow_succ 64) hmod)
      simp only [h0, zero_mul, hpow]
      exact two_pow_lt_two_pow_succ 64
    · simp only [h1, one_mul]
      have ⟨ha64, hb64⟩ := hpre.2 h1
      have ⟨hD_toNat, hD_lt⟩ := diff_pow2_toNat 64 hmod ha64 hb64
      rw [hD_toNat]
      exact hD_lt
  refine bind_complete_step
    (toBits_implements_canonical (F := F) (H := H) 65 hmod) hh trivial hdiff_lt65
    fun bits _ _ _ => ?_
  simp only [fromBits, Circuit.constraintsHold_bind_eq, Circuit.ops_pure, constraintsHold_nil,
    and_self]

theorem u64SubLt_implements (hmod : 2 ^ 65 ≤ FieldModel.modulus F) :
    (u64SubLtSpec (F := F) (H := H)).Implements
      (fun cab => u64SubLt (H := H) cab.1 cab.2.1 cab.2.2) :=
  ⟨u64SubLt_sound hmod, u64SubLt_complete hmod⟩

/-! ### `u64Mul` -/

/-- Specification of `u64Mul`: when `active = 0`, outputs `0`; when `active = 1` and
`toNat a, toNat b < 2 ^ 64`, outputs `((toNat a * toNat b) % 2 ^ 64 : F)`. -/
def u64MulSpec : Spec F H (Triple Single Single Single) Single where
  pre cab := IsBool cab.1 ∧
    (cab.1 = 1 → FieldModel.toNat cab.2.1 < 2 ^ 64 ∧ FieldModel.toNat cab.2.2 < 2 ^ 64)
  post cab out :=
    out = if cab.1 = 1 then
      (((FieldModel.toNat cab.2.1 * FieldModel.toNat cab.2.2) % 2 ^ 64 : Nat) : F)
    else 0

theorem u64Mul_sound (hmod : 2 ^ 128 ≤ FieldModel.modulus F) :
    (u64MulSpec (F := F) (H := H)).Sound
      (fun cab => u64Mul (H := H) cab.1 cab.2.1 cab.2.2) := by
  intro n env ⟨active, a, b⟩ hpre hc
  simp only [u64MulSpec, evalShape_both, evalShape_single] at hpre ⊢
  dsimp only [u64Mul] at hc ⊢
  simp only [constraintsHold_scope, output_scope] at hc ⊢
  let P : Lin F → Prop := fun o =>
    o.eval env = if active.eval env = 1 then
      (((FieldModel.toNat (a.eval env) * FieldModel.toNat (b.eval env)) % 2 ^ 64 : Nat) : F)
    else 0
  refine bind_sound_step (P := P) (x := (active, a)) (mul_sound (F := F) (H := H)) hc trivial
    fun a' _ ha' hc => ?_
  refine bind_sound_step (P := P) (x := (active, b)) (mul_sound (F := F) (H := H)) hc trivial
    fun b' _ hb' hc => ?_
  refine bind_sound_step (P := P) (x := (a', b')) (mul_sound (F := F) (H := H)) hc trivial
    fun prod _ hprod hc => ?_
  refine bind_sound_step (P := P) (x := prod)
    (toBits_sound_canonical (F := F) (H := H) 128 hmod) hc trivial fun bits _ hbits hc => ?_
  simp only [mulSpec, toBitsCanonicalSpec, evalShape_both, evalShape_single, evalShape_vec]
    at ha' hb' hprod hbits
  have hboolTake : ∀ i : Fin 64, IsBool (((bits.take 64).map (Lin.eval env))[i]) := fun i => by
    rw [vector_map_take, vector_getElem_fin_take]
    exact hbits.1 ⟨i.val, by omega⟩
  have hfb := fromBits_sound (F := F) (H := H) 64 _ env (bits.take 64) hboolTake hc
  simp only [fromBitsSpec, evalShape_vec, evalShape_single] at hfb
  have hnatTake : bitsToNat ((bits.take 64).map (Lin.eval env)) =
      FieldModel.toNat (prod.eval env) % 2 ^ 64 := by
    rw [vector_map_take]
    exact bitsToNat_take (by omega) (FieldModel.toNat (prod.eval env))
      (bits.map (Lin.eval env)) hbits.2.2.2
  simp only [P]
  rw [hfb, hnatTake, hprod, ha', hb']
  rcases hpre.1 with h0 | h1
  · simp [h0]
  · simp only [h1, one_mul, ↓reduceIte]
    have ⟨ha64, hb64⟩ := hpre.2 h1
    have hmul_lt128 : FieldModel.toNat (a.eval env) * FieldModel.toNat (b.eval env) < 2 ^ 128 := by
      calc FieldModel.toNat (a.eval env) * FieldModel.toNat (b.eval env)
          < 2 ^ 64 * 2 ^ 64 := Nat.mul_lt_mul_of_lt_of_lt ha64 hb64
        _ = 2 ^ 128 := by norm_num
    rw [toNat_mul_of_lt (Nat.lt_of_lt_of_le hmul_lt128 hmod)]

theorem u64Mul_complete (hmod : 2 ^ 128 ≤ FieldModel.modulus F) :
    (u64MulSpec (F := F) (H := H)).Complete
      (fun cab => u64Mul (H := H) cab.1 cab.2.1 cab.2.2) := by
  intro n h env ⟨active, a, b⟩ hpre _ hh
  simp only [u64MulSpec, evalShape_both, evalShape_single] at hpre
  dsimp only [u64Mul] at hh ⊢
  simp only [honest_scope, constraintsHold_scope] at hh ⊢
  refine bind_complete_step (x := (active, a)) (mul_implements (F := F) (H := H)) hh trivial
    trivial fun a' _ ha' hh => ?_
  refine bind_complete_step (x := (active, b)) (mul_implements (F := F) (H := H)) hh trivial
    trivial fun b' _ hb' hh => ?_
  refine bind_complete_step (x := (a', b')) (mul_implements (F := F) (H := H)) hh trivial
    trivial fun prod _ hprod hh => ?_
  simp only [mulSpec, evalShape_both, evalShape_single] at ha' hb' hprod
  have hprod_lt128 : FieldModel.toNat (prod.eval env) < 2 ^ 128 := by
    rw [hprod, ha', hb']
    rcases hpre.1 with h0 | h1
    · simp [h0]
    · simp only [h1, one_mul]
      have ⟨ha64, hb64⟩ := hpre.2 h1
      have hmul_lt128 : FieldModel.toNat (a.eval env) * FieldModel.toNat (b.eval env) < 2 ^ 128 := by
        calc FieldModel.toNat (a.eval env) * FieldModel.toNat (b.eval env)
            < 2 ^ 64 * 2 ^ 64 := Nat.mul_lt_mul_of_lt_of_lt ha64 hb64
          _ = 2 ^ 128 := by norm_num
      rw [toNat_mul_of_lt (Nat.lt_of_lt_of_le hmul_lt128 hmod)]
      exact hmul_lt128
  refine bind_complete_step (x := prod)
    (toBits_implements_canonical (F := F) (H := H) 128 hmod) hh trivial hprod_lt128
    fun bits _ hbits hh => ?_
  simp only [toBitsCanonicalSpec, evalShape_single, evalShape_vec] at hbits
  have hboolTake : ∀ i : Fin 64, IsBool (((bits.take 64).map (Lin.eval env))[i]) := fun i => by
    rw [vector_map_take, vector_getElem_fin_take]
    exact hbits.1 ⟨i.val, by omega⟩
  exact fromBits_complete (F := F) (H := H) 64 _ h env (bits.take 64) hboolTake trivial hh

theorem u64Mul_implements (hmod : 2 ^ 128 ≤ FieldModel.modulus F) :
    (u64MulSpec (F := F) (H := H)).Implements
      (fun cab => u64Mul (H := H) cab.1 cab.2.1 cab.2.2) :=
  ⟨u64Mul_sound hmod, u64Mul_complete hmod⟩

/-! ### `u64DivRem` -/

/-- Specification of `u64DivRem`: when `active = 0`, outputs `(0, 0)`; when `active = 1`,
`toNat a < 2 ^ 64`, `0 < toNat b`, and `toNat b < 2 ^ 64`, outputs
`((toNat a / toNat b : F), (toNat a % toNat b : F))`. -/
def u64DivRemSpec : Spec F H (Triple Single Single Single) Pair where
  pre cab := IsBool cab.1 ∧
    (cab.1 = 1 → FieldModel.toNat cab.2.1 < 2 ^ 64 ∧
      0 < FieldModel.toNat cab.2.2 ∧ FieldModel.toNat cab.2.2 < 2 ^ 64)
  post cab out :=
    if cab.1 = 1 then
      out.1 = (((FieldModel.toNat cab.2.1 / FieldModel.toNat cab.2.2 : Nat) : F)) ∧
      out.2 = (((FieldModel.toNat cab.2.1 % FieldModel.toNat cab.2.2 : Nat) : F))
    else
      out = (0, 0)

theorem u64DivRem_sound :
    (u64DivRemSpec (F := F) (H := H)).Sound
      (fun cab => u64DivRem (H := H) cab.1 cab.2.1 cab.2.2) := by
  intro n env ⟨active, a, b⟩ hpre hc
  simp only [u64DivRemSpec, evalShape_both, evalShape_single] at hpre ⊢
  by_cases hmod : 2 ^ 129 ≤ FieldModel.modulus F
  · have hmod64 : 2 ^ 64 ≤ FieldModel.modulus F :=
      Nat.le_trans two_pow_64_le_129 hmod
    dsimp only [u64DivRem] at hc ⊢
    simp only [constraintsHold_scope, output_scope, FieldModel.primeField_modulus,
      decide_eq_true hmod, Lurk.guard_true] at hc ⊢
    rw [Circuit.constraintsHold_bind_eq, Circuit.size_pure, Nat.add_zero] at hc
    replace hc := hc.2
    rw [Circuit.output_bind_eq, Circuit.size_pure, Nat.add_zero]
    let P : Lin F × Lin F → Prop := fun out =>
      if active.eval env = 1 then
        out.1.eval env =
          (((FieldModel.toNat (a.eval env) / FieldModel.toNat (b.eval env) : Nat) : F)) ∧
        out.2.eval env =
          (((FieldModel.toNat (a.eval env) % FieldModel.toNat (b.eval env) : Nat) : F))
      else
        (out.1.eval env, out.2.eval env) = (0, 0)
    refine bind_sound_step (P := P) (x := (active, a)) (mul_sound (F := F) (H := H)) hc trivial
      fun aSafe _ haSafe hc => ?_
    refine bind_sound_step (P := P) (x := (active, (b, (1 : Lin F))))
      (select_sound (F := F) (H := H)) hc hpre.1 fun bSafe n2 hbSafe hc => ?_
    simp only [mulSpec, selectSpec, evalShape_both, evalShape_single, Lin.eval_one]
      at haSafe hbSafe
    circuit_simp at hc ⊢
    obtain ⟨hcQ, hcR, hcDiff, hcMul, hcEq⟩ := hc
    set q : Lin F := .var (.aux n2)
    set r : Lin F := .var (.aux (n2 + 1))
    have hQ := toBits_sound_canonical (F := F) (H := H) 64 hmod64 (n2 + 2) env q trivial hcQ
    have hR := toBits_sound_canonical (F := F) (H := H) 64 hmod64 _ env r trivial hcR
    have hD := toBits_sound_canonical (F := F) (H := H) 64 hmod64 _ env (bSafe - 1 - r) trivial hcDiff
    have hM := mul_sound (F := F) (H := H) _ env (q, bSafe) trivial hcMul
    simp only [toBitsCanonicalSpec, mulSpec, evalShape_both, evalShape_single, evalShape_vec]
      at hQ hR hD hM
    have hEq : q.eval env * bSafe.eval env + r.eval env = aSafe.eval env := by
      circuit_simp [assertEq, eq_constraint_iff] at hcEq
      rwa [hM] at hcEq
    set aN := FieldModel.toNat (aSafe.eval env)
    set bN := FieldModel.toNat (bSafe.eval env)
    set qN := FieldModel.toNat (q.eval env)
    set rN := FieldModel.toNat (r.eval env)
    set dN := FieldModel.toNat ((bSafe - 1 - r).eval env)
    have hq_lt : qN < 2 ^ 64 := hQ.2.1
    have hr_lt : rN < 2 ^ 64 := hR.2.1
    have hd_lt : dN < 2 ^ 64 := hD.2.1
    have haNbN : aN < 2 ^ 64 ∧ 0 < bN ∧ bN < 2 ^ 64 := by
      rcases hpre.1 with h0 | h1
      · simp [aN, bN, haSafe, hbSafe, h0]
      · have ⟨ha64, hbpos, hb64⟩ := hpre.2 h1
        simp only [aN, bN, haSafe, hbSafe, h1, one_mul, ↓reduceIte]
        exact ⟨ha64, hbpos, hb64⟩
    have hr_lt_b : rN < bN := by
      have hcast : ((dN + 1 + rN : Nat) : F) = ((bN : Nat) : F) := by
        simp only [Nat.cast_add, Nat.cast_one, dN, rN, bN, FieldModel.cast_toNat,
          Lin.eval_sub, Lin.eval_one]
        ring
      have hsum_lt : dN + 1 + rN < FieldModel.modulus F :=
        Nat.lt_of_lt_of_le (by omega) hmod
      have hb_lt : bN < FieldModel.modulus F :=
        Nat.lt_of_lt_of_le haNbN.2.2 hmod64
      have hnat_eq : dN + 1 + rN = bN := by
        have h1 := congrArg FieldModel.toNat hcast
        rw [FieldModel.toNat_natCast_of_lt hsum_lt, FieldModel.toNat_natCast_of_lt hb_lt] at h1
        exact h1
      omega
    have hdiv_eq : qN * bN + rN = aN := by
      have hcast : ((qN * bN + rN : Nat) : F) = ((aN : Nat) : F) := by
        simp only [Nat.cast_add, Nat.cast_mul, qN, bN, rN, aN, FieldModel.cast_toNat]
        exact hEq
      have hqb_lt : qN * bN < 2 ^ 128 := by
        calc qN * bN < 2 ^ 64 * 2 ^ 64 := Nat.mul_lt_mul_of_lt_of_lt hq_lt haNbN.2.2
          _ = 2 ^ 128 := by norm_num
      have hlhs_lt : qN * bN + rN < FieldModel.modulus F :=
        Nat.lt_of_lt_of_le (by omega) hmod
      have ha_lt : aN < FieldModel.modulus F :=
        Nat.lt_of_lt_of_le haNbN.1 hmod64
      have h1 := congrArg FieldModel.toNat hcast
      rw [FieldModel.toNat_natCast_of_lt hlhs_lt, FieldModel.toNat_natCast_of_lt ha_lt] at h1
      exact h1
    have hqN_eq : qN = aN / bN := by
      rw [← hdiv_eq, Nat.add_comm, Nat.mul_comm qN bN,
        Nat.add_mul_div_left rN qN haNbN.2.1, Nat.div_eq_of_lt hr_lt_b, Nat.zero_add]
    have hrN_eq : rN = aN % bN := by
      rw [← hdiv_eq, Nat.add_comm, Nat.mul_comm qN bN,
        Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hr_lt_b]
    have hq_val : q.eval env = ((aN / bN : Nat) : F) := by
      rw [← hqN_eq, FieldModel.cast_toNat]
    have hr_val : r.eval env = ((aN % bN : Nat) : F) := by
      rw [← hrN_eq, FieldModel.cast_toNat]
    simp only [P]
    rcases hpre.1 with h0 | h1
    · have hne : active.eval env ≠ 1 := by rw [h0]; exact zero_ne_one
      have haN0 : aN = 0 := by simp [aN, haSafe, h0]
      have hbN1 : bN = 1 := by simp [bN, hbSafe, hne]
      simp [h0, hq_val, hr_val, haN0, hbN1]
    · have haN_eq : aN = FieldModel.toNat (a.eval env) := by simp [aN, haSafe, h1]
      have hbN_eq : bN = FieldModel.toNat (b.eval env) := by simp [bN, hbSafe, h1]
      simp [h1, hq_val, hr_val, haN_eq, hbN_eq]
  · dsimp only [u64DivRem] at hc
    circuit_simp [FieldModel.primeField_modulus, decide_eq_false hmod] at hc

theorem u64DivRem_complete (hmod : 2 ^ 129 ≤ FieldModel.modulus F) :
    (u64DivRemSpec (F := F) (H := H)).Complete
      (fun cab => u64DivRem (H := H) cab.1 cab.2.1 cab.2.2) := by
  intro n h env ⟨active, a, b⟩ hpre _ hh
  have hmod64 : 2 ^ 64 ≤ FieldModel.modulus F :=
    Nat.le_trans two_pow_64_le_129 hmod
  simp only [u64DivRemSpec, evalShape_both, evalShape_single] at hpre
  dsimp only [u64DivRem] at hh ⊢
  simp only [honest_scope, constraintsHold_scope, FieldModel.primeField_modulus,
    decide_eq_true hmod, Lurk.guard_true] at hh ⊢
  rw [Circuit.honest_bind_eq, Circuit.size_pure, Nat.add_zero] at hh
  replace hh := hh.2
  rw [Circuit.constraintsHold_bind_eq, Circuit.ops_pure, Circuit.size_pure, Nat.add_zero]
  refine ⟨constraintsHold_nil env, ?_⟩
  refine bind_complete_step (x := (active, a)) (mul_implements (F := F) (H := H)) hh trivial
    trivial fun aSafe _ haSafe hh => ?_
  refine bind_complete_step (x := (active, (b, (1 : Lin F))))
    (select_implements (F := F) (H := H)) hh hpre.1 trivial fun bSafe n2 hbSafe hh => ?_
  simp only [mulSpec, selectSpec, evalShape_both, evalShape_single, Lin.eval_one]
    at haSafe hbSafe
  circuit_simp at hh ⊢
  obtain ⟨hgen, hhQ, hhR, hhDiff, hhMul, _⟩ := hh
  set q : Lin F := .var (.aux n2)
  set r : Lin F := .var (.aux (n2 + 1))
  set aN := FieldModel.toNat (aSafe.eval env)
  set bN := FieldModel.toNat (bSafe.eval env)
  have haNbN : aN < 2 ^ 64 ∧ 0 < bN ∧ bN < 2 ^ 64 := by
    rcases hpre.1 with h0 | h1
    · simp [aN, bN, haSafe, hbSafe, h0]
    · have ⟨ha64, hbpos, hb64⟩ := hpre.2 h1
      simp only [aN, bN, haSafe, hbSafe, h1, one_mul, ↓reduceIte]
      exact ⟨ha64, hbpos, hb64⟩
  have hbN_ne : bN ≠ 0 := Nat.ne_of_gt haNbN.2.1
  have hq_val : q.eval env = ((aN / bN : Nat) : F) := by
    have h0 := hgen 0 (by omega)
    simpa [q, aN, bN, FieldModel.primeField_toNat, hbN_ne] using h0
  have hr_val : r.eval env = ((aN % bN : Nat) : F) := by
    have h1 := hgen 1 (by omega)
    simpa [r, aN, bN, FieldModel.primeField_toNat, hbN_ne] using h1
  have hq_lt : aN / bN < 2 ^ 64 := Nat.lt_of_le_of_lt (Nat.div_le_self aN bN) haNbN.1
  have hr_lt_b : aN % bN < bN := Nat.mod_lt aN haNbN.2.1
  have hr_lt : aN % bN < 2 ^ 64 := Nat.lt_trans hr_lt_b haNbN.2.2
  have hq_toNat : FieldModel.toNat (q.eval env) = aN / bN := by
    rw [hq_val, FieldModel.toNat_natCast_of_lt (Nat.lt_of_lt_of_le hq_lt hmod64)]
  have hr_toNat : FieldModel.toNat (r.eval env) = aN % bN := by
    rw [hr_val, FieldModel.toNat_natCast_of_lt (Nat.lt_of_lt_of_le hr_lt hmod64)]
  have hdiff_lt : bN - 1 - aN % bN < 2 ^ 64 := by omega
  have hdiff_cast : ((bN - 1 - aN % bN : Nat) : F) = (bSafe - 1 - r).eval env := by
    have hadd : (bN - 1 - aN % bN) + 1 + aN % bN = bN := by omega
    have h1 := congrArg (Nat.cast (R := F)) hadd
    simp only [Nat.cast_add, Nat.cast_one] at h1
    rw [show ((bN : Nat) : F) = bSafe.eval env from FieldModel.cast_toNat _,
      ← hr_val] at h1
    simp only [Lin.eval_sub, Lin.eval_one]
    linear_combination h1
  have hdiff_toNat : FieldModel.toNat ((bSafe - 1 - r).eval env) < 2 ^ 64 := by
    rw [← hdiff_cast, FieldModel.toNat_natCast_of_lt (Nat.lt_of_lt_of_le hdiff_lt hmod64)]
    exact hdiff_lt
  have hcQ := toBits_complete (F := F) (H := H) 64 hmod64 (n2 + 2) h env q trivial
    (show FieldModel.toNat (q.eval env) < 2 ^ 64 from hq_toNat ▸ hq_lt) hhQ
  have hcR := toBits_complete (F := F) (H := H) 64 hmod64 _ h env r trivial
    (show FieldModel.toNat (r.eval env) < 2 ^ 64 from hr_toNat ▸ hr_lt) hhR
  have hcDiff := toBits_complete (F := F) (H := H) 64 hmod64 _ h env (bSafe - 1 - r) trivial
    hdiff_toNat hhDiff
  have hcMul := mul_complete (F := F) (H := H) _ h env (q, bSafe) trivial trivial hhMul
  have hM := mul_sound (F := F) (H := H) _ env (q, bSafe) trivial hcMul
  simp only [mulSpec, evalShape_both, evalShape_single, Circuit.allocCount_ops] at hM
  refine ⟨hcQ, hcR, hcDiff, hcMul, ?_⟩
  circuit_simp [assertEq, eq_constraint_iff, hM]
  rw [hq_val, hr_val, show bSafe.eval env = ((bN : Nat) : F) from (FieldModel.cast_toNat _).symm,
    show aSafe.eval env = ((aN : Nat) : F) from (FieldModel.cast_toNat _).symm]
  have hdiv : aN / bN * bN + aN % bN = aN := by
    rw [Nat.mul_comm]
    exact Nat.div_add_mod aN bN
  rw [← Nat.cast_mul, ← Nat.cast_add, hdiv]

theorem u64DivRem_implements (hmod : 2 ^ 129 ≤ FieldModel.modulus F) :
    (u64DivRemSpec (F := F) (H := H)).Implements
      (fun cab => u64DivRem (H := H) cab.1 cab.2.1 cab.2.2) :=
  ⟨u64DivRem_sound, u64DivRem_complete hmod⟩

/-! ### `u64Truncate` -/

/-- Specification of `u64Truncate`: when `active = 0`, outputs `0`; when `active = 1`, outputs
`((toNat x % 2 ^ 64) : F)`. -/
def u64TruncateSpec : Spec F H Pair Single where
  pre ax := IsBool ax.1
  post ax out :=
    out = if ax.1 = 1 then (((FieldModel.toNat ax.2 % 2 ^ 64 : Nat) : F)) else 0

theorem u64Truncate_sound (fullBits : Nat := 255) (hfull : FieldModel.modulus F ≤ 2 ^ fullBits) :
    (u64TruncateSpec (F := F) (H := H)).Sound
      (fun ax => u64Truncate (H := H) ax.1 ax.2 fullBits) := by
  intro n env ⟨active, x⟩ hpre hc
  simp only [u64TruncateSpec, evalShape_both, evalShape_single] at hpre ⊢
  by_cases hg : 64 ≤ fullBits ∧ 2 ^ 64 ≤ FieldModel.modulus F
  · have hgb : (decide (64 ≤ fullBits) && decide (2 ^ 64 ≤ FieldModel.modulus F)) = true := by
      simp only [Bool.and_eq_true, decide_eq_true_eq]
      exact hg
    dsimp only [u64Truncate] at hc ⊢
    simp only [constraintsHold_scope, output_scope, FieldModel.primeField_modulus, hgb,
      Lurk.guard_true] at hc ⊢
    rw [Circuit.constraintsHold_bind_eq, Circuit.size_pure, Nat.add_zero] at hc
    replace hc := hc.2
    rw [Circuit.output_bind_eq, Circuit.size_pure, Nat.add_zero]
    let P : Lin F → Prop := fun o =>
      o.eval env = if active.eval env = 1 then
        (((FieldModel.toNat (x.eval env) % 2 ^ 64 : Nat) : F))
      else 0
    refine bind_sound_step (P := P) (x := (active, x)) (mul_sound (F := F) (H := H)) hc trivial
      fun x' _ hx' hc => ?_
    refine bind_sound_step (P := P) (x := x')
      (toBitsCanonical_sound (F := F) (H := H) fullBits hfull) hc trivial fun bits _ hbits hc => ?_
    simp only [mulSpec, toBitsStrictModulusSpec, evalShape_both, evalShape_single, evalShape_vec]
      at hx' hbits
    have hboolTake : ∀ i : Fin (min 64 fullBits),
        IsBool (((bits.take 64).map (Lin.eval env))[i]) := fun i => by
      rw [vector_map_take, vector_getElem_fin_take]
      exact hbits.1 ⟨i.val, Nat.lt_of_lt_of_le i.isLt (Nat.min_le_right 64 fullBits)⟩
    have hfb := fromBits_sound (F := F) (H := H) (min 64 fullBits) _ env (bits.take 64) hboolTake hc
    simp only [fromBitsSpec, evalShape_vec, evalShape_single] at hfb
    have hnatTake : bitsToNat ((bits.take 64).map (Lin.eval env)) =
        FieldModel.toNat (x'.eval env) % 2 ^ 64 := by
      rw [vector_map_take]
      exact bitsToNat_take hg.1 (FieldModel.toNat (x'.eval env))
        (bits.map (Lin.eval env)) hbits.2.2.2
    simp only [P]
    rw [hfb, hnatTake, hx']
    rcases hpre with h0 | h1
    · simp [h0]
    · simp [h1]
  · have hgb : (decide (64 ≤ fullBits) && decide (2 ^ 64 ≤ FieldModel.modulus F)) = false := by
      cases h1 : decide (64 ≤ fullBits) <;> cases h2 : decide (2 ^ 64 ≤ FieldModel.modulus F)
      · rfl
      · rfl
      · rfl
      · exact absurd ⟨of_decide_eq_true h1, of_decide_eq_true h2⟩ hg
    dsimp only [u64Truncate] at hc
    circuit_simp [FieldModel.primeField_modulus, hgb] at hc

theorem u64Truncate_complete (fullBits : Nat := 255)
    (h64 : 64 ≤ fullBits)
    (hmod64 : 2 ^ 64 ≤ FieldModel.modulus F)
    (hfull : FieldModel.modulus F ≤ 2 ^ fullBits) :
    (u64TruncateSpec (F := F) (H := H)).Complete
      (fun ax => u64Truncate (H := H) ax.1 ax.2 fullBits) := by
  intro n h env ⟨active, x⟩ _ _ hh
  have hgb : (decide (64 ≤ fullBits) && decide (2 ^ 64 ≤ FieldModel.modulus F)) = true := by
    simp only [Bool.and_eq_true, decide_eq_true_eq]
    exact ⟨h64, hmod64⟩
  dsimp only [u64Truncate] at hh ⊢
  simp only [honest_scope, constraintsHold_scope, FieldModel.primeField_modulus, hgb,
    Lurk.guard_true] at hh ⊢
  rw [Circuit.honest_bind_eq, Circuit.size_pure, Nat.add_zero] at hh
  replace hh := hh.2
  rw [Circuit.constraintsHold_bind_eq, Circuit.ops_pure, Circuit.size_pure, Nat.add_zero]
  refine ⟨constraintsHold_nil env, ?_⟩
  refine bind_complete_step (x := (active, x)) (mul_implements (F := F) (H := H)) hh trivial
    trivial fun x' _ _ hh => ?_
  refine bind_complete_step (x := x')
    (toBitsCanonical_implements (F := F) (H := H) fullBits hfull) hh trivial trivial
    fun bits _ hbits hh => ?_
  simp only [toBitsStrictModulusSpec, evalShape_single, evalShape_vec] at hbits
  have hboolTake : ∀ i : Fin (min 64 fullBits),
      IsBool (((bits.take 64).map (Lin.eval env))[i]) := fun i => by
    rw [vector_map_take, vector_getElem_fin_take]
    exact hbits.1 ⟨i.val, Nat.lt_of_lt_of_le i.isLt (Nat.min_le_right 64 fullBits)⟩
  exact fromBits_complete (F := F) (H := H) (min 64 fullBits) _ h env (bits.take 64) hboolTake
    trivial hh

theorem u64Truncate_implements (fullBits : Nat := 255)
    (h64 : 64 ≤ fullBits)
    (hmod64 : 2 ^ 64 ≤ FieldModel.modulus F)
    (hfull : FieldModel.modulus F ≤ 2 ^ fullBits) :
    (u64TruncateSpec (F := F) (H := H)).Implements
      (fun ax => u64Truncate (H := H) ax.1 ax.2 fullBits) :=
  ⟨u64Truncate_sound fullBits hfull, u64Truncate_complete fullBits h64 hmod64 hfull⟩

end U64Proofs

end LurkProofs.VM
