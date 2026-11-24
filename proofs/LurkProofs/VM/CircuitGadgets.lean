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

/-- Specification of `condUnconsHash`:
- **Soundness** (unconditional): whenever `active = 1`,
  `poseidonHashPtrs params out.1 out.2 = pHash`.
- **Completeness**: succeeds whenever `active = 0`, or whenever `active = 1` and
  `consPreimage (proj h) pHash = some (a, b)` with `poseidonHashPtrs params a b = pHash`. -/
def condUnconsHashSpec {UserH : Type} [HasConsPreimage UserH F] (proj : H → UserH)
    (params : PoseidonParams F 5) :
    Spec F H Pair (Both Ptr Ptr) where
  advice h ap :=
    ap.1 = 0 ∨
    (ap.1 = 1 ∧
      ∃ a b, HasConsPreimage.consPreimage (proj h) ap.2 = some (a, b) ∧
        poseidonHashPtrs params a b = ap.2)
  post ap out :=
    ap.1 = 1 → poseidonHashPtrs params out.1 out.2 = ap.2

theorem condUnconsHash_sound {UserH : Type} [HasConsPreimage UserH F] (proj : H → UserH)
    (params : PoseidonParams F 5) :
    (condUnconsHashSpec (F := F) (H := H) proj params).Sound
      (fun ap => condUnconsHash (H := H) proj params ap.1 ap.2) := by
  intro n env ⟨active, pHash⟩ _ hc
  simp only [condUnconsHashSpec, evalShape_both, evalShape_single, evalShape_ptr]
  intro hact
  circuit_simp [condUnconsHash] at hc ⊢
  obtain ⟨hcHash, hcEq⟩ := hc
  set a : Ptr (Lin F) := ⟨.var (.aux n), .var (.aux (n + 1))⟩
  set b : Ptr (Lin F) := ⟨.var (.aux (n + 2)), .var (.aux (n + 3))⟩
  have hH := poseidonHashPtrsCompact_sound (F := F) (H := H) params (n + 4) env (a, b) trivial hcHash
  simp only [poseidonHashPtrsCompactSpec, evalShape_both, evalShape_ptr, evalShape_single,
    a, b, Lin.eval_var, Env.get] at hH
  have hE := condAssertEq_sound (F := F) (H := H) "condUnconsHash hash" _ env
    (active, ((poseidonHashPtrsCompact (H := H) params a b).output (n + 4), pHash)) trivial hcEq
  simp only [condAssertEqSpec, evalShape_both, evalShape_single] at hE
  have heq := eq_of_cond_one hE hact
  rw [← hH]
  exact heq

theorem condUnconsHash_complete {UserH : Type} [HasConsPreimage UserH F] (proj : H → UserH)
    (params : PoseidonParams F 5) :
    (condUnconsHashSpec (F := F) (H := H) proj params).Complete
      (fun ap => condUnconsHash (H := H) proj params ap.1 ap.2) := by
  intro n h env ⟨active, pHash⟩ _ hadv hh
  simp only [condUnconsHashSpec, evalShape_both, evalShape_single] at hadv
  circuit_simp [condUnconsHash, Circuit.allocCount_ops] at hh ⊢
  obtain ⟨hgen, hhHash, hhEq⟩ := hh
  set a : Ptr (Lin F) := ⟨.var (.aux n), .var (.aux (n + 1))⟩
  set b : Ptr (Lin F) := ⟨.var (.aux (n + 2)), .var (.aux (n + 3))⟩
  have hcHash := poseidonHashPtrsCompact_complete (F := F) (H := H) params (n + 4) h env (a, b)
    trivial trivial hhHash
  have hH := poseidonHashPtrsCompact_sound (F := F) (H := H) params (n + 4) env (a, b) trivial hcHash
  simp only [poseidonHashPtrsCompactSpec, evalShape_both, evalShape_ptr, evalShape_single] at hH
  rcases hadv with h0 | ⟨h1, a0, b0, hpre, hhash⟩
  · exact ⟨hcHash,
      condAssertEq_complete (F := F) (H := H) "condUnconsHash hash" _ h env
        (active, ((poseidonHashPtrsCompact (H := H) params a b).output (n + 4), pHash))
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
        pHash.eval env := by
      rw [hH, ha_eq, hb_eq, hhash]
    exact ⟨hcHash,
      condAssertEq_complete (F := F) (H := H) "condUnconsHash hash" _ h env
        (active, ((poseidonHashPtrsCompact (H := H) params a b).output (n + 4), pHash))
        trivial (Or.inr hh_eq) trivial hhEq⟩

theorem condUnconsHash_implements {UserH : Type} [HasConsPreimage UserH F] (proj : H → UserH)
    (params : PoseidonParams F 5) :
    (condUnconsHashSpec (F := F) (H := H) proj params).Implements
      (fun ap => condUnconsHash (H := H) proj params ap.1 ap.2) :=
  ⟨condUnconsHash_sound proj params, condUnconsHash_complete proj params⟩

/-- Under an honest witness, when `active = 1` and `consPreimage (proj h) pHash = some (a, b)`,
`condUnconsHash` outputs `(a, b)`. -/
theorem condUnconsHash_honest_output {UserH : Type} [HasConsPreimage UserH F] (proj : H → UserH)
    (params : PoseidonParams F 5) (n : Nat) (h : H) (env : Env F)
    (active pHash : Lin F) (a b : Ptr F)
    (hact : active.eval env = 1)
    (hpre : HasConsPreimage.consPreimage (proj h) (pHash.eval env) = some (a, b))
    (hh : Honest h env n ((condUnconsHash (H := H) proj params active pHash).ops n)) :
    evalShape (In := Both Ptr Ptr) env
      ((condUnconsHash (H := H) proj params active pHash).output n) = (a, b) := by
  circuit_simp [condUnconsHash] at hh ⊢
  obtain ⟨hgen, _, _⟩ := hh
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

/-! ## Pooled Poseidon & `U64` Gadgets (F2) -/

section PooledProofs

variable {F H : Type} [FieldModel F]

/-! ### `condUnconsOrHash` -/

def condUnconsOrHashSpec {UserH : Type} [HasConsPreimage UserH F] (proj : H → UserH)
    (params : PoseidonParams F 5) :
    Spec F H (Quad Single Single Ptr Ptr) (Triple Ptr Ptr Single) where
  pre inp := IsBool inp.1
  advice h inp :=
    inp.1 = 0 ∨
    (inp.1 = 1 ∧
      ∃ x y, HasConsPreimage.consPreimage (proj h) inp.2.1 = some (x, y) ∧
        poseidonHashPtrs params x y = inp.2.1)
  post inp out :=
    (inp.1 = 1 → poseidonHashPtrs params out.1 out.2.1 = inp.2.1) ∧
    (inp.1 = 0 → out.2.2 = poseidonHashPtrs params inp.2.2.1 inp.2.2.2)

theorem condUnconsOrHash_sound {UserH : Type} [HasConsPreimage UserH F] (proj : H → UserH)
    (params : PoseidonParams F 5) :
    (condUnconsOrHashSpec (F := F) (H := H) proj params).Sound
      (fun inp => condUnconsOrHash (H := H) proj params inp.1 inp.2.1 inp.2.2.1 inp.2.2.2) := by
  intro n env ⟨activeUncons, pHash, a, b⟩ hpre hc
  simp only [condUnconsOrHashSpec, evalShape_both, evalShape_single, evalShape_ptr] at hpre ⊢
  dsimp only [condUnconsOrHash] at hc ⊢
  simp only [constraintsHold_scope, output_scope] at hc ⊢
  circuit_simp at hc ⊢
  obtain ⟨hc1, hc2, hc3, hc4, hcH, hcEq⟩ := hc
  set x : Ptr (Lin F) := ⟨.var (.aux n), .var (.aux (n + 1))⟩
  set y : Ptr (Lin F) := ⟨.var (.aux (n + 2)), .var (.aux (n + 3))⟩
  have h1 := select_sound (F := F) (H := H) (n + 4) env (activeUncons, x.tag, a.tag) hpre hc1
  have h2 := select_sound (F := F) (H := H) _ env (activeUncons, x.hash, a.hash) hpre hc2
  have h3 := select_sound (F := F) (H := H) _ env (activeUncons, y.tag, b.tag) hpre hc3
  have h4 := select_sound (F := F) (H := H) _ env (activeUncons, y.hash, b.hash) hpre hc4
  have hH := poseidonHashPtrsCompact_sound (F := F) (H := H) params _ env
    (⟨(select activeUncons x.tag a.tag).output (n + 4), (select activeUncons x.hash a.hash).output _⟩,
     ⟨(select activeUncons y.tag b.tag).output _, (select activeUncons y.hash b.hash).output _⟩)
    trivial hcH
  have hE := condAssertEq_sound (F := F) (H := H) "condUnconsOrHash hash" _ env
    (activeUncons, ((poseidonHashPtrsCompact params _ _).output _, pHash)) trivial hcEq
  simp only [selectSpec, poseidonHashPtrsCompactSpec, condAssertEqSpec,
    evalShape_both, evalShape_single, evalShape_ptr, x, y, Lin.eval_var, Env.get] at h1 h2 h3 h4 hH hE
  constructor
  · intro hact
    have heq := eq_of_cond_one hE hact
    rw [hH, h1, h2, h3, h4] at heq
    simpa [hact] using heq
  · intro h0
    rw [hH, h1, h2, h3, h4]
    simp [h0]

theorem condUnconsOrHash_complete {UserH : Type} [HasConsPreimage UserH F] (proj : H → UserH)
    (params : PoseidonParams F 5) :
    (condUnconsOrHashSpec (F := F) (H := H) proj params).Complete
      (fun inp => condUnconsOrHash (H := H) proj params inp.1 inp.2.1 inp.2.2.1 inp.2.2.2) := by
  intro n h env ⟨activeUncons, pHash, a, b⟩ hpre hadv hh
  simp only [condUnconsOrHashSpec, evalShape_both, evalShape_single, evalShape_ptr] at hpre hadv
  circuit_simp [condUnconsOrHash, Circuit.allocCount_ops] at hh ⊢
  obtain ⟨hgen, hh1, hh2, hh3, hh4, hhH, hhEq⟩ := hh
  set x : Ptr (Lin F) := ⟨.var (.aux n), .var (.aux (n + 1))⟩
  set y : Ptr (Lin F) := ⟨.var (.aux (n + 2)), .var (.aux (n + 3))⟩
  have hc1 := select_complete (F := F) (H := H) (n + 4) h env (activeUncons, x.tag, a.tag) hpre trivial hh1
  have hc2 := select_complete (F := F) (H := H) _ h env (activeUncons, x.hash, a.hash) hpre trivial hh2
  have hc3 := select_complete (F := F) (H := H) _ h env (activeUncons, y.tag, b.tag) hpre trivial hh3
  have hc4 := select_complete (F := F) (H := H) _ h env (activeUncons, y.hash, b.hash) hpre trivial hh4
  have h1 := select_sound (F := F) (H := H) (n + 4) env (activeUncons, x.tag, a.tag) hpre hc1
  have h2 := select_sound (F := F) (H := H) _ env (activeUncons, x.hash, a.hash) hpre hc2
  have h3 := select_sound (F := F) (H := H) _ env (activeUncons, y.tag, b.tag) hpre hc3
  have h4 := select_sound (F := F) (H := H) _ env (activeUncons, y.hash, b.hash) hpre hc4
  have hcH := poseidonHashPtrsCompact_complete (F := F) (H := H) params _ h env
    (⟨(select activeUncons x.tag a.tag).output (n + 4), (select activeUncons x.hash a.hash).output _⟩,
     ⟨(select activeUncons y.tag b.tag).output _, (select activeUncons y.hash b.hash).output _⟩)
    trivial trivial hhH
  have hH := poseidonHashPtrsCompact_sound (F := F) (H := H) params _ env
    (⟨(select activeUncons x.tag a.tag).output (n + 4), (select activeUncons x.hash a.hash).output _⟩,
     ⟨(select activeUncons y.tag b.tag).output _, (select activeUncons y.hash b.hash).output _⟩)
    trivial hcH
  simp only [selectSpec, poseidonHashPtrsCompactSpec, evalShape_both, evalShape_single, evalShape_ptr]
    at h1 h2 h3 h4 hH
  refine ⟨hc1, hc2, hc3, hc4, hcH, ?_⟩
  rcases hadv with h0 | ⟨hact, x0, y0, hpre', hhash⟩
  · exact condAssertEq_complete (F := F) (H := H) "condUnconsOrHash hash" _ h env
      (activeUncons, ((poseidonHashPtrsCompact (H := H) params _ _).output _, pHash))
      trivial (Or.inl h0) trivial hhEq
  · have h0' : env.aux n = x0.tag := by simpa [hact, hpre'] using hgen 0 (by omega)
    have h1' : env.aux (n + 1) = x0.hash := by simpa [hact, hpre'] using hgen 1 (by omega)
    have h2' : env.aux (n + 2) = y0.tag := by simpa [hact, hpre'] using hgen 2 (by omega)
    have h3' : env.aux (n + 3) = y0.hash := by simpa [hact, hpre'] using hgen 3 (by omega)
    circuit_simp [condAssertEq]
    apply mul_eq_zero.mpr; right; apply sub_eq_zero.mpr
    rw [hH, h1, h2, h3, h4]
    simp only [hact, ↓reduceIte, x, y, Lin.eval_var, Env.get, h0', h1', h2', h3']
    cases x0; cases y0; exact hhash

theorem condUnconsOrHash_implements {UserH : Type} [HasConsPreimage UserH F] (proj : H → UserH)
    (params : PoseidonParams F 5) :
    (condUnconsOrHashSpec (F := F) (H := H) proj params).Implements
      (fun inp => condUnconsOrHash (H := H) proj params inp.1 inp.2.1 inp.2.2.1 inp.2.2.2) :=
  ⟨condUnconsOrHash_sound proj params, condUnconsOrHash_complete proj params⟩

theorem condUnconsOrHash_honest_output {UserH : Type} [HasConsPreimage UserH F] (proj : H → UserH)
    (params : PoseidonParams F 5) (n : Nat) (h : H) (env : Env F)
    (activeUncons pHash : Lin F) (a b : Ptr (Lin F)) (x y : Ptr F)
    (hact : activeUncons.eval env = 1)
    (hpre : HasConsPreimage.consPreimage (proj h) (pHash.eval env) = some (x, y))
    (hh : Honest h env n ((condUnconsOrHash (H := H) proj params activeUncons pHash a b).ops n)) :
    evalShape (In := Ptr) env ((condUnconsOrHash (H := H) proj params activeUncons pHash a b).output n).1 = x ∧
    evalShape (In := Ptr) env ((condUnconsOrHash (H := H) proj params activeUncons pHash a b).output n).2.1 = y := by
  circuit_simp [condUnconsOrHash] at hh ⊢
  obtain ⟨hgen, _, _, _, _, _, _⟩ := hh
  have h0' : env.aux n = x.tag := by simpa [hact, hpre] using hgen 0 (by omega)
  have h1' : env.aux (n + 1) = x.hash := by simpa [hact, hpre] using hgen 1 (by omega)
  have h2' : env.aux (n + 2) = y.tag := by simpa [hact, hpre] using hgen 2 (by omega)
  have h3' : env.aux (n + 3) = y.hash := by simpa [hact, hpre] using hgen 3 (by omega)
  cases x; cases y
  simp [evalShape_ptr, h0', h1', h2', h3']

/-! ### `condOp1Poseidon` -/

def condOp1PoseidonSpec {UserH : Type} [HasConsPreimage UserH F] [HasCommPreimage UserH F]
    (proj : H → UserH) (params : PoseidonParams F 5) :
    Spec F H (Both (Quad Single Single Single Single) Ptr)
      (Both Ptr (Both Ptr (Triple Single Single Ptr))) where
  pre inp :=
    let ((isCarCdr, opCommit, actCons, actComm), _) := inp
    IsBool isCarCdr ∧ IsBool opCommit ∧ IsBool actCons ∧ IsBool actComm ∧
    (actCons = 1 → isCarCdr = 1 ∧ opCommit = 0) ∧
    (actComm = 1 → isCarCdr = 0 ∧ opCommit = 0) ∧
    (opCommit = 1 → isCarCdr = 0)
  advice h inp :=
    let ((_, _, actCons, actComm), v) := inp
    (actCons = 1 → ∃ a b, HasConsPreimage.consPreimage (proj h) v.hash = some (a, b) ∧
      poseidonHashPtrs params a b = v.hash) ∧
    (actComm = 1 → ∃ s p, HasCommPreimage.commPreimage (proj h) v.hash = some (s, p) ∧
      poseidonCommHash params s p = v.hash)
  post inp out :=
    let ((_, opCommit, actCons, actComm), v) := inp
    let (carPtr, cdrPtr, commitH, commSec, commPayload) := out
    (actCons = 1 → poseidonHashPtrs params carPtr cdrPtr = v.hash) ∧
    (opCommit = 1 → commitH = poseidonCommHash params 0 v) ∧
    (actComm = 1 → poseidonCommHash params commSec commPayload = v.hash)

theorem condOp1Poseidon_sound {UserH : Type} [HasConsPreimage UserH F] [HasCommPreimage UserH F]
    (proj : H → UserH) (params : PoseidonParams F 5) :
    (condOp1PoseidonSpec (F := F) (H := H) proj params).Sound
      (fun inp => condOp1Poseidon (H := H) proj params inp.1.1 inp.1.2.1 inp.1.2.2.1 inp.1.2.2.2 inp.2) := by
  intro n env ⟨⟨isCarCdr, opCommit, actCons, actComm⟩, v⟩ hpre hc
  simp only [condOp1PoseidonSpec, evalShape_both, evalShape_single, evalShape_ptr] at hpre ⊢
  obtain ⟨hCarB, hComB, hActConsB, hActCommB, hConsImp, hCommImp, hComImp⟩ := hpre
  circuit_simp [condOp1Poseidon] at hc ⊢
  obtain ⟨hc1, hc2, hc3, hc4, hcP, hcEq⟩ := hc
  have h1 := select_sound (F := F) (H := H) (n + 4) env (opCommit, (0 : Lin F), .var (.aux n)) hComB hc1
  have h2 := select_sound (F := F) (H := H) _ env (opCommit, v.tag, .var (.aux (n + 1))) hComB hc2
  have h3 := select_sound (F := F) (H := H) _ env (opCommit, v.hash, .var (.aux (n + 2))) hComB hc3
  have h4 := mul_sound (F := F) (H := H) _ env (isCarCdr, .var (.aux (n + 3))) trivial hc4
  have hP := poseidonPermCompactGadget_sound (F := F) (H := H) params _ env _ trivial hcP
  have hE := condAssertEq_sound (F := F) (H := H) "condOp1Poseidon open hash" _ env
    (actCons + actComm, (((poseidonPermCompactGadget (H := H) params _).output _)[1], v.hash))
    trivial hcEq
  simp only [selectSpec, mulSpec, poseidonPermSpec, permSpec, condAssertEqSpec,
    evalShape_both, evalShape_single, evalShape_vec, Lin.eval_zero, Lin.eval_var, Env.get,
    Lin.eval_add] at h1 h2 h3 h4 hP hE
  have hOut1 := congrArg (fun vec : Vector F 5 => vec[1]) hP
  simp only [Vector.getElem_map] at hOut1
  refine ⟨?_, ?_, ?_⟩
  · intro hact1
    have ⟨hcc1, hoc0⟩ := hConsImp hact1
    have hcomm0 : actComm.eval env = 0 := by
      rcases hActCommB with h0 | h1'
      · exact h0
      · exact absurd (hcc1.symm.trans (hCommImp h1').1) one_ne_zero
    have heq := eq_of_cond_one hE (by simp [hact1, hcomm0])
    rw [hOut1] at heq
    have hl0 : ((DomainTag.lurkCommTag : Nat) : F) +
        ((DomainTag.merkleArity4 : Nat) : F) * 1 - ((DomainTag.lurkCommTag : Nat) : F) * 1 =
        ((DomainTag.merkleArity4 : Nat) : F) := by ring
    simpa [poseidonHashPtrs, poseidonHash4, h1, h2, h3, h4, hcc1, hoc0, hl0] using heq
  · intro hoc1
    have hcc0 := hComImp hoc1
    rw [hOut1]
    simp [poseidonCommHash, h1, h2, h3, h4, hoc1, hcc0]
  · intro hact1
    have ⟨hcc0, hoc0⟩ := hCommImp hact1
    have hcons0 : actCons.eval env = 0 := by
      rcases hActConsB with h0 | h1'
      · exact h0
      · exact absurd (hcc0.symm.trans (hConsImp h1').1) zero_ne_one
    have heq := eq_of_cond_one hE (by simp [hact1, hcons0])
    rw [hOut1] at heq
    simpa [poseidonCommHash, h1, h2, h3, h4, hcc0, hoc0] using heq

theorem condOp1Poseidon_complete {UserH : Type} [HasConsPreimage UserH F] [HasCommPreimage UserH F]
    (proj : H → UserH) (params : PoseidonParams F 5) :
    (condOp1PoseidonSpec (F := F) (H := H) proj params).Complete
      (fun inp => condOp1Poseidon (H := H) proj params inp.1.1 inp.1.2.1 inp.1.2.2.1 inp.1.2.2.2 inp.2) := by
  intro n h env ⟨⟨isCarCdr, opCommit, actCons, actComm⟩, v⟩ hpre hadv hh
  simp only [condOp1PoseidonSpec, evalShape_both, evalShape_single, evalShape_ptr] at hpre hadv
  obtain ⟨hCarB, hComB, hActConsB, hActCommB, hConsImp, hCommImp, _⟩ := hpre
  circuit_simp [condOp1Poseidon, Circuit.allocCount_ops] at hh ⊢
  obtain ⟨hgen, hh1, hh2, hh3, hh4, hhP, hhEq⟩ := hh
  have hc1 := select_complete (F := F) (H := H) (n + 4) h env (opCommit, (0 : Lin F), .var (.aux n)) hComB trivial hh1
  have hc2 := select_complete (F := F) (H := H) _ h env (opCommit, v.tag, .var (.aux (n + 1))) hComB trivial hh2
  have hc3 := select_complete (F := F) (H := H) _ h env (opCommit, v.hash, .var (.aux (n + 2))) hComB trivial hh3
  have hc4 := mul_complete (F := F) (H := H) _ h env (isCarCdr, .var (.aux (n + 3))) trivial trivial hh4
  have h1 := select_sound (F := F) (H := H) (n + 4) env (opCommit, (0 : Lin F), .var (.aux n)) hComB hc1
  have h2 := select_sound (F := F) (H := H) _ env (opCommit, v.tag, .var (.aux (n + 1))) hComB hc2
  have h3 := select_sound (F := F) (H := H) _ env (opCommit, v.hash, .var (.aux (n + 2))) hComB hc3
  have h4 := mul_sound (F := F) (H := H) _ env (isCarCdr, .var (.aux (n + 3))) trivial hc4
  have hcP := poseidonPermCompactGadget_complete (F := F) (H := H) params _ h env _ trivial trivial hhP
  have hP := poseidonPermCompactGadget_sound (F := F) (H := H) params _ env _ trivial hcP
  simp only [selectSpec, mulSpec, poseidonPermSpec, permSpec, evalShape_both, evalShape_single,
    evalShape_vec, Lin.eval_zero, Lin.eval_var, Env.get] at h1 h2 h3 h4 hP
  have hOut1 := congrArg (fun vec : Vector F 5 => vec[1]) hP
  simp only [Vector.getElem_map] at hOut1
  refine ⟨hc1, hc2, hc3, hc4, hcP, ?_⟩
  rcases hActConsB with hcons0 | hcons1
  · rcases hActCommB with hcomm0 | hcomm1
    · exact condAssertEq_complete (F := F) (H := H) "condOp1Poseidon open hash" _ h env
        (actCons + actComm, (((poseidonPermCompactGadget (H := H) params _).output _)[1], v.hash))
        trivial (Or.inl (by simp [Lin.eval_add, hcons0, hcomm0])) trivial hhEq
    · have ⟨hcc0, hoc0⟩ := hCommImp hcomm1
      obtain ⟨s0, p0, hpre', hhash⟩ := hadv.2 hcomm1
      have h0' : env.aux n = s0 := by simpa [hcons0, hcomm1, hpre'] using hgen 0 (by omega)
      have h1' : env.aux (n + 1) = p0.tag := by simpa [hcons0, hcomm1, hpre'] using hgen 1 (by omega)
      have h2' : env.aux (n + 2) = p0.hash := by simpa [hcons0, hcomm1, hpre'] using hgen 2 (by omega)
      circuit_simp [condAssertEq]
      apply mul_eq_zero.mpr; right; apply sub_eq_zero.mpr
      rw [hOut1]
      simpa [poseidonCommHash, h1, h2, h3, h4, hcc0, hoc0, h0', h1', h2'] using hhash
  · have ⟨hcc1, hoc0⟩ := hConsImp hcons1
    obtain ⟨a0, b0, hpre', hhash⟩ := hadv.1 hcons1
    have h0' : env.aux n = a0.tag := by simpa [hcons1, hpre'] using hgen 0 (by omega)
    have h1' : env.aux (n + 1) = a0.hash := by simpa [hcons1, hpre'] using hgen 1 (by omega)
    have h2' : env.aux (n + 2) = b0.tag := by simpa [hcons1, hpre'] using hgen 2 (by omega)
    have h3' : env.aux (n + 3) = b0.hash := by simpa [hcons1, hpre'] using hgen 3 (by omega)
    have hl0 : ((DomainTag.lurkCommTag : Nat) : F) +
        ((DomainTag.merkleArity4 : Nat) : F) * 1 - ((DomainTag.lurkCommTag : Nat) : F) * 1 =
        ((DomainTag.merkleArity4 : Nat) : F) := by ring
    circuit_simp [condAssertEq]
    apply mul_eq_zero.mpr; right; apply sub_eq_zero.mpr
    rw [hOut1]
    simpa [poseidonHashPtrs, poseidonHash4, h1, h2, h3, h4, hcc1, hoc0, hl0,
      h0', h1', h2', h3'] using hhash

theorem condOp1Poseidon_implements {UserH : Type} [HasConsPreimage UserH F] [HasCommPreimage UserH F]
    (proj : H → UserH) (params : PoseidonParams F 5) :
    (condOp1PoseidonSpec (F := F) (H := H) proj params).Implements
      (fun inp => condOp1Poseidon (H := H) proj params inp.1.1 inp.1.2.1 inp.1.2.2.1 inp.1.2.2.2 inp.2) :=
  ⟨condOp1Poseidon_sound proj params, condOp1Poseidon_complete proj params⟩

theorem condOp1Poseidon_honest_cons {UserH : Type} [HasConsPreimage UserH F] [HasCommPreimage UserH F]
    (proj : H → UserH) (params : PoseidonParams F 5) (n : Nat) (h : H) (env : Env F)
    (isCarCdr opCommit actCons actComm : Lin F) (v : Ptr (Lin F)) (a b : Ptr F)
    (hact : actCons.eval env = 1)
    (hpre : HasConsPreimage.consPreimage (proj h) (v.hash.eval env) = some (a, b))
    (hh : Honest h env n ((condOp1Poseidon (H := H) proj params isCarCdr opCommit actCons actComm v).ops n)) :
    let out := (condOp1Poseidon (H := H) proj params isCarCdr opCommit actCons actComm v).output n
    evalShape (In := Ptr) env out.1 = a ∧ evalShape (In := Ptr) env out.2.1 = b := by
  circuit_simp [condOp1Poseidon] at hh ⊢
  obtain ⟨hgen, _, _, _, _, _, _⟩ := hh
  have h0' : env.aux n = a.tag := by simpa [hact, hpre] using hgen 0 (by omega)
  have h1' : env.aux (n + 1) = a.hash := by simpa [hact, hpre] using hgen 1 (by omega)
  have h2' : env.aux (n + 2) = b.tag := by simpa [hact, hpre] using hgen 2 (by omega)
  have h3' : env.aux (n + 3) = b.hash := by simpa [hact, hpre] using hgen 3 (by omega)
  cases a; cases b
  simp [evalShape_ptr, h0', h1', h2', h3']

theorem condOp1Poseidon_honest_comm {UserH : Type} [HasConsPreimage UserH F] [HasCommPreimage UserH F]
    (proj : H → UserH) (params : PoseidonParams F 5) (n : Nat) (h : H) (env : Env F)
    (isCarCdr opCommit actCons actComm : Lin F) (v : Ptr (Lin F)) (s : F) (p : Ptr F)
    (hcons0 : actCons.eval env = 0)
    (hact : actComm.eval env = 1)
    (hpre : HasCommPreimage.commPreimage (proj h) (v.hash.eval env) = some (s, p))
    (hh : Honest h env n ((condOp1Poseidon (H := H) proj params isCarCdr opCommit actCons actComm v).ops n)) :
    let out := (condOp1Poseidon (H := H) proj params isCarCdr opCommit actCons actComm v).output n
    out.2.2.2.1.eval env = s ∧ evalShape (In := Ptr) env out.2.2.2.2 = p := by
  circuit_simp [condOp1Poseidon] at hh ⊢
  obtain ⟨hgen, _, _, _, _, _, _⟩ := hh
  have h0' : env.aux n = s := by simpa [hcons0, hact, hpre] using hgen 0 (by omega)
  have h1' : env.aux (n + 1) = p.tag := by simpa [hcons0, hact, hpre] using hgen 1 (by omega)
  have h2' : env.aux (n + 2) = p.hash := by simpa [hcons0, hact, hpre] using hgen 2 (by omega)
  cases p
  simp [evalShape_ptr, h0', h1', h2']

/-! ### `condOp2Poseidon` -/

def condOp2PoseidonSpec (params : PoseidonParams F 5) :
    Spec F H (Triple Single Ptr Ptr) Single where
  pre inp := IsBool inp.1
  post inp out :=
    out = if inp.1 = 1 then poseidonHashPtrs params inp.2.1 inp.2.2
      else poseidonCommHash params inp.2.1.hash inp.2.2

theorem condOp2Poseidon_sound (params : PoseidonParams F 5) :
    (condOp2PoseidonSpec (F := F) (H := H) params).Sound
      (fun inp => condOp2Poseidon (H := H) params inp.1 inp.2.1 inp.2.2) := by
  intro n env ⟨opCons, v1, v2⟩ hpre hc
  simp only [condOp2PoseidonSpec, evalShape_both, evalShape_single, evalShape_ptr] at hpre ⊢
  circuit_simp [condOp2Poseidon] at hc ⊢
  obtain ⟨hc1, hc2, hc3, hc4, hcP⟩ := hc
  have h1 := select_sound (F := F) (H := H) n env (opCons, v1.tag, v1.hash) hpre hc1
  have h2 := select_sound (F := F) (H := H) _ env (opCons, v1.hash, v2.tag) hpre hc2
  have h3 := select_sound (F := F) (H := H) _ env (opCons, v2.tag, v2.hash) hpre hc3
  have h4 := mul_sound (F := F) (H := H) _ env (opCons, v2.hash) trivial hc4
  have hP := poseidonPermCompactGadget_sound (F := F) (H := H) params _ env _ trivial hcP
  simp only [selectSpec, mulSpec, poseidonPermSpec, permSpec, evalShape_both, evalShape_single,
    evalShape_vec] at h1 h2 h3 h4 hP
  have hOut1 := congrArg (fun vec : Vector F 5 => vec[1]) hP
  simp only [Vector.getElem_map] at hOut1
  rw [hOut1]
  rcases hpre with h0 | h1'
  · simp [poseidonCommHash, h1, h2, h3, h4, h0]
  · simp [poseidonHashPtrs, poseidonHash4, h1, h2, h3, h4, h1']

theorem condOp2Poseidon_complete (params : PoseidonParams F 5) :
    (condOp2PoseidonSpec (F := F) (H := H) params).Complete
      (fun inp => condOp2Poseidon (H := H) params inp.1 inp.2.1 inp.2.2) := by
  intro n h env ⟨opCons, v1, v2⟩ hpre _ hh
  simp only [condOp2PoseidonSpec, evalShape_both, evalShape_single] at hpre
  circuit_simp [condOp2Poseidon, Circuit.allocCount_ops] at hh ⊢
  obtain ⟨hh1, hh2, hh3, hh4, hhP⟩ := hh
  exact ⟨select_complete (F := F) (H := H) n h env (opCons, v1.tag, v1.hash) hpre trivial hh1,
    select_complete (F := F) (H := H) _ h env (opCons, v1.hash, v2.tag) hpre trivial hh2,
    select_complete (F := F) (H := H) _ h env (opCons, v2.tag, v2.hash) hpre trivial hh3,
    mul_complete (F := F) (H := H) _ h env (opCons, v2.hash) trivial trivial hh4,
    poseidonPermCompactGadget_complete (F := F) (H := H) params _ h env _ trivial trivial hhP⟩

theorem condOp2Poseidon_implements (params : PoseidonParams F 5) :
    (condOp2PoseidonSpec (F := F) (H := H) params).Implements
      (fun inp => condOp2Poseidon (H := H) params inp.1 inp.2.1 inp.2.2) :=
  ⟨condOp2Poseidon_sound params, condOp2Poseidon_complete params⟩

/-! ### `u64ArithPool` -/

def u64ArithPoolSpec :
    Spec F H (Both (Quad Single Single Single Single) (Quad Single Single Single Single))
      (Triple Single Single Single) where
  pre inp :=
    let ((actAdd, actSub, actMul, actDiv), (a, b, subA, subB)) := inp
    IsBool actAdd ∧ IsBool actSub ∧ IsBool actMul ∧ IsBool actDiv ∧
    ¬ (actAdd = 1 ∧ actSub = 1) ∧ ¬ (actAdd = 1 ∧ actMul = 1) ∧ ¬ (actAdd = 1 ∧ actDiv = 1) ∧
    ¬ (actSub = 1 ∧ actMul = 1) ∧ ¬ (actSub = 1 ∧ actDiv = 1) ∧ ¬ (actMul = 1 ∧ actDiv = 1) ∧
    (actAdd = 1 → FieldModel.toNat a < 2 ^ 64 ∧ FieldModel.toNat b < 2 ^ 64) ∧
    (actSub = 1 → FieldModel.toNat subA < 2 ^ 64 ∧ FieldModel.toNat subB < 2 ^ 64) ∧
    (actMul = 1 → FieldModel.toNat a < 2 ^ 64 ∧ FieldModel.toNat b < 2 ^ 64) ∧
    (actDiv = 1 → FieldModel.toNat a < 2 ^ 64 ∧ 0 < FieldModel.toNat b ∧ FieldModel.toNat b < 2 ^ 64)
  post inp out :=
    let ((actAdd, actSub, actMul, actDiv), (a, b, subA, subB)) := inp
    let (lo, hi, topBit) := out
    IsBool topBit ∧
    (actAdd = 1 → lo = (((FieldModel.toNat a + FieldModel.toNat b) % 2 ^ 64 : Nat) : F)) ∧
    (actSub = 1 →
      lo = (((FieldModel.toNat subA + 2 ^ 64 - FieldModel.toNat subB) % 2 ^ 64 : Nat) : F) ∧
      topBit = if FieldModel.toNat subB ≤ FieldModel.toNat subA then 1 else 0) ∧
    (actMul = 1 → lo = (((FieldModel.toNat a * FieldModel.toNat b) % 2 ^ 64 : Nat) : F)) ∧
    (actDiv = 1 →
      lo = (((FieldModel.toNat a / FieldModel.toNat b : Nat) : F)) ∧
      hi = (((FieldModel.toNat a % FieldModel.toNat b : Nat) : F)))

private theorem u64ArithPool_sound_aux {n : Nat} {env : Env F}
    {actAdd actSub actMul actDiv a b subA subB : Lin F}
    (hmod : 2 ^ 129 ≤ FieldModel.modulus F)
    (hpre : (u64ArithPoolSpec (F := F) (H := H)).pre
      (evalShape (In := Both (Quad Single Single Single Single) (Quad Single Single Single Single))
        env ((actAdd, actSub, actMul, actDiv), (a, b, subA, subB))))
    (hc : ConstraintsHold env
      ((u64ArithPool (H := H) actAdd actSub actMul actDiv a b subA subB).ops n)) :
    (u64ArithPoolSpec (F := F) (H := H)).post
      (evalShape (In := Both (Quad Single Single Single Single) (Quad Single Single Single Single))
        env ((actAdd, actSub, actMul, actDiv), (a, b, subA, subB)))
      (evalShape (In := Triple Single Single Single) env
        ((u64ArithPool (H := H) actAdd actSub actMul actDiv a b subA subB).output n)) := by
  simp only [u64ArithPoolSpec, evalShape_both, evalShape_single] at hpre ⊢
  obtain ⟨hAddB, hSubB, hMulB, hDivB, hdAS, hdAM, hdAD, hdSM, hdSD, hdMD,
    hAddIn, hSubIn, hMulIn, hDivIn⟩ := hpre
  have hmod64 : 2 ^ 64 ≤ FieldModel.modulus F := Nat.le_trans two_pow_64_le_129 hmod
  have hmod65 : 2 ^ 65 ≤ FieldModel.modulus F :=
    Nat.le_trans (Nat.pow_le_pow_right (by omega) (by omega)) hmod
  dsimp only [u64ArithPool] at hc ⊢
  simp only [constraintsHold_scope, output_scope, FieldModel.primeField_modulus,
    decide_eq_true hmod, Lurk.guard_true] at hc ⊢
  rw [Circuit.constraintsHold_bind_eq, Circuit.size_pure, Nat.add_zero] at hc
  replace hc := hc.2
  rw [Circuit.output_bind_eq, Circuit.size_pure, Nat.add_zero]
  let P : Lin F × Lin F × Lin F → Prop := fun out =>
    IsBool (out.2.2.eval env) ∧
    (actAdd.eval env = 1 → out.1.eval env = (((FieldModel.toNat (a.eval env) + FieldModel.toNat (b.eval env)) % 2 ^ 64 : Nat) : F)) ∧
    (actSub.eval env = 1 →
      out.1.eval env = (((FieldModel.toNat (subA.eval env) + 2 ^ 64 - FieldModel.toNat (subB.eval env)) % 2 ^ 64 : Nat) : F) ∧
      out.2.2.eval env = if FieldModel.toNat (subB.eval env) ≤ FieldModel.toNat (subA.eval env) then 1 else 0) ∧
    (actMul.eval env = 1 → out.1.eval env = (((FieldModel.toNat (a.eval env) * FieldModel.toNat (b.eval env)) % 2 ^ 64 : Nat) : F)) ∧
    (actDiv.eval env = 1 →
      out.1.eval env = (((FieldModel.toNat (a.eval env) / FieldModel.toNat (b.eval env) : Nat) : F)) ∧
      out.2.1.eval env = (((FieldModel.toNat (a.eval env) % FieldModel.toNat (b.eval env) : Nat) : F)))
  refine bind_sound_step (P := P) (x := (actAdd + actSub + actMul + actDiv, a))
    (mul_sound (F := F) (H := H)) hc trivial fun aSafe _ haSafe hc => ?_
  refine bind_sound_step (P := P) (x := (actAdd + actSub + actMul + actDiv, b))
    (mul_sound (F := F) (H := H)) hc trivial fun bSafe0 _ hbSafe0 hc => ?_
  refine bind_sound_step (P := P) (x := (actSub, subA))
    (mul_sound (F := F) (H := H)) hc trivial fun subASafe _ hsubASafe hc => ?_
  refine bind_sound_step (P := P) (x := (actSub, subB))
    (mul_sound (F := F) (H := H)) hc trivial fun subBSafe _ hsubBSafe hc => ?_
  refine bind_sound_step (P := P) (x := (actDiv, b, (1 : Lin F)))
    (select_sound (F := F) (H := H)) hc hDivB fun bDivSafe n5 hbDivSafe hc => ?_
  simp only [mulSpec, selectSpec, evalShape_both, evalShape_single, Lin.eval_add, Lin.eval_one]
    at haSafe hbSafe0 hsubASafe hsubBSafe hbDivSafe
  circuit_simp at hc ⊢
  obtain ⟨hcLo, hcHi, hcDiffMul, hcDiffBits, hcTopB, hcEqAdd, hcEqSub, hcProd, hcEqMul, hcQB, hcEqDiv⟩ := hc
  set lo : Lin F := .var (.aux n5)
  set hi : Lin F := .var (.aux (n5 + 1))
  set topBit : Lin F := .var (.aux (n5 + 2))
  have hLo := toBits_sound_canonical (F := F) (H := H) 64 hmod64 (n5 + 3) env lo trivial hcLo
  have hHi := toBits_sound_canonical (F := F) (H := H) 64 hmod64 _ env hi trivial hcHi
  have hDiffM := mul_sound (F := F) (H := H) _ env (actDiv, bDivSafe - 1 - hi) trivial hcDiffMul
  have hDiffB := toBits_sound_canonical (F := F) (H := H) 64 hmod64 _ env _ trivial hcDiffBits
  have hTopB : IsBool (topBit.eval env) := by
    have := assertBool_sound (F := F) (H := H) "u64ArithPool topBit" _ env topBit trivial hcTopB
    simpa [assertBoolSpec, evalShape_single] using this
  have hEqAdd := condAssertEq_sound (F := F) (H := H) "u64ArithPool add" _ env
    (actAdd, (lo + .scale (pow2 64) topBit, aSafe + bSafe0)) trivial hcEqAdd
  have hEqSub := condAssertEq_sound (F := F) (H := H) "u64ArithPool subCmp" _ env
    (actSub, (lo + .scale (pow2 64) topBit, subASafe + .const (pow2 64) - subBSafe)) trivial hcEqSub
  have hProd := mul_sound (F := F) (H := H) _ env (aSafe, bSafe0) trivial hcProd
  have hEqMul := condAssertEq_sound (F := F) (H := H) "u64ArithPool mul" _ env
    (actMul, (lo + .scale (pow2 64) hi, (mul aSafe bSafe0).output _)) trivial hcEqMul
  have hQB := mul_sound (F := F) (H := H) _ env (lo, bDivSafe) trivial hcQB
  have hEqDiv := condAssertEq_sound (F := F) (H := H) "u64ArithPool divMod" _ env
    (actDiv, ((mul lo bDivSafe).output _ + hi, aSafe)) trivial hcEqDiv
  simp only [toBitsCanonicalSpec, mulSpec, condAssertEqSpec, evalShape_both, evalShape_single,
    evalShape_vec, Lin.eval_add, Lin.eval_sub, Lin.eval_const, Lin.eval_scale, Lin.eval_one]
    at hLo hHi hDiffM hDiffB hEqAdd hEqSub hProd hEqMul hQB hEqDiv
  have hlo_lt : FieldModel.toNat (lo.eval env) < 2 ^ 64 := hLo.2.1
  have hhi_lt : FieldModel.toNat (hi.eval env) < 2 ^ 64 := hHi.2.1
  have htb_nat : FieldModel.toNat (topBit.eval env) < 2 := by
    rcases hTopB with h0 | h1
    · simp [h0]
    · simp [h1]
  have hcast_eq_nat : ∀ x y : Nat, x < FieldModel.modulus F → y < FieldModel.modulus F →
      ((x : Nat) : F) = ((y : Nat) : F) → x = y := by
    intro x y hx hy heq
    have := congrArg FieldModel.toNat heq
    rwa [FieldModel.toNat_natCast_of_lt hx, FieldModel.toNat_natCast_of_lt hy] at this
  refine ⟨hTopB, ?_, ?_, ?_, ?_⟩
  · intro h1
    have hS0 : actSub.eval env = 0 := hSubB.resolve_right (fun h => hdAS ⟨h1, h⟩)
    have hM0 : actMul.eval env = 0 := hMulB.resolve_right (fun h => hdAM ⟨h1, h⟩)
    have hD0 : actDiv.eval env = 0 := hDivB.resolve_right (fun h => hdAD ⟨h1, h⟩)
    have hsum1 : actAdd.eval env + actSub.eval env + actMul.eval env + actDiv.eval env = 1 := by
      simp [h1, hS0, hM0, hD0]
    have heq := eq_of_cond_one hEqAdd h1
    rw [haSafe, hbSafe0, hsum1, one_mul, one_mul] at heq
    have ⟨ha64, hb64⟩ := hAddIn h1
    set loN := FieldModel.toNat (lo.eval env)
    set tbN := FieldModel.toNat (topBit.eval env)
    have hnat : loN + 2 ^ 64 * tbN = FieldModel.toNat (a.eval env) + FieldModel.toNat (b.eval env) := by
      apply hcast_eq_nat _ _ (Nat.lt_of_lt_of_le (by omega) hmod) (Nat.lt_of_lt_of_le (by omega) hmod)
      simp only [Nat.cast_add, Nat.cast_mul, loN, tbN, FieldModel.cast_toNat]
      simpa [pow2] using heq
    have hmod_eq : (FieldModel.toNat (a.eval env) + FieldModel.toNat (b.eval env)) % 2 ^ 64 = loN := by
      rw [← hnat, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hlo_lt]
    rw [hmod_eq]; exact (FieldModel.cast_toNat _).symm
  · intro h1
    have heq := eq_of_cond_one hEqSub h1
    rw [hsubASafe, hsubBSafe, h1, one_mul, one_mul] at heq
    have ⟨ha64, hb64⟩ := hSubIn h1
    have ⟨hD_toNat, hD_lt⟩ := diff_pow2_toNat 64 hmod65 ha64 hb64
    set loN := FieldModel.toNat (lo.eval env)
    set tbN := FieldModel.toNat (topBit.eval env)
    set D := FieldModel.toNat (subA.eval env) + 2 ^ 64 - FieldModel.toNat (subB.eval env)
    have hnat : loN + 2 ^ 64 * tbN = D := by
      apply hcast_eq_nat _ _ (Nat.lt_of_lt_of_le (by omega) hmod) (Nat.lt_of_lt_of_le (by omega) hmod)
      simp only [Nat.cast_add, Nat.cast_mul, loN, tbN, FieldModel.cast_toNat]
      rw [← hD_toNat, FieldModel.cast_toNat]
      simpa [pow2] using heq
    have hmod_eq : D % 2 ^ 64 = loN := by
      rw [← hnat, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hlo_lt]
    constructor
    · rw [hmod_eq]; exact (FieldModel.cast_toNat _).symm
    · rcases hTopB with htb0 | htb1
      · have htbN0 : tbN = 0 := by simp [tbN, htb0]
        have hlt : FieldModel.toNat (subA.eval env) < FieldModel.toNat (subB.eval env) := by omega
        simp [htb0, Nat.not_le.mpr hlt]
      · have htbN1 : tbN = 1 := by simp [tbN, htb1]
        have hle : FieldModel.toNat (subB.eval env) ≤ FieldModel.toNat (subA.eval env) := by omega
        simp [htb1, hle]
  · intro h1
    have hA0 : actAdd.eval env = 0 := hAddB.resolve_right (fun h => hdAM ⟨h, h1⟩)
    have hS0 : actSub.eval env = 0 := hSubB.resolve_right (fun h => hdSM ⟨h, h1⟩)
    have hD0 : actDiv.eval env = 0 := hDivB.resolve_right (fun h => hdMD ⟨h1, h⟩)
    have hsum1 : actAdd.eval env + actSub.eval env + actMul.eval env + actDiv.eval env = 1 := by
      simp [h1, hA0, hS0, hD0]
    have heq := eq_of_cond_one hEqMul h1
    rw [hProd, haSafe, hbSafe0, hsum1, one_mul, one_mul] at heq
    have ⟨ha64, hb64⟩ := hMulIn h1
    set loN := FieldModel.toNat (lo.eval env)
    set hiN := FieldModel.toNat (hi.eval env)
    have hmul_lt : FieldModel.toNat (a.eval env) * FieldModel.toNat (b.eval env) < 2 ^ 128 := by
      calc FieldModel.toNat (a.eval env) * FieldModel.toNat (b.eval env)
          < 2 ^ 64 * 2 ^ 64 := Nat.mul_lt_mul_of_lt_of_lt ha64 hb64
        _ = 2 ^ 128 := by norm_num
    have hsum_lt : loN + 2 ^ 64 * hiN < 2 ^ 128 := by
      have : 2 ^ 64 * hiN ≤ 2 ^ 64 * (2 ^ 64 - 1) := Nat.mul_le_mul_left _ (by omega)
      omega
    have hnat : loN + 2 ^ 64 * hiN = FieldModel.toNat (a.eval env) * FieldModel.toNat (b.eval env) := by
      apply hcast_eq_nat _ _ (Nat.lt_of_lt_of_le (by omega) hmod) (Nat.lt_of_lt_of_le (by omega) hmod)
      simp only [Nat.cast_add, Nat.cast_mul, loN, hiN, FieldModel.cast_toNat]
      simpa [pow2] using heq
    have hmod_eq : (FieldModel.toNat (a.eval env) * FieldModel.toNat (b.eval env)) % 2 ^ 64 = loN := by
      rw [← hnat, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hlo_lt]
    rw [hmod_eq]; exact (FieldModel.cast_toNat _).symm
  · intro h1
    have hA0 : actAdd.eval env = 0 := hAddB.resolve_right (fun h => hdAD ⟨h, h1⟩)
    have hS0 : actSub.eval env = 0 := hSubB.resolve_right (fun h => hdSD ⟨h, h1⟩)
    have hM0 : actMul.eval env = 0 := hMulB.resolve_right (fun h => hdMD ⟨h, h1⟩)
    have hsum1 : actAdd.eval env + actSub.eval env + actMul.eval env + actDiv.eval env = 1 := by
      simp [h1, hA0, hS0, hM0]
    have heq := eq_of_cond_one hEqDiv h1
    rw [hQB, haSafe, hbDivSafe, hsum1, one_mul] at heq
    simp only [h1, ↓reduceIte] at heq
    have ⟨ha64, hbpos, hb64⟩ := hDivIn h1
    set aN := FieldModel.toNat (a.eval env)
    set bN := FieldModel.toNat (b.eval env)
    set qN := FieldModel.toNat (lo.eval env)
    set rN := FieldModel.toNat (hi.eval env)
    have hd_lt : FieldModel.toNat ((b.eval env) - 1 - hi.eval env) < 2 ^ 64 := by
      have := hDiffB.2.1
      rw [hDiffM, h1, one_mul, hbDivSafe] at this
      simpa [h1] using this
    set dN := FieldModel.toNat ((b.eval env) - 1 - hi.eval env)
    have hr_lt_b : rN < bN := by
      have hnat : dN + 1 + rN = bN := by
        apply hcast_eq_nat _ _ (Nat.lt_of_lt_of_le (by omega) hmod) (Nat.lt_of_lt_of_le hb64 hmod64)
        simp only [Nat.cast_add, Nat.cast_one, dN, rN, bN, FieldModel.cast_toNat]
        ring
      omega
    have hqb_lt : qN * bN < 2 ^ 128 := by
      calc qN * bN < 2 ^ 64 * 2 ^ 64 := Nat.mul_lt_mul_of_lt_of_lt hlo_lt hb64
        _ = 2 ^ 128 := by norm_num
    have hdiv_eq : qN * bN + rN = aN := by
      apply hcast_eq_nat _ _ (Nat.lt_of_lt_of_le (by omega) hmod) (Nat.lt_of_lt_of_le ha64 hmod64)
      simp only [Nat.cast_add, Nat.cast_mul, qN, bN, rN, aN, FieldModel.cast_toNat]
      exact heq
    have hq_eq : aN / bN = qN := by
      rw [← hdiv_eq, Nat.mul_comm, Nat.mul_add_div hbpos, Nat.div_eq_of_lt hr_lt_b, Nat.add_zero]
    have hr_eq : aN % bN = rN := by
      rw [← hdiv_eq, Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt hr_lt_b]
    exact ⟨by rw [hq_eq]; exact (FieldModel.cast_toNat _).symm,
      by rw [hr_eq]; exact (FieldModel.cast_toNat _).symm⟩

theorem u64ArithPool_sound :
    (u64ArithPoolSpec (F := F) (H := H)).Sound
      (fun inp => u64ArithPool (H := H) inp.1.1 inp.1.2.1 inp.1.2.2.1 inp.1.2.2.2
        inp.2.1 inp.2.2.1 inp.2.2.2.1 inp.2.2.2.2) := by
  intro n env ⟨⟨actAdd, actSub, actMul, actDiv⟩, ⟨a, b, subA, subB⟩⟩ hpre hc
  by_cases hmod : 2 ^ 129 ≤ FieldModel.modulus F
  · exact u64ArithPool_sound_aux hmod hpre hc
  · dsimp only [u64ArithPool] at hc
    circuit_simp [FieldModel.primeField_modulus, decide_eq_false hmod] at hc

theorem u64ArithPool_complete (hmod : 2 ^ 129 ≤ FieldModel.modulus F) :
    (u64ArithPoolSpec (F := F) (H := H)).Complete
      (fun inp => u64ArithPool (H := H) inp.1.1 inp.1.2.1 inp.1.2.2.1 inp.1.2.2.2
        inp.2.1 inp.2.2.1 inp.2.2.2.1 inp.2.2.2.2) := by
  intro n h env ⟨⟨actAdd, actSub, actMul, actDiv⟩, ⟨a, b, subA, subB⟩⟩ hpre _ hh
  simp only [u64ArithPoolSpec, evalShape_both, evalShape_single] at hpre
  obtain ⟨hAddB, hSubB, hMulB, hDivB, hdAS, hdAM, hdAD, hdSM, hdSD, hdMD,
    hAddIn, hSubIn, hMulIn, hDivIn⟩ := hpre
  have hmod64 : 2 ^ 64 ≤ FieldModel.modulus F := Nat.le_trans two_pow_64_le_129 hmod
  have hmod65 : 2 ^ 65 ≤ FieldModel.modulus F :=
    Nat.le_trans (Nat.pow_le_pow_right (by omega) (by omega)) hmod
  dsimp only [u64ArithPool] at hh ⊢
  simp only [honest_scope, constraintsHold_scope, FieldModel.primeField_modulus,
    decide_eq_true hmod, Lurk.guard_true] at hh ⊢
  rw [Circuit.honest_bind_eq, Circuit.size_pure, Nat.add_zero] at hh
  replace hh := hh.2
  rw [Circuit.constraintsHold_bind_eq, Circuit.ops_pure, Circuit.size_pure, Nat.add_zero]
  refine ⟨constraintsHold_nil env, ?_⟩
  refine bind_complete_step (x := (actAdd + actSub + actMul + actDiv, a))
    (mul_implements (F := F) (H := H)) hh trivial trivial fun aSafe _ haSafe hh => ?_
  refine bind_complete_step (x := (actAdd + actSub + actMul + actDiv, b))
    (mul_implements (F := F) (H := H)) hh trivial trivial fun bSafe0 _ hbSafe0 hh => ?_
  refine bind_complete_step (x := (actSub, subA))
    (mul_implements (F := F) (H := H)) hh trivial trivial fun subASafe _ hsubASafe hh => ?_
  refine bind_complete_step (x := (actSub, subB))
    (mul_implements (F := F) (H := H)) hh trivial trivial fun subBSafe _ hsubBSafe hh => ?_
  refine bind_complete_step (x := (actDiv, b, (1 : Lin F)))
    (select_implements (F := F) (H := H)) hh hDivB trivial fun bDivSafe n5 hbDivSafe hh => ?_
  simp only [mulSpec, selectSpec, evalShape_both, evalShape_single, Lin.eval_add, Lin.eval_one]
    at haSafe hbSafe0 hsubASafe hsubBSafe hbDivSafe
  circuit_simp [Circuit.allocCount_ops] at hh ⊢
  obtain ⟨hgen, hhLo, hhHi, hhDiffMul, hhDiffBits, hhTopB, hhEqAdd, hhEqSub, hhProd, hhEqMul, hhQB, hhEqDiv⟩ := hh
  set lo : Lin F := .var (.aux n5)
  set hi : Lin F := .var (.aux (n5 + 1))
  set topBit : Lin F := .var (.aux (n5 + 2))
  have hlo_lt : FieldModel.toNat (lo.eval env) < 2 ^ 64 ∧
      FieldModel.toNat (hi.eval env) < 2 ^ 64 ∧
      IsBool (topBit.eval env) ∧
      (actDiv.eval env = 1 → FieldModel.toNat ((bDivSafe - 1 - hi).eval env) < 2 ^ 64) ∧
      (actAdd.eval env = 1 → lo.eval env + pow2 64 * topBit.eval env = aSafe.eval env + bSafe0.eval env) ∧
      (actSub.eval env = 1 → lo.eval env + pow2 64 * topBit.eval env = subASafe.eval env + pow2 64 - subBSafe.eval env) ∧
      (actMul.eval env = 1 → lo.eval env + pow2 64 * hi.eval env = aSafe.eval env * bSafe0.eval env) ∧
      (actDiv.eval env = 1 → lo.eval env * bDivSafe.eval env + hi.eval env = aSafe.eval env) := by
    have hg0 := hgen 0 (by omega)
    have hg1 := hgen 1 (by omega)
    have hg2 := hgen 2 (by omega)
    simp only [Nat.add_zero] at hg0
    rcases hAddB with hA0 | hA1
    · rcases hSubB with hS0 | hS1
      · rcases hMulB with hM0 | hM1
        · rcases hDivB with hD0 | hD1
          · -- all 4 inactive
            simp only [hA0, hS0, hM0, hD0, zero_ne_one, ↓reduceIte] at hg0 hg1 hg2
            refine ⟨by simp [lo, hg0], by simp [hi, hg1], Or.inl (by simp [topBit, hg2]),
              fun h => absurd (hD0.symm.trans h) zero_ne_one,
              fun h => absurd (hA0.symm.trans h) zero_ne_one,
              fun h => absurd (hS0.symm.trans h) zero_ne_one,
              fun h => absurd (hM0.symm.trans h) zero_ne_one,
              fun h => absurd (hD0.symm.trans h) zero_ne_one⟩
          · -- actDiv = 1
            have ⟨ha64, hbpos, hb64⟩ := hDivIn hD1
            have hsum1 : actAdd.eval env + actSub.eval env + actMul.eval env + actDiv.eval env = 1 := by
              simp [hA0, hS0, hM0, hD1]
            have haS : aSafe.eval env = a.eval env := by rw [haSafe, hsum1, one_mul]
            have hbD : bDivSafe.eval env = b.eval env := by rw [hbDivSafe]; simp [hD1]
            have hb_ne : b.eval env ≠ 0 := by
              intro hb0; rw [hb0, FieldModel.toNat_zero] at hbpos; omega
            simp only [hA0, hS0, hM0, hD1, zero_ne_one, ↓reduceIte] at hg0 hg1 hg2
            set aN := FieldModel.toNat (a.eval env)
            set bN := FieldModel.toNat (b.eval env)
            have hq_lt : aN / bN < 2 ^ 64 := Nat.lt_of_le_of_lt (Nat.div_le_self aN bN) ha64
            have hr_lt : aN % bN < 2 ^ 64 := Nat.lt_trans (Nat.mod_lt aN hbpos) hb64
            have hlo_eq : lo.eval env = ((aN / bN : Nat) : F) := by
              simpa [lo, haS, hbD, hb_ne, FieldModel.primeField_toNat] using hg0
            have hhi_eq : hi.eval env = ((aN % bN : Nat) : F) := by
              simpa [hi, haS, hbD, hb_ne, FieldModel.primeField_toNat] using hg1
            have htb_eq : topBit.eval env = 0 := by simpa [topBit, hbD, hb_ne] using hg2
            refine ⟨by rw [hlo_eq, FieldModel.toNat_natCast_of_lt (Nat.lt_of_lt_of_le hq_lt hmod64)]; exact hq_lt,
              by rw [hhi_eq, FieldModel.toNat_natCast_of_lt (Nat.lt_of_lt_of_le hr_lt hmod64)]; exact hr_lt,
              Or.inl htb_eq, ?_, fun h => absurd (hA0.symm.trans h) zero_ne_one,
              fun h => absurd (hS0.symm.trans h) zero_ne_one,
              fun h => absurd (hM0.symm.trans h) zero_ne_one, ?_⟩
            · intro _
              have hr_lt_b : aN % bN < bN := Nat.mod_lt aN hbpos
              have hd_lt : bN - 1 - aN % bN < 2 ^ 64 := by omega
              have hd_cast : ((bN - 1 - aN % bN : Nat) : F) = (bDivSafe - 1 - hi).eval env := by
                have hadd : (bN - 1 - aN % bN) + 1 + aN % bN = bN := by omega
                have h1 := congrArg (Nat.cast (R := F)) hadd
                simp only [Nat.cast_add, Nat.cast_one, bN, FieldModel.cast_toNat] at h1
                simp only [Lin.eval_sub, Lin.eval_one, hbD, hhi_eq]
                linear_combination h1
              rw [← hd_cast, FieldModel.toNat_natCast_of_lt (Nat.lt_of_lt_of_le hd_lt hmod64)]
              exact hd_lt
            · intro _
              rw [hlo_eq, hhi_eq, haS, hbD]
              have hdiv := Nat.div_add_mod aN bN
              have h1 := congrArg (Nat.cast (R := F)) hdiv
              simp only [Nat.cast_add, Nat.cast_mul, aN, bN, FieldModel.cast_toNat] at h1
              linear_combination h1
        · -- actMul = 1
          have hD0 : actDiv.eval env = 0 := hDivB.resolve_right (fun h => hdMD ⟨hM1, h⟩)
          have ⟨ha64, hb64⟩ := hMulIn hM1
          have hsum1 : actAdd.eval env + actSub.eval env + actMul.eval env + actDiv.eval env = 1 := by
            simp [hA0, hS0, hM1, hD0]
          have haS : aSafe.eval env = a.eval env := by rw [haSafe, hsum1, one_mul]
          have hbS : bSafe0.eval env = b.eval env := by rw [hbSafe0, hsum1, one_mul]
          simp only [hA0, hS0, hM1, zero_ne_one, ↓reduceIte] at hg0 hg1 hg2
          set pN := FieldModel.toNat (a.eval env) * FieldModel.toNat (b.eval env)
          have hp_lt : pN < 2 ^ 128 := by
            calc pN < 2 ^ 64 * 2 ^ 64 := Nat.mul_lt_mul_of_lt_of_lt ha64 hb64
              _ = 2 ^ 128 := by norm_num
          have hlo_lt' : pN % 2 ^ 64 < 2 ^ 64 := Nat.mod_lt _ (by omega)
          have hhi_lt' : pN / 2 ^ 64 < 2 ^ 64 := (Nat.div_lt_iff_lt_mul (by omega)).mpr (by omega)
          have hlo_eq : lo.eval env = ((pN % 2 ^ 64 : Nat) : F) := by
            simpa [lo, haS, hbS, pN, FieldModel.primeField_toNat] using hg0
          have hhi_eq : hi.eval env = ((pN / 2 ^ 64 : Nat) : F) := by
            simpa [hi, haS, hbS, pN, FieldModel.primeField_toNat] using hg1
          have htb_eq : topBit.eval env = 0 := by simpa [topBit] using hg2
          refine ⟨by rw [hlo_eq, FieldModel.toNat_natCast_of_lt (Nat.lt_of_lt_of_le hlo_lt' hmod64)]; exact hlo_lt',
            by rw [hhi_eq, FieldModel.toNat_natCast_of_lt (Nat.lt_of_lt_of_le hhi_lt' hmod64)]; exact hhi_lt',
            Or.inl htb_eq, fun h => absurd (hD0.symm.trans h) zero_ne_one,
            fun h => absurd (hA0.symm.trans h) zero_ne_one,
            fun h => absurd (hS0.symm.trans h) zero_ne_one, ?_,
            fun h => absurd (hD0.symm.trans h) zero_ne_one⟩
          intro _
          rw [hlo_eq, hhi_eq, haS, hbS]
          have hdiv := Nat.div_add_mod pN (2 ^ 64)
          have h1 := congrArg (Nat.cast (R := F)) hdiv
          simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, pN,
            FieldModel.cast_toNat, pow2] at h1 ⊢
          linear_combination h1
      · -- actSub = 1
        have hM0 : actMul.eval env = 0 := hMulB.resolve_right (fun h => hdSM ⟨hS1, h⟩)
        have hD0 : actDiv.eval env = 0 := hDivB.resolve_right (fun h => hdSD ⟨hS1, h⟩)
        have ⟨ha64, hb64⟩ := hSubIn hS1
        have hsA : subASafe.eval env = subA.eval env := by rw [hsubASafe, hS1, one_mul]
        have hsB : subBSafe.eval env = subB.eval env := by rw [hsubBSafe, hS1, one_mul]
        simp only [hA0, hS1, zero_ne_one, ↓reduceIte] at hg0 hg1 hg2
        set dN := FieldModel.toNat (subA.eval env) + 2 ^ 64 - FieldModel.toNat (subB.eval env)
        have hd_lt : dN < 2 ^ 65 := by omega
        have hlo_lt' : dN % 2 ^ 64 < 2 ^ 64 := Nat.mod_lt _ (by omega)
        have htb_le : dN / 2 ^ 64 < 2 := (Nat.div_lt_iff_lt_mul (by omega)).mpr (by omega)
        have hlo_eq : lo.eval env = ((dN % 2 ^ 64 : Nat) : F) := by
          simpa [lo, hsA, hsB, dN, FieldModel.primeField_toNat] using hg0
        have hhi_eq : hi.eval env = 0 := by simpa [hi] using hg1
        have htb_eq : topBit.eval env = ((dN / 2 ^ 64 : Nat) : F) := by
          simpa [topBit, hsA, hsB, dN, FieldModel.primeField_toNat] using hg2
        have htb_bool : IsBool (topBit.eval env) := by
          rw [htb_eq]
          have h01 : dN / 2 ^ 64 = 0 ∨ dN / 2 ^ 64 = 1 := by omega
          rcases h01 with h0' | h1'
          · rw [h0']; exact Or.inl Nat.cast_zero
          · rw [h1']; exact Or.inr Nat.cast_one
        refine ⟨by rw [hlo_eq, FieldModel.toNat_natCast_of_lt (Nat.lt_of_lt_of_le hlo_lt' hmod64)]; exact hlo_lt',
          by simp [hhi_eq], htb_bool, fun h => absurd (hD0.symm.trans h) zero_ne_one,
          fun h => absurd (hA0.symm.trans h) zero_ne_one, ?_, fun h => absurd (hM0.symm.trans h) zero_ne_one,
          fun h => absurd (hD0.symm.trans h) zero_ne_one⟩
        intro _
        rw [hlo_eq, htb_eq, hsA, hsB]
        have hdiv := Nat.div_add_mod dN (2 ^ 64)
        have ⟨hD_toNat, _⟩ := diff_pow2_toNat 64 hmod65 ha64 hb64
        have hD_cast : ((dN : Nat) : F) = subA.eval env + pow2 64 - subB.eval env := by
          change ((FieldModel.toNat (subA.eval env) + 2 ^ 64 - FieldModel.toNat (subB.eval env) : Nat) : F) = _
          rw [← hD_toNat, FieldModel.cast_toNat]
        have h1 := congrArg (Nat.cast (R := F)) hdiv
        rw [hD_cast] at h1
        simp only [Nat.cast_add, Nat.cast_mul, pow2] at h1 ⊢
        linear_combination h1
    · -- actAdd = 1
      have hS0 : actSub.eval env = 0 := hSubB.resolve_right (fun h => hdAS ⟨hA1, h⟩)
      have hM0 : actMul.eval env = 0 := hMulB.resolve_right (fun h => hdAM ⟨hA1, h⟩)
      have hD0 : actDiv.eval env = 0 := hDivB.resolve_right (fun h => hdAD ⟨hA1, h⟩)
      have ⟨ha64, hb64⟩ := hAddIn hA1
      have hsum1 : actAdd.eval env + actSub.eval env + actMul.eval env + actDiv.eval env = 1 := by
        simp [hA1, hS0, hM0, hD0]
      have haS : aSafe.eval env = a.eval env := by rw [haSafe, hsum1, one_mul]
      have hbS : bSafe0.eval env = b.eval env := by rw [hbSafe0, hsum1, one_mul]
      simp only [hA1, ↓reduceIte] at hg0 hg1 hg2
      set sN := FieldModel.toNat (a.eval env) + FieldModel.toNat (b.eval env)
      have hs_lt : sN < 2 ^ 65 := by omega
      have hlo_lt' : sN % 2 ^ 64 < 2 ^ 64 := Nat.mod_lt _ (by omega)
      have htb_le : sN / 2 ^ 64 < 2 := (Nat.div_lt_iff_lt_mul (by omega)).mpr (by omega)
      have hlo_eq : lo.eval env = ((sN % 2 ^ 64 : Nat) : F) := by
        simpa [lo, haS, hbS, sN, FieldModel.primeField_toNat] using hg0
      have hhi_eq : hi.eval env = 0 := by simpa [hi] using hg1
      have htb_eq : topBit.eval env = ((sN / 2 ^ 64 : Nat) : F) := by
        simpa [topBit, haS, hbS, sN, FieldModel.primeField_toNat] using hg2
      have htb_bool : IsBool (topBit.eval env) := by
        rw [htb_eq]
        have h01 : sN / 2 ^ 64 = 0 ∨ sN / 2 ^ 64 = 1 := by omega
        rcases h01 with h0' | h1'
        · rw [h0']; exact Or.inl Nat.cast_zero
        · rw [h1']; exact Or.inr Nat.cast_one
      refine ⟨by rw [hlo_eq, FieldModel.toNat_natCast_of_lt (Nat.lt_of_lt_of_le hlo_lt' hmod64)]; exact hlo_lt',
        by simp [hhi_eq], htb_bool, fun h => absurd (hD0.symm.trans h) zero_ne_one, ?_,
        fun h => absurd (hS0.symm.trans h) zero_ne_one, fun h => absurd (hM0.symm.trans h) zero_ne_one,
        fun h => absurd (hD0.symm.trans h) zero_ne_one⟩
      intro _
      rw [hlo_eq, htb_eq, haS, hbS]
      have hdiv := Nat.div_add_mod sN (2 ^ 64)
      have h1 := congrArg (Nat.cast (R := F)) hdiv
      simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, sN,
        FieldModel.cast_toNat, pow2] at h1 ⊢
      linear_combination h1
  obtain ⟨hLoLt, hHiLt, hTbB, hDivDiffLt, hEqAdd', hEqSub', hEqMul', hEqDiv'⟩ := hlo_lt
  have hcLo := (toBits_implements_canonical (F := F) (H := H) 64 hmod64).complete (n5 + 3) h env lo trivial hLoLt hhLo
  have hcHi := (toBits_implements_canonical (F := F) (H := H) 64 hmod64).complete _ h env hi trivial hHiLt hhHi
  have hcDiffMul := mul_complete (F := F) (H := H) _ h env (actDiv, bDivSafe - 1 - hi) trivial trivial hhDiffMul
  have hDiffM := mul_sound (F := F) (H := H) _ env (actDiv, bDivSafe - 1 - hi) trivial hcDiffMul
  simp only [mulSpec, evalShape_both, evalShape_single] at hDiffM
  have hcTopB := assertBool_complete (F := F) (H := H) "u64ArithPool topBit" _ h env topBit trivial hTbB trivial hhTopB
  have hcEqAdd := condAssertEq_complete (F := F) (H := H) "u64ArithPool add" _ h env
    (actAdd, (lo + .scale (pow2 64) topBit, aSafe + bSafe0)) trivial
    (match hAddB with | Or.inl h0 => Or.inl h0 | Or.inr h1 => Or.inr (by simpa [evalShape_both, evalShape_single, Lin.eval_add, Lin.eval_scale] using hEqAdd' h1))
    trivial hhEqAdd
  have hcEqSub := condAssertEq_complete (F := F) (H := H) "u64ArithPool subCmp" _ h env
    (actSub, (lo + .scale (pow2 64) topBit, subASafe + .const (pow2 64) - subBSafe)) trivial
    (match hSubB with | Or.inl h0 => Or.inl h0 | Or.inr h1 => Or.inr (by simpa [evalShape_both, evalShape_single, Lin.eval_add, Lin.eval_sub, Lin.eval_const, Lin.eval_scale] using hEqSub' h1))
    trivial hhEqSub
  have hcProd := mul_complete (F := F) (H := H) _ h env (aSafe, bSafe0) trivial trivial hhProd
  have hProd := mul_sound (F := F) (H := H) _ env (aSafe, bSafe0) trivial hcProd
  simp only [mulSpec, evalShape_both, evalShape_single] at hProd
  have hcEqMul := condAssertEq_complete (F := F) (H := H) "u64ArithPool mul" _ h env
    (actMul, (lo + .scale (pow2 64) hi, (mul aSafe bSafe0).output _)) trivial
    (match hMulB with | Or.inl h0 => Or.inl h0 | Or.inr h1 => Or.inr (by simpa [evalShape_both, evalShape_single, hProd, Lin.eval_add, Lin.eval_scale] using hEqMul' h1))
    trivial hhEqMul
  have hcQB := mul_complete (F := F) (H := H) _ h env (lo, bDivSafe) trivial trivial hhQB
  have hQB := mul_sound (F := F) (H := H) _ env (lo, bDivSafe) trivial hcQB
  simp only [mulSpec, evalShape_both, evalShape_single] at hQB
  have hcEqDiv := condAssertEq_complete (F := F) (H := H) "u64ArithPool divMod" _ h env
    (actDiv, ((mul lo bDivSafe).output _ + hi, aSafe)) trivial
    (match hDivB with | Or.inl h0 => Or.inl h0 | Or.inr h1 => Or.inr (by simpa [evalShape_both, evalShape_single, Lin.eval_add, hQB] using hEqDiv' h1))
    trivial hhEqDiv
  refine ⟨hcLo, hcHi, hcDiffMul, ?_, hcTopB, hcEqAdd, hcEqSub, hcProd, hcEqMul, hcQB, hcEqDiv⟩
  refine (toBits_implements_canonical (F := F) (H := H) 64 hmod64).complete _ h env _ trivial ?_ hhDiffBits
  simp only [toBitsCanonicalSpec, evalShape_single]
  rw [hDiffM]
  rcases hDivB with h0 | h1
  · simp [h0]
  · rw [h1, one_mul]; exact hDivDiffLt h1

theorem u64ArithPool_implements (hmod : 2 ^ 129 ≤ FieldModel.modulus F) :
    (u64ArithPoolSpec (F := F) (H := H)).Implements
      (fun inp => u64ArithPool (H := H) inp.1.1 inp.1.2.1 inp.1.2.2.1 inp.1.2.2.2
        inp.2.1 inp.2.2.1 inp.2.2.2.1 inp.2.2.2.2) :=
  ⟨u64ArithPool_sound, u64ArithPool_complete hmod⟩

end PooledProofs

/-! ## Conditional Value Well-Formedness Gadgets (`AUD-26`) -/

section ValWellFormedProofs

variable {F H : Type} [FieldModel F]

/-- Specification of `condAssertValTag`: when `active = 1`, enforces `toNat tag < 8`. -/
def condAssertValTagSpec : Spec F H Pair UnitShape where
  pre at_ := IsBool at_.1
  advice _ at_ := at_.1 = 1 → FieldModel.toNat at_.2 < 8
  post at_ _ := at_.1 = 1 → FieldModel.toNat at_.2 < 8

theorem condAssertValTag_sound (hmod : 2 ^ 3 ≤ FieldModel.modulus F) :
    (condAssertValTagSpec (F := F) (H := H)).Sound
      (fun at_ => condAssertValTag (H := H) at_.1 at_.2) := by
  intro n env ⟨active, tag⟩ _ hc
  simp only [condAssertValTagSpec, evalShape_both, evalShape_single]
  dsimp only [condAssertValTag] at hc
  simp only [constraintsHold_scope, FieldModel.primeField_modulus,
    decide_eq_true hmod, Lurk.guard_true] at hc
  rw [Circuit.constraintsHold_bind_eq, Circuit.size_pure, Nat.add_zero] at hc
  replace hc := hc.2
  intro hact1
  rw [Circuit.constraintsHold_bind_eq] at hc
  have hgated := mul_sound (F := F) (H := H) n env (active, tag) trivial hc.1
  simp only [mulSpec, evalShape_both, evalShape_single] at hgated
  rw [Circuit.constraintsHold_bind_eq] at hc
  have hbits := toBits_sound_canonical (F := F) (H := H) 3 hmod _ env
    ((mul (H := H) active tag).output n) trivial hc.2.1
  simp only [toBitsCanonicalSpec, evalShape_single] at hbits
  have hlt : FieldModel.toNat (((mul (H := H) active tag).output n).eval env) < 8 := hbits.2.1
  rw [hgated, hact1, one_mul] at hlt
  exact hlt

theorem condAssertValTag_complete (hmod : 2 ^ 3 ≤ FieldModel.modulus F) :
    (condAssertValTagSpec (F := F) (H := H)).Complete
      (fun at_ => condAssertValTag (H := H) at_.1 at_.2) := by
  intro n h env ⟨active, tag⟩ hpre hadv hh
  simp only [condAssertValTagSpec, evalShape_both, evalShape_single] at hpre hadv
  dsimp only [condAssertValTag] at hh ⊢
  simp only [honest_scope, constraintsHold_scope, FieldModel.primeField_modulus,
    decide_eq_true hmod, Lurk.guard_true] at hh ⊢
  rw [Circuit.honest_bind_eq, Circuit.size_pure, Nat.add_zero] at hh
  replace hh := hh.2
  rw [Circuit.constraintsHold_bind_eq, Circuit.ops_pure, Circuit.size_pure, Nat.add_zero]
  refine ⟨constraintsHold_nil env, ?_⟩
  refine bind_complete_step (x := (active, tag)) (mul_implements (F := F) (H := H)) hh trivial
    trivial fun gated _ hgated hh => ?_
  simp only [mulSpec, evalShape_both, evalShape_single] at hgated
  have hlt : FieldModel.toNat (gated.eval env) < 2 ^ 3 := by
    rw [hgated]
    rcases hpre with h0 | h1
    · simp [h0]
    · rw [h1, one_mul]; exact hadv h1
  refine bind_complete_step (x := gated)
    (toBits_implements_canonical (F := F) (H := H) 3 hmod) hh trivial hlt fun _ _ _ _ => ?_
  simp [constraintsHold_nil]

theorem condAssertValTag_implements (hmod : 2 ^ 3 ≤ FieldModel.modulus F) :
    (condAssertValTagSpec (F := F) (H := H)).Implements
      (fun at_ => condAssertValTag (H := H) at_.1 at_.2) :=
  ⟨condAssertValTag_sound hmod, condAssertValTag_complete hmod⟩

/-- Specification of `condAssertNilCanon`: when `active = 1` and `p.tag = 0`, enforces
`p.hash = 0`. -/
def condAssertNilCanonSpec : Spec F H (Both Single Ptr) UnitShape where
  pre ap := IsBool ap.1
  advice _ ap := ap.1 = 1 → ap.2.tag = 0 → ap.2.hash = 0
  post ap _ := ap.1 = 1 → ap.2.tag = 0 → ap.2.hash = 0

theorem condAssertNilCanon_sound :
    (condAssertNilCanonSpec (F := F) (H := H)).Sound
      (fun ap => condAssertNilCanon (H := H) ap.1 ap.2) := by
  intro n env ⟨active, p⟩ hpre hc
  simp only [condAssertNilCanonSpec, evalShape_both, evalShape_single, evalShape_ptr] at hpre ⊢
  dsimp only [condAssertNilCanon] at hc
  simp only [constraintsHold_scope] at hc
  intro hact1 htag0
  rw [Circuit.constraintsHold_bind_eq] at hc
  have hisNil := isZero_sound (F := F) (H := H) n env p.tag trivial hc.1
  simp only [isZeroSpec, evalShape_single] at hisNil
  have hisNilB : IsBool (((isZero (H := H) p.tag).output n).eval env) := by
    rw [hisNil]; split_ifs <;> simp [IsBool]
  rw [Circuit.constraintsHold_bind_eq] at hc
  have hactiveNil := boolAnd_sound (F := F) (H := H) _ env
    (active, (isZero (H := H) p.tag).output n) ⟨hpre, hisNilB⟩ hc.2.1
  simp only [boolAndSpec, evalShape_both, evalShape_single] at hactiveNil
  have hEq := condAssertEq_sound (F := F) (H := H) "condAssertNilCanon" _ env
    ((boolAnd (H := H) active ((isZero (H := H) p.tag).output n)).output _, (p.hash, (0 : Lin F)))
    trivial hc.2.2
  simp only [condAssertEqSpec, evalShape_both, evalShape_single, Lin.eval_zero] at hEq
  have hnil1 : ((isZero (H := H) p.tag).output n).eval env = 1 := by simp [hisNil, htag0]
  have hactNil1 : ((boolAnd (H := H) active ((isZero (H := H) p.tag).output n)).output
      (n + (isZero (H := H) p.tag).size n)).eval env = 1 := by
    simp [hactiveNil, hact1, hnil1]
  exact eq_of_cond_one hEq hactNil1

theorem condAssertNilCanon_complete :
    (condAssertNilCanonSpec (F := F) (H := H)).Complete
      (fun ap => condAssertNilCanon (H := H) ap.1 ap.2) := by
  intro n h env ⟨active, p⟩ hpre hadv hh
  simp only [condAssertNilCanonSpec, evalShape_both, evalShape_single, evalShape_ptr] at hpre hadv
  dsimp only [condAssertNilCanon] at hh ⊢
  simp only [honest_scope, constraintsHold_scope] at hh ⊢
  refine bind_complete_step (x := p.tag) (isZero_implements (F := F) (H := H)) hh trivial trivial
    fun isNil _ hisNil hh => ?_
  simp only [isZeroSpec, evalShape_single] at hisNil
  have hisNilB : IsBool (isNil.eval env) := by rw [hisNil]; split_ifs <;> simp [IsBool]
  refine bind_complete_step (x := (active, isNil)) (boolAnd_implements (F := F) (H := H)) hh
    ⟨hpre, hisNilB⟩ trivial fun activeNil _ hactiveNil hh => ?_
  simp only [boolAndSpec, evalShape_both, evalShape_single] at hactiveNil
  refine condAssertEq_complete (F := F) (H := H) "condAssertNilCanon" _ h env
    (activeNil, (p.hash, (0 : Lin F))) trivial ?_ trivial hh
  simp only [evalShape_both, evalShape_single, Lin.eval_zero]
  by_cases h1 : active.eval env = 1 ∧ p.tag.eval env = 0
  · exact Or.inr (hadv h1.1 h1.2)
  · left
    rw [hactiveNil, hisNil]
    by_cases htag : p.tag.eval env = 0
    · have hne : active.eval env ≠ 1 := fun ha => h1 ⟨ha, htag⟩
      simp [htag, hne]
    · simp [htag]

theorem condAssertNilCanon_implements :
    (condAssertNilCanonSpec (F := F) (H := H)).Implements
      (fun ap => condAssertNilCanon (H := H) ap.1 ap.2) :=
  ⟨condAssertNilCanon_sound, condAssertNilCanon_complete⟩

/-- Specification of `condU64HashGate`: returns `p.hash` when `active = 1 ∧ p.tag = u64Tag`,
and `0` otherwise. -/
def condU64HashGateSpec (u64Tag : F) : Spec F H (Both Single Ptr) Single where
  pre ap := IsBool ap.1
  post ap out := out = if ap.1 = 1 ∧ ap.2.tag = u64Tag then ap.2.hash else 0

theorem condU64HashGate_sound (u64Tag : F) :
    (condU64HashGateSpec (F := F) (H := H) u64Tag).Sound
      (fun ap => condU64HashGate (H := H) ap.1 u64Tag ap.2) := by
  intro n env ⟨active, p⟩ hpre hc
  simp only [condU64HashGateSpec, evalShape_both, evalShape_single, evalShape_ptr] at hpre ⊢
  dsimp only [condU64HashGate] at hc ⊢
  simp only [constraintsHold_scope, output_scope] at hc ⊢
  let P : Lin F → Prop := fun o =>
    o.eval env = if active.eval env = 1 ∧ p.tag.eval env = u64Tag then p.hash.eval env else 0
  have hisEq := isEqualWith_implements (isZero_implements (F := F) (H := H))
  refine bind_sound_step (In := Pair) (Out := Single) (P := P) (x := (p.tag, .const u64Tag))
    hisEq.sound hc trivial fun isU64 _ hisU64 hc => ?_
  simp only [isEqualSpec, evalShape_both, evalShape_single, Lin.eval_const] at hisU64
  have hisU64B : IsBool (isU64.eval env) := by rw [hisU64]; split_ifs <;> simp [IsBool]
  refine bind_sound_step (In := Pair) (Out := Single) (P := P) (x := (active, isU64))
    (boolAnd_sound (F := F) (H := H)) hc ⟨hpre, hisU64B⟩ fun activeU64 _ hactiveU64 hc => ?_
  simp only [boolAndSpec, evalShape_both, evalShape_single] at hactiveU64
  have hm := mul_sound (F := F) (H := H) _ env (activeU64, p.hash) trivial hc
  simp only [mulSpec, evalShape_both, evalShape_single] at hm
  simp only [P]
  rw [hm, hactiveU64, hisU64]
  by_cases ha : active.eval env = 1 <;> by_cases ht : p.tag.eval env = u64Tag <;> simp [ha, ht]

theorem condU64HashGate_complete (u64Tag : F) :
    (condU64HashGateSpec (F := F) (H := H) u64Tag).Complete
      (fun ap => condU64HashGate (H := H) ap.1 u64Tag ap.2) := by
  intro n h env ⟨active, p⟩ hpre _ hh
  simp only [condU64HashGateSpec, evalShape_both, evalShape_single, evalShape_ptr] at hpre
  dsimp only [condU64HashGate] at hh ⊢
  simp only [honest_scope, constraintsHold_scope] at hh ⊢
  have hisEq := isEqualWith_implements (isZero_implements (F := F) (H := H))
  refine bind_complete_step (In := Pair) (Out := Single) (x := (p.tag, .const u64Tag))
    hisEq hh trivial trivial fun isU64 _ hisU64 hh => ?_
  simp only [isEqualSpec, evalShape_both, evalShape_single, Lin.eval_const] at hisU64
  have hisU64B : IsBool (isU64.eval env) := by rw [hisU64]; split_ifs <;> simp [IsBool]
  refine bind_complete_step (In := Pair) (Out := Single) (x := (active, isU64))
    (boolAnd_implements (F := F) (H := H)) hh ⟨hpre, hisU64B⟩ trivial fun activeU64 _ _ hh => ?_
  exact mul_complete (F := F) (H := H) _ h env (activeU64, p.hash) trivial trivial hh

theorem condU64HashGate_implements (u64Tag : F) :
    (condU64HashGateSpec (F := F) (H := H) u64Tag).Implements
      (fun ap => condU64HashGate (H := H) ap.1 u64Tag ap.2) :=
  ⟨condU64HashGate_sound u64Tag, condU64HashGate_complete u64Tag⟩

end ValWellFormedProofs

end LurkProofs.VM
