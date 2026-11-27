module

public import LurkProofs.Field
public import LurkProofs.Tactics
public import LurkProofs.Shape
public import LurkProofs.CircuitWP
public import LurkProofs.Tactics.Sym
public import LurkProofs.Gadgets.Basic
public import LurkProofs.Gadgets.Bits
public import LurkProofs.Gadgets.Curve
public import LurkProofs.Gadgets.CurveGroup
public import LurkProofs.Gadgets.NonNative
public import LurkProofs.Gadgets.Poseidon
public import LurkProofs.Gadgets.Transcript
public import LurkProofs.ReferenceField
public import Lurk.Gadgets.NovaFold

set_option experimental.vcgen true

/-!
# Single-Pass Verification of the Nova Relaxed R1CS Folding Verifier Gadgets

Proves single-pass 4-mode `RelocVerified` (Sound + Complete + Causal + NoPub + AuxOnlyCausal),
`Verified`, `Implements`, `Sound`, `Complete`, `GadgetCausal`, and end-to-end `Fp p` R1CS theorems
for all 16 gadgets in `Lurk/Gadgets/NovaFold.lean`:
- Single-field NIFS: `novaFoldWith`, `novaFoldGadget`, `novaFoldStrictWith`,
  `novaFoldStrictGadget`, `novaNIFSChallengeGadgetWith`, `novaNIFSVerifyGadgetWith`,
  `novaNIFSVerifyCompact`, `novaNIFSVerifyCheckedWith`, `novaNIFSVerifyCheckedCompact`.
- Cycle-aware NIFS (D17): `cycleFoldXWith`, `cycleNovaFoldWith`,
  `cycleNovaNIFSChallengeGadgetWith`, `cycleNovaNIFSVerifyGadgetWith`,
  `cycleNovaNIFSVerifyCompact`, `cycleNovaNIFSVerifyCheckedWith`,
  `cycleNovaNIFSVerifyCheckedCompact`.
- End-to-end compiled `R1CS.isSat` soundness and completeness on runtime `Fp p` for both
  `novaNIFSVerifyCheckedCompact` and `cycleNovaNIFSVerifyCheckedCompact`.
-/

@[expose] public section

namespace Lurk

open scoped Std.WP

@[ext] theorem RelaxedR1CSInstance.ext {α : Type} {a b : RelaxedR1CSInstance α}
    (hW : a.commW = b.commW) (hE : a.commE = b.commE) (hu : a.u = b.u) (hx : a.x = b.x) :
    a = b := by
  cases a; cases b; simp_all

@[ext] theorem CycleRelaxedR1CSInstance.ext {arity k : Nat} {α : Type}
    {a b : CycleRelaxedR1CSInstance arity k α}
    (hW : a.commW = b.commW) (hE : a.commE = b.commE) (hu : a.u = b.u) (hx : a.x = b.x) :
    a = b := by
  cases a; cases b; simp_all

section NativeLaws

variable {F : Type} [FieldModel F]

/-- Folding preserves curve membership of both commitment points `commW` and `commE`. -/
theorem onCurve_novaFold {b : F} {k : Nat} {inp : NovaFoldInput k F}
    (h : novaFoldOnCurve b inp) :
    onCurve b (novaFold inp).commW ∧ onCurve b (novaFold inp).commE := by
  obtain ⟨hW1, hE1, hW2, hT⟩ := h
  exact ⟨onCurve_pointAdd hW1 (onCurve_scalarMulBits hW2),
         onCurve_pointAdd hE1 (onCurve_scalarMulBits hT)⟩

/-- Core Nova Relaxed R1CS row-folding invariant: folding a relaxed row
`az₁ * bz₁ = u₁ * cz₁ + e₁` with a fresh R1CS row `az₂ * bz₂ = cz₂` via cross-term
`t = az₁ * bz₂ + az₂ * bz₁ - u₁ * cz₂ - cz₁` and challenge `r` yields a satisfied relaxed row
with `u' = u₁ + r` and `e' = e₁ + r * t`. -/
theorem novaFold_relaxed_r1cs_row {az1 bz1 cz1 e1 u1 az2 bz2 cz2 t r : F}
    (h1 : az1 * bz1 = u1 * cz1 + e1)
    (h2 : az2 * bz2 = cz2)
    (ht : t = az1 * bz2 + az2 * bz1 - u1 * cz2 - cz1) :
    (az1 + r * az2) * (bz1 + r * bz2) = (u1 + r) * (cz1 + r * cz2) + (e1 + r * t) := by
  linear_combination h1 + r ^ 2 * h2 - r * ht

/-- Curve membership preservation for end-to-end `novaNIFSVerifyWith`. -/
theorem onCurve_novaNIFSVerifyWith {b : F} {rate : Nat} (hr : 0 < rate)
    (perm : Vector F (rate + 1) → Vector F (rate + 1))
    (challBits : Nat) {inp : NovaNIFSInput F} (h : novaNIFSOnCurve b inp) :
    onCurve b (novaNIFSVerifyWith hr perm challBits inp).commW ∧
    onCurve b (novaNIFSVerifyWith hr perm challBits inp).commE := by
  exact onCurve_novaFold (b := b) (k := challBits) ⟨h.1, h.2.1, h.2.2.1, h.2.2.2⟩

/-- Folding preserves curve membership of both commitment points on the cycle. -/
theorem onCurve_cycleNovaFold {b : F} {arity k chBits : Nat} (w : Nat) (mLimbs : Limbs k F)
    {inp : CycleNovaFoldInput arity k chBits F} (h : cycleNovaFoldOnCurve b inp) :
    onCurve b (cycleNovaFold w mLimbs inp).commW ∧ onCurve b (cycleNovaFold w mLimbs inp).commE := by
  obtain ⟨hW1, hE1, hW2, hT⟩ := h
  exact ⟨onCurve_pointAdd hW1 (onCurve_scalarMulBits hW2),
         onCurve_pointAdd hE1 (onCurve_scalarMulBits hT)⟩

/-- For `k`-bit `bits` with `2 ^ k ≤ modulus F`, `toNat ((bitsToNat bits : Nat) : F) = bitsToNat bits`
(in particular `< 2 ^ k`). -/
theorem toNat_cast_bitsToNat {k : Nat} (bits : Vector F k)
    (hk : 2 ^ k ≤ FieldModel.modulus F) :
    FieldModel.toNat ((bitsToNat bits : Nat) : F) = bitsToNat bits :=
  FieldModel.toNat_natCast_of_lt (Nat.lt_of_lt_of_le (bitsToNat_lt bits) hk)

/-- Booleanity precondition on the four commitment curve points in a `CycleNovaFoldInput`. -/
def cycleNovaFoldPointsValid {arity k chBits : Nat} (inp : CycleNovaFoldInput arity k chBits F) :
    Prop :=
  IsBool inp.running.commW.isInf ∧
  IsBool inp.running.commE.isInf ∧
  IsBool inp.fresh.commW.isInf ∧
  IsBool inp.commT.isInf

/-- Challenge validity: `rBits` are boolean and `r = ((bitsToNat rBits : Nat) : F)`. -/
def cycleNovaFoldChallengeValid {arity k chBits : Nat} (inp : CycleNovaFoldInput arity k chBits F) :
    Prop :=
  (∀ i (hi : i < chBits), IsBool inp.rBits[i]) ∧
  inp.r = ((bitsToNat inp.rBits : Nat) : F)

/-- Under challenge validity and `cycleNovaFoldNoWrap`, the native `u' = u₁ + r` is the integer sum
`u₁ + r` (no wrap modulo `modulus F`), `r < 2 ^ chBits`, and `u'` is still below the other modulus
`m = limbsToNat w mLimbs` (so it also equals the sum modulo `m`). -/
theorem cycleNovaFold_u_noWrap {arity k chBits : Nat} (w : Nat) (mLimbs : Limbs k F)
    {inp : CycleNovaFoldInput arity k chBits F} (hch : cycleNovaFoldChallengeValid inp)
    (hnw : cycleNovaFoldNoWrap w mLimbs inp) :
    FieldModel.toNat (cycleNovaFold w mLimbs inp).u =
        FieldModel.toNat inp.running.u + FieldModel.toNat inp.r ∧
      FieldModel.toNat inp.r < 2 ^ chBits ∧
      FieldModel.toNat (cycleNovaFold w mLimbs inp).u < limbsToNat w mLimbs := by
  simp only [cycleNovaFoldNoWrap, FieldModel.primeField_toNat, FieldModel.primeField_modulus] at hnw
  obtain ⟨hnw1, hnw2⟩ := hnw
  have hk : 2 ^ chBits ≤ FieldModel.modulus F := by omega
  have hr : FieldModel.toNat inp.r = bitsToNat inp.rBits := by
    rw [hch.2]; exact toNat_cast_bitsToNat inp.rBits hk
  have hrlt : FieldModel.toNat inp.r < 2 ^ chBits := hr ▸ bitsToNat_lt inp.rBits
  have hsum : FieldModel.toNat inp.running.u + FieldModel.toNat inp.r < FieldModel.modulus F := by
    omega
  have hcast : ((FieldModel.toNat inp.running.u + FieldModel.toNat inp.r : Nat) : F) =
      inp.running.u + inp.r := by
    simp only [Nat.cast_add, FieldModel.cast_toNat]
  have hu : FieldModel.toNat (cycleNovaFold w mLimbs inp).u =
      FieldModel.toNat inp.running.u + FieldModel.toNat inp.r := by
    change FieldModel.toNat (inp.running.u + inp.r) = _
    rw [← hcast, FieldModel.toNat_natCast_of_lt hsum]
  exact ⟨hu, hrlt, by omega⟩

theorem eval_limbsVecFlat {arity k : Nat} (env : Env F) (xs : Vector (Limbs k (Lin F)) arity) :
    (limbsVecFlat xs).map (Lin.eval env) =
      limbsVecFlat (xs.map (evalShape (In := Limbs k) env)) := by
  simp [limbsVecFlat, List.map_flatMap, List.flatMap_map, Vector.toList_map, evalShape_limbs]

theorem evalShape_listOfSingle (env : Env F) (l : ListOf Single (Lin F)) :
    evalShape (In := ListOf Single) env l = l.map (Lin.eval env) := rfl

/-- Curve membership preservation for the end-to-end native cycle verifier. -/
theorem onCurve_cycleNovaNIFSVerifyWith {b : F} {arity k rate : Nat} (hr : 0 < rate)
    (perm : Vector F (rate + 1) → Vector F (rate + 1)) (w : Nat) (mLimbs : Limbs k F)
    (challBits : Nat) {inp : CycleNovaNIFSInput arity k F} (h : cycleNovaNIFSOnCurve b inp) :
    onCurve b (cycleNovaNIFSVerifyWith hr perm w mLimbs challBits inp).commW ∧
    onCurve b (cycleNovaNIFSVerifyWith hr perm w mLimbs challBits inp).commE :=
  onCurve_cycleNovaFold (b := b) w mLimbs (arity := arity) (chBits := challBits)
    (inp := ⟨inp.running, inp.fresh, inp.commT, _, _, _⟩) ⟨h.1, h.2.1, h.2.2.1, h.2.2.2⟩

/-- The no-wrap statement for the end-to-end native cycle verifier: under the explicit no-wrap
condition (`u₁ + 2 ^ challBits` below both `modulus F` and the other modulus `m`), the folded
`u'` is the integer sum `u₁ + (rFull mod 2 ^ challBits)`, itself below `m`. -/
theorem cycleNovaNIFSVerifyWith_u_noWrap {arity k rate : Nat} (hr : 0 < rate)
    (perm : Vector F (rate + 1) → Vector F (rate + 1)) (w : Nat) (mLimbs : Limbs k F)
    (challBits : Nat) (inp : CycleNovaNIFSInput arity k F)
    (hnw : FieldModel.toNat inp.running.u + 2 ^ challBits < FieldModel.modulus F ∧
      FieldModel.toNat inp.running.u + 2 ^ challBits < limbsToNat w mLimbs) :
    FieldModel.toNat (cycleNovaNIFSVerifyWith hr perm w mLimbs challBits inp).u =
        FieldModel.toNat inp.running.u +
          FieldModel.toNat (cycleNovaNIFSChallengeWith hr perm inp) % 2 ^ challBits ∧
      FieldModel.toNat (cycleNovaNIFSVerifyWith hr perm w mLimbs challBits inp).u <
        limbsToNat w mLimbs := by
  set rNat := FieldModel.toNat (cycleNovaNIFSChallengeWith hr perm inp) with hrNat
  set rBits : Vector F challBits :=
    Vector.ofFn fun i : Fin challBits => if rNat.testBit i.val then 1 else 0 with hrBits
  have hbool : ∀ i (hi : i < challBits), IsBool rBits[i] := by
    intro i hi
    simp only [hrBits, IsBool, Vector.getElem_ofFn]
    split_ifs <;> simp
  have hbits : ∀ i (hi : i < challBits), rBits[i] = if rNat.testBit i then 1 else 0 := by
    intro i hi
    simp [hrBits]
  have hnat : bitsToNat rBits = rNat % 2 ^ challBits :=
    bitsPrefixNat_of_testBit rNat rBits hbits challBits (Nat.le_refl _)
  have hfold := cycleNovaFold_u_noWrap w mLimbs (arity := arity) (chBits := challBits)
    (inp := ⟨inp.running, inp.fresh, inp.commT, ((bitsToNat rBits : Nat) : F), rBits,
      natToLimbs k w (rNat % 2 ^ challBits)⟩) ⟨hbool, rfl⟩
    (by simpa [cycleNovaFoldNoWrap] using hnw)
  have hr' : FieldModel.toNat ((bitsToNat rBits : Nat) : F) = rNat % 2 ^ challBits := by
    have hk : 2 ^ challBits ≤ FieldModel.modulus F := by omega
    rw [toNat_cast_bitsToNat rBits hk, hnat]
  obtain ⟨h1, _, h3⟩ := hfold
  refine ⟨?_, h3⟩
  simpa [cycleNovaNIFSVerifyWith, hr'] using h1

private theorem cycleNovaNIFSVerifyWith_x_canonical {arity k rate : Nat} (hr : 0 < rate)
    (perm : Vector F (rate + 1) → Vector F (rate + 1)) (w : Nat) (mLimbs : Limbs k F)
    (challBits : Nat) (hw : 2 ^ w ≤ FieldModel.modulus F)
    (hmBd : limbsBounded w mLimbs) (hmPos : 0 < limbsToNat w mLimbs)
    (inp : CycleNovaNIFSInput arity k F) :
    ∀ j (hj : j < arity),
      limbsBounded w (cycleNovaNIFSVerifyWith hr perm w mLimbs challBits inp).x[j] ∧
      limbsToNat w (cycleNovaNIFSVerifyWith hr perm w mLimbs challBits inp).x[j] <
        limbsToNat w mLimbs := by
  intro j hj
  simp only [cycleNovaNIFSVerifyWith, cycleNovaFold, Vector.getElem_ofFn, Fin.getElem_fin,
    FieldModel.primeField_toNat]
  refine ⟨limbsBounded_natToLimbs hw _, ?_⟩
  have hlt : ((limbsToNat w inp.running.x[j] +
      limbsToNat w (natToLimbs (F := F) k w (FieldModel.toNat (cycleNovaNIFSChallengeWith hr perm inp) %
        2 ^ challBits)) * limbsToNat w inp.fresh.x[j]) % limbsToNat w mLimbs) <
      (2 ^ w) ^ k :=
    Nat.lt_trans (Nat.mod_lt _ hmPos) (limbsToNat_lt hmBd)
  rw [limbsToNat_natToLimbs hw hlt]
  exact Nat.mod_lt _ hmPos

end NativeLaws

section GadgetProofs

variable {F H : Type} [FieldModel F]

private theorem fromBitsPrefix_wfBelow {k : Nat} {b : Bool} {n : Nat}
    {bits : Vector (Lin F) k} (hb : ∀ i (hi : i < k), bits[i].wfBelow b n) :
    ∀ (m : Nat), m ≤ k → (fromBitsPrefix bits m).wfBelow b n
  | 0, _ => by simp [fromBitsPrefix]
  | m + 1, hm => by
      simp only [fromBitsPrefix]
      rw [Lin.wfBelow_add, Lin.wfBelow_scale]
      refine ⟨fromBitsPrefix_wfBelow hb m (Nat.le_of_succ_le hm), ?_⟩
      have hmlt : m < k := by omega
      have hget : bits.getD m 0 = bits[m] := by simp [Vector.getD, hmlt]
      rw [hget]
      exact hb m hmlt

private theorem fromBitsLin_wfBelow {k : Nat} {b : Bool} {n : Nat}
    {bits : Vector (Lin F) k} (hb : ∀ i (hi : i < k), bits[i].wfBelow b n) :
    (fromBitsLin bits).wfBelow b n :=
  fromBitsPrefix_wfBelow hb k (Nat.le_refl k)

omit [FieldModel F] in
private theorem mem_limbsVecFlat_exists {arity k : Nat} {α : Type}
    {xs : Vector (Limbs k α) arity} {w : α} (hw : w ∈ limbsVecFlat xs) :
    ∃ (j : Nat) (hj : j < arity) (i : Nat) (hi : i < k), w = xs[j].limbs[i] := by
  simp only [limbsVecFlat, List.mem_flatMap] at hw
  obtain ⟨l, hl, hwl⟩ := hw
  rw [List.mem_iff_getElem] at hl
  obtain ⟨j, hj, rfl⟩ := hl
  have hja : j < arity := by simpa using hj
  have hlj : xs.toList[j] = xs[j] := by simp
  rw [hlj] at hwl
  rw [List.mem_iff_getElem] at hwl
  obtain ⟨i, hi, rfl⟩ := hwl
  exact ⟨j, hja, i, by simpa using hi, rfl⟩

omit [FieldModel F] in
private theorem curvePoint_wfBelow_mono {b : Bool} {m₁ m₂ : Nat} {p : CurvePoint (Lin F)}
    (hp : AllWires.all (Lin.wfBelow b m₁) p) (hle : m₁ ≤ m₂) :
    AllWires.all (Lin.wfBelow b m₂) p :=
  LawfulShape.all_wfBelow_mono hle hp

omit [FieldModel F] in
private theorem limbs_wfBelow_mono' {k : Nat} {b : Bool} {m₁ m₂ : Nat} {x : Limbs k (Lin F)}
    (hx : AllWires.all (Lin.wfBelow b m₁) x) (hle : m₁ ≤ m₂) :
    AllWires.all (Lin.wfBelow b m₂) x :=
  LawfulShape.all_wfBelow_mono hle hx

omit [FieldModel F] in
@[grind =] private theorem transcriptState_map_remaining {rate : Nat} {α β : Type}
    (f : α → β) (st : TranscriptState rate α) :
    (st.map f).remaining = st.remaining := rfl

@[grind =] private theorem map_eval_limbsVecFlat {arity k : Nat} (env : Env F)
    (xs : Vector (Limbs k (Lin F)) arity) :
    List.map (Lin.eval env) (limbsVecFlat xs) =
    limbsVecFlat (Vector.map (fun x => { limbs := Vector.map (Lin.eval env) x.limbs }) xs) :=
  eval_limbsVecFlat env xs

omit [FieldModel F] in
@[grind =] private theorem length_limbsVecFlat {arity k : Nat} {α : Type}
    (xs : Vector (Limbs k α) arity) :
    (limbsVecFlat xs).length = arity * k := by
  simp [limbsVecFlat]

@[grind =] private theorem map_initPatternLin {rate : Nat} (env : Env F)
    (pat : DomainTag.IOPattern) (domSep : UInt32) :
    TranscriptState.map (Lin.eval env)
      (Transcript.initPatternLin (F := F) (rate := rate) pat domSep) =
    Transcript.initPattern (F := F) (rate := rate) pat domSep :=
  Transcript.eval_initPatternLin env pat domSep

@[grind .] private theorem initPatternLin_wfBelow {rate : Nat} (b : Bool) (n : Nat)
    (pat : DomainTag.IOPattern) (domSep : UInt32) (i : Nat) (hi : i < rate + 1) :
    Lin.wfBelow b n (Transcript.initPatternLin (F := F) (rate := rate) pat domSep).state[i] := by
  simp only [Transcript.initPatternLin, Vector.getElem_ofFn]
  split_ifs <;> exact (Lin.wfBelow_const _ _ _).mpr trivial

/-! ## `novaFoldWith` & `novaFoldGadget` -/

/-- Booleanity precondition on the four commitment curve points in a `NovaFoldInput`. -/
def novaFoldPointsValid {k : Nat} (inp : NovaFoldInput k F) : Prop :=
  IsBool inp.running.commW.isInf ∧
  IsBool inp.running.commE.isInf ∧
  IsBool inp.fresh.commW.isInf ∧
  IsBool inp.commT.isInf

/-- Challenge validity: `rBits` are boolean and recompose to `r`. -/
def novaFoldChallengeValid {k : Nat} (inp : NovaFoldInput k F) : Prop :=
  (∀ i (hi : i < k), IsBool inp.rBits[i]) ∧
  inp.r = ((bitsToNat inp.rBits : Nat) : F)

/-- Specification of `novaFoldWith`: assumes valid curve `isInf` flags and valid `(r, rBits)`,
and guarantees the output equals native `novaFold inp`. -/
def novaFoldSpec {k : Nat} : Spec F H (NovaFoldInput k) RelaxedR1CSInstance where
  pre inp := novaFoldPointsValid inp ∧ novaFoldChallengeValid inp
  post inp out := out = novaFold inp

theorem novaFoldWith_relocVerified {k : Nat}
    {scalarMul' : ScalarMulInput k (Lin F) → Circuit F H (CurvePoint (Lin F))}
    {add' : Both CurvePoint CurvePoint (Lin F) → Circuit F H (CurvePoint (Lin F))}
    (hsm : (scalarMulBitsSpec (F := F) (H := H) (k := k)).RelocVerified scalarMul')
    (hadd : (pointAddSpec (F := F) (H := H)).RelocVerified add') :
    (novaFoldSpec (F := F) (H := H) (k := k)).RelocVerified
      (novaFoldWith (k := k) scalarMul' add') := by
  apply cwp_to_relocVerified
  intro inp
  unfold novaFoldWith novaFoldSpec
  have hsmS := hsm.spec
  have haddS := hadd.spec
  sym =>
    vcgen [hsmS, haddS]
    · tactic =>
        clear hsmS haddS; split_cmode
        case sound => rename_i hpre; exact ⟨hpre.1.2.2.1, hpre.2.1⟩
        case complete => rename_i hpre; exact ⟨⟨hpre.1.1.2.2.1, hpre.1.2.1⟩, trivial⟩
        case causal.false | causal.true => rename_i hpre; exact ⟨hpre.2.1.1, hpre.2.2.2.2⟩
    · tactic =>
        clear hsmS haddS; split_cmode
        case sound =>
          rename_i hpre hSmW
          have hInf : IsBool (rCommW2.isInf.eval ‹Env F›) := by
            have h := congrArg CurvePoint.isInf hSmW; dsimp only at h
            rw [h]; exact isInf_bool_scalarMulBits hpre.1.2.2.1
          exact ⟨hpre.1.1, hInf⟩
        case complete =>
          rename_i hpre hSmW
          have hInf : IsBool (rCommW2.isInf.eval ‹Env F›) := by
            have h := congrArg CurvePoint.isInf hSmW; dsimp only at h
            rw [h]; exact isInf_bool_scalarMulBits hpre.1.1.2.2.1
          exact ⟨⟨hpre.1.1.1, hInf⟩, trivial⟩
        case causal.false | causal.true =>
          rename_i hpre hrW2; exact ⟨curvePoint_wfBelow_mono hpre.1.1 (by omega), hrW2⟩
    · tactic =>
        clear hsmS haddS; split_cmode
        case sound => rename_i hpre _ _; exact ⟨hpre.1.2.2.2, hpre.2.1⟩
        case complete => rename_i hpre _ _; exact ⟨⟨hpre.1.1.2.2.2, hpre.1.2.1⟩, trivial⟩
        case causal.false | causal.true =>
          rename_i hpre _ _
          exact ⟨curvePoint_wfBelow_mono hpre.2.2.1 (by omega),
            fun i hi => (hpre.2.2.2.2 i hi).mono (by omega)⟩
    · tactic =>
        clear hsmS haddS; split_cmode
        case sound =>
          rename_i hpre _ _ hSmE
          have hInf : IsBool (rCommT.isInf.eval ‹Env F›) := by
            have h := congrArg CurvePoint.isInf hSmE; dsimp only at h
            rw [h]; exact isInf_bool_scalarMulBits hpre.1.2.2.2
          exact ⟨hpre.1.2.1, hInf⟩
        case complete =>
          rename_i hpre _ _ hSmE
          have hInf : IsBool (rCommT.isInf.eval ‹Env F›) := by
            have h := congrArg CurvePoint.isInf hSmE; dsimp only at h
            rw [h]; exact isInf_bool_scalarMulBits hpre.1.1.2.2.2
          exact ⟨⟨hpre.1.1.2.1, hInf⟩, trivial⟩
        case causal.false | causal.true =>
          rename_i hpre _ _ hrT; exact ⟨curvePoint_wfBelow_mono hpre.1.2.1 (by omega), hrT⟩
    · tactic =>
        clear hsmS haddS; split_cmode
        case causal.false | causal.true =>
          rename_i hpre _ _ _ _
          exact ⟨hpre.2.2.2.1.mono (by omega), hpre.2.1.2.mono (by omega)⟩
    · tactic =>
        clear hsmS haddS; split_cmode
        case sound | complete =>
          rename_i _ hSmW hAddW hSmE hAddE hRx2
          simp only [novaFold] at hSmW hAddW hSmE hAddE ⊢
          apply RelaxedR1CSInstance.ext
          · exact hAddW.trans (by rw [hSmW])
          · exact hAddE.trans (by rw [hSmE])
          · rfl
          · exact congrArg (_ + ·) hRx2
        case causal.false | causal.true =>
          rename_i hpre _ hcommW' _ hcommE' hrx2
          exact ⟨curvePoint_wfBelow_mono hcommW' (by omega),
            curvePoint_wfBelow_mono hcommE' (by omega),
            by rw [Lin.wfBelow_add]; exact ⟨hpre.1.2.2.1.mono (by omega), hpre.2.2.2.1.mono (by omega)⟩,
            by rw [Lin.wfBelow_add]; exact ⟨hpre.1.2.2.2.mono (by omega), hrx2⟩⟩

theorem novaFoldGadget_relocVerified {k : Nat} :
    (novaFoldSpec (F := F) (H := H) (k := k)).RelocVerified
      (novaFoldGadget (F := F) (H := H) (k := k)) :=
  novaFoldWith_relocVerified scalarMulBitsGadget_relocVerified pointAddGadget_relocVerified

/-! ## `novaFoldStrictWith` & `novaFoldStrictGadget` -/

/-- Specification of `novaFoldStrictWith`:
- `pre`: only requires the four input curve points to have boolean `isInf` flags.
- `advice` (completeness-only, NOT assumed by `Sound`!): `rBits` are boolean and recompose to `r`.
- `post`: guarantees `rBits` are boolean, `r = ((bitsToNat rBits : Nat) : F)`, and `out = novaFold inp`. -/
def novaFoldStrictSpec {k : Nat} : Spec F H (NovaFoldInput k) RelaxedR1CSInstance where
  pre inp := novaFoldPointsValid inp
  advice _ inp := novaFoldChallengeValid inp
  post inp out := novaFoldChallengeValid inp ∧ out = novaFold inp

theorem novaFoldStrictWith_relocVerified {k : Nat}
    {scalarMul' : ScalarMulInput k (Lin F) → Circuit F H (CurvePoint (Lin F))}
    {add' : Both CurvePoint CurvePoint (Lin F) → Circuit F H (CurvePoint (Lin F))}
    (hsm : (scalarMulBitsSpec (F := F) (H := H) (k := k)).RelocVerified scalarMul')
    (hadd : (pointAddSpec (F := F) (H := H)).RelocVerified add') :
    (novaFoldStrictSpec (F := F) (H := H) (k := k)).RelocVerified
      (novaFoldStrictWith (k := k) scalarMul' add') := by
  apply cwp_to_relocVerified
  intro inp
  unfold novaFoldStrictWith novaFoldStrictSpec
  have hfold := (novaFoldWith_relocVerified hsm hadd).spec
  sym =>
    vcgen [hfold]
    · tactic =>
        clear hfold; split_cmode
        case complete =>
          rename_i hpre
          intro i
          simpa [Vector.getElem_map] using hpre.2.1 i.val i.isLt
        case causal.false | causal.true =>
          rename_i hpre
          exact hpre.2.2.2.2
    · tactic =>
        clear hfold; split_cmode
        case complete =>
          rename_i hpre _
          let env : Env F := ‹Env F›
          have hBitsFin : ∀ i : Fin k, IsBool (inp.rBits[i].eval env) := fun i => by
            simpa [env, evalShape_novaFoldInput, Vector.getElem_map] using hpre.2.1 i.val i.isLt
          rw [fromBitsLin_eval env inp.rBits hBitsFin]
          exact hpre.2.2.symm
        case causal.true =>
          rename_i hpre _
          exact ⟨(fromBitsLin_wfBelow hpre.2.2.2.2).1, hpre.2.2.2.1.1⟩
    · tactic =>
        clear hfold; split_cmode
        case sound =>
          rename_i hpre hBits hEq
          let env : Env F := ‹Env F›
          have hBitsFin : ∀ i : Fin k, IsBool (inp.rBits[i].eval env) := fun i => hBits i
          have hReq : inp.r.eval env = ((bitsToNat (inp.rBits.map (Lin.eval env)) : Nat) : F) := by
            rw [fromBitsLin_eval env inp.rBits hBitsFin] at hEq
            exact hEq.symm
          exact ⟨hpre, ⟨fun i hi => by simpa [Vector.getElem_map] using hBits ⟨i, hi⟩, hReq⟩⟩
        case complete =>
          rename_i hpre hBits hEq
          let env : Env F := ‹Env F›
          have hBitsFin : ∀ i : Fin k, IsBool (inp.rBits[i].eval env) := fun i => hBits i
          have hReq : inp.r.eval env = ((bitsToNat (inp.rBits.map (Lin.eval env)) : Nat) : F) := by
            rw [fromBitsLin_eval env inp.rBits hBitsFin] at hEq
            exact hEq.symm
          exact ⟨⟨hpre.1, ⟨fun i hi => by simpa [Vector.getElem_map] using hBits ⟨i, hi⟩, hReq⟩⟩, trivial⟩
        case causal.false | causal.true =>
          rename_i hpre _ _
          exact LawfulShape.all_wfBelow_mono (S := NovaFoldInput k) (by omega) hpre
    · tactic =>
        clear hfold; split_cmode
        case sound | complete =>
          rename_i _ hBits hEq hOut
          let env : Env F := ‹Env F›
          have hBitsFin : ∀ i : Fin k, IsBool (inp.rBits[i].eval env) := fun i => hBits i
          have hReq : inp.r.eval env = ((bitsToNat (inp.rBits.map (Lin.eval env)) : Nat) : F) := by
            rw [fromBitsLin_eval env inp.rBits hBitsFin] at hEq
            exact hEq.symm
          exact ⟨⟨fun i hi => by simpa [Vector.getElem_map] using hBits ⟨i, hi⟩, hReq⟩, hOut⟩
        case causal.false | causal.true => exact ‹_›

theorem novaFoldStrictGadget_relocVerified {k : Nat} :
    (novaFoldStrictSpec (F := F) (H := H) (k := k)).RelocVerified
      (novaFoldStrictGadget (F := F) (H := H) (k := k)) :=
  novaFoldStrictWith_relocVerified scalarMulBitsGadget_relocVerified pointAddGadget_relocVerified

/-! ## End-to-End Single-Field Nova NIFS Verifier -/

/-- Specification of `novaNIFSChallengeGadgetWith`: unconditionally computes the exact
Fiat-Shamir challenge scalar `novaNIFSChallengeWith`. -/
def novaNIFSChallengeSpec {rate : Nat} (hr : 0 < rate)
    (nativePerm : Vector F (rate + 1) → Vector F (rate + 1)) :
    Spec F H NovaNIFSInput Single where
  pre _ := True
  post inp out := out = novaNIFSChallengeWith hr nativePerm inp

theorem novaNIFSChallengeGadgetWith_relocVerified {rate : Nat} (hr : 0 < rate)
    {nativePerm : Vector F (rate + 1) → Vector F (rate + 1)}
    {perm' : Vector (Lin F) (rate + 1) → Circuit F H (Vector (Lin F) (rate + 1))}
    (hperm : (Transcript.permSpec (F := F) (H := H) nativePerm).RelocVerified perm') :
    (novaNIFSChallengeSpec (F := F) (H := H) hr nativePerm).RelocVerified
      (novaNIFSChallengeGadgetWith hr perm') := by
  apply cwp_to_relocVerified
  intro inp
  unfold novaNIFSChallengeGadgetWith novaNIFSChallengeSpec
  have hFld (st : TranscriptState rate (Lin F)) (x : Lin F)
      (post : TranscriptState rate (Lin F) → CMode F H → Nat → Prop) (eposts : Std.WP.EStackEnd) :
      Std.WP.Triple (Transcript.absorbFieldGadgetWith hr perm' st x) _ post eposts :=
    (Transcript.absorbFieldGadgetWith_relocVerified hr hperm).spec (st, x) post eposts
  have hPt (st : TranscriptState rate (Lin F)) (p : CurvePoint (Lin F))
      (post : TranscriptState rate (Lin F) → CMode F H → Nat → Prop) (eposts : Std.WP.EStackEnd) :
      Std.WP.Triple (Transcript.absorbPointGadgetWith hr perm' st p) _ post eposts :=
    (Transcript.absorbPointGadgetWith_relocVerified hr hperm).spec (st, p) post eposts
  have hSq := (Transcript.squeezeFieldGadgetWith_relocVerified hr hperm).spec
  have hr0 : (Transcript.initPatternLin (F := F) (rate := rate) DomainTag.novaNIFSIOPattern
      DomainTag.novaNIFSDomainSep).remaining =
      DomainTag.IOPattern.mkAbsorb 16 (DomainTag.IOPattern.mkSqueeze 1 []) := rfl
  vcgen [hFld, hPt, hSq]
  all_goals
    clear hFld hPt hSq
    split_cmode
  all_goals first
    | trivial
    | (rename_i hsq; exact hsq.1)
    | (try dsimp only [Transcript.absorbFieldSpec, Transcript.absorbPointSpec,
        Transcript.squeezeFieldSpec] at *
       grind (ematch := 35) (gen := 40) [Option.isSome_some, novaNIFSChallengeWith])

/-- Booleanity precondition on the four commitment curve points in a `NovaNIFSInput`. -/
def novaNIFSPointsValid (inp : NovaNIFSInput F) : Prop :=
  IsBool inp.running.commW.isInf ∧
  IsBool inp.running.commE.isInf ∧
  IsBool inp.fresh.commW.isInf ∧
  IsBool inp.commT.isInf

/-- End-to-end specification of `novaNIFSVerifyGadgetWith`: under boolean `isInf` flags on the
four commitment curve points, outputs exact `novaNIFSVerifyWith`. -/
def novaNIFSVerifySpec {rate : Nat} (hr : 0 < rate)
    (nativePerm : Vector F (rate + 1) → Vector F (rate + 1))
    (challBits : Nat) : Spec F H NovaNIFSInput RelaxedR1CSInstance where
  pre inp := novaNIFSPointsValid inp
  post inp out := out = novaNIFSVerifyWith hr nativePerm challBits inp

theorem novaNIFSVerifyGadgetWith_relocVerified {rate : Nat} (hr : 0 < rate)
    (fullBits challBits : Nat) (hle : challBits ≤ fullBits)
    {nativePerm : Vector F (rate + 1) → Vector F (rate + 1)}
    {perm' : Vector (Lin F) (rate + 1) → Circuit F H (Vector (Lin F) (rate + 1))}
    {toBitsStrict' : Lin F → Circuit F H (Vector (Lin F) fullBits)}
    {scalarMul' : ScalarMulInput challBits (Lin F) → Circuit F H (CurvePoint (Lin F))}
    {add' : Both CurvePoint CurvePoint (Lin F) → Circuit F H (CurvePoint (Lin F))}
    (hperm : (Transcript.permSpec (F := F) (H := H) nativePerm).RelocVerified perm')
    (hbits : (toBitsStrictModulusSpec (F := F) (H := H) fullBits).RelocVerified
      (Out := Vec fullBits) toBitsStrict')
    (hsm : (scalarMulBitsSpec (F := F) (H := H) (k := challBits)).RelocVerified scalarMul')
    (hadd : (pointAddSpec (F := F) (H := H)).RelocVerified add') :
    (novaNIFSVerifySpec (F := F) (H := H) hr nativePerm challBits).RelocVerified
      (novaNIFSVerifyGadgetWith hr fullBits challBits hle perm' toBitsStrict' scalarMul' add') := by
  apply cwp_to_relocVerified
  intro inp
  unfold novaNIFSVerifyGadgetWith novaNIFSVerifySpec
  have hCh := (novaNIFSChallengeGadgetWith_relocVerified hr hperm).spec
  have hBitsS := hbits.spec
  have hFold := (novaFoldWith_relocVerified hsm hadd).spec
  sym =>
    vcgen [hCh, hBitsS, hFold]
    · tactic =>
        clear hCh hBitsS hFold; split_cmode
        case sound => trivial
        case complete => exact ⟨trivial, trivial⟩
        case causal.false | causal.true => exact ‹_›
    · tactic =>
        clear hCh hBitsS hFold; split_cmode
        case sound => trivial
        case complete => exact ⟨trivial, trivial⟩
        case causal.false | causal.true => exact ‹_›
    · tactic =>
        clear hCh hBitsS hFold; split_cmode
        case causal.false | causal.true =>
          rename_i hrAll
          exact fromBitsLin_wfBelow fun i hi => by
            simpa [rBits, Vector.getElem_ofFn] using hrAll i (Nat.lt_of_lt_of_le hi hle)
    · tactic =>
        clear hCh hBitsS hFold; split_cmode
        case sound =>
          rename_i hpre _ hBits hMat
          let env : Env F := ‹Env F›
          have hrBitsBool : ∀ i (hi : i < challBits),
              IsBool (rBits.map (Lin.eval env))[i] := fun i hi => by
            simpa [rBits, Vector.getElem_map, Vector.getElem_ofFn] using
              hBits.1 ⟨i, Nat.lt_of_lt_of_le hi hle⟩
          have hrLoEq : rLo.eval env = ((bitsToNat (rBits.map (Lin.eval env)) : Nat) : F) := by
            rw [hMat, fromBitsLin_eval env rBits (fun i => by
              simpa [rBits] using hBits.1 ⟨i.val, Nat.lt_of_lt_of_le i.isLt hle⟩)]
          exact ⟨hpre, hrBitsBool, hrLoEq⟩
        case complete =>
          rename_i hpre _ hBits hMat
          let env : Env F := ‹Env F›
          have hrBitsBool : ∀ i (hi : i < challBits),
              IsBool (rBits.map (Lin.eval env))[i] := fun i hi => by
            simpa [rBits, Vector.getElem_map, Vector.getElem_ofFn] using
              hBits.1 ⟨i, Nat.lt_of_lt_of_le hi hle⟩
          have hrLoEq : rLo.eval env = ((bitsToNat (rBits.map (Lin.eval env)) : Nat) : F) := by
            rw [hMat, fromBitsLin_eval env rBits (fun i => by
              simpa [rBits] using hBits.1 ⟨i.val, Nat.lt_of_lt_of_le i.isLt hle⟩)]
          exact ⟨⟨hpre.1, hrBitsBool, hrLoEq⟩, trivial⟩
        case causal.false | causal.true =>
          rename_i hpre _ hrAll hrLo
          exact ⟨LawfulShape.all_wfBelow_mono (S := RelaxedR1CSInstance) (by omega) hpre.2.1,
            LawfulShape.all_wfBelow_mono (S := R1CSInstance) (by omega) hpre.2.2.1,
            curvePoint_wfBelow_mono hpre.2.2.2 (by omega),
            hrLo, fun i hi => by
              simpa [rBits, Vector.getElem_ofFn] using (hrAll i (Nat.lt_of_lt_of_le hi hle)).mono (by omega)⟩
    · tactic =>
        clear hCh hBitsS hFold; split_cmode
        case sound | complete =>
          rename_i _ hChEq hBits hMat hOut
          let env : Env F := ‹Env F›
          have hrBitsVec : rBits.map (Lin.eval env) =
              Vector.ofFn fun i : Fin challBits =>
                if (PrimeField.toNat (novaNIFSChallengeWith hr nativePerm
                    (evalShape (In := NovaNIFSInput) env inp))).testBit i.val then 1 else 0 := by
            apply Vector.ext; intro i hi
            have hti := hBits.2.2.2 ⟨i, Nat.lt_of_lt_of_le hi hle⟩
            simp only [rBits, Vector.getElem_map, Vector.getElem_ofFn, Fin.getElem_fin,
              evalShape_novaNIFSInput, evalShape_relaxedR1CS, evalShape_r1cs,
              evalShape_curvePoint, FieldModel.primeField_toNat] at hti ⊢
            dsimp only [env]
            rw [hti, hChEq]; rfl
          have hrLoEq : rLo.eval env = ((bitsToNat (rBits.map (Lin.eval env)) : Nat) : F) := by
            rw [hMat, fromBitsLin_eval env rBits (fun i => by
              simpa [rBits] using hBits.1 ⟨i.val, Nat.lt_of_lt_of_le i.isLt hle⟩)]
          dsimp only [env] at hrBitsVec hrLoEq
          simp only [evalShape_novaNIFSInput, evalShape_relaxedR1CS, evalShape_r1cs,
            evalShape_curvePoint] at hrBitsVec
          rw [hOut]
          simp only [novaNIFSVerifyWith, hrLoEq, hrBitsVec]
          rfl
        case causal.false | causal.true => exact ‹_›

theorem novaNIFSVerifyCompact_relocVerified {rate : Nat} (hr : 0 < rate)
    (params : PoseidonParams F (rate + 1))
    (fullBits challBits : Nat) (hle : challBits ≤ fullBits)
    (hmod : FieldModel.modulus F ≤ 2 ^ fullBits) :
    (novaNIFSVerifySpec (F := F) (H := H) hr (poseidonPerm params) challBits).RelocVerified
      (novaNIFSVerifyCompact (F := F) (H := H) hr params fullBits challBits hle) :=
  novaNIFSVerifyGadgetWith_relocVerified hr fullBits challBits hle
    (poseidonPermCompactGadget_relocVerified params)
    (toBitsCanonical_relocVerified fullBits hmod)
    scalarMulBitsGadget_relocVerified
    pointAddGadget_relocVerified

/-- Specification of the checked end-to-end verifier `novaNIFSVerifyCheckedWith`. -/
def novaNIFSVerifyCheckedSpec {rate : Nat} (hr : 0 < rate)
    (nativePerm : Vector F (rate + 1) → Vector F (rate + 1)) (b : F)
    (challBits : Nat) : Spec F H NovaNIFSInput RelaxedR1CSInstance where
  pre inp := onCurve b inp.running.commW ∧ onCurve b inp.running.commE
  advice _ inp := onCurve b inp.fresh.commW ∧ onCurve b inp.commT
  post inp out :=
    (onCurve b inp.fresh.commW ∧ onCurve b inp.commT) ∧
    out = novaNIFSVerifyWith hr nativePerm challBits inp ∧
    onCurve b out.commW ∧ onCurve b out.commE

theorem novaNIFSVerifyCheckedWith_relocVerified {rate : Nat} (hr : 0 < rate) (b : F)
    (fullBits challBits : Nat) (hle : challBits ≤ fullBits)
    {nativePerm : Vector F (rate + 1) → Vector F (rate + 1)}
    {assertOnCurve' : CurvePoint (Lin F) → Circuit F H Unit}
    {perm' : Vector (Lin F) (rate + 1) → Circuit F H (Vector (Lin F) (rate + 1))}
    {toBitsStrict' : Lin F → Circuit F H (Vector (Lin F) fullBits)}
    {scalarMul' : ScalarMulInput challBits (Lin F) → Circuit F H (CurvePoint (Lin F))}
    {add' : Both CurvePoint CurvePoint (Lin F) → Circuit F H (CurvePoint (Lin F))}
    (hoc : (assertOnCurveSpec (F := F) (H := H) b).RelocVerified assertOnCurve')
    (hperm : (Transcript.permSpec (F := F) (H := H) nativePerm).RelocVerified perm')
    (hbits : (toBitsStrictModulusSpec (F := F) (H := H) fullBits).RelocVerified
      (Out := Vec fullBits) toBitsStrict')
    (hsm : (scalarMulBitsSpec (F := F) (H := H) (k := challBits)).RelocVerified scalarMul')
    (hadd : (pointAddSpec (F := F) (H := H)).RelocVerified add') :
    (novaNIFSVerifyCheckedSpec (F := F) (H := H) hr nativePerm b challBits).RelocVerified
      (novaNIFSVerifyCheckedWith hr fullBits challBits hle assertOnCurve'
        perm' toBitsStrict' scalarMul' add') := by
  apply cwp_to_relocVerified
  intro inp
  unfold novaNIFSVerifyCheckedWith novaNIFSVerifyCheckedSpec
  have hocS := hoc.spec
  have hVer := (novaNIFSVerifyGadgetWith_relocVerified hr fullBits challBits hle hperm hbits hsm hadd).spec
  sym =>
    vcgen [hocS, hVer]
    · tactic =>
        clear hocS hVer; split_cmode
        case sound => trivial
        case complete => rename_i hpre; exact ⟨trivial, hpre.2.1, trivial⟩
        case causal.false | causal.true => rename_i hpre; exact hpre.2.2.1.1
    · tactic =>
        clear hocS hVer; split_cmode
        case sound => trivial
        case complete => rename_i hpre _; exact ⟨trivial, hpre.2.2, trivial⟩
        case causal.false | causal.true =>
          rename_i hpre _; exact curvePoint_wfBelow_mono hpre.2.2.2 (by omega)
    · tactic =>
        clear hocS hVer; split_cmode
        case sound => rename_i hpre h1 h2; exact ⟨hpre.1.1, hpre.2.1, h1.1, h2.1⟩
        case complete => rename_i hpre h1 h2; exact ⟨⟨hpre.1.1.1, hpre.1.2.1, h1.1, h2.1⟩, trivial⟩
        case causal.false | causal.true =>
          rename_i hpre _ _; exact LawfulShape.all_wfBelow_mono (S := NovaNIFSInput) (by omega) hpre
    · tactic =>
        clear hocS hVer; split_cmode
        case sound | complete =>
          rename_i hpre h1 h2 hOut
          let env : Env F := ‹Env F›
          have hrun : onCurve b (evalShape (In := CurvePoint) env inp.running.commW) ∧
              onCurve b (evalShape (In := CurvePoint) env inp.running.commE) := by
            first | exact hpre | exact hpre.1
          have hoc' := onCurve_novaNIFSVerifyWith hr nativePerm challBits
            (inp := evalShape (In := NovaNIFSInput) env inp) ⟨hrun.1, hrun.2, h1, h2⟩
          dsimp only [env] at hoc'
          simp only [evalShape_novaNIFSInput, evalShape_relaxedR1CS, evalShape_r1cs,
            evalShape_curvePoint] at hoc'
          rw [← hOut] at hoc'
          exact ⟨⟨h1, h2⟩, hOut, hoc'⟩
        case causal.false | causal.true => exact ‹_›

theorem novaNIFSVerifyCheckedCompact_relocVerified {rate : Nat} (hr : 0 < rate)
    (params : PoseidonParams F (rate + 1)) (b : F)
    (fullBits challBits : Nat) (hle : challBits ≤ fullBits)
    (hmod : FieldModel.modulus F ≤ 2 ^ fullBits) :
    (novaNIFSVerifyCheckedSpec (F := F) (H := H) hr (poseidonPerm params) b challBits).RelocVerified
      (novaNIFSVerifyCheckedCompact (F := F) (H := H) hr params b fullBits challBits hle) :=
  novaNIFSVerifyCheckedWith_relocVerified hr b fullBits challBits hle
    (assertOnCurve_relocVerified b)
    (poseidonPermCompactGadget_relocVerified params)
    (toBitsCanonical_relocVerified fullBits hmod)
    scalarMulBitsGadget_relocVerified
    pointAddGadget_relocVerified

theorem novaNIFSVerifyCheckedCompact_verified {rate : Nat} (hr : 0 < rate)
    (params : PoseidonParams F (rate + 1)) (b : F)
    (fullBits challBits : Nat) (hle : challBits ≤ fullBits)
    (hmod : FieldModel.modulus F ≤ 2 ^ fullBits) :
    (novaNIFSVerifyCheckedSpec (F := F) (H := H) hr (poseidonPerm params) b challBits).Verified
      (novaNIFSVerifyCheckedCompact (F := F) (H := H) hr params b fullBits challBits hle) :=
  (novaNIFSVerifyCheckedCompact_relocVerified hr params b fullBits challBits hle hmod).verified

/-! ## Cycle-Aware Nova Folding Verifier (D17, AUD-1) -/

/-- The completeness-only side condition of `limbsMulAddMod` for one public input
`(x₁ + r · x₂) mod m`. -/
def cycleMulAddAdvice (w : Nat) {k : Nat} (mLimbs : Limbs k F) (x₁ r x₂ : Limbs k F) : Prop :=
  (limbsToNat w r * limbsToNat w x₂) / limbsToNat w mLimbs < (2 ^ w) ^ k ∧
  limbsToNat w x₁ + (limbsToNat w r * limbsToNat w x₂) % limbsToNat w mLimbs <
    2 * limbsToNat w mLimbs

/-- Specification of `cycleFoldXWith`. -/
def cycleFoldXSpec {arity k : Nat} (w : Nat) (mLimbs : Limbs k F) :
    Spec F H (Triple (VecOf (Limbs k) arity) (Limbs k) (VecOf (Limbs k) arity))
      (VecOf (Limbs k) arity) where
  pre inp := (∀ j (hj : j < arity), limbsBounded w inp.1[j]) ∧ limbsBounded w inp.2.1 ∧
    (∀ j (hj : j < arity), limbsBounded w inp.2.2[j])
  advice _ inp := ∀ j (hj : j < arity), cycleMulAddAdvice w mLimbs inp.1[j] inp.2.1 inp.2.2[j]
  post inp out := out = Vector.ofFn fun j : Fin arity =>
    natToLimbs k w ((limbsToNat w inp.1[j] + limbsToNat w inp.2.1 * limbsToNat w inp.2.2[j]) %
      limbsToNat w mLimbs)

theorem cycleFoldXWith_relocVerified {arity k w : Nat} {mLimbs : Limbs k F}
    {mulAddMod' : Triple (Limbs k) (Limbs k) (Limbs k) (Lin F) → Circuit F H (Limbs k (Lin F))}
    (hmul : (limbsMulAddModSpec (F := F) (H := H) w mLimbs).RelocVerified mulAddMod') :
    (cycleFoldXSpec (F := F) (H := H) (arity := arity) w mLimbs).RelocVerified
      (cycleFoldXWith (arity := arity) mulAddMod') := by
  apply cwp_to_relocVerified
  intro inp
  unfold cycleFoldXWith cycleFoldXSpec
  let xs : Vector (Triple (Limbs k) (Limbs k) (Limbs k) (Lin F)) arity :=
    Vector.ofFn fun j : Fin arity => (inp.1[j], (inp.2.1, inp.2.2[j]))
  let Inv : Nat → List (Limbs k (Lin F)) → CMode F H → Nat → Prop := fun idx acc mode n =>
    match mode with
    | .sound env =>
        ((∀ j (hj : j < arity), limbsBounded w (evalShape (In := Limbs k) env inp.1[j])) ∧
          limbsBounded w (evalShape (In := Limbs k) env inp.2.1) ∧
          (∀ j (hj : j < arity), limbsBounded w (evalShape (In := Limbs k) env inp.2.2[j]))) ∧
        acc.length = idx ∧
        ∀ (j : Nat) (hj : j < acc.length) (hja : j < arity),
          evalShape (In := Limbs k) env acc[j] =
            natToLimbs k w ((limbsToNat w (evalShape (In := Limbs k) env inp.1[j]) +
              limbsToNat w (evalShape (In := Limbs k) env inp.2.1) *
              limbsToNat w (evalShape (In := Limbs k) env inp.2.2[j])) % limbsToNat w mLimbs)
    | .complete _ env =>
        (((∀ j (hj : j < arity), limbsBounded w (evalShape (In := Limbs k) env inp.1[j])) ∧
          limbsBounded w (evalShape (In := Limbs k) env inp.2.1) ∧
          (∀ j (hj : j < arity), limbsBounded w (evalShape (In := Limbs k) env inp.2.2[j]))) ∧
         (∀ j (hj : j < arity),
            cycleMulAddAdvice w mLimbs (evalShape (In := Limbs k) env inp.1[j])
              (evalShape (In := Limbs k) env inp.2.1) (evalShape (In := Limbs k) env inp.2.2[j]))) ∧
        acc.length = idx ∧
        ∀ (j : Nat) (hj : j < acc.length) (hja : j < arity),
          evalShape (In := Limbs k) env acc[j] =
            natToLimbs k w ((limbsToNat w (evalShape (In := Limbs k) env inp.1[j]) +
              limbsToNat w (evalShape (In := Limbs k) env inp.2.1) *
              limbsToNat w (evalShape (In := Limbs k) env inp.2.2[j])) % limbsToNat w mLimbs)
    | .causal noPub =>
        AllWires.all (T := Triple (VecOf (Limbs k) arity) (Limbs k) (VecOf (Limbs k) arity))
          (Lin.wfBelow noPub n) inp ∧
        acc.length = idx ∧
        ∀ (j : Nat) (hj : j < acc.length),
          AllWires.all (T := Limbs k) (Lin.wfBelow noPub n) acc[j]
  have hmap := mapVec_spec xs mulAddMod' Inv
    (fun ys mode m =>
      match mode with
      | .sound env | .complete _ env =>
          evalShape (In := VecOf (Limbs k) arity) env ys =
            Vector.ofFn fun j : Fin arity =>
              natToLimbs k w ((limbsToNat w (evalShape (In := Limbs k) env inp.1[j]) +
                limbsToNat w (evalShape (In := Limbs k) env inp.2.1) *
                limbsToNat w (evalShape (In := Limbs k) env inp.2.2[j])) % limbsToNat w mLimbs)
      | .causal noPub => AllWires.all (T := VecOf (Limbs k) arity) (Lin.wfBelow noPub m) ys)
    ()
    (fun i hi acc hlen => by
      have hmS := hmul.spec xs[i] (fun y => Inv (i + 1) (acc ++ [y])) ()
      refine Std.WP.Triple.intro (Std.WP.Triple.entails_wp_of_pre hmS fun mode n hinv => ?_)
      cases mode with
      | sound env =>
          obtain ⟨⟨hb1, hbr, hb2⟩, _, hprev⟩ := hinv
          refine ⟨by simpa [xs, limbsMulAddModSpec] using ⟨hb1 i hi, hbr, hb2 i hi⟩, fun y m _ hy => ?_⟩
          simp only [xs, Vector.getElem_ofFn, limbsMulAddModSpec, evalShape_both] at hy
          refine ⟨⟨hb1, hbr, hb2⟩, by simp [hlen], fun j hj hja => ?_⟩
          by_cases hji : j < acc.length
          · rw [List.getElem_append_left hji]
            exact hprev j hji hja
          · have hjeq : j = acc.length := by simp at hj; omega
            have hji' : j = i := by omega
            subst hji'
            rw [List.getElem_append_right (by omega)]
            simp only [hlen, Nat.sub_self, List.getElem_cons_zero]
            simpa only [evalShape_limbs, xs, Vector.getElem_ofFn, Fin.getElem_fin] using
              (limbs_eq_natToLimbs hy.1).trans (congrArg (natToLimbs k w) hy.2)
      | complete h env =>
          obtain ⟨⟨⟨hb1, hbr, hb2⟩, hadv⟩, _, hprev⟩ := hinv
          refine ⟨⟨by simpa [xs, limbsMulAddModSpec] using ⟨hb1 i hi, hbr, hb2 i hi⟩,
              by simpa [xs, limbsMulAddModSpec, cycleMulAddAdvice] using hadv i hi⟩, fun y m _ hy => ?_⟩
          simp only [xs, Vector.getElem_ofFn, limbsMulAddModSpec, evalShape_both] at hy
          refine ⟨⟨⟨hb1, hbr, hb2⟩, hadv⟩, by simp [hlen], fun j hj hja => ?_⟩
          by_cases hji : j < acc.length
          · rw [List.getElem_append_left hji]
            exact hprev j hji hja
          · have hjeq : j = acc.length := by simp at hj; omega
            have hji' : j = i := by omega
            subst hji'
            rw [List.getElem_append_right (by omega)]
            simp only [hlen, Nat.sub_self, List.getElem_cons_zero]
            simpa only [evalShape_limbs, xs, Vector.getElem_ofFn, Fin.getElem_fin] using
              (limbs_eq_natToLimbs hy.1).trans (congrArg (natToLimbs k w) hy.2)
      | causal noPub =>
          obtain ⟨hinp, _, hprev⟩ := hinv
          refine ⟨by simp only [xs, Vector.getElem_ofFn, allWires_both]; exact ⟨hinp.1 i hi, hinp.2.1, hinp.2.2 i hi⟩,
            fun y m hnm hy => ?_⟩
          refine ⟨LawfulShape.all_wfBelow_mono hnm hinp, by simp [hlen], fun j hj => ?_⟩
          by_cases hji : j < acc.length
          · rw [List.getElem_append_left hji]
            exact limbs_wfBelow_mono' (hprev j hji) hnm
          · have hjeq : j = acc.length := by simp at hj; omega
            rw [List.getElem_append_right (by omega)]
            simpa [hjeq] using hy)
    (fun ys mode m hinv => by
      cases mode with
      | sound env =>
          apply Vector.ext; intro j hj
          have h := hinv.2.2 j (by simpa using hj) hj
          simpa [evalShape_vecOf, Vector.getElem_map, Vector.getElem_ofFn, Vector.getElem_toList] using h
      | complete h env =>
          apply Vector.ext; intro j hj
          have h := hinv.2.2 j (by simpa using hj) hj
          simpa [evalShape_vecOf, Vector.getElem_map, Vector.getElem_ofFn, Vector.getElem_toList] using h
      | causal noPub =>
          intro j hj
          have h := hinv.2.2 j (by simpa using hj)
          simpa [Vector.getElem_toList] using h)
  refine Std.WP.Triple.intro (Std.WP.Triple.entails_wp_of_pre (scope_spec _ _ _ _) fun mode n hpre => ?_)
  have h1 := hmap.le_wp mode n (by
    cases mode with
    | sound env =>
        refine ⟨?_, rfl, fun _ hj _ => absurd hj (Nat.not_lt_zero _)⟩
        simpa [evalShape_both, evalShape_vecOf, Vector.getElem_map] using hpre
    | complete h env =>
        refine ⟨?_, rfl, fun _ hj _ => absurd hj (Nat.not_lt_zero _)⟩
        simpa [evalShape_both, evalShape_vecOf, Vector.getElem_map] using hpre
    | causal noPub =>
        exact ⟨hpre, rfl, fun _ hj => absurd hj (Nat.not_lt_zero _)⟩)
  rw [wp_circuit_eq] at h1 ⊢
  refine cwp_monotone _ (fun ys mode' m hys => ?_) mode n h1
  cases mode' with
  | sound env =>
      simpa [evalShape_both, evalShape_vecOf, Vector.getElem_map] using hys
  | complete h env =>
      simpa [evalShape_both, evalShape_vecOf, Vector.getElem_map] using hys
  | causal noPub => exact hys

theorem cycleFoldXWith_causal {arity k : Nat}
    {mulAddMod' : Triple (Limbs k) (Limbs k) (Limbs k) (Lin F) → Circuit F H (Limbs k (Lin F))}
    (hmul : GadgetCausal (In := Triple (Limbs k) (Limbs k) (Limbs k)) (Out := Limbs k) mulAddMod') :
    GadgetCausal (In := Triple (VecOf (Limbs k) arity) (Limbs k) (VecOf (Limbs k) arity))
      (Out := VecOf (Limbs k) arity)
      (cycleFoldXWith (arity := arity) mulAddMod') := by
  let Sfalse : Spec F H (Triple (VecOf (Limbs k) arity) (Limbs k) (VecOf (Limbs k) arity))
      (VecOf (Limbs k) arity) := { pre _ := False, post _ _ := True }
  have hVmul : (Spec.mk (F := F) (H := H) (In := Triple (Limbs k) (Limbs k) (Limbs k)) (Out := Limbs k)
      (fun _ => False) (fun _ _ => True) (fun _ _ => True)).Verified mulAddMod' :=
    ⟨⟨fun _ _ _ h _ => h.elim, fun _ _ _ _ h _ _ => h.elim⟩, hmul⟩
  have hv : Sfalse.Verified (cycleFoldXWith (arity := arity) mulAddMod') := by
    apply cwp_to_verified
    intro inp
    unfold cycleFoldXWith Sfalse
    let xs : Vector (Limbs k (Lin F) × Limbs k (Lin F) × Limbs k (Lin F)) arity :=
      Vector.ofFn fun i => (inp.1[i], inp.2.1, inp.2.2[i])
    let Inv : Nat → List (Limbs k (Lin F)) → CMode F H → Nat → Prop := fun idx acc mode m =>
      match mode with
      | .sound _ | .complete _ _ => False
      | .causal noPub =>
          noPub = false ∧
          AllWires.all (T := Triple (VecOf (Limbs k) arity) (Limbs k) (VecOf (Limbs k) arity))
            (Lin.auxBelow m) inp ∧
          acc.length = idx ∧
          ∀ j (hj : j < acc.length), AllWires.all (Lin.auxBelow m) acc[j]
    have hmap := mapVec_spec xs mulAddMod' Inv
      (fun ys mode m =>
        match mode with
        | .sound _ | .complete _ _ => True
        | .causal noPub => noPub = false ∧ AllWires.all (T := VecOf (Limbs k) arity) (Lin.auxBelow m) ys)
      ()
      (fun i hi acc hlen => by
        have hmS := hVmul.spec xs[i] (fun y => Inv (i + 1) (acc ++ [y])) ()
        refine Std.WP.Triple.intro (Std.WP.Triple.entails_wp_of_pre hmS fun mode n hinv => ?_)
        cases mode with
        | sound _ | complete _ _ => exact hinv.elim
        | causal noPub =>
            obtain ⟨hnp, hinp, _, hprev⟩ := hinv
            refine ⟨⟨hnp, by simp only [xs, Vector.getElem_ofFn]; exact ⟨hinp.1 i hi, hinp.2.1, hinp.2.2 i hi⟩⟩,
              fun y m hnm hy => ?_⟩
            refine ⟨hnp, LawfulShape.all_mono (fun _ hl => hl.mono hnm) hinp, by simp [hlen], fun j hj => ?_⟩
            by_cases hji : j < acc.length
            · rw [List.getElem_append_left hji]
              exact fun t ht => (hprev j hji t ht).mono hnm
            · have hjeq : j = acc.length := by simp at hj; omega
              rw [List.getElem_append_right (by omega)]
              simpa [hjeq] using hy.2)
      (fun ys mode m hinv => by
        cases mode with
        | sound _ | complete _ _ => exact hinv.elim
        | causal noPub =>
            refine ⟨hinv.1, fun j hj => ?_⟩
            have h := hinv.2.2.2 j (by simpa using hj)
            simpa [Vector.getElem_toList] using h)
    refine Std.WP.Triple.intro (Std.WP.Triple.entails_wp_of_pre (scope_spec _ _ _ _) fun mode n hpre => ?_)
    have h1 := hmap.le_wp mode n (by
      cases mode with
      | sound _ => exact hpre.elim
      | complete _ _ => exact hpre.1.elim
      | causal noPub => exact ⟨hpre.1, hpre.2, rfl, fun _ hj => absurd hj (Nat.not_lt_zero _)⟩)
    rw [wp_circuit_eq] at h1 ⊢
    exact h1
  exact hv.causal

/-! ### `cycleNovaFoldWith` -/

/-- Specification of `cycleNovaFoldWith`. -/
def cycleNovaFoldSpec {arity k chBits : Nat} (w : Nat) (mLimbs : Limbs k F) :
    Spec F H (CycleNovaFoldInput arity k chBits) (CycleRelaxedR1CSInstance arity k) where
  pre inp := cycleNovaFoldPointsValid inp ∧ cycleNovaFoldChallengeValid inp ∧
    limbsBounded w inp.rLimbs ∧
    ∀ j (hj : j < arity), limbsBounded w inp.running.x[j] ∧ limbsBounded w inp.fresh.x[j]
  advice _ inp := ∀ j (hj : j < arity),
    cycleMulAddAdvice w mLimbs inp.running.x[j] inp.rLimbs inp.fresh.x[j]
  post inp out :=
    out = cycleNovaFold w mLimbs inp ∧
    (cycleNovaFoldNoWrap w mLimbs inp →
      FieldModel.toNat out.u = FieldModel.toNat inp.running.u + FieldModel.toNat inp.r ∧
      FieldModel.toNat inp.r < 2 ^ chBits ∧ FieldModel.toNat out.u < limbsToNat w mLimbs)

private def scalarMulSpecPred (P : CurvePoint F → Prop) {k : Nat} :
    Spec F H (ScalarMulInput k) CurvePoint where
  pre inp := P inp.point ∧ ∀ i (hi : i < k), IsBool inp.bits[i]
  post inp out := out = scalarMulBits inp.point inp.bits

private def cycleNovaFoldSpecPred (P : CurvePoint F → Prop) {arity k chBits : Nat}
    (w : Nat) (mLimbs : Limbs k F) :
    Spec F H (CycleNovaFoldInput arity k chBits) (CycleRelaxedR1CSInstance arity k) where
  pre inp := cycleNovaFoldPointsValid inp ∧ P inp.fresh.commW ∧ P inp.commT ∧
    cycleNovaFoldChallengeValid inp ∧
    limbsBounded w inp.rLimbs ∧
    ∀ j (hj : j < arity), limbsBounded w inp.running.x[j] ∧ limbsBounded w inp.fresh.x[j]
  advice _ inp := ∀ j (hj : j < arity),
    cycleMulAddAdvice w mLimbs inp.running.x[j] inp.rLimbs inp.fresh.x[j]
  post inp out :=
    out = cycleNovaFold w mLimbs inp ∧
    (cycleNovaFoldNoWrap w mLimbs inp →
      FieldModel.toNat out.u = FieldModel.toNat inp.running.u + FieldModel.toNat inp.r ∧
      FieldModel.toNat inp.r < 2 ^ chBits ∧ FieldModel.toNat out.u < limbsToNat w mLimbs)

private theorem cycleNovaFoldWith_relocVerified_pred {P : CurvePoint F → Prop}
    {arity k chBits w : Nat} {mLimbs : Limbs k F}
    {scalarMul' : ScalarMulInput chBits (Lin F) → Circuit F H (CurvePoint (Lin F))}
    {add' : Both CurvePoint CurvePoint (Lin F) → Circuit F H (CurvePoint (Lin F))}
    {mulAddMod' : Triple (Limbs k) (Limbs k) (Limbs k) (Lin F) → Circuit F H (Limbs k (Lin F))}
    (hsm : (scalarMulSpecPred (F := F) (H := H) P (k := chBits)).RelocVerified scalarMul')
    (hadd : (pointAddSpec (F := F) (H := H)).RelocVerified add')
    (hmul : (limbsMulAddModSpec (F := F) (H := H) w mLimbs).RelocVerified mulAddMod') :
    (cycleNovaFoldSpecPred (F := F) (H := H) P (arity := arity) (chBits := chBits) w mLimbs).RelocVerified
      (cycleNovaFoldWith (arity := arity) scalarMul' add' mulAddMod') := by
  apply cwp_to_relocVerified
  intro inp
  unfold cycleNovaFoldWith cycleNovaFoldSpecPred
  have hsmS := hsm.spec
  have haddS := hadd.spec
  have hfoldX := (cycleFoldXWith_relocVerified (arity := arity) hmul).spec
  sym =>
    vcgen [hsmS, haddS, hfoldX]
    · tactic =>
        clear hsmS haddS hfoldX; split_cmode
        case sound => rename_i hpre; exact ⟨hpre.2.1, hpre.2.2.2.1.1⟩
        case complete => rename_i hpre; exact ⟨⟨hpre.1.2.1, hpre.1.2.2.2.1.1⟩, trivial⟩
        case causal.false | causal.true => rename_i hpre; exact ⟨hpre.2.1.1, hpre.2.2.2.2.1⟩
    · tactic =>
        clear hsmS haddS hfoldX; split_cmode
        case sound =>
          rename_i hpre hSmW
          have hInf : IsBool (rCommW2.isInf.eval ‹Env F›) := by
            have h := congrArg CurvePoint.isInf hSmW; dsimp only at h
            rw [h]; exact isInf_bool_scalarMulBits hpre.1.2.2.1
          exact ⟨hpre.1.1, hInf⟩
        case complete =>
          rename_i hpre hSmW
          have hInf : IsBool (rCommW2.isInf.eval ‹Env F›) := by
            have h := congrArg CurvePoint.isInf hSmW; dsimp only at h
            rw [h]; exact isInf_bool_scalarMulBits hpre.1.1.2.2.1
          exact ⟨⟨hpre.1.1.1, hInf⟩, trivial⟩
        case causal.false | causal.true =>
          rename_i hpre hrW2; exact ⟨curvePoint_wfBelow_mono hpre.1.1 (by omega), hrW2⟩
    · tactic =>
        clear hsmS haddS hfoldX; split_cmode
        case sound => rename_i hpre _ _; exact ⟨hpre.2.2.1, hpre.2.2.2.1.1⟩
        case complete => rename_i hpre _ _; exact ⟨⟨hpre.1.2.2.1, hpre.1.2.2.2.1.1⟩, trivial⟩
        case causal.false | causal.true =>
          rename_i hpre _ _
          exact ⟨curvePoint_wfBelow_mono hpre.2.2.1 (by omega),
            fun i hi => (hpre.2.2.2.2.1 i hi).mono (by omega)⟩
    · tactic =>
        clear hsmS haddS hfoldX; split_cmode
        case sound =>
          rename_i hpre _ _ hSmE
          have hInf : IsBool (rCommT.isInf.eval ‹Env F›) := by
            have h := congrArg CurvePoint.isInf hSmE; dsimp only at h
            rw [h]; exact isInf_bool_scalarMulBits hpre.1.2.2.2
          exact ⟨hpre.1.2.1, hInf⟩
        case complete =>
          rename_i hpre _ _ hSmE
          have hInf : IsBool (rCommT.isInf.eval ‹Env F›) := by
            have h := congrArg CurvePoint.isInf hSmE; dsimp only at h
            rw [h]; exact isInf_bool_scalarMulBits hpre.1.1.2.2.2
          exact ⟨⟨hpre.1.1.2.1, hInf⟩, trivial⟩
        case causal.false | causal.true =>
          rename_i hpre _ _ hrT; exact ⟨curvePoint_wfBelow_mono hpre.1.2.1 (by omega), hrT⟩
    · tactic =>
        clear hsmS haddS hfoldX; split_cmode
        case sound =>
          rename_i hpre _ _ _ _
          simp only [cycleFoldXSpec, Vector.getElem_map]
          exact ⟨fun j hj => by simpa [Vector.getElem_map] using (hpre.2.2.2.2.2 j hj).1,
            hpre.2.2.2.2.1,
            fun j hj => by simpa [Vector.getElem_map] using (hpre.2.2.2.2.2 j hj).2⟩
        case complete =>
          rename_i hpre _ _ _ _
          simp only [cycleFoldXSpec, Vector.getElem_map]
          exact ⟨⟨fun j hj => by simpa [Vector.getElem_map] using (hpre.1.2.2.2.2.2 j hj).1,
            hpre.1.2.2.2.2.1,
            fun j hj => by simpa [Vector.getElem_map] using (hpre.1.2.2.2.2.2 j hj).2⟩,
            fun j hj => by simpa [Vector.getElem_map] using hpre.2 j hj⟩
        case causal.false | causal.true =>
          rename_i hpre _ _ _ _
          exact ⟨fun j hj => limbs_wfBelow_mono' (hpre.1.2.2.2 j hj) (by omega),
            limbs_wfBelow_mono' hpre.2.2.2.2.2 (by omega),
            fun j hj => limbs_wfBelow_mono' (hpre.2.1.2 j hj) (by omega)⟩
    · tactic =>
        clear hsmS haddS hfoldX; split_cmode
        case sound | complete =>
          rename_i hpre hSmW hAddW hSmE hAddE hX
          let env : Env F := ‹Env F›
          have hchal : cycleNovaFoldChallengeValid (evalShape (In := CycleNovaFoldInput arity k chBits) env inp) := by
            first | exact hpre.2.2.2.1 | exact hpre.1.2.2.2.1
          have hEq : evalShape (In := CycleRelaxedR1CSInstance arity k) env
              ⟨commW', commE', inp.running.u + inp.r, xs'⟩ =
              cycleNovaFold w mLimbs (evalShape (In := CycleNovaFoldInput arity k chBits) env inp) := by
            apply CycleRelaxedR1CSInstance.ext
            · exact hAddW.trans (by rw [hSmW]; rfl)
            · exact hAddE.trans (by rw [hSmE]; rfl)
            · simp [cycleNovaFold]
            · refine hX.trans ?_
              apply Vector.ext; intro i hi
              dsimp only [env]
              simp only [cycleNovaFold, evalShape_cycleNovaFoldInput, evalShape_cycleRelaxedR1CS,
                evalShape_cycleR1CS, evalShape_limbs, Vector.getElem_map, Vector.getElem_ofFn,
                Fin.getElem_fin]
          refine ⟨hEq, fun hnw => ?_⟩
          have hnw' : cycleNovaFoldNoWrap w mLimbs
              (evalShape (In := CycleNovaFoldInput arity k chBits) env inp) := by
            simpa only [cycleNovaFoldNoWrap, env, evalShape_cycleNovaFoldInput,
              evalShape_cycleRelaxedR1CS] using hnw
          have hu := cycleNovaFold_u_noWrap w mLimbs hchal hnw'
          simpa only [cycleNovaFold, env, evalShape_cycleNovaFoldInput, evalShape_cycleRelaxedR1CS,
            Lin.eval_add] using hu
        case causal.false | causal.true =>
          rename_i hpre _ hcommW' _ hcommE' hxs'
          exact ⟨curvePoint_wfBelow_mono hcommW' (by omega),
            curvePoint_wfBelow_mono hcommE' (by omega),
            by rw [Lin.wfBelow_add]; exact ⟨hpre.1.2.2.1.mono (by omega), hpre.2.2.2.1.mono (by omega)⟩,
            hxs'⟩

theorem cycleNovaFoldWith_relocVerified {arity k chBits w : Nat} {mLimbs : Limbs k F}
    {scalarMul' : ScalarMulInput chBits (Lin F) → Circuit F H (CurvePoint (Lin F))}
    {add' : Both CurvePoint CurvePoint (Lin F) → Circuit F H (CurvePoint (Lin F))}
    {mulAddMod' : Triple (Limbs k) (Limbs k) (Limbs k) (Lin F) → Circuit F H (Limbs k (Lin F))}
    (hsm : (scalarMulBitsSpec (F := F) (H := H) (k := chBits)).RelocVerified scalarMul')
    (hadd : (pointAddSpec (F := F) (H := H)).RelocVerified add')
    (hmul : (limbsMulAddModSpec (F := F) (H := H) w mLimbs).RelocVerified mulAddMod') :
    (cycleNovaFoldSpec (F := F) (H := H) (arity := arity) (chBits := chBits) w mLimbs).RelocVerified
      (cycleNovaFoldWith (arity := arity) scalarMul' add' mulAddMod') := by
  have hpred := cycleNovaFoldWith_relocVerified_pred (P := fun p => IsBool p.isInf)
    (arity := arity) (w := w) (mLimbs := mLimbs) hsm hadd hmul
  exact ⟨⟨⟨fun n env inp hpre hc => hpred.sound n env inp ⟨hpre.1, hpre.1.2.2.1, hpre.1.2.2.2, hpre.2⟩ hc,
    fun n h env inp hpre hadv hh => hpred.complete n h env inp ⟨hpre.1, hpre.1.2.2.1, hpre.1.2.2.2, hpre.2⟩ hadv hh⟩,
    hpred.causal⟩, hpred.noPub_ops, hpred.auxOnlyCausal, hpred.out_wfBelow⟩

theorem cycleNovaFoldWith_causal {arity k chBits : Nat}
    {scalarMul' : ScalarMulInput chBits (Lin F) → Circuit F H (CurvePoint (Lin F))}
    {add' : Both CurvePoint CurvePoint (Lin F) → Circuit F H (CurvePoint (Lin F))}
    {mulAddMod' : Triple (Limbs k) (Limbs k) (Limbs k) (Lin F) → Circuit F H (Limbs k (Lin F))}
    (hsm : GadgetCausal (In := ScalarMulInput chBits) (Out := CurvePoint) scalarMul')
    (hadd : GadgetCausal (In := Both CurvePoint CurvePoint) (Out := CurvePoint) add')
    (hmul : GadgetCausal (In := Triple (Limbs k) (Limbs k) (Limbs k)) (Out := Limbs k) mulAddMod') :
    GadgetCausal (In := CycleNovaFoldInput arity k chBits)
      (Out := CycleRelaxedR1CSInstance arity k)
      (cycleNovaFoldWith scalarMul' add' mulAddMod') := by
  let Sfalse : Spec F H (CycleNovaFoldInput arity k chBits) (CycleRelaxedR1CSInstance arity k) :=
    { pre _ := False, post _ _ := True }
  have hVsm : (Spec.mk (F := F) (H := H) (In := ScalarMulInput chBits) (Out := CurvePoint)
      (fun _ => False) (fun _ _ => True) (fun _ _ => True)).Verified scalarMul' :=
    ⟨⟨fun _ _ _ h _ => h.elim, fun _ _ _ _ h _ _ => h.elim⟩, hsm⟩
  have hVadd : (Spec.mk (F := F) (H := H) (In := Both CurvePoint CurvePoint) (Out := CurvePoint)
      (fun _ => False) (fun _ _ => True) (fun _ _ => True)).Verified add' :=
    ⟨⟨fun _ _ _ h _ => h.elim, fun _ _ _ _ h _ _ => h.elim⟩, hadd⟩
  have hVfx : (Spec.mk (F := F) (H := H)
      (In := Triple (VecOf (Limbs k) arity) (Limbs k) (VecOf (Limbs k) arity))
      (Out := VecOf (Limbs k) arity)
      (fun _ => False) (fun _ _ => True) (fun _ _ => True)).Verified
      (cycleFoldXWith (arity := arity) mulAddMod') :=
    ⟨⟨fun _ _ _ h _ => h.elim, fun _ _ _ _ h _ _ => h.elim⟩, cycleFoldXWith_causal hmul⟩
  have hv : Sfalse.Verified (cycleNovaFoldWith scalarMul' add' mulAddMod') := by
    apply cwp_to_verified
    intro inp
    unfold cycleNovaFoldWith Sfalse
    have hsmS := hVsm.spec
    have haddS := hVadd.spec
    have hfxS := hVfx.spec
    sym =>
      vcgen [hsmS, haddS, hfxS]
      · tactic =>
          clear hsmS haddS hfxS hVsm hVadd hVfx; split_cmode
          case complete | causal.true => grind
          case causal.false => rename_i hpre; exact ⟨rfl, hpre.2.2.1.1, hpre.2.2.2.2.2.1⟩
      · tactic =>
          clear hsmS haddS hfxS hVsm hVadd hVfx; split_cmode
          case complete | causal.true => grind
          case causal.false =>
            rename_i hpre hrW2
            exact ⟨rfl, ⟨(hpre.2.1.1.1.mono (by omega)), (hpre.2.1.1.2.1.mono (by omega)),
              (hpre.2.1.1.2.2.mono (by omega))⟩, hrW2.2⟩
      · tactic =>
          clear hsmS haddS hfxS hVsm hVadd hVfx; split_cmode
          case complete | causal.true => grind
          case causal.false =>
            rename_i hpre _ _
            exact ⟨rfl, ⟨hpre.2.2.2.1.1.mono (by omega), hpre.2.2.2.1.2.1.mono (by omega),
              hpre.2.2.2.1.2.2.mono (by omega)⟩, fun i hi => (hpre.2.2.2.2.2.1 i hi).mono (by omega)⟩
      · tactic =>
          clear hsmS haddS hfxS hVsm hVadd hVfx; split_cmode
          case complete | causal.true => grind
          case causal.false =>
            rename_i hpre _ _ hrT
            exact ⟨rfl, ⟨hpre.2.1.2.1.1.mono (by omega), hpre.2.1.2.1.2.1.mono (by omega),
              hpre.2.1.2.1.2.2.mono (by omega)⟩, hrT.2⟩
      · tactic =>
          clear hsmS haddS hfxS hVsm hVadd hVfx; split_cmode
          case complete | causal.true => grind
          case causal.false =>
            rename_i hpre _ _ _ _
            exact ⟨rfl, fun j hj t ht => (hpre.2.1.2.2.2 j hj t ht).mono (by omega),
              fun t ht => (hpre.2.2.2.2.2.2 t ht).mono (by omega),
              fun j hj t ht => (hpre.2.2.1.2 j hj t ht).mono (by omega)⟩
      · tactic =>
          clear hsmS haddS hfxS hVsm hVadd hVfx; split_cmode
          case causal.true => grind
          case causal.false =>
            rename_i hpre _ hcommW' _ hcommE' hxs'
            exact ⟨rfl,
              ⟨hcommW'.2.1.mono (by omega), hcommW'.2.2.1.mono (by omega), hcommW'.2.2.2.mono (by omega)⟩,
              ⟨hcommE'.2.1.mono (by omega), hcommE'.2.2.1.mono (by omega), hcommE'.2.2.2.mono (by omega)⟩,
              ⟨hpre.2.1.2.2.1.mono (by omega), hpre.2.2.2.2.1.mono (by omega)⟩, hxs'.2⟩
  exact hv.causal

/-! ### `cycleNovaNIFSChallengeGadgetWith` -/

/-- Specification of `cycleNovaNIFSChallengeGadgetWith`. -/
def cycleNovaNIFSChallengeSpec {arity k rate : Nat} (hr : 0 < rate)
    (nativePerm : Vector F (rate + 1) → Vector F (rate + 1)) :
    Spec F H (CycleNovaNIFSInput arity k) Single where
  pre _ := True
  post inp out := out = cycleNovaNIFSChallengeWith hr nativePerm inp

theorem cycleNovaNIFSChallengeGadgetWith_relocVerified {arity k rate : Nat} (hr : 0 < rate)
    {nativePerm : Vector F (rate + 1) → Vector F (rate + 1)}
    {perm' : Vector (Lin F) (rate + 1) → Circuit F H (Vector (Lin F) (rate + 1))}
    (hperm : (Transcript.permSpec (F := F) (H := H) nativePerm).RelocVerified perm') :
    (cycleNovaNIFSChallengeSpec (F := F) (H := H) (arity := arity) (k := k) hr nativePerm).RelocVerified
      (cycleNovaNIFSChallengeGadgetWith (arity := arity) (k := k) hr perm') := by
  apply cwp_to_relocVerified
  intro inp
  unfold cycleNovaNIFSChallengeGadgetWith cycleNovaNIFSChallengeSpec
  have hFld (st : TranscriptState rate (Lin F)) (x : Lin F)
      (post : TranscriptState rate (Lin F) → CMode F H → Nat → Prop) (eposts : Std.WP.EStackEnd) :
      Std.WP.Triple (Transcript.absorbFieldGadgetWith hr perm' st x) _ post eposts :=
    (Transcript.absorbFieldGadgetWith_relocVerified hr hperm).spec (st, x) post eposts
  have hPt (st : TranscriptState rate (Lin F)) (p : CurvePoint (Lin F))
      (post : TranscriptState rate (Lin F) → CMode F H → Nat → Prop) (eposts : Std.WP.EStackEnd) :
      Std.WP.Triple (Transcript.absorbPointGadgetWith hr perm' st p) _ post eposts :=
    (Transcript.absorbPointGadgetWith_relocVerified hr hperm).spec (st, p) post eposts
  have hFlds (st : TranscriptState rate (Lin F)) (xs : List (Lin F))
      (post : TranscriptState rate (Lin F) → CMode F H → Nat → Prop) (eposts : Std.WP.EStackEnd) :
      Std.WP.Triple (Transcript.absorbFieldsGadgetWith hr perm' st xs) _ post eposts :=
    (Transcript.absorbFieldsGadgetWith_relocVerified hr hperm).spec (st, xs) post eposts
  have hSq := (Transcript.squeezeFieldGadgetWith_relocVerified hr hperm).spec
  have hlenR : (limbsVecFlat inp.running.x).length = arity * k := by simp [limbsVecFlat]
  have hlenF : (limbsVecFlat inp.fresh.x).length = arity * k := by simp [limbsVecFlat]
  have hr0 : (Transcript.initPatternLin (F := F) (rate := rate)
      (DomainTag.novaCycleNIFSIOPattern (14 + 2 * arity * k)) DomainTag.novaCycleNIFSDomainSep).remaining =
      DomainTag.IOPattern.mkAbsorb (14 + 2 * arity * k) (DomainTag.IOPattern.mkSqueeze 1 []) := by
    change DomainTag.IOPattern.normalize [.absorb (14 + 2 * arity * k), .squeeze 1] =
      DomainTag.IOPattern.mkAbsorb (14 + 2 * arity * k) [.squeeze 1]
    rw [DomainTag.IOPattern.normalize_absorb_squeeze (by omega) (by omega)]
    simp [DomainTag.IOPattern.mkAbsorb]
  vcgen [hFld, hPt, hFlds, hSq]
  all_goals
    clear hFld hPt hFlds hSq
    split_cmode
  all_goals first
    | trivial
    | (rename_i hsq; exact hsq.1)
    | (try dsimp only [Transcript.absorbFieldSpec, Transcript.absorbPointSpec,
        Transcript.absorbFieldsSpec, Transcript.squeezeFieldSpec] at *
       grind (ematch := 40) (gen := 45) [Option.isSome_some, cycleNovaNIFSChallengeWith,
         List.length_map, mem_limbsVecFlat_exists])

/-! ### `cycleNovaNIFSVerifyGadgetWith` & `cycleNovaNIFSVerifyCompact` -/

/-- Booleanity precondition on the four commitment curve points in a `CycleNovaNIFSInput`. -/
def cycleNovaNIFSPointsValid {arity k : Nat} (inp : CycleNovaNIFSInput arity k F) : Prop :=
  IsBool inp.running.commW.isInf ∧
  IsBool inp.running.commE.isInf ∧
  IsBool inp.fresh.commW.isInf ∧
  IsBool inp.commT.isInf

/-- End-to-end specification of `cycleNovaNIFSVerifyGadgetWith` (unchecked). -/
def cycleNovaNIFSVerifySpec {arity k rate : Nat} (hr : 0 < rate)
    (nativePerm : Vector F (rate + 1) → Vector F (rate + 1)) (w : Nat) (mLimbs : Limbs k F)
    (challBits : Nat) :
    Spec F H (CycleNovaNIFSInput arity k) (CycleRelaxedR1CSInstance arity k) where
  pre inp := cycleNovaNIFSPointsValid inp ∧
    ∀ j (hj : j < arity), limbsBounded w inp.running.x[j] ∧ limbsBounded w inp.fresh.x[j]
  advice _ inp := ∀ j (hj : j < arity), limbsToNat w inp.running.x[j] < limbsToNat w mLimbs
  post inp out :=
    out = cycleNovaNIFSVerifyWith hr nativePerm w mLimbs challBits inp ∧
    (∀ j (hj : j < arity),
      limbsBounded w out.x[j] ∧ limbsToNat w out.x[j] < limbsToNat w mLimbs) ∧
    (FieldModel.toNat inp.running.u + 2 ^ challBits < FieldModel.modulus F ∧
      FieldModel.toNat inp.running.u + 2 ^ challBits < limbsToNat w mLimbs →
        FieldModel.toNat out.u =
          FieldModel.toNat inp.running.u +
            FieldModel.toNat (cycleNovaNIFSChallengeWith hr nativePerm inp) % 2 ^ challBits ∧
        FieldModel.toNat out.u < limbsToNat w mLimbs)

private def cycleNovaNIFSVerifySpecPred (P : CurvePoint F → Prop) {arity k rate : Nat} (hr : 0 < rate)
    (nativePerm : Vector F (rate + 1) → Vector F (rate + 1))
    (w : Nat) (mLimbs : Limbs k F) (challBits : Nat) :
    Spec F H (CycleNovaNIFSInput arity k) (CycleRelaxedR1CSInstance arity k) where
  pre inp := cycleNovaNIFSPointsValid inp ∧ P inp.fresh.commW ∧ P inp.commT ∧
    ∀ j (hj : j < arity), limbsBounded w inp.running.x[j] ∧ limbsBounded w inp.fresh.x[j]
  advice _ inp := ∀ j (hj : j < arity), limbsToNat w inp.running.x[j] < limbsToNat w mLimbs
  post inp out :=
    out = cycleNovaNIFSVerifyWith hr nativePerm w mLimbs challBits inp ∧
    (∀ j (hj : j < arity), limbsBounded w out.x[j] ∧ limbsToNat w out.x[j] < limbsToNat w mLimbs) ∧
    ((FieldModel.toNat inp.running.u + 2 ^ challBits < FieldModel.modulus F ∧
      FieldModel.toNat inp.running.u + 2 ^ challBits < limbsToNat w mLimbs) →
      FieldModel.toNat out.u =
        FieldModel.toNat inp.running.u +
          FieldModel.toNat (cycleNovaNIFSChallengeWith hr nativePerm inp) % 2 ^ challBits ∧
      FieldModel.toNat out.u < limbsToNat w mLimbs)

private theorem cycleNovaNIFSVerifyGadgetWith_relocVerified_pred {P : CurvePoint F → Prop}
    {arity k rate : Nat} (hr : 0 < rate)
    (w : Nat) (mLimbs : Limbs k F) (fullBits challBits : Nat) (hle : challBits ≤ fullBits)
    (hw : 2 ^ w ≤ FieldModel.modulus F) (hmBd : limbsBounded w mLimbs)
    (hch : challBits ≤ k * w) (hchm : 2 ^ challBits ≤ limbsToNat w mLimbs)
    {nativePerm : Vector F (rate + 1) → Vector F (rate + 1)}
    {perm' : Vector (Lin F) (rate + 1) → Circuit F H (Vector (Lin F) (rate + 1))}
    {toBitsStrict' : Lin F → Circuit F H (Vector (Lin F) fullBits)}
    {limbsOfBits' : Vector (Lin F) (k * w) → Circuit F H (Limbs k (Lin F))}
    {scalarMul' : ScalarMulInput challBits (Lin F) → Circuit F H (CurvePoint (Lin F))}
    {add' : Both CurvePoint CurvePoint (Lin F) → Circuit F H (CurvePoint (Lin F))}
    {mulAddMod' : Triple (Limbs k) (Limbs k) (Limbs k) (Lin F) → Circuit F H (Limbs k (Lin F))}
    (hperm : (Transcript.permSpec (F := F) (H := H) nativePerm).RelocVerified perm')
    (hbits : (toBitsStrictModulusSpec (F := F) (H := H) fullBits).RelocVerified
      (Out := Vec fullBits) toBitsStrict')
    (hlimbs : (limbsOfBitsSpec (F := F) (H := H) k w).RelocVerified limbsOfBits')
    (hsm : (scalarMulSpecPred (F := F) (H := H) P (k := challBits)).RelocVerified scalarMul')
    (hadd : (pointAddSpec (F := F) (H := H)).RelocVerified add')
    (hmul : (limbsMulAddModSpec (F := F) (H := H) w mLimbs).RelocVerified mulAddMod') :
    (cycleNovaNIFSVerifySpecPred (F := F) (H := H) P (arity := arity) hr nativePerm w mLimbs
        challBits).RelocVerified
      (cycleNovaNIFSVerifyGadgetWith (arity := arity) hr w mLimbs fullBits challBits hle
        perm' toBitsStrict' limbsOfBits' scalarMul' add' mulAddMod') := by
  apply cwp_to_relocVerified
  intro inp
  unfold cycleNovaNIFSVerifyGadgetWith cycleNovaNIFSVerifySpecPred
  have hmPos : 0 < limbsToNat w mLimbs := Nat.lt_of_lt_of_le (Nat.two_pow_pos _) hchm
  have hguard : (challBits ≤ k * w && 2 ^ challBits ≤ limbsToNat w mLimbs &&
      2 ^ w ≤ PrimeField.modulus F && limbsBoundedBool w mLimbs) = true := by
    simp [hch, hchm, hw, limbsBoundedBool_eq_true.mpr hmBd]
  have hCh := (cycleNovaNIFSChallengeGadgetWith_relocVerified (arity := arity) (k := k) hr hperm).spec
  have hBitsS := hbits.spec
  have hLimbsS := hlimbs.spec
  have hFold := (cycleNovaFoldWith_relocVerified_pred (P := P) (arity := arity) hsm hadd hmul).spec
  sym =>
    vcgen [hCh, hBitsS, hLimbsS, hFold]
    · tactic => clear hCh hBitsS hLimbsS hFold; split_cmode; exact hguard
    · tactic =>
        clear hCh hBitsS hLimbsS hFold; split_cmode
        case sound => trivial
        case complete => exact ⟨trivial, trivial⟩
        case causal.false | causal.true =>
          rename_i hpre _
          exact LawfulShape.all_wfBelow_mono (S := CycleNovaNIFSInput arity k) (by omega) hpre
    · tactic =>
        clear hCh hBitsS hLimbsS hFold; split_cmode
        case sound => trivial
        case complete => exact ⟨trivial, trivial⟩
        case causal.false | causal.true => exact ‹_›
    · tactic =>
        clear hCh hBitsS hLimbsS hFold; split_cmode
        case causal.false | causal.true =>
          rename_i hrAll
          exact fromBitsLin_wfBelow fun i hi => by
            simpa [rBits, Vector.getElem_ofFn] using hrAll i (Nat.lt_of_lt_of_le hi hle)
    · tactic =>
        clear hCh hBitsS hLimbsS hFold; split_cmode
        case sound | complete =>
          rename_i _ _ _ hBits _
          let env : Env F := ‹Env F›
          have hpadBool : ∀ i : Fin (k * w), IsBool ((evalShape (In := Vec (k * w)) env padded)[i]) := by
            intro i
            simp only [evalShape_vec, padded, rBits, Vector.getElem_map, Fin.getElem_fin,
              Vector.getElem_ofFn]
            by_cases hi : i.val < challBits
            · simp only [hi, ↓reduceDIte]
              simpa [IsBool, Vector.getElem_map] using hBits.1 ⟨i.val, Nat.lt_of_lt_of_le hi hle⟩
            · simp only [hi, ↓reduceDIte]
              exact Or.inl (Lin.eval_zero env)
          first | exact hpadBool | exact ⟨hpadBool, trivial⟩
        case causal.false | causal.true =>
          rename_i _ _ hrAll _
          intro i hi
          simp only [padded, rBits, Vector.getElem_ofFn]
          split_ifs with hlt
          · exact (hrAll i (Nat.lt_of_lt_of_le hlt hle)).mono (by omega)
          · exact (Lin.wfBelow_zero _ _).mpr trivial
    · tactic =>
        clear hCh hBitsS hLimbsS hFold; split_cmode
        case sound | complete =>
          rename_i hpre _ hChEq hBits hMat hLimbs
          let env : Env F := ‹Env F›
          have hpre1 : cycleNovaNIFSPointsValid (evalShape (In := CycleNovaNIFSInput arity k) env inp) ∧
              P (evalShape (In := CurvePoint) env inp.fresh.commW) ∧
              P (evalShape (In := CurvePoint) env inp.commT) ∧
              ∀ j (hj : j < arity),
                limbsBounded w (evalShape (In := Limbs k) env inp.running.x[j]) ∧
                limbsBounded w (evalShape (In := Limbs k) env inp.fresh.x[j]) := by
            first
            | (refine ⟨hpre.1, hpre.2.1, hpre.2.2.1, fun j hj => ?_⟩
               simpa [Vector.getElem_map] using hpre.2.2.2 j hj)
            | (refine ⟨hpre.1.1, hpre.1.2.1, hpre.1.2.2.1, fun j hj => ?_⟩
               simpa [Vector.getElem_map] using hpre.1.2.2.2 j hj)
          have hrBitsBool : ∀ i (hi : i < challBits), IsBool (rBits.map (Lin.eval env))[i] := fun i hi => by
            simpa [rBits, Vector.getElem_map, Vector.getElem_ofFn] using
              hBits.1 ⟨i, Nat.lt_of_lt_of_le hi hle⟩
          have hrLoEq : rLo.eval env = ((bitsToNat (rBits.map (Lin.eval env)) : Nat) : F) := by
            rw [hMat, fromBitsLin_eval env rBits (fun i => by
              simpa [rBits] using hBits.1 ⟨i.val, Nat.lt_of_lt_of_le i.isLt hle⟩)]
          have hFoldPre : (cycleNovaFoldSpecPred (H := H) P w mLimbs).pre
              (evalShape (In := CycleNovaFoldInput arity k challBits) env
                ⟨inp.running, inp.fresh, inp.commT, rLo, rBits, rLimbs⟩) := by
            refine ⟨hpre1.1, hpre1.2.1, hpre1.2.2.1, ⟨hrBitsBool, hrLoEq⟩, hLimbs.1, fun j hj => ?_⟩
            simpa [evalShape_cycleNovaFoldInput, evalShape_cycleRelaxedR1CS, evalShape_cycleR1CS,
              Vector.getElem_map] using hpre1.2.2.2 j hj
          first
          | exact hFoldPre
          | (refine ⟨hFoldPre, fun j hj => ?_⟩
             have hrBitsTest : ∀ i (hi : i < challBits), (rBits.map (Lin.eval env))[i] =
                 if (PrimeField.toNat (cycleNovaNIFSChallengeWith hr nativePerm
                   (evalShape (In := CycleNovaNIFSInput arity k) env inp))).testBit i then 1 else 0 := by
               intro i hi
               have hti := hBits.2.2.2 ⟨i, Nat.lt_of_lt_of_le hi hle⟩
               simp only [rBits, Vector.getElem_map, Vector.getElem_ofFn, Fin.getElem_fin] at hti ⊢
               dsimp only [env]
               rw [hti, hChEq, FieldModel.primeField_toNat]; rfl
             have hpadMap : padded.map (Lin.eval env) =
                 Vector.ofFn fun i : Fin (k * w) =>
                   if h : i.val < challBits then (rBits.map (Lin.eval env))[i.val] else 0 := by
               apply Vector.ext; intro i hi
               by_cases hlt : i < challBits <;> simp [padded, hlt]
             have hnatPad : bitsToNat (padded.map (Lin.eval env)) =
                 PrimeField.toNat (cycleNovaNIFSChallengeWith hr nativePerm
                   (evalShape (In := CycleNovaNIFSInput arity k) env inp)) % 2 ^ challBits := by
               rw [hpadMap, bitsToNat_zeroPad hch (rBits.map (Lin.eval env))]
               exact bitsPrefixNat_of_testBit _ (rBits.map (Lin.eval env)) hrBitsTest challBits (Nat.le_refl _)
             have hrlt : limbsToNat w (evalShape (In := Limbs k) env rLimbs) < limbsToNat w mLimbs := by
               have hval := hLimbs.2.1
               dsimp only [env] at hnatPad ⊢
               simp only [evalShape_limbs] at hval ⊢
               rw [hval, hnatPad]
               exact Nat.lt_of_lt_of_le (Nat.mod_lt _ (Nat.two_pow_pos _)) hchm
             have hadvj : limbsToNat w (evalShape (In := Limbs k) env inp.running.x[j]) < limbsToNat w mLimbs := by
               simpa [Vector.getElem_map] using hpre.2 j hj
             have hadvM := limbsMulAddMod_advice_of_lt (H := H) ‹H› hmPos hadvj hrlt (hpre1.2.2.2 j hj).2
             simpa [evalShape_cycleNovaFoldInput, evalShape_cycleRelaxedR1CS, evalShape_cycleR1CS,
               Vector.getElem_map, cycleMulAddAdvice, limbsMulAddModSpec, evalShape_limbs] using hadvM)
        case causal.false | causal.true =>
          rename_i hpre _ _ hrAll hrLo hrLimbs
          exact ⟨LawfulShape.all_wfBelow_mono (S := CycleRelaxedR1CSInstance arity k) (by omega) hpre.2.1,
            LawfulShape.all_wfBelow_mono (S := CycleR1CSInstance arity k) (by omega) hpre.2.2.1,
            curvePoint_wfBelow_mono hpre.2.2.2 (by omega),
            hrLo.mono (by omega),
            fun i hi => by simpa [rBits, Vector.getElem_ofFn] using (hrAll i (Nat.lt_of_lt_of_le hi hle)).mono (by omega),
            hrLimbs⟩
    · tactic =>
        clear hCh hBitsS hLimbsS hFold; split_cmode
        case sound | complete =>
          rename_i _ _ hChEq hBits hMat hLimbs hOut
          let env : Env F := ‹Env F›
          have hrBitsTest : ∀ i (hi : i < challBits), (rBits.map (Lin.eval env))[i] =
              if (PrimeField.toNat (cycleNovaNIFSChallengeWith hr nativePerm
                (evalShape (In := CycleNovaNIFSInput arity k) env inp))).testBit i then 1 else 0 := by
            intro i hi
            have hti := hBits.2.2.2 ⟨i, Nat.lt_of_lt_of_le hi hle⟩
            simp only [rBits, Vector.getElem_map, Vector.getElem_ofFn, Fin.getElem_fin] at hti ⊢
            dsimp only [env]
            rw [hti, hChEq, FieldModel.primeField_toNat]; rfl
          have hrBitsVec : rBits.map (Lin.eval env) =
              Vector.ofFn fun i : Fin challBits =>
                if (PrimeField.toNat (cycleNovaNIFSChallengeWith hr nativePerm
                  (evalShape (In := CycleNovaNIFSInput arity k) env inp))).testBit i.val then 1 else 0 := by
            apply Vector.ext; intro i hi; rw [hrBitsTest i hi]; simp
          have hrLoEq : rLo.eval env = ((bitsToNat (rBits.map (Lin.eval env)) : Nat) : F) := by
            rw [hMat, fromBitsLin_eval env rBits (fun i => by
              simpa [rBits] using hBits.1 ⟨i.val, Nat.lt_of_lt_of_le i.isLt hle⟩)]
          have hpadMap : padded.map (Lin.eval env) =
              Vector.ofFn fun i : Fin (k * w) =>
                if h : i.val < challBits then (rBits.map (Lin.eval env))[i.val] else 0 := by
            apply Vector.ext; intro i hi
            by_cases hlt : i < challBits <;> simp [padded, hlt]
          have hnatPad : bitsToNat (padded.map (Lin.eval env)) =
              PrimeField.toNat (cycleNovaNIFSChallengeWith hr nativePerm
                (evalShape (In := CycleNovaNIFSInput arity k) env inp)) % 2 ^ challBits := by
            rw [hpadMap, bitsToNat_zeroPad hch (rBits.map (Lin.eval env))]
            exact bitsPrefixNat_of_testBit _ (rBits.map (Lin.eval env)) hrBitsTest challBits (Nat.le_refl _)
          have hOutEq : evalShape (In := CycleRelaxedR1CSInstance arity k) env
                ‹CycleRelaxedR1CSInstance arity k (Lin F)› =
              cycleNovaNIFSVerifyWith hr nativePerm w mLimbs challBits
                (evalShape (In := CycleNovaNIFSInput arity k) env inp) := by
            have h1 := hOut.1
            dsimp only [env] at hrLoEq hrBitsVec hnatPad ⊢
            refine h1.trans ?_
            simp only [cycleNovaNIFSVerifyWith, evalShape_cycleNovaNIFSInput,
              evalShape_cycleRelaxedR1CS, evalShape_cycleR1CS, evalShape_curvePoint,
              hrLoEq, hrBitsVec, hLimbs.2.2, hnatPad]
            rfl
          have hCan := cycleNovaNIFSVerifyWith_x_canonical hr nativePerm w mLimbs challBits hw hmBd hmPos
            (evalShape (In := CycleNovaNIFSInput arity k) env inp)
          have hNoWrap := cycleNovaNIFSVerifyWith_u_noWrap hr nativePerm w mLimbs challBits
            (evalShape (In := CycleNovaNIFSInput arity k) env inp)
          refine ⟨hOutEq, ?_, ?_⟩
          · intro j hj
            simpa only [← hOutEq, env, evalShape_cycleRelaxedR1CS, evalShape_limbs, Vector.getElem_map] using
              hCan j hj
          · intro hnw
            have hnw' := hNoWrap (by
              simpa only [env, evalShape_cycleNovaNIFSInput, evalShape_cycleRelaxedR1CS] using hnw)
            have huEq : Lin.eval env ‹CycleRelaxedR1CSInstance arity k (Lin F)›.u =
                (cycleNovaNIFSVerifyWith hr nativePerm w mLimbs challBits
                  (evalShape (In := CycleNovaNIFSInput arity k) env inp)).u :=
              congrArg CycleRelaxedR1CSInstance.u hOutEq
            dsimp only [env] at huEq hnw'
            rw [huEq]
            exact hnw'
        case causal.false | causal.true => exact ‹_›

theorem cycleNovaNIFSVerifyGadgetWith_relocVerified {arity k rate : Nat} (hr : 0 < rate)
    (w : Nat) (mLimbs : Limbs k F) (fullBits challBits : Nat) (hle : challBits ≤ fullBits)
    (hw : 2 ^ w ≤ FieldModel.modulus F) (hmBd : limbsBounded w mLimbs)
    (hch : challBits ≤ k * w) (hchm : 2 ^ challBits ≤ limbsToNat w mLimbs)
    {nativePerm : Vector F (rate + 1) → Vector F (rate + 1)}
    {perm' : Vector (Lin F) (rate + 1) → Circuit F H (Vector (Lin F) (rate + 1))}
    {toBitsStrict' : Lin F → Circuit F H (Vector (Lin F) fullBits)}
    {limbsOfBits' : Vector (Lin F) (k * w) → Circuit F H (Limbs k (Lin F))}
    {scalarMul' : ScalarMulInput challBits (Lin F) → Circuit F H (CurvePoint (Lin F))}
    {add' : Both CurvePoint CurvePoint (Lin F) → Circuit F H (CurvePoint (Lin F))}
    {mulAddMod' : Triple (Limbs k) (Limbs k) (Limbs k) (Lin F) → Circuit F H (Limbs k (Lin F))}
    (hperm : (Transcript.permSpec (F := F) (H := H) nativePerm).RelocVerified perm')
    (hbits : (toBitsStrictModulusSpec (F := F) (H := H) fullBits).RelocVerified
      (Out := Vec fullBits) toBitsStrict')
    (hlimbs : (limbsOfBitsSpec (F := F) (H := H) k w).RelocVerified limbsOfBits')
    (hsm : (scalarMulBitsSpec (F := F) (H := H) (k := challBits)).RelocVerified scalarMul')
    (hadd : (pointAddSpec (F := F) (H := H)).RelocVerified add')
    (hmul : (limbsMulAddModSpec (F := F) (H := H) w mLimbs).RelocVerified mulAddMod') :
    (cycleNovaNIFSVerifySpec (F := F) (H := H) (arity := arity) hr nativePerm w mLimbs
        challBits).RelocVerified
      (cycleNovaNIFSVerifyGadgetWith (arity := arity) hr w mLimbs fullBits challBits hle
        perm' toBitsStrict' limbsOfBits' scalarMul' add' mulAddMod') := by
  have hpred := cycleNovaNIFSVerifyGadgetWith_relocVerified_pred (P := fun p => IsBool p.isInf)
    (arity := arity) hr w mLimbs fullBits challBits hle hw hmBd hch hchm
    hperm hbits hlimbs hsm hadd hmul
  exact ⟨⟨⟨fun n env inp hpre hc => hpred.sound n env inp ⟨hpre.1, hpre.1.2.2.1, hpre.1.2.2.2, hpre.2⟩ hc,
    fun n h env inp hpre hadv hh => hpred.complete n h env inp ⟨hpre.1, hpre.1.2.2.1, hpre.1.2.2.2, hpre.2⟩ hadv hh⟩,
    hpred.causal⟩, hpred.noPub_ops, hpred.auxOnlyCausal, hpred.out_wfBelow⟩

theorem cycleNovaNIFSVerifyGadgetWith_causal {arity k rate : Nat} (hr : 0 < rate)
    (w : Nat) (mLimbs : Limbs k F) (fullBits challBits : Nat) (hle : challBits ≤ fullBits)
    {nativePerm : Vector F (rate + 1) → Vector F (rate + 1)}
    {perm' : Vector (Lin F) (rate + 1) → Circuit F H (Vector (Lin F) (rate + 1))}
    {toBitsStrict' : Lin F → Circuit F H (Vector (Lin F) fullBits)}
    {limbsOfBits' : Vector (Lin F) (k * w) → Circuit F H (Limbs k (Lin F))}
    {scalarMul' : ScalarMulInput challBits (Lin F) → Circuit F H (CurvePoint (Lin F))}
    {add' : Both CurvePoint CurvePoint (Lin F) → Circuit F H (CurvePoint (Lin F))}
    {mulAddMod' : Triple (Limbs k) (Limbs k) (Limbs k) (Lin F) → Circuit F H (Limbs k (Lin F))}
    (hperm : (Transcript.permSpec (F := F) (H := H) nativePerm).RelocVerified perm')
    (hbits : GadgetCausal (In := Single) (Out := Vec fullBits) toBitsStrict')
    (hlimbs : GadgetCausal (In := Vec (k * w)) (Out := Limbs k) limbsOfBits')
    (hsm : GadgetCausal (In := ScalarMulInput challBits) (Out := CurvePoint) scalarMul')
    (hadd : GadgetCausal (In := Both CurvePoint CurvePoint) (Out := CurvePoint) add')
    (hmul : GadgetCausal (In := Triple (Limbs k) (Limbs k) (Limbs k)) (Out := Limbs k) mulAddMod') :
    GadgetCausal (In := CycleNovaNIFSInput arity k) (Out := CycleRelaxedR1CSInstance arity k)
      (cycleNovaNIFSVerifyGadgetWith hr w mLimbs fullBits challBits hle
        perm' toBitsStrict' limbsOfBits' scalarMul' add' mulAddMod') := by
  let Sfalse : Spec F H (CycleNovaNIFSInput arity k) (CycleRelaxedR1CSInstance arity k) :=
    { pre _ := False, post _ _ := True }
  have hVbits : (Spec.mk (F := F) (H := H) (In := Single) (Out := Vec fullBits)
      (fun _ => False) (fun _ _ => True) (fun _ _ => True)).Verified toBitsStrict' :=
    ⟨⟨fun _ _ _ h _ => h.elim, fun _ _ _ _ h _ _ => h.elim⟩, hbits⟩
  have hVlimbs : (Spec.mk (F := F) (H := H) (In := Vec (k * w)) (Out := Limbs k)
      (fun _ => False) (fun _ _ => True) (fun _ _ => True)).Verified limbsOfBits' :=
    ⟨⟨fun _ _ _ h _ => h.elim, fun _ _ _ _ h _ _ => h.elim⟩, hlimbs⟩
  have hVfold : (Spec.mk (F := F) (H := H) (In := CycleNovaFoldInput arity k challBits)
      (Out := CycleRelaxedR1CSInstance arity k)
      (fun _ => False) (fun _ _ => True) (fun _ _ => True)).Verified
      (cycleNovaFoldWith scalarMul' add' mulAddMod') :=
    ⟨⟨fun _ _ _ h _ => h.elim, fun _ _ _ _ h _ _ => h.elim⟩, cycleNovaFoldWith_causal hsm hadd hmul⟩
  have hv : Sfalse.Verified (cycleNovaNIFSVerifyGadgetWith hr w mLimbs fullBits challBits hle
      perm' toBitsStrict' limbsOfBits' scalarMul' add' mulAddMod') := by
    apply cwp_to_verified
    intro inp
    unfold cycleNovaNIFSVerifyGadgetWith Sfalse
    have hCh := (cycleNovaNIFSChallengeGadgetWith_relocVerified (arity := arity) (k := k) hr hperm).spec
    have hBitsS := hVbits.spec
    have hLimbsS := hVlimbs.spec
    have hFoldS := hVfold.spec
    sym =>
      vcgen [hCh, hBitsS, hLimbsS, hFoldS]
      · tactic => clear hCh hBitsS hLimbsS hFoldS hVbits hVlimbs hVfold; split_cmode; grind
      · tactic =>
          clear hCh hBitsS hLimbsS hFoldS hVbits hVlimbs hVfold; split_cmode
          case complete | causal.true => grind
          case causal.false =>
            rename_i hpre _
            exact LawfulShape.all_mono (S := CycleNovaNIFSInput arity k)
              (fun _ hl => (Lin.wfBelow_false _ _).mpr (hl.mono (by omega))) hpre.2
      · tactic =>
          clear hCh hBitsS hLimbsS hFoldS hVbits hVlimbs hVfold; split_cmode
          case complete | causal.true => grind
          case causal.false =>
            rename_i hrF; exact ⟨rfl, (Lin.wfBelow_false _ _).mp hrF⟩
      · tactic =>
          clear hCh hBitsS hLimbsS hFoldS hVbits hVlimbs hVfold; split_cmode
          case causal.true => grind
          case causal.false =>
            rename_i hrAll
            exact fromBitsLin_wfBelow fun i hi => by
              simpa [rBits, Vector.getElem_ofFn] using (Lin.wfBelow_false _ _).mpr (hrAll.2 i (Nat.lt_of_lt_of_le hi hle))
      · tactic =>
          clear hCh hBitsS hLimbsS hFoldS hVbits hVlimbs hVfold; split_cmode
          case complete | causal.true => grind
          case causal.false =>
            rename_i _ _ hrAll _
            refine ⟨rfl, fun i hi => ?_⟩
            simp only [padded, rBits, Vector.getElem_ofFn]
            split_ifs with hlt
            · exact (hrAll.2 i (Nat.lt_of_lt_of_le hlt hle)).mono (by omega)
            · trivial
      · tactic =>
          clear hCh hBitsS hLimbsS hFoldS hVbits hVlimbs hVfold; split_cmode
          case complete | causal.true => grind
          case causal.false =>
            rename_i hpre _ _ hrAll hrLo hrLimbs
            obtain ⟨_, _, hrun, hfresh, hcommT⟩ := hpre
            exact ⟨rfl,
              LawfulShape.all_mono (S := CycleRelaxedR1CSInstance arity k)
                (fun _ hl => Lin.auxBelow.mono hl (by omega)) hrun,
              LawfulShape.all_mono (S := CycleR1CSInstance arity k)
                (fun _ hl => Lin.auxBelow.mono hl (by omega)) hfresh,
              ⟨hcommT.1.mono (by omega), hcommT.2.1.mono (by omega), hcommT.2.2.mono (by omega)⟩,
              (Lin.wfBelow_false _ _).mp (hrLo.mono (by omega)),
              fun i hi => by simpa [rBits, Vector.getElem_ofFn] using (hrAll.2 i (Nat.lt_of_lt_of_le hi hle)).mono (by omega),
              hrLimbs.2⟩
      · tactic =>
          clear hCh hBitsS hLimbsS hFoldS hVbits hVlimbs hVfold; split_cmode
          case causal.true => grind
          case causal.false => exact ‹_›
  exact hv.causal

theorem cycleNovaNIFSVerifyCompact_relocVerified {arity k rate : Nat} (hr : 0 < rate)
    (params : PoseidonParams F (rate + 1)) (w cw : Nat) (mLimbs : Limbs k F)
    (fullBits challBits : Nat) (hle : challBits ≤ fullBits)
    (hw1 : 1 ≤ w) (hcw : k * 2 ^ w ≤ 2 ^ cw) (hmod : 2 ^ (w + cw) ≤ FieldModel.modulus F)
    (hmBd : limbsBounded w mLimbs) (hmPos : 0 < limbsToNat w mLimbs)
    (hAddMod : 2 ^ (w + 1) ≤ FieldModel.modulus F)
    (hFull : FieldModel.modulus F ≤ 2 ^ fullBits) (hch : challBits ≤ k * w)
    (hchm : 2 ^ challBits ≤ limbsToNat w mLimbs) :
    (cycleNovaNIFSVerifySpec (F := F) (H := H) (arity := arity) hr (poseidonPerm params)
        w mLimbs challBits).RelocVerified
      (cycleNovaNIFSVerifyCompact (arity := arity) (F := F) (H := H) hr params w cw mLimbs
        fullBits challBits hle) := by
  have hw : 2 ^ w ≤ FieldModel.modulus F := by
    have : 2 ^ w ≤ 2 ^ (w + 1) := Nat.pow_le_pow_right (by omega) (Nat.le_succ w)
    omega
  exact cycleNovaNIFSVerifyGadgetWith_relocVerified hr w mLimbs fullBits challBits hle hw hmBd
    hch hchm
    (poseidonPermCompactGadget_relocVerified params)
    (toBitsCanonicalFast_relocVerified fullBits hFull)
    (limbsOfBits_relocVerified k w hw)
    scalarMulBitsGadget_relocVerified
    pointAddGadget_relocVerified
    (limbsMulAddModFast_relocVerified hw1 hcw hmod hmBd hmPos hAddMod)

/-! ### `cycleNovaNIFSVerifyCheckedWith` & `cycleNovaNIFSVerifyCheckedCompact` -/

/-- Specification of the checked cycle verifier `cycleNovaNIFSVerifyCheckedWith`. -/
def cycleNovaNIFSVerifyCheckedSpec {arity k rate : Nat} (hr : 0 < rate)
    (nativePerm : Vector F (rate + 1) → Vector F (rate + 1)) (b : F) (w : Nat)
    (mLimbs : Limbs k F) (challBits : Nat) :
    Spec F H (CycleNovaNIFSInput arity k) (CycleRelaxedR1CSInstance arity k) where
  pre inp := onCurve b inp.running.commW ∧ onCurve b inp.running.commE ∧
    ∀ j (hj : j < arity), limbsBounded w inp.running.x[j]
  advice _ inp := (onCurve b inp.fresh.commW ∧ onCurve b inp.commT) ∧
    (∀ j (hj : j < arity),
      limbsBounded w inp.fresh.x[j] ∧ limbsToNat w inp.fresh.x[j] < limbsToNat w mLimbs) ∧
    (∀ j (hj : j < arity), limbsToNat w inp.running.x[j] < limbsToNat w mLimbs)
  post inp out := (onCurve b inp.fresh.commW ∧ onCurve b inp.commT) ∧
    (∀ j (hj : j < arity),
      limbsBounded w inp.fresh.x[j] ∧ limbsToNat w inp.fresh.x[j] < limbsToNat w mLimbs) ∧
    out = cycleNovaNIFSVerifyWith hr nativePerm w mLimbs challBits inp ∧
    onCurve b out.commW ∧ onCurve b out.commE ∧
    (∀ j (hj : j < arity),
      limbsBounded w out.x[j] ∧ limbsToNat w out.x[j] < limbsToNat w mLimbs) ∧
    (FieldModel.toNat inp.running.u + 2 ^ challBits < FieldModel.modulus F ∧
      FieldModel.toNat inp.running.u + 2 ^ challBits < limbsToNat w mLimbs →
        FieldModel.toNat out.u =
          FieldModel.toNat inp.running.u +
            FieldModel.toNat (cycleNovaNIFSChallengeWith hr nativePerm inp) % 2 ^ challBits ∧
        FieldModel.toNat out.u < limbsToNat w mLimbs)

private theorem cycleNovaNIFSVerifyCheckedWith_relocVerified_pred {P : CurvePoint F → Prop}
    {arity k rate : Nat} (hr : 0 < rate) (b : F) (hP : ∀ p, onCurve b p → P p)
    (w : Nat) (mLimbs : Limbs k F) (fullBits challBits : Nat) (hle : challBits ≤ fullBits)
    (hw : 2 ^ w ≤ FieldModel.modulus F) (hmBd : limbsBounded w mLimbs)
    (hch : challBits ≤ k * w) (hchm : 2 ^ challBits ≤ limbsToNat w mLimbs)
    {nativePerm : Vector F (rate + 1) → Vector F (rate + 1)}
    {assertOnCurve' : CurvePoint (Lin F) → Circuit F H Unit}
    {assertCanon' : Limbs k (Lin F) → Circuit F H Unit}
    {perm' : Vector (Lin F) (rate + 1) → Circuit F H (Vector (Lin F) (rate + 1))}
    {toBitsStrict' : Lin F → Circuit F H (Vector (Lin F) fullBits)}
    {limbsOfBits' : Vector (Lin F) (k * w) → Circuit F H (Limbs k (Lin F))}
    {scalarMul' : ScalarMulInput challBits (Lin F) → Circuit F H (CurvePoint (Lin F))}
    {add' : Both CurvePoint CurvePoint (Lin F) → Circuit F H (CurvePoint (Lin F))}
    {mulAddMod' : Triple (Limbs k) (Limbs k) (Limbs k) (Lin F) → Circuit F H (Limbs k (Lin F))}
    (hoc : (assertOnCurveSpec (F := F) (H := H) b).RelocVerified assertOnCurve')
    (hcanon : (assertLimbsCanonicalSpec (F := F) (H := H) w mLimbs).RelocVerified assertCanon')
    (hperm : (Transcript.permSpec (F := F) (H := H) nativePerm).RelocVerified perm')
    (hbits : (toBitsStrictModulusSpec (F := F) (H := H) fullBits).RelocVerified
      (Out := Vec fullBits) toBitsStrict')
    (hlimbs : (limbsOfBitsSpec (F := F) (H := H) k w).RelocVerified limbsOfBits')
    (hsm : (scalarMulSpecPred (F := F) (H := H) P (k := challBits)).RelocVerified scalarMul')
    (hadd : (pointAddSpec (F := F) (H := H)).RelocVerified add')
    (hmul : (limbsMulAddModSpec (F := F) (H := H) w mLimbs).RelocVerified mulAddMod') :
    (cycleNovaNIFSVerifyCheckedSpec (F := F) (H := H) (arity := arity) hr nativePerm b w mLimbs
        challBits).RelocVerified
      (cycleNovaNIFSVerifyCheckedWith (arity := arity) hr w mLimbs fullBits challBits hle
        assertOnCurve' assertCanon' perm' toBitsStrict' limbsOfBits' scalarMul' add' mulAddMod') := by
  apply cwp_to_relocVerified
  intro inp
  unfold cycleNovaNIFSVerifyCheckedWith cycleNovaNIFSVerifyCheckedSpec
  have hocS := hoc.spec
  have hVer := (cycleNovaNIFSVerifyGadgetWith_relocVerified_pred (P := P) (arity := arity)
    hr w mLimbs fullBits challBits hle hw hmBd hch hchm hperm hbits hlimbs hsm hadd hmul).spec
  have hFor : ∀ (post : Unit → CMode F H → Nat → Prop) (eposts : Std.WP.EStackEnd),
      Std.WP.Triple (Circuit.forVec inp.fresh.x assertCanon')
        (fun mode n =>
          (match mode with
            | .sound _ => True
            | .complete _ env =>
                ∀ j (hj : j < arity),
                  limbsBounded w (evalShape (In := Limbs k) env inp.fresh.x[j]) ∧
                  limbsToNat w (evalShape (In := Limbs k) env inp.fresh.x[j]) < limbsToNat w mLimbs
            | .causal noPub =>
                ∀ j (hj : j < arity), AllWires.all (Lin.wfBelow noPub n) inp.fresh.x[j]) ∧
          ∀ (m : Nat), n ≤ m →
            (match mode with
              | .sound env | .complete _ env =>
                  ∀ j (hj : j < arity),
                    limbsBounded w (evalShape (In := Limbs k) env inp.fresh.x[j]) ∧
                    limbsToNat w (evalShape (In := Limbs k) env inp.fresh.x[j]) < limbsToNat w mLimbs
              | .causal _ => True) →
            post () mode m)
        post eposts := fun post eposts => by
    let Inv : Nat → CMode F H → Nat → Prop := fun idx mode m =>
      match mode with
      | .sound env =>
          (∀ j (hj : j < idx) (hja : j < arity),
            limbsBounded w (evalShape (In := Limbs k) env inp.fresh.x[j]) ∧
            limbsToNat w (evalShape (In := Limbs k) env inp.fresh.x[j]) < limbsToNat w mLimbs) ∧
          ∀ m', m ≤ m' →
            (∀ j (hj : j < arity),
              limbsBounded w (evalShape (In := Limbs k) env inp.fresh.x[j]) ∧
              limbsToNat w (evalShape (In := Limbs k) env inp.fresh.x[j]) < limbsToNat w mLimbs) →
            post () (.sound env) m'
      | .complete h env =>
          (∀ j (hj : j < arity),
            limbsBounded w (evalShape (In := Limbs k) env inp.fresh.x[j]) ∧
            limbsToNat w (evalShape (In := Limbs k) env inp.fresh.x[j]) < limbsToNat w mLimbs) ∧
          ∀ m', m ≤ m' →
            (∀ j (hj : j < arity),
              limbsBounded w (evalShape (In := Limbs k) env inp.fresh.x[j]) ∧
              limbsToNat w (evalShape (In := Limbs k) env inp.fresh.x[j]) < limbsToNat w mLimbs) →
            post () (.complete h env) m'
      | .causal noPub =>
          (∀ j (hj : j < arity), AllWires.all (Lin.wfBelow noPub m) inp.fresh.x[j]) ∧
          ∀ m', m ≤ m' → post () (.causal noPub) m'
    have hloop := forVec_spec inp.fresh.x assertCanon' Inv post eposts
      (fun i hi => by
        have hcS := hcanon.spec inp.fresh.x[i] (fun _ => Inv (i + 1)) eposts
        refine Std.WP.Triple.intro (Std.WP.Triple.entails_wp_of_pre hcS fun mode m hinv => ?_)
        cases mode with
        | sound env =>
            refine ⟨trivial, fun m' hmm' hci => ⟨fun j hj hja => ?_, fun m'' hm'm'' => hinv.2 m'' (by omega)⟩⟩
            by_cases hji : j < i
            · exact hinv.1 j hji hja
            · have hjeq : j = i := by omega
              subst hjeq; exact hci
        | complete h env =>
            exact ⟨⟨trivial, hinv.1 i hi, trivial⟩, fun m' hmm' _ => ⟨hinv.1, fun m'' hm'm'' => hinv.2 m'' (by omega)⟩⟩
        | causal noPub =>
            exact ⟨hinv.1 i hi, fun m' hmm' _ =>
              ⟨fun j hj => limbs_wfBelow_mono' (hinv.1 j hj) hmm', fun m'' hm'm'' => hinv.2 m'' (by omega)⟩⟩)
      (fun mode m hinv => by
        cases mode with
        | sound env => exact hinv.2 m (Nat.le_refl m) (fun j hj => hinv.1 j hj hj)
        | complete h env => exact hinv.2 m (Nat.le_refl m) hinv.1
        | causal noPub => exact hinv.2 m (Nat.le_refl m))
    refine Std.WP.Triple.intro (Std.WP.Triple.entails_wp_of_pre hloop fun mode n hpre => ?_)
    cases mode with
    | sound env => exact ⟨fun _ hj _ => absurd hj (Nat.not_lt_zero _), hpre.2⟩
    | complete h env => exact ⟨hpre.1, hpre.2⟩
    | causal noPub => exact ⟨hpre.1, fun m hnm => hpre.2 m hnm trivial⟩
  sym =>
    vcgen [hocS, hFor, hVer]
    · tactic =>
        clear hocS hFor hVer; split_cmode
        case sound => trivial
        case complete => rename_i hpre; exact ⟨trivial, hpre.2.1.1, trivial⟩
        case causal.false | causal.true => rename_i hpre; exact hpre.2.2.1.1
    · tactic =>
        clear hocS hFor hVer; split_cmode
        case sound => trivial
        case complete => rename_i hpre _; exact ⟨trivial, hpre.2.1.2, trivial⟩
        case causal.false | causal.true =>
          rename_i hpre _; exact curvePoint_wfBelow_mono hpre.2.2.2 (by omega)
    · tactic =>
        clear hocS hFor hVer; split_cmode
        case complete =>
          rename_i hpre _ _
          intro j hj; simpa [Vector.getElem_map] using hpre.2.2.1 j hj
        case causal.false | causal.true =>
          rename_i hpre _ _
          intro j hj; exact limbs_wfBelow_mono' (hpre.2.2.1.2 j hj) (by omega)
    · tactic =>
        clear hocS hFor hVer; split_cmode
        case sound =>
          rename_i hpre h1 h2 hxs
          refine ⟨⟨hpre.1.1, hpre.2.1.1, h1.1, h2.1⟩, hP _ h1, hP _ h2, fun j hj => ?_⟩
          simpa [Vector.getElem_map] using ⟨by simpa [Vector.getElem_map] using hpre.2.2 j hj, (hxs j hj).1⟩
        case complete =>
          rename_i hpre h1 h2 hxs
          refine ⟨⟨⟨hpre.1.1.1, hpre.1.2.1.1, h1.1, h2.1⟩, hP _ h1, hP _ h2, fun j hj => ?_⟩,
            fun j hj => ?_⟩
          · simpa [Vector.getElem_map] using ⟨by simpa [Vector.getElem_map] using hpre.1.2.2 j hj, (hxs j hj).1⟩
          · simpa [Vector.getElem_map] using hpre.2.2.2 j hj
        case causal.false | causal.true =>
          rename_i hpre _ _ _
          exact LawfulShape.all_wfBelow_mono (S := CycleNovaNIFSInput arity k) (by omega) hpre
    · tactic =>
        clear hocS hFor hVer; split_cmode
        case sound | complete =>
          rename_i hpre h1 h2 hxs hOut
          let env : Env F := ‹Env F›
          have hrun : onCurve b (evalShape (In := CurvePoint) env inp.running.commW) ∧
              onCurve b (evalShape (In := CurvePoint) env inp.running.commE) := by
            first | exact ⟨hpre.1, hpre.2.1⟩ | exact ⟨hpre.1.1, hpre.1.2.1⟩
          have hoc' := onCurve_cycleNovaNIFSVerifyWith hr nativePerm w mLimbs challBits
            (inp := evalShape (In := CycleNovaNIFSInput arity k) env inp) ⟨hrun.1, hrun.2, h1, h2⟩
          have hOutEq : evalShape (In := CycleRelaxedR1CSInstance arity k) env
                ‹CycleRelaxedR1CSInstance arity k (Lin F)› =
              cycleNovaNIFSVerifyWith hr nativePerm w mLimbs challBits
                (evalShape (In := CycleNovaNIFSInput arity k) env inp) := hOut.1
          rw [← hOutEq] at hoc'
          refine ⟨⟨h1, h2⟩, fun j hj => ?_, hOut.1, hoc'.1, hoc'.2, hOut.2.1, hOut.2.2⟩
          simpa [evalShape_cycleNovaNIFSInput, evalShape_cycleR1CS, Vector.getElem_map] using hxs j hj
        case causal.false | causal.true => exact ‹_›

theorem cycleNovaNIFSVerifyCheckedWith_relocVerified {arity k rate : Nat} (hr : 0 < rate) (b : F)
    (w : Nat) (mLimbs : Limbs k F) (fullBits challBits : Nat) (hle : challBits ≤ fullBits)
    (hw : 2 ^ w ≤ FieldModel.modulus F) (hmBd : limbsBounded w mLimbs)
    (hch : challBits ≤ k * w) (hchm : 2 ^ challBits ≤ limbsToNat w mLimbs)
    {nativePerm : Vector F (rate + 1) → Vector F (rate + 1)}
    {assertOnCurve' : CurvePoint (Lin F) → Circuit F H Unit}
    {assertCanon' : Limbs k (Lin F) → Circuit F H Unit}
    {perm' : Vector (Lin F) (rate + 1) → Circuit F H (Vector (Lin F) (rate + 1))}
    {toBitsStrict' : Lin F → Circuit F H (Vector (Lin F) fullBits)}
    {limbsOfBits' : Vector (Lin F) (k * w) → Circuit F H (Limbs k (Lin F))}
    {scalarMul' : ScalarMulInput challBits (Lin F) → Circuit F H (CurvePoint (Lin F))}
    {add' : Both CurvePoint CurvePoint (Lin F) → Circuit F H (CurvePoint (Lin F))}
    {mulAddMod' : Triple (Limbs k) (Limbs k) (Limbs k) (Lin F) → Circuit F H (Limbs k (Lin F))}
    (hoc : (assertOnCurveSpec (F := F) (H := H) b).RelocVerified assertOnCurve')
    (hcanon : (assertLimbsCanonicalSpec (F := F) (H := H) w mLimbs).RelocVerified assertCanon')
    (hperm : (Transcript.permSpec (F := F) (H := H) nativePerm).RelocVerified perm')
    (hbits : (toBitsStrictModulusSpec (F := F) (H := H) fullBits).RelocVerified
      (Out := Vec fullBits) toBitsStrict')
    (hlimbs : (limbsOfBitsSpec (F := F) (H := H) k w).RelocVerified limbsOfBits')
    (hsm : (scalarMulBitsSpec (F := F) (H := H) (k := challBits)).RelocVerified scalarMul')
    (hadd : (pointAddSpec (F := F) (H := H)).RelocVerified add')
    (hmul : (limbsMulAddModSpec (F := F) (H := H) w mLimbs).RelocVerified mulAddMod') :
    (cycleNovaNIFSVerifyCheckedSpec (F := F) (H := H) (arity := arity) hr nativePerm b w mLimbs
        challBits).RelocVerified
      (cycleNovaNIFSVerifyCheckedWith (arity := arity) hr w mLimbs fullBits challBits hle
        assertOnCurve' assertCanon' perm' toBitsStrict' limbsOfBits' scalarMul' add' mulAddMod') :=
  cycleNovaNIFSVerifyCheckedWith_relocVerified_pred (P := fun p => IsBool p.isInf)
    hr b (fun _ hp => hp.1) w mLimbs fullBits challBits hle hw hmBd hch hchm
    hoc hcanon hperm hbits hlimbs hsm hadd hmul

theorem cycleNovaNIFSVerifyCheckedWith_causal {arity k rate : Nat} (hr : 0 < rate)
    (w : Nat) (mLimbs : Limbs k F) (fullBits challBits : Nat) (hle : challBits ≤ fullBits)
    {nativePerm : Vector F (rate + 1) → Vector F (rate + 1)}
    {assertOnCurve' : CurvePoint (Lin F) → Circuit F H Unit}
    {assertCanon' : Limbs k (Lin F) → Circuit F H Unit}
    {perm' : Vector (Lin F) (rate + 1) → Circuit F H (Vector (Lin F) (rate + 1))}
    {toBitsStrict' : Lin F → Circuit F H (Vector (Lin F) fullBits)}
    {limbsOfBits' : Vector (Lin F) (k * w) → Circuit F H (Limbs k (Lin F))}
    {scalarMul' : ScalarMulInput challBits (Lin F) → Circuit F H (CurvePoint (Lin F))}
    {add' : Both CurvePoint CurvePoint (Lin F) → Circuit F H (CurvePoint (Lin F))}
    {mulAddMod' : Triple (Limbs k) (Limbs k) (Limbs k) (Lin F) → Circuit F H (Limbs k (Lin F))}
    (hoc : GadgetCausal (In := CurvePoint) (Out := UnitShape) assertOnCurve')
    (hcanon : GadgetCausal (In := Limbs k) (Out := UnitShape) assertCanon')
    (hperm : (Transcript.permSpec (F := F) (H := H) nativePerm).RelocVerified perm')
    (hbits : GadgetCausal (In := Single) (Out := Vec fullBits) toBitsStrict')
    (hlimbs : GadgetCausal (In := Vec (k * w)) (Out := Limbs k) limbsOfBits')
    (hsm : GadgetCausal (In := ScalarMulInput challBits) (Out := CurvePoint) scalarMul')
    (hadd : GadgetCausal (In := Both CurvePoint CurvePoint) (Out := CurvePoint) add')
    (hmul : GadgetCausal (In := Triple (Limbs k) (Limbs k) (Limbs k)) (Out := Limbs k) mulAddMod') :
    GadgetCausal (In := CycleNovaNIFSInput arity k) (Out := CycleRelaxedR1CSInstance arity k)
      (cycleNovaNIFSVerifyCheckedWith hr w mLimbs fullBits challBits hle
        assertOnCurve' assertCanon' perm' toBitsStrict' limbsOfBits' scalarMul' add' mulAddMod') := by
  let Sfalse : Spec F H (CycleNovaNIFSInput arity k) (CycleRelaxedR1CSInstance arity k) :=
    { pre _ := False, post _ _ := True }
  have hVoc : (Spec.mk (F := F) (H := H) (In := CurvePoint) (Out := UnitShape)
      (fun _ => False) (fun _ _ => True) (fun _ _ => True)).Verified assertOnCurve' :=
    ⟨⟨fun _ _ _ h _ => h.elim, fun _ _ _ _ h _ _ => h.elim⟩, hoc⟩
  have hVcanon : (Spec.mk (F := F) (H := H) (In := Limbs k) (Out := UnitShape)
      (fun _ => False) (fun _ _ => True) (fun _ _ => True)).Verified assertCanon' :=
    ⟨⟨fun _ _ _ h _ => h.elim, fun _ _ _ _ h _ _ => h.elim⟩, hcanon⟩
  have hVver : (Spec.mk (F := F) (H := H) (In := CycleNovaNIFSInput arity k)
      (Out := CycleRelaxedR1CSInstance arity k)
      (fun _ => False) (fun _ _ => True) (fun _ _ => True)).Verified
      (cycleNovaNIFSVerifyGadgetWith hr w mLimbs fullBits challBits hle
        perm' toBitsStrict' limbsOfBits' scalarMul' add' mulAddMod') :=
    ⟨⟨fun _ _ _ h _ => h.elim, fun _ _ _ _ h _ _ => h.elim⟩,
      cycleNovaNIFSVerifyGadgetWith_causal hr w mLimbs fullBits challBits hle
        hperm hbits hlimbs hsm hadd hmul⟩
  have hv : Sfalse.Verified (cycleNovaNIFSVerifyCheckedWith hr w mLimbs fullBits challBits hle
      assertOnCurve' assertCanon' perm' toBitsStrict' limbsOfBits' scalarMul' add' mulAddMod') := by
    apply cwp_to_verified
    intro inp
    unfold cycleNovaNIFSVerifyCheckedWith Sfalse
    have hocS := hVoc.spec
    have hVerS := hVver.spec
    have hFor : ∀ (post : Unit → CMode F H → Nat → Prop) (eposts : Std.WP.EStackEnd),
        Std.WP.Triple (Circuit.forVec inp.fresh.x assertCanon')
          (fun mode n =>
            (match mode with
              | .sound _ | .complete _ _ => False
              | .causal noPub =>
                  noPub = false ∧ ∀ j (hj : j < arity), AllWires.all (Lin.auxBelow n) inp.fresh.x[j]) ∧
            ∀ (m : Nat), n ≤ m →
              (match mode with
                | .sound _ | .complete _ _ => True
                | .causal noPub => noPub = false) →
              post () mode m)
          post eposts := fun post eposts => by
      let Inv : Nat → CMode F H → Nat → Prop := fun _ mode m =>
        match mode with
        | .sound _ | .complete _ _ => False
        | .causal noPub =>
            noPub = false ∧
            (∀ j (hj : j < arity), AllWires.all (Lin.auxBelow m) inp.fresh.x[j]) ∧
            ∀ m', m ≤ m' → post () (.causal noPub) m'
      have hloop := forVec_spec inp.fresh.x assertCanon' Inv post eposts
        (fun i hi => by
          have hcS := hVcanon.spec inp.fresh.x[i] (fun _ => Inv (i + 1)) eposts
          refine Std.WP.Triple.intro (Std.WP.Triple.entails_wp_of_pre hcS fun mode m hinv => ?_)
          cases mode with
          | sound _ | complete _ _ => exact hinv.elim
          | causal noPub =>
              exact ⟨⟨hinv.1, hinv.2.1 i hi⟩, fun _ m' hmm' _ =>
                ⟨hinv.1, fun j hj t ht => (hinv.2.1 j hj t ht).mono hmm',
                  fun m'' hm'm'' => hinv.2.2 m'' (by omega)⟩⟩)
        (fun mode m hinv => by
          cases mode with
          | sound _ | complete _ _ => exact hinv.elim
          | causal noPub => exact hinv.2.2 m (Nat.le_refl m))
      refine Std.WP.Triple.intro (Std.WP.Triple.entails_wp_of_pre hloop fun mode n hpre => ?_)
      cases mode with
      | sound _ | complete _ _ => exact hpre.1.elim
      | causal noPub => exact ⟨hpre.1.1, hpre.1.2, fun m hnm => hpre.2 m hnm hpre.1.1⟩
    sym =>
      vcgen [hocS, hFor, hVerS]
      · tactic =>
          clear hocS hFor hVerS hVoc hVcanon hVver; split_cmode
          case complete | causal.true => grind
          case causal.false =>
            rename_i hpre; obtain ⟨_, _, _, hfresh, _⟩ := hpre
            exact ⟨rfl, hfresh.1⟩
      · tactic =>
          clear hocS hFor hVerS hVoc hVcanon hVver; split_cmode
          case complete | causal.true => grind
          case causal.false =>
            rename_i hpre _; obtain ⟨_, _, _, _, hcommT⟩ := hpre
            exact ⟨rfl, hcommT.1.mono (by omega), hcommT.2.1.mono (by omega),
              hcommT.2.2.mono (by omega)⟩
      · tactic =>
          clear hocS hFor hVerS hVoc hVcanon hVver; split_cmode
          case complete | causal.true => grind
          case causal.false =>
            rename_i hpre _ _; obtain ⟨_, _, _, hfresh, _⟩ := hpre
            exact ⟨rfl, fun j hj t ht => (hfresh.2 j hj t ht).mono (by omega)⟩
      · tactic =>
          clear hocS hFor hVerS hVoc hVcanon hVver; split_cmode
          case complete | causal.true => grind
          case causal.false =>
            rename_i hpre _ _ _
            exact ⟨rfl, LawfulShape.all_mono (S := CycleNovaNIFSInput arity k)
              (fun _ hl => hl.mono (by omega)) hpre.2⟩
      · tactic =>
          clear hocS hFor hVerS hVoc hVcanon hVver; split_cmode
          case causal.true => grind
          case causal.false => exact ‹_›
  exact hv.causal

/-- Concrete single-pass `RelocVerified` theorem for `cycleNovaNIFSVerifyCheckedCompact`. -/
theorem cycleNovaNIFSVerifyCheckedCompact_relocVerified {arity k rate : Nat} (hr : 0 < rate)
    (params : PoseidonParams F (rate + 1)) (b : F) (w cw : Nat) (mLimbs : Limbs k F)
    (fullBits challBits : Nat) (hle : challBits ≤ fullBits)
    (hw1 : 1 ≤ w) (hcw : k * 2 ^ w ≤ 2 ^ cw) (hmod : 2 ^ (w + cw) ≤ FieldModel.modulus F)
    (hmBd : limbsBounded w mLimbs) (hmPos : 0 < limbsToNat w mLimbs)
    (hAddMod : 2 ^ (w + 1) ≤ FieldModel.modulus F)
    (hFull : FieldModel.modulus F ≤ 2 ^ fullBits) (hch : challBits ≤ k * w)
    (hchm : 2 ^ challBits ≤ limbsToNat w mLimbs) :
    (cycleNovaNIFSVerifyCheckedSpec (F := F) (H := H) (arity := arity) hr (poseidonPerm params)
        b w mLimbs challBits).RelocVerified
      (cycleNovaNIFSVerifyCheckedCompact (arity := arity) (F := F) (H := H) hr params b w cw
        mLimbs fullBits challBits hle) := by
  have hw : 2 ^ w ≤ FieldModel.modulus F := by
    have : 2 ^ w ≤ 2 ^ (w + 1) := Nat.pow_le_pow_right (by omega) (Nat.le_succ w)
    omega
  have h3 : 3 < FieldModel.modulus F := by
    have : 2 ^ 2 ≤ 2 ^ (w + 1) := Nat.pow_le_pow_right (by omega) (by omega)
    omega
  by_cases hb0 : b = 0
  · have hcond : (b != 0 && decide (3 < PrimeField.modulus F)) = false := by simp [hb0]
    have hfn : cycleNovaNIFSVerifyCheckedCompact (arity := arity) (F := F) (H := H) hr params b w cw
        mLimbs fullBits challBits hle =
      cycleNovaNIFSVerifyCheckedWith hr w mLimbs fullBits challBits hle
        (assertOnCurve b) (assertLimbsCanonicalFast w mLimbs) (poseidonPermCompactGadget params)
        (toBitsCanonicalFast fullBits) (limbsOfBits k w) scalarMulBitsGadget pointAddGadget
        (fun t => limbsMulAddModFast w cw mLimbs t.1 t.2.1 t.2.2) := by
      funext inp; simp only [cycleNovaNIFSVerifyCheckedCompact, hcond, Bool.false_eq_true, ↓reduceIte]
    rw [hfn]
    exact cycleNovaNIFSVerifyCheckedWith_relocVerified hr b w mLimbs fullBits challBits hle hw hmBd
      hch hchm
      (assertOnCurve_relocVerified b)
      (assertLimbsCanonicalFast_relocVerified hw hmBd)
      (poseidonPermCompactGadget_relocVerified params)
      (toBitsCanonicalFast_relocVerified fullBits hFull)
      (limbsOfBits_relocVerified k w hw)
      scalarMulBitsGadget_relocVerified
      pointAddGadget_relocVerified
      (limbsMulAddModFast_relocVerified hw1 hcw hmod hmBd hmPos hAddMod)
  · have hcond : (b != 0 && decide (3 < PrimeField.modulus F)) = true := by
      simp [hb0, h3, FieldModel.primeField_modulus]
    have hfn : cycleNovaNIFSVerifyCheckedCompact (arity := arity) (F := F) (H := H) hr params b w cw
        mLimbs fullBits challBits hle =
      cycleNovaNIFSVerifyCheckedWith hr w mLimbs fullBits challBits hle
        (assertOnCurve b) (assertLimbsCanonicalFast w mLimbs) (poseidonPermCompactGadget params)
        (toBitsCanonicalFast fullBits) (limbsOfBits k w) scalarMulBitsFast pointAddGadget
        (fun t => limbsMulAddModFast w cw mLimbs t.1 t.2.1 t.2.2) := by
      funext inp; simp only [cycleNovaNIFSVerifyCheckedCompact, hcond, ↓reduceIte]
    rw [hfn]
    have hsmFast : (scalarMulSpecPred (F := F) (H := H) (onCurve b) (k := challBits)).RelocVerified
        (scalarMulBitsFast (F := F) (H := H) (k := challBits)) := by
      have hrv := scalarMulBitsFast_relocVerified (F := F) (H := H) (b := b) h3 hb0 (k := challBits)
      exact ⟨⟨⟨fun n env inp hpre hc => hrv.sound n env inp ⟨hpre.1, fun j => hpre.2 j.val j.isLt⟩ hc,
        fun n h env inp hpre hadv hh => hrv.complete n h env inp ⟨hpre.1, fun j => hpre.2 j.val j.isLt⟩ hadv hh⟩,
        hrv.causal⟩, hrv.noPub_ops, hrv.auxOnlyCausal, hrv.out_wfBelow⟩
    exact cycleNovaNIFSVerifyCheckedWith_relocVerified_pred (P := onCurve b)
      hr b (fun _ hp => hp) w mLimbs fullBits challBits hle hw hmBd hch hchm
      (assertOnCurve_relocVerified b)
      (assertLimbsCanonicalFast_relocVerified hw hmBd)
      (poseidonPermCompactGadget_relocVerified params)
      (toBitsCanonicalFast_relocVerified fullBits hFull)
      (limbsOfBits_relocVerified k w hw)
      hsmFast
      pointAddGadget_relocVerified
      (limbsMulAddModFast_relocVerified hw1 hcw hmod hmBd hmPos hAddMod)

theorem cycleNovaNIFSVerifyCheckedCompact_verified {arity k rate : Nat} (hr : 0 < rate)
    (params : PoseidonParams F (rate + 1)) (b : F) (w cw : Nat) (mLimbs : Limbs k F)
    (fullBits challBits : Nat) (hle : challBits ≤ fullBits)
    (hw1 : 1 ≤ w) (hcw : k * 2 ^ w ≤ 2 ^ cw) (hmod : 2 ^ (w + cw) ≤ FieldModel.modulus F)
    (hmBd : limbsBounded w mLimbs) (hmPos : 0 < limbsToNat w mLimbs)
    (hAddMod : 2 ^ (w + 1) ≤ FieldModel.modulus F)
    (hFull : FieldModel.modulus F ≤ 2 ^ fullBits) (hch : challBits ≤ k * w)
    (hchm : 2 ^ challBits ≤ limbsToNat w mLimbs) :
    (cycleNovaNIFSVerifyCheckedSpec (F := F) (H := H) (arity := arity) hr (poseidonPerm params)
        b w mLimbs challBits).Verified
      (cycleNovaNIFSVerifyCheckedCompact (arity := arity) (F := F) (H := H) hr params b w cw
        mLimbs fullBits challBits hle) :=
  (cycleNovaNIFSVerifyCheckedCompact_relocVerified hr params b w cw mLimbs fullBits challBits hle
    hw1 hcw hmod hmBd hmPos hAddMod hFull hch hchm).verified

theorem cycleNovaNIFSVerifyCheckedCompact_causal {arity k rate : Nat} (hr : 0 < rate)
    (params : PoseidonParams F (rate + 1)) (b : F) (w cw : Nat) (mLimbs : Limbs k F)
    (fullBits challBits : Nat) (hle : challBits ≤ fullBits) :
    GadgetCausal (F := F) (H := H) (In := CycleNovaNIFSInput arity k)
      (Out := CycleRelaxedR1CSInstance arity k)
      (cycleNovaNIFSVerifyCheckedCompact hr params b w cw mLimbs fullBits challBits hle) := by
  by_cases hcond : (b != 0 && decide (3 < PrimeField.modulus F)) = true
  · have hfn : cycleNovaNIFSVerifyCheckedCompact (arity := arity) (F := F) (H := H) hr params b w cw
        mLimbs fullBits challBits hle =
      cycleNovaNIFSVerifyCheckedWith hr w mLimbs fullBits challBits hle
        (assertOnCurve b) (assertLimbsCanonicalFast w mLimbs) (poseidonPermCompactGadget params)
        (toBitsCanonicalFast fullBits) (limbsOfBits k w) scalarMulBitsFast pointAddGadget
        (fun t => limbsMulAddModFast w cw mLimbs t.1 t.2.1 t.2.2) := by
      funext inp; simp only [cycleNovaNIFSVerifyCheckedCompact, hcond, ↓reduceIte]
    rw [hfn]
    simp only [Bool.and_eq_true, bne_iff_ne, decide_eq_true_eq, FieldModel.primeField_modulus] at hcond
    exact cycleNovaNIFSVerifyCheckedWith_causal hr w mLimbs fullBits challBits hle
      (assertOnCurve_causal b)
      (assertLimbsCanonicalFast_causal w mLimbs)
      (poseidonPermCompactGadget_relocVerified params)
      (toBitsCanonicalFast_causal fullBits)
      (limbsOfBits_causal k w)
      (scalarMulBitsFast_causal hcond.2 hcond.1)
      pointAddGadget_causal
      (limbsMulAddModFast_causal w cw mLimbs)
  · have hcf : (b != 0 && decide (3 < PrimeField.modulus F)) = false := Bool.eq_false_iff.mpr hcond
    have hfn : cycleNovaNIFSVerifyCheckedCompact (arity := arity) (F := F) (H := H) hr params b w cw
        mLimbs fullBits challBits hle =
      cycleNovaNIFSVerifyCheckedWith hr w mLimbs fullBits challBits hle
        (assertOnCurve b) (assertLimbsCanonicalFast w mLimbs) (poseidonPermCompactGadget params)
        (toBitsCanonicalFast fullBits) (limbsOfBits k w) scalarMulBitsGadget pointAddGadget
        (fun t => limbsMulAddModFast w cw mLimbs t.1 t.2.1 t.2.2) := by
      funext inp; simp only [cycleNovaNIFSVerifyCheckedCompact, hcf, Bool.false_eq_true, ↓reduceIte]
    rw [hfn]
    exact cycleNovaNIFSVerifyCheckedWith_causal hr w mLimbs fullBits challBits hle
      (assertOnCurve_causal b)
      (assertLimbsCanonicalFast_causal w mLimbs)
      (poseidonPermCompactGadget_relocVerified params)
      (toBitsCanonicalFast_causal fullBits)
      (limbsOfBits_causal k w)
      scalarMulBitsGadget_causal
      pointAddGadget_causal
      (limbsMulAddModFast_causal w cw mLimbs)

end GadgetProofs

/-! ## End-to-end compiled `R1CS.isSat` theorems on runtime `Fp p` -/

section EndToEndFp

variable {p : Nat} [Fact (Nat.Prime p)] [Fact (2 < p)] {H : Type}

omit [Fact (2 < p)] in
private theorem agreeBelow_zero (pub aux₁ aux₂ : Array (Fp p)) :
    Env.AgreeBelow 0 (Env.ofArrays pub aux₁) (Env.ofArrays pub aux₂) :=
  ⟨fun _ => rfl, fun _ hi => absurd hi (Nat.not_lt_zero _)⟩

/-- End-to-end compiled **Soundness** of `novaNIFSVerifyCheckedCompact` on runtime `Fp p`. -/
theorem novaNIFSVerifyCheckedCompact_fp_endToEnd_sound {rate : Nat} (hr : 0 < rate)
    (params : PoseidonParams (Fp p) (rate + 1)) (b : Fp p)
    (fullBits challBits : Nat) (hle : challBits ≤ fullBits) (hmod : p ≤ 2 ^ fullBits)
    {numPub : Nat} (inp : NovaNIFSInput (Lin (Fp p))) (c : Compiled (Fp p) H)
    (hcomp : (novaNIFSVerifyCheckedCompact (F := Fp p) (H := H) hr params b
      fullBits challBits hle inp).compile numPub = .ok c)
    {aux pub : Array (Fp p)} (haux : aux.size = c.shape.numAux) (hpub : pub.size = numPub)
    (hpre : (novaNIFSVerifyCheckedSpec (F := Fp p) (H := H) hr (poseidonPerm params) b
      challBits).pre (evalShape (In := NovaNIFSInput) (Env.ofArrays pub aux) inp))
    (hsat : c.shape.isSat (R1CS.assemble aux pub) = true) :
    (novaNIFSVerifyCheckedSpec (F := Fp p) (H := H) hr (poseidonPerm params) b
      challBits).post (evalShape (In := NovaNIFSInput) (Env.ofArrays pub aux) inp)
      (evalShape (In := RelaxedR1CSInstance) (Env.ofArrays pub aux)
        ((novaNIFSVerifyCheckedCompact (F := Fp p) (H := H) hr params b
          fullBits challBits hle inp).output 0)) :=
  (novaNIFSVerifyCheckedCompact_verified (F := Fp p) (H := H) hr params b
    fullBits challBits hle hmod).compile_sound_isSat hcomp haux hpub hpre hsat

/-- End-to-end compiled **Completeness** of `novaNIFSVerifyCheckedCompact` on runtime `Fp p`. -/
theorem novaNIFSVerifyCheckedCompact_fp_endToEnd_complete {rate : Nat} (hr : 0 < rate)
    (params : PoseidonParams (Fp p) (rate + 1)) (b : Fp p)
    (fullBits challBits : Nat) (hle : challBits ≤ fullBits) (hmod : p ≤ 2 ^ fullBits)
    {numPub : Nat} (inp : NovaNIFSInput (Lin (Fp p))) (c : Compiled (Fp p) H)
    (hcomp : (novaNIFSVerifyCheckedCompact (F := Fp p) (H := H) hr params b
      fullBits challBits hle inp).compile numPub = .ok c)
    (hinp : AllWires.all (Lin.auxBelow 0) inp)
    (h : H) (pub : Array (Fp p)) (hpub : pub.size = numPub)
    (hpre : (novaNIFSVerifyCheckedSpec (F := Fp p) (H := H) hr (poseidonPerm params) b
      challBits).pre (evalShape (In := NovaNIFSInput) (Env.ofArrays pub #[]) inp))
    (hadv : (novaNIFSVerifyCheckedSpec (F := Fp p) (H := H) hr (poseidonPerm params) b
      challBits).advice h (evalShape (In := NovaNIFSInput) (Env.ofArrays pub #[]) inp)) :
    c.isSat h pub = true := by
  have heq := LawfulShape.evalShape_eq_of_agreeBelow (agreeBelow_zero pub (c.witgen h pub) #[]) hinp
  exact (novaNIFSVerifyCheckedCompact_verified (F := Fp p) (H := H) hr params b
    fullBits challBits hle hmod).compile_complete_isSat hcomp hinp hpub
    (heq ▸ hpre) (heq ▸ hadv)

/-- End-to-end compiled **Soundness** of `cycleNovaNIFSVerifyCheckedCompact` on runtime `Fp p`. -/
theorem cycleNovaNIFSVerifyCheckedCompact_fp_endToEnd_sound {arity k rate : Nat} (hr : 0 < rate)
    (params : PoseidonParams (Fp p) (rate + 1)) (b : Fp p) (w cw : Nat) (mLimbs : Limbs k (Fp p))
    (fullBits challBits : Nat) (hle : challBits ≤ fullBits)
    (hw1 : 1 ≤ w) (hcw : k * 2 ^ w ≤ 2 ^ cw) (hmod : 2 ^ (w + cw) ≤ p)
    (hmBd : limbsBounded w mLimbs) (hmPos : 0 < limbsToNat w mLimbs)
    (hAddMod : 2 ^ (w + 1) ≤ p) (hFull : p ≤ 2 ^ fullBits)
    (hch : challBits ≤ k * w) (hchm : 2 ^ challBits ≤ limbsToNat w mLimbs)
    {numPub : Nat} (inp : CycleNovaNIFSInput arity k (Lin (Fp p))) (c : Compiled (Fp p) H)
    (hcomp : (cycleNovaNIFSVerifyCheckedCompact (arity := arity) (F := Fp p) (H := H) hr params b
      w cw mLimbs fullBits challBits hle inp).compile numPub = .ok c)
    {aux pub : Array (Fp p)} (haux : aux.size = c.shape.numAux) (hpub : pub.size = numPub)
    (hpre : (cycleNovaNIFSVerifyCheckedSpec (F := Fp p) (H := H) (arity := arity) hr
      (poseidonPerm params) b w mLimbs challBits).pre
      (evalShape (In := CycleNovaNIFSInput arity k) (Env.ofArrays pub aux) inp))
    (hsat : c.shape.isSat (R1CS.assemble aux pub) = true) :
    (cycleNovaNIFSVerifyCheckedSpec (F := Fp p) (H := H) (arity := arity) hr
      (poseidonPerm params) b w mLimbs challBits).post
      (evalShape (In := CycleNovaNIFSInput arity k) (Env.ofArrays pub aux) inp)
      (evalShape (In := CycleRelaxedR1CSInstance arity k) (Env.ofArrays pub aux)
        ((cycleNovaNIFSVerifyCheckedCompact (arity := arity) (F := Fp p) (H := H) hr params b
          w cw mLimbs fullBits challBits hle inp).output 0)) :=
  (cycleNovaNIFSVerifyCheckedCompact_verified (F := Fp p) (H := H) hr params b w cw mLimbs
    fullBits challBits hle hw1 hcw hmod hmBd hmPos hAddMod hFull hch hchm).compile_sound_isSat
    hcomp haux hpub hpre hsat

/-- End-to-end compiled **Completeness** of `cycleNovaNIFSVerifyCheckedCompact` on runtime `Fp p`. -/
theorem cycleNovaNIFSVerifyCheckedCompact_fp_endToEnd_complete {arity k rate : Nat} (hr : 0 < rate)
    (params : PoseidonParams (Fp p) (rate + 1)) (b : Fp p) (w cw : Nat) (mLimbs : Limbs k (Fp p))
    (fullBits challBits : Nat) (hle : challBits ≤ fullBits)
    (hw1 : 1 ≤ w) (hcw : k * 2 ^ w ≤ 2 ^ cw) (hmod : 2 ^ (w + cw) ≤ p)
    (hmBd : limbsBounded w mLimbs) (hmPos : 0 < limbsToNat w mLimbs)
    (hAddMod : 2 ^ (w + 1) ≤ p) (hFull : p ≤ 2 ^ fullBits)
    (hch : challBits ≤ k * w) (hchm : 2 ^ challBits ≤ limbsToNat w mLimbs)
    {numPub : Nat} (inp : CycleNovaNIFSInput arity k (Lin (Fp p))) (c : Compiled (Fp p) H)
    (hcomp : (cycleNovaNIFSVerifyCheckedCompact (arity := arity) (F := Fp p) (H := H) hr params b
      w cw mLimbs fullBits challBits hle inp).compile numPub = .ok c)
    (hinp : AllWires.all (Lin.auxBelow 0) inp)
    (h : H) (pub : Array (Fp p)) (hpub : pub.size = numPub)
    (hpre : (cycleNovaNIFSVerifyCheckedSpec (F := Fp p) (H := H) (arity := arity) hr
      (poseidonPerm params) b w mLimbs challBits).pre
      (evalShape (In := CycleNovaNIFSInput arity k) (Env.ofArrays pub #[]) inp))
    (hadv : (cycleNovaNIFSVerifyCheckedSpec (F := Fp p) (H := H) (arity := arity) hr
      (poseidonPerm params) b w mLimbs challBits).advice h
      (evalShape (In := CycleNovaNIFSInput arity k) (Env.ofArrays pub #[]) inp)) :
    c.isSat h pub = true := by
  have heq := LawfulShape.evalShape_eq_of_agreeBelow (agreeBelow_zero pub (c.witgen h pub) #[]) hinp
  exact (cycleNovaNIFSVerifyCheckedCompact_verified (F := Fp p) (H := H) hr params b w cw mLimbs
    fullBits challBits hle hw1 hcw hmod hmBd hmPos hAddMod hFull hch hchm).compile_complete_isSat
    hcomp hinp hpub (heq ▸ hpre) (heq ▸ hadv)

end EndToEndFp

end Lurk
