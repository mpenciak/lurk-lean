module

public import LurkProofs.Causality.Helpers
public import LurkProofs.Causality.Basic
public import LurkProofs.Causality.Bool
public import LurkProofs.Causality.Bits
public import LurkProofs.Causality.Poseidon
public import LurkProofs.Causality.NovaAugmented
public import LurkProofs.VM.CircuitGadgets

/-!
# Witness Causality and `Verified` Bundles for Pointer-VM Circuit Gadgets

Proves `GadgetCausal` (`*_causal`) and `Verified` (`*_verified`) for all 9 gadgets in
`Lurk/VM/CircuitGadgets.lean`:
- `poseidonHashPtrsCompact`
- `poseidonCommHashCompact`
- `condUnconsPair`
- `condOpenComm`
- `u64Add`
- `u64SubLt`
- `u64Mul`
- `u64DivRem`
- `u64Truncate`
-/

@[expose] public section

namespace LurkProofs.VM

open Lurk Lurk.VM

/-! ## Causality (`GadgetCausal`) -/

section Causality

variable {F H : Type} [PrimeField F]

omit [PrimeField F] in
private theorem vector_take_auxBelow (k : Nat) {n m : Nat} {v : Vector (Lin F) n}
    (hv : ∀ (i : Nat) (hi : i < n), v[i].auxBelow m) :
    AllWires.all (T := Vec (min k n)) (Lin.auxBelow m) (v.take k) := by
  intro i hi
  cases v
  simpa [Vector.take_eq_extract, Vector.extract, allWires_single] using
    hv i (Nat.lt_of_lt_of_le hi (Nat.min_le_right k n))

theorem poseidonHashPtrsCompact_causal (params : PoseidonParams F 5) :
    GadgetCausal (F := F) (H := H) (In := Both Ptr Ptr) (Out := Single)
      (fun ab => poseidonHashPtrsCompact params ab.1 ab.2) := by
  intro n ab hab
  simp only [poseidonHashPtrsCompact, allWires_both, allWires_ptr, allWires_single,
    opsCausal_scope, output_scope, size_scope] at hab ⊢
  have hinit : ∀ (i : Nat) (hi : i < 5),
      (#v[.const ((DomainTag.merkleArity4 : Nat) : F),
        ab.1.tag, ab.1.hash, ab.2.tag, ab.2.hash])[i].auxBelow n := by
    intro i hi
    match i with
    | 0 => trivial
    | 1 => exact hab.1.1
    | 2 => exact hab.1.2
    | 3 => exact hab.2.1
    | 4 => exact hab.2.2
  have hp := poseidonPermCompactGadget_causal (F := F) (H := H) params n
    #v[.const ((DomainTag.merkleArity4 : Nat) : F),
      ab.1.tag, ab.1.hash, ab.2.tag, ab.2.hash] hinit
  refine causal_bind_vec (Q := fun m (w : Lin F) => w.auxBelow m) hp fun m out _ hout => ?_
  simpa using hout 1 (by omega)

theorem poseidonCommHashCompact_causal (params : PoseidonParams F 5) :
    GadgetCausal (F := F) (H := H) (In := Both Single Ptr) (Out := Single)
      (fun sp => poseidonCommHashCompact params sp.1 sp.2) := by
  intro n sp hsp
  simp only [poseidonCommHashCompact, allWires_both, allWires_single, allWires_ptr,
    opsCausal_scope, output_scope, size_scope] at hsp ⊢
  have hinit : ∀ (i : Nat) (hi : i < 5),
      (#v[.const ((DomainTag.lurkCommTag : Nat) : F),
        sp.1, sp.2.tag, sp.2.hash, 0])[i].auxBelow n := by
    intro i hi
    match i with
    | 0 => trivial
    | 1 => exact hsp.1
    | 2 => exact hsp.2.1
    | 3 => exact hsp.2.2
    | 4 => trivial
  have hp := poseidonPermCompactGadget_causal (F := F) (H := H) params n
    #v[.const ((DomainTag.lurkCommTag : Nat) : F),
      sp.1, sp.2.tag, sp.2.hash, 0] hinit
  refine causal_bind_vec (Q := fun m (w : Lin F) => w.auxBelow m) hp fun m out _ hout => ?_
  simpa using hout 1 (by omega)

theorem condUnconsPair_causal {UserH : Type} [HasConsPreimage UserH F] (proj : H → UserH)
    (params : PoseidonParams F 5) (expectedTag : F) :
    GadgetCausal (F := F) (H := H) (In := Both Single Ptr) (Out := Both Ptr Ptr)
      (fun ap => condUnconsPair proj params ap.1 expectedTag ap.2) := by
  intro n ap hap
  simp only [condUnconsPair, allWires_both, allWires_single, allWires_ptr,
    opsCausal_scope, output_scope, size_scope] at hap ⊢
  have hgen : GenCausal n (fun h env =>
      if ap.1.eval env = 1 then
        match HasConsPreimage.consPreimage (proj h) (ap.2.hash.eval env) with
        | some (a, b) => #v[a.tag, a.hash, b.tag, b.hash]
        | none => #v[(0 : F), 0, 0, 0]
      else
        #v[(0 : F), 0, 0, 0]) :=
    GenCausal.of_lin₂_map (fun h act ph =>
      if act = 1 then
        match HasConsPreimage.consPreimage (proj h) ph with
        | some (a, b) => #v[a.tag, a.hash, b.tag, b.hash]
        | none => #v[(0 : F), 0, 0, 0]
      else
        #v[(0 : F), 0, 0, 0]) hap.1 hap.2.2
  have hw : OpsCausal n ((allocN 4 fun h env =>
      if ap.1.eval env = 1 then
        match HasConsPreimage.consPreimage (proj h) (ap.2.hash.eval env) with
        | some (a, b) => #v[a.tag, a.hash, b.tag, b.hash]
        | none => #v[(0 : F), 0, 0, 0]
      else
        #v[(0 : F), 0, 0, 0]).ops n) ∧
      ∀ (i : Nat) (hi : i < 4), ((allocN 4 fun h env =>
        if ap.1.eval env = 1 then
          match HasConsPreimage.consPreimage (proj h) (ap.2.hash.eval env) with
          | some (a, b) => #v[a.tag, a.hash, b.tag, b.hash]
          | none => #v[(0 : F), 0, 0, 0]
        else
          #v[(0 : F), 0, 0, 0]).output n)[i].auxBelow
        (n + (allocN 4 fun h env =>
          if ap.1.eval env = 1 then
            match HasConsPreimage.consPreimage (proj h) (ap.2.hash.eval env) with
            | some (a, b) => #v[a.tag, a.hash, b.tag, b.hash]
            | none => #v[(0 : F), 0, 0, 0]
          else
            #v[(0 : F), 0, 0, 0]).size n) := by
    refine ⟨by simpa using hgen, fun i hi => ?_⟩
    simp only [size_allocN, output_allocN, Vector.getElem_ofFn, Lin.auxBelow_var_aux]
    omega
  let Qout : Nat → Ptr (Lin F) × Ptr (Lin F) → Prop := fun m out =>
    (out.1.tag.auxBelow m ∧ out.1.hash.auxBelow m) ∧
      (out.2.tag.auxBelow m ∧ out.2.hash.auxBelow m)
  refine causal_bind_vec (Q := Qout) hw fun m1 w _ hw' => ?_
  let a : Ptr (Lin F) := ⟨w[0], w[1]⟩
  let b : Ptr (Lin F) := ⟨w[2], w[3]⟩
  have hab : AllWires.all (T := Both Ptr Ptr) (Lin.auxBelow m1) (a, b) :=
    ⟨⟨hw' 0 (by omega), hw' 1 (by omega)⟩, ⟨hw' 2 (by omega), hw' 3 (by omega)⟩⟩
  refine causal_bind_lin (Q := Qout)
    (poseidonHashPtrsCompact_causal (F := F) (H := H) params m1 (a, b) hab)
    fun m2 h hm12 _ => ?_
  refine causal_seq (Q := Qout) (by simp [condAssertEq]) fun m3 hm23 => ?_
  refine causal_seq (Q := Qout) (by simp [condAssertEq]) fun m4 hm34 => ?_
  have hm14 : m1 ≤ m4 := Nat.le_trans hm12 (Nat.le_trans hm23 hm34)
  simpa [Qout, a, b] using And.intro
    ⟨(hw' 0 (by omega)).mono hm14, (hw' 1 (by omega)).mono hm14⟩
    ⟨(hw' 2 (by omega)).mono hm14, (hw' 3 (by omega)).mono hm14⟩

theorem condOpenComm_causal {UserH : Type} [HasCommPreimage UserH F] (proj : H → UserH)
    (params : PoseidonParams F 5) :
    GadgetCausal (F := F) (H := H) (In := Pair) (Out := Both Single Ptr)
      (fun ad => condOpenComm proj params ad.1 ad.2) := by
  intro n ad had
  simp only [condOpenComm, allWires_both, allWires_single, allWires_ptr,
    opsCausal_scope, output_scope, size_scope] at had ⊢
  have hgen : GenCausal n (fun h env =>
      if ad.1.eval env = 1 then
        match HasCommPreimage.commPreimage (proj h) (ad.2.eval env) with
        | some (secret, payload) => #v[secret, payload.tag, payload.hash]
        | none => #v[(0 : F), 0, 0]
      else
        #v[(0 : F), 0, 0]) :=
    GenCausal.of_lin₂_map (fun h act dig =>
      if act = 1 then
        match HasCommPreimage.commPreimage (proj h) dig with
        | some (secret, payload) => #v[secret, payload.tag, payload.hash]
        | none => #v[(0 : F), 0, 0]
      else
        #v[(0 : F), 0, 0]) had.1 had.2
  have hw : OpsCausal n ((allocN 3 fun h env =>
      if ad.1.eval env = 1 then
        match HasCommPreimage.commPreimage (proj h) (ad.2.eval env) with
        | some (secret, payload) => #v[secret, payload.tag, payload.hash]
        | none => #v[(0 : F), 0, 0]
      else
        #v[(0 : F), 0, 0]).ops n) ∧
      ∀ (i : Nat) (hi : i < 3), ((allocN 3 fun h env =>
        if ad.1.eval env = 1 then
          match HasCommPreimage.commPreimage (proj h) (ad.2.eval env) with
          | some (secret, payload) => #v[secret, payload.tag, payload.hash]
          | none => #v[(0 : F), 0, 0]
        else
          #v[(0 : F), 0, 0]).output n)[i].auxBelow
        (n + (allocN 3 fun h env =>
          if ad.1.eval env = 1 then
            match HasCommPreimage.commPreimage (proj h) (ad.2.eval env) with
            | some (secret, payload) => #v[secret, payload.tag, payload.hash]
            | none => #v[(0 : F), 0, 0]
          else
            #v[(0 : F), 0, 0]).size n) := by
    refine ⟨by simpa using hgen, fun i hi => ?_⟩
    simp only [size_allocN, output_allocN, Vector.getElem_ofFn, Lin.auxBelow_var_aux]
    omega
  let Qout : Nat → Lin F × Ptr (Lin F) → Prop := fun m out =>
    out.1.auxBelow m ∧ out.2.tag.auxBelow m ∧ out.2.hash.auxBelow m
  refine causal_bind_vec (Q := Qout) hw fun m1 w _ hw' => ?_
  let secret : Lin F := w[0]
  let payload : Ptr (Lin F) := ⟨w[1], w[2]⟩
  have hsp : AllWires.all (T := Both Single Ptr) (Lin.auxBelow m1) (secret, payload) :=
    ⟨hw' 0 (by omega), ⟨hw' 1 (by omega), hw' 2 (by omega)⟩⟩
  refine causal_bind_lin (Q := Qout)
    (poseidonCommHashCompact_causal (F := F) (H := H) params m1 (secret, payload) hsp)
    fun m2 h hm12 _ => ?_
  refine causal_seq (Q := Qout) (by simp [condAssertEq]) fun m3 hm23 => ?_
  have hm13 : m1 ≤ m3 := Nat.le_trans hm12 hm23
  simpa [Qout, secret, payload] using
    ⟨(hw' 0 (by omega)).mono hm13, (hw' 1 (by omega)).mono hm13, (hw' 2 (by omega)).mono hm13⟩

theorem u64Add_causal :
    GadgetCausal (F := F) (H := H) (In := Triple Single Single Single) (Out := Single)
      (fun cab => u64Add cab.1 cab.2.1 cab.2.2) := by
  intro n cab hcab
  simp only [u64Add, allWires_both, allWires_single, opsCausal_scope, output_scope,
    size_scope] at hcab ⊢
  obtain ⟨hact, ha, hb⟩ := hcab
  let Qout : Nat → Lin F → Prop := fun m w => w.auxBelow m
  refine causal_bind_lin (Q := Qout)
    (mul_causal (F := F) (H := H) n (cab.1, cab.2.1) ⟨hact, ha⟩) fun m1 a' hm01 ha' => ?_
  refine causal_bind_lin (Q := Qout)
    (mul_causal (F := F) (H := H) m1 (cab.1, cab.2.2) ⟨hact.mono hm01, hb.mono hm01⟩)
    fun m2 b' hm12 hb' => ?_
  refine causal_bind_vec (Q := Qout)
    (toBits_causal (F := F) (H := H) 65 m2 (a' + b') ⟨ha'.mono hm12, hb'⟩)
    fun m3 bits _ hbits => ?_
  exact fromBits_causal (F := F) (H := H) 64 m3 (bits.take 64) (vector_take_auxBelow 64 hbits)

theorem u64SubLt_causal :
    GadgetCausal (F := F) (H := H) (In := Triple Single Single Single) (Out := Pair)
      (fun cab => u64SubLt cab.1 cab.2.1 cab.2.2) := by
  intro n cab hcab
  simp only [u64SubLt, allWires_both, allWires_single, opsCausal_scope, output_scope,
    size_scope] at hcab ⊢
  obtain ⟨hact, ha, hb⟩ := hcab
  let Qout : Nat → Lin F × Lin F → Prop := fun m out => out.1.auxBelow m ∧ out.2.auxBelow m
  refine causal_bind_lin (Q := Qout)
    (mul_causal (F := F) (H := H) n (cab.1, cab.2.1) ⟨hact, ha⟩) fun m1 a' hm01 ha' => ?_
  refine causal_bind_lin (Q := Qout)
    (mul_causal (F := F) (H := H) m1 (cab.1, cab.2.2) ⟨hact.mono hm01, hb.mono hm01⟩)
    fun m2 b' hm12 hb' => ?_
  refine causal_bind_vec (Q := Qout)
    (toBits_causal (F := F) (H := H) 65 m2 _ ⟨⟨ha'.mono hm12, trivial⟩, hb'⟩)
    fun m3 bits _ hbits => ?_
  have hfb := (fromBits_causal (F := F) (H := H) 64 m3 (bits.take 64)
    (vector_take_auxBelow 64 hbits)).2
  simp only [fromBits, Circuit.output_pure, Circuit.size_pure, Nat.add_zero, allWires_single] at hfb
  simp only [fromBits, opsCausal_bind_eq, Circuit.output_bind_eq, Circuit.size_bind,
    opsCausal_pure, Circuit.output_pure, Circuit.size_pure, Nat.add_zero, true_and, Qout]
  exact ⟨hfb, hbits 64 (by omega)⟩

theorem u64Mul_causal :
    GadgetCausal (F := F) (H := H) (In := Triple Single Single Single) (Out := Single)
      (fun cab => u64Mul cab.1 cab.2.1 cab.2.2) := by
  intro n cab hcab
  simp only [u64Mul, allWires_both, allWires_single, opsCausal_scope, output_scope,
    size_scope] at hcab ⊢
  obtain ⟨hact, ha, hb⟩ := hcab
  let Qout : Nat → Lin F → Prop := fun m w => w.auxBelow m
  refine causal_bind_lin (Q := Qout)
    (mul_causal (F := F) (H := H) n (cab.1, cab.2.1) ⟨hact, ha⟩) fun m1 a' hm01 ha' => ?_
  refine causal_bind_lin (Q := Qout)
    (mul_causal (F := F) (H := H) m1 (cab.1, cab.2.2) ⟨hact.mono hm01, hb.mono hm01⟩)
    fun m2 b' hm12 hb' => ?_
  refine causal_bind_lin (Q := Qout)
    (mul_causal (F := F) (H := H) m2 (a', b') ⟨ha'.mono hm12, hb'⟩) fun m3 prod _ hprod => ?_
  refine causal_bind_vec (Q := Qout)
    (toBits_causal (F := F) (H := H) 128 m3 prod hprod) fun m4 bits _ hbits => ?_
  exact fromBits_causal (F := F) (H := H) 64 m4 (bits.take 64) (vector_take_auxBelow 64 hbits)

theorem u64DivRem_causal :
    GadgetCausal (F := F) (H := H) (In := Triple Single Single Single) (Out := Pair)
      (fun cab => u64DivRem cab.1 cab.2.1 cab.2.2) := by
  intro n cab hcab
  simp only [u64DivRem, allWires_both, allWires_single, opsCausal_scope, output_scope,
    size_scope, opsCausal_bind_guard, output_bind_guard, size_bind_guard] at hcab ⊢
  obtain ⟨hact, ha, hb⟩ := hcab
  let Qout : Nat → Lin F × Lin F → Prop := fun m out => out.1.auxBelow m ∧ out.2.auxBelow m
  refine causal_bind_lin (Q := Qout)
    (mul_causal (F := F) (H := H) n (cab.1, cab.2.1) ⟨hact, ha⟩) fun m1 aSafe hm01 haSafe => ?_
  refine causal_bind_lin (Q := Qout)
    (select_causal (F := F) (H := H) m1 (cab.1, (cab.2.2, (1 : Lin F)))
      ⟨hact.mono hm01, hb.mono hm01, trivial⟩)
    fun m2 bSafe hm12 hbSafe => ?_
  have haSafe2 : aSafe.auxBelow m2 := haSafe.mono hm12
  let genQR : H → Env F → Vector F 2 := fun _ env =>
    let aNat := PrimeField.toNat (aSafe.eval env)
    let bNat := PrimeField.toNat (bSafe.eval env)
    if bNat = 0 then #v[(0 : F), 0]
    else #v[((aNat / bNat : Nat) : F), ((aNat % bNat : Nat) : F)]
  have hgen : GenCausal m2 genQR :=
    GenCausal.of_lin₂_map (fun _ av bv =>
      let aNat := PrimeField.toNat av
      let bNat := PrimeField.toNat bv
      if bNat = 0 then #v[(0 : F), 0]
      else #v[((aNat / bNat : Nat) : F), ((aNat % bNat : Nat) : F)]) haSafe2 hbSafe
  have hqr : OpsCausal m2 ((allocN 2 genQR).ops m2) ∧
      ∀ (i : Nat) (hi : i < 2),
        ((allocN 2 genQR).output m2)[i].auxBelow (m2 + (allocN 2 genQR).size m2) := by
    refine ⟨by simpa using hgen, fun i hi => ?_⟩
    simp only [size_allocN, output_allocN, Vector.getElem_ofFn, Lin.auxBelow_var_aux]
    omega
  refine causal_bind_vec (Q := Qout) hqr fun m3 qr hm23 hqr' => ?_
  have hq3 : qr[0].auxBelow m3 := hqr' 0 (by omega)
  have hr3 : qr[1].auxBelow m3 := hqr' 1 (by omega)
  have hbSafe3 : bSafe.auxBelow m3 := hbSafe.mono hm23
  refine causal_bind_vec (Q := Qout) (toBits_causal (F := F) (H := H) 64 m3 qr[0] hq3)
    fun m4 _ hm34 _ => ?_
  refine causal_bind_vec (Q := Qout) (toBits_causal (F := F) (H := H) 64 m4 qr[1] (hr3.mono hm34))
    fun m5 _ hm45 _ => ?_
  have hm35 : m3 ≤ m5 := Nat.le_trans hm34 hm45
  refine causal_bind_vec (Q := Qout)
    (toBits_causal (F := F) (H := H) 64 m5 _
      ⟨⟨hbSafe3.mono hm35, trivial⟩, hr3.mono hm35⟩)
    fun m6 _ hm56 _ => ?_
  have hm36 : m3 ≤ m6 := Nat.le_trans hm35 hm56
  refine causal_bind_lin (Q := Qout)
    (mul_causal (F := F) (H := H) m6 (qr[0], bSafe) ⟨hq3.mono hm36, hbSafe3.mono hm36⟩)
    fun m7 _ hm67 _ => ?_
  refine causal_seq (Q := Qout) (by simp [assertEq]) fun m8 hm78 => ?_
  have hm38 : m3 ≤ m8 := Nat.le_trans hm36 (Nat.le_trans hm67 hm78)
  simpa [Qout] using ⟨hq3.mono hm38, hr3.mono hm38⟩

theorem u64Truncate_causal (fullBits : Nat := 255) :
    GadgetCausal (F := F) (H := H) (In := Pair) (Out := Single)
      (fun ax => u64Truncate ax.1 ax.2 fullBits) := by
  intro n ax hax
  simp only [u64Truncate, allWires_both, allWires_single, opsCausal_scope, output_scope,
    size_scope, opsCausal_bind_guard, output_bind_guard, size_bind_guard] at hax ⊢
  let Qout : Nat → Lin F → Prop := fun m w => w.auxBelow m
  refine causal_bind_lin (Q := Qout)
    (mul_causal (F := F) (H := H) n (ax.1, ax.2) hax) fun m1 x' _ hx' => ?_
  refine causal_bind_vec (Q := Qout)
    (toBitsCanonical_causal (F := F) (H := H) fullBits m1 x' hx') fun m2 bits _ hbits => ?_
  exact fromBits_causal (F := F) (H := H) (min 64 fullBits) m2 (bits.take 64)
    (vector_take_auxBelow 64 hbits)

theorem condAssertValTag_causal :
    GadgetCausal (F := F) (H := H) (In := Pair) (Out := UnitShape)
      (fun at_ => condAssertValTag at_.1 at_.2) := by
  intro n at_ hat
  simp only [condAssertValTag, allWires_both, allWires_single,
    opsCausal_scope, output_scope, size_scope, opsCausal_bind_guard, output_bind_guard,
    size_bind_guard] at hat ⊢
  let Qout : Nat → Unit → Prop := fun _ _ => True
  refine causal_bind_lin (Q := Qout) (mul_causal (F := F) (H := H) n at_ hat)
    fun m1 gated _ hgated => ?_
  refine causal_bind_vec (Q := Qout) (toBits_causal (F := F) (H := H) 3 m1 gated hgated)
    fun _ _ _ _ => ?_
  simp [Qout]

theorem condAssertNilCanon_causal :
    GadgetCausal (F := F) (H := H) (In := Both Single Ptr) (Out := UnitShape)
      (fun ap => condAssertNilCanon ap.1 ap.2) := by
  intro n ap hap
  simp only [condAssertNilCanon, allWires_both, allWires_single, allWires_ptr,
    opsCausal_scope, output_scope, size_scope] at hap ⊢
  let Qout : Nat → Unit → Prop := fun _ _ => True
  refine causal_bind_lin (Q := Qout) (isZero_causal (F := F) (H := H) n ap.2.tag hap.2.1)
    fun m1 isNil hm01 hisNil => ?_
  refine causal_bind_lin (Q := Qout)
    (boolAnd_causal (F := F) (H := H) m1 (ap.1, isNil) ⟨hap.1.mono hm01, hisNil⟩)
    fun m2 activeNil _ _ => ?_
  simp [condAssertEq, Qout]

theorem condU64HashGate_causal (u64Tag : F) :
    GadgetCausal (F := F) (H := H) (In := Both Single Ptr) (Out := Single)
      (fun ap => condU64HashGate ap.1 u64Tag ap.2) := by
  intro n ap hap
  simp only [condU64HashGate, allWires_both, allWires_single, allWires_ptr,
    opsCausal_scope, output_scope, size_scope] at hap ⊢
  let Qout : Nat → Lin F → Prop := fun m w => w.auxBelow m
  refine causal_bind_lin (Q := Qout)
    (isEqual_causal (F := F) (H := H) n (ap.2.tag, .const u64Tag) ⟨hap.2.1, trivial⟩)
    fun m1 isU64 hm01 hisU64 => ?_
  refine causal_bind_lin (Q := Qout)
    (boolAnd_causal (F := F) (H := H) m1 (ap.1, isU64) ⟨hap.1.mono hm01, hisU64⟩)
    fun m2 activeU64 hm12 hactiveU64 => ?_
  exact mul_causal (F := F) (H := H) m2 (activeU64, ap.2.hash)
    ⟨hactiveU64, hap.2.2.mono (Nat.le_trans hm01 hm12)⟩

end Causality

/-! ## Bundled Verification (`Verified`) -/

section Verified

variable {F H : Type} [FieldModel F]

theorem poseidonHashPtrsCompact_verified (params : PoseidonParams F 5) :
    (poseidonHashPtrsCompactSpec (F := F) (H := H) params).Verified
      (fun ab => poseidonHashPtrsCompact (H := H) params ab.1 ab.2) :=
  ⟨poseidonHashPtrsCompact_implements params, poseidonHashPtrsCompact_causal params⟩

theorem poseidonCommHashCompact_verified (params : PoseidonParams F 5) :
    (poseidonCommHashCompactSpec (F := F) (H := H) params).Verified
      (fun sp => poseidonCommHashCompact (H := H) params sp.1 sp.2) :=
  ⟨poseidonCommHashCompact_implements params, poseidonCommHashCompact_causal params⟩

theorem condUnconsPair_verified {UserH : Type} [HasConsPreimage UserH F] (proj : H → UserH)
    (params : PoseidonParams F 5) (expectedTag : F) :
    (condUnconsPairSpec (F := F) (H := H) proj params expectedTag).Verified
      (fun ap => condUnconsPair (H := H) proj params ap.1 expectedTag ap.2) :=
  ⟨condUnconsPair_implements proj params expectedTag,
   condUnconsPair_causal proj params expectedTag⟩

theorem condOpenComm_verified {UserH : Type} [HasCommPreimage UserH F] (proj : H → UserH)
    (params : PoseidonParams F 5) :
    (condOpenCommSpec (F := F) (H := H) proj params).Verified
      (fun ad => condOpenComm (H := H) proj params ad.1 ad.2) :=
  ⟨condOpenComm_implements proj params, condOpenComm_causal proj params⟩

theorem u64Add_verified (hmod : 2 ^ 65 ≤ FieldModel.modulus F) :
    (u64AddSpec (F := F) (H := H)).Verified
      (fun cab => u64Add (H := H) cab.1 cab.2.1 cab.2.2) :=
  ⟨u64Add_implements hmod, u64Add_causal⟩

theorem u64SubLt_verified (hmod : 2 ^ 65 ≤ FieldModel.modulus F) :
    (u64SubLtSpec (F := F) (H := H)).Verified
      (fun cab => u64SubLt (H := H) cab.1 cab.2.1 cab.2.2) :=
  ⟨u64SubLt_implements hmod, u64SubLt_causal⟩

theorem u64Mul_verified (hmod : 2 ^ 128 ≤ FieldModel.modulus F) :
    (u64MulSpec (F := F) (H := H)).Verified
      (fun cab => u64Mul (H := H) cab.1 cab.2.1 cab.2.2) :=
  ⟨u64Mul_implements hmod, u64Mul_causal⟩

theorem u64DivRem_verified (hmod : 2 ^ 129 ≤ FieldModel.modulus F) :
    (u64DivRemSpec (F := F) (H := H)).Verified
      (fun cab => u64DivRem (H := H) cab.1 cab.2.1 cab.2.2) :=
  ⟨u64DivRem_implements hmod, u64DivRem_causal⟩

theorem u64Truncate_verified (fullBits : Nat := 255)
    (h64 : 64 ≤ fullBits)
    (hmod64 : 2 ^ 64 ≤ FieldModel.modulus F)
    (hfull : FieldModel.modulus F ≤ 2 ^ fullBits) :
    (u64TruncateSpec (F := F) (H := H)).Verified
      (fun ax => u64Truncate (H := H) ax.1 ax.2 fullBits) :=
  ⟨u64Truncate_implements fullBits h64 hmod64 hfull, u64Truncate_causal fullBits⟩

theorem condAssertValTag_verified (hmod : 2 ^ 3 ≤ FieldModel.modulus F) :
    (condAssertValTagSpec (F := F) (H := H)).Verified
      (fun at_ => condAssertValTag (H := H) at_.1 at_.2) :=
  ⟨condAssertValTag_implements hmod, condAssertValTag_causal⟩

theorem condAssertNilCanon_verified :
    (condAssertNilCanonSpec (F := F) (H := H)).Verified
      (fun ap => condAssertNilCanon (H := H) ap.1 ap.2) :=
  ⟨condAssertNilCanon_implements, condAssertNilCanon_causal⟩

theorem condU64HashGate_verified (u64Tag : F) :
    (condU64HashGateSpec (F := F) (H := H) u64Tag).Verified
      (fun ap => condU64HashGate (H := H) ap.1 u64Tag ap.2) :=
  ⟨condU64HashGate_implements u64Tag, condU64HashGate_causal u64Tag⟩

end Verified

end LurkProofs.VM
