module

public import LurkProofs.ReferenceField
public import LurkProofs.Witness
public import LurkProofs.Compiler
public import LurkProofs.Causality.Helpers
public import LurkProofs.Causality.Basic
public import LurkProofs.Causality.Bool
public import LurkProofs.Causality.Bits
public import LurkProofs.Causality.Mux
public import LurkProofs.Causality.Cons
public import LurkProofs.Causality.Curve
public import LurkProofs.Causality.Transcript
public import LurkProofs.Gadgets.Poseidon

/-!
# Compositional causality proofs and end-to-end `Fp p` R1CS verification

Re-exports the split causality modules (`Causality.{Helpers,Basic,Bool,Bits,Mux,Cons}`) and
temporarily retains the Poseidon causality proofs and end-to-end `Fp p` R1CS verification chain
until Wave 4B lands `Causality/Poseidon.lean`.
-/

@[expose] public section

namespace Lurk

/-! ## Poseidon gadgets (`Lurk/Gadgets/Poseidon.lean`) -/

section PoseidonCausality

variable {F H : Type} [PrimeField F]

theorem sboxGadget_causal (exp : SboxExp) :
    GadgetCausal (F := F) (H := H) (In := Single) (Out := Single) (sboxGadget exp) := by
  intro n x hx
  simp only [sboxGadget, allWires_single, opsCausal_scope, output_scope, size_scope] at hx ⊢
  cases exp with
  | pow5 =>
      have h1 := square_causal (F := F) (H := H) n x hx
      refine causal_bind_lin (Q := fun m (r : Lin F) => r.auxBelow m) h1 fun m1 x2 hnm1 hx2 => ?_
      have h2 := square_causal (F := F) (H := H) m1 x2 hx2
      refine causal_bind_lin (Q := fun m (r : Lin F) => r.auxBelow m) h2 fun m2 x4 hm12 hx4 => ?_
      exact mul_causal m2 (x4, x) ⟨hx4, hx.mono (Nat.le_trans hnm1 hm12)⟩
  | pow7 =>
      have h1 := square_causal (F := F) (H := H) n x hx
      refine causal_bind_lin (Q := fun m (r : Lin F) => r.auxBelow m) h1 fun m1 x2 hnm1 hx2 => ?_
      have h2 := square_causal (F := F) (H := H) m1 x2 hx2
      refine causal_bind_lin (Q := fun m (r : Lin F) => r.auxBelow m) h2 fun m2 x4 hm12 hx4 => ?_
      have h3 := mul_causal (F := F) (H := H) m2 (x4, x2) ⟨hx4, hx2.mono hm12⟩
      refine causal_bind_lin (Q := fun m (r : Lin F) => r.auxBelow m) h3 fun m3 x6 hm23 hx6 => ?_
      exact mul_causal m3 (x6, x) ⟨hx6, hx.mono (Nat.le_trans hnm1 (Nat.le_trans hm12 hm23))⟩

omit [PrimeField F] in
private theorem addRoundConstantsLin_auxBelow {t n : Nat} (rc : Vector F t)
    {s : Vector (Lin F) t} (hs : ∀ (i : Nat) (hi : i < t), s[i].auxBelow n) :
    ∀ (i : Nat) (hi : i < t), (addRoundConstantsLin rc s)[i].auxBelow n := by
  intro i hi
  simp only [addRoundConstantsLin, Vector.getElem_ofFn, Lin.auxBelow_add, Lin.auxBelow_const,
    and_true]
  exact hs i hi

private theorem linDotAux_auxBelow {t n : Nat} (row : Vector F t) {s : Vector (Lin F) t}
    (hs : ∀ (i : Nat) (hi : i < t), s[i].auxBelow n) :
    ∀ (k : Nat) (hk : k ≤ t), (linDotAux row s k hk).auxBelow n := by
  intro k hk
  induction k with
  | zero => trivial
  | succ k ih =>
      cases k with
      | zero => exact hs 0 (by omega)
      | succ k' => exact ⟨ih (by omega), hs (k' + 1) (by omega)⟩

private theorem mdsMulLin_auxBelow {t n : Nat} (mds : Vector (Vector F t) t)
    {s : Vector (Lin F) t} (hs : ∀ (i : Nat) (hi : i < t), s[i].auxBelow n) :
    ∀ (i : Nat) (hi : i < t), (mdsMulLin mds s)[i].auxBelow n := by
  intro i hi
  simp only [mdsMulLin, Vector.getElem_ofFn, linDot]
  exact linDotAux_auxBelow mds[i] hs t (Nat.le_refl t)

omit [PrimeField F] in
private theorem mapPrefixAux_causal {t : Nat} {f : Lin F → Circuit F H (Lin F)}
    (hf : GadgetCausal (In := Single) (Out := Single) f)
    (s : Vector (Lin F) t) :
    ∀ (k : Nat) (hk : k ≤ t) (n : Nat),
      (∀ (i : Nat) (hi : i < t), s[i].auxBelow n) →
      OpsCausal n ((mapPrefixAux f s k hk).ops n) ∧
        ∀ (i : Nat) (hi : i < k),
          ((mapPrefixAux f s k hk).output n)[i].auxBelow (n + (mapPrefixAux f s k hk).size n) := by
  intro k
  induction k with
  | zero =>
      intro _ n _
      refine ⟨by simp [mapPrefixAux], fun i hi => by omega⟩
  | succ k ih =>
      intro hk n hs
      simp only [mapPrefixAux]
      let Qk : Nat → Vector (Lin F) (k + 1) → Prop :=
        fun m v => ∀ (i : Nat) (hi : i < k + 1), v[i].auxBelow m
      have hinit := ih (Nat.le_of_succ_le hk) n hs
      refine causal_bind_vec (Q := Qk) hinit fun m1 v hnm1 hv => ?_
      have hy := hf m1 s[k] ((hs k hk).mono hnm1)
      refine causal_bind_lin (Q := Qk) hy fun m2 y hm12 hy' => ?_
      refine ⟨by simp, fun i hi => ?_⟩
      simp only [Circuit.output_pure, Circuit.size_pure, Nat.add_zero]
      by_cases hlt : i < k
      · rw [Vector.getElem_push_lt hlt]
        exact (hv i hlt).mono hm12
      · have heq : i = k := by omega
        subst heq
        rw [Vector.getElem_push_eq]
        exact hy'

private theorem materializeTailAux_causal {t : Nat} (s : Vector (Lin F) t) :
    ∀ (k : Nat) (hk : k ≤ t) (n : Nat),
      (∀ (i : Nat) (hi : i < t), s[i].auxBelow n) →
      OpsCausal n ((materializeTailAux (H := H) s k hk).ops n) ∧
        ∀ (i : Nat) (hi : i < k),
          ((materializeTailAux (H := H) s k hk).output n)[i].auxBelow
            (n + (materializeTailAux (H := H) s k hk).size n) := by
  intro k
  induction k with
  | zero =>
      intro _ n _
      refine ⟨by simp [materializeTailAux], fun i hi => by omega⟩
  | succ k ih =>
      cases k with
      | zero =>
          intro hk n hs
          refine ⟨by simp [materializeTailAux], fun i hi => ?_⟩
          have hi0 : i = 0 := by omega
          subst hi0
          simpa [materializeTailAux] using hs 0 (by omega)
      | succ k' =>
          intro hk n hs
          unfold materializeTailAux
          let Qk : Nat → Vector (Lin F) (k' + 2) → Prop :=
            fun m v => ∀ (i : Nat) (hi : i < k' + 2), v[i].auxBelow m
          have hinit := ih (Nat.le_of_succ_le hk) n hs
          refine causal_bind_vec (Q := Qk) hinit fun m1 v hnm1 hv => ?_
          have hy := materialize_causal (F := F) (H := H) "materialize" m1 s[k' + 1]
            ((hs (k' + 1) hk).mono hnm1)
          refine causal_bind_lin (Q := Qk) hy fun m2 y hm12 hy' => ?_
          refine ⟨by simp, fun i hi => ?_⟩
          simp only [Circuit.output_pure, Circuit.size_pure, Nat.add_zero]
          by_cases hlt : i < k' + 1
          · rw [Vector.getElem_push_lt hlt]
            exact (hv i hlt).mono hm12
          · have heq : i = k' + 1 := by omega
            subst heq
            rw [Vector.getElem_push_eq]
            exact hy'

theorem materializeTail_causal {t : Nat} :
    GadgetCausal (F := F) (H := H) (In := Vec t) (Out := Vec t) materializeTail := by
  intro n s hs
  exact materializeTailAux_causal s t (Nat.le_refl t) n hs

theorem fullRoundGadget_causal {t : Nat} (exp : SboxExp) (mds : Vector (Vector F t) t)
    (rc : Vector F t) :
    GadgetCausal (F := F) (H := H) (In := Vec t) (Out := Vec t)
      (fullRoundGadget exp mds rc) := by
  intro n s hs
  simp only [fullRoundGadget, mapVecCircuit, allWires_vecOf, allWires_single,
    opsCausal_scope, output_scope, size_scope] at hs ⊢
  let Qt : Nat → Vector (Lin F) t → Prop :=
    fun m v => ∀ (i : Nat) (hi : i < t), v[i].auxBelow m
  have hs1 := addRoundConstantsLin_auxBelow rc hs
  have hmap := mapPrefixAux_causal (F := F) (H := H) (sboxGadget_causal (F := F) (H := H) exp)
    (addRoundConstantsLin rc s) t (Nat.le_refl t) n hs1
  refine causal_bind_vec (Q := Qt) hmap fun m v _ hv => ?_
  simpa using mdsMulLin_auxBelow mds hv

theorem partialRoundGadget_causal {t : Nat} (exp : SboxExp) (mds : Vector (Vector F t) t)
    (rc : Vector F t) (doMaterialize : Bool := true) :
    GadgetCausal (F := F) (H := H) (In := Vec t) (Out := Vec t)
      (fun s => partialRoundGadget exp mds rc s doMaterialize) := by
  intro n s hs
  simp only [partialRoundGadget, allWires_vecOf, allWires_single, opsCausal_scope,
    output_scope, size_scope] at hs ⊢
  let Qt : Nat → Vector (Lin F) t → Prop :=
    fun m v => ∀ (i : Nat) (hi : i < t), v[i].auxBelow m
  have hs1 := addRoundConstantsLin_auxBelow rc hs
  by_cases ht : 0 < t
  · simp only [ht, ↓reduceDIte]
    have hy0 := sboxGadget_causal (F := F) (H := H) exp n (addRoundConstantsLin rc s)[0]
      (hs1 0 ht)
    refine causal_bind_lin (Q := Qt) hy0 fun m1 y0 hnm1 hy0' => ?_
    have hs2 : ∀ (i : Nat) (hi : i < t),
        (Vector.ofFn fun j : Fin t =>
          if j.val = 0 then y0 else (addRoundConstantsLin rc s)[j])[i].auxBelow m1 := by
      intro i hi
      simp only [Vector.getElem_ofFn]
      split_ifs
      · exact hy0'
      · exact (hs1 i hi).mono hnm1
    cases doMaterialize with
    | false =>
        simp only [Bool.false_eq_true, ↓reduceIte]
        refine causal_bind_vec (Q := Qt) (c := pure _) ⟨by simp, by simpa using hs2⟩
          fun m2 v _ hv => ?_
        simpa using mdsMulLin_auxBelow mds hv
    | true =>
        simp only [↓reduceIte]
        have hmat := materializeTailAux_causal (F := F) (H := H)
          (Vector.ofFn fun j : Fin t => if j.val = 0 then y0 else (addRoundConstantsLin rc s)[j])
          t (Nat.le_refl t) m1 hs2
        refine causal_bind_vec (Q := Qt) hmat fun m2 v _ hv => ?_
        simpa using mdsMulLin_auxBelow mds hv
  · simp only [ht, ↓reduceDIte]
    simpa using mdsMulLin_auxBelow mds hs1

private theorem fullRoundsLoopGadget_causal {t : Nat} (params : PoseidonParams F t) :
    ∀ (k offset : Nat) (hk : offset + k ≤ 2 * params.halfFullRounds + params.partialRounds),
      GadgetCausal (F := F) (H := H) (In := Vec t) (Out := Vec t)
        (fullRoundsLoopGadget params offset k hk) := by
  intro k
  induction k with
  | zero =>
      intro offset _ n s hs
      simpa [fullRoundsLoopGadget] using hs
  | succ k ih =>
      intro offset hk n s hs
      simp only [fullRoundsLoopGadget, allWires_vecOf, allWires_single] at hs ⊢
      let Qt : Nat → Vector (Lin F) t → Prop :=
        fun m v => ∀ (i : Nat) (hi : i < t), v[i].auxBelow m
      have h1 := fullRoundGadget_causal (F := F) (H := H) params.sboxExp params.mds
        params.roundConstants[offset] n s hs
      refine causal_bind_vec (Q := Qt) h1 fun m v _ hv => ?_
      exact ih (offset + 1) (by omega) m v hv

private theorem partialRoundsLoopGadget_causal {t : Nat} (params : PoseidonParams F t)
    (materializePeriod : Nat) :
    ∀ (k offset : Nat) (hk : offset + k ≤ 2 * params.halfFullRounds + params.partialRounds),
      GadgetCausal (F := F) (H := H) (In := Vec t) (Out := Vec t)
        (partialRoundsLoopGadget params materializePeriod offset k hk) := by
  intro k
  induction k with
  | zero =>
      intro offset _ n s hs
      simpa [partialRoundsLoopGadget] using hs
  | succ k ih =>
      intro offset hk n s hs
      simp only [partialRoundsLoopGadget, allWires_vecOf, allWires_single] at hs ⊢
      let Qt : Nat → Vector (Lin F) t → Prop :=
        fun m v => ∀ (i : Nat) (hi : i < t), v[i].auxBelow m
      have h1 := partialRoundGadget_causal (F := F) (H := H) params.sboxExp params.mds
        params.roundConstants[offset]
        (materializePeriod > 0 &&
          (offset - params.halfFullRounds + 1) % materializePeriod == 0) n s hs
      refine causal_bind_vec (Q := Qt) h1 fun m v _ hv => ?_
      exact ih (offset + 1) (by omega) m v hv

theorem poseidonPermGadget_causal {t : Nat} (params : PoseidonParams F t)
    (materializePeriod : Nat := 1) :
    GadgetCausal (F := F) (H := H) (In := Vec t) (Out := Vec t)
      (fun s => poseidonPermGadget params s materializePeriod) := by
  intro n s hs
  simp only [poseidonPermGadget, allWires_vecOf, allWires_single, opsCausal_scope,
    output_scope, size_scope] at hs ⊢
  let Qt : Nat → Vector (Lin F) t → Prop :=
    fun m v => ∀ (i : Nat) (hi : i < t), v[i].auxBelow m
  have h1 := fullRoundsLoopGadget_causal (F := F) (H := H) params params.halfFullRounds 0
    (by omega) n s hs
  refine causal_bind_vec (Q := Qt) h1 fun m1 v1 _ hv1 => ?_
  have h2 := partialRoundsLoopGadget_causal (F := F) (H := H) params materializePeriod
    params.partialRounds params.halfFullRounds (by omega) m1 v1 hv1
  refine causal_bind_vec (Q := Qt) h2 fun m2 v2 _ hv2 => ?_
  exact fullRoundsLoopGadget_causal (F := F) (H := H) params params.halfFullRounds
    (params.halfFullRounds + params.partialRounds) (by omega) m2 v2 hv2

theorem poseidonHash2Gadget_causal (params : PoseidonParams F 3)
    (materializePeriod : Nat := 1) :
    GadgetCausal (F := F) (H := H) (In := Pair) (Out := Single)
      (fun xy => poseidonHash2Gadget params xy.1 xy.2 materializePeriod) := by
  intro n xy hxy
  simp only [poseidonHash2Gadget, allWires_both, allWires_single, opsCausal_scope,
    output_scope, size_scope] at hxy ⊢
  have hinit : ∀ (i : Nat) (hi : i < 3),
      (#v[.const ((DomainTag.merkleArity2 : Nat) : F), xy.1, xy.2])[i].auxBelow n := by
    intro i hi
    match i with
    | 0 => trivial
    | 1 => exact hxy.1
    | 2 => exact hxy.2
  have hperm := poseidonPermGadget_causal (F := F) (H := H) params materializePeriod n
    #v[.const ((DomainTag.merkleArity2 : Nat) : F), xy.1, xy.2] hinit
  refine causal_bind_vec (Q := fun m (w : Lin F) => w.auxBelow m) hperm fun m out _ hout => ?_
  simpa using hout 1 (by omega)

end PoseidonCausality

/-! ## End-to-end compiled `R1CS.isSat` theorems on runtime `Fp p` -/

section EndToEndFp

variable {p : Nat} [Fact (Nat.Prime p)] [Fact (2 < p)] {H : Type}

/-- End-to-end compiled **Soundness** of `isEqual` on the runtime reference field `Fp p`:
any witness `aux` and public inputs `pub` of size 2 satisfying the compiled R1CS shape force the
output wire to evaluate to `1` if `pub[0] = pub[1]` and `0` otherwise. -/
theorem isEqual_fp_endToEnd_sound (c : Compiled (Fp p) H)
    (hcomp : (isEqual (F := Fp p) (H := H) (pubInput 0) (pubInput 1)).compile 2 = .ok c)
    (aux pub : Array (Fp p)) (haux : aux.size = c.shape.numAux) (hpub : pub.size = 2)
    (hsat : c.shape.isSat (R1CS.assemble aux pub) = true) :
    ((isEqual (F := Fp p) (H := H) (pubInput 0) (pubInput 1)).output 0).eval
        (Env.ofArrays pub aux) =
      if pub.getD 0 0 = pub.getD 1 0 then 1 else 0 := by
  have hpost := Circuit.compile_sound_isSat
    (main := fun xy : Pair (Lin (Fp p)) => isEqual xy.1 xy.2)
    (S := isEqualSpec (F := Fp p) (H := H))
    (isEqualWith_sound (isZero_sound (F := Fp p) (H := H)))
    (x := (pubInput 0, pubInput 1)) hcomp haux hpub trivial hsat
  simpa [isEqualSpec, pubInput, Env.ofArrays] using hpost

/-- End-to-end compiled **Completeness** of `isEqual` on the runtime reference field `Fp p`:
running the executable witness generator `c.witgen h pub` on any 2 public inputs always satisfies
every R1CS row (`c.isSat h pub = true`). -/
theorem isEqual_fp_endToEnd_complete (c : Compiled (Fp p) H)
    (hcomp : (isEqual (F := Fp p) (H := H) (pubInput 0) (pubInput 1)).compile 2 = .ok c)
    (h : H) (pub : Array (Fp p)) (hpub : pub.size = 2) :
    c.isSat h pub = true := by
  have hcausal : OpsCausal 0 ((isEqual (F := Fp p) (H := H) (pubInput 0) (pubInput 1)).ops 0) :=
    (isEqual_causal (F := Fp p) (H := H) 0 (pubInput 0, pubInput 1) ⟨trivial, trivial⟩).1
  exact Circuit.compile_complete_isSat
    (main := fun xy : Pair (Lin (Fp p)) => isEqual xy.1 xy.2)
    (S := isEqualSpec (F := Fp p) (H := H))
    (isEqualWith_complete (isZero_complete (F := Fp p) (H := H)))
    (x := (pubInput 0, pubInput 1)) hcomp hcausal hpub trivial trivial

/-- End-to-end compiled **Soundness** of `toBitsStrict k p` on runtime `Fp p`:
any satisfying R1CS assignment forces the `k` output wires to be the unique canonical binary
representation of `(pub.getD 0 0).val`. -/
theorem toBitsStrict_fp_endToEnd_sound (k : Nat) (hpk : p ≤ 2 ^ k) (c : Compiled (Fp p) H)
    (hcomp : (toBitsStrict (F := Fp p) (H := H) k p (pubInput 0)).compile 1 = .ok c)
    (aux pub : Array (Fp p)) (haux : aux.size = c.shape.numAux) (hpub : pub.size = 1)
    (hsat : c.shape.isSat (R1CS.assemble aux pub) = true) :
    let bits := evalShape (In := Vec k) (Env.ofArrays pub aux)
      ((toBitsStrict (F := Fp p) (H := H) k p (pubInput 0)).output 0)
    (∀ (i : Fin k), bits[i] = if (pub.getD 0 0).val.testBit i then 1 else 0) ∧
      bitsToNat bits = (pub.getD 0 0).val := by
  have himp := toBitsStrict_implements_modulus (F := Fp p) (H := H) k hpk
  have hpost := Circuit.compile_sound_isSat himp.sound (x := pubInput 0) hcomp haux hpub
    trivial hsat
  simp only [toBitsStrictModulusSpec, pubInput, evalShape_single,
    Lin.eval_var, Env.get_pub, Env.ofArrays] at hpost
  exact ⟨hpost.2.2.2, hpost.2.2.1⟩

/-- End-to-end compiled **Completeness** of `toBitsStrict k p` on runtime `Fp p` (when `p ≤ 2 ^ k`,
e.g. `k = 255` for Pasta `p` and `q`): executable `Compiled.witgen` unconditionally satisfies every
compiled R1CS row for every field element `pub[0]`. -/
theorem toBitsStrict_fp_endToEnd_complete (k : Nat) (hpk : p ≤ 2 ^ k) (c : Compiled (Fp p) H)
    (hcomp : (toBitsStrict (F := Fp p) (H := H) k p (pubInput 0)).compile 1 = .ok c)
    (h : H) (pub : Array (Fp p)) (hpub : pub.size = 1) :
    c.isSat h pub = true := by
  have himp := toBitsStrict_implements_modulus (F := Fp p) (H := H) k hpk
  have hcausal : OpsCausal 0 ((toBitsStrict (F := Fp p) (H := H) k p (pubInput 0)).ops 0) :=
    (toBitsStrict_causal (F := Fp p) (H := H) k p 0 (pubInput 0) trivial).1
  exact Circuit.compile_complete_isSat himp.complete (x := pubInput 0) hcomp hcausal hpub
    trivial trivial

/-- End-to-end compiled **Soundness** of `poseidonHash2Gadget` on runtime `Fp p`:
any satisfying R1CS assignment forces the compiled Poseidon output wire to equal the native
`poseidonHash2 params (pub.getD 0 0) (pub.getD 1 0)`. -/
theorem poseidonHash2_fp_endToEnd_sound (params : PoseidonParams (Fp p) 3)
    (materializePeriod : Nat) (c : Compiled (Fp p) H)
    (hcomp : (poseidonHash2Gadget (F := Fp p) (H := H) params
        (pubInput 0) (pubInput 1) materializePeriod).compile 2 = .ok c)
    (aux pub : Array (Fp p)) (haux : aux.size = c.shape.numAux) (hpub : pub.size = 2)
    (hsat : c.shape.isSat (R1CS.assemble aux pub) = true) :
    ((poseidonHash2Gadget (F := Fp p) (H := H) params
        (pubInput 0) (pubInput 1) materializePeriod).output 0).eval (Env.ofArrays pub aux) =
      poseidonHash2 params (pub.getD 0 0) (pub.getD 1 0) := by
  have himp := poseidonHash2Gadget_implements (F := Fp p) (H := H) params materializePeriod
  have hpost := Circuit.compile_sound_isSat himp.sound (x := (pubInput 0, pubInput 1))
    hcomp haux hpub trivial hsat
  simpa [poseidonHash2Spec, hash2Spec, pubInput, Env.ofArrays] using hpost

/-- End-to-end compiled **Completeness** of `poseidonHash2Gadget` on runtime `Fp p`:
running executable `Compiled.witgen` on any two public inputs always satisfies every R1CS row of
the full compiled Poseidon hash circuit (`c.isSat h pub = true`). -/
theorem poseidonHash2_fp_endToEnd_complete (params : PoseidonParams (Fp p) 3)
    (materializePeriod : Nat) (c : Compiled (Fp p) H)
    (hcomp : (poseidonHash2Gadget (F := Fp p) (H := H) params
        (pubInput 0) (pubInput 1) materializePeriod).compile 2 = .ok c)
    (h : H) (pub : Array (Fp p)) (hpub : pub.size = 2) :
    c.isSat h pub = true := by
  have himp := poseidonHash2Gadget_implements (F := Fp p) (H := H) params materializePeriod
  have hcausal : OpsCausal 0 ((poseidonHash2Gadget (F := Fp p) (H := H) params
      (pubInput 0) (pubInput 1) materializePeriod).ops 0) :=
    (poseidonHash2Gadget_causal (F := Fp p) (H := H) params materializePeriod 0
      (pubInput 0, pubInput 1) ⟨trivial, trivial⟩).1
  exact Circuit.compile_complete_isSat himp.complete (x := (pubInput 0, pubInput 1))
    hcomp hcausal hpub trivial trivial

end EndToEndFp

end Lurk
