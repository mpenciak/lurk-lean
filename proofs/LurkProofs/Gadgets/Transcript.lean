module

public import LurkProofs.Field
public import LurkProofs.Tactics
public import LurkProofs.Gadgets.Poseidon
public import Lurk.Gadgets.Transcript

/-!
# Verification of Poseidon-Sponge Fiat-Shamir Transcript Gadgets

Single-pass `RelocVerified` verification (soundness + completeness + causality + `.pub`-free
relocatability, `CircuitWP.lean` / `docs/proof-modernization-design.md` §3.4) for every operation in
`Lurk.Gadgets.Transcript`, plus domain `@[grind =]` SAFE `IOPattern` stepping rules (§4.2):
* `DomainTag.IOPattern.mkSqueeze`, `stepAbsorbN_mkAbsorb`, `stepSqueezeN_mkSqueeze`;
* `initPatternLin`, `addLaneLin`, `initPatternGadget`, `finishGadget`;
* `absorbFieldGadgetWith` / `absorbFieldsGadgetWith`;
* `absorbPointGadgetWith`, `absorbLimbsGadgetWith`, `absorbPtrGadgetWith`;
* `squeezeFieldGadgetWith` / `squeezeFieldsGadgetWith`;
* Concrete Poseidon-backed corollaries instantiated via `poseidonPermGadget_relocVerified`.
-/

set_option experimental.vcgen true

@[expose] public section

open scoped Std.WP

namespace Lurk

/-! ## Domain `@[grind =]` SAFE `IOPattern` stepping rules (§4.2) -/

namespace DomainTag

/-- Prepend `.squeeze a` to `rest` when `a > 0`, or return `rest` unchanged when `a = 0`. -/
def IOPattern.mkSqueeze (a : Nat) (rest : IOPattern) : IOPattern :=
  if a = 0 then rest else .squeeze a :: rest

@[simp, grind =] theorem IOPattern.mkAbsorb_zero (rest : IOPattern) :
    IOPattern.mkAbsorb 0 rest = rest := rfl

@[simp, grind =] theorem IOPattern.mkSqueeze_zero (rest : IOPattern) :
    IOPattern.mkSqueeze 0 rest = rest := rfl

@[grind =] theorem IOPattern.mkAbsorb_pos {a : Nat} (ha : 0 < a) (rest : IOPattern) :
    IOPattern.mkAbsorb a rest = .absorb a :: rest := by
  have ha0 : a ≠ 0 := by omega
  simp [IOPattern.mkAbsorb, ha0]

@[grind =] theorem IOPattern.mkSqueeze_pos {a : Nat} (ha : 0 < a) (rest : IOPattern) :
    IOPattern.mkSqueeze a rest = .squeeze a :: rest := by
  have ha0 : a ≠ 0 := by omega
  simp [IOPattern.mkSqueeze, ha0]

attribute [grind =] IOPattern.stepAbsorbN_zero IOPattern.stepSqueezeN_zero
attribute [grind =] IOPattern.stepAbsorb_mkAbsorb IOPattern.stepAbsorbN_mkAbsorb

@[grind =] theorem IOPattern.stepSqueeze_mkSqueeze {a : Nat} {rest : IOPattern} (ha : 0 < a) :
    IOPattern.stepSqueeze (IOPattern.mkSqueeze a rest) =
      some (IOPattern.mkSqueeze (a - 1) rest) := by
  have ha0 : a ≠ 0 := by omega
  have ha0b : (a == 0) = false := beq_false_of_ne ha0
  simp only [IOPattern.mkSqueeze, ha0, ↓reduceIte, IOPattern.stepSqueeze, ha0b, Bool.false_eq_true]
  by_cases ha1 : a = 1
  · subst ha1; simp
  · have ha1b : (a == 1) = false := beq_false_of_ne ha1
    have hsub : a - 1 ≠ 0 := by omega
    simp [ha1b, hsub]

@[grind =] theorem IOPattern.stepSqueezeN_mkSqueeze {m a : Nat} {rest : IOPattern} (hle : m ≤ a) :
    IOPattern.stepSqueezeN m (IOPattern.mkSqueeze a rest) =
      some (IOPattern.mkSqueeze (a - m) rest) := by
  induction m generalizing a with
  | zero => simp
  | succ m ih =>
      have ha : 0 < a := by omega
      simp only [IOPattern.stepSqueezeN, IOPattern.stepSqueeze_mkSqueeze ha]
      have hsub := ih (a := a - 1) (by omega)
      rw [hsub]
      congr 2
      omega

end DomainTag

namespace Transcript

attribute [grind =] initPattern_remaining absorbFieldWith_remaining absorbFieldsWith_remaining
  absorbPointWith_remaining absorbLimbsWith_remaining absorbPtrWith_remaining
  squeezeFieldWith_remaining squeezeFieldsWith_remaining

variable {F H : Type} [FieldModel F]

/-- Alias for `Lurk.permSpec`: generic specification for any width-`t` permutation gadget matching
`nativePerm`. -/
abbrev permSpec {t : Nat} (nativePerm : Vector F t → Vector F t) :
    Spec F H (Vec t) (Vec t) :=
  Lurk.permSpec nativePerm

/-! ## Zero-constraint helpers (`initPatternLin`, `addLaneLin`) -/

@[simp] theorem eval_initPatternLin {rate : Nat} (env : Env F)
    (pat : DomainTag.IOPattern) (domainSep : UInt32 := 0) :
    evalShape (In := TranscriptState rate) env
        (initPatternLin (F := F) (rate := rate) pat domainSep) =
      initPattern (rate := rate) pat domainSep := by
  refine TranscriptState.ext ?_ rfl rfl rfl
  simp only [initPatternLin, initPattern]
  ext i hi
  by_cases hi0 : i = 0 <;> simp [hi0]

omit [FieldModel F] in
@[simp] theorem initPatternLin_wfBelow [PrimeField F] {rate : Nat} {noPub : Bool} (n : Nat)
    (pat : DomainTag.IOPattern) (domainSep : UInt32 := 0) :
    AllWires.all (Lin.wfBelow noPub n) (initPatternLin (F := F) (rate := rate) pat domainSep) := by
  intro i hi
  simp only [initPatternLin, Vector.getElem_ofFn]
  split_ifs <;> simp

omit [FieldModel F] in
@[simp] theorem initPatternLin_auxBelow [PrimeField F] {rate : Nat} (n : Nat)
    (pat : DomainTag.IOPattern) (domainSep : UInt32 := 0) :
    AllWires.all (Lin.auxBelow n) (initPatternLin (F := F) (rate := rate) pat domainSep) := by
  intro i hi
  simp only [initPatternLin, Vector.getElem_ofFn]
  split_ifs <;> trivial

theorem eval_addLaneLin {rate : Nat} (env : Env F)
    (v : Vector (Lin F) (rate + 1)) (idx : Nat) (x : Lin F) :
    (addLaneLin v idx x).map (Lin.eval env) = addLane (v.map (Lin.eval env)) idx (x.eval env) := by
  ext i hi
  by_cases hidx : i = idx <;> simp [addLaneLin, addLane, hidx]

omit [FieldModel F] in
theorem addLaneLin_wfBelow {rate n : Nat} {noPub : Bool} {v : Vector (Lin F) (rate + 1)}
    {idx : Nat} {x : Lin F}
    (hv : ∀ (i : Nat) (hi : i < rate + 1), v[i].wfBelow noPub n) (hx : x.wfBelow noPub n) :
    ∀ (i : Nat) (hi : i < rate + 1), (addLaneLin v idx x)[i].wfBelow noPub n := by
  intro i hi
  simp only [addLaneLin, Vector.getElem_ofFn]
  split_ifs
  · rw [Lin.wfBelow_add]; exact ⟨hv i hi, hx⟩
  · exact hv i hi

omit [FieldModel F] in
theorem addLaneLin_auxBelow {rate n : Nat} {v : Vector (Lin F) (rate + 1)} {idx : Nat}
    {x : Lin F} (hv : ∀ (i : Nat) (hi : i < rate + 1), v[i].auxBelow n) (hx : x.auxBelow n) :
    ∀ (i : Nat) (hi : i < rate + 1), (addLaneLin v idx x)[i].auxBelow n := by
  intro i hi
  simp only [addLaneLin, Vector.getElem_ofFn]
  split_ifs
  · exact ⟨hv i hi, hx⟩
  · exact hv i hi

/-! ## `initPatternGadget` and `finishGadget` -/

/-- Specification for `initPatternGadget`: initializes a SAFE pattern-bound transcript matching
native `initPattern pat domainSep`. -/
def initPatternSpec (rate : Nat) (pat : DomainTag.IOPattern) (domainSep : UInt32 := 0) :
    Spec F H UnitShape (TranscriptState rate) where
  post _ out := out = initPattern (rate := rate) pat domainSep

theorem initPatternGadget_valid_of_constraintsHold {rate : Nat} (pat : DomainTag.IOPattern)
    (domainSep : UInt32 := 0) (n : Nat) (env : Env F)
    (hc : ConstraintsHold env ((initPatternGadget (F := F) (H := H) (rate := rate) pat domainSep).ops n)) :
    pat.valid = true := by
  by_cases hg : pat.valid = true
  · exact hg
  · have hgF : pat.valid = false := Bool.eq_false_iff.mpr hg
    simp only [initPatternGadget, hgF, guard_false] at hc
    circuit_simp at hc

theorem initPatternGadget_relocVerified {rate : Nat} (pat : DomainTag.IOPattern)
    (hpat : pat.valid = true) (domainSep : UInt32 := 0) :
    (initPatternSpec (F := F) (H := H) rate pat domainSep).RelocVerified
      (fun _ => initPatternGadget (F := F) (H := H) pat domainSep) := by
  apply cwp_to_relocVerified
  intro _
  unfold initPatternGadget initPatternSpec
  sym =>
    vcgen
    · tactic => split_cmode; exact hpat
    · tactic =>
        split_cmode
        case sound | complete =>
          exact eval_initPatternLin (F := F) (rate := rate) _ pat domainSep
        case causal.false | causal.true =>
          exact initPatternLin_wfBelow _ pat domainSep

/-- Specification for `finishGadget`: asserts that every operation in the transcript's declared
SAFE `IOPattern` has been consumed (`st.remaining.isEmpty = true`, AUD-36). -/
def finishSpec {rate : Nat} : AssertSpec F H (TranscriptState rate) where
  prop st := st.remaining.isEmpty = true

theorem finishGadget_relocVerified {rate : Nat} :
    (finishSpec (F := F) (H := H) (rate := rate)).RelocVerified
      (finishGadget (F := F) (H := H) (rate := rate)) := by
  apply cwp_to_assert_relocVerified
  intro st
  unfold finishGadget finishSpec
  sym =>
    vcgen
    all_goals tactic =>
      split_cmode
      all_goals grind [TranscriptState.map]

/-! ## Single-element absorption (`absorbFieldGadgetWith`) -/

omit [FieldModel F] in
theorem output_absorbFieldGadgetWith_remaining [PrimeField F] {rate : Nat} (hr : 0 < rate)
    (perm : Vector (Lin F) (rate + 1) → Circuit F H (Vector (Lin F) (rate + 1)))
    (st : TranscriptState rate (Lin F)) (x : Lin F) (n : Nat) :
    ((absorbFieldGadgetWith hr perm st x).output n).remaining =
      st.remaining.stepAbsorb.getD [] := by
  dsimp only [absorbFieldGadgetWith]
  cases st.remaining.stepAbsorb.isSome <;>
    circuit_simp <;>
    split_ifs <;> simp

/-- Specification for `absorbFieldGadgetWith`: exact agreement with native `absorbFieldWith`,
with completeness requiring the declared SAFE `IOPattern` to expect an `absorb` (AUD-36). -/
def absorbFieldSpec {rate : Nat} (hr : 0 < rate)
    (nativePerm : Vector F (rate + 1) → Vector F (rate + 1)) :
    Spec F H (Both (TranscriptState rate) Single) (TranscriptState rate) where
  advice _ stx := stx.1.remaining.stepAbsorb.isSome = true
  post stx out := out = absorbFieldWith hr nativePerm stx.1 stx.2

theorem absorbFieldGadgetWith_stepAbsorb_of_constraintsHold {rate : Nat} (hr : 0 < rate)
    (perm : Vector (Lin F) (rate + 1) → Circuit F H (Vector (Lin F) (rate + 1)))
    (st : TranscriptState rate (Lin F)) (x : Lin F) (n : Nat) (env : Env F)
    (hc : ConstraintsHold env ((absorbFieldGadgetWith hr perm st x).ops n)) :
    st.remaining.stepAbsorb.isSome = true := by
  by_cases hrem : st.remaining.stepAbsorb.isSome = true
  · exact hrem
  · have hremF : st.remaining.stepAbsorb.isSome = false := Bool.eq_false_iff.mpr hrem
    dsimp only [absorbFieldGadgetWith] at hc
    simp only [constraintsHold_scope, hremF, guard_false] at hc
    circuit_simp at hc

theorem absorbFieldGadgetWith_relocVerified {rate : Nat} (hr : 0 < rate)
    {nativePerm : Vector F (rate + 1) → Vector F (rate + 1)}
    {perm : Vector (Lin F) (rate + 1) → Circuit F H (Vector (Lin F) (rate + 1))}
    (hperm : (permSpec (F := F) (H := H) nativePerm).RelocVerified perm) :
    (absorbFieldSpec (F := F) (H := H) hr nativePerm).RelocVerified
      (fun stx => absorbFieldGadgetWith hr perm stx.1 stx.2) := by
  apply cwp_to_relocVerified
  intro ⟨st, x⟩
  unfold absorbFieldGadgetWith absorbFieldSpec
  dsimp only
  have hpS := hperm.spec
  by_cases hcond : (st.squeezing || decide (rate ≤ st.pos)) = true
  · simp only [hcond, ↓reduceIte]
    sym =>
      vcgen [hpS]
      · tactic => split_cmode; rename_i hpre; exact hpre.2
      · tactic =>
          split_cmode
          case sound => trivial
          case complete => exact ⟨trivial, trivial⟩
          case causal.false | causal.true =>
            rename_i hpre _
            exact fun i hi => (hpre.1 i hi).mono (by omega)
      · tactic =>
          split_cmode
          case sound | complete =>
            rename_i env _ _ hs'
            dsimp only [TranscriptState.map]
            simp only [absorbFieldWith, hcond, ↓reduceIte]
            refine TranscriptState.ext ?_ rfl rfl rfl
            rw [eval_addLaneLin]
            simp only [Lurk.permSpec] at hs'
            rw [hs']
          case causal.false | causal.true =>
            rename_i hpre _ hs'
            exact addLaneLin_wfBelow hs' (hpre.2.mono (by omega))
  · have hcondF : (st.squeezing || decide (rate ≤ st.pos)) = false := Bool.eq_false_iff.mpr hcond
    simp only [hcondF, Bool.false_eq_true, ↓reduceIte]
    sym =>
      vcgen
      · tactic => split_cmode; rename_i hpre; exact hpre.2
      · tactic =>
          split_cmode
          case sound | complete =>
            dsimp only [TranscriptState.map]
            simp only [absorbFieldWith, hcondF, Bool.false_eq_true, ↓reduceIte]
            refine TranscriptState.ext ?_ rfl rfl rfl
            exact eval_addLaneLin _ st.state (st.pos + 1) x
          case causal.false | causal.true =>
            rename_i hpre _
            exact addLaneLin_wfBelow
              (fun i hi => (hpre.1 i hi).mono (by omega)) (hpre.2.mono (by omega))

theorem absorbFieldGadgetWith_triple {rate : Nat} (hr : 0 < rate)
    {nativePerm : Vector F (rate + 1) → Vector F (rate + 1)}
    {perm : Vector (Lin F) (rate + 1) → Circuit F H (Vector (Lin F) (rate + 1))}
    (hperm : (permSpec (F := F) (H := H) nativePerm).RelocVerified perm)
    (st : TranscriptState rate (Lin F)) (x : Lin F)
    (post : TranscriptState rate (Lin F) → CMode F H → Nat → Prop) (eposts : Std.WP.EStackEnd) :
    Std.WP.Triple (absorbFieldGadgetWith hr perm st x)
      (fun mode n =>
        (match mode with
          | .sound _ => True
          | .complete _ _ => st.remaining.stepAbsorb.isSome = true
          | .causal noPub => AllWires.all (Lin.wfBelow noPub n) st ∧ x.wfBelow noPub n) ∧
        ∀ (st' : TranscriptState rate (Lin F)) (m : Nat), n ≤ m →
          (match mode with
            | .sound env | .complete _ env =>
                evalShape (In := TranscriptState rate) env st' =
                  absorbFieldWith hr nativePerm (evalShape (In := TranscriptState rate) env st) (x.eval env)
            | .causal noPub => AllWires.all (Lin.wfBelow noPub m) st') →
          post st' mode m)
      post eposts := by
  have ht := (absorbFieldGadgetWith_relocVerified hr hperm).spec (st, x) post eposts
  refine Std.WP.Triple.intro (Std.WP.Triple.entails_wp_of_pre ht ?_)
  intro mode n ⟨hpre, hcont⟩
  cases mode with
  | sound _ => exact ⟨trivial, fun r m hnm hr => hcont r m hnm (by simpa [absorbFieldSpec] using hr)⟩
  | complete _ _ =>
      exact ⟨⟨trivial, by simpa [absorbFieldSpec] using hpre⟩,
        fun r m hnm hr => hcont r m hnm (by simpa [absorbFieldSpec] using hr)⟩
  | causal _ => exact ⟨hpre, hcont⟩

/-! ## Multi-element absorption (`absorbFieldsGadgetWith`) -/

/-- Specification for `absorbFieldsGadgetWith`: exact agreement with native `absorbFieldsWith`,
with completeness requiring the declared SAFE `IOPattern` to allow `xs.length` absorbs (AUD-36). -/
def absorbFieldsSpec {rate : Nat} (hr : 0 < rate)
    (nativePerm : Vector F (rate + 1) → Vector F (rate + 1)) :
    Spec F H (Both (TranscriptState rate) (ListOf Single)) (TranscriptState rate) where
  advice _ stxs := (stxs.1.remaining.stepAbsorbN stxs.2.length).isSome = true
  post stxs out := out = absorbFieldsWith hr nativePerm stxs.1 stxs.2

theorem absorbFieldsGadgetWith_triple {rate : Nat} (hr : 0 < rate)
    {nativePerm : Vector F (rate + 1) → Vector F (rate + 1)}
    {perm : Vector (Lin F) (rate + 1) → Circuit F H (Vector (Lin F) (rate + 1))}
    (hperm : (permSpec (F := F) (H := H) nativePerm).RelocVerified perm) :
    ∀ (xs : List (Lin F)) (st : TranscriptState rate (Lin F))
      (post : TranscriptState rate (Lin F) → CMode F H → Nat → Prop) (eposts : Std.WP.EStackEnd),
      Std.WP.Triple (absorbFieldsGadgetWith hr perm st xs)
        (fun mode n =>
          (match mode with
            | .sound _ => True
            | .complete _ _ => (st.remaining.stepAbsorbN xs.length).isSome = true
            | .causal noPub =>
                AllWires.all (Lin.wfBelow noPub n) st ∧ ∀ x ∈ xs, x.wfBelow noPub n) ∧
          ∀ (st' : TranscriptState rate (Lin F)) (m : Nat), n ≤ m →
            (match mode with
              | .sound env | .complete _ env =>
                  evalShape (In := TranscriptState rate) env st' =
                    absorbFieldsWith hr nativePerm
                      (evalShape (In := TranscriptState rate) env st) (xs.map (Lin.eval env))
              | .causal noPub => AllWires.all (Lin.wfBelow noPub m) st') →
            post st' mode m)
        post eposts
  | [], st, post, eposts => by
      unfold absorbFieldsGadgetWith
      sym =>
        vcgen
        · tactic =>
            split_cmode
            all_goals (rename_i hpre; exact hpre.2 st _ (Nat.le_refl _) (by grind [absorbFieldsWith]))
  | x :: xs, st, post, eposts => by
      have h1 := absorbFieldGadgetWith_triple hr hperm
      have hih := absorbFieldsGadgetWith_triple hr hperm xs
      unfold absorbFieldsGadgetWith
      sym =>
        vcgen [h1, hih]
        · tactic =>
            clear h1 hih
            split_cmode
            case complete =>
              rename_i hpre
              have hrem := hpre.1
              simp only [List.length_cons, DomainTag.IOPattern.stepAbsorbN] at hrem
              cases hstep : st.remaining.stepAbsorb with
              | none => simp [hstep] at hrem
              | some _ => simp
            case causal.false | causal.true =>
              rename_i hpre
              exact ⟨hpre.1.1, hpre.1.2 x (List.mem_cons_self ..)⟩
        · tactic =>
            clear h1 hih
            split_cmode
            case complete =>
              rename_i env hpre hst1
              have hrem := hpre.1
              simp only [List.length_cons, DomainTag.IOPattern.stepAbsorbN] at hrem
              have hremEq : _ = (absorbFieldWith hr nativePerm
                  (evalShape (In := TranscriptState rate) env st) (x.eval env)).remaining :=
                congrArg TranscriptState.remaining hst1
              simp only [evalShape_transcriptState, absorbFieldWith_remaining] at hremEq
              cases hstep : st.remaining.stepAbsorb with
              | none => simp [hstep] at hrem
              | some rem' =>
                  simp only [TranscriptState.map, hstep] at hrem hremEq
                  rw [hremEq]
                  exact hrem
            case causal.false | causal.true =>
              rename_i hpre hst1
              exact ⟨hst1, fun y hy => (hpre.1.2 y (List.mem_cons_of_mem _ hy)).mono (by omega)⟩
        · tactic =>
            clear h1 hih
            split_cmode
            case sound | complete =>
              rename_i _ hpre hst1 hrec
              exact hpre.2 _ _ (by omega) (by rw [hrec, hst1]; rfl)
            case causal.false | causal.true =>
              rename_i hpre _ hrec
              exact hpre.2 _ _ (by omega) hrec

theorem absorbFieldsGadgetWith_relocVerified {rate : Nat} (hr : 0 < rate)
    {nativePerm : Vector F (rate + 1) → Vector F (rate + 1)}
    {perm : Vector (Lin F) (rate + 1) → Circuit F H (Vector (Lin F) (rate + 1))}
    (hperm : (permSpec (F := F) (H := H) nativePerm).RelocVerified perm) :
    (absorbFieldsSpec (F := F) (H := H) hr nativePerm).RelocVerified
      (fun stxs => absorbFieldsGadgetWith hr perm stxs.1 stxs.2) := by
  apply cwp_to_relocVerified
  intro ⟨st, xs⟩
  unfold absorbFieldsSpec
  dsimp only
  have ht := absorbFieldsGadgetWith_triple hr hperm xs st
  sym =>
    vcgen [ht]
    · tactic =>
        clear ht
        split_cmode
        case complete =>
          rename_i hpre
          simpa [evalShape, Shape.map, TranscriptState.map] using hpre.2
        case causal.false | causal.true => exact ‹_›
    · tactic =>
        clear ht
        split_cmode
        case sound | complete =>
          rename_i hres
          simpa [evalShape, Shape.map] using hres
        case causal.false | causal.true => exact ‹_›

theorem absorbFieldsGadgetWith_soundSpec {rate : Nat} (hr : 0 < rate)
    {nativePerm : Vector F (rate + 1) → Vector F (rate + 1)}
    {perm : Vector (Lin F) (rate + 1) → Circuit F H (Vector (Lin F) (rate + 1))}
    (hv : (permSpec (F := F) (H := H) nativePerm).RelocVerified perm) :
    Sound (In := Both (TranscriptState rate) (ListOf Single)) (Out := TranscriptState rate)
      (fun stxs => absorbFieldsGadgetWith hr perm stxs.1 stxs.2)
      (absorbFieldsSpec hr nativePerm) :=
  (absorbFieldsGadgetWith_relocVerified hr hv).sound
theorem absorbFieldsGadgetWith_completeSpec {rate : Nat} (hr : 0 < rate)
    {nativePerm : Vector F (rate + 1) → Vector F (rate + 1)}
    {perm : Vector (Lin F) (rate + 1) → Circuit F H (Vector (Lin F) (rate + 1))}
    (hv : (permSpec (F := F) (H := H) nativePerm).RelocVerified perm) :
    Complete (In := Both (TranscriptState rate) (ListOf Single)) (Out := TranscriptState rate)
      (fun stxs => absorbFieldsGadgetWith hr perm stxs.1 stxs.2)
      (absorbFieldsSpec hr nativePerm) :=
  (absorbFieldsGadgetWith_relocVerified hr hv).complete
/-! ## Curve-point, limbs, and pointer absorption -/

/-- Specification for `absorbPointGadgetWith`: exact agreement with native `absorbPointWith`,
with completeness requiring 3 remaining absorbs in the declared SAFE `IOPattern` (AUD-36). -/
def absorbPointSpec {rate : Nat} (hr : 0 < rate)
    (nativePerm : Vector F (rate + 1) → Vector F (rate + 1)) :
    Spec F H (Both (TranscriptState rate) CurvePoint) (TranscriptState rate) where
  advice _ stp := (stp.1.remaining.stepAbsorbN 3).isSome = true
  post stp out := out = absorbPointWith hr nativePerm stp.1 stp.2

theorem absorbPointGadgetWith_relocVerified {rate : Nat} (hr : 0 < rate)
    {nativePerm : Vector F (rate + 1) → Vector F (rate + 1)}
    {perm : Vector (Lin F) (rate + 1) → Circuit F H (Vector (Lin F) (rate + 1))}
    (hperm : (permSpec (F := F) (H := H) nativePerm).RelocVerified perm) :
    (absorbPointSpec (F := F) (H := H) hr nativePerm).RelocVerified
      (fun stp => absorbPointGadgetWith hr perm stp.1 stp.2) := by
  apply cwp_to_relocVerified
  intro ⟨st, p⟩
  unfold absorbPointGadgetWith absorbPointSpec
  dsimp only
  have ht := absorbFieldsGadgetWith_triple hr hperm [p.x, p.y, p.isInf] st
  sym =>
    vcgen [ht]
    · tactic =>
        clear ht
        split_cmode
        case complete => rename_i hpre; exact hpre.2
        case causal.false | causal.true =>
          rename_i hpre
          refine ⟨hpre.1, fun w hw => ?_⟩
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
          rcases hw with rfl | rfl | rfl
          · exact hpre.2.1
          · exact hpre.2.2.1
          · exact hpre.2.2.2
    · tactic =>
        clear ht
        split_cmode
        case sound | complete =>
          rename_i hres
          simpa [absorbPointWith] using hres
        case causal.false | causal.true => exact ‹_›

/-- Specification for `absorbLimbsGadgetWith`: exact agreement with native `absorbLimbsWith`,
with completeness requiring `k` remaining absorbs in the declared SAFE `IOPattern` (AUD-36). -/
def absorbLimbsSpec {rate k : Nat} (hr : 0 < rate)
    (nativePerm : Vector F (rate + 1) → Vector F (rate + 1)) :
    Spec F H (Both (TranscriptState rate) (Limbs k)) (TranscriptState rate) where
  advice _ stx := (stx.1.remaining.stepAbsorbN k).isSome = true
  post stx out := out = absorbLimbsWith hr nativePerm stx.1 stx.2

theorem absorbLimbsGadgetWith_relocVerified {rate k : Nat} (hr : 0 < rate)
    {nativePerm : Vector F (rate + 1) → Vector F (rate + 1)}
    {perm : Vector (Lin F) (rate + 1) → Circuit F H (Vector (Lin F) (rate + 1))}
    (hperm : (permSpec (F := F) (H := H) nativePerm).RelocVerified perm) :
    (absorbLimbsSpec (F := F) (H := H) (k := k) hr nativePerm).RelocVerified
      (fun stx => absorbLimbsGadgetWith hr perm stx.1 stx.2) := by
  apply cwp_to_relocVerified
  intro ⟨st, x⟩
  unfold absorbLimbsGadgetWith absorbLimbsSpec
  dsimp only
  have ht := absorbFieldsGadgetWith_triple hr hperm x.limbs.toList st
  sym =>
    vcgen [ht]
    · tactic =>
        clear ht
        split_cmode
        case complete => rename_i hpre; simpa [TranscriptState.map] using hpre.2
        case causal.false | causal.true =>
          rename_i hpre
          refine ⟨hpre.1, fun w hw => ?_⟩
          rw [List.mem_iff_getElem] at hw
          obtain ⟨i, hi, rfl⟩ := hw
          have hik : i < k := by simpa using hi
          simpa using hpre.2 i hik
    · tactic =>
        clear ht
        split_cmode
        case sound | complete =>
          rename_i hres
          simpa [absorbLimbsWith, Vector.toList_map] using hres
        case causal.false | causal.true => exact ‹_›

/-- Specification for `absorbPtrGadgetWith`: exact agreement with native `absorbPtrWith`,
with completeness requiring 2 remaining absorbs in the declared SAFE `IOPattern` (AUD-36). -/
def absorbPtrSpec {rate : Nat} (hr : 0 < rate)
    (nativePerm : Vector F (rate + 1) → Vector F (rate + 1)) :
    Spec F H (Both (TranscriptState rate) Ptr) (TranscriptState rate) where
  advice _ stp := (stp.1.remaining.stepAbsorbN 2).isSome = true
  post stp out := out = absorbPtrWith hr nativePerm stp.1 stp.2

theorem absorbPtrGadgetWith_relocVerified {rate : Nat} (hr : 0 < rate)
    {nativePerm : Vector F (rate + 1) → Vector F (rate + 1)}
    {perm : Vector (Lin F) (rate + 1) → Circuit F H (Vector (Lin F) (rate + 1))}
    (hperm : (permSpec (F := F) (H := H) nativePerm).RelocVerified perm) :
    (absorbPtrSpec (F := F) (H := H) hr nativePerm).RelocVerified
      (fun stp => absorbPtrGadgetWith hr perm stp.1 stp.2) := by
  apply cwp_to_relocVerified
  intro ⟨st, p⟩
  unfold absorbPtrGadgetWith absorbPtrSpec
  dsimp only
  have ht := absorbFieldsGadgetWith_triple hr hperm [p.tag, p.hash] st
  sym =>
    vcgen [ht]
    · tactic =>
        clear ht
        split_cmode
        case complete => rename_i hpre; exact hpre.2
        case causal.false | causal.true =>
          rename_i hpre
          refine ⟨hpre.1, fun w hw => ?_⟩
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
          rcases hw with rfl | rfl
          · exact hpre.2.1
          · exact hpre.2.2
    · tactic =>
        clear ht
        split_cmode
        case sound | complete =>
          rename_i hres
          simpa [absorbPtrWith] using hres
        case causal.false | causal.true => exact ‹_›

/-! ## Squeezing challenges (`squeezeFieldGadgetWith`, `squeezeFieldsGadgetWith`) -/

omit [FieldModel F] in
theorem output_squeezeFieldGadgetWith_remaining [PrimeField F] {rate : Nat} (hr : 0 < rate)
    (perm : Vector (Lin F) (rate + 1) → Circuit F H (Vector (Lin F) (rate + 1)))
    (st : TranscriptState rate (Lin F)) (n : Nat) :
    ((squeezeFieldGadgetWith hr perm st).output n).2.remaining =
      st.remaining.stepSqueeze.getD [] := by
  dsimp only [squeezeFieldGadgetWith]
  cases st.remaining.stepSqueeze.isSome <;>
    circuit_simp <;>
    split_ifs <;> simp

/-- Specification for `squeezeFieldGadgetWith`: exact agreement with native `squeezeFieldWith`,
with completeness requiring the declared SAFE `IOPattern` to expect a `squeeze` (AUD-36). -/
def squeezeFieldSpec {rate : Nat} (hr : 0 < rate)
    (nativePerm : Vector F (rate + 1) → Vector F (rate + 1)) :
    Spec F H (TranscriptState rate) (Both Single (TranscriptState rate)) where
  advice _ st := st.remaining.stepSqueeze.isSome = true
  post st out := out = squeezeFieldWith hr nativePerm st

theorem squeezeFieldGadgetWith_stepSqueeze_of_constraintsHold {rate : Nat} (hr : 0 < rate)
    (perm : Vector (Lin F) (rate + 1) → Circuit F H (Vector (Lin F) (rate + 1)))
    (st : TranscriptState rate (Lin F)) (n : Nat) (env : Env F)
    (hc : ConstraintsHold env ((squeezeFieldGadgetWith hr perm st).ops n)) :
    st.remaining.stepSqueeze.isSome = true := by
  by_cases hrem : st.remaining.stepSqueeze.isSome = true
  · exact hrem
  · have hremF : st.remaining.stepSqueeze.isSome = false := Bool.eq_false_iff.mpr hrem
    dsimp only [squeezeFieldGadgetWith] at hc
    simp only [constraintsHold_scope, hremF, guard_false] at hc
    circuit_simp at hc

theorem squeezeFieldGadgetWith_relocVerified {rate : Nat} (hr : 0 < rate)
    {nativePerm : Vector F (rate + 1) → Vector F (rate + 1)}
    {perm : Vector (Lin F) (rate + 1) → Circuit F H (Vector (Lin F) (rate + 1))}
    (hperm : (permSpec (F := F) (H := H) nativePerm).RelocVerified perm) :
    (squeezeFieldSpec (F := F) (H := H) hr nativePerm).RelocVerified
      (squeezeFieldGadgetWith hr perm) := by
  apply cwp_to_relocVerified
  intro st
  unfold squeezeFieldGadgetWith squeezeFieldSpec
  have hpS := hperm.spec
  by_cases hcond : (!st.squeezing || decide (rate ≤ st.pos)) = true
  · simp only [hcond, ↓reduceDIte]
    sym =>
      vcgen [hpS]
      · tactic => split_cmode; rename_i hpre; exact hpre.2
      · tactic =>
          split_cmode
          case sound => trivial
          case complete => exact ⟨trivial, trivial⟩
          case causal.false | causal.true =>
            rename_i hpre _
            exact fun i hi => (hpre i hi).mono (by omega)
      · tactic =>
          split_cmode
          case sound | complete =>
            rename_i _ _ hs'
            dsimp only [TranscriptState.map]
            simp only [squeezeFieldWith, hcond, ↓reduceDIte]
            simp only [Lurk.permSpec] at hs'
            have h1 := congrArg (fun v : Vector F (rate + 1) => v[1]'(by omega)) hs'
            simp only [Vector.getElem_map] at h1
            exact Prod.ext h1 (TranscriptState.ext hs' rfl rfl rfl)
          case causal.false | causal.true =>
            rename_i _ _ hs'
            exact ⟨hs' 1 (by omega), hs'⟩
  · have hcondF : (!st.squeezing || decide (rate ≤ st.pos)) = false := Bool.eq_false_iff.mpr hcond
    have hlt : st.pos + 1 < rate + 1 := by
      simp only [Bool.or_eq_false_iff, Bool.not_eq_false', decide_eq_false_iff_not,
        Nat.not_le] at hcondF
      omega
    simp only [hcondF, Bool.false_eq_true, ↓reduceDIte]
    sym =>
      vcgen
      · tactic => split_cmode; rename_i hpre; exact hpre.2
      · tactic =>
          split_cmode
          case sound | complete =>
            dsimp only [TranscriptState.map]
            simp only [squeezeFieldWith, hcondF, Bool.false_eq_true, ↓reduceDIte]
            exact Prod.ext (by simp) (TranscriptState.ext rfl rfl rfl rfl)
          case causal.false | causal.true =>
            rename_i hpre _
            exact ⟨(hpre (st.pos + 1) hlt).mono (by omega),
              fun i hi => (hpre i hi).mono (by omega)⟩

theorem squeezeFieldGadgetWith_triple {rate : Nat} (hr : 0 < rate)
    {nativePerm : Vector F (rate + 1) → Vector F (rate + 1)}
    {perm : Vector (Lin F) (rate + 1) → Circuit F H (Vector (Lin F) (rate + 1))}
    (hperm : (permSpec (F := F) (H := H) nativePerm).RelocVerified perm)
    (st : TranscriptState rate (Lin F))
    (post : Lin F × TranscriptState rate (Lin F) → CMode F H → Nat → Prop)
    (eposts : Std.WP.EStackEnd) :
    Std.WP.Triple (squeezeFieldGadgetWith hr perm st)
      (fun mode n =>
        (match mode with
          | .sound _ => True
          | .complete _ _ => st.remaining.stepSqueeze.isSome = true
          | .causal noPub => AllWires.all (Lin.wfBelow noPub n) st) ∧
        ∀ (out : Lin F × TranscriptState rate (Lin F)) (m : Nat), n ≤ m →
          (match mode with
            | .sound env | .complete _ env =>
                (out.1.eval env, evalShape (In := TranscriptState rate) env out.2) =
                  squeezeFieldWith hr nativePerm (evalShape (In := TranscriptState rate) env st)
            | .causal noPub =>
                out.1.wfBelow noPub m ∧ AllWires.all (Lin.wfBelow noPub m) out.2) →
          post out mode m)
      post eposts := by
  have ht := (squeezeFieldGadgetWith_relocVerified hr hperm).spec st post eposts
  refine Std.WP.Triple.intro (Std.WP.Triple.entails_wp_of_pre ht ?_)
  intro mode n ⟨hpre, hcont⟩
  cases mode with
  | sound _ => exact ⟨trivial, fun r m hnm hr => hcont r m hnm (by simpa [squeezeFieldSpec] using hr)⟩
  | complete _ _ =>
      exact ⟨⟨trivial, by simpa [squeezeFieldSpec] using hpre⟩,
        fun r m hnm hr => hcont r m hnm (by simpa [squeezeFieldSpec] using hr)⟩
  | causal _ => exact ⟨hpre, hcont⟩

/-- Specification for `squeezeFieldsGadgetWith`: exact agreement with native `squeezeFieldsWith`,
with completeness requiring `k` remaining squeezes in the declared SAFE `IOPattern` (AUD-36). -/
def squeezeFieldsSpec {rate : Nat} (hr : 0 < rate)
    (nativePerm : Vector F (rate + 1) → Vector F (rate + 1)) (k : Nat) :
    Spec F H (TranscriptState rate) (Both (fun α => Vector α k) (TranscriptState rate)) where
  advice _ st := (st.remaining.stepSqueezeN k).isSome = true
  post st out := out = squeezeFieldsWith hr nativePerm k st

theorem squeezeFieldsGadgetWith_triple {rate : Nat} (hr : 0 < rate)
    {nativePerm : Vector F (rate + 1) → Vector F (rate + 1)}
    {perm : Vector (Lin F) (rate + 1) → Circuit F H (Vector (Lin F) (rate + 1))}
    (hperm : (permSpec (F := F) (H := H) nativePerm).RelocVerified perm) :
    ∀ (k : Nat) (st : TranscriptState rate (Lin F))
      (post : Vector (Lin F) k × TranscriptState rate (Lin F) → CMode F H → Nat → Prop)
      (eposts : Std.WP.EStackEnd),
      Std.WP.Triple (squeezeFieldsGadgetWith hr perm k st)
        (fun mode n =>
          (match mode with
            | .sound _ => True
            | .complete _ _ => (st.remaining.stepSqueezeN k).isSome = true
            | .causal noPub => AllWires.all (Lin.wfBelow noPub n) st) ∧
          ∀ (out : Vector (Lin F) k × TranscriptState rate (Lin F)) (m : Nat), n ≤ m →
            (match mode with
              | .sound env | .complete _ env =>
                  (out.1.map (Lin.eval env), evalShape (In := TranscriptState rate) env out.2) =
                    squeezeFieldsWith hr nativePerm k (evalShape (In := TranscriptState rate) env st)
              | .causal noPub =>
                  (∀ (i : Nat) (hi : i < k), out.1[i].wfBelow noPub m) ∧
                    AllWires.all (Lin.wfBelow noPub m) out.2) →
            post out mode m)
        post eposts
  | 0, st, post, eposts => by
      unfold squeezeFieldsGadgetWith
      sym =>
        vcgen
        · tactic =>
            split_cmode
            case sound | complete =>
              rename_i hpre
              refine hpre.2 _ _ (Nat.le_refl _) (Prod.ext ?_ rfl)
              ext i hi; omega
            case causal.false | causal.true =>
              rename_i hpre
              exact hpre.2 _ _ (Nat.le_refl _) ⟨fun i hi => by omega, hpre.1⟩
  | k + 1, st, post, eposts => by
      have h1 := squeezeFieldGadgetWith_triple hr hperm
      have hih := squeezeFieldsGadgetWith_triple hr hperm k
      unfold squeezeFieldsGadgetWith
      sym =>
        vcgen [h1, hih]
        · tactic =>
            clear h1 hih
            split_cmode
            case complete =>
              rename_i hpre
              have hrem := hpre.1
              simp only [DomainTag.IOPattern.stepSqueezeN] at hrem
              cases hstep : st.remaining.stepSqueeze with
              | none => simp [hstep] at hrem
              | some _ => simp
            case causal.false | causal.true => rename_i hpre; exact hpre.1
        · tactic =>
            clear h1 hih
            split_cmode
            case complete =>
              rename_i env hpre hst1
              have hrem := hpre.1
              simp only [DomainTag.IOPattern.stepSqueezeN] at hrem
              have hremEq : _ = (squeezeFieldWith hr nativePerm
                  (evalShape (In := TranscriptState rate) env st)).2.remaining :=
                congrArg (fun p => p.2.remaining) hst1
              simp only [evalShape_transcriptState, squeezeFieldWith_remaining] at hremEq
              cases hstep : st.remaining.stepSqueeze with
              | none => simp [hstep] at hrem
              | some rem' =>
                  simp only [TranscriptState.map, hstep] at hrem hremEq
                  rw [hremEq]
                  exact hrem
            case causal.false | causal.true => rename_i _ h1r; exact h1r.2
        · tactic =>
            clear h1 hih
            split_cmode
            case sound | complete =>
              rename_i _ hpre h1r hrec
              refine hpre.2 _ _ (by omega) ?_
              have h1_fst := congrArg Prod.fst h1r
              have h1_snd := congrArg Prod.snd h1r
              dsimp only at h1_fst h1_snd
              rw [h1_snd] at hrec
              have hrec_fst := congrArg Prod.fst hrec
              have hrec_snd := congrArg Prod.snd hrec
              simp only [squeezeFieldsWith]
              refine Prod.ext ?_ hrec_snd
              ext i hi
              by_cases hi0 : i = 0
              · subst hi0; simpa using h1_fst
              · simp only [Vector.getElem_map, Vector.getElem_ofFn, hi0, ↓reduceDIte]
                have hi' := congrArg (fun v : Vector F k => v[i - 1]'(by omega)) hrec_fst
                simpa using hi'
            case causal.false | causal.true =>
              rename_i hpre h1r hrec
              refine hpre.2 _ _ (by omega) ⟨fun i hi => ?_, hrec.2⟩
              simp only [Vector.getElem_ofFn]
              by_cases hi0 : i = 0
              · simp only [hi0, ↓reduceDIte]; exact h1r.1.mono (by omega)
              · simp only [hi0, ↓reduceDIte]; exact hrec.1 (i - 1) (by omega)

theorem squeezeFieldsGadgetWith_relocVerified {rate : Nat} (hr : 0 < rate)
    {nativePerm : Vector F (rate + 1) → Vector F (rate + 1)}
    {perm : Vector (Lin F) (rate + 1) → Circuit F H (Vector (Lin F) (rate + 1))}
    (hperm : (permSpec (F := F) (H := H) nativePerm).RelocVerified perm) (k : Nat) :
    (squeezeFieldsSpec (F := F) (H := H) hr nativePerm k).RelocVerified
      (Out := Both (fun α => Vector α k) (TranscriptState rate))
      (squeezeFieldsGadgetWith hr perm k) := by
  apply cwp_to_relocVerified
  intro st
  unfold squeezeFieldsSpec
  have ht := squeezeFieldsGadgetWith_triple hr hperm k st
  sym =>
    vcgen [ht]
    · tactic =>
        clear ht
        split_cmode
        case complete => rename_i hpre; exact hpre.2
        case causal.false | causal.true => exact ‹_›
    · tactic =>
        clear ht
        split_cmode
        case sound | complete =>
          rename_i hres
          simpa [evalShape, Shape.map] using hres
        case causal.false | causal.true => exact ‹_›

/-! ## Concrete Poseidon-backed Transcript Corollaries (D12) -/

theorem absorbFieldGadget_relocVerified {rate : Nat} (hr : 0 < rate)
    (params : PoseidonParams F (rate + 1)) (materializePeriod : Nat := 1) :
    (absorbFieldSpec (F := F) (H := H) hr (poseidonPerm params)).RelocVerified
      (fun stx => absorbFieldGadget (F := F) (H := H) hr params stx.1 stx.2 materializePeriod) :=
  absorbFieldGadgetWith_relocVerified hr (poseidonPermGadget_relocVerified params materializePeriod)
theorem absorbFieldsGadget_relocVerified {rate : Nat} (hr : 0 < rate)
    (params : PoseidonParams F (rate + 1)) (materializePeriod : Nat := 1) :
    (absorbFieldsSpec (F := F) (H := H) hr (poseidonPerm params)).RelocVerified
      (fun stxs => absorbFieldsGadget (F := F) (H := H) hr params stxs.1 stxs.2 materializePeriod) :=
  absorbFieldsGadgetWith_relocVerified hr (poseidonPermGadget_relocVerified params materializePeriod)
theorem absorbPointGadget_relocVerified {rate : Nat} (hr : 0 < rate)
    (params : PoseidonParams F (rate + 1)) (materializePeriod : Nat := 1) :
    (absorbPointSpec (F := F) (H := H) hr (poseidonPerm params)).RelocVerified
      (fun stp => absorbPointGadget (F := F) (H := H) hr params stp.1 stp.2 materializePeriod) :=
  absorbPointGadgetWith_relocVerified hr (poseidonPermGadget_relocVerified params materializePeriod)
theorem absorbPtrGadget_relocVerified {rate : Nat} (hr : 0 < rate)
    (params : PoseidonParams F (rate + 1)) (materializePeriod : Nat := 1) :
    (absorbPtrSpec (F := F) (H := H) hr (poseidonPerm params)).RelocVerified
      (fun stp => absorbPtrGadget (F := F) (H := H) hr params stp.1 stp.2 materializePeriod) :=
  absorbPtrGadgetWith_relocVerified hr (poseidonPermGadget_relocVerified params materializePeriod)
theorem absorbLimbsGadget_relocVerified {rate k : Nat} (hr : 0 < rate)
    (params : PoseidonParams F (rate + 1)) (materializePeriod : Nat := 1) :
    (absorbLimbsSpec (F := F) (H := H) (k := k) hr (poseidonPerm params)).RelocVerified
      (fun stx => absorbLimbsGadget (F := F) (H := H) hr params stx.1 stx.2 materializePeriod) :=
  absorbLimbsGadgetWith_relocVerified hr (poseidonPermGadget_relocVerified params materializePeriod)
theorem squeezeFieldGadget_relocVerified {rate : Nat} (hr : 0 < rate)
    (params : PoseidonParams F (rate + 1)) (materializePeriod : Nat := 1) :
    (squeezeFieldSpec (F := F) (H := H) hr (poseidonPerm params)).RelocVerified
      (fun st => squeezeFieldGadget (F := F) (H := H) hr params st materializePeriod) :=
  squeezeFieldGadgetWith_relocVerified hr (poseidonPermGadget_relocVerified params materializePeriod)
theorem squeezeFieldsGadget_relocVerified {rate : Nat} (hr : 0 < rate)
    (params : PoseidonParams F (rate + 1)) (k : Nat) (materializePeriod : Nat := 1) :
    (squeezeFieldsSpec (F := F) (H := H) hr (poseidonPerm params) k).RelocVerified
      (Out := Both (Vec k) (TranscriptState rate))
      (fun st => squeezeFieldsGadget (F := F) (H := H) hr params k st materializePeriod) :=
  squeezeFieldsGadgetWith_relocVerified hr
    (poseidonPermGadget_relocVerified params materializePeriod) k
end Transcript

end Lurk
