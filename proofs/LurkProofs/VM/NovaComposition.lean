module

public import LurkProofs.VM.StepSoundness
public import LurkProofs.Nova.StepContract
public import LurkProofs.Nova.Augmented
public import LurkProofs.Nova.IVC
import all Lurk.Nova.IVC

/-!
# End-to-End Lurk-in-Nova IVC Composition (`AUD-31`)

Connects the verified Lurk CEK step circuits (`lurkStepCircuit` for `rc = 1` and
`lurkMultiStepCircuit rc` for arbitrary `rc ≥ 1`) directly to the verified Pallas/Vesta Nova IVC
stack (`LurkProofs.Nova.{StepContract,Augmented,IVC}`):

1. **Section 1 — Unified `.pub`-Freedom & Aux-Only Causality (`RelocMode`)**:
   Simultaneously proves syntactic `.pub`-freedom (`OpsNoPub`, `linHasPub = false`) and
   public-input-independent witness causality (`OpsAuxOnlyCausal`) for every primitive gadget,
   VM circuit gadget, CEK rule block (`stepOp1`, `stepOp2`, `stepValCont`, `stepVarLookup`,
   `stepCompoundExpr`), `lurkStepBody`, and `lurkMultiStepBody`.
2. **Section 2 — `LawfulStepCircuit`, `setupWithAdvice`, and `compilePrimaryAugmented` Bridges**:
   - `lurkStepCircuit_lawful` and `lurkMultiStepCircuit_lawful` (`Lurk.Nova.LawfulStepCircuit`).
   - `lurkStepCircuit_validateNoPub_ok`, `lurkMultiStepCircuit_validateNoPub_ok`.
   - `lurkStep_setup_compiled`, `lurkMultiStep_setupWithRC_compiled`.
   - `lurkStepCircuit_compilePrimaryAugmented_sound`, `lurkMultiStepCircuit_compilePrimaryAugmented_sound`.
3. **Section 3 — End-to-End Lurk-in-Nova Soundness**:
   - Unwinds `RecursiveSNARK.verify_sound` / `verifyChecked_sound` through
     `StepChain (LurkMultiStepBodyRel rc)` and `lurkMultiStepBody_sound_queries`, connecting
     `Lurk.VM.verifyClaim`, `Lurk.VM.verifyClaimChecked`, `Lurk.VM.verifyErrorClaim`, and
     `Lurk.VM.verifyErrorClaimChecked` directly to `LurkProofs.Lang.BigStep` (and `CEK.Steps`),
     up to concrete Nova IVC hash collisions, concrete finite-query Lurk Poseidon lane-1 collisions,
     or uncovered lazy opaque compound openings.
4. **Section 4 — End-to-End Lurk-in-Nova Completeness**:
   - Proves exact Primary augmented-circuit completeness and multi-cycle `RecursiveSNARK.proveSteps`
     completeness directly from `lurkMultiStepBody_complete_exact` (requiring only finite
     `¬ HasLane1Collision (cekEqTraceQueries co rc st)` and ready `Store` advice, without needing
     the unprovable `StepDeterministic` assumption), yielding acceptance under `RecursiveSNARK.verify`,
     `RecursiveSNARK.verifyChecked`, `Lurk.VM.verifyClaim`, `Lurk.VM.verifyClaimChecked`,
     `Lurk.VM.verifyErrorClaim`, and `Lurk.VM.verifyErrorClaimChecked`.
-/

@[expose] public section

namespace LurkProofs.VM

open Lurk Lurk.VM Lurk.Nova

/-! ## Section 1: Unified `.pub`-Freedom & Aux-Only Causality (`RelocMode`) -/

section RelocFramework

variable {F H : Type}

/-- Mode flag unifying `.pub`-freedom (`.noPub`, needed for `LawfulStepCircuit.noPub_{ops,out}`)
and full relocatable aux-only causality (`.full`, needed for `LawfulStepCircuit.auxOnlyCausal`). -/
private inductive RelocMode where
  | noPub
  | full

/-- Wire invariant parameterized by `RelocMode`. -/
private def WireOk (mode : RelocMode) (n : Nat) (l : Lin F) : Prop :=
  match mode with
  | .noPub => linHasPub l = false
  | .full => l.auxBelow n ∧ linHasPub l = false

/-- Operation-list invariant parameterized by `RelocMode`. -/
private def OpsOk (mode : RelocMode) (n : Nat) (ops : List (Op F H)) : Prop :=
  match mode with
  | .noPub => OpsNoPub ops
  | .full => OpsNoPub ops ∧ OpsAuxOnlyCausal n ops

/-- Generator invariant parameterized by `RelocMode`. -/
private def GenOk {α : Type} (mode : RelocMode) (n : Nat) (gen : H → Env F → α) : Prop :=
  match mode with
  | .noPub => True
  | .full => GenAuxOnlyCausal n gen

/-- Bundled circuit invariant parameterized by `RelocMode`. -/
private def CircuitOk {α : Type} (mode : RelocMode) (n : Nat) (c : Circuit F H α)
    (Q : Nat → α → Prop) : Prop :=
  OpsOk mode n (c.ops n) ∧ Q (n + c.size n) (c.output n)

/-- Pointer wire invariant. -/
private def PtrOk (mode : RelocMode) (n : Nat) (p : Ptr (Lin F)) : Prop :=
  WireOk mode n p.tag ∧ WireOk mode n p.hash

/-- `StepOut` wire invariant. -/
private def StepOutOk (mode : RelocMode) (n : Nat) (o : StepOut (Lin F)) : Prop :=
  PtrOk mode n o.ctrl ∧ PtrOk mode n o.env ∧ PtrOk mode n o.cont ∧ WireOk mode n o.isErr

/-- Vector wire invariant. -/
private def VecOk {k : Nat} (mode : RelocMode) (n : Nat) (v : Vector (Lin F) k) : Prop :=
  ∀ (i : Nat) (hi : i < k), WireOk mode n v[i]

/-- `CompoundOuts` wire invariant. -/
private def CompoundOutsOk (mode : RelocMode) (n : Nat) (o : CompoundOuts (Lin F)) : Prop :=
  StepOutOk mode n o.lam ∧ StepOutOk mode n o.letrec ∧ StepOutOk mode n o.app ∧
  StepOutOk mode n o.let_ ∧ StepOutOk mode n o.ifExpr ∧ StepOutOk mode n o.unopExpr ∧
  StepOutOk mode n o.binopExpr

/-! ### `Lin.compact` preserves `linHasPub = false` -/

private def termNoPub (t : Option Var × F) : Prop :=
  match t.1 with
  | none => True
  | some (.pub _) => False
  | some (.aux _) => True

private theorem flattenTerms_noPub [PrimeField F] (l : Lin F) (coef : F)
    (acc : List (Option Var × F))
    (hl : linHasPub l = false) (hacc : ∀ t ∈ acc, termNoPub t) :
    ∀ t ∈ Lin.flattenTerms coef l acc, termNoPub t := by
  induction l generalizing coef acc with
  | var v =>
    intro t ht
    simp only [Lin.flattenTerms, List.mem_cons] at ht
    rcases ht with rfl | ht
    · cases v with
      | pub _ => simp at hl
      | aux _ => trivial
    · exact hacc t ht
  | const c =>
    intro t ht
    simp only [Lin.flattenTerms, List.mem_cons] at ht
    rcases ht with rfl | ht
    · trivial
    · exact hacc t ht
  | add a b iha ihb =>
    simp only [linHasPub, Bool.or_eq_false_iff] at hl
    exact iha coef _ hl.1 (ihb coef acc hl.2 hacc)
  | sub a b iha ihb =>
    simp only [linHasPub, Bool.or_eq_false_iff] at hl
    exact iha coef _ hl.1 (ihb (-coef) acc hl.2 hacc)
  | neg a iha =>
    exact iha (-coef) acc hl hacc
  | scale c a iha =>
    exact iha (coef * c) acc hl hacc

private theorem mergeSortedAux_noPub [PrimeField F] (rest acc : List (Option Var × F))
    (hacc : ∀ t ∈ acc, termNoPub t) (hrest : ∀ t ∈ rest, termNoPub t) :
    ∀ t ∈ Lin.mergeSortedAux acc rest, termNoPub t := by
  induction rest generalizing acc with
  | nil => exact hacc
  | cons hd tl ih =>
    rcases hd with ⟨key, c⟩
    have hhd : termNoPub (key, c) := hrest (key, c) (List.mem_cons_self ..)
    have htl : ∀ t ∈ tl, termNoPub t := fun t ht => hrest t (List.mem_cons_of_mem _ ht)
    cases acc with
    | nil =>
      simp only [Lin.mergeSortedAux]
      split_ifs
      · exact ih [] hacc htl
      · exact ih [(key, c)] (by simpa using hhd) htl
    | cons hd' tail =>
      rcases hd' with ⟨key', c'⟩
      have hhd' : termNoPub (key', c') := hacc (key', c') (List.mem_cons_self ..)
      have htail : ∀ t ∈ tail, termNoPub t := fun t ht => hacc t (List.mem_cons_of_mem _ ht)
      simp only [Lin.mergeSortedAux]
      split_ifs
      · exact ih tail htail htl
      · refine ih ((key', c' + c) :: tail) ?_ htl
        intro t ht
        simp only [List.mem_cons] at ht
        rcases ht with rfl | ht
        · exact hhd'
        · exact htail t ht
      · exact ih ((key', c') :: tail) hacc htl
      · refine ih ((key, c) :: (key', c') :: tail) ?_ htl
        intro t ht
        simp only [List.mem_cons] at ht
        rcases ht with rfl | ht
        · exact hhd
        · exact hacc t (List.mem_cons.mpr ht)

private theorem termToLin_noPub [PrimeField F] (t : Option Var × F) (ht : termNoPub t) :
    linHasPub (Lin.termToLin t) = false := by
  rcases t with ⟨key, c⟩
  cases key with
  | none => rfl
  | some v =>
    cases v with
    | pub _ => exact False.elim ht
    | aux _ => simp only [Lin.termToLin]; split_ifs <;> rfl

private theorem ofTerms_noPub [PrimeField F] (ts : List (Option Var × F))
    (hts : ∀ t ∈ ts, termNoPub t) :
    linHasPub (Lin.ofTerms ts) = false := by
  induction ts with
  | nil => rfl
  | cons t ts ih =>
    have ht := termToLin_noPub t (hts t (List.mem_cons_self ..))
    cases ts with
    | nil => exact ht
    | cons t' ts' =>
      simp only [Lin.ofTerms, linHasPub_add, Bool.or_eq_false_iff]
      exact ⟨ht, ih fun x hx => hts x (List.mem_cons_of_mem _ hx)⟩

/-- `Lin.compact` preserves `.pub`-freedom (`linHasPub l = false`). -/
theorem linHasPub_compact [PrimeField F] {l : Lin F} (hl : linHasPub l = false) :
    linHasPub l.compact = false := by
  unfold Lin.compact
  apply ofTerms_noPub
  apply mergeSortedAux_noPub
  · intro _ h; cases h
  · intro t ht
    have hmem := (List.mergeSort_perm _ _).subset ht
    exact flattenTerms_noPub l 1 [] hl (fun _ h => by cases h) t hmem

/-! ### `WireOk`, `PtrOk`, `StepOutOk`, `VecOk` algebra & monotonicity -/

private theorem WireOk.noPub {mode : RelocMode} {n : Nat} {l : Lin F} (h : WireOk mode n l) :
    linHasPub l = false := by
  cases mode with
  | noPub => exact h
  | full => exact h.2

private theorem WireOk.mono {mode : RelocMode} {n m : Nat} {l : Lin F}
    (hnm : n ≤ m) (h : WireOk mode n l) : WireOk mode m l := by
  cases mode with
  | noPub => exact h
  | full => exact ⟨h.1.mono hnm, h.2⟩

private theorem WireOk.const (mode : RelocMode) (n : Nat) (c : F) :
    WireOk mode n (.const c) := by
  cases mode <;> simp [WireOk]

private theorem WireOk.zero [Zero F] (mode : RelocMode) (n : Nat) : WireOk mode n (0 : Lin F) := by
  cases mode <;> simp [WireOk]

private theorem WireOk.one [One F] (mode : RelocMode) (n : Nat) : WireOk mode n (1 : Lin F) := by
  cases mode <;> simp [WireOk]

private theorem WireOk.var_aux (mode : RelocMode) {n k : Nat} (hk : k < n) :
    WireOk mode n (.var (.aux k) : Lin F) := by
  cases mode with
  | noPub => rfl
  | full => exact ⟨hk, rfl⟩

private theorem WireOk.add {mode : RelocMode} {n : Nat} {a b : Lin F}
    (ha : WireOk mode n a) (hb : WireOk mode n b) : WireOk mode n (a + b) := by
  cases mode with
  | noPub => exact Bool.or_eq_false_iff.mpr ⟨ha, hb⟩
  | full => exact ⟨⟨ha.1, hb.1⟩, Bool.or_eq_false_iff.mpr ⟨ha.2, hb.2⟩⟩

private theorem WireOk.sub {mode : RelocMode} {n : Nat} {a b : Lin F}
    (ha : WireOk mode n a) (hb : WireOk mode n b) : WireOk mode n (a - b) := by
  cases mode with
  | noPub => exact Bool.or_eq_false_iff.mpr ⟨ha, hb⟩
  | full => exact ⟨⟨ha.1, hb.1⟩, Bool.or_eq_false_iff.mpr ⟨ha.2, hb.2⟩⟩

private theorem WireOk.neg {mode : RelocMode} {n : Nat} {a : Lin F}
    (ha : WireOk mode n a) : WireOk mode n (-a) := by
  cases mode with
  | noPub => exact ha
  | full => exact ⟨ha.1, ha.2⟩

private theorem WireOk.scale {mode : RelocMode} {n : Nat} (c : F) {a : Lin F}
    (ha : WireOk mode n a) : WireOk mode n (.scale c a) := by
  cases mode with
  | noPub => exact ha
  | full => exact ⟨ha.1, ha.2⟩

private theorem WireOk.compact [FieldModel F] {mode : RelocMode} {n : Nat} {a : Lin F}
    (ha : WireOk mode n a) : WireOk mode n a.compact := by
  cases mode with
  | noPub => exact linHasPub_compact ha
  | full => exact ⟨Lin.auxBelow_compact n ha.1, linHasPub_compact ha.2⟩

private theorem WireOk.sum [Zero F] {mode : RelocMode} {n : Nat} {xs : List (Lin F)}
    (hxs : ∀ x ∈ xs, WireOk mode n x) : WireOk mode n (Lin.sum xs) := by
  induction xs with
  | nil => exact WireOk.zero mode n
  | cons x xs ih =>
    simpa [Lin.sum] using
      WireOk.add (hxs x (List.mem_cons_self ..)) (ih fun y hy => hxs y (List.mem_cons_of_mem _ hy))

private theorem PtrOk.mono {mode : RelocMode} {n m : Nat} {p : Ptr (Lin F)}
    (hnm : n ≤ m) (h : PtrOk mode n p) : PtrOk mode m p :=
  ⟨h.1.mono hnm, h.2.mono hnm⟩

private theorem PtrOk.const (mode : RelocMode) (n : Nat) (p : Ptr VestaFp) :
    PtrOk mode n (constPtr p) :=
  ⟨WireOk.const mode n p.tag, WireOk.const mode n p.hash⟩

private theorem StepOutOk.mono {mode : RelocMode} {n m : Nat} {o : StepOut (Lin F)}
    (hnm : n ≤ m) (h : StepOutOk mode n o) : StepOutOk mode m o :=
  ⟨h.1.mono hnm, h.2.1.mono hnm, h.2.2.1.mono hnm, h.2.2.2.mono hnm⟩

private theorem StepOutOk.error (mode : RelocMode) (n : Nat) :
    StepOutOk mode n errorStepOut :=
  ⟨PtrOk.const mode n nilPtr, PtrOk.const mode n envEmptyPtr,
   PtrOk.const mode n errorContPtr, WireOk.one mode n⟩

private theorem VecOk.mono {k : Nat} {mode : RelocMode} {n m : Nat} {v : Vector (Lin F) k}
    (hnm : n ≤ m) (h : VecOk mode n v) : VecOk mode m v :=
  fun i hi => (h i hi).mono hnm

private theorem VecOk.take {k m : Nat} {mode : RelocMode} {n : Nat} {v : Vector (Lin F) k}
    (h : VecOk mode n v) : VecOk mode n (v.take m) := by
  intro i hi
  cases v
  simpa [Vector.take_eq_extract, Vector.extract] using
    h i (Nat.lt_of_lt_of_le hi (Nat.min_le_right m k))

private theorem VecOk.getD [Zero F] {k : Nat} {mode : RelocMode} {n : Nat} {v : Vector (Lin F) k}
    (h : VecOk mode n v) (i : Nat) : WireOk mode n (v.getD i 0) := by
  by_cases hi : i < k
  · simpa [Vector.getD, hi] using h i hi
  · simpa [Vector.getD, hi] using WireOk.zero mode n

/-! ### `OpsOk` & `CircuitOk` combinators -/

private theorem opsOk_pure {α : Type} (mode : RelocMode) (n : Nat) (a : α) :
    OpsOk (F := F) (H := H) mode n ((pure a : Circuit F H α).ops n) := by
  cases mode <;> simp [OpsOk]

private theorem opsOk_scope {α : Type} (mode : RelocMode) (n : Nat) (s : String)
    (c : Circuit F H α) :
    OpsOk mode n ((scope s c).ops n) ↔ OpsOk mode n (c.ops n) := by
  cases mode <;> simp [OpsOk]

private theorem opsOk_bind {α β : Type} (mode : RelocMode) (n : Nat)
    (c : Circuit F H α) (f : α → Circuit F H β) :
    OpsOk mode n ((c >>= f).ops n) ↔
      OpsOk mode n (c.ops n) ∧
        OpsOk mode (n + c.size n) ((f (c.output n)).ops (n + c.size n)) := by
  cases mode with
  | noPub => simp [OpsOk]
  | full =>
    simp only [OpsOk, opsNoPub_bind, opsAuxOnlyCausal_bind]
    tauto

private theorem opsOk_alloc (mode : RelocMode) (n : Nat) (gen : H → Env F → F)
    (hgen : GenOk mode n gen) :
    OpsOk mode n ((alloc gen).ops n) := by
  cases mode with
  | noPub => simp [OpsOk]
  | full =>
    dsimp only [GenOk] at hgen
    exact ⟨by simp, by simpa using hgen⟩

private theorem opsOk_allocN (mode : RelocMode) (n k : Nat) (gen : H → Env F → Vector F k)
    (hgen : GenOk mode n gen) :
    OpsOk mode n ((allocN k gen).ops n) := by
  cases mode with
  | noPub => simp [OpsOk]
  | full =>
    dsimp only [GenOk] at hgen
    exact ⟨by simp, by simpa [ops_allocN] using hgen⟩

private theorem opsOk_enforce (mode : RelocMode) (n : Nat) {a b c : Lin F} (l : String)
    (ha : WireOk mode n a) (hb : WireOk mode n b) (hc : WireOk mode n c) :
    OpsOk (H := H) mode n ((enforce a b c l).ops n) := by
  have hnp : OpsNoPub ((enforce (H := H) a b c l).ops n) :=
    (opsNoPub_enforce_circuit n a b c l).mpr ⟨ha.noPub, hb.noPub, hc.noPub⟩
  cases mode with
  | noPub => exact hnp
  | full => exact ⟨hnp, opsAuxOnlyCausal_enforce_circuit n a b c l⟩

private theorem opsOk_guard (mode : RelocMode) (n : Nat) (cond : Bool) (msg : String) :
    OpsOk (F := F) (H := H) mode n ((Lurk.guard cond msg).ops n) := by
  unfold Lurk.guard
  cases cond
  · cases mode <;> simp [OpsOk, ops_fail]
  · exact opsOk_pure mode n ()

private theorem circuitOk_pure {α : Type} {mode : RelocMode} {n : Nat} {a : α}
    {Q : Nat → α → Prop} (hq : Q n a) :
    CircuitOk (F := F) (H := H) mode n (pure a) Q :=
  ⟨opsOk_pure mode n a, by simpa [Circuit.size_pure, Circuit.output_pure] using hq⟩

private theorem circuitOk_scope {α : Type} {mode : RelocMode} {n : Nat} {s : String}
    {c : Circuit F H α} {Q : Nat → α → Prop} (hc : CircuitOk mode n c Q) :
    CircuitOk mode n (scope s c) Q :=
  ⟨(opsOk_scope mode n s c).mpr hc.1, by simpa [size_scope, output_scope] using hc.2⟩

private theorem circuitOk_bind {α β : Type} {mode : RelocMode} {n : Nat}
    {c : Circuit F H α} {f : α → Circuit F H β}
    {P : Nat → α → Prop} {Q : Nat → β → Prop}
    (hc : CircuitOk mode n c P)
    (hf : ∀ m x, n ≤ m → P m x → CircuitOk mode m (f x) Q) :
    CircuitOk mode n (c >>= f) Q := by
  have h2 := hf (n + c.size n) (c.output n) (Nat.le_add_right n _) hc.2
  refine ⟨(opsOk_bind mode n c f).mpr ⟨hc.1, h2.1⟩, ?_⟩
  simpa [Circuit.size_bind, Circuit.output_bind, Nat.add_assoc] using h2.2

private theorem circuitOk_seq {β : Type} {mode : RelocMode} {n : Nat}
    {c : Circuit F H Unit} {f : Circuit F H β}
    {Q : Nat → β → Prop}
    (hc : OpsOk mode n (c.ops n))
    (hf : ∀ m, n ≤ m → CircuitOk mode m f Q) :
    CircuitOk mode n (do c; f) Q :=
  circuitOk_bind (P := fun _ _ => True) ⟨hc, trivial⟩ fun m _ hm _ => hf m hm

private theorem circuitOk_guard_seq {β : Type} {mode : RelocMode} {n : Nat}
    (cond : Bool) (msg : String) {f : Circuit F H β} {Q : Nat → β → Prop}
    (hf : CircuitOk mode n f Q) :
    CircuitOk mode n (do Lurk.guard cond msg; f) Q := by
  have hsz : (Lurk.guard (F := F) (H := H) cond msg).size n = 0 := by
    unfold Lurk.guard; cases cond <;> simp [size_fail]
  refine ⟨(opsOk_bind mode n _ _).mpr ⟨opsOk_guard mode n cond msg, by simpa [hsz] using hf.1⟩, ?_⟩
  simpa [Circuit.size_bind, Circuit.output_bind, hsz] using hf.2

private theorem circuitOk_alloc (mode : RelocMode) (n : Nat) (gen : H → Env F → F)
    (hgen : GenOk mode n gen) :
    CircuitOk mode n (alloc gen) (WireOk mode) := by
  refine ⟨opsOk_alloc mode n gen hgen, ?_⟩
  simp only [size_alloc, output_alloc]
  exact WireOk.var_aux mode (Nat.lt_succ_self n)

private theorem circuitOk_allocN (mode : RelocMode) (n k : Nat) (gen : H → Env F → Vector F k)
    (hgen : GenOk mode n gen) :
    CircuitOk mode n (allocN k gen) (VecOk mode) := by
  refine ⟨opsOk_allocN mode n k gen hgen, fun i hi => ?_⟩
  simp only [size_allocN, output_allocN, Vector.getElem_ofFn]
  exact WireOk.var_aux mode (by omega)

private theorem genOk_of_eval [PrimeField F] {α : Type} {mode : RelocMode} {n : Nat}
    (gen : H → Env F → α)
    (h : ∀ (h : H) (e₁ e₂ : Env F),
      (∀ l : Lin F, WireOk mode n l → l.eval e₁ = l.eval e₂) → gen h e₁ = gen h e₂) :
    GenOk mode n gen := by
  cases mode with
  | noPub => trivial
  | full =>
    intro adv e₁ e₂ hagree
    exact h adv e₁ e₂ (fun _ hl => lin_eval_eq_of_agreeAuxBelow hagree hl.1 hl.2)

private theorem opsOk_forList_from {α : Type} (mode : RelocMode) (n0 : Nat) (xs : List α)
    (f : α → Circuit F H Unit)
    (hf : ∀ x ∈ xs, ∀ m, n0 ≤ m → OpsOk mode m ((f x).ops m)) :
    ∀ n, n0 ≤ n → OpsOk mode n ((Circuit.forList xs f).ops n) := by
  induction xs with
  | nil => intro n _; exact opsOk_pure mode n ()
  | cons x xs ih =>
    intro n hn
    dsimp only [Circuit.forList]
    rw [opsOk_bind]
    exact ⟨hf x (List.mem_cons_self ..) n hn,
      ih (fun y hy m hm => hf y (List.mem_cons_of_mem _ hy) m hm) _ (Nat.le_trans hn (Nat.le_add_right n _))⟩

/-! ### Primitive Gadgets (`Basic`, `Bool`, `Bits`, `Mux`, `Poseidon`) -/

section Primitives
variable [FieldModel F]

private theorem assertEq_ok {mode : RelocMode} {n : Nat} {a b : Lin F} (l : String)
    (ha : WireOk mode n a) (hb : WireOk mode n b) :
    OpsOk (H := H) mode n ((assertEq a b l).ops n) :=
  opsOk_enforce mode n l (ha.sub hb) (WireOk.one mode n) (WireOk.zero mode n)

private theorem assertBool_ok {mode : RelocMode} {n : Nat} {b : Lin F} (l : String)
    (hb : WireOk mode n b) :
    OpsOk (H := H) mode n ((assertBool b l).ops n) :=
  opsOk_enforce mode n l hb ((WireOk.one mode n).sub hb) (WireOk.zero mode n)

private theorem condAssertEq_ok {mode : RelocMode} {n : Nat} {c a b : Lin F} (l : String)
    (hc : WireOk mode n c) (ha : WireOk mode n a) (hb : WireOk mode n b) :
    OpsOk (H := H) mode n ((condAssertEq c a b l).ops n) :=
  opsOk_enforce mode n l hc (ha.sub hb) (WireOk.zero mode n)

private theorem mul_ok {mode : RelocMode} {n : Nat} {a b : Lin F}
    (ha : WireOk mode n a) (hb : WireOk mode n b) :
    CircuitOk (H := H) mode n (mul a b) (WireOk mode) := by
  unfold mul
  refine circuitOk_bind (circuitOk_alloc mode n _ (genOk_of_eval _ fun _ _ _ hev => by
    rw [hev a ha, hev b hb])) fun m z hm hz => ?_
  refine circuitOk_seq (opsOk_enforce mode m _ (ha.mono hm) (hb.mono hm) hz) fun m' hm' => ?_
  exact circuitOk_pure (hz.mono hm')

private theorem square_ok {mode : RelocMode} {n : Nat} {a : Lin F}
    (ha : WireOk mode n a) :
    CircuitOk (H := H) mode n (square a) (WireOk mode) := by
  unfold square
  refine circuitOk_bind (circuitOk_alloc mode n _ (genOk_of_eval _ fun _ _ _ hev => by
    rw [hev a ha])) fun m z hm hz => ?_
  refine circuitOk_seq (opsOk_enforce mode m _ (ha.mono hm) (ha.mono hm) hz) fun m' hm' => ?_
  exact circuitOk_pure (hz.mono hm')

private theorem materialize_ok {mode : RelocMode} {n : Nat} {a : Lin F} (l : String := "materialize")
    (ha : WireOk mode n a) :
    CircuitOk (H := H) mode n (materialize a l) (WireOk mode) := by
  unfold materialize
  refine circuitOk_bind (circuitOk_alloc mode n _ (genOk_of_eval _ fun _ _ _ hev => by
    rw [hev a ha])) fun m v hm hv => ?_
  refine circuitOk_seq (opsOk_enforce mode m l (ha.mono hm) (WireOk.one mode m) hv) fun m' hm' => ?_
  exact circuitOk_pure (hv.mono hm')

private theorem isZero_ok {mode : RelocMode} {n : Nat} {x : Lin F}
    (hx : WireOk mode n x) :
    CircuitOk (H := H) mode n (isZero x) (WireOk mode) := by
  unfold isZero
  apply circuitOk_scope
  refine circuitOk_bind (circuitOk_alloc mode n _ (genOk_of_eval _ fun _ _ _ hev => by
    rw [hev x hx])) fun m1 inv hm01 hinv => ?_
  refine circuitOk_bind (circuitOk_alloc mode m1 _ (genOk_of_eval _ fun _ _ _ hev => by
    rw [hev x (hx.mono hm01)])) fun m2 b hm12 hb => ?_
  have hm02 := Nat.le_trans hm01 hm12
  refine circuitOk_seq (opsOk_enforce mode m2 _ (hx.mono hm02) (hinv.mono hm12)
    ((WireOk.one mode m2).sub hb)) fun m3 hm23 => ?_
  refine circuitOk_seq (opsOk_enforce mode m3 _ (hx.mono (Nat.le_trans hm02 hm23)) (hb.mono hm23)
    (WireOk.zero mode m3)) fun m4 hm34 => ?_
  exact circuitOk_pure (hb.mono (Nat.le_trans hm23 hm34))

private theorem isEqual_ok {mode : RelocMode} {n : Nat} {x y : Lin F}
    (hx : WireOk mode n x) (hy : WireOk mode n y) :
    CircuitOk (H := H) mode n (isEqual x y) (WireOk mode) :=
  circuitOk_scope (isZero_ok (hx.sub hy))

private theorem boolAnd_ok {mode : RelocMode} {n : Nat} {a b : Lin F}
    (ha : WireOk mode n a) (hb : WireOk mode n b) :
    CircuitOk (H := H) mode n (boolAnd a b) (WireOk mode) :=
  circuitOk_scope (mul_ok ha hb)

private theorem boolOr_ok {mode : RelocMode} {n : Nat} {a b : Lin F}
    (ha : WireOk mode n a) (hb : WireOk mode n b) :
    CircuitOk (H := H) mode n (boolOr a b) (WireOk mode) := by
  unfold boolOr
  apply circuitOk_scope
  refine circuitOk_bind (circuitOk_alloc mode n _ (genOk_of_eval _ fun _ _ _ hev => by
    rw [hev a ha, hev b hb])) fun m r hm hr => ?_
  refine circuitOk_seq (opsOk_enforce mode m _ ((WireOk.one mode m).sub (ha.mono hm))
    ((WireOk.one mode m).sub (hb.mono hm)) ((WireOk.one mode m).sub hr)) fun m' hm' => ?_
  exact circuitOk_pure (hr.mono hm')

private theorem select_ok {mode : RelocMode} {n : Nat} {c a b : Lin F}
    (hc : WireOk mode n c) (ha : WireOk mode n a) (hb : WireOk mode n b) :
    CircuitOk (H := H) mode n (select c a b) (WireOk mode) := by
  unfold select
  apply circuitOk_scope
  refine circuitOk_bind (circuitOk_alloc mode n _ (genOk_of_eval _ fun _ _ _ hev => by
    rw [hev c hc, hev a ha, hev b hb])) fun m r hm hr => ?_
  refine circuitOk_seq (opsOk_enforce mode m _ (hc.mono hm) ((ha.mono hm).sub (hb.mono hm))
    (hr.sub (hb.mono hm))) fun m' hm' => ?_
  exact circuitOk_pure (hr.mono hm')

private theorem condSwap_ok {mode : RelocMode} {n : Nat} {c a b : Lin F}
    (hc : WireOk mode n c) (ha : WireOk mode n a) (hb : WireOk mode n b) :
    CircuitOk (H := H) mode n (condSwap c a b) (fun m p => WireOk mode m p.1 ∧ WireOk mode m p.2) := by
  unfold condSwap
  apply circuitOk_scope
  refine circuitOk_bind (circuitOk_alloc mode n _ (genOk_of_eval _ fun _ _ _ hev => by
    rw [hev c hc, hev a ha, hev b hb])) fun m t hm ht => ?_
  refine circuitOk_seq (opsOk_enforce mode m _ (hc.mono hm) ((hb.mono hm).sub (ha.mono hm)) ht)
    fun m' hm' => ?_
  have hnm' := Nat.le_trans hm hm'
  exact circuitOk_pure ⟨(ha.mono hnm').add (ht.mono hm'), (hb.mono hnm').sub (ht.mono hm')⟩

private theorem divUnchecked_ok {mode : RelocMode} {n : Nat} {x y : Lin F}
    (hx : WireOk mode n x) (hy : WireOk mode n y) :
    CircuitOk (H := H) mode n (divUnchecked x y) (WireOk mode) := by
  unfold divUnchecked
  apply circuitOk_scope
  refine circuitOk_bind (circuitOk_alloc mode n _ (genOk_of_eval _ fun _ _ _ hev => by
    rw [hev x hx, hev y hy])) fun m q hm hq => ?_
  refine circuitOk_seq (opsOk_enforce mode m _ hq (hy.mono hm) (hx.mono hm)) fun m' hm' => ?_
  exact circuitOk_pure (hq.mono hm')

private theorem fromBitsPrefix_ok {k : Nat} {mode : RelocMode} {n : Nat} {bits : Vector (Lin F) k}
    (hbits : VecOk mode n bits) : ∀ m, WireOk mode n (fromBitsPrefix bits m)
  | 0 => WireOk.zero mode n
  | m + 1 => (fromBitsPrefix_ok hbits m).add ((hbits.getD m).scale _)

private theorem fromBitsLin_ok {k : Nat} {mode : RelocMode} {n : Nat} {bits : Vector (Lin F) k}
    (hbits : VecOk mode n bits) : WireOk mode n (fromBitsLin bits) :=
  fromBitsPrefix_ok hbits k

private theorem fromBits_ok {k : Nat} {mode : RelocMode} {n : Nat} {bits : Vector (Lin F) k}
    (hbits : VecOk mode n bits) :
    CircuitOk (H := H) mode n (fromBits bits) (WireOk mode) :=
  circuitOk_pure (fromBitsLin_ok hbits)

private theorem assertVecBool_ok {k : Nat} {mode : RelocMode} {n : Nat} {bits : Vector (Lin F) k}
    (hbits : VecOk mode n bits) :
    OpsOk (H := H) mode n ((assertVecBool bits).ops n) := by
  unfold assertVecBool Circuit.forVec
  rw [opsOk_scope]
  refine opsOk_forList_from mode n bits.toList _ (fun b hb m hm => ?_) n (Nat.le_refl n)
  rw [List.mem_iff_getElem] at hb
  obtain ⟨i, hi, rfl⟩ := hb
  have hik : i < k := by simpa using hi
  exact assertBool_ok _ ((hbits i hik).mono hm)

private theorem toBitsUnchecked_ok {mode : RelocMode} {n : Nat} (k : Nat) {x : Lin F}
    (hx : WireOk mode n x) :
    CircuitOk (H := H) mode n (toBitsUnchecked k x) (VecOk mode) := by
  unfold toBitsUnchecked
  apply circuitOk_scope
  refine circuitOk_bind (circuitOk_allocN mode n k _ (genOk_of_eval _ fun _ _ _ hev => by
    rw [hev x hx])) fun m1 bits hm01 hbits => ?_
  refine circuitOk_seq (assertVecBool_ok hbits) fun m2 hm12 => ?_
  have hm02 := Nat.le_trans hm01 hm12
  refine circuitOk_seq (assertEq_ok _ (fromBitsLin_ok (hbits.mono hm12)) (hx.mono hm02))
    fun m3 hm23 => ?_
  exact circuitOk_pure (hbits.mono (Nat.le_trans hm12 hm23))

private theorem toBits_ok {mode : RelocMode} {n : Nat} (k : Nat) {x : Lin F}
    (hx : WireOk mode n x) :
    CircuitOk (H := H) mode n (toBits k x) (VecOk mode) :=
  circuitOk_guard_seq _ _ (toBitsUnchecked_ok k hx)

private theorem lessThanConstAux_ok {k : Nat} {mode : RelocMode} (bound : Nat)
    {bits : Vector (Lin F) k} :
    ∀ (m n : Nat), VecOk mode n bits →
      CircuitOk (H := H) mode n (lessThanConstAux bound bits m)
        (fun m' opt => match opt with | none => True | some w => WireOk mode m' w)
  | 0, n, _ => circuitOk_pure trivial
  | m + 1, n, hbits => by
    unfold lessThanConstAux
    refine circuitOk_bind (lessThanConstAux_ok bound m n hbits) fun m1 prev hm01 hprev => ?_
    have hb : WireOk mode m1 (bits.getD m 0) := (hbits.mono hm01).getD m
    split_ifs
    · cases prev with
      | none => exact circuitOk_pure ((WireOk.one mode m1).sub hb)
      | some w =>
        refine circuitOk_bind (boolOr_ok ((WireOk.one mode m1).sub hb) hprev) fun m2 r _ hr => ?_
        exact circuitOk_pure hr
    · cases prev with
      | none => exact circuitOk_pure trivial
      | some w =>
        refine circuitOk_bind (boolAnd_ok ((WireOk.one mode m1).sub hb) hprev) fun m2 r _ hr => ?_
        exact circuitOk_pure hr

private theorem lessThanConst_ok {mode : RelocMode} {n : Nat} (k bound : Nat)
    {bits : Vector (Lin F) k} (hbits : VecOk mode n bits) :
    CircuitOk (H := H) mode n (lessThanConst k bound bits) (WireOk mode) := by
  unfold lessThanConst
  apply circuitOk_scope
  split_ifs
  · exact circuitOk_pure (WireOk.one mode n)
  · refine circuitOk_bind (lessThanConstAux_ok bound k n hbits) fun m1 opt _ hopt => ?_
    cases opt with
    | none => exact circuitOk_pure (WireOk.zero mode m1)
    | some w => exact circuitOk_pure hopt

private theorem assertLessThanConst_ok {mode : RelocMode} {n : Nat} (k bound : Nat)
    {bits : Vector (Lin F) k} (hbits : VecOk mode n bits) :
    OpsOk (H := H) mode n ((assertLessThanConst k bound bits).ops n) := by
  unfold assertLessThanConst
  rw [opsOk_scope, opsOk_bind]
  have hlt := lessThanConst_ok (H := H) k bound hbits
  exact ⟨hlt.1, assertEq_ok _ hlt.2 (WireOk.one mode _)⟩

private theorem toBitsStrict_ok {mode : RelocMode} {n : Nat} (k bound : Nat) {x : Lin F}
    (hx : WireOk mode n x) :
    CircuitOk (H := H) mode n (toBitsStrict k bound x) (VecOk mode) := by
  unfold toBitsStrict
  apply circuitOk_scope
  apply circuitOk_guard_seq
  refine circuitOk_bind (toBitsUnchecked_ok k hx) fun m1 bits _ hbits => ?_
  refine circuitOk_seq (assertLessThanConst_ok k bound hbits) fun m2 hm12 => ?_
  exact circuitOk_pure (hbits.mono hm12)

private theorem toBitsCanonical_ok {mode : RelocMode} {n : Nat} (k : Nat) {x : Lin F}
    (hx : WireOk mode n x) :
    CircuitOk (H := H) mode n (toBitsCanonical k x) (VecOk mode) :=
  circuitOk_guard_seq _ _ (toBitsStrict_ok k (PrimeField.modulus F) hx)

private theorem assertOneHotStrict_ok {mode : RelocMode} {n : Nat} {xs : List (Lin F)}
    (hxs : ∀ x ∈ xs, WireOk mode n x) :
    OpsOk (H := H) mode n ((assertOneHotStrict xs).ops n) := by
  unfold assertOneHotStrict
  rw [opsOk_scope]
  have hinner : CircuitOk (H := H) mode n
      (do guard (xs.length ≤ PrimeField.modulus F)
            s!"assertOneHotStrict: {xs.length} selectors exceeds field modulus {PrimeField.modulus F}"
          assertListBool xs
          assertEq (Lin.sum xs) 1 "sum of one-hot selectors = 1")
      (fun _ _ => True) := by
    apply circuitOk_guard_seq
    refine circuitOk_seq ?_ fun m hm =>
      ⟨assertEq_ok _ (WireOk.sum fun x hx => (hxs x hx).mono hm) (WireOk.one mode m), trivial⟩
    unfold assertListBool
    rw [opsOk_scope]
    exact opsOk_forList_from mode n xs _ (fun x hx m hm => assertBool_ok _ ((hxs x hx).mono hm))
      n (Nat.le_refl n)
  exact hinner.1

private theorem caseSelectAux_ok {mode : RelocMode} :
    ∀ (cases : List (Lin F × Lin F)) (n : Nat) (acc : Lin F),
      WireOk mode n acc →
      (∀ p ∈ cases, WireOk mode n p.1 ∧ WireOk mode n p.2) →
      CircuitOk (H := H) mode n (caseSelectAux acc cases) (WireOk mode)
  | [], n, acc, hacc, _ => circuitOk_pure hacc
  | [(c, v)], n, acc, hacc, hcases => by
    have ⟨hc, hv⟩ := hcases (c, v) (List.mem_cons_self ..)
    unfold caseSelectAux
    refine circuitOk_bind (circuitOk_alloc mode n _ (genOk_of_eval _ fun _ _ _ hev => by
      rw [hev acc hacc, hev c hc, hev v hv])) fun m r hm hr => ?_
    refine circuitOk_seq (opsOk_enforce mode m _ (hc.mono hm) (hv.mono hm)
      (hr.sub (hacc.mono hm))) fun m' hm' => ?_
    exact circuitOk_pure (hr.mono hm')
  | (c, v) :: p2 :: rest, n, acc, hacc, hcases => by
    have ⟨hc, hv⟩ := hcases (c, v) (List.mem_cons_self ..)
    unfold caseSelectAux
    refine circuitOk_bind (mul_ok hc hv) fun m t hm ht => ?_
    exact caseSelectAux_ok (p2 :: rest) m (acc + t) ((hacc.mono hm).add ht)
      (fun q hq => let ⟨hq1, hq2⟩ := hcases q (List.mem_cons_of_mem _ hq); ⟨hq1.mono hm, hq2.mono hm⟩)

private theorem caseSelect_ok {mode : RelocMode} {n : Nat} {cases : List (Lin F × Lin F)}
    (hcases : ∀ p ∈ cases, WireOk mode n p.1 ∧ WireOk mode n p.2) :
    CircuitOk (H := H) mode n (caseSelect cases) (WireOk mode) :=
  circuitOk_scope (caseSelectAux_ok cases n 0 (WireOk.zero mode n) hcases)

private theorem caseSelectOneHot_ok {mode : RelocMode} {n : Nat} {cases : List (Lin F × Lin F)}
    (hcases : ∀ p ∈ cases, WireOk mode n p.1 ∧ WireOk mode n p.2) :
    CircuitOk (H := H) mode n (caseSelectOneHot cases) (WireOk mode) := by
  cases cases with
  | nil => exact circuitOk_scope (circuitOk_pure (WireOk.zero mode n))
  | cons p0 rest =>
    rcases p0 with ⟨c0, v0⟩
    have hv0 := (hcases (c0, v0) (List.mem_cons_self ..)).2
    apply circuitOk_scope
    refine caseSelectAux_ok _ n v0 hv0 fun q hq => ?_
    rw [List.mem_map] at hq
    obtain ⟨⟨c, v⟩, hcv, rfl⟩ := hq
    have ⟨hc, hv⟩ := hcases (c, v) (List.mem_cons_of_mem _ hcv)
    exact ⟨hc, hv.sub hv0⟩

/-! ### Compact Poseidon Permutation Gadget -/

private theorem sboxGadget_ok {mode : RelocMode} {n : Nat} (exp : SboxExp) {x : Lin F}
    (hx : WireOk mode n x) :
    CircuitOk (H := H) mode n (sboxGadget exp x) (WireOk mode) := by
  unfold sboxGadget
  apply circuitOk_scope
  cases exp with
  | pow5 =>
    refine circuitOk_bind (square_ok hx) fun m1 x2 hm01 hx2 => ?_
    refine circuitOk_bind (square_ok hx2) fun m2 x4 hm12 hx4 => ?_
    exact mul_ok hx4 (hx.mono (Nat.le_trans hm01 hm12))
  | pow7 =>
    refine circuitOk_bind (square_ok hx) fun m1 x2 hm01 hx2 => ?_
    refine circuitOk_bind (square_ok hx2) fun m2 x4 hm12 hx4 => ?_
    refine circuitOk_bind (mul_ok hx4 (hx2.mono hm12)) fun m3 x6 hm23 hx6 => ?_
    exact mul_ok hx6 (hx.mono (Nat.le_trans hm01 (Nat.le_trans hm12 hm23)))

omit [FieldModel F] in
private theorem addRoundConstantsLin_ok {t : Nat} {mode : RelocMode} {n : Nat}
    (rc : Vector F t) {s : Vector (Lin F) t} (hs : VecOk mode n s) :
    VecOk mode n (addRoundConstantsLin rc s) := fun i hi => by
  simp only [addRoundConstantsLin, Vector.getElem_ofFn]
  exact (hs i hi).add (WireOk.const mode n _)

private theorem linDotAux_ok {t : Nat} {mode : RelocMode} {n : Nat}
    (row : Vector F t) {s : Vector (Lin F) t} (hs : VecOk mode n s) :
    ∀ (k : Nat) (hk : k ≤ t), WireOk mode n (linDotAux row s k hk)
  | 0, _ => WireOk.zero mode n
  | 1, hk => (hs 0 (by omega)).scale _
  | k + 2, hk => (linDotAux_ok row hs (k + 1) (by omega)).add ((hs (k + 1) (by omega)).scale _)

private theorem mdsMulLin_ok {t : Nat} {mode : RelocMode} {n : Nat}
    (mds : Vector (Vector F t) t) {s : Vector (Lin F) t} (hs : VecOk mode n s) :
    VecOk mode n (mdsMulLin mds s) := fun i hi => by
  simp only [mdsMulLin, Vector.getElem_ofFn]
  exact linDotAux_ok mds[i] hs t (Nat.le_refl t)

private theorem compactState_ok {t : Nat} {mode : RelocMode} {n : Nat}
    {s : Vector (Lin F) t} (hs : VecOk mode n s) :
    VecOk mode n (compactState s) := fun i hi => by
  simp only [compactState, Vector.getElem_map]
  exact (hs i hi).compact

omit [FieldModel F] in
private theorem mapPrefixAux_ok {t : Nat} {mode : RelocMode}
    (f : Lin F → Circuit F H (Lin F))
    (hf : ∀ m x, WireOk mode m x → CircuitOk mode m (f x) (WireOk mode))
    {s : Vector (Lin F) t} :
    ∀ (k : Nat) (hk : k ≤ t) (n : Nat), VecOk mode n s →
      CircuitOk mode n (mapPrefixAux f s k hk) (VecOk mode)
  | 0, _, n, _ => circuitOk_pure (fun i hi => by omega)
  | k + 1, hk, n, hs => by
    unfold mapPrefixAux
    refine circuitOk_bind (mapPrefixAux_ok f hf k (Nat.le_of_succ_le hk) n hs)
      fun m1 init hm01 hinit => ?_
    refine circuitOk_bind (hf m1 s[k] ((hs k (by omega)).mono hm01)) fun m2 y hm12 hy => ?_
    refine circuitOk_pure fun i hi => ?_
    by_cases hlt : i < k
    · simpa [Vector.getElem_push_lt hlt] using (hinit i hlt).mono hm12
    · have hik : i = k := by omega
      subst hik
      simpa using hy

private theorem fullRoundGadget_ok {t : Nat} {mode : RelocMode} {n : Nat}
    (exp : SboxExp) (mds : Vector (Vector F t) t) (rc : Vector F t)
    {s : Vector (Lin F) t} (hs : VecOk mode n s) :
    CircuitOk (H := H) mode n (fullRoundGadget exp mds rc s) (VecOk mode) := by
  unfold fullRoundGadget
  apply circuitOk_scope
  refine circuitOk_bind (mapPrefixAux_ok (sboxGadget exp) (fun _ _ hx => sboxGadget_ok exp hx) t
    (Nat.le_refl t) n (addRoundConstantsLin_ok rc hs)) fun m1 s2 _ hs2 => ?_
  exact circuitOk_pure (mdsMulLin_ok mds hs2)

private theorem partialRoundCompactGadget_ok {t : Nat} {mode : RelocMode} {n : Nat}
    (exp : SboxExp) (mds : Vector (Vector F t) t) (rc : Vector F t)
    {s : Vector (Lin F) t} (hs : VecOk mode n s) :
    CircuitOk (H := H) mode n (partialRoundCompactGadget exp mds rc s) (VecOk mode) := by
  unfold partialRoundCompactGadget
  apply circuitOk_scope
  have hs1 := addRoundConstantsLin_ok rc hs
  split_ifs with h0
  · refine circuitOk_bind (sboxGadget_ok exp (hs1 0 h0)) fun m1 y0 hm01 hy0 => ?_
    refine circuitOk_pure (compactState_ok (mdsMulLin_ok mds fun i hi => ?_))
    simp only [Vector.getElem_ofFn]
    split_ifs
    · exact hy0
    · exact (hs1 i hi).mono hm01
  · exact circuitOk_pure (compactState_ok (mdsMulLin_ok mds hs1))

private theorem fullRoundsLoopGadget_ok {t : Nat} {mode : RelocMode}
    (params : PoseidonParams F t) :
    ∀ (k offset : Nat) (hk : offset + k ≤ 2 * params.halfFullRounds + params.partialRounds)
      (n : Nat) (s : Vector (Lin F) t), VecOk mode n s →
      CircuitOk (H := H) mode n (fullRoundsLoopGadget params offset k hk s) (VecOk mode)
  | 0, _, _, n, _, hs => circuitOk_pure hs
  | k + 1, offset, hk, n, s, hs => by
    unfold fullRoundsLoopGadget
    refine circuitOk_bind (fullRoundGadget_ok params.sboxExp params.mds params.roundConstants[offset] hs)
      fun m1 s' _ hs' => ?_
    exact fullRoundsLoopGadget_ok params k (offset + 1) (by omega) m1 s' hs'

private theorem partialRoundsCompactLoopGadget_ok {t : Nat} {mode : RelocMode}
    (params : PoseidonParams F t) :
    ∀ (k offset : Nat) (hk : offset + k ≤ 2 * params.halfFullRounds + params.partialRounds)
      (n : Nat) (s : Vector (Lin F) t), VecOk mode n s →
      CircuitOk (H := H) mode n (partialRoundsCompactLoopGadget params offset k hk s) (VecOk mode)
  | 0, _, _, n, _, hs => circuitOk_pure hs
  | k + 1, offset, hk, n, s, hs => by
    unfold partialRoundsCompactLoopGadget
    refine circuitOk_bind (partialRoundCompactGadget_ok params.sboxExp params.mds
      params.roundConstants[offset] hs) fun m1 s' _ hs' => ?_
    exact partialRoundsCompactLoopGadget_ok params k (offset + 1) (by omega) m1 s' hs'

private theorem poseidonPermCompactGadget_ok {t : Nat} {mode : RelocMode} {n : Nat}
    (params : PoseidonParams F t) {s : Vector (Lin F) t} (hs : VecOk mode n s) :
    CircuitOk (H := H) mode n (poseidonPermCompactGadget params s) (VecOk mode) := by
  unfold poseidonPermCompactGadget
  apply circuitOk_scope
  refine circuitOk_bind (fullRoundsLoopGadget_ok params params.halfFullRounds 0 (by omega) n s hs)
    fun m1 s1 _ hs1 => ?_
  refine circuitOk_bind (partialRoundsCompactLoopGadget_ok params params.partialRounds
    params.halfFullRounds (by omega) m1 s1 hs1) fun m2 s2 _ hs2 => ?_
  exact fullRoundsLoopGadget_ok params params.halfFullRounds
    (params.halfFullRounds + params.partialRounds) (by omega) m2 s2 hs2

/-! ### VM Circuit Gadgets (`Lurk/VM/CircuitGadgets.lean` & `StepCircuit.lean` helpers) -/

private theorem poseidonHashPtrsCompact_ok {mode : RelocMode} {n : Nat}
    (params : PoseidonParams F 5) {a b : Ptr (Lin F)}
    (ha : PtrOk mode n a) (hb : PtrOk mode n b) :
    CircuitOk (H := H) mode n (poseidonHashPtrsCompact params a b) (WireOk mode) := by
  unfold poseidonHashPtrsCompact
  apply circuitOk_scope
  have hv : VecOk mode n #v[.const ((DomainTag.merkleArity4 : Nat) : F),
      a.tag, a.hash, b.tag, b.hash] := fun i hi => by
    match i with
    | 0 => exact WireOk.const mode n _
    | 1 => exact ha.1
    | 2 => exact ha.2
    | 3 => exact hb.1
    | 4 => exact hb.2
  refine circuitOk_bind (poseidonPermCompactGadget_ok params hv) fun m out _ hout => ?_
  exact circuitOk_pure (hout 1 (by omega))

private theorem condUnconsPair_ok {UserH : Type} [HasConsPreimage UserH F]
    {mode : RelocMode} {n : Nat} (proj : H → UserH) (params : PoseidonParams F 5)
    {active : Lin F} (expectedTag : F) {p : Ptr (Lin F)}
    (hact : WireOk mode n active) (hp : PtrOk mode n p) :
    CircuitOk mode n (condUnconsPair proj params active expectedTag p)
      (fun m ab => PtrOk mode m ab.1 ∧ PtrOk mode m ab.2) := by
  unfold condUnconsPair
  apply circuitOk_scope
  refine circuitOk_bind (circuitOk_allocN mode n 4 _ (genOk_of_eval _ fun _ _ _ hev => by
    rw [hev active hact, hev p.hash hp.2])) fun m1 w hm01 hw => ?_
  have ha : PtrOk mode m1 ⟨w[0], w[1]⟩ := ⟨hw 0 (by omega), hw 1 (by omega)⟩
  have hb : PtrOk mode m1 ⟨w[2], w[3]⟩ := ⟨hw 2 (by omega), hw 3 (by omega)⟩
  refine circuitOk_bind (poseidonHashPtrsCompact_ok params ha hb) fun m2 h hm12 hh => ?_
  have hm02 := Nat.le_trans hm01 hm12
  refine circuitOk_seq (condAssertEq_ok _ (hact.mono hm02) (hp.1.mono hm02) (WireOk.const mode m2 _))
    fun m3 hm23 => ?_
  have hm03 := Nat.le_trans hm02 hm23
  refine circuitOk_seq (condAssertEq_ok _ (hact.mono hm03) (hh.mono hm23) (hp.2.mono hm03))
    fun m4 hm34 => ?_
  have hm14 := Nat.le_trans hm12 (Nat.le_trans hm23 hm34)
  exact circuitOk_pure ⟨ha.mono hm14, hb.mono hm14⟩

private theorem condUnconsHash_ok {UserH : Type} [HasConsPreimage UserH F]
    {mode : RelocMode} {n : Nat} (proj : H → UserH) (params : PoseidonParams F 5)
    {active pHash : Lin F} (hact : WireOk mode n active) (hpH : WireOk mode n pHash) :
    CircuitOk mode n (condUnconsHash proj params active pHash)
      (fun m ab => PtrOk mode m ab.1 ∧ PtrOk mode m ab.2) := by
  unfold condUnconsHash
  apply circuitOk_scope
  refine circuitOk_bind (circuitOk_allocN mode n 4 _ (genOk_of_eval _ fun _ _ _ hev => by
    rw [hev active hact, hev pHash hpH])) fun m1 w hm01 hw => ?_
  have ha : PtrOk mode m1 ⟨w[0], w[1]⟩ := ⟨hw 0 (by omega), hw 1 (by omega)⟩
  have hb : PtrOk mode m1 ⟨w[2], w[3]⟩ := ⟨hw 2 (by omega), hw 3 (by omega)⟩
  refine circuitOk_bind (poseidonHashPtrsCompact_ok params ha hb) fun m2 h hm12 hh => ?_
  have hm02 := Nat.le_trans hm01 hm12
  refine circuitOk_seq (condAssertEq_ok _ (hact.mono hm02) hh (hpH.mono hm02)) fun m3 hm23 => ?_
  have hm13 := Nat.le_trans hm12 hm23
  exact circuitOk_pure ⟨ha.mono hm13, hb.mono hm13⟩

private theorem u64Truncate_ok {mode : RelocMode} {n : Nat} {active x : Lin F}
    (fullBits : Nat := 255) (hact : WireOk mode n active) (hx : WireOk mode n x) :
    CircuitOk (H := H) mode n (u64Truncate active x fullBits) (WireOk mode) := by
  unfold u64Truncate
  apply circuitOk_scope
  apply circuitOk_guard_seq
  refine circuitOk_bind (mul_ok hact hx) fun m1 x' _ hx' => ?_
  refine circuitOk_bind (toBitsCanonical_ok fullBits hx') fun m2 bits _ hbits => ?_
  exact fromBits_ok hbits.take

private theorem condUnconsOrHash_ok {UserH : Type} [HasConsPreimage UserH F]
    {mode : RelocMode} {n : Nat} (proj : H → UserH) (params : PoseidonParams F 5)
    {activeUncons pHash : Lin F} {a b : Ptr (Lin F)}
    (hact : WireOk mode n activeUncons) (hpH : WireOk mode n pHash)
    (ha : PtrOk mode n a) (hb : PtrOk mode n b) :
    CircuitOk mode n (condUnconsOrHash proj params activeUncons pHash a b)
      (fun m out => PtrOk mode m out.1 ∧ PtrOk mode m out.2.1 ∧ WireOk mode m out.2.2) := by
  unfold condUnconsOrHash
  apply circuitOk_scope
  refine circuitOk_bind (circuitOk_allocN mode n 4 _ (genOk_of_eval _ fun _ _ _ hev => by
    rw [hev activeUncons hact, hev pHash hpH])) fun m1 w hm01 hw => ?_
  have hx : PtrOk mode m1 ⟨w[0], w[1]⟩ := ⟨hw 0 (by omega), hw 1 (by omega)⟩
  have hy : PtrOk mode m1 ⟨w[2], w[3]⟩ := ⟨hw 2 (by omega), hw 3 (by omega)⟩
  refine circuitOk_bind (select_ok (hact.mono hm01) hx.1 (ha.1.mono hm01)) fun m2 in1 hm12 hin1 => ?_
  have hm02 := Nat.le_trans hm01 hm12
  refine circuitOk_bind (select_ok (hact.mono hm02) (hx.2.mono hm12) (ha.2.mono hm02)) fun m3 in2 hm23 hin2 => ?_
  have hm03 := Nat.le_trans hm02 hm23; have hm13 := Nat.le_trans hm12 hm23
  refine circuitOk_bind (select_ok (hact.mono hm03) (hy.1.mono hm13) (hb.1.mono hm03)) fun m4 in3 hm34 hin3 => ?_
  have hm04 := Nat.le_trans hm03 hm34; have hm14 := Nat.le_trans hm13 hm34
  refine circuitOk_bind (select_ok (hact.mono hm04) (hy.2.mono hm14) (hb.2.mono hm04)) fun m5 in4 hm45 hin4 => ?_
  have hm05 := Nat.le_trans hm04 hm45; have hm15 := Nat.le_trans hm14 hm45
  have hm25 := Nat.le_trans hm23 (Nat.le_trans hm34 hm45); have hm35 := Nat.le_trans hm34 hm45
  refine circuitOk_bind (poseidonHashPtrsCompact_ok params ⟨hin1.mono hm25, hin2.mono hm35⟩
    ⟨hin3.mono hm45, hin4⟩) fun m6 h hm56 hh => ?_
  have hm06 := Nat.le_trans hm05 hm56; have hm16 := Nat.le_trans hm15 hm56
  refine circuitOk_seq (condAssertEq_ok _ (hact.mono hm06) hh (hpH.mono hm06)) fun m7 hm67 => ?_
  have hm17 := Nat.le_trans hm16 hm67
  exact circuitOk_pure ⟨hx.mono hm17, hy.mono hm17, hh.mono hm67⟩

private theorem condOp1Poseidon_ok {UserH : Type} [HasConsPreimage UserH F] [HasCommPreimage UserH F]
    {mode : RelocMode} {n : Nat} (proj : H → UserH) (params : PoseidonParams F 5)
    {isCarCdr opCommit activeConsUnpack activeOpenComm : Lin F} {v : Ptr (Lin F)}
    (hcc : WireOk mode n isCarCdr) (hcom : WireOk mode n opCommit)
    (hacu : WireOk mode n activeConsUnpack) (haoc : WireOk mode n activeOpenComm)
    (hv : PtrOk mode n v) :
    CircuitOk mode n (condOp1Poseidon proj params isCarCdr opCommit activeConsUnpack activeOpenComm v)
      (fun m out => PtrOk mode m out.1 ∧ PtrOk mode m out.2.1 ∧ WireOk mode m out.2.2.1 ∧
        WireOk mode m out.2.2.2.1 ∧ PtrOk mode m out.2.2.2.2) := by
  unfold condOp1Poseidon
  apply circuitOk_scope
  refine circuitOk_bind (circuitOk_allocN mode n 4 _ (genOk_of_eval _ fun _ _ _ hev => by
    rw [hev activeConsUnpack hacu, hev activeOpenComm haoc, hev v.hash hv.2])) fun m1 w hm01 hw => ?_
  have hw0 := hw 0 (by omega); have hw1 := hw 1 (by omega)
  have hw2 := hw 2 (by omega); have hw3 := hw 3 (by omega)
  have hlane0 : WireOk mode m1 (.const ((DomainTag.lurkCommTag : Nat) : F) +
      .scale ((DomainTag.merkleArity4 : Nat) : F) isCarCdr -
      .scale ((DomainTag.lurkCommTag : Nat) : F) isCarCdr) :=
    ((WireOk.const mode m1 _).add ((hcc.mono hm01).scale _)).sub ((hcc.mono hm01).scale _)
  refine circuitOk_bind (select_ok (hcom.mono hm01) (WireOk.zero mode m1) hw0) fun m2 l1 hm12 hl1 => ?_
  have hm02 := Nat.le_trans hm01 hm12
  refine circuitOk_bind (select_ok (hcom.mono hm02) (hv.1.mono hm02) (hw1.mono hm12)) fun m3 l2 hm23 hl2 => ?_
  have hm03 := Nat.le_trans hm02 hm23; have hm13 := Nat.le_trans hm12 hm23
  refine circuitOk_bind (select_ok (hcom.mono hm03) (hv.2.mono hm03) (hw2.mono hm13)) fun m4 l3 hm34 hl3 => ?_
  have hm04 := Nat.le_trans hm03 hm34; have hm14 := Nat.le_trans hm13 hm34
  refine circuitOk_bind (mul_ok (hcc.mono hm04) (hw3.mono hm14)) fun m5 l4 hm45 hl4 => ?_
  have hm05 := Nat.le_trans hm04 hm45; have hm15 := Nat.le_trans hm14 hm45
  have hm25 := Nat.le_trans hm23 (Nat.le_trans hm34 hm45); have hm35 := Nat.le_trans hm34 hm45
  have hvec : VecOk mode m5 #v[_, l1, l2, l3, l4] := fun i hi => by
    match i with
    | 0 => exact hlane0.mono hm15
    | 1 => exact hl1.mono hm25
    | 2 => exact hl2.mono hm35
    | 3 => exact hl3.mono hm45
    | 4 => exact hl4
  refine circuitOk_bind (poseidonPermCompactGadget_ok params hvec) fun m6 out hm56 hout => ?_
  have hm06 := Nat.le_trans hm05 hm56; have hm16 := Nat.le_trans hm15 hm56
  have hh := hout 1 (by omega)
  refine circuitOk_seq (condAssertEq_ok _ ((hacu.mono hm06).add (haoc.mono hm06)) hh (hv.2.mono hm06))
    fun m7 hm67 => ?_
  have hm17 := Nat.le_trans hm16 hm67
  exact circuitOk_pure ⟨⟨hw0.mono hm17, hw1.mono hm17⟩, ⟨hw2.mono hm17, hw3.mono hm17⟩,
    hh.mono hm67, hw0.mono hm17, ⟨hw1.mono hm17, hw2.mono hm17⟩⟩

private theorem condOp2Poseidon_ok {mode : RelocMode} {n : Nat}
    (params : PoseidonParams F 5) {opCons : Lin F} {v1 v2 : Ptr (Lin F)}
    (hc : WireOk mode n opCons) (hv1 : PtrOk mode n v1) (hv2 : PtrOk mode n v2) :
    CircuitOk (H := H) mode n (condOp2Poseidon params opCons v1 v2) (WireOk mode) := by
  unfold condOp2Poseidon
  apply circuitOk_scope
  have hlane0 : WireOk mode n (.const ((DomainTag.lurkCommTag : Nat) : F) +
      .scale ((DomainTag.merkleArity4 : Nat) : F) opCons -
      .scale ((DomainTag.lurkCommTag : Nat) : F) opCons) :=
    ((WireOk.const mode n _).add (hc.scale _)).sub (hc.scale _)
  refine circuitOk_bind (select_ok hc hv1.1 hv1.2) fun m1 l1 hm01 hl1 => ?_
  refine circuitOk_bind (select_ok (hc.mono hm01) (hv1.2.mono hm01) (hv2.1.mono hm01)) fun m2 l2 hm12 hl2 => ?_
  have hm02 := Nat.le_trans hm01 hm12
  refine circuitOk_bind (select_ok (hc.mono hm02) (hv2.1.mono hm02) (hv2.2.mono hm02)) fun m3 l3 hm23 hl3 => ?_
  have hm03 := Nat.le_trans hm02 hm23
  refine circuitOk_bind (mul_ok (hc.mono hm03) (hv2.2.mono hm03)) fun m4 l4 hm34 hl4 => ?_
  have hm04 := Nat.le_trans hm03 hm34
  have hm14 := Nat.le_trans hm12 (Nat.le_trans hm23 hm34)
  have hm24 := Nat.le_trans hm23 hm34
  have hvec : VecOk mode m4 #v[_, l1, l2, l3, l4] := fun i hi => by
    match i with
    | 0 => exact hlane0.mono hm04
    | 1 => exact hl1.mono hm14
    | 2 => exact hl2.mono hm24
    | 3 => exact hl3.mono hm34
    | 4 => exact hl4
  refine circuitOk_bind (poseidonPermCompactGadget_ok params hvec) fun m5 out _ hout => ?_
  exact circuitOk_pure (hout 1 (by omega))

private def u64ArithPoolGenVal {F : Type} [PrimeField F]
    (aV bV aAddV aSubV sAV sBV aMulV aDivV bDV : F) : Vector F 3 :=
  let aN := PrimeField.toNat aV
  let bN := PrimeField.toNat bV
  if aAddV = 1 then
    #v[(((aN + bN) % 2 ^ 64 : Nat) : F), 0, (((aN + bN) / 2 ^ 64 : Nat) : F)]
  else if aSubV = 1 then
    let sA := PrimeField.toNat sAV
    let sB := PrimeField.toNat sBV
    let d := sA + 2 ^ 64 - sB
    #v[((d % 2 ^ 64 : Nat) : F), 0, ((d / 2 ^ 64 : Nat) : F)]
  else if aMulV = 1 then
    let p := aN * bN
    #v[((p % 2 ^ 64 : Nat) : F), ((p / 2 ^ 64 : Nat) : F), 0]
  else if aDivV = 1 then
    let bD := PrimeField.toNat bDV
    if bD = 0 then #v[0, 0, 0]
    else #v[((aN / bD : Nat) : F), ((aN % bD : Nat) : F), 0]
  else
    #v[0, 0, 0]

private theorem u64ArithPool_ok {mode : RelocMode} {n : Nat}
    {aAdd aSub aMul aDiv a b subA subB : Lin F}
    (haAdd : WireOk mode n aAdd) (haSub : WireOk mode n aSub)
    (haMul : WireOk mode n aMul) (haDiv : WireOk mode n aDiv)
    (ha : WireOk mode n a) (hb : WireOk mode n b)
    (hsubA : WireOk mode n subA) (hsubB : WireOk mode n subB) :
    CircuitOk (H := H) mode n (u64ArithPool aAdd aSub aMul aDiv a b subA subB)
      (fun m out => WireOk mode m out.1 ∧ WireOk mode m out.2.1 ∧ WireOk mode m out.2.2) := by
  unfold u64ArithPool
  apply circuitOk_scope
  apply circuitOk_guard_seq
  have hAny : WireOk mode n (aAdd + aSub + aMul + aDiv) := ((haAdd.add haSub).add haMul).add haDiv
  refine circuitOk_bind (mul_ok hAny ha) fun m1 aSafe hm01 haSafe => ?_
  refine circuitOk_bind (mul_ok (hAny.mono hm01) (hb.mono hm01)) fun m2 bSafe0 hm12 hbSafe0 => ?_
  have hm02 := Nat.le_trans hm01 hm12
  refine circuitOk_bind (mul_ok (haSub.mono hm02) (hsubA.mono hm02)) fun m3 subASafe hm23 hsubASafe => ?_
  have hm03 := Nat.le_trans hm02 hm23
  refine circuitOk_bind (mul_ok (haSub.mono hm03) (hsubB.mono hm03)) fun m4 subBSafe hm34 hsubBSafe => ?_
  have hm04 := Nat.le_trans hm03 hm34
  refine circuitOk_bind (select_ok (haDiv.mono hm04) (hb.mono hm04) (WireOk.one mode m4))
    fun m5 bDivSafe hm45 hbDivSafe => ?_
  have hm05 := Nat.le_trans hm04 hm45
  have hm15 := Nat.le_trans hm12 (Nat.le_trans hm23 (Nat.le_trans hm34 hm45))
  have hm25 := Nat.le_trans hm23 (Nat.le_trans hm34 hm45)
  have hm35 := Nat.le_trans hm34 hm45
  refine circuitOk_bind (circuitOk_allocN mode m5 3 _ (genOk_of_eval _ fun _ e₁ e₂ hev => by
    show u64ArithPoolGenVal (aSafe.eval e₁) (bSafe0.eval e₁) (aAdd.eval e₁) (aSub.eval e₁)
        (subASafe.eval e₁) (subBSafe.eval e₁) (aMul.eval e₁) (aDiv.eval e₁) (bDivSafe.eval e₁) =
      u64ArithPoolGenVal (aSafe.eval e₂) (bSafe0.eval e₂) (aAdd.eval e₂) (aSub.eval e₂)
        (subASafe.eval e₂) (subBSafe.eval e₂) (aMul.eval e₂) (aDiv.eval e₂) (bDivSafe.eval e₂)
    rw [hev aSafe (haSafe.mono hm15), hev bSafe0 (hbSafe0.mono hm25),
        hev aAdd (haAdd.mono hm05), hev aSub (haSub.mono hm05),
        hev subASafe (hsubASafe.mono hm35), hev subBSafe (hsubBSafe.mono hm45),
        hev aMul (haMul.mono hm05), hev aDiv (haDiv.mono hm05), hev bDivSafe hbDivSafe]))
    fun m6 w hm56 hw => ?_
  have hlo := hw 0 (by omega); have hhi := hw 1 (by omega); have htop := hw 2 (by omega)
  refine circuitOk_bind (toBits_ok 64 hlo) fun m7 _ hm67 _ => ?_
  refine circuitOk_bind (toBits_ok 64 (hhi.mono hm67)) fun m8 _ hm78 _ => ?_
  have hm68 := Nat.le_trans hm67 hm78
  have hm58 := Nat.le_trans hm56 hm68
  have hm08 := Nat.le_trans hm05 hm58
  refine circuitOk_bind (mul_ok (haDiv.mono hm08)
    (((hbDivSafe.mono hm58).sub (WireOk.one mode m8)).sub (hhi.mono hm68)))
    fun m9 diffDiv hm89 hdiffDiv => ?_
  refine circuitOk_bind (toBits_ok 64 hdiffDiv) fun m10 _ hm910 _ => ?_
  have hm610 := Nat.le_trans hm68 (Nat.le_trans hm89 hm910)
  have hm010 := Nat.le_trans hm08 (Nat.le_trans hm89 hm910)
  have hm110 := Nat.le_trans hm15 (Nat.le_trans hm56 hm610)
  have hm210 := Nat.le_trans hm25 (Nat.le_trans hm56 hm610)
  have hm310 := Nat.le_trans hm35 (Nat.le_trans hm56 hm610)
  have hm410 := Nat.le_trans hm45 (Nat.le_trans hm56 hm610)
  have hm510 := Nat.le_trans hm56 hm610
  refine circuitOk_seq (assertBool_ok _ (htop.mono hm610)) fun m11 hm1011 => ?_
  have hm011 := Nat.le_trans hm010 hm1011; have hm611 := Nat.le_trans hm610 hm1011
  have hm111 := Nat.le_trans hm110 hm1011; have hm211 := Nat.le_trans hm210 hm1011
  refine circuitOk_seq (condAssertEq_ok _ (haAdd.mono hm011)
    ((hlo.mono hm611).add ((htop.mono hm611).scale _))
    ((haSafe.mono hm111).add (hbSafe0.mono hm211))) fun m12 hm1112 => ?_
  have hm012 := Nat.le_trans hm011 hm1112; have hm612 := Nat.le_trans hm611 hm1112
  have hm312 := Nat.le_trans hm310 (Nat.le_trans hm1011 hm1112)
  have hm412 := Nat.le_trans hm410 (Nat.le_trans hm1011 hm1112)
  refine circuitOk_seq (condAssertEq_ok _ (haSub.mono hm012)
    ((hlo.mono hm612).add ((htop.mono hm612).scale _))
    (((hsubASafe.mono hm312).add (WireOk.const mode m12 _)).sub (hsubBSafe.mono hm412)))
    fun m13 hm1213 => ?_
  have hm113 := Nat.le_trans hm111 (Nat.le_trans hm1112 hm1213)
  have hm213 := Nat.le_trans hm211 (Nat.le_trans hm1112 hm1213)
  refine circuitOk_bind (mul_ok (haSafe.mono hm113) (hbSafe0.mono hm213)) fun m14 prod hm1314 hprod => ?_
  have hm014 := Nat.le_trans hm012 (Nat.le_trans hm1213 hm1314)
  have hm614 := Nat.le_trans hm612 (Nat.le_trans hm1213 hm1314)
  have hm514 := Nat.le_trans hm510 (Nat.le_trans hm1011 (Nat.le_trans hm1112 (Nat.le_trans hm1213 hm1314)))
  refine circuitOk_seq (condAssertEq_ok _ (haMul.mono hm014)
    ((hlo.mono hm614).add ((hhi.mono hm614).scale _)) hprod) fun m15 hm1415 => ?_
  have hm615 := Nat.le_trans hm614 hm1415
  have hm515 := Nat.le_trans hm514 hm1415
  refine circuitOk_bind (mul_ok (hlo.mono hm615) (hbDivSafe.mono hm515)) fun m16 qb hm1516 hqb => ?_
  have hm016 := Nat.le_trans hm014 (Nat.le_trans hm1415 hm1516)
  have hm616 := Nat.le_trans hm615 hm1516
  have hm116 := Nat.le_trans hm113 (Nat.le_trans hm1314 (Nat.le_trans hm1415 hm1516))
  refine circuitOk_seq (condAssertEq_ok _ (haDiv.mono hm016)
    (hqb.add (hhi.mono hm616)) (haSafe.mono hm116)) fun m17 hm1617 => ?_
  have hm617 := Nat.le_trans hm616 hm1617
  exact circuitOk_pure ⟨hlo.mono hm617, hhi.mono hm617, htop.mono hm617⟩

private theorem condAssertValTag_ok {mode : RelocMode} {n : Nat} {active tag : Lin F}
    (hact : WireOk mode n active) (htag : WireOk mode n tag) :
    OpsOk (H := H) mode n ((condAssertValTag active tag).ops n) := by
  have h : CircuitOk (H := H) mode n (condAssertValTag active tag) (fun _ _ => True) := by
    unfold condAssertValTag
    apply circuitOk_scope
    apply circuitOk_guard_seq
    refine circuitOk_bind (mul_ok hact htag) fun m1 gated _ hgated => ?_
    refine circuitOk_bind (toBits_ok 3 hgated) fun _ _ _ _ => ?_
    exact circuitOk_pure trivial
  exact h.1

private theorem condAssertNilCanon_ok {mode : RelocMode} {n : Nat} {active : Lin F} {p : Ptr (Lin F)}
    (hact : WireOk mode n active) (hp : PtrOk mode n p) :
    OpsOk (H := H) mode n ((condAssertNilCanon active p).ops n) := by
  have h : CircuitOk (H := H) mode n (condAssertNilCanon active p) (fun _ _ => True) := by
    unfold condAssertNilCanon
    apply circuitOk_scope
    refine circuitOk_bind (isZero_ok hp.1) fun m1 isNil hm01 hisNil => ?_
    refine circuitOk_bind (boolAnd_ok (hact.mono hm01) hisNil) fun m2 actNil hm12 hactNil => ?_
    exact ⟨condAssertEq_ok _ hactNil (hp.2.mono (Nat.le_trans hm01 hm12)) (WireOk.zero mode m2), trivial⟩
  exact h.1

private theorem condU64HashGate_ok {mode : RelocMode} {n : Nat} {active : Lin F}
    (u64Tag : F) {p : Ptr (Lin F)}
    (hact : WireOk mode n active) (hp : PtrOk mode n p) :
    CircuitOk (H := H) mode n (condU64HashGate active u64Tag p) (WireOk mode) := by
  unfold condU64HashGate
  apply circuitOk_scope
  refine circuitOk_bind (isEqual_ok hp.1 (WireOk.const mode n _)) fun m1 isU64 hm01 hisU64 => ?_
  refine circuitOk_bind (boolAnd_ok (hact.mono hm01) hisU64) fun m2 actU64 hm12 hactU64 => ?_
  exact mul_ok hactU64 (hp.2.mono (Nat.le_trans hm01 hm12))

end Primitives

/-! ### Pointer / `StepOut` Selector Gadgets -/

private theorem selectPtr_ok {mode : RelocMode} {n : Nat} {c : Lin VestaFp} {a b : Ptr (Lin VestaFp)}
    (hc : WireOk mode n c) (ha : PtrOk mode n a) (hb : PtrOk mode n b) :
    CircuitOk (H := H) mode n (Lurk.VM.selectPtr c a b) (PtrOk mode) := by
  unfold Lurk.VM.selectPtr
  apply circuitOk_scope
  refine circuitOk_bind (select_ok hc ha.1 hb.1) fun m1 t hm01 ht => ?_
  refine circuitOk_bind (select_ok (hc.mono hm01) (ha.2.mono hm01) (hb.2.mono hm01)) fun m2 h hm12 hh => ?_
  exact circuitOk_pure ⟨ht.mono hm12, hh⟩

private theorem caseSelectPtr_ok {mode : RelocMode} {n : Nat}
    {cases : List (Lin VestaFp × Ptr (Lin VestaFp))}
    (hcases : ∀ p ∈ cases, WireOk mode n p.1 ∧ PtrOk mode n p.2) :
    CircuitOk (H := H) mode n (caseSelectPtr cases) (PtrOk mode) := by
  unfold caseSelectPtr
  apply circuitOk_scope
  refine circuitOk_bind (caseSelect_ok (cases := cases.map fun (c, p) => (c, p.tag)) fun q hq => by
    rw [List.mem_map] at hq; obtain ⟨⟨c, p⟩, hcp, rfl⟩ := hq
    exact ⟨(hcases _ hcp).1, (hcases _ hcp).2.1⟩) fun m1 t hm01 ht => ?_
  refine circuitOk_bind (caseSelect_ok (cases := cases.map fun (c, p) => (c, p.hash)) fun q hq => by
    rw [List.mem_map] at hq; obtain ⟨⟨c, p⟩, hcp, rfl⟩ := hq
    exact ⟨(hcases _ hcp).1.mono hm01, (hcases _ hcp).2.2.mono hm01⟩) fun m2 h hm12 hh => ?_
  exact circuitOk_pure ⟨ht.mono hm12, hh⟩

private theorem caseSelectOneHotPtr_ok {mode : RelocMode} {n : Nat}
    {cases : List (Lin VestaFp × Ptr (Lin VestaFp))}
    (hcases : ∀ p ∈ cases, WireOk mode n p.1 ∧ PtrOk mode n p.2) :
    CircuitOk (H := H) mode n (caseSelectOneHotPtr cases) (PtrOk mode) := by
  unfold caseSelectOneHotPtr
  apply circuitOk_scope
  refine circuitOk_bind (caseSelectOneHot_ok (cases := cases.map fun (c, p) => (c, p.tag)) fun q hq => by
    rw [List.mem_map] at hq; obtain ⟨⟨c, p⟩, hcp, rfl⟩ := hq
    exact ⟨(hcases _ hcp).1, (hcases _ hcp).2.1⟩) fun m1 t hm01 ht => ?_
  refine circuitOk_bind (caseSelectOneHot_ok (cases := cases.map fun (c, p) => (c, p.hash)) fun q hq => by
    rw [List.mem_map] at hq; obtain ⟨⟨c, p⟩, hcp, rfl⟩ := hq
    exact ⟨(hcases _ hcp).1.mono hm01, (hcases _ hcp).2.2.mono hm01⟩) fun m2 h hm12 hh => ?_
  exact circuitOk_pure ⟨ht.mono hm12, hh⟩

private theorem caseSelectOneHotStepOut_ok {mode : RelocMode} {n : Nat}
    {cases : List (Lin VestaFp × StepOut (Lin VestaFp))}
    (hcases : ∀ p ∈ cases, WireOk mode n p.1 ∧ StepOutOk mode n p.2) :
    CircuitOk (H := H) mode n (caseSelectOneHotStepOut cases) (StepOutOk mode) := by
  unfold caseSelectOneHotStepOut
  apply circuitOk_scope
  refine circuitOk_bind (caseSelectOneHotPtr_ok (cases := cases.map fun (c, o) => (c, o.ctrl)) fun q hq => by
    rw [List.mem_map] at hq; obtain ⟨⟨c, o⟩, hco, rfl⟩ := hq
    exact ⟨(hcases _ hco).1, (hcases _ hco).2.1⟩) fun m1 ctrl hm01 hctrl => ?_
  refine circuitOk_bind (caseSelectOneHotPtr_ok (cases := cases.map fun (c, o) => (c, o.env)) fun q hq => by
    rw [List.mem_map] at hq; obtain ⟨⟨c, o⟩, hco, rfl⟩ := hq
    exact ⟨(hcases _ hco).1.mono hm01, (hcases _ hco).2.2.1.mono hm01⟩) fun m2 env hm12 henv => ?_
  have hm02 := Nat.le_trans hm01 hm12
  refine circuitOk_bind (caseSelectOneHotPtr_ok (cases := cases.map fun (c, o) => (c, o.cont)) fun q hq => by
    rw [List.mem_map] at hq; obtain ⟨⟨c, o⟩, hco, rfl⟩ := hq
    exact ⟨(hcases _ hco).1.mono hm02, (hcases _ hco).2.2.2.1.mono hm02⟩) fun m3 cont hm23 hcont => ?_
  have hm03 := Nat.le_trans hm02 hm23
  refine circuitOk_bind (caseSelectOneHot_ok (cases := cases.map fun (c, o) => (c, o.isErr)) fun q hq => by
    rw [List.mem_map] at hq; obtain ⟨⟨c, o⟩, hco, rfl⟩ := hq
    exact ⟨(hcases _ hco).1.mono hm03, (hcases _ hco).2.2.2.2.mono hm03⟩) fun m4 isErr hm34 hisErr => ?_
  exact circuitOk_pure ⟨hctrl.mono (Nat.le_trans hm12 (Nat.le_trans hm23 hm34)),
    henv.mono (Nat.le_trans hm23 hm34), hcont.mono hm34, hisErr⟩

private theorem boolPtrLin_ok {mode : RelocMode} {n : Nat} {b : Lin VestaFp}
    (hb : WireOk mode n b) : PtrOk mode n (boolPtrLin b) :=
  ⟨hb.scale _, hb.scale _⟩

/-! ### CEK Step Sub-Gadgets (`stepOp1`, `stepOp2`, `stepValCont`, `stepVarLookup`, `stepCompoundExpr`) -/

private theorem stepOp1_ok {mode : RelocMode} {n : Nat} (proj : H → Store)
    {active : Lin VestaFp} {opPtr v : Ptr (Lin VestaFp)}
    (hact : WireOk mode n active) (hop : PtrOk mode n opPtr) (hv : PtrOk mode n v) :
    CircuitOk mode n (stepOp1 proj active opPtr v)
      (fun m out => PtrOk mode m out.1.1 ∧ WireOk mode m out.1.2 ∧ WireOk mode m out.2) := by
  unfold stepOp1
  apply circuitOk_scope
  refine circuitOk_bind (isEqual_ok hop.1 (WireOk.const mode n _)) fun m1 isOpTag hm1 hisOpTag => ?_
  refine circuitOk_bind (boolAnd_ok (hact.mono hm1) hisOpTag) fun m2 opValid hm2 hopValid => ?_
  have h02 := Nat.le_trans hm1 hm2
  refine circuitOk_bind (isEqual_ok (hop.2.mono h02) (WireOk.const mode m2 _)) fun m3 opCar hm3 hopCar => ?_
  have h03 := Nat.le_trans h02 hm3
  refine circuitOk_bind (isEqual_ok (hop.2.mono h03) (WireOk.const mode m3 _)) fun m4 opCdr hm4 hopCdr => ?_
  have h04 := Nat.le_trans h03 hm4
  refine circuitOk_bind (isEqual_ok (hop.2.mono h04) (WireOk.const mode m4 _)) fun m5 opAtom hm5 hopAtom => ?_
  have h05 := Nat.le_trans h04 hm5
  refine circuitOk_bind (isEqual_ok (hop.2.mono h05) (WireOk.const mode m5 _)) fun m6 opCommit hm6 hopCommit => ?_
  have h06 := Nat.le_trans h05 hm6
  refine circuitOk_bind (isEqual_ok (hop.2.mono h06) (WireOk.const mode m6 _)) fun m7 opOpen hm7 hopOpen => ?_
  have h07 := Nat.le_trans h06 hm7
  refine circuitOk_bind (isEqual_ok (hop.2.mono h07) (WireOk.const mode m7 _)) fun m8 opSecret hm8 hopSecret => ?_
  have h08 := Nat.le_trans h07 hm8
  refine circuitOk_bind (isEqual_ok (hop.2.mono h08) (WireOk.const mode m8 _)) fun m9 opNum hm9 hopNum => ?_
  have h09 := Nat.le_trans h08 hm9
  refine circuitOk_bind (isEqual_ok (hop.2.mono h09) (WireOk.const mode m9 _)) fun m10 opU64 hm10 hopU64 => ?_
  have h010 := Nat.le_trans h09 hm10
  refine circuitOk_bind (isEqual_ok (hop.2.mono h010) (WireOk.const mode m10 _)) fun m11 opComm hm11 hopComm => ?_
  have h011 := Nat.le_trans h010 hm11
  refine circuitOk_bind (isEqual_ok (hv.1.mono h011) (WireOk.const mode m11 _)) fun m12 vIsNil hm12 hvIsNil => ?_
  have h012 := Nat.le_trans h011 hm12
  refine circuitOk_bind (isEqual_ok (hv.1.mono h012) (WireOk.const mode m12 _)) fun m13 vIsCons hm13 hvIsCons => ?_
  have h013 := Nat.le_trans h012 hm13
  refine circuitOk_bind (isEqual_ok (hv.1.mono h013) (WireOk.const mode m13 _)) fun m14 vIsNum hm14 hvIsNum => ?_
  have h014 := Nat.le_trans h013 hm14
  refine circuitOk_bind (isEqual_ok (hv.1.mono h014) (WireOk.const mode m14 _)) fun m15 vIsU64 hm15 hvIsU64 => ?_
  have h015 := Nat.le_trans h014 hm15
  refine circuitOk_bind (isEqual_ok (hv.1.mono h015) (WireOk.const mode m15 _)) fun m16 vIsComm hm16 hvIsComm => ?_
  have h016 := Nat.le_trans h015 hm16
  have hopCar16 := hopCar.mono (by omega : m3 ≤ m16)
  have hopCdr16 := hopCdr.mono (by omega : m4 ≤ m16)
  have hopOpen16 := hopOpen.mono (by omega : m7 ≤ m16)
  have hopSecret16 := hopSecret.mono (by omega : m8 ≤ m16)
  have hvIsCons16 := hvIsCons.mono (by omega : m13 ≤ m16)
  have hvIsNum16 := hvIsNum.mono (by omega : m14 ≤ m16)
  refine circuitOk_bind (boolAnd_ok (hopCar16.add hopCdr16) hvIsCons16) fun m17 carOrCdrCons hm17 hcarOrCdrCons => ?_
  refine circuitOk_bind (boolAnd_ok (hopValid.mono (by omega : m2 ≤ m17)) hcarOrCdrCons)
    fun m18 activeConsUnpack hm18 hactCons => ?_
  refine circuitOk_bind (boolAnd_ok ((hopOpen16.add hopSecret16).mono (by omega : m16 ≤ m18))
    ((hvIsComm.add hvIsNum16).mono (by omega : m16 ≤ m18))) fun m19 openOrSecValid hm19 hopenSecV => ?_
  refine circuitOk_bind (boolAnd_ok (hopValid.mono (by omega : m2 ≤ m19)) hopenSecV)
    fun m20 activeOpenComm hm20 hactOpen => ?_
  have h020 : n ≤ m20 := by omega
  refine circuitOk_bind (condOp1Poseidon_ok proj Lang.poseidonT5Params
    ((hopCar16.add hopCdr16).mono (by omega : m16 ≤ m20))
    (hopCommit.mono (by omega : m6 ≤ m20)) (hactCons.mono (by omega : m18 ≤ m20)) hactOpen
    (hv.mono h020)) fun m21 pOut hm21 hpOut => ?_
  rcases pOut with ⟨carPtr, cdrPtr, commitH, commSec, commPayload⟩
  rcases hpOut with ⟨hcarPtr, hcdrPtr, hcommitH, hcommSec, hcommPayload⟩
  refine circuitOk_bind (selectPtr_ok (hvIsCons16.mono (by omega : m16 ≤ m21)) hcarPtr
    (PtrOk.const mode m21 nilPtr)) fun m22 carRes hm22 hcarRes => ?_
  refine circuitOk_bind (selectPtr_ok (hvIsCons16.mono (by omega : m16 ≤ m22))
    (hcdrPtr.mono hm22) (PtrOk.const mode m22 nilPtr)) fun m23 cdrRes hm23 hcdrRes => ?_
  refine circuitOk_bind (boolAnd_ok (hopU64.mono (by omega : m10 ≤ m23))
    (hvIsNum16.mono (by omega : m16 ≤ m23))) fun m24 u64Num hm24 hu64Num => ?_
  refine circuitOk_bind (boolAnd_ok (hopValid.mono (by omega : m2 ≤ m24)) hu64Num)
    fun m25 activeTrunc hm25 hactTrunc => ?_
  refine circuitOk_bind (u64Truncate_ok 255 hactTrunc (hv.2.mono (by omega : n ≤ m25)))
    fun m26 truncHash hm26 htruncHash => ?_
  refine circuitOk_bind (select_ok (hvIsNum16.mono (by omega : m16 ≤ m26)) htruncHash
    (hv.2.mono (by omega : n ≤ m26))) fun m27 u64Hash hm27 hu64Hash => ?_
  have hokList : ∀ p ∈ [
      (opCar, vIsNil + vIsCons), (opCdr, vIsNil + vIsCons), (opAtom, 1), (opCommit, 1),
      (opOpen, vIsComm + vIsNum), (opSecret, vIsComm + vIsNum),
      (opNum, vIsNum + vIsU64 + vIsComm), (opU64, vIsNum + vIsU64), (opComm, vIsComm + vIsNum)],
      WireOk mode m27 p.1 ∧ WireOk mode m27 p.2 := by
    intro p hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact ⟨hopCar.mono (by omega), (hvIsNil.mono (by omega)).add (hvIsCons.mono (by omega))⟩
    · exact ⟨hopCdr.mono (by omega), (hvIsNil.mono (by omega)).add (hvIsCons.mono (by omega))⟩
    · exact ⟨hopAtom.mono (by omega), WireOk.one mode m27⟩
    · exact ⟨hopCommit.mono (by omega), WireOk.one mode m27⟩
    · exact ⟨hopOpen.mono (by omega), (hvIsComm.mono (by omega)).add (hvIsNum.mono (by omega))⟩
    · exact ⟨hopSecret.mono (by omega), (hvIsComm.mono (by omega)).add (hvIsNum.mono (by omega))⟩
    · exact ⟨hopNum.mono (by omega), ((hvIsNum.mono (by omega)).add (hvIsU64.mono (by omega))).add (hvIsComm.mono (by omega))⟩
    · exact ⟨hopU64.mono (by omega), (hvIsNum.mono (by omega)).add (hvIsU64.mono (by omega))⟩
    · exact ⟨hopComm.mono (by omega), (hvIsComm.mono (by omega)).add (hvIsNum.mono (by omega))⟩
  refine circuitOk_bind (caseSelect_ok hokList) fun m28 okPerOp hm28 hokPerOp => ?_
  refine circuitOk_bind (boolAnd_ok (hisOpTag.mono (by omega : m1 ≤ m28)) hokPerOp)
    fun m29 isOk hm29 hisOk => ?_
  have hresList : ∀ p ∈ [
      (opCar, carRes), (opCdr, cdrRes), (opAtom, boolPtrLin (1 - vIsCons)),
      (opCommit, ⟨.const Tag.comm, commitH⟩), (opOpen, commPayload),
      (opSecret, ⟨.const Tag.num, commSec⟩), (opNum, ⟨.const Tag.num, v.hash⟩),
      (opU64, ⟨.const Tag.u64, u64Hash⟩), (opComm, ⟨.const Tag.comm, v.hash⟩)],
      WireOk mode m29 p.1 ∧ PtrOk mode m29 p.2 := by
    intro p hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact ⟨hopCar.mono (by omega), hcarRes.mono (by omega)⟩
    · exact ⟨hopCdr.mono (by omega), hcdrRes.mono (by omega)⟩
    · exact ⟨hopAtom.mono (by omega), boolPtrLin_ok ((WireOk.one mode m29).sub (hvIsCons.mono (by omega)))⟩
    · exact ⟨hopCommit.mono (by omega), ⟨WireOk.const mode m29 _, hcommitH.mono (by omega)⟩⟩
    · exact ⟨hopOpen.mono (by omega), hcommPayload.mono (by omega)⟩
    · exact ⟨hopSecret.mono (by omega), ⟨WireOk.const mode m29 _, hcommSec.mono (by omega)⟩⟩
    · exact ⟨hopNum.mono (by omega), ⟨WireOk.const mode m29 _, hv.2.mono (by omega)⟩⟩
    · exact ⟨hopU64.mono (by omega), ⟨WireOk.const mode m29 _, hu64Hash.mono (by omega)⟩⟩
    · exact ⟨hopComm.mono (by omega), ⟨WireOk.const mode m29 _, hv.2.mono (by omega)⟩⟩
  refine circuitOk_bind (caseSelectPtr_ok hresList) fun m30 resVal hm30 hresVal => ?_
  refine circuitOk_bind (selectPtr_ok (hopSecret.mono (by omega : m8 ≤ m30))
    (hcommPayload.mono (by omega : m21 ≤ m30)) hresVal) fun m31 op1AdvPtr hm31 hop1AdvPtr => ?_
  have hactAdv31 : WireOk mode m31 (activeConsUnpack + activeOpenComm) :=
    (hactCons.mono (by omega : m18 ≤ m31)).add (hactOpen.mono (by omega : m20 ≤ m31))
  refine circuitOk_seq (condAssertValTag_ok hactAdv31 hop1AdvPtr.1) fun m32 hm32 => ?_
  refine circuitOk_seq (condAssertNilCanon_ok (hactAdv31.mono hm32) (hop1AdvPtr.mono hm32))
    fun m33 hm33 => ?_
  refine circuitOk_bind (boolAnd_ok (hactOpen.mono (by omega : m20 ≤ m33))
    (hopSecret.mono (by omega : m8 ≤ m33))) fun m34 activeSecret hm34 hactSec => ?_
  refine circuitOk_bind (condU64HashGate_ok Tag.u64 hactSec
    (hcommPayload.mono (by omega : m21 ≤ m34))) fun m35 secU64Hash hm35 hsecU64 => ?_
  exact circuitOk_pure ⟨hresVal.mono (by omega : m30 ≤ m35),
    (WireOk.one mode m35).sub (hisOk.mono (by omega : m29 ≤ m35)), hsecU64⟩

private theorem stepOp2_ok {mode : RelocMode} {n : Nat}
    {active : Lin VestaFp} {opPtr v1 v2 : Ptr (Lin VestaFp)}
    (hact : WireOk mode n active) (hop : PtrOk mode n opPtr)
    (hv1 : PtrOk mode n v1) (hv2 : PtrOk mode n v2) :
    CircuitOk (H := H) mode n (stepOp2 active opPtr v1 v2)
      (fun m out => PtrOk mode m out.1 ∧ WireOk mode m out.2) := by
  unfold stepOp2
  apply circuitOk_scope
  refine circuitOk_bind (isEqual_ok hop.1 (WireOk.const mode n _)) fun m1 isOpTag hm1 hisOpTag => ?_
  refine circuitOk_bind (boolAnd_ok (hact.mono hm1) hisOpTag) fun m2 opValid hm2 hopValid => ?_
  refine circuitOk_bind (isEqual_ok (hop.2.mono (by omega)) (WireOk.const mode m2 _)) fun m3 opCons hm3 hopCons => ?_
  refine circuitOk_bind (isEqual_ok (hop.2.mono (by omega)) (WireOk.const mode m3 _)) fun m4 opHide hm4 hopHide => ?_
  refine circuitOk_bind (isEqual_ok (hop.2.mono (by omega)) (WireOk.const mode m4 _)) fun m5 opEq hm5 hopEq => ?_
  refine circuitOk_bind (isEqual_ok (hop.2.mono (by omega)) (WireOk.const mode m5 _)) fun m6 opNumEq hm6 hopNumEq => ?_
  refine circuitOk_bind (isEqual_ok (hop.2.mono (by omega)) (WireOk.const mode m6 _)) fun m7 opAdd hm7 hopAdd => ?_
  refine circuitOk_bind (isEqual_ok (hop.2.mono (by omega)) (WireOk.const mode m7 _)) fun m8 opSub hm8 hopSub => ?_
  refine circuitOk_bind (isEqual_ok (hop.2.mono (by omega)) (WireOk.const mode m8 _)) fun m9 opMul hm9 hopMul => ?_
  refine circuitOk_bind (isEqual_ok (hop.2.mono (by omega)) (WireOk.const mode m9 _)) fun m10 opDiv hm10 hopDiv => ?_
  refine circuitOk_bind (isEqual_ok (hop.2.mono (by omega)) (WireOk.const mode m10 _)) fun m11 opMod hm11 hopMod => ?_
  refine circuitOk_bind (isEqual_ok (hop.2.mono (by omega)) (WireOk.const mode m11 _)) fun m12 opLt hm12 hopLt => ?_
  refine circuitOk_bind (isEqual_ok (hop.2.mono (by omega)) (WireOk.const mode m12 _)) fun m13 opLe hm13 hopLe => ?_
  refine circuitOk_bind (isEqual_ok (hop.2.mono (by omega)) (WireOk.const mode m13 _)) fun m14 opGt hm14 hopGt => ?_
  refine circuitOk_bind (isEqual_ok (hop.2.mono (by omega)) (WireOk.const mode m14 _)) fun m15 opGe hm15 hopGe => ?_
  refine circuitOk_bind (isEqual_ok (hv1.1.mono (by omega)) (WireOk.const mode m15 _)) fun m16 v1IsNum hm16 hv1Num => ?_
  refine circuitOk_bind (isEqual_ok (hv2.1.mono (by omega)) (WireOk.const mode m16 _)) fun m17 v2IsNum hm17 hv2Num => ?_
  refine circuitOk_bind (isEqual_ok (hv1.1.mono (by omega)) (WireOk.const mode m17 _)) fun m18 v1IsU64 hm18 hv1U64 => ?_
  refine circuitOk_bind (isEqual_ok (hv2.1.mono (by omega)) (WireOk.const mode m18 _)) fun m19 v2IsU64 hm19 hv2U64 => ?_
  refine circuitOk_bind (boolAnd_ok (hv1Num.mono (by omega)) (hv2Num.mono (by omega))) fun m20 bothNum hm20 hbothNum => ?_
  refine circuitOk_bind (boolAnd_ok (hv1U64.mono (by omega)) (hv2U64.mono (by omega))) fun m21 bothU64 hm21 hbothU64 => ?_
  refine circuitOk_bind (isEqual_ok (hv1.1.mono (by omega)) (hv2.1.mono (by omega))) fun m22 tagsEq hm22 htagsEq => ?_
  refine circuitOk_bind (isEqual_ok (hv1.2.mono (by omega)) (hv2.2.mono (by omega))) fun m23 hashesEq hm23 hhashesEq => ?_
  refine circuitOk_bind (boolAnd_ok (htagsEq.mono hm23) hhashesEq) fun m24 ptrsEq hm24 hptrsEq => ?_
  refine circuitOk_bind (isZero_ok (hv2.2.mono (by omega))) fun m25 v2HashIsZero hm25 hv2Z => ?_
  refine circuitOk_bind (select_ok (hbothNum.mono (by omega)) (WireOk.const mode m25 _) (WireOk.const mode m25 _))
    fun m26 numOrU64Tag hm26 hnumU64Tag => ?_
  refine circuitOk_bind (condOp2Poseidon_ok Lang.poseidonT5Params (hopCons.mono (by omega))
    (hv1.mono (by omega)) (hv2.mono (by omega))) fun m27 consOrHideH hm27 hchH => ?_
  refine circuitOk_bind (boolAnd_ok (hopAdd.mono (by omega)) (hbothU64.mono (by omega))) fun m28 u64AddSel hm28 hu64AddS => ?_
  refine circuitOk_bind (boolAnd_ok (hopValid.mono (by omega)) hu64AddS) fun m29 activeU64Add hm29 hactAdd => ?_
  have hisSubCmpSum29 : WireOk mode m29 (opSub + opLt + opLe + opGt + opGe) :=
    ((((hopSub.mono (by omega)).add (hopLt.mono (by omega))).add (hopLe.mono (by omega))).add
      (hopGt.mono (by omega))).add (hopGe.mono (by omega))
  refine circuitOk_bind (materialize_ok _ hisSubCmpSum29) fun m30 isSubCmp hm30 hisSubCmp => ?_
  refine circuitOk_bind (boolAnd_ok hisSubCmp (hbothU64.mono (by omega))) fun m31 subCmpU64 hm31 hsubCmpU => ?_
  refine circuitOk_bind (boolAnd_ok (hopValid.mono (by omega)) hsubCmpU) fun m32 activeU64SubCmp hm32 hactSub => ?_
  refine circuitOk_bind (condSwap_ok ((hopLe.mono (by omega)).add (hopGt.mono (by omega)))
    (hv1.2.mono (by omega)) (hv2.2.mono (by omega))) fun m33 subAB hm33 hsubAB => ?_
  rcases subAB with ⟨subA, subB⟩; rcases hsubAB with ⟨hsubA, hsubB⟩
  refine circuitOk_bind (mul_ok (hv1.2.mono (by omega)) (hv2.2.mono (by omega))) fun m34 numMulVal hm34 hnumMul => ?_
  refine circuitOk_bind (boolAnd_ok (hopMul.mono (by omega)) (hbothU64.mono (by omega))) fun m35 u64MulSel hm35 hu64MulS => ?_
  refine circuitOk_bind (boolAnd_ok (hopValid.mono (by omega)) hu64MulS) fun m36 activeU64Mul hm36 hactMul => ?_
  refine circuitOk_bind (boolAnd_ok (hbothNum.mono (by omega))
    ((WireOk.one mode m36).sub (hv2Z.mono (by omega)))) fun m37 bothNumNZ hm37 hbothNumNZ => ?_
  refine circuitOk_bind (boolAnd_ok (hbothU64.mono (by omega))
    ((WireOk.one mode m37).sub (hv2Z.mono (by omega)))) fun m38 bothU64NZ hm38 hbothU64NZ => ?_
  refine circuitOk_bind (boolAnd_ok (hopDiv.mono (by omega)) (hbothNumNZ.mono hm38)) fun m39 numDivSel hm39 hnumDivS => ?_
  refine circuitOk_bind (boolAnd_ok (hopValid.mono (by omega)) hnumDivS) fun m40 activeNumDiv hm40 hactNumDiv => ?_
  refine circuitOk_bind (mul_ok hactNumDiv (hv1.2.mono (by omega))) fun m41 numDivA hm41 hnumDivA => ?_
  refine circuitOk_bind (select_ok (hactNumDiv.mono hm41) (hv2.2.mono (by omega)) (WireOk.one mode m41))
    fun m42 numDivB hm42 hnumDivB => ?_
  refine circuitOk_bind (divUnchecked_ok (hnumDivA.mono hm42) hnumDivB) fun m43 numDivQ hm43 hnumDivQ => ?_
  refine circuitOk_bind (boolAnd_ok ((hopDiv.mono (by omega)).add (hopMod.mono (by omega)))
    (hbothU64NZ.mono (by omega))) fun m44 u64DivModSel hm44 hu64DMS => ?_
  refine circuitOk_bind (boolAnd_ok (hopValid.mono (by omega)) hu64DMS) fun m45 activeU64DivMod hm45 hactDM => ?_
  refine circuitOk_bind (u64ArithPool_ok (hactAdd.mono (by omega)) (hactSub.mono (by omega))
    (hactMul.mono (by omega)) hactDM (hv1.2.mono (by omega)) (hv2.2.mono (by omega))
    (hsubA.mono (by omega)) (hsubB.mono (by omega))) fun m46 uOut hm46 huOut => ?_
  rcases uOut with ⟨u64Lo, u64Hi, noBorrow⟩; rcases huOut with ⟨hu64Lo, hu64Hi, hnoBorrow⟩
  refine circuitOk_bind (select_ok (hbothNum.mono (by omega))
    ((hv1.2.mono (by omega)).add (hv2.2.mono (by omega))) hu64Lo) fun m47 addHash hm47 haddHash => ?_
  refine circuitOk_bind (select_ok (hbothNum.mono (by omega))
    ((hv1.2.mono (by omega)).sub (hv2.2.mono (by omega))) (hu64Lo.mono hm47)) fun m48 subHash hm48 hsubHash => ?_
  refine circuitOk_bind (select_ok (hbothNum.mono (by omega))
    (hnumMul.mono (by omega)) (hu64Lo.mono (by omega))) fun m49 mulHash hm49 hmulHash => ?_
  refine circuitOk_bind (select_ok (hbothNum.mono (by omega))
    (hnumDivQ.mono (by omega)) (hu64Lo.mono (by omega))) fun m50 divHash hm50 hdivHash => ?_
  have hokList : ∀ p ∈ [
      (opCons, 1), (opHide, v1IsNum), (opEq, 1), (opNumEq, bothNum + bothU64),
      (opAdd, bothNum + bothU64), (opSub, bothNum + bothU64), (opMul, bothNum + bothU64),
      (opDiv, bothNumNZ + bothU64NZ), (opMod, bothU64NZ),
      (opLt, bothU64), (opLe, bothU64), (opGt, bothU64), (opGe, bothU64)],
      WireOk mode m50 p.1 ∧ WireOk mode m50 p.2 := by
    intro p hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact ⟨hopCons.mono (by omega), WireOk.one mode m50⟩
    · exact ⟨hopHide.mono (by omega), hv1Num.mono (by omega)⟩
    · exact ⟨hopEq.mono (by omega), WireOk.one mode m50⟩
    · exact ⟨hopNumEq.mono (by omega), (hbothNum.mono (by omega)).add (hbothU64.mono (by omega))⟩
    · exact ⟨hopAdd.mono (by omega), (hbothNum.mono (by omega)).add (hbothU64.mono (by omega))⟩
    · exact ⟨hopSub.mono (by omega), (hbothNum.mono (by omega)).add (hbothU64.mono (by omega))⟩
    · exact ⟨hopMul.mono (by omega), (hbothNum.mono (by omega)).add (hbothU64.mono (by omega))⟩
    · exact ⟨hopDiv.mono (by omega), (hbothNumNZ.mono (by omega)).add (hbothU64NZ.mono (by omega))⟩
    · exact ⟨hopMod.mono (by omega), hbothU64NZ.mono (by omega)⟩
    · exact ⟨hopLt.mono (by omega), hbothU64.mono (by omega)⟩
    · exact ⟨hopLe.mono (by omega), hbothU64.mono (by omega)⟩
    · exact ⟨hopGt.mono (by omega), hbothU64.mono (by omega)⟩
    · exact ⟨hopGe.mono (by omega), hbothU64.mono (by omega)⟩
  refine circuitOk_bind (caseSelect_ok hokList) fun m51 okPerOp hm51 hokPerOp => ?_
  refine circuitOk_bind (boolAnd_ok (hisOpTag.mono (by omega)) hokPerOp) fun m52 isOk hm52 hisOk => ?_
  have hresList : ∀ p ∈ [
      (opCons, ⟨.const Tag.cons, consOrHideH⟩), (opHide, ⟨.const Tag.comm, consOrHideH⟩),
      (opEq, boolPtrLin ptrsEq), (opNumEq, boolPtrLin hashesEq),
      (opAdd, ⟨numOrU64Tag, addHash⟩), (opSub, ⟨numOrU64Tag, subHash⟩),
      (opMul, ⟨numOrU64Tag, mulHash⟩), (opDiv, ⟨numOrU64Tag, divHash⟩),
      (opMod, ⟨.const Tag.u64, u64Hi⟩), (opLt, boolPtrLin (1 - noBorrow)),
      (opLe, boolPtrLin noBorrow), (opGt, boolPtrLin (1 - noBorrow)),
      (opGe, boolPtrLin noBorrow)],
      WireOk mode m52 p.1 ∧ PtrOk mode m52 p.2 := by
    intro p hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact ⟨hopCons.mono (by omega), ⟨WireOk.const mode m52 _, hchH.mono (by omega)⟩⟩
    · exact ⟨hopHide.mono (by omega), ⟨WireOk.const mode m52 _, hchH.mono (by omega)⟩⟩
    · exact ⟨hopEq.mono (by omega), boolPtrLin_ok (hptrsEq.mono (by omega))⟩
    · exact ⟨hopNumEq.mono (by omega), boolPtrLin_ok (hhashesEq.mono (by omega))⟩
    · exact ⟨hopAdd.mono (by omega), ⟨hnumU64Tag.mono (by omega), haddHash.mono (by omega)⟩⟩
    · exact ⟨hopSub.mono (by omega), ⟨hnumU64Tag.mono (by omega), hsubHash.mono (by omega)⟩⟩
    · exact ⟨hopMul.mono (by omega), ⟨hnumU64Tag.mono (by omega), hmulHash.mono (by omega)⟩⟩
    · exact ⟨hopDiv.mono (by omega), ⟨hnumU64Tag.mono (by omega), hdivHash.mono (by omega)⟩⟩
    · exact ⟨hopMod.mono (by omega), ⟨WireOk.const mode m52 _, hu64Hi.mono (by omega)⟩⟩
    · exact ⟨hopLt.mono (by omega), boolPtrLin_ok ((WireOk.one mode m52).sub (hnoBorrow.mono (by omega)))⟩
    · exact ⟨hopLe.mono (by omega), boolPtrLin_ok (hnoBorrow.mono (by omega))⟩
    · exact ⟨hopGt.mono (by omega), boolPtrLin_ok ((WireOk.one mode m52).sub (hnoBorrow.mono (by omega)))⟩
    · exact ⟨hopGe.mono (by omega), boolPtrLin_ok (hnoBorrow.mono (by omega))⟩
  refine circuitOk_bind (caseSelectPtr_ok hresList) fun m53 resVal hm53 hresVal => ?_
  exact circuitOk_pure ⟨hresVal, (WireOk.one mode m53).sub (hisOk.mono hm53)⟩

private theorem stepValCont_ok {mode : RelocMode} {n : Nat} (proj : H → Store)
    {active : Lin VestaFp} {v env cont : Ptr (Lin VestaFp)}
    (hact : WireOk mode n active) (hv : PtrOk mode n v)
    (henv : PtrOk mode n env) (hcont : PtrOk mode n cont) :
    CircuitOk mode n (stepValCont proj active v env cont)
      (fun m out => StepOutOk mode m out.1 ∧ WireOk mode m out.2) := by
  unfold stepValCont
  apply circuitOk_scope
  refine circuitOk_bind (isEqual_ok hcont.1 (WireOk.const mode n _)) fun m1 isOut hm1 hisOut => ?_
  refine circuitOk_bind (isEqual_ok (hcont.1.mono (by omega)) (WireOk.const mode m1 _)) fun m2 isArg hm2 hisArg => ?_
  refine circuitOk_bind (isEqual_ok (hcont.1.mono (by omega)) (WireOk.const mode m2 _)) fun m3 isFunc hm3 hisFunc => ?_
  refine circuitOk_bind (isEqual_ok (hcont.1.mono (by omega)) (WireOk.const mode m3 _)) fun m4 isLet hm4 hisLet => ?_
  refine circuitOk_bind (isEqual_ok (hcont.1.mono (by omega)) (WireOk.const mode m4 _)) fun m5 isIf hm5 hisIf => ?_
  refine circuitOk_bind (isEqual_ok (hcont.1.mono (by omega)) (WireOk.const mode m5 _)) fun m6 isUnop hm6 hisUnop => ?_
  refine circuitOk_bind (isEqual_ok (hcont.1.mono (by omega)) (WireOk.const mode m6 _)) fun m7 isB1 hm7 hisB1 => ?_
  refine circuitOk_bind (isEqual_ok (hcont.1.mono (by omega)) (WireOk.const mode m7 _)) fun m8 isB2 hm8 hisB2 => ?_
  have hknownSum8 : WireOk mode m8
      (isOut + isArg + isFunc + isLet + isIf + isUnop + isB1 + isB2) :=
    (((((((hisOut.mono (by omega)).add (hisArg.mono (by omega))).add (hisFunc.mono (by omega))).add
      (hisLet.mono (by omega))).add (hisIf.mono (by omega))).add (hisUnop.mono (by omega))).add
      (hisB1.mono (by omega))).add hisB2
  refine circuitOk_bind (materialize_ok _ hknownSum8) fun m9 knownCont hm9 hknown => ?_
  refine circuitOk_bind (boolAnd_ok (hact.mono (by omega)) (hknown.sub (hisOut.mono (by omega))))
    fun m10 activeUnconsCont hm10 hactUC => ?_
  refine circuitOk_bind (condUnconsHash_ok proj Lang.poseidonT5Params hactUC (hcont.2.mono (by omega)))
    fun m11 k12 hm11 hk12 => ?_
  rcases k12 with ⟨k1, k2⟩; rcases hk12 with ⟨hk1, hk2⟩
  refine circuitOk_bind (isEqual_ok hk1.1 (WireOk.const mode m11 _)) fun m12 fnIsClos hm12 hfnClos => ?_
  refine circuitOk_bind (isEqual_ok (hk1.1.mono hm12) (WireOk.const mode m12 _)) fun m13 fnIsRec hm13 hfnRec => ?_
  refine circuitOk_bind (boolAnd_ok (hisFunc.mono (by omega)) ((hfnClos.mono hm13).add hfnRec))
    fun m14 funcClosOrRec hm14 hfuncCR => ?_
  have hpairK1 : WireOk mode m14 (isArg + isLet + isIf + isB1 + isB2) :=
    ((((hisArg.mono (by omega)).add (hisLet.mono (by omega))).add (hisIf.mono (by omega))).add
      (hisB1.mono (by omega))).add (hisB2.mono (by omega))
  refine circuitOk_bind (boolAnd_ok (hact.mono (by omega)) (hpairK1.add hfuncCR))
    fun m15 activeU2 hm15 hactU2 => ?_
  refine circuitOk_bind (condUnconsHash_ok proj Lang.poseidonT5Params hactU2 (hk1.2.mono (by omega)))
    fun m16 u2AB hm16 hu2AB => ?_
  rcases u2AB with ⟨u2A, u2B⟩; rcases hu2AB with ⟨hu2A, hu2B⟩
  refine circuitOk_bind (boolAnd_ok (hact.mono (by omega))
    ((hisIf.mono (by omega)).add (hisB1.mono (by omega)))) fun m17 activeU3 hm17 hactU3 => ?_
  refine circuitOk_bind (selectPtr_ok (hisB1.mono (by omega)) (hk2.mono (by omega))
    (hu2A.mono hm17)) fun m18 u3Target hm18 hu3T => ?_
  refine circuitOk_bind (condUnconsHash_ok proj Lang.poseidonT5Params (hactU3.mono hm18) hu3T.2)
    fun m19 u3AB hm19 hu3AB => ?_
  rcases u3AB with ⟨u3A, u3B⟩; rcases hu3AB with ⟨hu3A, hu3B⟩
  refine circuitOk_bind (isEqual_ok (hv.1.mono (by omega)) (WireOk.const mode m19 _))
    fun m20 vIsNil hm20 hvIsNil => ?_
  refine circuitOk_bind (selectPtr_ok hvIsNil (hu3B.mono hm20) (hu3A.mono hm20))
    fun m21 branch hm21 hbranch => ?_
  refine circuitOk_bind (boolAnd_ok (hact.mono (by omega)) (hisUnop.mono (by omega)))
    fun m22 activeUnop hm22 hactUnop => ?_
  refine circuitOk_bind (stepOp1_ok proj hactUnop (hk1.mono (by omega)) (hv.mono (by omega)))
    fun m23 op1Out hm23 hop1Out => ?_
  rcases op1Out with ⟨⟨op1Val, op1Err⟩, secU64Hash⟩
  rcases hop1Out with ⟨hop1Val, hop1Err, hsecU64⟩
  refine circuitOk_bind (boolAnd_ok (hact.mono (by omega)) (hisB2.mono (by omega)))
    fun m24 activeB2 hm24 hactB2 => ?_
  refine circuitOk_bind (stepOp2_ok hactB2 (hu2A.mono (by omega)) (hu2B.mono (by omega))
    (hv.mono (by omega))) fun m25 op2Out hm25 hop2Out => ?_
  rcases op2Out with ⟨op2Val, op2Err⟩; rcases hop2Out with ⟨hop2Val, hop2Err⟩
  refine circuitOk_bind (boolAnd_ok (hisFunc.mono (by omega)) (hfnRec.mono (by omega)))
    fun m26 funcRecClos hm26 hfuncRec => ?_
  refine circuitOk_bind (selectPtr_ok hfuncRec (hk1.mono (by omega)) (hv.mono (by omega)))
    fun m27 h1A0 hm27 hh1A0 => ?_
  refine circuitOk_bind (selectPtr_ok (hisB1.mono (by omega)) (hu2A.mono (by omega)) hh1A0)
    fun m28 h1A hm28 hh1A => ?_
  refine circuitOk_bind (selectPtr_ok (hisArg.mono (by omega)) (hk2.mono (by omega))
    (hu2B.mono (by omega))) fun m29 h1B0 hm29 hh1B0 => ?_
  refine circuitOk_bind (selectPtr_ok (hisB1.mono (by omega)) (hv.mono (by omega)) hh1B0)
    fun m30 h1B hm30 hh1B => ?_
  refine circuitOk_bind (poseidonHashPtrsCompact_ok Lang.poseidonT5Params
    (hh1A.mono (by omega)) hh1B) fun m31 h1 hm31 hh1 => ?_
  refine circuitOk_bind (selectPtr_ok (hisB1.mono (by omega)) ⟨WireOk.const mode m31 _, hh1⟩
    (hv.mono (by omega))) fun m32 h2A hm32 hh2A => ?_
  refine circuitOk_bind (selectPtr_ok (hisB1.mono (by omega)) (hu3B.mono (by omega))
    ⟨WireOk.const mode m32 _, hh1.mono hm32⟩) fun m33 h2B hm33 hh2B => ?_
  refine circuitOk_bind (poseidonHashPtrsCompact_ok Lang.poseidonT5Params (hh2A.mono hm33) hh2B)
    fun m34 h2 hm34 hh2 => ?_
  refine circuitOk_bind (select_ok (hfnClos.mono (by omega)) (hh1.mono (by omega)) hh2)
    fun m35 fnNewEnvH hm35 hfnNewEnvH => ?_
  have houtList : ∀ p ∈ [
      (isOut, (⟨v, envEmptyPtrLin, terminalPtrLin, 0⟩ : StepOut (Lin VestaFp))),
      (isArg, ⟨u2A, u2B, ⟨.const Tag.funcCont, h1⟩, 0⟩),
      (isFunc, ⟨u2A, ⟨.const Tag.envCons, fnNewEnvH⟩, k2, 1 - (fnIsClos + fnIsRec)⟩),
      (isLet, ⟨u2A, ⟨.const Tag.envCons, h1⟩, k2, 0⟩),
      (isIf, ⟨branch, u2B, k2, 0⟩),
      (isUnop, ⟨op1Val, env, k2, op1Err⟩),
      (isB1, ⟨u2B, u3A, ⟨.const Tag.binop2Cont, h2⟩, 0⟩),
      (isB2, ⟨op2Val, env, k2, op2Err⟩),
      (1 - knownCont, errorStepOut)],
      WireOk mode m35 p.1 ∧ StepOutOk mode m35 p.2 := by
    intro p hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact ⟨hisOut.mono (by omega), ⟨hv.mono (by omega), PtrOk.const mode m35 envEmptyPtr,
        PtrOk.const mode m35 terminalPtr, WireOk.zero mode m35⟩⟩
    · exact ⟨hisArg.mono (by omega), ⟨hu2A.mono (by omega), hu2B.mono (by omega),
        ⟨WireOk.const mode m35 _, hh1.mono (by omega)⟩, WireOk.zero mode m35⟩⟩
    · exact ⟨hisFunc.mono (by omega), ⟨hu2A.mono (by omega), ⟨WireOk.const mode m35 _, hfnNewEnvH⟩,
        hk2.mono (by omega), (WireOk.one mode m35).sub ((hfnClos.mono (by omega)).add (hfnRec.mono (by omega)))⟩⟩
    · exact ⟨hisLet.mono (by omega), ⟨hu2A.mono (by omega), ⟨WireOk.const mode m35 _, hh1.mono (by omega)⟩,
        hk2.mono (by omega), WireOk.zero mode m35⟩⟩
    · exact ⟨hisIf.mono (by omega), ⟨hbranch.mono (by omega), hu2B.mono (by omega),
        hk2.mono (by omega), WireOk.zero mode m35⟩⟩
    · exact ⟨hisUnop.mono (by omega), ⟨hop1Val.mono (by omega), henv.mono (by omega),
        hk2.mono (by omega), hop1Err.mono (by omega)⟩⟩
    · exact ⟨hisB1.mono (by omega), ⟨hu2B.mono (by omega), hu3A.mono (by omega),
        ⟨WireOk.const mode m35 _, hh2.mono (by omega)⟩, WireOk.zero mode m35⟩⟩
    · exact ⟨hisB2.mono (by omega), ⟨hop2Val.mono (by omega), henv.mono (by omega),
        hk2.mono (by omega), hop2Err.mono (by omega)⟩⟩
    · exact ⟨(WireOk.one mode m35).sub (hknown.mono (by omega)), StepOutOk.error mode m35⟩
  refine circuitOk_bind (caseSelectOneHotStepOut_ok houtList) fun m36 out hm36 hout => ?_
  exact circuitOk_pure ⟨hout, hsecU64.mono (by omega)⟩

private theorem stepVarLookup_ok {mode : RelocMode} {n : Nat} (proj : H → Store)
    {activeVar activeLookup : Lin VestaFp} {ctrl env cont : Ptr (Lin VestaFp)}
    (hactVar : WireOk mode n activeVar) (hactLk : WireOk mode n activeLookup)
    (hctrl : PtrOk mode n ctrl) (henv : PtrOk mode n env) (hcont : PtrOk mode n cont) :
    CircuitOk mode n (stepVarLookup proj activeVar activeLookup ctrl env cont)
      (fun m out => StepOutOk mode m out.1 ∧ StepOutOk mode m out.2) := by
  unfold stepVarLookup
  apply circuitOk_scope
  refine circuitOk_bind (isEqual_ok hcont.1 (WireOk.const mode n _)) fun m1 contIsLk hm1 hcontLk => ?_
  refine circuitOk_bind (isZero_ok (hctrl.2.mono hm1)) fun m2 is0 hm2 his0 => ?_
  refine circuitOk_bind (isEqual_ok (hctrl.2.mono (by omega)) (WireOk.const mode m2 _)) fun m3 is1 hm3 his1 => ?_
  refine circuitOk_bind (isEqual_ok (hctrl.2.mono (by omega)) (WireOk.const mode m3 _)) fun m4 is2 hm4 his2 => ?_
  refine circuitOk_bind (isEqual_ok (hctrl.2.mono (by omega)) (WireOk.const mode m4 _)) fun m5 is3 hm5 his3 => ?_
  refine circuitOk_bind (boolAnd_ok (hactLk.mono (by omega)) (hcontLk.mono (by omega)))
    fun m6 activeLkContOk hm6 hactLkOk => ?_
  have hactAny6 : WireOk mode m6 (activeVar + activeLkContOk) := (hactVar.mono (by omega)).add hactLkOk
  refine circuitOk_bind (isEqual_ok (henv.1.mono (by omega)) (WireOk.const mode m6 _)) fun m7 c0 hm7 hc0 => ?_
  refine circuitOk_bind (boolAnd_ok (hactAny6.mono hm7) hc0) fun m8 act0 hm8 hact0 => ?_
  refine circuitOk_bind (condUnconsHash_ok proj Lang.poseidonT5Params hact0 (henv.2.mono (by omega)))
    fun m9 vr0 hm9 hvr0 => ?_
  rcases vr0 with ⟨v0, r0⟩; rcases hvr0 with ⟨hv0, hr0⟩
  refine circuitOk_bind (isEqual_ok hr0.1 (WireOk.const mode m9 _)) fun m10 c1 hm10 hc1 => ?_
  refine circuitOk_bind (boolAnd_ok (hc0.mono (by omega)) ((WireOk.one mode m10).sub (his0.mono (by omega))))
    fun m11 need1 hm11 hneed1 => ?_
  refine circuitOk_bind (boolAnd_ok hneed1 (hc1.mono hm11)) fun m12 ok1 hm12 hok1 => ?_
  refine circuitOk_bind (boolAnd_ok (hactAny6.mono (by omega)) hok1) fun m13 act1 hm13 hact1 => ?_
  refine circuitOk_bind (condUnconsHash_ok proj Lang.poseidonT5Params hact1 (hr0.2.mono (by omega)))
    fun m14 vr1 hm14 hvr1 => ?_
  rcases vr1 with ⟨v1, r1⟩; rcases hvr1 with ⟨hv1, hr1⟩
  refine circuitOk_bind (isEqual_ok hr1.1 (WireOk.const mode m14 _)) fun m15 c2 hm15 hc2 => ?_
  refine circuitOk_bind (boolAnd_ok (hok1.mono (by omega)) ((WireOk.one mode m15).sub (his1.mono (by omega))))
    fun m16 need2 hm16 hneed2 => ?_
  refine circuitOk_bind (boolAnd_ok hneed2 (hc2.mono hm16)) fun m17 ok2 hm17 hok2 => ?_
  refine circuitOk_bind (boolAnd_ok (hactAny6.mono (by omega)) hok2) fun m18 act2 hm18 hact2 => ?_
  refine circuitOk_bind (condUnconsHash_ok proj Lang.poseidonT5Params hact2 (hr1.2.mono (by omega)))
    fun m19 vr2 hm19 hvr2 => ?_
  rcases vr2 with ⟨v2, r2⟩; rcases hvr2 with ⟨hv2, hr2⟩
  refine circuitOk_bind (isEqual_ok hr2.1 (WireOk.const mode m19 _)) fun m20 c3 hm20 hc3 => ?_
  refine circuitOk_bind (boolAnd_ok (hok2.mono (by omega)) ((WireOk.one mode m20).sub (his2.mono (by omega))))
    fun m21 need3 hm21 hneed3 => ?_
  refine circuitOk_bind (boolAnd_ok hneed3 (hc3.mono hm21)) fun m22 ok3 hm22 hok3 => ?_
  refine circuitOk_bind (boolAnd_ok (hactAny6.mono (by omega)) hok3) fun m23 act3 hm23 hact3 => ?_
  refine circuitOk_bind (condUnconsHash_ok proj Lang.poseidonT5Params hact3 (hr2.2.mono (by omega)))
    fun m24 vr3 hm24 hvr3 => ?_
  rcases vr3 with ⟨v3, r3⟩; rcases hvr3 with ⟨hv3, hr3⟩
  refine circuitOk_bind (boolAnd_ok (his0.mono (by omega)) (hc0.mono (by omega))) fun m25 ok0 hm25 hok0 => ?_
  refine circuitOk_bind (boolAnd_ok (his1.mono (by omega)) (hok1.mono (by omega))) fun m26 ok1Hit hm26 hok1H => ?_
  refine circuitOk_bind (boolAnd_ok (his2.mono (by omega)) (hok2.mono (by omega))) fun m27 ok2Hit hm27 hok2H => ?_
  have hvarOk27 : WireOk mode m27 (ok0 + ok1Hit + ok2Hit + ok3) :=
    (((hok0.mono (by omega)).add (hok1H.mono hm27)).add hok2H).add (hok3.mono (by omega))
  refine circuitOk_bind (boolAnd_ok (hcontLk.mono (by omega)) hvarOk27) fun m28 lookupOk hm28 hlkOk => ?_
  refine circuitOk_bind (boolAnd_ok (hactLk.mono (by omega)) hlkOk) fun m29 activeLkOk hm29 hactLkOk2 => ?_
  have hisLt4_29 : WireOk mode m29 (is0 + is1 + is2 + is3) :=
    (((his0.mono (by omega)).add (his1.mono (by omega))).add (his2.mono (by omega))).add (his3.mono (by omega))
  refine circuitOk_bind (boolAnd_ok hactLkOk2 hisLt4_29) fun m30 actLkUnpack hm30 hactLkU => ?_
  refine circuitOk_bind (condUnconsOrHash_ok proj Lang.poseidonT5Params hactLkU
    (hcont.2.mono (by omega)) (henv.mono (by omega)) (hcont.mono (by omega)))
    fun m31 uOut hm31 huOut => ?_
  rcases uOut with ⟨savedEnv, origCont, lkContH⟩
  rcases huOut with ⟨hsavedEnv, horigCont, hlkContH⟩
  have hfoundList : ∀ p ∈ [(is0, v0), (is1, v1), (is2, v2), (is3, v3)],
      WireOk mode m31 p.1 ∧ PtrOk mode m31 p.2 := by
    intro p hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl
    · exact ⟨his0.mono (by omega), hv0.mono (by omega)⟩
    · exact ⟨his1.mono (by omega), hv1.mono (by omega)⟩
    · exact ⟨his2.mono (by omega), hv2.mono (by omega)⟩
    · exact ⟨his3.mono (by omega), hv3.mono (by omega)⟩
  refine circuitOk_bind (caseSelectPtr_ok hfoundList) fun m32 foundVal hm32 hfoundVal => ?_
  refine circuitOk_bind (boolAnd_ok (hactVar.mono (by omega)) (hvarOk27.mono (by omega)))
    fun m33 activeVarOk hm33 hactVarOk => ?_
  refine circuitOk_bind (boolAnd_ok (hactVarOk.add (hactLkOk2.mono (by omega)))
    (hisLt4_29.mono (by omega))) fun m34 activeVarFound hm34 hactVarF => ?_
  refine circuitOk_seq (condAssertValTag_ok hactVarF (hfoundVal.1.mono (by omega)))
    fun m35 hm35 => ?_
  have hdecIdx35 : PtrOk mode m35 ⟨.const Tag.lookupCtrl, ctrl.hash - .const (VestaFp.ofNat 4)⟩ :=
    ⟨WireOk.const mode m35 _, (hctrl.2.mono (by omega)).sub (WireOk.const mode m35 _)⟩
  refine circuitOk_bind (selectPtr_ok (hisLt4_29.mono (by omega)) (hfoundVal.mono (by omega)) hdecIdx35)
    fun m36 varCtrl hm36 hvarCtrl => ?_
  refine circuitOk_bind (selectPtr_ok (hisLt4_29.mono (by omega)) (henv.mono (by omega))
    (hr3.mono (by omega))) fun m37 varEnv hm37 hvarEnv => ?_
  refine circuitOk_bind (selectPtr_ok (hisLt4_29.mono (by omega)) (hcont.mono (by omega))
    ⟨WireOk.const mode m37 _, hlkContH.mono (by omega)⟩) fun m38 varCont hm38 hvarCont => ?_
  refine circuitOk_bind (selectPtr_ok (hisLt4_29.mono (by omega)) (hsavedEnv.mono (by omega))
    (hr3.mono (by omega))) fun m39 lkEnv hm39 hlkEnv => ?_
  refine circuitOk_bind (selectPtr_ok (hisLt4_29.mono (by omega)) (horigCont.mono (by omega))
    (hcont.mono (by omega))) fun m40 lkCont hm40 hlkCont => ?_
  exact circuitOk_pure
    ⟨⟨hvarCtrl.mono (by omega), hvarEnv.mono (by omega), hvarCont.mono (by omega),
      (WireOk.one mode m40).sub (hvarOk27.mono (by omega))⟩,
     ⟨hvarCtrl.mono (by omega), hlkEnv.mono hm40, hlkCont,
      (WireOk.one mode m40).sub (hlkOk.mono (by omega))⟩⟩

private theorem stepCompoundExpr_ok {mode : RelocMode} {n : Nat} (proj : H → Store)
    {aLam aLetrec aApp aLet aIf aUnop aBinop : Lin VestaFp}
    {ctrl env cont : Ptr (Lin VestaFp)}
    (haLam : WireOk mode n aLam) (haLetrec : WireOk mode n aLetrec)
    (haApp : WireOk mode n aApp) (haLet : WireOk mode n aLet)
    (haIf : WireOk mode n aIf) (haUnop : WireOk mode n aUnop)
    (haBinop : WireOk mode n aBinop)
    (hctrl : PtrOk mode n ctrl) (henv : PtrOk mode n env) (hcont : PtrOk mode n cont) :
    CircuitOk mode n
      (stepCompoundExpr proj aLam aLetrec aApp aLet aIf aUnop aBinop ctrl env cont)
      (CompoundOutsOk mode) := by
  unfold stepCompoundExpr
  apply circuitOk_scope
  have hactComp : WireOk mode n (aLam + aLetrec + aApp + aLet + aIf + aUnop + aBinop) :=
    (((((haLam.add haLetrec).add haApp).add haLet).add haIf).add haUnop).add haBinop
  refine circuitOk_bind (condUnconsHash_ok proj Lang.poseidonT5Params hactComp hctrl.2)
    fun m1 c12 hm1 hc12 => ?_
  rcases c12 with ⟨c1, c2⟩; rcases hc12 with ⟨hc1, hc2⟩
  refine circuitOk_bind (condUnconsPair_ok proj Lang.poseidonT5Params Tag.pair (haBinop.mono hm1) hc2)
    fun m2 b12 hm2 hb12 => ?_
  rcases b12 with ⟨bArg1, bArg2⟩; rcases hb12 with ⟨hbArg1, hbArg2⟩
  refine circuitOk_bind (selectPtr_ok
    (((haApp.mono (by omega)).add (haLet.mono (by omega))).add (haIf.mono (by omega)))
    (hc2.mono hm2) (hc1.mono hm2)) fun m3 h1A hm3 hh1A => ?_
  refine circuitOk_bind (selectPtr_ok (haUnop.mono (by omega)) (hcont.mono (by omega))
    (henv.mono (by omega))) fun m4 h1B0 hm4 hh1B0 => ?_
  refine circuitOk_bind (selectPtr_ok (haBinop.mono (by omega)) (hbArg2.mono (by omega)) hh1B0)
    fun m5 h1B hm5 hh1B => ?_
  refine circuitOk_bind (poseidonHashPtrsCompact_ok Lang.poseidonT5Params (hh1A.mono (by omega)) hh1B)
    fun m6 h1 hm6 hh1 => ?_
  have hh2A0Tag : WireOk mode m6
      (.const Tag.pair + .scale Tag.recClosure aLetrec - .scale Tag.pair aLetrec) :=
    ((WireOk.const mode m6 _).add ((haLetrec.mono (by omega)).scale _)).sub ((haLetrec.mono (by omega)).scale _)
  refine circuitOk_bind (selectPtr_ok (haBinop.mono (by omega)) (henv.mono (by omega))
    ⟨hh2A0Tag, hh1⟩) fun m7 h2A hm7 hh2A => ?_
  refine circuitOk_bind (selectPtr_ok (haLetrec.mono (by omega)) (henv.mono (by omega))
    (hcont.mono (by omega))) fun m8 h2B hm8 hh2B => ?_
  refine circuitOk_bind (poseidonHashPtrsCompact_ok Lang.poseidonT5Params (hh2A.mono hm8) hh2B)
    fun m9 h2 hm9 hh2 => ?_
  refine circuitOk_bind (poseidonHashPtrsCompact_ok Lang.poseidonT5Params
    ⟨WireOk.const mode m9 _, hh1.mono (by omega)⟩ ⟨WireOk.const mode m9 _, hh2⟩)
    fun m10 h3 hm10 hh3 => ?_
  refine circuitOk_pure ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact ⟨⟨WireOk.const mode m10 _, hh1.mono (by omega)⟩, henv.mono (by omega),
      hcont.mono (by omega), WireOk.zero mode m10⟩
  · exact ⟨hc2.mono (by omega), ⟨WireOk.const mode m10 _, hh2.mono hm10⟩,
      hcont.mono (by omega), WireOk.zero mode m10⟩
  · exact ⟨hc1.mono (by omega), henv.mono (by omega),
      ⟨WireOk.const mode m10 _, hh2.mono hm10⟩, WireOk.zero mode m10⟩
  · exact ⟨hc1.mono (by omega), henv.mono (by omega),
      ⟨WireOk.const mode m10 _, hh2.mono hm10⟩, WireOk.zero mode m10⟩
  · exact ⟨hc1.mono (by omega), henv.mono (by omega),
      ⟨WireOk.const mode m10 _, hh2.mono hm10⟩, WireOk.zero mode m10⟩
  · exact ⟨hc2.mono (by omega), henv.mono (by omega),
      ⟨WireOk.const mode m10 _, hh1.mono (by omega)⟩, WireOk.zero mode m10⟩
  · exact ⟨hbArg1.mono (by omega), henv.mono (by omega),
      ⟨WireOk.const mode m10 _, hh3⟩, WireOk.zero mode m10⟩

private theorem lurkStepBody_ok {mode : RelocMode} {n : Nat} (proj : H → Store)
    {zIn : Vector (Lin VestaFp) 6} (hzIn : VecOk mode n zIn) :
    CircuitOk mode n (lurkStepBody proj zIn) (VecOk mode) := by
  unfold lurkStepBody
  apply circuitOk_scope
  have hctrl : PtrOk mode n ⟨zIn[0], zIn[1]⟩ := ⟨hzIn 0 (by omega), hzIn 1 (by omega)⟩
  have henv : PtrOk mode n ⟨zIn[2], zIn[3]⟩ := ⟨hzIn 2 (by omega), hzIn 3 (by omega)⟩
  have hcont : PtrOk mode n ⟨zIn[4], zIn[5]⟩ := ⟨hzIn 4 (by omega), hzIn 5 (by omega)⟩
  refine circuitOk_bind (isEqual_ok hcont.1 (WireOk.const mode n _)) fun m1 isTerm hm1 hisTerm => ?_
  refine circuitOk_bind (isEqual_ok (hcont.1.mono hm1) (WireOk.const mode m1 _)) fun m2 isErr hm2 hisErr => ?_
  have hisStut2 : WireOk mode m2 (isTerm + isErr) := (hisTerm.mono hm2).add hisErr
  have hisRun2 : WireOk mode m2 (1 - (isTerm + isErr)) := (WireOk.one mode m2).sub hisStut2
  refine circuitOk_bind (isEqual_ok (hctrl.1.mono (by omega)) (WireOk.const mode m2 _)) fun m3 cNil hm3 hcNil => ?_
  refine circuitOk_bind (isEqual_ok (hctrl.1.mono (by omega)) (WireOk.const mode m3 _)) fun m4 cCons hm4 hcCons => ?_
  refine circuitOk_bind (isEqual_ok (hctrl.1.mono (by omega)) (WireOk.const mode m4 _)) fun m5 cSym hm5 hcSym => ?_
  refine circuitOk_bind (isEqual_ok (hctrl.1.mono (by omega)) (WireOk.const mode m5 _)) fun m6 cNum hm6 hcNum => ?_
  refine circuitOk_bind (isEqual_ok (hctrl.1.mono (by omega)) (WireOk.const mode m6 _)) fun m7 cU64 hm7 hcU64 => ?_
  refine circuitOk_bind (isEqual_ok (hctrl.1.mono (by omega)) (WireOk.const mode m7 _)) fun m8 cComm hm8 hcComm => ?_
  refine circuitOk_bind (isEqual_ok (hctrl.1.mono (by omega)) (WireOk.const mode m8 _)) fun m9 cClos hm9 hcClos => ?_
  refine circuitOk_bind (isEqual_ok (hctrl.1.mono (by omega)) (WireOk.const mode m9 _)) fun m10 cRecClos hm10 hcRecClos => ?_
  have hcValSum10 : WireOk mode m10
      (cNil + cCons + cSym + cNum + cU64 + cComm + cClos + cRecClos) :=
    (((((((hcNil.mono (by omega)).add (hcCons.mono (by omega))).add (hcSym.mono (by omega))).add
      (hcNum.mono (by omega))).add (hcU64.mono (by omega))).add (hcComm.mono (by omega))).add
      (hcClos.mono (by omega))).add hcRecClos
  refine circuitOk_bind (materialize_ok _ hcValSum10) fun m11 ctrlIsVal hm11 hcVal => ?_
  refine circuitOk_bind (isEqual_ok (hctrl.1.mono (by omega)) (WireOk.const mode m11 _)) fun m12 ctrlIsVar hm12 hcVar => ?_
  refine circuitOk_bind (isEqual_ok (hctrl.1.mono (by omega)) (WireOk.const mode m12 _)) fun m13 ctrlIsLk hm13 hcLk => ?_
  refine circuitOk_bind (isEqual_ok (hctrl.1.mono (by omega)) (WireOk.const mode m13 _)) fun m14 ctrlIsLam hm14 hcLam => ?_
  refine circuitOk_bind (isEqual_ok (hctrl.1.mono (by omega)) (WireOk.const mode m14 _)) fun m15 ctrlIsLetrec hm15 hcLetrec => ?_
  refine circuitOk_bind (isEqual_ok (hctrl.1.mono (by omega)) (WireOk.const mode m15 _)) fun m16 ctrlIsApp hm16 hcApp => ?_
  refine circuitOk_bind (isEqual_ok (hctrl.1.mono (by omega)) (WireOk.const mode m16 _)) fun m17 ctrlIsLet hm17 hcLet => ?_
  refine circuitOk_bind (isEqual_ok (hctrl.1.mono (by omega)) (WireOk.const mode m17 _)) fun m18 ctrlIsIf hm18 hcIf => ?_
  refine circuitOk_bind (isEqual_ok (hctrl.1.mono (by omega)) (WireOk.const mode m18 _)) fun m19 ctrlIsUnop hm19 hcUnop => ?_
  refine circuitOk_bind (isEqual_ok (hctrl.1.mono (by omega)) (WireOk.const mode m19 _)) fun m20 ctrlIsBinop hm20 hcBinop => ?_
  have hknownCtrlSum20 : WireOk mode m20
      (ctrlIsVal + ctrlIsVar + ctrlIsLk + ctrlIsLam + ctrlIsLetrec +
       ctrlIsApp + ctrlIsLet + ctrlIsIf + ctrlIsUnop + ctrlIsBinop) :=
    (((((((((hcVal.mono (by omega)).add (hcVar.mono (by omega))).add (hcLk.mono (by omega))).add
      (hcLam.mono (by omega))).add (hcLetrec.mono (by omega))).add (hcApp.mono (by omega))).add
      (hcLet.mono (by omega))).add (hcIf.mono (by omega))).add (hcUnop.mono (by omega))).add hcBinop
  refine circuitOk_bind (materialize_ok _ hknownCtrlSum20)
    fun m21 knownCtrl hm21 hknownCtrl => ?_
  refine circuitOk_bind (boolAnd_ok (hisRun2.mono (by omega)) (hcVal.mono (by omega))) fun m22 selVal hm22 hselVal => ?_
  refine circuitOk_bind (boolAnd_ok (hisRun2.mono (by omega)) (hcVar.mono (by omega))) fun m23 selVar hm23 hselVar => ?_
  refine circuitOk_bind (boolAnd_ok (hisRun2.mono (by omega)) (hcLk.mono (by omega))) fun m24 selLk hm24 hselLk => ?_
  refine circuitOk_bind (boolAnd_ok (hisRun2.mono (by omega)) (hcLam.mono (by omega))) fun m25 selLam hm25 hselLam => ?_
  refine circuitOk_bind (boolAnd_ok (hisRun2.mono (by omega)) (hcLetrec.mono (by omega))) fun m26 selLetrec hm26 hselLetrec => ?_
  refine circuitOk_bind (boolAnd_ok (hisRun2.mono (by omega)) (hcApp.mono (by omega))) fun m27 selApp hm27 hselApp => ?_
  refine circuitOk_bind (boolAnd_ok (hisRun2.mono (by omega)) (hcLet.mono (by omega))) fun m28 selLet hm28 hselLet => ?_
  refine circuitOk_bind (boolAnd_ok (hisRun2.mono (by omega)) (hcIf.mono (by omega))) fun m29 selIf hm29 hselIf => ?_
  refine circuitOk_bind (boolAnd_ok (hisRun2.mono (by omega)) (hcUnop.mono (by omega))) fun m30 selUnop hm30 hselUnop => ?_
  refine circuitOk_bind (boolAnd_ok (hisRun2.mono (by omega)) (hcBinop.mono (by omega))) fun m31 selBinop hm31 hselBinop => ?_
  refine circuitOk_bind (boolAnd_ok (hisRun2.mono (by omega))
    ((WireOk.one mode m31).sub (hknownCtrl.mono (by omega)))) fun m32 selUnk hm32 hselUnk => ?_
  have hselsOk : ∀ x ∈ [isTerm + isErr, selVal, selVar, selLk, selLam, selLetrec,
      selApp, selLet, selIf, selUnop, selBinop, selUnk], WireOk mode m32 x := by
    intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact hisStut2.mono (by omega)
    · exact hselVal.mono (by omega)
    · exact hselVar.mono (by omega)
    · exact hselLk.mono (by omega)
    · exact hselLam.mono (by omega)
    · exact hselLetrec.mono (by omega)
    · exact hselApp.mono (by omega)
    · exact hselLet.mono (by omega)
    · exact hselIf.mono (by omega)
    · exact hselUnop.mono (by omega)
    · exact hselBinop.mono (by omega)
    · exact hselUnk
  refine circuitOk_seq (assertOneHotStrict_ok hselsOk) fun m33 hm33 => ?_
  refine circuitOk_bind (stepValCont_ok proj (hselVal.mono (by omega)) (hctrl.mono (by omega))
    (henv.mono (by omega)) (hcont.mono (by omega))) fun m34 valPair hm34 hvalPair => ?_
  rcases valPair with ⟨valOut, secU64Hash⟩; rcases hvalPair with ⟨hvalOut, hsecU64⟩
  refine circuitOk_bind (stepVarLookup_ok proj (hselVar.mono (by omega)) (hselLk.mono (by omega))
    (hctrl.mono (by omega)) (henv.mono (by omega)) (hcont.mono (by omega))) fun m35 varPair hm35 hvarPair => ?_
  rcases varPair with ⟨varOut, lkOut⟩; rcases hvarPair with ⟨hvarOut, hlkOut⟩
  refine circuitOk_bind (stepCompoundExpr_ok proj
    (hselLam.mono (by omega)) (hselLetrec.mono (by omega)) (hselApp.mono (by omega))
    (hselLet.mono (by omega)) (hselIf.mono (by omega)) (hselUnop.mono (by omega))
    (hselBinop.mono (by omega)) (hctrl.mono (by omega)) (henv.mono (by omega))
    (hcont.mono (by omega))) fun m36 comp hm36 hcomp => ?_
  rcases hcomp with ⟨hclam, hcletrec, hcapp, hclet, hcif, hcunop, hcbinop⟩
  have hchosenList : ∀ p ∈ [
      (isTerm + isErr, (⟨⟨zIn[0], zIn[1]⟩, ⟨zIn[2], zIn[3]⟩, ⟨zIn[4], zIn[5]⟩, 0⟩ : StepOut (Lin VestaFp))),
      (selVal, valOut), (selVar, varOut), (selLk, lkOut),
      (selLam, comp.lam), (selLetrec, comp.letrec), (selApp, comp.app),
      (selLet, comp.let_), (selIf, comp.ifExpr), (selUnop, comp.unopExpr),
      (selBinop, comp.binopExpr), (selUnk, errorStepOut)],
      WireOk mode m36 p.1 ∧ StepOutOk mode m36 p.2 := by
    intro p hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact ⟨hisStut2.mono (by omega), ⟨hctrl.mono (by omega), henv.mono (by omega),
        hcont.mono (by omega), WireOk.zero mode m36⟩⟩
    · exact ⟨hselVal.mono (by omega), hvalOut.mono (by omega)⟩
    · exact ⟨hselVar.mono (by omega), hvarOut.mono hm36⟩
    · exact ⟨hselLk.mono (by omega), hlkOut.mono hm36⟩
    · exact ⟨hselLam.mono (by omega), hclam⟩
    · exact ⟨hselLetrec.mono (by omega), hcletrec⟩
    · exact ⟨hselApp.mono (by omega), hcapp⟩
    · exact ⟨hselLet.mono (by omega), hclet⟩
    · exact ⟨hselIf.mono (by omega), hcif⟩
    · exact ⟨hselUnop.mono (by omega), hcunop⟩
    · exact ⟨hselBinop.mono (by omega), hcbinop⟩
    · exact ⟨hselUnk.mono (by omega), StepOutOk.error mode m36⟩
  refine circuitOk_bind (caseSelectOneHotStepOut_ok hchosenList) fun m37 chosen hm37 hchosen => ?_
  refine circuitOk_bind (selectPtr_ok hchosen.2.2.2 (PtrOk.const mode m37 nilPtr) hchosen.1)
    fun m38 outCtrl hm38 houtCtrl => ?_
  refine circuitOk_bind (selectPtr_ok (hchosen.2.2.2.mono hm38) (PtrOk.const mode m38 envEmptyPtr)
    (hchosen.2.1.mono hm38)) fun m39 outEnv hm39 houtEnv => ?_
  refine circuitOk_bind (selectPtr_ok (hchosen.2.2.2.mono (by omega)) (PtrOk.const mode m39 errorContPtr)
    (hchosen.2.2.1.mono (by omega))) fun m40 outCont hm40 houtCont => ?_
  refine circuitOk_seq (condAssertNilCanon_ok (hisRun2.mono (by omega)) (houtCtrl.mono (by omega)))
    fun m41 hm41 => ?_
  refine circuitOk_bind (condU64HashGate_ok Tag.u64 (hisRun2.mono (by omega))
    (houtCtrl.mono (by omega))) fun m42 outU64Hash hm42 houtU64 => ?_
  refine circuitOk_bind (toBits_ok 64 (houtU64.add (hsecU64.mono (by omega)))) fun m43 _ hm43 _ => ?_
  refine circuitOk_pure fun i hi => ?_
  match i with
  | 0 => exact houtCtrl.1.mono (by omega)
  | 1 => exact houtCtrl.2.mono (by omega)
  | 2 => exact houtEnv.1.mono (by omega)
  | 3 => exact houtEnv.2.mono (by omega)
  | 4 => exact houtCont.1.mono (by omega)
  | 5 => exact houtCont.2.mono (by omega)

private theorem lurkMultiStepBody_ok {mode : RelocMode} (proj : H → Store) :
    ∀ (rc n : Nat) (zIn : Vector (Lin VestaFp) 6), VecOk mode n zIn →
      CircuitOk mode n (lurkMultiStepBody proj rc zIn) (VecOk mode)
  | 0, n, _, hzIn => circuitOk_pure hzIn
  | k + 1, n, zIn, hzIn => by
    unfold lurkMultiStepBody
    refine circuitOk_bind (circuitOk_scope (lurkStepBody_ok proj hzIn)) fun m zNext _ hzNext => ?_
    exact lurkMultiStepBody_ok proj k m zNext hzNext

end RelocFramework

/-! ## Section 2: `LawfulStepCircuit`, `setupWithAdvice`, and `compilePrimaryAugmented` Bridges -/

section LawfulStep

/-- `lurkStepCircuit` (`rc = 1`) satisfies Nova's `LawfulStepCircuit` contract (`AUD-22`, `AUD-31`)
against `lurkStepBodySpec id co` for any well-formed commitment oracle `co`. -/
theorem lurkStepCircuit_lawful (co : Lang.CommOracle) (hCoWF : CommOracle.WellFormed co) :
    Lurk.Nova.LawfulStepCircuit lurkStepCircuit (lurkStepBodySpec id co) where
  verified proj := lurkStepBody_verified proj co hCoWF
  noPub_ops proj n _ hzi :=
    (lurkStepBody_ok (mode := .noPub) proj (n := n) hzi).1
  noPub_out proj n _ hzi :=
    (lurkStepBody_ok (mode := .noPub) proj (n := n) hzi).2
  auxOnlyCausal proj n _ hzi :=
    (lurkStepBody_ok (mode := .full) proj (n := n) hzi).1.2

/-- `lurkMultiStepCircuit rc` (`rc` CEK frames per Nova cycle) satisfies Nova's `LawfulStepCircuit`
contract (`AUD-22`, `AUD-31`) against `lurkMultiStepBodySpec id co rc` for any well-formed
commitment oracle `co`. -/
theorem lurkMultiStepCircuit_lawful (co : Lang.CommOracle) (hCoWF : CommOracle.WellFormed co)
    (rc : Nat) :
    Lurk.Nova.LawfulStepCircuit (lurkMultiStepCircuit rc) (lurkMultiStepBodySpec id co rc) where
  verified proj := lurkMultiStepBody_verified proj co hCoWF rc
  noPub_ops proj n zi hzi :=
    (lurkMultiStepBody_ok (mode := .noPub) proj rc n zi hzi).1
  noPub_out proj n zi hzi :=
    (lurkMultiStepBody_ok (mode := .noPub) proj rc n zi hzi).2
  auxOnlyCausal proj n zi hzi :=
    (lurkMultiStepBody_ok (mode := .full) proj rc n zi hzi).1.2

/-- Empty commitment oracle is trivially well-formed (useful for pure syntactic corollaries). -/
theorem commOracle_empty_wf : CommOracle.WellFormed (fun _ => none) :=
  And.intro (fun _ _ _ h => nomatch h) (fun _ _ _ h => nomatch h)

/-- `lurkStepCircuit` unconditionally passes Nova's build-time `validateNoPub` check. -/
theorem lurkStepCircuit_validateNoPub_ok : lurkStepCircuit.validateNoPub = .ok () :=
  (lurkStepCircuit_lawful (fun _ => none) commOracle_empty_wf).validateNoPub_ok

/-- `lurkMultiStepCircuit rc` unconditionally passes Nova's build-time `validateNoPub` check. -/
theorem lurkMultiStepCircuit_validateNoPub_ok (rc : Nat) :
    (lurkMultiStepCircuit rc).validateNoPub = .ok () :=
  (lurkMultiStepCircuit_lawful (fun _ => none) commOracle_empty_wf rc).validateNoPub_ok

/-- Successful `Lurk.VM.setup` produces `CompiledPublicParams lurkStepCircuit pp`. -/
theorem lurkStep_setup_compiled {pp : Lurk.Nova.PublicParams 6 Store}
    (h : Lurk.VM.setup = .ok pp) :
    Lurk.Nova.CompiledPublicParams lurkStepCircuit pp :=
  Lurk.Nova.PublicParams.setupWithAdvice_compiled
    (lurkStepCircuit_lawful (fun _ => none) commOracle_empty_wf) h

/-- Successful `Lurk.VM.setupWithRC rc` ensures `0 < rc` and produces
`CompiledPublicParams (lurkMultiStepCircuit rc) pp`. -/
theorem lurkMultiStep_setupWithRC_compiled {rc : Nat} {pp : Lurk.Nova.PublicParams 6 Store}
    (h : Lurk.VM.setupWithRC rc = .ok pp) :
    0 < rc ∧ Lurk.Nova.CompiledPublicParams (lurkMultiStepCircuit rc) pp := by
  unfold Lurk.VM.setupWithRC at h
  by_cases hrc : rc == 0
  · simp [hrc, throw, throwThe, MonadExceptOf.throw, bind, Except.bind] at h
  · simp only [hrc, Bool.false_eq_true, ↓reduceIte] at h
    have hpos : 0 < rc := by
      cases rc with
      | zero => simp at hrc
      | succ _ => exact Nat.succ_pos _
    exact ⟨hpos, Lurk.Nova.PublicParams.setupWithAdvice_compiled
      (lurkMultiStepCircuit_lawful (fun _ => none) commOracle_empty_wf rc) h⟩

/-- Direct Primary augmented-circuit soundness bridge for `lurkStepCircuit` via
`compilePrimaryAugmented_sound`. -/
theorem lurkStepCircuit_compilePrimaryAugmented_sound
    (co : Lang.CommOracle) (hCoWF : CommOracle.WellFormed co)
    {c : Compiled VestaFp (Lurk.Nova.PrimaryAdvice 6 Store)}
    (hcomp : Lurk.Nova.compilePrimaryAugmented lurkStepCircuit = .ok c)
    {aux : Array VestaFp} {pubIO : Vector VestaFp 2}
    (haux : aux.size = c.shape.numAux)
    (hsat : c.shape.isSat (R1CS.assemble aux (PubShape.encodePub (T := Vec 2) pubIO)) = true) :
    Lurk.Nova.primaryAugmentedProp (lurkStepBodySpec id co) pubIO :=
  Lurk.Nova.compilePrimaryAugmented_sound (lurkStepCircuit_lawful co hCoWF) hcomp haux hsat

/-- Direct Primary augmented-circuit soundness bridge for `lurkMultiStepCircuit rc` via
`compilePrimaryAugmented_sound`. -/
theorem lurkMultiStepCircuit_compilePrimaryAugmented_sound
    (co : Lang.CommOracle) (hCoWF : CommOracle.WellFormed co) (rc : Nat)
    {c : Compiled VestaFp (Lurk.Nova.PrimaryAdvice 6 Store)}
    (hcomp : Lurk.Nova.compilePrimaryAugmented (lurkMultiStepCircuit rc) = .ok c)
    {aux : Array VestaFp} {pubIO : Vector VestaFp 2}
    (haux : aux.size = c.shape.numAux)
    (hsat : c.shape.isSat (R1CS.assemble aux (PubShape.encodePub (T := Vec 2) pubIO)) = true) :
    Lurk.Nova.primaryAugmentedProp (lurkMultiStepBodySpec id co rc) pubIO :=
  Lurk.Nova.compilePrimaryAugmented_sound (lurkMultiStepCircuit_lawful co hCoWF rc) hcomp haux hsat

end LawfulStep

/-! ## Section 3: End-to-End Lurk-in-Nova Soundness -/

section NovaSoundness

/-- Concrete finite-query Lurk Poseidon lane-1 collision witnessed by an actual satisfying
`lurkMultiStepBody proj' rc` witness at a reachable state `stK`. -/
def LurkMultiStepWitnessCollision (rc : Nat) (co' : Lang.CommOracle) (stK : Lang.State) : Prop :=
  ∃ (H' : Type) (proj' : H' → Store) (n : Nat) (zInW : Vector (Lin VestaFp) 6) (env : Env VestaFp),
    ConstraintsHold env ((lurkMultiStepBody proj' rc zInW).ops n) ∧
    HasLane1Collision
      (stateQueries stK ++ oracleStepQueries co' stK ++
        circuitPoseidonQueries env ((lurkMultiStepBody proj' rc zInW).ops n))

/-- Concrete finite-query Lurk Poseidon lane-1 collision witnessed by an actual satisfying
`lurkStepBody proj'` witness at a reachable state `stK`. -/
def LurkStepWitnessCollision (co' : Lang.CommOracle) (stK : Lang.State) : Prop :=
  ∃ (H' : Type) (proj' : H' → Store) (n : Nat) (zInW : Vector (Lin VestaFp) 6) (env : Env VestaFp),
    ConstraintsHold env ((lurkStepBody proj' zInW).ops n) ∧
    HasLane1Collision
      (stateQueries stK ++ oracleStepQueries co' stK ++
        circuitPoseidonQueries env ((lurkStepBody proj' zInW).ops n))

/-- Concrete Nova IVC hash collision (either Primary or Secondary) witnessed at some cycle
`1 ≤ stepIdx ≤ numCycles`. -/
def NovaIVCHashCollision (numCycles : Nat) : Prop :=
  (∃ (stepIdx : Nat) (expected extracted : IVCStateHashInput 6 2 4 VestaFp),
    (1 ≤ stepIdx ∧ stepIdx ≤ numCycles) ∧ Lurk.Nova.PrimaryHashCollision expected extracted) ∨
  (∃ (stepIdx : Nat) (expected extracted : IVCStateHashInput 0 2 4 PallasFp),
    (1 ≤ stepIdx ∧ stepIdx ≤ numCycles) ∧ Lurk.Nova.SecondaryHashCollision expected extracted)

/-- Unwind an inductive `StepChain (LurkMultiStepBodyRel rc) numCycles` starting from an encoded
well-formed short-symbol state `st0` into either:
1. a concrete finite-query `LurkMultiStepWitnessCollision` at some reachable step `< numCycles * rc`,
2. a valid monotonic `CommOracle` extension `co'` and `(numCycles * rc)`-step CEK trace
   `CEK.Steps co' (numCycles * rc) st0 stEnd` matching `zi`, or
3. an uncovered lazy opaque compound opening `StepOpensOpaqueCompound co' stK`. -/
theorem stepChain_lurkMultiStepBodyRel_sound (rc : Nat) :
    ∀ {numCycles : Nat} {z0 zi : Vector VestaFp 6},
      Lurk.Nova.StepChain (LurkMultiStepBodyRel rc) numCycles z0 zi →
      ∀ (co : Lang.CommOracle), CommOracle.WellFormed co →
      ∀ (st0 : Lang.State), State.WellFormed st0 → State.ShortSyms st0 →
        z0 = Lang.encodeState st0 →
        (∃ co' : Lang.CommOracle, LurkProofs.Lang.OracleExtends co co' ∧
          CommOracle.WellFormed co' ∧
          ∃ k < numCycles * rc, ∃ stK : Lang.State, State.WellFormed stK ∧ State.ShortSyms stK ∧
            Lang.CEK.Steps co' k st0 stK ∧ LurkMultiStepWitnessCollision rc co' stK) ∨
        (∃ co' : Lang.CommOracle, LurkProofs.Lang.OracleExtends co co' ∧
          CommOracle.WellFormed co' ∧
          ∃ stEnd : Lang.State, State.WellFormed stEnd ∧ State.ShortSyms stEnd ∧
            Lang.CEK.Steps co' (numCycles * rc) st0 stEnd ∧ zi = Lang.encodeState stEnd) ∨
        (∃ co' : Lang.CommOracle, LurkProofs.Lang.OracleExtends co co' ∧
          CommOracle.WellFormed co' ∧
          ∃ k < numCycles * rc, ∃ stK : Lang.State, State.WellFormed stK ∧ State.ShortSyms stK ∧
            Lang.CEK.Steps co' k st0 stK ∧ StepOpensOpaqueCompound co' stK)
  | 0, _, _, .zero _, co, hCoWF, st0, hwf0, hss0, hz0 =>
    Or.inr (Or.inl ⟨co, LurkProofs.Lang.OracleExtends.refl co, hCoWF,
      st0, hwf0, hss0, by simpa using Lang.CEK.Steps.refl st0, hz0⟩)
  | m + 1, z0, zNext, .succ hPrev hLast, co, hCoWF, st0, hwf0, hss0, hz0 => by
    rcases stepChain_lurkMultiStepBodyRel_sound rc hPrev co hCoWF st0 hwf0 hss0 hz0 with
      ⟨co1, hext1, hCoWF1, k, hk, stK, hwfK, hssK, hstepsK, hcolK⟩ |
      ⟨co1, hext1, hCoWF1, stMid, hwfM, hssM, hstepsM, hzMid⟩ |
      ⟨co1, hext1, hCoWF1, k, hk, stK, hwfK, hssK, hstepsK, hopK⟩
    · refine Or.inl ⟨co1, hext1, hCoWF1, k, ?_, stK, hwfK, hssK, hstepsK, hcolK⟩
      have hmul : (m + 1) * rc = m * rc + rc := Nat.succ_mul m rc
      omega
    · rcases hLast with ⟨H', proj', n, zInW, env, hzInW, hc, hout⟩
      have hzInEq : evalShape (In := Vec 6) env zInW = Lang.encodeState stMid := hzInW.trans hzMid
      rcases lurkMultiStepBody_sound_queries proj' rc co1 hCoWF1 n env zInW stMid
          hwfM hssM hzInEq hc with
        ⟨co2, hext12, hCoWF2, j, hj, stJ, hwfJ, hssJ, hstepsJ, hcolJ⟩ |
        ⟨co2, hext12, hCoWF2, stEnd, hwfE, hssE, hstepsE, hzE⟩ |
        ⟨co2, hext12, hCoWF2, j, hj, stJ, hwfJ, hssJ, hstepsJ, hopJ⟩
      · refine Or.inl ⟨co2, LurkProofs.Lang.OracleExtends.trans hext1 hext12, hCoWF2,
          m * rc + j, ?_, stJ, hwfJ, hssJ,
          cek_steps_trans (LurkProofs.Lang.CEK.Steps.mono hext12 hstepsM) hstepsJ,
          ⟨H', proj', n, zInW, env, hc, hcolJ⟩⟩
        have hmul : (m + 1) * rc = m * rc + rc := Nat.succ_mul m rc
        omega
      · refine Or.inr (Or.inl ⟨co2, LurkProofs.Lang.OracleExtends.trans hext1 hext12, hCoWF2,
          stEnd, hwfE, hssE, ?_, hout.symm.trans hzE⟩)
        have hmul : (m + 1) * rc = m * rc + rc := Nat.succ_mul m rc
        rw [hmul]
        exact cek_steps_trans (LurkProofs.Lang.CEK.Steps.mono hext12 hstepsM) hstepsE
      · refine Or.inr (Or.inr ⟨co2, LurkProofs.Lang.OracleExtends.trans hext1 hext12, hCoWF2,
          m * rc + j, ?_, stJ, hwfJ, hssJ,
          cek_steps_trans (LurkProofs.Lang.CEK.Steps.mono hext12 hstepsM) hstepsJ, hopJ⟩)
        have hmul : (m + 1) * rc = m * rc + rc := Nat.succ_mul m rc
        omega
    · refine Or.inr (Or.inr ⟨co1, hext1, hCoWF1, k, ?_, stK, hwfK, hssK, hstepsK, hopK⟩)
      have hmul : (m + 1) * rc = m * rc + rc := Nat.succ_mul m rc
      omega

/-- Unwind an inductive `StepChain LurkStepBodyRel numCycles` (`rc = 1`) starting from an encoded
well-formed short-symbol state `st0`. -/
theorem stepChain_lurkStepBodyRel_sound :
    ∀ {numCycles : Nat} {z0 zi : Vector VestaFp 6},
      Lurk.Nova.StepChain LurkStepBodyRel numCycles z0 zi →
      ∀ (co : Lang.CommOracle), CommOracle.WellFormed co →
      ∀ (st0 : Lang.State), State.WellFormed st0 → State.ShortSyms st0 →
        z0 = Lang.encodeState st0 →
        (∃ co' : Lang.CommOracle, LurkProofs.Lang.OracleExtends co co' ∧
          CommOracle.WellFormed co' ∧
          ∃ k < numCycles, ∃ stK : Lang.State, State.WellFormed stK ∧ State.ShortSyms stK ∧
            Lang.CEK.Steps co' k st0 stK ∧ LurkStepWitnessCollision co' stK) ∨
        (∃ co' : Lang.CommOracle, LurkProofs.Lang.OracleExtends co co' ∧
          CommOracle.WellFormed co' ∧
          ∃ stEnd : Lang.State, State.WellFormed stEnd ∧ State.ShortSyms stEnd ∧
            Lang.CEK.Steps co' numCycles st0 stEnd ∧ zi = Lang.encodeState stEnd) ∨
        (∃ co' : Lang.CommOracle, LurkProofs.Lang.OracleExtends co co' ∧
          CommOracle.WellFormed co' ∧
          ∃ k < numCycles, ∃ stK : Lang.State, State.WellFormed stK ∧ State.ShortSyms stK ∧
            Lang.CEK.Steps co' k st0 stK ∧ StepOpensOpaqueCompound co' stK)
  | 0, _, _, .zero _, co, hCoWF, st0, hwf0, hss0, hz0 =>
    Or.inr (Or.inl ⟨co, LurkProofs.Lang.OracleExtends.refl co, hCoWF,
      st0, hwf0, hss0, Lang.CEK.Steps.refl st0, hz0⟩)
  | m + 1, z0, zNext, .succ hPrev hLast, co, hCoWF, st0, hwf0, hss0, hz0 => by
    rcases stepChain_lurkStepBodyRel_sound hPrev co hCoWF st0 hwf0 hss0 hz0 with
      ⟨co1, hext1, hCoWF1, k, hk, stK, hwfK, hssK, hstepsK, hcolK⟩ |
      ⟨co1, hext1, hCoWF1, stMid, hwfM, hssM, hstepsM, hzMid⟩ |
      ⟨co1, hext1, hCoWF1, k, hk, stK, hwfK, hssK, hstepsK, hopK⟩
    · exact Or.inl ⟨co1, hext1, hCoWF1, k, Nat.lt_succ_of_lt hk, stK, hwfK, hssK, hstepsK, hcolK⟩
    · rcases hLast with ⟨H', proj', n, zInW, env, hzInW, hc, hout⟩
      have hzInEq : evalShape (In := Vec 6) env zInW = Lang.encodeState stMid := hzInW.trans hzMid
      rcases lurkStepBody_sound_queries proj' co1 hCoWF1 n env zInW stMid hwfM hssM hzInEq hc with
        hcol | ⟨co2, hext12, hCoWF2, stEnd, hwfE, hssE, hstepE, hzE⟩ | hop
      · exact Or.inl ⟨co1, hext1, hCoWF1, m, Nat.lt_succ_self m, stMid, hwfM, hssM, hstepsM,
          ⟨H', proj', n, zInW, env, hc, hcol⟩⟩
      · exact Or.inr (Or.inl ⟨co2, LurkProofs.Lang.OracleExtends.trans hext1 hext12, hCoWF2,
          stEnd, hwfE, hssE,
          cek_steps_trans (LurkProofs.Lang.CEK.Steps.mono hext12 hstepsM)
            (Lang.CEK.Steps.step hstepE (Lang.CEK.Steps.refl stEnd)),
          hout.symm.trans hzE⟩)
      · exact Or.inr (Or.inr ⟨co1, hext1, hCoWF1, m, Nat.lt_succ_self m, stMid, hwfM, hssM,
          hstepsM, hop⟩)
    · exact Or.inr (Or.inr ⟨co1, hext1, hCoWF1, k, Nat.lt_succ_of_lt hk, stK, hwfK, hssK,
        hstepsK, hopK⟩)

/-- **End-to-end Lurk-in-Nova CEK Soundness (`lurkMultiStepCircuit rc`, `verify`)**:
an accepting `RecursiveSNARK.verify` on `lurkMultiStepCircuit rc` starting at `encodeState st0`
implies either a concrete Nova IVC hash collision, a concrete finite-query Lurk Poseidon collision,
a valid `(numCycles * rc)`-step CEK trace `CEK.Steps co' (numCycles * rc) st0 stEnd`, or an
uncovered lazy opaque compound opening. -/
theorem lurkMultiStep_nova_verify_sound_cek (rc : Nat)
    {pp : Lurk.Nova.PublicParams 6 Store}
    (hComp : Lurk.Nova.CompiledPublicParams (lurkMultiStepCircuit rc) pp)
    (ext : Lurk.Nova.NIFSExtractor pp)
    (co : Lang.CommOracle) (hCoWF : CommOracle.WellFormed co)
    {snark : Lurk.Nova.RecursiveSNARK 6} {numCycles : Nat}
    {st0 : Lang.State} {zi : Vector VestaFp 6}
    (hwf0 : State.WellFormed st0) (hss0 : State.ShortSyms st0)
    (hver : snark.verify pp numCycles (Lang.encodeState st0) = .ok zi) :
    NovaIVCHashCollision numCycles ∨
    (∃ co' : Lang.CommOracle, LurkProofs.Lang.OracleExtends co co' ∧
      CommOracle.WellFormed co' ∧
      ∃ k < numCycles * rc, ∃ stK : Lang.State, State.WellFormed stK ∧ State.ShortSyms stK ∧
        Lang.CEK.Steps co' k st0 stK ∧ LurkMultiStepWitnessCollision rc co' stK) ∨
    (∃ co' : Lang.CommOracle, LurkProofs.Lang.OracleExtends co co' ∧
      CommOracle.WellFormed co' ∧
      ∃ stEnd : Lang.State, State.WellFormed stEnd ∧ State.ShortSyms stEnd ∧
        Lang.CEK.Steps co' (numCycles * rc) st0 stEnd ∧ zi = Lang.encodeState stEnd) ∨
    (∃ co' : Lang.CommOracle, LurkProofs.Lang.OracleExtends co co' ∧
      CommOracle.WellFormed co' ∧
      ∃ k < numCycles * rc, ∃ stK : Lang.State, State.WellFormed stK ∧ State.ShortSyms stK ∧
        Lang.CEK.Steps co' k st0 stK ∧ StepOpensOpaqueCompound co' stK) := by
  match Lurk.Nova.RecursiveSNARK.verify_sound hComp (lurkMultiStepCircuit_lawful co hCoWF rc)
      ext hver trivial (fun _ _ _ _ => trivial) with
  | .valid hChain =>
    exact Or.inr (stepChain_lurkMultiStepBodyRel_sound rc hChain co hCoWF st0 hwf0 hss0 rfl)
  | .primaryCollision idx hidx a b hcoll =>
    exact Or.inl (Or.inl ⟨idx, a, b, hidx, hcoll⟩)
  | .secondaryCollision idx hidx a b hcoll =>
    exact Or.inl (Or.inr ⟨idx, a, b, hidx, hcoll⟩)

/-- **End-to-end Lurk-in-Nova CEK Soundness (`lurkMultiStepCircuit rc`, `verifyChecked`)**. -/
theorem lurkMultiStep_nova_verifyChecked_sound_cek (rc : Nat)
    {pp : Lurk.Nova.PublicParams 6 Store}
    (hComp : Lurk.Nova.CompiledPublicParams (lurkMultiStepCircuit rc) pp)
    (ext : Lurk.Nova.NIFSExtractor pp)
    (co : Lang.CommOracle) (hCoWF : CommOracle.WellFormed co)
    {snark : Lurk.Nova.RecursiveSNARK 6} {numCycles : Nat}
    {st0 : Lang.State} {zi : Vector VestaFp 6}
    (hwf0 : State.WellFormed st0) (hss0 : State.ShortSyms st0)
    (hver : snark.verifyChecked pp numCycles (Lang.encodeState st0) = .ok zi) :
    NovaIVCHashCollision numCycles ∨
    (∃ co' : Lang.CommOracle, LurkProofs.Lang.OracleExtends co co' ∧
      CommOracle.WellFormed co' ∧
      ∃ k < numCycles * rc, ∃ stK : Lang.State, State.WellFormed stK ∧ State.ShortSyms stK ∧
        Lang.CEK.Steps co' k st0 stK ∧ LurkMultiStepWitnessCollision rc co' stK) ∨
    (∃ co' : Lang.CommOracle, LurkProofs.Lang.OracleExtends co co' ∧
      CommOracle.WellFormed co' ∧
      ∃ stEnd : Lang.State, State.WellFormed stEnd ∧ State.ShortSyms stEnd ∧
        Lang.CEK.Steps co' (numCycles * rc) st0 stEnd ∧ zi = Lang.encodeState stEnd) ∨
    (∃ co' : Lang.CommOracle, LurkProofs.Lang.OracleExtends co co' ∧
      CommOracle.WellFormed co' ∧
      ∃ k < numCycles * rc, ∃ stK : Lang.State, State.WellFormed stK ∧ State.ShortSyms stK ∧
        Lang.CEK.Steps co' k st0 stK ∧ StepOpensOpaqueCompound co' stK) := by
  have ⟨_, hvp, hzi⟩ := (Lurk.Nova.RecursiveSNARK.verifyChecked_eq_ok_iff ..).mp hver
  exact lurkMultiStep_nova_verify_sound_cek rc hComp ext co hCoWF hwf0 hss0
    ((Lurk.Nova.RecursiveSNARK.verify_eq_ok_iff ..).mpr ⟨hvp, hzi⟩)

/-- **End-to-end Lurk-in-Nova CEK Soundness (`lurkStepCircuit`, `rc = 1`, `verify`)**. -/
theorem lurkStep_nova_verify_sound_cek
    {pp : Lurk.Nova.PublicParams 6 Store}
    (hComp : Lurk.Nova.CompiledPublicParams lurkStepCircuit pp)
    (ext : Lurk.Nova.NIFSExtractor pp)
    (co : Lang.CommOracle) (hCoWF : CommOracle.WellFormed co)
    {snark : Lurk.Nova.RecursiveSNARK 6} {numCycles : Nat}
    {st0 : Lang.State} {zi : Vector VestaFp 6}
    (hwf0 : State.WellFormed st0) (hss0 : State.ShortSyms st0)
    (hver : snark.verify pp numCycles (Lang.encodeState st0) = .ok zi) :
    NovaIVCHashCollision numCycles ∨
    (∃ co' : Lang.CommOracle, LurkProofs.Lang.OracleExtends co co' ∧
      CommOracle.WellFormed co' ∧
      ∃ k < numCycles, ∃ stK : Lang.State, State.WellFormed stK ∧ State.ShortSyms stK ∧
        Lang.CEK.Steps co' k st0 stK ∧ LurkStepWitnessCollision co' stK) ∨
    (∃ co' : Lang.CommOracle, LurkProofs.Lang.OracleExtends co co' ∧
      CommOracle.WellFormed co' ∧
      ∃ stEnd : Lang.State, State.WellFormed stEnd ∧ State.ShortSyms stEnd ∧
        Lang.CEK.Steps co' numCycles st0 stEnd ∧ zi = Lang.encodeState stEnd) ∨
    (∃ co' : Lang.CommOracle, LurkProofs.Lang.OracleExtends co co' ∧
      CommOracle.WellFormed co' ∧
      ∃ k < numCycles, ∃ stK : Lang.State, State.WellFormed stK ∧ State.ShortSyms stK ∧
        Lang.CEK.Steps co' k st0 stK ∧ StepOpensOpaqueCompound co' stK) := by
  match Lurk.Nova.RecursiveSNARK.verify_sound hComp (lurkStepCircuit_lawful co hCoWF)
      ext hver trivial (fun _ _ _ _ => trivial) with
  | .valid hChain =>
    exact Or.inr (stepChain_lurkStepBodyRel_sound hChain co hCoWF st0 hwf0 hss0 rfl)
  | .primaryCollision idx hidx a b hcoll =>
    exact Or.inl (Or.inl ⟨idx, a, b, hidx, hcoll⟩)
  | .secondaryCollision idx hidx a b hcoll =>
    exact Or.inl (Or.inr ⟨idx, a, b, hidx, hcoll⟩)

/-- **End-to-end Lurk-in-Nova CEK Soundness (`lurkStepCircuit`, `rc = 1`, `verifyChecked`)**. -/
theorem lurkStep_nova_verifyChecked_sound_cek
    {pp : Lurk.Nova.PublicParams 6 Store}
    (hComp : Lurk.Nova.CompiledPublicParams lurkStepCircuit pp)
    (ext : Lurk.Nova.NIFSExtractor pp)
    (co : Lang.CommOracle) (hCoWF : CommOracle.WellFormed co)
    {snark : Lurk.Nova.RecursiveSNARK 6} {numCycles : Nat}
    {st0 : Lang.State} {zi : Vector VestaFp 6}
    (hwf0 : State.WellFormed st0) (hss0 : State.ShortSyms st0)
    (hver : snark.verifyChecked pp numCycles (Lang.encodeState st0) = .ok zi) :
    NovaIVCHashCollision numCycles ∨
    (∃ co' : Lang.CommOracle, LurkProofs.Lang.OracleExtends co co' ∧
      CommOracle.WellFormed co' ∧
      ∃ k < numCycles, ∃ stK : Lang.State, State.WellFormed stK ∧ State.ShortSyms stK ∧
        Lang.CEK.Steps co' k st0 stK ∧ LurkStepWitnessCollision co' stK) ∨
    (∃ co' : Lang.CommOracle, LurkProofs.Lang.OracleExtends co co' ∧
      CommOracle.WellFormed co' ∧
      ∃ stEnd : Lang.State, State.WellFormed stEnd ∧ State.ShortSyms stEnd ∧
        Lang.CEK.Steps co' numCycles st0 stEnd ∧ zi = Lang.encodeState stEnd) ∨
    (∃ co' : Lang.CommOracle, LurkProofs.Lang.OracleExtends co co' ∧
      CommOracle.WellFormed co' ∧
      ∃ k < numCycles, ∃ stK : Lang.State, State.WellFormed stK ∧ State.ShortSyms stK ∧
        Lang.CEK.Steps co' k st0 stK ∧ StepOpensOpaqueCompound co' stK) := by
  have ⟨_, hvp, hzi⟩ := (Lurk.Nova.RecursiveSNARK.verifyChecked_eq_ok_iff ..).mp hver
  exact lurkStep_nova_verify_sound_cek hComp ext co hCoWF hwf0 hss0
    ((Lurk.Nova.RecursiveSNARK.verify_eq_ok_iff ..).mpr ⟨hvp, hzi⟩)

/-! ### Unpacking `Lurk.VM.verifyClaim` / `verifyErrorClaim` (`AUD-29`, `AUD-32`) -/

private theorem verifyClaim_unpack {pp : Lurk.Nova.PublicParams 6 Store}
    {proof : LurkProof} {expr : Lang.Expr} {v : Lang.Val}
    (h : Lurk.VM.verifyClaim pp proof expr v = true) :
    Lang.Expr.WellFormed expr ∧ Expr.ShortSyms expr ∧
    Lang.Val.WellFormed v ∧ Val.ShortSyms v ∧
    proof.z0 = Lang.encodeState (Lang.State.init expr) ∧
    proof.zOut = encodeTerminalState v ∧
    proof.snark.verify pp proof.numCycles (Lang.encodeState (Lang.State.init expr)) =
      .ok (encodeTerminalState v) := by
  unfold Lurk.VM.verifyClaim at h
  cases h1 : expr.isWellFormed <;> simp [h1] at h
  cases h2 : expr.hasShortSyms <;> simp [h2] at h
  cases h3 : v.isWellFormed <;> simp [h3] at h
  cases h4 : v.hasShortSyms <;> simp [h4] at h
  rcases h with ⟨⟨hz0, hzOut⟩, hver⟩
  cases hsn : proof.snark.verify pp proof.numCycles (Lang.encodeState (Lang.State.init expr)) with
  | error _ => rw [hsn] at hver; cases hver
  | ok zi =>
    rw [hsn] at hver
    have hzi : zi = encodeTerminalState v := beq_iff_eq.mp hver
    subst hzi
    exact ⟨(expr_isWellFormed_eq_true_iff expr).mp h1,
           (expr_hasShortSyms_eq_true_iff expr).mp h2,
           (val_isWellFormed_eq_true_iff v).mp h3,
           (val_hasShortSyms_eq_true_iff v).mp h4,
           hz0, hzOut, rfl⟩

private theorem verifyClaimChecked_unpack {pp : Lurk.Nova.PublicParams 6 Store}
    {proof : LurkProof} {expr : Lang.Expr} {v : Lang.Val}
    (h : Lurk.VM.verifyClaimChecked pp proof expr v = .ok ()) :
    Lang.Expr.WellFormed expr ∧ Expr.ShortSyms expr ∧
    Lang.Val.WellFormed v ∧ Val.ShortSyms v ∧
    proof.z0 = Lang.encodeState (Lang.State.init expr) ∧
    proof.zOut = encodeTerminalState v ∧
    proof.snark.verifyChecked pp proof.numCycles (Lang.encodeState (Lang.State.init expr)) =
      .ok (encodeTerminalState v) := by
  unfold Lurk.VM.verifyClaimChecked at h
  cases h1 : expr.isWellFormed
  · simp [h1, throw, throwThe, MonadExceptOf.throw, bind, Except.bind] at h
  · simp only [h1, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h
    cases h2 : expr.hasShortSyms
    · simp [h2, throw, throwThe, MonadExceptOf.throw, bind, Except.bind] at h
    · simp only [h2, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h
      cases h3 : v.isWellFormed
      · simp [h3, throw, throwThe, MonadExceptOf.throw, bind, Except.bind] at h
      · simp only [h3, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h
        cases h4 : v.hasShortSyms
        · simp [h4, throw, throwThe, MonadExceptOf.throw, bind, Except.bind] at h
        · simp only [h4, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h
          cases h5 : (proof.z0 == Lang.encodeState (Lang.State.init expr))
          · simp [h5, bne, throw, throwThe, MonadExceptOf.throw, bind, Except.bind] at h
          · simp only [h5, bne, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h
            cases h6 : (proof.zOut == encodeTerminalState v)
            · simp [h6, throw, throwThe, MonadExceptOf.throw, bind, Except.bind] at h
            · simp only [h6, Bool.not_true, Bool.false_eq_true, ↓reduceIte, bind, Except.bind] at h
              cases hsn : proof.snark.verifyChecked pp proof.numCycles
                  (Lang.encodeState (Lang.State.init expr)) with
              | error e => rw [hsn] at h; cases h
              | ok zi =>
                rw [hsn] at h
                cases h7 : (zi == encodeTerminalState v)
                · simp [h7, throw, throwThe, MonadExceptOf.throw] at h
                · have hzi : zi = encodeTerminalState v := beq_iff_eq.mp h7
                  subst hzi
                  exact ⟨(expr_isWellFormed_eq_true_iff expr).mp h1,
                         (expr_hasShortSyms_eq_true_iff expr).mp h2,
                         (val_isWellFormed_eq_true_iff v).mp h3,
                         (val_hasShortSyms_eq_true_iff v).mp h4,
                         beq_iff_eq.mp h5, beq_iff_eq.mp h6, rfl⟩

private theorem verifyErrorClaim_unpack {pp : Lurk.Nova.PublicParams 6 Store}
    {proof : LurkProof} {expr : Lang.Expr}
    (h : Lurk.VM.verifyErrorClaim pp proof expr = true) :
    Lang.Expr.WellFormed expr ∧ Expr.ShortSyms expr ∧
    proof.z0 = Lang.encodeState (Lang.State.init expr) ∧
    proof.zOut = Lang.encodeState Lang.State.errorState ∧
    proof.snark.verify pp proof.numCycles (Lang.encodeState (Lang.State.init expr)) =
      .ok (Lang.encodeState Lang.State.errorState) := by
  unfold Lurk.VM.verifyErrorClaim at h
  cases h1 : expr.isWellFormed <;> simp [h1] at h
  cases h2 : expr.hasShortSyms <;> simp [h2] at h
  rcases h with ⟨⟨hz0, hzOut⟩, hver⟩
  cases hsn : proof.snark.verify pp proof.numCycles (Lang.encodeState (Lang.State.init expr)) with
  | error _ => rw [hsn] at hver; cases hver
  | ok zi =>
    rw [hsn] at hver
    have hzi : zi = Lang.encodeState Lang.State.errorState := beq_iff_eq.mp hver
    subst hzi
    exact ⟨(expr_isWellFormed_eq_true_iff expr).mp h1,
           (expr_hasShortSyms_eq_true_iff expr).mp h2,
           hz0, hzOut, rfl⟩

private theorem verifyErrorClaimChecked_unpack {pp : Lurk.Nova.PublicParams 6 Store}
    {proof : LurkProof} {expr : Lang.Expr}
    (h : Lurk.VM.verifyErrorClaimChecked pp proof expr = .ok ()) :
    Lang.Expr.WellFormed expr ∧ Expr.ShortSyms expr ∧
    proof.z0 = Lang.encodeState (Lang.State.init expr) ∧
    proof.zOut = Lang.encodeState Lang.State.errorState ∧
    proof.snark.verifyChecked pp proof.numCycles (Lang.encodeState (Lang.State.init expr)) =
      .ok (Lang.encodeState Lang.State.errorState) := by
  unfold Lurk.VM.verifyErrorClaimChecked at h
  cases h1 : expr.isWellFormed
  · simp [h1, throw, throwThe, MonadExceptOf.throw, bind, Except.bind] at h
  · simp only [h1, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h
    cases h2 : expr.hasShortSyms
    · simp [h2, throw, throwThe, MonadExceptOf.throw, bind, Except.bind] at h
    · simp only [h2, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h
      cases h3 : (proof.z0 == Lang.encodeState (Lang.State.init expr))
      · simp [h3, bne, throw, throwThe, MonadExceptOf.throw, bind, Except.bind] at h
      · simp only [h3, bne, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h
        cases h4 : (proof.zOut == Lang.encodeState Lang.State.errorState)
        · simp [h4, throw, throwThe, MonadExceptOf.throw, bind, Except.bind] at h
        · simp only [h4, Bool.not_true, Bool.false_eq_true, ↓reduceIte, bind, Except.bind] at h
          cases hsn : proof.snark.verifyChecked pp proof.numCycles
              (Lang.encodeState (Lang.State.init expr)) with
          | error e => rw [hsn] at h; cases h
          | ok zi =>
            rw [hsn] at h
            cases h5 : (zi == Lang.encodeState Lang.State.errorState)
            · simp [h5, throw, throwThe, MonadExceptOf.throw] at h
            · have hzi : zi = Lang.encodeState Lang.State.errorState := beq_iff_eq.mp h5
              subst hzi
              exact ⟨(expr_isWellFormed_eq_true_iff expr).mp h1,
                     (expr_hasShortSyms_eq_true_iff expr).mp h2,
                     beq_iff_eq.mp h3, beq_iff_eq.mp h4, rfl⟩

private theorem contIsInner_ne_terminal {k : Lang.Cont} (h : LurkProofs.Lang.ContIsInner k) :
    k ≠ .terminal := by
  intro heq; subst heq; exact h

private theorem cek_steps_terminal_has_val' {co : Lang.CommOracle} {N : Nat} {s1 s2 : Lang.State}
    (hvalid : LurkProofs.Lang.ContValid s1.cont)
    (hTerm : s1.cont = .terminal → ∃ v, s1.control = .expr (.val v))
    (hsteps : Lang.CEK.Steps co N s1 s2) :
    s2.cont = .terminal → ∃ v, s2.control = .expr (.val v) := by
  induction hsteps with
  | refl => exact hTerm
  | @step n sa sb sc hstep _ ih =>
    have hvalid' : LurkProofs.Lang.ContValid sb.cont := by
      rcases sa with ⟨ctrl, sEnv, k⟩
      rcases hvalid with rfl | rfl | hinner
      · simp [Lang.CEK.step?] at hstep; subst hstep; exact Or.inl rfl
      · simp [Lang.CEK.step?] at hstep; subst hstep; exact Or.inr (Or.inl rfl)
      · cases ctrl with
        | expr e =>
          cases e with
          | val v =>
            cases k with
            | terminal => exact False.elim hinner
            | error => exact False.elim hinner
            | outermost => simp only [Lang.CEK.step?] at hstep; cases hstep; exact Or.inl rfl
            | arg _ _ _ => simp only [Lang.CEK.step?] at hstep; cases hstep; exact Or.inr (Or.inr hinner)
            | func fv _ =>
              cases fv with
              | closure _ _ | recClosure _ _ =>
                simp only [Lang.CEK.step?] at hstep; cases hstep; exact Or.inr (Or.inr hinner)
              | _ => simp only [Lang.CEK.step?] at hstep; cases hstep; exact Or.inr (Or.inl rfl)
            | let_ _ _ _ => simp only [Lang.CEK.step?] at hstep; cases hstep; exact Or.inr (Or.inr hinner)
            | if_ _ _ _ _ =>
              simp only [Lang.CEK.step?] at hstep
              split at hstep <;> (cases hstep; exact Or.inr (Or.inr hinner))
            | unop op _ =>
              simp only [Lang.CEK.step?] at hstep
              cases hop : Lang.evalOp1 co op v <;> rw [hop] at hstep <;> cases hstep
              · exact Or.inr (Or.inr hinner)
              · exact Or.inr (Or.inl rfl)
            | binop1 _ _ _ _ => simp only [Lang.CEK.step?] at hstep; cases hstep; exact Or.inr (Or.inr hinner)
            | binop2 op v1 _ =>
              simp only [Lang.CEK.step?] at hstep
              cases hop : Lang.evalOp2 op v1 v <;> rw [hop] at hstep <;> cases hstep
              · exact Or.inr (Or.inr hinner)
              · exact Or.inr (Or.inl rfl)
            | lookup _ _ => simp only [Lang.CEK.step?] at hstep; cases hstep; exact Or.inr (Or.inl rfl)
          | var _ =>
            cases k with
            | terminal => exact False.elim hinner
            | error => exact False.elim hinner
            | _ =>
              simp only [Lang.CEK.step?] at hstep
              split at hstep <;> cases hstep
              · exact Or.inr (Or.inr hinner)
              · exact Or.inr (Or.inr hinner)
              · exact Or.inr (Or.inr hinner)
              · exact Or.inr (Or.inr hinner)
              · exact Or.inr (Or.inr hinner)
              · exact Or.inr (Or.inl rfl)
          | lam _ | letrec _ _ | app _ _ | let_ _ _ | if_ _ _ _ | unop _ _ | binop _ _ _ =>
            cases k with
            | terminal => exact False.elim hinner
            | error => exact False.elim hinner
            | _ => simp only [Lang.CEK.step?] at hstep; cases hstep; exact Or.inr (Or.inr hinner)
        | lookup _ =>
          cases k with
          | terminal => exact False.elim hinner
          | error => exact False.elim hinner
          | lookup _ _ =>
            simp only [Lang.CEK.step?] at hstep
            split at hstep <;> cases hstep
            · exact Or.inr (Or.inr hinner)
            · exact Or.inr (Or.inr hinner)
            · exact Or.inr (Or.inr hinner)
            · exact Or.inr (Or.inr hinner)
            · exact Or.inr (Or.inr hinner)
            · exact Or.inr (Or.inl rfl)
          | _ => simp only [Lang.CEK.step?] at hstep; cases hstep; exact Or.inr (Or.inl rfl)
    have hTerm' : sb.cont = .terminal → ∃ v, sb.control = .expr (.val v) := by
      intro hsbT
      rcases sa with ⟨ctrl, sEnv, k⟩
      rcases hvalid with rfl | rfl | hinner
      · simp [Lang.CEK.step?] at hstep; subst hstep; exact hTerm rfl
      · simp [Lang.CEK.step?] at hstep; subst hstep; cases hsbT
      · cases ctrl with
        | expr e =>
          cases e with
          | val v =>
            cases k with
            | terminal => exact False.elim hinner
            | error => exact False.elim hinner
            | outermost => simp only [Lang.CEK.step?] at hstep; cases hstep; exact ⟨v, rfl⟩
            | arg _ _ _ => simp only [Lang.CEK.step?] at hstep; cases hstep; cases hsbT
            | func fv k' =>
              cases fv with
              | closure _ _ | recClosure _ _ =>
                simp only [Lang.CEK.step?] at hstep; cases hstep
                exact absurd hsbT (contIsInner_ne_terminal hinner)
              | _ => simp only [Lang.CEK.step?] at hstep; cases hstep; cases hsbT
            | let_ _ _ k' =>
              simp only [Lang.CEK.step?] at hstep; cases hstep
              exact absurd hsbT (contIsInner_ne_terminal hinner)
            | if_ _ _ _ k' =>
              simp only [Lang.CEK.step?] at hstep
              split at hstep <;> (cases hstep; exact absurd hsbT (contIsInner_ne_terminal hinner))
            | unop op k' =>
              simp only [Lang.CEK.step?] at hstep
              cases hop : Lang.evalOp1 co op v <;> rw [hop] at hstep <;> cases hstep
              · exact absurd hsbT (contIsInner_ne_terminal hinner)
              · cases hsbT
            | binop1 _ _ _ _ => simp only [Lang.CEK.step?] at hstep; cases hstep; cases hsbT
            | binop2 op v1 k' =>
              simp only [Lang.CEK.step?] at hstep
              cases hop : Lang.evalOp2 op v1 v <;> rw [hop] at hstep <;> cases hstep
              · exact absurd hsbT (contIsInner_ne_terminal hinner)
              · cases hsbT
            | lookup _ _ => simp only [Lang.CEK.step?] at hstep; cases hstep; cases hsbT
          | var _ =>
            cases k with
            | terminal => exact False.elim hinner
            | error => exact False.elim hinner
            | _ =>
              simp only [Lang.CEK.step?] at hstep
              split at hstep <;> cases hstep
              · exact absurd hsbT (contIsInner_ne_terminal hinner)
              · exact absurd hsbT (contIsInner_ne_terminal hinner)
              · exact absurd hsbT (contIsInner_ne_terminal hinner)
              · exact absurd hsbT (contIsInner_ne_terminal hinner)
              · cases hsbT
              · cases hsbT
          | lam _ | letrec _ _ =>
            cases k with
            | terminal => exact False.elim hinner
            | error => exact False.elim hinner
            | _ =>
              simp only [Lang.CEK.step?] at hstep; cases hstep
              exact absurd hsbT (contIsInner_ne_terminal hinner)
          | app _ _ | let_ _ _ | if_ _ _ _ | unop _ _ | binop _ _ _ =>
            cases k with
            | terminal => exact False.elim hinner
            | error => exact False.elim hinner
            | _ => simp only [Lang.CEK.step?] at hstep; cases hstep; cases hsbT
        | lookup _ =>
          cases k with
          | terminal => exact False.elim hinner
          | error => exact False.elim hinner
          | lookup _ origCont =>
            simp only [Lang.CEK.step?] at hstep
            split at hstep <;> cases hstep
            · exact absurd hsbT (contIsInner_ne_terminal hinner)
            · exact absurd hsbT (contIsInner_ne_terminal hinner)
            · exact absurd hsbT (contIsInner_ne_terminal hinner)
            · exact absurd hsbT (contIsInner_ne_terminal hinner)
            · cases hsbT
            · cases hsbT
          | _ => simp only [Lang.CEK.step?] at hstep; cases hstep; cases hsbT
    exact ih hvalid' hTerm'

/-- Helper converting a terminal CEK state matching `encodeTerminalState v` into either
`BigStep co' [] expr (.val v)` or a finite-query collision on `valQueries vActual ++ valQueries v`. -/
private theorem cek_terminal_matches_claimed_val {co' : Lang.CommOracle} {steps : Nat}
    {expr : Lang.Expr} {v : Lang.Val} {stEnd : Lang.State}
    (hvWF : Lang.Val.WellFormed v) (hvSS : Val.ShortSyms v)
    (hwfE : State.WellFormed stEnd) (hssE : State.ShortSyms stEnd)
    (hsteps : Lang.CEK.Steps co' steps (Lang.State.init expr) stEnd)
    (hz : encodeTerminalState v = Lang.encodeState stEnd) :
    LurkProofs.Lang.BigStep co' [] expr (.val v) ∨
    (∃ vActual : Lang.Val, Lang.Val.WellFormed vActual ∧ Val.ShortSyms vActual ∧
      LurkProofs.Lang.BigStep co' [] expr (.val vActual) ∧
      HasLane1Collision (valQueries vActual ++ valQueries v)) := by
  have heqVec : Lang.encodeState stEnd =
      #v[(Lang.encodeVal v).tag, (Lang.encodeVal v).hash, Tag.envEmpty, 0, Tag.terminal, 0] := by
    simpa [encodeTerminalState, Lang.encodeState, Lang.encodeControl, Lang.encodeExpr,
      Lang.encodeEnv, Lang.encodeCont, envEmptyPtr, terminalPtr] using hz.symm
  have hcontEq : Lang.encodeCont stEnd.cont = ⟨Tag.terminal, 0⟩ := by
    have h4 := congrArg (fun w : Vector VestaFp 6 => w[4]) heqVec
    have h5 := congrArg (fun w : Vector VestaFp 6 => w[5]) heqVec
    cases hk : Lang.encodeCont stEnd.cont
    simp only [Lang.encodeState, hk] at h4 h5
    congr
  have henvEq : Lang.encodeEnv stEnd.env = ⟨Tag.envEmpty, 0⟩ := by
    have h2 := congrArg (fun w : Vector VestaFp 6 => w[2]) heqVec
    have h3 := congrArg (fun w : Vector VestaFp 6 => w[3]) heqVec
    cases he : Lang.encodeEnv stEnd.env
    simp only [Lang.encodeState, he] at h2 h3
    congr
  have hkTerm : stEnd.cont = .terminal := (encodeCont_eq_terminal hcontEq).1
  have henvNil : stEnd.env = [] := (encodeEnv_eq_empty henvEq).1
  obtain ⟨vActual, hvCtrl⟩ := cek_steps_terminal_has_val' (s1 := Lang.State.init expr)
    (Or.inr (Or.inr trivial)) (fun h => by cases h) hsteps hkTerm
  have hstEq : stEnd = ⟨.expr (.val vActual), [], .terminal⟩ := by
    cases stEnd; simp only at hvCtrl henvNil hkTerm; subst hvCtrl henvNil hkTerm; rfl
  subst hstEq
  have hvPtrEq : Lang.encodeVal vActual = Lang.encodeVal v := by
    have h0 := congrArg (fun w : Vector VestaFp 6 => w[0]) heqVec
    have h1 := congrArg (fun w : Vector VestaFp 6 => w[1]) heqVec
    cases h1p : Lang.encodeVal vActual; cases h2p : Lang.encodeVal v
    simp only [Lang.encodeState, Lang.encodeControl, Lang.encodeExpr, h1p, h2p] at h0 h1
    congr
  have hbig : LurkProofs.Lang.BigStep co' [] expr (.val vActual) :=
    LurkProofs.Lang.BigStep.ofCEK_val hsteps
  rcases encodeVal_eq_imp_eq_or_collision hwfE.1 hvWF hssE.1 hvSS hvPtrEq with
    rfl | hcol
  · exact Or.inl hbig
  · exact Or.inr ⟨vActual, hwfE.1, hssE.1, hbig, hcol⟩

/-- **End-to-End Lurk-in-Nova Value Claim Soundness (`lurkMultiStepCircuit rc`, `verifyClaim`)**:
if `Lurk.VM.verifyClaim pp proof expr v = true` under compiled `PublicParams` for
`lurkMultiStepCircuit rc` and a NIFS extractor `ext`, then `expr` and `v` are automatically
well-formed with short symbols (`AUD-32`) and EITHER:
1. a concrete Nova Primary/Secondary IVC hash collision occurs at some cycle `1 ≤ idx ≤ proof.numCycles`,
2. a concrete finite-query Lurk Poseidon lane-1 collision occurs during evaluation or between
   `valQueries vActual ++ valQueries v`,
3. there exists a valid monotonic `CommOracle` extension `co'` with **`BigStep co' [] expr (.val v)`**, or
4. an uncovered lazy opaque compound opening occurs at some step `< proof.numCycles * rc`. -/
theorem lurkMultiStep_verifyClaim_sound (rc : Nat)
    {pp : Lurk.Nova.PublicParams 6 Store}
    (hComp : Lurk.Nova.CompiledPublicParams (lurkMultiStepCircuit rc) pp)
    (ext : Lurk.Nova.NIFSExtractor pp)
    (co : Lang.CommOracle) (hCoWF : CommOracle.WellFormed co)
    {proof : LurkProof} {expr : Lang.Expr} {v : Lang.Val}
    (hclaim : Lurk.VM.verifyClaim pp proof expr v = true) :
    NovaIVCHashCollision proof.numCycles ∨
    (∃ co' : Lang.CommOracle, LurkProofs.Lang.OracleExtends co co' ∧
      CommOracle.WellFormed co' ∧
      ∃ k < proof.numCycles * rc, ∃ stK : Lang.State, State.WellFormed stK ∧ State.ShortSyms stK ∧
        Lang.CEK.Steps co' k (Lang.State.init expr) stK ∧
        LurkMultiStepWitnessCollision rc co' stK) ∨
    (∃ co' : Lang.CommOracle, LurkProofs.Lang.OracleExtends co co' ∧
      CommOracle.WellFormed co' ∧
      ∃ vActual : Lang.Val, Lang.Val.WellFormed vActual ∧ Val.ShortSyms vActual ∧
        LurkProofs.Lang.BigStep co' [] expr (.val vActual) ∧
        HasLane1Collision (valQueries vActual ++ valQueries v)) ∨
    (∃ co' : Lang.CommOracle, LurkProofs.Lang.OracleExtends co co' ∧
      CommOracle.WellFormed co' ∧ LurkProofs.Lang.BigStep co' [] expr (.val v)) ∨
    (∃ co' : Lang.CommOracle, LurkProofs.Lang.OracleExtends co co' ∧
      CommOracle.WellFormed co' ∧
      ∃ k < proof.numCycles * rc, ∃ stK : Lang.State, State.WellFormed stK ∧ State.ShortSyms stK ∧
        Lang.CEK.Steps co' k (Lang.State.init expr) stK ∧ StepOpensOpaqueCompound co' stK) := by
  obtain ⟨heWF, heSS, hvWF, hvSS, _, _, hsn⟩ := verifyClaim_unpack hclaim
  rcases lurkMultiStep_nova_verify_sound_cek rc hComp ext co hCoWF
      (⟨heWF, trivial, trivial⟩ : State.WellFormed (Lang.State.init expr))
      (⟨heSS, trivial, trivial⟩ : State.ShortSyms (Lang.State.init expr)) hsn with
    hNova | hLurkCol | ⟨co', hext, hCoWF', stEnd, hwfE, hssE, hsteps, hzE⟩ | hop
  · exact Or.inl hNova
  · exact Or.inr (Or.inl hLurkCol)
  · rcases cek_terminal_matches_claimed_val hvWF hvSS hwfE hssE hsteps hzE with hbig | hvalCol
    · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨co', hext, hCoWF', hbig⟩)))
    · exact Or.inr (Or.inr (Or.inl ⟨co', hext, hCoWF', hvalCol⟩))
  · exact Or.inr (Or.inr (Or.inr (Or.inr hop)))

/-- **End-to-End Lurk-in-Nova Value Claim Soundness (`lurkMultiStepCircuit rc`, `verifyClaimChecked`)**. -/
theorem lurkMultiStep_verifyClaimChecked_sound (rc : Nat)
    {pp : Lurk.Nova.PublicParams 6 Store}
    (hComp : Lurk.Nova.CompiledPublicParams (lurkMultiStepCircuit rc) pp)
    (ext : Lurk.Nova.NIFSExtractor pp)
    (co : Lang.CommOracle) (hCoWF : CommOracle.WellFormed co)
    {proof : LurkProof} {expr : Lang.Expr} {v : Lang.Val}
    (hclaim : Lurk.VM.verifyClaimChecked pp proof expr v = .ok ()) :
    NovaIVCHashCollision proof.numCycles ∨
    (∃ co' : Lang.CommOracle, LurkProofs.Lang.OracleExtends co co' ∧
      CommOracle.WellFormed co' ∧
      ∃ k < proof.numCycles * rc, ∃ stK : Lang.State, State.WellFormed stK ∧ State.ShortSyms stK ∧
        Lang.CEK.Steps co' k (Lang.State.init expr) stK ∧
        LurkMultiStepWitnessCollision rc co' stK) ∨
    (∃ co' : Lang.CommOracle, LurkProofs.Lang.OracleExtends co co' ∧
      CommOracle.WellFormed co' ∧
      ∃ vActual : Lang.Val, Lang.Val.WellFormed vActual ∧ Val.ShortSyms vActual ∧
        LurkProofs.Lang.BigStep co' [] expr (.val vActual) ∧
        HasLane1Collision (valQueries vActual ++ valQueries v)) ∨
    (∃ co' : Lang.CommOracle, LurkProofs.Lang.OracleExtends co co' ∧
      CommOracle.WellFormed co' ∧ LurkProofs.Lang.BigStep co' [] expr (.val v)) ∨
    (∃ co' : Lang.CommOracle, LurkProofs.Lang.OracleExtends co co' ∧
      CommOracle.WellFormed co' ∧
      ∃ k < proof.numCycles * rc, ∃ stK : Lang.State, State.WellFormed stK ∧ State.ShortSyms stK ∧
        Lang.CEK.Steps co' k (Lang.State.init expr) stK ∧ StepOpensOpaqueCompound co' stK) := by
  obtain ⟨heWF, heSS, hvWF, hvSS, _, _, hsn⟩ := verifyClaimChecked_unpack hclaim
  rcases lurkMultiStep_nova_verifyChecked_sound_cek rc hComp ext co hCoWF
      (⟨heWF, trivial, trivial⟩ : State.WellFormed (Lang.State.init expr))
      (⟨heSS, trivial, trivial⟩ : State.ShortSyms (Lang.State.init expr)) hsn with
    hNova | hLurkCol | ⟨co', hext, hCoWF', stEnd, hwfE, hssE, hsteps, hzE⟩ | hop
  · exact Or.inl hNova
  · exact Or.inr (Or.inl hLurkCol)
  · rcases cek_terminal_matches_claimed_val hvWF hvSS hwfE hssE hsteps hzE with hbig | hvalCol
    · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨co', hext, hCoWF', hbig⟩)))
    · exact Or.inr (Or.inr (Or.inl ⟨co', hext, hCoWF', hvalCol⟩))
  · exact Or.inr (Or.inr (Or.inr (Or.inr hop)))

/-- **End-to-End Lurk-in-Nova Error Claim Soundness (`lurkMultiStepCircuit rc`, `verifyErrorClaim`)**:
uses `encodeState_eq_errorState` (zero extra terminal collision disjunct) to conclude
`BigStep co' [] expr .err` up to concrete Nova IVC hash collision, concrete finite-query Lurk
Poseidon collision, or `StepOpensOpaqueCompound`. -/
theorem lurkMultiStep_verifyErrorClaim_sound (rc : Nat)
    {pp : Lurk.Nova.PublicParams 6 Store}
    (hComp : Lurk.Nova.CompiledPublicParams (lurkMultiStepCircuit rc) pp)
    (ext : Lurk.Nova.NIFSExtractor pp)
    (co : Lang.CommOracle) (hCoWF : CommOracle.WellFormed co)
    {proof : LurkProof} {expr : Lang.Expr}
    (hclaim : Lurk.VM.verifyErrorClaim pp proof expr = true) :
    NovaIVCHashCollision proof.numCycles ∨
    (∃ co' : Lang.CommOracle, LurkProofs.Lang.OracleExtends co co' ∧
      CommOracle.WellFormed co' ∧
      ∃ k < proof.numCycles * rc, ∃ stK : Lang.State, State.WellFormed stK ∧ State.ShortSyms stK ∧
        Lang.CEK.Steps co' k (Lang.State.init expr) stK ∧
        LurkMultiStepWitnessCollision rc co' stK) ∨
    (∃ co' : Lang.CommOracle, LurkProofs.Lang.OracleExtends co co' ∧
      CommOracle.WellFormed co' ∧ LurkProofs.Lang.BigStep co' [] expr .err) ∨
    (∃ co' : Lang.CommOracle, LurkProofs.Lang.OracleExtends co co' ∧
      CommOracle.WellFormed co' ∧
      ∃ k < proof.numCycles * rc, ∃ stK : Lang.State, State.WellFormed stK ∧ State.ShortSyms stK ∧
        Lang.CEK.Steps co' k (Lang.State.init expr) stK ∧ StepOpensOpaqueCompound co' stK) := by
  obtain ⟨heWF, heSS, _, _, hsn⟩ := verifyErrorClaim_unpack hclaim
  rcases lurkMultiStep_nova_verify_sound_cek rc hComp ext co hCoWF
      (⟨heWF, trivial, trivial⟩ : State.WellFormed (Lang.State.init expr))
      (⟨heSS, trivial, trivial⟩ : State.ShortSyms (Lang.State.init expr)) hsn with
    hNova | hLurkCol | ⟨co', hext, hCoWF', stEnd, _, _, hsteps, hzE⟩ | hop
  · exact Or.inl hNova
  · exact Or.inr (Or.inl hLurkCol)
  · have hstErr : stEnd = Lang.State.errorState := encodeState_eq_errorState hzE.symm
    subst hstErr
    exact Or.inr (Or.inr (Or.inl ⟨co', hext, hCoWF', LurkProofs.Lang.BigStep.ofCEK_err hsteps⟩))
  · exact Or.inr (Or.inr (Or.inr hop))

/-- **End-to-End Lurk-in-Nova Error Claim Soundness (`lurkMultiStepCircuit rc`, `verifyErrorClaimChecked`)**. -/
theorem lurkMultiStep_verifyErrorClaimChecked_sound (rc : Nat)
    {pp : Lurk.Nova.PublicParams 6 Store}
    (hComp : Lurk.Nova.CompiledPublicParams (lurkMultiStepCircuit rc) pp)
    (ext : Lurk.Nova.NIFSExtractor pp)
    (co : Lang.CommOracle) (hCoWF : CommOracle.WellFormed co)
    {proof : LurkProof} {expr : Lang.Expr}
    (hclaim : Lurk.VM.verifyErrorClaimChecked pp proof expr = .ok ()) :
    NovaIVCHashCollision proof.numCycles ∨
    (∃ co' : Lang.CommOracle, LurkProofs.Lang.OracleExtends co co' ∧
      CommOracle.WellFormed co' ∧
      ∃ k < proof.numCycles * rc, ∃ stK : Lang.State, State.WellFormed stK ∧ State.ShortSyms stK ∧
        Lang.CEK.Steps co' k (Lang.State.init expr) stK ∧
        LurkMultiStepWitnessCollision rc co' stK) ∨
    (∃ co' : Lang.CommOracle, LurkProofs.Lang.OracleExtends co co' ∧
      CommOracle.WellFormed co' ∧ LurkProofs.Lang.BigStep co' [] expr .err) ∨
    (∃ co' : Lang.CommOracle, LurkProofs.Lang.OracleExtends co co' ∧
      CommOracle.WellFormed co' ∧
      ∃ k < proof.numCycles * rc, ∃ stK : Lang.State, State.WellFormed stK ∧ State.ShortSyms stK ∧
        Lang.CEK.Steps co' k (Lang.State.init expr) stK ∧ StepOpensOpaqueCompound co' stK) := by
  obtain ⟨heWF, heSS, _, _, hsn⟩ := verifyErrorClaimChecked_unpack hclaim
  rcases lurkMultiStep_nova_verifyChecked_sound_cek rc hComp ext co hCoWF
      (⟨heWF, trivial, trivial⟩ : State.WellFormed (Lang.State.init expr))
      (⟨heSS, trivial, trivial⟩ : State.ShortSyms (Lang.State.init expr)) hsn with
    hNova | hLurkCol | ⟨co', hext, hCoWF', stEnd, _, _, hsteps, hzE⟩ | hop
  · exact Or.inl hNova
  · exact Or.inr (Or.inl hLurkCol)
  · have hstErr : stEnd = Lang.State.errorState := encodeState_eq_errorState hzE.symm
    subst hstErr
    exact Or.inr (Or.inr (Or.inl ⟨co', hext, hCoWF', LurkProofs.Lang.BigStep.ofCEK_err hsteps⟩))
  · exact Or.inr (Or.inr (Or.inr hop))

/-- **End-to-End Lurk-in-Nova Value Claim Soundness (`lurkStepCircuit`, `rc = 1`, `verifyClaim`)**. -/
theorem lurkStep_verifyClaim_sound
    {pp : Lurk.Nova.PublicParams 6 Store}
    (hComp : Lurk.Nova.CompiledPublicParams lurkStepCircuit pp)
    (ext : Lurk.Nova.NIFSExtractor pp)
    (co : Lang.CommOracle) (hCoWF : CommOracle.WellFormed co)
    {proof : LurkProof} {expr : Lang.Expr} {v : Lang.Val}
    (hclaim : Lurk.VM.verifyClaim pp proof expr v = true) :
    NovaIVCHashCollision proof.numCycles ∨
    (∃ co' : Lang.CommOracle, LurkProofs.Lang.OracleExtends co co' ∧
      CommOracle.WellFormed co' ∧
      ∃ k < proof.numCycles, ∃ stK : Lang.State, State.WellFormed stK ∧ State.ShortSyms stK ∧
        Lang.CEK.Steps co' k (Lang.State.init expr) stK ∧ LurkStepWitnessCollision co' stK) ∨
    (∃ co' : Lang.CommOracle, LurkProofs.Lang.OracleExtends co co' ∧
      CommOracle.WellFormed co' ∧
      ∃ vActual : Lang.Val, Lang.Val.WellFormed vActual ∧ Val.ShortSyms vActual ∧
        LurkProofs.Lang.BigStep co' [] expr (.val vActual) ∧
        HasLane1Collision (valQueries vActual ++ valQueries v)) ∨
    (∃ co' : Lang.CommOracle, LurkProofs.Lang.OracleExtends co co' ∧
      CommOracle.WellFormed co' ∧ LurkProofs.Lang.BigStep co' [] expr (.val v)) ∨
    (∃ co' : Lang.CommOracle, LurkProofs.Lang.OracleExtends co co' ∧
      CommOracle.WellFormed co' ∧
      ∃ k < proof.numCycles, ∃ stK : Lang.State, State.WellFormed stK ∧ State.ShortSyms stK ∧
        Lang.CEK.Steps co' k (Lang.State.init expr) stK ∧ StepOpensOpaqueCompound co' stK) := by
  obtain ⟨heWF, heSS, hvWF, hvSS, _, _, hsn⟩ := verifyClaim_unpack hclaim
  rcases lurkStep_nova_verify_sound_cek hComp ext co hCoWF
      (⟨heWF, trivial, trivial⟩ : State.WellFormed (Lang.State.init expr))
      (⟨heSS, trivial, trivial⟩ : State.ShortSyms (Lang.State.init expr)) hsn with
    hNova | hLurkCol | ⟨co', hext, hCoWF', stEnd, hwfE, hssE, hsteps, hzE⟩ | hop
  · exact Or.inl hNova
  · exact Or.inr (Or.inl hLurkCol)
  · rcases cek_terminal_matches_claimed_val hvWF hvSS hwfE hssE hsteps hzE with hbig | hvalCol
    · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨co', hext, hCoWF', hbig⟩)))
    · exact Or.inr (Or.inr (Or.inl ⟨co', hext, hCoWF', hvalCol⟩))
  · exact Or.inr (Or.inr (Or.inr (Or.inr hop)))

/-- **End-to-End Lurk-in-Nova Value Claim Soundness (`lurkStepCircuit`, `rc = 1`, `verifyClaimChecked`)**. -/
theorem lurkStep_verifyClaimChecked_sound
    {pp : Lurk.Nova.PublicParams 6 Store}
    (hComp : Lurk.Nova.CompiledPublicParams lurkStepCircuit pp)
    (ext : Lurk.Nova.NIFSExtractor pp)
    (co : Lang.CommOracle) (hCoWF : CommOracle.WellFormed co)
    {proof : LurkProof} {expr : Lang.Expr} {v : Lang.Val}
    (hclaim : Lurk.VM.verifyClaimChecked pp proof expr v = .ok ()) :
    NovaIVCHashCollision proof.numCycles ∨
    (∃ co' : Lang.CommOracle, LurkProofs.Lang.OracleExtends co co' ∧
      CommOracle.WellFormed co' ∧
      ∃ k < proof.numCycles, ∃ stK : Lang.State, State.WellFormed stK ∧ State.ShortSyms stK ∧
        Lang.CEK.Steps co' k (Lang.State.init expr) stK ∧ LurkStepWitnessCollision co' stK) ∨
    (∃ co' : Lang.CommOracle, LurkProofs.Lang.OracleExtends co co' ∧
      CommOracle.WellFormed co' ∧
      ∃ vActual : Lang.Val, Lang.Val.WellFormed vActual ∧ Val.ShortSyms vActual ∧
        LurkProofs.Lang.BigStep co' [] expr (.val vActual) ∧
        HasLane1Collision (valQueries vActual ++ valQueries v)) ∨
    (∃ co' : Lang.CommOracle, LurkProofs.Lang.OracleExtends co co' ∧
      CommOracle.WellFormed co' ∧ LurkProofs.Lang.BigStep co' [] expr (.val v)) ∨
    (∃ co' : Lang.CommOracle, LurkProofs.Lang.OracleExtends co co' ∧
      CommOracle.WellFormed co' ∧
      ∃ k < proof.numCycles, ∃ stK : Lang.State, State.WellFormed stK ∧ State.ShortSyms stK ∧
        Lang.CEK.Steps co' k (Lang.State.init expr) stK ∧ StepOpensOpaqueCompound co' stK) := by
  obtain ⟨heWF, heSS, hvWF, hvSS, _, _, hsn⟩ := verifyClaimChecked_unpack hclaim
  rcases lurkStep_nova_verifyChecked_sound_cek hComp ext co hCoWF
      (⟨heWF, trivial, trivial⟩ : State.WellFormed (Lang.State.init expr))
      (⟨heSS, trivial, trivial⟩ : State.ShortSyms (Lang.State.init expr)) hsn with
    hNova | hLurkCol | ⟨co', hext, hCoWF', stEnd, hwfE, hssE, hsteps, hzE⟩ | hop
  · exact Or.inl hNova
  · exact Or.inr (Or.inl hLurkCol)
  · rcases cek_terminal_matches_claimed_val hvWF hvSS hwfE hssE hsteps hzE with hbig | hvalCol
    · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨co', hext, hCoWF', hbig⟩)))
    · exact Or.inr (Or.inr (Or.inl ⟨co', hext, hCoWF', hvalCol⟩))
  · exact Or.inr (Or.inr (Or.inr (Or.inr hop)))

/-- **End-to-End Lurk-in-Nova Error Claim Soundness (`lurkStepCircuit`, `rc = 1`, `verifyErrorClaim`)**. -/
theorem lurkStep_verifyErrorClaim_sound
    {pp : Lurk.Nova.PublicParams 6 Store}
    (hComp : Lurk.Nova.CompiledPublicParams lurkStepCircuit pp)
    (ext : Lurk.Nova.NIFSExtractor pp)
    (co : Lang.CommOracle) (hCoWF : CommOracle.WellFormed co)
    {proof : LurkProof} {expr : Lang.Expr}
    (hclaim : Lurk.VM.verifyErrorClaim pp proof expr = true) :
    NovaIVCHashCollision proof.numCycles ∨
    (∃ co' : Lang.CommOracle, LurkProofs.Lang.OracleExtends co co' ∧
      CommOracle.WellFormed co' ∧
      ∃ k < proof.numCycles, ∃ stK : Lang.State, State.WellFormed stK ∧ State.ShortSyms stK ∧
        Lang.CEK.Steps co' k (Lang.State.init expr) stK ∧ LurkStepWitnessCollision co' stK) ∨
    (∃ co' : Lang.CommOracle, LurkProofs.Lang.OracleExtends co co' ∧
      CommOracle.WellFormed co' ∧ LurkProofs.Lang.BigStep co' [] expr .err) ∨
    (∃ co' : Lang.CommOracle, LurkProofs.Lang.OracleExtends co co' ∧
      CommOracle.WellFormed co' ∧
      ∃ k < proof.numCycles, ∃ stK : Lang.State, State.WellFormed stK ∧ State.ShortSyms stK ∧
        Lang.CEK.Steps co' k (Lang.State.init expr) stK ∧ StepOpensOpaqueCompound co' stK) := by
  obtain ⟨heWF, heSS, _, _, hsn⟩ := verifyErrorClaim_unpack hclaim
  rcases lurkStep_nova_verify_sound_cek hComp ext co hCoWF
      (⟨heWF, trivial, trivial⟩ : State.WellFormed (Lang.State.init expr))
      (⟨heSS, trivial, trivial⟩ : State.ShortSyms (Lang.State.init expr)) hsn with
    hNova | hLurkCol | ⟨co', hext, hCoWF', stEnd, _, _, hsteps, hzE⟩ | hop
  · exact Or.inl hNova
  · exact Or.inr (Or.inl hLurkCol)
  · have hstErr : stEnd = Lang.State.errorState := encodeState_eq_errorState hzE.symm
    subst hstErr
    exact Or.inr (Or.inr (Or.inl ⟨co', hext, hCoWF', LurkProofs.Lang.BigStep.ofCEK_err hsteps⟩))
  · exact Or.inr (Or.inr (Or.inr hop))

/-- **End-to-End Lurk-in-Nova Error Claim Soundness (`lurkStepCircuit`, `rc = 1`, `verifyErrorClaimChecked`)**. -/
theorem lurkStep_verifyErrorClaimChecked_sound
    {pp : Lurk.Nova.PublicParams 6 Store}
    (hComp : Lurk.Nova.CompiledPublicParams lurkStepCircuit pp)
    (ext : Lurk.Nova.NIFSExtractor pp)
    (co : Lang.CommOracle) (hCoWF : CommOracle.WellFormed co)
    {proof : LurkProof} {expr : Lang.Expr}
    (hclaim : Lurk.VM.verifyErrorClaimChecked pp proof expr = .ok ()) :
    NovaIVCHashCollision proof.numCycles ∨
    (∃ co' : Lang.CommOracle, LurkProofs.Lang.OracleExtends co co' ∧
      CommOracle.WellFormed co' ∧
      ∃ k < proof.numCycles, ∃ stK : Lang.State, State.WellFormed stK ∧ State.ShortSyms stK ∧
        Lang.CEK.Steps co' k (Lang.State.init expr) stK ∧ LurkStepWitnessCollision co' stK) ∨
    (∃ co' : Lang.CommOracle, LurkProofs.Lang.OracleExtends co co' ∧
      CommOracle.WellFormed co' ∧ LurkProofs.Lang.BigStep co' [] expr .err) ∨
    (∃ co' : Lang.CommOracle, LurkProofs.Lang.OracleExtends co co' ∧
      CommOracle.WellFormed co' ∧
      ∃ k < proof.numCycles, ∃ stK : Lang.State, State.WellFormed stK ∧ State.ShortSyms stK ∧
        Lang.CEK.Steps co' k (Lang.State.init expr) stK ∧ StepOpensOpaqueCompound co' stK) := by
  obtain ⟨heWF, heSS, _, _, hsn⟩ := verifyErrorClaimChecked_unpack hclaim
  rcases lurkStep_nova_verifyChecked_sound_cek hComp ext co hCoWF
      (⟨heWF, trivial, trivial⟩ : State.WellFormed (Lang.State.init expr))
      (⟨heSS, trivial, trivial⟩ : State.ShortSyms (Lang.State.init expr)) hsn with
    hNova | hLurkCol | ⟨co', hext, hCoWF', stEnd, _, _, hsteps, hzE⟩ | hop
  · exact Or.inl hNova
  · exact Or.inr (Or.inl hLurkCol)
  · have hstErr : stEnd = Lang.State.errorState := encodeState_eq_errorState hzE.symm
    subst hstErr
    exact Or.inr (Or.inr (Or.inl ⟨co', hext, hCoWF', LurkProofs.Lang.BigStep.ofCEK_err hsteps⟩))
  · exact Or.inr (Or.inr (Or.inr hop))

end NovaSoundness

/-! ## Section 4: End-to-End Lurk-in-Nova Completeness (without `StepDeterministic`) -/

section NovaCompleteness

/-! ### Exact Honest Step Contract -/

/-- Exact honest completeness of `step.synthesize` at a concrete `(adv, z, zNext)` transition:
under any enclosing advice type `H` and projection `proj : H → UserH` with `proj h = adv`, honest
execution of `step.synthesize proj` on input wires evaluating to `z` satisfies all constraints AND
evaluates its output wires to `zNext`.

Unlike `StepDeterministic` (which is mathematically unprovable for hash-unconsing circuits such as
`lurkStepCircuit` because 4-to-1 Poseidon is many-to-one), `ExactHonestStep` only constrains the
**honest** witness trace and holds directly from `lurkStepBody_complete_exact` and
`lurkMultiStepBody_complete_exact` under explicit finite-query `eq` collision avoidance (`AUD-27`). -/
def ExactHonestStep {arity : Nat} {UserH : Type}
    (step : StepCircuitWithAdvice arity UserH)
    (adv : UserH) (z zNext : Vector VestaFp arity) : Prop :=
  ∀ {H : Type} (proj : H → UserH) (n : Nat) (h : H) (env : Env VestaFp)
    (zi : Vector (Lin VestaFp) arity),
    proj h = adv →
    evalShape (In := Vec arity) env zi = z →
    Honest h env n ((step.synthesize proj zi).ops n) →
    ConstraintsHold env ((step.synthesize proj zi).ops n) ∧
      evalShape (In := Vec arity) env ((step.synthesize proj zi).output n) = zNext

/-- Determinism of `CEK.Steps` under a fixed commitment oracle `co`. -/
private theorem cek_steps_det {co : Lang.CommOracle} :
    ∀ {n : Nat} {st st1 st2 : Lang.State},
      Lang.CEK.Steps co n st st1 → Lang.CEK.Steps co n st st2 → st1 = st2
  | 0, _, _, _, .refl _, .refl _ => rfl
  | _ + 1, _, _, _, .step h1 r1, .step h2 r2 => by
    have hmid : _ = _ := Option.some.inj (h1.symm.trans h2)
    subst hmid
    exact cek_steps_det r1 r2

/-- `lurkStepCircuit` (`rc = 1`) satisfies `ExactHonestStep` on any valid CEK step `st → stNext`
with ready `store` and no finite-query `eq` collision (`¬ HasLane1Collision (eqStepQueries st)`). -/
theorem exactHonestStep_lurkStep {co : Lang.CommOracle} (hCoWF : CommOracle.WellFormed co)
    {store : Store} {st stNext : Lang.State}
    (hwf : State.WellFormed st) (hss : State.ShortSyms st)
    (hstep : Lang.CEK.step? co st = some stNext)
    (hNoEq : ¬ HasLane1Collision (eqStepQueries st))
    (hready : StepStoreReady store co st) :
    ExactHonestStep lurkStepCircuit store (Lang.encodeState st) (Lang.encodeState stNext) := by
  intro H proj n h env zi hproj hzi hh
  have hready' : StepStoreReady (proj h) co st := hproj ▸ hready
  obtain ⟨hc, hres⟩ := lurkStepBody_complete_exact proj co hCoWF n h env zi st hwf hss hzi hready' hh
  rcases hres with hcol | ⟨st1, _, _, hstep1, hout1⟩
  · exact absurd hcol hNoEq
  · have hstEq : st1 = stNext := Option.some.inj (hstep1.symm.trans hstep)
    subst hstEq
    exact ⟨hc, hout1⟩

/-- `lurkMultiStepCircuit rc` satisfies `ExactHonestStep` on any valid `rc`-step CEK trace
`CEK.Steps co rc st stNext` with ready `store` along `< rc` steps and no finite-query `eq`
collision (`¬ HasLane1Collision (cekEqTraceQueries co rc st)`). -/
theorem exactHonestStep_lurkMultiStep {co : Lang.CommOracle} (hCoWF : CommOracle.WellFormed co)
    {rc : Nat} {store : Store} {st stNext : Lang.State}
    (hwf : State.WellFormed st) (hss : State.ShortSyms st)
    (hsteps : Lang.CEK.Steps co rc st stNext)
    (hNoEq : ¬ HasLane1Collision (cekEqTraceQueries co rc st))
    (hready : ∀ (k : Nat) (st' : Lang.State), k < rc → Lang.CEK.Steps co k st st' →
      StepStoreReady store co st') :
    ExactHonestStep (lurkMultiStepCircuit rc) store (Lang.encodeState st) (Lang.encodeState stNext) := by
  intro H proj n h env zi hproj hzi hh
  have hNoEqPrev : ¬ HasLane1Collision (cekEqTraceQueries co (rc - 1) st) := by
    cases rc with
    | zero => exact not_hasLane1Collision_cekEqTraceQueries_zero co st
    | succ k =>
      intro hcol
      apply hNoEq
      have hsub : ∀ {m : Nat} {s : Lang.State} {q : Vector VestaFp 5},
          q ∈ cekEqTraceQueries co m s → q ∈ cekEqTraceQueries co (m + 1) s := by
        intro m
        induction m with
        | zero => intro s q hq; cases hq
        | succ m' ih =>
          intro s q hq
          unfold cekEqTraceQueries at hq ⊢
          rcases List.mem_append.mp hq with h1 | h2
          · exact List.mem_append_left _ h1
          · cases hs : Lang.CEK.step? co s with
            | none => simp [hs] at h2
            | some s' =>
              simp only [hs] at h2 ⊢
              exact List.mem_append_right _ (ih h2)
      exact hcol.mono (fun _ hq => hsub hq)
  have hready' : ∀ (k : Nat) (st' : Lang.State), k < rc → Lang.CEK.Steps co k st st' →
      StepStoreReady (proj h) co st' := fun k st' hk hs => hproj ▸ hready k st' hk hs
  obtain ⟨hc, hres⟩ := lurkMultiStepBody_complete_exact proj co hCoWF rc n h env zi st
    hwf hss hzi hNoEqPrev hready' hh
  rcases hres with hcol | ⟨st1, _, _, hsteps1, hout1⟩
  · exact absurd hcol hNoEq
  · have hstEq : st1 = stNext := cek_steps_det hsteps1 hsteps
    subst hstEq
    exact ⟨hc, hout1⟩

/-! ### Self-Contained Helpers for Nova Completeness -/

private theorem two_pow_250_lt_p' : 2 ^ novaHashBits < Pasta.p := by
  change 2 ^ 250 < Pasta.p; decide

private theorem two_pow_250_lt_q' : 2 ^ novaHashBits < Pasta.q := by
  change 2 ^ 250 < Pasta.q; decide

private theorem two_pow_128_lt_min_pasta' : 2 ^ nifsChallBits < min Pasta.p Pasta.q := by
  change 2 ^ 128 < min Pasta.p Pasta.q; decide

private theorem encodePub_vec_eq' {F : Type} {k : Nat} (v : Vector F k) :
    PubShape.encodePub (T := Vec k) v = v.toArray := by
  have hfold : ∀ (l : List F) (acc : Array F),
      l.foldl (fun a e => a.push e) acc = acc ++ l.toArray := by
    intro l
    induction l with
    | nil => intro acc; simp
    | cons x xs ih => intro acc; simp [ih]
  change v.toArray.foldl (init := Array.emptyWithCapacity (k * 1))
    (fun acc elem => acc ++ #[elem]) = v.toArray
  simp only [Array.emptyWithCapacity_eq, Array.append_singleton]
  rw [← Array.foldl_toList, hfold]
  simp

private theorem encodePub_vec2_size' {F : Type} (a b : F) :
    (PubShape.encodePub (T := Vec 2) #v[a, b]).size = 2 := by
  simp [PubShape.encodePub]

private theorem encodePub_vec2_getD0' {F : Type} [Zero F] (a b : F) :
    (PubShape.encodePub (T := Vec 2) #v[a, b]).getD 0 0 = a := by
  simp [PubShape.encodePub, Array.getD]

private theorem encodePub_vec2_getD1' {F : Type} [Zero F] (a b : F) :
    (PubShape.encodePub (T := Vec 2) #v[a, b]).getD 1 0 = b := by
  simp [PubShape.encodePub, Array.getD]

private theorem primaryIVCHashOut_hLimbs_eq' {arity : Nat} (ppDigest i : VestaFp)
    (z0 zi : Vector VestaFp arity) (U2 : CycleRelaxedR1CSInstance 2 4 VestaFp) (r : VestaFp) :
    (primaryIVCHashOut ppDigest i z0 zi U2 r).hLimbs =
      natToLimbs (F := VestaFp) 4 64 (primaryIVCHashOut ppDigest i z0 zi U2 r).hNative.toNat := by
  unfold primaryIVCHashOut ivcStateHash ivcStateHashWith
  dsimp only
  have hlt : PrimeField.toNat
      (ivcStateHashFullWith (rate := 2) (by omega) (poseidonPerm Vesta.poseidonT3Params)
        ⟨ppDigest, i, z0, zi, U2, r⟩) % 2 ^ novaHashBits < Pasta.q :=
    lt_trans (Nat.mod_lt _ (Nat.two_pow_pos _)) two_pow_250_lt_q'
  have hnat : ((PrimeField.toNat
      (ivcStateHashFullWith (rate := 2) (by omega) (poseidonPerm Vesta.poseidonT3Params)
        ⟨ppDigest, i, z0, zi, U2, r⟩) % 2 ^ novaHashBits : Nat) : VestaFp).toNat =
      PrimeField.toNat
        (ivcStateHashFullWith (rate := 2) (by omega) (poseidonPerm Vesta.poseidonT3Params)
          ⟨ppDigest, i, z0, zi, U2, r⟩) % 2 ^ novaHashBits := by
    change (VestaFp.ofNat _).toNat = _
    rw [VestaFp.toNat_natCast, Nat.mod_eq_of_lt hlt]
  rw [hnat]

private theorem secondaryIVCHashOut_hLimbs_eq' (ppDigest i : PallasFp)
    (U1 : CycleRelaxedR1CSInstance 2 4 PallasFp) (r : PallasFp) :
    (secondaryIVCHashOut ppDigest i U1 r).hLimbs =
      natToLimbs (F := PallasFp) 4 64 (secondaryIVCHashOut ppDigest i U1 r).hNative.toNat := by
  unfold secondaryIVCHashOut ivcStateHash ivcStateHashWith
  dsimp only
  have hlt : PrimeField.toNat
      (ivcStateHashFullWith (rate := 2) (by omega) (poseidonPerm Pallas.poseidonT3Params)
        ⟨ppDigest, i, #v[], #v[], U1, r⟩) % 2 ^ novaHashBits < Pasta.p :=
    lt_trans (Nat.mod_lt _ (Nat.two_pow_pos _)) two_pow_250_lt_p'
  have hnat : ((PrimeField.toNat
      (ivcStateHashFullWith (rate := 2) (by omega) (poseidonPerm Pallas.poseidonT3Params)
        ⟨ppDigest, i, #v[], #v[], U1, r⟩) % 2 ^ novaHashBits : Nat) : PallasFp).toNat =
      PrimeField.toNat
        (ivcStateHashFullWith (rate := 2) (by omega) (poseidonPerm Pallas.poseidonT3Params)
          ⟨ppDigest, i, #v[], #v[], U1, r⟩) % 2 ^ novaHashBits := by
    change (PallasFp.ofNat _).toNat = _
    rw [PallasFp.toNat_natCast, Nat.mod_eq_of_lt hlt]
  rw [hnat]

private theorem vestaFp_ofNat_add_one' (k : Nat) :
    VestaFp.ofNat k + (1 : VestaFp) = VestaFp.ofNat (k + 1) := by
  change ((k : Nat) : VestaFp) + ((1 : Nat) : VestaFp) = ((k + 1 : Nat) : VestaFp)
  exact (Nat.cast_add (R := VestaFp) k 1).symm

private theorem pallasFp_ofNat_add_one' (k : Nat) :
    PallasFp.ofNat k + (1 : PallasFp) = PallasFp.ofNat (k + 1) := by
  change ((k : Nat) : PallasFp) + ((1 : Nat) : PallasFp) = ((k + 1 : Nat) : PallasFp)
  exact (Nat.cast_add (R := PallasFp) k 1).symm

private theorem vestaFp_ofNat_ne_zero' {k : Nat} (hpos : 0 < k) (hlt : k < Pasta.q) :
    VestaFp.ofNat k ≠ (0 : VestaFp) := by
  intro h
  have hnat := congrArg VestaFp.toNat h
  have hz : (0 : VestaFp).toNat = 0 := FieldModel.toNat_zero (F := VestaFp)
  rw [VestaFp.toNat_natCast, Nat.mod_eq_of_lt hlt, hz] at hnat
  omega

private theorem pallasFp_ofNat_ne_zero' {k : Nat} (hpos : 0 < k) (hlt : k < Pasta.p) :
    PallasFp.ofNat k ≠ (0 : PallasFp) := by
  intro h
  have hnat := congrArg PallasFp.toNat h
  have hz : (0 : PallasFp).toNat = 0 := FieldModel.toNat_zero (F := PallasFp)
  rw [PallasFp.toNat_natCast, Nat.mod_eq_of_lt hlt, hz] at hnat
  omega

private theorem pallas_commitWitness_toCycleInstance_x'
    (ck : Lurk.Pallas.GeneratorParams) (w : R1CSWitness VestaFp) (x : Array VestaFp)
    (j : Nat) (hj : j < 2) :
    (Lurk.Nova.Pallas.commitWitness ck w x).toCycleInstance.x[j] =
      natToLimbs (F := PallasFp) 4 64 (x.getD j 0).toNat := by
  simp [Lurk.Nova.Pallas.commitWitness, Lurk.Nova.Pallas.R1CSInstance.toCycleInstance,
    Lurk.Nova.Pallas.R1CSInstance.toCycleInstanceWith]

private theorem natToLimbs_zero_eq_default_pallas' :
    natToLimbs (F := PallasFp) 4 64 0 = defaultZeroLimbs (F := PallasFp) 4 := by
  unfold natToLimbs defaultZeroLimbs; congr 1

private theorem compiledPrimary_numPub' {arity : Nat} {UserH : Type}
    {step : StepCircuitWithAdvice arity UserH}
    {stepSpec : Spec VestaFp UserH (Vec arity) (Vec arity)}
    (hStep : LawfulStepCircuit step stepSpec)
    {c : Compiled VestaFp (PrimaryAdvice arity UserH)}
    (hcomp : compilePrimaryAugmented step = .ok c) :
    (R1CSShape.ofCompiled c).numPub = 2 := by
  rw [compilePrimaryAugmented_eq_compileWithPubShape hStep] at hcomp
  unfold compileWithPubShape Circuit.compile at hcomp
  obtain ⟨hpub, _, _, _, _, _, _, _⟩ := compileOps_spec hcomp
  simpa [R1CSShape.ofCompiled, R1CSShape.numPub, pubWidth_vec] using hpub

private theorem compiledSecondary_numPub'
    {c : Compiled PallasFp SecondaryAdvice}
    (hcomp : compileSecondaryAugmented = .ok c) :
    (R1CSShape.ofCompiled c).numPub = 2 := by
  unfold compileSecondaryAugmented compileWithPubShape Circuit.compile at hcomp
  obtain ⟨hpub, _, _, _, _, _, _, _⟩ := compileOps_spec hcomp
  simpa [R1CSShape.ofCompiled, R1CSShape.numPub, pubWidth_vec] using hpub

private theorem compiledPrimary_witgen_size' {arity : Nat} {UserH : Type}
    {step : StepCircuitWithAdvice arity UserH}
    {stepSpec : Spec VestaFp UserH (Vec arity) (Vec arity)}
    (hStep : LawfulStepCircuit step stepSpec)
    {c : Compiled VestaFp (PrimaryAdvice arity UserH)}
    (hcomp : compilePrimaryAugmented step = .ok c)
    (adv : PrimaryAdvice arity UserH) (pub : Array VestaFp) :
    (c.witgen adv pub).size = (R1CSShape.ofCompiled c).numAux := by
  rw [compilePrimaryAugmented_eq_compileWithPubShape hStep] at hcomp
  unfold compileWithPubShape Circuit.compile at hcomp
  exact compileOps_witgen_size hcomp adv pub

private theorem compiledSecondary_witgen_size'
    {c : Compiled PallasFp SecondaryAdvice}
    (hcomp : compileSecondaryAugmented = .ok c)
    (adv : SecondaryAdvice) (pub : Array PallasFp) :
    (c.witgen adv pub).size = (R1CSShape.ofCompiled c).numAux := by
  unfold compileSecondaryAugmented compileWithPubShape Circuit.compile at hcomp
  exact compileOps_witgen_size hcomp adv pub

private theorem bind_alloc_lin_complete' {F H : Type} [PrimeField F] {n : Nat} {h : H} {env : Env F}
    {get : H → F} {f : Lin F → Circuit F H Unit}
    (hh : Honest h env n ((Bind.bind (alloc fun h _ => get h) f).ops n))
    (hf : ∀ (a : Lin F) (m : Nat), a.eval env = get h → Honest h env m ((f a).ops m) →
      ConstraintsHold env ((f a).ops m)) :
    ConstraintsHold env ((Bind.bind (alloc fun h _ => get h) f).ops n) := by
  rw [Circuit.honest_bind_eq] at hh
  rw [Circuit.constraintsHold_bind_eq]
  exact ⟨constraintsHold_allocConst get env n,
    hf _ (n + (alloc fun h _ => get h).size n) (honest_eval_allocConst get h env n hh.1) hh.2⟩

private theorem bind_alloc_shape_complete' {F H : Type} [PrimeField F] {Out : Type → Type} [Shape Out]
    {n : Nat} {h : H} {env : Env F}
    {c : Circuit F H (Out (Lin F))} {val : Out F} {f : Out (Lin F) → Circuit F H Unit}
    (hc : ∀ m, ConstraintsHold env (c.ops m))
    (heval : ∀ m, Honest h env m (c.ops m) → evalShape (In := Out) env (c.output m) = val)
    (hh : Honest h env n ((Bind.bind c f).ops n))
    (hf : ∀ (a : Out (Lin F)) (m : Nat), evalShape (In := Out) env a = val →
      Honest h env m ((f a).ops m) → ConstraintsHold env ((f a).ops m)) :
    ConstraintsHold env ((Bind.bind c f).ops n) := by
  rw [Circuit.honest_bind_eq] at hh
  rw [Circuit.constraintsHold_bind_eq]
  exact ⟨hc n, hf (c.output n) (n + c.size n) (heval n hh.1) hh.2⟩

private theorem bind_assert_complete' {F H : Type} [PrimeField F] {In : Type → Type}
    [Shape In] {n : Nat} {h : H} {env : Env F}
    {g : In (Lin F) → Circuit F H Unit} {A : AssertSpec F H In}
    (hcomp : A.Complete g)
    {x : In (Lin F)} {f : Unit → Circuit F H Unit}
    (hh : Honest h env n ((Bind.bind (g x) f).ops n))
    (hpre : A.pre (evalShape env x))
    (hprop : A.prop (evalShape env x))
    (hadv : A.advice h (evalShape env x))
    (hf : ∀ (m : Nat), Honest h env m ((f ()).ops m) →
      ConstraintsHold env ((f ()).ops m)) :
    ConstraintsHold env ((Bind.bind (g x) f).ops n) := by
  rw [Circuit.honest_bind_eq] at hh
  rw [Circuit.constraintsHold_bind_eq]
  exact ⟨hcomp n h env x hpre hprop hadv hh.1, hf (n + (g x).size n) hh.2⟩

/-! ### Exact `evalStep` and Primary Augmented-Circuit Completeness -/

/-- Under `CompiledPublicParams step pp` and `LawfulStepCircuit step stepSpec`, any
`ExactHonestStep step adv z zNext` implies `pp.evalStep adv z = zNext` (and `stepSpec.post z zNext`
when `stepSpec.pre z` holds). -/
theorem exactHonestStep_evalStep_eq {arity : Nat} {UserH : Type}
    {step : StepCircuitWithAdvice arity UserH}
    {stepSpec : Spec VestaFp UserH (Vec arity) (Vec arity)}
    {pp : PublicParams arity UserH}
    (hComp : CompiledPublicParams step pp) (hStep : LawfulStepCircuit step stepSpec)
    {adv : UserH} {z zNext : Vector VestaFp arity}
    (hExact : ExactHonestStep step adv z zNext) :
    pp.evalStep adv z = zNext ∧ (stepSpec.pre z → stepSpec.post z zNext) := by
  have hcompOps : compileOps arity
      ((step.synthesize id (PubShape.pubWires (T := Vec arity) 0)).ops 0) = .ok pp.compiledStep := by
    have h := hComp.stepComp
    unfold compileWithPubShape Circuit.compile at h
    simpa [pubWidth_vec] using h
  obtain ⟨_, _, hwit, _, _, _, _, _⟩ := compileOps_spec hcompOps
  let wires : Vector (Lin VestaFp) arity := PubShape.pubWires (T := Vec arity) 0
  let ops := (step.synthesize id wires).ops 0
  let pub := PubShape.encodePub (T := Vec arity) z
  let aux := pp.compiledStep.witgen adv pub
  let env := Env.ofArrays pub aux
  have hauxEq : aux = (extractWitness ops).foldl (runWitStep adv pub) #[] := by
    change pp.compiledStep.witness.foldl (runWitStep adv pub) #[] = _
    rw [← Array.foldl_toList, hwit]
  have hcausal : OpsCausal 0 ops :=
    (hStep.verified_standalone.2 0 wires
      (by intro i hi; simp [wires, PubShape.pubWires, allWires_single])).1
  have hsteps : StepsHonest adv env 0 (extractWitness ops) := by
    have h1 := foldl_runWitStep_stepsHonest adv pub (extractWitness ops) #[]
      ((opsCausal_iff_witStepsCausal 0 ops).mp hcausal)
    simpa [env, hauxEq] using h1
  have hh : Honest adv env 0 ops := (honest_iff_stepsHonest adv env 0 ops).mpr hsteps
  have heval : evalShape (In := Vec arity) env wires = z :=
    LawfulPubShape.evalShape_pubWires_encodePub (T := Vec arity) z aux
  obtain ⟨hc, hout⟩ := hExact id 0 adv env wires rfl heval hh
  have hev : pp.evalStep adv z = zNext := by
    unfold PublicParams.evalStep
    rw [hComp.stepOut, ← encodePub_vec_eq' z]
    simpa [evalShape_vec, env, pub, aux, wires] using hout
  refine ⟨hev, fun hpre => ?_⟩
  have hpost := hStep.verified_standalone.1.1 0 env wires (heval.symm ▸ hpre) hc
  rwa [heval, hout] at hpost

/-- Exact Primary augmented-circuit completeness advice at a concrete next state `zNext`
(replacing `∀ z', stepSpec.post h.zi z' → ...` with `ExactHonestStep step h.userAdvice h.zi zNext`). -/
private def exactPrimaryAdvice {arity : Nat} {UserH : Type}
    (step : StepCircuitWithAdvice arity UserH)
    (h : PrimaryAdvice arity UserH) (zNext : Vector VestaFp arity) (pubIO : Vector VestaFp 2) : Prop :=
  (h.i = 0 → h.zi = h.z0) ∧
  (h.i ≠ 0 → h.u2.x[0] = (primaryIVCHashOut h.ppDigest h.i h.z0 h.zi h.U2 h.ri).hLimbs) ∧
  CycleRunningValid Lurk.Vesta.b 64 h.U2 ∧
  (∀ j (hj : j < 2), limbsToNat 64 h.U2.x[j] < Pasta.p) ∧
  (onCurve Lurk.Vesta.b h.u2.commW ∧ onCurve Lurk.Vesta.b h.commT2) ∧
  (∀ j (hj : j < 2), limbsBounded 64 h.u2.x[j] ∧ limbsToNat 64 h.u2.x[j] < Pasta.p) ∧
  ExactHonestStep step h.userAdvice h.zi zNext ∧
  pubIO[0] = (primaryIVCHashOut h.ppDigest (h.i + 1) h.z0 zNext
    (primaryNextU2 h.ppDigest h.i h.U2 h.u2 h.commT2) h.rNext).hNative ∧
  pubIO[1] = if h.i = 0 then (0 : VestaFp) else ((limbsToNat 64 h.u2.x[1] : Nat) : VestaFp)

private theorem exactPrimaryAugmentedBody_complete {arity : Nat} {UserH : Type}
    {step : StepCircuitWithAdvice arity UserH}
    (n : Nat) (h : PrimaryAdvice arity UserH) (env : Env VestaFp) (pubIO : Vector (Lin VestaFp) 2)
    {zNext : Vector VestaFp arity}
    (hadv : exactPrimaryAdvice step h zNext (evalShape (In := Vec 2) env pubIO))
    (hh : Honest h env n ((primaryAugmentedBody step pubIO).ops n)) :
    ConstraintsHold env ((primaryAugmentedBody step pubIO).ops n) := by
  obtain ⟨hBase, hRec, hU2Run, hU2Lt, hu2OnC, hu2Canon, hExact, hPub0Eq, hPub1Eq⟩ := hadv
  simp only [evalShape_vec, Vector.getElem_map] at hPub0Eq hPub1Eq
  dsimp only [primaryAugmentedBody] at hh ⊢
  simp only [honest_scope, constraintsHold_scope] at hh ⊢
  refine bind_alloc_lin_complete' hh fun ppDigest _ hpp hh => ?_
  refine bind_alloc_lin_complete' hh fun i _ hi hh => ?_
  refine bind_alloc_shape_complete' (Out := Vec arity)
    (constraintsHold_allocVec arity PrimaryAdvice.z0 env)
    (honest_eval_allocVec arity PrimaryAdvice.z0 h env) hh fun z0 _ hz0 hh => ?_
  refine bind_alloc_shape_complete' (Out := Vec arity)
    (constraintsHold_allocVec arity PrimaryAdvice.zi env)
    (honest_eval_allocVec arity PrimaryAdvice.zi h env) hh fun zi _ hzi hh => ?_
  refine bind_alloc_shape_complete' (Out := CycleRelaxedR1CSInstance 2 4)
    (constraintsHold_allocCycleRelaxed 2 4 PrimaryAdvice.U2 env)
    (honest_eval_allocCycleRelaxed 2 4 PrimaryAdvice.U2 h env) hh fun U2 _ hU2 hh => ?_
  refine bind_alloc_shape_complete' (Out := CycleR1CSInstance 2 4)
    (constraintsHold_allocCycleR1CS 2 4 PrimaryAdvice.u2 env)
    (honest_eval_allocCycleR1CS 2 4 PrimaryAdvice.u2 h env) hh fun u2 _ hu2 hh => ?_
  refine bind_alloc_shape_complete' (Out := CurvePoint)
    (constraintsHold_allocCurvePoint PrimaryAdvice.commT2 env)
    (honest_eval_allocCurvePoint PrimaryAdvice.commT2 h env) hh fun commT2 _ hcommT2 hh => ?_
  refine bind_alloc_lin_complete' hh fun ri _ hri hh => ?_
  refine bind_alloc_lin_complete' hh fun rNext _ hrNext hh => ?_
  refine bind_complete_step (isZero_implements (F := VestaFp) (H := PrimaryAdvice arity UserH))
    hh trivial trivial fun isBase _ hisBase hh => ?_
  simp only [isZeroSpec, evalShape_single, hi] at hisBase
  have hisBaseBool : IsBool (isBase.eval env) := by rw [hisBase]; exact IsBool.ite _
  have hu2x0 : evalShape (In := Limbs 4) env u2.x[0] = h.u2.x[0] := by
    have := congrArg (fun u : CycleR1CSInstance 2 4 VestaFp => u.x[0]) hu2
    simpa [evalShape_cycleR1CS, Vector.getElem_map] using this
  have hu2x1 : evalShape (In := Limbs 4) env u2.x[1] = h.u2.x[1] := by
    have := congrArg (fun u : CycleR1CSInstance 2 4 VestaFp => u.x[1]) hu2
    simpa [evalShape_cycleR1CS, Vector.getElem_map] using this
  have hCondZi : (condAssertVecEqSpec (F := VestaFp) (H := PrimaryAdvice arity UserH) (m := arity)).prop
      (evalShape (In := Triple Single (Vec arity) (Vec arity)) env (isBase, (zi, z0))) := by
    simp only [condAssertVecEqSpec, evalShape_both, evalShape_single, hisBase, hzi, hz0]
    by_cases hi0 : h.i = 0
    · exact Or.inr (hBase hi0)
    · exact Or.inl (by simp [hi0])
  refine bind_assert_complete'
    (condAssertVecEq_complete (F := VestaFp) (H := PrimaryAdvice arity UserH) (m := arity))
    (x := (isBase, (zi, z0))) hh trivial hCondZi trivial fun _ hh => ?_
  refine bind_complete_step
    (vesta_ivcStateHashCompact_implements (stateArity := arity) (ioArity := 2)
      (H := PrimaryAdvice arity UserH))
    hh trivial trivial fun hIn _ hhIn hh => ?_
  have hz0Map : z0.map (Lin.eval env) = h.z0 := hz0
  have hziMap : zi.map (Lin.eval env) = h.zi := hzi
  simp only [ivcStateHashSpec, evalShape_ivcStateHashInput, evalShape_ivcHashOut,
    hpp, hi, hz0Map, hziMap, hU2, hri] at hhIn
  have hInLimbs : evalShape (In := Limbs 4) env hIn.hLimbs =
      (primaryIVCHashOut h.ppDigest h.i h.z0 h.zi h.U2 h.ri).hLimbs := by
    have := congrArg IVCHashOut.hLimbs hhIn.1
    simpa [primaryIVCHashOut, ivcStateHash] using this
  have hCondU2x0 : (condAssertLimbsEqSpec (F := VestaFp) (H := PrimaryAdvice arity UserH) (k := 4)).prop
      (evalShape (In := Triple Single (Limbs 4) (Limbs 4)) env (1 - isBase, (u2.x[0], hIn.hLimbs))) := by
    simp only [condAssertLimbsEqSpec, evalShape_both, evalShape_single, Lin.eval_sub, Lin.eval_one,
      hisBase, hu2x0, hInLimbs]
    by_cases hi0 : h.i = 0
    · exact Or.inl (by simp [hi0])
    · exact Or.inr (hRec hi0)
  refine bind_assert_complete'
    (condAssertLimbsEq_complete (F := VestaFp) (H := PrimaryAdvice arity UserH) (k := 4))
    (x := (1 - isBase, (u2.x[0], hIn.hLimbs))) hh trivial hCondU2x0 trivial fun _ hh => ?_
  have hNifsPre : (cycleNovaNIFSVerifyCheckedSpec (F := VestaFp) (H := PrimaryAdvice arity UserH)
      (arity := 2) (rate := 2) (by omega) (poseidonPerm Vesta.poseidonT3Params) Vesta.b 64
      pLimbsVesta 128).pre
      (evalShape (In := CycleNovaNIFSInput 2 4) env ⟨ppDigest, U2, u2, commT2⟩) := by
    simp only [cycleNovaNIFSVerifyCheckedSpec, evalShape_cycleNovaNIFSInput, hU2]
    exact hU2Run
  have hNifsAdv : (cycleNovaNIFSVerifyCheckedSpec (F := VestaFp) (H := PrimaryAdvice arity UserH)
      (arity := 2) (rate := 2) (by omega) (poseidonPerm Vesta.poseidonT3Params) Vesta.b 64
      pLimbsVesta 128).advice h
      (evalShape (In := CycleNovaNIFSInput 2 4) env ⟨ppDigest, U2, u2, commT2⟩) := by
    simp only [cycleNovaNIFSVerifyCheckedSpec, evalShape_cycleNovaNIFSInput,
      limbsToNat_pLimbsVesta, hU2, hu2, hcommT2]
    exact ⟨hu2OnC, hu2Canon, hU2Lt⟩
  refine bind_complete_step
    (vesta_cycleNovaNIFSVerifyCheckedCompact_implements (arity := 2)
      (H := PrimaryAdvice arity UserH))
    hh hNifsPre hNifsAdv fun U2Folded _ hFold hh => ?_
  simp only [cycleNovaNIFSVerifyCheckedSpec, evalShape_cycleNovaNIFSInput,
    hpp, hU2, hu2, hcommT2] at hFold
  have hU2FoldedEq : evalShape (In := CycleRelaxedR1CSInstance 2 4) env U2Folded =
      primaryNIFSFold h.ppDigest h.U2 h.u2 h.commT2 := hFold.2.2.1
  refine bind_complete_step
    (selectCycleRelaxed_implements (F := VestaFp) (H := PrimaryAdvice arity UserH)
      (arity := 2) (k := 4))
    (x := (isBase, (defaultCycleRelaxedInstanceLin 2 4, U2Folded)))
    hh (by simpa [selectCycleRelaxedSpec, evalShape_both, evalShape_single] using hisBaseBool)
    trivial fun U2Next _ hSelU2 hh => ?_
  have hU2NextEq : evalShape (In := CycleRelaxedR1CSInstance 2 4) env U2Next =
      primaryNextU2 h.ppDigest h.i h.U2 h.u2 h.commT2 := by
    simp only [selectCycleRelaxedSpec, evalShape_both, evalShape_single,
      evalShape_defaultCycleRelaxedInstanceLin, hisBase, hU2FoldedEq] at hSelU2
    rw [hSelU2]
    unfold primaryNextU2
    by_cases hi0 : h.i = 0 <;> simp [hi0]
  -- Exact user step execution: no `StepDeterministic` needed!
  rw [Circuit.honest_bind_eq] at hh
  rw [Circuit.constraintsHold_bind_eq]
  obtain ⟨hcStep, hzNextEq⟩ := hExact PrimaryAdvice.userAdvice _ h env zi rfl hzi hh.1
  refine ⟨hcStep, ?_⟩
  have hh' := hh.2
  refine bind_complete_step
    (vesta_ivcStateHashCompact_implements (stateArity := arity) (ioArity := 2)
      (H := PrimaryAdvice arity UserH))
    hh' trivial trivial fun hOut _ hhOut hh => ?_
  simp only [ivcStateHashSpec, evalShape_ivcStateHashInput, evalShape_ivcHashOut,
    Lin.eval_add, Lin.eval_one, hpp, hi, hz0Map, hU2NextEq, hrNext] at hhOut
  have hOutNative : hOut.hNative.eval env =
      (primaryIVCHashOut h.ppDigest (h.i + 1) h.z0 zNext
        (primaryNextU2 h.ppDigest h.i h.U2 h.u2 h.commT2) h.rNext).hNative := by
    have := congrArg IVCHashOut.hNative hhOut.1
    simp only [evalShape_vec] at hzNextEq
    rwa [hzNextEq] at this
  have hPub0Prop : (assertEqSpec (F := VestaFp) (H := PrimaryAdvice arity UserH)).prop
      (evalShape (In := Pair) env (pubIO[0], hOut.hNative)) := by
    simp only [assertEqSpec, evalShape_both, evalShape_single, hOutNative]
    exact hPub0Eq
  refine bind_assert_complete'
    (assertEq_complete (F := VestaFp) (H := PrimaryAdvice arity UserH) "primary output hash")
    (x := (pubIO[0], hOut.hNative)) hh trivial hPub0Prop trivial fun _ hh => ?_
  refine bind_complete_step (select_implements (F := VestaFp) (H := PrimaryAdvice arity UserH))
    (x := (isBase, (0, limbsToField 64 u2.x[1]))) hh
    (by simpa [selectSpec, evalShape_both, evalShape_single] using hisBaseBool) trivial
    fun secOut m hSecOut hh => ?_
  simp only [selectSpec, evalShape_both, evalShape_single, Lin.eval_zero, limbsToField_eval,
    hisBase, hu2x1] at hSecOut
  have hSecOutEq : secOut.eval env =
      if h.i = 0 then (0 : VestaFp) else ((limbsToNat 64 h.u2.x[1] : Nat) : VestaFp) := by
    rw [hSecOut]
    by_cases hi0 : h.i = 0 <;> simp [hi0]
  exact (assertEq_complete (F := VestaFp) (H := PrimaryAdvice arity UserH)
    "secondary forwarded hash").apply (n := m) (h := h) (env := env) (x := (pubIO[1], secOut))
    trivial (by simp [assertEqSpec, hPub1Eq, hSecOutEq]) trivial hh

private theorem exactCompilePrimaryAugmented_complete {arity : Nat} {UserH : Type}
    {step : StepCircuitWithAdvice arity UserH}
    {stepSpec : Spec VestaFp UserH (Vec arity) (Vec arity)}
    (hStep : LawfulStepCircuit step stepSpec)
    {c : Compiled VestaFp (PrimaryAdvice arity UserH)}
    (hcomp : compilePrimaryAugmented step = .ok c)
    {h : PrimaryAdvice arity UserH} {zNext : Vector VestaFp arity} {pubIO : Vector VestaFp 2}
    (hadv : exactPrimaryAdvice step h zNext pubIO) :
    c.isSat h (PubShape.encodePub (T := Vec 2) pubIO) = true := by
  rw [compilePrimaryAugmented_eq_compileWithPubShape hStep] at hcomp
  unfold compileWithPubShape Circuit.compile at hcomp
  obtain ⟨_, _, hwit, _, _, _, _, _⟩ := compileOps_spec hcomp
  let wires : Vector (Lin VestaFp) 2 := PubShape.pubWires (T := Vec 2) 0
  let ops := (primaryAugmentedBody step wires).ops 0
  let pub := PubShape.encodePub (T := Vec 2) pubIO
  let aux := c.witgen h pub
  let env := Env.ofArrays pub aux
  have haux : aux.size = c.shape.numAux := compileOps_witgen_size hcomp h pub
  have hpub : pub.size = PubShape.pubWidth (T := Vec 2) := by
    simp [pub, encodePub_vec_eq']
  have hcausal : OpsCausal 0 ops :=
    (primaryAugmentedBody_causal hStep 0 wires
      (by intro i hi; simp [wires, PubShape.pubWires, allWires_single])).1
  have hauxEq : aux = (extractWitness ops).foldl (runWitStep h pub) #[] := by
    change c.witness.foldl (runWitStep h pub) #[] = _
    rw [← Array.foldl_toList, hwit]
  have hsteps : StepsHonest h env 0 (extractWitness ops) := by
    have h1 := foldl_runWitStep_stepsHonest h pub (extractWitness ops) #[]
      ((opsCausal_iff_witStepsCausal 0 ops).mp hcausal)
    simpa [env, hauxEq] using h1
  have hh : Honest h env 0 ops := (honest_iff_stepsHonest h env 0 ops).mpr hsteps
  have heval : evalShape (In := Vec 2) env wires = pubIO :=
    LawfulPubShape.evalShape_pubWires_encodePub (T := Vec 2) pubIO aux
  have hc : ConstraintsHold env ops :=
    exactPrimaryAugmentedBody_complete 0 h env wires (heval.symm ▸ hadv) hh
  have hsat := (compileOps_isSat_iff_constraintsHold hcomp haux hpub).mpr hc
  simpa [Compiled.isSat, Compiled.assignment, aux, pub] using hsat

/-! ### Multi-Step Nova Completeness under `ExactHonestStep` -/

private theorem except_bind_ok_step' {ε α β : Type} {x : Except ε α} {a : α}
    {f : α → Except ε β} {r : Except ε β} (hx : x = .ok a) (hf : f a = r) :
    (x >>= f) = r := by
  rw [hx]; exact hf

private theorem ite_false_step' {α : Type} {p : Prop} [Decidable p] {a b c : α}
    (hp : ¬ p) (hb : b = c) : (if p then a else b) = c := by
  simp [hp, hb]

private theorem proveStep_recursive_eval' {arity : Nat} {UserH : Type}
    (pp : PublicParams arity UserH) (snark : RecursiveSNARK arity)
    (userAdvice : UserH) (blinding : BlindingSchedule)
    (hi_pos : 0 < snark.i)
    (hNoWrapNext : (snark.i + 1) * 2 ^ nifsChallBits < min Pasta.p Pasta.q)
    (T2 : Array PallasFp) (commT2 : Lurk.Vesta.Affine)
    (hCT2 : Lurk.Nova.Vesta.commitTChecked pp.shapeSecondary pp.ckSecondary
      snark.rU2 snark.rW2 snark.l_u2 snark.l_w2 blinding.rT2 = .ok (T2, commT2))
    (rU2' : Lurk.Nova.Vesta.RelaxedR1CSInstance)
    (hFoldU2 : snark.rU2.foldChecked snark.l_u2 commT2
      (Lurk.Nova.Vesta.NIFS.challenge pp.digest.primary snark.rU2 snark.l_u2 commT2) = .ok rU2')
    (rW2' : RelaxedR1CSWitness PallasFp)
    (hFoldW2 : snark.rW2.foldChecked snark.l_w2 T2 blinding.rT2
      (Lurk.Nova.Vesta.NIFS.challenge pp.digest.primary snark.rU2 snark.l_u2 commT2) = .ok rW2')
    (hwf1 : pp.shapePrimary.isWellFormed = true)
    (hW1_sz : (pp.compiledPrimary.witgen {
        userAdvice, ppDigest := pp.digest.primary, i := VestaFp.ofNat snark.i,
        z0 := snark.z0, zi := snark.zi,
        U2 := snark.rU2.toCycleInstance, u2 := snark.l_u2.toCycleInstance,
        commT2 := commT2.toCurvePoint, ri := snark.ri1, rNext := blinding.rNext1
      } (PubShape.encodePub (T := Vec 2)
        #v[ivcHashPrimary pp.digest.primary (snark.i + 1) snark.z0 (pp.evalStep userAdvice snark.zi)
            rU2'.toCycleInstance blinding.rNext1,
          VestaFp.ofNat (snark.l_u2.x.getD 1 PallasFp.zero).toNat])).size = pp.shapePrimary.numAux)
    (hpub1_sz : (PubShape.encodePub (T := Vec 2)
        #v[ivcHashPrimary pp.digest.primary (snark.i + 1) snark.z0 (pp.evalStep userAdvice snark.zi)
            rU2'.toCycleInstance blinding.rNext1,
          VestaFp.ofNat (snark.l_u2.x.getD 1 PallasFp.zero).toNat]).size = pp.shapePrimary.numPub)
    (hrW1_sz : snark.rW1.W.size = pp.shapePrimary.numAux)
    (hrE1_sz : snark.rW1.E.size = pp.shapePrimary.numCons)
    (hrX1_sz : snark.rU1.x.size = pp.shapePrimary.numPub)
    (T1 : Array VestaFp)
    (hT1 : Lurk.Nova.Pallas.computeCrossTermAndSatFast pp.shapePrimary snark.rU1.u
      (R1CSShape.assembleRelaxed snark.rW1.W snark.rU1.u snark.rU1.x)
      (R1CSShape.assemble (pp.compiledPrimary.witgen {
        userAdvice, ppDigest := pp.digest.primary, i := VestaFp.ofNat snark.i,
        z0 := snark.z0, zi := snark.zi,
        U2 := snark.rU2.toCycleInstance, u2 := snark.l_u2.toCycleInstance,
        commT2 := commT2.toCurvePoint, ri := snark.ri1, rNext := blinding.rNext1
      } (PubShape.encodePub (T := Vec 2)
        #v[ivcHashPrimary pp.digest.primary (snark.i + 1) snark.z0 (pp.evalStep userAdvice snark.zi)
            rU2'.toCycleInstance blinding.rNext1,
          VestaFp.ofNat (snark.l_u2.x.getD 1 PallasFp.zero).toNat]))
        (PubShape.encodePub (T := Vec 2)
          #v[ivcHashPrimary pp.digest.primary (snark.i + 1) snark.z0 (pp.evalStep userAdvice snark.zi)
              rU2'.toCycleInstance blinding.rNext1,
            VestaFp.ofNat (snark.l_u2.x.getD 1 PallasFp.zero).toNat])) = (T1, true))
    (commT1 : Lurk.Pallas.Affine)
    (hcommT1 : Lurk.Pallas.commitBlindedAffineChecked pp.ckPrimary T1 blinding.rT1 = .ok commT1)
    (u1 : Lurk.Nova.Pallas.R1CSInstance)
    (hu1 : Lurk.Nova.Pallas.commitWitnessChecked pp.ckPrimary ⟨pp.compiledPrimary.witgen {
        userAdvice, ppDigest := pp.digest.primary, i := VestaFp.ofNat snark.i,
        z0 := snark.z0, zi := snark.zi,
        U2 := snark.rU2.toCycleInstance, u2 := snark.l_u2.toCycleInstance,
        commT2 := commT2.toCurvePoint, ri := snark.ri1, rNext := blinding.rNext1
      } (PubShape.encodePub (T := Vec 2)
        #v[ivcHashPrimary pp.digest.primary (snark.i + 1) snark.z0 (pp.evalStep userAdvice snark.zi)
            rU2'.toCycleInstance blinding.rNext1,
          VestaFp.ofNat (snark.l_u2.x.getD 1 PallasFp.zero).toNat]), blinding.rW1⟩
      (PubShape.encodePub (T := Vec 2)
        #v[ivcHashPrimary pp.digest.primary (snark.i + 1) snark.z0 (pp.evalStep userAdvice snark.zi)
            rU2'.toCycleInstance blinding.rNext1,
          VestaFp.ofNat (snark.l_u2.x.getD 1 PallasFp.zero).toNat]) = .ok u1)
    (rU1' : Lurk.Nova.Pallas.RelaxedR1CSInstance)
    (hFoldU1 : snark.rU1.foldChecked u1 commT1
      (Lurk.Nova.Pallas.NIFS.challenge pp.digest.secondary snark.rU1 u1 commT1) = .ok rU1')
    (rW1' : RelaxedR1CSWitness VestaFp)
    (hFoldW1 : snark.rW1.foldChecked ⟨pp.compiledPrimary.witgen {
        userAdvice, ppDigest := pp.digest.primary, i := VestaFp.ofNat snark.i,
        z0 := snark.z0, zi := snark.zi,
        U2 := snark.rU2.toCycleInstance, u2 := snark.l_u2.toCycleInstance,
        commT2 := commT2.toCurvePoint, ri := snark.ri1, rNext := blinding.rNext1
      } (PubShape.encodePub (T := Vec 2)
        #v[ivcHashPrimary pp.digest.primary (snark.i + 1) snark.z0 (pp.evalStep userAdvice snark.zi)
            rU2'.toCycleInstance blinding.rNext1,
          VestaFp.ofNat (snark.l_u2.x.getD 1 PallasFp.zero).toNat]), blinding.rW1⟩ T1 blinding.rT1
      (Lurk.Nova.Pallas.NIFS.challenge pp.digest.secondary snark.rU1 u1 commT1) = .ok rW1')
    (hok2 : Lurk.Nova.Vesta.isSatConstraintsFast pp.shapeSecondary (pp.compiledSecondary.witgen {
        ppDigest := pp.digest.secondary, i := PallasFp.ofNat snark.i,
        U1 := snark.rU1.toCycleInstance, u1 := u1.toCycleInstance,
        commT1 := commT1.toCurvePoint, ri := snark.ri2, rNext := blinding.rNext2
      } (PubShape.encodePub (T := Vec 2)
        #v[PallasFp.ofNat (ivcHashPrimary pp.digest.primary (snark.i + 1) snark.z0
            (pp.evalStep userAdvice snark.zi) rU2'.toCycleInstance blinding.rNext1).toNat,
          ivcHashSecondary pp.digest.secondary (snark.i + 1)
            rU1'.toCycleInstance blinding.rNext2]))
      (PubShape.encodePub (T := Vec 2)
        #v[PallasFp.ofNat (ivcHashPrimary pp.digest.primary (snark.i + 1) snark.z0
            (pp.evalStep userAdvice snark.zi) rU2'.toCycleInstance blinding.rNext1).toNat,
          ivcHashSecondary pp.digest.secondary (snark.i + 1)
            rU1'.toCycleInstance blinding.rNext2]) = true)
    (l_u2 : Lurk.Nova.Vesta.R1CSInstance)
    (hl_u2 : Lurk.Nova.Vesta.commitWitnessChecked pp.ckSecondary ⟨pp.compiledSecondary.witgen {
        ppDigest := pp.digest.secondary, i := PallasFp.ofNat snark.i,
        U1 := snark.rU1.toCycleInstance, u1 := u1.toCycleInstance,
        commT1 := commT1.toCurvePoint, ri := snark.ri2, rNext := blinding.rNext2
      } (PubShape.encodePub (T := Vec 2)
        #v[PallasFp.ofNat (ivcHashPrimary pp.digest.primary (snark.i + 1) snark.z0
            (pp.evalStep userAdvice snark.zi) rU2'.toCycleInstance blinding.rNext1).toNat,
          ivcHashSecondary pp.digest.secondary (snark.i + 1)
            rU1'.toCycleInstance blinding.rNext2]), blinding.rW2⟩
      (PubShape.encodePub (T := Vec 2)
        #v[PallasFp.ofNat (ivcHashPrimary pp.digest.primary (snark.i + 1) snark.z0
            (pp.evalStep userAdvice snark.zi) rU2'.toCycleInstance blinding.rNext1).toNat,
          ivcHashSecondary pp.digest.secondary (snark.i + 1)
            rU1'.toCycleInstance blinding.rNext2]) = .ok l_u2) :
    RecursiveSNARK.step pp snark userAdvice blinding = .ok {
      rU1 := rU1', rW1 := rW1', rU2 := rU2', rW2 := rW2',
      l_u2,
      l_w2 := ⟨pp.compiledSecondary.witgen {
        ppDigest := pp.digest.secondary, i := PallasFp.ofNat snark.i,
        U1 := snark.rU1.toCycleInstance, u1 := u1.toCycleInstance,
        commT1 := commT1.toCurvePoint, ri := snark.ri2, rNext := blinding.rNext2
      } (PubShape.encodePub (T := Vec 2)
        #v[PallasFp.ofNat (ivcHashPrimary pp.digest.primary (snark.i + 1) snark.z0
            (pp.evalStep userAdvice snark.zi) rU2'.toCycleInstance blinding.rNext1).toNat,
          ivcHashSecondary pp.digest.secondary (snark.i + 1)
            rU1'.toCycleInstance blinding.rNext2]), blinding.rW2⟩,
      z0 := snark.z0, zi := pp.evalStep userAdvice snark.zi, i := snark.i + 1,
      ri1 := blinding.rNext1, ri2 := blinding.rNext2
    } := by
  unfold RecursiveSNARK.step RecursiveSNARK.proveStep
  refine ite_false_step' (by simp [Nat.ne_of_gt hi_pos]) ?_
  refine ite_false_step' (by omega) ?_
  refine ite_false_step' (by simp) ?_
  refine except_bind_ok_step' hCT2 ?_
  refine except_bind_ok_step' hFoldU2 ?_
  refine ite_false_step' (by
    simp only [hwf1, Bool.not_true, Bool.false_or, Bool.or_eq_true, bne_iff_ne, ne_eq,
      not_or, Classical.not_not]
    exact ⟨hW1_sz, hpub1_sz⟩) ?_
  refine ite_false_step' (by simp [hrW1_sz, hrE1_sz, hrX1_sz]) ?_
  have hT1_1 : (Lurk.Nova.Pallas.computeCrossTermAndSatFast pp.shapePrimary snark.rU1.u _ _).1 = T1 :=
    congrArg Prod.fst hT1
  have hT1_2 : (Lurk.Nova.Pallas.computeCrossTermAndSatFast pp.shapePrimary snark.rU1.u _ _).2 = true :=
    congrArg Prod.snd hT1
  refine ite_false_step' (by
    intro h; rw [Bool.not_eq_true'] at h; exact Bool.false_ne_true (h.symm.trans hT1_2)) ?_
  refine except_bind_ok_step' (hT1_1.symm ▸ hcommT1) ?_
  refine except_bind_ok_step' hu1 ?_
  refine except_bind_ok_step' hFoldU1 ?_
  refine except_bind_ok_step' hl_u2 ?_
  refine ite_false_step' (by
    intro h; rw [Bool.not_eq_true'] at h; exact Bool.false_ne_true (h.symm.trans hok2)) ?_
  refine except_bind_ok_step' (hT1_1.symm ▸ hFoldW1) ?_
  refine except_bind_ok_step' hFoldW2 ?_
  rfl

private theorem zero_lt_pasta_p' : 0 < Pasta.p := by decide

private theorem pasta_q_lt_256' : Pasta.q < (2 ^ 64) ^ 4 := by decide

/-- Base-case (`i = 0`) constructor for `exactPrimaryAdvice` using `PrimaryAdvice.mkBase`
(the `ExactHonestStep` analogue of `primaryAugmentedAdvice_mkBase`). Stated over abstract
`ppDigest`, `z0`, `zNext`, and `pub0` so that discharging the outgoing-hash conjunct never has to
unfold `PublicParams.evalStep` or `ivcHashPrimary` at concrete `PublicParams`. -/
private theorem exactPrimaryAdvice_mkBase {arity : Nat} {UserH : Type}
    {step : StepCircuitWithAdvice arity UserH}
    (userAdvice : UserH) (ppDigest : VestaFp) (z0 zNext : Vector VestaFp arity)
    (rNext pub0 : VestaFp)
    (hExact : ExactHonestStep step userAdvice z0 zNext)
    (hPub0 : pub0 = ivcHashPrimary ppDigest 1 z0 zNext (defaultCycleRelaxedInstance 2 4) rNext) :
    exactPrimaryAdvice step (PrimaryAdvice.mkBase userAdvice ppDigest z0 rNext) zNext
      #v[pub0, 0] := by
  refine ⟨fun _ => rfl, fun hne => absurd rfl hne,
    cycleRunningValid_default Lurk.Vesta.b 64 2 4,
    fun j hj => by
      simp only [PrimaryAdvice.mkBase]
      rw [limbsToNat_defaultCycleRelaxedInstance]; decide,
    ⟨onCurve_inf Lurk.Vesta.b, onCurve_inf Lurk.Vesta.b⟩,
    fun j hj => by
      simp only [PrimaryAdvice.mkBase, defaultCycleR1CSInstance, Vector.getElem_replicate]
      exact ⟨limbsBounded_defaultZeroLimbs 64 4, by rw [limbsToNat_defaultZeroLimbs]; decide⟩,
    hExact, ?_, by simp [PrimaryAdvice.mkBase]⟩
  have h1 : (0 : VestaFp) + 1 = VestaFp.ofNat 1 := by
    rw [zero_add]
    exact (Nat.cast_one (R := VestaFp)).symm
  simpa [PrimaryAdvice.mkBase, primaryNextU2, ivcHashPrimary, ivcHashPrimaryOut,
    primaryIVCHashOut, h1] using hPub0

/-- Base-step (`0 → 1`) completeness of `RecursiveSNARK.init` under `ExactHonestStep`
(without `StepDeterministic`). -/
theorem exactNova_init_complete {arity : Nat} {UserH : Type}
    {step : StepCircuitWithAdvice arity UserH}
    {stepSpec : Spec VestaFp UserH (Vec arity) (Vec arity)}
    {pp : PublicParams arity UserH}
    (hComp : CompiledPublicParams step pp) (hStep : LawfulStepCircuit step stepSpec)
    (hPed1 : Lurk.Nova.Pallas.PedersenHomomorphic pp.ckPrimary)
    (hPed2 : Lurk.Nova.Vesta.PedersenHomomorphic pp.ckSecondary)
    (z0 z1 : Vector VestaFp arity) (userAdvice : UserH)
    (hPre : stepSpec.pre z0)
    (hExact : ExactHonestStep step userAdvice z0 z1)
    (blinding : BlindingSchedule := {}) :
    ∃ snark : RecursiveSNARK arity,
      RecursiveSNARK.init pp z0 userAdvice blinding = .ok snark ∧
      snark.zi = z1 ∧
      IVCInvariant stepSpec pp z0 1 snark := by
  have hval := (PublicParams.isValid_eq_true_iff pp).mp hComp.valid
  obtain ⟨_, hwf1, hwf2, hck1Ge, _, hck2Ge, _, _, _, _⟩ := hval
  have hnumPub1 : pp.shapePrimary.numPub = 2 := by
    rw [hComp.shapePrim]; exact compiledPrimary_numPub' hStep hComp.primComp
  have hnumPub2 : pp.shapeSecondary.numPub = 2 := by
    rw [hComp.shapeSec]; exact compiledSecondary_numPub' hComp.secComp
  have hAux1 : pp.shapePrimary.numAux ≤ pp.ckPrimary.gens.size :=
    le_trans (Nat.le_max_left _ _) hck1Ge
  have hAux2 : pp.shapeSecondary.numAux ≤ pp.ckSecondary.gens.size :=
    le_trans (Nat.le_max_left _ _) hck2Ge
  obtain ⟨rfl, hPostFn⟩ := exactHonestStep_evalStep_eq hComp hStep hExact
  have hPost := hPostFn hPre
  set zNext := pp.evalStep userAdvice z0
  set rU1 := Lurk.Nova.Pallas.RelaxedR1CSInstance.default 2
  set rW1 := RelaxedR1CSWitness.default (F := VestaFp) pp.shapePrimary
  set rU2 := Lurk.Nova.Vesta.RelaxedR1CSInstance.default 2
  set rW2 := RelaxedR1CSWitness.default (F := PallasFp) pp.shapeSecondary
  have hrU1_sat : Lurk.Nova.Pallas.isSatRelaxed pp.shapePrimary pp.ckPrimary rU1 rW1 = true := by
    have hdef := Lurk.Nova.Pallas.isSatRelaxed_default hPed1 pp.shapePrimary hwf1 hck1Ge
    simpa [rU1, rW1, hnumPub1] using hdef
  have hrU2_sat : Lurk.Nova.Vesta.isSatRelaxed pp.shapeSecondary pp.ckSecondary rU2 rW2 = true := by
    have hdef := Lurk.Nova.Vesta.isSatRelaxed_default hPed2 pp.shapeSecondary hwf2 hck2Ge
    simpa [rU2, rW2, hnumPub2] using hdef
  set h1Out := ivcHashPrimary pp.digest.primary 1 z0 zNext rU2.toCycleInstance blinding.rNext1
  set pub1 : Array VestaFp := PubShape.encodePub (T := Vec 2) #v[h1Out, VestaFp.zero]
  set adv1 : PrimaryAdvice arity UserH :=
    PrimaryAdvice.mkBase userAdvice pp.digest.primary z0 blinding.rNext1
  have hadv1 : exactPrimaryAdvice step adv1 zNext #v[h1Out, 0] := by
    refine exactPrimaryAdvice_mkBase userAdvice pp.digest.primary z0 zNext blinding.rNext1 h1Out
      hExact ?_
    have hdef2 : rU2.toCycleInstance = defaultCycleRelaxedInstance (F := VestaFp) 2 4 :=
      Lurk.Nova.Vesta.toCycleInstanceWith_default 2
    rw [← hdef2]
  have hprimSatC : pp.compiledPrimary.isSat adv1 pub1 = true :=
    exactCompilePrimaryAugmented_complete hStep hComp.primComp hadv1
  set W1 := pp.compiledPrimary.witgen adv1 pub1
  have hW1_sz : W1.size = pp.shapePrimary.numAux := by
    rw [hComp.shapePrim]; exact compiledPrimary_witgen_size' hStep hComp.primComp adv1 pub1
  have hpub1_sz : pub1.size = pp.shapePrimary.numPub := by
    rw [hnumPub1]; exact encodePub_vec2_size' _ _
  have hok1 : Lurk.Nova.Pallas.isSatConstraintsFast pp.shapePrimary W1 pub1 = true := by
    rw [Lurk.Nova.Pallas.isSatConstraintsFast_eq,
      isSatConstraints_iff_r1cs_isSat _ _ _ hwf1 hW1_sz hpub1_sz]
    rw [hComp.shapePrim]
    simpa [R1CSShape.ofCompiled, Compiled.isSat, Compiled.assignment] using hprimSatC
  set w1 : R1CSWitness VestaFp := ⟨W1, blinding.rW1⟩
  have hu1_chk : Lurk.Nova.Pallas.commitWitnessChecked pp.ckPrimary w1 pub1 =
      .ok (Lurk.Nova.Pallas.commitWitness pp.ckPrimary w1 pub1) :=
    (Lurk.Nova.Pallas.commitWitnessChecked_eq_ok_iff ..).mpr ⟨hW1_sz ▸ hAux1, rfl⟩
  set u1 := Lurk.Nova.Pallas.commitWitness pp.ckPrimary w1 pub1
  have hu1_sat : Lurk.Nova.Pallas.isSat pp.shapePrimary pp.ckPrimary u1 w1 = true := by
    rw [Lurk.Nova.Pallas.isSat_eq_true_iff]
    refine ⟨hAux1, (isSatConstraints_eq_true_iff ..).mp
      (by rwa [← Lurk.Nova.Pallas.isSatConstraintsFast_eq]), rfl⟩
  have hnoWrap0 : rU1.u.toNat + 2 ^ nifsChallBits < min Pasta.p Pasta.q := by
    have hu0 : rU1.u.toNat = 0 := FieldModel.toNat_zero (F := VestaFp)
    rw [hu0, zero_add]; exact two_pow_128_lt_min_pasta'
  have hnifs1 := Lurk.Nova.Pallas.NIFS.prove_verify_complete hPed1 pp.digest.secondary pp.shapePrimary
    hrU1_sat hu1_sat hnoWrap0 blinding.rT1
  set T1 := (Lurk.Nova.Pallas.commitT pp.shapePrimary pp.ckPrimary rU1 rW1 u1 w1 blinding.rT1).1
  set commT1 := (Lurk.Nova.Pallas.commitT pp.shapePrimary pp.ckPrimary rU1 rW1 u1 w1 blinding.rT1).2
  set r1 := Lurk.Nova.Pallas.NIFS.challenge pp.digest.secondary rU1 u1 commT1
  set rU1' := rU1.fold u1 commT1 r1
  set rW1' := rW1.fold w1 T1 blinding.rT1 r1
  have hfold1 := Lurk.Nova.Pallas.isSatRelaxed_fold hPed1 pp.shapePrimary hrU1_sat hu1_sat
    blinding.rT1 r1
  have hCT1_chk : Lurk.Nova.Pallas.commitTChecked pp.shapePrimary pp.ckPrimary rU1 rW1 u1 w1
      blinding.rT1 = .ok (T1, commT1) := hfold1.1
  have hFoldU1_chk : rU1.foldChecked u1 commT1 r1 = .ok rU1' := hfold1.2.1
  have hFoldW1_chk : rW1.foldChecked w1 T1 blinding.rT1 r1 = .ok rW1' := hfold1.2.2.1
  have hrU1'_sat : Lurk.Nova.Pallas.isSatRelaxed pp.shapePrimary pp.ckPrimary rU1' rW1' = true :=
    hfold1.2.2.2
  have hrU1'_onW : rU1'.commW.isOnCurve = true := hnifs1.2.2.2.1
  have hrU1'_onE : rU1'.commE.isOnCurve = true := hnifs1.2.2.2.2.1
  have hrU1'_u : rU1'.u.toNat = rU1.u.toNat + r1.toNat := hnifs1.2.2.2.2.2.1
  have hrU1'_xsz : rU1'.x.size = 2 := hnumPub1 ▸ hnifs1.2.2.2.2.2.2.1
  have hrU1'_cyc : rU1'.toCycleInstance =
      secondaryNIFSFold pp.digest.secondary (defaultCycleRelaxedInstance 2 4)
        u1.toCycleInstance commT1.toCurvePoint := by
    have hc := hnifs1.2.2.2.2.2.2.2
    rw [hnumPub1] at hc
    have hdef1 : rU1.toCycleInstance = defaultCycleRelaxedInstance (F := PallasFp) 2 4 :=
      Lurk.Nova.Pallas.toCycleInstanceWith_default 2
    rw [← hdef1]
    exact hc
  set h2Out := ivcHashSecondary pp.digest.secondary 1 rU1'.toCycleInstance blinding.rNext2
  set pub2 : Array PallasFp := PubShape.encodePub (T := Vec 2) #v[PallasFp.ofNat h1Out.toNat, h2Out]
  set adv2 : SecondaryAdvice :=
    SecondaryAdvice.mkBase pp.digest.secondary u1.toCycleInstance commT1.toCurvePoint blinding.rNext2
  have hh1Out_lt : h1Out.toNat < 2 ^ novaHashBits :=
    (primaryIVCHashOut_props pp.digest.primary (VestaFp.ofNat 1) z0 zNext
      rU2.toCycleInstance blinding.rNext1).2.2
  have hpub2_0_toNat : (PallasFp.ofNat h1Out.toNat).toNat = h1Out.toNat := by
    rw [PallasFp.toNat_natCast, Nat.mod_eq_of_lt (lt_trans hh1Out_lt two_pow_250_lt_p')]
  have hu1_x0 : u1.toCycleInstance.x[0] = natToLimbs (F := PallasFp) 4 64 h1Out.toNat := by
    rw [pallas_commitWitness_toCycleInstance_x' _ _ _ 0 (by omega), encodePub_vec2_getD0']
  have hu1_x1 : u1.toCycleInstance.x[1] = defaultZeroLimbs (F := PallasFp) 4 := by
    have h0 : VestaFp.zero.toNat = 0 := FieldModel.toNat_zero (F := VestaFp)
    rw [pallas_commitWitness_toCycleInstance_x' _ _ _ 1 (by omega), encodePub_vec2_getD1', h0]
    exact natToLimbs_zero_eq_default_pallas'
  have hu1_onW : u1.commW.isOnCurve = true :=
    hPed1.commitBlindedAffine_isOnCurve W1 blinding.rW1 (hW1_sz ▸ hAux1)
  have hT1_sz : T1.size = pp.shapePrimary.numCons := by
    have hTspec := Lurk.Nova.Pallas.commitT_eq_spec hPed1 pp.shapePrimary rU1 rW1 u1 w1 blinding.rT1
      (le_trans (Nat.le_max_right _ _) hck1Ge)
    have hTeq : T1 = computeCrossTerm pp.shapePrimary rU1.u
        (R1CSShape.assembleRelaxed rW1.W rU1.u rU1.x) (R1CSShape.assemble w1.W u1.x) := hTspec.1
    rw [hTeq, computeCrossTerm_size]
  have hcommT1_on : commT1.isOnCurve = true := by
    have hTspec := Lurk.Nova.Pallas.commitT_eq_spec hPed1 pp.shapePrimary rU1 rW1 u1 w1 blinding.rT1
      (le_trans (Nat.le_max_right _ _) hck1Ge)
    have hceq : commT1 = Lurk.Pallas.commitBlindedAffine pp.ckPrimary T1 blinding.rT1 := hTspec.2
    rw [hceq]
    exact hPed1.commitBlindedAffine_isOnCurve T1 blinding.rT1
      (hT1_sz ▸ le_trans (Nat.le_max_right _ _) hck1Ge)
  have hadv2 : secondaryAugmentedAdvice adv2 #v[PallasFp.ofNat h1Out.toNat, h2Out] := by
    have hbase := secondaryAugmentedAdvice_mkBase pp.digest.secondary u1.toCycleInstance
      commT1.toCurvePoint blinding.rNext2 (PallasFp.ofNat h1Out.toNat)
      hu1_x1
      ⟨Lurk.Nova.Pallas.onCurve_toCurvePoint hu1_onW, Lurk.Nova.Pallas.onCurve_toCurvePoint hcommT1_on⟩
      (by rw [hu1_x0]; exact limbsBounded_natToLimbs pallas_two_pow_64_le _)
      (by rw [hpub2_0_toNat]; exact hh1Out_lt)
      (by
        rw [hu1_x0, hpub2_0_toNat]
        exact limbsToNat_natToLimbs pallas_two_pow_64_le
          (lt_trans hh1Out_lt (lt_trans two_pow_250_lt_q' (by decide : Pasta.q < (2 ^ 64) ^ 4))))
    rw [← hrU1'_cyc] at hbase
    exact hbase
  have hsecSatC : pp.compiledSecondary.isSat adv2 pub2 = true :=
    compileSecondaryAugmented_complete hComp.secComp hadv2
  set W2 := pp.compiledSecondary.witgen adv2 pub2
  have hW2_sz : W2.size = pp.shapeSecondary.numAux := by
    rw [hComp.shapeSec]; exact compiledSecondary_witgen_size' hComp.secComp adv2 pub2
  have hpub2_sz : pub2.size = pp.shapeSecondary.numPub := by
    rw [hnumPub2]; exact encodePub_vec2_size' _ _
  have hok2 : Lurk.Nova.Vesta.isSatConstraintsFast pp.shapeSecondary W2 pub2 = true := by
    rw [Lurk.Nova.Vesta.isSatConstraintsFast_eq,
      isSatConstraints_iff_r1cs_isSat _ _ _ hwf2 hW2_sz hpub2_sz]
    rw [hComp.shapeSec]
    simpa [R1CSShape.ofCompiled, Compiled.isSat, Compiled.assignment] using hsecSatC
  set l_w2 : R1CSWitness PallasFp := ⟨W2, blinding.rW2⟩
  have hl_u2_chk : Lurk.Nova.Vesta.commitWitnessChecked pp.ckSecondary l_w2 pub2 =
      .ok (Lurk.Nova.Vesta.commitWitness pp.ckSecondary l_w2 pub2) :=
    (Lurk.Nova.Vesta.commitWitnessChecked_eq_ok_iff ..).mpr ⟨hW2_sz ▸ hAux2, rfl⟩
  set l_u2 := Lurk.Nova.Vesta.commitWitness pp.ckSecondary l_w2 pub2
  have hl_u2_sat : Lurk.Nova.Vesta.isSat pp.shapeSecondary pp.ckSecondary l_u2 l_w2 = true := by
    rw [Lurk.Nova.Vesta.isSat_eq_true_iff]
    refine ⟨hAux2, (isSatConstraints_eq_true_iff ..).mp
      (by rwa [← Lurk.Nova.Vesta.isSatConstraintsFast_eq]), rfl⟩
  have hl_u2_on : l_u2.commW.isOnCurve = true :=
    hPed2.commitBlindedAffine_isOnCurve W2 blinding.rW2 (hW2_sz ▸ hAux2)
  let snark : RecursiveSNARK arity := {
    rU1 := rU1', rW1 := rW1', rU2, rW2, l_u2, l_w2,
    z0, zi := zNext, i := 1, ri1 := blinding.rNext1, ri2 := blinding.rNext2
  }
  refine ⟨snark, ?_, rfl, ?_⟩
  · unfold RecursiveSNARK.init RecursiveSNARK.proveStep
    have h1ge : ¬ 1 * 2 ^ nifsChallBits ≥ min Pasta.p Pasta.q := by
      have h := two_pow_128_lt_min_pasta'; omega
    simp only [h1ge, ↓reduceIte]
    have hTaskOk1 : (Task.spawn fun _ =>
        Lurk.Nova.Pallas.isSatConstraintsFast pp.shapePrimary W1 pub1).get =
        Lurk.Nova.Pallas.isSatConstraintsFast pp.shapePrimary W1 pub1 := rfl
    have hTaskW1 : (Task.spawn fun _ => rW1.foldChecked w1 T1 blinding.rT1 r1).get =
        rW1.foldChecked w1 T1 blinding.rT1 r1 := rfl
    have hTaskOk2 : (Task.spawn fun _ =>
        Lurk.Nova.Vesta.isSatConstraintsFast pp.shapeSecondary W2 pub2).get =
        Lurk.Nova.Vesta.isSatConstraintsFast pp.shapeSecondary W2 pub2 := rfl
    dsimp only [bind, Except.bind, pure, Except.pure]
    rw [hu1_chk]
    dsimp only
    rw [hTaskOk1, hok1]
    simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    rw [hCT1_chk]
    dsimp only
    rw [hFoldU1_chk]
    dsimp only
    rw [hl_u2_chk]
    dsimp only
    rw [hTaskOk2, hok2]
    simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    rw [hTaskW1, hFoldW1_chk]
  · refine ⟨by omega, rfl, rfl, by simpa using two_pow_128_lt_min_pasta', ?_, ?_,
      hrU1'_xsz, Array.size_replicate,
      encodePub_vec2_size' _ _, hrU1'_onW, hrU1'_onE,
      Lurk.Nova.Vesta.isOnCurve_inf, Lurk.Nova.Vesta.isOnCurve_inf, hl_u2_on,
      encodePub_vec2_getD0' _ _, encodePub_vec2_getD1' _ _,
      hrU1'_sat, hrU2_sat, hl_u2_sat,
      StepChain.succ (StepChain.zero z0) hPost⟩
    · dsimp only [snark]
      have hu0 : rU1.u.toNat = 0 := FieldModel.toNat_zero (F := VestaFp)
      have hr1lt : r1.toNat < 2 ^ nifsChallBits := Lurk.Nova.Pallas.NIFS.challenge_lt ..
      omega
    · dsimp only [snark]
      have hu0 : rU2.u.toNat = 0 := FieldModel.toNat_zero (F := PallasFp)
      omega

/-- Recursive-step (`k → k + 1`) completeness of `RecursiveSNARK.step` under `ExactHonestStep`
(without `StepDeterministic`). -/
theorem exactNova_step_complete {arity : Nat} {UserH : Type}
    {step : StepCircuitWithAdvice arity UserH}
    {stepSpec : Spec VestaFp UserH (Vec arity) (Vec arity)}
    {pp : PublicParams arity UserH}
    (hComp : CompiledPublicParams step pp) (hStep : LawfulStepCircuit step stepSpec)
    (hPed1 : Lurk.Nova.Pallas.PedersenHomomorphic pp.ckPrimary)
    (hPed2 : Lurk.Nova.Vesta.PedersenHomomorphic pp.ckSecondary)
    {z0 zNext : Vector VestaFp arity} {k : Nat} {snark : RecursiveSNARK arity}
    (hinv : IVCInvariant stepSpec pp z0 k snark)
    (hNoWrapNext : (k + 1) * 2 ^ nifsChallBits < min Pasta.p Pasta.q)
    (userAdvice : UserH)
    (hPre : stepSpec.pre snark.zi)
    (hExact : ExactHonestStep step userAdvice snark.zi zNext)
    (blinding : BlindingSchedule := {}) :
    ∃ snark' : RecursiveSNARK arity,
      RecursiveSNARK.step pp snark userAdvice blinding = .ok snark' ∧
      snark'.zi = zNext ∧
      IVCInvariant stepSpec pp z0 (k + 1) snark' := by
  have hval := (PublicParams.isValid_eq_true_iff pp).mp hComp.valid
  obtain ⟨_, hwf1, hwf2, hck1Ge, _, hck2Ge, _, _, _, _⟩ := hval
  have hnumPub1 : pp.shapePrimary.numPub = 2 := by
    rw [hComp.shapePrim]; exact compiledPrimary_numPub' hStep hComp.primComp
  have hnumPub2 : pp.shapeSecondary.numPub = 2 := by
    rw [hComp.shapeSec]; exact compiledSecondary_numPub' hComp.secComp
  have hAux1 : pp.shapePrimary.numAux ≤ pp.ckPrimary.gens.size :=
    le_trans (Nat.le_max_left _ _) hck1Ge
  have hCons1 : pp.shapePrimary.numCons ≤ pp.ckPrimary.gens.size :=
    le_trans (Nat.le_max_right _ _) hck1Ge
  have hAux2 : pp.shapeSecondary.numAux ≤ pp.ckSecondary.gens.size :=
    le_trans (Nat.le_max_left _ _) hck2Ge
  have hCons2 : pp.shapeSecondary.numCons ≤ pp.ckSecondary.gens.size :=
    le_trans (Nat.le_max_right _ _) hck2Ge
  have hk_pos : 0 < k := hinv.step_pos
  have hk_lt_p : k < Pasta.p := by
    calc k = k * 1 := (Nat.mul_one k).symm
      _ ≤ k * 2 ^ nifsChallBits := Nat.mul_le_mul_left k Nat.one_le_two_pow
      _ < min Pasta.p Pasta.q := hinv.noWrap_k
      _ ≤ Pasta.p := Nat.min_le_left _ _
  have hk_lt_q : k < Pasta.q := lt_trans hk_lt_p pasta_p_lt_vesta_modulus
  have hnoWrap2 : snark.rU2.u.toNat + 2 ^ nifsChallBits < min Pasta.p Pasta.q := by
    have hle := hinv.rU2_u_le
    have hnw := hinv.noWrap_k
    have hsub : (k - 1) * 2 ^ nifsChallBits + 2 ^ nifsChallBits = k * 2 ^ nifsChallBits := by
      cases k with
      | zero => omega
      | succ m => simp [Nat.succ_mul]
    omega
  have hnifs2 := Lurk.Nova.Vesta.NIFS.prove_verify_complete hPed2 pp.digest.primary pp.shapeSecondary
    hinv.sat_rU2 hinv.sat_l_u2 hnoWrap2 blinding.rT2
  set T2 := (Lurk.Nova.Vesta.commitT pp.shapeSecondary pp.ckSecondary snark.rU2 snark.rW2
    snark.l_u2 snark.l_w2 blinding.rT2).1
  set commT2 := (Lurk.Nova.Vesta.commitT pp.shapeSecondary pp.ckSecondary snark.rU2 snark.rW2
    snark.l_u2 snark.l_w2 blinding.rT2).2
  set r2 := Lurk.Nova.Vesta.NIFS.challenge pp.digest.primary snark.rU2 snark.l_u2 commT2
  set rU2' := snark.rU2.fold snark.l_u2 commT2 r2
  set rW2' := snark.rW2.fold snark.l_w2 T2 blinding.rT2 r2
  have hfold2 := Lurk.Nova.Vesta.isSatRelaxed_fold hPed2 pp.shapeSecondary
    hinv.sat_rU2 hinv.sat_l_u2 blinding.rT2 r2
  have hCT2_chk : Lurk.Nova.Vesta.commitTChecked pp.shapeSecondary pp.ckSecondary snark.rU2 snark.rW2
      snark.l_u2 snark.l_w2 blinding.rT2 = .ok (T2, commT2) := hfold2.1
  have hFoldU2_chk : snark.rU2.foldChecked snark.l_u2 commT2 r2 = .ok rU2' := hfold2.2.1
  have hFoldW2_chk : snark.rW2.foldChecked snark.l_w2 T2 blinding.rT2 r2 = .ok rW2' := hfold2.2.2.1
  have hrU2'_sat : Lurk.Nova.Vesta.isSatRelaxed pp.shapeSecondary pp.ckSecondary rU2' rW2' = true :=
    hfold2.2.2.2
  have hrU2'_onW : rU2'.commW.isOnCurve = true := hnifs2.2.2.2.1
  have hrU2'_onE : rU2'.commE.isOnCurve = true := hnifs2.2.2.2.2.1
  have hrU2'_u : rU2'.u.toNat = snark.rU2.u.toNat + r2.toNat := hnifs2.2.2.2.2.2.1
  have hrU2'_xsz : rU2'.x.size = 2 := hnumPub2 ▸ hnifs2.2.2.2.2.2.2.1
  have hrU2'_cyc : rU2'.toCycleInstance =
      primaryNIFSFold pp.digest.primary snark.rU2.toCycleInstance
        snark.l_u2.toCycleInstance commT2.toCurvePoint := by
    have hc := hnifs2.2.2.2.2.2.2.2
    rw [hnumPub2] at hc
    exact hc
  have hT2_sz : T2.size = pp.shapeSecondary.numCons := by
    have hTspec := Lurk.Nova.Vesta.commitT_eq_spec hPed2 pp.shapeSecondary snark.rU2 snark.rW2
      snark.l_u2 snark.l_w2 blinding.rT2 hCons2
    have hTeq : T2 = computeCrossTerm pp.shapeSecondary snark.rU2.u
        (R1CSShape.assembleRelaxed snark.rW2.W snark.rU2.u snark.rU2.x)
        (R1CSShape.assemble snark.l_w2.W snark.l_u2.x) := hTspec.1
    rw [hTeq, computeCrossTerm_size]
  have hcommT2_on : commT2.isOnCurve = true := by
    have hTspec := Lurk.Nova.Vesta.commitT_eq_spec hPed2 pp.shapeSecondary snark.rU2 snark.rW2
      snark.l_u2 snark.l_w2 blinding.rT2 hCons2
    have hceq : commT2 = Lurk.Vesta.commitBlindedAffine pp.ckSecondary T2 blinding.rT2 := hTspec.2
    rw [hceq]
    exact hPed2.commitBlindedAffine_isOnCurve T2 blinding.rT2 (hT2_sz ▸ hCons2)
  obtain ⟨hevalEq, hPostFn⟩ := exactHonestStep_evalStep_eq hComp hStep hExact
  have hPost : stepSpec.post snark.zi zNext := hPostFn hPre
  set zNextEval := pp.evalStep userAdvice snark.zi
  have hzNextEq : zNextEval = zNext := hevalEq
  set h1Out := ivcHashPrimary pp.digest.primary (k + 1) snark.z0 zNextEval
    rU2'.toCycleInstance blinding.rNext1
  set secFwd : VestaFp := VestaFp.ofNat (snark.l_u2.x.getD 1 PallasFp.zero).toNat
  set pub1 : Array VestaFp := PubShape.encodePub (T := Vec 2) #v[h1Out, secFwd]
  set adv1 : PrimaryAdvice arity UserH := {
    userAdvice, ppDigest := pp.digest.primary, i := VestaFp.ofNat k,
    z0 := snark.z0, zi := snark.zi,
    U2 := snark.rU2.toCycleInstance, u2 := snark.l_u2.toCycleInstance,
    commT2 := commT2.toCurvePoint, ri := snark.ri1, rNext := blinding.rNext1
  }
  have hikV_ne : VestaFp.ofNat k ≠ (0 : VestaFp) := vestaFp_ofNat_ne_zero' hk_pos hk_lt_q
  have hadv1 : exactPrimaryAdvice step adv1 zNextEval #v[h1Out, secFwd] := by
    refine ⟨fun h0 => absurd h0 hikV_ne, fun _ => ?_,
      Lurk.Nova.Vesta.cycleRunningValid_toCycleInstanceWith hinv.rU2_commW_onCurve hinv.rU2_commE_onCurve,
      fun j hj => (Lurk.Nova.Vesta.toCycleInstanceWith_relaxed_x_canonical snark.rU2 j hj).2,
      ⟨Lurk.Nova.Vesta.onCurve_toCurvePoint hinv.l_u2_commW_onCurve,
       Lurk.Nova.Vesta.onCurve_toCurvePoint hcommT2_on⟩,
      fun j hj => Lurk.Nova.Vesta.toCycleInstanceWith_r1cs_x_canonical snark.l_u2 j hj,
      hzNextEq.symm ▸ hExact, ?_, ?_⟩
    · simp only [adv1, Lurk.Nova.Vesta.R1CSInstance.toCycleInstance,
        Lurk.Nova.Vesta.R1CSInstance.toCycleInstanceWith, Vector.getElem_ofFn, hinv.z0_eq]
      have h0eq : snark.l_u2.x.getD 0 PallasFp.zero =
          PallasFp.ofNat (ivcHashPrimary pp.digest.primary k z0 snark.zi
            snark.rU2.toCycleInstance snark.ri1).toNat := hinv.hash_primary
      rw [h0eq, PallasFp.toNat_natCast]
      have hlt250 : (ivcHashPrimary pp.digest.primary k z0 snark.zi
          snark.rU2.toCycleInstance snark.ri1).toNat < 2 ^ novaHashBits :=
        (primaryIVCHashOut_props pp.digest.primary (VestaFp.ofNat k) z0 snark.zi
          snark.rU2.toCycleInstance snark.ri1).2.2
      rw [Nat.mod_eq_of_lt (lt_trans hlt250 two_pow_250_lt_p')]
      exact (primaryIVCHashOut_hLimbs_eq' pp.digest.primary (VestaFp.ofNat k) z0 snark.zi
        snark.rU2.toCycleInstance snark.ri1).symm
    · simp only [adv1, primaryNextU2, hikV_ne, ↓reduceIte, vestaFp_ofNat_add_one',
        primaryIVCHashOut_ofNat, ← hrU2'_cyc]
      rfl
    · simp only [adv1, hikV_ne, ↓reduceIte, Lurk.Nova.Vesta.R1CSInstance.toCycleInstance,
        Lurk.Nova.Vesta.R1CSInstance.toCycleInstanceWith, Vector.getElem_ofFn, secFwd]
      have hltP : (snark.l_u2.x.getD 1 PallasFp.zero).toNat < Pasta.p :=
        FieldModel.toNat_lt (F := PallasFp) _
      rw [limbsToNat_natToLimbs vesta_two_pow_64_le
        (lt_trans hltP (by decide : Pasta.p < (2 ^ 64) ^ 4))]
      rfl
  have hprimSatC : pp.compiledPrimary.isSat adv1 pub1 = true :=
    exactCompilePrimaryAugmented_complete hStep hComp.primComp hadv1
  set W1 := pp.compiledPrimary.witgen adv1 pub1
  have hW1_sz : W1.size = pp.shapePrimary.numAux := by
    rw [hComp.shapePrim]; exact compiledPrimary_witgen_size' hStep hComp.primComp adv1 pub1
  have hpub1_sz : pub1.size = pp.shapePrimary.numPub := by
    rw [hnumPub1]; exact encodePub_vec2_size' _ _
  have hsat1_raw : pp.shapePrimary.r1cs.isSat (R1CS.assemble W1 pub1) = true := by
    rw [hComp.shapePrim]
    simpa [R1CSShape.ofCompiled, Compiled.isSat, Compiled.assignment] using hprimSatC
  have hsat1_cons : pp.shapePrimary.SatConstraints W1 pub1 :=
    (isSatConstraints_eq_true_iff ..).mp
      ((isSatConstraints_iff_r1cs_isSat _ _ _ hwf1 hW1_sz hpub1_sz).mpr hsat1_raw)
  have hr1_unp := (Lurk.Nova.Pallas.isSatRelaxed_eq_true_iff hPed1 pp.shapePrimary snark.rU1 snark.rW1).mp hinv.sat_rU1
  obtain ⟨_, ⟨_, hrW1_sz, hrE1_sz, hrX1_sz, _⟩, _, _⟩ := hr1_unp
  set w1 : R1CSWitness VestaFp := ⟨W1, blinding.rW1⟩
  have hu1_chk : Lurk.Nova.Pallas.commitWitnessChecked pp.ckPrimary w1 pub1 =
      .ok (Lurk.Nova.Pallas.commitWitness pp.ckPrimary w1 pub1) :=
    (Lurk.Nova.Pallas.commitWitnessChecked_eq_ok_iff ..).mpr ⟨hW1_sz ▸ hAux1, rfl⟩
  set u1 := Lurk.Nova.Pallas.commitWitness pp.ckPrimary w1 pub1
  have hu1_sat : Lurk.Nova.Pallas.isSat pp.shapePrimary pp.ckPrimary u1 w1 = true :=
    (Lurk.Nova.Pallas.isSat_eq_true_iff ..).mpr ⟨hAux1, hsat1_cons, rfl⟩
  set z1 := R1CSShape.assembleRelaxed snark.rW1.W snark.rU1.u snark.rU1.x
  set z2 := R1CSShape.assemble W1 pub1
  have hCTSat := Lurk.Nova.Pallas.computeCrossTermAndSatFast_spec pp.shapePrimary snark.rU1.u z1 z2
  set T1 := (Lurk.Nova.Pallas.computeCrossTermAndSatFast pp.shapePrimary snark.rU1.u z1 z2).1
  set ok1 := (Lurk.Nova.Pallas.computeCrossTermAndSatFast pp.shapePrimary snark.rU1.u z1 z2).2
  have hok1 : ok1 = true := hCTSat.2.mpr hsat1_cons.2.2.2
  have hT1_eq : T1 = computeCrossTerm pp.shapePrimary snark.rU1.u z1 z2 := hCTSat.1
  have hT1_sz : T1.size = pp.shapePrimary.numCons := by rw [hT1_eq, computeCrossTerm_size]
  have hcommT1_chk : Lurk.Pallas.commitBlindedAffineChecked pp.ckPrimary T1 blinding.rT1 =
      .ok (Lurk.Pallas.commitBlindedAffine pp.ckPrimary T1 blinding.rT1) :=
    (Lurk.Nova.Pallas.commitBlindedAffineChecked_eq_ok_iff ..).mpr ⟨hT1_sz ▸ hCons1, rfl⟩
  set commT1 := Lurk.Pallas.commitBlindedAffine pp.ckPrimary T1 blinding.rT1
  have hCT1_eq : Lurk.Nova.Pallas.commitT pp.shapePrimary pp.ckPrimary snark.rU1 snark.rW1 u1 w1 blinding.rT1 =
      (T1, commT1) := by
    have hspec := Lurk.Nova.Pallas.commitT_eq_spec hPed1 pp.shapePrimary snark.rU1 snark.rW1 u1 w1
      blinding.rT1 hCons1
    refine Prod.ext (hspec.1.trans hT1_eq.symm) ?_
    rw [hspec.2, hspec.1.trans hT1_eq.symm]
  have hnoWrap1 : snark.rU1.u.toNat + 2 ^ nifsChallBits < min Pasta.p Pasta.q := by
    have hlt := hinv.rU1_u_lt
    have hadd : k * 2 ^ nifsChallBits + 2 ^ nifsChallBits = (k + 1) * 2 ^ nifsChallBits := by
      simp [Nat.succ_mul]
    omega
  have hnifs1 := Lurk.Nova.Pallas.NIFS.prove_verify_complete hPed1 pp.digest.secondary pp.shapePrimary
    hinv.sat_rU1 hu1_sat hnoWrap1 blinding.rT1
  set r1 := Lurk.Nova.Pallas.NIFS.challenge pp.digest.secondary snark.rU1 u1 commT1
  set rU1' := snark.rU1.fold u1 commT1 r1
  set rW1' := snark.rW1.fold w1 T1 blinding.rT1 r1
  have hprove1_eq : Lurk.Nova.Pallas.NIFS.prove pp.digest.secondary pp.shapePrimary pp.ckPrimary
      snark.rU1 snark.rW1 u1 w1 blinding.rT1 = (⟨commT1⟩, rU1', rW1') := by
    unfold Lurk.Nova.Pallas.NIFS.prove; rw [hCT1_eq]; rfl
  rw [hprove1_eq] at hnifs1
  have hFoldU1_chk : snark.rU1.foldChecked u1 commT1 r1 = .ok rU1' :=
    (Lurk.Nova.Pallas.RelaxedR1CSInstance.foldChecked_eq_ok_iff ..).mpr ⟨hrX1_sz.trans hpub1_sz.symm, rfl⟩
  have hFoldW1_chk : snark.rW1.foldChecked w1 T1 blinding.rT1 r1 = .ok rW1' :=
    (RelaxedR1CSWitness.foldChecked_eq_ok_iff ..).mpr
      ⟨hrW1_sz.trans hW1_sz.symm, hrE1_sz.trans hT1_sz.symm, rfl⟩
  have hrU1'_sat : Lurk.Nova.Pallas.isSatRelaxed pp.shapePrimary pp.ckPrimary rU1' rW1' = true :=
    hnifs1.2.2.1
  have hrU1'_onW : rU1'.commW.isOnCurve = true := hnifs1.2.2.2.1
  have hrU1'_onE : rU1'.commE.isOnCurve = true := hnifs1.2.2.2.2.1
  have hrU1'_u : rU1'.u.toNat = snark.rU1.u.toNat + r1.toNat := hnifs1.2.2.2.2.2.1
  have hrU1'_xsz : rU1'.x.size = 2 := hnumPub1 ▸ hnifs1.2.2.2.2.2.2.1
  have hrU1'_cyc : rU1'.toCycleInstance =
      secondaryNIFSFold pp.digest.secondary snark.rU1.toCycleInstance
        u1.toCycleInstance commT1.toCurvePoint := by
    have hc := hnifs1.2.2.2.2.2.2.2
    rw [hnumPub1] at hc
    exact hc
  set h2Out := ivcHashSecondary pp.digest.secondary (k + 1) rU1'.toCycleInstance blinding.rNext2
  set pub2 : Array PallasFp := PubShape.encodePub (T := Vec 2) #v[PallasFp.ofNat h1Out.toNat, h2Out]
  set adv2 : SecondaryAdvice := {
    ppDigest := pp.digest.secondary, i := PallasFp.ofNat k,
    U1 := snark.rU1.toCycleInstance, u1 := u1.toCycleInstance,
    commT1 := commT1.toCurvePoint, ri := snark.ri2, rNext := blinding.rNext2
  }
  have hikP_ne : PallasFp.ofNat k ≠ (0 : PallasFp) := pallasFp_ofNat_ne_zero' hk_pos hk_lt_p
  have hh1Out_lt : h1Out.toNat < 2 ^ novaHashBits :=
    (primaryIVCHashOut_props pp.digest.primary (VestaFp.ofNat (k + 1)) snark.z0 zNextEval
      rU2'.toCycleInstance blinding.rNext1).2.2
  have hpub2_0_toNat : (PallasFp.ofNat h1Out.toNat).toNat = h1Out.toNat := by
    rw [PallasFp.toNat_natCast, Nat.mod_eq_of_lt (lt_trans hh1Out_lt two_pow_250_lt_p')]
  have hu1_onW : u1.commW.isOnCurve = true :=
    hPed1.commitBlindedAffine_isOnCurve W1 blinding.rW1 (hW1_sz ▸ hAux1)
  have hcommT1_on : commT1.isOnCurve = true :=
    hPed1.commitBlindedAffine_isOnCurve T1 blinding.rT1 (hT1_sz ▸ hCons1)
  have hadv2 : secondaryAugmentedAdvice adv2 #v[PallasFp.ofNat h1Out.toNat, h2Out] := by
    refine ⟨fun h0 => absurd h0 hikP_ne, fun _ => ?_,
      Lurk.Nova.Pallas.cycleRunningValid_toCycleInstanceWith hinv.rU1_commW_onCurve hinv.rU1_commE_onCurve,
      fun j hj => (Lurk.Nova.Pallas.toCycleInstanceWith_relaxed_x_canonical snark.rU1 j hj).2,
      ⟨Lurk.Nova.Pallas.onCurve_toCurvePoint hu1_onW,
       Lurk.Nova.Pallas.onCurve_toCurvePoint hcommT1_on⟩,
      fun j hj => Lurk.Nova.Pallas.toCycleInstanceWith_r1cs_x_canonical u1 j hj,
      ⟨by change (PallasFp.ofNat h1Out.toNat).toNat < 2 ^ novaHashBits
          rw [hpub2_0_toNat]; exact hh1Out_lt, ?_⟩, ?_⟩
    · change u1.toCycleInstance.x[1] =
        (secondaryIVCHashOut pp.digest.secondary (PallasFp.ofNat k)
          snark.rU1.toCycleInstance snark.ri2).hLimbs
      rw [pallas_commitWitness_toCycleInstance_x' _ _ _ 1 (by omega), encodePub_vec2_getD1']
      have hsecEq : snark.l_u2.x.getD 1 PallasFp.zero =
          ivcHashSecondary pp.digest.secondary k snark.rU1.toCycleInstance snark.ri2 :=
        hinv.hash_secondary
      change natToLimbs (F := PallasFp) 4 64
          (VestaFp.ofNat (snark.l_u2.x.getD 1 PallasFp.zero).toNat).toNat = _
      rw [hsecEq, VestaFp.toNat_natCast]
      have hltP : (ivcHashSecondary pp.digest.secondary k snark.rU1.toCycleInstance snark.ri2).toNat < Pasta.q :=
        lt_trans (FieldModel.toNat_lt (F := PallasFp) _) pasta_p_lt_vesta_modulus
      rw [Nat.mod_eq_of_lt hltP]
      exact (secondaryIVCHashOut_hLimbs_eq' pp.digest.secondary (PallasFp.ofNat k)
        snark.rU1.toCycleInstance snark.ri2).symm
    · change limbsToNat 64 u1.toCycleInstance.x[0] = (PallasFp.ofNat h1Out.toNat).toNat
      rw [pallas_commitWitness_toCycleInstance_x' _ _ _ 0 (by omega), encodePub_vec2_getD0',
        hpub2_0_toNat]
      exact limbsToNat_natToLimbs pallas_two_pow_64_le
        (lt_trans hh1Out_lt (lt_trans two_pow_250_lt_q' (by decide : Pasta.q < (2 ^ 64) ^ 4)))
    · change ivcHashSecondary pp.digest.secondary (k + 1) rU1'.toCycleInstance blinding.rNext2 =
        (secondaryIVCHashOut pp.digest.secondary (PallasFp.ofNat k + 1)
          (secondaryNIFSFold pp.digest.secondary snark.rU1.toCycleInstance
            u1.toCycleInstance commT1.toCurvePoint) blinding.rNext2).hNative
      rw [pallasFp_ofNat_add_one', ← hrU1'_cyc]
      rfl
  have hsecSatC : pp.compiledSecondary.isSat adv2 pub2 = true :=
    compileSecondaryAugmented_complete hComp.secComp hadv2
  set W2 := pp.compiledSecondary.witgen adv2 pub2
  have hW2_sz : W2.size = pp.shapeSecondary.numAux := by
    rw [hComp.shapeSec]; exact compiledSecondary_witgen_size' hComp.secComp adv2 pub2
  have hpub2_sz : pub2.size = pp.shapeSecondary.numPub := by
    rw [hnumPub2]; exact encodePub_vec2_size' _ _
  have hok2 : Lurk.Nova.Vesta.isSatConstraintsFast pp.shapeSecondary W2 pub2 = true := by
    rw [Lurk.Nova.Vesta.isSatConstraintsFast_eq, isSatConstraints_iff_r1cs_isSat _ _ _ hwf2 hW2_sz hpub2_sz]
    rw [hComp.shapeSec]
    simpa [R1CSShape.ofCompiled, Compiled.isSat, Compiled.assignment] using hsecSatC
  set l_w2 : R1CSWitness PallasFp := ⟨W2, blinding.rW2⟩
  have hl_u2_chk : Lurk.Nova.Vesta.commitWitnessChecked pp.ckSecondary l_w2 pub2 =
      .ok (Lurk.Nova.Vesta.commitWitness pp.ckSecondary l_w2 pub2) :=
    (Lurk.Nova.Vesta.commitWitnessChecked_eq_ok_iff ..).mpr ⟨hW2_sz ▸ hAux2, rfl⟩
  set l_u2 := Lurk.Nova.Vesta.commitWitness pp.ckSecondary l_w2 pub2
  have hl_u2_sat : Lurk.Nova.Vesta.isSat pp.shapeSecondary pp.ckSecondary l_u2 l_w2 = true := by
    rw [Lurk.Nova.Vesta.isSat_eq_true_iff]
    refine ⟨hAux2, (isSatConstraints_eq_true_iff ..).mp (by rwa [← Lurk.Nova.Vesta.isSatConstraintsFast_eq]), rfl⟩
  have hl_u2_on : l_u2.commW.isOnCurve = true :=
    hPed2.commitBlindedAffine_isOnCurve W2 blinding.rW2 (hW2_sz ▸ hAux2)
  let snark' : RecursiveSNARK arity := {
    rU1 := rU1', rW1 := rW1', rU2 := rU2', rW2 := rW2', l_u2, l_w2,
    z0 := snark.z0, zi := zNextEval, i := k + 1, ri1 := blinding.rNext1, ri2 := blinding.rNext2
  }
  refine ⟨snark', ?_, hzNextEq, ?_⟩
  · have hsi := hinv.step_eq
    have hev := proveStep_recursive_eval' pp snark userAdvice blinding
      (hsi ▸ hk_pos) (hsi ▸ hNoWrapNext)
      T2 commT2 hCT2_chk rU2' hFoldU2_chk rW2' hFoldW2_chk
      hwf1 (hsi ▸ hW1_sz) (hsi ▸ hpub1_sz) hrW1_sz hrE1_sz hrX1_sz
      T1 (hsi ▸ Prod.ext rfl hok1) commT1 hcommT1_chk u1 (hsi ▸ hu1_chk)
      rU1' hFoldU1_chk rW1' (hsi ▸ hFoldW1_chk)
      (hsi ▸ hok2) l_u2 (hsi ▸ hl_u2_chk)
    rw [hsi] at hev
    exact hev
  · refine ⟨by omega, rfl, hinv.z0_eq, hNoWrapNext, ?_, ?_,
      hrU1'_xsz, hrU2'_xsz, encodePub_vec2_size' _ _,
      hrU1'_onW, hrU1'_onE, hrU2'_onW, hrU2'_onE, hl_u2_on,
      by rw [← hinv.z0_eq]; exact encodePub_vec2_getD0' _ _,
      encodePub_vec2_getD1' _ _,
      hrU1'_sat, hrU2'_sat, hl_u2_sat,
      StepChain.succ hinv.chain (show stepSpec.post snark.zi zNextEval from hzNextEq.symm ▸ hPost)⟩
    · dsimp only [snark']
      have hr1lt : r1.toNat < 2 ^ nifsChallBits := Lurk.Nova.Pallas.NIFS.challenge_lt ..
      have hlt := hinv.rU1_u_lt
      have hadd : k * 2 ^ nifsChallBits + 2 ^ nifsChallBits = (k + 1) * 2 ^ nifsChallBits := by
        simp [Nat.succ_mul]
      omega
    · dsimp only [snark']
      have hr2lt : r2.toNat < 2 ^ nifsChallBits := Lurk.Nova.Vesta.NIFS.challenge_lt ..
      have hle := hinv.rU2_u_le
      have hsub : (k - 1) * 2 ^ nifsChallBits + 2 ^ nifsChallBits = k * 2 ^ nifsChallBits := by
        cases k with
        | zero => omega
        | succ m => simp [Nat.succ_mul]
      simp only [Nat.add_sub_cancel]
      omega

/-- Multi-step completeness of `RecursiveSNARK.proveSteps` along any trajectory `traj : Nat → Vector VestaFp arity`
satisfying `ExactHonestStep` at each cycle `j ≤ extraSteps` (without `StepDeterministic`). -/
theorem exactNova_proveSteps_complete {arity : Nat} {UserH : Type}
    {step : StepCircuitWithAdvice arity UserH}
    {stepSpec : Spec VestaFp UserH (Vec arity) (Vec arity)}
    {pp : PublicParams arity UserH}
    (hComp : CompiledPublicParams step pp) (hStep : LawfulStepCircuit step stepSpec)
    (hPed1 : Lurk.Nova.Pallas.PedersenHomomorphic pp.ckPrimary)
    (hPed2 : Lurk.Nova.Vesta.PedersenHomomorphic pp.ckSecondary)
    (traj : Nat → Vector VestaFp arity)
    (advs : Nat → UserH) (blinds : Nat → BlindingSchedule)
    (extraSteps : Nat)
    (hPre : ∀ j, j ≤ extraSteps → stepSpec.pre (traj j))
    (hExact : ∀ j, j ≤ extraSteps → ExactHonestStep step (advs j) (traj j) (traj (j + 1)))
    (hNoWrap : (extraSteps + 1) * 2 ^ nifsChallBits < min Pasta.p Pasta.q) :
    ∃ snark : RecursiveSNARK arity,
      RecursiveSNARK.proveSteps pp (traj 0) advs blinds extraSteps = .ok snark ∧
      snark.zi = traj (extraSteps + 1) ∧
      IVCInvariant stepSpec pp (traj 0) (extraSteps + 1) snark ∧
      snark.verify pp (extraSteps + 1) (traj 0) = .ok (traj (extraSteps + 1)) ∧
      snark.verifyChecked pp (extraSteps + 1) (traj 0) = .ok (traj (extraSteps + 1)) := by
  have hmain : ∀ m, m ≤ extraSteps →
      ∃ snark : RecursiveSNARK arity,
        RecursiveSNARK.proveSteps pp (traj 0) advs blinds m = .ok snark ∧
        snark.zi = traj (m + 1) ∧
        IVCInvariant stepSpec pp (traj 0) (m + 1) snark := by
    intro m
    induction m with
    | zero =>
      intro h0
      obtain ⟨s, hs, hzi, hinv⟩ := exactNova_init_complete hComp hStep hPed1 hPed2
        (traj 0) (traj 1) (advs 0) (hPre 0 h0) (hExact 0 h0) (blinds 0)
      exact ⟨s, hs, hzi, hinv⟩
    | succ m ih =>
      intro hm
      obtain ⟨prev, hprevOk, hprevZi, hprevInv⟩ := ih (Nat.le_of_succ_le hm)
      have hnw' : (m + 1 + 1) * 2 ^ nifsChallBits < min Pasta.p Pasta.q := by
        have hle : (m + 1 + 1) * 2 ^ nifsChallBits ≤ (extraSteps + 1) * 2 ^ nifsChallBits :=
          Nat.mul_le_mul_right _ (by omega)
        omega
      obtain ⟨snark', hstepOk, hzi', hinv'⟩ := exactNova_step_complete hComp hStep hPed1 hPed2
        hprevInv hnw' (advs (m + 1)) (hprevZi.symm ▸ hPre (m + 1) hm)
        (hprevZi.symm ▸ hExact (m + 1) hm) (blinds (m + 1))
      refine ⟨snark', ?_, hzi', hinv'⟩
      simp only [RecursiveSNARK.proveSteps, bind, Except.bind, hprevOk]
      exact hstepOk
  obtain ⟨snark, hok, hzi, hinv⟩ := hmain extraSteps (Nat.le_refl _)
  have ⟨_, _, hver, hverChk⟩ := hinv.verify_ok hComp.valid
  exact ⟨snark, hok, hzi, hinv, hzi ▸ hver, hzi ▸ hverChk⟩

/-! ### Top-Level Lurk-in-Nova Completeness Theorems (`AUD-31`) -/

/-- **End-to-End Lurk-in-Nova Multi-Cycle Completeness (`lurkMultiStepCircuit rc`)**:
for any well-formed short-symbol CEK trajectory `st : Nat → Lang.State` advancing `rc` steps per
Nova cycle (`CEK.Steps co rc (st j) (st (j + 1))` for `j ≤ extraSteps`), with ready `Store` advice
and no finite-query `eq` collision along each cycle (`¬ HasLane1Collision (cekEqTraceQueries co rc (st j))`),
and `(extraSteps + 1) * 2 ^ 128 < min(p, q)`, `RecursiveSNARK.proveSteps` succeeds and produces
a `RecursiveSNARK` whose `zi = encodeState (st (extraSteps + 1))` and which passes both
`RecursiveSNARK.verify` and `RecursiveSNARK.verifyChecked`. -/
theorem lurkMultiStep_nova_proveSteps_complete (rc : Nat)
    {pp : PublicParams 6 Store}
    (hComp : CompiledPublicParams (lurkMultiStepCircuit rc) pp)
    (hPed1 : Lurk.Nova.Pallas.PedersenHomomorphic pp.ckPrimary)
    (hPed2 : Lurk.Nova.Vesta.PedersenHomomorphic pp.ckSecondary)
    (co : Lang.CommOracle) (hCoWF : CommOracle.WellFormed co)
    (st : Nat → Lang.State) (advs : Nat → Store) (blinds : Nat → BlindingSchedule)
    (extraSteps : Nat)
    (hwf : ∀ j, j ≤ extraSteps → State.WellFormed (st j))
    (hss : ∀ j, j ≤ extraSteps → State.ShortSyms (st j))
    (hsteps : ∀ j, j ≤ extraSteps → Lang.CEK.Steps co rc (st j) (st (j + 1)))
    (hNoEq : ∀ j, j ≤ extraSteps → ¬ HasLane1Collision (cekEqTraceQueries co rc (st j)))
    (hready : ∀ j, j ≤ extraSteps → ∀ (k : Nat) (st' : Lang.State), k < rc →
      Lang.CEK.Steps co k (st j) st' → StepStoreReady (advs j) co st')
    (hNoWrap : (extraSteps + 1) * 2 ^ nifsChallBits < min Pasta.p Pasta.q) :
    ∃ snark : RecursiveSNARK 6,
      RecursiveSNARK.proveSteps pp (Lang.encodeState (st 0)) advs blinds extraSteps = .ok snark ∧
      snark.zi = Lang.encodeState (st (extraSteps + 1)) ∧
      snark.verify pp (extraSteps + 1) (Lang.encodeState (st 0)) =
        .ok (Lang.encodeState (st (extraSteps + 1))) ∧
      snark.verifyChecked pp (extraSteps + 1) (Lang.encodeState (st 0)) =
        .ok (Lang.encodeState (st (extraSteps + 1))) := by
  obtain ⟨snark, hok, hzi, _, hver, hverChk⟩ :=
    exactNova_proveSteps_complete hComp (lurkMultiStepCircuit_lawful co hCoWF rc) hPed1 hPed2
      (fun j => Lang.encodeState (st j)) advs blinds extraSteps
      (fun _ _ => trivial)
      (fun j hj => exactHonestStep_lurkMultiStep hCoWF (hwf j hj) (hss j hj)
        (hsteps j hj) (hNoEq j hj) (hready j hj))
      hNoWrap
  exact ⟨snark, hok, hzi, hver, hverChk⟩

/-- **End-to-End Lurk-in-Nova Multi-Cycle Completeness (`lurkStepCircuit`, `rc = 1`)**. -/
theorem lurkStep_nova_proveSteps_complete
    {pp : PublicParams 6 Store}
    (hComp : CompiledPublicParams lurkStepCircuit pp)
    (hPed1 : Lurk.Nova.Pallas.PedersenHomomorphic pp.ckPrimary)
    (hPed2 : Lurk.Nova.Vesta.PedersenHomomorphic pp.ckSecondary)
    (co : Lang.CommOracle) (hCoWF : CommOracle.WellFormed co)
    (st : Nat → Lang.State) (advs : Nat → Store) (blinds : Nat → BlindingSchedule)
    (extraSteps : Nat)
    (hwf : ∀ j, j ≤ extraSteps → State.WellFormed (st j))
    (hss : ∀ j, j ≤ extraSteps → State.ShortSyms (st j))
    (hstep : ∀ j, j ≤ extraSteps → Lang.CEK.step? co (st j) = some (st (j + 1)))
    (hNoEq : ∀ j, j ≤ extraSteps → ¬ HasLane1Collision (eqStepQueries (st j)))
    (hready : ∀ j, j ≤ extraSteps → StepStoreReady (advs j) co (st j))
    (hNoWrap : (extraSteps + 1) * 2 ^ nifsChallBits < min Pasta.p Pasta.q) :
    ∃ snark : RecursiveSNARK 6,
      RecursiveSNARK.proveSteps pp (Lang.encodeState (st 0)) advs blinds extraSteps = .ok snark ∧
      snark.zi = Lang.encodeState (st (extraSteps + 1)) ∧
      snark.verify pp (extraSteps + 1) (Lang.encodeState (st 0)) =
        .ok (Lang.encodeState (st (extraSteps + 1))) ∧
      snark.verifyChecked pp (extraSteps + 1) (Lang.encodeState (st 0)) =
        .ok (Lang.encodeState (st (extraSteps + 1))) := by
  obtain ⟨snark, hok, hzi, _, hver, hverChk⟩ :=
    exactNova_proveSteps_complete hComp (lurkStepCircuit_lawful co hCoWF) hPed1 hPed2
      (fun j => Lang.encodeState (st j)) advs blinds extraSteps
      (fun _ _ => trivial)
      (fun j hj => exactHonestStep_lurkStep hCoWF (hwf j hj) (hss j hj)
        (hstep j hj) (hNoEq j hj) (hready j hj))
      hNoWrap
  exact ⟨snark, hok, hzi, hver, hverChk⟩

private theorem verifyClaim_of_snark_ok {pp : PublicParams 6 Store}
    {snark : RecursiveSNARK 6} {numCycles : Nat} {expr : Lang.Expr} {v : Lang.Val}
    (heWF : Lang.Expr.WellFormed expr) (heSS : Expr.ShortSyms expr)
    (hvWF : Lang.Val.WellFormed v) (hvSS : Val.ShortSyms v)
    (hver : snark.verify pp numCycles (Lang.encodeState (Lang.State.init expr)) =
      .ok (encodeTerminalState v))
    (hverChk : snark.verifyChecked pp numCycles (Lang.encodeState (Lang.State.init expr)) =
      .ok (encodeTerminalState v)) :
    let proof : LurkProof := {
      snark
      z0 := Lang.encodeState (Lang.State.init expr)
      zOut := encodeTerminalState v
      numCycles
    }
    Lurk.VM.verifyClaim pp proof expr v = true ∧
    Lurk.VM.verifyClaimChecked pp proof expr v = .ok () := by
  intro proof
  have heWFB : expr.isWellFormed = true := (expr_isWellFormed_eq_true_iff expr).mpr heWF
  have heSSB : expr.hasShortSyms = true := (expr_hasShortSyms_eq_true_iff expr).mpr heSS
  have hvWFB : v.isWellFormed = true := (val_isWellFormed_eq_true_iff v).mpr hvWF
  have hvSSB : v.hasShortSyms = true := (val_hasShortSyms_eq_true_iff v).mpr hvSS
  have hbeq0 : (proof.z0 == Lang.encodeState (Lang.State.init expr)) = true := beq_self_eq_true _
  have hbeqOut : (proof.zOut == encodeTerminalState v) = true := beq_self_eq_true _
  have hbeqOut' : (encodeTerminalState v == encodeTerminalState v) = true := beq_self_eq_true _
  constructor
  · unfold Lurk.VM.verifyClaim
    simp only [heWFB, heSSB, hvWFB, hvSSB, Bool.not_true, Bool.false_or, Bool.false_eq_true,
      ↓reduceIte, bne, hbeq0, hbeqOut]
    change (match snark.verify pp numCycles (Lang.encodeState (Lang.State.init expr)) with
      | .ok zi => zi == encodeTerminalState v | .error _ => false) = true
    rw [hver]
    exact hbeqOut'
  · unfold Lurk.VM.verifyClaimChecked
    simp only [heWFB, heSSB, hvWFB, hvSSB, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
      bne, hbeq0, hbeqOut, bind, Except.bind]
    have hsn : proof.snark.verifyChecked pp proof.numCycles (Lang.encodeState (Lang.State.init expr)) =
        Except.ok (encodeTerminalState v) := hverChk
    rw [hsn]
    simp only [hbeqOut', Bool.not_true, Bool.false_eq_true, ↓reduceIte, pure, Except.pure]

private theorem verifyErrorClaim_of_snark_ok {pp : PublicParams 6 Store}
    {snark : RecursiveSNARK 6} {numCycles : Nat} {expr : Lang.Expr}
    (heWF : Lang.Expr.WellFormed expr) (heSS : Expr.ShortSyms expr)
    (hver : snark.verify pp numCycles (Lang.encodeState (Lang.State.init expr)) =
      .ok (Lang.encodeState Lang.State.errorState))
    (hverChk : snark.verifyChecked pp numCycles (Lang.encodeState (Lang.State.init expr)) =
      .ok (Lang.encodeState Lang.State.errorState)) :
    let proof : LurkProof := {
      snark
      z0 := Lang.encodeState (Lang.State.init expr)
      zOut := Lang.encodeState Lang.State.errorState
      numCycles
    }
    Lurk.VM.verifyErrorClaim pp proof expr = true ∧
    Lurk.VM.verifyErrorClaimChecked pp proof expr = .ok () := by
  intro proof
  have heWFB : expr.isWellFormed = true := (expr_isWellFormed_eq_true_iff expr).mpr heWF
  have heSSB : expr.hasShortSyms = true := (expr_hasShortSyms_eq_true_iff expr).mpr heSS
  have hbeq0 : (proof.z0 == Lang.encodeState (Lang.State.init expr)) = true := beq_self_eq_true _
  have hbeqOut : (proof.zOut == Lang.encodeState Lang.State.errorState) = true := beq_self_eq_true _
  have hbeqOut' : (Lang.encodeState Lang.State.errorState == Lang.encodeState Lang.State.errorState) = true :=
    beq_self_eq_true _
  constructor
  · unfold Lurk.VM.verifyErrorClaim
    simp only [heWFB, heSSB, Bool.not_true, Bool.false_or, Bool.false_eq_true, ↓reduceIte,
      bne, hbeq0, hbeqOut]
    change (match snark.verify pp numCycles (Lang.encodeState (Lang.State.init expr)) with
      | .ok zi => zi == Lang.encodeState Lang.State.errorState | .error _ => false) = true
    rw [hver]
    exact hbeqOut'
  · unfold Lurk.VM.verifyErrorClaimChecked
    simp only [heWFB, heSSB, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
      bne, hbeq0, hbeqOut, bind, Except.bind]
    have hsn : proof.snark.verifyChecked pp proof.numCycles (Lang.encodeState (Lang.State.init expr)) =
        Except.ok (Lang.encodeState Lang.State.errorState) := hverChk
    rw [hsn]
    simp only [hbeqOut', Bool.not_true, Bool.false_eq_true, ↓reduceIte, pure, Except.pure]

/-- **End-to-End Lurk-in-Nova `verifyClaim` / `verifyClaimChecked` Completeness
(`lurkMultiStepCircuit rc`)**: when a valid `rc`-batched CEK trajectory starts at `State.init expr`
and ends at `⟨.expr (.val v), [], .terminal⟩` (with `expr` and `v` well-formed with short symbols),
`RecursiveSNARK.proveSteps` yields a `LurkProof` accepted by BOTH `Lurk.VM.verifyClaim` AND
`Lurk.VM.verifyClaimChecked`. -/
theorem lurkMultiStep_verifyClaim_complete (rc : Nat)
    {pp : PublicParams 6 Store}
    (hComp : CompiledPublicParams (lurkMultiStepCircuit rc) pp)
    (hPed1 : Lurk.Nova.Pallas.PedersenHomomorphic pp.ckPrimary)
    (hPed2 : Lurk.Nova.Vesta.PedersenHomomorphic pp.ckSecondary)
    (co : Lang.CommOracle) (hCoWF : CommOracle.WellFormed co)
    {expr : Lang.Expr} {v : Lang.Val}
    (heWF : Lang.Expr.WellFormed expr) (heSS : Expr.ShortSyms expr)
    (hvWF : Lang.Val.WellFormed v) (hvSS : Val.ShortSyms v)
    (st : Nat → Lang.State) (advs : Nat → Store) (blinds : Nat → BlindingSchedule)
    (extraSteps : Nat)
    (hst0 : st 0 = Lang.State.init expr)
    (hstEnd : st (extraSteps + 1) = ⟨.expr (.val v), [], .terminal⟩)
    (hwf : ∀ j, j ≤ extraSteps → State.WellFormed (st j))
    (hss : ∀ j, j ≤ extraSteps → State.ShortSyms (st j))
    (hsteps : ∀ j, j ≤ extraSteps → Lang.CEK.Steps co rc (st j) (st (j + 1)))
    (hNoEq : ∀ j, j ≤ extraSteps → ¬ HasLane1Collision (cekEqTraceQueries co rc (st j)))
    (hready : ∀ j, j ≤ extraSteps → ∀ (k : Nat) (st' : Lang.State), k < rc →
      Lang.CEK.Steps co k (st j) st' → StepStoreReady (advs j) co st')
    (hNoWrap : (extraSteps + 1) * 2 ^ nifsChallBits < min Pasta.p Pasta.q) :
    ∃ proof : LurkProof,
      RecursiveSNARK.proveSteps pp (Lang.encodeState (Lang.State.init expr)) advs blinds extraSteps =
        .ok proof.snark ∧
      proof.z0 = Lang.encodeState (Lang.State.init expr) ∧
      proof.zOut = encodeTerminalState v ∧
      proof.numCycles = extraSteps + 1 ∧
      Lurk.VM.verifyClaim pp proof expr v = true ∧
      Lurk.VM.verifyClaimChecked pp proof expr v = .ok () := by
  obtain ⟨snark, hok, _, hver, hverChk⟩ :=
    lurkMultiStep_nova_proveSteps_complete rc hComp hPed1 hPed2 co hCoWF st advs blinds extraSteps
      hwf hss hsteps hNoEq hready hNoWrap
  rw [hst0] at hok hver hverChk
  rw [hstEnd] at hver hverChk
  have ⟨hv1, hv2⟩ := verifyClaim_of_snark_ok heWF heSS hvWF hvSS hver hverChk
  exact ⟨⟨snark, Lang.encodeState (Lang.State.init expr), encodeTerminalState v, extraSteps + 1⟩,
    hok, rfl, rfl, rfl, hv1, hv2⟩

/-- **End-to-End Lurk-in-Nova `verifyErrorClaim` / `verifyErrorClaimChecked` Completeness
(`lurkMultiStepCircuit rc`)**. -/
theorem lurkMultiStep_verifyErrorClaim_complete (rc : Nat)
    {pp : PublicParams 6 Store}
    (hComp : CompiledPublicParams (lurkMultiStepCircuit rc) pp)
    (hPed1 : Lurk.Nova.Pallas.PedersenHomomorphic pp.ckPrimary)
    (hPed2 : Lurk.Nova.Vesta.PedersenHomomorphic pp.ckSecondary)
    (co : Lang.CommOracle) (hCoWF : CommOracle.WellFormed co)
    {expr : Lang.Expr}
    (heWF : Lang.Expr.WellFormed expr) (heSS : Expr.ShortSyms expr)
    (st : Nat → Lang.State) (advs : Nat → Store) (blinds : Nat → BlindingSchedule)
    (extraSteps : Nat)
    (hst0 : st 0 = Lang.State.init expr)
    (hstEnd : st (extraSteps + 1) = Lang.State.errorState)
    (hwf : ∀ j, j ≤ extraSteps → State.WellFormed (st j))
    (hss : ∀ j, j ≤ extraSteps → State.ShortSyms (st j))
    (hsteps : ∀ j, j ≤ extraSteps → Lang.CEK.Steps co rc (st j) (st (j + 1)))
    (hNoEq : ∀ j, j ≤ extraSteps → ¬ HasLane1Collision (cekEqTraceQueries co rc (st j)))
    (hready : ∀ j, j ≤ extraSteps → ∀ (k : Nat) (st' : Lang.State), k < rc →
      Lang.CEK.Steps co k (st j) st' → StepStoreReady (advs j) co st')
    (hNoWrap : (extraSteps + 1) * 2 ^ nifsChallBits < min Pasta.p Pasta.q) :
    ∃ proof : LurkProof,
      RecursiveSNARK.proveSteps pp (Lang.encodeState (Lang.State.init expr)) advs blinds extraSteps =
        .ok proof.snark ∧
      proof.z0 = Lang.encodeState (Lang.State.init expr) ∧
      proof.zOut = Lang.encodeState Lang.State.errorState ∧
      proof.numCycles = extraSteps + 1 ∧
      Lurk.VM.verifyErrorClaim pp proof expr = true ∧
      Lurk.VM.verifyErrorClaimChecked pp proof expr = .ok () := by
  obtain ⟨snark, hok, _, hver, hverChk⟩ :=
    lurkMultiStep_nova_proveSteps_complete rc hComp hPed1 hPed2 co hCoWF st advs blinds extraSteps
      hwf hss hsteps hNoEq hready hNoWrap
  rw [hst0] at hok hver hverChk
  rw [hstEnd] at hver hverChk
  have ⟨hv1, hv2⟩ := verifyErrorClaim_of_snark_ok heWF heSS hver hverChk
  exact ⟨⟨snark, Lang.encodeState (Lang.State.init expr), Lang.encodeState Lang.State.errorState,
    extraSteps + 1⟩, hok, rfl, rfl, rfl, hv1, hv2⟩

/-- **End-to-End Lurk-in-Nova `verifyClaim` / `verifyClaimChecked` Completeness
(`lurkStepCircuit`, `rc = 1`)**. -/
theorem lurkStep_verifyClaim_complete
    {pp : PublicParams 6 Store}
    (hComp : CompiledPublicParams lurkStepCircuit pp)
    (hPed1 : Lurk.Nova.Pallas.PedersenHomomorphic pp.ckPrimary)
    (hPed2 : Lurk.Nova.Vesta.PedersenHomomorphic pp.ckSecondary)
    (co : Lang.CommOracle) (hCoWF : CommOracle.WellFormed co)
    {expr : Lang.Expr} {v : Lang.Val}
    (heWF : Lang.Expr.WellFormed expr) (heSS : Expr.ShortSyms expr)
    (hvWF : Lang.Val.WellFormed v) (hvSS : Val.ShortSyms v)
    (st : Nat → Lang.State) (advs : Nat → Store) (blinds : Nat → BlindingSchedule)
    (extraSteps : Nat)
    (hst0 : st 0 = Lang.State.init expr)
    (hstEnd : st (extraSteps + 1) = ⟨.expr (.val v), [], .terminal⟩)
    (hwf : ∀ j, j ≤ extraSteps → State.WellFormed (st j))
    (hss : ∀ j, j ≤ extraSteps → State.ShortSyms (st j))
    (hstep : ∀ j, j ≤ extraSteps → Lang.CEK.step? co (st j) = some (st (j + 1)))
    (hNoEq : ∀ j, j ≤ extraSteps → ¬ HasLane1Collision (eqStepQueries (st j)))
    (hready : ∀ j, j ≤ extraSteps → StepStoreReady (advs j) co (st j))
    (hNoWrap : (extraSteps + 1) * 2 ^ nifsChallBits < min Pasta.p Pasta.q) :
    ∃ proof : LurkProof,
      RecursiveSNARK.proveSteps pp (Lang.encodeState (Lang.State.init expr)) advs blinds extraSteps =
        .ok proof.snark ∧
      proof.z0 = Lang.encodeState (Lang.State.init expr) ∧
      proof.zOut = encodeTerminalState v ∧
      proof.numCycles = extraSteps + 1 ∧
      Lurk.VM.verifyClaim pp proof expr v = true ∧
      Lurk.VM.verifyClaimChecked pp proof expr v = .ok () := by
  obtain ⟨snark, hok, _, hver, hverChk⟩ :=
    lurkStep_nova_proveSteps_complete hComp hPed1 hPed2 co hCoWF st advs blinds extraSteps
      hwf hss hstep hNoEq hready hNoWrap
  rw [hst0] at hok hver hverChk
  rw [hstEnd] at hver hverChk
  have ⟨hv1, hv2⟩ := verifyClaim_of_snark_ok heWF heSS hvWF hvSS hver hverChk
  exact ⟨⟨snark, Lang.encodeState (Lang.State.init expr), encodeTerminalState v, extraSteps + 1⟩,
    hok, rfl, rfl, rfl, hv1, hv2⟩

/-- **End-to-End Lurk-in-Nova `verifyErrorClaim` / `verifyErrorClaimChecked` Completeness
(`lurkStepCircuit`, `rc = 1`)**. -/
theorem lurkStep_verifyErrorClaim_complete
    {pp : PublicParams 6 Store}
    (hComp : CompiledPublicParams lurkStepCircuit pp)
    (hPed1 : Lurk.Nova.Pallas.PedersenHomomorphic pp.ckPrimary)
    (hPed2 : Lurk.Nova.Vesta.PedersenHomomorphic pp.ckSecondary)
    (co : Lang.CommOracle) (hCoWF : CommOracle.WellFormed co)
    {expr : Lang.Expr}
    (heWF : Lang.Expr.WellFormed expr) (heSS : Expr.ShortSyms expr)
    (st : Nat → Lang.State) (advs : Nat → Store) (blinds : Nat → BlindingSchedule)
    (extraSteps : Nat)
    (hst0 : st 0 = Lang.State.init expr)
    (hstEnd : st (extraSteps + 1) = Lang.State.errorState)
    (hwf : ∀ j, j ≤ extraSteps → State.WellFormed (st j))
    (hss : ∀ j, j ≤ extraSteps → State.ShortSyms (st j))
    (hstep : ∀ j, j ≤ extraSteps → Lang.CEK.step? co (st j) = some (st (j + 1)))
    (hNoEq : ∀ j, j ≤ extraSteps → ¬ HasLane1Collision (eqStepQueries (st j)))
    (hready : ∀ j, j ≤ extraSteps → StepStoreReady (advs j) co (st j))
    (hNoWrap : (extraSteps + 1) * 2 ^ nifsChallBits < min Pasta.p Pasta.q) :
    ∃ proof : LurkProof,
      RecursiveSNARK.proveSteps pp (Lang.encodeState (Lang.State.init expr)) advs blinds extraSteps =
        .ok proof.snark ∧
      proof.z0 = Lang.encodeState (Lang.State.init expr) ∧
      proof.zOut = Lang.encodeState Lang.State.errorState ∧
      proof.numCycles = extraSteps + 1 ∧
      Lurk.VM.verifyErrorClaim pp proof expr = true ∧
      Lurk.VM.verifyErrorClaimChecked pp proof expr = .ok () := by
  obtain ⟨snark, hok, _, hver, hverChk⟩ :=
    lurkStep_nova_proveSteps_complete hComp hPed1 hPed2 co hCoWF st advs blinds extraSteps
      hwf hss hstep hNoEq hready hNoWrap
  rw [hst0] at hok hver hverChk
  rw [hstEnd] at hver hverChk
  have ⟨hv1, hv2⟩ := verifyErrorClaim_of_snark_ok heWF heSS hver hverChk
  exact ⟨⟨snark, Lang.encodeState (Lang.State.init expr), Lang.encodeState Lang.State.errorState,
    extraSteps + 1⟩, hok, rfl, rfl, rfl, hv1, hv2⟩

end NovaCompleteness

end LurkProofs.VM
