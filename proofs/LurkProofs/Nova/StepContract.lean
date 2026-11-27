module

public import LurkProofs.PastaField
public import LurkProofs.PublicInput
public import LurkProofs.Gadgets.Basic
public import Lurk.Nova.Augmented

/-!
# Formal Dual-Synthesis & Relocatability Contract for Nova Step Circuits (AUD-22)

Formalizes the contract required of any `StepCircuitWithAdvice arity UserH` compiled by
`PublicParams.setupWithAdvice` (which synthesizes `step.synthesize` both standalone at aux offset
`0` with `zi = PubShape.pubWires 0` and embedded inside `primaryAugmentedBody` at aux offset
`n₀ > 0` with `.aux` input wires and `numPub = 2`):

1. **`Spec.mapAdvice`**: lifts a `Spec VestaFp UserH (Vec arity) (Vec arity)` along any advice
   projection `proj : H → UserH` (covering both standalone `id` and embedded
   `PrimaryAdvice.userAdvice`).
2. **Syntactic `.pub`-freedom** (`OpsNoPub`, `linHasPub`, `opHasPub`) and `Lin.inRange_of_auxBelow_noPub`:
   ensures wires mentioning only aux variables `< numAux` and no `.pub` variables compile under any
   `numPub` (including `numPub = 2`).
3. **Public-input-independent causality** (`Env.AgreeAuxBelow`, `GenAuxOnlyCausal`,
   `OpsAuxOnlyCausal`): strengthens `OpsCausal` to forbid witness generators from reading `env.pub`
   when inputs are `.pub`-free.
4. **`LawfulStepCircuit`**: bundles polymorphic `Verified` (`Sound`, `Complete`, `GadgetCausal`)
   for `stepSpec.mapAdvice proj`, `.pub`-freedom (`noPub_ops`, `noPub_out`), and `auxOnlyCausal`.
   Proves `LawfulStepCircuit.validateNoPub_ok` (certifying the runtime `step.validateNoPub` check)
   and standalone `compileStep_sound_isSat` / `compileStep_complete_isSat` bridges.
5. **Concrete verified instances**:
   - `cubicStep` (`z ↦ z³ + z + 5`, pure `StepCircuit 1`) satisfies `LawfulStepCircuit`.
   - `sqrtHintStep` (`r² = z, z' = r + 5`, advice-carrying `StepCircuitWithAdvice 1 VestaFp`)
     satisfies `LawfulStepCircuit`.
-/

@[expose] public section

namespace Lurk.Nova

open Lurk

/-! ## Advice Projection on `Spec` -/

/-- Lift a `Spec` over `H₁` to an enclosing advice type `H₂` via a projection `proj : H₂ → H₁`. -/
def _root_.Lurk.Spec.mapAdvice {F H₁ H₂ : Type} {In Out : Type → Type}
    (proj : H₂ → H₁) (S : Spec F H₁ In Out) : Spec F H₂ In Out where
  pre := S.pre
  advice h x := S.advice (proj h) x
  post := S.post

@[simp] theorem _root_.Lurk.Spec.mapAdvice_pre {F H₁ H₂ : Type} {In Out : Type → Type}
    (proj : H₂ → H₁) (S : Spec F H₁ In Out) : (S.mapAdvice proj).pre = S.pre := rfl

@[simp] theorem _root_.Lurk.Spec.mapAdvice_advice {F H₁ H₂ : Type} {In Out : Type → Type}
    (proj : H₂ → H₁) (S : Spec F H₁ In Out) :
    (S.mapAdvice proj).advice = fun h x => S.advice (proj h) x := rfl

@[simp] theorem _root_.Lurk.Spec.mapAdvice_post {F H₁ H₂ : Type} {In Out : Type → Type}
    (proj : H₂ → H₁) (S : Spec F H₁ In Out) : (S.mapAdvice proj).post = S.post := rfl

@[simp] theorem _root_.Lurk.Spec.mapAdvice_id {F H : Type} {In Out : Type → Type}
    (S : Spec F H In Out) : S.mapAdvice id = S := rfl

/-! ## Syntactic `.pub`-Freedom (`linHasPub`, `opHasPub`, `OpsNoPub`) -/

section NoPub

variable {F H : Type}

@[simp] theorem linHasPub_var_pub (i : Nat) : linHasPub (F := F) (.var (.pub i)) = true := rfl
@[simp] theorem linHasPub_var_aux (i : Nat) : linHasPub (F := F) (.var (.aux i)) = false := rfl
@[simp] theorem linHasPub_const (c : F) : linHasPub (.const c) = false := rfl
@[simp] theorem linHasPub_zero [Zero F] : linHasPub (0 : Lin F) = false := rfl
@[simp] theorem linHasPub_one [One F] : linHasPub (1 : Lin F) = false := rfl
@[simp] theorem linHasPub_add (a b : Lin F) :
    linHasPub (a + b) = (linHasPub a || linHasPub b) := rfl
@[simp] theorem linHasPub_sub (a b : Lin F) :
    linHasPub (a - b) = (linHasPub a || linHasPub b) := rfl
@[simp] theorem linHasPub_neg (a : Lin F) : linHasPub (-a) = linHasPub a := rfl
@[simp] theorem linHasPub_scale (c : F) (a : Lin F) :
    linHasPub (.scale c a) = linHasPub a := rfl

@[simp] theorem opHasPub_alloc (gen : H → Env F → F) :
    opHasPub (.alloc gen) = false := rfl
@[simp] theorem opHasPub_allocN (k : Nat) (gen : H → Env F → Vector F k) :
    opHasPub (.allocN k gen) = false := rfl
@[simp] theorem opHasPub_enforce (a b c : Lin F) (l : String) :
    opHasPub (H := H) (.enforce a b c l) = (linHasPub a || linHasPub b || linHasPub c) := rfl
@[simp] theorem opHasPub_enter (s : String) : opHasPub (F := F) (H := H) (.enter s) = false := rfl
@[simp] theorem opHasPub_exit : opHasPub (F := F) (H := H) .exit = false := rfl
@[simp] theorem opHasPub_fail (msg : String) : opHasPub (F := F) (H := H) (.fail msg) = false := rfl

/-- Every operation in `ops` is free of `.var (.pub _)` references. -/
def OpsNoPub (ops : List (Op F H)) : Prop :=
  ∀ op ∈ ops, opHasPub op = false

@[simp] theorem opsNoPub_nil : OpsNoPub ([] : List (Op F H)) := by
  intro op hop; cases hop

@[simp] theorem opsNoPub_cons (op : Op F H) (ops : List (Op F H)) :
    OpsNoPub (op :: ops) ↔ opHasPub op = false ∧ OpsNoPub ops := by
  simp [OpsNoPub]

@[simp] theorem opsNoPub_append (as bs : List (Op F H)) :
    OpsNoPub (as ++ bs) ↔ OpsNoPub as ∧ OpsNoPub bs := by
  constructor
  · intro h
    exact ⟨fun op hop => h op (List.mem_append_left bs hop),
           fun op hop => h op (List.mem_append_right as hop)⟩
  · intro ⟨ha, hb⟩ op hop
    rcases List.mem_append.mp hop with h | h
    · exact ha op h
    · exact hb op h

theorem opsNoPub_iff_any_eq_false (ops : List (Op F H)) :
    OpsNoPub ops ↔ ops.any opHasPub = false := by
  induction ops with
  | nil => simp
  | cons op rest ih =>
      simp only [opsNoPub_cons, List.any_cons, Bool.or_eq_false_iff, ih]

@[simp] theorem opsNoPub_pure {α : Type} (n : Nat) (a : α) :
    OpsNoPub ((pure a : Circuit F H α).ops n) := by
  simp [Circuit.ops_pure]

@[simp] theorem opsNoPub_bind {α β : Type} (n : Nat) (c : Circuit F H α) (f : α → Circuit F H β) :
    OpsNoPub ((c >>= f).ops n) ↔
      OpsNoPub (c.ops n) ∧ OpsNoPub ((f (c.output n)).ops (n + c.size n)) := by
  simp [Circuit.ops_bind]

@[simp] theorem opsNoPub_scope {α : Type} (n : Nat) (s : String) (c : Circuit F H α) :
    OpsNoPub ((scope s c).ops n) ↔ OpsNoPub (c.ops n) := by
  simp [ops_scope]

@[simp] theorem opsNoPub_alloc_circuit (n : Nat) (gen : H → Env F → F) :
    OpsNoPub ((alloc gen).ops n) := by
  simp [ops_alloc]

@[simp] theorem opsNoPub_allocN_circuit (n k : Nat) (gen : H → Env F → Vector F k) :
    OpsNoPub ((allocN k gen).ops n) := by
  simp [ops_allocN]

@[simp] theorem opsNoPub_enforce_circuit (n : Nat) (a b c : Lin F) (l : String) :
    OpsNoPub ((enforce (H := H) a b c l).ops n) ↔
      linHasPub a = false ∧ linHasPub b = false ∧ linHasPub c = false := by
  simp [ops_enforce, Bool.or_eq_false_iff, and_assoc]

/-- Any `.pub`-free linear combination whose auxiliary indices are `< numAux` is in range for
**every** public-input count `numPub` (including `numPub = 0` or `numPub = 2`). -/
theorem lin_inRange_of_auxBelow_noPub {numPub numAux : Nat} {l : Lin F}
    (haux : l.auxBelow numAux) (hnopub : linHasPub l = false) :
    l.inRange numPub numAux = true := by
  induction l with
  | var v =>
      cases v with
      | pub _ => simp at hnopub
      | aux i => simpa [Lin.inRange] using haux
  | const _ => rfl
  | add a b iha ihb =>
      simp only [linHasPub, Bool.or_eq_false_iff] at hnopub
      simp only [Lin.inRange, Bool.and_eq_true]
      exact ⟨iha haux.1 hnopub.1, ihb haux.2 hnopub.2⟩
  | sub a b iha ihb =>
      simp only [linHasPub, Bool.or_eq_false_iff] at hnopub
      simp only [Lin.inRange, Bool.and_eq_true]
      exact ⟨iha haux.1 hnopub.1, ihb haux.2 hnopub.2⟩
  | neg a iha => exact iha haux hnopub
  | scale _ a iha => exact iha haux hnopub

end NoPub

/-! ## Public-Input-Independent Causality (`Env.AgreeAuxBelow`, `OpsAuxOnlyCausal`) -/

section AuxOnlyCausal

variable {F H α β : Type}

/-- Two environments agree on all auxiliary variables with index `< k` (with arbitrary `pub`). -/
def Env.AgreeAuxBelow (k : Nat) (e₁ e₂ : Env F) : Prop :=
  ∀ i, i < k → e₁.aux i = e₂.aux i

theorem Env.AgreeAuxBelow.of_agreeBelow {k : Nat} {e₁ e₂ : Env F} (h : Env.AgreeBelow k e₁ e₂) :
    Env.AgreeAuxBelow k e₁ e₂ := h.2

theorem Env.AgreeAuxBelow.mono {k₁ k₂ : Nat} {e₁ e₂ : Env F} (hle : k₁ ≤ k₂)
    (h : Env.AgreeAuxBelow k₂ e₁ e₂) : Env.AgreeAuxBelow k₁ e₁ e₂ :=
  fun i hi => h i (Nat.lt_of_lt_of_le hi hle)

/-- A `.pub`-free linear combination with auxiliary indices `< k` evaluates identically on any two
environments agreeing on aux indices `< k`, regardless of `env.pub`. -/
theorem lin_eval_eq_of_agreeAuxBelow [PrimeField F] {k : Nat} {e₁ e₂ : Env F}
    (hagree : Env.AgreeAuxBelow k e₁ e₂) :
    ∀ {l : Lin F}, l.auxBelow k → linHasPub l = false → l.eval e₁ = l.eval e₂ := by
  intro l haux hnopub
  induction l with
  | var v =>
      cases v with
      | pub _ => simp at hnopub
      | aux i => exact hagree i haux
  | const _ => rfl
  | add a b iha ihb =>
      simp only [linHasPub, Bool.or_eq_false_iff] at hnopub
      simp only [Lin.eval, iha haux.1 hnopub.1, ihb haux.2 hnopub.2]
  | sub a b iha ihb =>
      simp only [linHasPub, Bool.or_eq_false_iff] at hnopub
      simp only [Lin.eval, iha haux.1 hnopub.1, ihb haux.2 hnopub.2]
  | neg a iha => simp only [Lin.eval, iha haux hnopub]
  | scale c a iha => simp only [Lin.eval, iha haux hnopub]

/-- A witness generator is aux-only causal at index `k` if its output depends only on advice `h` and
auxiliary variables strictly below `k` (never on `env.pub`). -/
def GenAuxOnlyCausal (k : Nat) (gen : H → Env F → α) : Prop :=
  ∀ (h : H) (e₁ e₂ : Env F), Env.AgreeAuxBelow k e₁ e₂ → gen h e₁ = gen h e₂

theorem GenAuxOnlyCausal.toGenCausal {k : Nat} {gen : H → Env F → α}
    (h : GenAuxOnlyCausal k gen) : GenCausal k gen :=
  fun adv e₁ e₂ hagree => h adv e₁ e₂ hagree.2

theorem GenAuxOnlyCausal.const (k : Nat) (f : H → α) :
    GenAuxOnlyCausal (F := F) k (fun h _ => f h) :=
  fun _ _ _ _ => rfl

/-- Every allocation generator in `ops` (starting at index `n`) is aux-only causal at its
allocation index. -/
def OpsAuxOnlyCausal : Nat → List (Op F H) → Prop
  | _, [] => True
  | n, .alloc gen :: ops => GenAuxOnlyCausal n gen ∧ OpsAuxOnlyCausal (n + 1) ops
  | n, .allocN k gen :: ops => GenAuxOnlyCausal n gen ∧ OpsAuxOnlyCausal (n + k) ops
  | n, .enforce .. :: ops => OpsAuxOnlyCausal n ops
  | n, .enter _ :: ops => OpsAuxOnlyCausal n ops
  | n, .exit :: ops => OpsAuxOnlyCausal n ops
  | n, .fail _ :: ops => OpsAuxOnlyCausal n ops

theorem OpsAuxOnlyCausal.toOpsCausal {n : Nat} {ops : List (Op F H)}
    (h : OpsAuxOnlyCausal n ops) : OpsCausal n ops := by
  induction ops generalizing n with
  | nil => trivial
  | cons op rest ih =>
      cases op with
      | alloc gen => exact ⟨h.1.toGenCausal, ih h.2⟩
      | allocN k gen => exact ⟨h.1.toGenCausal, ih h.2⟩
      | enforce _ _ _ _ => exact ih h
      | enter _ => exact ih h
      | exit => exact ih h
      | fail _ => exact ih h

@[simp] theorem opsAuxOnlyCausal_nil (n : Nat) :
    OpsAuxOnlyCausal n ([] : List (Op F H)) := trivial

@[simp] theorem opsAuxOnlyCausal_alloc (n : Nat) (gen : H → Env F → F) (ops : List (Op F H)) :
    OpsAuxOnlyCausal n (.alloc gen :: ops) ↔
      GenAuxOnlyCausal n gen ∧ OpsAuxOnlyCausal (n + 1) ops := Iff.rfl

@[simp] theorem opsAuxOnlyCausal_allocN (n k : Nat) (gen : H → Env F → Vector F k)
    (ops : List (Op F H)) :
    OpsAuxOnlyCausal n (.allocN k gen :: ops) ↔
      GenAuxOnlyCausal n gen ∧ OpsAuxOnlyCausal (n + k) ops := Iff.rfl

@[simp] theorem opsAuxOnlyCausal_enforce (n : Nat) (a b c : Lin F) (l : String)
    (ops : List (Op F H)) :
    OpsAuxOnlyCausal n (.enforce a b c l :: ops) ↔ OpsAuxOnlyCausal n ops := Iff.rfl

@[simp] theorem opsAuxOnlyCausal_enter (n : Nat) (s : String) (ops : List (Op F H)) :
    OpsAuxOnlyCausal n (.enter s :: ops) ↔ OpsAuxOnlyCausal n ops := Iff.rfl

@[simp] theorem opsAuxOnlyCausal_exit (n : Nat) (ops : List (Op F H)) :
    OpsAuxOnlyCausal n (.exit :: ops) ↔ OpsAuxOnlyCausal n ops := Iff.rfl

@[simp] theorem opsAuxOnlyCausal_fail (n : Nat) (msg : String) (ops : List (Op F H)) :
    OpsAuxOnlyCausal n (.fail msg :: ops) ↔ OpsAuxOnlyCausal n ops := Iff.rfl

@[simp] theorem opsAuxOnlyCausal_append (n : Nat) (as bs : List (Op F H)) :
    OpsAuxOnlyCausal n (as ++ bs) ↔
      OpsAuxOnlyCausal n as ∧ OpsAuxOnlyCausal (n + allocCount as) bs := by
  induction as generalizing n with
  | nil => simp
  | cons a as ih => cases a <;> simp [ih, and_assoc, Nat.add_assoc]

@[simp] theorem opsAuxOnlyCausal_pure (n : Nat) (a : α) :
    OpsAuxOnlyCausal n ((pure a : Circuit F H α).ops n) := by
  simp [Circuit.ops_pure]

@[simp] theorem opsAuxOnlyCausal_bind (n : Nat) (c : Circuit F H α) (f : α → Circuit F H β) :
    OpsAuxOnlyCausal n ((c >>= f).ops n) ↔
      OpsAuxOnlyCausal n (c.ops n) ∧
        OpsAuxOnlyCausal (n + c.size n) ((f (c.output n)).ops (n + c.size n)) := by
  simp [Circuit.ops_bind, Circuit.size]

@[simp] theorem opsAuxOnlyCausal_scope (n : Nat) (s : String) (c : Circuit F H α) :
    OpsAuxOnlyCausal n ((scope s c).ops n) ↔ OpsAuxOnlyCausal n (c.ops n) := by
  simp [ops_scope]

@[simp] theorem opsAuxOnlyCausal_alloc_circuit (n : Nat) (gen : H → Env F → F) :
    OpsAuxOnlyCausal n ((alloc gen).ops n) ↔ GenAuxOnlyCausal n gen := by
  simp [ops_alloc]

@[simp] theorem opsAuxOnlyCausal_enforce_circuit (n : Nat) (a b c : Lin F) (l : String) :
    OpsAuxOnlyCausal n ((enforce (H := H) a b c l).ops n) := by
  simp [ops_enforce]

end AuxOnlyCausal

/-! ## `LawfulStepCircuit` Predicate and Corollaries -/

/-- Formal dual-synthesis, relocatability, causality, and specification contract for a Nova user
step circuit `step : StepCircuitWithAdvice arity UserH` against `stepSpec` (AUD-22).

A `LawfulStepCircuit` guarantees:
1. `verified`: for EVERY advice type `H` and projection `proj : H → UserH`, `step.synthesize proj`
   is `Verified` (`Sound`, `Complete`, and `GadgetCausal`) for `stepSpec.mapAdvice proj` at any
   starting aux offset `n` and any input wires `zi`.
2. `noPub_ops` and `noPub_out`: when given `.pub`-free input wires `zi`, `step.synthesize proj`
   emits no `.var (.pub _)` in any constraint or output wire (hence passes `step.validateNoPub`).
3. `auxOnlyCausal`: when given `.pub`-free input wires `zi` with aux indices `< n`, every emitted
   witness generator is independent of `env.pub` and reads only aux variables strictly below its
   own allocation index. -/
structure LawfulStepCircuit {arity : Nat} {UserH : Type}
    (step : StepCircuitWithAdvice arity UserH)
    (stepSpec : Spec VestaFp UserH (Vec arity) (Vec arity)) : Prop where
  verified : ∀ {H : Type} (proj : H → UserH),
    (stepSpec.mapAdvice proj).Verified (step.synthesize proj)
  noPub_ops : ∀ {H : Type} (proj : H → UserH) (n : Nat) (zi : Vector (Lin VestaFp) arity),
    (∀ (i : Nat) (hi : i < arity), zi[i].auxBelow n ∧ linHasPub zi[i] = false) →
    OpsNoPub ((step.synthesize proj zi).ops n)
  noPub_out : ∀ {H : Type} (proj : H → UserH) (n : Nat) (zi : Vector (Lin VestaFp) arity),
    (∀ (i : Nat) (hi : i < arity), zi[i].auxBelow n ∧ linHasPub zi[i] = false) →
    ∀ (i : Nat) (hi : i < arity), linHasPub ((step.synthesize proj zi).output n)[i] = false
  auxOnlyCausal : ∀ {H : Type} (proj : H → UserH) (n : Nat) (zi : Vector (Lin VestaFp) arity),
    (∀ (i : Nat) (hi : i < arity), zi[i].auxBelow n ∧ linHasPub zi[i] = false) →
    OpsAuxOnlyCausal n ((step.synthesize proj zi).ops n)

namespace LawfulStepCircuit

variable {arity : Nat} {UserH : Type}
  {step : StepCircuitWithAdvice arity UserH}
  {stepSpec : Spec VestaFp UserH (Vec arity) (Vec arity)}

/-- Every `LawfulStepCircuit` unconditionally passes the build-time `validateNoPub` check in
`PublicParams.setupWithAdvice` and `compilePrimaryAugmented`. -/
theorem validateNoPub_ok (h : LawfulStepCircuit step stepSpec) :
    step.validateNoPub = .ok () := by
  unfold StepCircuitWithAdvice.validateNoPub
  let dummyZi : Vector (Lin VestaFp) arity := Vector.ofFn fun i : Fin arity => .var (.aux i.val)
  have hdummy : ∀ (i : Nat) (hi : i < arity),
      dummyZi[i].auxBelow arity ∧ linHasPub dummyZi[i] = false := by
    intro i hi
    simp [dummyZi, hi]
  have hops : ((step.synthesize id dummyZi).ops arity).any opHasPub = false :=
    (opsNoPub_iff_any_eq_false _).mp (h.noPub_ops id arity dummyZi hdummy)
  have hout : ((step.synthesize id dummyZi).output arity).toArray.any linHasPub = false := by
    rw [← Array.any_toList]
    by_contra hne
    have htrue : ((step.synthesize id dummyZi).output arity).toArray.toList.any linHasPub = true :=
      Bool.eq_true_of_not_eq_false hne
    rw [List.any_eq_true] at htrue
    obtain ⟨w, hw, hwpub⟩ := htrue
    rw [List.mem_iff_getElem] at hw
    obtain ⟨i, hi, rfl⟩ := hw
    have hia : i < arity := by simpa using hi
    have hno := h.noPub_out id arity dummyZi hdummy i hia
    have hget : ((step.synthesize id dummyZi).output arity).toArray.toList[i] =
        ((step.synthesize id dummyZi).output arity)[i] := rfl
    rw [hget, hno] at hwpub
    exact Bool.false_ne_true hwpub
  change (if ((step.synthesize id dummyZi).build arity).2.any opHasPub then _
    else if ((step.synthesize id dummyZi).build arity).1.toArray.any linHasPub then _
    else Except.ok ()) = Except.ok ()
  simp only [Circuit.fst_build, Circuit.snd_build, hops, hout, Bool.false_eq_true, ↓reduceIte]

/-- Standalone verification specialization (`H = UserH`, `proj = id`). -/
theorem verified_standalone (h : LawfulStepCircuit step stepSpec) :
    stepSpec.Verified (step.synthesize id) := by
  simpa using h.verified id

/-- Embedded Primary verification specialization (`H = PrimaryAdvice arity UserH`,
`proj = PrimaryAdvice.userAdvice`). -/
theorem verified_primary (h : LawfulStepCircuit step stepSpec) :
    (stepSpec.mapAdvice (PrimaryAdvice.userAdvice (arity := arity))).Verified
      (step.synthesize (PrimaryAdvice.userAdvice (arity := arity))) :=
  h.verified PrimaryAdvice.userAdvice

/-- Standalone compiled step soundness: any satisfying witness `(aux, z)` for `compiledStep`
implies `stepSpec.post z out`. -/
theorem compileStep_sound_isSat (h : LawfulStepCircuit step stepSpec)
    {c : Compiled VestaFp UserH}
    (hcomp : compileWithPubShape (In := Vec arity) (step.synthesize id) = .ok c)
    {aux : Array VestaFp} {z : Vector VestaFp arity}
    (haux : aux.size = c.shape.numAux)
    (hpre : stepSpec.pre z)
    (hsat : c.shape.isSat (R1CS.assemble aux (PubShape.encodePub (T := Vec arity) z)) = true) :
    stepSpec.post z
      (evalShape (In := Vec arity)
        (Env.ofArrays (PubShape.encodePub (T := Vec arity) z) aux)
        ((step.synthesize id (PubShape.pubWires (T := Vec arity) 0)).output 0)) :=
  h.verified_standalone.compilePub_sound_isSat hcomp haux hpre hsat

/-- Standalone compiled step completeness: honest `witgen` satisfies `compiledStep`. -/
theorem compileStep_complete_isSat (h : LawfulStepCircuit step stepSpec)
    {c : Compiled VestaFp UserH}
    (hcomp : compileWithPubShape (In := Vec arity) (step.synthesize id) = .ok c)
    {adv : UserH} {z : Vector VestaFp arity}
    (hpre : stepSpec.pre z)
    (hadv : stepSpec.advice adv z) :
    c.isSat adv (PubShape.encodePub (T := Vec arity) z) = true :=
  h.verified_standalone.compilePub_complete_isSat hcomp hpre hadv

end LawfulStepCircuit

/-! ## Determinism & Exact Honest-Step Completeness Contracts (`D78`) -/

/-- Determinism of a step specification: each input state `z` admits at most one valid next state. -/
def StepDeterministic {arity : Nat} {UserH : Type}
    (stepSpec : Spec VestaFp UserH (Vec arity) (Vec arity)) : Prop :=
  ∀ z z₁ z₂, stepSpec.post z z₁ → stepSpec.post z z₂ → z₁ = z₂

/-- Exact honest completeness of `step.synthesize` at a concrete `(adv, z, zNext)` transition (`D78`):
under any enclosing advice type `H` and projection `proj : H → UserH` with `proj h = adv`, honest
execution of `step.synthesize proj` on input wires evaluating to `z` satisfies all constraints AND
evaluates its output wires to `zNext`.

Unlike `StepDeterministic` (which is mathematically unprovable for hash-unconsing circuits such as
`lurkStepCircuit` because 4-to-1 Poseidon is many-to-one), `ExactHonestStep` only constrains the
**honest** witness trace. Any deterministic `LawfulStepCircuit` implies `ExactHonestStep` via
`LawfulStepCircuit.exactHonestStep_of_det`. -/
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

/-- Any `LawfulStepCircuit` with a deterministic `stepSpec` satisfies `ExactHonestStep` at any
transition `(adv, z, zNext)` witnessing `stepSpec.pre z`, `stepSpec.advice adv z`, and
`stepSpec.post z zNext`. -/
theorem LawfulStepCircuit.exactHonestStep_of_det {arity : Nat} {UserH : Type}
    {step : StepCircuitWithAdvice arity UserH}
    {stepSpec : Spec VestaFp UserH (Vec arity) (Vec arity)}
    (hStep : LawfulStepCircuit step stepSpec)
    (hDet : StepDeterministic stepSpec)
    {adv : UserH} {z zNext : Vector VestaFp arity}
    (hPre : stepSpec.pre z) (hAdv : stepSpec.advice adv z)
    (hPost : stepSpec.post z zNext) :
    ExactHonestStep step adv z zNext := by
  intro H proj n h env zi hproj hzi hh
  have hver := hStep.verified proj
  have hpre' : (stepSpec.mapAdvice proj).pre (evalShape (In := Vec arity) env zi) := by
    simp only [Spec.mapAdvice_pre, hzi]; exact hPre
  have hadv' : (stepSpec.mapAdvice proj).advice h (evalShape (In := Vec arity) env zi) := by
    simp only [Spec.mapAdvice_advice, hproj, hzi]; exact hAdv
  have hc : ConstraintsHold env ((step.synthesize proj zi).ops n) :=
    hver.complete n h env zi hpre' hadv' hh
  have hpost' : stepSpec.post z
      (evalShape (In := Vec arity) env ((step.synthesize proj zi).output n)) := by
    have hs := hver.sound n env zi hpre' hc
    simp only [Spec.mapAdvice_post, hzi] at hs
    exact hs
  exact ⟨hc, hDet z _ zNext hpost' hPost⟩

/-! ## Concrete Verified `LawfulStepCircuit` Examples -/

section ConcreteExamples

/-- Polymorphic cubic step body `z ↦ z³ + z + c` (`arity = 1`). -/
def cubicBody {F H : Type} [PrimeField F] (c : F) (z : Vector (Lin F) 1) :
    Circuit F H (Vector (Lin F) 1) :=
  scope "cubicStep" do
    let x := z[0]
    let x2 ← square x
    let x3 ← mul x2 x
    pure #v[x3 + x + .const c]

/-- Specification of `cubicBody c`: `out = #v[z[0]³ + z[0] + c]`. -/
def cubicBodySpec {F H : Type} [FieldModel F] (c : F) : Spec F H (Vec 1) (Vec 1) where
  post z out := out = #v[z[0] * z[0] * z[0] + z[0] + c]

theorem cubicBody_sound {F H : Type} [FieldModel F] (c : F) :
    (cubicBodySpec (F := F) (H := H) c).Sound (cubicBody c) := by
  intro n env z _ hc
  dsimp only [cubicBody] at hc ⊢
  simp only [constraintsHold_scope, output_scope, Circuit.constraintsHold_bind_eq,
    Circuit.output_bind_eq, Circuit.output_pure] at hc ⊢
  obtain ⟨hcSq, hcMul, _⟩ := hc
  have hx2 := square_sound (F := F) (H := H) n env z[0] trivial hcSq
  have hx3 := mul_sound (F := F) (H := H) (n + (square (H := H) z[0]).size n) env
    ((square (H := H) z[0]).output n, z[0]) trivial hcMul
  simp only [squareSpec, mulSpec, evalShape_both, evalShape_single] at hx2 hx3
  simp only [cubicBodySpec, evalShape_vec]
  apply Vector.ext
  intro i hi
  have hi0 : i = 0 := by omega
  subst hi0
  simp only [Vector.getElem_map, Vector.getElem_mk, List.getElem_toArray, List.getElem_cons_zero,
    Lin.eval_add, Lin.eval_const, hx3, hx2]

theorem cubicBody_complete {F H : Type} [FieldModel F] (c : F) :
    (cubicBodySpec (F := F) (H := H) c).Complete (cubicBody c) := by
  intro n h env z _ _ hh
  dsimp only [cubicBody] at hh ⊢
  simp only [honest_scope, constraintsHold_scope, Circuit.honest_bind_eq,
    Circuit.constraintsHold_bind_eq, Circuit.ops_pure, honest_nil, constraintsHold_nil,
    and_true] at hh ⊢
  obtain ⟨hhSq, hhMul⟩ := hh
  exact ⟨square_complete (F := F) (H := H) n h env z[0] trivial trivial hhSq,
    mul_complete (F := F) (H := H) (n + (square (H := H) z[0]).size n) h env
      ((square (H := H) z[0]).output n, z[0]) trivial trivial hhMul⟩

theorem cubicBody_causal {F H : Type} [PrimeField F] (c : F) :
    GadgetCausal (In := Vec 1) (Out := Vec 1) (cubicBody (F := F) (H := H) c) := by
  intro n z hz
  simp only [cubicBody, opsCausal_scope, output_scope,
    size_scope, allWires_vecOf, allWires_single] at hz ⊢
  refine causal_bind_lin (Q := fun m out => AllWires.all (T := Vec 1) (Lin.auxBelow m) out)
    (square_causal (F := F) (H := H) n z[0] (hz 0 (by omega)))
    fun m1 x2 hm01 hx2 => ?_
  refine causal_bind_lin (Q := fun m out => AllWires.all (T := Vec 1) (Lin.auxBelow m) out)
    (mul_causal (F := F) (H := H) m1 (x2, z[0]) ⟨hx2, (hz 0 (by omega)).mono hm01⟩)
    fun m2 x3 hm12 hx3 => ?_
  have hm02 : n ≤ m2 := Nat.le_trans hm01 hm12
  simp only [opsCausal_pure, Circuit.output_pure, Circuit.size_pure, Nat.add_zero, true_and]
  intro i hi
  have hi0 : i = 0 := by omega
  subst hi0
  exact ⟨⟨hx3, (hz 0 (by omega)).mono hm02⟩, trivial⟩

/-- Standard Nova test cubic step circuit `z ↦ z³ + z + c` (`arity = 1`, e.g. `c = 5`). -/
def cubicStepCircuit (c : VestaFp := VestaFp.ofNat 5) : StepCircuit 1 where
  synthesize z := cubicBody c z

/-- Specification of `cubicStepCircuit c`: `out = #v[z[0]³ + z[0] + c]`. -/
def cubicStepSpec (c : VestaFp := VestaFp.ofNat 5) : Spec VestaFp Unit (Vec 1) (Vec 1) :=
  cubicBodySpec c

theorem cubicStepCircuit_lawful (c : VestaFp := VestaFp.ofNat 5) :
    LawfulStepCircuit (cubicStepCircuit c).withUnitAdvice (cubicStepSpec c) where
  verified _ := ⟨⟨cubicBody_sound c, cubicBody_complete c⟩, cubicBody_causal c⟩
  noPub_ops := by
    intro H _ n z hz
    have hz0 : linHasPub z[0] = false := (hz 0 (by omega)).2
    simp [StepCircuit.withUnitAdvice, cubicStepCircuit, cubicBody, square, mul, hz0]
  noPub_out := by
    intro H _ n z hz i hi
    have hi0 : i = 0 := by omega
    subst hi0
    have hz0 : linHasPub z[0] = false := (hz 0 (by omega)).2
    simp [StepCircuit.withUnitAdvice, cubicStepCircuit, cubicBody, square, mul, hz0]
  auxOnlyCausal := by
    intro H _ n z hz
    have ⟨haux0, hnp0⟩ := hz 0 (by omega)
    simp only [StepCircuit.withUnitAdvice, cubicStepCircuit, cubicBody, opsAuxOnlyCausal_scope,
      opsAuxOnlyCausal_bind, square, mul, opsAuxOnlyCausal_alloc_circuit,
      opsAuxOnlyCausal_enforce_circuit, opsAuxOnlyCausal_pure, Circuit.output_bind,
      output_alloc, Circuit.output_pure, Circuit.size_bind, size_alloc,
      size_enforce, Circuit.size_pure, Nat.add_zero, and_true]
    refine ⟨?_, ?_⟩
    · intro h e₁ e₂ hagree
      have h0 := lin_eval_eq_of_agreeAuxBelow hagree haux0 hnp0
      simp only [h0]
    · intro h e₁ e₂ hagree
      have h0 := lin_eval_eq_of_agreeAuxBelow (hagree.mono (Nat.le_add_right n 1)) haux0 hnp0
      have h1 : e₁.aux n = e₂.aux n := hagree n (by omega)
      simp only [Lin.eval, Env.get, h0, h1]

/-- Advice-carrying square-root step circuit (`StepCircuitWithAdvice 1 VestaFp`): reads hint
`r : VestaFp`, constrains `r² = z[0]`, and outputs `#v[r + 5]`. -/
def sqrtHintStepCircuit : StepCircuitWithAdvice 1 VestaFp where
  synthesize getHint z := scope "sqrtHintStep" do
    let r ← alloc fun h _ => getHint h
    let r2 ← square r
    assertEq r2 z[0] "r^2 = z"
    pure #v[r + .const (VestaFp.ofNat 5)]

/-- Specification of `sqrtHintStepCircuit`: `post` enforces `(out[0] - 5)² = z[0]`; completeness
`advice` requires `hint² = z[0]`. -/
def sqrtHintStepSpec : Spec VestaFp VestaFp (Vec 1) (Vec 1) where
  advice hint z := hint * hint = z[0]
  post z out := (out[0] - VestaFp.ofNat 5) * (out[0] - VestaFp.ofNat 5) = z[0]

theorem sqrtHintStepCircuit_lawful :
    LawfulStepCircuit sqrtHintStepCircuit sqrtHintStepSpec where
  verified := by
    intro H proj
    refine ⟨⟨?_, ?_⟩, ?_⟩
    · intro n env z _ hc
      dsimp only [sqrtHintStepCircuit] at hc ⊢
      simp only [constraintsHold_scope, output_scope, Circuit.constraintsHold_bind_eq,
        Circuit.output_bind_eq, ops_alloc, constraintsHold_alloc, constraintsHold_nil,
        output_alloc, size_alloc, true_and] at hc ⊢
      obtain ⟨hcSq, hcEq, _⟩ := hc
      have hsq := square_sound (F := VestaFp) (H := H) (n + 1) env (.var (.aux n)) trivial hcSq
      have heq := assertEq_sound (F := VestaFp) (H := H) "r^2 = z"
        (n + 1 + (square (H := H) (.var (.aux n))).size (n + 1)) env
        ((square (H := H) (.var (.aux n))).output (n + 1), z[0]) trivial hcEq
      simp only [squareSpec, assertEqSpec, evalShape_both, evalShape_single] at hsq heq
      simp only [Spec.mapAdvice_post, sqrtHintStepSpec, Circuit.output_pure, evalShape_vec,
        Vector.getElem_map, Vector.getElem_mk, List.getElem_toArray, List.getElem_cons_zero,
        Lin.eval_add, Lin.eval_const, add_sub_cancel_right]
      rw [← hsq, heq]
    · intro n h env z _ hadv hh
      simp only [Spec.mapAdvice_advice, sqrtHintStepSpec, evalShape_vec,
        Vector.getElem_map] at hadv
      dsimp only [sqrtHintStepCircuit] at hh ⊢
      simp only [honest_scope, constraintsHold_scope, Circuit.honest_bind_eq,
        Circuit.constraintsHold_bind_eq, ops_alloc, honest_alloc, honest_nil,
        constraintsHold_alloc, constraintsHold_nil, Circuit.ops_pure, output_alloc, size_alloc,
        and_true, true_and] at hh ⊢
      obtain ⟨hhr, hhSq, hhEq⟩ := hh
      have hcSq := square_complete (F := VestaFp) (H := H) (n + 1) h env (.var (.aux n))
        trivial trivial hhSq
      have hsq := square_sound (F := VestaFp) (H := H) (n + 1) env (.var (.aux n)) trivial hcSq
      simp only [squareSpec, evalShape_single, Lin.eval_var, Env.get_aux] at hsq
      have hprop : evalShape (In := Pair) env
          ((square (H := H) (.var (.aux n))).output (n + 1), z[0]) |>
          (assertEqSpec (F := VestaFp) (H := H)).prop := by
        simp only [assertEqSpec, evalShape_both, evalShape_single]
        rw [hsq, hhr, hadv]
      have hcEq := assertEq_complete (F := VestaFp) (H := H) "r^2 = z"
        (n + 1 + (square (H := H) (.var (.aux n))).size (n + 1)) h env
        ((square (H := H) (.var (.aux n))).output (n + 1), z[0]) trivial hprop trivial hhEq
      exact ⟨hcSq, hcEq⟩
    · intro n z hz
      simp only [sqrtHintStepCircuit, opsCausal_scope, output_scope, size_scope,
        allWires_vecOf, allWires_single] at hz ⊢
      refine causal_bind_lin (Q := fun m out => AllWires.all (T := Vec 1) (Lin.auxBelow m) out)
        (n := n) (c := alloc fun h _ => proj h)
        ⟨by simp [GenCausal], by simp⟩
        fun m1 r hm01 hr => ?_
      refine causal_bind_lin (Q := fun m out => AllWires.all (T := Vec 1) (Lin.auxBelow m) out)
        (square_causal (F := VestaFp) (H := H) m1 r hr)
        fun m2 r2 hm12 hr2 => ?_
      have hm02 : n ≤ m2 := Nat.le_trans hm01 hm12
      refine causal_seq (Q := fun m out => AllWires.all (T := Vec 1) (Lin.auxBelow m) out)
        (assertEq_causal (F := VestaFp) (H := H) "r^2 = z" m2 (r2, z[0])
          ⟨hr2, (hz 0 (by omega)).mono hm02⟩).1
        fun m3 hm23 => ?_
      have hm13 : m1 ≤ m3 := Nat.le_trans hm12 hm23
      simp only [opsCausal_pure, Circuit.output_pure, Circuit.size_pure, Nat.add_zero, true_and]
      intro i hi
      have hi0 : i = 0 := by omega
      subst hi0
      exact ⟨hr.mono hm13, trivial⟩
  noPub_ops := by
    intro H proj n z hz
    have hz0 : linHasPub z[0] = false := (hz 0 (by omega)).2
    simp [sqrtHintStepCircuit, square, assertEq, hz0]
  noPub_out := by
    intro H proj n z hz i hi
    have hi0 : i = 0 := by omega
    subst hi0
    simp [sqrtHintStepCircuit, square, assertEq]
  auxOnlyCausal := by
    intro H proj n z _
    simp only [sqrtHintStepCircuit, opsAuxOnlyCausal_scope, opsAuxOnlyCausal_bind, square,
      assertEq, opsAuxOnlyCausal_alloc_circuit, opsAuxOnlyCausal_enforce_circuit,
      opsAuxOnlyCausal_pure, Circuit.output_bind, output_alloc,
      Circuit.output_pure, Circuit.size_bind, size_alloc, size_enforce, Circuit.size_pure,
      Nat.add_zero, and_true]
    refine ⟨GenAuxOnlyCausal.const n proj, ?_⟩
    intro h e₁ e₂ hagree
    have hn : e₁.aux n = e₂.aux n := hagree n (by omega)
    simp only [Lin.eval, Env.get, hn]

end ConcreteExamples

end Lurk.Nova
