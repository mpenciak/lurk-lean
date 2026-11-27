module

public import LurkProofs.Field
public import Lurk.Circuit.Compile
public import Lurk.Circuit.Semantics
public import Lurk.Circuit.Spec

/-!
# Witness generation soundness (Gap 1 / TODO B4)

`Lurk.Circuit.Spec.Complete` states that any assignment `env` satisfying `Honest h env 0 ops`
satisfies all constraints of `ops`. To connect that theorem to what the prover actually executes
(`Compiled.witgen`), we must show that running the allocation generators sequentially produces an
`Honest` assignment.

That holds whenever the operations are **causal** (`OpsCausal`): each allocation generator at
index `k` depends only on the public inputs and on auxiliary variables strictly below `k`. Because
`Compiled.witgen` only appends to `aux`, extending `aux` after step `k` never changes the values
of variables `< k`, so the value computed at step `k` agrees with what the same generator computes
against the final completed environment.

Key definitions and theorems:
- `Env.AgreeBelow k e₁ e₂`: agreement on all public inputs and auxiliary variables `< k`.
- `Lin.auxBelow k l` and `Lin.eval_eq_of_agreeBelow`: syntactic causality criterion for `Lin` trees.
- `GenCausal k gen`, `WitStepsCausal n steps`, `OpsCausal n ops`: causal ordering predicates with
  compositional `@[simp]` lemmas matching `Honest` and `ConstraintsHold`.
- `extractWitness ops`: the witness program extracted from a list of operations.
- `Compiled.witgen_size`: the generated auxiliary array has size equal to the total allocation count.
- `Compiled.witgen_stepsHonest`: causal witness steps produce a `StepsHonest` assignment.
- `Compiled.witgen_honest_of_extract`: if `c.witness.toList = extractWitness ops` and
  `OpsCausal 0 ops`, then `Honest h (Env.ofArrays pub (c.witgen h pub)) 0 ops`.
-/

@[expose] public section

namespace Lurk

attribute [grind =]
  Env.get_pub Env.get_aux
  Lin.eval_var Lin.eval_const Lin.eval_add Lin.eval_sub Lin.eval_neg Lin.eval_scale
  Lin.eval_zero Lin.eval_one Lin.eval_natCast

section EnvAgreement

variable {F H α β γ : Type}

/-- Two environments agree on all public inputs and on all auxiliary variables with index `< k`. -/
def Env.AgreeBelow (k : Nat) (e₁ e₂ : Env F) : Prop :=
  (∀ i, e₁.pub i = e₂.pub i) ∧ (∀ i, i < k → e₁.aux i = e₂.aux i)

theorem Env.AgreeBelow.refl (k : Nat) (e : Env F) : Env.AgreeBelow k e e :=
  ⟨fun _ => rfl, fun _ _ => rfl⟩

theorem Env.AgreeBelow.symm {k : Nat} {e₁ e₂ : Env F} (h : Env.AgreeBelow k e₁ e₂) :
    Env.AgreeBelow k e₂ e₁ :=
  ⟨fun i => (h.1 i).symm, fun i hi => (h.2 i hi).symm⟩

theorem Env.AgreeBelow.trans {k : Nat} {e₁ e₂ e₃ : Env F}
    (h₁₂ : Env.AgreeBelow k e₁ e₂) (h₂₃ : Env.AgreeBelow k e₂ e₃) :
    Env.AgreeBelow k e₁ e₃ :=
  ⟨fun i => (h₁₂.1 i).trans (h₂₃.1 i), fun i hi => (h₁₂.2 i hi).trans (h₂₃.2 i hi)⟩

theorem Env.AgreeBelow.mono {k₁ k₂ : Nat} {e₁ e₂ : Env F}
    (hle : k₁ ≤ k₂) (h : Env.AgreeBelow k₂ e₁ e₂) :
    Env.AgreeBelow k₁ e₁ e₂ :=
  ⟨h.1, fun i hi => h.2 i (Nat.lt_of_lt_of_le hi hle)⟩

/-- Every auxiliary variable appearing in `l` has index strictly below `k`. -/
def Lin.auxBelow (k : Nat) : Lin F → Prop
  | .var (.pub _) => True
  | .var (.aux i) => i < k
  | .const _ => True
  | .add a b => a.auxBelow k ∧ b.auxBelow k
  | .sub a b => a.auxBelow k ∧ b.auxBelow k
  | .neg a => a.auxBelow k
  | .scale _ a => a.auxBelow k

@[simp] theorem Lin.auxBelow_var_pub (k i : Nat) :
    (Lin.var (.pub i) : Lin F).auxBelow k ↔ True := Iff.rfl

@[simp] theorem Lin.auxBelow_var_aux (k i : Nat) :
    (Lin.var (.aux i) : Lin F).auxBelow k ↔ i < k := Iff.rfl

@[simp] theorem Lin.auxBelow_const (k : Nat) (c : F) :
    (Lin.const c).auxBelow k ↔ True := Iff.rfl

@[simp] theorem Lin.auxBelow_add (k : Nat) (a b : Lin F) :
    (a + b).auxBelow k ↔ a.auxBelow k ∧ b.auxBelow k := Iff.rfl

@[simp] theorem Lin.auxBelow_sub (k : Nat) (a b : Lin F) :
    (a - b).auxBelow k ↔ a.auxBelow k ∧ b.auxBelow k := Iff.rfl

@[simp] theorem Lin.auxBelow_neg (k : Nat) (a : Lin F) :
    (-a).auxBelow k ↔ a.auxBelow k := Iff.rfl

@[simp] theorem Lin.auxBelow_scale (k : Nat) (c : F) (a : Lin F) :
    (Lin.scale c a).auxBelow k ↔ a.auxBelow k := Iff.rfl

@[simp] theorem Lin.auxBelow_zero [Zero F] (k : Nat) :
    (0 : Lin F).auxBelow k ↔ True := Iff.rfl

@[simp] theorem Lin.auxBelow_one [One F] (k : Nat) :
    (1 : Lin F).auxBelow k ↔ True := Iff.rfl

@[grind →] theorem Lin.auxBelow_mono {k₁ k₂ : Nat} (hle : k₁ ≤ k₂) :
    ∀ {l : Lin F}, l.auxBelow k₁ → l.auxBelow k₂ := by
  intro l hl
  induction l with
  | var v =>
      cases v with
      | pub _ => trivial
      | aux _ => exact Nat.lt_of_lt_of_le hl hle
  | const _ => trivial
  | add _ _ iha ihb => exact ⟨iha hl.1, ihb hl.2⟩
  | sub _ _ iha ihb => exact ⟨iha hl.1, ihb hl.2⟩
  | neg _ iha => exact iha hl
  | scale _ _ iha => exact iha hl

theorem Lin.auxBelow.mono {k₁ k₂ : Nat} {l : Lin F} (hl : l.auxBelow k₁) (hle : k₁ ≤ k₂) :
    l.auxBelow k₂ :=
  Lin.auxBelow_mono hle hl

/-- Every variable appearing in `l` is an auxiliary variable (no `.var (.pub _)` references). -/
def Lin.noPub : Lin F → Prop
  | .var (.pub _) => False
  | .var (.aux _) => True
  | .const _ => True
  | .add a b => a.noPub ∧ b.noPub
  | .sub a b => a.noPub ∧ b.noPub
  | .neg a => a.noPub
  | .scale _ a => a.noPub

@[simp, grind =] theorem Lin.noPub_var_pub (i : Nat) :
    (Lin.var (.pub i) : Lin F).noPub ↔ False := Iff.rfl

@[simp, grind =] theorem Lin.noPub_var_aux (i : Nat) :
    (Lin.var (.aux i) : Lin F).noPub ↔ True := Iff.rfl

@[simp, grind =] theorem Lin.noPub_const (c : F) :
    (Lin.const c).noPub ↔ True := Iff.rfl

@[simp, grind =] theorem Lin.noPub_add (a b : Lin F) :
    (a + b).noPub ↔ a.noPub ∧ b.noPub := Iff.rfl

@[simp, grind =] theorem Lin.noPub_sub (a b : Lin F) :
    (a - b).noPub ↔ a.noPub ∧ b.noPub := Iff.rfl

@[simp, grind =] theorem Lin.noPub_neg (a : Lin F) :
    (-a).noPub ↔ a.noPub := Iff.rfl

@[simp, grind =] theorem Lin.noPub_scale (c : F) (a : Lin F) :
    (Lin.scale c a).noPub ↔ a.noPub := Iff.rfl

@[simp, grind =] theorem Lin.noPub_zero [Zero F] :
    (0 : Lin F).noPub ↔ True := Iff.rfl

@[simp, grind =] theorem Lin.noPub_one [One F] :
    (1 : Lin F).noPub ↔ True := Iff.rfl

@[simp, grind =] theorem Lin.noPub_natCast [NatCast F] (m : Nat) :
    ((m : Lin F)).noPub ↔ True := Iff.rfl

/-- Unified wire well-formedness below aux watermark `n`:
- when `noPub = false`, every auxiliary variable in `l` has index `< n` (`l.auxBelow n`);
- when `noPub = true`, `l` additionally contains no `.var (.pub _)` references (`l.noPub`). -/
def Lin.wfBelow (noPub : Bool) (n : Nat) (l : Lin F) : Prop :=
  (if noPub then l.noPub else True) ∧ l.auxBelow n

@[simp, grind =] theorem Lin.wfBelow_false (n : Nat) (l : Lin F) :
    l.wfBelow false n ↔ l.auxBelow n := by
  simp [Lin.wfBelow]

@[simp, grind =] theorem Lin.wfBelow_true (n : Nat) (l : Lin F) :
    l.wfBelow true n ↔ l.noPub ∧ l.auxBelow n := by
  simp [Lin.wfBelow]

@[simp, grind =] theorem Lin.wfBelow_var_pub (noPub : Bool) (n i : Nat) :
    (Lin.var (.pub i) : Lin F).wfBelow noPub n ↔ noPub = false := by
  cases noPub <;> simp [Lin.wfBelow]

@[simp, grind =] theorem Lin.wfBelow_var_aux (noPub : Bool) (n i : Nat) :
    (Lin.var (.aux i) : Lin F).wfBelow noPub n ↔ i < n := by
  cases noPub <;> simp [Lin.wfBelow]

@[simp, grind =] theorem Lin.wfBelow_const (noPub : Bool) (n : Nat) (c : F) :
    (Lin.const c).wfBelow noPub n ↔ True := by
  cases noPub <;> simp [Lin.wfBelow]

@[simp, grind =] theorem Lin.wfBelow_zero [Zero F] (noPub : Bool) (n : Nat) :
    (0 : Lin F).wfBelow noPub n ↔ True := by
  cases noPub <;> simp [Lin.wfBelow]

@[simp, grind =] theorem Lin.wfBelow_one [One F] (noPub : Bool) (n : Nat) :
    (1 : Lin F).wfBelow noPub n ↔ True := by
  cases noPub <;> simp [Lin.wfBelow]

@[simp, grind =] theorem Lin.wfBelow_natCast [NatCast F] (noPub : Bool) (n m : Nat) :
    ((m : Lin F)).wfBelow noPub n ↔ True := by
  cases noPub <;> exact ⟨fun _ => trivial, fun _ => ⟨trivial, trivial⟩⟩

@[simp, grind =] theorem Lin.wfBelow_add (noPub : Bool) (n : Nat) (a b : Lin F) :
    (a + b).wfBelow noPub n ↔ a.wfBelow noPub n ∧ b.wfBelow noPub n := by
  cases noPub
  · simp [Lin.wfBelow]
  · simp only [Lin.wfBelow, ↓reduceIte, Lin.noPub_add, Lin.auxBelow_add]; tauto

@[simp, grind =] theorem Lin.wfBelow_sub (noPub : Bool) (n : Nat) (a b : Lin F) :
    (a - b).wfBelow noPub n ↔ a.wfBelow noPub n ∧ b.wfBelow noPub n := by
  cases noPub
  · simp [Lin.wfBelow]
  · simp only [Lin.wfBelow, ↓reduceIte, Lin.noPub_sub, Lin.auxBelow_sub]; tauto

@[simp, grind =] theorem Lin.wfBelow_neg (noPub : Bool) (n : Nat) (a : Lin F) :
    (-a).wfBelow noPub n ↔ a.wfBelow noPub n := by
  cases noPub <;> simp [Lin.wfBelow]

@[simp, grind =] theorem Lin.wfBelow_scale (noPub : Bool) (n : Nat) (c : F) (a : Lin F) :
    (Lin.scale c a).wfBelow noPub n ↔ a.wfBelow noPub n := by
  cases noPub <;> simp [Lin.wfBelow]

@[grind →] theorem Lin.wfBelow_mono {noPub : Bool} {k₁ k₂ : Nat} {l : Lin F}
    (hle : k₁ ≤ k₂) (hl : l.wfBelow noPub k₁) : l.wfBelow noPub k₂ :=
  ⟨hl.1, Lin.auxBelow_mono hle hl.2⟩

theorem Lin.wfBelow.mono {noPub : Bool} {k₁ k₂ : Nat} {l : Lin F}
    (hl : l.wfBelow noPub k₁) (hle : k₁ ≤ k₂) : l.wfBelow noPub k₂ :=
  Lin.wfBelow_mono hle hl

theorem Lin.wfBelow.auxBelow {noPub : Bool} {k : Nat} {l : Lin F}
    (hl : l.wfBelow noPub k) : l.auxBelow k :=
  hl.2

theorem Lin.wfBelow.noPub {k : Nat} {l : Lin F} (hl : l.wfBelow true k) : l.noPub :=
  hl.1

/-- A linear combination mentioning only auxiliary variables `< k` evaluates identically on any
two environments agreeing below `k`. -/
theorem Lin.eval_eq_of_agreeBelow [PrimeField F] {k : Nat} {e₁ e₂ : Env F}
    (hagree : Env.AgreeBelow k e₁ e₂) :
    ∀ {l : Lin F}, l.auxBelow k → l.eval e₁ = l.eval e₂ := by
  intro l hl
  induction l with
  | var v =>
      cases v with
      | pub i => exact hagree.1 i
      | aux i => exact hagree.2 i hl
  | const _ => rfl
  | add a b iha ihb =>
      simp only [Lin.eval, iha hl.1, ihb hl.2]
  | sub a b iha ihb =>
      simp only [Lin.eval, iha hl.1, ihb hl.2]
  | neg a iha =>
      simp only [Lin.eval, iha hl]
  | scale c a iha =>
      simp only [Lin.eval, iha hl]

end EnvAgreement

/-! ## Causal generators and operations -/

section Causality

variable {F H α β γ : Type}

/-- A witness generator is causal at index `k` if its result depends only on public inputs and
auxiliary variables strictly below `k`. -/
def GenCausal (k : Nat) (gen : H → Env F → α) : Prop :=
  ∀ (h : H) (e₁ e₂ : Env F), Env.AgreeBelow k e₁ e₂ → gen h e₁ = gen h e₂

theorem GenCausal.mono {k₁ k₂ : Nat} {gen : H → Env F → α}
    (hle : k₁ ≤ k₂) (hc : GenCausal k₁ gen) : GenCausal k₂ gen :=
  fun h e₁ e₂ hagree => hc h e₁ e₂ (hagree.mono hle)

theorem GenCausal.const (k : Nat) (f : H → α) : GenCausal (F := F) k (fun h _ => f h) :=
  fun _ _ _ _ => rfl

theorem GenCausal.comp {k : Nat} {gen : H → Env F → α} (f : H → α → β)
    (hc : GenCausal k gen) : GenCausal k (fun h env => f h (gen h env)) :=
  fun h e₁ e₂ hagree => by dsimp only; rw [hc h e₁ e₂ hagree]

theorem GenCausal.comp₂ {k : Nat} {g₁ : H → Env F → α} {g₂ : H → Env F → β}
    (f : H → α → β → γ) (h₁ : GenCausal k g₁) (h₂ : GenCausal k g₂) :
    GenCausal k (fun h env => f h (g₁ h env) (g₂ h env)) :=
  fun h e₁ e₂ hagree => by dsimp only; rw [h₁ h e₁ e₂ hagree, h₂ h e₁ e₂ hagree]

theorem GenCausal.of_lin [PrimeField F] {k : Nat} {l : Lin F} (hl : l.auxBelow k) :
    GenCausal (H := H) k (fun _ env => l.eval env) :=
  fun _ _ _ hagree => l.eval_eq_of_agreeBelow hagree hl

theorem GenCausal.of_lin_map [PrimeField F] {k : Nat} {l : Lin F} (f : H → F → α)
    (hl : l.auxBelow k) :
    GenCausal k (fun h env => f h (l.eval env)) :=
  (GenCausal.of_lin hl).comp f

theorem GenCausal.of_lin₂_map [PrimeField F] {k : Nat} {l₁ l₂ : Lin F} (f : H → F → F → α)
    (h₁ : l₁.auxBelow k) (h₂ : l₂.auxBelow k) :
    GenCausal k (fun h env => f h (l₁.eval env) (l₂.eval env)) :=
  GenCausal.comp₂ f (GenCausal.of_lin h₁) (GenCausal.of_lin h₂)

theorem GenCausal.of_lin₃_map [PrimeField F] {k : Nat} {l₁ l₂ l₃ : Lin F}
    (f : H → F → F → F → α) (h₁ : l₁.auxBelow k) (h₂ : l₂.auxBelow k) (h₃ : l₃.auxBelow k) :
    GenCausal k (fun h env => f h (l₁.eval env) (l₂.eval env) (l₃.eval env)) :=
  fun h e₁ e₂ hagree => by
    dsimp only
    rw [l₁.eval_eq_of_agreeBelow hagree h₁, l₂.eval_eq_of_agreeBelow hagree h₂,
      l₃.eval_eq_of_agreeBelow hagree h₃]

/-- Every allocation generator in a list of operations (starting at index `n`) is causal at its
own allocation index. -/
def OpsCausal : Nat → List (Op F H) → Prop
  | _, [] => True
  | n, .alloc gen :: ops => GenCausal n gen ∧ OpsCausal (n + 1) ops
  | n, .allocN k gen :: ops => GenCausal n gen ∧ OpsCausal (n + k) ops
  | n, .enforce .. :: ops => OpsCausal n ops
  | n, .enter _ :: ops => OpsCausal n ops
  | n, .exit :: ops => OpsCausal n ops
  | n, .fail _ :: ops => OpsCausal n ops

@[simp] theorem opsCausal_nil (n : Nat) : OpsCausal n ([] : List (Op F H)) := trivial

@[simp] theorem opsCausal_alloc (n : Nat) (gen : H → Env F → F) (ops : List (Op F H)) :
    OpsCausal n (.alloc gen :: ops) ↔ GenCausal n gen ∧ OpsCausal (n + 1) ops := Iff.rfl

@[simp] theorem opsCausal_allocN (n k : Nat) (gen : H → Env F → Vector F k)
    (ops : List (Op F H)) :
    OpsCausal n (.allocN k gen :: ops) ↔ GenCausal n gen ∧ OpsCausal (n + k) ops := Iff.rfl

@[simp] theorem opsCausal_enforce (n : Nat) (a b c : Lin F) (l : String)
    (ops : List (Op F H)) :
    OpsCausal n (.enforce a b c l :: ops) ↔ OpsCausal n ops := Iff.rfl

@[simp] theorem opsCausal_enter (n : Nat) (s : String) (ops : List (Op F H)) :
    OpsCausal n (.enter s :: ops) ↔ OpsCausal n ops := Iff.rfl

@[simp] theorem opsCausal_exit (n : Nat) (ops : List (Op F H)) :
    OpsCausal n (.exit :: ops) ↔ OpsCausal n ops := Iff.rfl

@[simp] theorem opsCausal_fail (n : Nat) (msg : String) (ops : List (Op F H)) :
    OpsCausal n (.fail msg :: ops) ↔ OpsCausal n ops := Iff.rfl

@[simp] theorem opsCausal_append (n : Nat) (as bs : List (Op F H)) :
    OpsCausal n (as ++ bs) ↔ OpsCausal n as ∧ OpsCausal (n + allocCount as) bs := by
  induction as generalizing n with
  | nil => simp
  | cons a as ih => cases a <;> simp [ih, and_assoc, Nat.add_assoc]

@[simp] theorem opsCausal_pure (n : Nat) (a : α) :
    OpsCausal n ((pure a : Circuit F H α).ops n) := by
  simp [Circuit.ops_pure]

@[simp] theorem opsCausal_pure_eq (n : Nat) (a : α) :
    OpsCausal n ((Pure.pure a : Circuit F H α).ops n) :=
  opsCausal_pure n a

@[simp] theorem opsCausal_bind (n : Nat) (c : Circuit F H α) (f : α → Circuit F H β) :
    OpsCausal n ((c >>= f).ops n) ↔
      OpsCausal n (c.ops n) ∧ OpsCausal (n + c.size n) ((f (c.output n)).ops (n + c.size n)) := by
  simp [Circuit.ops_bind, Circuit.size]

@[simp] theorem opsCausal_bind_eq (n : Nat) (c : Circuit F H α) (f : α → Circuit F H β) :
    OpsCausal n ((Bind.bind c f).ops n) ↔
      OpsCausal n (c.ops n) ∧ OpsCausal (n + c.size n) ((f (c.output n)).ops (n + c.size n)) :=
  opsCausal_bind n c f

@[simp] theorem opsCausal_seqRight (n : Nat) (c : Circuit F H α) (d : Unit → Circuit F H β) :
    OpsCausal n ((SeqRight.seqRight c d).ops n) ↔
      OpsCausal n (c.ops n) ∧ OpsCausal (n + c.size n) ((d ()).ops (n + c.size n)) :=
  opsCausal_bind n c (fun _ => d ())

@[simp] theorem opsCausal_map (n : Nat) (f : α → β) (c : Circuit F H α) :
    OpsCausal n ((f <$> c).ops n) ↔ OpsCausal n (c.ops n) := by
  change OpsCausal n ((c >>= fun a => pure (f a)).ops n) ↔ OpsCausal n (c.ops n)
  simp

@[simp] theorem opsCausal_scope (n : Nat) (s : String) (c : Circuit F H α) :
    OpsCausal n ((scope s c).ops n) ↔ OpsCausal n (c.ops n) := by
  simp [ops_scope]

@[simp] theorem opsCausal_alloc_circuit (n : Nat) (gen : H → Env F → F) :
    OpsCausal n ((alloc gen).ops n) ↔ GenCausal n gen := by
  simp [ops_alloc]

@[simp] theorem opsCausal_allocN_circuit (n k : Nat) (gen : H → Env F → Vector F k) :
    OpsCausal n ((allocN k gen).ops n) ↔ GenCausal n gen := by
  simp [ops_allocN]

@[simp] theorem opsCausal_enforce_circuit (n : Nat) (a b c : Lin F) (l : String) :
    OpsCausal n ((enforce a b c l : Circuit F H Unit).ops n) := by
  simp [ops_enforce]

@[simp] theorem opsCausal_fail_circuit (n : Nat) (msg : String) :
    OpsCausal n ((fail msg : Circuit F H Unit).ops n) := by
  simp [ops_fail]

/-! ### Compositional gadget causality -/

/-- Lift a predicate on individual wires to a wire container (`Shape`). -/
class AllWires (T : Type → Type) where
  all : {α : Type} → (α → Prop) → T α → Prop

instance : AllWires Single where
  all P x := P x

instance {X : Type} : AllWires (Const X) where
  all _ _ := True

instance {S T : Type → Type} [AllWires S] [AllWires T] : AllWires (Both S T) where
  all P xy := AllWires.all P xy.1 ∧ AllWires.all P xy.2

instance {S : Type → Type} [AllWires S] {k : Nat} : AllWires (VecOf S k) where
  all P v := ∀ (i : Nat) (hi : i < k), AllWires.all P v[i]

instance {S : Type → Type} [AllWires S] : AllWires (ListOf S) where
  all P xs := ∀ x ∈ xs, AllWires.all P x

instance {S : Type → Type} [AllWires S] : AllWires (ArrayOf S) where
  all P xs := ∀ (i : Nat) (hi : i < xs.size), AllWires.all P xs[i]

@[simp] theorem allWires_single {α : Type} (P : α → Prop) (x : α) :
    AllWires.all (T := Single) P x ↔ P x := Iff.rfl

@[simp] theorem allWires_const {X α : Type} (P : α → Prop) (x : Const X α) :
    AllWires.all (T := Const X) P x ↔ True := Iff.rfl

@[simp] theorem allWires_both {α : Type} {S T : Type → Type} [AllWires S] [AllWires T]
    (P : α → Prop) (xy : Both S T α) :
    AllWires.all (T := Both S T) P xy ↔ AllWires.all P xy.1 ∧ AllWires.all P xy.2 := Iff.rfl

@[simp] theorem allWires_vecOf {α : Type} {S : Type → Type} [AllWires S] {k : Nat}
    (P : α → Prop) (v : VecOf S k α) :
    AllWires.all (T := VecOf S k) P v ↔ ∀ (i : Nat) (hi : i < k), AllWires.all P v[i] := Iff.rfl

@[simp] theorem allWires_listOf {α : Type} {S : Type → Type} [AllWires S]
    (P : α → Prop) (xs : ListOf S α) :
    AllWires.all (T := ListOf S) P xs ↔ ∀ x ∈ xs, AllWires.all P x := Iff.rfl

@[simp] theorem allWires_arrayOf {α : Type} {S : Type → Type} [AllWires S]
    (P : α → Prop) (xs : ArrayOf S α) :
    AllWires.all (T := ArrayOf S) P xs ↔ ∀ (i : Nat) (hi : i < xs.size), AllWires.all P xs[i] :=
  Iff.rfl

/-- Compositional causality of a gadget: given input wires whose auxiliary indices are `< n`, the
gadget emits causally ordered operations starting at `n` and its output wires have auxiliary
indices `< n + size`. -/
def GadgetCausal {In Out : Type → Type} [AllWires In] [AllWires Out]
    (main : In (Lin F) → Circuit F H (Out (Lin F))) : Prop :=
  ∀ (n : Nat) (x : In (Lin F)),
    AllWires.all (Lin.auxBelow n) x →
    OpsCausal n ((main x).ops n) ∧
      AllWires.all (Lin.auxBelow (n + (main x).size n)) ((main x).output n)

end Causality

/-! ## Bundled verification (`Verified` and `AssertSpec.Verified`) -/

section Verified

variable {F H : Type} {In Out : Type → Type}

/-- A gadget is fully `Verified` for `S` when it both `Implements` `S` (`Sound` and `Complete`) and
is causally ordered (`GadgetCausal`), so executable witness generation succeeds and satisfies the
compiled R1CS. -/
structure Verified [PrimeField F] [Shape In] [Shape Out] [AllWires In] [AllWires Out]
    (main : In (Lin F) → Circuit F H (Out (Lin F))) (S : Spec F H In Out) : Prop where
  implements : Implements main S
  causal : GadgetCausal main

/-- Spec-first dot notation for `Verified` (mirroring `Spec.Implements`, C3). -/
abbrev Spec.Verified [PrimeField F] [Shape In] [Shape Out] [AllWires In] [AllWires Out]
    (S : Spec F H In Out) (main : In (Lin F) → Circuit F H (Out (Lin F))) : Prop :=
  Lurk.Verified main S

theorem Verified.sound [PrimeField F] [Shape In] [Shape Out] [AllWires In] [AllWires Out]
    {main : In (Lin F) → Circuit F H (Out (Lin F))} {S : Spec F H In Out}
    (v : Verified main S) : Sound main S :=
  v.implements.sound

theorem Verified.complete [PrimeField F] [Shape In] [Shape Out] [AllWires In] [AllWires Out]
    {main : In (Lin F) → Circuit F H (Out (Lin F))} {S : Spec F H In Out}
    (v : Verified main S) : Complete main S :=
  v.implements.complete

/-- An assertion gadget is fully `Verified` for `A` when it both implements `A` and is causally
ordered (`GadgetCausal`). -/
structure AssertSpec.Verified [PrimeField F] [Shape In] [AllWires In]
    (A : AssertSpec F H In) (main : In (Lin F) → Circuit F H Unit) : Prop where
  implements : A.Implements main
  causal : GadgetCausal (Out := UnitShape) main

theorem AssertSpec.Verified.sound [PrimeField F] [Shape In] [AllWires In]
    {A : AssertSpec F H In} {main : In (Lin F) → Circuit F H Unit}
    (v : A.Verified main) : A.Sound main :=
  v.implements.sound

theorem AssertSpec.Verified.complete [PrimeField F] [Shape In] [AllWires In]
    {A : AssertSpec F H In} {main : In (Lin F) → Circuit F H Unit}
    (v : A.Verified main) : A.Complete main :=
  v.implements.complete

theorem AssertSpec.Verified.toSpec [PrimeField F] [Shape In] [AllWires In]
    {A : AssertSpec F H In} {main : In (Lin F) → Circuit F H Unit}
    (v : A.Verified main) : A.toSpec.Verified main :=
  ⟨v.implements.toSpec, v.causal⟩

end Verified

/-! ## Witness steps, extraction, and executable witness generation -/

section WitSteps

variable {F H : Type}

/-- The number of auxiliary variables allocated by a single witness step. -/
def WitStep.allocCount : WitStep F H → Nat
  | .one _ => 1
  | .many k _ => k

/-- Total auxiliary variables allocated by a list of witness steps. -/
def witStepsAllocCount : List (WitStep F H) → Nat
  | [] => 0
  | s :: rest => s.allocCount + witStepsAllocCount rest

@[simp] theorem witStepsAllocCount_nil : witStepsAllocCount ([] : List (WitStep F H)) = 0 := rfl

@[simp] theorem witStepsAllocCount_cons (s : WitStep F H) (rest : List (WitStep F H)) :
    witStepsAllocCount (s :: rest) = s.allocCount + witStepsAllocCount rest := rfl

/-- Extract the witness program steps from a list of circuit operations in allocation order. -/
def extractWitness : List (Op F H) → List (WitStep F H)
  | [] => []
  | .alloc gen :: ops => .one gen :: extractWitness ops
  | .allocN k gen :: ops => .many k gen :: extractWitness ops
  | .enforce .. :: ops => extractWitness ops
  | .enter _ :: ops => extractWitness ops
  | .exit :: ops => extractWitness ops
  | .fail _ :: ops => extractWitness ops

@[simp] theorem extractWitness_nil : extractWitness ([] : List (Op F H)) = [] := rfl

@[simp] theorem extractWitness_append (as bs : List (Op F H)) :
    extractWitness (as ++ bs) = extractWitness as ++ extractWitness bs := by
  induction as with
  | nil => rfl
  | cons a as ih => cases a <;> simp [extractWitness, ih]

theorem allocCount_eq_witStepsAllocCount (ops : List (Op F H)) :
    allocCount ops = witStepsAllocCount (extractWitness ops) := by
  induction ops with
  | nil => rfl
  | cons op ops ih => cases op <;> simp [extractWitness, WitStep.allocCount, ih]

/-- Causality predicate on a list of witness steps starting at index `n`. -/
def WitStepsCausal : Nat → List (WitStep F H) → Prop
  | _, [] => True
  | n, .one gen :: rest => GenCausal n gen ∧ WitStepsCausal (n + 1) rest
  | n, .many k gen :: rest => GenCausal n gen ∧ WitStepsCausal (n + k) rest

/-- Honesty predicate on a list of witness steps starting at index `n`. -/
def StepsHonest (h : H) (env : Env F) : Nat → List (WitStep F H) → Prop
  | _, [] => True
  | n, .one gen :: rest => env.aux n = gen h env ∧ StepsHonest h env (n + 1) rest
  | n, .many k gen :: rest =>
      (∀ i (hi : i < k), env.aux (n + i) = (gen h env)[i]) ∧ StepsHonest h env (n + k) rest

theorem opsCausal_iff_witStepsCausal (n : Nat) (ops : List (Op F H)) :
    OpsCausal n ops ↔ WitStepsCausal n (extractWitness ops) := by
  induction ops generalizing n with
  | nil => simp [extractWitness, WitStepsCausal]
  | cons op ops ih =>
      cases op <;> simp [extractWitness, WitStepsCausal, ih]

theorem honest_iff_stepsHonest (h : H) (env : Env F) (n : Nat) (ops : List (Op F H)) :
    Honest h env n ops ↔ StepsHonest h env n (extractWitness ops) := by
  induction ops generalizing n with
  | nil => simp [extractWitness, StepsHonest]
  | cons op ops ih =>
      cases op <;> simp [extractWitness, StepsHonest, ih]

/-- Single step of `Compiled.witgen`. -/
def runWitStep [PrimeField F] (h : H) (pub aux : Array F) : WitStep F H → Array F
  | .one gen => aux.push (gen h (Env.ofArrays pub aux))
  | .many _ gen => aux ++ (gen h (Env.ofArrays pub aux)).toArray

private theorem array_getD_of_lt {α : Type} (a : Array α) (i : Nat) (d : α) (hi : i < a.size) :
    a.getD i d = a[i] := by
  simp [Array.getD, hi]

private theorem getD_push_of_lt [PrimeField F] (a : Array F) (v : F) {i : Nat}
    (hi : i < a.size) :
    (a.push v).getD i 0 = a.getD i 0 := by
  rw [array_getD_of_lt _ _ _ (by simp; omega), array_getD_of_lt _ _ _ hi, Array.getElem_push_lt hi]

private theorem getD_push_self [PrimeField F] (a : Array F) (v : F) :
    (a.push v).getD a.size 0 = v := by
  rw [array_getD_of_lt _ _ _ (by simp), Array.getElem_push_eq]

private theorem getD_append_left [PrimeField F] (a b : Array F) {i : Nat}
    (hi : i < a.size) :
    (a ++ b).getD i 0 = a.getD i 0 := by
  rw [array_getD_of_lt _ _ _ (by simp; omega), array_getD_of_lt _ _ _ hi, Array.getElem_append_left hi]

private theorem getD_append_right [PrimeField F] (a b : Array F) {j : Nat}
    (hj : j < b.size) :
    (a ++ b).getD (a.size + j) 0 = b[j] := by
  rw [array_getD_of_lt _ _ _ (by simp; omega), Array.getElem_append_right (Nat.le_add_right _ _)]
  simp

/-- Running a list of witness steps extends `aux₀` by `witStepsAllocCount steps` elements. -/
theorem foldl_runWitStep_size [PrimeField F] (h : H) (pub : Array F)
    (steps : List (WitStep F H)) (aux₀ : Array F) :
    (steps.foldl (runWitStep h pub) aux₀).size = aux₀.size + witStepsAllocCount steps := by
  induction steps generalizing aux₀ with
  | nil => simp
  | cons step rest ih =>
      cases step with
      | one gen =>
          simp only [List.foldl_cons, runWitStep, witStepsAllocCount_cons, WitStep.allocCount]
          rw [ih]
          simp [Nat.add_assoc]
      | many k gen =>
          simp only [List.foldl_cons, runWitStep, witStepsAllocCount_cons, WitStep.allocCount]
          rw [ih]
          simp [Nat.add_assoc]

/-- Running a list of witness steps never modifies any entry already present in `aux₀`. -/
theorem foldl_runWitStep_prefix [PrimeField F] (h : H) (pub : Array F)
    (steps : List (WitStep F H)) (aux₀ : Array F) :
    ∀ i, i < aux₀.size → (steps.foldl (runWitStep h pub) aux₀).getD i 0 = aux₀.getD i 0 := by
  induction steps generalizing aux₀ with
  | nil =>
      intro i _
      rfl
  | cons step rest ih =>
      intro i hi
      cases step with
      | one gen =>
          simp only [List.foldl_cons, runWitStep]
          have hi' : i < (aux₀.push (gen h (Env.ofArrays pub aux₀))).size := by simp; omega
          rw [ih _ i hi', getD_push_of_lt _ _ hi]
      | many k gen =>
          simp only [List.foldl_cons, runWitStep]
          have hi' : i < (aux₀ ++ (gen h (Env.ofArrays pub aux₀)).toArray).size := by simp; omega
          rw [ih _ i hi', getD_append_left _ _ hi]

/-- Running a list of witness steps yields a final environment agreeing with the starting
environment on all public inputs and all auxiliary variables `< aux₀.size`. -/
theorem foldl_runWitStep_agreeBelow [PrimeField F] (h : H) (pub : Array F)
    (steps : List (WitStep F H)) (aux₀ : Array F) :
    Env.AgreeBelow aux₀.size
      (Env.ofArrays pub aux₀)
      (Env.ofArrays pub (steps.foldl (runWitStep h pub) aux₀)) := by
  refine ⟨fun _ => rfl, fun i hi => ?_⟩
  exact (foldl_runWitStep_prefix h pub steps aux₀ i hi).symm

/-- Core theorem: running causal witness steps starting from `aux₀` produces a final environment
that is honest for every step in `steps`. -/
theorem foldl_runWitStep_stepsHonest [PrimeField F] (h : H) (pub : Array F)
    (steps : List (WitStep F H)) (aux₀ : Array F)
    (hcausal : WitStepsCausal aux₀.size steps) :
    StepsHonest h (Env.ofArrays pub (steps.foldl (runWitStep h pub) aux₀)) aux₀.size steps := by
  induction steps generalizing aux₀ with
  | nil => trivial
  | cons step rest ih =>
      cases step with
      | one gen =>
          obtain ⟨hgen, hrest⟩ := hcausal
          simp only [List.foldl_cons, runWitStep, StepsHonest]
          let v := gen h (Env.ofArrays pub aux₀)
          let aux₁ := aux₀.push v
          have hsz₁ : aux₁.size = aux₀.size + 1 := by simp [aux₁]
          have hrest' : WitStepsCausal aux₁.size rest := hsz₁ ▸ hrest
          have hpref :
              (rest.foldl (runWitStep h pub) aux₁).getD aux₀.size 0 = aux₁.getD aux₀.size 0 :=
            foldl_runWitStep_prefix h pub rest aux₁ aux₀.size (by simp [aux₁])
          have hval : (rest.foldl (runWitStep h pub) aux₁).getD aux₀.size 0 = v := by
            rw [hpref]
            exact getD_push_self aux₀ v
          have hagree :
              Env.AgreeBelow aux₀.size
                (Env.ofArrays pub aux₀)
                (Env.ofArrays pub (rest.foldl (runWitStep h pub) aux₁)) := by
            have h1 : Env.AgreeBelow aux₀.size (Env.ofArrays pub aux₀) (Env.ofArrays pub aux₁) := by
              refine ⟨fun _ => rfl, fun i hi => ?_⟩
              exact (getD_push_of_lt aux₀ v hi).symm
            have h2 :
                Env.AgreeBelow aux₀.size
                  (Env.ofArrays pub aux₁)
                  (Env.ofArrays pub (rest.foldl (runWitStep h pub) aux₁)) :=
              (foldl_runWitStep_agreeBelow h pub rest aux₁).mono (by simp [aux₁])
            exact h1.trans h2
          refine ⟨?_, ?_⟩
          · change (rest.foldl (runWitStep h pub) aux₁).getD aux₀.size 0 =
              gen h (Env.ofArrays pub (rest.foldl (runWitStep h pub) aux₁))
            rw [hval]
            exact hgen h _ _ hagree
          · have hih := ih aux₁ hrest'
            rwa [hsz₁] at hih
      | many k gen =>
          obtain ⟨hgen, hrest⟩ := hcausal
          simp only [List.foldl_cons, runWitStep, StepsHonest]
          let vec := gen h (Env.ofArrays pub aux₀)
          let aux₁ := aux₀ ++ vec.toArray
          have hsz₁ : aux₁.size = aux₀.size + k := by simp [aux₁]
          have hrest' : WitStepsCausal aux₁.size rest := hsz₁ ▸ hrest
          have hagree :
              Env.AgreeBelow aux₀.size
                (Env.ofArrays pub aux₀)
                (Env.ofArrays pub (rest.foldl (runWitStep h pub) aux₁)) := by
            have h1 : Env.AgreeBelow aux₀.size (Env.ofArrays pub aux₀) (Env.ofArrays pub aux₁) := by
              refine ⟨fun _ => rfl, fun i hi => ?_⟩
              exact (getD_append_left aux₀ vec.toArray hi).symm
            have h2 :
                Env.AgreeBelow aux₀.size
                  (Env.ofArrays pub aux₁)
                  (Env.ofArrays pub (rest.foldl (runWitStep h pub) aux₁)) :=
              (foldl_runWitStep_agreeBelow h pub rest aux₁).mono (by simp [aux₁])
            exact h1.trans h2
          refine ⟨?_, ?_⟩
          · intro i hi
            change (rest.foldl (runWitStep h pub) aux₁).getD (aux₀.size + i) 0 =
              (gen h (Env.ofArrays pub (rest.foldl (runWitStep h pub) aux₁)))[i]
            have hlt₁ : aux₀.size + i < aux₁.size := by omega
            have hpref := foldl_runWitStep_prefix h pub rest aux₁ (aux₀.size + i) hlt₁
            rw [hpref]
            have hge := getD_append_right aux₀ vec.toArray (j := i) (by simpa using hi)
            rw [hge]
            have hvec : vec = gen h (Env.ofArrays pub (rest.foldl (runWitStep h pub) aux₁)) :=
              hgen h _ _ hagree
            simp [← hvec]
          · have hih := ih aux₁ hrest'
            rwa [hsz₁] at hih

/-- `Compiled.witgen` expressed as a list fold over `runWitStep`. -/
theorem Compiled.witgen_eq_foldl [PrimeField F] (c : Compiled F H) (h : H) (pub : Array F) :
    c.witgen h pub =
      c.witness.toList.foldl (runWitStep h pub) (Array.emptyWithCapacity c.shape.numAux) := by
  unfold Compiled.witgen
  rw [← Array.foldl_toList]
  rfl

/-- `Compiled.witgen` produces an auxiliary array of size `witStepsAllocCount c.witness.toList`. -/
theorem Compiled.witgen_size [PrimeField F] (c : Compiled F H) (h : H) (pub : Array F) :
    (c.witgen h pub).size = witStepsAllocCount c.witness.toList := by
  rw [Compiled.witgen_eq_foldl, foldl_runWitStep_size]
  simp

/-- If the witness steps of `c` are causally ordered, `c.witgen h pub` produces a `StepsHonest`
assignment for `c.witness.toList`. -/
theorem Compiled.witgen_stepsHonest [PrimeField F] (c : Compiled F H) (h : H) (pub : Array F)
    (hcausal : WitStepsCausal 0 c.witness.toList) :
    StepsHonest h (Env.ofArrays pub (c.witgen h pub)) 0 c.witness.toList := by
  rw [Compiled.witgen_eq_foldl]
  have hsz : (Array.emptyWithCapacity (α := F) c.shape.numAux).size = 0 := by simp
  have hcausal' : WitStepsCausal (Array.emptyWithCapacity (α := F) c.shape.numAux).size
      c.witness.toList := hsz ▸ hcausal
  have hres := foldl_runWitStep_stepsHonest h pub c.witness.toList
    (Array.emptyWithCapacity c.shape.numAux) hcausal'
  rwa [hsz] at hres

/-- Gap 1 bridge: whenever a compiled circuit's witness program matches `extractWitness ops` and
`ops` is causally ordered, `Compiled.witgen` produces an `Honest` assignment for `ops`. -/
theorem Compiled.witgen_honest_of_extract [PrimeField F] (c : Compiled F H)
    (ops : List (Op F H)) (h : H) (pub : Array F)
    (hwit : c.witness.toList = extractWitness ops)
    (hcausal : OpsCausal 0 ops) :
    Honest h (Env.ofArrays pub (c.witgen h pub)) 0 ops := by
  rw [honest_iff_stepsHonest, ← hwit]
  apply Compiled.witgen_stepsHonest
  rw [hwit]
  exact (opsCausal_iff_witStepsCausal 0 ops).mp hcausal

end WitSteps

/-! ## Relocation-safe `.pub`-freedom & aux-only causality (`Reloc.*`, `GenWf`)

Placed in `Lurk.Reloc` so downstream `Lurk.Nova.StepContract` (`Lurk.Nova.OpsNoPub`,
`Lurk.Nova.OpsAuxOnlyCausal`) has zero identifier ambiguity when both `Lurk` and `Lurk.Nova` are
opened simultaneously. -/

namespace Reloc

section RelocPredicates

variable {F H α β γ : Type}

/-- An operation is `.pub`-free when none of its linear combinations reference `.var (.pub _)`. -/
def OpNoPub : Op F H → Prop
  | .enforce a b c _ => a.noPub ∧ b.noPub ∧ c.noPub
  | .alloc _ | .allocN _ _ | .enter _ | .exit | .fail _ => True

@[simp] theorem opNoPub_alloc (gen : H → Env F → F) : OpNoPub (.alloc gen) ↔ True := Iff.rfl
@[simp] theorem opNoPub_allocN (k : Nat) (gen : H → Env F → Vector F k) :
    OpNoPub (.allocN k gen) ↔ True := Iff.rfl
@[simp] theorem opNoPub_enforce (a b c : Lin F) (l : String) :
    OpNoPub (H := H) (.enforce a b c l) ↔ a.noPub ∧ b.noPub ∧ c.noPub := Iff.rfl
@[simp] theorem opNoPub_enter (s : String) : OpNoPub (F := F) (H := H) (.enter s) ↔ True := Iff.rfl
@[simp] theorem opNoPub_exit : OpNoPub (F := F) (H := H) .exit ↔ True := Iff.rfl
@[simp] theorem opNoPub_fail (msg : String) : OpNoPub (F := F) (H := H) (.fail msg) ↔ True :=
  Iff.rfl

/-- Every operation in `ops` is free of `.var (.pub _)` references. -/
def OpsNoPub : List (Op F H) → Prop
  | [] => True
  | op :: ops => OpNoPub op ∧ OpsNoPub ops

@[simp] theorem opsNoPub_nil : OpsNoPub ([] : List (Op F H)) := trivial

@[simp] theorem opsNoPub_cons (op : Op F H) (ops : List (Op F H)) :
    OpsNoPub (op :: ops) ↔ OpNoPub op ∧ OpsNoPub ops := Iff.rfl

@[simp] theorem opsNoPub_append (as bs : List (Op F H)) :
    OpsNoPub (as ++ bs) ↔ OpsNoPub as ∧ OpsNoPub bs := by
  induction as with
  | nil => simp
  | cons a as ih => simp [ih, and_assoc]

@[simp] theorem opsNoPub_pure (n : Nat) (a : α) :
    OpsNoPub ((pure a : Circuit F H α).ops n) := by
  simp [Circuit.ops_pure]

@[simp] theorem opsNoPub_bind (n : Nat) (c : Circuit F H α) (f : α → Circuit F H β) :
    OpsNoPub ((c >>= f).ops n) ↔
      OpsNoPub (c.ops n) ∧ OpsNoPub ((f (c.output n)).ops (n + c.size n)) := by
  simp [Circuit.ops_bind]

@[simp] theorem opsNoPub_scope (n : Nat) (s : String) (c : Circuit F H α) :
    OpsNoPub ((scope s c).ops n) ↔ OpsNoPub (c.ops n) := by
  simp [ops_scope]

@[simp] theorem opsNoPub_alloc_circuit (n : Nat) (gen : H → Env F → F) :
    OpsNoPub ((alloc gen).ops n) := by
  simp [ops_alloc]

@[simp] theorem opsNoPub_allocN_circuit (n k : Nat) (gen : H → Env F → Vector F k) :
    OpsNoPub ((allocN k gen).ops n) := by
  simp [ops_allocN]

@[simp] theorem opsNoPub_enforce_circuit (n : Nat) (a b c : Lin F) (l : String) :
    OpsNoPub ((enforce (H := H) a b c l).ops n) ↔ a.noPub ∧ b.noPub ∧ c.noPub := by
  simp [ops_enforce]

@[simp] theorem opsNoPub_fail_circuit (n : Nat) (msg : String) :
    OpsNoPub ((fail (F := F) (H := H) msg).ops n) := by
  simp [ops_fail]

/-- Two environments agree on all auxiliary variables with index `< k` (with arbitrary `pub`). -/
def AgreeAuxBelow (k : Nat) (e₁ e₂ : Env F) : Prop :=
  ∀ i, i < k → e₁.aux i = e₂.aux i

theorem AgreeAuxBelow.refl (k : Nat) (e : Env F) : AgreeAuxBelow k e e :=
  fun _ _ => rfl

theorem AgreeAuxBelow.symm {k : Nat} {e₁ e₂ : Env F} (h : AgreeAuxBelow k e₁ e₂) :
    AgreeAuxBelow k e₂ e₁ :=
  fun i hi => (h i hi).symm

theorem AgreeAuxBelow.trans {k : Nat} {e₁ e₂ e₃ : Env F}
    (h₁₂ : AgreeAuxBelow k e₁ e₂) (h₂₃ : AgreeAuxBelow k e₂ e₃) :
    AgreeAuxBelow k e₁ e₃ :=
  fun i hi => (h₁₂ i hi).trans (h₂₃ i hi)

theorem AgreeAuxBelow.mono {k₁ k₂ : Nat} {e₁ e₂ : Env F}
    (hle : k₁ ≤ k₂) (h : AgreeAuxBelow k₂ e₁ e₂) : AgreeAuxBelow k₁ e₁ e₂ :=
  fun i hi => h i (Nat.lt_of_lt_of_le hi hle)

theorem AgreeAuxBelow.of_agreeBelow {k : Nat} {e₁ e₂ : Env F} (h : Env.AgreeBelow k e₁ e₂) :
    AgreeAuxBelow k e₁ e₂ := h.2

/-- A `.pub`-free linear combination with auxiliary indices `< k` evaluates identically on any two
environments agreeing on aux indices `< k`, regardless of `env.pub`. -/
theorem lin_eval_eq_of_agreeAuxBelow [PrimeField F] {k : Nat} {e₁ e₂ : Env F}
    (hagree : AgreeAuxBelow k e₁ e₂) :
    ∀ {l : Lin F}, l.noPub → l.auxBelow k → l.eval e₁ = l.eval e₂ := by
  intro l hnp haux
  induction l with
  | var v =>
      cases v with
      | pub _ => exact False.elim hnp
      | aux i => exact hagree i haux
  | const _ => rfl
  | add a b iha ihb =>
      simp only [Lin.eval, iha hnp.1 haux.1, ihb hnp.2 haux.2]
  | sub a b iha ihb =>
      simp only [Lin.eval, iha hnp.1 haux.1, ihb hnp.2 haux.2]
  | neg a iha =>
      simp only [Lin.eval, iha hnp haux]
  | scale c a iha =>
      simp only [Lin.eval, iha hnp haux]

/-- A witness generator is aux-only causal at index `k` if its output depends only on advice `h` and
auxiliary variables strictly below `k` (never on `env.pub`). -/
def GenAuxOnlyCausal (k : Nat) (gen : H → Env F → α) : Prop :=
  ∀ (h : H) (e₁ e₂ : Env F), AgreeAuxBelow k e₁ e₂ → gen h e₁ = gen h e₂

theorem GenAuxOnlyCausal.toGenCausal {k : Nat} {gen : H → Env F → α}
    (h : GenAuxOnlyCausal k gen) : GenCausal k gen :=
  fun adv e₁ e₂ hagree => h adv e₁ e₂ hagree.2

theorem GenAuxOnlyCausal.mono {k₁ k₂ : Nat} {gen : H → Env F → α}
    (hle : k₁ ≤ k₂) (hc : GenAuxOnlyCausal k₁ gen) : GenAuxOnlyCausal k₂ gen :=
  fun h e₁ e₂ hagree => hc h e₁ e₂ (hagree.mono hle)

theorem GenAuxOnlyCausal.const (k : Nat) (f : H → α) :
    GenAuxOnlyCausal (F := F) k (fun h _ => f h) :=
  fun _ _ _ _ => rfl

theorem GenAuxOnlyCausal.comp {k : Nat} {gen : H → Env F → α} (f : H → α → β)
    (hc : GenAuxOnlyCausal k gen) : GenAuxOnlyCausal k (fun h env => f h (gen h env)) :=
  fun h e₁ e₂ hagree => by dsimp only; rw [hc h e₁ e₂ hagree]

theorem GenAuxOnlyCausal.comp₂ {k : Nat} {g₁ : H → Env F → α} {g₂ : H → Env F → β}
    (f : H → α → β → γ) (h₁ : GenAuxOnlyCausal k g₁) (h₂ : GenAuxOnlyCausal k g₂) :
    GenAuxOnlyCausal k (fun h env => f h (g₁ h env) (g₂ h env)) :=
  fun h e₁ e₂ hagree => by dsimp only; rw [h₁ h e₁ e₂ hagree, h₂ h e₁ e₂ hagree]

theorem GenAuxOnlyCausal.of_lin [PrimeField F] {k : Nat} {l : Lin F}
    (hnp : l.noPub) (haux : l.auxBelow k) :
    GenAuxOnlyCausal (H := H) k (fun _ env => l.eval env) :=
  fun _ _ _ hagree => lin_eval_eq_of_agreeAuxBelow hagree hnp haux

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

@[simp] theorem opsAuxOnlyCausal_allocN_circuit (n k : Nat) (gen : H → Env F → Vector F k) :
    OpsAuxOnlyCausal n ((allocN k gen).ops n) ↔ GenAuxOnlyCausal n gen := by
  simp [ops_allocN]

@[simp] theorem opsAuxOnlyCausal_enforce_circuit (n : Nat) (a b c : Lin F) (l : String) :
    OpsAuxOnlyCausal n ((enforce (H := H) a b c l).ops n) := by
  simp [ops_enforce]

@[simp] theorem opsAuxOnlyCausal_fail_circuit (n : Nat) (msg : String) :
    OpsAuxOnlyCausal n ((fail (F := F) (H := H) msg).ops n) := by
  simp [ops_fail]

end RelocPredicates

end Reloc

/-! ## Unified causal generator predicate (`GenWf`) -/

section GenWfSection

variable {F H α β γ : Type}

/-- Unified witness-generator causality predicate parameterized by `noPub`:
- `noPub = false`: `GenCausal n gen` (may read `env.pub` and `env.aux < n`);
- `noPub = true`: `Reloc.GenAuxOnlyCausal n gen` (may read only `env.aux < n`). -/
def GenWf (noPub : Bool) (n : Nat) (gen : H → Env F → α) : Prop :=
  if noPub then Reloc.GenAuxOnlyCausal n gen else GenCausal n gen

@[simp] theorem genWf_false (n : Nat) (gen : H → Env F → α) :
    GenWf false n gen ↔ GenCausal n gen := Iff.rfl

@[simp] theorem genWf_true (n : Nat) (gen : H → Env F → α) :
    GenWf true n gen ↔ Reloc.GenAuxOnlyCausal n gen := Iff.rfl

@[grind →] theorem GenWf.mono {noPub : Bool} {k₁ k₂ : Nat} {gen : H → Env F → α}
    (hle : k₁ ≤ k₂) (hc : GenWf noPub k₁ gen) : GenWf noPub k₂ gen := by
  cases noPub
  · exact GenCausal.mono hle hc
  · exact Reloc.GenAuxOnlyCausal.mono hle hc

theorem GenWf.const (noPub : Bool) (k : Nat) (f : H → α) :
    GenWf (F := F) noPub k (fun h _ => f h) := by
  cases noPub
  · exact GenCausal.const k f
  · exact Reloc.GenAuxOnlyCausal.const k f

theorem GenWf.comp {noPub : Bool} {k : Nat} {gen : H → Env F → α} (f : H → α → β)
    (hc : GenWf noPub k gen) : GenWf noPub k (fun h env => f h (gen h env)) := by
  cases noPub
  · exact GenCausal.comp f hc
  · exact Reloc.GenAuxOnlyCausal.comp f hc

theorem GenWf.comp₂ {noPub : Bool} {k : Nat} {g₁ : H → Env F → α} {g₂ : H → Env F → β}
    (f : H → α → β → γ) (h₁ : GenWf noPub k g₁) (h₂ : GenWf noPub k g₂) :
    GenWf noPub k (fun h env => f h (g₁ h env) (g₂ h env)) := by
  cases noPub
  · exact GenCausal.comp₂ f h₁ h₂
  · exact Reloc.GenAuxOnlyCausal.comp₂ f h₁ h₂

theorem GenWf.of_lin [PrimeField F] {noPub : Bool} {k : Nat} {l : Lin F}
    (hl : l.wfBelow noPub k) :
    GenWf (H := H) noPub k (fun _ env => l.eval env) := by
  cases noPub
  · exact GenCausal.of_lin hl.2
  · exact Reloc.GenAuxOnlyCausal.of_lin hl.1 hl.2

theorem GenWf.of_lin_map [PrimeField F] {noPub : Bool} {k : Nat} {l : Lin F} (f : H → F → α)
    (hl : l.wfBelow noPub k) :
    GenWf noPub k (fun h env => f h (l.eval env)) :=
  (GenWf.of_lin hl).comp f

theorem GenWf.of_lin₂_map [PrimeField F] {noPub : Bool} {k : Nat} {l₁ l₂ : Lin F}
    (f : H → F → F → α) (h₁ : l₁.wfBelow noPub k) (h₂ : l₂.wfBelow noPub k) :
    GenWf noPub k (fun h env => f h (l₁.eval env) (l₂.eval env)) :=
  GenWf.comp₂ f (GenWf.of_lin h₁) (GenWf.of_lin h₂)

theorem GenWf.of_lin₃_map [PrimeField F] {noPub : Bool} {k : Nat} {l₁ l₂ l₃ : Lin F}
    (f : H → F → F → F → α)
    (h₁ : l₁.wfBelow noPub k) (h₂ : l₂.wfBelow noPub k) (h₃ : l₃.wfBelow noPub k) :
    GenWf noPub k (fun h env => f h (l₁.eval env) (l₂.eval env) (l₃.eval env)) := by
  cases noPub
  · exact GenCausal.of_lin₃_map f h₁.2 h₂.2 h₃.2
  · intro h e₁ e₂ hagree
    dsimp only
    rw [Reloc.lin_eval_eq_of_agreeAuxBelow hagree h₁.1 h₁.2,
        Reloc.lin_eval_eq_of_agreeAuxBelow hagree h₂.1 h₂.2,
        Reloc.lin_eval_eq_of_agreeAuxBelow hagree h₃.1 h₃.2]

end GenWfSection

/-! ## Compositional causality proof helpers -/

section CausalHelpers

variable {F H α β : Type}

/-- Thread `OpsCausal` and a size-indexed output invariant across `Bind.bind c f`, abstracting the
intermediate allocation counter `m = n + c.size n` (with `n ≤ m`) and intermediate output `a`. -/
theorem causal_bind {n : Nat} {c : Circuit F H α} {f : α → Circuit F H β}
    {P : Nat → α → Prop} {Q : Nat → β → Prop}
    (hc : OpsCausal n (c.ops n) ∧ P (n + c.size n) (c.output n))
    (hf : ∀ m a, n ≤ m → P m a →
      OpsCausal m ((f a).ops m) ∧ Q (m + (f a).size m) ((f a).output m)) :
    OpsCausal n ((Bind.bind c f).ops n) ∧
      Q (n + (Bind.bind c f).size n) ((Bind.bind c f).output n) := by
  have ⟨h1, h2⟩ := hf (n + c.size n) (c.output n) (Nat.le_add_right n _) hc.2
  refine ⟨?_, ?_⟩
  · rw [opsCausal_bind_eq]
    exact ⟨hc.1, h1⟩
  · have hsz : (Bind.bind c f).size n = c.size n + (f (c.output n)).size (n + c.size n) :=
      Circuit.size_bind n c f
    have hout : (Bind.bind c f).output n = (f (c.output n)).output (n + c.size n) :=
      Circuit.output_bind n c f
    rw [hsz, hout, ← Nat.add_assoc]
    exact h2

/-- First-order bind step when the intermediate result is a single wire `Lin F`. -/
theorem causal_bind_lin {n : Nat} {c : Circuit F H (Lin F)} {f : Lin F → Circuit F H β}
    {Q : Nat → β → Prop}
    (hc : OpsCausal n (c.ops n) ∧ (c.output n).auxBelow (n + c.size n))
    (hf : ∀ m (w : Lin F), n ≤ m → w.auxBelow m →
      OpsCausal m ((f w).ops m) ∧ Q (m + (f w).size m) ((f w).output m)) :
    OpsCausal n ((Bind.bind c f).ops n) ∧
      Q (n + (Bind.bind c f).size n) ((Bind.bind c f).output n) :=
  causal_bind (P := fun m w => w.auxBelow m) hc hf

/-- First-order bind step when the intermediate result is a wire vector `Vector (Lin F) k`. -/
theorem causal_bind_vec {k n : Nat} {c : Circuit F H (Vector (Lin F) k)}
    {f : Vector (Lin F) k → Circuit F H β} {Q : Nat → β → Prop}
    (hc : OpsCausal n (c.ops n) ∧ ∀ (i : Nat) (hi : i < k), (c.output n)[i].auxBelow (n + c.size n))
    (hf : ∀ m (v : Vector (Lin F) k), n ≤ m → (∀ (i : Nat) (hi : i < k), v[i].auxBelow m) →
      OpsCausal m ((f v).ops m) ∧ Q (m + (f v).size m) ((f v).output m)) :
    OpsCausal n ((Bind.bind c f).ops n) ∧
      Q (n + (Bind.bind c f).size n) ((Bind.bind c f).output n) :=
  causal_bind (P := fun m v => ∀ (i : Nat) (hi : i < k), v[i].auxBelow m) hc hf

/-- First-order step across an unbound `do`-block statement `c; d` (`Bind.bind c fun _ => d`). -/
theorem causal_seq {n : Nat} {c : Circuit F H Unit} {d : Circuit F H β}
    {Q : Nat → β → Prop}
    (hc : OpsCausal n (c.ops n))
    (hd : ∀ m, n ≤ m → OpsCausal m (d.ops m) ∧ Q (m + d.size m) (d.output m)) :
    OpsCausal n ((Bind.bind c fun _ => d).ops n) ∧
      Q (n + (Bind.bind c fun _ => d).size n) ((Bind.bind c fun _ => d).output n) :=
  causal_bind (P := fun _ _ => True) ⟨hc, trivial⟩ (fun m _ hnm _ => hd m hnm)

/-- `v.getD i 0` has `auxBelow m` whenever every entry of `v` has `auxBelow m`. -/
theorem vec_getD_auxBelow [Zero F] {k m : Nat} {v : Vector (Lin F) k}
    (hv : ∀ (i : Nat) (hi : i < k), v[i].auxBelow m) (i : Nat) :
    (v.getD i 0).auxBelow m := by
  by_cases hi : i < k
  · simpa [Vector.getD, hi] using hv i hi
  · simp [Vector.getD, hi]

@[simp] theorem opsCausal_bind_guard {n : Nat} {cond : Bool} {msg : String}
    {c : Circuit F H α} :
    OpsCausal n ((Bind.bind (guard cond msg) fun _ => c).ops n) ↔ OpsCausal n (c.ops n) := by
  cases cond <;> simp

@[simp] theorem output_bind_guard {n : Nat} {cond : Bool} {msg : String}
    {c : Circuit F H α} :
    (Bind.bind (guard cond msg) fun _ => c).output n = c.output n := by
  cases cond <;> simp

@[simp] theorem size_bind_guard {n : Nat} {cond : Bool} {msg : String}
    {c : Circuit F H α} :
    (Bind.bind (guard cond msg) fun _ => c).size n = c.size n := by
  cases cond <;> simp

end CausalHelpers

end Lurk
