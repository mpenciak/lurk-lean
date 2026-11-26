module

public import Std.WP
public import LurkProofs.Witness
public import LurkProofs.Shape
public import Lurk.Gadgets.Basic
public import Lurk.Nova.AugmentedGadgets
public meta import Lean.Meta.Sym.Simp.RegisterCommand

/-!
# Single-Pass 4-Mode `Std.WP.WPMonad` for `Circuit F H` (§3.1–3.4, D85)

Replaces multi-pass `Sound` / `Complete` / `GadgetCausal` / `RelocMode` circuit traversals with a
single `Std.WP.WPMonad (Circuit F H)` interpretation over a 4-mode assertion lattice
`CMode F H → Nat → Prop`:

- `.sound env`: arbitrary prover assignment (`ConstraintsHold env ops → post`)
- `.complete h env`: honest prover with advice (`Honest h env n ops → ConstraintsHold env ops ∧ post`)
- `.causal false`: standard gadget causality (`OpsCausal n ops ∧ post`)
- `.causal true`: relocation-safe causality (`Reloc.OpsNoPub ops ∧ Reloc.OpsAuxOnlyCausal n ops ∧ post`)

## Mandatory `Std.WP` + `vcgen` Rules (§3.3)

1. Enable `set_option experimental.vcgen true` in files calling `vcgen`.
2. `open scoped Std.WP` and always qualify `Std.WP.Triple` and `Std.WP.EStackEnd` inside
   `namespace Lurk` (avoiding collision with `Lurk.Triple`).
3. Keep `CMode` as a top-level `inductive`.
4. Never pass `Std.WP.WP.wp` to unrestricted `simp` (`WP.trans_apply_eq` loops against raw `WP.wp`
   unfolding); use `dsimp only [Std.WP.WP.wp, cwp]` or targeted `rw`.
5. Keep `∧` and `∀ out m, n ≤ m → ...` at the outer lattice head of `@[spec]` preconditions
   (outside `match mode with`) so `vcgen`'s `SymM` splitters step through arbitrarily deep
   `do`-blocks in $O(N)$ without wire-offset arithmetic.
-/

set_option experimental.vcgen true

@[expose] public section

namespace Lurk

open scoped Std.WP
open Lean.Order

/-! ## 4-Mode Circuit Semantics (`CMode`, `cwp`, `WP`, `WPMonad`) -/

/-- Unified 4-mode verification mode for `Circuit F H`. Top-level `inductive` per §3.3 Rule 3. -/
inductive CMode (F H : Type) where
  | sound    (env : Env F)
  | complete (h : H) (env : Env F)
  | causal   (noPub : Bool)

section WPInstance

variable {F H α β : Type}

/-- 4-mode weakest-precondition semantics for `Circuit F H α`. -/
def cwp [PrimeField F] (c : Circuit F H α)
    (post : α → CMode F H → Nat → Prop) : CMode F H → Nat → Prop
  | .sound env, n =>
      ConstraintsHold env (c.ops n) →
        post (c.output n) (.sound env) (n + c.size n)
  | .complete h env, n =>
      Honest h env n (c.ops n) →
        ConstraintsHold env (c.ops n) ∧
          post (c.output n) (.complete h env) (n + c.size n)
  | .causal false, n =>
      OpsCausal n (c.ops n) ∧
        post (c.output n) (.causal false) (n + c.size n)
  | .causal true, n =>
      Reloc.OpsNoPub (c.ops n) ∧ Reloc.OpsAuxOnlyCausal n (c.ops n) ∧
        post (c.output n) (.causal true) (n + c.size n)

theorem cwp_monotone [PrimeField F] (c : Circuit F H α) :
    ∀ {post₁ post₂ : α → CMode F H → Nat → Prop},
      (∀ a mode n, post₁ a mode n → post₂ a mode n) →
      ∀ mode n, cwp c post₁ mode n → cwp c post₂ mode n := by
  intro post₁ post₂ hle mode n hcwp
  cases mode with
  | sound env =>
      intro hc
      exact hle _ _ _ (hcwp hc)
  | complete h env =>
      intro hh
      obtain ⟨hc, hp⟩ := hcwp hh
      exact ⟨hc, hle _ _ _ hp⟩
  | causal b =>
      cases b with
      | false =>
          obtain ⟨hc, hp⟩ := hcwp
          exact ⟨hc, hle _ _ _ hp⟩
      | true =>
          obtain ⟨hnp, hc, hp⟩ := hcwp
          exact ⟨hnp, hc, hle _ _ _ hp⟩

theorem cwp_pure_eq [PrimeField F] (a : α) (post : α → CMode F H → Nat → Prop) :
    cwp (pure a : Circuit F H α) post = post a := by
  funext mode n
  cases mode with
  | sound env => simp [cwp, Circuit.ops_pure, Circuit.output_pure, Circuit.size_pure]
  | complete h env => simp [cwp, Circuit.ops_pure, Circuit.output_pure, Circuit.size_pure]
  | causal b =>
      cases b <;> simp [cwp, Circuit.ops_pure, Circuit.output_pure, Circuit.size_pure]

theorem cwp_bind_le [PrimeField F] (c : Circuit F H α) (f : α → Circuit F H β)
    (post : β → CMode F H → Nat → Prop) :
    ∀ mode n, cwp c (fun a => cwp (f a) post) mode n → cwp (c >>= f) post mode n := by
  intro mode n hwp
  cases mode with
  | sound env =>
      intro hc
      simp only [Circuit.ops_bind, constraintsHold_append] at hc
      have hf := hwp hc.1 hc.2
      simpa only [Circuit.output_bind, Circuit.size_bind, Nat.add_assoc] using hf
  | complete h env =>
      intro hh
      simp only [Circuit.ops_bind, honest_append, Circuit.allocCount_ops] at hh
      obtain ⟨hc1, hwp2⟩ := hwp hh.1
      obtain ⟨hc2, hp⟩ := hwp2 hh.2
      simp only [Circuit.ops_bind, constraintsHold_append, Circuit.output_bind, Circuit.size_bind,
        ← Nat.add_assoc]
      exact ⟨⟨hc1, hc2⟩, hp⟩
  | causal b =>
      cases b with
      | false =>
          dsimp only [cwp] at hwp ⊢
          obtain ⟨hc1, hc2, hp⟩ := hwp
          simp only [opsCausal_bind, Circuit.output_bind, Circuit.size_bind, ← Nat.add_assoc]
          exact ⟨⟨hc1, hc2⟩, hp⟩
      | true =>
          dsimp only [cwp] at hwp ⊢
          obtain ⟨hnp1, hc1, hnp2, hc2, hp⟩ := hwp
          simp only [Reloc.opsNoPub_bind, Reloc.opsAuxOnlyCausal_bind,
            Circuit.output_bind, Circuit.size_bind, ← Nat.add_assoc]
          exact ⟨⟨hnp1, hnp2⟩, ⟨hc1, hc2⟩, hp⟩

/-- `Std.WP.WP` instance for `Circuit F H α` over `CMode F H → Nat → Prop`. -/
instance instWPCircuit [PrimeField F] :
    Std.WP.WP (Circuit F H α) α (CMode F H → Nat → Prop) Std.WP.EStackEnd where
  trans c := { apply := fun post _ => cwp c post }
  trans_monotone c := fun _ _ _ _ _ hpost mode n h =>
    cwp_monotone c (fun a m k hp => hpost a m k hp) mode n h

/-- `Std.WP.WPMonad` instance for `Circuit F H` over `CMode F H → Nat → Prop`. -/
instance instWPMonadCircuit [PrimeField F] :
    Std.WP.WPMonad (Circuit F H) (CMode F H → Nat → Prop) Std.WP.EStackEnd where
  toWP _ := instWPCircuit
  pure_le_wp_pure a post _ mode n hp := by
    change cwp (pure a : Circuit F H _) post mode n
    rw [cwp_pure_eq]
    exact hp
  bind_le_wp_bind c f post _ mode n hwp :=
    cwp_bind_le c f post mode n hwp

/-- Targeted unfolding lemma for `Std.WP.wp` on `Circuit F H α` (never add to global `@[simp]`,
per §3.3 Rule 4). -/
theorem wp_circuit_eq [PrimeField F] (c : Circuit F H α)
    (post : α → CMode F H → Nat → Prop) (eposts : Std.WP.EStackEnd) :
    Std.WP.wp c post eposts = cwp c post := rfl

end WPInstance

/-! ## `RelocVerified` & `AssertSpec.RelocVerified` Bundles and `cwp_to_relocVerified` (§3.2) -/

section RelocVerifiedSection

variable {F H : Type} {In Out : Type → Type}

/-- A gadget is `RelocVerified` for `S` when it is `Verified` (`Sound`, `Complete`,
`GadgetCausal`) AND relocation-safe (`.pub`-free ops, aux-only causal witness generators, and
`.pub`-free aux-bounded outputs whenever inputs satisfy `Lin.wfBelow true n`). -/
structure RelocVerified [PrimeField F] [Shape In] [Shape Out] [AllWires In] [AllWires Out]
    (main : In (Lin F) → Circuit F H (Out (Lin F))) (S : Spec F H In Out) : Prop where
  verified : Verified main S
  noPub_ops : ∀ (n : Nat) (x : In (Lin F)),
    AllWires.all (Lin.wfBelow true n) x → Reloc.OpsNoPub ((main x).ops n)
  auxOnlyCausal : ∀ (n : Nat) (x : In (Lin F)),
    AllWires.all (Lin.wfBelow true n) x → Reloc.OpsAuxOnlyCausal n ((main x).ops n)
  out_wfBelow : ∀ (n : Nat) (x : In (Lin F)),
    AllWires.all (Lin.wfBelow true n) x →
    AllWires.all (Lin.wfBelow true (n + (main x).size n)) ((main x).output n)

/-- Spec-first dot notation for `RelocVerified`. -/
abbrev Spec.RelocVerified [PrimeField F] [Shape In] [Shape Out] [AllWires In] [AllWires Out]
    (S : Spec F H In Out) (main : In (Lin F) → Circuit F H (Out (Lin F))) : Prop :=
  Lurk.RelocVerified main S

theorem RelocVerified.implements [PrimeField F] [Shape In] [Shape Out] [AllWires In] [AllWires Out]
    {main : In (Lin F) → Circuit F H (Out (Lin F))} {S : Spec F H In Out}
    (hv : RelocVerified main S) : Implements main S :=
  hv.verified.implements

theorem RelocVerified.sound [PrimeField F] [Shape In] [Shape Out] [AllWires In] [AllWires Out]
    {main : In (Lin F) → Circuit F H (Out (Lin F))} {S : Spec F H In Out}
    (hv : RelocVerified main S) : Sound main S :=
  hv.verified.sound

theorem RelocVerified.complete [PrimeField F] [Shape In] [Shape Out] [AllWires In] [AllWires Out]
    {main : In (Lin F) → Circuit F H (Out (Lin F))} {S : Spec F H In Out}
    (hv : RelocVerified main S) : Complete main S :=
  hv.verified.complete

theorem RelocVerified.causal [PrimeField F] [Shape In] [Shape Out] [AllWires In] [AllWires Out]
    {main : In (Lin F) → Circuit F H (Out (Lin F))} {S : Spec F H In Out}
    (hv : RelocVerified main S) : GadgetCausal main :=
  hv.verified.causal

/-- An assertion gadget is `RelocVerified` for `A` when it is `A.Verified` (`Sound`, `Complete`,
`GadgetCausal`) AND relocation-safe (`Reloc.OpsNoPub` and `Reloc.OpsAuxOnlyCausal`). -/
structure AssertSpec.RelocVerified [PrimeField F] [Shape In] [AllWires In]
    (A : AssertSpec F H In) (main : In (Lin F) → Circuit F H Unit) : Prop where
  verified : A.Verified main
  noPub_ops : ∀ (n : Nat) (x : In (Lin F)),
    AllWires.all (Lin.wfBelow true n) x → Reloc.OpsNoPub ((main x).ops n)
  auxOnlyCausal : ∀ (n : Nat) (x : In (Lin F)),
    AllWires.all (Lin.wfBelow true n) x → Reloc.OpsAuxOnlyCausal n ((main x).ops n)

theorem AssertSpec.RelocVerified.implements [PrimeField F] [Shape In] [AllWires In]
    {A : AssertSpec F H In} {main : In (Lin F) → Circuit F H Unit}
    (hv : A.RelocVerified main) : A.Implements main :=
  hv.verified.implements

theorem AssertSpec.RelocVerified.sound [PrimeField F] [Shape In] [AllWires In]
    {A : AssertSpec F H In} {main : In (Lin F) → Circuit F H Unit}
    (hv : A.RelocVerified main) : A.Sound main :=
  hv.verified.sound

theorem AssertSpec.RelocVerified.complete [PrimeField F] [Shape In] [AllWires In]
    {A : AssertSpec F H In} {main : In (Lin F) → Circuit F H Unit}
    (hv : A.RelocVerified main) : A.Complete main :=
  hv.verified.complete

theorem AssertSpec.RelocVerified.causal [PrimeField F] [Shape In] [AllWires In]
    {A : AssertSpec F H In} {main : In (Lin F) → Circuit F H Unit}
    (hv : A.RelocVerified main) : GadgetCausal (Out := UnitShape) main :=
  hv.verified.causal

theorem AssertSpec.RelocVerified.toSpec [PrimeField F] [Shape In] [AllWires In]
    {A : AssertSpec F H In} {main : In (Lin F) → Circuit F H Unit}
    (hv : A.RelocVerified main) : A.toSpec.RelocVerified main where
  verified := hv.verified.toSpec
  noPub_ops := hv.noPub_ops
  auxOnlyCausal := hv.auxOnlyCausal
  out_wfBelow _ _ _ := trivial

/-- Single-pass 4-mode bridge: proving one `Std.WP.Triple` over `CMode` immediately establishes
`S.RelocVerified main` (`Sound`, `Complete`, `GadgetCausal`, `Reloc.OpsNoPub`,
`Reloc.OpsAuxOnlyCausal`, and relocation output bounds). -/
theorem cwp_to_relocVerified [PrimeField F] [Shape In] [Shape Out] [AllWires In] [AllWires Out]
    [LawfulShape In] [LawfulShape Out]
    {S : Spec F H In Out} {main : In (Lin F) → Circuit F H (Out (Lin F))}
    (h : ∀ (x : In (Lin F)),
      Std.WP.Triple (main x)
        (fun mode n =>
          match mode with
          | .sound env => S.pre (evalShape env x)
          | .complete h env => S.pre (evalShape env x) ∧ S.advice h (evalShape env x)
          | .causal b => AllWires.all (Lin.wfBelow b n) x)
        (fun out mode m =>
          match mode with
          | .sound env | .complete _ env => S.post (evalShape env x) (evalShape env out)
          | .causal b => AllWires.all (Lin.wfBelow b m) out)
        Std.WP.EStackEnd.mk) :
    S.RelocVerified main := by
  refine ⟨⟨⟨?_, ?_⟩, ?_⟩, ?_, ?_, ?_⟩
  · intro n env x hpre hc
    have hwp := (h x).le_wp (.sound env) n hpre
    rw [wp_circuit_eq] at hwp
    exact hwp hc
  · intro n adv env x hpre hadv hh
    have hwp := (h x).le_wp (.complete adv env) n ⟨hpre, hadv⟩
    rw [wp_circuit_eq] at hwp
    exact (hwp hh).1
  · intro n x hx
    have hwp := (h x).le_wp (.causal false) n (LawfulShape.all_wfBelow_false_iff.mpr hx)
    rw [wp_circuit_eq] at hwp
    exact ⟨hwp.1, LawfulShape.all_wfBelow_false_iff.mp hwp.2⟩
  · intro n x hx
    have hwp := (h x).le_wp (.causal true) n hx
    rw [wp_circuit_eq] at hwp
    exact hwp.1
  · intro n x hx
    have hwp := (h x).le_wp (.causal true) n hx
    rw [wp_circuit_eq] at hwp
    exact hwp.2.1
  · intro n x hx
    have hwp := (h x).le_wp (.causal true) n hx
    rw [wp_circuit_eq] at hwp
    exact hwp.2.2

/-- Single-pass 4-mode bridge for assertion gadgets (`AssertSpec.RelocVerified`). -/
theorem cwp_to_assert_relocVerified [PrimeField F] [Shape In] [AllWires In] [LawfulShape In]
    {A : AssertSpec F H In} {main : In (Lin F) → Circuit F H Unit}
    (h : ∀ (x : In (Lin F)),
      Std.WP.Triple (main x)
        (fun mode n =>
          match mode with
          | .sound env => A.pre (evalShape env x)
          | .complete h env =>
              A.pre (evalShape env x) ∧ A.prop (evalShape env x) ∧ A.advice h (evalShape env x)
          | .causal b => AllWires.all (Lin.wfBelow b n) x)
        (fun _ mode _ =>
          match mode with
          | .sound env | .complete _ env => A.prop (evalShape env x)
          | .causal _ => True)
        Std.WP.EStackEnd.mk) :
    A.RelocVerified main := by
  refine ⟨⟨⟨?_, ?_⟩, ?_⟩, ?_, ?_⟩
  · intro n env x hpre hc
    have hwp := (h x).le_wp (.sound env) n hpre
    rw [wp_circuit_eq] at hwp
    exact hwp hc
  · intro n adv env x hpre hprop hadv hh
    have hwp := (h x).le_wp (.complete adv env) n ⟨hpre, hprop, hadv⟩
    rw [wp_circuit_eq] at hwp
    exact (hwp hh).1
  · intro n x hx
    have hwp := (h x).le_wp (.causal false) n (LawfulShape.all_wfBelow_false_iff.mpr hx)
    rw [wp_circuit_eq] at hwp
    exact ⟨hwp.1, trivial⟩
  · intro n x hx
    have hwp := (h x).le_wp (.causal true) n hx
    rw [wp_circuit_eq] at hwp
    exact hwp.1
  · intro n x hx
    have hwp := (h x).le_wp (.causal true) n hx
    rw [wp_circuit_eq] at hwp
    exact hwp.2.1

/-- Single-pass 3-mode bridge for non-relocatable circuits (e.g. circuits referencing `pubInput`)
establishing `S.Verified main` (`Sound`, `Complete`, `GadgetCausal`) without requiring `.causal true`. -/
theorem cwp_to_verified [PrimeField F] [Shape In] [Shape Out] [AllWires In] [AllWires Out]
    [LawfulShape In] [LawfulShape Out]
    {S : Spec F H In Out} {main : In (Lin F) → Circuit F H (Out (Lin F))}
    (h : ∀ (x : In (Lin F)),
      Std.WP.Triple (main x)
        (fun mode n =>
          match mode with
          | .sound env => S.pre (evalShape env x)
          | .complete h env => S.pre (evalShape env x) ∧ S.advice h (evalShape env x)
          | .causal b => b = false ∧ AllWires.all (Lin.auxBelow n) x)
        (fun out mode m =>
          match mode with
          | .sound env | .complete _ env => S.post (evalShape env x) (evalShape env out)
          | .causal b => b = false ∧ AllWires.all (Lin.auxBelow m) out)
        Std.WP.EStackEnd.mk) :
    S.Verified main := by
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · intro n env x hpre hc
    have hwp := (h x).le_wp (.sound env) n hpre
    rw [wp_circuit_eq] at hwp
    exact hwp hc
  · intro n adv env x hpre hadv hh
    have hwp := (h x).le_wp (.complete adv env) n ⟨hpre, hadv⟩
    rw [wp_circuit_eq] at hwp
    exact (hwp hh).1
  · intro n x hx
    have hwp := (h x).le_wp (.causal false) n ⟨rfl, hx⟩
    rw [wp_circuit_eq] at hwp
    exact ⟨hwp.1, hwp.2.2⟩

end RelocVerifiedSection

/-! ## Child Gadget Lifters (`RelocVerified.spec`, `Verified.spec`, `AssertSpec.*.spec`) -/

section ChildLifters

variable {F H : Type} {In Out : Type → Type}

/-- Lift any `S.RelocVerified g` child gadget into a single-pass `Std.WP.Triple` for `vcgen`
(outer `∧` and `∀ out m, n ≤ m → ...` strictly outside `match mode with`, per §3.3 Rule 5). -/
@[spec] theorem RelocVerified.spec [PrimeField F] [Shape In] [Shape Out] [AllWires In] [AllWires Out]
    [LawfulShape In] [LawfulShape Out]
    {S : Spec F H In Out} {g : In (Lin F) → Circuit F H (Out (Lin F))}
    (hv : S.RelocVerified g) (x : In (Lin F))
    (post : Out (Lin F) → CMode F H → Nat → Prop) (eposts : Std.WP.EStackEnd) :
    Std.WP.Triple (g x)
      (fun mode n =>
        (match mode with
          | .sound env => S.pre (evalShape env x)
          | .complete h env => S.pre (evalShape env x) ∧ S.advice h (evalShape env x)
          | .causal b => AllWires.all (Lin.wfBelow b n) x) ∧
        ∀ out m, n ≤ m →
          (match mode with
            | .sound env | .complete _ env => S.post (evalShape env x) (evalShape env out)
            | .causal b => AllWires.all (Lin.wfBelow b m) out) →
          post out mode m)
      post eposts := by
  constructor
  intro mode n ⟨hpre, hcont⟩
  dsimp only [Std.WP.WP.wp, cwp]
  cases mode with
  | sound env =>
      intro hc
      exact hcont ((g x).output n) (n + (g x).size n) (Nat.le_add_right n _)
        (hv.sound n env x hpre hc)
  | complete h env =>
      intro hh
      have hc := hv.complete n h env x hpre.1 hpre.2 hh
      have hpost := hv.sound n env x hpre.1 hc
      exact ⟨hc, hcont ((g x).output n) (n + (g x).size n) (Nat.le_add_right n _) hpost⟩
  | causal b =>
      cases b with
      | false =>
          have ⟨hc, hout⟩ := hv.causal n x (LawfulShape.all_wfBelow_false_iff.mp hpre)
          exact ⟨hc, hcont ((g x).output n) (n + (g x).size n) (Nat.le_add_right n _)
            (LawfulShape.all_wfBelow_false_iff.mpr hout)⟩
      | true =>
          exact ⟨hv.noPub_ops n x hpre, hv.auxOnlyCausal n x hpre,
            hcont ((g x).output n) (n + (g x).size n) (Nat.le_add_right n _)
              (hv.out_wfBelow n x hpre)⟩

/-- Lift any `A.RelocVerified g` child assertion gadget into a single-pass `Std.WP.Triple`. -/
@[spec] theorem AssertSpec.RelocVerified.spec [PrimeField F] [Shape In] [AllWires In]
    [LawfulShape In]
    {A : AssertSpec F H In} {g : In (Lin F) → Circuit F H Unit}
    (hv : A.RelocVerified g) (x : In (Lin F))
    (post : Unit → CMode F H → Nat → Prop) (eposts : Std.WP.EStackEnd) :
    Std.WP.Triple (g x)
      (fun mode n =>
        (match mode with
          | .sound env => A.pre (evalShape env x)
          | .complete h env =>
              A.pre (evalShape env x) ∧ A.prop (evalShape env x) ∧ A.advice h (evalShape env x)
          | .causal b => AllWires.all (Lin.wfBelow b n) x) ∧
        ∀ m, n ≤ m →
          (match mode with
            | .sound env | .complete _ env => A.prop (evalShape env x)
            | .causal _ => True) →
          post () mode m)
      post eposts := by
  constructor
  intro mode n ⟨hpre, hcont⟩
  dsimp only [Std.WP.WP.wp, cwp]
  cases mode with
  | sound env =>
      intro hc
      exact hcont (n + (g x).size n) (Nat.le_add_right n _) (hv.sound n env x hpre hc)
  | complete h env =>
      intro hh
      have hc := hv.complete n h env x hpre.1 hpre.2.1 hpre.2.2 hh
      exact ⟨hc, hcont (n + (g x).size n) (Nat.le_add_right n _) hpre.2.1⟩
  | causal b =>
      cases b with
      | false =>
          have ⟨hc, _⟩ := hv.causal n x (LawfulShape.all_wfBelow_false_iff.mp hpre)
          exact ⟨hc, hcont (n + (g x).size n) (Nat.le_add_right n _) trivial⟩
      | true =>
          exact ⟨hv.noPub_ops n x hpre, hv.auxOnlyCausal n x hpre,
            hcont (n + (g x).size n) (Nat.le_add_right n _) trivial⟩

/-- Lift a non-relocatable `S.Verified g` child gadget into `Std.WP.Triple` (usable in `.sound`,
`.complete`, and `.causal false` modes). -/
theorem Verified.spec [PrimeField F] [Shape In] [Shape Out] [AllWires In] [AllWires Out]
    [LawfulShape In] [LawfulShape Out]
    {S : Spec F H In Out} {g : In (Lin F) → Circuit F H (Out (Lin F))}
    (hv : S.Verified g) (x : In (Lin F))
    (post : Out (Lin F) → CMode F H → Nat → Prop) (eposts : Std.WP.EStackEnd) :
    Std.WP.Triple (g x)
      (fun mode n =>
        (match mode with
          | .sound env => S.pre (evalShape env x)
          | .complete h env => S.pre (evalShape env x) ∧ S.advice h (evalShape env x)
          | .causal b => b = false ∧ AllWires.all (Lin.auxBelow n) x) ∧
        ∀ out m, n ≤ m →
          (match mode with
            | .sound env | .complete _ env => S.post (evalShape env x) (evalShape env out)
            | .causal b => b = false ∧ AllWires.all (Lin.auxBelow m) out) →
          post out mode m)
      post eposts := by
  constructor
  intro mode n ⟨hpre, hcont⟩
  dsimp only [Std.WP.WP.wp, cwp]
  cases mode with
  | sound env =>
      intro hc
      exact hcont ((g x).output n) (n + (g x).size n) (Nat.le_add_right n _)
        (hv.sound n env x hpre hc)
  | complete h env =>
      intro hh
      have hc := hv.complete n h env x hpre.1 hpre.2 hh
      have hpost := hv.sound n env x hpre.1 hc
      exact ⟨hc, hcont ((g x).output n) (n + (g x).size n) (Nat.le_add_right n _) hpost⟩
  | causal b =>
      obtain ⟨rfl, hx⟩ := hpre
      have ⟨hc, hout⟩ := hv.causal n x hx
      exact ⟨hc, hcont ((g x).output n) (n + (g x).size n) (Nat.le_add_right n _) ⟨rfl, hout⟩⟩

/-- Lift a non-relocatable `A.Verified g` child assertion gadget into `Std.WP.Triple`. -/
theorem AssertSpec.Verified.spec [PrimeField F] [Shape In] [AllWires In]
    {A : AssertSpec F H In} {g : In (Lin F) → Circuit F H Unit}
    (hv : A.Verified g) (x : In (Lin F))
    (post : Unit → CMode F H → Nat → Prop) (eposts : Std.WP.EStackEnd) :
    Std.WP.Triple (g x)
      (fun mode n =>
        (match mode with
          | .sound env => A.pre (evalShape env x)
          | .complete h env =>
              A.pre (evalShape env x) ∧ A.prop (evalShape env x) ∧ A.advice h (evalShape env x)
          | .causal b => b = false ∧ AllWires.all (Lin.auxBelow n) x) ∧
        ∀ m, n ≤ m →
          (match mode with
            | .sound env | .complete _ env => A.prop (evalShape env x)
            | .causal _ => True) →
          post () mode m)
      post eposts := by
  constructor
  intro mode n ⟨hpre, hcont⟩
  dsimp only [Std.WP.WP.wp, cwp]
  cases mode with
  | sound env =>
      intro hc
      exact hcont (n + (g x).size n) (Nat.le_add_right n _) (hv.sound n env x hpre hc)
  | complete h env =>
      intro hh
      have hc := hv.complete n h env x hpre.1 hpre.2.1 hpre.2.2 hh
      exact ⟨hc, hcont (n + (g x).size n) (Nat.le_add_right n _) hpre.2.1⟩
  | causal b =>
      obtain ⟨rfl, hx⟩ := hpre
      have ⟨hc, _⟩ := hv.causal n x hx
      exact ⟨hc, hcont (n + (g x).size n) (Nat.le_add_right n _) trivial⟩

end ChildLifters

/-! ## Core Primitive `@[spec]` Library (§3.2, Rule 5) -/

section PrimitiveSpecs

variable {F H α β : Type}

/-- `SeqRight.seqRight` (`c *> d`) spec for `Circuit F H`. -/
@[spec] theorem seqRight_circuit_spec [PrimeField F]
    (c : Circuit F H α) (d : Unit → Circuit F H β)
    (post : β → CMode F H → Nat → Prop) (eposts : Std.WP.EStackEnd) :
    Std.WP.Triple (SeqRight.seqRight c d)
      (Std.WP.wp c (fun _ => Std.WP.wp (d ()) post eposts) eposts)
      post eposts := by
  constructor
  intro mode n hwp
  exact cwp_bind_le c (fun _ => d ()) post mode n hwp

/-- `@[spec]` rule for `scope name c`: transparently enters `c` with zero extra VCs. -/
@[spec] theorem scope_spec [PrimeField F]
    (name : String) (c : Circuit F H α)
    (post : α → CMode F H → Nat → Prop) (eposts : Std.WP.EStackEnd) :
    Std.WP.Triple (scope name c) (Std.WP.wp c post eposts) post eposts := by
  constructor
  intro mode n hwp
  rw [wp_circuit_eq] at hwp ⊢
  cases mode with
  | sound env =>
      intro hc
      simp only [ops_scope, constraintsHold_enter, constraintsHold_append, constraintsHold_exit,
        constraintsHold_nil, and_true] at hc
      simpa only [output_scope, size_scope] using hwp hc
  | complete h env =>
      intro hh
      simp only [ops_scope, honest_enter, honest_append, honest_exit, honest_nil, and_true] at hh
      obtain ⟨hc, hp⟩ := hwp hh
      simp only [ops_scope, constraintsHold_enter, constraintsHold_append, constraintsHold_exit,
        constraintsHold_nil, and_true, output_scope, size_scope]
      exact ⟨hc, hp⟩
  | causal b =>
      cases b with
      | false =>
          dsimp only [cwp] at hwp ⊢
          simp only [opsCausal_scope, output_scope, size_scope]
          exact hwp
      | true =>
          dsimp only [cwp] at hwp ⊢
          simp only [Reloc.opsNoPub_scope, Reloc.opsAuxOnlyCausal_scope, output_scope, size_scope]
          exact hwp

/-- `@[spec]` rule for `alloc gen`. -/
@[spec] theorem alloc_spec [PrimeField F]
    (gen : H → Env F → F)
    (post : Lin F → CMode F H → Nat → Prop) (eposts : Std.WP.EStackEnd) :
    Std.WP.Triple (alloc gen)
      (fun mode n =>
        (match mode with
          | .sound _ => True
          | .complete _ _ => True
          | .causal b => GenWf b n gen) ∧
        ∀ (w : Lin F) (m : Nat), n ≤ m →
          (match mode with
            | .sound _ => True
            | .complete h env => w.eval env = gen h env
            | .causal b => w.wfBelow b m) →
          post w mode m)
      post eposts := by
  constructor
  intro mode n ⟨hpre, hcont⟩
  rw [wp_circuit_eq]
  cases mode with
  | sound env =>
      intro _
      simp only [output_alloc, size_alloc]
      exact hcont (.var (.aux n)) (n + 1) (Nat.le_succ n) trivial
  | complete h env =>
      intro hh
      simp only [ops_alloc, honest_alloc, honest_nil, and_true] at hh
      simp only [ops_alloc, constraintsHold_alloc, constraintsHold_nil, output_alloc, size_alloc]
      exact ⟨trivial, hcont (.var (.aux n)) (n + 1) (Nat.le_succ n) hh⟩
  | causal b =>
      cases b with
      | false =>
          dsimp only [cwp]
          simp only [opsCausal_alloc_circuit, output_alloc, size_alloc]
          exact ⟨hpre, hcont (.var (.aux n)) (n + 1) (Nat.le_succ n) ⟨trivial, Nat.lt_succ_self n⟩⟩
      | true =>
          dsimp only [cwp]
          simp only [Reloc.opsNoPub_alloc_circuit, Reloc.opsAuxOnlyCausal_alloc_circuit,
            output_alloc, size_alloc]
          exact ⟨trivial, hpre,
            hcont (.var (.aux n)) (n + 1) (Nat.le_succ n) ⟨trivial, Nat.lt_succ_self n⟩⟩

/-- `@[spec]` rule for batched `allocN k gen`. -/
@[spec] theorem allocN_spec [PrimeField F]
    (k : Nat) (gen : H → Env F → Vector F k)
    (post : Vector (Lin F) k → CMode F H → Nat → Prop) (eposts : Std.WP.EStackEnd) :
    Std.WP.Triple (allocN k gen)
      (fun mode n =>
        (match mode with
          | .sound _ => True
          | .complete _ _ => True
          | .causal b => GenWf b n gen) ∧
        ∀ (ws : Vector (Lin F) k) (m : Nat), n ≤ m →
          (match mode with
            | .sound _ => True
            | .complete h env =>
                (∀ (i : Nat) (hi : i < k), ws[i].eval env = (gen h env)[i]) ∧
                  evalShape (In := Vec k) env ws = gen h env
            | .causal b => AllWires.all (T := Vec k) (Lin.wfBelow b m) ws) →
          post ws mode m)
      post eposts := by
  constructor
  intro mode n ⟨hpre, hcont⟩
  rw [wp_circuit_eq]
  cases mode with
  | sound env =>
      intro _
      simp only [size_allocN]
      exact hcont ((allocN k gen).output n) (n + k) (Nat.le_add_right n k) trivial
  | complete h env =>
      intro hh
      have heval : evalShape (In := Vec k) env ((allocN k gen).output n) = gen h env :=
        evalShape_allocN_of_honest h env n k gen hh
      have hget : ∀ (i : Nat) (hi : i < k), ((allocN k gen).output n)[i].eval env = (gen h env)[i] :=
        fun i hi => eval_allocN_get_of_honest n h env k gen hh i hi
      simp only [ops_allocN, constraintsHold_allocN, constraintsHold_nil, size_allocN]
      exact ⟨trivial, hcont ((allocN k gen).output n) (n + k) (Nat.le_add_right n k) ⟨hget, heval⟩⟩
  | causal b =>
      have hout : AllWires.all (T := Vec k) (Lin.wfBelow b (n + k)) ((allocN k gen).output n) := by
        intro i hi
        simp only [output_allocN, Vector.getElem_ofFn]
        exact (Lin.wfBelow_var_aux b (n + k) (n + i)).mpr (by omega)
      cases b with
      | false =>
          dsimp only [cwp]
          simp only [opsCausal_allocN_circuit, size_allocN]
          exact ⟨hpre, hcont ((allocN k gen).output n) (n + k) (Nat.le_add_right n k) hout⟩
      | true =>
          dsimp only [cwp]
          simp only [Reloc.opsNoPub_allocN_circuit, Reloc.opsAuxOnlyCausal_allocN_circuit,
            size_allocN]
          exact ⟨trivial, hpre,
            hcont ((allocN k gen).output n) (n + k) (Nat.le_add_right n k) hout⟩

/-- `@[spec]` rule for `enforce a b c label`. -/
@[spec] theorem enforce_spec [PrimeField F]
    (a b c : Lin F) (label : String)
    (post : Unit → CMode F H → Nat → Prop) (eposts : Std.WP.EStackEnd) :
    Std.WP.Triple (enforce (H := H) a b c label)
      (fun mode n =>
        (match mode with
          | .sound _ => True
          | .complete _ env => a.eval env * b.eval env = c.eval env
          | .causal false => True
          | .causal true => a.noPub ∧ b.noPub ∧ c.noPub) ∧
        ∀ m, n ≤ m →
          (match mode with
            | .sound env | .complete _ env => a.eval env * b.eval env = c.eval env
            | .causal _ => True) →
          post () mode m)
      post eposts := by
  constructor
  intro mode n ⟨hpre, hcont⟩
  rw [wp_circuit_eq]
  dsimp only [cwp]
  cases mode with
  | sound env =>
      intro hc
      simp only [ops_enforce, constraintsHold_enforce, constraintsHold_nil, and_true] at hc
      simp only [output_enforce, size_enforce, Nat.add_zero]
      exact hcont n (Nat.le_refl n) hc
  | complete h env =>
      intro _
      simp only [ops_enforce, constraintsHold_enforce, constraintsHold_nil, and_true,
        output_enforce, size_enforce, Nat.add_zero]
      exact ⟨hpre, hcont n (Nat.le_refl n) hpre⟩
  | causal b =>
      cases b with
      | false =>
          dsimp only [cwp]
          simp only [opsCausal_enforce_circuit, output_enforce, size_enforce, Nat.add_zero]
          exact ⟨trivial, hcont n (Nat.le_refl n) trivial⟩
      | true =>
          dsimp only [cwp]
          simp only [Reloc.opsNoPub_enforce_circuit, Reloc.opsAuxOnlyCausal_enforce_circuit,
            output_enforce, size_enforce, Nat.add_zero]
          exact ⟨hpre, trivial, hcont n (Nat.le_refl n) trivial⟩

/-- Constrain a wire to be zero (`x * 1 = 0`). Convenience wrapper around `enforce x 1 0`. -/
def assertZero [PrimeField F] (x : Lin F) (label : String := "") : Circuit F H Unit :=
  enforce x 1 0 label

/-- `@[spec]` rule for `assertZero x label` (`x.eval env = 0`). -/
@[spec] theorem assertZero_spec [FieldModel F]
    (x : Lin F) (label : String)
    (post : Unit → CMode F H → Nat → Prop) (eposts : Std.WP.EStackEnd) :
    Std.WP.Triple (assertZero (H := H) x label)
      (fun mode n =>
        (match mode with
          | .sound _ => True
          | .complete _ env => x.eval env = 0
          | .causal false => True
          | .causal true => x.noPub) ∧
        ∀ m, n ≤ m →
          (match mode with
            | .sound env | .complete _ env => x.eval env = 0
            | .causal _ => True) →
          post () mode m)
      post eposts := by
  constructor
  intro mode n ⟨hpre, hcont⟩
  rw [wp_circuit_eq]
  dsimp only [cwp, assertZero]
  cases mode with
  | sound env =>
      intro hc
      simp only [ops_enforce, constraintsHold_enforce, constraintsHold_nil, and_true,
        Lin.eval_one, Lin.eval_zero, mul_one] at hc
      simp only [output_enforce, size_enforce, Nat.add_zero]
      exact hcont n (Nat.le_refl n) hc
  | complete h env =>
      intro _
      simp only [ops_enforce, constraintsHold_enforce, constraintsHold_nil, and_true,
        Lin.eval_one, Lin.eval_zero, mul_one, output_enforce, size_enforce, Nat.add_zero]
      exact ⟨hpre, hcont n (Nat.le_refl n) hpre⟩
  | causal b =>
      cases b with
      | false =>
          dsimp only [cwp]
          simp only [opsCausal_enforce_circuit, output_enforce, size_enforce, Nat.add_zero]
          exact ⟨trivial, hcont n (Nat.le_refl n) trivial⟩
      | true =>
          dsimp only [cwp]
          simp only [Reloc.opsNoPub_enforce_circuit, Reloc.opsAuxOnlyCausal_enforce_circuit,
            Lin.noPub_one, Lin.noPub_zero, and_true, output_enforce, size_enforce, Nat.add_zero]
          exact ⟨hpre, trivial, hcont n (Nat.le_refl n) trivial⟩

/-- `@[spec]` rule for `fail msg`. -/
@[spec] theorem fail_spec [PrimeField F]
    (msg : String)
    (post : Unit → CMode F H → Nat → Prop) (eposts : Std.WP.EStackEnd) :
    Std.WP.Triple (fail (F := F) (H := H) msg)
      (fun mode n =>
        (match mode with
          | .sound _ => True
          | .complete _ _ => False
          | .causal _ => True) ∧
        ∀ m, n ≤ m →
          (match mode with
            | .sound _ | .complete _ _ => False
            | .causal _ => True) →
          post () mode m)
      post eposts := by
  constructor
  intro mode n ⟨hpre, hcont⟩
  rw [wp_circuit_eq]
  dsimp only [cwp]
  cases mode with
  | sound env =>
      intro hc
      simp only [ops_fail, constraintsHold_fail] at hc
  | complete _ _ =>
      exact False.elim hpre
  | causal b =>
      cases b with
      | false =>
          dsimp only [cwp]
          simp only [opsCausal_fail_circuit, output_fail, size_fail, Nat.add_zero]
          exact ⟨trivial, hcont n (Nat.le_refl n) trivial⟩
      | true =>
          dsimp only [cwp]
          simp only [Reloc.opsNoPub_fail_circuit, Reloc.opsAuxOnlyCausal_fail_circuit,
            output_fail, size_fail, Nat.add_zero]
          exact ⟨trivial, trivial, hcont n (Nat.le_refl n) trivial⟩

/-- `@[spec]` rule for `guard cond msg`:
- `.sound`: receives `cond = true` for free (since `cond = false` makes `ConstraintsHold = False`);
- `.complete`: emits `cond = true` as a single VC;
- `.causal _`: holds trivially (both `pure ()` and `fail msg` are causal and `.pub`-free). -/
@[spec] theorem guard_spec [PrimeField F]
    (cond : Bool) (msg : String)
    (post : Unit → CMode F H → Nat → Prop) (eposts : Std.WP.EStackEnd) :
    Std.WP.Triple (guard (F := F) (H := H) cond msg)
      (fun mode n =>
        (match mode with
          | .sound _ => True
          | .complete _ _ => cond = true
          | .causal _ => True) ∧
        ∀ m, n ≤ m →
          (match mode with
            | .sound _ | .complete _ _ => cond = true
            | .causal _ => True) →
          post () mode m)
      post eposts := by
  constructor
  intro mode n ⟨hpre, hcont⟩
  rw [wp_circuit_eq]
  cases cond with
  | false =>
      simp only [guard_false]
      cases mode with
      | sound env =>
          dsimp only [cwp]
          intro hc
          simp only [ops_fail, constraintsHold_fail] at hc
      | complete _ _ =>
          cases hpre
      | causal b =>
          cases b with
          | false =>
              dsimp only [cwp]
              simp only [opsCausal_fail_circuit, output_fail, size_fail, Nat.add_zero]
              exact ⟨trivial, hcont n (Nat.le_refl n) trivial⟩
          | true =>
              dsimp only [cwp]
              simp only [Reloc.opsNoPub_fail_circuit, Reloc.opsAuxOnlyCausal_fail_circuit,
                output_fail, size_fail, Nat.add_zero]
              exact ⟨trivial, trivial, hcont n (Nat.le_refl n) trivial⟩
  | true =>
      simp only [guard_true]
      cases mode with
      | sound env =>
          dsimp only [cwp]
          intro _
          simp only [Circuit.output_pure, Circuit.size_pure, Nat.add_zero]
          exact hcont n (Nat.le_refl n) rfl
      | complete h env =>
          dsimp only [cwp]
          intro _
          simp only [Circuit.ops_pure, constraintsHold_nil, Circuit.output_pure, Circuit.size_pure,
            Nat.add_zero]
          exact ⟨trivial, hcont n (Nat.le_refl n) rfl⟩
      | causal b =>
          cases b with
          | false =>
              dsimp only [cwp]
              simp only [opsCausal_pure, Circuit.output_pure, Circuit.size_pure, Nat.add_zero]
              exact ⟨trivial, hcont n (Nat.le_refl n) trivial⟩
          | true =>
              dsimp only [cwp]
              simp only [Reloc.opsNoPub_pure, Reloc.opsAuxOnlyCausal_pure,
                Circuit.output_pure, Circuit.size_pure, Nat.add_zero]
              exact ⟨trivial, trivial, hcont n (Nat.le_refl n) trivial⟩

/-- `@[spec]` rule for `materialize x label`. -/
@[spec] theorem materialize_spec [FieldModel F]
    (x : Lin F) (label : String)
    (post : Lin F → CMode F H → Nat → Prop) (eposts : Std.WP.EStackEnd) :
    Std.WP.Triple (materialize (H := H) x label)
      (fun mode n =>
        (match mode with
          | .sound _ => True
          | .complete _ _ => True
          | .causal b => x.wfBelow b n) ∧
        ∀ (w : Lin F) (m : Nat), n ≤ m →
          (match mode with
            | .sound env | .complete _ env => w.eval env = x.eval env
            | .causal b => w.wfBelow b m) →
          post w mode m)
      post eposts := by
  constructor
  intro mode n ⟨hpre, hcont⟩
  rw [wp_circuit_eq]
  dsimp only [cwp]
  cases mode with
  | sound env =>
      intro hc
      simp only [ops_materialize, constraintsHold_alloc, constraintsHold_enforce,
        constraintsHold_nil, and_true, Lin.eval_one, mul_one, Lin.eval_var, Env.get_aux] at hc
      simp only [output_materialize, size_materialize]
      exact hcont (.var (.aux n)) (n + 1) (Nat.le_succ n) hc.symm
  | complete h env =>
      intro hh
      simp only [ops_materialize, honest_alloc, honest_enforce, honest_nil, and_true] at hh
      simp only [ops_materialize, constraintsHold_alloc, constraintsHold_enforce,
        constraintsHold_nil, and_true, Lin.eval_one, mul_one, Lin.eval_var, Env.get_aux,
        output_materialize, size_materialize]
      exact ⟨hh.symm, hcont (.var (.aux n)) (n + 1) (Nat.le_succ n) hh⟩
  | causal b =>
      cases b with
      | false =>
          dsimp only [cwp]
          simp only [ops_materialize, opsCausal_alloc, opsCausal_enforce, opsCausal_nil, and_true,
            output_materialize, size_materialize]
          exact ⟨GenCausal.of_lin hpre.2,
            hcont (.var (.aux n)) (n + 1) (Nat.le_succ n) ⟨trivial, Nat.lt_succ_self n⟩⟩
      | true =>
          dsimp only [cwp]
          simp only [ops_materialize, Reloc.opsNoPub_cons, Reloc.opNoPub_alloc,
            Reloc.opNoPub_enforce, Reloc.opsNoPub_nil, Lin.noPub_one, Lin.noPub_var_aux, and_true,
            true_and, Reloc.opsAuxOnlyCausal_alloc, Reloc.opsAuxOnlyCausal_enforce,
            Reloc.opsAuxOnlyCausal_nil, output_materialize, size_materialize]
          exact ⟨hpre.1, Reloc.GenAuxOnlyCausal.of_lin hpre.1 hpre.2,
            hcont (.var (.aux n)) (n + 1) (Nat.le_succ n) ⟨trivial, Nat.lt_succ_self n⟩⟩

/-- `@[spec]` rule for `materializeIfLarge threshold x label`. -/
@[spec] theorem materializeIfLarge_spec [FieldModel F]
    (threshold : Nat) (x : Lin F) (label : String)
    (post : Lin F → CMode F H → Nat → Prop) (eposts : Std.WP.EStackEnd) :
    Std.WP.Triple (materializeIfLarge (H := H) threshold x label)
      (fun mode n =>
        (match mode with
          | .sound _ => True
          | .complete _ _ => True
          | .causal b => x.wfBelow b n) ∧
        ∀ (w : Lin F) (m : Nat), n ≤ m →
          (match mode with
            | .sound env | .complete _ env => w.eval env = x.eval env
            | .causal b => w.wfBelow b m) →
          post w mode m)
      post eposts := by
  unfold materializeIfLarge
  split_ifs with h
  · constructor
    intro mode n ⟨hpre, hcont⟩
    rw [wp_circuit_eq, cwp_pure_eq]
    cases mode with
    | sound _ | complete _ _ => exact hcont x n (Nat.le_refl n) rfl
    | causal _ => exact hcont x n (Nat.le_refl n) hpre
  · exact materialize_spec x label post eposts

/-- `@[simp, grind =]` laws for `pubInput i` (pure `Lin F`). -/
@[simp, grind =] theorem pubInput_eval [PrimeField F] (env : Env F) (i : Nat) :
    (pubInput (F := F) i).eval env = env.pub i := rfl

@[simp, grind =] theorem pubInput_noPub [PrimeField F] (i : Nat) :
    (pubInput (F := F) i).noPub ↔ False := Iff.rfl

@[simp, grind =] theorem pubInput_wfBelow [PrimeField F] (b : Bool) (n i : Nat) :
    (pubInput (F := F) i).wfBelow b n ↔ b = false :=
  Lin.wfBelow_var_pub b n i

/-! ### `@[spec]` rules for foundational basic gadgets (`assertEq`, `assertBool`, `condAssertEq`, `mul`, `square`, `select`) -/

/-- `@[spec]` rule for `assertEq x y label`. -/
@[spec] theorem assertEq_spec [FieldModel F]
    (x y : Lin F) (label : String)
    (post : Unit → CMode F H → Nat → Prop) (eposts : Std.WP.EStackEnd) :
    Std.WP.Triple (assertEq (H := H) x y label)
      (fun mode n =>
        (match mode with
          | .sound _ => True
          | .complete _ env => x.eval env = y.eval env
          | .causal false => True
          | .causal true => x.noPub ∧ y.noPub) ∧
        ∀ m, n ≤ m →
          (match mode with
            | .sound env | .complete _ env => x.eval env = y.eval env
            | .causal _ => True) →
          post () mode m)
      post eposts := by
  constructor
  intro mode n ⟨hpre, hcont⟩
  rw [wp_circuit_eq]
  dsimp only [cwp, assertEq]
  cases mode with
  | sound env =>
      intro hc
      simp only [ops_enforce, constraintsHold_enforce, constraintsHold_nil, and_true,
        Lin.eval_sub, Lin.eval_one, Lin.eval_zero, mul_one, sub_eq_zero] at hc
      simp only [output_enforce, size_enforce, Nat.add_zero]
      exact hcont n (Nat.le_refl n) hc
  | complete h env =>
      intro _
      simp only [ops_enforce, constraintsHold_enforce, constraintsHold_nil, and_true,
        Lin.eval_sub, Lin.eval_one, Lin.eval_zero, mul_one, sub_eq_zero,
        output_enforce, size_enforce, Nat.add_zero]
      exact ⟨hpre, hcont n (Nat.le_refl n) hpre⟩
  | causal b =>
      cases b with
      | false =>
          dsimp only [cwp]
          simp only [opsCausal_enforce_circuit, output_enforce, size_enforce, Nat.add_zero]
          exact ⟨trivial, hcont n (Nat.le_refl n) trivial⟩
      | true =>
          dsimp only [cwp]
          simp only [Reloc.opsNoPub_enforce_circuit, Reloc.opsAuxOnlyCausal_enforce_circuit,
            Lin.noPub_sub, Lin.noPub_one, Lin.noPub_zero, and_true,
            output_enforce, size_enforce, Nat.add_zero]
          exact ⟨hpre, trivial, hcont n (Nat.le_refl n) trivial⟩

/-- `@[spec]` rule for `assertBool b label`. -/
@[spec] theorem assertBool_spec [FieldModel F]
    (x : Lin F) (label : String)
    (post : Unit → CMode F H → Nat → Prop) (eposts : Std.WP.EStackEnd) :
    Std.WP.Triple (assertBool (H := H) x label)
      (fun mode n =>
        (match mode with
          | .sound _ => True
          | .complete _ env => x.eval env = 0 ∨ x.eval env = 1
          | .causal false => True
          | .causal true => x.noPub) ∧
        ∀ m, n ≤ m →
          (match mode with
            | .sound env | .complete _ env => x.eval env = 0 ∨ x.eval env = 1
            | .causal _ => True) →
          post () mode m)
      post eposts := by
  constructor
  intro mode n ⟨hpre, hcont⟩
  rw [wp_circuit_eq]
  dsimp only [cwp, assertBool]
  cases mode with
  | sound env =>
      intro hc
      simp only [ops_enforce, constraintsHold_enforce, constraintsHold_nil, and_true,
        Lin.eval_sub, Lin.eval_one, Lin.eval_zero, mul_eq_zero, sub_eq_zero,
        eq_comm (a := (1 : F))] at hc
      simp only [output_enforce, size_enforce, Nat.add_zero]
      exact hcont n (Nat.le_refl n) hc
  | complete h env =>
      intro _
      simp only [ops_enforce, constraintsHold_enforce, constraintsHold_nil, and_true,
        Lin.eval_sub, Lin.eval_one, Lin.eval_zero, mul_eq_zero, sub_eq_zero,
        eq_comm (a := (1 : F)), output_enforce, size_enforce, Nat.add_zero]
      exact ⟨hpre, hcont n (Nat.le_refl n) hpre⟩
  | causal b =>
      cases b with
      | false =>
          dsimp only [cwp]
          simp only [opsCausal_enforce_circuit, output_enforce, size_enforce, Nat.add_zero]
          exact ⟨trivial, hcont n (Nat.le_refl n) trivial⟩
      | true =>
          dsimp only [cwp]
          simp only [Reloc.opsNoPub_enforce_circuit, Reloc.opsAuxOnlyCausal_enforce_circuit,
            Lin.noPub_sub, Lin.noPub_one, Lin.noPub_zero, and_true, true_and,
            output_enforce, size_enforce, Nat.add_zero]
          exact ⟨⟨hpre, hpre⟩, hcont n (Nat.le_refl n) trivial⟩

/-- `@[spec]` rule for `condAssertEq cond a b label`. -/
@[spec] theorem condAssertEq_spec [FieldModel F]
    (cond a b : Lin F) (label : String)
    (post : Unit → CMode F H → Nat → Prop) (eposts : Std.WP.EStackEnd) :
    Std.WP.Triple (condAssertEq (H := H) cond a b label)
      (fun mode n =>
        (match mode with
          | .sound _ => True
          | .complete _ env => cond.eval env ≠ 0 → a.eval env = b.eval env
          | .causal false => True
          | .causal true => cond.noPub ∧ a.noPub ∧ b.noPub) ∧
        ∀ m, n ≤ m →
          (match mode with
            | .sound env | .complete _ env => cond.eval env ≠ 0 → a.eval env = b.eval env
            | .causal _ => True) →
          post () mode m)
      post eposts := by
  constructor
  intro mode n ⟨hpre, hcont⟩
  rw [wp_circuit_eq]
  dsimp only [cwp, condAssertEq]
  cases mode with
  | sound env =>
      intro hc
      simp only [ops_enforce, constraintsHold_enforce, constraintsHold_nil, and_true,
        Lin.eval_sub, Lin.eval_zero, mul_eq_zero, sub_eq_zero] at hc
      simp only [output_enforce, size_enforce, Nat.add_zero]
      exact hcont n (Nat.le_refl n) (fun hne => hc.resolve_left hne)
  | complete h env =>
      intro _
      have hmul : cond.eval env * (a.eval env - b.eval env) = 0 := by
        by_cases h0 : cond.eval env = 0
        · simp [h0]
        · simp [hpre h0]
      simp only [ops_enforce, constraintsHold_enforce, constraintsHold_nil, and_true,
        Lin.eval_sub, Lin.eval_zero, output_enforce, size_enforce, Nat.add_zero]
      exact ⟨hmul, hcont n (Nat.le_refl n) hpre⟩
  | causal b =>
      cases b with
      | false =>
          dsimp only [cwp]
          simp only [opsCausal_enforce_circuit, output_enforce, size_enforce, Nat.add_zero]
          exact ⟨trivial, hcont n (Nat.le_refl n) trivial⟩
      | true =>
          dsimp only [cwp]
          simp only [Reloc.opsNoPub_enforce_circuit, Reloc.opsAuxOnlyCausal_enforce_circuit,
            Lin.noPub_sub, Lin.noPub_zero, and_true, output_enforce, size_enforce, Nat.add_zero]
          exact ⟨hpre, trivial, hcont n (Nat.le_refl n) trivial⟩

/-- `@[spec]` rule for `mul x y`. -/
@[spec] theorem mul_spec [FieldModel F]
    (x y : Lin F)
    (post : Lin F → CMode F H → Nat → Prop) (eposts : Std.WP.EStackEnd) :
    Std.WP.Triple (mul (H := H) x y)
      (fun mode n =>
        (match mode with
          | .sound _ => True
          | .complete _ _ => True
          | .causal b => x.wfBelow b n ∧ y.wfBelow b n) ∧
        ∀ (z : Lin F) (m : Nat), n ≤ m →
          (match mode with
            | .sound env | .complete _ env => z.eval env = x.eval env * y.eval env
            | .causal b => z.wfBelow b m) →
          post z mode m)
      post eposts := by
  constructor
  intro mode n ⟨hpre, hcont⟩
  rw [wp_circuit_eq]
  dsimp only [cwp, mul]
  cases mode with
  | sound env =>
      intro hc
      simp only [Circuit.ops_bind, ops_alloc, ops_enforce, Circuit.ops_pure,
        Circuit.output_bind, output_alloc, Circuit.output_pure,
        Circuit.size_bind, size_alloc, size_enforce, Circuit.size_pure,
        constraintsHold_append, constraintsHold_alloc, constraintsHold_enforce,
        constraintsHold_nil, true_and, and_true, Nat.add_zero] at hc ⊢
      exact hcont (.var (.aux n)) (n + 1) (Nat.le_succ n) hc.symm
  | complete h env =>
      intro hh
      simp only [Circuit.ops_bind, ops_alloc, ops_enforce, Circuit.ops_pure,
        Circuit.output_bind, output_alloc, Circuit.output_pure,
        Circuit.size_bind, size_alloc, size_enforce, Circuit.size_pure,
        honest_append, honest_alloc, honest_enforce, honest_nil,
        constraintsHold_append, constraintsHold_alloc, constraintsHold_enforce,
        constraintsHold_nil, true_and, and_true, Nat.add_zero, Lin.eval_var, Env.get_aux] at hh ⊢
      exact ⟨hh.symm, hcont (.var (.aux n)) (n + 1) (Nat.le_succ n) hh⟩
  | causal b =>
      cases b with
      | false =>
          dsimp only [cwp]
          simp only [opsCausal_bind, opsCausal_alloc_circuit, opsCausal_enforce_circuit,
            opsCausal_pure, Circuit.output_bind, output_alloc, Circuit.output_pure,
            Circuit.size_bind, size_alloc, size_enforce, Circuit.size_pure,
            and_true, Nat.add_zero]
          exact ⟨GenCausal.of_lin₂_map (fun _ a b => a * b) hpre.1.2 hpre.2.2,
            hcont (.var (.aux n)) (n + 1) (Nat.le_succ n) ⟨trivial, Nat.lt_succ_self n⟩⟩
      | true =>
          dsimp only [cwp]
          simp only [Reloc.opsNoPub_bind, Reloc.opsNoPub_alloc_circuit,
            Reloc.opsNoPub_enforce_circuit, Reloc.opsNoPub_pure,
            Reloc.opsAuxOnlyCausal_bind, Reloc.opsAuxOnlyCausal_alloc_circuit,
            Reloc.opsAuxOnlyCausal_enforce_circuit, Reloc.opsAuxOnlyCausal_pure,
            Circuit.output_bind, output_alloc, Circuit.output_pure,
            Circuit.size_bind, size_alloc, size_enforce, Circuit.size_pure,
            Lin.noPub_var_aux, and_true, true_and, Nat.add_zero]
          exact ⟨⟨hpre.1.1, hpre.2.1⟩,
            GenWf.of_lin₂_map (noPub := true) (fun _ a b => a * b) hpre.1 hpre.2,
            hcont (.var (.aux n)) (n + 1) (Nat.le_succ n) ⟨trivial, Nat.lt_succ_self n⟩⟩

/-- `@[spec]` rule for `square x`. -/
@[spec] theorem square_spec [FieldModel F]
    (x : Lin F)
    (post : Lin F → CMode F H → Nat → Prop) (eposts : Std.WP.EStackEnd) :
    Std.WP.Triple (square (H := H) x)
      (fun mode n =>
        (match mode with
          | .sound _ => True
          | .complete _ _ => True
          | .causal b => x.wfBelow b n) ∧
        ∀ (z : Lin F) (m : Nat), n ≤ m →
          (match mode with
            | .sound env | .complete _ env => z.eval env = x.eval env * x.eval env
            | .causal b => z.wfBelow b m) →
          post z mode m)
      post eposts := by
  constructor
  intro mode n ⟨hpre, hcont⟩
  rw [wp_circuit_eq]
  dsimp only [cwp, square]
  cases mode with
  | sound env =>
      intro hc
      simp only [Circuit.ops_bind, ops_alloc, ops_enforce, Circuit.ops_pure,
        Circuit.output_bind, output_alloc, Circuit.output_pure,
        Circuit.size_bind, size_alloc, size_enforce, Circuit.size_pure,
        constraintsHold_append, constraintsHold_alloc, constraintsHold_enforce,
        constraintsHold_nil, true_and, and_true, Nat.add_zero] at hc ⊢
      exact hcont (.var (.aux n)) (n + 1) (Nat.le_succ n) hc.symm
  | complete h env =>
      intro hh
      simp only [Circuit.ops_bind, ops_alloc, ops_enforce, Circuit.ops_pure,
        Circuit.output_bind, output_alloc, Circuit.output_pure,
        Circuit.size_bind, size_alloc, size_enforce, Circuit.size_pure,
        honest_append, honest_alloc, honest_enforce, honest_nil,
        constraintsHold_append, constraintsHold_alloc, constraintsHold_enforce,
        constraintsHold_nil, true_and, and_true, Nat.add_zero, Lin.eval_var, Env.get_aux] at hh ⊢
      exact ⟨hh.symm, hcont (.var (.aux n)) (n + 1) (Nat.le_succ n) hh⟩
  | causal b =>
      cases b with
      | false =>
          dsimp only [cwp]
          simp only [opsCausal_bind, opsCausal_alloc_circuit, opsCausal_enforce_circuit,
            opsCausal_pure, Circuit.output_bind, output_alloc, Circuit.output_pure,
            Circuit.size_bind, size_alloc, size_enforce, Circuit.size_pure,
            and_true, Nat.add_zero]
          exact ⟨GenCausal.of_lin_map (fun _ v => v * v) hpre.2,
            hcont (.var (.aux n)) (n + 1) (Nat.le_succ n) ⟨trivial, Nat.lt_succ_self n⟩⟩
      | true =>
          dsimp only [cwp]
          simp only [Reloc.opsNoPub_bind, Reloc.opsNoPub_alloc_circuit,
            Reloc.opsNoPub_enforce_circuit, Reloc.opsNoPub_pure,
            Reloc.opsAuxOnlyCausal_bind, Reloc.opsAuxOnlyCausal_alloc_circuit,
            Reloc.opsAuxOnlyCausal_enforce_circuit, Reloc.opsAuxOnlyCausal_pure,
            Circuit.output_bind, output_alloc, Circuit.output_pure,
            Circuit.size_bind, size_alloc, size_enforce, Circuit.size_pure,
            Lin.noPub_var_aux, and_true, true_and, Nat.add_zero]
          exact ⟨⟨hpre.1, hpre.1⟩,
            GenWf.of_lin_map (noPub := true) (fun _ v => v * v) hpre,
            hcont (.var (.aux n)) (n + 1) (Nat.le_succ n) ⟨trivial, Nat.lt_succ_self n⟩⟩

/-- `@[spec]` rule for `select cond a b`. -/
@[spec] theorem select_spec [FieldModel F]
    (cond a b : Lin F)
    (post : Lin F → CMode F H → Nat → Prop) (eposts : Std.WP.EStackEnd) :
    Std.WP.Triple (select (H := H) cond a b)
      (fun mode n =>
        (match mode with
          | .sound env => cond.eval env = 0 ∨ cond.eval env = 1
          | .complete _ env => cond.eval env = 0 ∨ cond.eval env = 1
          | .causal noPub => cond.wfBelow noPub n ∧ a.wfBelow noPub n ∧ b.wfBelow noPub n) ∧
        ∀ (r : Lin F) (m : Nat), n ≤ m →
          (match mode with
            | .sound env | .complete _ env =>
                r.eval env = if cond.eval env = 1 then a.eval env else b.eval env
            | .causal noPub => r.wfBelow noPub m) →
          post r mode m)
      post eposts := by
  constructor
  intro mode n ⟨hpre, hcont⟩
  rw [wp_circuit_eq]
  dsimp only [cwp, select]
  cases mode with
  | sound env =>
      intro hc
      simp only [ops_scope, constraintsHold_enter, constraintsHold_append, constraintsHold_exit,
        Circuit.ops_bind, ops_alloc, ops_enforce, Circuit.ops_pure, output_alloc,
        constraintsHold_alloc, constraintsHold_enforce, constraintsHold_nil,
        true_and, and_true, Lin.eval_sub, Lin.eval_var, Env.get_aux] at hc
      simp only [output_scope, Circuit.output_bind, output_alloc,
        Circuit.output_pure, size_scope, Circuit.size_bind, size_alloc, size_enforce,
        Circuit.size_pure, Nat.add_zero]
      have hres : (Lin.var (.aux n)).eval env =
          if cond.eval env = 1 then a.eval env else b.eval env := by
        rcases hpre with h0 | h1
        · rw [h0, zero_mul] at hc
          simp only [Lin.eval_var, Env.get_aux, h0, zero_ne_one, ↓reduceIte]
          exact sub_eq_zero.mp hc.symm
        · rw [h1, one_mul] at hc
          simp only [Lin.eval_var, Env.get_aux, h1, ↓reduceIte]
          exact sub_left_inj.mp hc.symm
      exact hcont (.var (.aux n)) (n + 1) (Nat.le_succ n) hres
  | complete h env =>
      intro hh
      simp only [ops_scope, honest_enter, honest_append, honest_exit,
        Circuit.ops_bind, ops_alloc, ops_enforce, Circuit.ops_pure, output_alloc,
        honest_alloc, honest_enforce, honest_nil, and_true] at hh
      simp only [ops_scope, constraintsHold_enter, constraintsHold_append, constraintsHold_exit,
        Circuit.ops_bind, ops_alloc, ops_enforce, Circuit.ops_pure, output_alloc,
        constraintsHold_alloc, constraintsHold_enforce, constraintsHold_nil,
        true_and, and_true, Lin.eval_sub, Lin.eval_var, Env.get_aux,
        output_scope, Circuit.output_bind, Circuit.output_pure,
        size_scope, Circuit.size_bind, size_alloc, size_enforce, Circuit.size_pure, Nat.add_zero]
      have hcons : cond.eval env * (a.eval env - b.eval env) = env.aux n - b.eval env := by
        rw [hh]
        rcases hpre with h0 | h1
        · simp [h0]
        · simp [h1]
      have hres : env.aux n = if cond.eval env = 1 then a.eval env else b.eval env := by
        rw [hh]
        rcases hpre with h0 | h1
        · simp [h0]
        · simp [h1]
      exact ⟨hcons, hcont (.var (.aux n)) (n + 1) (Nat.le_succ n) hres⟩
  | causal noPub =>
      cases noPub with
      | false =>
          dsimp only [cwp]
          simp only [opsCausal_scope, opsCausal_bind, opsCausal_alloc_circuit,
            opsCausal_enforce_circuit, opsCausal_pure, output_scope, Circuit.output_bind,
            output_alloc, Circuit.output_pure, size_scope, Circuit.size_bind,
            size_alloc, size_enforce, Circuit.size_pure, and_true, Nat.add_zero]
          exact ⟨GenCausal.of_lin₃_map (fun _ c x y => if c = 0 then y else x)
              hpre.1.2 hpre.2.1.2 hpre.2.2.2,
            hcont (.var (.aux n)) (n + 1) (Nat.le_succ n) ⟨trivial, Nat.lt_succ_self n⟩⟩
      | true =>
          dsimp only [cwp]
          simp only [Reloc.opsNoPub_scope, Reloc.opsNoPub_bind, Reloc.opsNoPub_alloc_circuit,
            Reloc.opsNoPub_enforce_circuit, Reloc.opsNoPub_pure,
            Reloc.opsAuxOnlyCausal_scope, Reloc.opsAuxOnlyCausal_bind,
            Reloc.opsAuxOnlyCausal_alloc_circuit, Reloc.opsAuxOnlyCausal_enforce_circuit,
            Reloc.opsAuxOnlyCausal_pure, output_scope, Circuit.output_bind,
            output_alloc, Circuit.output_pure, size_scope, Circuit.size_bind,
            size_alloc, size_enforce, Circuit.size_pure,
            Lin.noPub_sub, Lin.noPub_var_aux, and_true, true_and, Nat.add_zero]
          exact ⟨⟨hpre.1.1, ⟨hpre.2.1.1, hpre.2.2.1⟩, hpre.2.2.1⟩,
            GenWf.of_lin₃_map (noPub := true) (fun _ c x y => if c = 0 then y else x)
              hpre.1 hpre.2.1 hpre.2.2,
            hcont (.var (.aux n)) (n + 1) (Nat.le_succ n) ⟨trivial, Nat.lt_succ_self n⟩⟩

end PrimitiveSpecs

/-! ## Collection Combinator `@[spec]` Rules (`forList`, `forVec`, `forFin`, `mapList`, `mapVec`, `foldList`, `foldVec`, `foldFin`) -/

section CollectionSpecs

variable {F H α β : Type} [PrimeField F]

/-- Helper: inductive core for `forList` with an index-indexed invariant. -/
private theorem forList_triple_aux (xs : List α) (f : α → Circuit F H Unit)
    (Inv : Nat → CMode F H → Nat → Prop) (offset : Nat) (eposts : Std.WP.EStackEnd)
    (hstep : ∀ (i : Nat) (hi : i < xs.length),
      Std.WP.Triple (f xs[i]) (Inv (offset + i)) (fun _ => Inv (offset + i + 1)) eposts) :
    Std.WP.Triple (Circuit.forList xs f) (Inv offset) (fun _ => Inv (offset + xs.length)) eposts := by
  induction xs generalizing offset with
  | nil =>
      constructor
      intro mode n hinv
      rw [wp_circuit_eq]
      dsimp only [Circuit.forList]
      rw [cwp_pure_eq]
      simpa using hinv
  | cons x xs ih =>
      have hhd := hstep 0 (by simp)
      have htl := ih (offset + 1) fun i hi => by
        have h := hstep (i + 1) (by simp; omega)
        have heq : offset + (i + 1) = offset + 1 + i := by omega
        simpa only [heq, List.getElem_cons_succ] using h
      constructor
      intro mode n hinv
      rw [wp_circuit_eq]
      change cwp (f x >>= fun _ => Circuit.forList xs f) (fun _ => Inv (offset + (x :: xs).length)) mode n
      apply cwp_bind_le
      have h1 := hhd.le_wp mode n (by simpa using hinv)
      rw [wp_circuit_eq] at h1
      apply cwp_monotone (f x) _ mode n h1
      intro _ mode' m hinv'
      have h2 := htl.le_wp mode' m hinv'
      rw [wp_circuit_eq] at h2
      have hlen : offset + 1 + xs.length = offset + (x :: xs).length := by simp; omega
      simpa only [hlen] using h2

/-- Index-indexed loop-invariant `@[spec]` rule for `Circuit.forList`. -/
@[spec] theorem forList_spec (xs : List α) (f : α → Circuit F H Unit)
    (Inv : Nat → CMode F H → Nat → Prop)
    (post : Unit → CMode F H → Nat → Prop) (eposts : Std.WP.EStackEnd)
    (hstep : ∀ (i : Nat) (hi : i < xs.length),
      Std.WP.Triple (f xs[i]) (Inv i) (fun _ => Inv (i + 1)) eposts)
    (hpost : ∀ mode m, Inv xs.length mode m → post () mode m) :
    Std.WP.Triple (Circuit.forList xs f) (Inv 0) post eposts := by
  have h := forList_triple_aux xs f Inv 0 eposts (by simpa using hstep)
  exact Std.WP.Triple.intro (Std.WP.Triple.entails_wp_of_post h (fun _ mode m hi => hpost mode m (by simpa using hi)))

/-- Index-indexed loop-invariant `@[spec]` rule for `Circuit.forVec`. -/
@[spec] theorem forVec_spec {k : Nat} (xs : Vector α k) (f : α → Circuit F H Unit)
    (Inv : Nat → CMode F H → Nat → Prop)
    (post : Unit → CMode F H → Nat → Prop) (eposts : Std.WP.EStackEnd)
    (hstep : ∀ (i : Nat) (hi : i < k),
      Std.WP.Triple (f xs[i]) (Inv i) (fun _ => Inv (i + 1)) eposts)
    (hpost : ∀ mode m, Inv k mode m → post () mode m) :
    Std.WP.Triple (Circuit.forVec xs f) (Inv 0) post eposts := by
  unfold Circuit.forVec
  apply forList_spec xs.toList f Inv post eposts
  · intro i hi
    have hik : i < k := by simpa using hi
    have hget : xs.toList[i] = xs[i] := by simp
    rw [hget]
    exact hstep i hik
  · intro mode m hi
    exact hpost mode m (by simpa using hi)

/-- Index-indexed loop-invariant `@[spec]` rule for `Circuit.forFin`. -/
@[spec] theorem forFin_spec (k : Nat) (f : Fin k → Circuit F H Unit)
    (Inv : Nat → CMode F H → Nat → Prop)
    (post : Unit → CMode F H → Nat → Prop) (eposts : Std.WP.EStackEnd)
    (hstep : ∀ (i : Nat) (hi : i < k),
      Std.WP.Triple (f ⟨i, hi⟩) (Inv i) (fun _ => Inv (i + 1)) eposts)
    (hpost : ∀ mode m, Inv k mode m → post () mode m) :
    Std.WP.Triple (Circuit.forFin k f) (Inv 0) post eposts := by
  unfold Circuit.forFin
  apply forList_spec (List.finRange k) f Inv post eposts
  · intro i hi
    have hik : i < k := by simpa using hi
    have hget : (List.finRange k)[i] = ⟨i, hik⟩ := by simp
    rw [hget]
    exact hstep i hik
  · intro mode m hi
    exact hpost mode m (by simpa using hi)

/-- Helper: inductive core for `foldList` with an index-indexed invariant `Inv : Nat → β → CMode F H → Nat → Prop`. -/
private theorem foldList_triple_aux (xs : List α) (init : β) (f : β → α → Circuit F H β)
    (Inv : Nat → β → CMode F H → Nat → Prop) (offset : Nat) (eposts : Std.WP.EStackEnd)
    (hstep : ∀ (i : Nat) (hi : i < xs.length) (acc : β),
      Std.WP.Triple (f acc xs[i]) (Inv (offset + i) acc) (fun acc' => Inv (offset + i + 1) acc') eposts) :
    Std.WP.Triple (Circuit.foldList init xs f) (Inv offset init)
      (fun out => Inv (offset + xs.length) out) eposts := by
  induction xs generalizing offset init with
  | nil =>
      constructor
      intro mode n hinv
      rw [wp_circuit_eq]
      dsimp only [Circuit.foldList]
      rw [cwp_pure_eq]
      simpa using hinv
  | cons x xs ih =>
      have hhd := hstep 0 (by simp) init
      have htl := fun acc' => ih acc' (offset + 1) fun i hi acc => by
        have h := hstep (i + 1) (by simp; omega) acc
        have heq : offset + (i + 1) = offset + 1 + i := by omega
        simpa only [heq, List.getElem_cons_succ] using h
      constructor
      intro mode n hinv
      rw [wp_circuit_eq]
      change cwp (f init x >>= fun acc => Circuit.foldList acc xs f)
        (fun out => Inv (offset + (x :: xs).length) out) mode n
      apply cwp_bind_le
      have h1 := hhd.le_wp mode n (by simpa using hinv)
      rw [wp_circuit_eq] at h1
      apply cwp_monotone (f init x) _ mode n h1
      intro acc' mode' m hinv'
      have h2 := (htl acc').le_wp mode' m hinv'
      rw [wp_circuit_eq] at h2
      have hlen : offset + 1 + xs.length = offset + (x :: xs).length := by simp; omega
      simpa only [hlen] using h2

/-- Index-indexed loop-invariant `@[spec]` rule for `Circuit.foldList`. -/
@[spec] theorem foldList_spec (init : β) (xs : List α) (f : β → α → Circuit F H β)
    (Inv : Nat → β → CMode F H → Nat → Prop)
    (post : β → CMode F H → Nat → Prop) (eposts : Std.WP.EStackEnd)
    (hstep : ∀ (i : Nat) (hi : i < xs.length) (acc : β),
      Std.WP.Triple (f acc xs[i]) (Inv i acc) (fun acc' => Inv (i + 1) acc') eposts)
    (hpost : ∀ out mode m, Inv xs.length out mode m → post out mode m) :
    Std.WP.Triple (Circuit.foldList init xs f) (Inv 0 init) post eposts := by
  have h := foldList_triple_aux xs init f Inv 0 eposts (by simpa using hstep)
  exact Std.WP.Triple.intro (Std.WP.Triple.entails_wp_of_post h (fun out mode m hi => hpost out mode m (by simpa using hi)))

/-- Index-indexed loop-invariant `@[spec]` rule for `Circuit.foldVec`. -/
@[spec] theorem foldVec_spec {k : Nat} (init : β) (xs : Vector α k) (f : β → α → Circuit F H β)
    (Inv : Nat → β → CMode F H → Nat → Prop)
    (post : β → CMode F H → Nat → Prop) (eposts : Std.WP.EStackEnd)
    (hstep : ∀ (i : Nat) (hi : i < k) (acc : β),
      Std.WP.Triple (f acc xs[i]) (Inv i acc) (fun acc' => Inv (i + 1) acc') eposts)
    (hpost : ∀ out mode m, Inv k out mode m → post out mode m) :
    Std.WP.Triple (Circuit.foldVec init xs f) (Inv 0 init) post eposts := by
  unfold Circuit.foldVec
  apply foldList_spec init xs.toList f Inv post eposts
  · intro i hi acc
    have hik : i < k := by simpa using hi
    have hget : xs.toList[i] = xs[i] := by simp
    rw [hget]
    exact hstep i hik acc
  · intro out mode m hi
    exact hpost out mode m (by simpa using hi)

/-- Index-indexed loop-invariant `@[spec]` rule for `Circuit.foldFin`. -/
@[spec] theorem foldFin_spec (k : Nat) (init : β) (f : β → Fin k → Circuit F H β)
    (Inv : Nat → β → CMode F H → Nat → Prop)
    (post : β → CMode F H → Nat → Prop) (eposts : Std.WP.EStackEnd)
    (hstep : ∀ (i : Nat) (hi : i < k) (acc : β),
      Std.WP.Triple (f acc ⟨i, hi⟩) (Inv i acc) (fun acc' => Inv (i + 1) acc') eposts)
    (hpost : ∀ out mode m, Inv k out mode m → post out mode m) :
    Std.WP.Triple (Circuit.foldFin k init f) (Inv 0 init) post eposts := by
  unfold Circuit.foldFin
  apply foldList_spec init (List.finRange k) f Inv post eposts
  · intro i hi acc
    have hik : i < k := by simpa using hi
    have hget : (List.finRange k)[i] = ⟨i, hik⟩ := by simp
    rw [hget]
    exact hstep i hik acc
  · intro out mode m hi
    exact hpost out mode m (by simpa using hi)

/-- Helper: inductive core for `mapList` with an index-and-prefix-indexed invariant
`Inv : Nat → List β → CMode F H → Nat → Prop`. -/
private theorem mapList_triple_aux (xs : List α) (f : α → Circuit F H β)
    (Inv : Nat → List β → CMode F H → Nat → Prop) (pref : List β) (eposts : Std.WP.EStackEnd)
    (hstep : ∀ (i : Nat) (hi : i < xs.length) (acc : List β),
      acc.length = pref.length + i →
      Std.WP.Triple (f xs[i]) (Inv (pref.length + i) acc)
        (fun y => Inv (pref.length + i + 1) (acc ++ [y])) eposts) :
    Std.WP.Triple (Circuit.mapList xs f) (Inv pref.length pref)
      (fun ys => Inv (pref.length + xs.length) (pref ++ ys)) eposts := by
  induction xs generalizing pref with
  | nil =>
      constructor
      intro mode n hinv
      rw [wp_circuit_eq]
      dsimp only [Circuit.mapList]
      rw [cwp_pure_eq]
      simpa using hinv
  | cons x xs ih =>
      have hhd := hstep 0 (by simp) pref (by simp)
      constructor
      intro mode n hinv
      rw [wp_circuit_eq]
      change cwp (f x >>= fun y => Circuit.mapList xs f >>= fun ys => pure (y :: ys))
        (fun ys => Inv (pref.length + (x :: xs).length) (pref ++ ys)) mode n
      apply cwp_bind_le
      have h1 := hhd.le_wp mode n (by simpa using hinv)
      rw [wp_circuit_eq] at h1
      apply cwp_monotone (f x) _ mode n h1
      intro y mode' m hinv'
      apply cwp_bind_le
      have htl := ih (pref ++ [y]) fun i hi acc hlen => by
        have h := hstep (i + 1) (by simp; omega) acc (by simp at hlen ⊢; omega)
        have heq : pref.length + (i + 1) = (pref ++ [y]).length + i := by simp; omega
        simpa only [heq, List.getElem_cons_succ] using h
      have h2 := htl.le_wp mode' m (by simpa using hinv')
      rw [wp_circuit_eq] at h2
      apply cwp_monotone (Circuit.mapList xs f) _ mode' m h2
      intro ys mode'' m' hinv''
      rw [cwp_pure_eq]
      have hlen : (pref ++ [y]).length + xs.length = pref.length + (x :: xs).length := by
        simp; omega
      have happ : pref ++ [y] ++ ys = pref ++ (y :: ys) := by simp
      simpa only [hlen, happ] using hinv''

/-- Index-and-prefix-indexed loop-invariant `@[spec]` rule for `Circuit.mapList`. -/
@[spec] theorem mapList_spec (xs : List α) (f : α → Circuit F H β)
    (Inv : Nat → List β → CMode F H → Nat → Prop)
    (post : List β → CMode F H → Nat → Prop) (eposts : Std.WP.EStackEnd)
    (hstep : ∀ (i : Nat) (hi : i < xs.length) (acc : List β),
      acc.length = i →
      Std.WP.Triple (f xs[i]) (Inv i acc) (fun y => Inv (i + 1) (acc ++ [y])) eposts)
    (hpost : ∀ ys mode m, Inv xs.length ys mode m → post ys mode m) :
    Std.WP.Triple (Circuit.mapList xs f) (Inv 0 []) post eposts := by
  have h := mapList_triple_aux xs f Inv [] eposts (by simpa using hstep)
  exact Std.WP.Triple.intro (Std.WP.Triple.entails_wp_of_post h (fun ys mode m hi => hpost ys mode m (by simpa using hi)))

/-- Index-and-prefix-indexed loop-invariant `@[spec]` rule for `Circuit.mapVec`. -/
@[spec] theorem mapVec_spec {k : Nat} (xs : Vector α k) (f : α → Circuit F H β)
    (Inv : Nat → List β → CMode F H → Nat → Prop)
    (post : Vector β k → CMode F H → Nat → Prop) (eposts : Std.WP.EStackEnd)
    (hstep : ∀ (i : Nat) (hi : i < k) (acc : List β),
      acc.length = i →
      Std.WP.Triple (f xs[i]) (Inv i acc) (fun y => Inv (i + 1) (acc ++ [y])) eposts)
    (hpost : ∀ (ys : Vector β k) mode m, Inv k ys.toList mode m → post ys mode m) :
    Std.WP.Triple (Circuit.mapVec xs f) (Inv 0 []) post eposts := by
  have hlist := mapList_spec xs.toList f Inv
    (fun ys mode m => Inv k ys mode m) eposts
    (fun i hi acc hlen => by
      have hik : i < k := by simpa using hi
      have hget : xs.toList[i] = xs[i] := by simp
      rw [hget]
      exact hstep i hik acc hlen)
    (fun ys mode m hi => by simpa using hi)
  constructor
  intro mode n hinv
  have h1 := hlist.le_wp mode n hinv
  rw [wp_circuit_eq] at h1 ⊢
  dsimp only [cwp] at h1 ⊢
  have hsz : (Circuit.mapVec xs f).size n = (Circuit.mapList xs.toList f).size n := by
    simp [Circuit.size]
  cases mode with
  | sound env =>
      intro hc
      simp only [Circuit.ops_mapVec] at hc
      rw [hsz]
      exact hpost _ _ _ (by simpa only [Circuit.toList_output_mapVec] using h1 hc)
  | complete h env =>
      intro hh
      simp only [Circuit.ops_mapVec] at hh ⊢
      obtain ⟨hc, hp⟩ := h1 hh
      rw [hsz]
      exact ⟨hc, hpost _ _ _ (by simpa only [Circuit.toList_output_mapVec] using hp)⟩
  | causal b =>
      cases b with
      | false =>
          dsimp only [cwp] at h1 ⊢
          simp only [Circuit.ops_mapVec]
          rw [hsz]
          exact ⟨h1.1, hpost _ _ _ (by simpa only [Circuit.toList_output_mapVec] using h1.2)⟩
      | true =>
          dsimp only [cwp] at h1 ⊢
          simp only [Circuit.ops_mapVec]
          rw [hsz]
          exact ⟨h1.1, h1.2.1,
            hpost _ _ _ (by simpa only [Circuit.toList_output_mapVec] using h1.2.2)⟩

end CollectionSpecs

/-! ## Generic Shape Traversal Specs (`LawfulShapeOps`, `assertShapeEq`, `condAssertShapeEq`, `selectShape`) -/

section ShapeSpecs

/-- `cwp` traversal laws for a `ShapeOps S` container: certifies that `ShapeOps.forZip` and
`ShapeOps.zipWith` lift pointwise `Std.WP.Triple` wire specs to the whole container `S`. -/
class LawfulShapeOps (S : Type → Type) [Shape S] [AllWires S] [ShapeOps S] : Prop where
  forZip_triple :
    ∀ {F H : Type} [PrimeField F]
      (f : Lin F → Lin F → Circuit F H Unit)
      (P Q : Lin F → Lin F → CMode F H → Nat → Prop)
      (_hPmono : ∀ x y mode n m, n ≤ m → P x y mode n → P x y mode m)
      (_hQmono : ∀ x y mode n m, n ≤ m → Q x y mode n → Q x y mode m)
      (_hstep : ∀ x y (post : Unit → CMode F H → Nat → Prop) (eposts : Std.WP.EStackEnd),
        Std.WP.Triple (f x y)
          (fun mode n => P x y mode n ∧ ∀ m, n ≤ m → Q x y mode m → post () mode m)
          post eposts)
      (a b : S (Lin F)) (post : Unit → CMode F H → Nat → Prop) (eposts : Std.WP.EStackEnd),
      Std.WP.Triple (ShapeOps.forZip f a b)
        (fun mode n =>
          ShapeOps.rel (fun x y => P x y mode n) a b ∧
          ∀ m, n ≤ m → ShapeOps.rel (fun x y => Q x y mode m) a b → post () mode m)
        post eposts
  zipWith_triple :
    ∀ {F H : Type} [PrimeField F]
      (f : Lin F → Lin F → Circuit F H (Lin F))
      (P : Lin F → Lin F → CMode F H → Nat → Prop)
      (R1 R2 : Lin F → Lin F → CMode F H → Nat → Prop)
      (Rout : Lin F → CMode F H → Nat → Prop)
      (_hPmono : ∀ x y mode n m, n ≤ m → P x y mode n → P x y mode m)
      (_hR1mono : ∀ x z mode n m, n ≤ m → R1 x z mode n → R1 x z mode m)
      (_hR2mono : ∀ y z mode n m, n ≤ m → R2 y z mode n → R2 y z mode m)
      (_hRoutmono : ∀ z mode n m, n ≤ m → Rout z mode n → Rout z mode m)
      (_hstep : ∀ x y (post : Lin F → CMode F H → Nat → Prop) (eposts : Std.WP.EStackEnd),
        Std.WP.Triple (f x y)
          (fun mode n =>
            P x y mode n ∧
            ∀ z m, n ≤ m → R1 x z mode m → R2 y z mode m → Rout z mode m → post z mode m)
          post eposts)
      (a b : S (Lin F)) (post : S (Lin F) → CMode F H → Nat → Prop) (eposts : Std.WP.EStackEnd),
      Std.WP.Triple (ShapeOps.zipWith f a b)
        (fun mode n =>
          ShapeOps.rel (fun x y => P x y mode n) a b ∧
          ∀ out m, n ≤ m →
            ShapeOps.rel (fun x z => R1 x z mode m) a out →
            ShapeOps.rel (fun y z => R2 y z mode m) b out →
            AllWires.all (fun z => Rout z mode m) out →
            post out mode m)
        post eposts

/-- Extract a `cwp` proof directly from a `Std.WP.Triple`. -/
private theorem triple_le_cwp {F H α : Type} [PrimeField F]
    {c : Circuit F H α} {P : CMode F H → Nat → Prop} {Q : α → CMode F H → Nat → Prop}
    {eposts : Std.WP.EStackEnd} (ht : Std.WP.Triple c P Q eposts)
    (mode : CMode F H) (n : Nat) (hp : P mode n) : cwp c Q mode n := by
  have h := ht.le_wp mode n hp
  rw [wp_circuit_eq] at h
  exact h

/-- Helper: sequence two `forZip`-style triples sequentially. -/
private theorem seq_forZip_helper {F H : Type} [PrimeField F]
    {c₁ c₂ : Circuit F H Unit} {P₁ P₂ Q₁ Q₂ : CMode F H → Nat → Prop}
    (hP₂mono : ∀ mode n m, n ≤ m → P₂ mode n → P₂ mode m)
    (hQ₁mono : ∀ mode n m, n ≤ m → Q₁ mode n → Q₁ mode m)
    (hc₁ : ∀ post eposts, Std.WP.Triple c₁
      (fun mode n => P₁ mode n ∧ ∀ m, n ≤ m → Q₁ mode m → post () mode m) post eposts)
    (hc₂ : ∀ post eposts, Std.WP.Triple c₂
      (fun mode n => P₂ mode n ∧ ∀ m, n ≤ m → Q₂ mode m → post () mode m) post eposts)
    (post : Unit → CMode F H → Nat → Prop) (eposts : Std.WP.EStackEnd) :
    Std.WP.Triple (do c₁; c₂)
      (fun mode n => (P₁ mode n ∧ P₂ mode n) ∧ ∀ m, n ≤ m → (Q₁ mode m ∧ Q₂ mode m) → post () mode m)
      post eposts := by
  constructor
  intro mode n ⟨⟨hp1, hp2⟩, hcont⟩
  rw [wp_circuit_eq]
  change cwp (c₁ >>= fun _ => c₂) post mode n
  apply cwp_bind_le
  exact triple_le_cwp (hc₁ (fun _ => cwp c₂ post) eposts) mode n
    ⟨hp1, fun m hnm hq1 =>
      triple_le_cwp (hc₂ post eposts) mode m
        ⟨hP₂mono mode n m hnm hp2, fun m' hmm' hq2 =>
          hcont m' (Nat.le_trans hnm hmm') ⟨hQ₁mono mode m m' hmm' hq1, hq2⟩⟩⟩

/-- Helper: sequence two `zipWith`-style triples and combine their results via `mk`. -/
private theorem seq_zipWith_helper {F H α β γ : Type} [PrimeField F]
    {c₁ : Circuit F H α} {c₂ : Circuit F H β} (mk : α → β → γ)
    {P₁ P₂ : CMode F H → Nat → Prop}
    {Q₁ : α → CMode F H → Nat → Prop} {Q₂ : β → CMode F H → Nat → Prop}
    (hP₂mono : ∀ mode n m, n ≤ m → P₂ mode n → P₂ mode m)
    (hQ₁mono : ∀ a mode n m, n ≤ m → Q₁ a mode n → Q₁ a mode m)
    (hc₁ : ∀ post eposts, Std.WP.Triple c₁
      (fun mode n => P₁ mode n ∧ ∀ a m, n ≤ m → Q₁ a mode m → post a mode m) post eposts)
    (hc₂ : ∀ post eposts, Std.WP.Triple c₂
      (fun mode n => P₂ mode n ∧ ∀ b m, n ≤ m → Q₂ b mode m → post b mode m) post eposts)
    (post : γ → CMode F H → Nat → Prop) (eposts : Std.WP.EStackEnd) :
    Std.WP.Triple (do let a ← c₁; let b ← c₂; pure (mk a b))
      (fun mode n =>
        (P₁ mode n ∧ P₂ mode n) ∧
        ∀ a b m, n ≤ m → Q₁ a mode m → Q₂ b mode m → post (mk a b) mode m)
      post eposts := by
  constructor
  intro mode n ⟨⟨hp1, hp2⟩, hcont⟩
  rw [wp_circuit_eq]
  change cwp (c₁ >>= fun a => c₂ >>= fun b => pure (mk a b)) post mode n
  apply cwp_bind_le
  refine triple_le_cwp (hc₁ _ eposts) mode n ⟨hp1, fun a m hnm hq1 => ?_⟩
  apply cwp_bind_le
  refine triple_le_cwp (hc₂ _ eposts) mode m ⟨hP₂mono mode n m hnm hp2, fun b m' hmm' hq2 => ?_⟩
  rw [cwp_pure_eq]
  exact hcont a b m' (Nat.le_trans hnm hmm') (hQ₁mono a mode m m' hmm' hq1) hq2

instance : LawfulShapeOps Single where
  forZip_triple _ _ _ _ _ hstep a b post eposts := hstep a b post eposts
  zipWith_triple _ _ _ _ _ _ _ _ _ hstep a b post eposts := hstep a b post eposts

instance : LawfulShapeOps UnitShape where
  forZip_triple _ _ _ _ _ _ _ _ post _ := by
    constructor
    intro mode n ⟨_, hcont⟩
    rw [wp_circuit_eq]
    dsimp only [ShapeOps.forZip]
    rw [cwp_pure_eq]
    exact hcont n (Nat.le_refl n) trivial
  zipWith_triple _ _ _ _ _ _ _ _ _ _ _ _ post _ := by
    constructor
    intro mode n ⟨_, hcont⟩
    rw [wp_circuit_eq]
    dsimp only [ShapeOps.zipWith]
    rw [cwp_pure_eq]
    exact hcont () n (Nat.le_refl n) trivial trivial trivial

instance {S T : Type → Type} [Shape S] [Shape T] [AllWires S] [AllWires T]
    [ShapeOps S] [ShapeOps T] [LawfulShapeOps S] [LawfulShapeOps T] :
    LawfulShapeOps (Both S T) where
  forZip_triple f P Q hPmono hQmono hstep a b post eposts :=
    seq_forZip_helper
      (fun mode n m hnm h => ShapeOps.rel_mono (fun x y hp => hPmono x y mode n m hnm hp) h)
      (fun mode n m hnm h => ShapeOps.rel_mono (fun x y hq => hQmono x y mode n m hnm hq) h)
      (LawfulShapeOps.forZip_triple f P Q hPmono hQmono hstep a.1 b.1)
      (LawfulShapeOps.forZip_triple f P Q hPmono hQmono hstep a.2 b.2)
      post eposts
  zipWith_triple f P R1 R2 Rout hPmono hR1mono hR2mono hRoutmono hstep a b post eposts := by
    have h := seq_zipWith_helper (α := S (Lin _)) (β := T (Lin _)) Prod.mk
      (P₁ := fun mode n => ShapeOps.rel (fun x y => P x y mode n) a.1 b.1)
      (P₂ := fun mode n => ShapeOps.rel (fun x y => P x y mode n) a.2 b.2)
      (Q₁ := fun out mode m =>
        ShapeOps.rel (fun x z => R1 x z mode m) a.1 out ∧
        ShapeOps.rel (fun y z => R2 y z mode m) b.1 out ∧
        AllWires.all (fun z => Rout z mode m) out)
      (Q₂ := fun out mode m =>
        ShapeOps.rel (fun x z => R1 x z mode m) a.2 out ∧
        ShapeOps.rel (fun y z => R2 y z mode m) b.2 out ∧
        AllWires.all (fun z => Rout z mode m) out)
      (fun mode n m hnm h => ShapeOps.rel_mono (fun x y hp => hPmono x y mode n m hnm hp) h)
      (fun out mode n m hnm ⟨h1, h2, h3⟩ =>
        ⟨ShapeOps.rel_mono (fun x z hr => hR1mono x z mode n m hnm hr) h1,
         ShapeOps.rel_mono (fun y z hr => hR2mono y z mode n m hnm hr) h2,
         LawfulShape.all_mono (fun z hr => hRoutmono z mode n m hnm hr) h3⟩)
      (fun post' eposts' => by
        have ht := LawfulShapeOps.zipWith_triple f P R1 R2 Rout hPmono hR1mono hR2mono hRoutmono
          hstep a.1 b.1 post' eposts'
        exact Std.WP.Triple.intro (Std.WP.Triple.entails_wp_of_pre ht
          (fun mode n ⟨hp, hc⟩ => ⟨hp, fun out m hnm h1 h2 h3 => hc out m hnm ⟨h1, h2, h3⟩⟩)))
      (fun post' eposts' => by
        have ht := LawfulShapeOps.zipWith_triple f P R1 R2 Rout hPmono hR1mono hR2mono hRoutmono
          hstep a.2 b.2 post' eposts'
        exact Std.WP.Triple.intro (Std.WP.Triple.entails_wp_of_pre ht
          (fun mode n ⟨hp, hc⟩ => ⟨hp, fun out m hnm h1 h2 h3 => hc out m hnm ⟨h1, h2, h3⟩⟩)))
      post eposts
    exact Std.WP.Triple.intro (Std.WP.Triple.entails_wp_of_pre h
      (fun mode n ⟨hp, hc⟩ => ⟨hp, fun r1 r2 m hnm ⟨h11, h12, h13⟩ ⟨h21, h22, h23⟩ =>
        hc (r1, r2) m hnm ⟨h11, h21⟩ ⟨h12, h22⟩ ⟨h13, h23⟩⟩))

instance {S : Type → Type} [Shape S] [AllWires S] [ShapeOps S] [LawfulShapeOps S] {k : Nat} :
    LawfulShapeOps (VecOf S k) where
  forZip_triple := fun {F H} _ f P Q hPmono hQmono hstep a b post eposts => by
    constructor
    intro mode n ⟨hpre, hcont⟩
    let Inv : Nat → CMode F H → Nat → Prop := fun i mode' m =>
      mode' = mode ∧ n ≤ m ∧
      (∀ (j : Nat) (hj : j < i), ∀ (hjk : j < k),
        ShapeOps.rel (fun x y => Q x y mode m) a[j] b[j])
    have hloop := forFin_spec k (fun i : Fin k => ShapeOps.forZip f a[i.1] b[i.1]) Inv post eposts
      (fun i hi => by
        have ht := LawfulShapeOps.forZip_triple f P Q hPmono hQmono hstep a[i] b[i]
          (fun _ => Inv (i + 1)) eposts
        refine Std.WP.Triple.intro (Std.WP.Triple.entails_wp_of_pre ht ?_)
        intro mode' m hinv
        rcases hinv with ⟨rfl, hnm, hdone⟩
        refine ⟨ShapeOps.rel_mono (fun x y hp => hPmono x y mode' n m hnm hp) (hpre i hi),
          fun m' hmm' hqi => ⟨rfl, Nat.le_trans hnm hmm', fun j hj hjk => ?_⟩⟩
        by_cases hji : j < i
        · exact ShapeOps.rel_mono (fun x y hq => hQmono x y mode' m m' hmm' hq) (hdone j hji hjk)
        · have hjeq : j = i := by omega
          subst hjeq
          exact hqi)
      (fun mode' m hinv => by
        rcases hinv with ⟨rfl, hnm, hdone⟩
        exact hcont m hnm (fun j hj => hdone j hj hj))
    exact hloop.le_wp mode n ⟨rfl, Nat.le_refl n, fun _ hj => by omega⟩
  zipWith_triple := fun {F H} _ f P R1 R2 Rout hPmono hR1mono hR2mono hRoutmono hstep a b post eposts => by
    constructor
    intro mode n ⟨hpre, hcont⟩
    let pairs := Vector.ofFn fun i : Fin k => (a[i.1], b[i.1])
    let Inv : Nat → List (S (Lin F)) → CMode F H → Nat → Prop := fun i acc mode' m =>
      mode' = mode ∧ n ≤ m ∧ acc.length = i ∧
      ∀ (j : Nat) (hj : j < i) (hjk : j < k) (hja : j < acc.length),
        ShapeOps.rel (fun x z => R1 x z mode m) a[j] acc[j] ∧
        ShapeOps.rel (fun y z => R2 y z mode m) b[j] acc[j] ∧
        AllWires.all (fun z => Rout z mode m) acc[j]
    have hloop := mapVec_spec pairs (fun pq => ShapeOps.zipWith f pq.1 pq.2) Inv post eposts
      (fun i hi acc hlen => by
        have hpair : pairs[i] = (a[i], b[i]) := by simp [pairs]
        rw [hpair]
        have ht := LawfulShapeOps.zipWith_triple f P R1 R2 Rout hPmono hR1mono hR2mono hRoutmono
          hstep a[i] b[i] (fun y => Inv (i + 1) (acc ++ [y])) eposts
        refine Std.WP.Triple.intro (Std.WP.Triple.entails_wp_of_pre ht ?_)
        intro mode' m hinv
        rcases hinv with ⟨rfl, hnm, haccLen, hdone⟩
        refine ⟨ShapeOps.rel_mono (fun x y hp => hPmono x y mode' n m hnm hp) (hpre i hi),
          fun y m' hmm' hr1 hr2 hrout =>
            ⟨rfl, Nat.le_trans hnm hmm', by simp [haccLen], fun j hj hjk hja => ?_⟩⟩
        by_cases hji : j < i
        · have hja0 : j < acc.length := by omega
          have hget : (acc ++ [y])[j] = acc[j] := List.getElem_append_left hja0
          rw [hget]
          have ⟨d1, d2, d3⟩ := hdone j hji hjk hja0
          exact ⟨ShapeOps.rel_mono (fun x z hr => hR1mono x z mode' m m' hmm' hr) d1,
                 ShapeOps.rel_mono (fun y z hr => hR2mono y z mode' m m' hmm' hr) d2,
                 LawfulShape.all_mono (fun z hr => hRoutmono z mode' m m' hmm' hr) d3⟩
        · have hjeq : j = i := by omega
          subst hjeq
          have hget : (acc ++ [y])[j] = y := by
            rw [List.getElem_append_right (by omega)]
            simp [haccLen]
          rw [hget]
          exact ⟨hr1, hr2, hrout⟩)
      (fun ys mode' m hinv => by
        rcases hinv with ⟨rfl, hnm, _, hdone⟩
        apply hcont ys m hnm
        · intro j hj
          have hget : ys.toList[j]'(by simp [hj]) = ys[j] := by simp
          exact hget ▸ (hdone j hj hj (by simp [hj])).1
        · intro j hj
          have hget : ys.toList[j]'(by simp [hj]) = ys[j] := by simp
          exact hget ▸ (hdone j hj hj (by simp [hj])).2.1
        · intro j hj
          have hget : ys.toList[j]'(by simp [hj]) = ys[j] := by simp
          exact hget ▸ (hdone j hj hj (by simp [hj])).2.2)
    exact hloop.le_wp mode n ⟨rfl, Nat.le_refl n, rfl, fun _ hj => by omega⟩

instance : LawfulShapeOps Ptr where
  forZip_triple f P Q hPmono hQmono hstep a b post eposts :=
    seq_forZip_helper
      (fun mode n m hnm hp => hPmono _ _ mode n m hnm hp)
      (fun mode n m hnm hq => hQmono _ _ mode n m hnm hq)
      (hstep a.tag b.tag) (hstep a.hash b.hash) post eposts
  zipWith_triple f P R1 R2 Rout hPmono hR1mono hR2mono hRoutmono hstep a b post eposts := by
    have h := seq_zipWith_helper Ptr.mk
      (P₁ := fun mode n => P a.tag b.tag mode n)
      (P₂ := fun mode n => P a.hash b.hash mode n)
      (Q₁ := fun z mode m => R1 a.tag z mode m ∧ R2 b.tag z mode m ∧ Rout z mode m)
      (Q₂ := fun z mode m => R1 a.hash z mode m ∧ R2 b.hash z mode m ∧ Rout z mode m)
      (fun mode n m hnm hp => hPmono _ _ mode n m hnm hp)
      (fun z mode n m hnm ⟨h1, h2, h3⟩ =>
        ⟨hR1mono _ _ mode n m hnm h1, hR2mono _ _ mode n m hnm h2, hRoutmono _ mode n m hnm h3⟩)
      (fun post' eposts' => Std.WP.Triple.intro (Std.WP.Triple.entails_wp_of_pre
        (hstep a.tag b.tag post' eposts')
        (fun mode n ⟨hp, hc⟩ => ⟨hp, fun z m hnm h1 h2 h3 => hc z m hnm ⟨h1, h2, h3⟩⟩)))
      (fun post' eposts' => Std.WP.Triple.intro (Std.WP.Triple.entails_wp_of_pre
        (hstep a.hash b.hash post' eposts')
        (fun mode n ⟨hp, hc⟩ => ⟨hp, fun z m hnm h1 h2 h3 => hc z m hnm ⟨h1, h2, h3⟩⟩)))
      post eposts
    exact Std.WP.Triple.intro (Std.WP.Triple.entails_wp_of_pre h
      (fun mode n ⟨hp, hc⟩ => ⟨hp, fun t h' m hnm ⟨h11, h12, h13⟩ ⟨h21, h22, h23⟩ =>
        hc ⟨t, h'⟩ m hnm ⟨h11, h21⟩ ⟨h12, h22⟩ ⟨h13, h23⟩⟩))

instance : LawfulShapeOps CurvePoint where
  forZip_triple f P Q hPmono hQmono hstep a b post eposts := by
    have h23 := seq_forZip_helper
      (fun mode n m hnm hp => hPmono _ _ mode n m hnm hp)
      (fun mode n m hnm hq => hQmono _ _ mode n m hnm hq)
      (hstep a.y b.y) (hstep a.isInf b.isInf)
    exact seq_forZip_helper
      (fun mode n m hnm ⟨hp1, hp2⟩ => ⟨hPmono _ _ mode n m hnm hp1, hPmono _ _ mode n m hnm hp2⟩)
      (fun mode n m hnm hq => hQmono _ _ mode n m hnm hq)
      (hstep a.x b.x) h23 post eposts
  zipWith_triple f P R1 R2 Rout hPmono hR1mono hR2mono hRoutmono hstep a b post eposts := by
    constructor
    intro mode n ⟨⟨hpx, hpy, hpz⟩, hcont⟩
    rw [wp_circuit_eq]
    change cwp (f a.x b.x >>= fun x => f a.y b.y >>= fun y => f a.isInf b.isInf >>= fun z =>
      pure (CurvePoint.mk x y z)) post mode n
    apply cwp_bind_le
    refine triple_le_cwp (hstep a.x b.x _ eposts) mode n ⟨hpx, fun rx m1 h1 hr1x hr2x hrx => ?_⟩
    apply cwp_bind_le
    refine triple_le_cwp (hstep a.y b.y _ eposts) mode m1
      ⟨hPmono _ _ mode n m1 h1 hpy, fun ry m2 h2 hr1y hr2y hry => ?_⟩
    apply cwp_bind_le
    refine triple_le_cwp (hstep a.isInf b.isInf _ eposts) mode m2
      ⟨hPmono _ _ mode n m2 (Nat.le_trans h1 h2) hpz, fun rz m3 h3 hr1z hr2z hrz => ?_⟩
    rw [cwp_pure_eq]
    have h13 : m1 ≤ m3 := Nat.le_trans h2 h3
    exact hcont ⟨rx, ry, rz⟩ m3 (Nat.le_trans h1 h13)
      ⟨hR1mono _ _ mode m1 m3 h13 hr1x, hR1mono _ _ mode m2 m3 h3 hr1y, hr1z⟩
      ⟨hR2mono _ _ mode m1 m3 h13 hr2x, hR2mono _ _ mode m2 m3 h3 hr2y, hr2z⟩
      ⟨hRoutmono _ mode m1 m3 h13 hrx, hRoutmono _ mode m2 m3 h3 hry, hrz⟩

instance {k : Nat} : LawfulShapeOps (Limbs k) where
  forZip_triple f P Q hPmono hQmono hstep a b post eposts :=
    LawfulShapeOps.forZip_triple (S := Vec k) f P Q hPmono hQmono hstep a.limbs b.limbs post eposts
  zipWith_triple f P R1 R2 Rout hPmono hR1mono hR2mono hRoutmono hstep a b post eposts := by
    constructor
    intro mode n ⟨hp, hcont⟩
    rw [wp_circuit_eq]
    change cwp (ShapeOps.zipWith (S := Vec k) f a.limbs b.limbs >>= fun ls => pure ⟨ls⟩) post mode n
    apply cwp_bind_le
    refine triple_le_cwp (LawfulShapeOps.zipWith_triple (S := Vec k) f P R1 R2 Rout hPmono hR1mono
      hR2mono hRoutmono hstep a.limbs b.limbs _ eposts) mode n ⟨hp, fun ls m hnm h1 h2 h3 => ?_⟩
    rw [cwp_pure_eq]
    exact hcont ⟨ls⟩ m hnm h1 h2 h3

instance : LawfulShapeOps R1CSInstance where
  forZip_triple f P Q hPmono hQmono hstep a b post eposts :=
    seq_forZip_helper
      (fun mode n m hnm hp => hPmono _ _ mode n m hnm hp)
      (fun mode n m hnm hq => ShapeOps.rel_mono (fun x y h => hQmono x y mode n m hnm h) hq)
      (LawfulShapeOps.forZip_triple f P Q hPmono hQmono hstep a.commW b.commW)
      (hstep a.x b.x) post eposts
  zipWith_triple f P R1 R2 Rout hPmono hR1mono hR2mono hRoutmono hstep a b post eposts := by
    constructor
    intro mode n ⟨⟨hpw, hpx⟩, hcont⟩
    rw [wp_circuit_eq]
    change cwp (ShapeOps.zipWith f a.commW b.commW >>= fun cw => f a.x b.x >>= fun x =>
      pure (R1CSInstance.mk cw x)) post mode n
    apply cwp_bind_le
    refine triple_le_cwp (LawfulShapeOps.zipWith_triple f P R1 R2 Rout hPmono hR1mono hR2mono
      hRoutmono hstep a.commW b.commW _ eposts) mode n ⟨hpw, fun cw m1 h1 h1w h2w h3w => ?_⟩
    apply cwp_bind_le
    refine triple_le_cwp (hstep a.x b.x _ eposts) mode m1
      ⟨hPmono _ _ mode n m1 h1 hpx, fun rx m2 h2 h1x h2x h3x => ?_⟩
    rw [cwp_pure_eq]
    exact hcont ⟨cw, rx⟩ m2 (Nat.le_trans h1 h2)
      ⟨ShapeOps.rel_mono (fun x z h => hR1mono x z mode m1 m2 h2 h) h1w, h1x⟩
      ⟨ShapeOps.rel_mono (fun y z h => hR2mono y z mode m1 m2 h2 h) h2w, h2x⟩
      ⟨LawfulShape.all_mono (fun z h => hRoutmono z mode m1 m2 h2 h) h3w, h3x⟩

instance : LawfulShapeOps RelaxedR1CSInstance where
  forZip_triple f P Q hPmono hQmono hstep a b post eposts := by
    have h34 := seq_forZip_helper
      (fun mode n m hnm hp => hPmono _ _ mode n m hnm hp)
      (fun mode n m hnm hq => hQmono _ _ mode n m hnm hq)
      (hstep a.u b.u) (hstep a.x b.x)
    have h234 := seq_forZip_helper
      (fun mode n m hnm ⟨hp1, hp2⟩ => ⟨hPmono _ _ mode n m hnm hp1, hPmono _ _ mode n m hnm hp2⟩)
      (fun mode n m hnm hq => ShapeOps.rel_mono (fun x y h => hQmono x y mode n m hnm h) hq)
      (LawfulShapeOps.forZip_triple f P Q hPmono hQmono hstep a.commE b.commE) h34
    exact seq_forZip_helper
      (fun mode n m hnm ⟨hpe, hpu, hpx⟩ =>
        ⟨ShapeOps.rel_mono (fun x y h => hPmono x y mode n m hnm h) hpe,
         hPmono _ _ mode n m hnm hpu, hPmono _ _ mode n m hnm hpx⟩)
      (fun mode n m hnm hq => ShapeOps.rel_mono (fun x y h => hQmono x y mode n m hnm h) hq)
      (LawfulShapeOps.forZip_triple f P Q hPmono hQmono hstep a.commW b.commW) h234 post eposts
  zipWith_triple f P R1 R2 Rout hPmono hR1mono hR2mono hRoutmono hstep a b post eposts := by
    constructor
    intro mode n ⟨⟨hpw, hpe, hpu, hpx⟩, hcont⟩
    rw [wp_circuit_eq]
    change cwp (ShapeOps.zipWith f a.commW b.commW >>= fun cw =>
      ShapeOps.zipWith f a.commE b.commE >>= fun ce =>
      f a.u b.u >>= fun u => f a.x b.x >>= fun x =>
      pure (RelaxedR1CSInstance.mk cw ce u x)) post mode n
    apply cwp_bind_le
    refine triple_le_cwp (LawfulShapeOps.zipWith_triple f P R1 R2 Rout hPmono hR1mono hR2mono
      hRoutmono hstep a.commW b.commW _ eposts) mode n ⟨hpw, fun cw m1 h1 h1w h2w h3w => ?_⟩
    apply cwp_bind_le
    refine triple_le_cwp (LawfulShapeOps.zipWith_triple f P R1 R2 Rout hPmono hR1mono hR2mono
      hRoutmono hstep a.commE b.commE _ eposts) mode m1
      ⟨ShapeOps.rel_mono (fun x y h => hPmono x y mode n m1 h1 h) hpe,
       fun ce m2 h2 h1e h2e h3e => ?_⟩
    apply cwp_bind_le
    refine triple_le_cwp (hstep a.u b.u _ eposts) mode m2
      ⟨hPmono _ _ mode n m2 (Nat.le_trans h1 h2) hpu, fun ru m3 h3 h1u h2u h3u => ?_⟩
    apply cwp_bind_le
    refine triple_le_cwp (hstep a.x b.x _ eposts) mode m3
      ⟨hPmono _ _ mode n m3 (Nat.le_trans h1 (Nat.le_trans h2 h3)) hpx,
       fun rx m4 h4 h1x h2x h3x => ?_⟩
    rw [cwp_pure_eq]
    have h14 : m1 ≤ m4 := Nat.le_trans h2 (Nat.le_trans h3 h4)
    have h24 : m2 ≤ m4 := Nat.le_trans h3 h4
    exact hcont ⟨cw, ce, ru, rx⟩ m4 (Nat.le_trans h1 h14)
      ⟨ShapeOps.rel_mono (fun x z h => hR1mono x z mode m1 m4 h14 h) h1w,
       ShapeOps.rel_mono (fun x z h => hR1mono x z mode m2 m4 h24 h) h1e,
       hR1mono _ _ mode m3 m4 h4 h1u, h1x⟩
      ⟨ShapeOps.rel_mono (fun y z h => hR2mono y z mode m1 m4 h14 h) h2w,
       ShapeOps.rel_mono (fun y z h => hR2mono y z mode m2 m4 h24 h) h2e,
       hR2mono _ _ mode m3 m4 h4 h2u, h2x⟩
      ⟨LawfulShape.all_mono (fun z h => hRoutmono z mode m1 m4 h14 h) h3w,
       LawfulShape.all_mono (fun z h => hRoutmono z mode m2 m4 h24 h) h3e,
       hRoutmono _ mode m3 m4 h4 h3u, h3x⟩

instance {arity k : Nat} : LawfulShapeOps (CycleR1CSInstance arity k) where
  forZip_triple f P Q hPmono hQmono hstep a b post eposts :=
    seq_forZip_helper
      (fun mode n m hnm h =>
        ShapeOps.rel_mono (S := VecOf (Limbs k) arity) (fun x y hp => hPmono x y mode n m hnm hp) h)
      (fun mode n m hnm h => ShapeOps.rel_mono (fun x y hq => hQmono x y mode n m hnm hq) h)
      (LawfulShapeOps.forZip_triple f P Q hPmono hQmono hstep a.commW b.commW)
      (LawfulShapeOps.forZip_triple (S := VecOf (Limbs k) arity) f P Q hPmono hQmono hstep a.x b.x)
      post eposts
  zipWith_triple f P R1 R2 Rout hPmono hR1mono hR2mono hRoutmono hstep a b post eposts := by
    constructor
    intro mode n ⟨⟨hpw, hpx⟩, hcont⟩
    rw [wp_circuit_eq]
    change cwp (ShapeOps.zipWith f a.commW b.commW >>= fun cw =>
      ShapeOps.zipWith (S := VecOf (Limbs k) arity) f a.x b.x >>= fun x =>
      pure (CycleR1CSInstance.mk cw x)) post mode n
    apply cwp_bind_le
    refine triple_le_cwp (LawfulShapeOps.zipWith_triple f P R1 R2 Rout hPmono hR1mono hR2mono
      hRoutmono hstep a.commW b.commW _ eposts) mode n ⟨hpw, fun cw m1 h1 h1w h2w h3w => ?_⟩
    apply cwp_bind_le
    refine triple_le_cwp (LawfulShapeOps.zipWith_triple (S := VecOf (Limbs k) arity) f P R1 R2 Rout
      hPmono hR1mono hR2mono hRoutmono hstep a.x b.x _ eposts) mode m1
      ⟨ShapeOps.rel_mono (S := VecOf (Limbs k) arity) (fun x y h => hPmono x y mode n m1 h1 h) hpx,
       fun rx m2 h2 h1x h2x h3x => ?_⟩
    rw [cwp_pure_eq]
    exact hcont ⟨cw, rx⟩ m2 (Nat.le_trans h1 h2)
      ⟨ShapeOps.rel_mono (fun x z h => hR1mono x z mode m1 m2 h2 h) h1w, h1x⟩
      ⟨ShapeOps.rel_mono (fun y z h => hR2mono y z mode m1 m2 h2 h) h2w, h2x⟩
      ⟨LawfulShape.all_mono (fun z h => hRoutmono z mode m1 m2 h2 h) h3w, h3x⟩

instance {arity k : Nat} : LawfulShapeOps (CycleRelaxedR1CSInstance arity k) where
  forZip_triple f P Q hPmono hQmono hstep a b post eposts := by
    have h34 := seq_forZip_helper
      (fun mode n m hnm h =>
        ShapeOps.rel_mono (S := VecOf (Limbs k) arity) (fun x y hp => hPmono x y mode n m hnm hp) h)
      (fun mode n m hnm hq => hQmono _ _ mode n m hnm hq)
      (hstep a.u b.u)
      (LawfulShapeOps.forZip_triple (S := VecOf (Limbs k) arity) f P Q hPmono hQmono hstep a.x b.x)
    have h234 := seq_forZip_helper
      (fun mode n m hnm ⟨hpu, hpx⟩ =>
        ⟨hPmono _ _ mode n m hnm hpu,
         ShapeOps.rel_mono (S := VecOf (Limbs k) arity) (fun x y h => hPmono x y mode n m hnm h) hpx⟩)
      (fun mode n m hnm hq => ShapeOps.rel_mono (fun x y h => hQmono x y mode n m hnm h) hq)
      (LawfulShapeOps.forZip_triple f P Q hPmono hQmono hstep a.commE b.commE) h34
    exact seq_forZip_helper
      (fun mode n m hnm ⟨hpe, hpu, hpx⟩ =>
        ⟨ShapeOps.rel_mono (fun x y h => hPmono x y mode n m hnm h) hpe,
         hPmono _ _ mode n m hnm hpu,
         ShapeOps.rel_mono (S := VecOf (Limbs k) arity) (fun x y h => hPmono x y mode n m hnm h) hpx⟩)
      (fun mode n m hnm hq => ShapeOps.rel_mono (fun x y h => hQmono x y mode n m hnm h) hq)
      (LawfulShapeOps.forZip_triple f P Q hPmono hQmono hstep a.commW b.commW) h234 post eposts
  zipWith_triple f P R1 R2 Rout hPmono hR1mono hR2mono hRoutmono hstep a b post eposts := by
    constructor
    intro mode n ⟨⟨hpw, hpe, hpu, hpx⟩, hcont⟩
    rw [wp_circuit_eq]
    change cwp (ShapeOps.zipWith f a.commW b.commW >>= fun cw =>
      ShapeOps.zipWith f a.commE b.commE >>= fun ce =>
      f a.u b.u >>= fun u =>
      ShapeOps.zipWith (S := VecOf (Limbs k) arity) f a.x b.x >>= fun x =>
      pure (CycleRelaxedR1CSInstance.mk cw ce u x)) post mode n
    apply cwp_bind_le
    refine triple_le_cwp (LawfulShapeOps.zipWith_triple f P R1 R2 Rout hPmono hR1mono hR2mono
      hRoutmono hstep a.commW b.commW _ eposts) mode n ⟨hpw, fun cw m1 h1 h1w h2w h3w => ?_⟩
    apply cwp_bind_le
    refine triple_le_cwp (LawfulShapeOps.zipWith_triple f P R1 R2 Rout hPmono hR1mono hR2mono
      hRoutmono hstep a.commE b.commE _ eposts) mode m1
      ⟨ShapeOps.rel_mono (fun x y h => hPmono x y mode n m1 h1 h) hpe,
       fun ce m2 h2 h1e h2e h3e => ?_⟩
    apply cwp_bind_le
    refine triple_le_cwp (hstep a.u b.u _ eposts) mode m2
      ⟨hPmono _ _ mode n m2 (Nat.le_trans h1 h2) hpu, fun ru m3 h3 h1u h2u h3u => ?_⟩
    apply cwp_bind_le
    refine triple_le_cwp (LawfulShapeOps.zipWith_triple (S := VecOf (Limbs k) arity) f P R1 R2 Rout
      hPmono hR1mono hR2mono hRoutmono hstep a.x b.x _ eposts) mode m3
      ⟨ShapeOps.rel_mono (S := VecOf (Limbs k) arity)
         (fun x y h => hPmono x y mode n m3 (Nat.le_trans h1 (Nat.le_trans h2 h3)) h) hpx,
       fun rx m4 h4 h1x h2x h3x => ?_⟩
    rw [cwp_pure_eq]
    have h14 : m1 ≤ m4 := Nat.le_trans h2 (Nat.le_trans h3 h4)
    have h24 : m2 ≤ m4 := Nat.le_trans h3 h4
    exact hcont ⟨cw, ce, ru, rx⟩ m4 (Nat.le_trans h1 h14)
      ⟨ShapeOps.rel_mono (fun x z h => hR1mono x z mode m1 m4 h14 h) h1w,
       ShapeOps.rel_mono (fun x z h => hR1mono x z mode m2 m4 h24 h) h1e,
       hR1mono _ _ mode m3 m4 h4 h1u, h1x⟩
      ⟨ShapeOps.rel_mono (fun y z h => hR2mono y z mode m1 m4 h14 h) h2w,
       ShapeOps.rel_mono (fun y z h => hR2mono y z mode m2 m4 h24 h) h2e,
       hR2mono _ _ mode m3 m4 h4 h2u, h2x⟩
      ⟨LawfulShape.all_mono (fun z h => hRoutmono z mode m1 m4 h14 h) h3w,
       LawfulShape.all_mono (fun z h => hRoutmono z mode m2 m4 h24 h) h3e,
       hRoutmono _ mode m3 m4 h4 h3u, h3x⟩

instance {k : Nat} : LawfulShapeOps (IVCHashOut k) where
  forZip_triple f P Q hPmono hQmono hstep a b post eposts :=
    seq_forZip_helper
      (fun mode n m hnm h => ShapeOps.rel_mono (fun x y hp => hPmono x y mode n m hnm hp) h)
      (fun mode n m hnm hq => hQmono _ _ mode n m hnm hq)
      (hstep a.hNative b.hNative)
      (LawfulShapeOps.forZip_triple f P Q hPmono hQmono hstep a.hLimbs b.hLimbs)
      post eposts
  zipWith_triple f P R1 R2 Rout hPmono hR1mono hR2mono hRoutmono hstep a b post eposts := by
    constructor
    intro mode n ⟨⟨hpn, hpl⟩, hcont⟩
    rw [wp_circuit_eq]
    change cwp (f a.hNative b.hNative >>= fun hn =>
      ShapeOps.zipWith f a.hLimbs b.hLimbs >>= fun hl =>
      pure (IVCHashOut.mk hn hl)) post mode n
    apply cwp_bind_le
    refine triple_le_cwp (hstep a.hNative b.hNative _ eposts) mode n ⟨hpn, fun rn m1 h1 h1n h2n h3n => ?_⟩
    apply cwp_bind_le
    refine triple_le_cwp (LawfulShapeOps.zipWith_triple f P R1 R2 Rout hPmono hR1mono hR2mono
      hRoutmono hstep a.hLimbs b.hLimbs _ eposts) mode m1
      ⟨ShapeOps.rel_mono (fun x y h => hPmono x y mode n m1 h1 h) hpl,
       fun rl m2 h2 h1l h2l h3l => ?_⟩
    rw [cwp_pure_eq]
    exact hcont ⟨rn, rl⟩ m2 (Nat.le_trans h1 h2)
      ⟨hR1mono _ _ mode m1 m2 h2 h1n, h1l⟩
      ⟨hR2mono _ _ mode m1 m2 h2 h2n, h2l⟩
      ⟨hRoutmono _ mode m1 m2 h2 h3n, h3l⟩

/-! ### Generic `@[spec]` theorems for `assertShapeEq`, `condAssertShapeEq`, `selectShape` -/

/-- Generic single-pass 4-mode `@[spec]` rule for `assertShapeEq a b label` on any
`LawfulShapeOps S`. -/
@[spec] theorem assertShapeEq_spec {F H : Type} [FieldModel F]
    {S : Type → Type} [Shape S] [AllWires S] [ShapeOps S] [LawfulShapeOps S]
    (a b : S (Lin F)) (label : String)
    (post : Unit → CMode F H → Nat → Prop) (eposts : Std.WP.EStackEnd) :
    Std.WP.Triple (assertShapeEq (H := H) a b label)
      (fun mode n =>
        (match mode with
          | .sound _ => True
          | .complete _ env => evalShape env a = evalShape env b
          | .causal false => True
          | .causal true => AllWires.all (Lin.noPub (F := F)) a ∧ AllWires.all (Lin.noPub (F := F)) b) ∧
        ∀ m, n ≤ m →
          (match mode with
            | .sound env | .complete _ env => evalShape env a = evalShape env b
            | .causal _ => True) →
          post () mode m)
      post eposts := by
  let P : Lin F → Lin F → CMode F H → Nat → Prop := fun x y mode _ =>
    match mode with
    | .sound _ => True
    | .complete _ env => x.eval env = y.eval env
    | .causal false => True
    | .causal true => x.noPub ∧ y.noPub
  let Q : Lin F → Lin F → CMode F H → Nat → Prop := fun x y mode _ =>
    match mode with
    | .sound env | .complete _ env => x.eval env = y.eval env
    | .causal _ => True
  have ht := LawfulShapeOps.forZip_triple (S := S) (fun x y => assertEq (H := H) x y label)
    P Q (fun _ _ _ _ _ _ h => h) (fun _ _ _ _ _ _ h => h)
    (fun x y post' eposts' => assertEq_spec x y label post' eposts') a b post eposts
  refine Std.WP.Triple.intro (Std.WP.Triple.entails_wp_of_pre ht ?_)
  intro mode n ⟨hpre, hcont⟩
  constructor
  · cases mode with
    | sound _ => exact ShapeOps.rel_true a b
    | complete _ env =>
        have hrel := (ShapeOps.rel_eq_iff (evalShape env a) (evalShape env b)).mpr hpre
        exact (ShapeOps.rel_map (· = ·) (Lin.eval env) (Lin.eval env) a b).mp hrel
    | causal noPub =>
        cases noPub with
        | false => exact ShapeOps.rel_true a b
        | true => exact ShapeOps.rel_of_all hpre.1 hpre.2
  · intro m hnm hrel
    apply hcont m hnm
    cases mode with
    | sound env | complete _ env =>
        exact (ShapeOps.rel_eq_iff (evalShape env a) (evalShape env b)).mp
          ((ShapeOps.rel_map (· = ·) (Lin.eval env) (Lin.eval env) a b).mpr hrel)
    | causal _ => trivial

/-- Generic single-pass 4-mode `@[spec]` rule for `condAssertShapeEq cond a b label` on any
`LawfulShapeOps S`. -/
@[spec] theorem condAssertShapeEq_spec {F H : Type} [FieldModel F]
    {S : Type → Type} [Shape S] [AllWires S] [ShapeOps S] [LawfulShapeOps S]
    (cond : Lin F) (a b : S (Lin F)) (label : String)
    (post : Unit → CMode F H → Nat → Prop) (eposts : Std.WP.EStackEnd) :
    Std.WP.Triple (condAssertShapeEq (H := H) cond a b label)
      (fun mode n =>
        (match mode with
          | .sound _ => True
          | .complete _ env => cond.eval env ≠ 0 → evalShape env a = evalShape env b
          | .causal false => True
          | .causal true =>
              cond.noPub ∧ AllWires.all (Lin.noPub (F := F)) a ∧ AllWires.all (Lin.noPub (F := F)) b) ∧
        ∀ m, n ≤ m →
          (match mode with
            | .sound env | .complete _ env => cond.eval env ≠ 0 → evalShape env a = evalShape env b
            | .causal _ => True) →
          post () mode m)
      post eposts := by
  let P : Lin F → Lin F → CMode F H → Nat → Prop := fun x y mode _ =>
    match mode with
    | .sound _ => True
    | .complete _ env => cond.eval env ≠ 0 → x.eval env = y.eval env
    | .causal false => True
    | .causal true => cond.noPub ∧ x.noPub ∧ y.noPub
  let Q : Lin F → Lin F → CMode F H → Nat → Prop := fun x y mode _ =>
    match mode with
    | .sound env | .complete _ env => cond.eval env ≠ 0 → x.eval env = y.eval env
    | .causal _ => True
  have ht := LawfulShapeOps.forZip_triple (S := S) (fun x y => condAssertEq (H := H) cond x y label)
    P Q (fun _ _ _ _ _ _ h => h) (fun _ _ _ _ _ _ h => h)
    (fun x y post' eposts' => condAssertEq_spec cond x y label post' eposts') a b post eposts
  refine Std.WP.Triple.intro (Std.WP.Triple.entails_wp_of_pre ht ?_)
  intro mode n ⟨hpre, hcont⟩
  constructor
  · cases mode with
    | sound _ => exact ShapeOps.rel_true a b
    | complete _ env =>
        dsimp only [P]
        by_cases h0 : cond.eval env = 0
        · exact ShapeOps.rel_mono (fun _ _ (_ : True) hne => False.elim (hne h0))
            (ShapeOps.rel_true a b)
        · have heq := (ShapeOps.rel_eq_iff (evalShape env a) (evalShape env b)).mpr (hpre h0)
          have hrel := (ShapeOps.rel_map (· = ·) (Lin.eval env) (Lin.eval env) a b).mp heq
          exact ShapeOps.rel_mono (fun _ _ h _ => h) hrel
    | causal noPub =>
        cases noPub with
        | false => exact ShapeOps.rel_true a b
        | true =>
            exact ShapeOps.rel_mono (fun _ _ ⟨ha, hb⟩ => ⟨hpre.1, ha, hb⟩)
              (ShapeOps.rel_of_all hpre.2.1 hpre.2.2)
  · intro m hnm hrel
    apply hcont m hnm
    cases mode with
    | sound env | complete _ env =>
        dsimp only at hrel ⊢
        intro hne
        have hrel' := ShapeOps.rel_mono (fun _ _ h => h hne) hrel
        exact (ShapeOps.rel_eq_iff (evalShape env a) (evalShape env b)).mp
          ((ShapeOps.rel_map (· = ·) (Lin.eval env) (Lin.eval env) a b).mpr hrel')
    | causal _ => trivial

/-- Generic single-pass 4-mode `@[spec]` rule for `selectShape cond a b` on any
`LawfulShapeOps S`. -/
@[spec] theorem selectShape_spec {F H : Type} [FieldModel F]
    {S : Type → Type} [Shape S] [AllWires S] [ShapeOps S] [LawfulShapeOps S]
    (cond : Lin F) (a b : S (Lin F))
    (post : S (Lin F) → CMode F H → Nat → Prop) (eposts : Std.WP.EStackEnd) :
    Std.WP.Triple (selectShape (H := H) cond a b)
      (fun mode n =>
        (match mode with
          | .sound env => cond.eval env = 0 ∨ cond.eval env = 1
          | .complete _ env => cond.eval env = 0 ∨ cond.eval env = 1
          | .causal noPub =>
              cond.wfBelow noPub n ∧
              AllWires.all (Lin.wfBelow noPub n) a ∧
              AllWires.all (Lin.wfBelow noPub n) b) ∧
        ∀ (out : S (Lin F)) (m : Nat), n ≤ m →
          (match mode with
            | .sound env | .complete _ env =>
                evalShape env out = if cond.eval env = 1 then evalShape env a else evalShape env b
            | .causal noPub => AllWires.all (Lin.wfBelow noPub m) out) →
          post out mode m)
      post eposts := by
  let P : Lin F → Lin F → CMode F H → Nat → Prop := fun x y mode n =>
    match mode with
    | .sound env | .complete _ env => cond.eval env = 0 ∨ cond.eval env = 1
    | .causal noPub => cond.wfBelow noPub n ∧ x.wfBelow noPub n ∧ y.wfBelow noPub n
  let R1 : Lin F → Lin F → CMode F H → Nat → Prop := fun x z mode _ =>
    match mode with
    | .sound env | .complete _ env => cond.eval env = 1 → x.eval env = z.eval env
    | .causal _ => True
  let R2 : Lin F → Lin F → CMode F H → Nat → Prop := fun y z mode _ =>
    match mode with
    | .sound env | .complete _ env => cond.eval env ≠ 1 → y.eval env = z.eval env
    | .causal _ => True
  let Rout : Lin F → CMode F H → Nat → Prop := fun z mode m =>
    match mode with
    | .sound _ | .complete _ _ => True
    | .causal noPub => z.wfBelow noPub m
  have ht := LawfulShapeOps.zipWith_triple (S := S) (fun x y => select (H := H) cond x y)
    P R1 R2 Rout
    (fun _ _ mode n m hnm hp => by
      cases mode with
      | sound _ | complete _ _ => exact hp
      | causal _ => exact ⟨Lin.wfBelow_mono hnm hp.1, Lin.wfBelow_mono hnm hp.2.1, Lin.wfBelow_mono hnm hp.2.2⟩)
    (fun _ _ _ _ _ _ h => h)
    (fun _ _ _ _ _ _ h => h)
    (fun _ mode n m hnm h => by
      cases mode with
      | sound _ | complete _ _ => trivial
      | causal _ => exact Lin.wfBelow_mono hnm h)
    (fun x y post' eposts' => by
      refine Std.WP.Triple.intro (Std.WP.Triple.entails_wp_of_pre (select_spec cond x y post' eposts') ?_)
      intro mode n ⟨hp, hc⟩
      refine ⟨?_, fun r m hnm hr => hc r m hnm ?_ ?_ ?_⟩
      · cases mode <;> exact hp
      · cases mode with
        | sound env | complete _ env => intro h1; simp only [h1, ↓reduceIte] at hr; exact hr.symm
        | causal _ => trivial
      · cases mode with
        | sound env | complete _ env => intro hne; simp only [hne, ↓reduceIte] at hr; exact hr.symm
        | causal _ => trivial
      · cases mode with
        | sound _ | complete _ _ => trivial
        | causal _ => exact hr)
    a b post eposts
  refine Std.WP.Triple.intro (Std.WP.Triple.entails_wp_of_pre ht ?_)
  intro mode n ⟨hpre, hcont⟩
  constructor
  · cases mode with
    | sound _ | complete _ _ => exact ShapeOps.rel_const hpre
    | causal noPub =>
        exact ShapeOps.rel_mono (fun _ _ ⟨ha, hb⟩ => ⟨hpre.1, ha, hb⟩)
          (ShapeOps.rel_of_all hpre.2.1 hpre.2.2)
  · intro out m hnm hr1 hr2 hrout
    apply hcont out m hnm
    cases mode with
    | sound env | complete _ env =>
        dsimp only at hr1 hr2 ⊢
        split_ifs with h1
        · have hrel := ShapeOps.rel_mono (fun _ _ h => h h1) hr1
          exact ((ShapeOps.rel_eq_iff (evalShape env a) (evalShape env out)).mp
            ((ShapeOps.rel_map (· = ·) (Lin.eval env) (Lin.eval env) a out).mpr hrel)).symm
        · have hrel := ShapeOps.rel_mono (fun _ _ h => h h1) hr2
          exact ((ShapeOps.rel_eq_iff (evalShape env b) (evalShape env out)).mp
            ((ShapeOps.rel_map (· = ·) (Lin.eval env) (Lin.eval env) b out).mpr hrel)).symm
    | causal _ => exact hrout

/-- `AssertSpec` for `assertShapeEq`. -/
def assertShapeEqSpec {F H : Type} (S : Type → Type) : AssertSpec F H (Both S S) where
  prop ab := ab.1 = ab.2

/-- Single-pass `RelocVerified` proof for `assertShapeEq` on any `LawfulShapeOps S`. -/
theorem assertShapeEq_relocVerified {F H : Type} [FieldModel F]
    {S : Type → Type} [Shape S] [AllWires S] [ShapeOps S] [LawfulShapeOps S]
    (label : String := "") :
    (assertShapeEqSpec (F := F) (H := H) S).RelocVerified
      (fun ab => assertShapeEq (H := H) ab.1 ab.2 label) := by
  apply cwp_to_assert_relocVerified
  intro ab
  refine Std.WP.Triple.intro (Std.WP.Triple.entails_wp_of_pre (assertShapeEq_spec ab.1 ab.2 label _ _) ?_)
  intro mode n hpre
  cases mode with
  | sound env => exact ⟨trivial, fun _ _ heq => heq⟩
  | complete _ env => exact ⟨hpre.2.1, fun _ _ heq => heq⟩
  | causal noPub =>
      cases noPub with
      | false => exact ⟨trivial, fun _ _ _ => trivial⟩
      | true =>
          exact ⟨⟨(LawfulShape.all_wfBelow_true_iff.mp hpre.1).1,
                  (LawfulShape.all_wfBelow_true_iff.mp hpre.2).1⟩,
                 fun _ _ _ => trivial⟩

/-- `AssertSpec` for `condAssertShapeEq`. -/
def condAssertShapeEqSpec {F H : Type} [Zero F] (S : Type → Type) :
    AssertSpec F H (Both Single (Both S S)) where
  prop cab := cab.1 ≠ 0 → cab.2.1 = cab.2.2

/-- Single-pass `RelocVerified` proof for `condAssertShapeEq` on any `LawfulShapeOps S`. -/
theorem condAssertShapeEq_relocVerified {F H : Type} [FieldModel F]
    {S : Type → Type} [Shape S] [AllWires S] [ShapeOps S] [LawfulShapeOps S]
    (label : String := "") :
    (condAssertShapeEqSpec (F := F) (H := H) S).RelocVerified
      (fun cab => condAssertShapeEq (H := H) cab.1 cab.2.1 cab.2.2 label) := by
  apply cwp_to_assert_relocVerified
  intro cab
  refine Std.WP.Triple.intro
    (Std.WP.Triple.entails_wp_of_pre (condAssertShapeEq_spec cab.1 cab.2.1 cab.2.2 label _ _) ?_)
  intro mode n hpre
  cases mode with
  | sound env => exact ⟨trivial, fun _ _ heq => heq⟩
  | complete _ env => exact ⟨hpre.2.1, fun _ _ heq => heq⟩
  | causal noPub =>
      cases noPub with
      | false => exact ⟨trivial, fun _ _ _ => trivial⟩
      | true =>
          exact ⟨⟨hpre.1.1,
                  (LawfulShape.all_wfBelow_true_iff.mp hpre.2.1).1,
                  (LawfulShape.all_wfBelow_true_iff.mp hpre.2.2).1⟩,
                 fun _ _ _ => trivial⟩

/-- `Spec` for `selectShape`. -/
def selectShapeSpec {F H : Type} [Zero F] [One F] [DecidableEq F] (S : Type → Type) :
    Spec F H (Both Single (Both S S)) S where
  pre cab := cab.1 = 0 ∨ cab.1 = 1
  post cab out := out = if cab.1 = 1 then cab.2.1 else cab.2.2

/-- Single-pass `RelocVerified` proof for `selectShape` on any `LawfulShapeOps S`. -/
theorem selectShape_relocVerified {F H : Type} [FieldModel F]
    {S : Type → Type} [Shape S] [AllWires S] [ShapeOps S] [LawfulShapeOps S] :
    (selectShapeSpec (F := F) (H := H) S).RelocVerified
      (fun cab => selectShape (H := H) cab.1 cab.2.1 cab.2.2) := by
  apply cwp_to_relocVerified
  intro cab
  refine Std.WP.Triple.intro
    (Std.WP.Triple.entails_wp_of_pre (selectShape_spec cab.1 cab.2.1 cab.2.2 _ _) ?_)
  intro mode n hpre
  cases mode with
  | sound env => exact ⟨hpre, fun _ _ _ heq => heq⟩
  | complete _ env => exact ⟨hpre.1, fun _ _ _ heq => heq⟩
  | causal noPub => exact ⟨hpre, fun _ _ _ hout => hout⟩

end ShapeSpecs

end Lurk

namespace Lurk.SymSimp

/-- `Sym.simp` theorem set for Lurk circuit simplification (`Lin.eval`, `evalShape`, `AllWires`,
`Lin.wfBelow`, and core `[lurk_circuit]` rewrite equations), consumed by `lurk_sym_simp` in
`LurkProofs.Tactics.Sym`. -/
register_sym_simp_attr lurk_sym_circuit

end Lurk.SymSimp
