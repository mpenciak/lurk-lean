module

public import LurkProofs.ReferenceField
public import LurkProofs.Witness
public import LurkProofs.Compiler
public import LurkProofs.Gadgets.IsZero
public import LurkProofs.Gadgets.IsEqual
public import LurkProofs.Gadgets.Basic
public import LurkProofs.Gadgets.Bool
public import LurkProofs.Gadgets.Bits
public import LurkProofs.Gadgets.Cons
public import LurkProofs.Gadgets.Poseidon

/-!
# Compositional causality proofs and end-to-end `Fp p` R1CS verification

This module demonstrates the full verification chain from `docs/poc-results.md` with zero gaps:

1. **Compositional `GadgetCausal` proofs** across the landed gadget library (`Basic`, `Bool`,
   `Bits`, `Cons`, `Poseidon`), showing how causal witness ordering (B4) composes modularly across
   gadgets without unfolding child implementations (mirroring D12).
2. **End-to-end compiled `R1CS.isSat` theorems on runtime `Fp p`** (`[Fact (Nat.Prime p)]` and
   `[Fact (2 < p)]`): `isEqual`, `toBitsStrict`, and `poseidonHash2Gadget` compiled via
   `Circuit.compile`, witness-generated via `Compiled.witgen`, and checked via `R1CS.isSat` /
   `Compiled.isSat`, using the runtime `Fp p` instance from `Lurk/Field/Reference.lean` via
   `LurkProofs.ReferenceField` (zero typeclass diamond, zero gaps).
-/

@[expose] public section

namespace Lurk

/-! ## Helpers for compositional causality proofs -/

section Helpers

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

/-- `AllWires` instance for `Ptr`. -/
instance : AllWires Ptr where
  all P p := P p.tag ∧ P p.hash

@[simp] theorem allWires_ptr {α : Type} (P : α → Prop) (p : Ptr α) :
    AllWires.all (T := Ptr) P p ↔ P p.tag ∧ P p.hash := Iff.rfl

end Helpers

/-! ## Basic gadgets (`Lurk/Gadgets/Basic.lean`) -/

section BasicCausality

variable {F H : Type} [PrimeField F]

theorem assertEq_causal (label : String := "") :
    GadgetCausal (F := F) (H := H) (In := Pair) (Out := UnitShape)
      (fun xy => assertEq xy.1 xy.2 label) := by
  intro n xy _
  simp [assertEq]

theorem assertBool_causal (label : String := "") :
    GadgetCausal (F := F) (H := H) (In := Single) (Out := UnitShape)
      (fun b => assertBool b label) := by
  intro n b _
  simp [assertBool]

theorem mul_causal :
    GadgetCausal (F := F) (H := H) (In := Pair) (Out := Single)
      (fun xy => mul xy.1 xy.2) := by
  intro n xy hxy
  simp only [mul, allWires_both, allWires_single] at hxy ⊢
  refine ⟨?_, ?_⟩
  · simp only [opsCausal_bind, opsCausal_alloc_circuit, opsCausal_enforce_circuit,
      opsCausal_pure, and_true]
    exact GenCausal.of_lin₂_map (fun _ a b => a * b) hxy.1 hxy.2
  · simp

theorem square_causal :
    GadgetCausal (F := F) (H := H) (In := Single) (Out := Single) square := by
  intro n x hx
  exact mul_causal n (x, x) ⟨hx, hx⟩

theorem isZero_causal :
    GadgetCausal (F := F) (H := H) (In := Single) (Out := Single) isZero := by
  intro n x hx
  simp only [isZero, allWires_single] at hx ⊢
  refine ⟨?_, ?_⟩
  · simp only [opsCausal_scope, opsCausal_bind, opsCausal_alloc_circuit,
      opsCausal_enforce_circuit, opsCausal_pure, size_alloc, and_true]
    exact ⟨GenCausal.of_lin_map (fun _ v => v⁻¹) hx,
      GenCausal.of_lin_map (fun _ v => if v = 0 then 1 else 0) (hx.mono (by omega))⟩
  · simp

omit [PrimeField F] in
theorem isEqualWith_causal {isZero' : Lin F → Circuit F H (Lin F)}
    (hz : GadgetCausal (In := Single) (Out := Single) isZero') :
    GadgetCausal (In := Pair) (Out := Single) (isEqualWith isZero') := by
  intro n xy hxy
  simp only [isEqualWith, allWires_both, allWires_single] at hxy ⊢
  simpa [opsCausal_scope, output_scope, size_scope] using hz n (xy.1 - xy.2) ⟨hxy.1, hxy.2⟩

theorem isEqual_causal :
    GadgetCausal (F := F) (H := H) (In := Pair) (Out := Single)
      (fun xy => isEqual xy.1 xy.2) :=
  isEqualWith_causal isZero_causal

theorem select_causal :
    GadgetCausal (F := F) (H := H) (In := Triple Single Single Single) (Out := Single)
      (fun x => select x.1 x.2.1 x.2.2) := by
  intro n x hx
  simp only [select, allWires_both, allWires_single] at hx ⊢
  refine ⟨?_, ?_⟩
  · simp only [opsCausal_scope, opsCausal_bind, opsCausal_alloc_circuit,
      opsCausal_enforce_circuit, opsCausal_pure, and_true]
    exact GenCausal.of_lin₃_map (fun _ c a b => if c = 0 then b else a) hx.1 hx.2.1 hx.2.2
  · simp

end BasicCausality

/-! ## Boolean gadgets (`Lurk/Gadgets/Bool.lean`) -/

section BoolCausality

variable {F H : Type} [PrimeField F]

theorem boolNot_causal :
    GadgetCausal (F := F) (H := H) (In := Single) (Out := Single) boolNot := by
  intro n b hb
  simp only [boolNot, allWires_single] at hb ⊢
  simpa using hb

theorem boolAnd_causal :
    GadgetCausal (F := F) (H := H) (In := Pair) (Out := Single)
      (fun ab => boolAnd ab.1 ab.2) := by
  intro n ab hab
  simpa [boolAnd, opsCausal_scope, output_scope, size_scope] using mul_causal n ab hab

theorem boolOr_causal :
    GadgetCausal (F := F) (H := H) (In := Pair) (Out := Single)
      (fun ab => boolOr ab.1 ab.2) := by
  intro n ab hab
  simp only [boolOr, allWires_both, allWires_single] at hab ⊢
  refine ⟨?_, ?_⟩
  · simp only [opsCausal_scope, opsCausal_bind, opsCausal_alloc_circuit,
      opsCausal_enforce_circuit, opsCausal_pure, and_true]
    exact GenCausal.of_lin₂_map (fun _ a b => a + b - a * b) hab.1 hab.2
  · simp

theorem boolXor_causal :
    GadgetCausal (F := F) (H := H) (In := Pair) (Out := Single)
      (fun ab => boolXor ab.1 ab.2) := by
  intro n ab hab
  simp only [boolXor, allWires_both, allWires_single] at hab ⊢
  refine ⟨?_, ?_⟩
  · simp only [opsCausal_scope, opsCausal_bind, opsCausal_alloc_circuit,
      opsCausal_enforce_circuit, opsCausal_pure, and_true]
    exact GenCausal.of_lin₂_map (fun _ a b => a + b - ((2 : Nat) : F) * a * b) hab.1 hab.2
  · simp

theorem assertNotZero_causal (label : String := "x * inv = 1") :
    GadgetCausal (F := F) (H := H) (In := Single) (Out := UnitShape)
      (fun x => assertNotZero x label) := by
  intro n x hx
  simp only [assertNotZero, allWires_single, allWires_const] at hx ⊢
  refine ⟨?_, trivial⟩
  simp only [opsCausal_scope, opsCausal_bind, opsCausal_alloc_circuit,
    opsCausal_enforce_circuit, and_true]
  exact GenCausal.of_lin_map (fun _ v => v⁻¹) hx

theorem isNonZeroWith_causal {isZero' : Lin F → Circuit F H (Lin F)}
    (hz : GadgetCausal (In := Single) (Out := Single) isZero') :
    GadgetCausal (In := Single) (Out := Single) (isNonZeroWith isZero') := by
  intro n x hx
  simp only [isNonZeroWith, allWires_single] at hx ⊢
  have ⟨ho, hbound⟩ := hz n x hx
  refine ⟨?_, ?_⟩
  · simp [ho]
  · simpa [output_scope, size_scope, Circuit.output_bind, Circuit.size_bind] using hbound

theorem isNonZero_causal :
    GadgetCausal (F := F) (H := H) (In := Single) (Out := Single) isNonZero :=
  isNonZeroWith_causal isZero_causal

theorem condSwap_causal :
    GadgetCausal (F := F) (H := H) (In := Triple Single Single Single) (Out := Pair)
      (fun x => condSwap x.1 x.2.1 x.2.2) := by
  intro n x hx
  simp only [condSwap, allWires_both, allWires_single] at hx ⊢
  refine ⟨?_, ?_⟩
  · simp only [opsCausal_scope, opsCausal_bind, opsCausal_alloc_circuit,
      opsCausal_enforce_circuit, opsCausal_pure, and_true]
    exact GenCausal.of_lin₃_map (fun _ c a b => c * (b - a)) hx.1 hx.2.1 hx.2.2
  · simp only [output_scope, size_scope, Circuit.output_bind, Circuit.size_bind,
      output_alloc, size_alloc, size_enforce, Circuit.output_pure, Circuit.size_pure,
      Nat.add_zero, Lin.auxBelow_add, Lin.auxBelow_sub, Lin.auxBelow_var_aux]
    exact ⟨⟨hx.2.1.mono (by omega), by omega⟩, ⟨hx.2.2.mono (by omega), by omega⟩⟩

end BoolCausality

/-! ## Bitwise & comparison gadgets (`Lurk/Gadgets/Bits.lean`) -/

section BitsCausality

variable {F H : Type} [PrimeField F]

private theorem fromBitsPrefix_auxBelow {k m n : Nat} {bits : Vector (Lin F) k}
    (hb : ∀ (i : Nat) (hi : i < k), bits[i].auxBelow n) :
    (fromBitsPrefix bits m).auxBelow n := by
  induction m with
  | zero => trivial
  | succ m ih => exact ⟨ih, vec_getD_auxBelow hb m⟩

theorem fromBits_causal (k : Nat) :
    GadgetCausal (F := F) (H := H) (In := Vec k) (Out := Single) fromBits := by
  intro n bits hb
  simp only [fromBits, fromBitsLin, allWires_vecOf, allWires_single] at hb ⊢
  simpa using fromBitsPrefix_auxBelow hb

theorem assertVecBool_causal (k : Nat) :
    GadgetCausal (F := F) (H := H) (In := Vec k) (Out := UnitShape)
      (assertVecBool (H := H) (k := k)) := by
  intro n bits _
  refine ⟨?_, trivial⟩
  simp only [assertVecBool, opsCausal_scope]
  exact opsCausal_forVec n bits (fun b => assertBool b "bit is boolean")
    fun _ _ _ _ => by simp [assertBool]

theorem toBitsUnchecked_causal (k : Nat) :
    GadgetCausal (F := F) (H := H) (In := Single) (Out := Vec k) (toBitsUnchecked k) := by
  intro n x hx
  simp only [toBitsUnchecked, allWires_single, allWires_vecOf] at hx ⊢
  have hsz : ∀ v : Vector (Lin F) k, (assertVecBool (H := H) v).size (n + k) = 0 := fun v => by
    simp only [assertVecBool, size_scope]
    exact Circuit.size_forVec_of_zero fun b _ m => by simp [assertBool]
  refine ⟨?_, ?_⟩
  · simp only [opsCausal_scope, opsCausal_bind, opsCausal_allocN_circuit, size_allocN,
      assertEq, opsCausal_enforce_circuit, opsCausal_pure, hsz, and_true]
    refine ⟨?_, (assertVecBool_causal (F := F) (H := H) k (n + k) _ (by
      intro i hi
      simp [Lin.auxBelow_var_aux]; omega)).1⟩
    exact GenCausal.of_lin_map
      (fun _ v => Vector.ofFn fun i : Fin k => if (PrimeField.toNat v).testBit i then 1 else 0) hx
  · intro i hi
    simp only [output_scope, size_scope, Circuit.output_bind, Circuit.size_bind,
      output_allocN, size_allocN, assertEq, size_enforce, Circuit.output_pure,
      Circuit.size_pure, hsz, Nat.add_zero, Vector.getElem_ofFn, Lin.auxBelow_var_aux]
    omega

omit [PrimeField F] in
@[simp] private theorem opsCausal_bind_guard {α : Type} {n : Nat} {cond : Bool} {msg : String}
    {c : Circuit F H α} :
    OpsCausal n ((Bind.bind (guard cond msg) fun _ => c).ops n) ↔ OpsCausal n (c.ops n) := by
  cases cond <;> simp

omit [PrimeField F] in
@[simp] private theorem output_bind_guard {α : Type} {n : Nat} {cond : Bool} {msg : String}
    {c : Circuit F H α} :
    (Bind.bind (guard cond msg) fun _ => c).output n = c.output n := by
  cases cond <;> simp

omit [PrimeField F] in
@[simp] private theorem size_bind_guard {α : Type} {n : Nat} {cond : Bool} {msg : String}
    {c : Circuit F H α} :
    (Bind.bind (guard cond msg) fun _ => c).size n = c.size n := by
  cases cond <;> simp

theorem toBits_causal (k : Nat) :
    GadgetCausal (F := F) (H := H) (In := Single) (Out := Vec k) (toBits k) := by
  intro n x hx
  simp only [toBits, opsCausal_bind_guard, output_bind_guard, size_bind_guard]
  exact toBitsUnchecked_causal k n x hx

private theorem lessThanConstAux_causal {k : Nat} (bound : Nat) (bits : Vector (Lin F) k)
    (m n : Nat) (hb : ∀ (i : Nat) (hi : i < k), bits[i].auxBelow n) :
    OpsCausal n ((lessThanConstAux (H := H) bound bits m).ops n) ∧
      ∀ (w : Lin F), (lessThanConstAux (H := H) bound bits m).output n = some w →
        w.auxBelow (n + (lessThanConstAux (H := H) bound bits m).size n) := by
  induction m generalizing n with
  | zero =>
      simp [lessThanConstAux]
  | succ m ih =>
      have hprev := ih n hb
      simp only [lessThanConstAux]
      let Popt : Nat → Option (Lin F) → Prop :=
        fun s res => ∀ (w : Lin F), res = some w → w.auxBelow s
      refine causal_bind (P := Popt) (Q := Popt) hprev fun s prev hns hres => ?_
      have hbm : (bits.getD m 0).auxBelow s := (vec_getD_auxBelow hb m).mono hns
      by_cases hbit : bound.testBit m = true
      · simp only [hbit, ↓reduceIte]
        cases prev with
        | none =>
            refine ⟨by simp, fun w hw => ?_⟩
            simp only [Circuit.output_pure, Option.some.injEq] at hw
            subst hw
            simpa using hbm
        | some w0 =>
            have hw0 : w0.auxBelow s := hres w0 rfl
            have hor := boolOr_causal (F := F) (H := H) s (1 - bits.getD m 0, w0) ⟨⟨trivial, hbm⟩, hw0⟩
            refine causal_bind_lin (Q := Popt) hor fun s' r _ hr => ?_
            refine ⟨by simp, fun w hw => ?_⟩
            simp only [Circuit.output_pure, Option.some.injEq] at hw
            subst hw
            simpa using hr
      · simp only [hbit, Bool.false_eq_true, ↓reduceIte]
        cases prev with
        | none =>
            refine ⟨by simp, fun w hw => ?_⟩
            simp at hw
        | some w0 =>
            have hw0 : w0.auxBelow s := hres w0 rfl
            have hand := boolAnd_causal (F := F) (H := H) s (1 - bits.getD m 0, w0) ⟨⟨trivial, hbm⟩, hw0⟩
            refine causal_bind_lin (Q := Popt) hand fun s' r _ hr => ?_
            refine ⟨by simp, fun w hw => ?_⟩
            simp only [Circuit.output_pure, Option.some.injEq] at hw
            subst hw
            simpa using hr

theorem lessThanConst_causal (k bound : Nat) :
    GadgetCausal (F := F) (H := H) (In := Vec k) (Out := Single) (lessThanConst k bound) := by
  intro n bits hb
  simp only [lessThanConst, allWires_vecOf, allWires_single] at hb ⊢
  by_cases hle : 2 ^ k ≤ bound
  · simp [hle]
  · simp only [hle, ↓reduceIte, opsCausal_scope, output_scope, size_scope]
    have haux := lessThanConstAux_causal (F := F) (H := H) bound bits k n hb
    refine causal_bind
      (P := fun s (res : Option (Lin F)) => ∀ (w : Lin F), res = some w → w.auxBelow s)
      (Q := fun s (w : Lin F) => w.auxBelow s) haux fun s res _ hres => ?_
    cases res with
    | none => simp
    | some w => simpa using hres w rfl

theorem assertLessThanConst_causal (k bound : Nat) :
    GadgetCausal (F := F) (H := H) (In := Vec k) (Out := UnitShape)
      (assertLessThanConst k bound) := by
  intro n bits hb
  simp only [assertLessThanConst, allWires_vecOf, allWires_const] at hb ⊢
  have hlt := lessThanConst_causal (F := F) (H := H) k bound n bits hb
  refine ⟨?_, trivial⟩
  simp [assertEq, hlt.1]

theorem toBitsStrict_causal (k bound : Nat) :
    GadgetCausal (F := F) (H := H) (In := Single) (Out := Vec k) (toBitsStrict k bound) := by
  intro n x hx
  simp only [toBitsStrict, allWires_single, allWires_vecOf, opsCausal_scope, output_scope,
    size_scope, opsCausal_bind_guard, output_bind_guard, size_bind_guard] at hx ⊢
  have htb := toBitsUnchecked_causal (F := F) (H := H) k n x hx
  refine causal_bind_vec (Q := fun m (v : Vector (Lin F) k) => ∀ (i : Nat) (hi : i < k), v[i].auxBelow m)
    htb fun m bits _ hbits => ?_
  have hlt := assertLessThanConst_causal (F := F) (H := H) k bound m bits hbits
  refine causal_seq (Q := fun m' (v : Vector (Lin F) k) => ∀ (i : Nat) (hi : i < k), v[i].auxBelow m')
    hlt.1 fun m' hmm' => ?_
  simpa using fun i hi => (hbits i hi).mono hmm'

theorem toBitsCanonical_causal (k : Nat) :
    GadgetCausal (F := F) (H := H) (In := Single) (Out := Vec k) (toBitsCanonical k) := by
  intro n x hx
  simp only [toBitsCanonical, opsCausal_bind_guard, output_bind_guard, size_bind_guard]
  exact toBitsStrict_causal k (PrimeField.modulus F) n x hx

theorem lessThanUnchecked_causal (k : Nat) :
    GadgetCausal (F := F) (H := H) (In := Pair) (Out := Single)
      (fun xy => lessThanUnchecked k xy.1 xy.2) := by
  intro n xy hxy
  simp only [lessThanUnchecked, allWires_both, allWires_single, opsCausal_scope, output_scope,
    size_scope, opsCausal_bind_guard, output_bind_guard, size_bind_guard] at hxy ⊢
  have harg : (xy.1 + Lin.const (pow2 k) - xy.2).auxBelow n := ⟨⟨hxy.1, trivial⟩, hxy.2⟩
  have htb := toBits_causal (F := F) (H := H) (k + 1) n _ harg
  refine causal_bind_vec (Q := fun m (w : Lin F) => w.auxBelow m) htb fun m bits _ hbits => ?_
  simpa using hbits k (by omega)

theorem lessThanChecked_causal (k : Nat) :
    GadgetCausal (F := F) (H := H) (In := Pair) (Out := Single)
      (fun xy => lessThanChecked k xy.1 xy.2) := by
  intro n xy hxy
  simp only [lessThanChecked, allWires_both, allWires_single, opsCausal_scope, output_scope,
    size_scope, opsCausal_bind_guard, output_bind_guard, size_bind_guard] at hxy ⊢
  refine causal_bind_vec (Q := fun m (w : Lin F) => w.auxBelow m)
    (toBits_causal (F := F) (H := H) k n xy.1 hxy.1) fun m1 _ hm1 _ => ?_
  refine causal_bind_vec (Q := fun m (w : Lin F) => w.auxBelow m)
    (toBits_causal (F := F) (H := H) k m1 xy.2 (hxy.2.mono hm1)) fun m2 _ hm2 _ => ?_
  exact lessThanUnchecked_causal (F := F) (H := H) k m2 (xy.1, xy.2)
    ⟨(hxy.1.mono hm1).mono hm2, hxy.2.mono (Nat.le_trans hm1 hm2)⟩

end BitsCausality

/-! ## Pointer & Cons gadgets (`Lurk/Gadgets/Cons.lean`) -/

section ConsCausality

variable {F H : Type} [PrimeField F]

theorem assertTag_causal (expectedTag : F) (label : String := "pointer tag") :
    GadgetCausal (F := F) (H := H) (In := Ptr) (Out := UnitShape)
      (fun p => assertTag p expectedTag label) := by
  intro n p _
  simp [assertTag, assertEq]

theorem assertPtrEq_causal (label : String := "") :
    GadgetCausal (F := F) (H := H) (In := Both Ptr Ptr) (Out := UnitShape)
      (fun pq => assertPtrEq pq.1 pq.2 label) := by
  intro n pq _
  simp [assertPtrEq, assertEq]

theorem isPtrEqualWith_causal {isEq : Lin F × Lin F → Circuit F H (Lin F)}
    (heq : GadgetCausal (In := Pair) (Out := Single) isEq) :
    GadgetCausal (In := Both Ptr Ptr) (Out := Single) (isPtrEqualWith isEq) := by
  intro n pq hpq
  simp only [isPtrEqualWith, allWires_both, allWires_ptr, allWires_single, opsCausal_scope,
    output_scope, size_scope] at hpq ⊢
  have h1 := heq n (pq.1.tag, pq.2.tag) ⟨hpq.1.1, hpq.2.1⟩
  refine causal_bind_lin (Q := fun m (r : Lin F) => r.auxBelow m) h1 fun m1 tagEq hnm1 htag => ?_
  have h2 := heq m1 (pq.1.hash, pq.2.hash) ⟨hpq.1.2.mono hnm1, hpq.2.2.mono hnm1⟩
  refine causal_bind_lin (Q := fun m (r : Lin F) => r.auxBelow m) h2 fun m2 hashEq hm12 hhash => ?_
  exact boolAnd_causal m2 (tagEq, hashEq) ⟨htag.mono hm12, hhash⟩

theorem isPtrEqual_causal :
    GadgetCausal (F := F) (H := H) (In := Both Ptr Ptr) (Out := Single)
      (fun pq => isPtrEqual pq.1 pq.2) :=
  isPtrEqualWith_causal isEqual_causal

theorem selectPtr_causal :
    GadgetCausal (F := F) (H := H) (In := Triple Single Ptr Ptr) (Out := Ptr)
      (fun x => selectPtr x.1 x.2.1 x.2.2) := by
  intro n x hx
  simp only [selectPtr, allWires_both, allWires_single, allWires_ptr, opsCausal_scope,
    output_scope, size_scope] at hx ⊢
  have h1 := select_causal (F := F) (H := H) n (x.1, x.2.1.tag, x.2.2.tag)
    ⟨hx.1, hx.2.1.1, hx.2.2.1⟩
  refine causal_bind_lin (Q := fun m (p : Ptr (Lin F)) => p.tag.auxBelow m ∧ p.hash.auxBelow m)
    h1 fun m1 tag hnm1 htag => ?_
  have h2 := select_causal (F := F) (H := H) m1 (x.1, x.2.1.hash, x.2.2.hash)
    ⟨hx.1.mono hnm1, hx.2.1.2.mono hnm1, hx.2.2.2.mono hnm1⟩
  refine causal_bind_lin (Q := fun m (p : Ptr (Lin F)) => p.tag.auxBelow m ∧ p.hash.auxBelow m)
    h2 fun m2 hash hm12 hhash => ?_
  simpa using ⟨htag.mono hm12, hhash⟩

theorem toyHashGadget_causal :
    GadgetCausal (F := F) (H := H) (In := Both Ptr Ptr) (Out := Single)
      (fun cd => toyHashGadget cd.1 cd.2) := by
  intro n cd hcd
  simp only [toyHashGadget, allWires_both, allWires_ptr, allWires_single, opsCausal_scope,
    output_scope, size_scope] at hcd ⊢
  have hs : (cd.1.tag + .scale ((2 : Nat) : F) cd.1.hash + .scale ((3 : Nat) : F) cd.2.tag +
      .scale ((5 : Nat) : F) cd.2.hash + .const ((7 : Nat) : F)).auxBelow n :=
    ⟨⟨⟨⟨hcd.1.1, hcd.1.2⟩, hcd.2.1⟩, hcd.2.2⟩, trivial⟩
  have h1 := square_causal (F := F) (H := H) n _ hs
  refine causal_bind_lin (Q := fun m (r : Lin F) => r.auxBelow m) h1 fun m1 s2 hnm1 hs2 => ?_
  have h2 := square_causal (F := F) (H := H) m1 s2 hs2
  refine causal_bind_lin (Q := fun m (r : Lin F) => r.auxBelow m) h2 fun m2 s4 hm12 hs4 => ?_
  exact mul_causal m2 (s4, _) ⟨hs4, hs.mono (Nat.le_trans hnm1 hm12)⟩

theorem consWith_causal {hashPair : Ptr (Lin F) × Ptr (Lin F) → Circuit F H (Lin F)}
    (hh : GadgetCausal (In := Both Ptr Ptr) (Out := Single) hashPair) :
    GadgetCausal (In := Both Ptr Ptr) (Out := Ptr) (consWith hashPair) := by
  intro n cd hcd
  simp only [consWith, allWires_both, allWires_ptr, opsCausal_scope, output_scope,
    size_scope] at hcd ⊢
  have h1 := hh n cd hcd
  refine causal_bind_lin (Q := fun m (p : Ptr (Lin F)) => p.tag.auxBelow m ∧ p.hash.auxBelow m)
    h1 fun m hash _ hhash => ?_
  simpa using hhash

theorem unconsUnchecked_causal [HasConsPreimage H F]
    {hashPair : Ptr (Lin F) × Ptr (Lin F) → Circuit F H (Lin F)}
    (hh : GadgetCausal (In := Both Ptr Ptr) (Out := Single) hashPair) :
    GadgetCausal (In := Ptr) (Out := Both Ptr Ptr) (unconsUnchecked hashPair) := by
  intro n p hp
  simp only [unconsUnchecked, allWires_ptr, allWires_both, opsCausal_scope, output_scope,
    size_scope] at hp ⊢
  have hgen : GenCausal n (fun h env =>
      match HasConsPreimage.consPreimage (H := H) (F := F) h (p.hash.eval env) with
      | some (car, cdr) => #v[car.tag, car.hash, cdr.tag, cdr.hash]
      | none => #v[(0 : F), 0, 0, 0]) :=
    GenCausal.of_lin_map (fun h v =>
      match HasConsPreimage.consPreimage (H := H) (F := F) h v with
      | some (car, cdr) => #v[car.tag, car.hash, cdr.tag, cdr.hash]
      | none => #v[(0 : F), 0, 0, 0]) hp.2
  have hw : OpsCausal n ((allocN 4 fun h env =>
      match HasConsPreimage.consPreimage (H := H) (F := F) h (p.hash.eval env) with
      | some (car, cdr) => #v[car.tag, car.hash, cdr.tag, cdr.hash]
      | none => #v[(0 : F), 0, 0, 0]).ops n) ∧
      ∀ (i : Nat) (hi : i < 4), ((allocN 4 fun h env =>
        match HasConsPreimage.consPreimage (H := H) (F := F) h (p.hash.eval env) with
        | some (car, cdr) => #v[car.tag, car.hash, cdr.tag, cdr.hash]
        | none => #v[(0 : F), 0, 0, 0]).output n)[i].auxBelow
          (n + (allocN 4 fun h env =>
            match HasConsPreimage.consPreimage (H := H) (F := F) h (p.hash.eval env) with
            | some (car, cdr) => #v[car.tag, car.hash, cdr.tag, cdr.hash]
            | none => #v[(0 : F), 0, 0, 0]).size n) := by
    refine ⟨by simpa using hgen, fun i hi => ?_⟩
    simp only [size_allocN, output_allocN, Vector.getElem_ofFn, Lin.auxBelow_var_aux]
    omega
  let Qout : Nat → Ptr (Lin F) × Ptr (Lin F) → Prop := fun m out =>
    (out.1.tag.auxBelow m ∧ out.1.hash.auxBelow m) ∧
      (out.2.tag.auxBelow m ∧ out.2.hash.auxBelow m)
  refine causal_bind_vec (Q := Qout) hw fun m1 w _ hw' => ?_
  let car : Ptr (Lin F) := ⟨w[0], w[1]⟩
  let cdr : Ptr (Lin F) := ⟨w[2], w[3]⟩
  have hcd : AllWires.all (T := Both Ptr Ptr) (Lin.auxBelow m1) (car, cdr) :=
    ⟨⟨hw' 0 (by omega), hw' 1 (by omega)⟩, ⟨hw' 2 (by omega), hw' 3 (by omega)⟩⟩
  have hhash := hh m1 (car, cdr) hcd
  refine causal_bind_lin (Q := Qout) hhash fun m2 hash hm12 _ => ?_
  refine causal_seq (Q := Qout) (by simp [assertEq]) fun m3 hm23 => ?_
  have hm13 : m1 ≤ m3 := Nat.le_trans hm12 hm23
  simpa using And.intro
    ⟨(hw' 0 (by omega)).mono hm13, (hw' 1 (by omega)).mono hm13⟩
    ⟨(hw' 2 (by omega)).mono hm13, (hw' 3 (by omega)).mono hm13⟩

theorem uncons_causal [HasConsPreimage H F]
    {hashPair : Ptr (Lin F) × Ptr (Lin F) → Circuit F H (Lin F)}
    (hh : GadgetCausal (In := Both Ptr Ptr) (Out := Single) hashPair) :
    GadgetCausal (In := Ptr) (Out := Both Ptr Ptr) (uncons hashPair) := by
  intro n p hp
  simp only [uncons, opsCausal_scope, output_scope, size_scope,
    opsCausal_bind, Circuit.output_bind, Circuit.size_bind, assertEq,
    opsCausal_enforce_circuit, size_enforce, true_and, Nat.add_zero, Nat.zero_add]
  exact unconsUnchecked_causal hh n p hp

theorem carUnchecked_causal [HasConsPreimage H F]
    {hashPair : Ptr (Lin F) × Ptr (Lin F) → Circuit F H (Lin F)}
    (hh : GadgetCausal (In := Both Ptr Ptr) (Out := Single) hashPair) :
    GadgetCausal (In := Ptr) (Out := Ptr) (carUnchecked hashPair) := by
  intro n p hp
  simp only [carUnchecked, allWires_ptr] at hp ⊢
  have hu := unconsUnchecked_causal hh n p hp
  refine causal_bind
    (P := fun m (cd : Ptr (Lin F) × Ptr (Lin F)) =>
      (cd.1.tag.auxBelow m ∧ cd.1.hash.auxBelow m) ∧
        (cd.2.tag.auxBelow m ∧ cd.2.hash.auxBelow m))
    (Q := fun m (out : Ptr (Lin F)) => out.tag.auxBelow m ∧ out.hash.auxBelow m)
    hu fun m cd _ hcd => ?_
  simpa using hcd.1

theorem carChecked_causal [HasConsPreimage H F]
    {hashPair : Ptr (Lin F) × Ptr (Lin F) → Circuit F H (Lin F)}
    (hh : GadgetCausal (In := Both Ptr Ptr) (Out := Single) hashPair) :
    GadgetCausal (In := Ptr) (Out := Ptr) (carChecked hashPair) := by
  intro n p hp
  simp only [carChecked, allWires_ptr] at hp ⊢
  have hu := uncons_causal hh n p hp
  refine causal_bind
    (P := fun m (cd : Ptr (Lin F) × Ptr (Lin F)) =>
      (cd.1.tag.auxBelow m ∧ cd.1.hash.auxBelow m) ∧
        (cd.2.tag.auxBelow m ∧ cd.2.hash.auxBelow m))
    (Q := fun m (out : Ptr (Lin F)) => out.tag.auxBelow m ∧ out.hash.auxBelow m)
    hu fun m cd _ hcd => ?_
  simpa using hcd.1

theorem unconsUncheckedToy_causal [HasConsPreimage H F] :
    GadgetCausal (F := F) (H := H) (In := Ptr) (Out := Both Ptr Ptr) unconsUncheckedToy :=
  fun n p hp => unconsUnchecked_causal toyHashGadget_causal n p hp

theorem unconsCheckedToy_causal [HasConsPreimage H F] :
    GadgetCausal (F := F) (H := H) (In := Ptr) (Out := Both Ptr Ptr) unconsCheckedToy :=
  fun n p hp => uncons_causal toyHashGadget_causal n p hp

theorem carUncheckedToy_causal [HasConsPreimage H F] :
    GadgetCausal (F := F) (H := H) (In := Ptr) (Out := Ptr) carUncheckedToy :=
  fun n p hp => carUnchecked_causal toyHashGadget_causal n p hp

theorem cdrUncheckedToy_causal [HasConsPreimage H F] :
    GadgetCausal (F := F) (H := H) (In := Ptr) (Out := Ptr) cdrUncheckedToy := by
  intro n p hp
  simp only [cdrUncheckedToy, allWires_ptr] at hp ⊢
  have hu := unconsUncheckedToy_causal (F := F) (H := H) n p hp
  refine causal_bind
    (P := fun m (cd : Ptr (Lin F) × Ptr (Lin F)) =>
      (cd.1.tag.auxBelow m ∧ cd.1.hash.auxBelow m) ∧
        (cd.2.tag.auxBelow m ∧ cd.2.hash.auxBelow m))
    (Q := fun m (out : Ptr (Lin F)) => out.tag.auxBelow m ∧ out.hash.auxBelow m)
    hu fun m cd _ hcd => ?_
  simpa using hcd.2

end ConsCausality

/-! ## Poseidon gadgets (`Lurk/Gadgets/Poseidon.lean`) -/

section PoseidonCausality

variable {F H : Type} [PrimeField F]

theorem materialize_causal (label : String := "materialize") :
    GadgetCausal (F := F) (H := H) (In := Single) (Out := Single)
      (fun x => materialize (F := F) (H := H) x label) := by
  intro n x hx
  simp only [materialize, allWires_single] at hx ⊢
  refine ⟨?_, ?_⟩
  · simp only [opsCausal_bind, opsCausal_alloc_circuit, opsCausal_enforce_circuit,
      opsCausal_pure, and_true]
    exact GenCausal.of_lin hx
  · simp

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
