module

public import LurkProofs.Witness
public import Lurk.Gadgets.Cons
public import Lurk.Gadgets.Curve
public import Lurk.Gadgets.Transcript
public import Lurk.Gadgets.Merkle
public import Lurk.Gadgets.NonNative
public import Lurk.Gadgets.NovaFold

/-!
# Causality proof helpers and `AllWires` shape instances

Provides:
1. Compositional bind/sequence/guard helpers (`causal_bind`, `causal_bind_lin`, `causal_bind_vec`,
   `causal_seq`, `vec_getD_auxBelow`, `opsCausal_bind_guard`, `output_bind_guard`,
   `size_bind_guard`).
2. `AllWires` instances and `@[simp]` lemmas for every custom gadget shape in `Lurk/Gadgets/`:
   `Ptr`, `CurvePoint`, `ScalarMulInput`, `TranscriptState`, `Limbs`, `LimbsAddOut`,
   `LimbsMulModOut`, `MerkleInput`, `MerkleVerifyInput`, `RelaxedR1CSInstance`, `R1CSInstance`,
   `NovaFoldInput`, `NovaNIFSInput`, `CycleRelaxedR1CSInstance`, `CycleR1CSInstance`,
   `CycleNovaFoldInput`, and `CycleNovaNIFSInput`.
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

@[simp] theorem Lin.auxBelow_pubInput [PrimeField F] (k i : Nat) :
    (pubInput (F := F) i).auxBelow k ↔ True := Iff.rfl

end Helpers

/-! ## `AllWires` instances for custom gadget shapes -/

section AllWiresInstances

/-- `AllWires` instance for `Ptr`. -/
instance : AllWires Ptr where
  all P p := P p.tag ∧ P p.hash

@[simp] theorem allWires_ptr {α : Type} (P : α → Prop) (p : Ptr α) :
    AllWires.all (T := Ptr) P p ↔ P p.tag ∧ P p.hash := Iff.rfl

/-- `AllWires` instance for `CurvePoint`. -/
instance : AllWires CurvePoint where
  all P p := P p.x ∧ P p.y ∧ P p.isInf

@[simp] theorem allWires_curvePoint {α : Type} (P : α → Prop) (p : CurvePoint α) :
    AllWires.all (T := CurvePoint) P p ↔ P p.x ∧ P p.y ∧ P p.isInf := Iff.rfl

/-- `AllWires` instance for `ScalarMulInput`. -/
instance {k : Nat} : AllWires (ScalarMulInput k) where
  all P inp := AllWires.all P inp.point ∧ ∀ (i : Nat) (hi : i < k), P inp.bits[i]

@[simp] theorem allWires_scalarMulInput {k : Nat} {α : Type} (P : α → Prop)
    (inp : ScalarMulInput k α) :
    AllWires.all (T := ScalarMulInput k) P inp ↔
      AllWires.all P inp.point ∧ ∀ (i : Nat) (hi : i < k), P inp.bits[i] := Iff.rfl

/-- `AllWires` instance for `TranscriptState`. -/
instance {rate : Nat} : AllWires (TranscriptState rate) where
  all P st := ∀ (i : Nat) (hi : i < rate + 1), P st.state[i]

@[simp] theorem allWires_transcriptState {rate : Nat} {α : Type} (P : α → Prop)
    (st : TranscriptState rate α) :
    AllWires.all (T := TranscriptState rate) P st ↔
      ∀ (i : Nat) (hi : i < rate + 1), P st.state[i] := Iff.rfl

/-- `AllWires` instance for `Limbs`. -/
instance {k : Nat} : AllWires (Limbs k) where
  all P x := ∀ (i : Nat) (hi : i < k), P x.limbs[i]

@[simp] theorem allWires_limbs {k : Nat} {α : Type} (P : α → Prop) (x : Limbs k α) :
    AllWires.all (T := Limbs k) P x ↔ ∀ (i : Nat) (hi : i < k), P x.limbs[i] := Iff.rfl

/-- `AllWires` instance for `LimbsAddOut`. -/
instance {k : Nat} : AllWires (LimbsAddOut k) where
  all P o := AllWires.all P o.sum ∧ P o.carry

@[simp] theorem allWires_limbsAddOut {k : Nat} {α : Type} (P : α → Prop)
    (o : LimbsAddOut k α) :
    AllWires.all (T := LimbsAddOut k) P o ↔ AllWires.all P o.sum ∧ P o.carry := Iff.rfl

/-- `AllWires` instance for `LimbsMulModOut`. -/
instance {k : Nat} : AllWires (LimbsMulModOut k) where
  all P o := AllWires.all P o.quot ∧ AllWires.all P o.rem

@[simp] theorem allWires_limbsMulModOut {k : Nat} {α : Type} (P : α → Prop)
    (o : LimbsMulModOut k α) :
    AllWires.all (T := LimbsMulModOut k) P o ↔
      AllWires.all P o.quot ∧ AllWires.all P o.rem := Iff.rfl

/-- `AllWires` instance for `MerkleInput`. -/
instance {d : Nat} : AllWires (MerkleInput d) where
  all P m :=
    P m.leaf ∧
    (∀ (i : Nat) (hi : i < d), P m.siblings[i]) ∧
    (∀ (i : Nat) (hi : i < d), P m.isRight[i])

@[simp] theorem allWires_merkleInput {d : Nat} {α : Type} (P : α → Prop)
    (m : MerkleInput d α) :
    AllWires.all (T := MerkleInput d) P m ↔
      P m.leaf ∧
      (∀ (i : Nat) (hi : i < d), P m.siblings[i]) ∧
      (∀ (i : Nat) (hi : i < d), P m.isRight[i]) := Iff.rfl

/-- `AllWires` instance for `MerkleVerifyInput`. -/
instance {d : Nat} : AllWires (MerkleVerifyInput d) where
  all P m := AllWires.all P m.path ∧ P m.root

@[simp] theorem allWires_merkleVerifyInput {d : Nat} {α : Type} (P : α → Prop)
    (m : MerkleVerifyInput d α) :
    AllWires.all (T := MerkleVerifyInput d) P m ↔
      AllWires.all P m.path ∧ P m.root := Iff.rfl

/-- `AllWires` instance for `RelaxedR1CSInstance`. -/
instance : AllWires RelaxedR1CSInstance where
  all P inst := AllWires.all P inst.commW ∧ AllWires.all P inst.commE ∧ P inst.u ∧ P inst.x

@[simp] theorem allWires_relaxedR1CS {α : Type} (P : α → Prop)
    (inst : RelaxedR1CSInstance α) :
    AllWires.all (T := RelaxedR1CSInstance) P inst ↔
      AllWires.all P inst.commW ∧ AllWires.all P inst.commE ∧ P inst.u ∧ P inst.x :=
  Iff.rfl

/-- `AllWires` instance for `R1CSInstance`. -/
instance : AllWires R1CSInstance where
  all P inst := AllWires.all P inst.commW ∧ P inst.x

@[simp] theorem allWires_r1cs {α : Type} (P : α → Prop) (inst : R1CSInstance α) :
    AllWires.all (T := R1CSInstance) P inst ↔ AllWires.all P inst.commW ∧ P inst.x :=
  Iff.rfl

/-- `AllWires` instance for `NovaFoldInput`. -/
instance {k : Nat} : AllWires (NovaFoldInput k) where
  all P inp :=
    AllWires.all P inp.running ∧
    AllWires.all P inp.fresh ∧
    AllWires.all P inp.commT ∧
    P inp.r ∧
    (∀ (i : Nat) (hi : i < k), P inp.rBits[i])

@[simp] theorem allWires_novaFoldInput {k : Nat} {α : Type} (P : α → Prop)
    (inp : NovaFoldInput k α) :
    AllWires.all (T := NovaFoldInput k) P inp ↔
      AllWires.all P inp.running ∧
      AllWires.all P inp.fresh ∧
      AllWires.all P inp.commT ∧
      P inp.r ∧
      (∀ (i : Nat) (hi : i < k), P inp.rBits[i]) := Iff.rfl

/-- `AllWires` instance for `NovaNIFSInput`. -/
instance : AllWires NovaNIFSInput where
  all P inp :=
    P inp.ppDigest ∧
    AllWires.all P inp.running ∧
    AllWires.all P inp.fresh ∧
    AllWires.all P inp.commT

@[simp] theorem allWires_novaNIFSInput {α : Type} (P : α → Prop)
    (inp : NovaNIFSInput α) :
    AllWires.all (T := NovaNIFSInput) P inp ↔
      P inp.ppDigest ∧
      AllWires.all P inp.running ∧
      AllWires.all P inp.fresh ∧
      AllWires.all P inp.commT := Iff.rfl

/-- `AllWires` instance for `CycleRelaxedR1CSInstance`. -/
instance {arity k : Nat} : AllWires (CycleRelaxedR1CSInstance arity k) where
  all P inst :=
    AllWires.all P inst.commW ∧
    AllWires.all P inst.commE ∧
    P inst.u ∧
    (∀ (i : Nat) (hi : i < arity), AllWires.all P inst.x[i])

@[simp] theorem allWires_cycleRelaxedR1CS {arity k : Nat} {α : Type} (P : α → Prop)
    (inst : CycleRelaxedR1CSInstance arity k α) :
    AllWires.all (T := CycleRelaxedR1CSInstance arity k) P inst ↔
      AllWires.all P inst.commW ∧
      AllWires.all P inst.commE ∧
      P inst.u ∧
      (∀ (i : Nat) (hi : i < arity), AllWires.all P inst.x[i]) := Iff.rfl

/-- `AllWires` instance for `CycleR1CSInstance`. -/
instance {arity k : Nat} : AllWires (CycleR1CSInstance arity k) where
  all P inst :=
    AllWires.all P inst.commW ∧
    (∀ (i : Nat) (hi : i < arity), AllWires.all P inst.x[i])

@[simp] theorem allWires_cycleR1CS {arity k : Nat} {α : Type} (P : α → Prop)
    (inst : CycleR1CSInstance arity k α) :
    AllWires.all (T := CycleR1CSInstance arity k) P inst ↔
      AllWires.all P inst.commW ∧
      (∀ (i : Nat) (hi : i < arity), AllWires.all P inst.x[i]) := Iff.rfl

/-- `AllWires` instance for `CycleNovaFoldInput`. -/
instance {arity k chBits : Nat} : AllWires (CycleNovaFoldInput arity k chBits) where
  all P inp :=
    AllWires.all P inp.running ∧
    AllWires.all P inp.fresh ∧
    AllWires.all P inp.commT ∧
    P inp.r ∧
    (∀ (i : Nat) (hi : i < chBits), P inp.rBits[i]) ∧
    AllWires.all P inp.rLimbs

@[simp] theorem allWires_cycleNovaFoldInput {arity k chBits : Nat} {α : Type} (P : α → Prop)
    (inp : CycleNovaFoldInput arity k chBits α) :
    AllWires.all (T := CycleNovaFoldInput arity k chBits) P inp ↔
      AllWires.all P inp.running ∧
      AllWires.all P inp.fresh ∧
      AllWires.all P inp.commT ∧
      P inp.r ∧
      (∀ (i : Nat) (hi : i < chBits), P inp.rBits[i]) ∧
      AllWires.all P inp.rLimbs := Iff.rfl

/-- `AllWires` instance for `CycleNovaNIFSInput`. -/
instance {arity k : Nat} : AllWires (CycleNovaNIFSInput arity k) where
  all P inp :=
    P inp.ppDigest ∧
    AllWires.all P inp.running ∧
    AllWires.all P inp.fresh ∧
    AllWires.all P inp.commT

@[simp] theorem allWires_cycleNovaNIFSInput {arity k : Nat} {α : Type} (P : α → Prop)
    (inp : CycleNovaNIFSInput arity k α) :
    AllWires.all (T := CycleNovaNIFSInput arity k) P inp ↔
      P inp.ppDigest ∧
      AllWires.all P inp.running ∧
      AllWires.all P inp.fresh ∧
      AllWires.all P inp.commT := Iff.rfl

end AllWiresInstances

end Lurk
