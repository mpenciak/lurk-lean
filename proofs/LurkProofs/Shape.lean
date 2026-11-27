module

public import LurkProofs.Witness
public import LurkProofs.PublicInput
public import Lurk.Gadgets.Basic
public import Lurk.Gadgets.Merkle
public import Lurk.Nova.AugmentedGadgets

/-!
# Lawful Wire Shapes, `LawfulPubShape` Offset Laws, and Generic Shape Combinators (§3.4)

Provides:
1. **`LawfulShape S`**: bundles structural laws for `[Shape S] [AllWires S]`:
   - `all_mono` (monotonicity of `AllWires.all`, plus `@[grind →]` `Lin.wfBelow` / `Lin.auxBelow`
     monotonicity)
   - `all_and` (conjunction distribution across wires)
   - `map_congr` (extensionality of `Shape.map`, deriving `evalShape_congr`,
     `evalShape_eq_of_agreeBelow`, `evalShape_eq_of_agreeAuxBelow`, and `genWf_of_shape`)
   - `map_id`, `map_map`, `all_map`
2. **`LawfulShape` instances** for all core, gadget, and Nova shapes:
   `Single`, `Const X` (`UnitShape`), `Both S T` (`Pair`, `Lurk.Triple`, `Quad`), `VecOf S k`
   (`Vec k`), `ListOf S`, `ArrayOf S`, `Ptr`, `CurvePoint`, `ScalarMulInput k`,
   `TranscriptState rate`, `Limbs k`, `LimbsAddOut k`, `LimbsMulModOut k`, `MerkleInput d`,
   `MerkleVerifyInput d`, `RelaxedR1CSInstance`, `R1CSInstance`, `NovaFoldInput k`,
   `NovaNIFSInput`, `CycleRelaxedR1CSInstance arity k`, `CycleR1CSInstance arity k`,
   `CycleNovaFoldInput arity k chBits`, `CycleNovaNIFSInput arity k`,
   `IVCStateHashInput stateArity ioArity k`, and `IVCHashOut k`.
3. **`LawfulPubShape` offset & `wfBelow` laws** (extending `LurkProofs.PublicInput` without
   duplicating `LawfulPubShape` or its instances).
4. **`ShapeOps S`** and generic structural shape gadgets (`assertShapeEq`, `condAssertShapeEq`,
   `selectShape`), whose single-pass 4-mode `@[spec]` rules are proved in `LurkProofs.CircuitWP`.
-/

@[expose] public section

namespace Lurk

/-! ## `AllWires` instances for remaining custom gadget shapes -/

section GadgetAllWires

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

end GadgetAllWires

/-! ## `LawfulShape` typeclass and derived laws -/

/-- Structural laws relating `Shape.map` and `AllWires.all` for a wire container `S`. -/
class LawfulShape (S : Type → Type) [Shape S] [AllWires S] : Prop where
  all_mono : ∀ {α : Type} {P Q : α → Prop} {s : S α},
    (∀ x, P x → Q x) → AllWires.all P s → AllWires.all Q s
  all_and : ∀ {α : Type} {P Q : α → Prop} {s : S α},
    AllWires.all P s → AllWires.all Q s → AllWires.all (fun x => P x ∧ Q x) s
  map_congr : ∀ {α β : Type} {f g : α → β} {s : S α},
    AllWires.all (fun x => f x = g x) s → Shape.map f s = Shape.map g s
  map_id : ∀ {α : Type} (s : S α), Shape.map (fun x => x) s = s
  map_map : ∀ {α β γ : Type} (g : β → γ) (f : α → β) (s : S α),
    Shape.map g (Shape.map f s) = Shape.map (fun x => g (f x)) s
  all_map : ∀ {α β : Type} (P : β → Prop) (f : α → β) (s : S α),
    AllWires.all P (Shape.map f s) ↔ AllWires.all (fun x => P (f x)) s

section LawfulShapeDerived

variable {F H α : Type} {S : Type → Type} [Shape S] [AllWires S] [LawfulShape S]

/-- `evalShape` depends only on the evaluated values of the wires in `s`. -/
theorem LawfulShape.evalShape_congr [PrimeField F] {e₁ e₂ : Env F} {s : S (Lin F)}
    (h : AllWires.all (fun l => l.eval e₁ = l.eval e₂) s) :
    evalShape e₁ s = evalShape e₂ s :=
  LawfulShape.map_congr h

/-- Evaluating a shape whose wires have `auxBelow k` agrees on environments agreeing below `k`. -/
theorem LawfulShape.evalShape_eq_of_agreeBelow [PrimeField F] {k : Nat} {e₁ e₂ : Env F}
    (hagree : Env.AgreeBelow k e₁ e₂) {s : S (Lin F)} (hs : AllWires.all (Lin.auxBelow k) s) :
    evalShape e₁ s = evalShape e₂ s :=
  LawfulShape.evalShape_congr
    (LawfulShape.all_mono (fun _ hl => Lin.eval_eq_of_agreeBelow hagree hl) hs)

/-- Evaluating a `.pub`-free shape whose wires have `auxBelow k` agrees on environments agreeing on
aux variables `< k` (regardless of `env.pub`). -/
theorem LawfulShape.evalShape_eq_of_agreeAuxBelow [PrimeField F] {k : Nat} {e₁ e₂ : Env F}
    (hagree : Reloc.AgreeAuxBelow k e₁ e₂) {s : S (Lin F)}
    (hs : AllWires.all (Lin.wfBelow true k) s) :
    evalShape e₁ s = evalShape e₂ s :=
  LawfulShape.evalShape_congr
    (LawfulShape.all_mono (fun _ hl => Reloc.lin_eval_eq_of_agreeAuxBelow hagree hl.1 hl.2) hs)

/-- Any witness generator that reads only `evalShape env s` (plus advice `h`) is causally
well-formed (`GenWf b k`) whenever `AllWires.all (Lin.wfBelow b k) s`. -/
theorem LawfulShape.genWf_of_shape [PrimeField F] {b : Bool} {k : Nat}
    (f : H → S F → α) {s : S (Lin F)} (hs : AllWires.all (Lin.wfBelow b k) s) :
    GenWf b k (fun h env => f h (evalShape env s)) := by
  cases b
  · intro h e₁ e₂ hagree
    dsimp only
    rw [LawfulShape.evalShape_eq_of_agreeBelow hagree
      (LawfulShape.all_mono (fun _ hl => hl.2) hs)]
  · intro h e₁ e₂ hagree
    dsimp only
    rw [LawfulShape.evalShape_eq_of_agreeAuxBelow hagree hs]

/-- Monotonicity of `AllWires.all (Lin.wfBelow b n)` in the allocation watermark `n`. -/
@[grind →] theorem LawfulShape.all_wfBelow_mono {b : Bool} {n m : Nat} {s : S (Lin F)}
    (hle : n ≤ m) (hs : AllWires.all (Lin.wfBelow b n) s) :
    AllWires.all (Lin.wfBelow b m) s :=
  LawfulShape.all_mono (fun _ hl => Lin.wfBelow_mono hle hl) hs

/-- Monotonicity of `AllWires.all (Lin.auxBelow n)` in the allocation watermark `n`. -/
@[grind →] theorem LawfulShape.all_auxBelow_mono {n m : Nat} {s : S (Lin F)}
    (hle : n ≤ m) (hs : AllWires.all (Lin.auxBelow n) s) :
    AllWires.all (Lin.auxBelow m) s :=
  LawfulShape.all_mono (fun _ hl => Lin.auxBelow_mono hle hl) hs

theorem LawfulShape.all_wfBelow_false_iff {n : Nat} {s : S (Lin F)} :
    AllWires.all (Lin.wfBelow false n) s ↔ AllWires.all (Lin.auxBelow n) s :=
  ⟨LawfulShape.all_mono (fun _ hl => hl.2), LawfulShape.all_mono (fun _ hl => ⟨trivial, hl⟩)⟩

theorem LawfulShape.all_wfBelow_true_iff {n : Nat} {s : S (Lin F)} :
    AllWires.all (Lin.wfBelow true n) s ↔
      AllWires.all (Lin.noPub (F := F)) s ∧ AllWires.all (Lin.auxBelow n) s :=
  ⟨fun h => ⟨LawfulShape.all_mono (fun _ hl => hl.1) h,
             LawfulShape.all_mono (fun _ hl => hl.2) h⟩,
   fun ⟨h1, h2⟩ => LawfulShape.all_and h1 h2⟩

end LawfulShapeDerived

/-! ## Core `LawfulShape` instances -/

section CoreInstances

instance : LawfulShape Single where
  all_mono h hs := h _ hs
  all_and h1 h2 := ⟨h1, h2⟩
  map_congr h := h
  map_id _ := rfl
  map_map _ _ _ := rfl
  all_map _ _ _ := Iff.rfl

instance {X : Type} : LawfulShape (Const X) where
  all_mono _ _ := trivial
  all_and _ _ := trivial
  map_congr _ := rfl
  map_id _ := rfl
  map_map _ _ _ := rfl
  all_map _ _ _ := Iff.rfl

instance {S T : Type → Type} [Shape S] [Shape T] [AllWires S] [AllWires T]
    [LawfulShape S] [LawfulShape T] : LawfulShape (Both S T) where
  all_mono h hs := ⟨LawfulShape.all_mono h hs.1, LawfulShape.all_mono h hs.2⟩
  all_and h1 h2 := ⟨LawfulShape.all_and h1.1 h2.1, LawfulShape.all_and h1.2 h2.2⟩
  map_congr h := Prod.ext (LawfulShape.map_congr h.1) (LawfulShape.map_congr h.2)
  map_id s := Prod.ext (LawfulShape.map_id s.1) (LawfulShape.map_id s.2)
  map_map g f s := Prod.ext (LawfulShape.map_map g f s.1) (LawfulShape.map_map g f s.2)
  all_map P f s := by
    change (AllWires.all P (Shape.map f s.1) ∧ AllWires.all P (Shape.map f s.2)) ↔ _
    rw [LawfulShape.all_map, LawfulShape.all_map]
    rfl

instance {S : Type → Type} [Shape S] [AllWires S] [LawfulShape S] {k : Nat} :
    LawfulShape (VecOf S k) where
  all_mono h hs i hi := LawfulShape.all_mono h (hs i hi)
  all_and h1 h2 i hi := LawfulShape.all_and (h1 i hi) (h2 i hi)
  map_congr h := by
    ext i hi
    change (Vector.map (Shape.map _) _)[i] = (Vector.map (Shape.map _) _)[i]
    simp only [Vector.getElem_map]
    exact LawfulShape.map_congr (h i hi)
  map_id v := by
    ext i hi
    change (Vector.map (Shape.map _) v)[i] = v[i]
    simp only [Vector.getElem_map]
    exact LawfulShape.map_id v[i]
  map_map g f v := by
    ext i hi
    change (Vector.map (Shape.map g) (Vector.map (Shape.map f) v))[i] =
      (Vector.map (Shape.map (fun x => g (f x))) v)[i]
    simp only [Vector.getElem_map]
    exact LawfulShape.map_map g f v[i]
  all_map P f v := by
    change (∀ (i : Nat) (hi : i < k), AllWires.all P (Vector.map (Shape.map f) v)[i]) ↔ _
    simp only [Vector.getElem_map, LawfulShape.all_map]
    rfl

instance {S : Type → Type} [Shape S] [AllWires S] [LawfulShape S] :
    LawfulShape (ListOf S) where
  all_mono h hs x hx := LawfulShape.all_mono h (hs x hx)
  all_and h1 h2 x hx := LawfulShape.all_and (h1 x hx) (h2 x hx)
  map_congr h := by
    rename_i α β f g xs
    induction xs with
    | nil => rfl
    | cons x xs ih =>
        change Shape.map f x :: List.map (Shape.map f) xs =
          Shape.map g x :: List.map (Shape.map g) xs
        exact congrArg₂ List.cons
          (LawfulShape.map_congr (h x (List.mem_cons_self ..)))
          (ih (fun y hy => h y (List.mem_cons_of_mem _ hy)))
  map_id xs := by
    induction xs with
    | nil => rfl
    | cons x xs ih =>
        change Shape.map (fun x => x) x :: List.map (Shape.map (fun x => x)) xs = x :: xs
        exact congrArg₂ List.cons (LawfulShape.map_id x) ih
  map_map g f xs := by
    induction xs with
    | nil => rfl
    | cons x xs ih =>
        change Shape.map g (Shape.map f x) :: List.map (Shape.map g) (List.map (Shape.map f) xs) =
          Shape.map (fun x => g (f x)) x :: List.map (Shape.map (fun x => g (f x))) xs
        exact congrArg₂ List.cons (LawfulShape.map_map g f x) ih
  all_map P f xs := by
    change (∀ x ∈ List.map (Shape.map f) xs, AllWires.all P x) ↔ _
    simp only [List.mem_map, forall_exists_index, and_imp, forall_apply_eq_imp_iff₂,
      LawfulShape.all_map]
    rfl

instance {S : Type → Type} [Shape S] [AllWires S] [LawfulShape S] :
    LawfulShape (ArrayOf S) where
  all_mono h hs i hi := LawfulShape.all_mono h (hs i hi)
  all_and h1 h2 i hi := LawfulShape.all_and (h1 i hi) (h2 i hi)
  map_congr h := by
    rename_i α β f g a
    apply Array.ext
    · change (a.map (Shape.map f)).size = (a.map (Shape.map g)).size; simp
    · intro i hi1 hi2
      have hi : i < a.size := by simpa [Shape.map] using hi1
      change (a.map (Shape.map f))[i] = (a.map (Shape.map g))[i]
      simp only [Array.getElem_map]
      exact LawfulShape.map_congr (h i hi)
  map_id a := by
    apply Array.ext
    · change (a.map (Shape.map (fun x => x))).size = a.size; simp
    · intro i hi1 hi2
      change (a.map (Shape.map (fun x => x)))[i] = a[i]
      simp only [Array.getElem_map]
      exact LawfulShape.map_id a[i]
  map_map g f a := by
    apply Array.ext
    · change ((a.map (Shape.map f)).map (Shape.map g)).size =
        (a.map (Shape.map (fun x => g (f x)))).size
      simp
    · intro i hi1 hi2
      have hi : i < a.size := by simpa [Shape.map] using hi2
      change ((a.map (Shape.map f)).map (Shape.map g))[i] =
        (a.map (Shape.map (fun x => g (f x))))[i]
      simp only [Array.getElem_map]
      exact LawfulShape.map_map g f a[i]
  all_map P f a := by
    change (∀ (i : Nat) (hi : i < (a.map (Shape.map f)).size),
      AllWires.all P (a.map (Shape.map f))[i]) ↔ _
    simp only [Array.size_map, Array.getElem_map, LawfulShape.all_map]
    rfl

end CoreInstances

/-! ## Gadget & Nova `LawfulShape` instances -/

section GadgetInstances

/-- Low-priority defeq `AllWires` instance for `IVCStateHashInput` (matches `Causality.NovaAugmented`
definitionally so both modules coexist cleanly until `Causality/` is retired in Wave 2a). -/
instance (priority := low) instAllWiresIVCStateHashInputShape {stateArity ioArity k : Nat} :
    AllWires (IVCStateHashInput stateArity ioArity k) where
  all P inp :=
    P inp.ppDigest ∧
    P inp.i ∧
    (∀ (j : Nat) (hj : j < stateArity), P inp.z0[j]) ∧
    (∀ (j : Nat) (hj : j < stateArity), P inp.zi[j]) ∧
    AllWires.all P inp.U ∧
    P inp.r

/-- Low-priority defeq `AllWires` instance for `IVCHashOut` (matches `Causality.NovaAugmented`
definitionally). -/
instance (priority := low) instAllWiresIVCHashOutShape {k : Nat} : AllWires (IVCHashOut k) where
  all P out := P out.hNative ∧ AllWires.all P out.hLimbs

private theorem vector_map_congr {k : Nat} {α β : Type} {f g : α → β} {v : Vector α k}
    (h : ∀ (i : Nat) (hi : i < k), f v[i] = g v[i]) : v.map f = v.map g := by
  ext i hi; simp only [Vector.getElem_map]; exact h i hi

private theorem vector_map_id {k : Nat} {α : Type} (v : Vector α k) :
    v.map (fun x => x) = v := by
  ext i hi; simp

private theorem vector_map_map {k : Nat} {α β γ : Type} (g : β → γ) (f : α → β) (v : Vector α k) :
    (v.map f).map g = v.map (fun x => g (f x)) := by
  ext i hi; simp

instance : LawfulShape Ptr where
  all_mono h hs := ⟨h _ hs.1, h _ hs.2⟩
  all_and h1 h2 := ⟨⟨h1.1, h2.1⟩, ⟨h1.2, h2.2⟩⟩
  map_congr h := by cases ‹Ptr _›; exact congrArg₂ Ptr.mk h.1 h.2
  map_id p := by cases p; rfl
  map_map _ _ p := by cases p; rfl
  all_map _ _ _ := Iff.rfl

instance : LawfulShape CurvePoint where
  all_mono h hs := ⟨h _ hs.1, h _ hs.2.1, h _ hs.2.2⟩
  all_and h1 h2 := ⟨⟨h1.1, h2.1⟩, ⟨h1.2.1, h2.2.1⟩, ⟨h1.2.2, h2.2.2⟩⟩
  map_congr h := by
    cases ‹CurvePoint _›
    change CurvePoint.mk _ _ _ = CurvePoint.mk _ _ _
    rw [h.1, h.2.1, h.2.2]
  map_id p := by cases p; rfl
  map_map _ _ p := by cases p; rfl
  all_map _ _ _ := Iff.rfl

instance {k : Nat} : LawfulShape (ScalarMulInput k) where
  all_mono h hs := ⟨LawfulShape.all_mono h hs.1, fun i hi => h _ (hs.2 i hi)⟩
  all_and h1 h2 := ⟨LawfulShape.all_and h1.1 h2.1, fun i hi => ⟨h1.2 i hi, h2.2 i hi⟩⟩
  map_congr h := by
    cases ‹ScalarMulInput k _›
    exact congrArg₂ ScalarMulInput.mk (LawfulShape.map_congr h.1) (vector_map_congr h.2)
  map_id s := by
    cases s
    exact congrArg₂ ScalarMulInput.mk (LawfulShape.map_id _) (vector_map_id _)
  map_map g f s := by
    cases s
    exact congrArg₂ ScalarMulInput.mk (LawfulShape.map_map g f _) (vector_map_map g f _)
  all_map P f s := by
    change (AllWires.all P (Shape.map f s.point) ∧ ∀ (i : Nat) (hi : i < k), P (s.bits.map f)[i]) ↔ _
    simp only [LawfulShape.all_map, Vector.getElem_map]
    rfl

instance {rate : Nat} : LawfulShape (TranscriptState rate) where
  all_mono h hs i hi := h _ (hs i hi)
  all_and h1 h2 i hi := ⟨h1 i hi, h2 i hi⟩
  map_congr h := by
    cases ‹TranscriptState rate _›
    simp only [Shape.map, TranscriptState.map, TranscriptState.mk.injEq, and_true]
    exact vector_map_congr h
  map_id st := by
    cases st
    simp only [Shape.map, TranscriptState.map, TranscriptState.mk.injEq, and_true]
    exact vector_map_id _
  map_map g f st := by
    cases st
    simp only [Shape.map, TranscriptState.map, TranscriptState.mk.injEq, and_true]
    exact vector_map_map g f _
  all_map P f st := by
    simp only [allWires_transcriptState, Shape.map, TranscriptState.map, Vector.getElem_map]

instance {k : Nat} : LawfulShape (Limbs k) where
  all_mono h hs i hi := h _ (hs i hi)
  all_and h1 h2 i hi := ⟨h1 i hi, h2 i hi⟩
  map_congr h := by cases ‹Limbs k _›; exact congrArg Limbs.mk (vector_map_congr h)
  map_id x := by cases x; exact congrArg Limbs.mk (vector_map_id _)
  map_map g f x := by cases x; exact congrArg Limbs.mk (vector_map_map g f _)
  all_map P f x := by simp only [allWires_limbs, Shape.map, Vector.getElem_map]

instance {k : Nat} : LawfulShape (LimbsAddOut k) where
  all_mono h hs := ⟨LawfulShape.all_mono h hs.1, h _ hs.2⟩
  all_and h1 h2 := ⟨LawfulShape.all_and h1.1 h2.1, ⟨h1.2, h2.2⟩⟩
  map_congr h := by
    cases ‹LimbsAddOut k _›
    exact congrArg₂ LimbsAddOut.mk (LawfulShape.map_congr h.1) h.2
  map_id o := by cases o; exact congrArg₂ LimbsAddOut.mk (LawfulShape.map_id _) rfl
  map_map g f o := by cases o; exact congrArg₂ LimbsAddOut.mk (LawfulShape.map_map g f _) rfl
  all_map P f o := by
    change (AllWires.all P (Shape.map f o.sum) ∧ P (f o.carry)) ↔ _
    rw [LawfulShape.all_map]
    rfl

instance {k : Nat} : LawfulShape (LimbsMulModOut k) where
  all_mono h hs := ⟨LawfulShape.all_mono h hs.1, LawfulShape.all_mono h hs.2⟩
  all_and h1 h2 := ⟨LawfulShape.all_and h1.1 h2.1, LawfulShape.all_and h1.2 h2.2⟩
  map_congr h := by
    cases ‹LimbsMulModOut k _›
    exact congrArg₂ LimbsMulModOut.mk (LawfulShape.map_congr h.1) (LawfulShape.map_congr h.2)
  map_id o := by
    cases o; exact congrArg₂ LimbsMulModOut.mk (LawfulShape.map_id _) (LawfulShape.map_id _)
  map_map g f o := by
    cases o
    exact congrArg₂ LimbsMulModOut.mk (LawfulShape.map_map g f _) (LawfulShape.map_map g f _)
  all_map P f o := by
    change (AllWires.all P (Shape.map f o.quot) ∧ AllWires.all P (Shape.map f o.rem)) ↔ _
    rw [LawfulShape.all_map, LawfulShape.all_map]
    rfl

instance {d : Nat} : LawfulShape (MerkleInput d) where
  all_mono h hs := ⟨h _ hs.1, fun i hi => h _ (hs.2.1 i hi), fun i hi => h _ (hs.2.2 i hi)⟩
  all_and h1 h2 :=
    ⟨⟨h1.1, h2.1⟩, fun i hi => ⟨h1.2.1 i hi, h2.2.1 i hi⟩, fun i hi => ⟨h1.2.2 i hi, h2.2.2 i hi⟩⟩
  map_congr h := by
    cases ‹MerkleInput d _›
    change MerkleInput.mk _ _ _ = MerkleInput.mk _ _ _
    rw [h.1, vector_map_congr h.2.1, vector_map_congr h.2.2]
  map_id m := by
    cases m
    change MerkleInput.mk _ _ _ = MerkleInput.mk _ _ _
    rw [vector_map_id, vector_map_id]
  map_map g f m := by
    cases m with
    | mk leaf siblings isRight =>
      show MerkleInput.mk (g (f leaf)) ((siblings.map f).map g) ((isRight.map f).map g) = _
      rw [vector_map_map, vector_map_map]; rfl
  all_map P f m := by simp only [allWires_merkleInput, Shape.map, Vector.getElem_map]

instance {d : Nat} : LawfulShape (MerkleVerifyInput d) where
  all_mono h hs := ⟨LawfulShape.all_mono h hs.1, h _ hs.2⟩
  all_and h1 h2 := ⟨LawfulShape.all_and h1.1 h2.1, ⟨h1.2, h2.2⟩⟩
  map_congr h := by
    cases ‹MerkleVerifyInput d _›
    exact congrArg₂ MerkleVerifyInput.mk (LawfulShape.map_congr h.1) h.2
  map_id m := by cases m; exact congrArg₂ MerkleVerifyInput.mk (LawfulShape.map_id _) rfl
  map_map g f m := by cases m; exact congrArg₂ MerkleVerifyInput.mk (LawfulShape.map_map g f _) rfl
  all_map P f m := by
    change (AllWires.all P (Shape.map f m.path) ∧ P (f m.root)) ↔ _
    rw [LawfulShape.all_map]
    rfl

instance : LawfulShape RelaxedR1CSInstance where
  all_mono h hs := ⟨LawfulShape.all_mono h hs.1, LawfulShape.all_mono h hs.2.1, h _ hs.2.2.1, h _ hs.2.2.2⟩
  all_and h1 h2 :=
    ⟨LawfulShape.all_and h1.1 h2.1, LawfulShape.all_and h1.2.1 h2.2.1,
     ⟨h1.2.2.1, h2.2.2.1⟩, ⟨h1.2.2.2, h2.2.2.2⟩⟩
  map_congr h := by
    cases ‹RelaxedR1CSInstance _›
    change RelaxedR1CSInstance.mk _ _ _ _ = RelaxedR1CSInstance.mk _ _ _ _
    rw [LawfulShape.map_congr h.1, LawfulShape.map_congr h.2.1, h.2.2.1, h.2.2.2]
  map_id inst := by
    cases inst
    change RelaxedR1CSInstance.mk _ _ _ _ = RelaxedR1CSInstance.mk _ _ _ _
    rw [LawfulShape.map_id, LawfulShape.map_id]
  map_map g f inst := by
    cases inst with
    | mk commW commE u x =>
      show RelaxedR1CSInstance.mk (Shape.map g (Shape.map f commW))
        (Shape.map g (Shape.map f commE)) (g (f u)) (g (f x)) = _
      rw [LawfulShape.map_map, LawfulShape.map_map]; rfl
  all_map P f inst := by
    change (AllWires.all P (Shape.map f inst.commW) ∧ AllWires.all P (Shape.map f inst.commE) ∧
      P (f inst.u) ∧ P (f inst.x)) ↔ _
    rw [LawfulShape.all_map, LawfulShape.all_map]
    rfl

instance : LawfulShape R1CSInstance where
  all_mono h hs := ⟨LawfulShape.all_mono h hs.1, h _ hs.2⟩
  all_and h1 h2 := ⟨LawfulShape.all_and h1.1 h2.1, ⟨h1.2, h2.2⟩⟩
  map_congr h := by
    cases ‹R1CSInstance _›
    exact congrArg₂ R1CSInstance.mk (LawfulShape.map_congr h.1) h.2
  map_id inst := by cases inst; exact congrArg₂ R1CSInstance.mk (LawfulShape.map_id _) rfl
  map_map g f inst := by cases inst; exact congrArg₂ R1CSInstance.mk (LawfulShape.map_map g f _) rfl
  all_map P f inst := by
    change (AllWires.all P (Shape.map f inst.commW) ∧ P (f inst.x)) ↔ _
    rw [LawfulShape.all_map]
    rfl

instance {k : Nat} : LawfulShape (NovaFoldInput k) where
  all_mono h hs :=
    ⟨LawfulShape.all_mono h hs.1, LawfulShape.all_mono h hs.2.1, LawfulShape.all_mono h hs.2.2.1,
     h _ hs.2.2.2.1, fun i hi => h _ (hs.2.2.2.2 i hi)⟩
  all_and h1 h2 :=
    ⟨LawfulShape.all_and h1.1 h2.1, LawfulShape.all_and h1.2.1 h2.2.1,
     LawfulShape.all_and h1.2.2.1 h2.2.2.1, ⟨h1.2.2.2.1, h2.2.2.2.1⟩,
     fun i hi => ⟨h1.2.2.2.2 i hi, h2.2.2.2.2 i hi⟩⟩
  map_congr h := by
    cases ‹NovaFoldInput k _›
    change NovaFoldInput.mk _ _ _ _ _ = NovaFoldInput.mk _ _ _ _ _
    rw [LawfulShape.map_congr h.1, LawfulShape.map_congr h.2.1, LawfulShape.map_congr h.2.2.1,
      h.2.2.2.1, vector_map_congr h.2.2.2.2]
  map_id inp := by
    cases inp
    change NovaFoldInput.mk _ _ _ _ _ = NovaFoldInput.mk _ _ _ _ _
    rw [LawfulShape.map_id, LawfulShape.map_id, LawfulShape.map_id, vector_map_id]
  map_map g f inp := by
    cases inp with
    | mk running fresh commT r rBits =>
      show NovaFoldInput.mk (Shape.map g (Shape.map f running)) (Shape.map g (Shape.map f fresh))
        (Shape.map g (Shape.map f commT)) (g (f r)) ((rBits.map f).map g) = _
      rw [LawfulShape.map_map, LawfulShape.map_map, LawfulShape.map_map, vector_map_map]; rfl
  all_map P f inp := by
    change (AllWires.all P (Shape.map f inp.running) ∧ AllWires.all P (Shape.map f inp.fresh) ∧
      AllWires.all P (Shape.map f inp.commT) ∧ P (f inp.r) ∧
      ∀ (i : Nat) (hi : i < k), P (inp.rBits.map f)[i]) ↔ _
    simp only [LawfulShape.all_map, Vector.getElem_map]
    rfl

instance : LawfulShape NovaNIFSInput where
  all_mono h hs :=
    ⟨h _ hs.1, LawfulShape.all_mono h hs.2.1, LawfulShape.all_mono h hs.2.2.1,
     LawfulShape.all_mono h hs.2.2.2⟩
  all_and h1 h2 :=
    ⟨⟨h1.1, h2.1⟩, LawfulShape.all_and h1.2.1 h2.2.1, LawfulShape.all_and h1.2.2.1 h2.2.2.1,
     LawfulShape.all_and h1.2.2.2 h2.2.2.2⟩
  map_congr h := by
    cases ‹NovaNIFSInput _›
    change NovaNIFSInput.mk _ _ _ _ = NovaNIFSInput.mk _ _ _ _
    rw [h.1, LawfulShape.map_congr h.2.1, LawfulShape.map_congr h.2.2.1, LawfulShape.map_congr h.2.2.2]
  map_id inp := by
    cases inp
    change NovaNIFSInput.mk _ _ _ _ = NovaNIFSInput.mk _ _ _ _
    rw [LawfulShape.map_id, LawfulShape.map_id, LawfulShape.map_id]
  map_map g f inp := by
    cases inp with
    | mk ppDigest running fresh commT =>
      show NovaNIFSInput.mk (g (f ppDigest)) (Shape.map g (Shape.map f running))
        (Shape.map g (Shape.map f fresh)) (Shape.map g (Shape.map f commT)) = _
      rw [LawfulShape.map_map, LawfulShape.map_map, LawfulShape.map_map]; rfl
  all_map P f inp := by
    change (P (f inp.ppDigest) ∧ AllWires.all P (Shape.map f inp.running) ∧
      AllWires.all P (Shape.map f inp.fresh) ∧ AllWires.all P (Shape.map f inp.commT)) ↔ _
    rw [LawfulShape.all_map, LawfulShape.all_map, LawfulShape.all_map]
    rfl

instance {arity k : Nat} : LawfulShape (CycleRelaxedR1CSInstance arity k) where
  all_mono h hs :=
    ⟨LawfulShape.all_mono h hs.1, LawfulShape.all_mono h hs.2.1, h _ hs.2.2.1,
     fun i hi => LawfulShape.all_mono h (hs.2.2.2 i hi)⟩
  all_and h1 h2 :=
    ⟨LawfulShape.all_and h1.1 h2.1, LawfulShape.all_and h1.2.1 h2.2.1, ⟨h1.2.2.1, h2.2.2.1⟩,
     fun i hi => LawfulShape.all_and (h1.2.2.2 i hi) (h2.2.2.2 i hi)⟩
  map_congr h := by
    cases ‹CycleRelaxedR1CSInstance arity k _› with
    | mk commW commE u x =>
      show CycleRelaxedR1CSInstance.mk (Shape.map _ commW) (Shape.map _ commE) _
        (Shape.map (T := VecOf (Limbs k) arity) _ x) =
        CycleRelaxedR1CSInstance.mk (Shape.map _ commW) (Shape.map _ commE) _
        (Shape.map (T := VecOf (Limbs k) arity) _ x)
      rw [LawfulShape.map_congr h.1, LawfulShape.map_congr h.2.1, h.2.2.1,
        LawfulShape.map_congr (S := VecOf (Limbs k) arity) h.2.2.2]
  map_id inst := by
    cases inst with
    | mk commW commE u x =>
      show CycleRelaxedR1CSInstance.mk (Shape.map _ commW) (Shape.map _ commE) u
        (Shape.map (T := VecOf (Limbs k) arity) _ x) = _
      rw [LawfulShape.map_id, LawfulShape.map_id,
        LawfulShape.map_id (S := VecOf (Limbs k) arity)]
  map_map g f inst := by
    cases inst with
    | mk commW commE u x =>
      show CycleRelaxedR1CSInstance.mk (Shape.map g (Shape.map f commW))
        (Shape.map g (Shape.map f commE)) (g (f u))
        (Shape.map (T := VecOf (Limbs k) arity) g (Shape.map (T := VecOf (Limbs k) arity) f x)) = _
      rw [LawfulShape.map_map, LawfulShape.map_map,
        LawfulShape.map_map (S := VecOf (Limbs k) arity)]; rfl
  all_map P f inst := by
    change (AllWires.all P (Shape.map f inst.commW) ∧ AllWires.all P (Shape.map f inst.commE) ∧
      P (f inst.u) ∧ ∀ (i : Nat) (hi : i < arity), AllWires.all P (inst.x.map (Shape.map f))[i]) ↔ _
    simp only [Vector.getElem_map, LawfulShape.all_map]
    rfl

instance {arity k : Nat} : LawfulShape (CycleR1CSInstance arity k) where
  all_mono h hs :=
    ⟨LawfulShape.all_mono h hs.1, fun i hi => LawfulShape.all_mono h (hs.2 i hi)⟩
  all_and h1 h2 :=
    ⟨LawfulShape.all_and h1.1 h2.1, fun i hi => LawfulShape.all_and (h1.2 i hi) (h2.2 i hi)⟩
  map_congr h := by
    cases ‹CycleR1CSInstance arity k _›
    exact congrArg₂ CycleR1CSInstance.mk (LawfulShape.map_congr h.1)
      (LawfulShape.map_congr (S := VecOf (Limbs k) arity) h.2)
  map_id inst := by
    cases inst
    exact congrArg₂ CycleR1CSInstance.mk (LawfulShape.map_id _)
      (LawfulShape.map_id (S := VecOf (Limbs k) arity) _)
  map_map g f inst := by
    cases inst
    exact congrArg₂ CycleR1CSInstance.mk (LawfulShape.map_map g f _)
      (LawfulShape.map_map (S := VecOf (Limbs k) arity) g f _)
  all_map P f inst := by
    change (AllWires.all P (Shape.map f inst.commW) ∧
      ∀ (i : Nat) (hi : i < arity), AllWires.all P (inst.x.map (Shape.map f))[i]) ↔ _
    simp only [Vector.getElem_map, LawfulShape.all_map]
    rfl

instance {arity k chBits : Nat} : LawfulShape (CycleNovaFoldInput arity k chBits) where
  all_mono h hs :=
    ⟨LawfulShape.all_mono h hs.1, LawfulShape.all_mono h hs.2.1, LawfulShape.all_mono h hs.2.2.1,
     h _ hs.2.2.2.1, fun i hi => h _ (hs.2.2.2.2.1 i hi), LawfulShape.all_mono h hs.2.2.2.2.2⟩
  all_and h1 h2 :=
    ⟨LawfulShape.all_and h1.1 h2.1, LawfulShape.all_and h1.2.1 h2.2.1,
     LawfulShape.all_and h1.2.2.1 h2.2.2.1, ⟨h1.2.2.2.1, h2.2.2.2.1⟩,
     fun i hi => ⟨h1.2.2.2.2.1 i hi, h2.2.2.2.2.1 i hi⟩,
     LawfulShape.all_and h1.2.2.2.2.2 h2.2.2.2.2.2⟩
  map_congr h := by
    cases ‹CycleNovaFoldInput arity k chBits _›
    change CycleNovaFoldInput.mk _ _ _ _ _ _ = CycleNovaFoldInput.mk _ _ _ _ _ _
    rw [LawfulShape.map_congr h.1, LawfulShape.map_congr h.2.1, LawfulShape.map_congr h.2.2.1,
      h.2.2.2.1, vector_map_congr h.2.2.2.2.1, LawfulShape.map_congr h.2.2.2.2.2]
  map_id inp := by
    cases inp
    change CycleNovaFoldInput.mk _ _ _ _ _ _ = CycleNovaFoldInput.mk _ _ _ _ _ _
    rw [LawfulShape.map_id, LawfulShape.map_id, LawfulShape.map_id, vector_map_id,
      LawfulShape.map_id]
  map_map g f inp := by
    cases inp with
    | mk running fresh commT r rBits rLimbs =>
      show CycleNovaFoldInput.mk (Shape.map g (Shape.map f running))
        (Shape.map g (Shape.map f fresh)) (Shape.map g (Shape.map f commT)) (g (f r))
        ((rBits.map f).map g) (Shape.map g (Shape.map f rLimbs)) = _
      rw [LawfulShape.map_map, LawfulShape.map_map, LawfulShape.map_map, vector_map_map,
        LawfulShape.map_map]; rfl
  all_map P f inp := by
    change (AllWires.all P (Shape.map f inp.running) ∧ AllWires.all P (Shape.map f inp.fresh) ∧
      AllWires.all P (Shape.map f inp.commT) ∧ P (f inp.r) ∧
      (∀ (i : Nat) (hi : i < chBits), P (inp.rBits.map f)[i]) ∧
      AllWires.all P (Shape.map f inp.rLimbs)) ↔ _
    simp only [Vector.getElem_map, LawfulShape.all_map]
    rfl

instance {arity k : Nat} : LawfulShape (CycleNovaNIFSInput arity k) where
  all_mono h hs :=
    ⟨h _ hs.1, LawfulShape.all_mono h hs.2.1, LawfulShape.all_mono h hs.2.2.1,
     LawfulShape.all_mono h hs.2.2.2⟩
  all_and h1 h2 :=
    ⟨⟨h1.1, h2.1⟩, LawfulShape.all_and h1.2.1 h2.2.1, LawfulShape.all_and h1.2.2.1 h2.2.2.1,
     LawfulShape.all_and h1.2.2.2 h2.2.2.2⟩
  map_congr h := by
    cases ‹CycleNovaNIFSInput arity k _›
    change CycleNovaNIFSInput.mk _ _ _ _ = CycleNovaNIFSInput.mk _ _ _ _
    rw [h.1, LawfulShape.map_congr h.2.1, LawfulShape.map_congr h.2.2.1, LawfulShape.map_congr h.2.2.2]
  map_id inp := by
    cases inp
    change CycleNovaNIFSInput.mk _ _ _ _ = CycleNovaNIFSInput.mk _ _ _ _
    rw [LawfulShape.map_id, LawfulShape.map_id, LawfulShape.map_id]
  map_map g f inp := by
    cases inp with
    | mk ppDigest running fresh commT =>
      show CycleNovaNIFSInput.mk (g (f ppDigest)) (Shape.map g (Shape.map f running))
        (Shape.map g (Shape.map f fresh)) (Shape.map g (Shape.map f commT)) = _
      rw [LawfulShape.map_map, LawfulShape.map_map, LawfulShape.map_map]; rfl
  all_map P f inp := by
    change (P (f inp.ppDigest) ∧ AllWires.all P (Shape.map f inp.running) ∧
      AllWires.all P (Shape.map f inp.fresh) ∧ AllWires.all P (Shape.map f inp.commT)) ↔ _
    rw [LawfulShape.all_map, LawfulShape.all_map, LawfulShape.all_map]
    rfl

instance {stateArity ioArity k : Nat} : LawfulShape (IVCStateHashInput stateArity ioArity k) where
  all_mono h hs :=
    ⟨h _ hs.1, h _ hs.2.1, fun j hj => h _ (hs.2.2.1 j hj), fun j hj => h _ (hs.2.2.2.1 j hj),
     LawfulShape.all_mono h hs.2.2.2.2.1, h _ hs.2.2.2.2.2⟩
  all_and h1 h2 :=
    ⟨⟨h1.1, h2.1⟩, ⟨h1.2.1, h2.2.1⟩,
     fun j hj => ⟨h1.2.2.1 j hj, h2.2.2.1 j hj⟩,
     fun j hj => ⟨h1.2.2.2.1 j hj, h2.2.2.2.1 j hj⟩,
     LawfulShape.all_and h1.2.2.2.2.1 h2.2.2.2.2.1, ⟨h1.2.2.2.2.2, h2.2.2.2.2.2⟩⟩
  map_congr h := by
    cases ‹IVCStateHashInput stateArity ioArity k _›
    change IVCStateHashInput.mk _ _ _ _ _ _ = IVCStateHashInput.mk _ _ _ _ _ _
    rw [h.1, h.2.1, vector_map_congr h.2.2.1, vector_map_congr h.2.2.2.1,
      LawfulShape.map_congr h.2.2.2.2.1, h.2.2.2.2.2]
  map_id inp := by
    cases inp
    change IVCStateHashInput.mk _ _ _ _ _ _ = IVCStateHashInput.mk _ _ _ _ _ _
    rw [vector_map_id, vector_map_id, LawfulShape.map_id]
  map_map g f inp := by
    cases inp with
    | mk ppDigest i z0 zi U r =>
      show IVCStateHashInput.mk (g (f ppDigest)) (g (f i))
        ((z0.map f).map g) ((zi.map f).map g) (Shape.map g (Shape.map f U)) (g (f r)) = _
      rw [vector_map_map, vector_map_map, LawfulShape.map_map]; rfl
  all_map P f inp := by
    change (P (f inp.ppDigest) ∧ P (f inp.i) ∧
      (∀ (j : Nat) (hj : j < stateArity), P (inp.z0.map f)[j]) ∧
      (∀ (j : Nat) (hj : j < stateArity), P (inp.zi.map f)[j]) ∧
      AllWires.all P (Shape.map f inp.U) ∧ P (f inp.r)) ↔ _
    simp only [Vector.getElem_map, LawfulShape.all_map]
    rfl

instance {k : Nat} : LawfulShape (IVCHashOut k) where
  all_mono h hs := ⟨h _ hs.1, LawfulShape.all_mono h hs.2⟩
  all_and h1 h2 := ⟨⟨h1.1, h2.1⟩, LawfulShape.all_and h1.2 h2.2⟩
  map_congr h := by
    cases ‹IVCHashOut k _›
    exact congrArg₂ IVCHashOut.mk h.1 (LawfulShape.map_congr h.2)
  map_id out := by cases out; exact congrArg₂ IVCHashOut.mk rfl (LawfulShape.map_id _)
  map_map g f out := by cases out; exact congrArg₂ IVCHashOut.mk rfl (LawfulShape.map_map g f _)
  all_map P f out := by
    change (P (f out.hNative) ∧ AllWires.all P (Shape.map f out.hLimbs)) ↔ _
    rw [LawfulShape.all_map]
    rfl

end GadgetInstances

/-! ## Additional `LawfulPubShape` offset & `wfBelow` laws -/

section PubShapeOffsetLaws

attribute [grind =]
  pubWidth_single pubWidth_unitShape
  pubWidth_ptr pubWidth_curvePoint pubWidth_limbs
  pubWidth_r1csInstance pubWidth_relaxedR1CSInstance
  pubWidth_cycleR1CSInstance pubWidth_cycleRelaxedR1CSInstance

variable {T : Type → Type} [PubShape T] [AllWires T] [LawfulPubShape T]

/-- Public-input wires have `auxBelow n` for every watermark `n`. -/
theorem LawfulPubShape.pubWires_auxBelow_any [LawfulShape T] {F : Type} (offset n : Nat) :
    AllWires.all (T := T) (Lin.auxBelow n) (PubShape.pubWires (T := T) (F := F) offset) :=
  LawfulShape.all_auxBelow_mono (Nat.zero_le n) (LawfulPubShape.pubWires_auxBelow (T := T) offset)

/-- Public-input wires satisfy `Lin.wfBelow false n` for every watermark `n`. -/
theorem LawfulPubShape.pubWires_wfBelow_false [LawfulShape T] {F : Type} (offset n : Nat) :
    AllWires.all (T := T) (Lin.wfBelow false n) (PubShape.pubWires (T := T) (F := F) offset) :=
  LawfulShape.all_wfBelow_false_iff.mpr (LawfulPubShape.pubWires_auxBelow_any (T := T) offset n)

/-- Evaluating `pubWires pre.size` against an array `pre ++ encodePub v ++ post` recovers `v`
directly — simplifying multi-field public-input offset reasoning. -/
theorem LawfulPubShape.evalShape_pubWires_append {F : Type} [PrimeField F]
    (v : T F) (pre post aux : Array F) :
    evalShape (In := T) (Env.ofArrays (pre ++ PubShape.encodePub (T := T) v ++ post) aux)
      (PubShape.pubWires (T := T) pre.size) = v := by
  apply LawfulPubShape.evalShape_pubWires_slice v (pre ++ PubShape.encodePub (T := T) v ++ post)
    aux pre.size
  intro i hi
  have hvsz : (PubShape.encodePub (T := T) v).size = PubShape.pubWidth (T := T) :=
    LawfulPubShape.encodePub_size v
  have hi_v : i < (PubShape.encodePub (T := T) v).size := hvsz ▸ hi
  have hi_pre : pre.size + i < (pre ++ PubShape.encodePub (T := T) v).size := by
    simp [hvsz, hi]
  have hi_all : pre.size + i < (pre ++ PubShape.encodePub (T := T) v ++ post).size := by
    simp; omega
  have hgetD : ∀ (a : Array F) (j : Nat) (hj : j < a.size), a.getD j 0 = a[j] := fun a j hj => by
    simp [Array.getD, hj]
  rw [hgetD _ _ hi_all, hgetD _ _ hi_v]
  rw [Array.getElem_append_left hi_pre, Array.getElem_append_right (Nat.le_add_right _ _)]
  simp

end PubShapeOffsetLaws

/-! ## `ShapeOps`: generic structural zipping, equality assertions, and muxes -/

/-- Structural zipping operations for a `LawfulShape` container `S`, supporting generic
`assertShapeEq`, `condAssertShapeEq`, and `selectShape` circuits with single-pass `@[spec]` rules
proved in `LurkProofs.CircuitWP`. -/
class ShapeOps (S : Type → Type) [Shape S] [AllWires S] extends LawfulShape S where
  /-- Run a binary `Unit`-returning wire circuit across corresponding wires of two `S` containers. -/
  forZip : {F H : Type} → (Lin F → Lin F → Circuit F H Unit) → S (Lin F) → S (Lin F) → Circuit F H Unit
  /-- Run a binary wire-returning circuit across corresponding wires of two `S` containers. -/
  zipWith : {F H : Type} → (Lin F → Lin F → Circuit F H (Lin F)) →
    S (Lin F) → S (Lin F) → Circuit F H (S (Lin F))
  /-- Pointwise binary relation lifted across two containers of shape `S`. -/
  rel : {α β : Type} → (α → β → Prop) → S α → S β → Prop
  rel_eq_iff : ∀ {α : Type} (a b : S α), rel (· = ·) a b ↔ a = b
  rel_map : ∀ {α β γ δ : Type} (R : γ → δ → Prop) (f : α → γ) (g : β → δ) (a : S α) (b : S β),
    rel R (Shape.map f a) (Shape.map g b) ↔ rel (fun x y => R (f x) (g y)) a b
  rel_mono : ∀ {α β : Type} {R R' : α → β → Prop} {a : S α} {b : S β},
    (∀ x y, R x y → R' x y) → rel R a b → rel R' a b
  rel_of_all : ∀ {α β : Type} {P : α → Prop} {Q : β → Prop} {a : S α} {b : S β},
    AllWires.all P a → AllWires.all Q b → rel (fun x y => P x ∧ Q y) a b
  rel_true : ∀ {α β : Type} (a : S α) (b : S β), rel (fun _ _ => True) a b

theorem ShapeOps.rel_const {S : Type → Type} [Shape S] [AllWires S] [ShapeOps S]
    {α β : Type} {P : Prop} {a : S α} {b : S β} (h : P) :
    ShapeOps.rel (fun _ _ => P) a b :=
  ShapeOps.rel_mono (fun _ _ _ => h) (ShapeOps.rel_true a b)

section GenericShapeGadgets

variable {F H : Type} [PrimeField F] {S : Type → Type} [Shape S] [AllWires S] [ShapeOps S]

/-- Generic structural equality assertion across all wires of a `ShapeOps` container `S`. -/
def assertShapeEq (a b : S (Lin F)) (label : String := "") : Circuit F H Unit :=
  ShapeOps.forZip (fun x y => assertEq x y label) a b

/-- Generic conditional structural equality assertion (`cond ≠ 0 → a = b`) across all wires of a
`ShapeOps` container `S`. -/
def condAssertShapeEq (cond : Lin F) (a b : S (Lin F)) (label : String := "") : Circuit F H Unit :=
  ShapeOps.forZip (fun x y => condAssertEq cond x y label) a b

/-- Generic wire-by-wire conditional selection (`if cond = 1 then a else b`) across all wires of a
`ShapeOps` container `S`. -/
def selectShape (cond : Lin F) (a b : S (Lin F)) : Circuit F H (S (Lin F)) :=
  ShapeOps.zipWith (fun x y => select cond x y) a b

end GenericShapeGadgets

section ShapeOpsInstances

instance : ShapeOps Single where
  forZip f a b := f a b
  zipWith f a b := f a b
  rel R a b := R a b
  rel_eq_iff _ _ := Iff.rfl
  rel_map _ _ _ _ _ := Iff.rfl
  rel_mono h hab := h _ _ hab
  rel_of_all ha hb := ⟨ha, hb⟩
  rel_true _ _ := trivial

instance : ShapeOps UnitShape where
  forZip _ _ _ := pure ()
  zipWith _ _ _ := pure ()
  rel _ _ _ := True
  rel_eq_iff a b := by cases a; cases b; simp
  rel_map _ _ _ _ _ := Iff.rfl
  rel_mono _ _ := trivial
  rel_of_all _ _ := trivial
  rel_true _ _ := trivial

instance {S T : Type → Type} [Shape S] [Shape T] [AllWires S] [AllWires T]
    [ShapeOps S] [ShapeOps T] : ShapeOps (Both S T) where
  forZip f a b := do
    ShapeOps.forZip f a.1 b.1
    ShapeOps.forZip f a.2 b.2
  zipWith f a b := do
    let r1 ← ShapeOps.zipWith f a.1 b.1
    let r2 ← ShapeOps.zipWith f a.2 b.2
    pure (r1, r2)
  rel R a b := ShapeOps.rel R a.1 b.1 ∧ ShapeOps.rel R a.2 b.2
  rel_eq_iff a b := by
    cases a; cases b
    simp [ShapeOps.rel_eq_iff]
  rel_map R f g a b := by
    change (ShapeOps.rel R (Shape.map f a.1) (Shape.map g b.1) ∧
      ShapeOps.rel R (Shape.map f a.2) (Shape.map g b.2)) ↔ _
    rw [ShapeOps.rel_map, ShapeOps.rel_map]
  rel_mono h hab := ⟨ShapeOps.rel_mono h hab.1, ShapeOps.rel_mono h hab.2⟩
  rel_of_all ha hb := ⟨ShapeOps.rel_of_all ha.1 hb.1, ShapeOps.rel_of_all ha.2 hb.2⟩
  rel_true a b := ⟨ShapeOps.rel_true a.1 b.1, ShapeOps.rel_true a.2 b.2⟩

instance {S : Type → Type} [Shape S] [AllWires S] [ShapeOps S] {k : Nat} :
    ShapeOps (VecOf S k) where
  forZip f a b :=
    Circuit.forFin k fun i => ShapeOps.forZip f a[i.1] b[i.1]
  zipWith f a b :=
    Circuit.mapVec (Vector.ofFn fun i : Fin k => (a[i.1], b[i.1])) fun pq =>
      ShapeOps.zipWith f pq.1 pq.2
  rel R a b := ∀ (i : Nat) (hi : i < k), ShapeOps.rel R a[i] b[i]
  rel_eq_iff a b := by
    constructor
    · intro h
      ext i hi
      exact (ShapeOps.rel_eq_iff a[i] b[i]).mp (h i hi)
    · intro h i hi
      subst h
      exact (ShapeOps.rel_eq_iff a[i] a[i]).mpr rfl
  rel_map R f g a b := by
    change (∀ (i : Nat) (hi : i < k),
      ShapeOps.rel R (a.map (Shape.map f))[i] (b.map (Shape.map g))[i]) ↔ _
    simp only [Vector.getElem_map, ShapeOps.rel_map]
  rel_mono h hab i hi := ShapeOps.rel_mono h (hab i hi)
  rel_of_all ha hb i hi := ShapeOps.rel_of_all (ha i hi) (hb i hi)
  rel_true a b i hi := ShapeOps.rel_true a[i] b[i]

instance : ShapeOps Ptr where
  forZip f a b := do
    f a.tag b.tag
    f a.hash b.hash
  zipWith f a b := do
    let tag ← f a.tag b.tag
    let hash ← f a.hash b.hash
    pure ⟨tag, hash⟩
  rel R a b := R a.tag b.tag ∧ R a.hash b.hash
  rel_eq_iff a b := by cases a; cases b; simp
  rel_map _ _ _ _ _ := Iff.rfl
  rel_mono h hab := ⟨h _ _ hab.1, h _ _ hab.2⟩
  rel_of_all ha hb := ⟨⟨ha.1, hb.1⟩, ⟨ha.2, hb.2⟩⟩
  rel_true _ _ := ⟨trivial, trivial⟩

instance : ShapeOps CurvePoint where
  forZip f a b := do
    f a.x b.x
    f a.y b.y
    f a.isInf b.isInf
  zipWith f a b := do
    let x ← f a.x b.x
    let y ← f a.y b.y
    let isInf ← f a.isInf b.isInf
    pure ⟨x, y, isInf⟩
  rel R a b := R a.x b.x ∧ R a.y b.y ∧ R a.isInf b.isInf
  rel_eq_iff a b := by cases a; cases b; simp
  rel_map _ _ _ _ _ := Iff.rfl
  rel_mono h hab := ⟨h _ _ hab.1, h _ _ hab.2.1, h _ _ hab.2.2⟩
  rel_of_all ha hb := ⟨⟨ha.1, hb.1⟩, ⟨ha.2.1, hb.2.1⟩, ⟨ha.2.2, hb.2.2⟩⟩
  rel_true _ _ := ⟨trivial, trivial, trivial⟩

instance {k : Nat} : ShapeOps (Limbs k) where
  forZip f a b := ShapeOps.forZip (S := Vec k) f a.limbs b.limbs
  zipWith f a b := do
    let limbs ← ShapeOps.zipWith (S := Vec k) f a.limbs b.limbs
    pure ⟨limbs⟩
  rel R a b := ∀ (i : Nat) (hi : i < k), R a.limbs[i] b.limbs[i]
  rel_eq_iff a b := by
    cases a; cases b
    simp only [Limbs.mk.injEq]
    constructor
    · intro h; ext i hi; exact h i hi
    · intro h i hi; rw [h]
  rel_map _ _ _ _ _ := by simp only [Shape.map, Vector.getElem_map]
  rel_mono h hab i hi := h _ _ (hab i hi)
  rel_of_all ha hb i hi := ⟨ha i hi, hb i hi⟩
  rel_true _ _ _ _ := trivial

instance : ShapeOps R1CSInstance where
  forZip f a b := do
    ShapeOps.forZip f a.commW b.commW
    f a.x b.x
  zipWith f a b := do
    let commW ← ShapeOps.zipWith f a.commW b.commW
    let x ← f a.x b.x
    pure ⟨commW, x⟩
  rel R a b := ShapeOps.rel R a.commW b.commW ∧ R a.x b.x
  rel_eq_iff a b := by cases a; cases b; simp [ShapeOps.rel_eq_iff]
  rel_map R f g a b := by
    change (ShapeOps.rel R (Shape.map f a.commW) (Shape.map g b.commW) ∧ R (f a.x) (g b.x)) ↔ _
    rw [ShapeOps.rel_map]
  rel_mono h hab := ⟨ShapeOps.rel_mono h hab.1, h _ _ hab.2⟩
  rel_of_all ha hb := ⟨ShapeOps.rel_of_all ha.1 hb.1, ⟨ha.2, hb.2⟩⟩
  rel_true a b := ⟨ShapeOps.rel_true a.commW b.commW, trivial⟩

instance : ShapeOps RelaxedR1CSInstance where
  forZip f a b := do
    ShapeOps.forZip f a.commW b.commW
    ShapeOps.forZip f a.commE b.commE
    f a.u b.u
    f a.x b.x
  zipWith f a b := do
    let commW ← ShapeOps.zipWith f a.commW b.commW
    let commE ← ShapeOps.zipWith f a.commE b.commE
    let u ← f a.u b.u
    let x ← f a.x b.x
    pure ⟨commW, commE, u, x⟩
  rel R a b :=
    ShapeOps.rel R a.commW b.commW ∧ ShapeOps.rel R a.commE b.commE ∧ R a.u b.u ∧ R a.x b.x
  rel_eq_iff a b := by cases a; cases b; simp [ShapeOps.rel_eq_iff]
  rel_map R f g a b := by
    change (ShapeOps.rel R (Shape.map f a.commW) (Shape.map g b.commW) ∧
      ShapeOps.rel R (Shape.map f a.commE) (Shape.map g b.commE) ∧
      R (f a.u) (g b.u) ∧ R (f a.x) (g b.x)) ↔ _
    rw [ShapeOps.rel_map, ShapeOps.rel_map]
  rel_mono h hab :=
    ⟨ShapeOps.rel_mono h hab.1, ShapeOps.rel_mono h hab.2.1, h _ _ hab.2.2.1, h _ _ hab.2.2.2⟩
  rel_of_all ha hb :=
    ⟨ShapeOps.rel_of_all ha.1 hb.1, ShapeOps.rel_of_all ha.2.1 hb.2.1,
     ⟨ha.2.2.1, hb.2.2.1⟩, ⟨ha.2.2.2, hb.2.2.2⟩⟩
  rel_true a b :=
    ⟨ShapeOps.rel_true a.commW b.commW, ShapeOps.rel_true a.commE b.commE, trivial, trivial⟩

instance {arity k : Nat} : ShapeOps (CycleR1CSInstance arity k) where
  forZip f a b := do
    ShapeOps.forZip f a.commW b.commW
    ShapeOps.forZip (S := VecOf (Limbs k) arity) f a.x b.x
  zipWith f a b := do
    let commW ← ShapeOps.zipWith f a.commW b.commW
    let x ← ShapeOps.zipWith (S := VecOf (Limbs k) arity) f a.x b.x
    pure ⟨commW, x⟩
  rel R a b :=
    ShapeOps.rel R a.commW b.commW ∧ ShapeOps.rel (S := VecOf (Limbs k) arity) R a.x b.x
  rel_eq_iff a b := by
    cases a; cases b
    simp [ShapeOps.rel_eq_iff]
  rel_map R f g a b := by
    change (ShapeOps.rel R (Shape.map f a.commW) (Shape.map g b.commW) ∧
      ShapeOps.rel (S := VecOf (Limbs k) arity) R
        (Shape.map (T := VecOf (Limbs k) arity) f a.x)
        (Shape.map (T := VecOf (Limbs k) arity) g b.x)) ↔ _
    rw [ShapeOps.rel_map, ShapeOps.rel_map]
  rel_mono h hab := ⟨ShapeOps.rel_mono h hab.1, ShapeOps.rel_mono (S := VecOf (Limbs k) arity) h hab.2⟩
  rel_of_all ha hb :=
    ⟨ShapeOps.rel_of_all ha.1 hb.1, ShapeOps.rel_of_all (S := VecOf (Limbs k) arity) ha.2 hb.2⟩
  rel_true a b :=
    ⟨ShapeOps.rel_true a.commW b.commW, ShapeOps.rel_true (S := VecOf (Limbs k) arity) a.x b.x⟩

instance {arity k : Nat} : ShapeOps (CycleRelaxedR1CSInstance arity k) where
  forZip f a b := do
    ShapeOps.forZip f a.commW b.commW
    ShapeOps.forZip f a.commE b.commE
    f a.u b.u
    ShapeOps.forZip (S := VecOf (Limbs k) arity) f a.x b.x
  zipWith f a b := do
    let commW ← ShapeOps.zipWith f a.commW b.commW
    let commE ← ShapeOps.zipWith f a.commE b.commE
    let u ← f a.u b.u
    let x ← ShapeOps.zipWith (S := VecOf (Limbs k) arity) f a.x b.x
    pure ⟨commW, commE, u, x⟩
  rel R a b :=
    ShapeOps.rel R a.commW b.commW ∧ ShapeOps.rel R a.commE b.commE ∧ R a.u b.u ∧
      ShapeOps.rel (S := VecOf (Limbs k) arity) R a.x b.x
  rel_eq_iff a b := by
    cases a; cases b
    simp [ShapeOps.rel_eq_iff]
  rel_map R f g a b := by
    change (ShapeOps.rel R (Shape.map f a.commW) (Shape.map g b.commW) ∧
      ShapeOps.rel R (Shape.map f a.commE) (Shape.map g b.commE) ∧
      R (f a.u) (g b.u) ∧
      ShapeOps.rel (S := VecOf (Limbs k) arity) R
        (Shape.map (T := VecOf (Limbs k) arity) f a.x)
        (Shape.map (T := VecOf (Limbs k) arity) g b.x)) ↔ _
    rw [ShapeOps.rel_map, ShapeOps.rel_map, ShapeOps.rel_map]
  rel_mono h hab :=
    ⟨ShapeOps.rel_mono h hab.1, ShapeOps.rel_mono h hab.2.1, h _ _ hab.2.2.1,
     ShapeOps.rel_mono (S := VecOf (Limbs k) arity) h hab.2.2.2⟩
  rel_of_all ha hb :=
    ⟨ShapeOps.rel_of_all ha.1 hb.1, ShapeOps.rel_of_all ha.2.1 hb.2.1,
     ⟨ha.2.2.1, hb.2.2.1⟩, ShapeOps.rel_of_all (S := VecOf (Limbs k) arity) ha.2.2.2 hb.2.2.2⟩
  rel_true a b :=
    ⟨ShapeOps.rel_true a.commW b.commW, ShapeOps.rel_true a.commE b.commE, trivial,
     ShapeOps.rel_true (S := VecOf (Limbs k) arity) a.x b.x⟩

instance {k : Nat} : ShapeOps (IVCHashOut k) where
  forZip f a b := do
    f a.hNative b.hNative
    ShapeOps.forZip f a.hLimbs b.hLimbs
  zipWith f a b := do
    let hNative ← f a.hNative b.hNative
    let hLimbs ← ShapeOps.zipWith f a.hLimbs b.hLimbs
    pure ⟨hNative, hLimbs⟩
  rel R a b := R a.hNative b.hNative ∧ ShapeOps.rel R a.hLimbs b.hLimbs
  rel_eq_iff a b := by cases a; cases b; simp [ShapeOps.rel_eq_iff]
  rel_map R f g a b := by
    change (R (f a.hNative) (g b.hNative) ∧
      ShapeOps.rel R (Shape.map f a.hLimbs) (Shape.map g b.hLimbs)) ↔ _
    rw [ShapeOps.rel_map]
  rel_mono h hab := ⟨h _ _ hab.1, ShapeOps.rel_mono h hab.2⟩
  rel_of_all ha hb := ⟨⟨ha.1, hb.1⟩, ShapeOps.rel_of_all ha.2 hb.2⟩
  rel_true a b := ⟨trivial, ShapeOps.rel_true a.hLimbs b.hLimbs⟩

end ShapeOpsInstances

end Lurk
