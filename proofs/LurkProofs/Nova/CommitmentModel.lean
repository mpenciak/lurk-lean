module

public import Std.WP
public import Lurk.Nova.RelaxedR1CS
public import Lurk.Nova.RelaxedNIFS
public import Lurk.Nova.IPA
public import Lurk.Nova.Spartan
public import LurkProofs.PastaField
public import LurkProofs.Compiler
public import LurkProofs.Gadgets.CurveGroup
public import LurkProofs.Nova.ArrayLemmas
public import LurkProofs.Util.Parallel

/-!
# Unified `(wLen, eLen)`-Parameterized `LawfulCommitmentCurve` & `Except` `Std.WP` Core (`G2c`)

Central proof-side abstraction unifying all curve, Pedersen commitment, transcript, and
Relaxed-R1CS satisfaction proofs across both halves of the Pasta cycle (`Pallas` / `Vesta`) and
both unpadded IVC `(shape.numAux, shape.numCons)` and padded `CompressedSNARK`
`(shape.ipaKeySize, shape.paddedCons)` / `(shape.ipaKeySize, shape.ipaKeySize)` witnesses
(`docs/proof-modernization-design.md` §§5.2–5.3, 6.2; decisions `D87`, `D88`):

1. **`Std.WP` `Except` verification bridges**: `except_of_triple_top`, `except_eq_ok_of_triple_bot`,
   and `except_eq_ok_iff_of_triples` powering `vcgen` on `Except String` provers (`eposts := ⊥`)
   and verifiers (`eposts := ⊤`).
2. **Polymorphic R1CS & `vecAddScaled` algebra**: `vecAddScaled` exact specifications via
   `LurkProofs.Util.Parallel`, `R1CSShape.{RowSat, RowSatRelaxed, SatConstraints,
   SatRelaxedConstraints, CrossTermAt, RandEAt}`, and `Row.eval` linearity.
3. **Prime-order group & 2×2 / 3×3 Vandermonde extraction**: `toNat_{add,mul,sub}_smul`,
   `vdm2Coeff`, `vdm3{Alpha,Beta,Gamma,Coeff}`, linear/quadratic group-element extraction.
4. **`class LawfulCommitmentCurve` & `structure LawfulCommitmentKey`**: consolidates
   `IPACurveOps`, `RelaxedNIFSOps`, `SpartanOps`, `IPACoreModel`, `CoreBridge`, and
   `CurveHomomorphic` / `PedersenHomomorphic` into a single proof-only typeclass with zero
   runtime changes (`D4`, `D87`).
5. **`(wLen, eLen)`-parameterized `SatAt` & `SatRelaxedAt`**: proves Pedersen homomorphism,
   zero-padding / length lifting, standard & relaxed folding, `U_slack` non-vacuity (`AUD-40`),
   and 3-challenge extraction once for arbitrary `(wLen, eLen)`.
-/

set_option experimental.vcgen true

@[expose] public section

namespace Lurk.Nova

open Lurk Lurk.Nova.ArrayLemmas
open scoped Std.WP

/-! ## Section 1: `Std.WP` `Except` Bridges & Utility Lemmas -/

section ExceptWP

/-- Soundness bridge from a `Std.WP.Triple` with trivial exception postcondition `⊤` (`eposts := ⊤`):
whenever `prog = .ok a` and precondition `P` holds, the postcondition `Q a` holds. -/
theorem except_of_triple_top {ε α : Type} {prog : Except ε α} {P : Prop} {Q : α → Prop}
    (ht : Std.WP.Triple prog P Q ⊤) (hp : P) {a : α} (hok : prog = .ok a) : Q a := by
  rcases ht with ⟨ht⟩
  have hwp := ht hp
  rw [hok] at hwp
  exact hwp

/-- Completeness bridge from a `Std.WP.Triple` with impossible exception postcondition `⊥`
(`eposts := ⊥`): whenever precondition `P` holds, `prog` returns `.ok a` satisfying `Q a`. -/
theorem except_ok_of_triple_bot {ε α : Type} {prog : Except ε α} {P : Prop} {Q : α → Prop}
    (ht : Std.WP.Triple prog P Q ⊥) (hp : P) : ∃ a, prog = .ok a ∧ Q a := by
  rcases ht with ⟨ht⟩
  have hwp := ht hp
  cases h : prog with
  | error e =>
      rw [h] at hwp
      exact False.elim hwp
  | ok a =>
      rw [h] at hwp
      exact ⟨a, rfl, hwp⟩

/-- Exact completeness equality from `Std.WP.Triple prog P (· = expected) ⊥`. -/
theorem except_eq_ok_of_triple_bot {ε α : Type} {prog : Except ε α} {P : Prop} {expected : α}
    (ht : Std.WP.Triple prog P (fun r => r = expected) ⊥) (hp : P) :
    prog = .ok expected := by
  obtain ⟨a, hok, heq⟩ := except_ok_of_triple_bot ht hp
  exact heq ▸ hok

/-- Combined iff characterization of `prog = .ok a` from a soundness triple (`eposts := ⊤`) and a
completeness triple (`eposts := ⊥`). -/
theorem except_eq_ok_iff_of_triples {ε α : Type} {prog : Except ε α} {Q : α → Prop}
    (hsound : Std.WP.Triple prog True Q ⊤)
    (hcomp : ∀ a, Q a → Std.WP.Triple prog True (fun r => r = a) ⊥)
    (a : α) :
    prog = .ok a ↔ Q a :=
  ⟨fun h => except_of_triple_top hsound trivial h,
   fun hq => except_eq_ok_of_triple_bot (hcomp a hq) trivial⟩

/-- `@[simp]` / helper for `Except.error e >>= f = Except.error e`. -/
theorem except_error_bind {ε α β : Type} (e : ε) (f : α → Except ε β) :
    (Except.error e >>= f) = Except.error e := rfl

/-- Unpack `(x >>= f) = .ok b` into `∃ a, x = .ok a ∧ f a = .ok b`. -/
theorem except_bind_eq_ok_iff {ε α β : Type} (x : Except ε α) (f : α → Except ε β) (b : β) :
    (x >>= f) = .ok b ↔ ∃ a, x = .ok a ∧ f a = .ok b := by
  cases x with
  | error e => simp [except_error_bind]
  | ok a =>
      constructor
      · intro h; exact ⟨a, rfl, h⟩
      · rintro ⟨a', ha', hf⟩; cases ha'; exact hf

/-- `a[i]! = a.getD i 0` whenever `(default : F) = 0`. -/
theorem getElemBang_eq_getD_zero {F : Type} [Inhabited F] [Zero F]
    (hdef : (default : F) = 0) (a : Array F) (i : Nat) :
    a[i]! = a.getD i 0 := by
  by_cases hi : i < a.size
  · simp [Array.getD, hi]
  · simp [Array.getD, hi, getElem!_neg, hdef]

/-- `a.all (· == 0) = true ↔ ∀ i < a.size, a[i] = 0`. -/
theorem array_all_beq_zero_iff {α : Type} [Zero α] [BEq α] [LawfulBEq α] (a : Array α) :
    a.all (· == 0) = true ↔ ∀ i (hi : i < a.size), a[i] = 0 := by
  rw [Array.all_eq_true]
  simp only [beq_iff_eq]

/-- Extracting the prefix `[0, v.size)` after appending `Array.replicate pad 0` recovers `v`. -/
theorem extract_append_replicate_zero {F : Type} [Zero F] (v : Array F) (pad : Nat) :
    (v ++ Array.replicate pad (0 : F)).extract 0 v.size = v := by
  apply Array.ext
  · simp only [Array.size_extract, Array.size_append, Array.size_replicate]; omega
  · intro i hi1 hi2
    rw [Array.getElem_extract]
    simp only [Nat.zero_add]
    rw [Array.getElem_append_left hi2]

/-- Extracting `[0, n)` from an array of length `n` is the identity. -/
@[simp] theorem extract_zero_of_size_eq {α : Type} (v : Array α) {n : Nat} (h : v.size = n) :
    v.extract 0 n = v := by
  apply Array.ext
  · simp [h]
  · intro i h1 h2; simp

end ExceptWP

/-! ## Section 2: `vecAddScaled`, `Row.eval`, and Polymorphic R1CS Satisfaction Predicates -/

section R1CSAlgebra

variable {F : Type} [FieldModel F]

/-- Exact array specification of `vecAddScaled a b r` via `Lurk.Util.parallelMap_eq_ofFn`. -/
theorem vecAddScaled_eq_ofFn (a b : Array F) (r : F) :
    vecAddScaled a b r =
      Array.ofFn (n := max a.size b.size) fun i => a.getD i.val 0 + r * b.getD i.val 0 := by
  unfold vecAddScaled
  rw [Lurk.Util.parallelMap_eq_ofFn]
  apply Array.ext
  · simp
  · intro i h1 h2
    simp only [Array.getElem_ofFn]
    have ha : (if ha : i < a.size then a[i] else 0) = a.getD i 0 := by
      by_cases h : i < a.size <;> simp [Array.getD, h]
    have hb : (if hb : i < b.size then b[i] else 0) = b.getD i 0 := by
      by_cases h : i < b.size <;> simp [Array.getD, h]
    rw [ha, hb]
    by_cases h0 : b.getD i 0 = 0
    · simp only [h0, beq_self_eq_true, ↓reduceIte, mul_zero, add_zero]
    · simp only [beq_false_of_ne h0, Bool.false_eq_true, ↓reduceIte]

@[simp, grind =] theorem vecAddScaled_size (a b : Array F) (r : F) :
    (vecAddScaled a b r).size = max a.size b.size := by
  rw [vecAddScaled_eq_ofFn, Array.size_ofFn]

@[simp] theorem vecAddScaled_getElem (a b : Array F) (r : F) {i : Nat}
    (hi : i < (vecAddScaled a b r).size) :
    (vecAddScaled a b r)[i] = a.getD i 0 + r * b.getD i 0 := by
  simp only [vecAddScaled_eq_ofFn, Array.getElem_ofFn]

@[simp] theorem vecAddScaled_getD (a b : Array F) (r : F) (i : Nat) :
    (vecAddScaled a b r).getD i 0 = a.getD i 0 + r * b.getD i 0 := by
  by_cases hi : i < max a.size b.size
  · have hi' : i < (vecAddScaled a b r).size := by rw [vecAddScaled_size]; exact hi
    rw [array_getD_eq_getElem _ _ _ hi', vecAddScaled_getElem]
  · have hi' : (vecAddScaled a b r).size ≤ i := by rw [vecAddScaled_size]; omega
    rw [array_getD_eq_default _ _ _ hi',
        array_getD_eq_default a _ _ (by omega),
        array_getD_eq_default b _ _ (by omega), mul_zero, add_zero]

/-- `vecAddScaled` commutes with taking a prefix `extract 0 n` when both inputs have size `≥ n`. -/
theorem vecAddScaled_extract_zero (a b : Array F) (r : F) {n : Nat}
    (ha : n ≤ a.size) (hb : n ≤ b.size) :
    (vecAddScaled a b r).extract 0 n = vecAddScaled (a.extract 0 n) (b.extract 0 n) r := by
  apply Array.ext
  · simp [vecAddScaled_size]; omega
  · intro i h1 h2
    have hi : i < n := by simp only [Array.size_extract, vecAddScaled_size] at h1; omega
    rw [Array.getElem_extract, vecAddScaled_getElem, vecAddScaled_getElem]
    simp only [Nat.zero_add]
    rw [array_getD_eq_getElem a i 0 (by omega),
        array_getD_eq_getElem b i 0 (by omega),
        array_getD_eq_getElem (a.extract 0 n) i 0 (by simp; omega),
        array_getD_eq_getElem (b.extract 0 n) i 0 (by simp; omega),
        Array.getElem_extract, Array.getElem_extract]
    simp only [Nat.zero_add]

theorem vecAddScaledChecked_eq_ok_iff (a b : Array F) (r : F) (v : Array F) :
    vecAddScaledChecked a b r = .ok v ↔ a.size = b.size ∧ v = vecAddScaled a b r := by
  unfold vecAddScaledChecked
  by_cases h : a.size = b.size
  · simp [h, pure, Except.pure, eq_comm]
  · simp [bne_iff_ne.mpr h, h, throw, throwThe, MonadExceptOf.throw]

omit [FieldModel F] in
@[simp] theorem R1CSShape.assembleRelaxed_size (W : Array F) (u : F) (X : Array F) :
    (R1CSShape.assembleRelaxed W u X).size = W.size + 1 + X.size := by
  simp [R1CSShape.assembleRelaxed]

theorem R1CSShape.assembleRelaxed_vecAddScaled {W1 W2 X1 X2 : Array F} (u1 u2 r : F)
    (hW : W1.size = W2.size) (hX : X1.size = X2.size) :
    R1CSShape.assembleRelaxed (vecAddScaled W1 W2 r) (u1 + r * u2) (vecAddScaled X1 X2 r) =
      vecAddScaled (R1CSShape.assembleRelaxed W1 u1 X1) (R1CSShape.assembleRelaxed W2 u2 X2) r := by
  apply Array.ext
  · simp [R1CSShape.assembleRelaxed, vecAddScaled_size, hW, hX]
  · intro i h1 h2
    rw [vecAddScaled_getElem]
    simp only [R1CSShape.assembleRelaxed]
    by_cases hw : i < W1.size
    · have hw1 : i < (vecAddScaled W1 W2 r).size := by simp [vecAddScaled_size]; omega
      rw [Array.getElem_append_left (by simp only [Array.size_push]; omega),
          Array.getElem_push_lt hw1, vecAddScaled_getElem]
      have hL : ((W1.push u1) ++ X1).getD i 0 = W1.getD i 0 := by
        rw [array_getD_eq_getElem _ _ _ (by simp; omega),
            Array.getElem_append_left (by simp; omega), Array.getElem_push_lt hw,
            array_getD_eq_getElem _ _ _ hw]
      have hR : ((W2.push u2) ++ X2).getD i 0 = W2.getD i 0 := by
        rw [array_getD_eq_getElem _ _ _ (by simp; omega),
            Array.getElem_append_left (by simp; omega), Array.getElem_push_lt (by omega),
            array_getD_eq_getElem _ _ _ (by omega)]
      rw [hL, hR]
    · by_cases hu : i = W1.size
      · subst hu
        have hw1 : (vecAddScaled W1 W2 r).size = W1.size := by simp [vecAddScaled_size, hW]
        rw [Array.getElem_append_left (by simp [hw1])]
        simp only [Array.getElem_push, hw1, lt_irrefl, ↓reduceDIte]
        have hL : ((W1.push u1) ++ X1).getD W1.size 0 = u1 := by
          rw [array_getD_eq_getElem _ _ _ (by simp; omega),
              Array.getElem_append_left (by simp)]
          simp
        have hR : ((W2.push u2) ++ X2).getD W1.size 0 = u2 := by
          rw [array_getD_eq_getElem _ _ _ (by simp; omega),
              Array.getElem_append_left (by simp; omega)]
          simp [hW]
        rw [hL, hR]
      · have hw1 : (vecAddScaled W1 W2 r).size = W1.size := by simp [vecAddScaled_size, hW]
        have hge : (vecAddScaled W1 W2 r).size + 1 ≤ i := by omega
        rw [Array.getElem_append_right (by simp; omega)]
        simp only [Array.size_push, hw1, vecAddScaled_getElem]
        have hidx : i - (W1.size + 1) < X1.size := by
          simp only [R1CSShape.assembleRelaxed, Array.size_append, Array.size_push,
            vecAddScaled_size, hW, hX, max_self] at h1
          omega
        have hL : ((W1.push u1) ++ X1).getD i 0 = X1.getD (i - (W1.size + 1)) 0 := by
          rw [array_getD_eq_getElem _ _ _ (by simp; omega),
              Array.getElem_append_right (by simp; omega)]
          simp only [Array.size_push]
          rw [array_getD_eq_getElem _ _ _ hidx]
        have hR : ((W2.push u2) ++ X2).getD i 0 = X2.getD (i - (W1.size + 1)) 0 := by
          rw [array_getD_eq_getElem _ _ _ (by simp; omega),
              Array.getElem_append_right (by simp; omega)]
          simp only [Array.size_push, ← hW]
          rw [array_getD_eq_getElem _ _ _ (by omega)]
        rw [hL, hR]

theorem R1CSShape.assembleRelaxed_vecAddScaled_one {W1 W2 X1 X2 : Array F} (u1 r : F)
    (hW : W1.size = W2.size) (hX : X1.size = X2.size) :
    R1CSShape.assembleRelaxed (vecAddScaled W1 W2 r) (u1 + r) (vecAddScaled X1 X2 r) =
      vecAddScaled (R1CSShape.assembleRelaxed W1 u1 X1) (R1CSShape.assemble W2 X2) r := by
  have h := R1CSShape.assembleRelaxed_vecAddScaled (W1 := W1) (W2 := W2) (X1 := X1) (X2 := X2)
    u1 1 r hW hX
  simpa [R1CSShape.assemble, mul_one] using h

/-- Linearity of `Row.eval` with respect to `vecAddScaled`:
`row.eval (a + r · b) = row.eval a + r · row.eval b`. -/
theorem Row.eval_vecAddScaled (row : Row F) (z1 z2 : Array F) (r : F) :
    row.eval (vecAddScaled z1 z2 r) = row.eval z1 + r * row.eval z2 := by
  unfold Row.eval
  rw [← Array.foldl_toList, ← Array.foldl_toList, ← Array.foldl_toList]
  suffices h : ∀ (l : List (Nat × F)) (a1 a2 : F),
      l.foldl (fun acc (j, c) => acc + c * (vecAddScaled z1 z2 r).getD j 0) (a1 + r * a2) =
      l.foldl (fun acc (j, c) => acc + c * z1.getD j 0) a1 +
        r * l.foldl (fun acc (j, c) => acc + c * z2.getD j 0) a2 by
    simpa [mul_zero, add_zero] using h row.toList 0 0
  intro l
  induction l with
  | nil => intro a1 a2; rfl
  | cons p ps ih =>
      intro a1 a2
      rcases p with ⟨j, c⟩
      simp only [List.foldl_cons]
      have hstep : a1 + r * a2 + c * (vecAddScaled z1 z2 r).getD j 0 =
          (a1 + c * z1.getD j 0) + r * (a2 + c * z2.getD j 0) := by
        rw [vecAddScaled_getD]; ring
      rw [hstep]
      exact ih _ _

/-- `Row.eval row z = 0` whenever every entry of `z` is `0`. -/
theorem Row.eval_zero_of_forall (row : Row F) {z : Array F}
    (hz : ∀ j (hj : j < z.size), z[j] = 0) :
    row.eval z = 0 := by
  unfold Row.eval
  rw [← Array.foldl_toList]
  suffices h : ∀ (l : List (Nat × F)) (acc : F),
      l.foldl (fun a (j, c) => a + c * z.getD j 0) acc = acc by
    exact h row.toList 0
  intro l
  induction l with
  | nil => intro acc; rfl
  | cons p ps ih =>
      intro acc
      rcases p with ⟨j, c⟩
      have hget : z.getD j 0 = 0 := by
        by_cases hj : j < z.size
        · rw [array_getD_eq_getElem z j 0 hj, hz j hj]
        · rw [array_getD_eq_default z j 0 (by omega)]
      simp only [List.foldl_cons, hget, mul_zero, add_zero]
      exact ih acc

/-- Algebraic satisfaction of constraint row `i` for standard R1CS `(A z)[i] * (B z)[i] = (C z)[i]`. -/
def R1CSShape.RowSat (shape : R1CSShape F) (z : Array F) (i : Nat) : Prop :=
  (shape.r1cs.a.getD i #[]).eval z * (shape.r1cs.b.getD i #[]).eval z =
    (shape.r1cs.c.getD i #[]).eval z

/-- Algebraic satisfaction of constraint row `i` for relaxed R1CS
`(A z)[i] * (B z)[i] = u * (C z)[i] + E[i]`. -/
def R1CSShape.RowSatRelaxed (shape : R1CSShape F) (z E : Array F) (u : F) (i : Nat) : Prop :=
  (shape.r1cs.a.getD i #[]).eval z * (shape.r1cs.b.getD i #[]).eval z =
    u * (shape.r1cs.c.getD i #[]).eval z + E.getD i 0

/-- Algebraic standard R1CS constraint satisfaction predicate. -/
def R1CSShape.SatConstraints (shape : R1CSShape F) (W X : Array F) : Prop :=
  shape.isWellFormed = true ∧
  W.size = shape.numAux ∧
  X.size = shape.numPub ∧
  ∀ i, i < shape.numCons → shape.RowSat (R1CSShape.assemble W X) i

/-- Algebraic relaxed R1CS constraint satisfaction predicate. -/
def R1CSShape.SatRelaxedConstraints (shape : R1CSShape F) (W E : Array F) (u : F)
    (X : Array F) : Prop :=
  shape.isWellFormed = true ∧
  W.size = shape.numAux ∧
  E.size = shape.numCons ∧
  X.size = shape.numPub ∧
  ∀ i, i < shape.numCons → shape.RowSatRelaxed (R1CSShape.assembleRelaxed W u X) E u i

/-- Row-wise general Nova cross-term expression
`(A z1)[i] * (B z2)[i] + (A z2)[i] * (B z1)[i] - u1 * (C z2)[i] - u2 * (C z1)[i]`. -/
def R1CSShape.CrossTermAt (shape : R1CSShape F) (u1 u2 : F) (z1 z2 : Array F) (i : Nat) : F :=
  (shape.r1cs.a.getD i #[]).eval z1 * (shape.r1cs.b.getD i #[]).eval z2 +
  (shape.r1cs.a.getD i #[]).eval z2 * (shape.r1cs.b.getD i #[]).eval z1 -
  u1 * (shape.r1cs.c.getD i #[]).eval z2 -
  u2 * (shape.r1cs.c.getD i #[]).eval z1

/-- Row-wise random relaxed error expression `(A z)[i] * (B z)[i] - u * (C z)[i]`. -/
def R1CSShape.RandEAt (shape : R1CSShape F) (u : F) (z : Array F) (i : Nat) : F :=
  (shape.r1cs.a.getD i #[]).eval z * (shape.r1cs.b.getD i #[]).eval z -
    u * (shape.r1cs.c.getD i #[]).eval z

/-- All-zero relaxed witness satisfies `shape.SatRelaxedConstraints` with `u = 0`, `X = 0^numPub`. -/
theorem R1CSShape.satRelaxedConstraints_default (shape : R1CSShape F)
    (hwf : shape.isWellFormed = true) :
    shape.SatRelaxedConstraints
      (Array.replicate shape.numAux 0) (Array.replicate shape.numCons 0)
      0 (Array.replicate shape.numPub 0) := by
  refine ⟨hwf, by simp, by simp, by simp, fun i hi => ?_⟩
  unfold R1CSShape.RowSatRelaxed
  have hz : ∀ j (hj : j < (R1CSShape.assembleRelaxed (Array.replicate shape.numAux (0 : F)) (0 : F)
      (Array.replicate shape.numPub (0 : F))).size),
      (R1CSShape.assembleRelaxed (Array.replicate shape.numAux (0 : F)) (0 : F)
        (Array.replicate shape.numPub (0 : F)))[j] = 0 := by
    intro j hj
    unfold R1CSShape.assembleRelaxed at hj ⊢
    by_cases h1 : j < shape.numAux
    · rw [Array.getElem_append_left (by simp; omega), Array.getElem_push_lt (by simp; omega)]
      simp
    · by_cases h2 : j = shape.numAux
      · subst h2
        rw [Array.getElem_append_left (by simp)]
        simp [Array.getElem_push]
      · rw [Array.getElem_append_right (by simp; omega)]
        simp
  rw [Row.eval_zero_of_forall _ hz, Row.eval_zero_of_forall _ hz, Row.eval_zero_of_forall _ hz]
  rw [array_getD_eq_getElem (Array.replicate shape.numCons (0 : F)) i 0 (by simp; exact hi),
      Array.getElem_replicate]
  ring

/-- Lifting a standard satisfying pair `(W, X)` with `E = 0^numCons`, `u = 1` satisfies
`SatRelaxedConstraints`. -/
theorem R1CSShape.satRelaxedConstraints_fromR1CS (shape : R1CSShape F) {W X : Array F}
    (hsat : shape.SatConstraints W X) :
    shape.SatRelaxedConstraints W (Array.replicate shape.numCons 0) 1 X := by
  obtain ⟨hwf, hW, hX, hrows⟩ := hsat
  refine ⟨hwf, hW, by simp, hX, fun i hi => ?_⟩
  have hrow := hrows i hi
  unfold R1CSShape.RowSat at hrow
  unfold R1CSShape.RowSatRelaxed
  rw [array_getD_eq_getElem (Array.replicate shape.numCons (0 : F)) i 0 (by simp; exact hi),
      Array.getElem_replicate]
  change (shape.r1cs.a.getD i #[]).eval (R1CSShape.assemble W X) *
      (shape.r1cs.b.getD i #[]).eval (R1CSShape.assemble W X) =
    1 * (shape.r1cs.c.getD i #[]).eval (R1CSShape.assemble W X) + 0
  rw [hrow]; ring

/-- Quadratic folding identity for `Row.eval` on `z' = z1 + r · z2`. -/
theorem row_fold_relaxed_quadratic_identity (shape : R1CSShape F)
    (u1 u2 r : F) (z1 z2 : Array F) (i : Nat) :
    let z' := vecAddScaled z1 z2 r
    (shape.r1cs.a.getD i #[]).eval z' * (shape.r1cs.b.getD i #[]).eval z' -
      (u1 + r * u2) * (shape.r1cs.c.getD i #[]).eval z' =
    ((shape.r1cs.a.getD i #[]).eval z1 * (shape.r1cs.b.getD i #[]).eval z1 -
      u1 * (shape.r1cs.c.getD i #[]).eval z1) +
    r * shape.CrossTermAt u1 u2 z1 z2 i +
    (r * r) * ((shape.r1cs.a.getD i #[]).eval z2 * (shape.r1cs.b.getD i #[]).eval z2 -
      u2 * (shape.r1cs.c.getD i #[]).eval z2) := by
  dsimp only [R1CSShape.CrossTermAt]
  rw [Row.eval_vecAddScaled, Row.eval_vecAddScaled, Row.eval_vecAddScaled]
  ring

/-- Polynomial uniqueness: if `a + r * b + r² * c = 0` at 3 distinct points `r0, r1, r2`, then
`a = 0 ∧ b = 0 ∧ c = 0`. -/
theorem quad_zero_of_three_roots {a b c r0 r1 r2 : F}
    (h01 : r0 ≠ r1) (h02 : r0 ≠ r2) (h12 : r1 ≠ r2)
    (h0 : a + r0 * b + r0 * r0 * c = 0)
    (h1 : a + r1 * b + r1 * r1 * c = 0)
    (h2 : a + r2 * b + r2 * r2 * c = 0) :
    a = 0 ∧ b = 0 ∧ c = 0 := by
  have hd01 : r1 - r0 ≠ 0 := sub_ne_zero.mpr h01.symm
  have hd02 : r2 - r0 ≠ 0 := sub_ne_zero.mpr h02.symm
  have hd12 : r2 - r1 ≠ 0 := sub_ne_zero.mpr h12.symm
  have h10 : (r1 - r0) * (b + (r1 + r0) * c) = 0 := by
    have : (a + r1 * b + r1 * r1 * c) - (a + r0 * b + r0 * r0 * c) = 0 := by rw [h1, h0, sub_self]
    linear_combination this
  have h20 : (r2 - r0) * (b + (r2 + r0) * c) = 0 := by
    have : (a + r2 * b + r2 * r2 * c) - (a + r0 * b + r0 * r0 * c) = 0 := by rw [h2, h0, sub_self]
    linear_combination this
  have hb1 : b + (r1 + r0) * c = 0 := (mul_eq_zero.mp h10).resolve_left hd01
  have hb2 : b + (r2 + r0) * c = 0 := (mul_eq_zero.mp h20).resolve_left hd02
  have hc0 : (r2 - r1) * c = 0 := by linear_combination hb2 - hb1
  have hc : c = 0 := (mul_eq_zero.mp hc0).resolve_left hd12
  have hb : b = 0 := by rw [hc, mul_zero, add_zero] at hb1; exact hb1
  have ha : a = 0 := by rw [hb, hc] at h0; simpa using h0
  exact ⟨ha, hb, hc⟩

/-- Algebraic 3-challenge extraction for general Relaxed+Relaxed R1CS folding: if `(W1 + r_k W2,
E1 + r_k T + r_k² E2, u1 + r_k u2, X1 + r_k X2)` satisfies `shape.SatRelaxedConstraints` at three
distinct challenges `r0, r1, r2`, then BOTH `(W1, E1, u1, X1)` and `(W2, E2, u2, X2)` satisfy
`shape.SatRelaxedConstraints` and `T` matches `CrossTermAt`. -/
theorem satRelaxedConstraints_extract_three_challenges (shape : R1CSShape F)
    {W1 W2 E1 E2 T X1 X2 : Array F} {u1 u2 r0 r1 r2 : F}
    (h01 : r0 ≠ r1) (h02 : r0 ≠ r2) (h12 : r1 ≠ r2)
    (hW1 : W1.size = shape.numAux) (hW2 : W2.size = shape.numAux)
    (hE1 : E1.size = shape.numCons) (hE2 : E2.size = shape.numCons)
    (_hT : T.size = shape.numCons)
    (hX1 : X1.size = shape.numPub) (hX2 : X2.size = shape.numPub)
    (hs0 : shape.SatRelaxedConstraints (vecAddScaled W1 W2 r0)
      (vecAddScaled (vecAddScaled E1 T r0) E2 (r0 * r0)) (u1 + r0 * u2) (vecAddScaled X1 X2 r0))
    (hs1 : shape.SatRelaxedConstraints (vecAddScaled W1 W2 r1)
      (vecAddScaled (vecAddScaled E1 T r1) E2 (r1 * r1)) (u1 + r1 * u2) (vecAddScaled X1 X2 r1))
    (hs2 : shape.SatRelaxedConstraints (vecAddScaled W1 W2 r2)
      (vecAddScaled (vecAddScaled E1 T r2) E2 (r2 * r2)) (u1 + r2 * u2) (vecAddScaled X1 X2 r2)) :
    shape.SatRelaxedConstraints W1 E1 u1 X1 ∧
    shape.SatRelaxedConstraints W2 E2 u2 X2 ∧
    ∀ i, i < shape.numCons →
      T.getD i 0 = shape.CrossTermAt u1 u2
        (R1CSShape.assembleRelaxed W1 u1 X1) (R1CSShape.assembleRelaxed W2 u2 X2) i := by
  have hwf := hs0.1
  have hrow : ∀ i, i < shape.numCons →
      shape.RowSatRelaxed (R1CSShape.assembleRelaxed W1 u1 X1) E1 u1 i ∧
      shape.RowSatRelaxed (R1CSShape.assembleRelaxed W2 u2 X2) E2 u2 i ∧
      T.getD i 0 = shape.CrossTermAt u1 u2
        (R1CSShape.assembleRelaxed W1 u1 X1) (R1CSShape.assembleRelaxed W2 u2 X2) i := by
    intro i hi
    let z1 := R1CSShape.assembleRelaxed W1 u1 X1
    let z2 := R1CSShape.assembleRelaxed W2 u2 X2
    let c0 := (shape.r1cs.a.getD i #[]).eval z1 * (shape.r1cs.b.getD i #[]).eval z1 -
      u1 * (shape.r1cs.c.getD i #[]).eval z1 - E1.getD i 0
    let c1 := shape.CrossTermAt u1 u2 z1 z2 i - T.getD i 0
    let c2 := (shape.r1cs.a.getD i #[]).eval z2 * (shape.r1cs.b.getD i #[]).eval z2 -
      u2 * (shape.r1cs.c.getD i #[]).eval z2 - E2.getD i 0
    have heval : ∀ r,
        shape.SatRelaxedConstraints (vecAddScaled W1 W2 r)
          (vecAddScaled (vecAddScaled E1 T r) E2 (r * r)) (u1 + r * u2) (vecAddScaled X1 X2 r) →
        c0 + r * c1 + r * r * c2 = 0 := by
      intro r hsr
      have hr := hsr.2.2.2.2 i hi
      unfold R1CSShape.RowSatRelaxed at hr
      rw [R1CSShape.assembleRelaxed_vecAddScaled u1 u2 r (by omega) (by omega)] at hr
      simp only [vecAddScaled_getD] at hr
      have hid := row_fold_relaxed_quadratic_identity shape u1 u2 r z1 z2 i
      dsimp only at hid
      dsimp only [c0, c1, c2]
      linear_combination hr - hid
    have ⟨h0, h1, h2⟩ := quad_zero_of_three_roots h01 h02 h12
      (heval r0 hs0) (heval r1 hs1) (heval r2 hs2)
    refine ⟨?_, ?_, ?_⟩
    · unfold R1CSShape.RowSatRelaxed; dsimp only [c0, z1] at h0; linear_combination h0
    · unfold R1CSShape.RowSatRelaxed; dsimp only [c2, z2] at h2; linear_combination h2
    · dsimp only [c1, z1, z2] at h1; linear_combination -h1
  exact ⟨⟨hwf, hW1, hE1, hX1, fun i hi => (hrow i hi).1⟩,
         ⟨hwf, hW2, hE2, hX2, fun i hi => (hrow i hi).2.1⟩,
         fun i hi => (hrow i hi).2.2⟩

end R1CSAlgebra

/-! ## Section 3: Prime-Order Group, Short Weierstrass Bridge & Vandermonde Extraction -/

section PrimeOrderAndVandermonde

variable {F G : Type} [FieldModel F] [AddCommGroup G]

/-- Mathlib short Weierstrass group `Y² = X³ + b` using `[FieldModel F]`. -/
abbrev ShortWeierstrassPoint {F : Type} [FieldModel F] (b : F) :=
  (shortWeierstrass b).toAffine.Point

/-- Map a `CurvePoint F` with boolean `onC` guard into `ShortWeierstrassPoint b` (`.zero` off-curve). -/
noncomputable def toWeierstrassOrZero {F : Type} [FieldModel F] {b : F}
    (h3 : 3 < FieldModel.modulus F) (hb : b ≠ 0)
    (p : CurvePoint F) (onC : Bool) (hon : onC = true → onCurve b p) :
    ShortWeierstrassPoint b :=
  if h : onC = true then toWeierstrassPoint h3 hb p (hon h) else .zero

theorem toWeierstrassOrZero_of_true {F : Type} [FieldModel F] {b : F}
    (h3 : 3 < FieldModel.modulus F) (hb : b ≠ 0)
    (p : CurvePoint F) {onC : Bool} (hon : onC = true → onCurve b p) (h : onC = true) :
    toWeierstrassOrZero h3 hb p onC hon = toWeierstrassPoint h3 hb p (hon h) := by
  simp only [toWeierstrassOrZero, h, ↓reduceDIte]

theorem smul_mod_eq {P : G} (hord : FieldModel.modulus F • P = 0) (n : Nat) :
    (n % FieldModel.modulus F) • P = n • P := by
  have hdiv : FieldModel.modulus F * (n / FieldModel.modulus F) + n % FieldModel.modulus F = n :=
    Nat.div_add_mod n (FieldModel.modulus F)
  conv_rhs => rw [← hdiv]
  rw [add_nsmul, mul_nsmul, hord, smul_zero, zero_add]

theorem toNat_add_smul {P : G} (hord : FieldModel.modulus F • P = 0) (a b : F) :
    (FieldModel.toNat (a + b)) • P = (FieldModel.toNat a) • P + (FieldModel.toNat b) • P := by
  rw [FieldModel.toNat_add, smul_mod_eq hord, add_nsmul]

theorem toNat_mul_smul {P : G} (hord : FieldModel.modulus F • P = 0) (a b : F) :
    (FieldModel.toNat (a * b)) • P = (FieldModel.toNat a) • ((FieldModel.toNat b) • P) := by
  rw [FieldModel.toNat_mul, smul_mod_eq hord, mul_comm, mul_nsmul]

theorem toNat_sub_smul {P : G} (hord : FieldModel.modulus F • P = 0) (a b : F) :
    (FieldModel.toNat (a - b)) • P = (FieldModel.toNat a) • P - (FieldModel.toNat b) • P := by
  have h : (FieldModel.toNat (a - b)) • P + (FieldModel.toNat b) • P = (FieldModel.toNat a) • P := by
    rw [← toNat_add_smul hord, sub_add_cancel]
  exact eq_sub_of_add_eq h

theorem toNat_smul_eq_zero_iff {P : G} (hord : FieldModel.modulus F • P = 0)
    {s : F} (hs : s ≠ 0) :
    (FieldModel.toNat s) • P = 0 ↔ P = 0 := by
  constructor
  · intro h
    have h1 : (FieldModel.toNat (s⁻¹ * s)) • P = 0 := by
      rw [toNat_mul_smul hord, h, smul_zero]
    rw [inv_mul_cancel₀ hs, FieldModel.toNat_one, one_nsmul] at h1
    exact h1
  · intro h
    rw [h, smul_zero]

theorem pedersen_sum_vecAddScaled (gen : Nat → G) (H : G)
    (hordG : ∀ i, FieldModel.modulus F • gen i = 0)
    (hordH : FieldModel.modulus F • H = 0)
    {a b : Array F} (hab : a.size = b.size) (rA rB r : F) :
    (∑ i ∈ Finset.range (vecAddScaled a b r).size,
        (FieldModel.toNat ((vecAddScaled a b r).getD i 0)) • gen i) +
      (FieldModel.toNat (rA + r * rB)) • H =
    ((∑ i ∈ Finset.range a.size, (FieldModel.toNat (a.getD i 0)) • gen i) +
      (FieldModel.toNat rA) • H) +
    (FieldModel.toNat r) •
      ((∑ i ∈ Finset.range b.size, (FieldModel.toNat (b.getD i 0)) • gen i) +
        (FieldModel.toNat rB) • H) := by
  have hsz : (vecAddScaled a b r).size = a.size := by rw [vecAddScaled_size, ← hab, max_self]
  rw [hsz, ← hab, smul_add, Finset.smul_sum, toNat_add_smul hordH, toNat_mul_smul hordH]
  have hsum :
      (∑ i ∈ Finset.range a.size, (FieldModel.toNat ((vecAddScaled a b r).getD i 0)) • gen i) =
      (∑ i ∈ Finset.range a.size, (FieldModel.toNat (a.getD i 0)) • gen i) +
      (∑ i ∈ Finset.range a.size, (FieldModel.toNat r) • ((FieldModel.toNat (b.getD i 0)) • gen i)) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [vecAddScaled_getD, toNat_add_smul (hordG i), toNat_mul_smul (hordG i)]
  rw [hsum]
  abel

theorem sum_range_append_replicate_zero (gen : Nat → G) (v : Array F) (pad : Nat) :
    ∑ i ∈ Finset.range (v ++ Array.replicate pad (0 : F)).size,
      (FieldModel.toNat ((v ++ Array.replicate pad (0 : F)).getD i 0)) • gen i =
    ∑ i ∈ Finset.range v.size, (FieldModel.toNat (v.getD i 0)) • gen i := by
  rw [Array.size_append, Array.size_replicate, Finset.sum_range_add]
  have hhead :
      ∑ i ∈ Finset.range v.size,
        (FieldModel.toNat ((v ++ Array.replicate pad (0 : F)).getD i 0)) • gen i =
      ∑ i ∈ Finset.range v.size, (FieldModel.toNat (v.getD i 0)) • gen i := by
    refine Finset.sum_congr rfl fun i hi => ?_
    have hiv : i < v.size := Finset.mem_range.mp hi
    rw [array_getD_eq_getElem _ _ _ (by simp; omega),
        array_getD_eq_getElem v _ _ hiv, Array.getElem_append_left hiv]
  have htail :
      ∑ i ∈ Finset.range pad,
        (FieldModel.toNat ((v ++ Array.replicate pad (0 : F)).getD (v.size + i) 0)) •
          gen (v.size + i) = 0 := by
    refine Finset.sum_eq_zero fun i hi => ?_
    have hip : i < pad := Finset.mem_range.mp hi
    rw [array_getD_eq_getElem _ _ _ (by simp; omega),
        Array.getElem_append_right (Nat.le_add_right _ _)]
    have hsub : v.size + i - v.size = i := by omega
    simp only [hsub, Array.getElem_replicate, FieldModel.toNat_zero, zero_smul]
  rw [hhead, htail, add_zero]

theorem sum_range_single_one (gen : Nat → G) (n k : Nat) (hk : k < n) :
    let w : Array F := (Array.replicate n (0 : F)).set k 1 (by simp [hk])
    ∑ i ∈ Finset.range w.size, (FieldModel.toNat (w.getD i 0)) • gen i = gen k := by
  intro w
  have hwsz : w.size = n := by simp [w]
  rw [hwsz, Finset.sum_eq_single k]
  · rw [array_getD_eq_getElem w _ _ (hwsz.symm ▸ hk)]
    simp only [w, Array.getElem_set_self, FieldModel.toNat_one, one_smul]
  · intro i hi hne
    have hin : i < n := Finset.mem_range.mp hi
    rw [array_getD_eq_getElem w _ _ (hwsz.symm ▸ hin)]
    dsimp only [w]
    rw [Array.getElem_set_ne (by simp; omega) (by simp; omega) (Ne.symm hne),
        Array.getElem_replicate, FieldModel.toNat_zero, zero_smul]
  · intro hnot
    exact absurd (Finset.mem_range.mpr hk) hnot

/-- 2-challenge linear extraction in a prime-order group:
`P1 + r_k • Q1 = P2 + r_k • Q2` at `r1 ≠ r2` implies `P1 = P2 ∧ Q1 = Q2`. -/
theorem pedersen_extract_two_challenges
    (hord : ∀ P : G, FieldModel.modulus F • P = 0)
    {P1 Q1 P2 Q2 : G} {r1 r2 : F} (h12 : r1 ≠ r2)
    (heq1 : P1 + (FieldModel.toNat r1) • Q1 = P2 + (FieldModel.toNat r1) • Q2)
    (heq2 : P1 + (FieldModel.toNat r2) • Q1 = P2 + (FieldModel.toNat r2) • Q2) :
    P1 = P2 ∧ Q1 = Q2 := by
  have hdiff : (FieldModel.toNat (r2 - r1)) • (Q1 - Q2) = 0 := by
    rw [toNat_sub_smul (hord _), smul_sub, smul_sub]
    have hsub : (P1 + (FieldModel.toNat r2) • Q1) - (P1 + (FieldModel.toNat r1) • Q1) =
        (P2 + (FieldModel.toNat r2) • Q2) - (P2 + (FieldModel.toNat r1) • Q2) := by
      rw [heq1, heq2]
    have hsimp : (FieldModel.toNat r2) • Q1 - (FieldModel.toNat r1) • Q1 =
        (FieldModel.toNat r2) • Q2 - (FieldModel.toNat r1) • Q2 := by
      have hl : (P1 + (FieldModel.toNat r2) • Q1) - (P1 + (FieldModel.toNat r1) • Q1) =
          (FieldModel.toNat r2) • Q1 - (FieldModel.toNat r1) • Q1 := by abel
      have hr : (P2 + (FieldModel.toNat r2) • Q2) - (P2 + (FieldModel.toNat r1) • Q2) =
          (FieldModel.toNat r2) • Q2 - (FieldModel.toNat r1) • Q2 := by abel
      rw [← hl, ← hr, hsub]
    have hsub0 : ((FieldModel.toNat r2) • Q1 - (FieldModel.toNat r1) • Q1) -
        ((FieldModel.toNat r2) • Q2 - (FieldModel.toNat r1) • Q2) = 0 := sub_eq_zero.mpr hsimp
    have hrearr : (FieldModel.toNat r2) • Q1 - (FieldModel.toNat r2) • Q2 -
        ((FieldModel.toNat r1) • Q1 - (FieldModel.toNat r1) • Q2) =
        ((FieldModel.toNat r2) • Q1 - (FieldModel.toNat r1) • Q1) -
        ((FieldModel.toNat r2) • Q2 - (FieldModel.toNat r1) • Q2) := by abel
    rw [hrearr, hsub0]
  have hQ : Q1 = Q2 :=
    sub_eq_zero.mp ((toNat_smul_eq_zero_iff (hord _) (sub_ne_zero.mpr h12.symm)).mp hdiff)
  subst hQ
  exact ⟨add_right_cancel heq1, rfl⟩

/-- 3-challenge quadratic extraction in a prime-order group:
`A + r_k • B + r_k² • C = A' + r_k • B' + r_k² • C'` at 3 distinct challenges implies
`A = A' ∧ B = B' ∧ C = C'`. -/
theorem pedersen_extract_three_challenges_quad
    (hord : ∀ P : G, FieldModel.modulus F • P = 0)
    {A B C A' B' C' : G} {r0 r1 r2 : F}
    (h01 : r0 ≠ r1) (h02 : r0 ≠ r2) (h12 : r1 ≠ r2)
    (heq0 : A + (FieldModel.toNat r0) • B + (FieldModel.toNat (r0 * r0)) • C =
            A' + (FieldModel.toNat r0) • B' + (FieldModel.toNat (r0 * r0)) • C')
    (heq1 : A + (FieldModel.toNat r1) • B + (FieldModel.toNat (r1 * r1)) • C =
            A' + (FieldModel.toNat r1) • B' + (FieldModel.toNat (r1 * r1)) • C')
    (heq2 : A + (FieldModel.toNat r2) • B + (FieldModel.toNat (r2 * r2)) • C =
            A' + (FieldModel.toNat r2) • B' + (FieldModel.toNat (r2 * r2)) • C') :
    A = A' ∧ B = B' ∧ C = C' := by
  let dA := A - A'
  let dB := B - B'
  let dC := C - C'
  have hzero : ∀ r : F,
      A + (FieldModel.toNat r) • B + (FieldModel.toNat (r * r)) • C =
      A' + (FieldModel.toNat r) • B' + (FieldModel.toNat (r * r)) • C' →
      dA + (FieldModel.toNat r) • dB + (FieldModel.toNat (r * r)) • dC = 0 := by
    intro r hr
    simp only [dA, dB, dC, smul_sub]
    have hsub := sub_eq_zero.mpr hr
    have hrearr :
        (A - A') + ((FieldModel.toNat r) • B - (FieldModel.toNat r) • B') +
          ((FieldModel.toNat (r * r)) • C - (FieldModel.toNat (r * r)) • C') =
        (A + (FieldModel.toNat r) • B + (FieldModel.toNat (r * r)) • C) -
          (A' + (FieldModel.toNat r) • B' + (FieldModel.toNat (r * r)) • C') := by abel
    rw [hrearr, hsub]
  have hz0 := hzero r0 heq0
  have hz1 := hzero r1 heq1
  have hz2 := hzero r2 heq2
  have hlin : ∀ {r : F},
      dA + (FieldModel.toNat r) • dB + (FieldModel.toNat (r * r)) • dC = 0 →
      (FieldModel.toNat (r - r0)) • (dB + (FieldModel.toNat (r + r0)) • dC) = 0 := by
    intro r hzr
    rw [smul_add, toNat_sub_smul (hord _), ← toNat_mul_smul (hord _),
        show (r - r0) * (r + r0) = r * r - r0 * r0 by ring, toNat_sub_smul (hord _)]
    have hsub : (dA + (FieldModel.toNat r) • dB + (FieldModel.toNat (r * r)) • dC) -
        (dA + (FieldModel.toNat r0) • dB + (FieldModel.toNat (r0 * r0)) • dC) = 0 := by
      rw [hzr, hz0, sub_self]
    have hrearr :
        ((FieldModel.toNat r) • dB - (FieldModel.toNat r0) • dB) +
          ((FieldModel.toNat (r * r)) • dC - (FieldModel.toNat (r0 * r0)) • dC) =
        (dA + (FieldModel.toNat r) • dB + (FieldModel.toNat (r * r)) • dC) -
          (dA + (FieldModel.toNat r0) • dB + (FieldModel.toNat (r0 * r0)) • dC) := by abel
    rw [hrearr, hsub]
  have hB1 : dB + (FieldModel.toNat (r1 + r0)) • dC = 0 :=
    (toNat_smul_eq_zero_iff (hord _) (sub_ne_zero.mpr h01.symm)).mp (hlin hz1)
  have hB2 : dB + (FieldModel.toNat (r2 + r0)) • dC = 0 :=
    (toNat_smul_eq_zero_iff (hord _) (sub_ne_zero.mpr h02.symm)).mp (hlin hz2)
  have hC0 : (FieldModel.toNat (r2 - r1)) • dC = 0 := by
    rw [show r2 - r1 = (r2 + r0) - (r1 + r0) by ring, toNat_sub_smul (hord _)]
    have hsub : (dB + (FieldModel.toNat (r2 + r0)) • dC) -
        (dB + (FieldModel.toNat (r1 + r0)) • dC) = 0 := by rw [hB2, hB1, sub_self]
    have hrearr : (FieldModel.toNat (r2 + r0)) • dC - (FieldModel.toNat (r1 + r0)) • dC =
        (dB + (FieldModel.toNat (r2 + r0)) • dC) -
          (dB + (FieldModel.toNat (r1 + r0)) • dC) := by abel
    rw [hrearr, hsub]
  have hdC : dC = 0 := (toNat_smul_eq_zero_iff (hord _) (sub_ne_zero.mpr h12.symm)).mp hC0
  have hdB : dB = 0 := by rw [hdC, smul_zero, add_zero] at hB1; exact hB1
  have hdA : dA = 0 := by rw [hdB, hdC, smul_zero, smul_zero, add_zero, add_zero] at hz0; exact hz0
  exact ⟨sub_eq_zero.mp hdA, sub_eq_zero.mp hdB, sub_eq_zero.mp hdC⟩

end PrimeOrderAndVandermonde

/-! ## Section 4: `LawfulCommitmentCurve` & `LawfulCommitmentKey` -/

/-- Unified proof-side typeclass consolidating `IPACurveOps`, `RelaxedNIFSOps`, `SpartanOps`,
`IPACoreModel`, `CoreBridge`, and `CurveHomomorphic` for a commitment curve (`Comm`, `Jac`, `CK`)
with scalar field `F`, standard/relaxed instance types `(StdInst, RelInst)`, and Mathlib group `G`.

Lives strictly in `proofs/LurkProofs/` (`D4`, `D87`); both `Pallas` (`VestaFp`, `PallasCurve`) and
`Vesta` (`PallasFp`, `VestaCurve`) satisfy this class unconditionally from `LurkProofs.Curve.Pasta`
and `LurkProofs.Curve.MSM`. -/
class LawfulCommitmentCurve (F Comm Jac CK StdInst RelInst G : Type)
    [FieldModel F] [TranscriptField F] [AddCommGroup G] where
  /-- Human-readable side prefix (`"Pallas"` or `"Vesta"`). -/
  side : String
  /-- Runtime IPA curve-operation dictionary. -/
  ipaOps : IPACurveOps Comm Jac F
  /-- Runtime general RelaxedNIFS curve/transcript dictionary. -/
  rnifsOps : RelaxedNIFSOps F Comm Jac CK RelInst
  /-- Runtime Spartan curve/transcript dictionary. -/
  spartanOps : SpartanOps Comm Jac F CK RelInst
  -- Agreement among the three runtime dictionaries (`rfl` on concrete Pasta instances)
  spartanOps_ipaOps : spartanOps.ipaOps = ipaOps
  rnifsOps_affineInf : rnifsOps.affineInf = ipaOps.affineInf
  rnifsOps_affineIsOnCurve : rnifsOps.affineIsOnCurve = ipaOps.affineIsOnCurve
  rnifsOps_affineToJac : rnifsOps.affineToJac = ipaOps.affineToJac
  rnifsOps_affineScalarMul : rnifsOps.affineScalarMul = ipaOps.affineScalarMul
  rnifsOps_jacAdd : rnifsOps.jacAdd = ipaOps.jacAdd
  rnifsOps_jacToAffine : rnifsOps.jacToAffine = ipaOps.jacToAffine
  rnifsOps_batchToAffine : rnifsOps.batchToAffine = ipaOps.batchToAffine
  rnifsOps_absorbScalar : rnifsOps.absorbScalar = TranscriptField.absorb
  rnifsOps_absorbScalarArray : rnifsOps.absorbScalarArray = TranscriptField.absorbArray
  rnifsOps_absorbPoint : rnifsOps.absorbPoint = ipaOps.absorbPoint
  rnifsOps_squeezeNonZero : rnifsOps.squeezeNonZero = TranscriptField.squeezeNonZero
  spartanOps_instCommW : spartanOps.instCommW = rnifsOps.instCommW
  spartanOps_instCommE : spartanOps.instCommE = rnifsOps.instCommE
  spartanOps_instU : spartanOps.instU = rnifsOps.instU
  spartanOps_instX : spartanOps.instX = rnifsOps.instX
  spartanOps_ckGensSize : spartanOps.ckGensSize = rnifsOps.ckGensSize
  -- Commitment key & Pedersen operations
  ckGens : CK → Array Comm
  ckGens_size : ∀ ck, (ckGens ck).size = rnifsOps.ckGensSize ck
  ckH : CK → Comm
  rnifsOps_ckH : rnifsOps.ckH = ckH
  commit : CK → Array F → Jac
  commitChecked : CK → Array F → Except String Jac
  commitBlindedAffine : CK → Array F → F → Comm
  commitBlindedAffineChecked_iff : ∀ ck v r res,
    rnifsOps.commitBlindedAffineChecked ck v r = .ok res ↔
      v.size ≤ (ckGens ck).size ∧ res = commitBlindedAffine ck v r
  commitChecked_eq_commit : ∀ ck v, v.size ≤ (ckGens ck).size → commitChecked ck v = .ok (commit ck v)
  commitBlindedAffine_zero_eq : ∀ ck v, ipaOps.affineIsOnCurve (ckH ck) = true →
    commitBlindedAffine ck v 0 = ipaOps.jacToAffine (commit ck v)
  -- Standard & Relaxed R1CS instance projections
  stdCommW : StdInst → Comm
  stdX : StdInst → Array F
  mkStdInst : Comm → Array F → StdInst
  stdInst_ext : ∀ {a b : StdInst}, stdCommW a = stdCommW b → stdX a = stdX b → a = b
  stdCommW_mk : ∀ c x, stdCommW (mkStdInst c x) = c
  stdX_mk : ∀ c x, stdX (mkStdInst c x) = x
  relInst_ext : ∀ {a b : RelInst},
    rnifsOps.instCommW a = rnifsOps.instCommW b →
    rnifsOps.instCommE a = rnifsOps.instCommE b →
    rnifsOps.instU a = rnifsOps.instU b →
    rnifsOps.instX a = rnifsOps.instX b → a = b
  relCommW_mk : ∀ cw ce u x, rnifsOps.instCommW (rnifsOps.mkInst cw ce u x) = cw
  relCommE_mk : ∀ cw ce u x, rnifsOps.instCommE (rnifsOps.mkInst cw ce u x) = ce
  relU_mk : ∀ cw ce u x, rnifsOps.instU (rnifsOps.mkInst cw ce u x) = u
  relX_mk : ∀ cw ce u x, rnifsOps.instX (rnifsOps.mkInst cw ce u x) = x
  defaultInst_eq : ∀ n, rnifsOps.defaultInst n =
    rnifsOps.mkInst ipaOps.affineInf ipaOps.affineInf 0 (Array.replicate n 0)
  relFromR1CS : StdInst → RelInst
  relFromR1CS_eq : ∀ u, relFromR1CS u = rnifsOps.mkInst (stdCommW u) ipaOps.affineInf 1 (stdX u)
  relFold : RelInst → StdInst → Comm → F → RelInst
  relFold_eq : ∀ U1 u2 commT r,
    let j1 := if r == 0 then ipaOps.affineToJac (rnifsOps.instCommW U1)
              else ipaOps.jacAdd (ipaOps.affineToJac (rnifsOps.instCommW U1))
                (ipaOps.affineScalarMul (stdCommW u2) r)
    let j2 := if r == 0 then ipaOps.affineToJac (rnifsOps.instCommE U1)
              else ipaOps.jacAdd (ipaOps.affineToJac (rnifsOps.instCommE U1))
                (ipaOps.affineScalarMul commT r)
    let aff := ipaOps.batchToAffine #[j1, j2]
    relFold U1 u2 commT r = rnifsOps.mkInst
      (aff.getD 0 ipaOps.affineInf)
      (aff.getD 1 ipaOps.affineInf)
      (rnifsOps.instU U1 + r)
      (vecAddScaled (rnifsOps.instX U1) (stdX u2) r)
  isSat : R1CSShape F → CK → StdInst → R1CSWitness F → Bool
  isSat_iff_constraints : ∀ shape ck inst wit,
    isSat shape ck inst wit = true ↔
      shape.numAux ≤ (ckGens ck).size ∧
      shape.SatConstraints wit.W (stdX inst) ∧
      stdCommW inst = commitBlindedAffine ck wit.W wit.rW
  isSatRelaxed : R1CSShape F → CK → RelInst → RelaxedR1CSWitness F → Bool
  isSatRelaxed_iff_raw : ∀ shape ck inst wit,
    isSatRelaxed shape ck inst wit = true ↔
      shape.minGenerators ≤ (ckGens ck).size ∧
      shape.SatRelaxedConstraints wit.W wit.E (rnifsOps.instU inst) (rnifsOps.instX inst) ∧
      rnifsOps.instCommW inst = commitBlindedAffine ck wit.W wit.rW ∧
      rnifsOps.instCommE inst =
        (if wit.E.all (· == 0) then ipaOps.jacToAffine (ipaOps.affineScalarMul (ckH ck) wit.rE)
         else commitBlindedAffine ck wit.E wit.rE)
  -- Mathlib group semantics
  isOnJac : Jac → Prop
  toG : Comm → G
  toGJ : Jac → G
  inf_onCurve : ipaOps.affineIsOnCurve ipaOps.affineInf = true
  inf_toG : toG ipaOps.affineInf = 0
  toG_injective : ∀ {P Q : Comm},
    ipaOps.affineIsOnCurve P = true → ipaOps.affineIsOnCurve Q = true →
    toG P = toG Q → P = Q
  isOnJac_iff_toAffine : ∀ J, isOnJac J ↔ ipaOps.affineIsOnCurve (ipaOps.jacToAffine J) = true
  affineToJac_onCurve : ∀ P, ipaOps.affineIsOnCurve P = true → isOnJac (ipaOps.affineToJac P)
  affineToJac_toAffine : ∀ P, ipaOps.affineIsOnCurve P = true → ipaOps.jacToAffine (ipaOps.affineToJac P) = P
  affineToJac_toG : ∀ P, ipaOps.affineIsOnCurve P = true → toGJ (ipaOps.affineToJac P) = toG P
  jacToAffine_onCurve : ∀ J, isOnJac J → ipaOps.affineIsOnCurve (ipaOps.jacToAffine J) = true
  jacToAffine_toG : ∀ J, isOnJac J → toG (ipaOps.jacToAffine J) = toGJ J
  jacAdd_onCurve : ∀ J1 J2, isOnJac J1 → isOnJac J2 → isOnJac (ipaOps.jacAdd J1 J2)
  jacAdd_toG : ∀ J1 J2, isOnJac J1 → isOnJac J2 → toGJ (ipaOps.jacAdd J1 J2) = toGJ J1 + toGJ J2
  jacEq_iff : ∀ J1 J2, isOnJac J1 → isOnJac J2 → (ipaOps.jacEq J1 J2 = true ↔ toGJ J1 = toGJ J2)
  affineScalarMul_onCurve : ∀ P s, ipaOps.affineIsOnCurve P = true → isOnJac (ipaOps.affineScalarMul P s)
  affineScalarMul_toG : ∀ P s, ipaOps.affineIsOnCurve P = true →
    toGJ (ipaOps.affineScalarMul P s) = (FieldModel.toNat s) • toG P
  batchToAffine_size : ∀ js, (ipaOps.batchToAffine js).size = js.size
  batchToAffine_getElem : ∀ js i (hi : i < js.size),
    (ipaOps.batchToAffine js)[i]'((batchToAffine_size js).symm ▸ hi) = ipaOps.jacToAffine js[i]
  msm_onCurve : ∀ (bs : Array Comm) (ss : Array F),
    min bs.size ss.size * 64 < USize.size →
    (∀ i (hi : i < bs.size), ipaOps.affineIsOnCurve bs[i] = true) →
    isOnJac (ipaOps.msm bs ss)
  msm_toG : ∀ (bs : Array Comm) (ss : Array F),
    min bs.size ss.size * 64 < USize.size →
    (∀ i (hi : i < bs.size), ipaOps.affineIsOnCurve bs[i] = true) →
    toGJ (ipaOps.msm bs ss) =
      ∑ i : Fin (min bs.size ss.size),
        (FieldModel.toNat (ss[i.val]'(lt_of_lt_of_le i.isLt (Nat.min_le_right _ _)))) •
          toG (bs[i.val]'(lt_of_lt_of_le i.isLt (Nat.min_le_left _ _)))
  -- Transcript squeeze & IPA U_ipa
  squeezeNonZero_ne_zero : ∀ tr label, (TranscriptField.squeezeNonZero (F := F) tr label).1 ≠ 0
  squeezeArray_size : ∀ tr label n, (spartanOps.squeezeArray tr label n).1.size = n
  deriveU? : Option Comm
  deriveU_onCurve : ∀ U, deriveU? = some U → ipaOps.affineIsOnCurve U = true
  spartanOps_ipaProve :
    spartanOps.ipaProve = fun ck tr c r v a rA rand =>
      IPACore.proveWith ipaOps side deriveU? (ckGens ck) (ckH ck) tr c r v a rA rand
  spartanOps_ipaVerify :
    spartanOps.ipaVerify = fun ck tr c r v proof =>
      IPACore.verifyWith ipaOps side deriveU? (ckGens ck).size (ckH ck) (commitChecked ck) tr c r v proof

/-- Pedersen commitment homomorphism & prime group-order bundle for a concrete commitment key `ck`
over a `LawfulCommitmentCurve`. Consolidates `Pallas.PedersenHomomorphic` and
`Vesta.PedersenHomomorphic` into a single generic predicate (`D87`). -/
structure LawfulCommitmentKey {F Comm Jac CK StdInst RelInst G : Type}
    [FieldModel F] [TranscriptField F] [AddCommGroup G]
    [C : LawfulCommitmentCurve F Comm Jac CK StdInst RelInst G]
    (ck : CK) : Prop where
  /-- Prime curve group order `FieldModel.modulus F • P = 0`. -/
  order_dvd : ∀ P : G, FieldModel.modulus F • P = 0
  /-- Every message generator `G_i` lies on the curve. -/
  gens_onCurve : ∀ i (hi : i < (C.ckGens ck).size), C.ipaOps.affineIsOnCurve (C.ckGens ck)[i] = true
  /-- Blinding generator `H` lies on the curve. -/
  h_onCurve : C.ipaOps.affineIsOnCurve (C.ckH ck) = true
  /-- Blinded Pedersen commitments lie on the curve whenever `v.size ≤ (ckGens ck).size`. -/
  commitBlindedAffine_isOnCurve : ∀ (v : Array F) (r : F),
    v.size ≤ (C.ckGens ck).size → C.ipaOps.affineIsOnCurve (C.commitBlindedAffine ck v r) = true
  /-- Homomorphic expansion of `commitBlindedAffine ck v r` in `G`. -/
  commitBlindedAffine_toG : ∀ (v : Array F) (r : F),
    v.size ≤ (C.ckGens ck).size →
    C.toG (C.commitBlindedAffine ck v r) =
      (∑ i ∈ Finset.range v.size,
        (FieldModel.toNat (v.getD i 0)) • C.toG ((C.ckGens ck).getD i C.ipaOps.affineInf)) +
      (FieldModel.toNat r) • C.toG (C.ckH ck)

/-! ## Section 5: Generic Commitment Lemmas & `(wLen, eLen)`-Parameterized `SatAt` / `SatRelaxedAt` -/

namespace CommitmentModel

section Generic

variable {F Comm Jac CK StdInst RelInst G : Type}
  [FieldModel F] [TranscriptField F] [AddCommGroup G]
  [C : LawfulCommitmentCurve F Comm Jac CK StdInst RelInst G]

/-- `(wLen)`-parameterized standard R1CS satisfaction (`SatAt`): length-`wLen` Pedersen commitment
opening `wit.W` whose `extract 0 shape.numAux` prefix satisfies `shape.SatConstraints`.
- Unpadded IVC: `wLen = shape.numAux`.
- Padded `CompressedSNARK` (`AUD-40`): `wLen = shape.ipaKeySize`. -/
def SatAt (wLen : Nat) (shape : R1CSShape F) (ck : CK) (inst : StdInst)
    (wit : R1CSWitness F) : Prop :=
  wLen ≤ (C.ckGens ck).size ∧
  shape.numAux ≤ wLen ∧
  wit.W.size = wLen ∧
  shape.SatConstraints (wit.W.extract 0 shape.numAux) (C.stdX inst) ∧
  C.stdCommW inst = C.commitBlindedAffine ck wit.W wit.rW

/-- `(wLen, eLen)`-parameterized Relaxed R1CS satisfaction (`SatRelaxedAt`): length-`wLen` witness
opening `wit.W` and length-`eLen` error opening `wit.E` whose prefixes `extract 0 shape.numAux` and
`extract 0 shape.numCons` satisfy `shape.SatRelaxedConstraints`.
- Unpadded IVC: `(wLen, eLen) = (shape.numAux, shape.numCons)`.
- Padded `CompressedSNARK` (`RG-158` / `AUD-40`): `(shape.ipaKeySize, shape.ipaKeySize)` or
  `(shape.ipaKeySize, shape.paddedCons)`. -/
def SatRelaxedAt (wLen eLen : Nat) (shape : R1CSShape F) (ck : CK) (inst : RelInst)
    (wit : RelaxedR1CSWitness F) : Prop :=
  max wLen eLen ≤ (C.ckGens ck).size ∧
  shape.numAux ≤ wLen ∧
  shape.numCons ≤ eLen ∧
  wit.W.size = wLen ∧
  wit.E.size = eLen ∧
  shape.SatRelaxedConstraints (wit.W.extract 0 shape.numAux) (wit.E.extract 0 shape.numCons)
    (C.rnifsOps.instU inst) (C.rnifsOps.instX inst) ∧
  C.rnifsOps.instCommW inst = C.commitBlindedAffine ck wit.W wit.rW ∧
  C.rnifsOps.instCommE inst = C.commitBlindedAffine ck wit.E wit.rE

/-- `commit ck vals` lies on curve whenever `vals.size ≤ (ckGens ck).size`. -/
theorem commit_isOnCurve {ck : CK} (hKey : LawfulCommitmentKey (C := C) ck)
    (vals : Array F) (hlen : vals.size ≤ (C.ckGens ck).size) :
    C.isOnJac (C.commit ck vals) := by
  rw [C.isOnJac_iff_toAffine, ← C.commitBlindedAffine_zero_eq ck vals hKey.h_onCurve]
  exact hKey.commitBlindedAffine_isOnCurve vals 0 hlen

/-- `toG (commitBlindedAffine ck v r)` in `Fin n` form. -/
theorem commitBlindedAffine_toG_fin {ck : CK} (hKey : LawfulCommitmentKey (C := C) ck)
    (v : Array F) {n : Nat} (hn : v.size = n) (r : F) (hv : n ≤ (C.ckGens ck).size) :
    C.toG (C.commitBlindedAffine ck v r) =
      (∑ i : Fin n, (FieldModel.toNat (v[i.val]'(hn.symm ▸ i.isLt))) •
        C.toG ((C.ckGens ck)[i.val]'(by omega))) +
      (FieldModel.toNat r) • C.toG (C.ckH ck) := by
  rw [hKey.commitBlindedAffine_toG v r (by omega), ← Fin.sum_univ_eq_sum_range]
  refine congrArg (· + (FieldModel.toNat r) • C.toG (C.ckH ck)) ?_
  exact Fintype.sum_equiv (finCongr hn) _ _ fun i => by
    dsimp only [finCongr, Equiv.coe_fn_mk, Fin.val_cast]
    rw [array_getD_eq_getElem v i.val 0 i.isLt,
        array_getD_eq_getElem (C.ckGens ck) i.val C.ipaOps.affineInf (by omega)]
    rfl

/-- `toGJ (commit ck vals)` in `Fin n` form. -/
theorem commit_toGJ_fin {ck : CK} (hKey : LawfulCommitmentKey (C := C) ck)
    (vals : Array F) {n : Nat} (hn : vals.size = n) (hv : n ≤ (C.ckGens ck).size) :
    C.toGJ (C.commit ck vals) =
      ∑ i : Fin n, (FieldModel.toNat (vals[i.val]'(hn.symm ▸ i.isLt))) •
        C.toG ((C.ckGens ck)[i.val]'(by omega)) := by
  have hjac := commit_isOnCurve hKey vals (by omega)
  rw [← C.jacToAffine_toG _ hjac, ← C.commitBlindedAffine_zero_eq ck vals hKey.h_onCurve,
      commitBlindedAffine_toG_fin hKey vals hn 0 hv, FieldModel.toNat_zero, zero_smul, add_zero]

/-- All-zero message vector commits to `(ckH ck).scalarMul r`. -/
theorem commitBlindedAffine_all_zero {ck : CK} (hKey : LawfulCommitmentKey (C := C) ck)
    {v : Array F} (r : F) (hle : v.size ≤ (C.ckGens ck).size)
    (hz : ∀ i (hi : i < v.size), v[i] = 0) :
    C.commitBlindedAffine ck v r =
      C.ipaOps.jacToAffine (C.ipaOps.affineScalarMul (C.ckH ck) r) := by
  have hsc := C.affineScalarMul_onCurve (C.ckH ck) r hKey.h_onCurve
  apply C.toG_injective (hKey.commitBlindedAffine_isOnCurve v r hle) (C.jacToAffine_onCurve _ hsc)
  rw [hKey.commitBlindedAffine_toG v r hle, C.jacToAffine_toG _ hsc,
      C.affineScalarMul_toG (C.ckH ck) r hKey.h_onCurve]
  have hsum :
      ∑ i ∈ Finset.range v.size,
        (FieldModel.toNat (v.getD i 0)) • C.toG ((C.ckGens ck).getD i C.ipaOps.affineInf) = 0 := by
    refine Finset.sum_eq_zero fun i hi => ?_
    have hiv : i < v.size := Finset.mem_range.mp hi
    rw [array_getD_eq_getElem v i 0 hiv, hz i hiv, FieldModel.toNat_zero, zero_smul]
  rw [hsum, zero_add]

/-- All-zero message vector with `r = 0` (or branching on `r == 0`) equals `commitBlindedAffine`. -/
theorem commitBlindedAffine_all_zero_ite {ck : CK} (hKey : LawfulCommitmentKey (C := C) ck)
    {v : Array F} (r : F) (hle : v.size ≤ (C.ckGens ck).size)
    (hz : v.all (· == 0) = true) :
    (if r == 0 then C.ipaOps.affineInf
     else C.ipaOps.jacToAffine (C.ipaOps.affineScalarMul (C.ckH ck) r)) =
      C.commitBlindedAffine ck v r := by
  rw [commitBlindedAffine_all_zero hKey r hle ((array_all_beq_zero_iff v).mp hz)]
  by_cases hr : r = 0
  · subst hr
    simp only [beq_self_eq_true, ↓reduceIte]
    have hsc := C.affineScalarMul_onCurve (C.ckH ck) 0 hKey.h_onCurve
    apply C.toG_injective C.inf_onCurve (C.jacToAffine_onCurve _ hsc)
    rw [C.inf_toG, C.jacToAffine_toG _ hsc, C.affineScalarMul_toG _ _ hKey.h_onCurve,
        FieldModel.toNat_zero, zero_smul]
  · simp [beq_false_of_ne hr]

/-- `Array.replicate n 0` with `r = 0` commits to `affineInf`. -/
theorem commitBlindedAffine_replicate_zero_zero {ck : CK} (hKey : LawfulCommitmentKey (C := C) ck)
    {n : Nat} (hle : n ≤ (C.ckGens ck).size) :
    C.commitBlindedAffine ck (Array.replicate n 0) 0 = C.ipaOps.affineInf := by
  have h1 := commitBlindedAffine_all_zero hKey (v := Array.replicate n 0) 0
    (by simp [hle]) (fun i hi => by simp)
  rw [h1]
  have hsc := C.affineScalarMul_onCurve (C.ckH ck) 0 hKey.h_onCurve
  apply C.toG_injective (C.jacToAffine_onCurve _ hsc) C.inf_onCurve
  rw [C.jacToAffine_toG _ hsc, C.affineScalarMul_toG _ _ hKey.h_onCurve,
      FieldModel.toNat_zero, zero_smul, C.inf_toG]

/-- Homomorphism of `commitBlindedAffine` over `vecAddScaled` in `G`. -/
theorem commitBlindedAffine_vecAddScaled_toG {ck : CK} (hKey : LawfulCommitmentKey (C := C) ck)
    {a b : Array F} (rA rB r : F) (hab : a.size = b.size) (hle : a.size ≤ (C.ckGens ck).size) :
    C.toG (C.commitBlindedAffine ck (vecAddScaled a b r) (rA + r * rB)) =
      C.toG (C.commitBlindedAffine ck a rA) +
        (FieldModel.toNat r) • C.toG (C.commitBlindedAffine ck b rB) := by
  have hsz : (vecAddScaled a b r).size ≤ (C.ckGens ck).size := by
    rw [vecAddScaled_size, ← hab, max_self]; exact hle
  rw [hKey.commitBlindedAffine_toG _ _ hsz,
      hKey.commitBlindedAffine_toG a rA hle,
      hKey.commitBlindedAffine_toG b rB (hab ▸ hle)]
  exact pedersen_sum_vecAddScaled
    (fun i => C.toG ((C.ckGens ck).getD i C.ipaOps.affineInf)) (C.toG (C.ckH ck))
    (fun _ => hKey.order_dvd _) (hKey.order_dvd _) hab rA rB r

/-- Appending trailing zeros preserves `commitBlindedAffine`. -/
theorem commitBlindedAffine_append_replicate_zero {ck : CK} (hKey : LawfulCommitmentKey (C := C) ck)
    (v : Array F) (pad : Nat) (r : F) (hle : v.size + pad ≤ (C.ckGens ck).size) :
    C.commitBlindedAffine ck (v ++ Array.replicate pad 0) r =
      C.commitBlindedAffine ck v r := by
  have hsz : (v ++ Array.replicate pad 0).size ≤ (C.ckGens ck).size := by
    simp only [Array.size_append, Array.size_replicate]; exact hle
  have hvck : v.size ≤ (C.ckGens ck).size := le_trans (Nat.le_add_right _ _) hle
  apply C.toG_injective (hKey.commitBlindedAffine_isOnCurve _ r hsz)
    (hKey.commitBlindedAffine_isOnCurve v r hvck)
  rw [hKey.commitBlindedAffine_toG _ r hsz, hKey.commitBlindedAffine_toG v r hvck]
  exact congrArg (· + (FieldModel.toNat r) • C.toG (C.ckH ck))
    (sum_range_append_replicate_zero
      (fun i => C.toG ((C.ckGens ck).getD i C.ipaOps.affineInf)) v pad)

/-- `MLE.padPow2Zero` preserves `commitBlindedAffine`. -/
theorem commitBlindedAffine_padPow2Zero {ck : CK} (hKey : LawfulCommitmentKey (C := C) ck)
    (v : Array F) (targetLen : Nat) (r : F)
    (_hv : v.size ≤ targetLen) (ht : targetLen ≤ (C.ckGens ck).size) :
    C.commitBlindedAffine ck (MLE.padPow2Zero v targetLen) r =
      C.commitBlindedAffine ck v r := by
  unfold MLE.padPow2Zero
  split
  · exact commitBlindedAffine_append_replicate_zero hKey v (targetLen - v.size) r (by omega)
  · rfl

/-- `SpartanCore.combineCommitments` preserves curve membership and computes `toG P + alpha • toG Q`. -/
theorem combineCommitments_spec (P Q : Comm) (alpha : F)
    (hP : C.ipaOps.affineIsOnCurve P = true) (hQ : C.ipaOps.affineIsOnCurve Q = true) :
    C.ipaOps.affineIsOnCurve (SpartanCore.combineCommitments C.ipaOps P Q alpha) = true ∧
    C.toG (SpartanCore.combineCommitments C.ipaOps P Q alpha) =
      C.toG P + (FieldModel.toNat alpha) • C.toG Q := by
  unfold SpartanCore.combineCommitments
  have hPj := C.affineToJac_onCurve P hP
  have hQa := C.affineScalarMul_onCurve Q alpha hQ
  have hadd := C.jacAdd_onCurve _ _ hPj hQa
  refine ⟨C.jacToAffine_onCurve _ hadd, ?_⟩
  rw [C.jacToAffine_toG _ hadd, C.jacAdd_toG _ _ hPj hQa,
      C.affineToJac_toG P hP, C.affineScalarMul_toG Q alpha hQ]

/-- Combining two blinded Pedersen commitments via `SpartanCore.combineCommitments` equals
committing to `vecAddScaled a b alpha` with blinding `rA + alpha * rB`. -/
theorem combineCommitments_vecAddScaled {ck : CK} (hKey : LawfulCommitmentKey (C := C) ck)
    {a b : Array F} (rA rB alpha : F)
    (hab : a.size = b.size) (hle : a.size ≤ (C.ckGens ck).size) :
    SpartanCore.combineCommitments C.ipaOps
      (C.commitBlindedAffine ck a rA) (C.commitBlindedAffine ck b rB) alpha =
    C.commitBlindedAffine ck (vecAddScaled a b alpha) (rA + alpha * rB) := by
  have hP := hKey.commitBlindedAffine_isOnCurve a rA hle
  have hQ := hKey.commitBlindedAffine_isOnCurve b rB (hab ▸ hle)
  have hcomb := combineCommitments_spec (C := C) _ _ alpha hP hQ
  have hsz : (vecAddScaled a b alpha).size ≤ (C.ckGens ck).size := by
    rw [vecAddScaled_size, ← hab, max_self]; exact hle
  apply C.toG_injective hcomb.1 (hKey.commitBlindedAffine_isOnCurve _ _ hsz)
  rw [hcomb.2, ← commitBlindedAffine_vecAddScaled_toG hKey rA rB alpha hab hle]

/-- Single-step folding helper in Jacobian coordinates: `if r == 0 then P else P + r • Q`. -/
theorem foldSingle_spec (P Q : Comm) (r : F)
    (hP : C.ipaOps.affineIsOnCurve P = true) (hQ : C.ipaOps.affineIsOnCurve Q = true) :
    let j := if r == 0 then C.ipaOps.affineToJac P
             else C.ipaOps.jacAdd (C.ipaOps.affineToJac P) (C.ipaOps.affineScalarMul Q r)
    C.isOnJac j ∧ C.toG (C.ipaOps.jacToAffine j) = C.toG P + (FieldModel.toNat r) • C.toG Q := by
  by_cases hr : r = 0
  · subst hr
    simp only [beq_self_eq_true, ↓reduceIte]
    refine ⟨C.affineToJac_onCurve P hP, ?_⟩
    rw [C.affineToJac_toAffine P hP, FieldModel.toNat_zero, zero_smul, add_zero]
  · simp only [beq_false_of_ne hr, Bool.false_eq_true, ↓reduceIte]
    have hPj := C.affineToJac_onCurve P hP
    have hQr := C.affineScalarMul_onCurve Q r hQ
    have hadd := C.jacAdd_onCurve _ _ hPj hQr
    refine ⟨hadd, ?_⟩
    rw [C.jacToAffine_toG _ hadd, C.jacAdd_toG _ _ hPj hQr,
        C.affineToJac_toG P hP, C.affineScalarMul_toG Q r hQ]

/-- Exact characterization of `isSat` in terms of unpadded `SatAt shape.numAux`. -/
theorem isSat_iff_satAt (shape : R1CSShape F) (ck : CK) (inst : StdInst) (wit : R1CSWitness F) :
    C.isSat shape ck inst wit = true ↔ SatAt (C := C) shape.numAux shape ck inst wit := by
  rw [C.isSat_iff_constraints]
  constructor
  · rintro ⟨hck, hsat, hcw⟩
    have hW : wit.W.size = shape.numAux := hsat.2.1
    refine ⟨hck, le_refl _, hW, ?_, hcw⟩
    rw [extract_zero_of_size_eq wit.W hW]; exact hsat
  · rintro ⟨hck, _, hW, hsat, hcw⟩
    rw [extract_zero_of_size_eq wit.W hW] at hsat
    exact ⟨hck, hsat, hcw⟩

/-- Exact characterization of `isSatRelaxed` under `LawfulCommitmentKey ck` in terms of unpadded
`SatRelaxedAt shape.numAux shape.numCons`. -/
theorem isSatRelaxed_iff_satRelaxedAt {ck : CK} (hKey : LawfulCommitmentKey (C := C) ck)
    (shape : R1CSShape F) (inst : RelInst) (wit : RelaxedR1CSWitness F) :
    C.isSatRelaxed shape ck inst wit = true ↔
      SatRelaxedAt (C := C) shape.numAux shape.numCons shape ck inst wit := by
  rw [C.isSatRelaxed_iff_raw]
  constructor
  · rintro ⟨hck, hsat, hcw, hce⟩
    have hW : wit.W.size = shape.numAux := hsat.2.1
    have hE : wit.E.size = shape.numCons := hsat.2.2.1
    refine ⟨hck, le_refl _, le_refl _, hW, hE, ?_, hcw, ?_⟩
    · rw [extract_zero_of_size_eq wit.W hW, extract_zero_of_size_eq wit.E hE]; exact hsat
    · by_cases hall : wit.E.all (· == 0) = true
      · simp only [hall, ↓reduceIte] at hce
        rw [hce, ← commitBlindedAffine_all_zero hKey wit.rE
          (by unfold R1CSShape.minGenerators at hck; omega) ((array_all_beq_zero_iff wit.E).mp hall)]
      · simp only [Bool.eq_false_iff.mpr hall, Bool.false_eq_true, ↓reduceIte] at hce
        exact hce
  · rintro ⟨hck, _, _, hW, hE, hsat, hcw, hce⟩
    rw [extract_zero_of_size_eq wit.W hW, extract_zero_of_size_eq wit.E hE] at hsat
    refine ⟨hck, hsat, hcw, ?_⟩
    by_cases hall : wit.E.all (· == 0) = true
    · simp only [hall, ↓reduceIte]
      rw [hce, commitBlindedAffine_all_zero hKey wit.rE
        (by rw [hE]; exact le_trans (le_max_right _ _) hck) ((array_all_beq_zero_iff wit.E).mp hall)]
    · simp only [Bool.eq_false_iff.mpr hall, Bool.false_eq_true, ↓reduceIte]
      exact hce

/-- Length lifting for `SatAt`: any `wLen₁`-opening lifts to `wLen₂ ≥ wLen₁` by trailing zero padding. -/
theorem SatAt.lift {ck : CK} (hKey : LawfulCommitmentKey (C := C) ck)
    {shape : R1CSShape F} {wLen₁ wLen₂ : Nat} {inst : StdInst} {wit : R1CSWitness F}
    (hsat : SatAt (C := C) wLen₁ shape ck inst wit)
    (hle : wLen₁ ≤ wLen₂) (hck : wLen₂ ≤ (C.ckGens ck).size) :
    SatAt (C := C) wLen₂ shape ck inst
      { W := wit.W ++ Array.replicate (wLen₂ - wLen₁) 0, rW := wit.rW } := by
  obtain ⟨_, haux, hW, hsatC, hcw⟩ := hsat
  have hsz : (wit.W ++ Array.replicate (wLen₂ - wLen₁) 0).size = wLen₂ := by
    simp only [Array.size_append, Array.size_replicate, hW]; omega
  refine ⟨hck, le_trans haux hle, hsz, ?_, ?_⟩
  · have hext : (wit.W ++ Array.replicate (wLen₂ - wLen₁) 0).extract 0 shape.numAux =
        wit.W.extract 0 shape.numAux := by
      apply Array.ext
      · simp [hW]; omega
      · intro i h1 h2
        have hi : i < shape.numAux := by simp only [Array.size_extract, hW] at h2; omega
        rw [Array.getElem_extract, Array.getElem_extract]
        simp only [Nat.zero_add]
        exact Array.getElem_append_left (by omega)
    rw [hext]; exact hsatC
  · rw [commitBlindedAffine_append_replicate_zero hKey wit.W (wLen₂ - wLen₁) wit.rW (by omega)]
    exact hcw

/-- Length lifting for `SatRelaxedAt`: any `(wLen₁, eLen₁)`-opening lifts to `(wLen₂, eLen₂)` by
trailing zero padding. -/
theorem SatRelaxedAt.lift {ck : CK} (hKey : LawfulCommitmentKey (C := C) ck)
    {shape : R1CSShape F} {wLen₁ eLen₁ wLen₂ eLen₂ : Nat}
    {inst : RelInst} {wit : RelaxedR1CSWitness F}
    (hsat : SatRelaxedAt (C := C) wLen₁ eLen₁ shape ck inst wit)
    (hwLe : wLen₁ ≤ wLen₂) (heLe : eLen₁ ≤ eLen₂)
    (hck : max wLen₂ eLen₂ ≤ (C.ckGens ck).size) :
    SatRelaxedAt (C := C) wLen₂ eLen₂ shape ck inst
      { W := wit.W ++ Array.replicate (wLen₂ - wLen₁) 0
        E := wit.E ++ Array.replicate (eLen₂ - eLen₁) 0
        rW := wit.rW
        rE := wit.rE } := by
  obtain ⟨_, haux, hcons, hW, hE, hsatC, hcw, hce⟩ := hsat
  have hWsz : (wit.W ++ Array.replicate (wLen₂ - wLen₁) 0).size = wLen₂ := by
    simp only [Array.size_append, Array.size_replicate, hW]; omega
  have hEsz : (wit.E ++ Array.replicate (eLen₂ - eLen₁) 0).size = eLen₂ := by
    simp only [Array.size_append, Array.size_replicate, hE]; omega
  have hext : ∀ (v : Array F) (m n pad : Nat), m ≤ v.size →
      (v ++ Array.replicate pad 0).extract 0 m = v.extract 0 m := by
    intro v m _ pad hm
    apply Array.ext
    · simp; omega
    · intro i h1 h2
      have hi : i < m := by simp only [Array.size_extract] at h2; omega
      rw [Array.getElem_extract, Array.getElem_extract]
      simp only [Nat.zero_add]
      exact Array.getElem_append_left (by omega)
  refine ⟨hck, le_trans haux hwLe, le_trans hcons heLe, hWsz, hEsz, ?_, ?_, ?_⟩
  · rw [hext wit.W shape.numAux wLen₂ _ (by omega), hext wit.E shape.numCons eLen₂ _ (by omega)]
    exact hsatC
  · rw [commitBlindedAffine_append_replicate_zero hKey wit.W (wLen₂ - wLen₁) wit.rW (by omega)]
    exact hcw
  · rw [commitBlindedAffine_append_replicate_zero hKey wit.E (eLen₂ - eLen₁) wit.rE (by omega)]
    exact hce

/-- Default `(defaultInst, default)` satisfies `SatRelaxedAt shape.numAux shape.numCons`. -/
theorem SatRelaxedAt.default {ck : CK} (hKey : LawfulCommitmentKey (C := C) ck)
    (shape : R1CSShape F) (hwf : shape.isWellFormed = true)
    (hck : shape.minGenerators ≤ (C.ckGens ck).size) :
    SatRelaxedAt (C := C) shape.numAux shape.numCons shape ck
      (C.rnifsOps.defaultInst shape.numPub) (RelaxedR1CSWitness.default shape) := by
  have hckW : shape.numAux ≤ (C.ckGens ck).size := le_trans (le_max_left _ _) hck
  have hckE : shape.numCons ≤ (C.ckGens ck).size := le_trans (le_max_right _ _) hck
  refine ⟨hck, le_refl _, le_refl _, by simp [RelaxedR1CSWitness.default],
    by simp [RelaxedR1CSWitness.default], ?_, ?_, ?_⟩
  · rw [C.defaultInst_eq, C.relU_mk, C.relX_mk]
    simp only [RelaxedR1CSWitness.default, extract_zero_of_size_eq _ (Array.size_replicate ..)]
    exact shape.satRelaxedConstraints_default hwf
  · rw [C.defaultInst_eq, C.relCommW_mk]
    exact (commitBlindedAffine_replicate_zero_zero hKey hckW).symm
  · rw [C.defaultInst_eq, C.relCommE_mk]
    exact (commitBlindedAffine_replicate_zero_zero hKey hckE).symm

/-- Lifting a standard `SatAt shape.numAux` to `SatRelaxedAt shape.numAux shape.numCons` via
`relFromR1CS` and `RelaxedR1CSWitness.fromR1CS`. -/
theorem SatRelaxedAt.fromR1CS {ck : CK} (hKey : LawfulCommitmentKey (C := C) ck)
    (shape : R1CSShape F) {inst : StdInst} {wit : R1CSWitness F}
    (hsat : SatAt (C := C) shape.numAux shape ck inst wit)
    (hck : shape.minGenerators ≤ (C.ckGens ck).size) :
    SatRelaxedAt (C := C) shape.numAux shape.numCons shape ck
      (C.relFromR1CS inst) (RelaxedR1CSWitness.fromR1CS shape wit) := by
  obtain ⟨_, _, hW, hsatC, hcw⟩ := hsat
  have hckE : shape.numCons ≤ (C.ckGens ck).size := le_trans (le_max_right _ _) hck
  refine ⟨hck, le_refl _, le_refl _, hW, by simp [RelaxedR1CSWitness.fromR1CS], ?_, ?_, ?_⟩
  · rw [C.relFromR1CS_eq, C.relU_mk, C.relX_mk]
    simp only [RelaxedR1CSWitness.fromR1CS, extract_zero_of_size_eq _ (Array.size_replicate ..)]
    exact shape.satRelaxedConstraints_fromR1CS hsatC
  · rw [C.relFromR1CS_eq, C.relCommW_mk]; exact hcw
  · rw [C.relFromR1CS_eq, C.relCommE_mk]
    exact (commitBlindedAffine_replicate_zero_zero hKey hckE).symm

/-- Standard NIFS folding preserves commitment openings for any `(wLen, eLen)`. -/
theorem fold_preserves_commitments {ck : CK} (hKey : LawfulCommitmentKey (C := C) ck)
    {U1 : RelInst} {u2 : StdInst} {W1 : RelaxedR1CSWitness F} {w2 : R1CSWitness F}
    {T : Array F} {commT : Comm} {rT r : F}
    (hWsz : W1.W.size = w2.W.size) (hEsz : W1.E.size = T.size)
    (hWck : W1.W.size ≤ (C.ckGens ck).size) (hEck : W1.E.size ≤ (C.ckGens ck).size)
    (hW1 : C.rnifsOps.instCommW U1 = C.commitBlindedAffine ck W1.W W1.rW)
    (hE1 : C.rnifsOps.instCommE U1 = C.commitBlindedAffine ck W1.E W1.rE)
    (hW2 : C.stdCommW u2 = C.commitBlindedAffine ck w2.W w2.rW)
    (hT : commT = C.commitBlindedAffine ck T rT) :
    let U' := C.relFold U1 u2 commT r
    let W' := RelaxedR1CSWitness.fold W1 w2 T rT r
    C.rnifsOps.instCommW U' = C.commitBlindedAffine ck W'.W W'.rW ∧
    C.rnifsOps.instCommE U' = C.commitBlindedAffine ck W'.E W'.rE := by
  have honW1 := hW1 ▸ hKey.commitBlindedAffine_isOnCurve W1.W W1.rW hWck
  have honE1 := hE1 ▸ hKey.commitBlindedAffine_isOnCurve W1.E W1.rE hEck
  have honW2 := hW2 ▸ hKey.commitBlindedAffine_isOnCurve w2.W w2.rW (hWsz ▸ hWck)
  have honT := hT ▸ hKey.commitBlindedAffine_isOnCurve T rT (hEsz ▸ hEck)
  have hfW := foldSingle_spec (C := C) (C.rnifsOps.instCommW U1) (C.stdCommW u2) r honW1 honW2
  have hfE := foldSingle_spec (C := C) (C.rnifsOps.instCommE U1) commT r honE1 honT
  have hW' : (RelaxedR1CSWitness.fold W1 w2 T rT r).W = vecAddScaled W1.W w2.W r ∧
      (RelaxedR1CSWitness.fold W1 w2 T rT r).E = vecAddScaled W1.E T r ∧
      (RelaxedR1CSWitness.fold W1 w2 T rT r).rW = W1.rW + r * w2.rW ∧
      (RelaxedR1CSWitness.fold W1 w2 T rT r).rE = W1.rE + r * rT := by
    unfold RelaxedR1CSWitness.fold
    split <;> exact ⟨rfl, rfl, rfl, rfl⟩
  rcases hW' with ⟨hWW, hWE, hWrW, hWrE⟩
  have hfold := C.relFold_eq U1 u2 commT r
  dsimp only at hfold hfW hfE
  set j1 := if r == 0 then C.ipaOps.affineToJac (C.rnifsOps.instCommW U1)
            else C.ipaOps.jacAdd (C.ipaOps.affineToJac (C.rnifsOps.instCommW U1))
              (C.ipaOps.affineScalarMul (C.stdCommW u2) r)
  set j2 := if r == 0 then C.ipaOps.affineToJac (C.rnifsOps.instCommE U1)
            else C.ipaOps.jacAdd (C.ipaOps.affineToJac (C.rnifsOps.instCommE U1))
              (C.ipaOps.affineScalarMul commT r)
  set aff := C.ipaOps.batchToAffine #[j1, j2]
  have hsz : aff.size = 2 := C.batchToAffine_size #[j1, j2]
  have ha0 : aff.getD 0 C.ipaOps.affineInf = C.ipaOps.jacToAffine j1 := by
    rw [array_getD_eq_getElem aff 0 _ (by omega)]
    simpa [aff] using C.batchToAffine_getElem #[j1, j2] 0 (by simp)
  have ha1 : aff.getD 1 C.ipaOps.affineInf = C.ipaOps.jacToAffine j2 := by
    rw [array_getD_eq_getElem aff 1 _ (by omega)]
    simpa [aff] using C.batchToAffine_getElem #[j1, j2] 1 (by simp)
  have hWsz' : (vecAddScaled W1.W w2.W r).size ≤ (C.ckGens ck).size := by
    rw [vecAddScaled_size, ← hWsz, max_self]; exact hWck
  have hEsz' : (vecAddScaled W1.E T r).size ≤ (C.ckGens ck).size := by
    rw [vecAddScaled_size, ← hEsz, max_self]; exact hEck
  constructor
  · rw [hfold, C.relCommW_mk, ha0, hWW, hWrW]
    apply C.toG_injective (C.jacToAffine_onCurve j1 hfW.1)
      (hKey.commitBlindedAffine_isOnCurve _ _ hWsz')
    rw [hfW.2, hW1, hW2, commitBlindedAffine_vecAddScaled_toG hKey W1.rW w2.rW r hWsz hWck]
  · rw [hfold, C.relCommE_mk, ha1, hWE, hWrE]
    apply C.toG_injective (C.jacToAffine_onCurve j2 hfE.1)
      (hKey.commitBlindedAffine_isOnCurve _ _ hEsz')
    rw [hfE.2, hE1, hT, commitBlindedAffine_vecAddScaled_toG hKey W1.rE rT r hEsz hEck]

/-- Generic non-vacuity of `U_slack` at any `wLen > shape.numAux` (`AUD-40`):
whenever `shape.numAux < wLen` and `max wLen eLen ≤ (ckGens ck).size`, `shape.numCons ≤ eLen`,
`shape.isWellFormed = true`, `shape.numPub = 2`, the slack instance
`mkInst (ckGens ck)[shape.numAux] affineInf 0 #[0, 0]` satisfies `SatRelaxedAt wLen eLen`. -/
theorem SatRelaxedAt.slack_nonvacuous {ck : CK} (hKey : LawfulCommitmentKey (C := C) ck)
    (shape : R1CSShape F) (wLen eLen : Nat)
    (hwf : shape.isWellFormed = true) (hPub : shape.numPub = 2)
    (hSlack : shape.numAux < wLen) (hCons : shape.numCons ≤ eLen)
    (hck : max wLen eLen ≤ (C.ckGens ck).size) :
    let U_slack : RelInst :=
      C.rnifsOps.mkInst ((C.ckGens ck)[shape.numAux]'(by omega)) C.ipaOps.affineInf 0 #[0, 0]
    ∃ W_slack : RelaxedR1CSWitness F,
      SatRelaxedAt (C := C) wLen eLen shape ck U_slack W_slack := by
  intro U_slack
  let wPad : Array F := (Array.replicate wLen (0 : F)).set shape.numAux 1 (by simp [hSlack])
  let ePad : Array F := Array.replicate eLen (0 : F)
  refine ⟨{ W := wPad, E := ePad, rW := 0, rE := 0 }, hck, Nat.le_of_lt hSlack, hCons,
    by simp [wPad], by simp [ePad], ?_, ?_, ?_⟩
  · have hWext : wPad.extract 0 shape.numAux = Array.replicate shape.numAux (0 : F) := by
      apply Array.ext
      · simp [wPad, Nat.le_of_lt hSlack]
      · intro i h1 h2
        have hi : i < shape.numAux := by simpa using h2
        rw [Array.getElem_extract, Array.getElem_replicate]
        simp only [Nat.zero_add, wPad]
        rw [Array.getElem_set_ne (by simp [hSlack]) (by simp; omega) (by omega),
            Array.getElem_replicate]
    have hEext : ePad.extract 0 shape.numCons = Array.replicate shape.numCons (0 : F) := by
      apply Array.ext
      · simp [ePad, hCons]
      · intro i h1 h2
        rw [Array.getElem_extract, Array.getElem_replicate]; simp
    have hX : (#[(0 : F), 0] : Array F) = Array.replicate shape.numPub (0 : F) := by
      rw [hPub]; rfl
    rw [C.relU_mk, C.relX_mk, hWext, hEext, hX]
    exact shape.satRelaxedConstraints_default hwf
  · rw [C.relCommW_mk]
    have hckW : wPad.size ≤ (C.ckGens ck).size := by simp [wPad]; omega
    apply C.toG_injective (hKey.gens_onCurve shape.numAux (by omega))
      (hKey.commitBlindedAffine_isOnCurve wPad 0 hckW)
    rw [hKey.commitBlindedAffine_toG wPad 0 hckW, FieldModel.toNat_zero, zero_smul, add_zero]
    have hsum := sum_range_single_one (F := F)
      (fun i => C.toG ((C.ckGens ck).getD i C.ipaOps.affineInf)) wLen shape.numAux hSlack
    dsimp only at hsum
    rw [hsum, array_getD_eq_getElem (C.ckGens ck) shape.numAux C.ipaOps.affineInf (by omega)]
  · rw [C.relCommE_mk]
    exact (commitBlindedAffine_replicate_zero_zero hKey (by omega)).symm

/-- **Generic `(wLen, eLen)`-parameterized fixed-witness 3-challenge extraction for standard NIFS**:
given `LawfulCommitmentKey ck`, 3 distinct challenges `r1, r2, r3`, and satisfying `(wLen, eLen)`
witnesses `W1.fold W2 T rT r_k` for `relFold U1 u2 commT r_k`, proves `SatRelaxedAt wLen eLen` for
`(U1, W1)`, `SatAt wLen` for `(u2, W2)`, cross-term prefix agreement, and `commT = commitBlindedAffine ck T rT`. -/
theorem extract_std_of_three_challenges_folded {ck : CK} (hKey : LawfulCommitmentKey (C := C) ck)
    (shape : R1CSShape F) (wLen eLen : Nat)
    {U1 : RelInst} {W1 : RelaxedR1CSWitness F}
    {u2 : StdInst} {W2 : R1CSWitness F}
    {T : Array F} {commT : Comm} {rT r1 r2 r3 : F}
    (hpW1 : C.ipaOps.affineIsOnCurve (C.rnifsOps.instCommW U1) = true)
    (hpE1 : C.ipaOps.affineIsOnCurve (C.rnifsOps.instCommE U1) = true)
    (hpW2 : C.ipaOps.affineIsOnCurve (C.stdCommW u2) = true)
    (hpT : C.ipaOps.affineIsOnCurve commT = true)
    (hW1 : W1.W.size = wLen) (hW2 : W2.W.size = wLen)
    (hE1 : W1.E.size = eLen) (hT : T.size = eLen)
    (hX1 : (C.rnifsOps.instX U1).size = shape.numPub)
    (hX2 : (C.stdX u2).size = shape.numPub)
    (h12 : r1 ≠ r2) (h13 : r1 ≠ r3) (h23 : r2 ≠ r3)
    (hs1 : SatRelaxedAt (C := C) wLen eLen shape ck
      (C.relFold U1 u2 commT r1) (W1.fold W2 T rT r1))
    (hs2 : SatRelaxedAt (C := C) wLen eLen shape ck
      (C.relFold U1 u2 commT r2) (W1.fold W2 T rT r2))
    (hs3 : SatRelaxedAt (C := C) wLen eLen shape ck
      (C.relFold U1 u2 commT r3) (W1.fold W2 T rT r3)) :
    SatRelaxedAt (C := C) wLen eLen shape ck U1 W1 ∧
    SatAt (C := C) wLen shape ck u2 W2 ∧
    (∀ i, i < shape.numCons →
      (T.extract 0 shape.numCons).getD i 0 =
        shape.CrossTermAt (C.rnifsOps.instU U1) 1
          (R1CSShape.assembleRelaxed (W1.W.extract 0 shape.numAux) (C.rnifsOps.instU U1) (C.rnifsOps.instX U1))
          (R1CSShape.assemble (W2.W.extract 0 shape.numAux) (C.stdX u2)) i) ∧
    commT = C.commitBlindedAffine ck T rT := by
  obtain ⟨hck, haux, hcons, _, _, hsat1, hcw1, hce1⟩ := hs1
  obtain ⟨_, _, _, _, _, hsat2, hcw2, hce2⟩ := hs2
  obtain ⟨_, _, _, _, _, hsat3, _, _⟩ := hs3
  have hWfold : ∀ r : F,
      (W1.fold W2 T rT r).W = vecAddScaled W1.W W2.W r ∧
      (W1.fold W2 T rT r).E = vecAddScaled W1.E T r ∧
      (W1.fold W2 T rT r).rW = W1.rW + r * W2.rW ∧
      (W1.fold W2 T rT r).rE = W1.rE + r * rT := by
    intro r; unfold RelaxedR1CSWitness.fold; split <;> exact ⟨rfl, rfl, rfl, rfl⟩
  have hfoldG : ∀ r : F,
      C.toG (C.rnifsOps.instCommW (C.relFold U1 u2 commT r)) =
        C.toG (C.rnifsOps.instCommW U1) + (FieldModel.toNat r) • C.toG (C.stdCommW u2) ∧
      C.toG (C.rnifsOps.instCommE (C.relFold U1 u2 commT r)) =
        C.toG (C.rnifsOps.instCommE U1) + (FieldModel.toNat r) • C.toG commT ∧
      C.rnifsOps.instU (C.relFold U1 u2 commT r) = C.rnifsOps.instU U1 + r ∧
      C.rnifsOps.instX (C.relFold U1 u2 commT r) = vecAddScaled (C.rnifsOps.instX U1) (C.stdX u2) r := by
    intro r
    have hfW := foldSingle_spec (C := C) (C.rnifsOps.instCommW U1) (C.stdCommW u2) r hpW1 hpW2
    have hfE := foldSingle_spec (C := C) (C.rnifsOps.instCommE U1) commT r hpE1 hpT
    have hfold := C.relFold_eq U1 u2 commT r
    dsimp only at hfold hfW hfE
    set j1 := if r == 0 then C.ipaOps.affineToJac (C.rnifsOps.instCommW U1)
              else C.ipaOps.jacAdd (C.ipaOps.affineToJac (C.rnifsOps.instCommW U1))
                (C.ipaOps.affineScalarMul (C.stdCommW u2) r)
    set j2 := if r == 0 then C.ipaOps.affineToJac (C.rnifsOps.instCommE U1)
              else C.ipaOps.jacAdd (C.ipaOps.affineToJac (C.rnifsOps.instCommE U1))
                (C.ipaOps.affineScalarMul commT r)
    set aff := C.ipaOps.batchToAffine #[j1, j2]
    have hsz : aff.size = 2 := C.batchToAffine_size #[j1, j2]
    have ha0 : aff.getD 0 C.ipaOps.affineInf = C.ipaOps.jacToAffine j1 := by
      rw [array_getD_eq_getElem aff 0 _ (by omega)]
      simpa [aff] using C.batchToAffine_getElem #[j1, j2] 0 (by simp)
    have ha1 : aff.getD 1 C.ipaOps.affineInf = C.ipaOps.jacToAffine j2 := by
      rw [array_getD_eq_getElem aff 1 _ (by omega)]
      simpa [aff] using C.batchToAffine_getElem #[j1, j2] 1 (by simp)
    rw [hfold, C.relCommW_mk, C.relCommE_mk, C.relU_mk, C.relX_mk, ha0, ha1]
    exact ⟨hfW.2, hfE.2, rfl, rfl⟩
  -- Algebraic 3-challenge extraction on the prefixes (using E2 = 0^numCons, u2 = 1)
  have hprep : ∀ r : F,
      shape.SatRelaxedConstraints
        ((W1.fold W2 T rT r).W.extract 0 shape.numAux)
        ((W1.fold W2 T rT r).E.extract 0 shape.numCons)
        (C.rnifsOps.instU (C.relFold U1 u2 commT r))
        (C.rnifsOps.instX (C.relFold U1 u2 commT r)) →
      shape.SatRelaxedConstraints
        (vecAddScaled (W1.W.extract 0 shape.numAux) (W2.W.extract 0 shape.numAux) r)
        (vecAddScaled (vecAddScaled (W1.E.extract 0 shape.numCons) (T.extract 0 shape.numCons) r)
          (Array.replicate shape.numCons 0) (r * r))
        (C.rnifsOps.instU U1 + r * 1)
        (vecAddScaled (C.rnifsOps.instX U1) (C.stdX u2) r) := by
    intro r hs
    rw [(hWfold r).1, (hWfold r).2.1, (hfoldG r).2.2.1, (hfoldG r).2.2.2,
        vecAddScaled_extract_zero W1.W W2.W r (by omega) (by omega),
        vecAddScaled_extract_zero W1.E T r (by omega) (by omega)] at hs
    have hE0 : vecAddScaled (vecAddScaled (W1.E.extract 0 shape.numCons) (T.extract 0 shape.numCons) r)
        (Array.replicate shape.numCons 0) (r * r) =
        vecAddScaled (W1.E.extract 0 shape.numCons) (T.extract 0 shape.numCons) r := by
      apply Array.ext
      · simp [vecAddScaled_size, hE1, hT, hcons]
      · intro i h1 h2
        rw [vecAddScaled_getElem]
        have hi : i < shape.numCons := by
          simp only [vecAddScaled_size, Array.size_extract, hE1, hT] at h2; omega
        rw [array_getD_eq_getElem _ i 0 h2,
            array_getD_eq_getElem (Array.replicate shape.numCons 0) i 0 (by simp; exact hi),
            Array.getElem_replicate, mul_zero, add_zero]
    rw [hE0, mul_one]; exact hs
  obtain ⟨hSat1, hSat2Rel, hTeq⟩ := satRelaxedConstraints_extract_three_challenges shape
    h12 h13 h23
    (by simp [hW1, haux]) (by simp [hW2, haux])
    (by simp [hE1, hcons]) (by simp) (by simp [hT, hcons])
    hX1 hX2 (hprep r1 hsat1) (hprep r2 hsat2) (hprep r3 hsat3)
  have hSat2 : shape.SatConstraints (W2.W.extract 0 shape.numAux) (C.stdX u2) := by
    obtain ⟨hwf, hW2', _, hX2', hrows⟩ := hSat2Rel
    refine ⟨hwf, hW2', hX2', fun i hi => ?_⟩
    have hr := hrows i hi
    unfold R1CSShape.RowSatRelaxed at hr
    rw [array_getD_eq_getElem _ i 0 (by simp; exact hi), Array.getElem_replicate, one_mul, add_zero] at hr
    exact hr
  -- Commitment extraction via 2-challenge cancellation
  have hWck : wLen ≤ (C.ckGens ck).size := le_trans (le_max_left _ _) hck
  have hEck : eLen ≤ (C.ckGens ck).size := le_trans (le_max_right _ _) hck
  have ⟨hmW1, hmW2⟩ := pedersen_extract_two_challenges (F := F) hKey.order_dvd h12
    (show C.toG (C.rnifsOps.instCommW U1) + (FieldModel.toNat r1) • C.toG (C.stdCommW u2) =
        C.toG (C.commitBlindedAffine ck W1.W W1.rW) + (FieldModel.toNat r1) • C.toG (C.commitBlindedAffine ck W2.W W2.rW) by
      rw [← (hfoldG r1).1, hcw1, (hWfold r1).1, (hWfold r1).2.2.1]
      exact commitBlindedAffine_vecAddScaled_toG hKey W1.rW W2.rW r1 (by omega) (by omega))
    (show C.toG (C.rnifsOps.instCommW U1) + (FieldModel.toNat r2) • C.toG (C.stdCommW u2) =
        C.toG (C.commitBlindedAffine ck W1.W W1.rW) + (FieldModel.toNat r2) • C.toG (C.commitBlindedAffine ck W2.W W2.rW) by
      rw [← (hfoldG r2).1, hcw2, (hWfold r2).1, (hWfold r2).2.2.1]
      exact commitBlindedAffine_vecAddScaled_toG hKey W1.rW W2.rW r2 (by omega) (by omega))
  have ⟨hmE1, hmT⟩ := pedersen_extract_two_challenges (F := F) hKey.order_dvd h12
    (show C.toG (C.rnifsOps.instCommE U1) + (FieldModel.toNat r1) • C.toG commT =
        C.toG (C.commitBlindedAffine ck W1.E W1.rE) + (FieldModel.toNat r1) • C.toG (C.commitBlindedAffine ck T rT) by
      rw [← (hfoldG r1).2.1, hce1, (hWfold r1).2.1, (hWfold r1).2.2.2]
      exact commitBlindedAffine_vecAddScaled_toG hKey W1.rE rT r1 (by omega) (by omega))
    (show C.toG (C.rnifsOps.instCommE U1) + (FieldModel.toNat r2) • C.toG commT =
        C.toG (C.commitBlindedAffine ck W1.E W1.rE) + (FieldModel.toNat r2) • C.toG (C.commitBlindedAffine ck T rT) by
      rw [← (hfoldG r2).2.1, hce2, (hWfold r2).2.1, (hWfold r2).2.2.2]
      exact commitBlindedAffine_vecAddScaled_toG hKey W1.rE rT r2 (by omega) (by omega))
  have hcW1 := C.toG_injective hpW1 (hKey.commitBlindedAffine_isOnCurve W1.W W1.rW (by omega)) hmW1
  have hcW2 := C.toG_injective hpW2 (hKey.commitBlindedAffine_isOnCurve W2.W W2.rW (by omega)) hmW2
  have hcE1 := C.toG_injective hpE1 (hKey.commitBlindedAffine_isOnCurve W1.E W1.rE (by omega)) hmE1
  have hcT := C.toG_injective hpT (hKey.commitBlindedAffine_isOnCurve T rT (by omega)) hmT
  exact ⟨⟨hck, haux, hcons, hW1, hE1, hSat1, hcW1, hcE1⟩,
         ⟨hWck, haux, hW2, hSat2, hcW2⟩,
         hTeq, hcT⟩

end Generic

end CommitmentModel

end Lurk.Nova
