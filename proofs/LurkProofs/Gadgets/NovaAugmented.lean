module

public import LurkProofs.Field
public import LurkProofs.Tactics
public import LurkProofs.Gadgets.Basic
public import LurkProofs.Gadgets.Bits
public import LurkProofs.Gadgets.Curve
public import LurkProofs.Gadgets.NonNative
public import LurkProofs.Gadgets.Poseidon
public import LurkProofs.Gadgets.Transcript
public import LurkProofs.Gadgets.NovaFold
public import Lurk.Nova.AugmentedGadgets

/-!
# Verification of Reusable Helper Gadgets for Nova Augmented Step Circuits

Proves `Spec` / `AssertSpec`, `Sound`, `Complete`, and `Implements` for every reusable helper
gadget in `Lurk/Nova/AugmentedGadgets.lean` (decisions D12, D16, D18, D31, D33, D52):

1. **Default running instance** (`defaultCycleRelaxedInstance`): curve-membership and limb-bound
   invariants (`onCurve_defaultCycleRelaxedInstance`, `limbsBounded_defaultCycleRelaxedInstance`,
   `limbsToNat_defaultCycleRelaxedInstance`).
2. **Conditional equality assertions** (`AssertSpec`, `prop := c = 0 ∨ a = b`):
   `condAssertEq`, `condAssertVecEq`, `condAssertLimbsEq`, `condAssertCurvePointEq`, and
   `condAssertCycleRelaxedEq`. Soundness forces `a = b` whenever `cond ≠ 0` (in particular
   `cond = 1`, via `eq_of_cond_one`); completeness holds whenever `cond = 0 ∨ a = b`.
3. **Unconditional structural equality assertions** (`AssertSpec`, `prop := a = b`):
   `assertVecEq`, `assertCurvePointEq`, and `assertCycleRelaxedEq`.
4. **Conditional selectors** (`Spec`, `pre := IsBool cond`, `post := out = if cond = 1 then a else b`):
   `selectVec`, `selectLimbs`, `selectCycleRelaxedWith` (D12-compositional over `selectPointSpec`
   and `selectLimbsSpec`), and `selectCycleRelaxed`.
5. **250-bit cross-field IVC state hash & limbs bridge**:
   - `ivcStateHashFullGadgetWith`: exact SAFE pattern-bound Poseidon transcript hash.
   - `ivcStateHashGadgetWith` / `ivcStateHashCompact`: exact truncated `hashBits`-bit output for
     BOTH `hNative` and `hLimbs`, plus `limbsBounded w hLimbs` and
     `limbsToNat w hLimbs = toNat hNative < 2 ^ hashBits` (unconditional `Sound` via D16 `guard`).
   - `assertNativeMatchesLimbsWith` / `assertNativeMatchesLimbs`: enforces
     `toNat x < 2 ^ hashBits ∧ limbsBounded w l ∧ limbsToNat w l = toNat x` (unconditional `Sound`
     via D16 `guard`).
-/

@[expose] public section

namespace Lurk

section NativeLaws

variable {F : Type} [FieldModel F]

/-- Convenience elimination for conditional equality assertions: when `c = 1`, `c = 0 ∨ a = b`
yields `a = b`. -/
theorem eq_of_cond_one {α : Type} {c : F} {a b : α} (h : c = 0 ∨ a = b) (hc : c = 1) :
    a = b :=
  h.resolve_left (hc ▸ one_ne_zero)

/-- Both commitments of `defaultCycleRelaxedInstance` are canonical infinity, hence on any curve
`y² = x³ + b`. -/
theorem onCurve_defaultCycleRelaxedInstance (b : F) (arity k : Nat) :
    onCurve b (defaultCycleRelaxedInstance (F := F) arity k).commW ∧
    onCurve b (defaultCycleRelaxedInstance (F := F) arity k).commE :=
  ⟨onCurve_inf b, onCurve_inf b⟩

/-- Every public-input limb vector of `defaultCycleRelaxedInstance` is `w`-bounded. -/
theorem limbsBounded_defaultCycleRelaxedInstance (w arity k : Nat) :
    ∀ j (hj : j < arity), limbsBounded w (defaultCycleRelaxedInstance (F := F) arity k).x[j] := by
  intro j hj i hi
  simp [defaultCycleRelaxedInstance, FieldModel.primeField_toNat, Nat.two_pow_pos w]

private theorem limbsToNatAux_replicate_zero (w k : Nat) :
    ∀ (m : Nat) (hm : m ≤ k),
      limbsToNatAux w (Vector.replicate k (0 : F)) m hm = 0
  | 0, _ => rfl
  | m + 1, hm => by
    simp [limbsToNatAux, FieldModel.primeField_toNat,
      limbsToNatAux_replicate_zero w k m (Nat.le_of_succ_le hm)]

/-- Every public-input limb vector of `defaultCycleRelaxedInstance` evaluates to `0`. -/
theorem limbsToNat_defaultCycleRelaxedInstance (w arity k : Nat) :
    ∀ j (hj : j < arity),
      limbsToNat w (defaultCycleRelaxedInstance (F := F) arity k).x[j] = 0 := by
  intro j hj
  simp only [defaultCycleRelaxedInstance, Vector.getElem_replicate, limbsToNat]
  exact limbsToNatAux_replicate_zero w k k (Nat.le_refl k)

/-- Native invariants of `ivcStateHashWith`: when `hashBits ≤ k * w`, `2 ^ hashBits ≤ modulus F`,
and `2 ^ w ≤ modulus F`, the output limbs are `w`-bounded and represent the exact same `< 2 ^ hashBits`
integer as `hNative`. -/
theorem ivcStateHashWith_props {stateArity ioArity k rate : Nat} (hr : 0 < rate)
    (perm : Vector F (rate + 1) → Vector F (rate + 1)) (w hashBits : Nat)
    (hkw : hashBits ≤ k * w)
    (hhb : 2 ^ hashBits ≤ FieldModel.modulus F)
    (hw : 2 ^ w ≤ FieldModel.modulus F)
    (inp : IVCStateHashInput stateArity ioArity k F) :
    let out := ivcStateHashWith hr perm w hashBits inp
    limbsBounded w out.hLimbs ∧
    limbsToNat w out.hLimbs = FieldModel.toNat out.hNative ∧
    FieldModel.toNat out.hNative < 2 ^ hashBits ∧
    FieldModel.toNat out.hNative =
      FieldModel.toNat (ivcStateHashFullWith hr perm inp) % 2 ^ hashBits := by
  intro out
  set hTrunc := FieldModel.toNat (ivcStateHashFullWith hr perm inp) % 2 ^ hashBits with hhTrunc
  have hlt_hb : hTrunc < 2 ^ hashBits := Nat.mod_lt _ (Nat.two_pow_pos hashBits)
  have hlt_mod : hTrunc < FieldModel.modulus F := Nat.lt_of_lt_of_le hlt_hb hhb
  have hpow_le : 2 ^ hashBits ≤ (2 ^ w) ^ k := by
    rw [← Nat.pow_mul, Nat.mul_comm w k]
    exact Nat.pow_le_pow_right (by omega) hkw
  have hlt_kw : hTrunc < (2 ^ w) ^ k := Nat.lt_of_lt_of_le hlt_hb hpow_le
  have hnat_native : FieldModel.toNat out.hNative = hTrunc := by
    change FieldModel.toNat ((hTrunc : Nat) : F) = hTrunc
    exact FieldModel.toNat_natCast_of_lt hlt_mod
  have hbd : limbsBounded w out.hLimbs := by
    change limbsBounded w (natToLimbs k w hTrunc)
    exact limbsBounded_natToLimbs hw hTrunc
  have hlimbs_nat : limbsToNat w out.hLimbs = hTrunc := by
    change limbsToNat w (natToLimbs k w hTrunc) = hTrunc
    exact limbsToNat_natToLimbs hw hlt_kw
  exact ⟨hbd, hlimbs_nat.trans hnat_native.symm, hnat_native ▸ hlt_hb, hnat_native⟩

end NativeLaws

/-! ## Conditional Equality Assertions -/

section CondAssertProofs

variable {F H : Type} [FieldModel F]

/-- `AssertSpec` for `condAssertEq`: enforces `cond = 0 ∨ a = b`.
In particular, whenever `cond = 1` (or `cond ≠ 0`), `a = b` holds; completeness holds whenever
`cond = 0 ∨ a = b`. -/
def condAssertEqSpec : AssertSpec F H (Triple Single Single Single) where
  prop cab := cab.1 = 0 ∨ cab.2.1 = cab.2.2

@[simp, lurk_circuit] theorem size_condAssertEq (cond a b : Lin F) (label : String := "") (n : Nat) :
    (condAssertEq (H := H) cond a b label).size n = 0 := by
  simp [condAssertEq]

theorem condAssertEq_sound (label : String := "") :
    (condAssertEqSpec (F := F) (H := H)).Sound
      (fun cab => condAssertEq (H := H) cab.1 cab.2.1 cab.2.2 label) := by
  intro n env cab _ hc
  circuit_simp [condAssertEq, condAssertEqSpec] at hc ⊢
  rcases mul_eq_zero.mp hc with h0 | hsub
  · exact Or.inl h0
  · exact Or.inr (sub_eq_zero.mp hsub)

theorem condAssertEq_complete (label : String := "") :
    (condAssertEqSpec (F := F) (H := H)).Complete
      (fun cab => condAssertEq (H := H) cab.1 cab.2.1 cab.2.2 label) := by
  intro n h env cab _ hprop _ _
  simp only [condAssertEqSpec, evalShape_both, evalShape_single] at hprop
  circuit_simp [condAssertEq]
  apply mul_eq_zero.mpr
  rcases hprop with h0 | heq
  · exact Or.inl h0
  · exact Or.inr (sub_eq_zero.mpr heq)

theorem condAssertEq_implements (label : String := "") :
    (condAssertEqSpec (F := F) (H := H)).Implements
      (fun cab => condAssertEq (H := H) cab.1 cab.2.1 cab.2.2 label) :=
  ⟨condAssertEq_sound label, condAssertEq_complete label⟩

/-- `AssertSpec` for `condAssertVecEq`: enforces `cond = 0 ∨ a = b` on length-`n` vectors. -/
def condAssertVecEqSpec {m : Nat} : AssertSpec F H (Triple Single (Vec m) (Vec m)) where
  prop cab := cab.1 = 0 ∨ cab.2.1 = cab.2.2

@[simp, lurk_circuit] theorem size_condAssertVecEq {m : Nat} (cond : Lin F) (a b : Vector (Lin F) m) (n : Nat) :
    (condAssertVecEq (H := H) cond a b).size n = 0 := by
  circuit_simp [condAssertVecEq]
  exact Circuit.size_forVec_of_zero fun _ _ _ => by simp [condAssertEq]

theorem condAssertVecEq_sound {m : Nat} :
    (condAssertVecEqSpec (F := F) (H := H) (m := m)).Sound
      (fun cab => condAssertVecEq (H := H) cab.1 cab.2.1 cab.2.2) := by
  intro n env cab _ hc
  circuit_simp [condAssertVecEq] at hc
  simp only [condAssertVecEqSpec, evalShape_both, evalShape_single, evalShape_vec]
  by_cases hc0 : cab.1.eval env = 0
  · exact Or.inl hc0
  · refine Or.inr ?_
    apply Vector.ext
    intro i hi
    obtain ⟨m', hm'⟩ := Circuit.constraintsHold_forVec_get env n
      (Vector.ofFn fun j : Fin m => (cab.2.1[j], cab.2.2[j])) _ hc i hi
    have hstep := condAssertEq_sound (F := F) (H := H) "conditional vector element equality"
      m' env (cab.1, (cab.2.1[i], cab.2.2[i])) trivial (by simpa using hm')
    simp only [condAssertEqSpec, evalShape_both, evalShape_single] at hstep
    simpa [Vector.getElem_map] using hstep.resolve_left hc0

theorem condAssertVecEq_complete {m : Nat} :
    (condAssertVecEqSpec (F := F) (H := H) (m := m)).Complete
      (fun cab => condAssertVecEq (H := H) cab.1 cab.2.1 cab.2.2) := by
  intro n h env cab _ hprop _ hh
  simp only [condAssertVecEqSpec, evalShape_both, evalShape_single, evalShape_vec] at hprop
  circuit_simp [condAssertVecEq] at hh ⊢
  refine Circuit.constraintsHold_forVec_of_honest h env n
    (Vector.ofFn fun j : Fin m => (cab.2.1[j], cab.2.2[j])) _ hh fun i hi m' hh' => ?_
  have hpi : cab.1.eval env = 0 ∨ cab.2.1[i].eval env = cab.2.2[i].eval env := by
    rcases hprop with h0 | heq
    · exact Or.inl h0
    · refine Or.inr ?_
      have hv := congrArg (fun v : Vector F m => v[i]) heq
      simpa [Vector.getElem_map] using hv
  simpa using condAssertEq_complete (F := F) (H := H) "conditional vector element equality"
    m' h env (cab.1, (cab.2.1[i], cab.2.2[i])) trivial hpi trivial (by simpa using hh')

theorem condAssertVecEq_implements {m : Nat} :
    (condAssertVecEqSpec (F := F) (H := H) (m := m)).Implements
      (fun cab => condAssertVecEq (H := H) cab.1 cab.2.1 cab.2.2) :=
  ⟨condAssertVecEq_sound, condAssertVecEq_complete⟩

/-- `AssertSpec` for `condAssertLimbsEq`: enforces `cond = 0 ∨ a = b` on `Limbs k`. -/
def condAssertLimbsEqSpec {k : Nat} : AssertSpec F H (Triple Single (Limbs k) (Limbs k)) where
  prop cab := cab.1 = 0 ∨ cab.2.1 = cab.2.2

@[simp, lurk_circuit] theorem size_condAssertLimbsEq {k : Nat} (cond : Lin F) (a b : Limbs k (Lin F)) (n : Nat) :
    (condAssertLimbsEq (H := H) cond a b).size n = 0 := by
  simp [condAssertLimbsEq]

theorem condAssertLimbsEq_sound {k : Nat} :
    (condAssertLimbsEqSpec (F := F) (H := H) (k := k)).Sound
      (fun cab => condAssertLimbsEq (H := H) cab.1 cab.2.1 cab.2.2) := by
  intro n env cab _ hc
  circuit_simp [condAssertLimbsEq] at hc
  have hv := condAssertVecEq_sound (F := F) (H := H) n env (cab.1, (cab.2.1.limbs, cab.2.2.limbs))
    trivial hc
  simp only [condAssertVecEqSpec, evalShape_both, evalShape_single, evalShape_vec] at hv
  simp only [condAssertLimbsEqSpec, evalShape_both, evalShape_single, evalShape_limbs]
  rcases hv with h0 | heq
  · exact Or.inl h0
  · exact Or.inr (congrArg Limbs.mk heq)

theorem condAssertLimbsEq_complete {k : Nat} :
    (condAssertLimbsEqSpec (F := F) (H := H) (k := k)).Complete
      (fun cab => condAssertLimbsEq (H := H) cab.1 cab.2.1 cab.2.2) := by
  intro n h env cab _ hprop _ hh
  simp only [condAssertLimbsEqSpec, evalShape_both, evalShape_single, evalShape_limbs] at hprop
  circuit_simp [condAssertLimbsEq] at hh ⊢
  have hvp : cab.1.eval env = 0 ∨ cab.2.1.limbs.map (Lin.eval env) = cab.2.2.limbs.map (Lin.eval env) := by
    rcases hprop with h0 | heq
    · exact Or.inl h0
    · exact Or.inr (congrArg Limbs.limbs heq)
  exact condAssertVecEq_complete (F := F) (H := H) n h env (cab.1, (cab.2.1.limbs, cab.2.2.limbs))
    trivial hvp trivial hh

theorem condAssertLimbsEq_implements {k : Nat} :
    (condAssertLimbsEqSpec (F := F) (H := H) (k := k)).Implements
      (fun cab => condAssertLimbsEq (H := H) cab.1 cab.2.1 cab.2.2) :=
  ⟨condAssertLimbsEq_sound, condAssertLimbsEq_complete⟩

/-- `AssertSpec` for `condAssertCurvePointEq`: enforces `cond = 0 ∨ p = q` on `CurvePoint`. -/
def condAssertCurvePointEqSpec : AssertSpec F H (Triple Single CurvePoint CurvePoint) where
  prop cpq := cpq.1 = 0 ∨ cpq.2.1 = cpq.2.2

@[simp, lurk_circuit] theorem size_condAssertCurvePointEq (cond : Lin F) (p q : CurvePoint (Lin F)) (n : Nat) :
    (condAssertCurvePointEq (H := H) cond p q).size n = 0 := by
  simp [condAssertCurvePointEq, condAssertEq]

theorem condAssertCurvePointEq_sound :
    (condAssertCurvePointEqSpec (F := F) (H := H)).Sound
      (fun cpq => condAssertCurvePointEq (H := H) cpq.1 cpq.2.1 cpq.2.2) := by
  intro n env cpq _ hc
  circuit_simp [condAssertCurvePointEq] at hc
  obtain ⟨hcx, hcy, hcinf⟩ := hc
  have hx := condAssertEq_sound (F := F) (H := H) _ _ env (cpq.1, (cpq.2.1.x, cpq.2.2.x)) trivial hcx
  have hy := condAssertEq_sound (F := F) (H := H) _ _ env (cpq.1, (cpq.2.1.y, cpq.2.2.y)) trivial hcy
  have hinf := condAssertEq_sound (F := F) (H := H) _ _ env (cpq.1, (cpq.2.1.isInf, cpq.2.2.isInf))
    trivial hcinf
  simp only [condAssertEqSpec, evalShape_both, evalShape_single] at hx hy hinf
  simp only [condAssertCurvePointEqSpec, evalShape_both, evalShape_single, evalShape_curvePoint]
  by_cases hc0 : cpq.1.eval env = 0
  · exact Or.inl hc0
  · exact Or.inr (CurvePoint.ext (hx.resolve_left hc0) (hy.resolve_left hc0) (hinf.resolve_left hc0))

theorem condAssertCurvePointEq_complete :
    (condAssertCurvePointEqSpec (F := F) (H := H)).Complete
      (fun cpq => condAssertCurvePointEq (H := H) cpq.1 cpq.2.1 cpq.2.2) := by
  intro n h env cpq _ hprop _ hh
  simp only [condAssertCurvePointEqSpec, evalShape_both, evalShape_single,
    evalShape_curvePoint] at hprop
  circuit_simp [condAssertCurvePointEq, Circuit.allocCount_ops] at hh ⊢
  obtain ⟨hhx, hhy, hhinf⟩ := hh
  have hx : cpq.1.eval env = 0 ∨ cpq.2.1.x.eval env = cpq.2.2.x.eval env :=
    hprop.imp id (congrArg CurvePoint.x)
  have hy : cpq.1.eval env = 0 ∨ cpq.2.1.y.eval env = cpq.2.2.y.eval env :=
    hprop.imp id (congrArg CurvePoint.y)
  have hinf : cpq.1.eval env = 0 ∨ cpq.2.1.isInf.eval env = cpq.2.2.isInf.eval env :=
    hprop.imp id (congrArg CurvePoint.isInf)
  exact ⟨condAssertEq_complete (F := F) (H := H) _ _ h env (cpq.1, (cpq.2.1.x, cpq.2.2.x))
      trivial hx trivial hhx,
    condAssertEq_complete (F := F) (H := H) _ _ h env (cpq.1, (cpq.2.1.y, cpq.2.2.y))
      trivial hy trivial hhy,
    condAssertEq_complete (F := F) (H := H) _ _ h env (cpq.1, (cpq.2.1.isInf, cpq.2.2.isInf))
      trivial hinf trivial hhinf⟩

theorem condAssertCurvePointEq_implements :
    (condAssertCurvePointEqSpec (F := F) (H := H)).Implements
      (fun cpq => condAssertCurvePointEq (H := H) cpq.1 cpq.2.1 cpq.2.2) :=
  ⟨condAssertCurvePointEq_sound, condAssertCurvePointEq_complete⟩

/-- `AssertSpec` for `condAssertCycleRelaxedEq`: enforces `cond = 0 ∨ u1 = u2` on
`CycleRelaxedR1CSInstance arity k`. -/
def condAssertCycleRelaxedEqSpec {arity k : Nat} :
    AssertSpec F H
      (Triple Single (CycleRelaxedR1CSInstance arity k) (CycleRelaxedR1CSInstance arity k)) where
  prop cuu := cuu.1 = 0 ∨ cuu.2.1 = cuu.2.2

@[simp, lurk_circuit] theorem size_condAssertCycleRelaxedEq {arity k : Nat} (cond : Lin F)
    (u1 u2 : CycleRelaxedR1CSInstance arity k (Lin F)) (n : Nat) :
    (condAssertCycleRelaxedEq (H := H) cond u1 u2).size n = 0 := by
  circuit_simp [condAssertCycleRelaxedEq]
  exact Circuit.size_forVec_of_zero fun _ _ _ => by simp

theorem condAssertCycleRelaxedEq_sound {arity k : Nat} :
    (condAssertCycleRelaxedEqSpec (F := F) (H := H) (arity := arity) (k := k)).Sound
      (fun cuu => condAssertCycleRelaxedEq (H := H) cuu.1 cuu.2.1 cuu.2.2) := by
  intro n env cuu _ hc
  circuit_simp [condAssertCycleRelaxedEq] at hc
  obtain ⟨hcW, hcE, hcu, hcx⟩ := hc
  have hW := condAssertCurvePointEq_sound (F := F) (H := H) _ env
    (cuu.1, (cuu.2.1.commW, cuu.2.2.commW)) trivial hcW
  have hE := condAssertCurvePointEq_sound (F := F) (H := H) _ env
    (cuu.1, (cuu.2.1.commE, cuu.2.2.commE)) trivial hcE
  have hu := condAssertEq_sound (F := F) (H := H) _ _ env (cuu.1, (cuu.2.1.u, cuu.2.2.u)) trivial hcu
  simp only [condAssertCurvePointEqSpec, condAssertEqSpec, evalShape_both, evalShape_single] at hW hE hu
  simp only [condAssertCycleRelaxedEqSpec, evalShape_both, evalShape_single,
    evalShape_cycleRelaxedR1CS]
  by_cases hc0 : cuu.1.eval env = 0
  · exact Or.inl hc0
  · refine Or.inr (CycleRelaxedR1CSInstance.ext (hW.resolve_left hc0) (hE.resolve_left hc0)
      (hu.resolve_left hc0) ?_)
    apply Vector.ext
    intro j hj
    obtain ⟨m', hm'⟩ := Circuit.constraintsHold_forVec_get env _
      (Vector.ofFn fun i : Fin arity => (cuu.2.1.x[i], cuu.2.2.x[i])) _ hcx j hj
    have hxj := condAssertLimbsEq_sound (F := F) (H := H) m' env
      (cuu.1, (cuu.2.1.x[j], cuu.2.2.x[j])) trivial (by simpa using hm')
    simp only [condAssertLimbsEqSpec, evalShape_both, evalShape_single] at hxj
    simpa [Vector.getElem_map] using hxj.resolve_left hc0

theorem condAssertCycleRelaxedEq_complete {arity k : Nat} :
    (condAssertCycleRelaxedEqSpec (F := F) (H := H) (arity := arity) (k := k)).Complete
      (fun cuu => condAssertCycleRelaxedEq (H := H) cuu.1 cuu.2.1 cuu.2.2) := by
  intro n h env cuu _ hprop _ hh
  simp only [condAssertCycleRelaxedEqSpec, evalShape_both, evalShape_single,
    evalShape_cycleRelaxedR1CS] at hprop
  dsimp only [condAssertCycleRelaxedEq] at hh ⊢
  simp only [honest_scope, constraintsHold_scope, Circuit.honest_bind_eq,
    Circuit.constraintsHold_bind_eq, size_condAssertCurvePointEq, size_condAssertEq,
    Nat.add_zero] at hh ⊢
  obtain ⟨hhW, hhE, hhu, hhx⟩ := hh
  have hW : cuu.1.eval env = 0 ∨
      evalShape (In := CurvePoint) env cuu.2.1.commW =
        evalShape (In := CurvePoint) env cuu.2.2.commW :=
    hprop.imp id (congrArg CycleRelaxedR1CSInstance.commW)
  have hE : cuu.1.eval env = 0 ∨
      evalShape (In := CurvePoint) env cuu.2.1.commE =
        evalShape (In := CurvePoint) env cuu.2.2.commE :=
    hprop.imp id (congrArg CycleRelaxedR1CSInstance.commE)
  have hu : cuu.1.eval env = 0 ∨ cuu.2.1.u.eval env = cuu.2.2.u.eval env :=
    hprop.imp id (congrArg CycleRelaxedR1CSInstance.u)
  refine ⟨condAssertCurvePointEq_complete (F := F) (H := H) _ h env
      (cuu.1, (cuu.2.1.commW, cuu.2.2.commW)) trivial hW trivial hhW,
    condAssertCurvePointEq_complete (F := F) (H := H) _ h env
      (cuu.1, (cuu.2.1.commE, cuu.2.2.commE)) trivial hE trivial hhE,
    condAssertEq_complete (F := F) (H := H) _ _ h env (cuu.1, (cuu.2.1.u, cuu.2.2.u))
      trivial hu trivial hhu, ?_⟩
  refine Circuit.constraintsHold_forVec_of_honest h env _
    (Vector.ofFn fun i : Fin arity => (cuu.2.1.x[i], cuu.2.2.x[i])) _ hhx fun j hj m' hh' => ?_
  have hxj : cuu.1.eval env = 0 ∨
      evalShape (In := Limbs k) env cuu.2.1.x[j] =
        evalShape (In := Limbs k) env cuu.2.2.x[j] := by
    rcases hprop with h0 | heq
    · exact Or.inl h0
    · refine Or.inr ?_
      have hv := congrArg (fun u : CycleRelaxedR1CSInstance arity k F => u.x[j]) heq
      simpa [Vector.getElem_map] using hv
  simpa using condAssertLimbsEq_complete (F := F) (H := H) m' h env
    (cuu.1, (cuu.2.1.x[j], cuu.2.2.x[j])) trivial hxj trivial (by simpa using hh')

theorem condAssertCycleRelaxedEq_implements {arity k : Nat} :
    (condAssertCycleRelaxedEqSpec (F := F) (H := H) (arity := arity) (k := k)).Implements
      (fun cuu => condAssertCycleRelaxedEq (H := H) cuu.1 cuu.2.1 cuu.2.2) :=
  ⟨condAssertCycleRelaxedEq_sound, condAssertCycleRelaxedEq_complete⟩

end CondAssertProofs

/-! ## Unconditional Structural Equality Assertions -/

section UncondAssertProofs

variable {F H : Type} [FieldModel F]

/-- `AssertSpec` for `assertVecEq`: enforces element-wise equality `a = b` on length-`m` vectors. -/
def assertVecEqSpec {m : Nat} : AssertSpec F H (Both (Vec m) (Vec m)) where
  prop ab := ab.1 = ab.2

@[simp, lurk_circuit] theorem size_assertVecEq {m : Nat} (a b : Vector (Lin F) m) (n : Nat) :
    (assertVecEq (H := H) a b).size n = 0 := by
  circuit_simp [assertVecEq]
  exact Circuit.size_forVec_of_zero fun _ _ _ => by simp [assertEq]

theorem assertVecEq_sound {m : Nat} :
    (assertVecEqSpec (F := F) (H := H) (m := m)).Sound
      (fun ab => assertVecEq (H := H) ab.1 ab.2) := by
  intro n env ab _ hc
  circuit_simp [assertVecEq] at hc
  simp only [assertVecEqSpec, evalShape_both, evalShape_vec]
  apply Vector.ext
  intro i hi
  obtain ⟨_, hm⟩ := Circuit.constraintsHold_forVec_get env n
    (Vector.ofFn fun j : Fin m => (ab.1[j], ab.2[j])) _ hc i hi
  circuit_simp [assertEq, eq_constraint_iff] at hm
  simpa [Vector.getElem_map] using hm

theorem assertVecEq_complete {m : Nat} :
    (assertVecEqSpec (F := F) (H := H) (m := m)).Complete
      (fun ab => assertVecEq (H := H) ab.1 ab.2) := by
  intro n h env ab _ hprop _ hh
  simp only [assertVecEqSpec, evalShape_both, evalShape_vec] at hprop
  circuit_simp [assertVecEq] at hh ⊢
  refine Circuit.constraintsHold_forVec_of_honest h env n
    (Vector.ofFn fun j : Fin m => (ab.1[j], ab.2[j])) _ hh fun i hi _ _ => ?_
  have hv := congrArg (fun v : Vector F m => v[i]) hprop
  simp only [Vector.getElem_map] at hv
  circuit_simp [assertEq, eq_constraint_iff]
  exact hv

theorem assertVecEq_implements {m : Nat} :
    (assertVecEqSpec (F := F) (H := H) (m := m)).Implements
      (fun ab => assertVecEq (H := H) ab.1 ab.2) :=
  ⟨assertVecEq_sound, assertVecEq_complete⟩

/-- `AssertSpec` for `assertCurvePointEq`: enforces coordinate-wise equality `p = q`. -/
def assertCurvePointEqSpec : AssertSpec F H (Both CurvePoint CurvePoint) where
  prop pq := pq.1 = pq.2

@[simp, lurk_circuit] theorem size_assertCurvePointEq (p q : CurvePoint (Lin F)) (n : Nat) :
    (assertCurvePointEq (H := H) p q).size n = 0 := by
  simp [assertCurvePointEq, assertEq]

theorem assertCurvePointEq_sound :
    (assertCurvePointEqSpec (F := F) (H := H)).Sound
      (fun pq => assertCurvePointEq (H := H) pq.1 pq.2) := by
  intro n env pq _ hc
  circuit_simp [assertCurvePointEq, assertEq, eq_constraint_iff] at hc
  simp only [assertCurvePointEqSpec, evalShape_both, evalShape_curvePoint]
  exact CurvePoint.ext hc.1 hc.2.1 hc.2.2

theorem assertCurvePointEq_complete :
    (assertCurvePointEqSpec (F := F) (H := H)).Complete
      (fun pq => assertCurvePointEq (H := H) pq.1 pq.2) := by
  intro n h env pq _ hprop _ _
  simp only [assertCurvePointEqSpec, evalShape_both, evalShape_curvePoint] at hprop
  circuit_simp [assertCurvePointEq, assertEq, eq_constraint_iff]
  exact ⟨congrArg CurvePoint.x hprop, congrArg CurvePoint.y hprop, congrArg CurvePoint.isInf hprop⟩

theorem assertCurvePointEq_implements :
    (assertCurvePointEqSpec (F := F) (H := H)).Implements
      (fun pq => assertCurvePointEq (H := H) pq.1 pq.2) :=
  ⟨assertCurvePointEq_sound, assertCurvePointEq_complete⟩

/-- `AssertSpec` for `assertCycleRelaxedEq`: enforces structural equality `u1 = u2` on
`CycleRelaxedR1CSInstance arity k`. -/
def assertCycleRelaxedEqSpec {arity k : Nat} :
    AssertSpec F H
      (Both (CycleRelaxedR1CSInstance arity k) (CycleRelaxedR1CSInstance arity k)) where
  prop uu := uu.1 = uu.2

@[simp, lurk_circuit] theorem size_assertCycleRelaxedEq {arity k : Nat}
    (u1 u2 : CycleRelaxedR1CSInstance arity k (Lin F)) (n : Nat) :
    (assertCycleRelaxedEq (H := H) u1 u2).size n = 0 := by
  circuit_simp [assertCycleRelaxedEq, assertEq]
  exact Circuit.size_forVec_of_zero fun _ _ _ => by
    circuit_simp [assertLimbsEq]
    exact Circuit.size_forVec_of_zero fun _ _ _ => by simp [assertEq]

theorem assertCycleRelaxedEq_sound {arity k : Nat} :
    (assertCycleRelaxedEqSpec (F := F) (H := H) (arity := arity) (k := k)).Sound
      (fun uu => assertCycleRelaxedEq (H := H) uu.1 uu.2) := by
  intro n env uu _ hc
  circuit_simp [assertCycleRelaxedEq] at hc
  obtain ⟨hcW, hcE, hcu, hcx⟩ := hc
  have hW := assertCurvePointEq_sound (F := F) (H := H) _ env (uu.1.commW, uu.2.commW) trivial hcW
  have hE := assertCurvePointEq_sound (F := F) (H := H) _ env (uu.1.commE, uu.2.commE) trivial hcE
  have hu := assertEq_sound (F := F) (H := H) _ _ env (uu.1.u, uu.2.u) trivial hcu
  simp only [assertCurvePointEqSpec, assertEqSpec, evalShape_both, evalShape_single] at hW hE hu
  simp only [assertCycleRelaxedEqSpec, evalShape_both, evalShape_cycleRelaxedR1CS]
  refine CycleRelaxedR1CSInstance.ext hW hE hu ?_
  apply Vector.ext
  intro j hj
  obtain ⟨m', hm'⟩ := Circuit.constraintsHold_forVec_get env _
    (Vector.ofFn fun i : Fin arity => (uu.1.x[i], uu.2.x[i])) _ hcx j hj
  have hxj := assertLimbsEq_sound (F := F) (H := H) m' env (uu.1.x[j], uu.2.x[j]) trivial
    (by simpa using hm')
  simp only [assertLimbsEqSpec, evalShape_both] at hxj
  simpa [Vector.getElem_map] using hxj

theorem assertCycleRelaxedEq_complete {arity k : Nat} :
    (assertCycleRelaxedEqSpec (F := F) (H := H) (arity := arity) (k := k)).Complete
      (fun uu => assertCycleRelaxedEq (H := H) uu.1 uu.2) := by
  intro n h env uu _ hprop _ hh
  simp only [assertCycleRelaxedEqSpec, evalShape_both, evalShape_cycleRelaxedR1CS] at hprop
  dsimp only [assertCycleRelaxedEq] at hh ⊢
  simp only [honest_scope, constraintsHold_scope, Circuit.honest_bind_eq,
    Circuit.constraintsHold_bind_eq, size_assertCurvePointEq, assertEq, size_enforce,
    Nat.add_zero] at hh ⊢
  obtain ⟨hhW, hhE, hhu, hhx⟩ := hh
  refine ⟨assertCurvePointEq_complete (F := F) (H := H) _ h env (uu.1.commW, uu.2.commW)
      trivial (congrArg CycleRelaxedR1CSInstance.commW hprop) trivial hhW,
    assertCurvePointEq_complete (F := F) (H := H) _ h env (uu.1.commE, uu.2.commE)
      trivial (congrArg CycleRelaxedR1CSInstance.commE hprop) trivial hhE,
    assertEq_complete (F := F) (H := H) _ _ h env (uu.1.u, uu.2.u)
      trivial (congrArg CycleRelaxedR1CSInstance.u hprop) trivial hhu, ?_⟩
  refine Circuit.constraintsHold_forVec_of_honest h env _
    (Vector.ofFn fun i : Fin arity => (uu.1.x[i], uu.2.x[i])) _ hhx fun j hj m' hh' => ?_
  have hxj : evalShape (In := Limbs k) env uu.1.x[j] =
      evalShape (In := Limbs k) env uu.2.x[j] := by
    have hv := congrArg (fun u : CycleRelaxedR1CSInstance arity k F => u.x[j]) hprop
    simpa [Vector.getElem_map] using hv
  simpa using assertLimbsEq_complete (F := F) (H := H) m' h env (uu.1.x[j], uu.2.x[j])
    trivial hxj trivial (by simpa using hh')

theorem assertCycleRelaxedEq_implements {arity k : Nat} :
    (assertCycleRelaxedEqSpec (F := F) (H := H) (arity := arity) (k := k)).Implements
      (fun uu => assertCycleRelaxedEq (H := H) uu.1 uu.2) :=
  ⟨assertCycleRelaxedEq_sound, assertCycleRelaxedEq_complete⟩

end UncondAssertProofs

/-! ## Conditional Selectors -/

section SelectorProofs

variable {F H : Type} [FieldModel F]

/-- Specification of `selectVec`: under `IsBool cond`, selects vector `a` for `cond = 1` and `b`
for `cond = 0`. -/
def selectVecSpec {m : Nat} : Spec F H (Triple Single (Vec m) (Vec m)) (Vec m) where
  pre cab := IsBool cab.1
  post cab out := out = if cab.1 = 1 then cab.2.1 else cab.2.2

theorem selectVec_sound {m : Nat} :
    (selectVecSpec (F := F) (H := H) (m := m)).Sound
      (fun cab => selectVec (H := H) cab.1 cab.2.1 cab.2.2) := by
  intro n env cab hpre hc
  simp only [selectVecSpec, evalShape_both, evalShape_single, evalShape_vec] at hpre ⊢
  simp only [selectVec, constraintsHold_scope, output_scope] at hc ⊢
  set xs : Vector (Lin F × Lin F) m := Vector.ofFn fun i : Fin m => (cab.2.1[i], cab.2.2[i]) with hxs
  have hget := Circuit.output_mapVec_get env n xs (fun pq => select (H := H) cab.1 pq.1 pq.2)
    (fun pq out => out.eval env = if cab.1.eval env = 1 then pq.1.eval env else pq.2.eval env)
    hc (fun i hi m' hc' => by
      have hs := select_sound (F := F) (H := H) m' env (cab.1, (xs[i].1, xs[i].2)) hpre hc'
      simpa [selectSpec, evalShape, Shape.map] using hs)
  apply Vector.ext
  intro i hi
  have hi' := hget i hi
  simp only [hxs, Vector.getElem_ofFn, Vector.getElem_map] at hi' ⊢
  rw [hi']
  split_ifs <;> simp

theorem selectVec_complete {m : Nat} :
    (selectVecSpec (F := F) (H := H) (m := m)).Complete
      (fun cab => selectVec (H := H) cab.1 cab.2.1 cab.2.2) := by
  intro n h env cab hpre _ hh
  simp only [selectVecSpec, evalShape_both, evalShape_single] at hpre
  simp only [selectVec, honest_scope, constraintsHold_scope] at hh ⊢
  refine Circuit.constraintsHold_mapVec_of_honest h env n
    (Vector.ofFn fun i : Fin m => (cab.2.1[i], cab.2.2[i]))
    (fun pq => select (H := H) cab.1 pq.1 pq.2) hh fun i hi m' hh' => ?_
  simpa using select_complete (F := F) (H := H) m' h env (cab.1, (cab.2.1[i], cab.2.2[i]))
    hpre trivial (by simpa using hh')

theorem selectVec_implements {m : Nat} :
    (selectVecSpec (F := F) (H := H) (m := m)).Implements
      (fun cab => selectVec (H := H) cab.1 cab.2.1 cab.2.2) :=
  ⟨selectVec_sound, selectVec_complete⟩

/-- Specification of `selectLimbs`: under `IsBool cond`, selects `a` for `cond = 1` and `b` for
`cond = 0`. -/
def selectLimbsSpec {k : Nat} : Spec F H (Triple Single (Limbs k) (Limbs k)) (Limbs k) where
  pre cab := IsBool cab.1
  post cab out := out = if cab.1 = 1 then cab.2.1 else cab.2.2

theorem selectLimbs_sound {k : Nat} :
    (selectLimbsSpec (F := F) (H := H) (k := k)).Sound
      (fun cab => selectLimbs (H := H) cab.1 cab.2.1 cab.2.2) := by
  intro n env cab hpre hc
  simp only [selectLimbsSpec, evalShape_both, evalShape_single, evalShape_limbs] at hpre ⊢
  circuit_simp [selectLimbs] at hc ⊢
  have hv := selectVec_sound (F := F) (H := H) n env (cab.1, (cab.2.1.limbs, cab.2.2.limbs)) hpre hc
  simp only [selectVecSpec, evalShape_both, evalShape_single, evalShape_vec] at hv
  split_ifs with h1
  · simp only [h1, ↓reduceIte] at hv
    exact congrArg Limbs.mk hv
  · simp only [h1, ↓reduceIte] at hv
    exact congrArg Limbs.mk hv

theorem selectLimbs_complete {k : Nat} :
    (selectLimbsSpec (F := F) (H := H) (k := k)).Complete
      (fun cab => selectLimbs (H := H) cab.1 cab.2.1 cab.2.2) := by
  intro n h env cab hpre _ hh
  simp only [selectLimbsSpec, evalShape_both, evalShape_single] at hpre
  circuit_simp [selectLimbs] at hh ⊢
  exact selectVec_complete (F := F) (H := H) n h env (cab.1, (cab.2.1.limbs, cab.2.2.limbs))
    hpre trivial hh

theorem selectLimbs_implements {k : Nat} :
    (selectLimbsSpec (F := F) (H := H) (k := k)).Implements
      (fun cab => selectLimbs (H := H) cab.1 cab.2.1 cab.2.2) :=
  ⟨selectLimbs_sound, selectLimbs_complete⟩

/-- Specification of `selectCycleRelaxedWith` / `selectCycleRelaxed`: under `IsBool cond`, selects
`a` for `cond = 1` and `b` for `cond = 0`. -/
def selectCycleRelaxedSpec {arity k : Nat} :
    Spec F H
      (Triple Single (CycleRelaxedR1CSInstance arity k) (CycleRelaxedR1CSInstance arity k))
      (CycleRelaxedR1CSInstance arity k) where
  pre cab := IsBool cab.1
  post cab out := out = if cab.1 = 1 then cab.2.1 else cab.2.2

theorem selectCycleRelaxedWith_sound {arity k : Nat}
    {selectPt' : Both Single (Both CurvePoint CurvePoint) (Lin F) →
      Circuit F H (CurvePoint (Lin F))}
    {selectLimbs' : Both Single (Both (Limbs k) (Limbs k)) (Lin F) →
      Circuit F H (Limbs k (Lin F))}
    (hpt : Sound selectPt' selectPointSpec)
    (hlimbs : Sound selectLimbs' selectLimbsSpec) :
    (selectCycleRelaxedSpec (F := F) (H := H) (arity := arity) (k := k)).Sound
      (fun cab => selectCycleRelaxedWith selectPt' selectLimbs' cab.1 cab.2.1 cab.2.2) := by
  intro n env cab hpre hc
  simp only [selectCycleRelaxedSpec, evalShape_both, evalShape_single,
    evalShape_cycleRelaxedR1CS] at hpre ⊢
  dsimp only [selectCycleRelaxedWith] at hc ⊢
  simp only [constraintsHold_scope, output_scope] at hc ⊢
  let P : CycleRelaxedR1CSInstance arity k (Lin F) → Prop := fun o =>
    evalShape (In := CycleRelaxedR1CSInstance arity k) env o =
      if cab.1.eval env = 1 then
        evalShape (In := CycleRelaxedR1CSInstance arity k) env cab.2.1
      else evalShape (In := CycleRelaxedR1CSInstance arity k) env cab.2.2
  refine bind_sound_step (P := P) (x := (cab.1, (cab.2.1.commW, cab.2.2.commW))) hpt hc hpre
    fun commW _ hW hc => ?_
  refine bind_sound_step (P := P) (x := (cab.1, (cab.2.1.commE, cab.2.2.commE))) hpt hc hpre
    fun commE _ hE hc => ?_
  refine bind_sound_step (P := P) (x := (cab.1, (cab.2.1.u, cab.2.2.u)))
    (select_sound (F := F) (H := H)) hc hpre fun u n3 hu hc => ?_
  simp only [selectPointSpec, selectSpec, evalShape_both, evalShape_single] at hW hE hu
  simp only [Circuit.constraintsHold_bind_eq, Circuit.output_bind_eq, Circuit.output_pure,
    Circuit.ops_pure, constraintsHold_nil, and_true] at hc ⊢
  set xs : Vector (Limbs k (Lin F) × Limbs k (Lin F)) arity :=
    Vector.ofFn fun j : Fin arity => (cab.2.1.x[j], cab.2.2.x[j]) with hxs
  have hget := Circuit.output_mapVec_get env n3 xs (fun pq => selectLimbs' (cab.1, pq))
    (fun pq out => evalShape (In := Limbs k) env out =
      if cab.1.eval env = 1 then evalShape (In := Limbs k) env pq.1
      else evalShape (In := Limbs k) env pq.2)
    hc (fun j hj m' hc' => by
      have hs := hlimbs m' env (cab.1, xs[j]) hpre hc'
      simpa [selectLimbsSpec, evalShape_both, evalShape_single] using hs)
  simp only [P, evalShape_cycleRelaxedR1CS]
  split_ifs with h1
  · simp only [h1, ↓reduceIte] at hW hE hu
    refine CycleRelaxedR1CSInstance.ext hW hE hu ?_
    apply Vector.ext
    intro j hj
    have hj' := hget j hj
    simp only [hxs, Vector.getElem_ofFn, Vector.getElem_map, h1, ↓reduceIte] at hj' ⊢
    exact hj'
  · simp only [h1, ↓reduceIte] at hW hE hu
    refine CycleRelaxedR1CSInstance.ext hW hE hu ?_
    apply Vector.ext
    intro j hj
    have hj' := hget j hj
    simp only [hxs, Vector.getElem_ofFn, Vector.getElem_map, h1, ↓reduceIte] at hj' ⊢
    exact hj'

theorem selectCycleRelaxedWith_complete {arity k : Nat}
    {selectPt' : Both Single (Both CurvePoint CurvePoint) (Lin F) →
      Circuit F H (CurvePoint (Lin F))}
    {selectLimbs' : Both Single (Both (Limbs k) (Limbs k)) (Lin F) →
      Circuit F H (Limbs k (Lin F))}
    (hpt : Implements selectPt' selectPointSpec)
    (hlimbs : Complete selectLimbs' selectLimbsSpec) :
    (selectCycleRelaxedSpec (F := F) (H := H) (arity := arity) (k := k)).Complete
      (fun cab => selectCycleRelaxedWith selectPt' selectLimbs' cab.1 cab.2.1 cab.2.2) := by
  intro n h env cab hpre _ hh
  simp only [selectCycleRelaxedSpec, evalShape_both, evalShape_single] at hpre
  dsimp only [selectCycleRelaxedWith] at hh ⊢
  simp only [honest_scope, constraintsHold_scope] at hh ⊢
  refine bind_complete_step (x := (cab.1, (cab.2.1.commW, cab.2.2.commW))) hpt hh hpre trivial
    fun commW _ _ hh => ?_
  refine bind_complete_step (x := (cab.1, (cab.2.1.commE, cab.2.2.commE))) hpt hh hpre trivial
    fun commE _ _ hh => ?_
  refine bind_complete_step (x := (cab.1, (cab.2.1.u, cab.2.2.u)))
    (select_implements (F := F) (H := H)) hh hpre trivial fun u n3 _ hh => ?_
  simp only [Circuit.honest_bind_eq, Circuit.constraintsHold_bind_eq, Circuit.ops_pure,
    honest_nil, constraintsHold_nil, and_true] at hh ⊢
  refine Circuit.constraintsHold_mapVec_of_honest h env n3
    (Vector.ofFn fun j : Fin arity => (cab.2.1.x[j], cab.2.2.x[j]))
    (fun pq => selectLimbs' (cab.1, pq)) hh fun j hj m' hh' => ?_
  simpa using hlimbs m' h env (cab.1, (cab.2.1.x[j], cab.2.2.x[j])) hpre trivial (by simpa using hh')

theorem selectCycleRelaxedWith_implements {arity k : Nat}
    {selectPt' : Both Single (Both CurvePoint CurvePoint) (Lin F) →
      Circuit F H (CurvePoint (Lin F))}
    {selectLimbs' : Both Single (Both (Limbs k) (Limbs k)) (Lin F) →
      Circuit F H (Limbs k (Lin F))}
    (hpt : Implements selectPt' selectPointSpec)
    (hlimbs : Implements selectLimbs' selectLimbsSpec) :
    (selectCycleRelaxedSpec (F := F) (H := H) (arity := arity) (k := k)).Implements
      (fun cab => selectCycleRelaxedWith selectPt' selectLimbs' cab.1 cab.2.1 cab.2.2) :=
  ⟨selectCycleRelaxedWith_sound hpt.sound hlimbs.sound,
   selectCycleRelaxedWith_complete hpt hlimbs.complete⟩

theorem selectCycleRelaxed_implements {arity k : Nat} :
    (selectCycleRelaxedSpec (F := F) (H := H) (arity := arity) (k := k)).Implements
      (fun cab => selectCycleRelaxed (H := H) cab.1 cab.2.1 cab.2.2) :=
  selectCycleRelaxedWith_implements selectPointIn_implements selectLimbs_implements

end SelectorProofs

/-! ## 250-bit Cross-Field IVC State Hash and Limbs Bridge -/

section IVCHashProofs

variable {F H : Type} [FieldModel F]

/-- Specification of `ivcStateHashFullGadgetWith`: unconditionally computes the exact full-field
SAFE pattern-bound transcript digest `ivcStateHashFullWith`. -/
def ivcStateHashFullSpec {stateArity ioArity k rate : Nat} (hr : 0 < rate)
    (nativePerm : Vector F (rate + 1) → Vector F (rate + 1)) :
    Spec F H (IVCStateHashInput stateArity ioArity k) Single where
  post inp out := out = ivcStateHashFullWith hr nativePerm inp

theorem ivcStateHashFullGadgetWith_sound {stateArity ioArity k rate : Nat} (hr : 0 < rate)
    {nativePerm : Vector F (rate + 1) → Vector F (rate + 1)}
    {perm' : Vector (Lin F) (rate + 1) → Circuit F H (Vector (Lin F) (rate + 1))}
    (hperm : Sound (In := Vec (rate + 1)) (Out := Vec (rate + 1))
      perm' (Transcript.permSpec nativePerm)) :
    Sound (ivcStateHashFullGadgetWith (stateArity := stateArity) (ioArity := ioArity) (k := k)
        hr perm')
      (ivcStateHashFullSpec hr nativePerm) := by
  intro n env inp _ hc
  simp only [ivcStateHashFullSpec, evalShape_single]
  dsimp only [ivcStateHashFullGadgetWith] at hc ⊢
  simp only [constraintsHold_scope, output_scope] at hc ⊢
  have hsPt := Transcript.absorbPointGadgetWith_sound hr hperm
  have hsFld := Transcript.absorbFieldGadgetWith_sound hr hperm
  have hsFlds := Transcript.absorbFieldsGadgetWith_soundSpec hr hperm
  have hsSq := Transcript.squeezeFieldGadgetWith_sound hr hperm
  set absorbed := ivcStateHashAbsorbCount stateArity ioArity k
  set st0 := Transcript.initPatternLin (F := F) (rate := rate)
    (DomainTag.novaIVCStateIOPattern absorbed) DomainTag.novaIVCStateDomainSep
  let P : Lin F → Prop := fun o =>
    o.eval env = ivcStateHashFullWith hr nativePerm
      (evalShape (In := IVCStateHashInput stateArity ioArity k) env inp)
  refine bind_sound_step (P := P) (x := (st0, inp.ppDigest)) hsFld hc trivial
    fun st1 _ h1 hc => ?_
  refine bind_sound_step (P := P) (x := (st1, inp.i)) hsFld hc trivial
    fun st2 _ h2 hc => ?_
  refine bind_sound_step (P := P) (x := (st2, inp.z0.toList)) hsFlds hc trivial
    fun st3 _ h3 hc => ?_
  refine bind_sound_step (P := P) (x := (st3, inp.zi.toList)) hsFlds hc trivial
    fun st4 _ h4 hc => ?_
  refine bind_sound_step (P := P) (x := (st4, inp.U.commW)) hsPt hc trivial
    fun st5 _ h5 hc => ?_
  refine bind_sound_step (P := P) (x := (st5, inp.U.commE)) hsPt hc trivial
    fun st6 _ h6 hc => ?_
  refine bind_sound_step (P := P) (x := (st6, inp.U.u)) hsFld hc trivial
    fun st7 _ h7 hc => ?_
  refine bind_sound_step (P := P) (x := (st7, limbsVecFlat inp.U.x)) hsFlds hc trivial
    fun st8 _ h8 hc => ?_
  refine bind_sound_step (P := P) (x := (st8, inp.r)) hsFld hc trivial
    fun st9 _ h9 hc => ?_
  refine bind_sound_step (P := P) (x := st9) hsSq hc trivial fun sqOut _ hSq _ => ?_
  simp only [Transcript.absorbPointSpec, Transcript.absorbFieldSpec, Transcript.absorbFieldsSpec,
    Transcript.squeezeFieldSpec, evalShape_both, evalShape_single, evalShape_listOfSingle,
    eval_limbsVecFlat] at h1 h2 h3 h4 h5 h6 h7 h8 h9 hSq
  have h1Sq : sqOut.1.eval env =
      (Transcript.squeezeFieldWith hr nativePerm (evalShape env st9)).1 :=
    congrArg Prod.fst hSq
  simp only [P, ivcStateHashFullWith, evalShape_ivcStateHashInput, evalShape_cycleRelaxedR1CS,
    Circuit.output_pure, Vector.toList_map]
  rw [h1Sq, h9, h8, h7, h6, h5, h4, h3, h2, h1]
  simp only [st0, absorbed, Transcript.eval_initPatternLin]

theorem ivcStateHashFullGadgetWith_complete {stateArity ioArity k rate : Nat} (hr : 0 < rate)
    {nativePerm : Vector F (rate + 1) → Vector F (rate + 1)}
    {perm' : Vector (Lin F) (rate + 1) → Circuit F H (Vector (Lin F) (rate + 1))}
    (hperm : Implements (In := Vec (rate + 1)) (Out := Vec (rate + 1))
      perm' (Transcript.permSpec nativePerm)) :
    Complete (ivcStateHashFullGadgetWith (stateArity := stateArity) (ioArity := ioArity) (k := k)
        hr perm')
      (ivcStateHashFullSpec hr nativePerm) := by
  intro n h env inp _ _ hh
  dsimp only [ivcStateHashFullGadgetWith] at hh ⊢
  simp only [honest_scope, constraintsHold_scope] at hh ⊢
  have hiPt := Transcript.absorbPointGadgetWith_implements hr hperm
  have hiFld := Transcript.absorbFieldGadgetWith_implements hr hperm
  have hiFlds := Transcript.absorbFieldsGadgetWith_implements hr hperm
  have hiSq := Transcript.squeezeFieldGadgetWith_implements hr hperm
  set absorbed := ivcStateHashAbsorbCount stateArity ioArity k
  set st0 := Transcript.initPatternLin (F := F) (rate := rate)
    (DomainTag.novaIVCStateIOPattern absorbed) DomainTag.novaIVCStateDomainSep
  have hlenX : (limbsVecFlat inp.U.x).length = ioArity * k := by
    simp [limbsVecFlat]
  have hr0 : st0.remaining =
      DomainTag.IOPattern.mkAbsorb (10 + 2 * stateArity + ioArity * k) [.squeeze 1] := by
    change DomainTag.IOPattern.normalize [.absorb (10 + 2 * stateArity + ioArity * k), .squeeze 1] =
      DomainTag.IOPattern.mkAbsorb (10 + 2 * stateArity + ioArity * k) [.squeeze 1]
    rw [DomainTag.IOPattern.normalize_absorb_squeeze (by omega) (by omega)]
    simp [DomainTag.IOPattern.mkAbsorb]
  refine bind_complete_step (x := (st0, inp.ppDigest)) hiFld hh trivial
    (by simp [Transcript.absorbFieldSpec, hr0]; rw [DomainTag.IOPattern.stepAbsorb_mkAbsorb (by omega)]; rfl)
    fun st1 _ h1 hh => ?_
  have hr1 : st1.remaining =
      DomainTag.IOPattern.mkAbsorb (9 + 2 * stateArity + ioArity * k) [.squeeze 1] := by
    have h1r := congrArg TranscriptState.remaining h1
    simp only [evalShape_both, evalShape_transcriptState, Transcript.absorbFieldWith_remaining,
      hr0] at h1r
    rw [DomainTag.IOPattern.stepAbsorb_mkAbsorb (by omega), Option.getD_some] at h1r
    simpa [show 10 + 2 * stateArity + ioArity * k - 1 = 9 + 2 * stateArity + ioArity * k by omega]
      using h1r
  refine bind_complete_step (x := (st1, inp.i)) hiFld hh trivial
    (by simp [Transcript.absorbFieldSpec, hr1]; rw [DomainTag.IOPattern.stepAbsorb_mkAbsorb (by omega)]; rfl)
    fun st2 _ h2 hh => ?_
  have hr2 : st2.remaining =
      DomainTag.IOPattern.mkAbsorb (8 + 2 * stateArity + ioArity * k) [.squeeze 1] := by
    have h2r := congrArg TranscriptState.remaining h2
    simp only [evalShape_both, evalShape_transcriptState, Transcript.absorbFieldWith_remaining,
      hr1] at h2r
    rw [DomainTag.IOPattern.stepAbsorb_mkAbsorb (by omega), Option.getD_some] at h2r
    simpa [show 9 + 2 * stateArity + ioArity * k - 1 = 8 + 2 * stateArity + ioArity * k by omega]
      using h2r
  refine bind_complete_step (x := (st2, inp.z0.toList)) hiFlds hh trivial
    (by simp [Transcript.absorbFieldsSpec, evalShape_listOfSingle, hr2]; rw [DomainTag.IOPattern.stepAbsorbN_mkAbsorb (by omega)]; rfl)
    fun st3 _ h3 hh => ?_
  have hr3 : st3.remaining =
      DomainTag.IOPattern.mkAbsorb (8 + stateArity + ioArity * k) [.squeeze 1] := by
    have h3r := congrArg TranscriptState.remaining h3
    simp only [evalShape_both, evalShape_listOfSingle, evalShape_transcriptState,
      Transcript.absorbFieldsWith_remaining, hr2, List.length_map, Vector.length_toList] at h3r
    rw [DomainTag.IOPattern.stepAbsorbN_mkAbsorb (by omega), Option.getD_some] at h3r
    simpa [show 8 + 2 * stateArity + ioArity * k - stateArity = 8 + stateArity + ioArity * k by omega]
      using h3r
  refine bind_complete_step (x := (st3, inp.zi.toList)) hiFlds hh trivial
    (by simp [Transcript.absorbFieldsSpec, evalShape_listOfSingle, hr3]; rw [DomainTag.IOPattern.stepAbsorbN_mkAbsorb (by omega)]; rfl)
    fun st4 _ h4 hh => ?_
  have hr4 : st4.remaining =
      DomainTag.IOPattern.mkAbsorb (8 + ioArity * k) [.squeeze 1] := by
    have h4r := congrArg TranscriptState.remaining h4
    simp only [evalShape_both, evalShape_listOfSingle, evalShape_transcriptState,
      Transcript.absorbFieldsWith_remaining, hr3, List.length_map, Vector.length_toList] at h4r
    rw [DomainTag.IOPattern.stepAbsorbN_mkAbsorb (by omega), Option.getD_some] at h4r
    simpa [show 8 + stateArity + ioArity * k - stateArity = 8 + ioArity * k by omega] using h4r
  refine bind_complete_step (x := (st4, inp.U.commW)) hiPt hh trivial
    (by simp [Transcript.absorbPointSpec, hr4]; rw [DomainTag.IOPattern.stepAbsorbN_mkAbsorb (by omega)]; rfl)
    fun st5 _ h5 hh => ?_
  have hr5 : st5.remaining =
      DomainTag.IOPattern.mkAbsorb (5 + ioArity * k) [.squeeze 1] := by
    have h5r := congrArg TranscriptState.remaining h5
    simp only [evalShape_both, evalShape_transcriptState, Transcript.absorbPointWith_remaining,
      hr4] at h5r
    rw [DomainTag.IOPattern.stepAbsorbN_mkAbsorb (by omega), Option.getD_some] at h5r
    simpa [show 8 + ioArity * k - 3 = 5 + ioArity * k by omega] using h5r
  refine bind_complete_step (x := (st5, inp.U.commE)) hiPt hh trivial
    (by simp [Transcript.absorbPointSpec, hr5]; rw [DomainTag.IOPattern.stepAbsorbN_mkAbsorb (by omega)]; rfl)
    fun st6 _ h6 hh => ?_
  have hr6 : st6.remaining =
      DomainTag.IOPattern.mkAbsorb (2 + ioArity * k) [.squeeze 1] := by
    have h6r := congrArg TranscriptState.remaining h6
    simp only [evalShape_both, evalShape_transcriptState, Transcript.absorbPointWith_remaining,
      hr5] at h6r
    rw [DomainTag.IOPattern.stepAbsorbN_mkAbsorb (by omega), Option.getD_some] at h6r
    simpa [show 5 + ioArity * k - 3 = 2 + ioArity * k by omega] using h6r
  refine bind_complete_step (x := (st6, inp.U.u)) hiFld hh trivial
    (by simp [Transcript.absorbFieldSpec, hr6]; rw [DomainTag.IOPattern.stepAbsorb_mkAbsorb (by omega)]; rfl)
    fun st7 _ h7 hh => ?_
  have hr7 : st7.remaining =
      DomainTag.IOPattern.mkAbsorb (1 + ioArity * k) [.squeeze 1] := by
    have h7r := congrArg TranscriptState.remaining h7
    simp only [evalShape_both, evalShape_transcriptState, Transcript.absorbFieldWith_remaining,
      hr6] at h7r
    rw [DomainTag.IOPattern.stepAbsorb_mkAbsorb (by omega), Option.getD_some] at h7r
    simpa [show 2 + ioArity * k - 1 = 1 + ioArity * k by omega] using h7r
  refine bind_complete_step (x := (st7, limbsVecFlat inp.U.x)) hiFlds hh trivial
    (by simp [Transcript.absorbFieldsSpec, hr7, hlenX]; rw [DomainTag.IOPattern.stepAbsorbN_mkAbsorb (by omega)]; rfl)
    fun st8 _ h8 hh => ?_
  have hr8 : st8.remaining =
      DomainTag.IOPattern.mkAbsorb 1 [.squeeze 1] := by
    have h8r := congrArg TranscriptState.remaining h8
    simp only [evalShape_both, evalShape_listOfSingle, evalShape_transcriptState,
      Transcript.absorbFieldsWith_remaining, hr7, List.length_map, hlenX] at h8r
    rw [DomainTag.IOPattern.stepAbsorbN_mkAbsorb (by omega), Option.getD_some] at h8r
    simpa [show 1 + ioArity * k - ioArity * k = 1 by omega] using h8r
  refine bind_complete_step (x := (st8, inp.r)) hiFld hh trivial
    (by simp [Transcript.absorbFieldSpec, hr8]; rw [DomainTag.IOPattern.stepAbsorb_mkAbsorb (by omega)]; rfl)
    fun st9 _ h9 hh => ?_
  have hr9 : st9.remaining = [.squeeze 1] := by
    have h9r := congrArg TranscriptState.remaining h9
    simp only [evalShape_both, evalShape_transcriptState, Transcript.absorbFieldWith_remaining,
      hr8] at h9r
    rw [DomainTag.IOPattern.stepAbsorb_mkAbsorb (by omega), Option.getD_some] at h9r
    simpa [DomainTag.IOPattern.mkAbsorb] using h9r
  refine bind_complete_step (x := st9) hiSq hh trivial
    (by simp [Transcript.squeezeFieldSpec, hr9]; rfl) fun _ _ _ _ => ?_
  circuit_simp

theorem ivcStateHashFullGadgetWith_implements {stateArity ioArity k rate : Nat} (hr : 0 < rate)
    {nativePerm : Vector F (rate + 1) → Vector F (rate + 1)}
    {perm' : Vector (Lin F) (rate + 1) → Circuit F H (Vector (Lin F) (rate + 1))}
    (hperm : Implements (In := Vec (rate + 1)) (Out := Vec (rate + 1))
      perm' (Transcript.permSpec nativePerm)) :
    Implements (ivcStateHashFullGadgetWith (stateArity := stateArity) (ioArity := ioArity) (k := k)
        hr perm')
      (ivcStateHashFullSpec hr nativePerm) :=
  ⟨ivcStateHashFullGadgetWith_sound hr hperm.sound,
   ivcStateHashFullGadgetWith_complete hr hperm⟩

/-- Specification of `ivcStateHashGadgetWith` / `ivcStateHashCompact`:
unconditionally guarantees that BOTH `out.hNative` and `out.hLimbs` match the truncated low
`hashBits` of the SAFE Poseidon transcript hash `ivcStateHashWith`, with `limbsBounded w out.hLimbs`
and `limbsToNat w out.hLimbs = FieldModel.toNat out.hNative < 2 ^ hashBits`. -/
def ivcStateHashSpec {stateArity ioArity k rate : Nat} (hr : 0 < rate)
    (nativePerm : Vector F (rate + 1) → Vector F (rate + 1)) (w hashBits : Nat) :
    Spec F H (IVCStateHashInput stateArity ioArity k) (IVCHashOut k) where
  post inp out :=
    out = ivcStateHashWith hr nativePerm w hashBits inp ∧
    limbsBounded w out.hLimbs ∧
    limbsToNat w out.hLimbs = FieldModel.toNat out.hNative ∧
    FieldModel.toNat out.hNative < 2 ^ hashBits ∧
    FieldModel.toNat out.hNative =
      FieldModel.toNat (ivcStateHashFullWith hr nativePerm inp) % 2 ^ hashBits

theorem ivcStateHashGadgetWith_sound {stateArity ioArity k rate : Nat} (hr : 0 < rate)
    (w fullBits hashBits : Nat) (hle : hashBits ≤ fullBits)
    {nativePerm : Vector F (rate + 1) → Vector F (rate + 1)}
    {perm' : Vector (Lin F) (rate + 1) → Circuit F H (Vector (Lin F) (rate + 1))}
    {toBitsStrict' : Lin F → Circuit F H (Vector (Lin F) fullBits)}
    {limbsOfBits' : Vector (Lin F) (k * w) → Circuit F H (Limbs k (Lin F))}
    (hperm : Sound (In := Vec (rate + 1)) (Out := Vec (rate + 1))
      perm' (Transcript.permSpec nativePerm))
    (hbits : Sound (Out := Vec fullBits) toBitsStrict' (toBitsStrictModulusSpec fullBits))
    (hlimbs : Sound (In := Vec (k * w)) (Out := Limbs k) limbsOfBits' (limbsOfBitsSpec k w)) :
    Sound (ivcStateHashGadgetWith (stateArity := stateArity) (ioArity := ioArity) (k := k)
        hr w fullBits hashBits hle perm' toBitsStrict' limbsOfBits')
      (ivcStateHashSpec hr nativePerm w hashBits) := by
  intro n env inp _ hc
  simp only [ivcStateHashSpec]
  by_cases hg : (hashBits ≤ k * w && 2 ^ hashBits ≤ PrimeField.modulus F &&
      2 ^ w ≤ PrimeField.modulus F) = true
  · have hg' := hg
    simp only [Bool.and_eq_true, decide_eq_true_eq, FieldModel.primeField_modulus] at hg'
    obtain ⟨⟨hkw, hhb⟩, hw⟩ := hg'
    dsimp only [ivcStateHashGadgetWith] at hc ⊢
    simp only [constraintsHold_scope, output_scope, hg, guard_true, pure_bind] at hc ⊢
    have hsFull := ivcStateHashFullGadgetWith_sound (stateArity := stateArity)
      (ioArity := ioArity) (k := k) hr hperm
    have hsMat := (materialize_implements (F := F) (H := H) "ivc state hash native").sound
    let P : IVCHashOut k (Lin F) → Prop := fun o =>
      (ivcStateHashSpec (H := H) hr nativePerm w hashBits).post
        (evalShape (In := IVCStateHashInput stateArity ioArity k) env inp)
        (evalShape (In := IVCHashOut k) env o)
    refine bind_sound_step (P := P) hsFull hc trivial fun hFull _ hHFull hc => ?_
    refine bind_sound_step (P := P) hbits hc trivial fun hAllBits _ hAll hc => ?_
    set hBits : Vector (Lin F) hashBits :=
      Vector.ofFn fun i : Fin hashBits => hAllBits[i.val]'(Nat.lt_of_lt_of_le i.isLt hle)
      with hhBitsDef
    refine bind_sound_step (P := P) hsMat hc trivial fun hNative _ hMat hc => ?_
    set padded : Vector (Lin F) (k * w) :=
      Vector.ofFn fun i : Fin (k * w) => if h : i.val < hashBits then hBits[i.val] else 0
      with hpaddedDef
    simp only [ivcStateHashFullSpec, toBitsStrictModulusSpec, materializeSpec,
      evalShape_single, evalShape_vec] at hHFull hAll hMat
    obtain ⟨hAllBool, _, _, hAllTestBit⟩ := hAll
    have hhBitsBool : ∀ i (hi : i < hashBits), IsBool (hBits.map (Lin.eval env))[i] := by
      intro i hi
      have hbi := hAllBool ⟨i, Nat.lt_of_lt_of_le hi hle⟩
      simpa [hhBitsDef, Vector.getElem_map, Vector.getElem_ofFn] using hbi
    have hhBitsTest : ∀ i (hi : i < hashBits), (hBits.map (Lin.eval env))[i] =
        if (PrimeField.toNat (ivcStateHashFullWith hr nativePerm
          (evalShape (In := IVCStateHashInput stateArity ioArity k) env inp))).testBit i
        then 1 else 0 := by
      intro i hi
      have hti := hAllTestBit ⟨i, Nat.lt_of_lt_of_le hi hle⟩
      simp only [hhBitsDef, Vector.getElem_map, Vector.getElem_ofFn, Fin.getElem_fin] at hti ⊢
      rw [hti, hHFull, FieldModel.primeField_toNat]
    have hnatBits : bitsToNat (hBits.map (Lin.eval env)) =
        PrimeField.toNat (ivcStateHashFullWith hr nativePerm
          (evalShape (In := IVCStateHashInput stateArity ioArity k) env inp)) % 2 ^ hashBits :=
      bitsPrefixNat_of_testBit _ (hBits.map (Lin.eval env)) hhBitsTest hashBits (Nat.le_refl _)
    have hhNativeEq : hNative.eval env =
        ((PrimeField.toNat (ivcStateHashFullWith hr nativePerm
          (evalShape (In := IVCStateHashInput stateArity ioArity k) env inp)) % 2 ^ hashBits : Nat) : F) := by
      rw [hMat, fromBitsLin_eval env hBits (fun i => by
        simpa [hhBitsDef] using hAllBool ⟨i.val, Nat.lt_of_lt_of_le i.isLt hle⟩), hnatBits]
    have hpadBool : ∀ i : Fin (k * w), IsBool ((evalShape (In := Vec (k * w)) env padded)[i]) := by
      intro i
      simp only [evalShape_vec, hpaddedDef, Vector.getElem_map, Fin.getElem_fin,
        Vector.getElem_ofFn]
      by_cases hi : i.val < hashBits
      · simp only [hi, ↓reduceDIte]
        simpa [IsBool, Vector.getElem_map] using hhBitsBool i.val hi
      · simp only [hi, ↓reduceDIte]
        exact Or.inl (Lin.eval_zero env)
    refine bind_sound_step (P := P) hlimbs hc hpadBool fun hLimbs n4 hL _ => ?_
    simp only [limbsOfBitsSpec, evalShape_vec] at hL
    have hpadMap : padded.map (Lin.eval env) =
        Vector.ofFn fun i : Fin (k * w) =>
          if h : i.val < hashBits then (hBits.map (Lin.eval env))[i.val] else 0 := by
      apply Vector.ext
      intro i hi
      by_cases hlt : i < hashBits <;> simp [hpaddedDef, hlt]
    have hnatPad : bitsToNat (padded.map (Lin.eval env)) =
        PrimeField.toNat (ivcStateHashFullWith hr nativePerm
          (evalShape (In := IVCStateHashInput stateArity ioArity k) env inp)) % 2 ^ hashBits := by
      rw [hpadMap, bitsToNat_zeroPad hkw (hBits.map (Lin.eval env)), hnatBits]
    have hOutEq : evalShape (In := IVCHashOut k) env
        ((pure ⟨hNative, hLimbs⟩ : Circuit F H (IVCHashOut k (Lin F))).output n4) =
        ivcStateHashWith hr nativePerm w hashBits
          (evalShape (In := IVCStateHashInput stateArity ioArity k) env inp) := by
      simp only [Circuit.output_pure, evalShape_ivcHashOut, ivcStateHashWith]
      exact IVCHashOut.ext hhNativeEq (hL.2.2.trans (by rw [hnatPad]))
    have hProps := ivcStateHashWith_props hr nativePerm w hashBits hkw hhb hw
      (evalShape (In := IVCStateHashInput stateArity ioArity k) env inp)
    dsimp only [P, ivcStateHashSpec]
    refine ⟨hOutEq, ?_⟩
    rw [hOutEq]
    exact hProps
  · have hgF : (hashBits ≤ k * w && 2 ^ hashBits ≤ PrimeField.modulus F &&
        2 ^ w ≤ PrimeField.modulus F) = false := Bool.eq_false_iff.mpr hg
    dsimp only [ivcStateHashGadgetWith] at hc
    simp only [constraintsHold_scope, hgF, guard_false] at hc
    circuit_simp at hc

theorem ivcStateHashGadgetWith_complete {stateArity ioArity k rate : Nat} (hr : 0 < rate)
    (w fullBits hashBits : Nat) (hle : hashBits ≤ fullBits)
    (hkw : hashBits ≤ k * w)
    (hhb : 2 ^ hashBits ≤ FieldModel.modulus F)
    (hw : 2 ^ w ≤ FieldModel.modulus F)
    {nativePerm : Vector F (rate + 1) → Vector F (rate + 1)}
    {perm' : Vector (Lin F) (rate + 1) → Circuit F H (Vector (Lin F) (rate + 1))}
    {toBitsStrict' : Lin F → Circuit F H (Vector (Lin F) fullBits)}
    {limbsOfBits' : Vector (Lin F) (k * w) → Circuit F H (Limbs k (Lin F))}
    (hperm : Implements (In := Vec (rate + 1)) (Out := Vec (rate + 1))
      perm' (Transcript.permSpec nativePerm))
    (hbits : Implements (Out := Vec fullBits) toBitsStrict' (toBitsStrictModulusSpec fullBits))
    (hlimbs : Complete (In := Vec (k * w)) (Out := Limbs k) limbsOfBits' (limbsOfBitsSpec k w)) :
    Complete (ivcStateHashGadgetWith (stateArity := stateArity) (ioArity := ioArity) (k := k)
        hr w fullBits hashBits hle perm' toBitsStrict' limbsOfBits')
      (ivcStateHashSpec hr nativePerm w hashBits) := by
  intro n h env inp _ _ hh
  have hg : (hashBits ≤ k * w && 2 ^ hashBits ≤ PrimeField.modulus F &&
      2 ^ w ≤ PrimeField.modulus F) = true := by
    simp [hkw, hhb, hw]
  dsimp only [ivcStateHashGadgetWith] at hh ⊢
  simp only [honest_scope, constraintsHold_scope, hg, guard_true, pure_bind] at hh ⊢
  have hiFull := ivcStateHashFullGadgetWith_implements (stateArity := stateArity)
    (ioArity := ioArity) (k := k) hr hperm
  have hiMat := materialize_implements (F := F) (H := H) "ivc state hash native"
  refine bind_complete_step hiFull hh trivial trivial fun hFull _ _ hh => ?_
  refine bind_complete_step hbits hh trivial trivial fun hAllBits _ hAll hh => ?_
  set hBits : Vector (Lin F) hashBits :=
    Vector.ofFn fun i : Fin hashBits => hAllBits[i.val]'(Nat.lt_of_lt_of_le i.isLt hle)
    with hhBitsDef
  refine bind_complete_step hiMat hh trivial trivial fun hNative n3 _ hh => ?_
  set padded : Vector (Lin F) (k * w) :=
    Vector.ofFn fun i : Fin (k * w) => if h : i.val < hashBits then hBits[i.val] else 0
    with hpaddedDef
  simp only [toBitsStrictModulusSpec, evalShape_single, evalShape_vec] at hAll
  have hpadBool : ∀ i : Fin (k * w), IsBool ((evalShape (In := Vec (k * w)) env padded)[i]) := by
    intro i
    simp only [evalShape_vec, hpaddedDef, Vector.getElem_map, Fin.getElem_fin,
      Vector.getElem_ofFn]
    by_cases hi : i.val < hashBits
    · simp only [hi, ↓reduceDIte]
      have hbi := hAll.1 ⟨i.val, Nat.lt_of_lt_of_le hi hle⟩
      simpa [hhBitsDef, Vector.getElem_map, Vector.getElem_ofFn] using hbi
    · simp only [hi, ↓reduceDIte]
      exact Or.inl (Lin.eval_zero env)
  circuit_simp at hh ⊢
  exact hlimbs n3 h env padded hpadBool trivial hh

theorem ivcStateHashGadgetWith_implements {stateArity ioArity k rate : Nat} (hr : 0 < rate)
    (w fullBits hashBits : Nat) (hle : hashBits ≤ fullBits)
    (hkw : hashBits ≤ k * w)
    (hhb : 2 ^ hashBits ≤ FieldModel.modulus F)
    (hw : 2 ^ w ≤ FieldModel.modulus F)
    {nativePerm : Vector F (rate + 1) → Vector F (rate + 1)}
    {perm' : Vector (Lin F) (rate + 1) → Circuit F H (Vector (Lin F) (rate + 1))}
    {toBitsStrict' : Lin F → Circuit F H (Vector (Lin F) fullBits)}
    {limbsOfBits' : Vector (Lin F) (k * w) → Circuit F H (Limbs k (Lin F))}
    (hperm : Implements (In := Vec (rate + 1)) (Out := Vec (rate + 1))
      perm' (Transcript.permSpec nativePerm))
    (hbits : Implements (Out := Vec fullBits) toBitsStrict' (toBitsStrictModulusSpec fullBits))
    (hlimbs : Implements (In := Vec (k * w)) (Out := Limbs k) limbsOfBits' (limbsOfBitsSpec k w)) :
    Implements (ivcStateHashGadgetWith (stateArity := stateArity) (ioArity := ioArity) (k := k)
        hr w fullBits hashBits hle perm' toBitsStrict' limbsOfBits')
      (ivcStateHashSpec hr nativePerm w hashBits) :=
  ⟨ivcStateHashGadgetWith_sound hr w fullBits hashBits hle hperm.sound hbits.sound hlimbs.sound,
   ivcStateHashGadgetWith_complete hr w fullBits hashBits hle hkw hhb hw hperm hbits hlimbs.complete⟩

/-- Concrete soundness theorem for `ivcStateHashCompact` (`k = 4, w = 64, fullBits = 255,
hashBits = 250`): requires only `FieldModel.modulus F ≤ 2 ^ 255` (holds for both Pallas and Vesta). -/
theorem ivcStateHashCompact_sound {stateArity ioArity rate : Nat} (hr : 0 < rate)
    (params : PoseidonParams F (rate + 1))
    (hFull : FieldModel.modulus F ≤ 2 ^ 255) :
    Sound (ivcStateHashCompact (stateArity := stateArity) (ioArity := ioArity) (F := F) (H := H)
        hr params)
      (ivcStateHashSpec hr (poseidonPerm params) 64 novaHashBits) :=
  ivcStateHashGadgetWith_sound hr 64 255 novaHashBits (by decide)
    (poseidonPermCompactGadget_sound params)
    (toBitsCanonicalFast_implements 255 hFull).sound
    (limbsOfBits_sound 4 64)

/-- Concrete verification theorem for `ivcStateHashCompact` (`k = 4, w = 64, fullBits = 255,
hashBits = 250`): requires `2 ^ 250 ≤ modulus F ≤ 2 ^ 255` (holds for both Pallas and Vesta). -/
theorem ivcStateHashCompact_implements {stateArity ioArity rate : Nat} (hr : 0 < rate)
    (params : PoseidonParams F (rate + 1))
    (hFull : FieldModel.modulus F ≤ 2 ^ 255)
    (h250 : 2 ^ novaHashBits ≤ FieldModel.modulus F) :
    Implements (ivcStateHashCompact (stateArity := stateArity) (ioArity := ioArity) (F := F) (H := H)
        hr params)
      (ivcStateHashSpec hr (poseidonPerm params) 64 novaHashBits) := by
  have h64 : 2 ^ 64 ≤ FieldModel.modulus F :=
    Nat.le_trans (Nat.pow_le_pow_right (by omega) (by decide : 64 ≤ novaHashBits)) h250
  exact ivcStateHashGadgetWith_implements hr 64 255 novaHashBits (by decide) (by decide) h250 h64
    (poseidonPermCompactGadget_implements params)
    (toBitsCanonicalFast_implements 255 hFull)
    (limbsOfBits_implements 4 64 h64)

/-! ### `assertNativeMatchesLimbsWith` and `assertNativeMatchesLimbs` -/

/-- `AssertSpec` for `assertNativeMatchesLimbsWith` / `assertNativeMatchesLimbs`:
enforces that `x` is a `hashBits`-bit integer (`toNat x < 2 ^ hashBits`), `l` has `w`-bounded limbs,
and `limbsToNat w l = toNat x` (equivalently `l = natToLimbs k w (toNat x)`). -/
def assertNativeMatchesLimbsSpec (w hashBits : Nat) {k : Nat} :
    AssertSpec F H (Both Single (Limbs k)) where
  prop xl :=
    FieldModel.toNat xl.1 < 2 ^ hashBits ∧
    limbsBounded w xl.2 ∧
    limbsToNat w xl.2 = FieldModel.toNat xl.1

theorem assertNativeMatchesLimbsWith_sound (w hashBits : Nat) {k : Nat}
    {toBits' : Lin F → Circuit F H (Vector (Lin F) hashBits)}
    {limbsOfBits' : Vector (Lin F) (k * w) → Circuit F H (Limbs k (Lin F))}
    (htb : Sound (Out := Vec hashBits) toBits' (toBitsSpec hashBits))
    (hlob : Sound (In := Vec (k * w)) (Out := Limbs k) limbsOfBits' (limbsOfBitsSpec k w)) :
    (assertNativeMatchesLimbsSpec (F := F) (H := H) (k := k) w hashBits).Sound
      (assertNativeMatchesLimbsWith w hashBits toBits' limbsOfBits') := by
  intro n env xl _ hc
  simp only [assertNativeMatchesLimbsSpec, evalShape_both, evalShape_single]
  by_cases hg : (hashBits ≤ k * w && 2 ^ hashBits ≤ PrimeField.modulus F &&
      2 ^ w ≤ PrimeField.modulus F) = true
  · have hg' := hg
    simp only [Bool.and_eq_true, decide_eq_true_eq, FieldModel.primeField_modulus] at hg'
    obtain ⟨⟨hkw, hhb⟩, _⟩ := hg'
    dsimp only [assertNativeMatchesLimbsWith] at hc
    simp only [constraintsHold_scope, hg, guard_true, pure_bind,
      Circuit.constraintsHold_bind_eq] at hc
    obtain ⟨hcBits, hcLimbs, hcEq⟩ := hc
    have hBits := htb n env xl.1 trivial hcBits
    simp only [toBitsSpec, evalShape_single, evalShape_vec] at hBits
    obtain ⟨hBitsBool, hRecomp⟩ := hBits
    set bits := (toBits' xl.1).output n
    set n1 := n + (toBits' xl.1).size n
    have hlt_hb : bitsToNat (bits.map (Lin.eval env)) < 2 ^ hashBits := bitsToNat_lt _
    have htoNat_x : FieldModel.toNat (xl.1.eval env) = bitsToNat (bits.map (Lin.eval env)) := by
      rw [← hRecomp]
      exact FieldModel.toNat_natCast_of_lt (Nat.lt_of_lt_of_le hlt_hb hhb)
    set padded : Vector (Lin F) (k * w) :=
      Vector.ofFn fun i : Fin (k * w) => if h : i.val < hashBits then bits[i.val] else 0
      with hpaddedDef
    have hpadBool : ∀ i : Fin (k * w), IsBool ((evalShape (In := Vec (k * w)) env padded)[i]) := by
      intro i
      simp only [evalShape_vec, hpaddedDef, Vector.getElem_map, Fin.getElem_fin,
        Vector.getElem_ofFn]
      by_cases hi : i.val < hashBits
      · simp only [hi, ↓reduceDIte]
        simpa [Vector.getElem_map] using hBitsBool ⟨i.val, hi⟩
      · simp only [hi, ↓reduceDIte]
        exact Or.inl (Lin.eval_zero env)
    have hL := hlob n1 env padded hpadBool hcLimbs
    simp only [limbsOfBitsSpec, evalShape_vec] at hL
    set fromX := (limbsOfBits' padded).output n1
    set n2 := n1 + (limbsOfBits' padded).size n1
    have hEq := assertLimbsEq_sound (F := F) (H := H) n2 env (fromX, xl.2) trivial hcEq
    simp only [assertLimbsEqSpec, evalShape_both] at hEq
    have hpadMap : padded.map (Lin.eval env) =
        Vector.ofFn fun i : Fin (k * w) =>
          if h : i.val < hashBits then (bits.map (Lin.eval env))[i.val] else 0 := by
      apply Vector.ext
      intro i hi
      by_cases hlt : i < hashBits <;> simp [hpaddedDef, hlt]
    have hnatPad : bitsToNat (padded.map (Lin.eval env)) = FieldModel.toNat (xl.1.eval env) := by
      rw [hpadMap, bitsToNat_zeroPad hkw (bits.map (Lin.eval env)), htoNat_x]
    refine ⟨htoNat_x ▸ hlt_hb, ?_, ?_⟩
    · rw [← hEq]; exact hL.1
    · rw [← hEq, hL.2.1, hnatPad]
  · have hgF : (hashBits ≤ k * w && 2 ^ hashBits ≤ PrimeField.modulus F &&
        2 ^ w ≤ PrimeField.modulus F) = false := Bool.eq_false_iff.mpr hg
    dsimp only [assertNativeMatchesLimbsWith] at hc
    simp only [constraintsHold_scope, hgF, guard_false] at hc
    circuit_simp at hc

theorem assertNativeMatchesLimbsWith_complete (w hashBits : Nat) {k : Nat}
    (hkw : hashBits ≤ k * w)
    (hhb : 2 ^ hashBits ≤ FieldModel.modulus F)
    (hw : 2 ^ w ≤ FieldModel.modulus F)
    {toBits' : Lin F → Circuit F H (Vector (Lin F) hashBits)}
    {limbsOfBits' : Vector (Lin F) (k * w) → Circuit F H (Limbs k (Lin F))}
    (htb : Implements (Out := Vec hashBits) toBits' (toBitsSpec hashBits))
    (hlob : Implements (In := Vec (k * w)) (Out := Limbs k) limbsOfBits' (limbsOfBitsSpec k w)) :
    (assertNativeMatchesLimbsSpec (F := F) (H := H) (k := k) w hashBits).Complete
      (assertNativeMatchesLimbsWith w hashBits toBits' limbsOfBits') := by
  intro n h env xl _ hprop _ hh
  simp only [assertNativeMatchesLimbsSpec, evalShape_both, evalShape_single] at hprop
  obtain ⟨hxLt, hlBd, hlVal⟩ := hprop
  have hg : (hashBits ≤ k * w && 2 ^ hashBits ≤ PrimeField.modulus F &&
      2 ^ w ≤ PrimeField.modulus F) = true := by
    simp [hkw, hhb, hw]
  dsimp only [assertNativeMatchesLimbsWith] at hh ⊢
  simp only [honest_scope, constraintsHold_scope, hg, guard_true, pure_bind] at hh ⊢
  refine bind_complete_step htb hh trivial hxLt fun bits n1 hBits hh => ?_
  simp only [toBitsSpec, evalShape_single, evalShape_vec] at hBits
  obtain ⟨hBitsBool, hRecomp⟩ := hBits
  set padded : Vector (Lin F) (k * w) :=
    Vector.ofFn fun i : Fin (k * w) => if h : i.val < hashBits then bits[i.val] else 0
    with hpaddedDef
  have hpadBool : ∀ i : Fin (k * w), IsBool ((evalShape (In := Vec (k * w)) env padded)[i]) := by
    intro i
    simp only [evalShape_vec, hpaddedDef, Vector.getElem_map, Fin.getElem_fin,
      Vector.getElem_ofFn]
    by_cases hi : i.val < hashBits
    · simp only [hi, ↓reduceDIte]
      simpa [Vector.getElem_map] using hBitsBool ⟨i.val, hi⟩
    · simp only [hi, ↓reduceDIte]
      exact Or.inl (Lin.eval_zero env)
  refine bind_complete_step hlob hh hpadBool trivial fun fromX n2 hL hhEq => ?_
  simp only [limbsOfBitsSpec, evalShape_vec] at hL
  have hlt_hb : bitsToNat (bits.map (Lin.eval env)) < 2 ^ hashBits := bitsToNat_lt _
  have htoNat_x : FieldModel.toNat (xl.1.eval env) = bitsToNat (bits.map (Lin.eval env)) := by
    rw [← hRecomp]
    exact FieldModel.toNat_natCast_of_lt (Nat.lt_of_lt_of_le hlt_hb hhb)
  have hpadMap : padded.map (Lin.eval env) =
      Vector.ofFn fun i : Fin (k * w) =>
        if h : i.val < hashBits then (bits.map (Lin.eval env))[i.val] else 0 := by
    apply Vector.ext
    intro i hi
    by_cases hlt : i < hashBits <;> simp [hpaddedDef, hlt]
  have hnatPad : bitsToNat (padded.map (Lin.eval env)) = FieldModel.toNat (xl.1.eval env) := by
    rw [hpadMap, bitsToNat_zeroPad hkw (bits.map (Lin.eval env)), htoNat_x]
  have hEqProp : evalShape (In := Limbs k) env fromX = evalShape (In := Limbs k) env xl.2 := by
    rw [hL.2.2, hnatPad, limbs_eq_natToLimbs hlBd, hlVal]
  exact assertLimbsEq_complete (F := F) (H := H) n2 h env (fromX, xl.2) trivial hEqProp trivial hhEq

theorem assertNativeMatchesLimbsWith_implements (w hashBits : Nat) {k : Nat}
    (hkw : hashBits ≤ k * w)
    (hhb : 2 ^ hashBits ≤ FieldModel.modulus F)
    (hw : 2 ^ w ≤ FieldModel.modulus F)
    {toBits' : Lin F → Circuit F H (Vector (Lin F) hashBits)}
    {limbsOfBits' : Vector (Lin F) (k * w) → Circuit F H (Limbs k (Lin F))}
    (htb : Implements (Out := Vec hashBits) toBits' (toBitsSpec hashBits))
    (hlob : Implements (In := Vec (k * w)) (Out := Limbs k) limbsOfBits' (limbsOfBitsSpec k w)) :
    (assertNativeMatchesLimbsSpec (F := F) (H := H) (k := k) w hashBits).Implements
      (assertNativeMatchesLimbsWith w hashBits toBits' limbsOfBits') :=
  ⟨assertNativeMatchesLimbsWith_sound w hashBits htb.sound hlob.sound,
   assertNativeMatchesLimbsWith_complete w hashBits hkw hhb hw htb hlob⟩

/-- Unconditional soundness of default `assertNativeMatchesLimbs` (no parameter hypotheses needed
thanks to the D16 compile-time `guard`). -/
theorem assertNativeMatchesLimbs_sound (w hashBits : Nat) {k : Nat} :
    (assertNativeMatchesLimbsSpec (F := F) (H := H) (k := k) w hashBits).Sound
      (fun xl => assertNativeMatchesLimbs (H := H) w hashBits xl.1 xl.2) :=
  assertNativeMatchesLimbsWith_sound w hashBits (toBits_sound hashBits) (limbsOfBits_sound k w)

theorem assertNativeMatchesLimbs_implements (w hashBits : Nat) {k : Nat}
    (hkw : hashBits ≤ k * w)
    (hhb : 2 ^ hashBits ≤ FieldModel.modulus F)
    (hw : 2 ^ w ≤ FieldModel.modulus F) :
    (assertNativeMatchesLimbsSpec (F := F) (H := H) (k := k) w hashBits).Implements
      (fun xl => assertNativeMatchesLimbs (H := H) w hashBits xl.1 xl.2) :=
  assertNativeMatchesLimbsWith_implements w hashBits hkw hhb hw
    (toBits_implements hashBits hhb) (limbsOfBits_implements k w hw)

end IVCHashProofs

end Lurk
