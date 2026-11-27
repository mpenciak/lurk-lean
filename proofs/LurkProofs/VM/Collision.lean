module

public import Lurk.Lang.CEK
public import LurkProofs.PastaField

/-!
# Explicit Finite-Query Poseidon Collision Extraction and Tree-Encoding Injectivity (`LurkProofs.VM.Collision`)

Defines the explicit, choice-free finite-query lane-1 collision predicate `HasLane1Collision qs`
over width-5 Neptune Poseidon (`Lang.poseidonT5Params`, `AUD-27`, revising `D60`), restricted to
the three active Lurk VM capacity domain tags (`merkleArity4`, `lurkCommTag`, `lurkSymTag`),
and proves injectivity-up-to-finite-query-collision for:

- `hashPair`, `mkPair`, `poseidonCommHash`, `hashSymStep`,
- `hashSym` (for equal-block-count symbols with `utf8ByteSize < Pasta.q`, and unconditionally for
  single-block symbols `utf8ByteSize ≤ 93`),
- mutual structural tree encodings `encodeVal`, `encodeExpr`, `encodeEnv`,
- `encodeControl`, `encodeCont`, `encodeState`, and `commitHash`,

together with disjoint tag range, tag-inversion, executable `isWellFormed`/`hasShortSyms` bridge
theorems (`AUD-32`), pointer value well-formedness (`AUD-26`), and a regression check proving why
the old closed `PoseidonCollision` proposition was provable while `HasLane1Collision` over finite
query lists is non-trivial.
-/

@[expose] public section

namespace LurkProofs.VM

open Lurk Lurk.Lang Lurk.VM

/-! ## Explicit Finite-Query Poseidon Collision Predicate (`AUD-27`, revising `D60`) -/

/-- Width-5 Neptune Poseidon permutation input for `Lang.hashPair a b`
(capacity lane 0 = `DomainTag.merkleArity4`). -/
def pairPermInput (a b : Ptr VestaFp) : Vector VestaFp 5 :=
  #v[((DomainTag.merkleArity4 : Nat) : VestaFp), a.tag, a.hash, b.tag, b.hash]

/-- Width-5 Neptune Poseidon permutation input for `Lang.poseidonCommHash s p`
(capacity lane 0 = `DomainTag.lurkCommTag`). -/
def commPermInput (s : VestaFp) (p : Ptr VestaFp) : Vector VestaFp 5 :=
  #v[((DomainTag.lurkCommTag : Nat) : VestaFp), s, p.tag, p.hash, 0]

/-- Width-5 Neptune Poseidon permutation input for `Lang.hashSymStep acc b`
(capacity lane 0 = `DomainTag.lurkSymTag`). -/
def symPermInput (acc : VestaFp) (b : Vector VestaFp 3) : Vector VestaFp 5 :=
  #v[((DomainTag.lurkSymTag : Nat) : VestaFp), acc, b[0], b[1], b[2]]

/-- The three active Poseidon capacity domain tags used by Lurk VM encodings and circuits. -/
def IsActiveDomainTag (t : VestaFp) : Prop :=
  t = ((DomainTag.merkleArity4 : Nat) : VestaFp) ∨
  t = ((DomainTag.lurkCommTag : Nat) : VestaFp) ∨
  t = ((DomainTag.lurkSymTag : Nat) : VestaFp)

/-- Every width-5 query in `qs` carries one of the three active Lurk VM capacity domain tags. -/
def AllActiveDomainTags (qs : List (Vector VestaFp 5)) : Prop :=
  ∀ q ∈ qs, IsActiveDomainTag q[0]

theorem isActiveDomainTag_pair (a b : Ptr VestaFp) :
    IsActiveDomainTag (pairPermInput a b)[0] := Or.inl rfl

theorem isActiveDomainTag_comm (s : VestaFp) (p : Ptr VestaFp) :
    IsActiveDomainTag (commPermInput s p)[0] := Or.inr (Or.inl rfl)

theorem isActiveDomainTag_sym (acc : VestaFp) (b : Vector VestaFp 3) :
    IsActiveDomainTag (symPermInput acc b)[0] := Or.inr (Or.inr rfl)

theorem allActiveDomainTags_nil : AllActiveDomainTags [] := fun _ h => by cases h

theorem allActiveDomainTags_cons {q : Vector VestaFp 5} {qs : List (Vector VestaFp 5)}
    (hq : IsActiveDomainTag q[0]) (hqs : AllActiveDomainTags qs) :
    AllActiveDomainTags (q :: qs) := by
  intro x hx
  rcases List.mem_cons.mp hx with rfl | hx'
  · exact hq
  · exact hqs x hx'

theorem allActiveDomainTags_append {qs1 qs2 : List (Vector VestaFp 5)}
    (h1 : AllActiveDomainTags qs1) (h2 : AllActiveDomainTags qs2) :
    AllActiveDomainTags (qs1 ++ qs2) := by
  intro x hx
  rcases List.mem_append.mp hx with hx1 | hx2
  · exact h1 x hx1
  · exact h2 x hx2

/-- Explicit finite-query subset relation on width-5 Poseidon query lists (`§4.2`). -/
def QuerySub (qs1 qs2 : List (Vector VestaFp 5)) : Prop :=
  ∀ q ∈ qs1, q ∈ qs2

@[grind .] theorem querySub_refl (qs : List (Vector VestaFp 5)) : QuerySub qs qs :=
  fun _ h => h

@[grind →] theorem querySub_trans {qs1 qs2 qs3 : List (Vector VestaFp 5)}
    (h12 : QuerySub qs1 qs2) (h23 : QuerySub qs2 qs3) : QuerySub qs1 qs3 :=
  fun q hq => h23 q (h12 q hq)

@[grind .] theorem querySub_nil (qs : List (Vector VestaFp 5)) : QuerySub [] qs :=
  fun _ h => by cases h

@[grind =] theorem querySub_cons_left {q : Vector VestaFp 5}
    {qs1 qs2 : List (Vector VestaFp 5)} :
    QuerySub (q :: qs1) qs2 ↔ q ∈ qs2 ∧ QuerySub qs1 qs2 := by
  constructor
  · intro h
    exact ⟨h q (List.mem_cons_self ..), fun x hx => h x (List.mem_cons_of_mem q hx)⟩
  · rintro ⟨hq, h1⟩ x hx
    rcases List.mem_cons.mp hx with rfl | hx'
    · exact hq
    · exact h1 x hx'

@[grind ←] theorem querySub_cons_right {q : Vector VestaFp 5}
    {qs1 qs2 : List (Vector VestaFp 5)} (h : QuerySub qs1 qs2) :
    QuerySub qs1 (q :: qs2) :=
  fun x hx => List.mem_cons_of_mem q (h x hx)

@[grind ←] theorem querySub_append_left {qs qs1 qs2 : List (Vector VestaFp 5)}
    (h : QuerySub qs qs1) : QuerySub qs (qs1 ++ qs2) :=
  fun q hq => List.mem_append_left qs2 (h q hq)

@[grind ←] theorem querySub_append_right {qs qs1 qs2 : List (Vector VestaFp 5)}
    (h : QuerySub qs qs2) : QuerySub qs (qs1 ++ qs2) :=
  fun q hq => List.mem_append_right qs1 (h q hq)

@[grind =] theorem querySub_append_iff {qs1 qs2 qs3 : List (Vector VestaFp 5)} :
    QuerySub (qs1 ++ qs2) qs3 ↔ QuerySub qs1 qs3 ∧ QuerySub qs2 qs3 := by
  constructor
  · intro h
    exact ⟨fun q hq => h q (List.mem_append_left qs2 hq),
           fun q hq => h q (List.mem_append_right qs1 hq)⟩
  · rintro ⟨h1, h2⟩ q hq
    rcases List.mem_append.mp hq with hq1 | hq2
    · exact h1 q hq1
    · exact h2 q hq2

@[grind →] theorem querySub_mem {qs1 qs2 : List (Vector VestaFp 5)}
    (hsub : QuerySub qs1 qs2) {q : Vector VestaFp 5} (hq : q ∈ qs1) : q ∈ qs2 :=
  hsub q hq

/-- Explicit finite-query lane-1 collision predicate on `Lang.poseidonT5Params` (`AUD-27`,
revising `D60`): two distinct width-5 permutation inputs in the finite query list `qs` produce
equal lane-1 outputs under `poseidonPerm Lang.poseidonT5Params`. -/
def HasLane1Collision (qs : List (Vector VestaFp 5)) : Prop :=
  ∃ x ∈ qs, ∃ y ∈ qs,
    x ≠ y ∧ (poseidonPerm Lang.poseidonT5Params x)[1] = (poseidonPerm Lang.poseidonT5Params y)[1]

theorem HasLane1Collision.mono {qs1 qs2 : List (Vector VestaFp 5)}
    (hsub : ∀ q ∈ qs1, q ∈ qs2) (h : HasLane1Collision qs1) : HasLane1Collision qs2 := by
  rcases h with ⟨x, hx, y, hy, hne, heq⟩
  exact ⟨x, hsub x hx, y, hsub y hy, hne, heq⟩

@[grind →] theorem HasLane1Collision.of_sub {qs1 qs2 : List (Vector VestaFp 5)}
    (hsub : QuerySub qs1 qs2) (h : HasLane1Collision qs1) : HasLane1Collision qs2 :=
  h.mono hsub

@[grind ←] theorem HasLane1Collision.append_left {qs1 qs2 : List (Vector VestaFp 5)}
    (h : HasLane1Collision qs1) : HasLane1Collision (qs1 ++ qs2) :=
  h.mono fun _ hq => List.mem_append_left qs2 hq

@[grind ←] theorem HasLane1Collision.append_right {qs1 qs2 : List (Vector VestaFp 5)}
    (h : HasLane1Collision qs2) : HasLane1Collision (qs1 ++ qs2) :=
  h.mono fun _ hq => List.mem_append_right qs1 hq

theorem HasLane1Collision.of_pair {qs : List (Vector VestaFp 5)} {x y : Vector VestaFp 5}
    (hx : x ∈ qs) (hy : y ∈ qs) (hne : x ≠ y)
    (heq : (poseidonPerm Lang.poseidonT5Params x)[1] = (poseidonPerm Lang.poseidonT5Params y)[1]) :
    HasLane1Collision qs :=
  ⟨x, hx, y, hy, hne, heq⟩

@[grind →] theorem HasLane1Collision.of_two {qs : List (Vector VestaFp 5)} {x y : Vector VestaFp 5}
    (hx : x ∈ qs) (hy : y ∈ qs) (h : HasLane1Collision [x, y]) : HasLane1Collision qs :=
  h.mono fun q hq => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl
    · exact hx
    · exact hy

attribute [grind ext] Ptr.ext

/-! ### Regression Check (`AUD-27`): Old Closed `PoseidonCollision` vs Finite `HasLane1Collision`

The previous closed existential `∃ x y : Vector VestaFp 5, x ≠ y ∧ (poseidonPerm … x)[1] = (poseidonPerm … y)[1]`
was unconditionally provable via `Lurk.neptuneVestaFpT5_bijective` (preimages of `#v[0,0,0,0,0]`
and `#v[1,0,0,0,0]`), rendering every theorem of the form `PoseidonCollision ∨ …` vacuously true.
By contrast, `HasLane1Collision qs` is NOT provable for arbitrary finite `qs` (e.g. `[]` or `[x]`). -/

/-- Regression witness (`AUD-27`): the old unconstrained closed existential on lane 1 of
`poseidonPerm Lang.poseidonT5Params` is unconditionally provable from permutation bijectivity. -/
theorem oldPoseidonCollision_provable :
    ∃ x y : Vector VestaFp 5,
      x ≠ y ∧ (poseidonPerm Lang.poseidonT5Params x)[1] = (poseidonPerm Lang.poseidonT5Params y)[1] := by
  have hbij : Function.Bijective (poseidonPerm Lang.poseidonT5Params) :=
    Lurk.neptuneVestaFpT5_bijective
  obtain ⟨x, hx⟩ := hbij.surjective (#v[0, 0, 0, 0, 0] : Vector VestaFp 5)
  obtain ⟨y, hy⟩ := hbij.surjective (#v[1, 0, 0, 0, 0] : Vector VestaFp 5)
  refine ⟨x, y, ?_, ?_⟩
  · intro hxy
    rw [hxy, hy] at hx
    have h0 := congrArg (fun v : Vector VestaFp 5 => v[0]) hx
    revert h0; decide
  · rw [hx, hy]; rfl

/-- `HasLane1Collision` is false on the empty query list (non-vacuity sanity check, `AUD-27`). -/
theorem not_hasLane1Collision_nil : ¬ HasLane1Collision [] := by
  rintro ⟨_, hx, _⟩; cases hx

/-- `HasLane1Collision` is false on any singleton query list (non-vacuity sanity check, `AUD-27`). -/
theorem not_hasLane1Collision_singleton (q : Vector VestaFp 5) : ¬ HasLane1Collision [q] := by
  rintro ⟨x, hx, y, hy, hne, _⟩
  simp only [List.mem_singleton] at hx hy
  exact hne (hx.trans hy.symm)

/-! ## `VestaFp.ofNat`, Tag, and Operator Injectivity -/

theorem vestaFp_natCast_eq_ofNat (n : Nat) : ((n : Nat) : VestaFp) = VestaFp.ofNat n := rfl

theorem vestaFp_ofNat_toNat_of_lt {n : Nat} (hn : n < Pasta.q) :
    (VestaFp.ofNat n).toNat = n := by
  rw [VestaFp.toNat_natCast, Nat.mod_eq_of_lt hn]

theorem vestaFp_ofNat_inj_of_lt {a b : Nat} (ha : a < Pasta.q) (hb : b < Pasta.q)
    (h : VestaFp.ofNat a = VestaFp.ofNat b) : a = b := by
  have h1 := congrArg VestaFp.toNat h
  rw [vestaFp_ofNat_toNat_of_lt ha, vestaFp_ofNat_toNat_of_lt hb] at h1
  exact h1

theorem vestaFp_ofNat_ne_of_lt {a b : Nat} (ha : a < Pasta.q) (hb : b < Pasta.q)
    (hne : a ≠ b) : VestaFp.ofNat a ≠ VestaFp.ofNat b :=
  fun h => hne (vestaFp_ofNat_inj_of_lt ha hb h)

theorem pow64_lt_pasta_q : 2 ^ 64 < Pasta.q := by decide

theorem pow248_lt_pasta_q : 2 ^ 248 < Pasta.q := by decide

theorem hundred_lt_pasta_q : 100 < Pasta.q := by decide

theorem u64_ofNat_inj {u1 u2 : UInt64}
    (h : VestaFp.ofNat u1.toNat = VestaFp.ofNat u2.toNat) : u1 = u2 := by
  have h1 : u1.toNat < Pasta.q := lt_trans u1.toNat_lt_size pow64_lt_pasta_q
  have h2 : u2.toNat < Pasta.q := lt_trans u2.toNat_lt_size pow64_lt_pasta_q
  exact UInt64.toNat_inj.mp (vestaFp_ofNat_inj_of_lt h1 h2 h)

theorem op1_code_lt (op : Op1) : op.code < Pasta.q := by
  have hlt : op.code < 100 := by cases op <;> decide
  exact lt_trans hlt hundred_lt_pasta_q

theorem op1_code_inj {o1 o2 : Op1} (h : o1.code = o2.code) : o1 = o2 := by
  cases o1 <;> cases o2 <;> simp [Op1.code] at h ⊢

theorem op1Ptr_inj {o1 o2 : Op1} (h : VM.op1Ptr o1 = VM.op1Ptr o2) : o1 = o2 := by
  have hh := congrArg Ptr.hash h
  exact op1_code_inj (vestaFp_ofNat_inj_of_lt (op1_code_lt o1) (op1_code_lt o2) hh)

theorem op2_code_lt (op : Op2) : op.code < Pasta.q := by
  have hlt : op.code < 100 := by cases op <;> decide
  exact lt_trans hlt hundred_lt_pasta_q

theorem op2_code_inj {o1 o2 : Op2} (h : o1.code = o2.code) : o1 = o2 := by
  cases o1 <;> cases o2 <;> simp [Op2.code] at h ⊢

theorem op2Ptr_inj {o1 o2 : Op2} (h : VM.op2Ptr o1 = VM.op2Ptr o2) : o1 = o2 := by
  have hh := congrArg Ptr.hash h
  exact op2_code_inj (vestaFp_ofNat_inj_of_lt (op2_code_lt o1) (op2_code_lt o2) hh)

/-! ### Canonical Tag `toNat` Values -/

private theorem tag_toNat_eq {n : Nat} (hn : n < 100) :
    (((n : Nat) : VestaFp)).toNat = n :=
  vestaFp_ofNat_toNat_of_lt (lt_trans hn hundred_lt_pasta_q)

@[simp, grind =] theorem tag_nil_toNat        : VM.Tag.nil.toNat = 0 := tag_toNat_eq (by omega)
@[simp, grind =] theorem tag_cons_toNat       : VM.Tag.cons.toNat = 1 := tag_toNat_eq (by omega)
@[simp, grind =] theorem tag_sym_toNat        : VM.Tag.sym.toNat = 2 := tag_toNat_eq (by omega)
@[simp, grind =] theorem tag_num_toNat        : VM.Tag.num.toNat = 3 := tag_toNat_eq (by omega)
@[simp, grind =] theorem tag_u64_toNat        : VM.Tag.u64.toNat = 4 := tag_toNat_eq (by omega)
@[simp, grind =] theorem tag_comm_toNat       : VM.Tag.comm.toNat = 5 := tag_toNat_eq (by omega)
@[simp, grind =] theorem tag_closure_toNat    : VM.Tag.closure.toNat = 6 := tag_toNat_eq (by omega)
@[simp, grind =] theorem tag_recClosure_toNat : VM.Tag.recClosure.toNat = 7 := tag_toNat_eq (by omega)
@[simp, grind =] theorem tag_envEmpty_toNat   : VM.Tag.envEmpty.toNat = 16 := tag_toNat_eq (by omega)
@[simp, grind =] theorem tag_envCons_toNat    : VM.Tag.envCons.toNat = 17 := tag_toNat_eq (by omega)
@[simp, grind =] theorem tag_pair_toNat       : VM.Tag.pair.toNat = 18 := tag_toNat_eq (by omega)
@[simp, grind =] theorem tag_op_toNat         : VM.Tag.op.toNat = 19 := tag_toNat_eq (by omega)
@[simp, grind =] theorem tag_lookupCtrl_toNat : VM.Tag.lookupCtrl.toNat = 24 := tag_toNat_eq (by omega)
@[simp, grind =] theorem tag_var_toNat        : VM.Tag.var.toNat = 32 := tag_toNat_eq (by omega)
@[simp, grind =] theorem tag_lam_toNat        : VM.Tag.lam.toNat = 33 := tag_toNat_eq (by omega)
@[simp, grind =] theorem tag_app_toNat        : VM.Tag.app.toNat = 34 := tag_toNat_eq (by omega)
@[simp, grind =] theorem tag_let_toNat        : VM.Tag.let_.toNat = 35 := tag_toNat_eq (by omega)
@[simp, grind =] theorem tag_letrec_toNat     : VM.Tag.letrec.toNat = 36 := tag_toNat_eq (by omega)
@[simp, grind =] theorem tag_ifExpr_toNat     : VM.Tag.ifExpr.toNat = 37 := tag_toNat_eq (by omega)
@[simp, grind =] theorem tag_unopExpr_toNat   : VM.Tag.unopExpr.toNat = 38 := tag_toNat_eq (by omega)
@[simp, grind =] theorem tag_binopExpr_toNat  : VM.Tag.binopExpr.toNat = 39 := tag_toNat_eq (by omega)
@[simp, grind =] theorem tag_outermost_toNat  : VM.Tag.outermost.toNat = 48 := tag_toNat_eq (by omega)
@[simp, grind =] theorem tag_terminal_toNat   : VM.Tag.terminal.toNat = 49 := tag_toNat_eq (by omega)
@[simp, grind =] theorem tag_error_toNat      : VM.Tag.error.toNat = 50 := tag_toNat_eq (by omega)
@[simp, grind =] theorem tag_lookupCont_toNat : VM.Tag.lookupCont.toNat = 51 := tag_toNat_eq (by omega)
@[simp, grind =] theorem tag_argCont_toNat    : VM.Tag.argCont.toNat = 52 := tag_toNat_eq (by omega)
@[simp, grind =] theorem tag_funcCont_toNat   : VM.Tag.funcCont.toNat = 53 := tag_toNat_eq (by omega)
@[simp, grind =] theorem tag_letCont_toNat    : VM.Tag.letCont.toNat = 54 := tag_toNat_eq (by omega)
@[simp, grind =] theorem tag_ifCont_toNat     : VM.Tag.ifCont.toNat = 55 := tag_toNat_eq (by omega)
@[simp, grind =] theorem tag_unopCont_toNat   : VM.Tag.unopCont.toNat = 56 := tag_toNat_eq (by omega)
@[simp, grind =] theorem tag_binop1Cont_toNat : VM.Tag.binop1Cont.toNat = 57 := tag_toNat_eq (by omega)
@[simp, grind =] theorem tag_binop2Cont_toNat : VM.Tag.binop2Cont.toNat = 58 := tag_toNat_eq (by omega)

/-- Small `VestaFp.ofNat` injectivity (`< 100`) for `grind` tag/opcode distinctness (`§4.2`). -/
@[grind →] theorem vestaFp_ofNat_eq_imp_nat_eq_lt100 {a b : Nat}
    (h : VestaFp.ofNat a = VestaFp.ofNat b) (ha : a < 100) (hb : b < 100) : a = b :=
  vestaFp_ofNat_inj_of_lt (lt_trans ha hundred_lt_pasta_q) (lt_trans hb hundred_lt_pasta_q) h

@[grind =] theorem tag_nil_eq        : VM.Tag.nil = VestaFp.ofNat 0 := rfl
@[grind =] theorem tag_cons_eq       : VM.Tag.cons = VestaFp.ofNat 1 := rfl
@[grind =] theorem tag_sym_eq        : VM.Tag.sym = VestaFp.ofNat 2 := rfl
@[grind =] theorem tag_num_eq        : VM.Tag.num = VestaFp.ofNat 3 := rfl
@[grind =] theorem tag_u64_eq        : VM.Tag.u64 = VestaFp.ofNat 4 := rfl
@[grind =] theorem tag_comm_eq       : VM.Tag.comm = VestaFp.ofNat 5 := rfl
@[grind =] theorem tag_closure_eq    : VM.Tag.closure = VestaFp.ofNat 6 := rfl
@[grind =] theorem tag_recClosure_eq : VM.Tag.recClosure = VestaFp.ofNat 7 := rfl
@[grind =] theorem tag_envEmpty_eq   : VM.Tag.envEmpty = VestaFp.ofNat 16 := rfl
@[grind =] theorem tag_envCons_eq    : VM.Tag.envCons = VestaFp.ofNat 17 := rfl
@[grind =] theorem tag_pair_eq       : VM.Tag.pair = VestaFp.ofNat 18 := rfl
@[grind =] theorem tag_op_eq         : VM.Tag.op = VestaFp.ofNat 19 := rfl
@[grind =] theorem tag_lookupCtrl_eq : VM.Tag.lookupCtrl = VestaFp.ofNat 24 := rfl
@[grind =] theorem tag_var_eq        : VM.Tag.var = VestaFp.ofNat 32 := rfl
@[grind =] theorem tag_lam_eq        : VM.Tag.lam = VestaFp.ofNat 33 := rfl
@[grind =] theorem tag_app_eq        : VM.Tag.app = VestaFp.ofNat 34 := rfl
@[grind =] theorem tag_let_eq        : VM.Tag.let_ = VestaFp.ofNat 35 := rfl
@[grind =] theorem tag_letrec_eq     : VM.Tag.letrec = VestaFp.ofNat 36 := rfl
@[grind =] theorem tag_ifExpr_eq     : VM.Tag.ifExpr = VestaFp.ofNat 37 := rfl
@[grind =] theorem tag_unopExpr_eq   : VM.Tag.unopExpr = VestaFp.ofNat 38 := rfl
@[grind =] theorem tag_binopExpr_eq  : VM.Tag.binopExpr = VestaFp.ofNat 39 := rfl
@[grind =] theorem tag_outermost_eq  : VM.Tag.outermost = VestaFp.ofNat 48 := rfl
@[grind =] theorem tag_terminal_eq   : VM.Tag.terminal = VestaFp.ofNat 49 := rfl
@[grind =] theorem tag_error_eq      : VM.Tag.error = VestaFp.ofNat 50 := rfl
@[grind =] theorem tag_lookupCont_eq : VM.Tag.lookupCont = VestaFp.ofNat 51 := rfl
@[grind =] theorem tag_argCont_eq    : VM.Tag.argCont = VestaFp.ofNat 52 := rfl
@[grind =] theorem tag_funcCont_eq   : VM.Tag.funcCont = VestaFp.ofNat 53 := rfl
@[grind =] theorem tag_letCont_eq    : VM.Tag.letCont = VestaFp.ofNat 54 := rfl
@[grind =] theorem tag_ifCont_eq     : VM.Tag.ifCont = VestaFp.ofNat 55 := rfl
@[grind =] theorem tag_unopCont_eq   : VM.Tag.unopCont = VestaFp.ofNat 56 := rfl
@[grind =] theorem tag_binop1Cont_eq : VM.Tag.binop1Cont = VestaFp.ofNat 57 := rfl
@[grind =] theorem tag_binop2Cont_eq : VM.Tag.binop2Cont = VestaFp.ofNat 58 := rfl

@[simp, grind =] theorem mkPair_tag (a b : Ptr VestaFp) : (mkPair a b).tag = VM.Tag.pair := rfl
@[simp, grind =] theorem mkPair_hash (a b : Ptr VestaFp) : (mkPair a b).hash = hashPair a b := rfl
@[simp, grind =] theorem nilPtr_tag : VM.nilPtr.tag = VM.Tag.nil := rfl
@[simp, grind =] theorem nilPtr_hash : VM.nilPtr.hash = 0 := rfl
@[simp, grind =] theorem envEmptyPtr_tag : VM.envEmptyPtr.tag = VM.Tag.envEmpty := rfl
@[simp, grind =] theorem envEmptyPtr_hash : VM.envEmptyPtr.hash = 0 := rfl
@[simp, grind =] theorem outermostPtr_tag : VM.outermostPtr.tag = VM.Tag.outermost := rfl
@[simp, grind =] theorem outermostPtr_hash : VM.outermostPtr.hash = 0 := rfl
@[simp, grind =] theorem terminalPtr_tag : VM.terminalPtr.tag = VM.Tag.terminal := rfl
@[simp, grind =] theorem terminalPtr_hash : VM.terminalPtr.hash = 0 := rfl
@[simp, grind =] theorem errorContPtr_tag : VM.errorContPtr.tag = VM.Tag.error := rfl
@[simp, grind =] theorem errorContPtr_hash : VM.errorContPtr.hash = 0 := rfl
@[simp, grind =] theorem op1Ptr_tag (op : Op1) : (VM.op1Ptr op).tag = VM.Tag.op := rfl
@[simp, grind =] theorem op1Ptr_hash (op : Op1) : (VM.op1Ptr op).hash = VestaFp.ofNat op.code := rfl
@[simp, grind =] theorem op2Ptr_tag (op : Op2) : (VM.op2Ptr op).tag = VM.Tag.op := rfl
@[simp, grind =] theorem op2Ptr_hash (op : Op2) : (VM.op2Ptr op).hash = VestaFp.ofNat op.code := rfl

/-! ## Primitive Poseidon Collision Extraction -/

/-- Equal `hashPair` digests imply either identical child pointers or a lane-1 collision between
their two `pairPermInput` queries. -/
theorem hashPair_eq_imp_eq_or_collision {a1 b1 a2 b2 : Ptr VestaFp}
    (h : hashPair a1 b1 = hashPair a2 b2) :
    (a1 = a2 ∧ b1 = b2) ∨ HasLane1Collision [pairPermInput a1 b1, pairPermInput a2 b2] := by
  by_cases heq : a1 = a2 ∧ b1 = b2
  · exact Or.inl heq
  · unfold hashPair poseidonHashPtrs poseidonHash4 at h
    refine Or.inr ⟨pairPermInput a1 b1, by simp, pairPermInput a2 b2, by simp, ?_, h⟩
    intro hvec
    apply heq
    have h1 : a1.tag = a2.tag := congrArg (fun v : Vector VestaFp 5 => v[1]) hvec
    have h2 : a1.hash = a2.hash := congrArg (fun v : Vector VestaFp 5 => v[2]) hvec
    have h3 : b1.tag = b2.tag := congrArg (fun v : Vector VestaFp 5 => v[3]) hvec
    have h4 : b1.hash = b2.hash := congrArg (fun v : Vector VestaFp 5 => v[4]) hvec
    cases a1; cases a2; cases b1; cases b2
    simp only at h1 h2 h3 h4
    subst h1; subst h2; subst h3; subst h4
    exact ⟨rfl, rfl⟩

/-- `@[grind →]` trigger for `hashPair` collision inversion (`§4.2`). -/
@[grind →] theorem hashPair_inj_or_col {a1 b1 a2 b2 : Ptr VestaFp}
    (h : hashPair a1 b1 = hashPair a2 b2) :
    (a1 = a2 ∧ b1 = b2) ∨ HasLane1Collision [pairPermInput a1 b1, pairPermInput a2 b2] :=
  hashPair_eq_imp_eq_or_collision h

/-- Equal `mkPair` pointers imply either identical child pointers or a lane-1 collision between
their two `pairPermInput` queries. -/
theorem mkPair_eq_imp_eq_or_collision {a1 b1 a2 b2 : Ptr VestaFp}
    (h : mkPair a1 b1 = mkPair a2 b2) :
    (a1 = a2 ∧ b1 = b2) ∨ HasLane1Collision [pairPermInput a1 b1, pairPermInput a2 b2] := by
  unfold mkPair at h
  injection h with _ hh
  exact hashPair_eq_imp_eq_or_collision hh

/-- `@[grind →]` trigger for `mkPair` collision inversion (`§4.2`). -/
@[grind →] theorem mkPair_inj_or_col {a1 b1 a2 b2 : Ptr VestaFp}
    (h : mkPair a1 b1 = mkPair a2 b2) :
    (a1 = a2 ∧ b1 = b2) ∨ HasLane1Collision [pairPermInput a1 b1, pairPermInput a2 b2] :=
  mkPair_eq_imp_eq_or_collision h

/-- Equal `poseidonCommHash` digests imply either identical `(secret, payload)` or a lane-1
collision between their two `commPermInput` queries. -/
theorem poseidonCommHash_eq_imp_eq_or_collision {s1 s2 : VestaFp} {p1 p2 : Ptr VestaFp}
    (h : poseidonCommHash s1 p1 = poseidonCommHash s2 p2) :
    (s1 = s2 ∧ p1 = p2) ∨ HasLane1Collision [commPermInput s1 p1, commPermInput s2 p2] := by
  by_cases heq : s1 = s2 ∧ p1 = p2
  · exact Or.inl heq
  · unfold poseidonCommHash at h
    refine Or.inr ⟨commPermInput s1 p1, by simp, commPermInput s2 p2, by simp, ?_, h⟩
    intro hvec
    apply heq
    have h1 : s1 = s2 := congrArg (fun v : Vector VestaFp 5 => v[1]) hvec
    have h2 : p1.tag = p2.tag := congrArg (fun v : Vector VestaFp 5 => v[2]) hvec
    have h3 : p1.hash = p2.hash := congrArg (fun v : Vector VestaFp 5 => v[3]) hvec
    cases p1; cases p2
    simp only at h2 h3
    subst h1; subst h2; subst h3
    exact ⟨rfl, rfl⟩

/-- `@[grind →]` trigger for `poseidonCommHash` collision inversion (`§4.2`). -/
@[grind →] theorem poseidonCommHash_inj_or_col {s1 s2 : VestaFp} {p1 p2 : Ptr VestaFp}
    (h : poseidonCommHash s1 p1 = poseidonCommHash s2 p2) :
    (s1 = s2 ∧ p1 = p2) ∨ HasLane1Collision [commPermInput s1 p1, commPermInput s2 p2] :=
  poseidonCommHash_eq_imp_eq_or_collision h

/-- Equal `hashSymStep` outputs imply either identical `(acc, block)` or a lane-1 collision
between their two `symPermInput` queries. -/
theorem hashSymStep_eq_imp_eq_or_collision {acc1 acc2 : VestaFp} {b1 b2 : Vector VestaFp 3}
    (h : hashSymStep acc1 b1 = hashSymStep acc2 b2) :
    (acc1 = acc2 ∧ b1 = b2) ∨ HasLane1Collision [symPermInput acc1 b1, symPermInput acc2 b2] := by
  by_cases heq : acc1 = acc2 ∧ b1 = b2
  · exact Or.inl heq
  · unfold hashSymStep at h
    refine Or.inr ⟨symPermInput acc1 b1, by simp, symPermInput acc2 b2, by simp, ?_, h⟩
    intro hvec
    apply heq
    have h1 : acc1 = acc2 := congrArg (fun v : Vector VestaFp 5 => v[1]) hvec
    have h2 : b1[0] = b2[0] := congrArg (fun v : Vector VestaFp 5 => v[2]) hvec
    have h3 : b1[1] = b2[1] := congrArg (fun v : Vector VestaFp 5 => v[3]) hvec
    have h4 : b1[2] = b2[2] := congrArg (fun v : Vector VestaFp 5 => v[4]) hvec
    refine ⟨h1, ?_⟩
    ext i hi
    match i with
    | 0 => exact h2
    | 1 => exact h3
    | 2 => exact h4

/-! ## Symbol Byte/Limb/Block Encoding and `hashSym` Injectivity -/

theorem bytesToNatLE_lt (bs : List UInt8) : bytesToNatLE bs < 256 ^ bs.length := by
  induction bs with
  | nil => simp [bytesToNatLE]
  | cons b rest ih =>
    simp only [bytesToNatLE, List.length_cons, Nat.pow_succ]
    have hb : b.toNat < 256 := b.toNat_lt_size
    omega

theorem bytesToNatLE_inj_of_length_eq {bs1 bs2 : List UInt8}
    (hlen : bs1.length = bs2.length) (h : bytesToNatLE bs1 = bytesToNatLE bs2) :
    bs1 = bs2 := by
  induction bs1 generalizing bs2 with
  | nil =>
    cases bs2 with
    | nil => rfl
    | cons _ _ => simp at hlen
  | cons b1 r1 ih =>
    cases bs2 with
    | nil => simp at hlen
    | cons b2 r2 =>
      simp only [bytesToNatLE] at h
      have hb1 : b1.toNat < 256 := b1.toNat_lt_size
      have hb2 : b2.toNat < 256 := b2.toNat_lt_size
      have hbeq : b1 = b2 := UInt8.toNat_inj.mp (by omega)
      have hreq : bytesToNatLE r1 = bytesToNatLE r2 := by omega
      have hlen' : r1.length = r2.length := by simpa using hlen
      rw [hbeq, ih hlen' hreq]

theorem chunkList_length_eq_of_length_eq {α : Type} {k : Nat} (hk : 0 < k)
    {xs ys : List α} (hlen : xs.length = ys.length) :
    (chunkList k hk xs).length = (chunkList k hk ys).length := by
  induction h : xs.length using Nat.strongRecOn generalizing xs ys with
  | ind n ih =>
    cases xs with
    | nil =>
      cases ys with
      | nil => rfl
      | cons _ _ => simp at hlen
    | cons x xs' =>
      cases ys with
      | nil => simp at hlen
      | cons y ys' =>
        rw [chunkList, chunkList]
        simp only [List.length_cons]
        have hdrop_len : ((x :: xs').drop k).length = ((y :: ys').drop k).length := by
          simp [List.length_drop, hlen]
        have hlt : ((x :: xs').drop k).length < n := by
          simp [List.length_drop] at h ⊢
          omega
        congr 1
        exact ih _ hlt hdrop_len rfl

theorem chunkList_map_bytesToNatLE_inj {k : Nat} (hk : 0 < k) (hk31 : k ≤ 31)
    {xs ys : List UInt8} (hlen : xs.length = ys.length)
    (h : (chunkList k hk xs).map (fun c => VestaFp.ofNat (bytesToNatLE c)) =
         (chunkList k hk ys).map (fun c => VestaFp.ofNat (bytesToNatLE c))) :
    xs = ys := by
  induction hn : xs.length using Nat.strongRecOn generalizing xs ys with
  | ind n ih =>
    cases xs with
    | nil =>
      cases ys with
      | nil => rfl
      | cons _ _ => simp at hlen
    | cons x xs' =>
      cases ys with
      | nil => simp at hlen
      | cons y ys' =>
        rw [chunkList, chunkList] at h
        simp only [List.map_cons, List.cons.injEq] at h
        obtain ⟨hhead, htail⟩ := h
        have htake_len_x : ((x :: xs').take k).length ≤ 31 := by
          simp only [List.length_take]
          omega
        have htake_len_y : ((y :: ys').take k).length ≤ 31 := by
          simp only [List.length_take]
          omega
        have hx_lt : bytesToNatLE ((x :: xs').take k) < Pasta.q := by
          have h1 := bytesToNatLE_lt ((x :: xs').take k)
          have h2 : 256 ^ ((x :: xs').take k).length ≤ 256 ^ 31 :=
            Nat.pow_le_pow_right (by omega) htake_len_x
          have h3 : 256 ^ 31 = 2 ^ 248 := by decide
          exact lt_trans (lt_of_lt_of_le h1 (h3 ▸ h2)) pow248_lt_pasta_q
        have hy_lt : bytesToNatLE ((y :: ys').take k) < Pasta.q := by
          have h1 := bytesToNatLE_lt ((y :: ys').take k)
          have h2 : 256 ^ ((y :: ys').take k).length ≤ 256 ^ 31 :=
            Nat.pow_le_pow_right (by omega) htake_len_y
          have h3 : 256 ^ 31 = 2 ^ 248 := by decide
          exact lt_trans (lt_of_lt_of_le h1 (h3 ▸ h2)) pow248_lt_pasta_q
        have hnat_eq : bytesToNatLE ((x :: xs').take k) = bytesToNatLE ((y :: ys').take k) :=
          vestaFp_ofNat_inj_of_lt hx_lt hy_lt hhead
        have htake_len_eq : ((x :: xs').take k).length = ((y :: ys').take k).length := by
          simp [List.length_take, hlen]
        have htake_eq : (x :: xs').take k = (y :: ys').take k :=
          bytesToNatLE_inj_of_length_eq htake_len_eq hnat_eq
        have hdrop_len_eq : ((x :: xs').drop k).length = ((y :: ys').drop k).length := by
          simp [List.length_drop, hlen]
        have hdrop_lt : ((x :: xs').drop k).length < n := by
          simp [List.length_drop] at hn ⊢
          omega
        have hdrop_eq : (x :: xs').drop k = (y :: ys').drop k :=
          ih _ hdrop_lt hdrop_len_eq htail rfl
        rw [← List.take_append_drop k (x :: xs'), ← List.take_append_drop k (y :: ys'),
          htake_eq, hdrop_eq]

theorem limbsToBlocks_inj_of_length_eq {l1 l2 : List VestaFp}
    (hlen : l1.length = l2.length) (h : limbsToBlocks l1 = limbsToBlocks l2) :
    l1 = l2 := by
  induction hn : l1.length using Nat.strongRecOn generalizing l1 l2 with
  | ind n ih =>
    match l1, l2 with
    | [], [] => rfl
    | [a1], [a2] =>
      simp only [limbsToBlocks, List.cons.injEq, and_true] at h
      have ha : a1 = a2 := congrArg (fun v : Vector VestaFp 3 => v[0]) h
      rw [ha]
    | [a1, b1], [a2, b2] =>
      simp only [limbsToBlocks, List.cons.injEq, and_true] at h
      have ha : a1 = a2 := congrArg (fun v : Vector VestaFp 3 => v[0]) h
      have hb : b1 = b2 := congrArg (fun v : Vector VestaFp 3 => v[1]) h
      rw [ha, hb]
    | a1 :: b1 :: c1 :: r1, a2 :: b2 :: c2 :: r2 =>
      simp only [limbsToBlocks, List.cons.injEq] at h
      obtain ⟨hblk, hrest⟩ := h
      have ha : a1 = a2 := congrArg (fun v : Vector VestaFp 3 => v[0]) hblk
      have hb : b1 = b2 := congrArg (fun v : Vector VestaFp 3 => v[1]) hblk
      have hc : c1 = c2 := congrArg (fun v : Vector VestaFp 3 => v[2]) hblk
      have hlen' : r1.length = r2.length := by simpa using hlen
      have hlt : r1.length < n := by simp at hn; omega
      have hr : r1 = r2 := ih _ hlt hlen' hrest rfl
      rw [ha, hb, hc, hr]
    | [], _ :: _ | _ :: _, []
    | [_], _ :: _ :: _ | _ :: _ :: _, [_]
    | [_, _], _ :: _ :: _ :: _ | _ :: _ :: _ :: _, [_, _] =>
      simp at hlen

/-- Explicit list of width-5 Poseidon queries executed by `bs.foldl hashSymStep acc`. -/
def symFoldQueries (acc : VestaFp) : List (Vector VestaFp 3) → List (Vector VestaFp 5)
  | [] => []
  | b :: bs => symPermInput acc b :: symFoldQueries (hashSymStep acc b) bs

theorem symFoldQueries_append (acc : VestaFp) (bs1 bs2 : List (Vector VestaFp 3)) :
    symFoldQueries acc (bs1 ++ bs2) =
      symFoldQueries acc bs1 ++ symFoldQueries (bs1.foldl hashSymStep acc) bs2 := by
  induction bs1 generalizing acc with
  | nil => rfl
  | cons b bs1 ih =>
    simp only [List.cons_append, symFoldQueries, List.foldl_cons, ih]

theorem allActiveDomainTags_symFoldQueries (acc : VestaFp) (bs : List (Vector VestaFp 3)) :
    AllActiveDomainTags (symFoldQueries acc bs) := by
  induction bs generalizing acc with
  | nil => exact allActiveDomainTags_nil
  | cons b bs ih => exact allActiveDomainTags_cons (isActiveDomainTag_sym acc b) (ih _)

/-- Explicit list of width-5 Poseidon queries executed by `hashSym s`. -/
def symQueries (s : String) : List (Vector VestaFp 5) :=
  let acc0 := VestaFp.ofNat s.utf8ByteSize
  match limbsToBlocks (symToLimbs s) with
  | [] => [symPermInput acc0 #v[0, 0, 0]]
  | blocks => symFoldQueries acc0 blocks

theorem allActiveDomainTags_symQueries (s : String) :
    AllActiveDomainTags (symQueries s) := by
  unfold symQueries
  cases limbsToBlocks (symToLimbs s) with
  | nil => exact allActiveDomainTags_cons (isActiveDomainTag_sym _ _) allActiveDomainTags_nil
  | cons b bs => exact allActiveDomainTags_symFoldQueries _ (b :: bs)

private theorem foldl_hashSymStep_eq_imp_eq_or_collision
    {acc1 acc2 : VestaFp} {bs1 bs2 : List (Vector VestaFp 3)}
    (hlen : bs1.length = bs2.length)
    (h : bs1.foldl hashSymStep acc1 = bs2.foldl hashSymStep acc2) :
    (acc1 = acc2 ∧ bs1 = bs2) ∨
      HasLane1Collision (symFoldQueries acc1 bs1 ++ symFoldQueries acc2 bs2) := by
  induction bs1 using List.reverseRecOn generalizing bs2 with
  | nil =>
    cases bs2 with
    | nil => exact Or.inl ⟨h, rfl⟩
    | cons _ _ => simp at hlen
  | append_singleton init1 last1 ih =>
    cases bs2 using List.reverseRecOn with
    | nil => simp at hlen
    | append_singleton init2 last2 =>
      simp only [List.foldl_append, List.foldl_cons, List.foldl_nil] at h
      rcases hashSymStep_eq_imp_eq_or_collision h with ⟨hacc, hlast⟩ | hcol
      · have hlen' : init1.length = init2.length := by simpa using hlen
        rcases ih hlen' hacc with ⟨hacc0, hinit⟩ | hcol
        · exact Or.inl ⟨hacc0, by rw [hinit, hlast]⟩
        · refine Or.inr (hcol.mono fun q hq => ?_)
          rw [symFoldQueries_append, symFoldQueries_append]
          simp only [List.mem_append] at hq ⊢
          rcases hq with h1 | h2
          · exact Or.inl (Or.inl h1)
          · exact Or.inr (Or.inl h2)
      · refine Or.inr (HasLane1Collision.of_two ?_ ?_ hcol)
        · simp [symFoldQueries_append, symFoldQueries]
        · simp [symFoldQueries_append, symFoldQueries]

private theorem byteArray_toList_loop_eq (bs : ByteArray) (i : Nat) (r : List UInt8) :
    ByteArray.toList.loop bs i r = r.reverse ++ bs.data.toList.drop i := by
  induction hn : bs.size - i generalizing i r with
  | zero =>
    rw [ByteArray.toList.loop.eq_1]
    have hge : ¬ i < bs.size := by omega
    simp only [hge, ↓reduceIte]
    have hle : bs.data.toList.length ≤ i := by
      have hs : bs.data.size = bs.size := rfl
      rw [Array.length_toList, hs]
      omega
    rw [List.drop_eq_nil_of_le hle, List.append_nil]
  | succ k ih =>
    rw [ByteArray.toList.loop.eq_1]
    have hlt : i < bs.size := by omega
    simp only [hlt, ↓reduceIte]
    rw [ih (i + 1) (bs.get! i :: r) (by omega)]
    simp only [List.reverse_cons, List.append_assoc, List.singleton_append]
    congr 1
    have hlt' : i < bs.data.toList.length := by
      have hs : bs.data.size = bs.size := rfl
      rw [Array.length_toList, hs]; exact hlt
    have hget : bs.get! i = bs.data.toList[i]'hlt' := by
      have hlt_data : i < bs.data.size := hlt
      change bs.data[i]! = bs.data.toList[i]'hlt'
      rw [getElem!_pos bs.data i hlt_data, Array.getElem_toList]
    rw [hget, List.cons_getElem_drop_succ]

private theorem byteArray_toList_eq (bs : ByteArray) :
    bs.toList = bs.data.toList := by
  unfold ByteArray.toList
  rw [byteArray_toList_loop_eq]
  simp

private theorem string_toUTF8_toList_length (s : String) :
    s.toUTF8.toList.length = s.utf8ByteSize := by
  change s.toByteArray.toList.length = s.utf8ByteSize
  rw [byteArray_toList_eq, Array.length_toList]
  exact String.size_toByteArray

private theorem string_eq_of_toUTF8_toList_eq {s1 s2 : String}
    (h : s1.toUTF8.toList = s2.toUTF8.toList) : s1 = s2 := by
  change s1.toByteArray.toList = s2.toByteArray.toList at h
  rw [byteArray_toList_eq, byteArray_toList_eq] at h
  have hba : s1.toByteArray = s2.toByteArray := by
    cases h1 : s1.toByteArray with
    | mk d1 =>
      cases h2 : s2.toByteArray with
      | mk d2 =>
        rw [h1, h2] at h
        exact congrArg ByteArray.mk (Array.toList_inj.mp h)
  exact String.toByteArray_inj.mp hba

private theorem chunkList_31_eq_nil_iff (xs : List UInt8) :
    chunkList 31 (by omega) xs = [] ↔ xs = [] := by
  cases xs with
  | nil => simp [chunkList]
  | cons x xs' => simp [chunkList]

private theorem limbsToBlocks_eq_nil_iff (l : List VestaFp) :
    limbsToBlocks l = [] ↔ l = [] := by
  match l with
  | [] => simp [limbsToBlocks]
  | [_] => simp [limbsToBlocks]
  | [_, _] => simp [limbsToBlocks]
  | _ :: _ :: _ :: _ => simp [limbsToBlocks]

private theorem symToLimbs_length_le_3_of_le_93 {s : String} (h : s.utf8ByteSize ≤ 93) :
    (symToLimbs s).length ≤ 3 := by
  unfold symToLimbs
  rw [List.length_map]
  have hlen : s.toUTF8.toList.length ≤ 93 := by rw [string_toUTF8_toList_length]; exact h
  generalize s.toUTF8.toList = bs at hlen
  cases bs with
  | nil => simp [chunkList]
  | cons b1 r1 =>
    rw [chunkList]
    simp only [List.length_cons] at hlen ⊢
    have hr1 : ((b1 :: r1).drop 31).length ≤ 62 := by simp [List.length_drop]; omega
    cases hd1 : (b1 :: r1).drop 31 with
    | nil => simp [chunkList]
    | cons b2 r2 =>
      rw [chunkList]
      rw [hd1] at hr1
      simp only [List.length_cons] at hr1 ⊢
      have hr2 : ((b2 :: r2).drop 31).length ≤ 31 := by simp [List.length_drop]; omega
      cases hd2 : (b2 :: r2).drop 31 with
      | nil => simp [chunkList]
      | cons b3 r3 =>
        rw [chunkList]
        rw [hd2] at hr2
        simp only [List.length_cons] at hr2 ⊢
        have hr3 : ((b3 :: r3).drop 31).length = 0 := by simp [List.length_drop]; omega
        have hd3 : (b3 :: r3).drop 31 = [] := List.eq_nil_of_length_eq_zero hr3
        rw [hd3]
        simp [chunkList]

private theorem limbsToBlocks_length_eq_one_of_pos_le_3 {l : List VestaFp}
    (hne : l ≠ []) (hle : l.length ≤ 3) :
    (limbsToBlocks l).length = 1 := by
  match l with
  | [] => exact absurd rfl hne
  | [_] => simp [limbsToBlocks]
  | [_, _] => simp [limbsToBlocks]
  | [_, _, _] => simp [limbsToBlocks]
  | _ :: _ :: _ :: _ :: _ => simp at hle; omega

/-- Equal `hashSym` digests for two strings with the same number of 3-limb blocks (and byte length
`< Pasta.q`) imply either string equality or a lane-1 collision among `symQueries s1 ++ symQueries s2`. -/
theorem hashSym_eq_imp_eq_or_collision_of_same_blocks {s1 s2 : String}
    (h1 : s1.utf8ByteSize < Pasta.q) (h2 : s2.utf8ByteSize < Pasta.q)
    (hblks : (limbsToBlocks (symToLimbs s1)).length = (limbsToBlocks (symToLimbs s2)).length)
    (h : hashSym s1 = hashSym s2) :
    s1 = s2 ∨ HasLane1Collision (symQueries s1 ++ symQueries s2) := by
  unfold hashSym at h
  cases hb1 : limbsToBlocks (symToLimbs s1) with
  | nil =>
    rw [hb1] at hblks
    have hb2 : limbsToBlocks (symToLimbs s2) = [] :=
      List.eq_nil_of_length_eq_zero (by simpa using hblks.symm)
    have hl1 : symToLimbs s1 = [] := (limbsToBlocks_eq_nil_iff _).mp hb1
    have hl2 : symToLimbs s2 = [] := (limbsToBlocks_eq_nil_iff _).mp hb2
    have hc1 : chunkList 31 (by omega) s1.toUTF8.toList = [] := by
      simpa [symToLimbs] using hl1
    have hc2 : chunkList 31 (by omega) s2.toUTF8.toList = [] := by
      simpa [symToLimbs] using hl2
    have hu1 : s1.toUTF8.toList = [] := (chunkList_31_eq_nil_iff _).mp hc1
    have hu2 : s2.toUTF8.toList = [] := (chunkList_31_eq_nil_iff _).mp hc2
    exact Or.inl (string_eq_of_toUTF8_toList_eq (hu1.trans hu2.symm))
  | cons b1 bs1 =>
    cases hb2 : limbsToBlocks (symToLimbs s2) with
    | nil =>
      rw [hb1, hb2] at hblks
      simp at hblks
    | cons b2 bs2 =>
      rw [hb1, hb2] at h hblks
      rcases foldl_hashSymStep_eq_imp_eq_or_collision hblks h with ⟨hacc, hbeq⟩ | hcol
      · have hsz : s1.utf8ByteSize = s2.utf8ByteSize :=
          vestaFp_ofNat_inj_of_lt h1 h2 hacc
        have hbytes_len : s1.toUTF8.toList.length = s2.toUTF8.toList.length := by
          rw [string_toUTF8_toList_length, string_toUTF8_toList_length, hsz]
        have hlimbs_len : (symToLimbs s1).length = (symToLimbs s2).length := by
          simp only [symToLimbs, List.length_map]
          exact chunkList_length_eq_of_length_eq (by omega) hbytes_len
        have hlimbs_eq : symToLimbs s1 = symToLimbs s2 :=
          limbsToBlocks_inj_of_length_eq hlimbs_len (by rw [hb1, hb2, hbeq])
        have hbytes_eq : s1.toUTF8.toList = s2.toUTF8.toList :=
          chunkList_map_bytesToNatLE_inj (by omega) (by omega) hbytes_len hlimbs_eq
        exact Or.inl (string_eq_of_toUTF8_toList_eq hbytes_eq)
      · exact Or.inr (by unfold symQueries; rw [hb1, hb2]; exact hcol)

/-- Equal `hashSym` digests for any two single-block symbols (`utf8ByteSize ≤ 93`) imply either
string equality or a lane-1 collision among `symQueries s1 ++ symQueries s2` (with no
equal-block-count assumption). -/
theorem hashSym_eq_imp_eq_or_collision {s1 s2 : String}
    (h1 : s1.utf8ByteSize ≤ 93) (h2 : s2.utf8ByteSize ≤ 93)
    (h : hashSym s1 = hashSym s2) :
    s1 = s2 ∨ HasLane1Collision (symQueries s1 ++ symQueries s2) := by
  have h1q : s1.utf8ByteSize < Pasta.q := lt_trans (by omega : s1.utf8ByteSize < 100) hundred_lt_pasta_q
  have h2q : s2.utf8ByteSize < Pasta.q := lt_trans (by omega : s2.utf8ByteSize < 100) hundred_lt_pasta_q
  by_cases hz1 : s1.utf8ByteSize = 0
  · by_cases hz2 : s2.utf8ByteSize = 0
    · have hu1 : s1.toUTF8.toList = [] :=
        List.eq_nil_of_length_eq_zero (by rw [string_toUTF8_toList_length, hz1])
      have hu2 : s2.toUTF8.toList = [] :=
        List.eq_nil_of_length_eq_zero (by rw [string_toUTF8_toList_length, hz2])
      exact Or.inl (string_eq_of_toUTF8_toList_eq (hu1.trans hu2.symm))
    · have hb1 : limbsToBlocks (symToLimbs s1) = [] := by
        have hu1 : s1.toUTF8.toList = [] :=
          List.eq_nil_of_length_eq_zero (by rw [string_toUTF8_toList_length, hz1])
        unfold symToLimbs
        rw [hu1]
        simp [chunkList, limbsToBlocks]
      have hl2_ne : symToLimbs s2 ≠ [] := by
        intro hemp
        have hc2 : chunkList 31 (by omega) s2.toUTF8.toList = [] := by
          simpa [symToLimbs] using hemp
        have hu2 : s2.toUTF8.toList = [] := (chunkList_31_eq_nil_iff _).mp hc2
        have hlen := string_toUTF8_toList_length s2
        rw [hu2] at hlen
        exact hz2 hlen.symm
      have hb2_len : (limbsToBlocks (symToLimbs s2)).length = 1 :=
        limbsToBlocks_length_eq_one_of_pos_le_3 hl2_ne (symToLimbs_length_le_3_of_le_93 h2)
      cases hb2 : limbsToBlocks (symToLimbs s2) with
      | nil => rw [hb2] at hb2_len; simp at hb2_len
      | cons b2 bs2 =>
        rw [hb2] at hb2_len
        have hbs2 : bs2 = [] := List.eq_nil_of_length_eq_zero (by simpa using hb2_len)
        subst hbs2
        unfold hashSym at h
        rw [hb1, hb2] at h
        simp only [List.foldl_cons, List.foldl_nil] at h
        rcases hashSymStep_eq_imp_eq_or_collision h with ⟨hacc, _⟩ | hcol
        · exfalso
          exact hz2 ((vestaFp_ofNat_inj_of_lt h1q h2q hacc).symm.trans hz1)
        · exact Or.inr (by unfold symQueries; rw [hb1, hb2]; simpa [symFoldQueries] using hcol)
  · by_cases hz2 : s2.utf8ByteSize = 0
    · have hb2 : limbsToBlocks (symToLimbs s2) = [] := by
        have hu2 : s2.toUTF8.toList = [] :=
          List.eq_nil_of_length_eq_zero (by rw [string_toUTF8_toList_length, hz2])
        unfold symToLimbs
        rw [hu2]
        simp [chunkList, limbsToBlocks]
      have hl1_ne : symToLimbs s1 ≠ [] := by
        intro hemp
        have hc1 : chunkList 31 (by omega) s1.toUTF8.toList = [] := by
          simpa [symToLimbs] using hemp
        have hu1 : s1.toUTF8.toList = [] := (chunkList_31_eq_nil_iff _).mp hc1
        have hlen := string_toUTF8_toList_length s1
        rw [hu1] at hlen
        exact hz1 hlen.symm
      have hb1_len : (limbsToBlocks (symToLimbs s1)).length = 1 :=
        limbsToBlocks_length_eq_one_of_pos_le_3 hl1_ne (symToLimbs_length_le_3_of_le_93 h1)
      cases hb1 : limbsToBlocks (symToLimbs s1) with
      | nil => rw [hb1] at hb1_len; simp at hb1_len
      | cons b1 bs1 =>
        rw [hb1] at hb1_len
        have hbs1 : bs1 = [] := List.eq_nil_of_length_eq_zero (by simpa using hb1_len)
        subst hbs1
        unfold hashSym at h
        rw [hb1, hb2] at h
        simp only [List.foldl_cons, List.foldl_nil] at h
        rcases hashSymStep_eq_imp_eq_or_collision h with ⟨hacc, _⟩ | hcol
        · exfalso
          exact hz1 ((vestaFp_ofNat_inj_of_lt h1q h2q hacc).trans hz2)
        · exact Or.inr (by unfold symQueries; rw [hb1, hb2]; simpa [symFoldQueries] using hcol)
    · have hl1_ne : symToLimbs s1 ≠ [] := by
        intro hemp
        have hc1 : chunkList 31 (by omega) s1.toUTF8.toList = [] := by
          simpa [symToLimbs] using hemp
        have hu1 : s1.toUTF8.toList = [] := (chunkList_31_eq_nil_iff _).mp hc1
        have hlen := string_toUTF8_toList_length s1
        rw [hu1] at hlen
        exact hz1 hlen.symm
      have hl2_ne : symToLimbs s2 ≠ [] := by
        intro hemp
        have hc2 : chunkList 31 (by omega) s2.toUTF8.toList = [] := by
          simpa [symToLimbs] using hemp
        have hu2 : s2.toUTF8.toList = [] := (chunkList_31_eq_nil_iff _).mp hc2
        have hlen := string_toUTF8_toList_length s2
        rw [hu2] at hlen
        exact hz2 hlen.symm
      have hb1_len := limbsToBlocks_length_eq_one_of_pos_le_3 hl1_ne (symToLimbs_length_le_3_of_le_93 h1)
      have hb2_len := limbsToBlocks_length_eq_one_of_pos_le_3 hl2_ne (symToLimbs_length_le_3_of_le_93 h2)
      exact hashSym_eq_imp_eq_or_collision_of_same_blocks h1q h2q (hb1_len.trans hb2_len.symm) h

/-! ## Well-Formedness and Short-Symbol Predicates for CEK Structures -/

/-- Structural well-formedness of CEK `Control`. -/
def Control.WellFormed : Control → Prop
  | .expr e => Expr.WellFormed e
  | .lookup idx => idx < Pasta.q

/-- Structural well-formedness of CEK `Cont`. -/
def Cont.WellFormed : Cont → Prop
  | .outermost => True
  | .terminal => True
  | .error => True
  | .lookup savedEnv k => EnvWellFormed savedEnv ∧ Cont.WellFormed k
  | .arg argE savedEnv k => Expr.WellFormed argE ∧ EnvWellFormed savedEnv ∧ Cont.WellFormed k
  | .func fnVal k => Val.WellFormed fnVal ∧ Cont.WellFormed k
  | .let_ body savedEnv k => Expr.WellFormed body ∧ EnvWellFormed savedEnv ∧ Cont.WellFormed k
  | .if_ t e savedEnv k =>
      Expr.WellFormed t ∧ Expr.WellFormed e ∧ EnvWellFormed savedEnv ∧ Cont.WellFormed k
  | .unop _ k => Cont.WellFormed k
  | .binop1 _ a2 savedEnv k => Expr.WellFormed a2 ∧ EnvWellFormed savedEnv ∧ Cont.WellFormed k
  | .binop2 _ v1 k => Val.WellFormed v1 ∧ Cont.WellFormed k

/-- Structural well-formedness of CEK `State`. -/
def State.WellFormed (s : State) : Prop :=
  Control.WellFormed s.control ∧ EnvWellFormed s.env ∧ Cont.WellFormed s.cont

mutual
  /-- Every `Val.sym name` in `e` fits in a single `hashSym` block (`name.utf8ByteSize ≤ 93`). -/
  def Expr.ShortSyms : Expr → Prop
    | .val v => Val.ShortSyms v
    | .var _ => True
    | .lam body => Expr.ShortSyms body
    | .app fn arg => Expr.ShortSyms fn ∧ Expr.ShortSyms arg
    | .let_ rhs body => Expr.ShortSyms rhs ∧ Expr.ShortSyms body
    | .letrec fnBody body => Expr.ShortSyms fnBody ∧ Expr.ShortSyms body
    | .if_ c t e => Expr.ShortSyms c ∧ Expr.ShortSyms t ∧ Expr.ShortSyms e
    | .unop _ arg => Expr.ShortSyms arg
    | .binop _ a1 a2 => Expr.ShortSyms a1 ∧ Expr.ShortSyms a2

  /-- Every `Val.sym name` in `v` fits in a single `hashSym` block (`name.utf8ByteSize ≤ 93`). -/
  def Val.ShortSyms : Val → Prop
    | .nil => True
    | .sym name => name.utf8ByteSize ≤ 93
    | .num _ => True
    | .u64 _ => True
    | .comm _ => True
    | .cons a d => Val.ShortSyms a ∧ Val.ShortSyms d
    | .closure body env => Expr.ShortSyms body ∧ EnvShortSyms env
    | .recClosure fnBody env => Expr.ShortSyms fnBody ∧ EnvShortSyms env

  /-- Every `Val.sym name` in `env` fits in a single `hashSym` block (`name.utf8ByteSize ≤ 93`). -/
  def EnvShortSyms : List Val → Prop
    | [] => True
    | v :: vs => Val.ShortSyms v ∧ EnvShortSyms vs
end

/-- Every `Val.sym name` in `c` fits in a single `hashSym` block (`name.utf8ByteSize ≤ 93`). -/
def Control.ShortSyms : Control → Prop
  | .expr e => Expr.ShortSyms e
  | .lookup _ => True

/-- Every `Val.sym name` in `k` fits in a single `hashSym` block (`name.utf8ByteSize ≤ 93`). -/
def Cont.ShortSyms : Cont → Prop
  | .outermost => True
  | .terminal => True
  | .error => True
  | .lookup savedEnv k => EnvShortSyms savedEnv ∧ Cont.ShortSyms k
  | .arg argE savedEnv k => Expr.ShortSyms argE ∧ EnvShortSyms savedEnv ∧ Cont.ShortSyms k
  | .func fnVal k => Val.ShortSyms fnVal ∧ Cont.ShortSyms k
  | .let_ body savedEnv k => Expr.ShortSyms body ∧ EnvShortSyms savedEnv ∧ Cont.ShortSyms k
  | .if_ t e savedEnv k =>
      Expr.ShortSyms t ∧ Expr.ShortSyms e ∧ EnvShortSyms savedEnv ∧ Cont.ShortSyms k
  | .unop _ k => Cont.ShortSyms k
  | .binop1 _ a2 savedEnv k => Expr.ShortSyms a2 ∧ EnvShortSyms savedEnv ∧ Cont.ShortSyms k
  | .binop2 _ v1 k => Val.ShortSyms v1 ∧ Cont.ShortSyms k

/-- Every `Val.sym name` in `s` fits in a single `hashSym` block (`name.utf8ByteSize ≤ 93`). -/
def State.ShortSyms (s : State) : Prop :=
  Control.ShortSyms s.control ∧ EnvShortSyms s.env ∧ Cont.ShortSyms s.cont

/-! ## Executable `isWellFormed` / `hasShortSyms` Bridge Theorems (`AUD-32`) -/

mutual
  /-- Exact equivalence between executable `Expr.isWellFormed` and `Expr.WellFormed` (`AUD-32`). -/
  theorem expr_isWellFormed_eq_true_iff : ∀ (e : Expr),
      e.isWellFormed = true ↔ Expr.WellFormed e
    | .val v => val_isWellFormed_eq_true_iff v
    | .var idx => by simp [Expr.isWellFormed, Expr.WellFormed]
    | .lam body => expr_isWellFormed_eq_true_iff body
    | .app fn arg => by
        simp [Expr.isWellFormed, Expr.WellFormed,
          expr_isWellFormed_eq_true_iff fn, expr_isWellFormed_eq_true_iff arg]
    | .let_ rhs body => by
        simp [Expr.isWellFormed, Expr.WellFormed,
          expr_isWellFormed_eq_true_iff rhs, expr_isWellFormed_eq_true_iff body]
    | .letrec fnBody body => by
        simp [Expr.isWellFormed, Expr.WellFormed,
          expr_isWellFormed_eq_true_iff fnBody, expr_isWellFormed_eq_true_iff body]
    | .if_ c t e => by
        simp [Expr.isWellFormed, Expr.WellFormed,
          expr_isWellFormed_eq_true_iff c, expr_isWellFormed_eq_true_iff t,
          expr_isWellFormed_eq_true_iff e, and_assoc]
    | .unop _ arg => expr_isWellFormed_eq_true_iff arg
    | .binop _ a1 a2 => by
        simp [Expr.isWellFormed, Expr.WellFormed,
          expr_isWellFormed_eq_true_iff a1, expr_isWellFormed_eq_true_iff a2]

  /-- Exact equivalence between executable `Val.isWellFormed` and `Val.WellFormed` (`AUD-32`). -/
  theorem val_isWellFormed_eq_true_iff : ∀ (v : Val),
      v.isWellFormed = true ↔ Val.WellFormed v
    | .nil => by simp [Val.isWellFormed, Val.WellFormed]
    | .sym name => by simp [Val.isWellFormed, Val.WellFormed]
    | .num _ => by simp [Val.isWellFormed, Val.WellFormed]
    | .u64 _ => by simp [Val.isWellFormed, Val.WellFormed]
    | .comm _ => by simp [Val.isWellFormed, Val.WellFormed]
    | .cons a d => by
        simp [Val.isWellFormed, Val.WellFormed,
          val_isWellFormed_eq_true_iff a, val_isWellFormed_eq_true_iff d]
    | .closure body env => by
        simp [Val.isWellFormed, Val.WellFormed,
          expr_isWellFormed_eq_true_iff body, env_isWellFormed_eq_true_iff env]
    | .recClosure fnBody env => by
        simp [Val.isWellFormed, Val.WellFormed,
          expr_isWellFormed_eq_true_iff fnBody, env_isWellFormed_eq_true_iff env]

  /-- Exact equivalence between executable `envIsWellFormed` and `EnvWellFormed` (`AUD-32`). -/
  theorem env_isWellFormed_eq_true_iff : ∀ (env : List Val),
      envIsWellFormed env = true ↔ EnvWellFormed env
    | [] => by simp [envIsWellFormed, EnvWellFormed]
    | v :: vs => by
        simp [envIsWellFormed, EnvWellFormed,
          val_isWellFormed_eq_true_iff v, env_isWellFormed_eq_true_iff vs]
end

mutual
  /-- Exact equivalence between executable `Expr.hasShortSyms` and `Expr.ShortSyms` (`AUD-32`). -/
  theorem expr_hasShortSyms_eq_true_iff : ∀ (e : Expr),
      e.hasShortSyms = true ↔ Expr.ShortSyms e
    | .val v => val_hasShortSyms_eq_true_iff v
    | .var _ => by simp [Expr.hasShortSyms, Expr.ShortSyms]
    | .lam body => expr_hasShortSyms_eq_true_iff body
    | .app fn arg => by
        simp [Expr.hasShortSyms, Expr.ShortSyms,
          expr_hasShortSyms_eq_true_iff fn, expr_hasShortSyms_eq_true_iff arg]
    | .let_ rhs body => by
        simp [Expr.hasShortSyms, Expr.ShortSyms,
          expr_hasShortSyms_eq_true_iff rhs, expr_hasShortSyms_eq_true_iff body]
    | .letrec fnBody body => by
        simp [Expr.hasShortSyms, Expr.ShortSyms,
          expr_hasShortSyms_eq_true_iff fnBody, expr_hasShortSyms_eq_true_iff body]
    | .if_ c t e => by
        simp [Expr.hasShortSyms, Expr.ShortSyms,
          expr_hasShortSyms_eq_true_iff c, expr_hasShortSyms_eq_true_iff t,
          expr_hasShortSyms_eq_true_iff e, and_assoc]
    | .unop _ arg => expr_hasShortSyms_eq_true_iff arg
    | .binop _ a1 a2 => by
        simp [Expr.hasShortSyms, Expr.ShortSyms,
          expr_hasShortSyms_eq_true_iff a1, expr_hasShortSyms_eq_true_iff a2]

  /-- Exact equivalence between executable `Val.hasShortSyms` and `Val.ShortSyms` (`AUD-32`). -/
  theorem val_hasShortSyms_eq_true_iff : ∀ (v : Val),
      v.hasShortSyms = true ↔ Val.ShortSyms v
    | .nil => by simp [Val.hasShortSyms, Val.ShortSyms]
    | .sym name => by
        simp only [Val.hasShortSyms, Val.ShortSyms, maxSymUtf8Bytes]
        exact decide_eq_true_iff
    | .num _ => by simp [Val.hasShortSyms, Val.ShortSyms]
    | .u64 _ => by simp [Val.hasShortSyms, Val.ShortSyms]
    | .comm _ => by simp [Val.hasShortSyms, Val.ShortSyms]
    | .cons a d => by
        simp [Val.hasShortSyms, Val.ShortSyms,
          val_hasShortSyms_eq_true_iff a, val_hasShortSyms_eq_true_iff d]
    | .closure body env => by
        simp [Val.hasShortSyms, Val.ShortSyms,
          expr_hasShortSyms_eq_true_iff body, env_hasShortSyms_eq_true_iff env]
    | .recClosure fnBody env => by
        simp [Val.hasShortSyms, Val.ShortSyms,
          expr_hasShortSyms_eq_true_iff fnBody, env_hasShortSyms_eq_true_iff env]

  /-- Exact equivalence between executable `envHasShortSyms` and `EnvShortSyms` (`AUD-32`). -/
  theorem env_hasShortSyms_eq_true_iff : ∀ (env : List Val),
      envHasShortSyms env = true ↔ EnvShortSyms env
    | [] => by simp [envHasShortSyms, EnvShortSyms]
    | v :: vs => by
        simp [envHasShortSyms, EnvShortSyms,
          val_hasShortSyms_eq_true_iff v, env_hasShortSyms_eq_true_iff vs]
end

/-! ## Disjoint Tag Ranges and Tag-Inversion Lemmas -/

theorem encodeVal_tag_le_7 (v : Val) : (encodeVal v).tag.toNat ≤ 7 := by
  cases v <;> simp [encodeVal, VM.nilPtr]

theorem encodeExpr_tag_range (e : Expr) :
    (encodeExpr e).tag.toNat ≤ 7 ∨
      (32 ≤ (encodeExpr e).tag.toNat ∧ (encodeExpr e).tag.toNat ≤ 39) := by
  cases e with
  | val v => exact Or.inl (encodeVal_tag_le_7 v)
  | var _ | lam _ | app _ _ | let_ _ _ | letrec _ _ | if_ _ _ _ | unop _ _ | binop _ _ _ =>
    right; simp [encodeExpr]

theorem encodeEnv_tag_range (env : Env) :
    (encodeEnv env).tag = VM.Tag.envEmpty ∨ (encodeEnv env).tag = VM.Tag.envCons := by
  cases env <;> simp [encodeEnv, VM.envEmptyPtr]

theorem encodeEnv_tag_toNat_range (env : Env) :
    (encodeEnv env).tag.toNat = 16 ∨ (encodeEnv env).tag.toNat = 17 := by
  cases env <;> simp [encodeEnv, VM.envEmptyPtr]

theorem encodeCont_tag_range (k : Cont) :
    48 ≤ (encodeCont k).tag.toNat ∧ (encodeCont k).tag.toNat ≤ 58 := by
  cases k <;> simp [encodeCont, VM.outermostPtr, VM.terminalPtr, VM.errorContPtr]

theorem encodeControl_tag_range (c : Control) :
    (encodeControl c).tag.toNat ≤ 7 ∨
      (encodeControl c).tag.toNat = 24 ∨
      (32 ≤ (encodeControl c).tag.toNat ∧ (encodeControl c).tag.toNat ≤ 39) := by
  cases c with
  | expr e =>
    rcases encodeExpr_tag_range e with h | h
    · exact Or.inl h
    · exact Or.inr (Or.inr h)
  | lookup _ =>
    exact Or.inr (Or.inl (by simp [encodeControl]))

/-! ### `encodeVal` Tag Inversion Lemmas -/

private theorem tag_ne_of_toNat {a b : VestaFp} (h : a.toNat ≠ b.toNat) : a ≠ b :=
  fun heq => h (congrArg VestaFp.toNat heq)

local macro "contra_tag" h:ident : tactic =>
  `(tactic| (
    have htag := congrArg (fun p : Ptr VestaFp => p.tag.toNat) $h
    simp [encodeVal, encodeExpr, encodeEnv, encodeControl, encodeCont,
      VM.nilPtr, VM.envEmptyPtr, VM.outermostPtr, VM.terminalPtr, VM.errorContPtr] at htag))

theorem encodeVal_eq_nil {v : Val} {h : VestaFp} (heq : encodeVal v = ⟨VM.Tag.nil, h⟩) :
    v = .nil ∧ h = 0 := by
  cases v with
  | nil =>
    have hh := congrArg Ptr.hash heq
    exact ⟨rfl, hh.symm⟩
  | _ => contra_tag heq

theorem encodeVal_eq_cons {v : Val} {h : VestaFp} (heq : encodeVal v = ⟨VM.Tag.cons, h⟩) :
    ∃ a d, v = .cons a d ∧ h = hashPair (encodeVal a) (encodeVal d) := by
  cases v with
  | cons a d =>
    have hh := congrArg Ptr.hash heq
    exact ⟨a, d, rfl, hh.symm⟩
  | _ => contra_tag heq

theorem encodeVal_eq_sym {v : Val} {h : VestaFp} (heq : encodeVal v = ⟨VM.Tag.sym, h⟩) :
    ∃ name, v = .sym name ∧ h = hashSym name := by
  cases v with
  | sym name =>
    have hh := congrArg Ptr.hash heq
    exact ⟨name, rfl, hh.symm⟩
  | _ => contra_tag heq

theorem encodeVal_eq_num {v : Val} {h : VestaFp} (heq : encodeVal v = ⟨VM.Tag.num, h⟩) :
    v = .num h := by
  cases v with
  | num x =>
    have hh : x = h := congrArg Ptr.hash heq
    subst hh; rfl
  | _ => contra_tag heq

theorem encodeVal_eq_u64 {v : Val} {h : VestaFp} (heq : encodeVal v = ⟨VM.Tag.u64, h⟩) :
    ∃ u, v = .u64 u ∧ h = VestaFp.ofNat u.toNat := by
  cases v with
  | u64 u =>
    have hh := congrArg Ptr.hash heq
    exact ⟨u, rfl, hh.symm⟩
  | _ => contra_tag heq

theorem encodeVal_eq_comm {v : Val} {h : VestaFp} (heq : encodeVal v = ⟨VM.Tag.comm, h⟩) :
    v = .comm h := by
  cases v with
  | comm x =>
    have hh : x = h := congrArg Ptr.hash heq
    subst hh; rfl
  | _ => contra_tag heq

theorem encodeVal_eq_closure {v : Val} {h : VestaFp} (heq : encodeVal v = ⟨VM.Tag.closure, h⟩) :
    ∃ body env, v = .closure body env ∧ h = hashPair (encodeExpr body) (encodeEnv env) := by
  cases v with
  | closure body env =>
    have hh := congrArg Ptr.hash heq
    exact ⟨body, env, rfl, hh.symm⟩
  | _ => contra_tag heq

theorem encodeVal_eq_recClosure {v : Val} {h : VestaFp}
    (heq : encodeVal v = ⟨VM.Tag.recClosure, h⟩) :
    ∃ fnBody env, v = .recClosure fnBody env ∧ h = hashPair (encodeExpr fnBody) (encodeEnv env) := by
  cases v with
  | recClosure fnBody env =>
    have hh := congrArg Ptr.hash heq
    exact ⟨fnBody, env, rfl, hh.symm⟩
  | _ => contra_tag heq

/-! ### `encodeExpr` Tag Inversion Lemmas -/

theorem encodeExpr_eq_val_of_tag_le_7 {e : Expr} (ht : (encodeExpr e).tag.toNat ≤ 7) :
    ∃ v, e = .val v := by
  cases e with
  | val v => exact ⟨v, rfl⟩
  | _ => simp [encodeExpr] at ht

theorem encodeExpr_eq_var {e : Expr} {h : VestaFp} (heq : encodeExpr e = ⟨VM.Tag.var, h⟩) :
    ∃ idx, e = .var idx ∧ h = VestaFp.ofNat idx := by
  cases e with
  | val v =>
    have hv := encodeVal_tag_le_7 v
    have ht := congrArg (fun p : Ptr VestaFp => p.tag.toNat) heq
    simp [encodeExpr] at ht; omega
  | var idx =>
    have hh := congrArg Ptr.hash heq
    exact ⟨idx, rfl, hh.symm⟩
  | _ => contra_tag heq

theorem encodeExpr_eq_lam {e : Expr} {h : VestaFp} (heq : encodeExpr e = ⟨VM.Tag.lam, h⟩) :
    ∃ body, e = .lam body ∧ h = hashPair (encodeExpr body) VM.nilPtr := by
  cases e with
  | val v =>
    have hv := encodeVal_tag_le_7 v
    have ht := congrArg (fun p : Ptr VestaFp => p.tag.toNat) heq
    simp [encodeExpr] at ht; omega
  | lam body =>
    have hh := congrArg Ptr.hash heq
    exact ⟨body, rfl, hh.symm⟩
  | _ => contra_tag heq

theorem encodeExpr_eq_app {e : Expr} {h : VestaFp} (heq : encodeExpr e = ⟨VM.Tag.app, h⟩) :
    ∃ fn arg, e = .app fn arg ∧ h = hashPair (encodeExpr fn) (encodeExpr arg) := by
  cases e with
  | val v =>
    have hv := encodeVal_tag_le_7 v
    have ht := congrArg (fun p : Ptr VestaFp => p.tag.toNat) heq
    simp [encodeExpr] at ht; omega
  | app fn arg =>
    have hh := congrArg Ptr.hash heq
    exact ⟨fn, arg, rfl, hh.symm⟩
  | _ => contra_tag heq

theorem encodeExpr_eq_let {e : Expr} {h : VestaFp} (heq : encodeExpr e = ⟨VM.Tag.let_, h⟩) :
    ∃ rhs body, e = .let_ rhs body ∧ h = hashPair (encodeExpr rhs) (encodeExpr body) := by
  cases e with
  | val v =>
    have hv := encodeVal_tag_le_7 v
    have ht := congrArg (fun p : Ptr VestaFp => p.tag.toNat) heq
    simp [encodeExpr] at ht; omega
  | let_ rhs body =>
    have hh := congrArg Ptr.hash heq
    exact ⟨rhs, body, rfl, hh.symm⟩
  | _ => contra_tag heq

theorem encodeExpr_eq_letrec {e : Expr} {h : VestaFp} (heq : encodeExpr e = ⟨VM.Tag.letrec, h⟩) :
    ∃ fnBody body, e = .letrec fnBody body ∧ h = hashPair (encodeExpr fnBody) (encodeExpr body) := by
  cases e with
  | val v =>
    have hv := encodeVal_tag_le_7 v
    have ht := congrArg (fun p : Ptr VestaFp => p.tag.toNat) heq
    simp [encodeExpr] at ht; omega
  | letrec fnBody body =>
    have hh := congrArg Ptr.hash heq
    exact ⟨fnBody, body, rfl, hh.symm⟩
  | _ => contra_tag heq

theorem encodeExpr_eq_if {e : Expr} {h : VestaFp} (heq : encodeExpr e = ⟨VM.Tag.ifExpr, h⟩) :
    ∃ c t el, e = .if_ c t el ∧
      h = hashPair (encodeExpr c) (mkPair (encodeExpr t) (encodeExpr el)) := by
  cases e with
  | val v =>
    have hv := encodeVal_tag_le_7 v
    have ht := congrArg (fun p : Ptr VestaFp => p.tag.toNat) heq
    simp [encodeExpr] at ht; omega
  | if_ c t el =>
    have hh := congrArg Ptr.hash heq
    exact ⟨c, t, el, rfl, hh.symm⟩
  | _ => contra_tag heq

theorem encodeExpr_eq_unop {e : Expr} {h : VestaFp} (heq : encodeExpr e = ⟨VM.Tag.unopExpr, h⟩) :
    ∃ op arg, e = .unop op arg ∧ h = hashPair (VM.op1Ptr op) (encodeExpr arg) := by
  cases e with
  | val v =>
    have hv := encodeVal_tag_le_7 v
    have ht := congrArg (fun p : Ptr VestaFp => p.tag.toNat) heq
    simp [encodeExpr] at ht; omega
  | unop op arg =>
    have hh := congrArg Ptr.hash heq
    exact ⟨op, arg, rfl, hh.symm⟩
  | _ => contra_tag heq

theorem encodeExpr_eq_binop {e : Expr} {h : VestaFp} (heq : encodeExpr e = ⟨VM.Tag.binopExpr, h⟩) :
    ∃ op a1 a2, e = .binop op a1 a2 ∧
      h = hashPair (VM.op2Ptr op) (mkPair (encodeExpr a1) (encodeExpr a2)) := by
  cases e with
  | val v =>
    have hv := encodeVal_tag_le_7 v
    have ht := congrArg (fun p : Ptr VestaFp => p.tag.toNat) heq
    simp [encodeExpr] at ht; omega
  | binop op a1 a2 =>
    have hh := congrArg Ptr.hash heq
    exact ⟨op, a1, a2, rfl, hh.symm⟩
  | _ => contra_tag heq

/-! ### `encodeEnv` and `encodeControl` Tag Inversion Lemmas -/

theorem encodeEnv_eq_empty {env : Env} {h : VestaFp} (heq : encodeEnv env = ⟨VM.Tag.envEmpty, h⟩) :
    env = [] ∧ h = 0 := by
  cases env with
  | nil =>
    have hh := congrArg Ptr.hash heq
    exact ⟨rfl, hh.symm⟩
  | cons _ _ => contra_tag heq

theorem encodeEnv_eq_cons {env : Env} {h : VestaFp} (heq : encodeEnv env = ⟨VM.Tag.envCons, h⟩) :
    ∃ v vs, env = v :: vs ∧ h = hashPair (encodeVal v) (encodeEnv vs) := by
  cases env with
  | nil => contra_tag heq
  | cons v vs =>
    have hh := congrArg Ptr.hash heq
    exact ⟨v, vs, rfl, hh.symm⟩

theorem encodeControl_eq_lookup {c : Control} {h : VestaFp}
    (heq : encodeControl c = ⟨VM.Tag.lookupCtrl, h⟩) :
    ∃ idx, c = .lookup idx ∧ h = VestaFp.ofNat idx := by
  cases c with
  | expr e =>
    have hr := encodeExpr_tag_range e
    have ht := congrArg (fun p : Ptr VestaFp => p.tag.toNat) heq
    simp [encodeControl] at ht
    omega
  | lookup idx =>
    have hh := congrArg Ptr.hash heq
    exact ⟨idx, rfl, hh.symm⟩

theorem encodeControl_eq_expr_of_ne_lookup {c : Control}
    (hne : (encodeControl c).tag ≠ VM.Tag.lookupCtrl) :
    ∃ e, c = .expr e := by
  cases c with
  | expr e => exact ⟨e, rfl⟩
  | lookup _ => exact absurd rfl hne

/-! ### `encodeCont` Tag Inversion Lemmas -/

theorem encodeCont_eq_outermost {k : Cont} {h : VestaFp}
    (heq : encodeCont k = ⟨VM.Tag.outermost, h⟩) :
    k = .outermost ∧ h = 0 := by
  cases k with
  | outermost => exact ⟨rfl, (congrArg Ptr.hash heq).symm⟩
  | _ => contra_tag heq

theorem encodeCont_eq_terminal {k : Cont} {h : VestaFp}
    (heq : encodeCont k = ⟨VM.Tag.terminal, h⟩) :
    k = .terminal ∧ h = 0 := by
  cases k with
  | terminal => exact ⟨rfl, (congrArg Ptr.hash heq).symm⟩
  | _ => contra_tag heq

theorem encodeCont_eq_error {k : Cont} {h : VestaFp}
    (heq : encodeCont k = ⟨VM.Tag.error, h⟩) :
    k = .error ∧ h = 0 := by
  cases k with
  | error => exact ⟨rfl, (congrArg Ptr.hash heq).symm⟩
  | _ => contra_tag heq

theorem encodeCont_eq_lookup {k : Cont} {h : VestaFp}
    (heq : encodeCont k = ⟨VM.Tag.lookupCont, h⟩) :
    ∃ savedEnv k', k = .lookup savedEnv k' ∧ h = hashPair (encodeEnv savedEnv) (encodeCont k') := by
  cases k with
  | lookup savedEnv k' => exact ⟨savedEnv, k', rfl, (congrArg Ptr.hash heq).symm⟩
  | _ => contra_tag heq

theorem encodeCont_eq_arg {k : Cont} {h : VestaFp}
    (heq : encodeCont k = ⟨VM.Tag.argCont, h⟩) :
    ∃ argE savedEnv k', k = .arg argE savedEnv k' ∧
      h = hashPair (mkPair (encodeExpr argE) (encodeEnv savedEnv)) (encodeCont k') := by
  cases k with
  | arg argE savedEnv k' => exact ⟨argE, savedEnv, k', rfl, (congrArg Ptr.hash heq).symm⟩
  | _ => contra_tag heq

theorem encodeCont_eq_func {k : Cont} {h : VestaFp}
    (heq : encodeCont k = ⟨VM.Tag.funcCont, h⟩) :
    ∃ fnVal k', k = .func fnVal k' ∧ h = hashPair (encodeVal fnVal) (encodeCont k') := by
  cases k with
  | func fnVal k' => exact ⟨fnVal, k', rfl, (congrArg Ptr.hash heq).symm⟩
  | _ => contra_tag heq

theorem encodeCont_eq_let {k : Cont} {h : VestaFp}
    (heq : encodeCont k = ⟨VM.Tag.letCont, h⟩) :
    ∃ body savedEnv k', k = .let_ body savedEnv k' ∧
      h = hashPair (mkPair (encodeExpr body) (encodeEnv savedEnv)) (encodeCont k') := by
  cases k with
  | let_ body savedEnv k' => exact ⟨body, savedEnv, k', rfl, (congrArg Ptr.hash heq).symm⟩
  | _ => contra_tag heq

theorem encodeCont_eq_if {k : Cont} {h : VestaFp}
    (heq : encodeCont k = ⟨VM.Tag.ifCont, h⟩) :
    ∃ t e savedEnv k', k = .if_ t e savedEnv k' ∧
      h = hashPair (mkPair (mkPair (encodeExpr t) (encodeExpr e)) (encodeEnv savedEnv))
        (encodeCont k') := by
  cases k with
  | if_ t e savedEnv k' => exact ⟨t, e, savedEnv, k', rfl, (congrArg Ptr.hash heq).symm⟩
  | _ => contra_tag heq

theorem encodeCont_eq_unop {k : Cont} {h : VestaFp}
    (heq : encodeCont k = ⟨VM.Tag.unopCont, h⟩) :
    ∃ op k', k = .unop op k' ∧ h = hashPair (VM.op1Ptr op) (encodeCont k') := by
  cases k with
  | unop op k' => exact ⟨op, k', rfl, (congrArg Ptr.hash heq).symm⟩
  | _ => contra_tag heq

theorem encodeCont_eq_binop1 {k : Cont} {h : VestaFp}
    (heq : encodeCont k = ⟨VM.Tag.binop1Cont, h⟩) :
    ∃ op a2 savedEnv k', k = .binop1 op a2 savedEnv k' ∧
      h = hashPair (mkPair (VM.op2Ptr op) (encodeExpr a2))
        (mkPair (encodeEnv savedEnv) (encodeCont k')) := by
  cases k with
  | binop1 op a2 savedEnv k' => exact ⟨op, a2, savedEnv, k', rfl, (congrArg Ptr.hash heq).symm⟩
  | _ => contra_tag heq

theorem encodeCont_eq_binop2 {k : Cont} {h : VestaFp}
    (heq : encodeCont k = ⟨VM.Tag.binop2Cont, h⟩) :
    ∃ op v1 k', k = .binop2 op v1 k' ∧
      h = hashPair (mkPair (VM.op2Ptr op) (encodeVal v1)) (encodeCont k') := by
  cases k with
  | binop2 op v1 k' => exact ⟨op, v1, k', rfl, (congrArg Ptr.hash heq).symm⟩
  | _ => contra_tag heq

/-! ## Explicit Choice-Free Poseidon Query Extractors for AST & VM States (`AUD-27`) -/

mutual
  /-- Explicit list of width-5 Poseidon inputs hashed while encoding `v : Val`. -/
  def valQueries : Val → List (Vector VestaFp 5)
    | .nil => []
    | .cons a d =>
        pairPermInput (encodeVal a) (encodeVal d) :: (valQueries a ++ valQueries d)
    | .sym name => symQueries name
    | .num _ => []
    | .u64 _ => []
    | .comm _ => []
    | .closure body env =>
        pairPermInput (encodeExpr body) (encodeEnv env) :: (exprQueries body ++ envQueries env)
    | .recClosure fnBody env =>
        pairPermInput (encodeExpr fnBody) (encodeEnv env) :: (exprQueries fnBody ++ envQueries env)

  /-- Explicit list of width-5 Poseidon inputs hashed while encoding `e : Expr`. -/
  def exprQueries : Expr → List (Vector VestaFp 5)
    | .val v => valQueries v
    | .var _ => []
    | .lam body =>
        pairPermInput (encodeExpr body) VM.nilPtr :: exprQueries body
    | .app fn arg =>
        pairPermInput (encodeExpr fn) (encodeExpr arg) :: (exprQueries fn ++ exprQueries arg)
    | .let_ rhs body =>
        pairPermInput (encodeExpr rhs) (encodeExpr body) :: (exprQueries rhs ++ exprQueries body)
    | .letrec fnBody body =>
        pairPermInput (encodeExpr fnBody) (encodeExpr body) :: (exprQueries fnBody ++ exprQueries body)
    | .if_ c t el =>
        pairPermInput (encodeExpr c) (mkPair (encodeExpr t) (encodeExpr el)) ::
        pairPermInput (encodeExpr t) (encodeExpr el) ::
        (exprQueries c ++ exprQueries t ++ exprQueries el)
    | .unop op arg =>
        pairPermInput (VM.op1Ptr op) (encodeExpr arg) :: exprQueries arg
    | .binop op a1 a2 =>
        pairPermInput (VM.op2Ptr op) (mkPair (encodeExpr a1) (encodeExpr a2)) ::
        pairPermInput (encodeExpr a1) (encodeExpr a2) ::
        (exprQueries a1 ++ exprQueries a2)

  /-- Explicit list of width-5 Poseidon inputs hashed while encoding `env : Env`. -/
  def envQueries : Env → List (Vector VestaFp 5)
    | [] => []
    | v :: vs =>
        pairPermInput (encodeVal v) (encodeEnv vs) :: (valQueries v ++ envQueries vs)
end

/-- Explicit list of width-5 Poseidon inputs hashed while encoding `c : Control`. -/
def controlQueries : Control → List (Vector VestaFp 5)
  | .expr e => exprQueries e
  | .lookup _ => []

/-- Explicit list of width-5 Poseidon inputs hashed while encoding `k : Cont`. -/
def contQueries : Cont → List (Vector VestaFp 5)
  | .outermost => []
  | .terminal => []
  | .error => []
  | .lookup savedEnv k =>
      pairPermInput (encodeEnv savedEnv) (encodeCont k) :: (envQueries savedEnv ++ contQueries k)
  | .arg a savedEnv k =>
      pairPermInput (mkPair (encodeExpr a) (encodeEnv savedEnv)) (encodeCont k) ::
      pairPermInput (encodeExpr a) (encodeEnv savedEnv) ::
      (exprQueries a ++ envQueries savedEnv ++ contQueries k)
  | .func fnVal k =>
      pairPermInput (encodeVal fnVal) (encodeCont k) :: (valQueries fnVal ++ contQueries k)
  | .let_ body savedEnv k =>
      pairPermInput (mkPair (encodeExpr body) (encodeEnv savedEnv)) (encodeCont k) ::
      pairPermInput (encodeExpr body) (encodeEnv savedEnv) ::
      (exprQueries body ++ envQueries savedEnv ++ contQueries k)
  | .if_ t el savedEnv k =>
      pairPermInput
        (mkPair (mkPair (encodeExpr t) (encodeExpr el)) (encodeEnv savedEnv)) (encodeCont k) ::
      pairPermInput (mkPair (encodeExpr t) (encodeExpr el)) (encodeEnv savedEnv) ::
      pairPermInput (encodeExpr t) (encodeExpr el) ::
      (exprQueries t ++ exprQueries el ++ envQueries savedEnv ++ contQueries k)
  | .unop op k =>
      pairPermInput (VM.op1Ptr op) (encodeCont k) :: contQueries k
  | .binop1 op a2 savedEnv k =>
      pairPermInput (mkPair (VM.op2Ptr op) (encodeExpr a2))
        (mkPair (encodeEnv savedEnv) (encodeCont k)) ::
      pairPermInput (VM.op2Ptr op) (encodeExpr a2) ::
      pairPermInput (encodeEnv savedEnv) (encodeCont k) ::
      (exprQueries a2 ++ envQueries savedEnv ++ contQueries k)
  | .binop2 op v1 k =>
      pairPermInput (mkPair (VM.op2Ptr op) (encodeVal v1)) (encodeCont k) ::
      pairPermInput (VM.op2Ptr op) (encodeVal v1) ::
      (valQueries v1 ++ contQueries k)

/-- Explicit list of width-5 Poseidon inputs hashed while encoding `st : State`. -/
def stateQueries (st : State) : List (Vector VestaFp 5) :=
  controlQueries st.control ++ envQueries st.env ++ contQueries st.cont

/-- Explicit list of width-5 Poseidon inputs hashed while computing `commitHash s v`. -/
def commitQueries (s : VestaFp) (v : Val) : List (Vector VestaFp 5) :=
  commPermInput s (encodeVal v) :: valQueries v

mutual
  theorem allActiveDomainTags_valQueries : ∀ v : Val, AllActiveDomainTags (valQueries v)
    | .nil => allActiveDomainTags_nil
    | .cons a d =>
        allActiveDomainTags_cons (isActiveDomainTag_pair _ _)
          (allActiveDomainTags_append (allActiveDomainTags_valQueries a) (allActiveDomainTags_valQueries d))
    | .sym name => allActiveDomainTags_symQueries name
    | .num _ => allActiveDomainTags_nil
    | .u64 _ => allActiveDomainTags_nil
    | .comm _ => allActiveDomainTags_nil
    | .closure body env =>
        allActiveDomainTags_cons (isActiveDomainTag_pair _ _)
          (allActiveDomainTags_append (allActiveDomainTags_exprQueries body) (allActiveDomainTags_envQueries env))
    | .recClosure fnBody env =>
        allActiveDomainTags_cons (isActiveDomainTag_pair _ _)
          (allActiveDomainTags_append (allActiveDomainTags_exprQueries fnBody) (allActiveDomainTags_envQueries env))

  theorem allActiveDomainTags_exprQueries : ∀ e : Expr, AllActiveDomainTags (exprQueries e)
    | .val v => allActiveDomainTags_valQueries v
    | .var _ => allActiveDomainTags_nil
    | .lam body =>
        allActiveDomainTags_cons (isActiveDomainTag_pair _ _) (allActiveDomainTags_exprQueries body)
    | .app fn arg =>
        allActiveDomainTags_cons (isActiveDomainTag_pair _ _)
          (allActiveDomainTags_append (allActiveDomainTags_exprQueries fn) (allActiveDomainTags_exprQueries arg))
    | .let_ rhs body =>
        allActiveDomainTags_cons (isActiveDomainTag_pair _ _)
          (allActiveDomainTags_append (allActiveDomainTags_exprQueries rhs) (allActiveDomainTags_exprQueries body))
    | .letrec fnBody body =>
        allActiveDomainTags_cons (isActiveDomainTag_pair _ _)
          (allActiveDomainTags_append (allActiveDomainTags_exprQueries fnBody) (allActiveDomainTags_exprQueries body))
    | .if_ c t el =>
        allActiveDomainTags_cons (isActiveDomainTag_pair _ _)
          (allActiveDomainTags_cons (isActiveDomainTag_pair _ _)
            (allActiveDomainTags_append
              (allActiveDomainTags_append (allActiveDomainTags_exprQueries c) (allActiveDomainTags_exprQueries t))
              (allActiveDomainTags_exprQueries el)))
    | .unop _ arg =>
        allActiveDomainTags_cons (isActiveDomainTag_pair _ _) (allActiveDomainTags_exprQueries arg)
    | .binop _ a1 a2 =>
        allActiveDomainTags_cons (isActiveDomainTag_pair _ _)
          (allActiveDomainTags_cons (isActiveDomainTag_pair _ _)
            (allActiveDomainTags_append (allActiveDomainTags_exprQueries a1) (allActiveDomainTags_exprQueries a2)))

  theorem allActiveDomainTags_envQueries : ∀ env : Env, AllActiveDomainTags (envQueries env)
    | [] => allActiveDomainTags_nil
    | v :: vs =>
        allActiveDomainTags_cons (isActiveDomainTag_pair _ _)
          (allActiveDomainTags_append (allActiveDomainTags_valQueries v) (allActiveDomainTags_envQueries vs))
end

theorem allActiveDomainTags_controlQueries : ∀ c : Control, AllActiveDomainTags (controlQueries c)
  | .expr e => allActiveDomainTags_exprQueries e
  | .lookup _ => allActiveDomainTags_nil

theorem allActiveDomainTags_contQueries : ∀ k : Cont, AllActiveDomainTags (contQueries k)
  | .outermost => allActiveDomainTags_nil
  | .terminal => allActiveDomainTags_nil
  | .error => allActiveDomainTags_nil
  | .lookup savedEnv k =>
      allActiveDomainTags_cons (isActiveDomainTag_pair _ _)
        (allActiveDomainTags_append (allActiveDomainTags_envQueries savedEnv) (allActiveDomainTags_contQueries k))
  | .arg a savedEnv k =>
      allActiveDomainTags_cons (isActiveDomainTag_pair _ _)
        (allActiveDomainTags_cons (isActiveDomainTag_pair _ _)
          (allActiveDomainTags_append
            (allActiveDomainTags_append (allActiveDomainTags_exprQueries a) (allActiveDomainTags_envQueries savedEnv))
            (allActiveDomainTags_contQueries k)))
  | .func fnVal k =>
      allActiveDomainTags_cons (isActiveDomainTag_pair _ _)
        (allActiveDomainTags_append (allActiveDomainTags_valQueries fnVal) (allActiveDomainTags_contQueries k))
  | .let_ body savedEnv k =>
      allActiveDomainTags_cons (isActiveDomainTag_pair _ _)
        (allActiveDomainTags_cons (isActiveDomainTag_pair _ _)
          (allActiveDomainTags_append
            (allActiveDomainTags_append (allActiveDomainTags_exprQueries body) (allActiveDomainTags_envQueries savedEnv))
            (allActiveDomainTags_contQueries k)))
  | .if_ t el savedEnv k =>
      allActiveDomainTags_cons (isActiveDomainTag_pair _ _)
        (allActiveDomainTags_cons (isActiveDomainTag_pair _ _)
          (allActiveDomainTags_cons (isActiveDomainTag_pair _ _)
            (allActiveDomainTags_append
              (allActiveDomainTags_append
                (allActiveDomainTags_append (allActiveDomainTags_exprQueries t) (allActiveDomainTags_exprQueries el))
                (allActiveDomainTags_envQueries savedEnv))
              (allActiveDomainTags_contQueries k))))
  | .unop _ k =>
      allActiveDomainTags_cons (isActiveDomainTag_pair _ _) (allActiveDomainTags_contQueries k)
  | .binop1 _ a2 savedEnv k =>
      allActiveDomainTags_cons (isActiveDomainTag_pair _ _)
        (allActiveDomainTags_cons (isActiveDomainTag_pair _ _)
          (allActiveDomainTags_cons (isActiveDomainTag_pair _ _)
            (allActiveDomainTags_append
              (allActiveDomainTags_append (allActiveDomainTags_exprQueries a2) (allActiveDomainTags_envQueries savedEnv))
              (allActiveDomainTags_contQueries k))))
  | .binop2 _ v1 k =>
      allActiveDomainTags_cons (isActiveDomainTag_pair _ _)
        (allActiveDomainTags_cons (isActiveDomainTag_pair _ _)
          (allActiveDomainTags_append (allActiveDomainTags_valQueries v1) (allActiveDomainTags_contQueries k)))

theorem allActiveDomainTags_stateQueries (st : State) : AllActiveDomainTags (stateQueries st) :=
  allActiveDomainTags_append
    (allActiveDomainTags_append (allActiveDomainTags_controlQueries st.control) (allActiveDomainTags_envQueries st.env))
    (allActiveDomainTags_contQueries st.cont)

theorem allActiveDomainTags_commitQueries (s : VestaFp) (v : Val) :
    AllActiveDomainTags (commitQueries s v) :=
  allActiveDomainTags_cons (isActiveDomainTag_comm s (encodeVal v)) (allActiveDomainTags_valQueries v)

/-! ## Mutual Structural Tree-Encoding Injectivity Theorems -/

mutual
  /-- Equal `encodeVal` pointers on well-formed single-block-symbol values imply either value
  equality or a lane-1 collision among `valQueries v1 ++ valQueries v2`. -/
  theorem encodeVal_eq_imp_eq_or_collision :
      ∀ {v1 v2 : Val},
        Val.WellFormed v1 → Val.WellFormed v2 →
        Val.ShortSyms v1 → Val.ShortSyms v2 →
        encodeVal v1 = encodeVal v2 →
        v1 = v2 ∨ HasLane1Collision (valQueries v1 ++ valQueries v2)
    | .nil, v2, _, _, _, _, heq => by
      obtain ⟨rfl, _⟩ := encodeVal_eq_nil heq.symm
      exact Or.inl rfl
    | .cons a1 d1, v2, ⟨hwa1, hwd1⟩, hw2, ⟨hsa1, hsd1⟩, hs2, heq => by
      obtain ⟨a2, d2, rfl, hh⟩ := encodeVal_eq_cons heq.symm
      obtain ⟨hwa2, hwd2⟩ := hw2
      obtain ⟨hsa2, hsd2⟩ := hs2
      rcases hashPair_eq_imp_eq_or_collision hh with ⟨ha, hd⟩ | hcol
      · rcases encodeVal_eq_imp_eq_or_collision hwa1 hwa2 hsa1 hsa2 ha with rfl | hcol
        · rcases encodeVal_eq_imp_eq_or_collision hwd1 hwd2 hsd1 hsd2 hd with rfl | hcol
          · exact Or.inl rfl
          · exact Or.inr (hcol.mono fun q hq => by simp only [valQueries, List.mem_append, List.mem_cons] at hq ⊢; tauto)
        · exact Or.inr (hcol.mono fun q hq => by simp only [valQueries, List.mem_append, List.mem_cons] at hq ⊢; tauto)
      · exact Or.inr (hcol.mono fun q hq => by simp only [valQueries, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hq ⊢; tauto)
    | .sym n1, v2, _, _, hs1, hs2, heq => by
      obtain ⟨n2, rfl, hh⟩ := encodeVal_eq_sym heq.symm
      rcases hashSym_eq_imp_eq_or_collision hs1 hs2 hh with rfl | hcol
      · exact Or.inl rfl
      · exact Or.inr hcol
    | .num x1, v2, _, _, _, _, heq => by
      have hv2 := encodeVal_eq_num heq.symm
      exact Or.inl hv2.symm
    | .u64 u1, v2, _, _, _, _, heq => by
      obtain ⟨u2, rfl, hh⟩ := encodeVal_eq_u64 heq.symm
      exact Or.inl (congrArg Val.u64 (u64_ofNat_inj hh))
    | .comm c1, v2, _, _, _, _, heq => by
      have hv2 := encodeVal_eq_comm heq.symm
      exact Or.inl hv2.symm
    | .closure b1 e1, v2, ⟨hwb1, hwe1⟩, hw2, ⟨hsb1, hse1⟩, hs2, heq => by
      obtain ⟨b2, e2, rfl, hh⟩ := encodeVal_eq_closure heq.symm
      obtain ⟨hwb2, hwe2⟩ := hw2
      obtain ⟨hsb2, hse2⟩ := hs2
      rcases hashPair_eq_imp_eq_or_collision hh with ⟨hb, he⟩ | hcol
      · rcases encodeExpr_eq_imp_eq_or_collision hwb1 hwb2 hsb1 hsb2 hb with rfl | hcol
        · rcases encodeEnv_eq_imp_eq_or_collision hwe1 hwe2 hse1 hse2 he with rfl | hcol
          · exact Or.inl rfl
          · exact Or.inr (hcol.mono fun q hq => by simp only [valQueries, List.mem_append, List.mem_cons] at hq ⊢; tauto)
        · exact Or.inr (hcol.mono fun q hq => by simp only [valQueries, List.mem_append, List.mem_cons] at hq ⊢; tauto)
      · exact Or.inr (hcol.mono fun q hq => by simp only [valQueries, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hq ⊢; tauto)
    | .recClosure b1 e1, v2, ⟨hwb1, hwe1⟩, hw2, ⟨hsb1, hse1⟩, hs2, heq => by
      obtain ⟨b2, e2, rfl, hh⟩ := encodeVal_eq_recClosure heq.symm
      obtain ⟨hwb2, hwe2⟩ := hw2
      obtain ⟨hsb2, hse2⟩ := hs2
      rcases hashPair_eq_imp_eq_or_collision hh with ⟨hb, he⟩ | hcol
      · rcases encodeExpr_eq_imp_eq_or_collision hwb1 hwb2 hsb1 hsb2 hb with rfl | hcol
        · rcases encodeEnv_eq_imp_eq_or_collision hwe1 hwe2 hse1 hse2 he with rfl | hcol
          · exact Or.inl rfl
          · exact Or.inr (hcol.mono fun q hq => by simp only [valQueries, List.mem_append, List.mem_cons] at hq ⊢; tauto)
        · exact Or.inr (hcol.mono fun q hq => by simp only [valQueries, List.mem_append, List.mem_cons] at hq ⊢; tauto)
      · exact Or.inr (hcol.mono fun q hq => by simp only [valQueries, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hq ⊢; tauto)

  /-- Equal `encodeExpr` pointers on well-formed single-block-symbol expressions imply either
  expression equality or a lane-1 collision among `exprQueries e1 ++ exprQueries e2`. -/
  theorem encodeExpr_eq_imp_eq_or_collision :
      ∀ {e1 e2 : Expr},
        Expr.WellFormed e1 → Expr.WellFormed e2 →
        Expr.ShortSyms e1 → Expr.ShortSyms e2 →
        encodeExpr e1 = encodeExpr e2 →
        e1 = e2 ∨ HasLane1Collision (exprQueries e1 ++ exprQueries e2)
    | .val v1, e2, hw1, hw2, hs1, hs2, heq => by
      have ht : (encodeExpr e2).tag.toNat ≤ 7 := by
        rw [← heq]; exact encodeVal_tag_le_7 v1
      obtain ⟨v2, rfl⟩ := encodeExpr_eq_val_of_tag_le_7 ht
      rcases encodeVal_eq_imp_eq_or_collision hw1 hw2 hs1 hs2 heq with rfl | hcol
      · exact Or.inl rfl
      · exact Or.inr hcol
    | .var i1, e2, hw1, hw2, _, _, heq => by
      obtain ⟨i2, rfl, hh⟩ := encodeExpr_eq_var heq.symm
      exact Or.inl (congrArg Expr.var (vestaFp_ofNat_inj_of_lt hw1 hw2 hh))
    | .lam b1, e2, hwb1, hw2, hsb1, hs2, heq => by
      obtain ⟨b2, rfl, hh⟩ := encodeExpr_eq_lam heq.symm
      rcases hashPair_eq_imp_eq_or_collision hh with ⟨hb, _⟩ | hcol
      · rcases encodeExpr_eq_imp_eq_or_collision (e1 := b1) (e2 := b2) hwb1 hw2 hsb1 hs2 hb with rfl | hcol
        · exact Or.inl rfl
        · exact Or.inr (hcol.mono fun q hq => by simp only [exprQueries, List.mem_append, List.mem_cons] at hq ⊢; tauto)
      · exact Or.inr (hcol.mono fun q hq => by simp only [exprQueries, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hq ⊢; tauto)
    | .app f1 a1, e2, ⟨hwf1, hwa1⟩, hw2, ⟨hsf1, hsa1⟩, hs2, heq => by
      obtain ⟨f2, a2, rfl, hh⟩ := encodeExpr_eq_app heq.symm
      obtain ⟨hwf2, hwa2⟩ := hw2
      obtain ⟨hsf2, hsa2⟩ := hs2
      rcases hashPair_eq_imp_eq_or_collision hh with ⟨hf, ha⟩ | hcol
      · rcases encodeExpr_eq_imp_eq_or_collision hwf1 hwf2 hsf1 hsf2 hf with rfl | hcol
        · rcases encodeExpr_eq_imp_eq_or_collision hwa1 hwa2 hsa1 hsa2 ha with rfl | hcol
          · exact Or.inl rfl
          · exact Or.inr (hcol.mono fun q hq => by simp only [exprQueries, List.mem_append, List.mem_cons] at hq ⊢; tauto)
        · exact Or.inr (hcol.mono fun q hq => by simp only [exprQueries, List.mem_append, List.mem_cons] at hq ⊢; tauto)
      · exact Or.inr (hcol.mono fun q hq => by simp only [exprQueries, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hq ⊢; tauto)
    | .let_ r1 b1, e2, ⟨hwr1, hwb1⟩, hw2, ⟨hsr1, hsb1⟩, hs2, heq => by
      obtain ⟨r2, b2, rfl, hh⟩ := encodeExpr_eq_let heq.symm
      obtain ⟨hwr2, hwb2⟩ := hw2
      obtain ⟨hsr2, hsb2⟩ := hs2
      rcases hashPair_eq_imp_eq_or_collision hh with ⟨hr, hb⟩ | hcol
      · rcases encodeExpr_eq_imp_eq_or_collision hwr1 hwr2 hsr1 hsr2 hr with rfl | hcol
        · rcases encodeExpr_eq_imp_eq_or_collision hwb1 hwb2 hsb1 hsb2 hb with rfl | hcol
          · exact Or.inl rfl
          · exact Or.inr (hcol.mono fun q hq => by simp only [exprQueries, List.mem_append, List.mem_cons] at hq ⊢; tauto)
        · exact Or.inr (hcol.mono fun q hq => by simp only [exprQueries, List.mem_append, List.mem_cons] at hq ⊢; tauto)
      · exact Or.inr (hcol.mono fun q hq => by simp only [exprQueries, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hq ⊢; tauto)
    | .letrec f1 b1, e2, ⟨hwf1, hwb1⟩, hw2, ⟨hsf1, hsb1⟩, hs2, heq => by
      obtain ⟨f2, b2, rfl, hh⟩ := encodeExpr_eq_letrec heq.symm
      obtain ⟨hwf2, hwb2⟩ := hw2
      obtain ⟨hsf2, hsb2⟩ := hs2
      rcases hashPair_eq_imp_eq_or_collision hh with ⟨hf, hb⟩ | hcol
      · rcases encodeExpr_eq_imp_eq_or_collision hwf1 hwf2 hsf1 hsf2 hf with rfl | hcol
        · rcases encodeExpr_eq_imp_eq_or_collision hwb1 hwb2 hsb1 hsb2 hb with rfl | hcol
          · exact Or.inl rfl
          · exact Or.inr (hcol.mono fun q hq => by simp only [exprQueries, List.mem_append, List.mem_cons] at hq ⊢; tauto)
        · exact Or.inr (hcol.mono fun q hq => by simp only [exprQueries, List.mem_append, List.mem_cons] at hq ⊢; tauto)
      · exact Or.inr (hcol.mono fun q hq => by simp only [exprQueries, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hq ⊢; tauto)
    | .if_ c1 t1 el1, e2, ⟨hwc1, hwt1, hwel1⟩, hw2, ⟨hsc1, hst1, hsel1⟩, hs2, heq => by
      obtain ⟨c2, t2, el2, rfl, hh⟩ := encodeExpr_eq_if heq.symm
      obtain ⟨hwc2, hwt2, hwel2⟩ := hw2
      obtain ⟨hsc2, hst2, hsel2⟩ := hs2
      rcases hashPair_eq_imp_eq_or_collision hh with ⟨hc, hbr⟩ | hcol
      · rcases mkPair_eq_imp_eq_or_collision hbr with ⟨ht, hel⟩ | hcol
        · rcases encodeExpr_eq_imp_eq_or_collision hwc1 hwc2 hsc1 hsc2 hc with rfl | hcol
          · rcases encodeExpr_eq_imp_eq_or_collision hwt1 hwt2 hst1 hst2 ht with rfl | hcol
            · rcases encodeExpr_eq_imp_eq_or_collision hwel1 hwel2 hsel1 hsel2 hel with rfl | hcol
              · exact Or.inl rfl
              · exact Or.inr (hcol.mono fun q hq => by simp only [exprQueries, List.mem_append, List.mem_cons] at hq ⊢; tauto)
            · exact Or.inr (hcol.mono fun q hq => by simp only [exprQueries, List.mem_append, List.mem_cons] at hq ⊢; tauto)
          · exact Or.inr (hcol.mono fun q hq => by simp only [exprQueries, List.mem_append, List.mem_cons] at hq ⊢; tauto)
        · exact Or.inr (hcol.mono fun q hq => by simp only [exprQueries, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hq ⊢; tauto)
      · exact Or.inr (hcol.mono fun q hq => by simp only [exprQueries, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hq ⊢; tauto)
    | .unop op1 a1, e2, hwa1, hw2, hsa1, hs2, heq => by
      obtain ⟨op2, a2, rfl, hh⟩ := encodeExpr_eq_unop heq.symm
      rcases hashPair_eq_imp_eq_or_collision hh with ⟨hop, ha⟩ | hcol
      · cases op1Ptr_inj hop
        rcases encodeExpr_eq_imp_eq_or_collision (e1 := a1) (e2 := a2) hwa1 hw2 hsa1 hs2 ha with rfl | hcol
        · exact Or.inl rfl
        · exact Or.inr (hcol.mono fun q hq => by
            rcases List.mem_append.mp hq with hq | hq <;> simp [exprQueries, hq])
      · exact Or.inr (HasLane1Collision.of_two (by simp [exprQueries]) (by simp [exprQueries]) hcol)
    | .binop op1 a1 b1, e2, ⟨hwa1, hwb1⟩, hw2, ⟨hsa1, hsb1⟩, hs2, heq => by
      obtain ⟨op2, a2, b2, rfl, hh⟩ := encodeExpr_eq_binop heq.symm
      obtain ⟨hwa2, hwb2⟩ := hw2
      obtain ⟨hsa2, hsb2⟩ := hs2
      rcases hashPair_eq_imp_eq_or_collision hh with ⟨hop, hargs⟩ | hcol
      · cases op2Ptr_inj hop
        rcases mkPair_eq_imp_eq_or_collision hargs with ⟨ha, hb⟩ | hcol
        · rcases encodeExpr_eq_imp_eq_or_collision hwa1 hwa2 hsa1 hsa2 ha with rfl | hcol
          · rcases encodeExpr_eq_imp_eq_or_collision hwb1 hwb2 hsb1 hsb2 hb with rfl | hcol
            · exact Or.inl rfl
            · exact Or.inr (hcol.mono fun q hq => by
                rcases List.mem_append.mp hq with hq | hq <;> simp [exprQueries, hq])
          · exact Or.inr (hcol.mono fun q hq => by
              rcases List.mem_append.mp hq with hq | hq <;> simp [exprQueries, hq])
        · exact Or.inr (HasLane1Collision.of_two (by simp [exprQueries]) (by simp [exprQueries]) hcol)
      · exact Or.inr (HasLane1Collision.of_two (by simp [exprQueries]) (by simp [exprQueries]) hcol)

  /-- Equal `encodeEnv` pointers on well-formed single-block-symbol environments imply either
  environment equality or a lane-1 collision among `envQueries env1 ++ envQueries env2`. -/
  theorem encodeEnv_eq_imp_eq_or_collision :
      ∀ {env1 env2 : Env},
        EnvWellFormed env1 → EnvWellFormed env2 →
        EnvShortSyms env1 → EnvShortSyms env2 →
        encodeEnv env1 = encodeEnv env2 →
        env1 = env2 ∨ HasLane1Collision (envQueries env1 ++ envQueries env2)
    | [], env2, _, _, _, _, heq => by
      obtain ⟨rfl, _⟩ := encodeEnv_eq_empty heq.symm
      exact Or.inl rfl
    | v1 :: vs1, env2, ⟨hwv1, hwvs1⟩, hw2, ⟨hsv1, hsvs1⟩, hs2, heq => by
      obtain ⟨v2, vs2, rfl, hh⟩ := encodeEnv_eq_cons heq.symm
      obtain ⟨hwv2, hwvs2⟩ := hw2
      obtain ⟨hsv2, hsvs2⟩ := hs2
      rcases hashPair_eq_imp_eq_or_collision hh with ⟨hv, hvs⟩ | hcol
      · rcases encodeVal_eq_imp_eq_or_collision hwv1 hwv2 hsv1 hsv2 hv with rfl | hcol
        · rcases encodeEnv_eq_imp_eq_or_collision hwvs1 hwvs2 hsvs1 hsvs2 hvs with rfl | hcol
          · exact Or.inl rfl
          · exact Or.inr (hcol.mono fun q hq => by simp only [envQueries, List.mem_append, List.mem_cons] at hq ⊢; tauto)
        · exact Or.inr (hcol.mono fun q hq => by simp only [envQueries, List.mem_append, List.mem_cons] at hq ⊢; tauto)
      · exact Or.inr (hcol.mono fun q hq => by simp only [envQueries, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hq ⊢; tauto)
end

/-! ## `encodeControl`, `encodeCont`, `encodeState`, and `commitHash` Injectivity -/

/-- Equal `encodeControl` pointers on well-formed single-block-symbol controls imply either
control equality or a lane-1 collision among `controlQueries c1 ++ controlQueries c2`. -/
theorem encodeControl_eq_imp_eq_or_collision {c1 c2 : Control}
    (hw1 : Control.WellFormed c1) (hw2 : Control.WellFormed c2)
    (hs1 : Control.ShortSyms c1) (hs2 : Control.ShortSyms c2)
    (heq : encodeControl c1 = encodeControl c2) :
    c1 = c2 ∨ HasLane1Collision (controlQueries c1 ++ controlQueries c2) := by
  cases c1 with
  | lookup i1 =>
    obtain ⟨i2, rfl, hh⟩ := encodeControl_eq_lookup heq.symm
    exact Or.inl (congrArg Control.lookup (vestaFp_ofNat_inj_of_lt hw1 hw2 hh))
  | expr e1 =>
    have hne : (encodeControl c2).tag ≠ VM.Tag.lookupCtrl := by
      rw [← heq]
      intro htag
      have hr := encodeExpr_tag_range e1
      have ht := congrArg VestaFp.toNat htag
      simp [encodeControl] at ht
      omega
    obtain ⟨e2, rfl⟩ := encodeControl_eq_expr_of_ne_lookup hne
    rcases encodeExpr_eq_imp_eq_or_collision hw1 hw2 hs1 hs2 heq with rfl | hcol
    · exact Or.inl rfl
    · exact Or.inr hcol

/-- Equal `encodeCont` pointers on well-formed single-block-symbol continuations imply either
continuation equality or a lane-1 collision among `contQueries k1 ++ contQueries k2`. -/
theorem encodeCont_eq_imp_eq_or_collision {k1 k2 : Cont}
    (hw1 : Cont.WellFormed k1) (hw2 : Cont.WellFormed k2)
    (hs1 : Cont.ShortSyms k1) (hs2 : Cont.ShortSyms k2)
    (heq : encodeCont k1 = encodeCont k2) :
    k1 = k2 ∨ HasLane1Collision (contQueries k1 ++ contQueries k2) := by
  induction k1 generalizing k2 with
  | outermost =>
    obtain ⟨rfl, _⟩ := encodeCont_eq_outermost heq.symm
    exact Or.inl rfl
  | terminal =>
    obtain ⟨rfl, _⟩ := encodeCont_eq_terminal heq.symm
    exact Or.inl rfl
  | error =>
    obtain ⟨rfl, _⟩ := encodeCont_eq_error heq.symm
    exact Or.inl rfl
  | lookup env1 k1' ih =>
    obtain ⟨env2, k2', rfl, hh⟩ := encodeCont_eq_lookup heq.symm
    obtain ⟨hwe1, hwk1⟩ := hw1
    obtain ⟨hwe2, hwk2⟩ := hw2
    obtain ⟨hse1, hsk1⟩ := hs1
    obtain ⟨hse2, hsk2⟩ := hs2
    rcases hashPair_eq_imp_eq_or_collision hh with ⟨henv, hk⟩ | hcol
    · rcases encodeEnv_eq_imp_eq_or_collision hwe1 hwe2 hse1 hse2 henv with rfl | hcol
      · rcases ih hwk1 hwk2 hsk1 hsk2 hk with rfl | hcol
        · exact Or.inl rfl
        · exact Or.inr (hcol.mono fun q hq => by
            rcases List.mem_append.mp hq with hq | hq <;> simp [contQueries, hq])
      · exact Or.inr (hcol.mono fun q hq => by
          rcases List.mem_append.mp hq with hq | hq <;> simp [contQueries, hq])
    · exact Or.inr (HasLane1Collision.of_two (by simp [contQueries]) (by simp [contQueries]) hcol)
  | arg a1 env1 k1' ih =>
    obtain ⟨a2, env2, k2', rfl, hh⟩ := encodeCont_eq_arg heq.symm
    obtain ⟨hwa1, hwe1, hwk1⟩ := hw1
    obtain ⟨hwa2, hwe2, hwk2⟩ := hw2
    obtain ⟨hsa1, hse1, hsk1⟩ := hs1
    obtain ⟨hsa2, hse2, hsk2⟩ := hs2
    rcases hashPair_eq_imp_eq_or_collision hh with ⟨hp, hk⟩ | hcol
    · rcases mkPair_eq_imp_eq_or_collision hp with ⟨ha, henv⟩ | hcol
      · rcases encodeExpr_eq_imp_eq_or_collision hwa1 hwa2 hsa1 hsa2 ha with rfl | hcol
        · rcases encodeEnv_eq_imp_eq_or_collision hwe1 hwe2 hse1 hse2 henv with rfl | hcol
          · rcases ih hwk1 hwk2 hsk1 hsk2 hk with rfl | hcol
            · exact Or.inl rfl
            · exact Or.inr (hcol.mono fun q hq => by
                rcases List.mem_append.mp hq with hq | hq <;> simp [contQueries, hq])
          · exact Or.inr (hcol.mono fun q hq => by
              rcases List.mem_append.mp hq with hq | hq <;> simp [contQueries, hq])
        · exact Or.inr (hcol.mono fun q hq => by
            rcases List.mem_append.mp hq with hq | hq <;> simp [contQueries, hq])
      · exact Or.inr (HasLane1Collision.of_two (by simp [contQueries]) (by simp [contQueries]) hcol)
    · exact Or.inr (HasLane1Collision.of_two (by simp [contQueries]) (by simp [contQueries]) hcol)
  | func v1 k1' ih =>
    obtain ⟨v2, k2', rfl, hh⟩ := encodeCont_eq_func heq.symm
    obtain ⟨hwv1, hwk1⟩ := hw1
    obtain ⟨hwv2, hwk2⟩ := hw2
    obtain ⟨hsv1, hsk1⟩ := hs1
    obtain ⟨hsv2, hsk2⟩ := hs2
    rcases hashPair_eq_imp_eq_or_collision hh with ⟨hv, hk⟩ | hcol
    · rcases encodeVal_eq_imp_eq_or_collision hwv1 hwv2 hsv1 hsv2 hv with rfl | hcol
      · rcases ih hwk1 hwk2 hsk1 hsk2 hk with rfl | hcol
        · exact Or.inl rfl
        · exact Or.inr (hcol.mono fun q hq => by
            rcases List.mem_append.mp hq with hq | hq <;> simp [contQueries, hq])
      · exact Or.inr (hcol.mono fun q hq => by
          rcases List.mem_append.mp hq with hq | hq <;> simp [contQueries, hq])
    · exact Or.inr (HasLane1Collision.of_two (by simp [contQueries]) (by simp [contQueries]) hcol)
  | let_ b1 env1 k1' ih =>
    obtain ⟨b2, env2, k2', rfl, hh⟩ := encodeCont_eq_let heq.symm
    obtain ⟨hwb1, hwe1, hwk1⟩ := hw1
    obtain ⟨hwb2, hwe2, hwk2⟩ := hw2
    obtain ⟨hsb1, hse1, hsk1⟩ := hs1
    obtain ⟨hsb2, hse2, hsk2⟩ := hs2
    rcases hashPair_eq_imp_eq_or_collision hh with ⟨hp, hk⟩ | hcol
    · rcases mkPair_eq_imp_eq_or_collision hp with ⟨hb, henv⟩ | hcol
      · rcases encodeExpr_eq_imp_eq_or_collision hwb1 hwb2 hsb1 hsb2 hb with rfl | hcol
        · rcases encodeEnv_eq_imp_eq_or_collision hwe1 hwe2 hse1 hse2 henv with rfl | hcol
          · rcases ih hwk1 hwk2 hsk1 hsk2 hk with rfl | hcol
            · exact Or.inl rfl
            · exact Or.inr (hcol.mono fun q hq => by
                rcases List.mem_append.mp hq with hq | hq <;> simp [contQueries, hq])
          · exact Or.inr (hcol.mono fun q hq => by
              rcases List.mem_append.mp hq with hq | hq <;> simp [contQueries, hq])
        · exact Or.inr (hcol.mono fun q hq => by
            rcases List.mem_append.mp hq with hq | hq <;> simp [contQueries, hq])
      · exact Or.inr (HasLane1Collision.of_two (by simp [contQueries]) (by simp [contQueries]) hcol)
    · exact Or.inr (HasLane1Collision.of_two (by simp [contQueries]) (by simp [contQueries]) hcol)
  | if_ t1 el1 env1 k1' ih =>
    obtain ⟨t2, el2, env2, k2', rfl, hh⟩ := encodeCont_eq_if heq.symm
    obtain ⟨hwt1, hwel1, hwe1, hwk1⟩ := hw1
    obtain ⟨hwt2, hwel2, hwe2, hwk2⟩ := hw2
    obtain ⟨hst1, hsel1, hse1, hsk1⟩ := hs1
    obtain ⟨hst2, hsel2, hse2, hsk2⟩ := hs2
    rcases hashPair_eq_imp_eq_or_collision hh with ⟨hp1, hk⟩ | hcol
    · rcases mkPair_eq_imp_eq_or_collision hp1 with ⟨hbr, henv⟩ | hcol
      · rcases mkPair_eq_imp_eq_or_collision hbr with ⟨ht, hel⟩ | hcol
        · rcases encodeExpr_eq_imp_eq_or_collision hwt1 hwt2 hst1 hst2 ht with rfl | hcol
          · rcases encodeExpr_eq_imp_eq_or_collision hwel1 hwel2 hsel1 hsel2 hel with rfl | hcol
            · rcases encodeEnv_eq_imp_eq_or_collision hwe1 hwe2 hse1 hse2 henv with rfl | hcol
              · rcases ih hwk1 hwk2 hsk1 hsk2 hk with rfl | hcol
                · exact Or.inl rfl
                · exact Or.inr (hcol.mono fun q hq => by
                    rcases List.mem_append.mp hq with hq | hq <;> simp [contQueries, hq])
              · exact Or.inr (hcol.mono fun q hq => by
                  rcases List.mem_append.mp hq with hq | hq <;> simp [contQueries, hq])
            · exact Or.inr (hcol.mono fun q hq => by
                rcases List.mem_append.mp hq with hq | hq <;> simp [contQueries, hq])
          · exact Or.inr (hcol.mono fun q hq => by
              rcases List.mem_append.mp hq with hq | hq <;> simp [contQueries, hq])
        · exact Or.inr (HasLane1Collision.of_two (by simp [contQueries]) (by simp [contQueries]) hcol)
      · exact Or.inr (HasLane1Collision.of_two (by simp [contQueries]) (by simp [contQueries]) hcol)
    · exact Or.inr (HasLane1Collision.of_two (by simp [contQueries]) (by simp [contQueries]) hcol)
  | unop op1 k1' ih =>
    obtain ⟨op2, k2', rfl, hh⟩ := encodeCont_eq_unop heq.symm
    rcases hashPair_eq_imp_eq_or_collision hh with ⟨hop, hk⟩ | hcol
    · cases op1Ptr_inj hop
      rcases ih (k2 := k2') hw1 hw2 hs1 hs2 hk with rfl | hcol
      · exact Or.inl rfl
      · exact Or.inr (hcol.mono fun q hq => by
          rcases List.mem_append.mp hq with hq | hq <;> simp [contQueries, hq])
    · exact Or.inr (HasLane1Collision.of_two (by simp [contQueries]) (by simp [contQueries]) hcol)
  | binop1 op1 a1 env1 k1' ih =>
    obtain ⟨op2, a2, env2, k2', rfl, hh⟩ := encodeCont_eq_binop1 heq.symm
    obtain ⟨hwa1, hwe1, hwk1⟩ := hw1
    obtain ⟨hwa2, hwe2, hwk2⟩ := hw2
    obtain ⟨hsa1, hse1, hsk1⟩ := hs1
    obtain ⟨hsa2, hse2, hsk2⟩ := hs2
    rcases hashPair_eq_imp_eq_or_collision hh with ⟨hp1, hp2⟩ | hcol
    · rcases mkPair_eq_imp_eq_or_collision hp1 with ⟨hop, ha⟩ | hcol
      · cases op2Ptr_inj hop
        rcases mkPair_eq_imp_eq_or_collision hp2 with ⟨henv, hk⟩ | hcol
        · rcases encodeExpr_eq_imp_eq_or_collision hwa1 hwa2 hsa1 hsa2 ha with rfl | hcol
          · rcases encodeEnv_eq_imp_eq_or_collision hwe1 hwe2 hse1 hse2 henv with rfl | hcol
            · rcases ih hwk1 hwk2 hsk1 hsk2 hk with rfl | hcol
              · exact Or.inl rfl
              · exact Or.inr (hcol.mono fun q hq => by
                  rcases List.mem_append.mp hq with hq | hq <;> simp [contQueries, hq])
            · exact Or.inr (hcol.mono fun q hq => by
                rcases List.mem_append.mp hq with hq | hq <;> simp [contQueries, hq])
          · exact Or.inr (hcol.mono fun q hq => by
              rcases List.mem_append.mp hq with hq | hq <;> simp [contQueries, hq])
        · exact Or.inr (HasLane1Collision.of_two (by simp [contQueries]) (by simp [contQueries]) hcol)
      · exact Or.inr (HasLane1Collision.of_two (by simp [contQueries]) (by simp [contQueries]) hcol)
    · exact Or.inr (HasLane1Collision.of_two (by simp [contQueries]) (by simp [contQueries]) hcol)
  | binop2 op1 v1 k1' ih =>
    obtain ⟨op2, v2, k2', rfl, hh⟩ := encodeCont_eq_binop2 heq.symm
    obtain ⟨hwv1, hwk1⟩ := hw1
    obtain ⟨hwv2, hwk2⟩ := hw2
    obtain ⟨hsv1, hsk1⟩ := hs1
    obtain ⟨hsv2, hsk2⟩ := hs2
    rcases hashPair_eq_imp_eq_or_collision hh with ⟨hp, hk⟩ | hcol
    · rcases mkPair_eq_imp_eq_or_collision hp with ⟨hop, hv⟩ | hcol
      · cases op2Ptr_inj hop
        rcases encodeVal_eq_imp_eq_or_collision hwv1 hwv2 hsv1 hsv2 hv with rfl | hcol
        · rcases ih hwk1 hwk2 hsk1 hsk2 hk with rfl | hcol
          · exact Or.inl rfl
          · exact Or.inr (hcol.mono fun q hq => by
              rcases List.mem_append.mp hq with hq | hq <;> simp [contQueries, hq])
        · exact Or.inr (hcol.mono fun q hq => by
            rcases List.mem_append.mp hq with hq | hq <;> simp [contQueries, hq])
      · exact Or.inr (HasLane1Collision.of_two (by simp [contQueries]) (by simp [contQueries]) hcol)
    · exact Or.inr (HasLane1Collision.of_two (by simp [contQueries]) (by simp [contQueries]) hcol)

/-- Equal `encodeState` 6-wire vectors on well-formed single-block-symbol states imply either
state equality or a lane-1 collision among `stateQueries st1 ++ stateQueries st2`. -/
theorem encodeState_eq_imp_eq_or_collision {st1 st2 : State}
    (hw1 : State.WellFormed st1) (hw2 : State.WellFormed st2)
    (hs1 : State.ShortSyms st1) (hs2 : State.ShortSyms st2)
    (heq : encodeState st1 = encodeState st2) :
    st1 = st2 ∨ HasLane1Collision (stateQueries st1 ++ stateQueries st2) := by
  have hc : encodeControl st1.control = encodeControl st2.control := by
    have h0 := congrArg (fun v : Vector VestaFp 6 => v[0]) heq
    have h1 := congrArg (fun v : Vector VestaFp 6 => v[1]) heq
    cases hc1 : encodeControl st1.control
    cases hc2 : encodeControl st2.control
    simp only [encodeState, hc1, hc2] at h0 h1
    congr
  have he : encodeEnv st1.env = encodeEnv st2.env := by
    have h2 := congrArg (fun v : Vector VestaFp 6 => v[2]) heq
    have h3 := congrArg (fun v : Vector VestaFp 6 => v[3]) heq
    cases he1 : encodeEnv st1.env
    cases he2 : encodeEnv st2.env
    simp only [encodeState, he1, he2] at h2 h3
    congr
  have hk : encodeCont st1.cont = encodeCont st2.cont := by
    have h4 := congrArg (fun v : Vector VestaFp 6 => v[4]) heq
    have h5 := congrArg (fun v : Vector VestaFp 6 => v[5]) heq
    cases hk1 : encodeCont st1.cont
    cases hk2 : encodeCont st2.cont
    simp only [encodeState, hk1, hk2] at h4 h5
    congr
  rcases encodeControl_eq_imp_eq_or_collision hw1.1 hw2.1 hs1.1 hs2.1 hc with hctrl | hcol
  · rcases encodeEnv_eq_imp_eq_or_collision hw1.2.1 hw2.2.1 hs1.2.1 hs2.2.1 he with henv | hcol
    · rcases encodeCont_eq_imp_eq_or_collision hw1.2.2 hw2.2.2 hs1.2.2 hs2.2.2 hk with hcont | hcol
      · cases st1; cases st2
        simp only at hctrl henv hcont
        subst hctrl; subst henv; subst hcont
        exact Or.inl rfl
      · exact Or.inr (hcol.mono fun q hq => by simp only [stateQueries, List.mem_append] at hq ⊢; tauto)
    · exact Or.inr (hcol.mono fun q hq => by simp only [stateQueries, List.mem_append] at hq ⊢; tauto)
  · exact Or.inr (hcol.mono fun q hq => by simp only [stateQueries, List.mem_append] at hq ⊢; tauto)

/-- Equal `commitHash` digests on well-formed single-block-symbol values imply either identical
`(secret, value)` pairs or a lane-1 collision among `commitQueries s1 v1 ++ commitQueries s2 v2`. -/
theorem commitHash_eq_imp_eq_or_collision {s1 s2 : VestaFp} {v1 v2 : Val}
    (hw1 : Val.WellFormed v1) (hw2 : Val.WellFormed v2)
    (hs1 : Val.ShortSyms v1) (hs2 : Val.ShortSyms v2)
    (heq : commitHash s1 v1 = commitHash s2 v2) :
    (s1 = s2 ∧ v1 = v2) ∨ HasLane1Collision (commitQueries s1 v1 ++ commitQueries s2 v2) := by
  rcases poseidonCommHash_eq_imp_eq_or_collision heq with ⟨hs, hv⟩ | hcol
  · rcases encodeVal_eq_imp_eq_or_collision hw1 hw2 hs1 hs2 hv with rfl | hcol
    · exact Or.inl ⟨hs, rfl⟩
    · exact Or.inr (hcol.mono fun q hq => by simp only [commitQueries, List.mem_append, List.mem_cons] at hq ⊢; tauto)
  · exact Or.inr (hcol.mono fun q hq => by simp only [commitQueries, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hq ⊢; tauto)

/-! ## Pointer Value Well-Formedness (`AUD-26`) -/

/-- Canonical `nil` (`hash = 0`) and `u64` (`hash.toNat < 2^64`) invariants on a pointer. -/
def Ptr.WellFormedCanon (p : Ptr VestaFp) : Prop :=
  (p.tag = VM.Tag.nil → p.hash = 0) ∧
  (p.tag = VM.Tag.u64 → p.hash.toNat < 2 ^ 64)

/-- Well-formed runtime value pointer (`tag.toNat < 8`, `nil → hash = 0`, `u64 → hash < 2^64`). -/
def Ptr.WellFormedVal (p : Ptr VestaFp) : Prop :=
  p.tag.toNat < 8 ∧ Ptr.WellFormedCanon p

/-- A well-formed compound/symbol value pointer (`cons`, `sym`, `closure`, `recClosure`) that does
not decode to any well-formed short-symbol `Lang.Val`. Atomic value pointers (`nil`, `num`, `u64`,
`comm`) NEVER satisfy this predicate because every well-formed atomic pointer decodes directly. -/
def IsUndecodedCompoundPtr (p : Ptr VestaFp) : Prop :=
  Ptr.WellFormedVal p ∧
  (p.tag = VM.Tag.cons ∨ p.tag = VM.Tag.sym ∨ p.tag = VM.Tag.closure ∨ p.tag = VM.Tag.recClosure) ∧
  ∀ v : Val, Val.WellFormed v → Val.ShortSyms v → encodeVal v ≠ p

theorem tag_toNat_lt_8_iff (t : VestaFp) :
    t.toNat < 8 ↔
      (t = VM.Tag.nil ∨ t = VM.Tag.cons ∨ t = VM.Tag.sym ∨ t = VM.Tag.num ∨
       t = VM.Tag.u64 ∨ t = VM.Tag.comm ∨ t = VM.Tag.closure ∨ t = VM.Tag.recClosure) := by
  constructor
  · intro hlt
    have hcast : t = VestaFp.ofNat t.toNat := by
      rw [← vestaFp_natCast_eq_ofNat]
      exact (FieldModel.cast_toNat t).symm
    rcases (by omega : t.toNat = 0 ∨ t.toNat = 1 ∨ t.toNat = 2 ∨ t.toNat = 3 ∨
        t.toNat = 4 ∨ t.toNat = 5 ∨ t.toNat = 6 ∨ t.toNat = 7) with
      h | h | h | h | h | h | h | h
    · left; rw [hcast, h]; rfl
    · right; left; rw [hcast, h]; rfl
    · right; right; left; rw [hcast, h]; rfl
    · right; right; right; left; rw [hcast, h]; rfl
    · right; right; right; right; left; rw [hcast, h]; rfl
    · right; right; right; right; right; left; rw [hcast, h]; rfl
    · right; right; right; right; right; right; left; rw [hcast, h]; rfl
    · right; right; right; right; right; right; right; rw [hcast, h]; rfl
  · rintro (rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl) <;> simp

theorem encodeVal_wellFormedVal (v : Val) : Ptr.WellFormedVal (encodeVal v) := by
  refine ⟨Nat.lt_succ_of_le (encodeVal_tag_le_7 v), ?_, ?_⟩
  · intro hnil
    cases v with
    | nil => rfl
    | _ =>
      have := congrArg VestaFp.toNat hnil
      simp [encodeVal] at this
  · intro hu64
    cases v with
    | u64 u =>
      simp only [encodeVal]
      rw [vestaFp_ofNat_toNat_of_lt (lt_trans u.toNat_lt_size pow64_lt_pasta_q)]
      exact u.toNat_lt_size
    | _ =>
      have := congrArg VestaFp.toNat hu64
      simp [encodeVal, VM.nilPtr] at this

theorem encodeControl_wellFormedCanon (c : Control) : Ptr.WellFormedCanon (encodeControl c) := by
  cases c with
  | expr e =>
    cases e with
    | val v => exact (encodeVal_wellFormedVal v).2
    | var _ | lam _ | app _ _ | let_ _ _ | letrec _ _ | if_ _ _ _ | unop _ _ | binop _ _ _ =>
      constructor <;> intro h <;>
        (have := congrArg VestaFp.toNat h; simp [encodeControl, encodeExpr] at this)
  | lookup _ =>
    constructor <;> intro h <;>
      (have := congrArg VestaFp.toNat h; simp [encodeControl] at this)

/-- Every well-formed value pointer either decodes to a well-formed short-symbol `Lang.Val`
(always true for atomic tags `nil`, `num`, `u64`, `comm`) or is an `IsUndecodedCompoundPtr`
(for opaque `cons`, `sym`, `closure`, `recClosure` hashes). -/
theorem wellFormedVal_decodes_or_undecodedCompound {p : Ptr VestaFp} (hwf : Ptr.WellFormedVal p) :
    (∃ v : Val, Val.WellFormed v ∧ Val.ShortSyms v ∧ encodeVal v = p) ∨
      IsUndecodedCompoundPtr p := by
  rcases p with ⟨pt, ph⟩
  rcases (tag_toNat_lt_8_iff pt).mp hwf.1 with
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · left
    refine ⟨.nil, trivial, trivial, ?_⟩
    have hh : ph = 0 := hwf.2.1 rfl
    simp [encodeVal, VM.nilPtr, hh]
  · by_cases hdec : ∃ v : Val, Val.WellFormed v ∧ Val.ShortSyms v ∧ encodeVal v = ⟨VM.Tag.cons, ph⟩
    · exact Or.inl hdec
    · push Not at hdec
      exact Or.inr ⟨hwf, Or.inl rfl, hdec⟩
  · by_cases hdec : ∃ v : Val, Val.WellFormed v ∧ Val.ShortSyms v ∧ encodeVal v = ⟨VM.Tag.sym, ph⟩
    · exact Or.inl hdec
    · push Not at hdec
      exact Or.inr ⟨hwf, Or.inr (Or.inl rfl), hdec⟩
  · exact Or.inl ⟨.num ph, trivial, trivial, rfl⟩
  · left
    have hlt : ph.toNat < 2 ^ 64 := hwf.2.2 rfl
    refine ⟨.u64 (UInt64.ofNat ph.toNat), trivial, trivial, ?_⟩
    have hu : (UInt64.ofNat ph.toNat).toNat = ph.toNat := by
      rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt hlt]
    simp only [encodeVal, hu]
    congr 1
    rw [← vestaFp_natCast_eq_ofNat]
    exact FieldModel.cast_toNat ph
  · exact Or.inl ⟨.comm ph, trivial, trivial, rfl⟩
  · by_cases hdec : ∃ v : Val, Val.WellFormed v ∧ Val.ShortSyms v ∧ encodeVal v = ⟨VM.Tag.closure, ph⟩
    · exact Or.inl hdec
    · push Not at hdec
      exact Or.inr ⟨hwf, Or.inr (Or.inr (Or.inl rfl)), hdec⟩
  · by_cases hdec : ∃ v : Val, Val.WellFormed v ∧ Val.ShortSyms v ∧ encodeVal v = ⟨VM.Tag.recClosure, ph⟩
    · exact Or.inl hdec
    · push Not at hdec
      exact Or.inr ⟨hwf, Or.inr (Or.inr (Or.inr rfl)), hdec⟩

/-! ## `CommOracle.WellFormed` and `CEK.step?` Preservation of `WellFormed` / `ShortSyms` -/

/-- A commitment oracle is well-formed when it is `Valid` (every entry hashes to its key) and
every stored value is `WellFormed` and `ShortSyms`. -/
def CommOracle.WellFormed (co : Lang.CommOracle) : Prop :=
  co.Valid ∧ ∀ h s v, co h = some (s, v) → Lang.Val.WellFormed v ∧ Val.ShortSyms v

private theorem val_ofBool_wf_ss (b : Bool) :
    Lang.Val.WellFormed (Lang.Val.ofBool b) ∧ Val.ShortSyms (Lang.Val.ofBool b) := by
  cases b with
  | false => exact ⟨trivial, trivial⟩
  | true =>
    constructor
    · simp [Lang.Val.ofBool, Lang.Val.WellFormed]
    · change "t".utf8ByteSize ≤ 93; decide

theorem evalOp1_preserves_wf_shortSyms {co : Lang.CommOracle} (hCoWF : CommOracle.WellFormed co)
    {op : Lang.Op1} {v v' : Lang.Val}
    (hw : Lang.Val.WellFormed v) (hs : Val.ShortSyms v)
    (h : Lang.evalOp1 co op v = .ok v') :
    Lang.Val.WellFormed v' ∧ Val.ShortSyms v' := by
  cases op with
  | car =>
    cases v with
    | nil => cases h; exact ⟨trivial, trivial⟩
    | cons a d => cases h; exact ⟨hw.1, hs.1⟩
    | _ => cases h
  | cdr =>
    cases v with
    | nil => cases h; exact ⟨trivial, trivial⟩
    | cons a d => cases h; exact ⟨hw.2, hs.2⟩
    | _ => cases h
  | atom =>
    cases v with
    | cons _ _ => cases h; exact ⟨trivial, trivial⟩
    | _ =>
      cases h
      simpa [Lang.Val.ofBool] using val_ofBool_wf_ss true
  | commit =>
    cases h; exact ⟨trivial, trivial⟩
  | open_ =>
    cases v with
    | comm d | num d =>
      simp only [Lang.evalOp1] at h
      cases hco : co d with
      | none => rw [hco] at h; cases h
      | some p =>
        rw [hco] at h; cases h
        exact hCoWF.2 d p.1 p.2 hco
    | _ => cases h
  | secret =>
    cases v with
    | comm d | num d =>
      simp only [Lang.evalOp1] at h
      cases hco : co d with
      | none => rw [hco] at h; cases h
      | some p => rw [hco] at h; cases h; exact ⟨trivial, trivial⟩
    | _ => cases h
  | num =>
    cases v <;> cases h <;> exact ⟨trivial, trivial⟩
  | u64 =>
    cases v <;> cases h <;> exact ⟨trivial, trivial⟩
  | comm =>
    cases v <;> cases h <;> exact ⟨trivial, trivial⟩

theorem evalOp2_preserves_wf_shortSyms {op : Lang.Op2} {v1 v2 v' : Lang.Val}
    (hw1 : Lang.Val.WellFormed v1) (hw2 : Lang.Val.WellFormed v2)
    (hs1 : Val.ShortSyms v1) (hs2 : Val.ShortSyms v2)
    (h : Lang.evalOp2 op v1 v2 = .ok v') :
    Lang.Val.WellFormed v' ∧ Val.ShortSyms v' := by
  cases op with
  | cons => cases h; exact ⟨⟨hw1, hw2⟩, ⟨hs1, hs2⟩⟩
  | hide => cases v1 <;> cases h; exact ⟨trivial, trivial⟩
  | eq => cases h; exact val_ofBool_wf_ss _
  | numEq =>
    cases v1 <;> cases v2 <;> simp only [Lang.evalOp2] at h <;> cases h
    · exact val_ofBool_wf_ss _
    · exact val_ofBool_wf_ss _
  | add | sub | mul =>
    cases v1 <;> cases v2 <;> cases h <;> exact ⟨trivial, trivial⟩
  | div =>
    cases v1 <;> cases v2 <;> simp only [Lang.evalOp2] at h <;>
      first | cases h | (split at h <;> cases h; exact ⟨trivial, trivial⟩)
  | mod =>
    cases v1 <;> cases v2 <;> simp only [Lang.evalOp2] at h <;>
      first | cases h | (split at h <;> cases h; exact ⟨trivial, trivial⟩)
  | lt | le | gt | ge =>
    cases v1 <;> cases v2 <;> cases h; exact val_ofBool_wf_ss _

theorem state_errorState_wf : State.WellFormed Lang.State.errorState :=
  ⟨trivial, trivial, trivial⟩

theorem state_errorState_ss : State.ShortSyms Lang.State.errorState :=
  ⟨trivial, trivial, trivial⟩

theorem cek_step?_preserves_wf_shortSyms {co : Lang.CommOracle} (hCoWF : CommOracle.WellFormed co)
    {st st' : Lang.State}
    (hw : State.WellFormed st) (hs : State.ShortSyms st)
    (hstep : Lang.CEK.step? co st = some st') :
    State.WellFormed st' ∧ State.ShortSyms st' := by
  rcases st with ⟨ctrl, sEnv, k⟩
  rcases hw with ⟨hwCtrl, hwEnv, hwK⟩
  rcases hs with ⟨hsCtrl, hsEnv, hsK⟩
  by_cases hstop : k = .terminal ∨ k = .error
  · rcases hstop with rfl | rfl <;>
      · simp [Lang.CEK.step?] at hstep; subst hstep
        exact ⟨⟨hwCtrl, hwEnv, hwK⟩, ⟨hsCtrl, hsEnv, hsK⟩⟩
  · push Not at hstop
    cases ctrl with
    | lookup idx =>
      cases k with
      | terminal => exact absurd rfl hstop.1
      | error => exact absurd rfl hstop.2
      | lookup savedEnv origCont =>
        simp only [Lang.CEK.step?] at hstep
        split at hstep <;> cases hstep
        · exact ⟨⟨hwEnv.1, hwK.1, hwK.2⟩, ⟨hsEnv.1, hsK.1, hsK.2⟩⟩
        · exact ⟨⟨hwEnv.2.1, hwK.1, hwK.2⟩, ⟨hsEnv.2.1, hsK.1, hsK.2⟩⟩
        · exact ⟨⟨hwEnv.2.2.1, hwK.1, hwK.2⟩, ⟨hsEnv.2.2.1, hsK.1, hsK.2⟩⟩
        · exact ⟨⟨hwEnv.2.2.2.1, hwK.1, hwK.2⟩, ⟨hsEnv.2.2.2.1, hsK.1, hsK.2⟩⟩
        · exact ⟨⟨Nat.lt_trans (by omega) hwCtrl, hwEnv.2.2.2.2, hwK⟩, ⟨trivial, hsEnv.2.2.2.2, hsK⟩⟩
        · exact ⟨state_errorState_wf, state_errorState_ss⟩
      | _ =>
        simp only [Lang.CEK.step?] at hstep
        cases hstep
        exact ⟨state_errorState_wf, state_errorState_ss⟩
    | expr e =>
      cases e with
      | val v =>
        cases k with
        | terminal => exact absurd rfl hstop.1
        | error => exact absurd rfl hstop.2
        | outermost =>
          simp only [Lang.CEK.step?] at hstep; cases hstep
          exact ⟨⟨hwCtrl, trivial, trivial⟩, ⟨hsCtrl, trivial, trivial⟩⟩
        | arg argE savedEnv k' =>
          simp only [Lang.CEK.step?] at hstep; cases hstep
          exact ⟨⟨hwK.1, hwK.2.1, hwCtrl, hwK.2.2⟩, ⟨hsK.1, hsK.2.1, hsCtrl, hsK.2.2⟩⟩
        | func fnVal k' =>
          cases fnVal with
          | closure body cEnv =>
            simp only [Lang.CEK.step?] at hstep; cases hstep
            exact ⟨⟨hwK.1.1, ⟨hwCtrl, hwK.1.2⟩, hwK.2⟩, ⟨hsK.1.1, ⟨hsCtrl, hsK.1.2⟩, hsK.2⟩⟩
          | recClosure fnBody cEnv =>
            simp only [Lang.CEK.step?] at hstep; cases hstep
            exact ⟨⟨hwK.1.1, ⟨hwCtrl, hwK.1, hwK.1.2⟩, hwK.2⟩,
              ⟨hsK.1.1, ⟨hsCtrl, hsK.1, hsK.1.2⟩, hsK.2⟩⟩
          | _ =>
            simp only [Lang.CEK.step?] at hstep; cases hstep
            exact ⟨state_errorState_wf, state_errorState_ss⟩
        | let_ body savedEnv k' =>
          simp only [Lang.CEK.step?] at hstep; cases hstep
          exact ⟨⟨hwK.1, ⟨hwCtrl, hwK.2.1⟩, hwK.2.2⟩, ⟨hsK.1, ⟨hsCtrl, hsK.2.1⟩, hsK.2.2⟩⟩
        | if_ t e' savedEnv k' =>
          simp only [Lang.CEK.step?] at hstep
          split at hstep <;> cases hstep
          · exact ⟨⟨hwK.2.1, hwK.2.2.1, hwK.2.2.2⟩, ⟨hsK.2.1, hsK.2.2.1, hsK.2.2.2⟩⟩
          · exact ⟨⟨hwK.1, hwK.2.2.1, hwK.2.2.2⟩, ⟨hsK.1, hsK.2.2.1, hsK.2.2.2⟩⟩
        | unop op k' =>
          simp only [Lang.CEK.step?] at hstep
          cases hop : Lang.evalOp1 co op v with
          | ok v' =>
            rw [hop] at hstep; cases hstep
            have ⟨hw', hs'⟩ := evalOp1_preserves_wf_shortSyms hCoWF hwCtrl hsCtrl hop
            exact ⟨⟨hw', hwEnv, hwK⟩, ⟨hs', hsEnv, hsK⟩⟩
          | typeError =>
            rw [hop] at hstep; cases hstep
            exact ⟨state_errorState_wf, state_errorState_ss⟩
          | missingPreimage =>
            rw [hop] at hstep; cases hstep
        | binop1 op a2 savedEnv k' =>
          simp only [Lang.CEK.step?] at hstep; cases hstep
          exact ⟨⟨hwK.1, hwK.2.1, hwCtrl, hwK.2.2⟩, ⟨hsK.1, hsK.2.1, hsCtrl, hsK.2.2⟩⟩
        | binop2 op v1 k' =>
          simp only [Lang.CEK.step?] at hstep
          cases hop : Lang.evalOp2 op v1 v with
          | ok v' =>
            rw [hop] at hstep; cases hstep
            have ⟨hw', hs'⟩ := evalOp2_preserves_wf_shortSyms hwK.1 hwCtrl hsK.1 hsCtrl hop
            exact ⟨⟨hw', hwEnv, hwK.2⟩, ⟨hs', hsEnv, hsK.2⟩⟩
          | error =>
            rw [hop] at hstep; cases hstep
            exact ⟨state_errorState_wf, state_errorState_ss⟩
        | lookup _ _ =>
          simp only [Lang.CEK.step?] at hstep; cases hstep
          exact ⟨state_errorState_wf, state_errorState_ss⟩
      | var idx =>
        have hstep' : Lang.CEK.step? co ⟨.expr (.var idx), sEnv, k⟩ =
            match (generalizing := false) idx, sEnv with
            | 0, v0 :: _ => some ⟨.expr (.val v0), sEnv, k⟩
            | 1, _ :: v1 :: _ => some ⟨.expr (.val v1), sEnv, k⟩
            | 2, _ :: _ :: v2 :: _ => some ⟨.expr (.val v2), sEnv, k⟩
            | 3, _ :: _ :: _ :: v3 :: _ => some ⟨.expr (.val v3), sEnv, k⟩
            | idx' + 4, _ :: _ :: _ :: _ :: rest4 => some ⟨.lookup idx', rest4, .lookup sEnv k⟩
            | _, _ => some Lang.State.errorState := by
          cases k with
          | terminal => exact absurd rfl hstop.1
          | error => exact absurd rfl hstop.2
          | _ => rfl
        rw [hstep'] at hstep
        split at hstep <;> cases hstep
        · exact ⟨⟨hwEnv.1, hwEnv, hwK⟩, ⟨hsEnv.1, hsEnv, hsK⟩⟩
        · exact ⟨⟨hwEnv.2.1, hwEnv, hwK⟩, ⟨hsEnv.2.1, hsEnv, hsK⟩⟩
        · exact ⟨⟨hwEnv.2.2.1, hwEnv, hwK⟩, ⟨hsEnv.2.2.1, hsEnv, hsK⟩⟩
        · exact ⟨⟨hwEnv.2.2.2.1, hwEnv, hwK⟩, ⟨hsEnv.2.2.2.1, hsEnv, hsK⟩⟩
        · exact ⟨⟨Nat.lt_trans (by omega) hwCtrl, hwEnv.2.2.2.2, hwEnv, hwK⟩, ⟨trivial, hsEnv.2.2.2.2, hsEnv, hsK⟩⟩
        · exact ⟨state_errorState_wf, state_errorState_ss⟩
      | lam body =>
        have hstep' : Lang.CEK.step? co ⟨.expr (.lam body), sEnv, k⟩ =
            some ⟨.expr (.val (.closure body sEnv)), sEnv, k⟩ := by
          cases k with
          | terminal => exact absurd rfl hstop.1
          | error => exact absurd rfl hstop.2
          | _ => rfl
        rw [hstep'] at hstep; cases hstep
        exact ⟨⟨⟨hwCtrl, hwEnv⟩, hwEnv, hwK⟩, ⟨⟨hsCtrl, hsEnv⟩, hsEnv, hsK⟩⟩
      | letrec fnBody body =>
        have hstep' : Lang.CEK.step? co ⟨.expr (.letrec fnBody body), sEnv, k⟩ =
            some ⟨.expr body, .recClosure fnBody sEnv :: sEnv, k⟩ := by
          cases k with
          | terminal => exact absurd rfl hstop.1
          | error => exact absurd rfl hstop.2
          | _ => rfl
        rw [hstep'] at hstep; cases hstep
        exact ⟨⟨hwCtrl.2, ⟨⟨hwCtrl.1, hwEnv⟩, hwEnv⟩, hwK⟩,
          ⟨hsCtrl.2, ⟨⟨hsCtrl.1, hsEnv⟩, hsEnv⟩, hsK⟩⟩
      | app fnE argE =>
        have hstep' : Lang.CEK.step? co ⟨.expr (.app fnE argE), sEnv, k⟩ =
            some ⟨.expr fnE, sEnv, .arg argE sEnv k⟩ := by
          cases k with
          | terminal => exact absurd rfl hstop.1
          | error => exact absurd rfl hstop.2
          | _ => rfl
        rw [hstep'] at hstep; cases hstep
        exact ⟨⟨hwCtrl.1, hwEnv, hwCtrl.2, hwEnv, hwK⟩, ⟨hsCtrl.1, hsEnv, hsCtrl.2, hsEnv, hsK⟩⟩
      | let_ rhs body =>
        have hstep' : Lang.CEK.step? co ⟨.expr (.let_ rhs body), sEnv, k⟩ =
            some ⟨.expr rhs, sEnv, .let_ body sEnv k⟩ := by
          cases k with
          | terminal => exact absurd rfl hstop.1
          | error => exact absurd rfl hstop.2
          | _ => rfl
        rw [hstep'] at hstep; cases hstep
        exact ⟨⟨hwCtrl.1, hwEnv, hwCtrl.2, hwEnv, hwK⟩, ⟨hsCtrl.1, hsEnv, hsCtrl.2, hsEnv, hsK⟩⟩
      | if_ c t el =>
        have hstep' : Lang.CEK.step? co ⟨.expr (.if_ c t el), sEnv, k⟩ =
            some ⟨.expr c, sEnv, .if_ t el sEnv k⟩ := by
          cases k with
          | terminal => exact absurd rfl hstop.1
          | error => exact absurd rfl hstop.2
          | _ => rfl
        rw [hstep'] at hstep; cases hstep
        exact ⟨⟨hwCtrl.1, hwEnv, hwCtrl.2.1, hwCtrl.2.2, hwEnv, hwK⟩,
          ⟨hsCtrl.1, hsEnv, hsCtrl.2.1, hsCtrl.2.2, hsEnv, hsK⟩⟩
      | unop op argE =>
        have hstep' : Lang.CEK.step? co ⟨.expr (.unop op argE), sEnv, k⟩ =
            some ⟨.expr argE, sEnv, .unop op k⟩ := by
          cases k with
          | terminal => exact absurd rfl hstop.1
          | error => exact absurd rfl hstop.2
          | _ => rfl
        rw [hstep'] at hstep; cases hstep
        exact ⟨⟨hwCtrl, hwEnv, hwK⟩, ⟨hsCtrl, hsEnv, hsK⟩⟩
      | binop op a1 a2 =>
        have hstep' : Lang.CEK.step? co ⟨.expr (.binop op a1 a2), sEnv, k⟩ =
            some ⟨.expr a1, sEnv, .binop1 op a2 sEnv k⟩ := by
          cases k with
          | terminal => exact absurd rfl hstop.1
          | error => exact absurd rfl hstop.2
          | _ => rfl
        rw [hstep'] at hstep; cases hstep
        exact ⟨⟨hwCtrl.1, hwEnv, hwCtrl.2, hwEnv, hwK⟩, ⟨hsCtrl.1, hsEnv, hsCtrl.2, hsEnv, hsK⟩⟩

end LurkProofs.VM
