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

theorem isActiveDomainTag_pair (a b : Ptr VestaFp) : IsActiveDomainTag (pairPermInput a b)[0] := Or.inl rfl
theorem isActiveDomainTag_comm (s : VestaFp) (p : Ptr VestaFp) : IsActiveDomainTag (commPermInput s p)[0] := Or.inr (Or.inl rfl)
theorem isActiveDomainTag_sym (acc : VestaFp) (b : Vector VestaFp 3) : IsActiveDomainTag (symPermInput acc b)[0] := Or.inr (Or.inr rfl)

theorem allActiveDomainTags_nil : AllActiveDomainTags [] := fun _ h => by cases h
theorem allActiveDomainTags_cons {q : Vector VestaFp 5} {qs : List (Vector VestaFp 5)}
    (hq : IsActiveDomainTag q[0]) (hqs : AllActiveDomainTags qs) : AllActiveDomainTags (q :: qs) :=
  fun x hx => by rcases List.mem_cons.mp hx with rfl | hx'; exacts [hq, hqs x hx']
theorem allActiveDomainTags_append {qs1 qs2 : List (Vector VestaFp 5)}
    (h1 : AllActiveDomainTags qs1) (h2 : AllActiveDomainTags qs2) : AllActiveDomainTags (qs1 ++ qs2) :=
  fun x hx => by rcases List.mem_append.mp hx with hx1 | hx2; exacts [h1 x hx1, h2 x hx2]

/-- Explicit finite-query subset relation on width-5 Poseidon query lists (`§4.2`). -/
def QuerySub (qs1 qs2 : List (Vector VestaFp 5)) : Prop := ∀ q ∈ qs1, q ∈ qs2

@[grind .] theorem querySub_refl (qs : List (Vector VestaFp 5)) : QuerySub qs qs := fun _ h => h
@[grind →] theorem querySub_trans {qs1 qs2 qs3 : List (Vector VestaFp 5)}
    (h12 : QuerySub qs1 qs2) (h23 : QuerySub qs2 qs3) : QuerySub qs1 qs3 := fun q hq => h23 q (h12 q hq)
@[grind .] theorem querySub_nil (qs : List (Vector VestaFp 5)) : QuerySub [] qs := fun _ h => by cases h
@[grind =] theorem querySub_cons_left {q : Vector VestaFp 5} {qs1 qs2 : List (Vector VestaFp 5)} :
    QuerySub (q :: qs1) qs2 ↔ q ∈ qs2 ∧ QuerySub qs1 qs2 := by simp only [QuerySub, List.mem_cons]; grind
@[grind ←] theorem querySub_cons_right {q : Vector VestaFp 5} {qs1 qs2 : List (Vector VestaFp 5)}
    (h : QuerySub qs1 qs2) : QuerySub qs1 (q :: qs2) := fun x hx => List.mem_cons_of_mem q (h x hx)
@[grind ←] theorem querySub_append_left {qs qs1 qs2 : List (Vector VestaFp 5)}
    (h : QuerySub qs qs1) : QuerySub qs (qs1 ++ qs2) := fun q hq => List.mem_append_left qs2 (h q hq)
@[grind ←] theorem querySub_append_right {qs qs1 qs2 : List (Vector VestaFp 5)}
    (h : QuerySub qs qs2) : QuerySub qs (qs1 ++ qs2) := fun q hq => List.mem_append_right qs1 (h q hq)
@[grind =] theorem querySub_append_iff {qs1 qs2 qs3 : List (Vector VestaFp 5)} :
    QuerySub (qs1 ++ qs2) qs3 ↔ QuerySub qs1 qs3 ∧ QuerySub qs2 qs3 := by simp only [QuerySub, List.mem_append]; grind
@[grind →] theorem querySub_mem {qs1 qs2 : List (Vector VestaFp 5)}
    (hsub : QuerySub qs1 qs2) {q : Vector VestaFp 5} (hq : q ∈ qs1) : q ∈ qs2 := hsub q hq

/-- Explicit finite-query lane-1 collision predicate on `Lang.poseidonT5Params` (`AUD-27`,
revising `D60`): two distinct width-5 permutation inputs in `qs` produce equal lane-1 outputs. -/
def HasLane1Collision (qs : List (Vector VestaFp 5)) : Prop :=
  ∃ x ∈ qs, ∃ y ∈ qs,
    x ≠ y ∧ (poseidonPerm Lang.poseidonT5Params x)[1] = (poseidonPerm Lang.poseidonT5Params y)[1]

theorem HasLane1Collision.mono {qs1 qs2 : List (Vector VestaFp 5)}
    (hsub : ∀ q ∈ qs1, q ∈ qs2) (h : HasLane1Collision qs1) : HasLane1Collision qs2 := by
  rcases h with ⟨x, hx, y, hy, hne, heq⟩; exact ⟨x, hsub x hx, y, hsub y hy, hne, heq⟩
@[grind →] theorem HasLane1Collision.of_sub {qs1 qs2 : List (Vector VestaFp 5)}
    (hsub : QuerySub qs1 qs2) (h : HasLane1Collision qs1) : HasLane1Collision qs2 := h.mono hsub
@[grind ←] theorem HasLane1Collision.append_left {qs1 qs2 : List (Vector VestaFp 5)}
    (h : HasLane1Collision qs1) : HasLane1Collision (qs1 ++ qs2) := h.mono fun _ hq => List.mem_append_left qs2 hq
@[grind ←] theorem HasLane1Collision.append_right {qs1 qs2 : List (Vector VestaFp 5)}
    (h : HasLane1Collision qs2) : HasLane1Collision (qs1 ++ qs2) := h.mono fun _ hq => List.mem_append_right qs1 hq
theorem HasLane1Collision.of_pair {qs : List (Vector VestaFp 5)} {x y : Vector VestaFp 5}
    (hx : x ∈ qs) (hy : y ∈ qs) (hne : x ≠ y)
    (heq : (poseidonPerm Lang.poseidonT5Params x)[1] = (poseidonPerm Lang.poseidonT5Params y)[1]) :
    HasLane1Collision qs := ⟨x, hx, y, hy, hne, heq⟩
@[grind →] theorem HasLane1Collision.of_two {qs : List (Vector VestaFp 5)} {x y : Vector VestaFp 5}
    (hx : x ∈ qs) (hy : y ∈ qs) (h : HasLane1Collision [x, y]) : HasLane1Collision qs :=
  h.mono fun q hq => by grind

attribute [grind ext] Ptr.ext

/-! ### Regression Check (`AUD-27`): Old Closed `PoseidonCollision` vs Finite `HasLane1Collision` -/

/-- Regression witness (`AUD-27`): the old unconstrained closed existential on lane 1 of
`poseidonPerm Lang.poseidonT5Params` is unconditionally provable from permutation bijectivity. -/
theorem oldPoseidonCollision_provable :
    ∃ x y : Vector VestaFp 5,
      x ≠ y ∧ (poseidonPerm Lang.poseidonT5Params x)[1] = (poseidonPerm Lang.poseidonT5Params y)[1] := by
  have hbij : Function.Bijective (poseidonPerm Lang.poseidonT5Params) := Lurk.neptuneVestaFpT5_bijective
  obtain ⟨x, hx⟩ := hbij.surjective (#v[0, 0, 0, 0, 0] : Vector VestaFp 5)
  obtain ⟨y, hy⟩ := hbij.surjective (#v[1, 0, 0, 0, 0] : Vector VestaFp 5)
  refine ⟨x, y, fun hxy => ?_, by rw [hx, hy]; rfl⟩
  rw [hxy, hy] at hx; exact absurd (congrArg (fun v : Vector VestaFp 5 => v[0]) hx) (by decide)

theorem not_hasLane1Collision_nil : ¬ HasLane1Collision [] := by rintro ⟨_, hx, _⟩; cases hx
theorem not_hasLane1Collision_singleton (q : Vector VestaFp 5) : ¬ HasLane1Collision [q] := by
  rintro ⟨x, hx, y, hy, hne, _⟩; grind

/-! ## `VestaFp.ofNat`, Tag, and Operator Injectivity -/

theorem vestaFp_natCast_eq_ofNat (n : Nat) : ((n : Nat) : VestaFp) = VestaFp.ofNat n := rfl
theorem vestaFp_ofNat_toNat_of_lt {n : Nat} (hn : n < Pasta.q) :
    (VestaFp.ofNat n).toNat = n := by rw [VestaFp.toNat_natCast, Nat.mod_eq_of_lt hn]
theorem vestaFp_ofNat_inj_of_lt {a b : Nat} (ha : a < Pasta.q) (hb : b < Pasta.q)
    (h : VestaFp.ofNat a = VestaFp.ofNat b) : a = b := by
  simpa [vestaFp_ofNat_toNat_of_lt ha, vestaFp_ofNat_toNat_of_lt hb] using congrArg VestaFp.toNat h
theorem vestaFp_ofNat_ne_of_lt {a b : Nat} (ha : a < Pasta.q) (hb : b < Pasta.q)
    (hne : a ≠ b) : VestaFp.ofNat a ≠ VestaFp.ofNat b := fun h => hne (vestaFp_ofNat_inj_of_lt ha hb h)
theorem pow64_lt_pasta_q : 2 ^ 64 < Pasta.q := by decide
theorem pow248_lt_pasta_q : 2 ^ 248 < Pasta.q := by decide
theorem hundred_lt_pasta_q : 100 < Pasta.q := by decide
theorem u64_ofNat_inj {u1 u2 : UInt64} (h : VestaFp.ofNat u1.toNat = VestaFp.ofNat u2.toNat) : u1 = u2 :=
  UInt64.toNat_inj.mp (vestaFp_ofNat_inj_of_lt
    (lt_trans u1.toNat_lt_size pow64_lt_pasta_q) (lt_trans u2.toNat_lt_size pow64_lt_pasta_q) h)
theorem op1_code_lt (op : Op1) : op.code < Pasta.q :=
  lt_trans (by cases op <;> decide : op.code < 100) hundred_lt_pasta_q
theorem op1_code_inj {o1 o2 : Op1} (h : o1.code = o2.code) : o1 = o2 := by
  cases o1 <;> cases o2 <;> simp [Op1.code] at h ⊢
theorem op1Ptr_inj {o1 o2 : Op1} (h : VM.op1Ptr o1 = VM.op1Ptr o2) : o1 = o2 :=
  op1_code_inj (vestaFp_ofNat_inj_of_lt (op1_code_lt o1) (op1_code_lt o2) (congrArg Ptr.hash h))
theorem op2_code_lt (op : Op2) : op.code < Pasta.q :=
  lt_trans (by cases op <;> decide : op.code < 100) hundred_lt_pasta_q
theorem op2_code_inj {o1 o2 : Op2} (h : o1.code = o2.code) : o1 = o2 := by
  cases o1 <;> cases o2 <;> simp [Op2.code] at h ⊢
theorem op2Ptr_inj {o1 o2 : Op2} (h : VM.op2Ptr o1 = VM.op2Ptr o2) : o1 = o2 :=
  op2_code_inj (vestaFp_ofNat_inj_of_lt (op2_code_lt o1) (op2_code_lt o2) (congrArg Ptr.hash h))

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

private theorem perm_inj_or_col {P : Prop} {x y : Vector VestaFp 5} (hinj : x = y → P)
    (h : (poseidonPerm Lang.poseidonT5Params x)[1] = (poseidonPerm Lang.poseidonT5Params y)[1]) :
    P ∨ HasLane1Collision [x, y] :=
  if hxy : x = y then Or.inl (hinj hxy) else Or.inr ⟨x, by simp, y, by simp, hxy, h⟩

theorem hashPair_eq_imp_eq_or_collision {a1 b1 a2 b2 : Ptr VestaFp}
    (h : hashPair a1 b1 = hashPair a2 b2) :
    (a1 = a2 ∧ b1 = b2) ∨ HasLane1Collision [pairPermInput a1 b1, pairPermInput a2 b2] :=
  perm_inj_or_col (fun hv => ⟨Ptr.ext (congrArg (·[1]) hv) (congrArg (·[2]) hv),
    Ptr.ext (congrArg (·[3]) hv) (congrArg (·[4]) hv)⟩) h

@[grind →] theorem hashPair_inj_or_col {a1 b1 a2 b2 : Ptr VestaFp}
    (h : hashPair a1 b1 = hashPair a2 b2) :
    (a1 = a2 ∧ b1 = b2) ∨ HasLane1Collision [pairPermInput a1 b1, pairPermInput a2 b2] :=
  hashPair_eq_imp_eq_or_collision h

theorem mkPair_eq_imp_eq_or_collision {a1 b1 a2 b2 : Ptr VestaFp}
    (h : mkPair a1 b1 = mkPair a2 b2) :
    (a1 = a2 ∧ b1 = b2) ∨ HasLane1Collision [pairPermInput a1 b1, pairPermInput a2 b2] :=
  hashPair_eq_imp_eq_or_collision (congrArg Ptr.hash h)

@[grind →] theorem mkPair_inj_or_col {a1 b1 a2 b2 : Ptr VestaFp}
    (h : mkPair a1 b1 = mkPair a2 b2) :
    (a1 = a2 ∧ b1 = b2) ∨ HasLane1Collision [pairPermInput a1 b1, pairPermInput a2 b2] :=
  mkPair_eq_imp_eq_or_collision h

theorem poseidonCommHash_eq_imp_eq_or_collision {s1 s2 : VestaFp} {p1 p2 : Ptr VestaFp}
    (h : poseidonCommHash s1 p1 = poseidonCommHash s2 p2) :
    (s1 = s2 ∧ p1 = p2) ∨ HasLane1Collision [commPermInput s1 p1, commPermInput s2 p2] :=
  perm_inj_or_col (fun hv => ⟨congrArg (·[1]) hv, Ptr.ext (congrArg (·[2]) hv) (congrArg (·[3]) hv)⟩) h

@[grind →] theorem poseidonCommHash_inj_or_col {s1 s2 : VestaFp} {p1 p2 : Ptr VestaFp}
    (h : poseidonCommHash s1 p1 = poseidonCommHash s2 p2) :
    (s1 = s2 ∧ p1 = p2) ∨ HasLane1Collision [commPermInput s1 p1, commPermInput s2 p2] :=
  poseidonCommHash_eq_imp_eq_or_collision h

theorem hashSymStep_eq_imp_eq_or_collision {acc1 acc2 : VestaFp} {b1 b2 : Vector VestaFp 3}
    (h : hashSymStep acc1 b1 = hashSymStep acc2 b2) :
    (acc1 = acc2 ∧ b1 = b2) ∨ HasLane1Collision [symPermInput acc1 b1, symPermInput acc2 b2] :=
  perm_inj_or_col (fun hv => ⟨congrArg (·[1]) hv, by
    ext i hi; match i with | 0 => exact congrArg (·[2]) hv | 1 => exact congrArg (·[3]) hv | 2 => exact congrArg (·[4]) hv⟩) h

/-! ## Symbol Byte/Limb/Block Encoding and `hashSym` Injectivity -/

theorem bytesToNatLE_lt (bs : List UInt8) : bytesToNatLE bs < 256 ^ bs.length := by
  induction bs with
  | nil => simp [bytesToNatLE]
  | cons b _ ih => have : b.toNat < 256 := b.toNat_lt_size; simp [bytesToNatLE, Nat.pow_succ]; omega

private theorem bytesToNatLE_lt_pasta_q {bs : List UInt8} (hle : bs.length ≤ 31) :
    bytesToNatLE bs < Pasta.q :=
  lt_trans (lt_of_lt_of_le (bytesToNatLE_lt bs) ((by decide : 256 ^ 31 = 2 ^ 248) ▸
    Nat.pow_le_pow_right (by omega) hle)) pow248_lt_pasta_q

theorem bytesToNatLE_inj_of_length_eq {bs1 bs2 : List UInt8}
    (hlen : bs1.length = bs2.length) (h : bytesToNatLE bs1 = bytesToNatLE bs2) : bs1 = bs2 := by
  induction bs1 generalizing bs2 with
  | nil => cases bs2 <;> simp at hlen ⊢
  | cons b1 r1 ih => cases bs2 with
    | nil => simp at hlen
    | cons b2 r2 =>
      simp only [bytesToNatLE] at h
      have : b1.toNat < 256 := b1.toNat_lt_size; have : b2.toNat < 256 := b2.toNat_lt_size
      rw [UInt8.toNat_inj.mp (by omega : b1.toNat = b2.toNat), ih (by simpa using hlen) (by omega)]

theorem chunkList_length_eq_of_length_eq {α : Type} {k : Nat} (hk : 0 < k)
    {xs ys : List α} (hlen : xs.length = ys.length) :
    (chunkList k hk xs).length = (chunkList k hk ys).length := by
  induction h : xs.length using Nat.strongRecOn generalizing xs ys with
  | ind n ih => match xs, ys with
    | [], [] => rfl
    | x :: xs', y :: ys' =>
      rw [chunkList, chunkList]; simp only [List.length_cons]
      exact congrArg (· + 1) (ih _ (by simp at h ⊢; omega) (by simp [hlen]) rfl)
    | [], _ :: _ | _ :: _, [] => simp at hlen

theorem chunkList_map_bytesToNatLE_inj {k : Nat} (hk : 0 < k) (hk31 : k ≤ 31)
    {xs ys : List UInt8} (hlen : xs.length = ys.length)
    (h : (chunkList k hk xs).map (fun c => VestaFp.ofNat (bytesToNatLE c)) =
         (chunkList k hk ys).map (fun c => VestaFp.ofNat (bytesToNatLE c))) : xs = ys := by
  induction hn : xs.length using Nat.strongRecOn generalizing xs ys with
  | ind n ih => match xs, ys with
    | [], [] => rfl
    | x :: xs', y :: ys' =>
      rw [chunkList, chunkList] at h; simp only [List.map_cons, List.cons.injEq] at h
      have htake := bytesToNatLE_inj_of_length_eq (by simp [hlen]) (vestaFp_ofNat_inj_of_lt
        (bytesToNatLE_lt_pasta_q (by simp; omega)) (bytesToNatLE_lt_pasta_q (by simp; omega)) h.1)
      have hdrop := ih _ (by simp at hn ⊢; omega) (by simp [hlen]) h.2 rfl
      rw [← List.take_append_drop k (x :: xs'), ← List.take_append_drop k (y :: ys'), htake, hdrop]
    | [], _ :: _ | _ :: _, [] => simp at hlen

theorem limbsToBlocks_inj_of_length_eq {l1 l2 : List VestaFp}
    (hlen : l1.length = l2.length) (h : limbsToBlocks l1 = limbsToBlocks l2) : l1 = l2 := by
  induction hn : l1.length using Nat.strongRecOn generalizing l1 l2 with
  | ind n ih => match l1, l2 with
    | [], [] => rfl
    | [a1], [a2] =>
      simp only [limbsToBlocks, List.cons.injEq, and_true] at h
      have : a1 = a2 := congrArg (fun v : Vector VestaFp 3 => v[0]) h; rw [this]
    | [a1, b1], [a2, b2] =>
      simp only [limbsToBlocks, List.cons.injEq, and_true] at h
      have : a1 = a2 := congrArg (fun v : Vector VestaFp 3 => v[0]) h
      have : b1 = b2 := congrArg (fun v : Vector VestaFp 3 => v[1]) h; rw [‹a1 = a2›, ‹b1 = b2›]
    | a1 :: b1 :: c1 :: r1, a2 :: b2 :: c2 :: r2 =>
      simp only [limbsToBlocks, List.cons.injEq] at h
      have : a1 = a2 := congrArg (fun v : Vector VestaFp 3 => v[0]) h.1
      have : b1 = b2 := congrArg (fun v : Vector VestaFp 3 => v[1]) h.1
      have : c1 = c2 := congrArg (fun v : Vector VestaFp 3 => v[2]) h.1
      rw [‹a1 = a2›, ‹b1 = b2›, ‹c1 = c2›, ih _ (by simp at hn; omega) (by simpa using hlen) h.2 rfl]
    | [], _ :: _ | _ :: _, [] | [_], _ :: _ :: _ | _ :: _ :: _, [_]
    | [_, _], _ :: _ :: _ :: _ | _ :: _ :: _ :: _, [_, _] => simp at hlen

/-- Explicit list of width-5 Poseidon queries executed by `bs.foldl hashSymStep acc`. -/
def symFoldQueries (acc : VestaFp) : List (Vector VestaFp 3) → List (Vector VestaFp 5)
  | [] => []
  | b :: bs => symPermInput acc b :: symFoldQueries (hashSymStep acc b) bs

theorem symFoldQueries_append (acc : VestaFp) (bs1 bs2 : List (Vector VestaFp 3)) :
    symFoldQueries acc (bs1 ++ bs2) =
      symFoldQueries acc bs1 ++ symFoldQueries (bs1.foldl hashSymStep acc) bs2 := by
  induction bs1 generalizing acc with
  | nil => rfl | cons b bs1 ih => simp only [List.cons_append, symFoldQueries, List.foldl_cons, ih]

theorem allActiveDomainTags_symFoldQueries (acc : VestaFp) (bs : List (Vector VestaFp 3)) :
    AllActiveDomainTags (symFoldQueries acc bs) := by
  induction bs generalizing acc with
  | nil => exact allActiveDomainTags_nil | cons b bs ih => exact allActiveDomainTags_cons (isActiveDomainTag_sym acc b) (ih _)

/-- Explicit list of width-5 Poseidon queries executed by `hashSym s`. -/
def symQueries (s : String) : List (Vector VestaFp 5) :=
  let acc0 := VestaFp.ofNat s.utf8ByteSize
  match limbsToBlocks (symToLimbs s) with
  | [] => [symPermInput acc0 #v[0, 0, 0]]
  | blocks => symFoldQueries acc0 blocks

theorem allActiveDomainTags_symQueries (s : String) : AllActiveDomainTags (symQueries s) := by
  unfold symQueries; cases limbsToBlocks (symToLimbs s) with
  | nil => exact allActiveDomainTags_cons (isActiveDomainTag_sym _ _) allActiveDomainTags_nil
  | cons b bs => exact allActiveDomainTags_symFoldQueries _ (b :: bs)

private theorem foldl_hashSymStep_eq_imp_eq_or_collision
    {acc1 acc2 : VestaFp} {bs1 bs2 : List (Vector VestaFp 3)} (hlen : bs1.length = bs2.length)
    (h : bs1.foldl hashSymStep acc1 = bs2.foldl hashSymStep acc2) :
    (acc1 = acc2 ∧ bs1 = bs2) ∨ HasLane1Collision (symFoldQueries acc1 bs1 ++ symFoldQueries acc2 bs2) := by
  induction bs1 using List.reverseRecOn generalizing bs2 with
  | nil => cases bs2 <;> simp at hlen; exact Or.inl ⟨h, rfl⟩
  | append_singleton init1 last1 ih => cases bs2 using List.reverseRecOn with
    | nil => simp at hlen
    | append_singleton init2 last2 =>
      simp only [List.foldl_append, List.foldl_cons, List.foldl_nil] at h
      rcases hashSymStep_eq_imp_eq_or_collision h with ⟨hacc, hlast⟩ | hcol
      · rcases ih (by simpa using hlen) hacc with ⟨hacc0, hinit⟩ | hcol
        · exact Or.inl ⟨hacc0, by rw [hinit, hlast]⟩
        · exact Or.inr (hcol.mono fun q hq => by simp only [symFoldQueries_append, List.mem_append] at hq ⊢; tauto)
      · exact Or.inr (HasLane1Collision.of_two (by simp [symFoldQueries_append, symFoldQueries])
          (by simp [symFoldQueries_append, symFoldQueries]) hcol)

private theorem byteArray_toList_loop_eq (bs : ByteArray) (i : Nat) (r : List UInt8) :
    ByteArray.toList.loop bs i r = r.reverse ++ bs.data.toList.drop i := by
  induction hn : bs.size - i generalizing i r with
  | zero =>
    rw [ByteArray.toList.loop.eq_1]
    have hle : bs.data.toList.length ≤ i := by rw [Array.length_toList]; change bs.size ≤ i; omega
    simp [show ¬ i < bs.size by omega, List.drop_eq_nil_of_le hle]
  | succ k ih =>
    have hlt : i < bs.size := by omega
    rw [ByteArray.toList.loop.eq_1]; simp only [hlt, ↓reduceIte]; rw [ih (i + 1) _ (by omega)]
    have hget : bs.get! i = bs.data.toList[i]'(by rw [Array.length_toList]; exact hlt) := by
      change bs.data[i]! = _; rw [getElem!_pos bs.data i hlt, Array.getElem_toList]
    simp only [List.reverse_cons, List.append_assoc, List.singleton_append]; rw [hget, List.cons_getElem_drop_succ]

private theorem byteArray_toList_eq (bs : ByteArray) : bs.toList = bs.data.toList := by
  simp [ByteArray.toList, byteArray_toList_loop_eq]
private theorem string_toUTF8_toList_length (s : String) : s.toUTF8.toList.length = s.utf8ByteSize := by
  change s.toByteArray.toList.length = _; simp [byteArray_toList_eq, String.size_toByteArray]
private theorem string_eq_of_toUTF8_toList_eq {s1 s2 : String} (h : s1.toUTF8.toList = s2.toUTF8.toList) : s1 = s2 := by
  apply String.toByteArray_inj.mp; cases h1 : s1.toByteArray; cases h2 : s2.toByteArray
  change s1.toByteArray.toList = s2.toByteArray.toList at h
  simp only [byteArray_toList_eq, h1, h2, Array.toList_inj] at h; rw [h]
private theorem toUTF8_eq_nil {s : String} (h : s.utf8ByteSize = 0) : s.toUTF8.toList = [] :=
  List.eq_nil_of_length_eq_zero (by rw [string_toUTF8_toList_length, h])

private theorem chunkList_length_le {α : Type} {k : Nat} (hk : 0 < k) :
    ∀ n (xs : List α), xs.length ≤ n * k → (chunkList k hk xs).length ≤ n
  | 0, [], _ => by simp [chunkList] | 0, _ :: _, h => by simp at h | n + 1, [], _ => by simp [chunkList]
  | n + 1, x :: xs', h => by
    rw [chunkList]; simp only [List.length_cons]
    have := chunkList_length_le hk n ((x :: xs').drop k) (by simp [Nat.succ_mul] at h ⊢; omega); omega

private theorem sym_blocks_nil_iff (s : String) : limbsToBlocks (symToLimbs s) = [] ↔ s.utf8ByteSize = 0 := by
  have h1 : ∀ l : List VestaFp, limbsToBlocks l = [] ↔ l = [] := fun l => by
    rcases l with _ | ⟨_, _ | ⟨_, _ | _⟩⟩ <;> simp [limbsToBlocks]
  have h2 : ∀ xs : List UInt8, chunkList 31 (by omega) xs = [] ↔ xs = [] := fun xs => by cases xs <;> simp [chunkList]
  rw [h1, show symToLimbs s = [] ↔ s.toUTF8.toList = [] by simp [symToLimbs, h2],
    ← List.length_eq_zero_iff, string_toUTF8_toList_length]

private theorem sym_blocks_len_one {s : String} (hne : s.utf8ByteSize ≠ 0) (hle : s.utf8ByteSize ≤ 93) :
    ∃ b, limbsToBlocks (symToLimbs s) = [b] := by
  have hle3 : (symToLimbs s).length ≤ 3 := by
    simpa [symToLimbs] using chunkList_length_le (by omega) 3 s.toUTF8.toList (by rw [string_toUTF8_toList_length]; omega)
  have hne' : limbsToBlocks (symToLimbs s) ≠ [] := fun h => hne ((sym_blocks_nil_iff s).mp h)
  rcases hl : symToLimbs s with _ | ⟨a, _ | ⟨b, _ | ⟨c, _ | _⟩⟩⟩
  · exact absurd (by rw [hl]; rfl) hne'
  · exact ⟨#v[a, 0, 0], rfl⟩
  · exact ⟨#v[a, b, 0], rfl⟩
  · exact ⟨#v[a, b, c], rfl⟩
  · rw [hl] at hle3; simp at hle3; omega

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
    have hb2 : limbsToBlocks (symToLimbs s2) = [] := List.eq_nil_of_length_eq_zero (by simpa [hb1] using hblks.symm)
    exact Or.inl (string_eq_of_toUTF8_toList_eq
      ((toUTF8_eq_nil ((sym_blocks_nil_iff _).mp hb1)).trans (toUTF8_eq_nil ((sym_blocks_nil_iff _).mp hb2)).symm))
  | cons b1 bs1 => cases hb2 : limbsToBlocks (symToLimbs s2) with
    | nil => simp [hb1, hb2] at hblks
    | cons b2 bs2 =>
      rw [hb1, hb2] at h hblks
      rcases foldl_hashSymStep_eq_imp_eq_or_collision hblks h with ⟨hacc, hbeq⟩ | hcol
      · have hbytes_len : s1.toUTF8.toList.length = s2.toUTF8.toList.length := by
          rw [string_toUTF8_toList_length, string_toUTF8_toList_length, vestaFp_ofNat_inj_of_lt h1 h2 hacc]
        have hlimbs_eq : symToLimbs s1 = symToLimbs s2 := limbsToBlocks_inj_of_length_eq
          (by simpa [symToLimbs] using chunkList_length_eq_of_length_eq (by omega) hbytes_len) (by rw [hb1, hb2, hbeq])
        exact Or.inl (string_eq_of_toUTF8_toList_eq (chunkList_map_bytesToNatLE_inj (by omega) (by omega) hbytes_len hlimbs_eq))
      · exact Or.inr (by unfold symQueries; rw [hb1, hb2]; exact hcol)

private theorem hashSym_col_of_zero_pos {s1 s2 : String}
    (hz1 : s1.utf8ByteSize = 0) (hz2 : s2.utf8ByteSize ≠ 0) (h2 : s2.utf8ByteSize ≤ 93)
    (h : hashSym s1 = hashSym s2) : HasLane1Collision (symQueries s1 ++ symQueries s2) := by
  obtain ⟨b2, hb2⟩ := sym_blocks_len_one hz2 h2
  have hb1 := (sym_blocks_nil_iff s1).mpr hz1
  simp only [hashSym, hb1, hb2, List.foldl_cons, List.foldl_nil] at h
  rcases hashSymStep_eq_imp_eq_or_collision h with ⟨hacc, _⟩ | hcol
  · exact absurd ((vestaFp_ofNat_inj_of_lt (lt_trans (by omega : _ < 100) hundred_lt_pasta_q)
      (lt_trans (by omega : _ < 100) hundred_lt_pasta_q) hacc).symm.trans hz1) hz2
  · simpa [symQueries, hb1, hb2, symFoldQueries] using hcol

/-- Equal `hashSym` digests for any two single-block symbols (`utf8ByteSize ≤ 93`) imply either
string equality or a lane-1 collision among `symQueries s1 ++ symQueries s2`. -/
theorem hashSym_eq_imp_eq_or_collision {s1 s2 : String}
    (h1 : s1.utf8ByteSize ≤ 93) (h2 : s2.utf8ByteSize ≤ 93) (h : hashSym s1 = hashSym s2) :
    s1 = s2 ∨ HasLane1Collision (symQueries s1 ++ symQueries s2) := by
  by_cases hz1 : s1.utf8ByteSize = 0 <;> by_cases hz2 : s2.utf8ByteSize = 0
  · exact Or.inl (string_eq_of_toUTF8_toList_eq ((toUTF8_eq_nil hz1).trans (toUTF8_eq_nil hz2).symm))
  · exact Or.inr (hashSym_col_of_zero_pos hz1 hz2 h2 h)
  · exact Or.inr ((hashSym_col_of_zero_pos hz2 hz1 h1 h.symm).mono fun _ hq => by
      simp only [List.mem_append] at hq ⊢; exact hq.symm)
  · obtain ⟨b1, hb1⟩ := sym_blocks_len_one hz1 h1; obtain ⟨b2, hb2⟩ := sym_blocks_len_one hz2 h2
    exact hashSym_eq_imp_eq_or_collision_of_same_blocks
      (lt_trans (by omega : _ < 100) hundred_lt_pasta_q)
      (lt_trans (by omega : _ < 100) hundred_lt_pasta_q) (by rw [hb1, hb2]; rfl) h

/-! ## Well-Formedness and Short-Symbol Predicates for CEK Structures -/

/-- Structural well-formedness of CEK `Control`. -/
def Control.WellFormed : Control → Prop
  | .expr e => Expr.WellFormed e
  | .lookup idx => idx < Pasta.q

/-- Structural well-formedness of CEK `Cont`. -/
def Cont.WellFormed : Cont → Prop
  | .outermost | .terminal | .error => True
  | .lookup savedEnv k => EnvWellFormed savedEnv ∧ Cont.WellFormed k
  | .arg argE savedEnv k => Expr.WellFormed argE ∧ EnvWellFormed savedEnv ∧ Cont.WellFormed k
  | .func fnVal k => Val.WellFormed fnVal ∧ Cont.WellFormed k
  | .let_ body savedEnv k => Expr.WellFormed body ∧ EnvWellFormed savedEnv ∧ Cont.WellFormed k
  | .if_ t e savedEnv k => Expr.WellFormed t ∧ Expr.WellFormed e ∧ EnvWellFormed savedEnv ∧ Cont.WellFormed k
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
    | .nil | .num _ | .u64 _ | .comm _ => True
    | .sym name => name.utf8ByteSize ≤ 93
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
  | .outermost | .terminal | .error => True
  | .lookup savedEnv k => EnvShortSyms savedEnv ∧ Cont.ShortSyms k
  | .arg argE savedEnv k => Expr.ShortSyms argE ∧ EnvShortSyms savedEnv ∧ Cont.ShortSyms k
  | .func fnVal k => Val.ShortSyms fnVal ∧ Cont.ShortSyms k
  | .let_ body savedEnv k => Expr.ShortSyms body ∧ EnvShortSyms savedEnv ∧ Cont.ShortSyms k
  | .if_ t e savedEnv k => Expr.ShortSyms t ∧ Expr.ShortSyms e ∧ EnvShortSyms savedEnv ∧ Cont.ShortSyms k
  | .unop _ k => Cont.ShortSyms k
  | .binop1 _ a2 savedEnv k => Expr.ShortSyms a2 ∧ EnvShortSyms savedEnv ∧ Cont.ShortSyms k
  | .binop2 _ v1 k => Val.ShortSyms v1 ∧ Cont.ShortSyms k

/-- Every `Val.sym name` in `s` fits in a single `hashSym` block (`name.utf8ByteSize ≤ 93`). -/
def State.ShortSyms (s : State) : Prop :=
  Control.ShortSyms s.control ∧ EnvShortSyms s.env ∧ Cont.ShortSyms s.cont

/-! ## Executable `isWellFormed` / `hasShortSyms` Bridge Theorems (`AUD-32`) -/

mutual
  theorem expr_isWellFormed_eq_true_iff : ∀ (e : Expr), e.isWellFormed = true ↔ Expr.WellFormed e
    | .val v => val_isWellFormed_eq_true_iff v
    | .var _ => by simp [Expr.isWellFormed, Expr.WellFormed]
    | .lam body | .unop _ body => expr_isWellFormed_eq_true_iff body
    | .app a b | .let_ a b | .letrec a b | .binop _ a b => by
        simp [Expr.isWellFormed, Expr.WellFormed, expr_isWellFormed_eq_true_iff a, expr_isWellFormed_eq_true_iff b]
    | .if_ c t e => by
        simp [Expr.isWellFormed, Expr.WellFormed, expr_isWellFormed_eq_true_iff c,
          expr_isWellFormed_eq_true_iff t, expr_isWellFormed_eq_true_iff e, and_assoc]

  theorem val_isWellFormed_eq_true_iff : ∀ (v : Val), v.isWellFormed = true ↔ Val.WellFormed v
    | .nil | .sym _ | .num _ | .u64 _ | .comm _ => by simp [Val.isWellFormed, Val.WellFormed]
    | .cons a d => by simp [Val.isWellFormed, Val.WellFormed, val_isWellFormed_eq_true_iff a, val_isWellFormed_eq_true_iff d]
    | .closure b e | .recClosure b e => by
        simp [Val.isWellFormed, Val.WellFormed, expr_isWellFormed_eq_true_iff b, env_isWellFormed_eq_true_iff e]

  theorem env_isWellFormed_eq_true_iff : ∀ (env : List Val), envIsWellFormed env = true ↔ EnvWellFormed env
    | [] => by simp [envIsWellFormed, EnvWellFormed]
    | v :: vs => by simp [envIsWellFormed, EnvWellFormed, val_isWellFormed_eq_true_iff v, env_isWellFormed_eq_true_iff vs]
end

mutual
  theorem expr_hasShortSyms_eq_true_iff : ∀ (e : Expr), e.hasShortSyms = true ↔ Expr.ShortSyms e
    | .val v => val_hasShortSyms_eq_true_iff v
    | .var _ => by simp [Expr.hasShortSyms, Expr.ShortSyms]
    | .lam body | .unop _ body => expr_hasShortSyms_eq_true_iff body
    | .app a b | .let_ a b | .letrec a b | .binop _ a b => by
        simp [Expr.hasShortSyms, Expr.ShortSyms, expr_hasShortSyms_eq_true_iff a, expr_hasShortSyms_eq_true_iff b]
    | .if_ c t e => by
        simp [Expr.hasShortSyms, Expr.ShortSyms, expr_hasShortSyms_eq_true_iff c,
          expr_hasShortSyms_eq_true_iff t, expr_hasShortSyms_eq_true_iff e, and_assoc]

  theorem val_hasShortSyms_eq_true_iff : ∀ (v : Val), v.hasShortSyms = true ↔ Val.ShortSyms v
    | .nil | .num _ | .u64 _ | .comm _ => by simp [Val.hasShortSyms, Val.ShortSyms]
    | .sym _ => by simp only [Val.hasShortSyms, Val.ShortSyms, maxSymUtf8Bytes]; exact decide_eq_true_iff
    | .cons a d => by simp [Val.hasShortSyms, Val.ShortSyms, val_hasShortSyms_eq_true_iff a, val_hasShortSyms_eq_true_iff d]
    | .closure b e | .recClosure b e => by
        simp [Val.hasShortSyms, Val.ShortSyms, expr_hasShortSyms_eq_true_iff b, env_hasShortSyms_eq_true_iff e]

  theorem env_hasShortSyms_eq_true_iff : ∀ (env : List Val), envHasShortSyms env = true ↔ EnvShortSyms env
    | [] => by simp [envHasShortSyms, EnvShortSyms]
    | v :: vs => by simp [envHasShortSyms, EnvShortSyms, val_hasShortSyms_eq_true_iff v, env_hasShortSyms_eq_true_iff vs]
end

/-! ## Disjoint Tag Ranges and Tag-Inversion Lemmas -/

theorem encodeVal_tag_le_7 (v : Val) : (encodeVal v).tag.toNat ≤ 7 := by cases v <;> simp [encodeVal, VM.nilPtr]
theorem encodeExpr_tag_range (e : Expr) :
    (encodeExpr e).tag.toNat ≤ 7 ∨ (32 ≤ (encodeExpr e).tag.toNat ∧ (encodeExpr e).tag.toNat ≤ 39) := by
  cases e with | val v => exact Or.inl (encodeVal_tag_le_7 v) | _ => right; simp [encodeExpr]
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
    (encodeControl c).tag.toNat ≤ 7 ∨ (encodeControl c).tag.toNat = 24 ∨
      (32 ≤ (encodeControl c).tag.toNat ∧ (encodeControl c).tag.toNat ≤ 39) := by
  cases c with
  | expr e => rcases encodeExpr_tag_range e with h | h <;> simp [encodeControl, h]
  | lookup _ => simp [encodeControl]

/-! ### Tag Inversion Lemmas -/

local macro "inv_enc" x:ident h:ident : tactic =>
  `(tactic| (
    cases ($x:term) <;>
      first
      | (have htag := congrArg (fun p : Ptr VestaFp => p.tag.toNat) $h
         simp [encodeVal, encodeExpr, encodeEnv, encodeControl, encodeCont,
           VM.nilPtr, VM.envEmptyPtr, VM.outermostPtr, VM.terminalPtr, VM.errorContPtr] at htag
         first | done | (have := encodeVal_tag_le_7 ‹Val›; omega) | (have := encodeExpr_tag_range ‹Expr›; omega))
      | exact congrArg _ (congrArg Ptr.hash $h)
      | exact ⟨rfl, (congrArg Ptr.hash $h).symm⟩
      | exact ⟨_, rfl, (congrArg Ptr.hash $h).symm⟩
      | exact ⟨_, _, rfl, (congrArg Ptr.hash $h).symm⟩
      | exact ⟨_, _, _, rfl, (congrArg Ptr.hash $h).symm⟩
      | exact ⟨_, _, _, _, rfl, (congrArg Ptr.hash $h).symm⟩))

theorem encodeVal_eq_nil {v : Val} {h : VestaFp} (heq : encodeVal v = ⟨VM.Tag.nil, h⟩) : v = .nil ∧ h = 0 := by inv_enc v heq
theorem encodeVal_eq_cons {v : Val} {h : VestaFp} (heq : encodeVal v = ⟨VM.Tag.cons, h⟩) :
    ∃ a d, v = .cons a d ∧ h = hashPair (encodeVal a) (encodeVal d) := by inv_enc v heq
theorem encodeVal_eq_sym {v : Val} {h : VestaFp} (heq : encodeVal v = ⟨VM.Tag.sym, h⟩) :
    ∃ name, v = .sym name ∧ h = hashSym name := by inv_enc v heq
theorem encodeVal_eq_num {v : Val} {h : VestaFp} (heq : encodeVal v = ⟨VM.Tag.num, h⟩) : v = .num h := by inv_enc v heq
theorem encodeVal_eq_u64 {v : Val} {h : VestaFp} (heq : encodeVal v = ⟨VM.Tag.u64, h⟩) :
    ∃ u, v = .u64 u ∧ h = VestaFp.ofNat u.toNat := by inv_enc v heq
theorem encodeVal_eq_comm {v : Val} {h : VestaFp} (heq : encodeVal v = ⟨VM.Tag.comm, h⟩) : v = .comm h := by inv_enc v heq
theorem encodeVal_eq_closure {v : Val} {h : VestaFp} (heq : encodeVal v = ⟨VM.Tag.closure, h⟩) :
    ∃ body env, v = .closure body env ∧ h = hashPair (encodeExpr body) (encodeEnv env) := by inv_enc v heq
theorem encodeVal_eq_recClosure {v : Val} {h : VestaFp} (heq : encodeVal v = ⟨VM.Tag.recClosure, h⟩) :
    ∃ fnBody env, v = .recClosure fnBody env ∧ h = hashPair (encodeExpr fnBody) (encodeEnv env) := by inv_enc v heq

theorem encodeExpr_eq_val_of_tag_le_7 {e : Expr} (ht : (encodeExpr e).tag.toNat ≤ 7) : ∃ v, e = .val v := by
  cases e with | val v => exact ⟨v, rfl⟩ | _ => simp [encodeExpr] at ht
theorem encodeExpr_eq_var {e : Expr} {h : VestaFp} (heq : encodeExpr e = ⟨VM.Tag.var, h⟩) :
    ∃ idx, e = .var idx ∧ h = VestaFp.ofNat idx := by inv_enc e heq
theorem encodeExpr_eq_lam {e : Expr} {h : VestaFp} (heq : encodeExpr e = ⟨VM.Tag.lam, h⟩) :
    ∃ body, e = .lam body ∧ h = hashPair (encodeExpr body) VM.nilPtr := by inv_enc e heq
theorem encodeExpr_eq_app {e : Expr} {h : VestaFp} (heq : encodeExpr e = ⟨VM.Tag.app, h⟩) :
    ∃ fn arg, e = .app fn arg ∧ h = hashPair (encodeExpr fn) (encodeExpr arg) := by inv_enc e heq
theorem encodeExpr_eq_let {e : Expr} {h : VestaFp} (heq : encodeExpr e = ⟨VM.Tag.let_, h⟩) :
    ∃ rhs body, e = .let_ rhs body ∧ h = hashPair (encodeExpr rhs) (encodeExpr body) := by inv_enc e heq
theorem encodeExpr_eq_letrec {e : Expr} {h : VestaFp} (heq : encodeExpr e = ⟨VM.Tag.letrec, h⟩) :
    ∃ fnBody body, e = .letrec fnBody body ∧ h = hashPair (encodeExpr fnBody) (encodeExpr body) := by inv_enc e heq
theorem encodeExpr_eq_if {e : Expr} {h : VestaFp} (heq : encodeExpr e = ⟨VM.Tag.ifExpr, h⟩) :
    ∃ c t el, e = .if_ c t el ∧ h = hashPair (encodeExpr c) (mkPair (encodeExpr t) (encodeExpr el)) := by inv_enc e heq
theorem encodeExpr_eq_unop {e : Expr} {h : VestaFp} (heq : encodeExpr e = ⟨VM.Tag.unopExpr, h⟩) :
    ∃ op arg, e = .unop op arg ∧ h = hashPair (VM.op1Ptr op) (encodeExpr arg) := by inv_enc e heq
theorem encodeExpr_eq_binop {e : Expr} {h : VestaFp} (heq : encodeExpr e = ⟨VM.Tag.binopExpr, h⟩) :
    ∃ op a1 a2, e = .binop op a1 a2 ∧ h = hashPair (VM.op2Ptr op) (mkPair (encodeExpr a1) (encodeExpr a2)) := by inv_enc e heq

theorem encodeEnv_eq_empty {env : Env} {h : VestaFp} (heq : encodeEnv env = ⟨VM.Tag.envEmpty, h⟩) :
    env = [] ∧ h = 0 := by inv_enc env heq
theorem encodeEnv_eq_cons {env : Env} {h : VestaFp} (heq : encodeEnv env = ⟨VM.Tag.envCons, h⟩) :
    ∃ v vs, env = v :: vs ∧ h = hashPair (encodeVal v) (encodeEnv vs) := by inv_enc env heq
theorem encodeControl_eq_lookup {c : Control} {h : VestaFp} (heq : encodeControl c = ⟨VM.Tag.lookupCtrl, h⟩) :
    ∃ idx, c = .lookup idx ∧ h = VestaFp.ofNat idx := by inv_enc c heq
theorem encodeControl_eq_expr_of_ne_lookup {c : Control} (hne : (encodeControl c).tag ≠ VM.Tag.lookupCtrl) :
    ∃ e, c = .expr e := by cases c with | expr e => exact ⟨e, rfl⟩ | lookup _ => exact absurd rfl hne

theorem encodeCont_eq_outermost {k : Cont} {h : VestaFp} (heq : encodeCont k = ⟨VM.Tag.outermost, h⟩) :
    k = .outermost ∧ h = 0 := by inv_enc k heq
theorem encodeCont_eq_terminal {k : Cont} {h : VestaFp} (heq : encodeCont k = ⟨VM.Tag.terminal, h⟩) :
    k = .terminal ∧ h = 0 := by inv_enc k heq
theorem encodeCont_eq_error {k : Cont} {h : VestaFp} (heq : encodeCont k = ⟨VM.Tag.error, h⟩) :
    k = .error ∧ h = 0 := by inv_enc k heq
theorem encodeCont_eq_lookup {k : Cont} {h : VestaFp} (heq : encodeCont k = ⟨VM.Tag.lookupCont, h⟩) :
    ∃ savedEnv k', k = .lookup savedEnv k' ∧ h = hashPair (encodeEnv savedEnv) (encodeCont k') := by inv_enc k heq
theorem encodeCont_eq_arg {k : Cont} {h : VestaFp} (heq : encodeCont k = ⟨VM.Tag.argCont, h⟩) :
    ∃ argE savedEnv k', k = .arg argE savedEnv k' ∧
      h = hashPair (mkPair (encodeExpr argE) (encodeEnv savedEnv)) (encodeCont k') := by inv_enc k heq
theorem encodeCont_eq_func {k : Cont} {h : VestaFp} (heq : encodeCont k = ⟨VM.Tag.funcCont, h⟩) :
    ∃ fnVal k', k = .func fnVal k' ∧ h = hashPair (encodeVal fnVal) (encodeCont k') := by inv_enc k heq
theorem encodeCont_eq_let {k : Cont} {h : VestaFp} (heq : encodeCont k = ⟨VM.Tag.letCont, h⟩) :
    ∃ body savedEnv k', k = .let_ body savedEnv k' ∧
      h = hashPair (mkPair (encodeExpr body) (encodeEnv savedEnv)) (encodeCont k') := by inv_enc k heq
theorem encodeCont_eq_if {k : Cont} {h : VestaFp} (heq : encodeCont k = ⟨VM.Tag.ifCont, h⟩) :
    ∃ t e savedEnv k', k = .if_ t e savedEnv k' ∧
      h = hashPair (mkPair (mkPair (encodeExpr t) (encodeExpr e)) (encodeEnv savedEnv)) (encodeCont k') := by inv_enc k heq
theorem encodeCont_eq_unop {k : Cont} {h : VestaFp} (heq : encodeCont k = ⟨VM.Tag.unopCont, h⟩) :
    ∃ op k', k = .unop op k' ∧ h = hashPair (VM.op1Ptr op) (encodeCont k') := by inv_enc k heq
theorem encodeCont_eq_binop1 {k : Cont} {h : VestaFp} (heq : encodeCont k = ⟨VM.Tag.binop1Cont, h⟩) :
    ∃ op a2 savedEnv k', k = .binop1 op a2 savedEnv k' ∧
      h = hashPair (mkPair (VM.op2Ptr op) (encodeExpr a2)) (mkPair (encodeEnv savedEnv) (encodeCont k')) := by inv_enc k heq
theorem encodeCont_eq_binop2 {k : Cont} {h : VestaFp} (heq : encodeCont k = ⟨VM.Tag.binop2Cont, h⟩) :
    ∃ op v1 k', k = .binop2 op v1 k' ∧ h = hashPair (mkPair (VM.op2Ptr op) (encodeVal v1)) (encodeCont k') := by inv_enc k heq

/-! ## Explicit Choice-Free Poseidon Query Extractors for AST & VM States (`AUD-27`) -/

mutual
  /-- Explicit list of width-5 Poseidon inputs hashed while encoding `v : Val`. -/
  def valQueries : Val → List (Vector VestaFp 5)
    | .nil | .num _ | .u64 _ | .comm _ => []
    | .sym name => symQueries name
    | .cons a d => pairPermInput (encodeVal a) (encodeVal d) :: (valQueries a ++ valQueries d)
    | .closure body env => pairPermInput (encodeExpr body) (encodeEnv env) :: (exprQueries body ++ envQueries env)
    | .recClosure fnBody env => pairPermInput (encodeExpr fnBody) (encodeEnv env) :: (exprQueries fnBody ++ envQueries env)

  /-- Explicit list of width-5 Poseidon inputs hashed while encoding `e : Expr`. -/
  def exprQueries : Expr → List (Vector VestaFp 5)
    | .val v => valQueries v
    | .var _ => []
    | .lam body => pairPermInput (encodeExpr body) VM.nilPtr :: exprQueries body
    | .app fn arg => pairPermInput (encodeExpr fn) (encodeExpr arg) :: (exprQueries fn ++ exprQueries arg)
    | .let_ rhs body => pairPermInput (encodeExpr rhs) (encodeExpr body) :: (exprQueries rhs ++ exprQueries body)
    | .letrec fnBody body => pairPermInput (encodeExpr fnBody) (encodeExpr body) :: (exprQueries fnBody ++ exprQueries body)
    | .if_ c t el =>
        pairPermInput (encodeExpr c) (mkPair (encodeExpr t) (encodeExpr el)) ::
        pairPermInput (encodeExpr t) (encodeExpr el) :: (exprQueries c ++ exprQueries t ++ exprQueries el)
    | .unop op arg => pairPermInput (VM.op1Ptr op) (encodeExpr arg) :: exprQueries arg
    | .binop op a1 a2 =>
        pairPermInput (VM.op2Ptr op) (mkPair (encodeExpr a1) (encodeExpr a2)) ::
        pairPermInput (encodeExpr a1) (encodeExpr a2) :: (exprQueries a1 ++ exprQueries a2)

  /-- Explicit list of width-5 Poseidon inputs hashed while encoding `env : Env`. -/
  def envQueries : Env → List (Vector VestaFp 5)
    | [] => []
    | v :: vs => pairPermInput (encodeVal v) (encodeEnv vs) :: (valQueries v ++ envQueries vs)
end

/-- Explicit list of width-5 Poseidon inputs hashed while encoding `c : Control`. -/
def controlQueries : Control → List (Vector VestaFp 5)
  | .expr e => exprQueries e
  | .lookup _ => []

/-- Explicit list of width-5 Poseidon inputs hashed while encoding `k : Cont`. -/
def contQueries : Cont → List (Vector VestaFp 5)
  | .outermost | .terminal | .error => []
  | .lookup savedEnv k => pairPermInput (encodeEnv savedEnv) (encodeCont k) :: (envQueries savedEnv ++ contQueries k)
  | .arg a savedEnv k =>
      pairPermInput (mkPair (encodeExpr a) (encodeEnv savedEnv)) (encodeCont k) ::
      pairPermInput (encodeExpr a) (encodeEnv savedEnv) :: (exprQueries a ++ envQueries savedEnv ++ contQueries k)
  | .func fnVal k => pairPermInput (encodeVal fnVal) (encodeCont k) :: (valQueries fnVal ++ contQueries k)
  | .let_ body savedEnv k =>
      pairPermInput (mkPair (encodeExpr body) (encodeEnv savedEnv)) (encodeCont k) ::
      pairPermInput (encodeExpr body) (encodeEnv savedEnv) :: (exprQueries body ++ envQueries savedEnv ++ contQueries k)
  | .if_ t el savedEnv k =>
      pairPermInput (mkPair (mkPair (encodeExpr t) (encodeExpr el)) (encodeEnv savedEnv)) (encodeCont k) ::
      pairPermInput (mkPair (encodeExpr t) (encodeExpr el)) (encodeEnv savedEnv) ::
      pairPermInput (encodeExpr t) (encodeExpr el) :: (exprQueries t ++ exprQueries el ++ envQueries savedEnv ++ contQueries k)
  | .unop op k => pairPermInput (VM.op1Ptr op) (encodeCont k) :: contQueries k
  | .binop1 op a2 savedEnv k =>
      pairPermInput (mkPair (VM.op2Ptr op) (encodeExpr a2)) (mkPair (encodeEnv savedEnv) (encodeCont k)) ::
      pairPermInput (VM.op2Ptr op) (encodeExpr a2) :: pairPermInput (encodeEnv savedEnv) (encodeCont k) ::
      (exprQueries a2 ++ envQueries savedEnv ++ contQueries k)
  | .binop2 op v1 k =>
      pairPermInput (mkPair (VM.op2Ptr op) (encodeVal v1)) (encodeCont k) ::
      pairPermInput (VM.op2Ptr op) (encodeVal v1) :: (valQueries v1 ++ contQueries k)

/-- Explicit list of width-5 Poseidon inputs hashed while encoding `st : State`. -/
def stateQueries (st : State) : List (Vector VestaFp 5) :=
  controlQueries st.control ++ envQueries st.env ++ contQueries st.cont

/-- Explicit list of width-5 Poseidon inputs hashed while computing `commitHash s v`. -/
def commitQueries (s : VestaFp) (v : Val) : List (Vector VestaFp 5) :=
  commPermInput s (encodeVal v) :: valQueries v

local macro "tags_tac" : tactic =>
  `(tactic| (dsimp only [valQueries, exprQueries, envQueries, contQueries]; repeat first
      | exact allActiveDomainTags_nil | exact allActiveDomainTags_symQueries _
      | refine allActiveDomainTags_cons (isActiveDomainTag_pair _ _) ?_
      | refine allActiveDomainTags_append ?_ ?_ | assumption))

mutual
  theorem allActiveDomainTags_valQueries : ∀ v : Val, AllActiveDomainTags (valQueries v)
    | .nil | .num _ | .u64 _ | .comm _ => allActiveDomainTags_nil
    | .sym name => allActiveDomainTags_symQueries name
    | .cons a d => by have := allActiveDomainTags_valQueries a; have := allActiveDomainTags_valQueries d; tags_tac
    | .closure b e | .recClosure b e => by
        have := allActiveDomainTags_exprQueries b; have := allActiveDomainTags_envQueries e; tags_tac

  theorem allActiveDomainTags_exprQueries : ∀ e : Expr, AllActiveDomainTags (exprQueries e)
    | .val v => allActiveDomainTags_valQueries v
    | .var _ => allActiveDomainTags_nil
    | .lam b | .unop _ b => by have := allActiveDomainTags_exprQueries b; tags_tac
    | .app a b | .let_ a b | .letrec a b | .binop _ a b => by
        have := allActiveDomainTags_exprQueries a; have := allActiveDomainTags_exprQueries b; tags_tac
    | .if_ c t el => by
        have := allActiveDomainTags_exprQueries c; have := allActiveDomainTags_exprQueries t
        have := allActiveDomainTags_exprQueries el; tags_tac

  theorem allActiveDomainTags_envQueries : ∀ env : Env, AllActiveDomainTags (envQueries env)
    | [] => allActiveDomainTags_nil
    | v :: vs => by have := allActiveDomainTags_valQueries v; have := allActiveDomainTags_envQueries vs; tags_tac
end

theorem allActiveDomainTags_controlQueries : ∀ c : Control, AllActiveDomainTags (controlQueries c)
  | .expr e => allActiveDomainTags_exprQueries e
  | .lookup _ => allActiveDomainTags_nil

theorem allActiveDomainTags_contQueries : ∀ k : Cont, AllActiveDomainTags (contQueries k) := by
  intro k; induction k <;> (dsimp only [contQueries]; repeat first
    | exact allActiveDomainTags_nil | refine allActiveDomainTags_cons (isActiveDomainTag_pair _ _) ?_
    | refine allActiveDomainTags_append ?_ ?_ | exact allActiveDomainTags_valQueries _
    | exact allActiveDomainTags_exprQueries _ | exact allActiveDomainTags_envQueries _ | assumption)

theorem allActiveDomainTags_stateQueries (st : State) : AllActiveDomainTags (stateQueries st) :=
  allActiveDomainTags_append (allActiveDomainTags_append (allActiveDomainTags_controlQueries st.control)
    (allActiveDomainTags_envQueries st.env)) (allActiveDomainTags_contQueries st.cont)

theorem allActiveDomainTags_commitQueries (s : VestaFp) (v : Val) : AllActiveDomainTags (commitQueries s v) :=
  allActiveDomainTags_cons (isActiveDomainTag_comm s (encodeVal v)) (allActiveDomainTags_valQueries v)

/-! ## Mutual Structural Tree-Encoding Injectivity Theorems -/

private theorem no_col_resolve {P : Prop} {qs1 qs2 : List (Vector VestaFp 5)}
    (hnc : ¬ HasLane1Collision qs2) (h : P ∨ HasLane1Collision qs1)
    (hsub : ∀ q ∈ qs1, q ∈ qs2) : P :=
  h.resolve_right (fun hc => hnc (hc.mono hsub))

local macro "col_have" pat:rcasesPat ":=" hnc:ident "," h:term : tactic =>
  `(tactic| obtain $pat := no_col_resolve $hnc $h (fun q hq => by
      first
      | (rcases List.mem_append.mp hq with hq | hq <;>
          simp [valQueries, exprQueries, envQueries, contQueries, stateQueries, commitQueries, hq])
      | (simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
         rcases hq with hq | hq <;>
          simp [valQueries, exprQueries, envQueries, contQueries, stateQueries, commitQueries, hq])))

local macro "col_pair" inv:term "," hw1:ident hw2:ident hs1:ident hs2:ident "," f1:term "," f2:term : tactic =>
  `(tactic| (
    obtain ⟨_, _, h2eq, hh⟩ := $inv; subst h2eq
    refine Classical.or_iff_not_imp_right.mpr fun hnc => ?_
    col_have ⟨h1, h2⟩ := hnc, hashPair_eq_imp_eq_or_collision hh
    col_have e1 := hnc, $f1 ($hw1).1 ($hw2).1 ($hs1).1 ($hs2).1 h1; subst e1
    col_have e2 := hnc, $f2 ($hw1).2 ($hw2).2 ($hs1).2 ($hs2).2 h2; subst e2; rfl))

local macro "col_pair_mk" inv:term "," hw1:ident hw2:ident hs1:ident hs2:ident "," f1:term "," f2:term "," f3:term : tactic =>
  `(tactic| (
    obtain ⟨_, _, _, h2eq, hh⟩ := $inv; subst h2eq
    refine Classical.or_iff_not_imp_right.mpr fun hnc => ?_
    col_have ⟨hp, h3⟩ := hnc, hashPair_eq_imp_eq_or_collision hh
    col_have ⟨h1, h2⟩ := hnc, mkPair_eq_imp_eq_or_collision hp
    col_have e1 := hnc, $f1 ($hw1).1 ($hw2).1 ($hs1).1 ($hs2).1 h1; subst e1
    col_have e2 := hnc, $f2 ($hw1).2.1 ($hw2).2.1 ($hs1).2.1 ($hs2).2.1 h2; subst e2
    col_have e3 := hnc, $f3 ($hw1).2.2 ($hw2).2.2 ($hs1).2.2 ($hs2).2.2 h3; subst e3; rfl))

mutual
  /-- Equal `encodeVal` pointers on well-formed short-symbol values imply equality or a collision. -/
  theorem encodeVal_eq_imp_eq_or_collision :
      ∀ {v1 v2 : Val}, Val.WellFormed v1 → Val.WellFormed v2 → Val.ShortSyms v1 → Val.ShortSyms v2 →
        encodeVal v1 = encodeVal v2 → v1 = v2 ∨ HasLane1Collision (valQueries v1 ++ valQueries v2)
    | .nil, _, _, _, _, _, heq => Or.inl (encodeVal_eq_nil heq.symm).1.symm
    | .num _, _, _, _, _, _, heq => Or.inl (encodeVal_eq_num heq.symm).symm
    | .comm _, _, _, _, _, _, heq => Or.inl (encodeVal_eq_comm heq.symm).symm
    | .u64 _, _, _, _, _, _, heq => by
      obtain ⟨_, rfl, hh⟩ := encodeVal_eq_u64 heq.symm; exact Or.inl (congrArg Val.u64 (u64_ofNat_inj hh))
    | .sym _, _, _, _, hs1, hs2, heq => by
      obtain ⟨_, rfl, hh⟩ := encodeVal_eq_sym heq.symm
      exact (hashSym_eq_imp_eq_or_collision hs1 hs2 hh).imp (congrArg Val.sym) id
    | .cons _ _, _, hw1, hw2, hs1, hs2, heq => by
      col_pair encodeVal_eq_cons heq.symm, hw1 hw2 hs1 hs2, encodeVal_eq_imp_eq_or_collision, encodeVal_eq_imp_eq_or_collision
    | .closure _ _, _, hw1, hw2, hs1, hs2, heq => by
      col_pair encodeVal_eq_closure heq.symm, hw1 hw2 hs1 hs2, encodeExpr_eq_imp_eq_or_collision, encodeEnv_eq_imp_eq_or_collision
    | .recClosure _ _, _, hw1, hw2, hs1, hs2, heq => by
      col_pair encodeVal_eq_recClosure heq.symm, hw1 hw2 hs1 hs2, encodeExpr_eq_imp_eq_or_collision, encodeEnv_eq_imp_eq_or_collision

  /-- Equal `encodeExpr` pointers on well-formed short-symbol expressions imply equality or a collision. -/
  theorem encodeExpr_eq_imp_eq_or_collision :
      ∀ {e1 e2 : Expr}, Expr.WellFormed e1 → Expr.WellFormed e2 → Expr.ShortSyms e1 → Expr.ShortSyms e2 →
        encodeExpr e1 = encodeExpr e2 → e1 = e2 ∨ HasLane1Collision (exprQueries e1 ++ exprQueries e2)
    | .val v1, _, hw1, hw2, hs1, hs2, heq => by
      obtain ⟨v2, rfl⟩ := encodeExpr_eq_val_of_tag_le_7 (by rw [← heq]; exact encodeVal_tag_le_7 v1)
      exact (encodeVal_eq_imp_eq_or_collision hw1 hw2 hs1 hs2 heq).imp (congrArg Expr.val) id
    | .var _, _, hw1, hw2, _, _, heq => by
      obtain ⟨_, rfl, hh⟩ := encodeExpr_eq_var heq.symm
      exact Or.inl (congrArg Expr.var (vestaFp_ofNat_inj_of_lt hw1 hw2 hh))
    | .lam b1, _, hw1, hw2, hs1, hs2, heq => by
      obtain ⟨b2, rfl, hh⟩ := encodeExpr_eq_lam heq.symm
      refine Classical.or_iff_not_imp_right.mpr fun hnc => ?_
      col_have ⟨hb, _⟩ := hnc, hashPair_eq_imp_eq_or_collision hh
      col_have rfl := hnc, encodeExpr_eq_imp_eq_or_collision (e1 := b1) (e2 := b2) hw1 hw2 hs1 hs2 hb; rfl
    | .app _ _, _, hw1, hw2, hs1, hs2, heq => by
      col_pair encodeExpr_eq_app heq.symm, hw1 hw2 hs1 hs2, encodeExpr_eq_imp_eq_or_collision, encodeExpr_eq_imp_eq_or_collision
    | .let_ _ _, _, hw1, hw2, hs1, hs2, heq => by
      col_pair encodeExpr_eq_let heq.symm, hw1 hw2 hs1 hs2, encodeExpr_eq_imp_eq_or_collision, encodeExpr_eq_imp_eq_or_collision
    | .letrec _ _, _, hw1, hw2, hs1, hs2, heq => by
      col_pair encodeExpr_eq_letrec heq.symm, hw1 hw2 hs1 hs2, encodeExpr_eq_imp_eq_or_collision, encodeExpr_eq_imp_eq_or_collision
    | .if_ _ _ _, _, hw1, hw2, hs1, hs2, heq => by
      obtain ⟨_, _, _, rfl, hh⟩ := encodeExpr_eq_if heq.symm
      refine Classical.or_iff_not_imp_right.mpr fun hnc => ?_
      col_have ⟨hc, hbr⟩ := hnc, hashPair_eq_imp_eq_or_collision hh
      col_have ⟨ht, hel⟩ := hnc, mkPair_eq_imp_eq_or_collision hbr
      col_have rfl := hnc, encodeExpr_eq_imp_eq_or_collision hw1.1 hw2.1 hs1.1 hs2.1 hc
      col_have rfl := hnc, encodeExpr_eq_imp_eq_or_collision hw1.2.1 hw2.2.1 hs1.2.1 hs2.2.1 ht
      col_have rfl := hnc, encodeExpr_eq_imp_eq_or_collision hw1.2.2 hw2.2.2 hs1.2.2 hs2.2.2 hel; rfl
    | .unop _ a1, _, hw1, hw2, hs1, hs2, heq => by
      obtain ⟨_, a2, rfl, hh⟩ := encodeExpr_eq_unop heq.symm
      refine Classical.or_iff_not_imp_right.mpr fun hnc => ?_
      col_have ⟨hop, ha⟩ := hnc, hashPair_eq_imp_eq_or_collision hh; cases op1Ptr_inj hop
      col_have rfl := hnc, encodeExpr_eq_imp_eq_or_collision (e1 := a1) (e2 := a2) hw1 hw2 hs1 hs2 ha; rfl
    | .binop _ _ _, _, hw1, hw2, hs1, hs2, heq => by
      obtain ⟨_, _, _, rfl, hh⟩ := encodeExpr_eq_binop heq.symm
      refine Classical.or_iff_not_imp_right.mpr fun hnc => ?_
      col_have ⟨hop, hargs⟩ := hnc, hashPair_eq_imp_eq_or_collision hh; cases op2Ptr_inj hop
      col_have ⟨ha, hb⟩ := hnc, mkPair_eq_imp_eq_or_collision hargs
      col_have rfl := hnc, encodeExpr_eq_imp_eq_or_collision hw1.1 hw2.1 hs1.1 hs2.1 ha
      col_have rfl := hnc, encodeExpr_eq_imp_eq_or_collision hw1.2 hw2.2 hs1.2 hs2.2 hb; rfl

  /-- Equal `encodeEnv` pointers on well-formed short-symbol environments imply equality or a collision. -/
  theorem encodeEnv_eq_imp_eq_or_collision :
      ∀ {env1 env2 : Env}, EnvWellFormed env1 → EnvWellFormed env2 → EnvShortSyms env1 → EnvShortSyms env2 →
        encodeEnv env1 = encodeEnv env2 → env1 = env2 ∨ HasLane1Collision (envQueries env1 ++ envQueries env2)
    | [], _, _, _, _, _, heq => Or.inl (encodeEnv_eq_empty heq.symm).1.symm
    | _ :: _, _, hw1, hw2, hs1, hs2, heq => by
      col_pair encodeEnv_eq_cons heq.symm, hw1 hw2 hs1 hs2, encodeVal_eq_imp_eq_or_collision, encodeEnv_eq_imp_eq_or_collision
end

/-! ## `encodeControl`, `encodeCont`, `encodeState`, and `commitHash` Injectivity -/

theorem encodeControl_eq_imp_eq_or_collision {c1 c2 : Control}
    (hw1 : Control.WellFormed c1) (hw2 : Control.WellFormed c2)
    (hs1 : Control.ShortSyms c1) (hs2 : Control.ShortSyms c2)
    (heq : encodeControl c1 = encodeControl c2) :
    c1 = c2 ∨ HasLane1Collision (controlQueries c1 ++ controlQueries c2) := by
  cases c1 with
  | lookup _ =>
    obtain ⟨_, rfl, hh⟩ := encodeControl_eq_lookup heq.symm
    exact Or.inl (congrArg Control.lookup (vestaFp_ofNat_inj_of_lt hw1 hw2 hh))
  | expr e1 =>
    obtain ⟨_, rfl⟩ := encodeControl_eq_expr_of_ne_lookup fun htag => by
      rw [← heq] at htag; have := encodeExpr_tag_range e1; have ht := congrArg VestaFp.toNat htag
      simp [encodeControl] at ht; omega
    exact (encodeExpr_eq_imp_eq_or_collision hw1 hw2 hs1 hs2 heq).imp (congrArg Control.expr) id

theorem encodeCont_eq_imp_eq_or_collision {k1 k2 : Cont}
    (hw1 : Cont.WellFormed k1) (hw2 : Cont.WellFormed k2)
    (hs1 : Cont.ShortSyms k1) (hs2 : Cont.ShortSyms k2)
    (heq : encodeCont k1 = encodeCont k2) :
    k1 = k2 ∨ HasLane1Collision (contQueries k1 ++ contQueries k2) := by
  induction k1 generalizing k2 with
  | outermost => exact Or.inl (encodeCont_eq_outermost heq.symm).1.symm
  | terminal => exact Or.inl (encodeCont_eq_terminal heq.symm).1.symm
  | error => exact Or.inl (encodeCont_eq_error heq.symm).1.symm
  | lookup _ _ ih => col_pair encodeCont_eq_lookup heq.symm, hw1 hw2 hs1 hs2, encodeEnv_eq_imp_eq_or_collision, ih
  | arg _ _ _ ih => col_pair_mk encodeCont_eq_arg heq.symm, hw1 hw2 hs1 hs2, encodeExpr_eq_imp_eq_or_collision, encodeEnv_eq_imp_eq_or_collision, ih
  | func _ _ ih => col_pair encodeCont_eq_func heq.symm, hw1 hw2 hs1 hs2, encodeVal_eq_imp_eq_or_collision, ih
  | let_ _ _ _ ih => col_pair_mk encodeCont_eq_let heq.symm, hw1 hw2 hs1 hs2, encodeExpr_eq_imp_eq_or_collision, encodeEnv_eq_imp_eq_or_collision, ih
  | if_ _ _ _ _ ih =>
    obtain ⟨_, _, _, _, rfl, hh⟩ := encodeCont_eq_if heq.symm
    refine Classical.or_iff_not_imp_right.mpr fun hnc => ?_
    col_have ⟨hp1, hk⟩ := hnc, hashPair_eq_imp_eq_or_collision hh
    col_have ⟨hbr, he⟩ := hnc, mkPair_eq_imp_eq_or_collision hp1
    col_have ⟨ht, hel⟩ := hnc, mkPair_eq_imp_eq_or_collision hbr
    col_have rfl := hnc, encodeExpr_eq_imp_eq_or_collision hw1.1 hw2.1 hs1.1 hs2.1 ht
    col_have rfl := hnc, encodeExpr_eq_imp_eq_or_collision hw1.2.1 hw2.2.1 hs1.2.1 hs2.2.1 hel
    col_have rfl := hnc, encodeEnv_eq_imp_eq_or_collision hw1.2.2.1 hw2.2.2.1 hs1.2.2.1 hs2.2.2.1 he
    col_have rfl := hnc, ih hw1.2.2.2 hw2.2.2.2 hs1.2.2.2 hs2.2.2.2 hk; rfl
  | unop _ _ ih =>
    obtain ⟨_, k2', rfl, hh⟩ := encodeCont_eq_unop heq.symm
    refine Classical.or_iff_not_imp_right.mpr fun hnc => ?_
    col_have ⟨hop, hk⟩ := hnc, hashPair_eq_imp_eq_or_collision hh; cases op1Ptr_inj hop
    col_have rfl := hnc, ih (k2 := k2') hw1 hw2 hs1 hs2 hk; rfl
  | binop1 _ _ _ _ ih =>
    obtain ⟨_, _, _, _, rfl, hh⟩ := encodeCont_eq_binop1 heq.symm
    refine Classical.or_iff_not_imp_right.mpr fun hnc => ?_
    col_have ⟨hp1, hp2⟩ := hnc, hashPair_eq_imp_eq_or_collision hh
    col_have ⟨hop, ha⟩ := hnc, mkPair_eq_imp_eq_or_collision hp1; cases op2Ptr_inj hop
    col_have ⟨he, hk⟩ := hnc, mkPair_eq_imp_eq_or_collision hp2
    col_have rfl := hnc, encodeExpr_eq_imp_eq_or_collision hw1.1 hw2.1 hs1.1 hs2.1 ha
    col_have rfl := hnc, encodeEnv_eq_imp_eq_or_collision hw1.2.1 hw2.2.1 hs1.2.1 hs2.2.1 he
    col_have rfl := hnc, ih hw1.2.2 hw2.2.2 hs1.2.2 hs2.2.2 hk; rfl
  | binop2 _ _ _ ih =>
    obtain ⟨_, _, _, rfl, hh⟩ := encodeCont_eq_binop2 heq.symm
    refine Classical.or_iff_not_imp_right.mpr fun hnc => ?_
    col_have ⟨hp, hk⟩ := hnc, hashPair_eq_imp_eq_or_collision hh
    col_have ⟨hop, hv⟩ := hnc, mkPair_eq_imp_eq_or_collision hp; cases op2Ptr_inj hop
    col_have rfl := hnc, encodeVal_eq_imp_eq_or_collision hw1.1 hw2.1 hs1.1 hs2.1 hv
    col_have rfl := hnc, ih hw1.2 hw2.2 hs1.2 hs2.2 hk; rfl

theorem encodeState_eq_imp_eq_or_collision {st1 st2 : State}
    (hw1 : State.WellFormed st1) (hw2 : State.WellFormed st2)
    (hs1 : State.ShortSyms st1) (hs2 : State.ShortSyms st2)
    (heq : encodeState st1 = encodeState st2) :
    st1 = st2 ∨ HasLane1Collision (stateQueries st1 ++ stateQueries st2) := by
  have hc : encodeControl st1.control = encodeControl st2.control := Ptr.ext (congrArg (·[0]) heq) (congrArg (·[1]) heq)
  have he : encodeEnv st1.env = encodeEnv st2.env := Ptr.ext (congrArg (·[2]) heq) (congrArg (·[3]) heq)
  have hk : encodeCont st1.cont = encodeCont st2.cont := Ptr.ext (congrArg (·[4]) heq) (congrArg (·[5]) heq)
  refine Classical.or_iff_not_imp_right.mpr fun hnc => ?_
  col_have h1 := hnc, encodeControl_eq_imp_eq_or_collision hw1.1 hw2.1 hs1.1 hs2.1 hc
  col_have h2 := hnc, encodeEnv_eq_imp_eq_or_collision hw1.2.1 hw2.2.1 hs1.2.1 hs2.2.1 he
  col_have h3 := hnc, encodeCont_eq_imp_eq_or_collision hw1.2.2 hw2.2.2 hs1.2.2 hs2.2.2 hk
  cases st1; cases st2; simp_all

theorem commitHash_eq_imp_eq_or_collision {s1 s2 : VestaFp} {v1 v2 : Val}
    (hw1 : Val.WellFormed v1) (hw2 : Val.WellFormed v2)
    (hs1 : Val.ShortSyms v1) (hs2 : Val.ShortSyms v2)
    (heq : commitHash s1 v1 = commitHash s2 v2) :
    (s1 = s2 ∧ v1 = v2) ∨ HasLane1Collision (commitQueries s1 v1 ++ commitQueries s2 v2) := by
  refine Classical.or_iff_not_imp_right.mpr fun hnc => ?_
  col_have ⟨hs, hv⟩ := hnc, poseidonCommHash_eq_imp_eq_or_collision heq
  col_have rfl := hnc, encodeVal_eq_imp_eq_or_collision hw1 hw2 hs1 hs2 hv; exact ⟨hs, rfl⟩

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
    have hcast : t = VestaFp.ofNat t.toNat := (FieldModel.cast_toNat t).symm
    have hcases : t.toNat = 0 ∨ t.toNat = 1 ∨ t.toNat = 2 ∨ t.toNat = 3 ∨
        t.toNat = 4 ∨ t.toNat = 5 ∨ t.toNat = 6 ∨ t.toNat = 7 := by omega
    rcases hcases with h | h | h | h | h | h | h | h <;> rw [hcast, h] <;> simp [tag_nil_eq,
      tag_cons_eq, tag_sym_eq, tag_num_eq, tag_u64_eq, tag_comm_eq, tag_closure_eq, tag_recClosure_eq]
  · rintro (rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl) <;> simp

theorem encodeVal_wellFormedVal (v : Val) : Ptr.WellFormedVal (encodeVal v) := by
  refine ⟨Nat.lt_succ_of_le (encodeVal_tag_le_7 v), ?_, ?_⟩
  · intro h; cases v with | nil => rfl | _ => have := congrArg VestaFp.toNat h; simp [encodeVal] at this
  · intro h; cases v with
    | u64 u => simpa [encodeVal, vestaFp_ofNat_toNat_of_lt (lt_trans u.toNat_lt_size pow64_lt_pasta_q)] using u.toNat_lt_size
    | _ => have := congrArg VestaFp.toNat h; simp [encodeVal, VM.nilPtr] at this

theorem encodeControl_wellFormedCanon (c : Control) : Ptr.WellFormedCanon (encodeControl c) := by
  cases c with
  | expr e => cases e with
    | val v => exact (encodeVal_wellFormedVal v).2
    | _ => constructor <;> intro h <;> (have := congrArg VestaFp.toNat h; simp [encodeControl, encodeExpr] at this)
  | lookup _ => constructor <;> intro h <;> (have := congrArg VestaFp.toNat h; simp [encodeControl] at this)

/-- Every well-formed value pointer either decodes to a well-formed short-symbol `Lang.Val`
or is an `IsUndecodedCompoundPtr`. -/
theorem wellFormedVal_decodes_or_undecodedCompound {p : Ptr VestaFp} (hwf : Ptr.WellFormedVal p) :
    (∃ v : Val, Val.WellFormed v ∧ Val.ShortSyms v ∧ encodeVal v = p) ∨ IsUndecodedCompoundPtr p := by
  by_cases h : ∃ v : Val, Val.WellFormed v ∧ Val.ShortSyms v ∧ encodeVal v = p
  · exact Or.inl h
  · right; refine ⟨hwf, ?_, by push Not at h; exact h⟩
    rcases p with ⟨pt, ph⟩
    rcases (tag_toNat_lt_8_iff pt).mp hwf.1 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> try (simp; done)
    · exact absurd ⟨.nil, trivial, trivial, by simp [encodeVal, VM.nilPtr, (hwf.2.1 rfl).symm]⟩ h
    · exact absurd ⟨.num ph, trivial, trivial, rfl⟩ h
    · exact absurd ⟨.u64 (UInt64.ofNat ph.toNat), trivial, trivial, by
        simp only [encodeVal, UInt64.toNat_ofNat', Nat.mod_eq_of_lt (hwf.2.2 rfl)]
        exact congrArg (Ptr.mk _) (FieldModel.cast_toNat ph)⟩ h
    · exact absurd ⟨.comm ph, trivial, trivial, rfl⟩ h

/-! ## `CommOracle.WellFormed` and `CEK.step?` Preservation of `WellFormed` / `ShortSyms` -/

/-- A commitment oracle is well-formed when it is `Valid` and every stored value is `WellFormed` and `ShortSyms`. -/
def CommOracle.WellFormed (co : Lang.CommOracle) : Prop :=
  co.Valid ∧ ∀ h s v, co h = some (s, v) → Lang.Val.WellFormed v ∧ Val.ShortSyms v

private theorem val_ofBool_wf_ss (b : Bool) :
    Lang.Val.WellFormed (Lang.Val.ofBool b) ∧ Val.ShortSyms (Lang.Val.ofBool b) := by
  cases b
  · exact ⟨trivial, trivial⟩
  · exact ⟨by simp [Lang.Val.ofBool, Lang.Val.WellFormed], by change "t".utf8ByteSize ≤ 93; decide⟩

theorem evalOp1_preserves_wf_shortSyms {co : Lang.CommOracle} (hCoWF : CommOracle.WellFormed co)
    {op : Lang.Op1} {v v' : Lang.Val} (hw : Lang.Val.WellFormed v) (hs : Val.ShortSyms v)
    (h : Lang.evalOp1 co op v = .ok v') : Lang.Val.WellFormed v' ∧ Val.ShortSyms v' := by
  cases op with
  | car => cases v <;> cases h; exact ⟨trivial, trivial⟩; exact ⟨hw.1, hs.1⟩
  | cdr => cases v <;> cases h; exact ⟨trivial, trivial⟩; exact ⟨hw.2, hs.2⟩
  | atom => cases v <;> cases h <;> first | exact ⟨trivial, trivial⟩ | simpa [Lang.Val.ofBool] using val_ofBool_wf_ss true
  | commit | num | u64 | comm => cases v <;> cases h <;> exact ⟨trivial, trivial⟩
  | open_ =>
    cases v <;> simp only [Lang.evalOp1] at h <;> try cases h
    all_goals (cases hco : co ‹_› <;> simp [hco] at h; subst h; exact hCoWF.2 _ _ _ hco)
  | secret =>
    cases v <;> simp only [Lang.evalOp1] at h <;> try cases h
    all_goals (cases hco : co ‹_› <;> simp [hco] at h; subst h; exact ⟨trivial, trivial⟩)

theorem evalOp2_preserves_wf_shortSyms {op : Lang.Op2} {v1 v2 v' : Lang.Val}
    (hw1 : Lang.Val.WellFormed v1) (hw2 : Lang.Val.WellFormed v2)
    (hs1 : Val.ShortSyms v1) (hs2 : Val.ShortSyms v2)
    (h : Lang.evalOp2 op v1 v2 = .ok v') : Lang.Val.WellFormed v' ∧ Val.ShortSyms v' := by
  cases op with
  | cons => cases h; exact ⟨⟨hw1, hw2⟩, ⟨hs1, hs2⟩⟩
  | hide => cases v1 <;> cases h; exact ⟨trivial, trivial⟩
  | eq => cases h; exact val_ofBool_wf_ss _
  | numEq | lt | le | gt | ge => cases v1 <;> cases v2 <;> simp only [Lang.evalOp2] at h <;> cases h <;> exact val_ofBool_wf_ss _
  | add | sub | mul => cases v1 <;> cases v2 <;> cases h <;> exact ⟨trivial, trivial⟩
  | div | mod =>
    cases v1 <;> cases v2 <;> simp only [Lang.evalOp2] at h <;>
      first | cases h | (split at h <;> cases h; exact ⟨trivial, trivial⟩)

theorem state_errorState_wf : State.WellFormed Lang.State.errorState := ⟨trivial, trivial, trivial⟩
theorem state_errorState_ss : State.ShortSyms Lang.State.errorState := ⟨trivial, trivial, trivial⟩

local macro "wf_ss_done" : tactic =>
  `(tactic| (simp_all [State.WellFormed, State.ShortSyms, Control.WellFormed, Control.ShortSyms,
      Cont.WellFormed, Cont.ShortSyms, Expr.WellFormed, Expr.ShortSyms,
      Val.WellFormed, Val.ShortSyms, EnvWellFormed, EnvShortSyms, Lang.State.errorState]; try omega))

theorem cek_step?_preserves_wf_shortSyms {co : Lang.CommOracle} (hCoWF : CommOracle.WellFormed co)
    {st st' : Lang.State} (hw : State.WellFormed st) (hs : State.ShortSyms st)
    (hstep : Lang.CEK.step? co st = some st') : State.WellFormed st' ∧ State.ShortSyms st' := by
  rcases st with ⟨ctrl, sEnv, k⟩; rcases hw with ⟨hwCtrl, hwEnv, hwK⟩; rcases hs with ⟨hsCtrl, hsEnv, hsK⟩
  by_cases hstop : k = .terminal ∨ k = .error
  · rcases hstop with rfl | rfl <;> (simp [Lang.CEK.step?] at hstep; subst hstep; exact ⟨⟨hwCtrl, hwEnv, hwK⟩, ⟨hsCtrl, hsEnv, hsK⟩⟩)
  · push Not at hstop
    cases ctrl with
    | lookup idx => cases k with
      | terminal => exact absurd rfl hstop.1 | error => exact absurd rfl hstop.2
      | lookup _ _ => simp only [Lang.CEK.step?] at hstep; split at hstep <;> cases hstep <;> wf_ss_done
      | _ => simp only [Lang.CEK.step?] at hstep; cases hstep; wf_ss_done
    | expr e => cases e with
      | val v => cases k with
        | terminal => exact absurd rfl hstop.1 | error => exact absurd rfl hstop.2
        | func fnVal _ => cases fnVal <;> (simp only [Lang.CEK.step?] at hstep; cases hstep; wf_ss_done)
        | if_ _ _ _ _ => simp only [Lang.CEK.step?] at hstep; split at hstep <;> cases hstep <;> wf_ss_done
        | unop op _ =>
          simp only [Lang.CEK.step?] at hstep
          cases hop : Lang.evalOp1 co op v <;> rw [hop] at hstep <;> cases hstep
          · have := evalOp1_preserves_wf_shortSyms hCoWF hwCtrl hsCtrl hop; wf_ss_done
          · wf_ss_done
        | binop2 op v1 _ =>
          simp only [Lang.CEK.step?] at hstep
          cases hop : Lang.evalOp2 op v1 v <;> rw [hop] at hstep <;> cases hstep
          · have := evalOp2_preserves_wf_shortSyms hwK.1 hwCtrl hsK.1 hsCtrl hop; wf_ss_done
          · wf_ss_done
        | _ => simp only [Lang.CEK.step?] at hstep; cases hstep; wf_ss_done
      | var _ =>
        cases k <;> first | exact absurd rfl hstop.1 | exact absurd rfl hstop.2 |
          (simp only [Lang.CEK.step?] at hstep; split at hstep <;> cases hstep <;> wf_ss_done)
      | lam _ | letrec _ _ | app _ _ | let_ _ _ | if_ _ _ _ | unop _ _ | binop _ _ _ =>
        cases k <;> first | exact absurd rfl hstop.1 | exact absurd rfl hstop.2 |
          (simp only [Lang.CEK.step?] at hstep; cases hstep; wf_ss_done)

end LurkProofs.VM
