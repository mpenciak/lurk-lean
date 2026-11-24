module

public import Lurk.VM.Store
public import LurkProofs.PastaField

/-!
# Unconditional Soundness of Verified Pointer Reification (`AUD-31`, `AUD-33`)

Proves unconditionally — with **zero** hash-collision assumptions, because `Store.reifyVal`,
`Store.reifyExpr`, and `Store.reifyEnv` re-hash every pair and symbol preimage — that any
successful reification produces a well-formed, short-symbol Lurk value/expression/environment
whose canonical encoding equals the input pointer:

- `Lurk.VM.Store.reifyVal_sound`:
  `store.reifyVal fuel p = some v → Lang.encodeVal v = p ∧ v.isWellFormed = true ∧ v.hasShortSyms = true`
- `Lurk.VM.Store.reifyExpr_sound`:
  `store.reifyExpr fuel p = some e → Lang.encodeExpr e = p ∧ e.isWellFormed = true ∧ e.hasShortSyms = true`
- `Lurk.VM.Store.reifyEnv_sound`:
  `store.reifyEnv fuel p = some env → Lang.encodeEnv env = p ∧ Lang.envIsWellFormed env = true ∧ Lang.envHasShortSyms env = true`

Also provides `lookupVerifiedPair_sound`, `op1OfPtr?_sound`, `op2OfPtr?_sound`, and propositional
`WellFormed` corollaries (`reifyVal_wellFormed`, `reifyExpr_wellFormed`, `reifyEnv_wellFormed`).
-/

@[expose] public section

namespace Lurk.VM.Store

open Lurk Lurk.Lang Lurk.VM

/-! ## Section 1: Pair, Opcode, and Option-Control-Flow Helpers -/

private theorem ite_bool_eq_some {α : Type} {b : Bool} [Decidable (b = true)]
    {t e : Option α} {x : α}
    (h : (if b = true then t else e) = some x) :
    (b = true ∧ t = some x) ∨ (b = false ∧ e = some x) := by
  cases b with
  | true => left; exact ⟨rfl, by simpa using h⟩
  | false => right; exact ⟨rfl, by simpa using h⟩

private theorem bind_option_eq_some {α β : Type} {x : Option α} {f : α → Option β} {y : β}
    (h : (x >>= f) = some y) :
    ∃ a, x = some a ∧ f a = some y := by
  cases x with
  | none => cases h
  | some a => exact ⟨a, rfl, h⟩

private theorem eq_of_bne_eq_false {α : Type} [BEq α] [LawfulBEq α] {a b : α}
    (h : (a != b) = false) : a = b := by
  have h1 : (!(a == b)) = false := h
  have h2 : (a == b) = true := by cases hab : (a == b) <;> simp_all
  exact beq_iff_eq.mp h2

private theorem vestaFp_ofNat_toNat (x : VestaFp) : VestaFp.ofNat x.toNat = x := by
  apply FieldModel.toNat_injective (F := VestaFp)
  change (VestaFp.ofNat x.toNat).toNat = x.toNat
  have hlt : x.toNat < Pasta.q := FieldModel.toNat_lt (F := VestaFp) x
  rw [VestaFp.toNat_natCast, Nat.mod_eq_of_lt hlt]

private theorem ptr_eq_of_fields {p : Ptr VestaFp} {t h : VestaFp}
    (ht : p.tag = t) (hh : p.hash = h) : (⟨t, h⟩ : Ptr VestaFp) = p := by
  cases p
  cases ht
  cases hh
  rfl

/-- Any pair returned by `Store.lookupVerifiedPair` re-hashes to the queried digest. -/
theorem lookupVerifiedPair_sound {s : Store} {h : VestaFp} {a b : Ptr VestaFp}
    (hlookup : s.lookupVerifiedPair h = some (a, b)) :
    Lang.hashPair a b = h := by
  unfold lookupVerifiedPair at hlookup
  obtain ⟨⟨a', b'⟩, _, h1⟩ := bind_option_eq_some hlookup
  rcases ite_bool_eq_some h1 with ⟨hhash, hsome⟩ | ⟨_, hnone⟩
  · cases hsome
    exact beq_iff_eq.mp hhash
  · cases hnone

/-- Decoding a unary opcode pointer via `op1OfPtr?` is a right inverse to `op1Ptr`. -/
theorem op1OfPtr?_sound {p : Ptr VestaFp} {op : Lang.Op1}
    (h : op1OfPtr? p = some op) :
    op1Ptr op = p := by
  unfold op1OfPtr? at h
  rcases ite_bool_eq_some h with ⟨_, hnone⟩ | ⟨htag, hmatch⟩
  · cases hnone
  · have htagEq : p.tag = Tag.op := eq_of_bne_eq_false htag
    have hcode : p.hash.toNat = op.code := by
      generalize hn : p.hash.toNat = n
      rw [hn] at hmatch
      rcases n with _ | _ | _ | _ | _ | _ | _ | _ | _ | n <;> cases hmatch <;> rfl
    unfold op1Ptr
    rw [← hcode, vestaFp_ofNat_toNat]
    exact ptr_eq_of_fields htagEq rfl

/-- Decoding a binary opcode pointer via `op2OfPtr?` is a right inverse to `op2Ptr`. -/
theorem op2OfPtr?_sound {p : Ptr VestaFp} {op : Lang.Op2}
    (h : op2OfPtr? p = some op) :
    op2Ptr op = p := by
  unfold op2OfPtr? at h
  rcases ite_bool_eq_some h with ⟨_, hnone⟩ | ⟨htag, hmatch⟩
  · cases hnone
  · have htagEq : p.tag = Tag.op := eq_of_bne_eq_false htag
    have hcode : p.hash.toNat = op.code := by
      generalize hn : p.hash.toNat = n
      rw [hn] at hmatch
      rcases n with _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | n <;> cases hmatch <;> rfl
    unfold op2Ptr
    rw [← hcode, vestaFp_ofNat_toNat]
    exact ptr_eq_of_fields htagEq rfl

/-! ## Section 2: Unconditional Mutual Soundness of `reifyVal`, `reifyExpr`, and `reifyEnv` -/

private theorem reify_sound_aux (s : Store) (fuel : Nat) :
    (∀ p v, s.reifyVal fuel p = some v →
      Lang.encodeVal v = p ∧ v.isWellFormed = true ∧ v.hasShortSyms = true) ∧
    (∀ p e, s.reifyExpr fuel p = some e →
      Lang.encodeExpr e = p ∧ e.isWellFormed = true ∧ e.hasShortSyms = true) ∧
    (∀ p env, s.reifyEnv fuel p = some env →
      Lang.encodeEnv env = p ∧ Lang.envIsWellFormed env = true ∧ Lang.envHasShortSyms env = true) := by
  induction fuel with
  | zero =>
    refine ⟨?_, ?_, ?_⟩
    · intro p v h; simp only [reifyVal, reduceCtorEq] at h
    · intro p e h; simp only [reifyExpr, reduceCtorEq] at h
    · intro p env h; simp only [reifyEnv, reduceCtorEq] at h
  | succ fuel ih =>
    obtain ⟨ihVal, ihExpr, ihEnv⟩ := ih
    refine ⟨?_, ?_, ?_⟩
    · -- reifyVal
      intro p v h
      rw [reifyVal] at h
      rcases ite_bool_eq_some h with ⟨hnil, h⟩ | ⟨_, h⟩
      · have htag : p.tag = Tag.nil := beq_iff_eq.mp hnil
        rcases ite_bool_eq_some h with ⟨hz, h⟩ | ⟨_, h⟩
        · cases h
          have hhz : p.hash = 0 := beq_iff_eq.mp hz
          exact ⟨ptr_eq_of_fields htag hhz, rfl, rfl⟩
        · cases h
      rcases ite_bool_eq_some h with ⟨hcons, h⟩ | ⟨_, h⟩
      · have htag : p.tag = Tag.cons := beq_iff_eq.mp hcons
        obtain ⟨⟨pCar, pCdr⟩, hpair, h1⟩ := bind_option_eq_some h
        obtain ⟨car, hcar, h2⟩ := bind_option_eq_some h1
        obtain ⟨cdr, hcdr, h3⟩ := bind_option_eq_some h2
        cases h3
        obtain ⟨heCar, hwfCar, hssCar⟩ := ihVal pCar car hcar
        obtain ⟨heCdr, hwfCdr, hssCdr⟩ := ihVal pCdr cdr hcdr
        have hhash := lookupVerifiedPair_sound hpair
        refine ⟨?_, ?_, ?_⟩
        · simp only [Lang.encodeVal, heCar, heCdr]
          exact ptr_eq_of_fields htag hhash.symm
        · simp only [Val.isWellFormed, hwfCar, hwfCdr, Bool.and_self]
        · simp only [Val.hasShortSyms, hssCar, hssCdr, Bool.and_self]
      rcases ite_bool_eq_some h with ⟨hsym, h⟩ | ⟨_, h⟩
      · have htag : p.tag = Tag.sym := beq_iff_eq.mp hsym
        cases hget : s.syms[p.hash]? with
        | none =>
          rw [hget] at h
          rcases ite_bool_eq_some h with ⟨ht, h⟩ | ⟨_, h⟩
          · cases h
            have hht : p.hash = tSymHash := beq_iff_eq.mp ht
            exact ⟨ptr_eq_of_fields htag hht, by decide, by decide⟩
          · cases h
        | some name =>
          rw [hget] at h
          rcases ite_bool_eq_some h with ⟨hchk, h⟩ | ⟨_, h⟩
          · cases h
            simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hchk
            obtain ⟨⟨hne, hlen⟩, hhash⟩ := hchk
            refine ⟨?_, ?_, ?_⟩
            · exact ptr_eq_of_fields htag hhash.symm
            · exact hne
            · simp only [Val.hasShortSyms, decide_eq_true_eq]; exact hlen
          · cases h
      rcases ite_bool_eq_some h with ⟨hnum, h⟩ | ⟨_, h⟩
      · have htag : p.tag = Tag.num := beq_iff_eq.mp hnum
        cases h
        exact ⟨ptr_eq_of_fields htag rfl, rfl, rfl⟩
      rcases ite_bool_eq_some h with ⟨hu64, h⟩ | ⟨_, h⟩
      · have htag : p.tag = Tag.u64 := beq_iff_eq.mp hu64
        change (if p.hash.toNat < 2 ^ 64 then some (Val.u64 (UInt64.ofNat p.hash.toNat)) else none) = some v at h
        by_cases hlt : p.hash.toNat < 2 ^ 64
        · simp only [hlt, ↓reduceIte, Option.some.injEq] at h
          subst h
          have hu : (UInt64.ofNat p.hash.toNat).toNat = p.hash.toNat := by
            rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt hlt]
          refine ⟨?_, rfl, rfl⟩
          simp only [Lang.encodeVal, hu, vestaFp_ofNat_toNat]
          exact ptr_eq_of_fields htag rfl
        · simp only [hlt, ↓reduceIte, reduceCtorEq] at h
      rcases ite_bool_eq_some h with ⟨hcomm, h⟩ | ⟨_, h⟩
      · have htag : p.tag = Tag.comm := beq_iff_eq.mp hcomm
        cases h
        exact ⟨ptr_eq_of_fields htag rfl, rfl, rfl⟩
      rcases ite_bool_eq_some h with ⟨hclos, h⟩ | ⟨_, h⟩
      · have htag : p.tag = Tag.closure := beq_iff_eq.mp hclos
        obtain ⟨⟨pBody, pEnv⟩, hpair, h1⟩ := bind_option_eq_some h
        obtain ⟨body, hbody, h2⟩ := bind_option_eq_some h1
        obtain ⟨env, henv, h3⟩ := bind_option_eq_some h2
        cases h3
        obtain ⟨heBody, hwfBody, hssBody⟩ := ihExpr pBody body hbody
        obtain ⟨heEnv, hwfEnv, hssEnv⟩ := ihEnv pEnv env henv
        have hhash := lookupVerifiedPair_sound hpair
        refine ⟨?_, ?_, ?_⟩
        · simp only [Lang.encodeVal, heBody, heEnv]
          exact ptr_eq_of_fields htag hhash.symm
        · simp only [Val.isWellFormed, hwfBody, hwfEnv, Bool.and_self]
        · simp only [Val.hasShortSyms, hssBody, hssEnv, Bool.and_self]
      rcases ite_bool_eq_some h with ⟨hrec, h⟩ | ⟨_, h⟩
      · have htag : p.tag = Tag.recClosure := beq_iff_eq.mp hrec
        obtain ⟨⟨pFnBody, pEnv⟩, hpair, h1⟩ := bind_option_eq_some h
        obtain ⟨fnBody, hfnBody, h2⟩ := bind_option_eq_some h1
        obtain ⟨env, henv, h3⟩ := bind_option_eq_some h2
        cases h3
        obtain ⟨heFnBody, hwfFnBody, hssFnBody⟩ := ihExpr pFnBody fnBody hfnBody
        obtain ⟨heEnv, hwfEnv, hssEnv⟩ := ihEnv pEnv env henv
        have hhash := lookupVerifiedPair_sound hpair
        refine ⟨?_, ?_, ?_⟩
        · simp only [Lang.encodeVal, heFnBody, heEnv]
          exact ptr_eq_of_fields htag hhash.symm
        · simp only [Val.isWellFormed, hwfFnBody, hwfEnv, Bool.and_self]
        · simp only [Val.hasShortSyms, hssFnBody, hssEnv, Bool.and_self]
      cases h
    · -- reifyExpr
      intro p e h
      rw [reifyExpr] at h
      rcases ite_bool_eq_some h with ⟨hvar, h⟩ | ⟨_, h⟩
      · have htag : p.tag = Tag.var := beq_iff_eq.mp hvar
        cases h
        refine ⟨?_, ?_, rfl⟩
        · simp only [Lang.encodeExpr, vestaFp_ofNat_toNat]
          exact ptr_eq_of_fields htag rfl
        · simp only [Expr.isWellFormed, decide_eq_true_eq]
          exact VestaFp.toNat_lt p.hash
      rcases ite_bool_eq_some h with ⟨hlam, h⟩ | ⟨_, h⟩
      · have htag : p.tag = Tag.lam := beq_iff_eq.mp hlam
        obtain ⟨⟨pBody, pNil⟩, hpair, h1⟩ := bind_option_eq_some h
        rcases ite_bool_eq_some h1 with ⟨_, hnone⟩ | ⟨hpnil, h1⟩
        · cases hnone
        · have hpnilEq : pNil = nilPtr := eq_of_bne_eq_false hpnil
          subst hpnilEq
          obtain ⟨body, hbody, h2⟩ := bind_option_eq_some h1
          cases h2
          obtain ⟨heBody, hwfBody, hssBody⟩ := ihExpr pBody body hbody
          have hhash := lookupVerifiedPair_sound hpair
          refine ⟨?_, hwfBody, hssBody⟩
          simp only [Lang.encodeExpr, heBody]
          exact ptr_eq_of_fields htag hhash.symm
      rcases ite_bool_eq_some h with ⟨happ, h⟩ | ⟨_, h⟩
      · have htag : p.tag = Tag.app := beq_iff_eq.mp happ
        obtain ⟨⟨pFn, pArg⟩, hpair, h1⟩ := bind_option_eq_some h
        obtain ⟨fn, hfn, h2⟩ := bind_option_eq_some h1
        obtain ⟨arg, harg, h3⟩ := bind_option_eq_some h2
        cases h3
        obtain ⟨heFn, hwfFn, hssFn⟩ := ihExpr pFn fn hfn
        obtain ⟨heArg, hwfArg, hssArg⟩ := ihExpr pArg arg harg
        have hhash := lookupVerifiedPair_sound hpair
        refine ⟨?_, ?_, ?_⟩
        · simp only [Lang.encodeExpr, heFn, heArg]
          exact ptr_eq_of_fields htag hhash.symm
        · simp only [Expr.isWellFormed, hwfFn, hwfArg, Bool.and_self]
        · simp only [Expr.hasShortSyms, hssFn, hssArg, Bool.and_self]
      rcases ite_bool_eq_some h with ⟨hlet, h⟩ | ⟨_, h⟩
      · have htag : p.tag = Tag.let_ := beq_iff_eq.mp hlet
        obtain ⟨⟨pRhs, pBody⟩, hpair, h1⟩ := bind_option_eq_some h
        obtain ⟨rhs, hrhs, h2⟩ := bind_option_eq_some h1
        obtain ⟨body, hbody, h3⟩ := bind_option_eq_some h2
        cases h3
        obtain ⟨heRhs, hwfRhs, hssRhs⟩ := ihExpr pRhs rhs hrhs
        obtain ⟨heBody, hwfBody, hssBody⟩ := ihExpr pBody body hbody
        have hhash := lookupVerifiedPair_sound hpair
        refine ⟨?_, ?_, ?_⟩
        · simp only [Lang.encodeExpr, heRhs, heBody]
          exact ptr_eq_of_fields htag hhash.symm
        · simp only [Expr.isWellFormed, hwfRhs, hwfBody, Bool.and_self]
        · simp only [Expr.hasShortSyms, hssRhs, hssBody, Bool.and_self]
      rcases ite_bool_eq_some h with ⟨hletrec, h⟩ | ⟨_, h⟩
      · have htag : p.tag = Tag.letrec := beq_iff_eq.mp hletrec
        obtain ⟨⟨pFnBody, pBody⟩, hpair, h1⟩ := bind_option_eq_some h
        obtain ⟨fnBody, hfnBody, h2⟩ := bind_option_eq_some h1
        obtain ⟨body, hbody, h3⟩ := bind_option_eq_some h2
        cases h3
        obtain ⟨heFnBody, hwfFnBody, hssFnBody⟩ := ihExpr pFnBody fnBody hfnBody
        obtain ⟨heBody, hwfBody, hssBody⟩ := ihExpr pBody body hbody
        have hhash := lookupVerifiedPair_sound hpair
        refine ⟨?_, ?_, ?_⟩
        · simp only [Lang.encodeExpr, heFnBody, heBody]
          exact ptr_eq_of_fields htag hhash.symm
        · simp only [Expr.isWellFormed, hwfFnBody, hwfBody, Bool.and_self]
        · simp only [Expr.hasShortSyms, hssFnBody, hssBody, Bool.and_self]
      rcases ite_bool_eq_some h with ⟨hif, h⟩ | ⟨_, h⟩
      · have htag : p.tag = Tag.ifExpr := beq_iff_eq.mp hif
        obtain ⟨⟨pCond, pBranches⟩, hpair1, h1⟩ := bind_option_eq_some h
        rcases ite_bool_eq_some h1 with ⟨_, hnone⟩ | ⟨hbt, h1⟩
        · cases hnone
        · have hbtEq : pBranches.tag = Tag.pair := eq_of_bne_eq_false hbt
          obtain ⟨⟨pT, pE⟩, hpair2, h2⟩ := bind_option_eq_some h1
          obtain ⟨cond, hcond, h3⟩ := bind_option_eq_some h2
          obtain ⟨t, ht, h4⟩ := bind_option_eq_some h3
          obtain ⟨e', he', h5⟩ := bind_option_eq_some h4
          cases h5
          obtain ⟨heCond, hwfCond, hssCond⟩ := ihExpr pCond cond hcond
          obtain ⟨heT, hwfT, hssT⟩ := ihExpr pT t ht
          obtain ⟨heE, hwfE, hssE⟩ := ihExpr pE e' he'
          have hhash1 := lookupVerifiedPair_sound hpair1
          have hhash2 := lookupVerifiedPair_sound hpair2
          have hbr : Lang.mkPair (Lang.encodeExpr t) (Lang.encodeExpr e') = pBranches := by
            simp only [Lang.mkPair, heT, heE]
            exact ptr_eq_of_fields hbtEq hhash2.symm
          refine ⟨?_, ?_, ?_⟩
          · simp only [Lang.encodeExpr, heCond, hbr]
            exact ptr_eq_of_fields htag hhash1.symm
          · simp only [Expr.isWellFormed, hwfCond, hwfT, hwfE, Bool.and_self]
          · simp only [Expr.hasShortSyms, hssCond, hssT, hssE, Bool.and_self]
      rcases ite_bool_eq_some h with ⟨hunop, h⟩ | ⟨_, h⟩
      · have htag : p.tag = Tag.unopExpr := beq_iff_eq.mp hunop
        obtain ⟨⟨pOp, pArg⟩, hpair, h1⟩ := bind_option_eq_some h
        obtain ⟨op, hop, h2⟩ := bind_option_eq_some h1
        obtain ⟨arg, harg, h3⟩ := bind_option_eq_some h2
        cases h3
        have hopEq := op1OfPtr?_sound hop
        obtain ⟨heArg, hwfArg, hssArg⟩ := ihExpr pArg arg harg
        have hhash := lookupVerifiedPair_sound hpair
        refine ⟨?_, hwfArg, hssArg⟩
        simp only [Lang.encodeExpr, hopEq, heArg]
        exact ptr_eq_of_fields htag hhash.symm
      rcases ite_bool_eq_some h with ⟨hbinop, h⟩ | ⟨_, h⟩
      · have htag : p.tag = Tag.binopExpr := beq_iff_eq.mp hbinop
        obtain ⟨⟨pOp, pArgs⟩, hpair1, h1⟩ := bind_option_eq_some h
        obtain ⟨op, hop, h2⟩ := bind_option_eq_some h1
        rcases ite_bool_eq_some h2 with ⟨_, hnone⟩ | ⟨hat, h2⟩
        · cases hnone
        · have hatEq : pArgs.tag = Tag.pair := eq_of_bne_eq_false hat
          obtain ⟨⟨pA1, pA2⟩, hpair2, h3⟩ := bind_option_eq_some h2
          obtain ⟨a1, ha1, h4⟩ := bind_option_eq_some h3
          obtain ⟨a2, ha2, h5⟩ := bind_option_eq_some h4
          cases h5
          have hopEq := op2OfPtr?_sound hop
          obtain ⟨heA1, hwfA1, hssA1⟩ := ihExpr pA1 a1 ha1
          obtain ⟨heA2, hwfA2, hssA2⟩ := ihExpr pA2 a2 ha2
          have hhash1 := lookupVerifiedPair_sound hpair1
          have hhash2 := lookupVerifiedPair_sound hpair2
          have hargs : Lang.mkPair (Lang.encodeExpr a1) (Lang.encodeExpr a2) = pArgs := by
            simp only [Lang.mkPair, heA1, heA2]
            exact ptr_eq_of_fields hatEq hhash2.symm
          refine ⟨?_, ?_, ?_⟩
          · simp only [Lang.encodeExpr, hopEq, hargs]
            exact ptr_eq_of_fields htag hhash1.symm
          · simp only [Expr.isWellFormed, hwfA1, hwfA2, Bool.and_self]
          · simp only [Expr.hasShortSyms, hssA1, hssA2, Bool.and_self]
      -- Value fallback
      obtain ⟨v, hv, h1⟩ := bind_option_eq_some h
      cases h1
      obtain ⟨heV, hwfV, hssV⟩ := ihVal p v hv
      exact ⟨heV, hwfV, hssV⟩
    · -- reifyEnv
      intro p env h
      rw [reifyEnv] at h
      rcases ite_bool_eq_some h with ⟨hempty, h⟩ | ⟨_, h⟩
      · have htag : p.tag = Tag.envEmpty := beq_iff_eq.mp hempty
        rcases ite_bool_eq_some h with ⟨hz, h⟩ | ⟨_, h⟩
        · cases h
          have hhz : p.hash = 0 := beq_iff_eq.mp hz
          exact ⟨ptr_eq_of_fields htag hhz, rfl, rfl⟩
        · cases h
      rcases ite_bool_eq_some h with ⟨hcons, h⟩ | ⟨_, h⟩
      · have htag : p.tag = Tag.envCons := beq_iff_eq.mp hcons
        obtain ⟨⟨pV, pRest⟩, hpair, h1⟩ := bind_option_eq_some h
        obtain ⟨v, hv, h2⟩ := bind_option_eq_some h1
        obtain ⟨rest, hrest, h3⟩ := bind_option_eq_some h2
        cases h3
        obtain ⟨heV, hwfV, hssV⟩ := ihVal pV v hv
        obtain ⟨heRest, hwfRest, hssRest⟩ := ihEnv pRest rest hrest
        have hhash := lookupVerifiedPair_sound hpair
        refine ⟨?_, ?_, ?_⟩
        · simp only [Lang.encodeEnv, heV, heRest]
          exact ptr_eq_of_fields htag hhash.symm
        · simp only [Lang.envIsWellFormed, hwfV, hwfRest, Bool.and_self]
        · simp only [Lang.envHasShortSyms, hssV, hssRest, Bool.and_self]
      cases h

/-- **Unconditional soundness of `Store.reifyVal`** (zero hash-collision assumptions):
if `reifyVal store fuel p = some v`, then `Lang.encodeVal v = p`, `v.isWellFormed = true`,
and `v.hasShortSyms = true`. -/
theorem reifyVal_sound (store : Store) (fuel : Nat) (p : Ptr VestaFp) (v : Lang.Val)
    (h : store.reifyVal fuel p = some v) :
    Lang.encodeVal v = p ∧ v.isWellFormed = true ∧ v.hasShortSyms = true :=
  (reify_sound_aux store fuel).1 p v h

/-- **Unconditional soundness of `Store.reifyExpr`** (zero hash-collision assumptions):
if `reifyExpr store fuel p = some e`, then `Lang.encodeExpr e = p`, `e.isWellFormed = true`,
and `e.hasShortSyms = true`. -/
theorem reifyExpr_sound (store : Store) (fuel : Nat) (p : Ptr VestaFp) (e : Lang.Expr)
    (h : store.reifyExpr fuel p = some e) :
    Lang.encodeExpr e = p ∧ e.isWellFormed = true ∧ e.hasShortSyms = true :=
  (reify_sound_aux store fuel).2.1 p e h

/-- **Unconditional soundness of `Store.reifyEnv`** (zero hash-collision assumptions):
if `reifyEnv store fuel p = some env`, then `Lang.encodeEnv env = p`,
`Lang.envIsWellFormed env = true`, and `Lang.envHasShortSyms env = true`. -/
theorem reifyEnv_sound (store : Store) (fuel : Nat) (p : Ptr VestaFp) (env : List Lang.Val)
    (h : store.reifyEnv fuel p = some env) :
    Lang.encodeEnv env = p ∧ Lang.envIsWellFormed env = true ∧ Lang.envHasShortSyms env = true :=
  (reify_sound_aux store fuel).2.2 p env h

/-! ## Section 3: Propositional `WellFormed` Corollaries -/

mutual
  private theorem expr_wellFormed_of_isWellFormed : ∀ (e : Lang.Expr),
      e.isWellFormed = true → e.WellFormed
    | .val v, h => val_wellFormed_of_isWellFormed v h
    | .var _, h => by simpa [Expr.isWellFormed, Expr.WellFormed] using h
    | .lam body, h => expr_wellFormed_of_isWellFormed body h
    | .app fn arg, h => by
        simp only [Expr.isWellFormed, Bool.and_eq_true] at h
        exact ⟨expr_wellFormed_of_isWellFormed fn h.1, expr_wellFormed_of_isWellFormed arg h.2⟩
    | .let_ rhs body, h => by
        simp only [Expr.isWellFormed, Bool.and_eq_true] at h
        exact ⟨expr_wellFormed_of_isWellFormed rhs h.1, expr_wellFormed_of_isWellFormed body h.2⟩
    | .letrec fnBody body, h => by
        simp only [Expr.isWellFormed, Bool.and_eq_true] at h
        exact ⟨expr_wellFormed_of_isWellFormed fnBody h.1, expr_wellFormed_of_isWellFormed body h.2⟩
    | .if_ c t e, h => by
        simp only [Expr.isWellFormed, Bool.and_eq_true] at h
        exact ⟨expr_wellFormed_of_isWellFormed c h.1.1,
          expr_wellFormed_of_isWellFormed t h.1.2,
          expr_wellFormed_of_isWellFormed e h.2⟩
    | .unop _ arg, h => expr_wellFormed_of_isWellFormed arg h
    | .binop _ a1 a2, h => by
        simp only [Expr.isWellFormed, Bool.and_eq_true] at h
        exact ⟨expr_wellFormed_of_isWellFormed a1 h.1, expr_wellFormed_of_isWellFormed a2 h.2⟩

  private theorem val_wellFormed_of_isWellFormed : ∀ (v : Lang.Val),
      v.isWellFormed = true → v.WellFormed
    | .nil, _ => trivial
    | .sym _, h => by simpa [Val.isWellFormed, Val.WellFormed] using h
    | .num _, _ => trivial
    | .u64 _, _ => trivial
    | .comm _, _ => trivial
    | .cons a d, h => by
        simp only [Val.isWellFormed, Bool.and_eq_true] at h
        exact ⟨val_wellFormed_of_isWellFormed a h.1, val_wellFormed_of_isWellFormed d h.2⟩
    | .closure body env, h => by
        simp only [Val.isWellFormed, Bool.and_eq_true] at h
        exact ⟨expr_wellFormed_of_isWellFormed body h.1, env_wellFormed_of_isWellFormed env h.2⟩
    | .recClosure fnBody env, h => by
        simp only [Val.isWellFormed, Bool.and_eq_true] at h
        exact ⟨expr_wellFormed_of_isWellFormed fnBody h.1, env_wellFormed_of_isWellFormed env h.2⟩

  private theorem env_wellFormed_of_isWellFormed : ∀ (env : List Lang.Val),
      Lang.envIsWellFormed env = true → Lang.EnvWellFormed env
    | [], _ => trivial
    | v :: vs, h => by
        simp only [Lang.envIsWellFormed, Bool.and_eq_true] at h
        exact ⟨val_wellFormed_of_isWellFormed v h.1, env_wellFormed_of_isWellFormed vs h.2⟩
end

/-- Propositional `Val.WellFormed` corollary of `reifyVal_sound`. -/
theorem reifyVal_wellFormed (store : Store) (fuel : Nat) (p : Ptr VestaFp) (v : Lang.Val)
    (h : store.reifyVal fuel p = some v) : v.WellFormed :=
  val_wellFormed_of_isWellFormed v (reifyVal_sound store fuel p v h).2.1

/-- Propositional `Expr.WellFormed` corollary of `reifyExpr_sound`. -/
theorem reifyExpr_wellFormed (store : Store) (fuel : Nat) (p : Ptr VestaFp) (e : Lang.Expr)
    (h : store.reifyExpr fuel p = some e) : e.WellFormed :=
  expr_wellFormed_of_isWellFormed e (reifyExpr_sound store fuel p e h).2.1

/-- Propositional `EnvWellFormed` corollary of `reifyEnv_sound`. -/
theorem reifyEnv_wellFormed (store : Store) (fuel : Nat) (p : Ptr VestaFp) (env : List Lang.Val)
    (h : store.reifyEnv fuel p = some env) : Lang.EnvWellFormed env :=
  env_wellFormed_of_isWellFormed env (reifyEnv_sound store fuel p env h).2.1

end Lurk.VM.Store
