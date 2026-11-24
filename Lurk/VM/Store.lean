module

public import Lurk.Lang.CEK
public import Lurk.VM.Tag
public import Std.Data.HashMap

/-!
# Content-Addressed Pointer Store (`Lurk.VM.Store`)

Implements the prover/VM content-addressed `Store` (`pairs`, `comms`, `syms`), advice instances
(`HasConsPreimage`, `HasCommPreimage`), interning helpers (`internPair`, `mkPair`, `internComm`,
`internSym`, `internVal`, `internExpr`, `internEnv`, `internControl`, `internCont`, `internState`,
`internCommMap`), and `reifyVal` for decoding pointers back into `Lang.Val`.
See `docs/lurk-design.md` Sections 6.2–6.3 (decision D58).
-/

@[expose] public section

namespace Lurk.VM

open Lurk

/-- Canonical Poseidon hash of the boolean truth symbol `"t"`. -/
def tSymHash : VestaFp := Lang.hashSym "t"

/-- Canonical pointer for the boolean truth symbol `'t`. -/
def tPtr : Ptr VestaFp := ⟨Tag.sym, tSymHash⟩

/-- Content-addressed heap and advice store for the Lurk pointer VM and R1CS witness generator. -/
structure Store where
  /-- Maps `hashPair(a, b)` to `(a, b)` for every heap-allocated pair node. -/
  pairs : Std.HashMap VestaFp (Ptr VestaFp × Ptr VestaFp) := {}
  /-- Maps `poseidonCommHash(secret, payload)` to `(secret, payload)` for commitments. -/
  comms : Std.HashMap VestaFp (VestaFp × Ptr VestaFp) := {}
  /-- Optional reverse table `hashSym name ↦ name` for pretty-printing output symbols. -/
  syms  : Std.HashMap VestaFp String := {}
  deriving Inhabited

instance : HasConsPreimage Store VestaFp where
  consPreimage s h := s.pairs[h]?

instance : HasCommPreimage Store VestaFp where
  commPreimage s h := s.comms[h]?

namespace Store

/-- Empty store with no interned pairs, commitments, or symbols. -/
def empty : Store := {}

/-- Intern a tagged pair `(a, b)` under `tag`, recording `hashPair a b ↦ (a, b)` in `s.pairs`. -/
def internPair (s : Store) (tag : VestaFp) (a b : Ptr VestaFp) : Ptr VestaFp × Store :=
  let h := Lang.hashPair a b
  (⟨tag, h⟩, { s with pairs := s.pairs.insert h (a, b) })

/-- Intern an internal `Tag.pair` tuple node `(a, b)`. -/
def mkPair (s : Store) (a b : Ptr VestaFp) : Ptr VestaFp × Store :=
  s.internPair Tag.pair a b

/-- Intern a commitment `(secret, payload)`, recording `poseidonCommHash secret payload ↦ (secret, payload)`
in `s.comms`. -/
def internComm (s : Store) (secret : VestaFp) (payload : Ptr VestaFp) : Ptr VestaFp × Store :=
  let h := Lang.poseidonCommHash secret payload
  (⟨Tag.comm, h⟩, { s with comms := s.comms.insert h (secret, payload) })

/-- Intern a symbol `name`, recording `hashSym name ↦ name` in `s.syms`. -/
def internSym (s : Store) (name : String) : Ptr VestaFp × Store :=
  let h := Lang.hashSym name
  (⟨Tag.sym, h⟩, { s with syms := s.syms.insert h name })

mutual
  /-- Intern a runtime `Val`, returning the exact pointer produced by `Lang.encodeVal` while
  populating `pairs` and `syms`. -/
  def internVal (s : Store) : Lang.Val → Ptr VestaFp × Store
    | .nil => (nilPtr, s)
    | .cons car cdr =>
      let (pCar, s1) := internVal s car
      let (pCdr, s2) := internVal s1 cdr
      s2.internPair Tag.cons pCar pCdr
    | .sym name => s.internSym name
    | .num x => (⟨Tag.num, x⟩, s)
    | .u64 u => (⟨Tag.u64, VestaFp.ofNat u.toNat⟩, s)
    | .comm h => (⟨Tag.comm, h⟩, s)
    | .closure body env =>
      let (pBody, s1) := internExpr s body
      let (pEnv, s2) := internEnv s1 env
      s2.internPair Tag.closure pBody pEnv
    | .recClosure fnBody env =>
      let (pFnBody, s1) := internExpr s fnBody
      let (pEnv, s2) := internEnv s1 env
      s2.internPair Tag.recClosure pFnBody pEnv

  /-- Intern a core `Expr`, returning the exact pointer produced by `Lang.encodeExpr` while
  populating `pairs` and `syms`. -/
  def internExpr (s : Store) : Lang.Expr → Ptr VestaFp × Store
    | .val v => internVal s v
    | .var idx => (⟨Tag.var, VestaFp.ofNat idx⟩, s)
    | .lam body =>
      let (pBody, s1) := internExpr s body
      s1.internPair Tag.lam pBody nilPtr
    | .app fn arg =>
      let (pFn, s1) := internExpr s fn
      let (pArg, s2) := internExpr s1 arg
      s2.internPair Tag.app pFn pArg
    | .let_ rhs body =>
      let (pRhs, s1) := internExpr s rhs
      let (pBody, s2) := internExpr s1 body
      s2.internPair Tag.let_ pRhs pBody
    | .letrec fnBody body =>
      let (pFnBody, s1) := internExpr s fnBody
      let (pBody, s2) := internExpr s1 body
      s2.internPair Tag.letrec pFnBody pBody
    | .if_ cond t e =>
      let (pCond, s1) := internExpr s cond
      let (pT, s2) := internExpr s1 t
      let (pE, s3) := internExpr s2 e
      let (pBranches, s4) := s3.mkPair pT pE
      s4.internPair Tag.ifExpr pCond pBranches
    | .unop op arg =>
      let (pArg, s1) := internExpr s arg
      s1.internPair Tag.unopExpr (op1Ptr op) pArg
    | .binop op a1 a2 =>
      let (pA1, s1) := internExpr s a1
      let (pA2, s2) := internExpr s1 a2
      let (pArgs, s3) := s2.mkPair pA1 pA2
      s3.internPair Tag.binopExpr (op2Ptr op) pArgs

  /-- Intern a value environment `List Val`, returning the exact pointer produced by
  `Lang.encodeEnv` while populating `pairs` and `syms`. -/
  def internEnv (s : Store) : List Lang.Val → Ptr VestaFp × Store
    | [] => (envEmptyPtr, s)
    | v :: vs =>
      let (pV, s1) := internVal s v
      let (pVs, s2) := internEnv s1 vs
      s2.internPair Tag.envCons pV pVs
end

/-- Intern a CEK `Control`, returning the exact pointer produced by `Lang.encodeControl`. -/
def internControl (s : Store) : Lang.Control → Ptr VestaFp × Store
  | .expr e => s.internExpr e
  | .lookup idx => (⟨Tag.lookupCtrl, VestaFp.ofNat idx⟩, s)

/-- Intern a CEK continuation `Cont`, returning the exact pointer produced by `Lang.encodeCont`. -/
def internCont (s : Store) : Lang.Cont → Ptr VestaFp × Store
  | .outermost => (outermostPtr, s)
  | .terminal => (terminalPtr, s)
  | .error => (errorContPtr, s)
  | .lookup savedEnv k =>
    let (pEnv, s1) := s.internEnv savedEnv
    let (pK, s2) := s1.internCont k
    s2.internPair Tag.lookupCont pEnv pK
  | .arg argE savedEnv k =>
    let (pArg, s1) := s.internExpr argE
    let (pEnv, s2) := s1.internEnv savedEnv
    let (pAE, s3) := s2.mkPair pArg pEnv
    let (pK, s4) := s3.internCont k
    s4.internPair Tag.argCont pAE pK
  | .func fnVal k =>
    let (pFn, s1) := s.internVal fnVal
    let (pK, s2) := s1.internCont k
    s2.internPair Tag.funcCont pFn pK
  | .let_ body savedEnv k =>
    let (pBody, s1) := s.internExpr body
    let (pEnv, s2) := s1.internEnv savedEnv
    let (pBE, s3) := s2.mkPair pBody pEnv
    let (pK, s4) := s3.internCont k
    s4.internPair Tag.letCont pBE pK
  | .if_ t e savedEnv k =>
    let (pT, s1) := s.internExpr t
    let (pE, s2) := s1.internExpr e
    let (pBranches, s3) := s2.mkPair pT pE
    let (pEnv, s4) := s3.internEnv savedEnv
    let (pBEnv, s5) := s4.mkPair pBranches pEnv
    let (pK, s6) := s5.internCont k
    s6.internPair Tag.ifCont pBEnv pK
  | .unop op k =>
    let (pK, s1) := s.internCont k
    s1.internPair Tag.unopCont (op1Ptr op) pK
  | .binop1 op a2 savedEnv k =>
    let (pA2, s1) := s.internExpr a2
    let (pOpA2, s2) := s1.mkPair (op2Ptr op) pA2
    let (pEnv, s3) := s2.internEnv savedEnv
    let (pK, s4) := s3.internCont k
    let (pEnvK, s5) := s4.mkPair pEnv pK
    s5.internPair Tag.binop1Cont pOpA2 pEnvK
  | .binop2 op v1 k =>
    let (pV1, s1) := s.internVal v1
    let (pOpV1, s2) := s1.mkPair (op2Ptr op) pV1
    let (pK, s3) := s2.internCont k
    s3.internPair Tag.binop2Cont pOpV1 pK

/-- Intern a complete CEK `State`, returning the exact 6-wire vector produced by
`Lang.encodeState` along with the populated `Store`. -/
def internState (s : Store) (st : Lang.State) : Vector VestaFp 6 × Store :=
  let (c, s1) := s.internControl st.control
  let (e, s2) := s1.internEnv st.env
  let (k, s3) := s2.internCont st.cont
  (#v[c.tag, c.hash, e.tag, e.hash, k.tag, k.hash], s3)

/-- Intern all pre-seeded commitments from a `Lang.CommMap` into `s.comms` (and their payload
values into `s.pairs` and `s.syms`). -/
def internCommMap (s : Store) (cm : Lang.CommMap) : Store :=
  cm.fold (init := s) fun acc _ (sec, v) =>
    let (pV, acc1) := acc.internVal v
    (acc1.internComm sec pV).2

/-- Decode a numeric `Op1` opcode pointer back to `Lang.Op1`. -/
def op1OfPtr? (p : Ptr VestaFp) : Option Lang.Op1 :=
  if p.tag != Tag.op then none
  else match p.hash.toNat with
    | 0 => some .car
    | 1 => some .cdr
    | 2 => some .atom
    | 3 => some .commit
    | 4 => some .open_
    | 5 => some .secret
    | 6 => some .num
    | 7 => some .u64
    | 8 => some .comm
    | _ => none

/-- Decode a numeric `Op2` opcode pointer back to `Lang.Op2`. -/
def op2OfPtr? (p : Ptr VestaFp) : Option Lang.Op2 :=
  if p.tag != Tag.op then none
  else match p.hash.toNat with
    | 0 => some .cons
    | 1 => some .hide
    | 2 => some .eq
    | 3 => some .numEq
    | 4 => some .add
    | 5 => some .sub
    | 6 => some .mul
    | 7 => some .div
    | 8 => some .mod
    | 9 => some .lt
    | 10 => some .le
    | 11 => some .gt
    | 12 => some .ge
    | _ => none

/-- Look up a pair preimage in `s.pairs` and re-hash it to confirm `Lang.hashPair a b == h`
(`AUD-33`). Prevents a tampered or adversarial `Store` from substituting forged pair children
during reification. -/
def lookupVerifiedPair (s : Store) (h : VestaFp) : Option (Ptr VestaFp × Ptr VestaFp) := do
  let (a, b) ← s.pairs[h]?
  if Lang.hashPair a b == h then some (a, b) else none

mutual
  /-- Reify a value pointer back to `Lang.Val` using `s.pairs` and `s.syms` (bounded by `fuel`),
  re-hashing every pair and symbol preimage and enforcing canonical `nil`, `u64`, non-`"nil"`
  symbol, and `maxSymUtf8Bytes` invariants (`AUD-33`).

  Any value returned as `some v` satisfies `v.isWellFormed = true`, `v.hasShortSyms = true`, and
  `Lang.encodeVal v = p`. -/
  def reifyVal (s : Store) : Nat → Ptr VestaFp → Option Lang.Val
    | 0, _ => none
    | fuel + 1, p =>
      if p.tag == Tag.nil then
        if p.hash == 0 then some .nil else none
      else if p.tag == Tag.cons then do
        let (pCar, pCdr) ← s.lookupVerifiedPair p.hash
        let car ← reifyVal s fuel pCar
        let cdr ← reifyVal s fuel pCdr
        some (.cons car cdr)
      else if p.tag == Tag.sym then
        match s.syms[p.hash]? with
        | some name =>
          if name != "nil" && name.utf8ByteSize <= Lang.maxSymUtf8Bytes &&
              Lang.hashSym name == p.hash then
            some (.sym name)
          else
            none
        | none => if p.hash == tSymHash then some (.sym "t") else none
      else if p.tag == Tag.num then
        some (.num p.hash)
      else if p.tag == Tag.u64 then
        let n := p.hash.toNat
        if n < 2 ^ 64 then some (.u64 (UInt64.ofNat n)) else none
      else if p.tag == Tag.comm then
        some (.comm p.hash)
      else if p.tag == Tag.closure then do
        let (pBody, pEnv) ← s.lookupVerifiedPair p.hash
        let body ← reifyExpr s fuel pBody
        let env ← reifyEnv s fuel pEnv
        some (.closure body env)
      else if p.tag == Tag.recClosure then do
        let (pFnBody, pEnv) ← s.lookupVerifiedPair p.hash
        let fnBody ← reifyExpr s fuel pFnBody
        let env ← reifyEnv s fuel pEnv
        some (.recClosure fnBody env)
      else
        none

  /-- Reify an expression pointer back to `Lang.Expr` using `s.pairs` and `s.syms`, re-hashing
  every pair preimage (`AUD-33`). -/
  def reifyExpr (s : Store) : Nat → Ptr VestaFp → Option Lang.Expr
    | 0, _ => none
    | fuel + 1, p =>
      if p.tag == Tag.var then
        some (.var p.hash.toNat)
      else if p.tag == Tag.lam then do
        let (pBody, pNil) ← s.lookupVerifiedPair p.hash
        if pNil != nilPtr then none
        let body ← reifyExpr s fuel pBody
        some (.lam body)
      else if p.tag == Tag.app then do
        let (pFn, pArg) ← s.lookupVerifiedPair p.hash
        let fn ← reifyExpr s fuel pFn
        let arg ← reifyExpr s fuel pArg
        some (.app fn arg)
      else if p.tag == Tag.let_ then do
        let (pRhs, pBody) ← s.lookupVerifiedPair p.hash
        let rhs ← reifyExpr s fuel pRhs
        let body ← reifyExpr s fuel pBody
        some (.let_ rhs body)
      else if p.tag == Tag.letrec then do
        let (pFnBody, pBody) ← s.lookupVerifiedPair p.hash
        let fnBody ← reifyExpr s fuel pFnBody
        let body ← reifyExpr s fuel pBody
        some (.letrec fnBody body)
      else if p.tag == Tag.ifExpr then do
        let (pCond, pBranches) ← s.lookupVerifiedPair p.hash
        if pBranches.tag != Tag.pair then none
        let (pT, pE) ← s.lookupVerifiedPair pBranches.hash
        let cond ← reifyExpr s fuel pCond
        let t ← reifyExpr s fuel pT
        let e ← reifyExpr s fuel pE
        some (.if_ cond t e)
      else if p.tag == Tag.unopExpr then do
        let (pOp, pArg) ← s.lookupVerifiedPair p.hash
        let op ← op1OfPtr? pOp
        let arg ← reifyExpr s fuel pArg
        some (.unop op arg)
      else if p.tag == Tag.binopExpr then do
        let (pOp, pArgs) ← s.lookupVerifiedPair p.hash
        let op ← op2OfPtr? pOp
        if pArgs.tag != Tag.pair then none
        let (pA1, pA2) ← s.lookupVerifiedPair pArgs.hash
        let a1 ← reifyExpr s fuel pA1
        let a2 ← reifyExpr s fuel pA2
        some (.binop op a1 a2)
      else do
        let v ← reifyVal s fuel p
        some (.val v)

  /-- Reify an environment pointer back to `List Lang.Val` using `s.pairs` and `s.syms`,
  re-hashing every pair preimage (`AUD-33`). -/
  def reifyEnv (s : Store) : Nat → Ptr VestaFp → Option (List Lang.Val)
    | 0, _ => none
    | fuel + 1, p =>
      if p.tag == Tag.envEmpty then
        if p.hash == 0 then some [] else none
      else if p.tag == Tag.envCons then do
        let (pV, pRest) ← s.lookupVerifiedPair p.hash
        let v ← reifyVal s fuel pV
        let rest ← reifyEnv s fuel pRest
        some (v :: rest)
      else
        none
end

end Store

end Lurk.VM
