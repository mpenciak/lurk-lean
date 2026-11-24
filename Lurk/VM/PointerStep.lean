module

public import Lurk.VM.Store

/-!
# Native 6-Wire Pointer VM (`Lurk.VM.PointerStep`)

Implements the 6-wire pointer machine (`PtrState`, `ptrStep`, `ptrRun`) mirroring `Lang.CEK.step?`
step-for-step over `Ptr VestaFp` triples backed by `Store`.
See `docs/lurk-design.md` Sections 5.3, 6.2, and 6.3 (decision D58).
-/

@[expose] public section

namespace Lurk.VM

open Lurk

/-- Three-pointer VM state corresponding to the 6-wire Nova public state vector
`#v[ctrl.tag, ctrl.hash, env.tag, env.hash, cont.tag, cont.hash]`. -/
structure PtrState where
  ctrl : Ptr VestaFp
  env  : Ptr VestaFp
  cont : Ptr VestaFp
  deriving DecidableEq, Repr

namespace PtrState

/-- Convert a `PtrState` into its 6-element `VestaFp` wire vector. -/
def toVec (st : PtrState) : Vector VestaFp 6 :=
  #v[st.ctrl.tag, st.ctrl.hash, st.env.tag, st.env.hash, st.cont.tag, st.cont.hash]

/-- Reconstruct a `PtrState` from a 6-element `VestaFp` wire vector. -/
def ofVec (v : Vector VestaFp 6) : PtrState :=
  ⟨⟨v[0], v[1]⟩, ⟨v[2], v[3]⟩, ⟨v[4], v[5]⟩⟩

/-- Canonical error state matching `Lang.State.errorState`. -/
def errorState : PtrState :=
  ⟨nilPtr, envEmptyPtr, errorContPtr⟩

end PtrState

/-- Test whether a pointer tag is a runtime value tag (`0..7`). -/
def isValTag (t : VestaFp) : Bool :=
  t == Tag.nil || t == Tag.cons || t == Tag.sym || t == Tag.num ||
  t == Tag.u64 || t == Tag.comm || t == Tag.closure || t == Tag.recClosure

/-- Test canonical `nil` (`hash = 0`) and `u64` (`hash < 2^64`) invariants on a pointer (`AUD-26`). -/
def isCanonicalPtr (p : Ptr VestaFp) : Bool :=
  if p.tag == Tag.nil then p.hash == 0
  else if p.tag == Tag.u64 then p.hash.toNat < 2 ^ 64
  else true

/-- Test whether `p` is a well-formed value pointer (`tag ∈ 0..7`, `nil → hash = 0`,
`u64 → hash < 2^64`; `AUD-26`). -/
def isWellFormedValPtr (p : Ptr VestaFp) : Bool :=
  isValTag p.tag && isCanonicalPtr p

/-- Validate that an advice-derived pointer is a well-formed value pointer, returning `.error`
(mirroring R1CS unsatisfiability per D56) on ill-formed heap/commitment advice. -/
def checkWellFormedValPtr (what : String) (p : Ptr VestaFp) : Except String (Ptr VestaFp) :=
  if isWellFormedValPtr p then .ok p
  else .error s!"ill-formed value pointer in {what} (tag={p.tag}, hash={p.hash})"

/-- Validate canonical `nil`/`u64` invariants on a control pointer entering `ctrl`. -/
def checkCanonicalCtrl (what : String) (p : Ptr VestaFp) : Except String (Ptr VestaFp) :=
  if isCanonicalPtr p then .ok p
  else .error s!"non-canonical pointer in {what} (tag={p.tag}, hash={p.hash})"

/-- Convert a Lean `Bool` to a Lurk boolean pointer (`true ↦ 't`, `false ↦ nil`). -/
def boolPtr (b : Bool) : Ptr VestaFp :=
  if b then tPtr else nilPtr

/-- Look up the `(fst, snd)` preimage of a heap pair pointer in `store.pairs`. -/
def unpair (store : Store) (what : String) (p : Ptr VestaFp) :
    Except String (Ptr VestaFp × Ptr VestaFp) :=
  match store.pairs[p.hash]? with
  | some ab => .ok ab
  | none => .error s!"missing pair preimage for {what} (hash={p.hash})"

/-- Look up the `(secret, payload)` preimage of a commitment digest in `store.comms`. -/
def openComm (store : Store) (h : VestaFp) : Except String (VestaFp × Ptr VestaFp) :=
  match store.comms[h]? with
  | some sp => .ok sp
  | none => .error s!"missing commitment preimage (hash={h})"

/-- Evaluate a unary built-in operator (`Op1` codes `0..8`) at the pointer level.
Returns `.error` only on missing pair/commitment preimage, `.ok none` on dynamic type errors,
and `.ok (some (v', store'))` on success. -/
def evalPtrOp1 (store : Store) (opPtr : Ptr VestaFp) (v : Ptr VestaFp) :
    Except String (Option (Ptr VestaFp × Store)) :=
  if opPtr.tag != Tag.op then
    .ok none
  else
    match opPtr.hash.toNat with
    | 0 => -- Op1.car
      if v.tag == Tag.nil then
        .ok (some (nilPtr, store))
      else if v.tag == Tag.cons then do
        let (a, _) ← unpair store "car" v
        let a ← checkWellFormedValPtr "car" a
        .ok (some (a, store))
      else
        .ok none
    | 1 => -- Op1.cdr
      if v.tag == Tag.nil then
        .ok (some (nilPtr, store))
      else if v.tag == Tag.cons then do
        let (_, b) ← unpair store "cdr" v
        let b ← checkWellFormedValPtr "cdr" b
        .ok (some (b, store))
      else
        .ok none
    | 2 => -- Op1.atom
      if v.tag == Tag.cons then
        .ok (some (nilPtr, store))
      else
        .ok (some (tPtr, store))
    | 3 => -- Op1.commit
      let (cPtr, store1) := store.internComm 0 v
      .ok (some (cPtr, store1))
    | 4 => -- Op1.open_
      if v.tag == Tag.comm || v.tag == Tag.num then do
        let (_, payload) ← openComm store v.hash
        let payload ← checkWellFormedValPtr "open" payload
        .ok (some (payload, store))
      else
        .ok none
    | 5 => -- Op1.secret
      if v.tag == Tag.comm || v.tag == Tag.num then do
        let (sec, payload) ← openComm store v.hash
        let _ ← checkWellFormedValPtr "secret" payload
        .ok (some (⟨Tag.num, sec⟩, store))
      else
        .ok none
    | 6 => -- Op1.num
      if v.tag == Tag.num || v.tag == Tag.u64 || v.tag == Tag.comm then
        .ok (some (⟨Tag.num, v.hash⟩, store))
      else
        .ok none
    | 7 => -- Op1.u64
      if v.tag == Tag.u64 then
        .ok (some (v, store))
      else if v.tag == Tag.num then
        let u := UInt64.ofNat v.hash.toNat
        .ok (some (⟨Tag.u64, VestaFp.ofNat u.toNat⟩, store))
      else
        .ok none
    | 8 => -- Op1.comm
      if v.tag == Tag.comm || v.tag == Tag.num then
        .ok (some (⟨Tag.comm, v.hash⟩, store))
      else
        .ok none
    | _ => .ok none

/-- Evaluate a binary built-in operator (`Op2` codes `0..12`) at the pointer level.
Returns `none` on dynamic type/domain errors (e.g. division by zero or mismatched tags),
and `some (v', store')` on success. -/
def evalPtrOp2 (store : Store) (opPtr : Ptr VestaFp) (v1 v2 : Ptr VestaFp) :
    Option (Ptr VestaFp × Store) :=
  if opPtr.tag != Tag.op then
    none
  else
    match opPtr.hash.toNat with
    | 0 => -- Op2.cons
      let (cPtr, store1) := store.internPair Tag.cons v1 v2
      some (cPtr, store1)
    | 1 => -- Op2.hide
      if v1.tag == Tag.num then
        let (cPtr, store1) := store.internComm v1.hash v2
        some (cPtr, store1)
      else
        none
    | 2 => -- Op2.eq
      some (boolPtr (v1 == v2), store)
    | 3 => -- Op2.numEq
      if (v1.tag == Tag.num && v2.tag == Tag.num) ||
         (v1.tag == Tag.u64 && v2.tag == Tag.u64) then
        some (boolPtr (v1.hash == v2.hash), store)
      else
        none
    | 4 => -- Op2.add
      if v1.tag == Tag.num && v2.tag == Tag.num then
        some (⟨Tag.num, v1.hash + v2.hash⟩, store)
      else if v1.tag == Tag.u64 && v2.tag == Tag.u64 then
        let res := UInt64.ofNat v1.hash.toNat + UInt64.ofNat v2.hash.toNat
        some (⟨Tag.u64, VestaFp.ofNat res.toNat⟩, store)
      else
        none
    | 5 => -- Op2.sub
      if v1.tag == Tag.num && v2.tag == Tag.num then
        some (⟨Tag.num, v1.hash - v2.hash⟩, store)
      else if v1.tag == Tag.u64 && v2.tag == Tag.u64 then
        let res := UInt64.ofNat v1.hash.toNat - UInt64.ofNat v2.hash.toNat
        some (⟨Tag.u64, VestaFp.ofNat res.toNat⟩, store)
      else
        none
    | 6 => -- Op2.mul
      if v1.tag == Tag.num && v2.tag == Tag.num then
        some (⟨Tag.num, v1.hash * v2.hash⟩, store)
      else if v1.tag == Tag.u64 && v2.tag == Tag.u64 then
        let res := UInt64.ofNat v1.hash.toNat * UInt64.ofNat v2.hash.toNat
        some (⟨Tag.u64, VestaFp.ofNat res.toNat⟩, store)
      else
        none
    | 7 => -- Op2.div
      if v1.tag == Tag.num && v2.tag == Tag.num then
        if v2.hash == 0 then none
        else some (⟨Tag.num, v1.hash * v2.hash.inv⟩, store)
      else if v1.tag == Tag.u64 && v2.tag == Tag.u64 then
        if v2.hash == 0 then none
        else
          let res := UInt64.ofNat v1.hash.toNat / UInt64.ofNat v2.hash.toNat
          some (⟨Tag.u64, VestaFp.ofNat res.toNat⟩, store)
      else
        none
    | 8 => -- Op2.mod
      if v1.tag == Tag.u64 && v2.tag == Tag.u64 then
        if v2.hash == 0 then none
        else
          let res := UInt64.ofNat v1.hash.toNat % UInt64.ofNat v2.hash.toNat
          some (⟨Tag.u64, VestaFp.ofNat res.toNat⟩, store)
      else
        none
    | 9 => -- Op2.lt
      if v1.tag == Tag.u64 && v2.tag == Tag.u64 then
        some (boolPtr (UInt64.ofNat v1.hash.toNat < UInt64.ofNat v2.hash.toNat), store)
      else
        none
    | 10 => -- Op2.le
      if v1.tag == Tag.u64 && v2.tag == Tag.u64 then
        some (boolPtr (UInt64.ofNat v1.hash.toNat <= UInt64.ofNat v2.hash.toNat), store)
      else
        none
    | 11 => -- Op2.gt
      if v1.tag == Tag.u64 && v2.tag == Tag.u64 then
        some (boolPtr (UInt64.ofNat v1.hash.toNat > UInt64.ofNat v2.hash.toNat), store)
      else
        none
    | 12 => -- Op2.ge
      if v1.tag == Tag.u64 && v2.tag == Tag.u64 then
        some (boolPtr (UInt64.ofNat v1.hash.toNat >= UInt64.ofNat v2.hash.toNat), store)
      else
        none
    | _ => none

/-- Core single-step pointer VM transition before the shared control-register canonicality check. -/
def ptrStepCore (store : Store) (st : PtrState) : Except String (PtrState × Store) :=
  -- Rule 2: Value continuation dispatch
  if isValTag st.ctrl.tag then
    let v := st.ctrl
    if st.cont.tag == Tag.outermost then
      .ok (⟨v, envEmptyPtr, terminalPtr⟩, store)
    else if st.cont.tag == Tag.argCont then do
      let (pArgEnv, k) ← unpair store "argCont" st.cont
      let (argE, savedEnv) ← unpair store "argCont.argEnv" pArgEnv
      let (funcK, store1) := store.internPair Tag.funcCont v k
      .ok (⟨argE, savedEnv, funcK⟩, store1)
    else if st.cont.tag == Tag.funcCont then do
      let (fnVal, k) ← unpair store "funcCont" st.cont
      if fnVal.tag == Tag.closure then do
        let (body, closedEnv) ← unpair store "closure" fnVal
        let (newEnv, store1) := store.internPair Tag.envCons v closedEnv
        .ok (⟨body, newEnv, k⟩, store1)
      else if fnVal.tag == Tag.recClosure then do
        let (fnBody, closedEnv) ← unpair store "recClosure" fnVal
        let (env1, store1) := store.internPair Tag.envCons fnVal closedEnv
        let (env2, store2) := store1.internPair Tag.envCons v env1
        .ok (⟨fnBody, env2, k⟩, store2)
      else
        .ok (PtrState.errorState, store)
    else if st.cont.tag == Tag.letCont then do
      let (pBodyEnv, k) ← unpair store "letCont" st.cont
      let (body, savedEnv) ← unpair store "letCont.bodyEnv" pBodyEnv
      let (newEnv, store1) := store.internPair Tag.envCons v savedEnv
      .ok (⟨body, newEnv, k⟩, store1)
    else if st.cont.tag == Tag.ifCont then do
      let (pBEnv, k) ← unpair store "ifCont" st.cont
      let (pBranches, savedEnv) ← unpair store "ifCont.branchesEnv" pBEnv
      let (thenE, elseE) ← unpair store "ifCont.branches" pBranches
      let branch := if v.tag == Tag.nil then elseE else thenE
      .ok (⟨branch, savedEnv, k⟩, store)
    else if st.cont.tag == Tag.unopCont then do
      let (opPtr, k) ← unpair store "unopCont" st.cont
      match ← evalPtrOp1 store opPtr v with
      | some (v', store1) => .ok (⟨v', st.env, k⟩, store1)
      | none => .ok (PtrState.errorState, store)
    else if st.cont.tag == Tag.binop1Cont then do
      let (pOpA2, pEnvK) ← unpair store "binop1Cont" st.cont
      let (opPtr, arg2) ← unpair store "binop1Cont.opA2" pOpA2
      let (savedEnv, k) ← unpair store "binop1Cont.envK" pEnvK
      let (pOpV1, store1) := store.mkPair opPtr v
      let (b2K, store2) := store1.internPair Tag.binop2Cont pOpV1 k
      .ok (⟨arg2, savedEnv, b2K⟩, store2)
    else if st.cont.tag == Tag.binop2Cont then do
      let (pOpV1, k) ← unpair store "binop2Cont" st.cont
      let (opPtr, v1) ← unpair store "binop2Cont.opV1" pOpV1
      match evalPtrOp2 store opPtr v1 v with
      | some (v', store1) => .ok (⟨v', st.env, k⟩, store1)
      | none => .ok (PtrState.errorState, store)
    else
      .ok (PtrState.errorState, store)
  -- Rule 3: Variable lookup start (4-hop)
  else if st.ctrl.tag == Tag.var then
    if st.env.tag == Tag.envCons then do
      let (v0, r0) ← unpair store "var.envCons0" st.env
      if st.ctrl.hash == VestaFp.ofNat 0 then do
        let v0 ← checkWellFormedValPtr "var" v0
        .ok (⟨v0, st.env, st.cont⟩, store)
      else if r0.tag == Tag.envCons then do
        let (v1, r1) ← unpair store "var.envCons1" r0
        if st.ctrl.hash == VestaFp.ofNat 1 then do
          let v1 ← checkWellFormedValPtr "var" v1
          .ok (⟨v1, st.env, st.cont⟩, store)
        else if r1.tag == Tag.envCons then do
          let (v2, r2) ← unpair store "var.envCons2" r1
          if st.ctrl.hash == VestaFp.ofNat 2 then do
            let v2 ← checkWellFormedValPtr "var" v2
            .ok (⟨v2, st.env, st.cont⟩, store)
          else if r2.tag == Tag.envCons then do
            let (v3, r3) ← unpair store "var.envCons3" r2
            if st.ctrl.hash == VestaFp.ofNat 3 then do
              let v3 ← checkWellFormedValPtr "var" v3
              .ok (⟨v3, st.env, st.cont⟩, store)
            else
              let (lkCont, store1) := store.internPair Tag.lookupCont st.env st.cont
              .ok (⟨⟨Tag.lookupCtrl, st.ctrl.hash - VestaFp.ofNat 4⟩, r3, lkCont⟩, store1)
          else .ok (PtrState.errorState, store)
        else .ok (PtrState.errorState, store)
      else .ok (PtrState.errorState, store)
    else
      .ok (PtrState.errorState, store)
  -- Rule 4: Variable lookup hop (4-hop)
  else if st.ctrl.tag == Tag.lookupCtrl then
    if st.cont.tag == Tag.lookupCont then
      if st.env.tag == Tag.envCons then do
        let (v0, r0) ← unpair store "lookup.envCons0" st.env
        if st.ctrl.hash == VestaFp.ofNat 0 then do
          let v0 ← checkWellFormedValPtr "lookup" v0
          let (savedEnv, origCont) ← unpair store "lookupCont" st.cont
          .ok (⟨v0, savedEnv, origCont⟩, store)
        else if r0.tag == Tag.envCons then do
          let (v1, r1) ← unpair store "lookup.envCons1" r0
          if st.ctrl.hash == VestaFp.ofNat 1 then do
            let v1 ← checkWellFormedValPtr "lookup" v1
            let (savedEnv, origCont) ← unpair store "lookupCont" st.cont
            .ok (⟨v1, savedEnv, origCont⟩, store)
          else if r1.tag == Tag.envCons then do
            let (v2, r2) ← unpair store "lookup.envCons2" r1
            if st.ctrl.hash == VestaFp.ofNat 2 then do
              let v2 ← checkWellFormedValPtr "lookup" v2
              let (savedEnv, origCont) ← unpair store "lookupCont" st.cont
              .ok (⟨v2, savedEnv, origCont⟩, store)
            else if r2.tag == Tag.envCons then do
              let (v3, r3) ← unpair store "lookup.envCons3" r2
              if st.ctrl.hash == VestaFp.ofNat 3 then do
                let v3 ← checkWellFormedValPtr "lookup" v3
                let (savedEnv, origCont) ← unpair store "lookupCont" st.cont
                .ok (⟨v3, savedEnv, origCont⟩, store)
              else
                .ok (⟨⟨Tag.lookupCtrl, st.ctrl.hash - VestaFp.ofNat 4⟩, r3, st.cont⟩, store)
            else .ok (PtrState.errorState, store)
          else .ok (PtrState.errorState, store)
        else .ok (PtrState.errorState, store)
      else
        .ok (PtrState.errorState, store)
    else
      .ok (PtrState.errorState, store)
  -- Rule 5: Compound expression steps
  else if st.ctrl.tag == Tag.lam then do
    let (body, _) ← unpair store "lam" st.ctrl
    let (clos, store1) := store.internPair Tag.closure body st.env
    .ok (⟨clos, st.env, st.cont⟩, store1)
  else if st.ctrl.tag == Tag.letrec then do
    let (fnBody, body) ← unpair store "letrec" st.ctrl
    let (rv, store1) := store.internPair Tag.recClosure fnBody st.env
    let (newEnv, store2) := store1.internPair Tag.envCons rv st.env
    .ok (⟨body, newEnv, st.cont⟩, store2)
  else if st.ctrl.tag == Tag.app then do
    let (fnE, argE) ← unpair store "app" st.ctrl
    let (pArgEnv, store1) := store.mkPair argE st.env
    let (argK, store2) := store1.internPair Tag.argCont pArgEnv st.cont
    .ok (⟨fnE, st.env, argK⟩, store2)
  else if st.ctrl.tag == Tag.let_ then do
    let (rhs, body) ← unpair store "let_" st.ctrl
    let (pBodyEnv, store1) := store.mkPair body st.env
    let (letK, store2) := store1.internPair Tag.letCont pBodyEnv st.cont
    .ok (⟨rhs, st.env, letK⟩, store2)
  else if st.ctrl.tag == Tag.ifExpr then do
    let (condE, branches) ← unpair store "ifExpr" st.ctrl
    let (pBEnv, store1) := store.mkPair branches st.env
    let (ifK, store2) := store1.internPair Tag.ifCont pBEnv st.cont
    .ok (⟨condE, st.env, ifK⟩, store2)
  else if st.ctrl.tag == Tag.unopExpr then do
    let (opPtr, argE) ← unpair store "unopExpr" st.ctrl
    let (unopK, store1) := store.internPair Tag.unopCont opPtr st.cont
    .ok (⟨argE, st.env, unopK⟩, store1)
  else if st.ctrl.tag == Tag.binopExpr then do
    let (opPtr, pArgs) ← unpair store "binopExpr" st.ctrl
    let (arg1, arg2) ← unpair store "binopExpr.args" pArgs
    let (pOpA2, store1) := store.mkPair opPtr arg2
    let (pEnvK, store2) := store1.mkPair st.env st.cont
    let (b1K, store3) := store2.internPair Tag.binop1Cont pOpA2 pEnvK
    .ok (⟨arg1, st.env, b1K⟩, store3)
  else
    .ok (PtrState.errorState, store)

/-- Single-step pointer VM transition mirroring `Lang.CEK.step?` step-for-step.
Returns `.error` when a required pair/commitment preimage is missing from `store` or when
advice-derived pointer data violates value well-formedness (`AUD-26`); all dynamic runtime errors
transition deterministically to `PtrState.errorState`. -/
def ptrStep (store : Store) (st : PtrState) : Except String (PtrState × Store) :=
  -- Rule 1: Stutter on terminal / error continuations
  if st.cont.tag == Tag.terminal || st.cont.tag == Tag.error then
    .ok (st, store)
  else do
    let (next, store') ← ptrStepCore store st
    let _ ← checkCanonicalCtrl "ctrl" next.ctrl
    .ok (next, store')

/-- Run `ptrStep` up to `fuel` steps until reaching `Tag.terminal` or `Tag.error` (or running out
of fuel), returning the final `PtrState`, accumulated `Store`, and step count. -/
def ptrRun (fuel : Nat) (store : Store) (st : PtrState) : Except String (PtrState × Store × Nat) :=
  go fuel 0 store st
where
  go : Nat → Nat → Store → PtrState → Except String (PtrState × Store × Nat)
    | remFuel, steps, s, cur =>
      if cur.cont.tag == Tag.terminal || cur.cont.tag == Tag.error then
        .ok (cur, s, steps)
      else
        match remFuel with
        | 0 => .ok (cur, s, steps)
        | remFuel' + 1 => do
          let (next, s') ← ptrStep s cur
          go remFuel' (steps + 1) s' next

end Lurk.VM
