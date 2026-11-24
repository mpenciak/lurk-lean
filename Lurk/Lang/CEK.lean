module

public import Lurk.Lang.AST
public import Lurk.VM.Tag
public import Lurk.Gadgets.DomainTag
public import Lurk.Gadgets.Poseidon
public import Std.Data.HashMap

/-!
# Tree CEK Machine, Operational Semantics, and Poseidon Encodings (`Lurk.Lang.CEK`)

Implements the formal small-step CEK machine, Poseidon hashing helpers, canonical pointer encodings,
and fuel-bounded executable interpreter for mini-Lurk 2.0 (see `docs/lurk-design.md` Sections 5
and 6.1–6.2; decisions `D54`, `D56`, `D57`, `D58`):

- **Poseidon helpers (`neptuneVestaT5` over `VestaFp`)**: `hashPair`, `mkPair`, `poseidonCommHash`,
  `hashSym` (with exported `bytesToNatLE`, `chunkList`, `symToLimbs`, `limbsToBlocks`, `hashSymStep`
  for injectivity proofs), `encodeVal`, `encodeExpr`, `encodeEnv`, `commitHash`.
- **CEK machine**: `Env`, `Control`, `Cont`, `State`, `State.init`, `State.errorState`, `CommOracle`,
  `CommOracle.Valid`, `encodeControl`, `encodeCont`, `encodeState`.
- **Built-in operators**: `evalOp1` (`Op1Result`) and `evalOp2` (`Op2Result`).
- **Total 1-step transition**: `CEK.step?`, `CEK.stepN?`, `CEK.Steps`.
- **Executable interpreter**: `CommMap`, `EvalResult`, and `evalFuel` (automatically recording
  commitments produced by `Op1.commit` and `Op2.hide`).
-/

@[expose] public section

namespace Lurk.Lang

open Lurk
open Lurk.VM

/-! ## Poseidon Parameters and Hash Helpers (Section 6.1) -/

/-- Production Neptune Poseidon `t = 5` (`rate = 4`, `R_F = 8`, `R_P = 56`, `x^5`) over `VestaFp`
(matching `Lurk.Nova.poseidonT5Vesta`). -/
def poseidonT5Params : PoseidonParams VestaFp 5 :=
  PoseidonParams.mkNeptuneParams 5 4 56

/-- Hash two VM pointers using 4-to-1 Neptune Poseidon (`DomainTag.merkleArity4 = 15`, lane 1). -/
def hashPair (a b : Ptr VestaFp) : VestaFp :=
  poseidonHashPtrs poseidonT5Params a b

/-- Construct an internal `Tag.pair` pointer node from two child pointers. -/
def mkPair (a b : Ptr VestaFp) : Ptr VestaFp :=
  ⟨VM.Tag.pair, hashPair a b⟩

/-- Commitment hash `poseidonCommHash(secret, payload)` with domain tag `DomainTag.lurkCommTag`. -/
def poseidonCommHash (secret : VestaFp) (payload : Ptr VestaFp) : VestaFp :=
  (poseidonPerm poseidonT5Params
    #v[((DomainTag.lurkCommTag : Nat) : VestaFp), secret, payload.tag, payload.hash, 0])[1]

/-- Encode a list of bytes as a little-endian natural number (`∑ b_i * 256^i`). -/
def bytesToNatLE : List UInt8 → Nat
  | [] => 0
  | b :: rest => b.toNat + 256 * bytesToNatLE rest

/-- Split a list into consecutive chunks of size at most `k` (`0 < k`). -/
def chunkList {α : Type} (k : Nat) (hk : 0 < k) : List α → List (List α)
  | [] => []
  | x :: xs => (x :: xs).take k :: chunkList k hk ((x :: xs).drop k)
termination_by xs => xs.length
decreasing_by
  simp [List.length_drop]
  omega

/-- Encode a symbol string's UTF-8 bytes into 31-byte little-endian `VestaFp` limbs
(each `< 2^248 < Pasta.q`). -/
def symToLimbs (s : String) : List VestaFp :=
  (chunkList 31 (by omega) s.toUTF8.toList).map fun chunk =>
    VestaFp.ofNat (bytesToNatLE chunk)

/-- Group a list of field elements into 3-limb blocks, zero-padding any trailing partial block. -/
def limbsToBlocks : List VestaFp → List (Vector VestaFp 3)
  | [] => []
  | [a] => [#v[a, 0, 0]]
  | [a, b] => [#v[a, b, 0]]
  | a :: b :: c :: rest => #v[a, b, c] :: limbsToBlocks rest

/-- Single lane-1 compression step for `hashSym` with domain tag `DomainTag.lurkSymTag`. -/
def hashSymStep (acc : VestaFp) (b : Vector VestaFp 3) : VestaFp :=
  (poseidonPerm poseidonT5Params
    #v[((DomainTag.lurkSymTag : Nat) : VestaFp), acc, b[0], b[1], b[2]])[1]

/-- Hash a symbol name into `VestaFp` via chained lane-1 `poseidonPerm` compression
with domain tag `DomainTag.lurkSymTag` (Section 6.1). -/
def hashSym (s : String) : VestaFp :=
  let acc0 := VestaFp.ofNat s.utf8ByteSize
  match limbsToBlocks (symToLimbs s) with
  | [] => hashSymStep acc0 #v[0, 0, 0]
  | blocks => blocks.foldl hashSymStep acc0

/-! ## Canonical Pointer Encodings for Values, Expressions, and Environments (Section 6.2) -/

mutual
  /-- Encode a runtime value as a canonical tagged VM pointer (`tags 0..7`). -/
  def encodeVal : Val → Ptr VestaFp
    | .nil => VM.nilPtr
    | .cons car cdr => ⟨VM.Tag.cons, hashPair (encodeVal car) (encodeVal cdr)⟩
    | .sym name => ⟨VM.Tag.sym, hashSym name⟩
    | .num x => ⟨VM.Tag.num, x⟩
    | .u64 u => ⟨VM.Tag.u64, VestaFp.ofNat u.toNat⟩
    | .comm h => ⟨VM.Tag.comm, h⟩
    | .closure body env => ⟨VM.Tag.closure, hashPair (encodeExpr body) (encodeEnv env)⟩
    | .recClosure fnBody env => ⟨VM.Tag.recClosure, hashPair (encodeExpr fnBody) (encodeEnv env)⟩

  /-- Encode a core expression as a canonical tagged VM pointer (`tags 0..7` for `.val`, `32..39`
  otherwise). -/
  def encodeExpr : Expr → Ptr VestaFp
    | .val v => encodeVal v
    | .var idx => ⟨VM.Tag.var, VestaFp.ofNat idx⟩
    | .lam body => ⟨VM.Tag.lam, hashPair (encodeExpr body) VM.nilPtr⟩
    | .app fn arg => ⟨VM.Tag.app, hashPair (encodeExpr fn) (encodeExpr arg)⟩
    | .let_ rhs body => ⟨VM.Tag.let_, hashPair (encodeExpr rhs) (encodeExpr body)⟩
    | .letrec fnBody body => ⟨VM.Tag.letrec, hashPair (encodeExpr fnBody) (encodeExpr body)⟩
    | .if_ cond t e =>
      ⟨VM.Tag.ifExpr, hashPair (encodeExpr cond) (mkPair (encodeExpr t) (encodeExpr e))⟩
    | .unop op arg => ⟨VM.Tag.unopExpr, hashPair (VM.op1Ptr op) (encodeExpr arg)⟩
    | .binop op a1 a2 =>
      ⟨VM.Tag.binopExpr, hashPair (VM.op2Ptr op) (mkPair (encodeExpr a1) (encodeExpr a2))⟩

  /-- Encode a value environment list as a canonical tagged VM pointer (`tags 16..17`). -/
  def encodeEnv : List Val → Ptr VestaFp
    | [] => VM.envEmptyPtr
    | v :: vs => ⟨VM.Tag.envCons, hashPair (encodeVal v) (encodeEnv vs)⟩
end

/-- Cryptographic commitment digest for `(secret, v)`. -/
def commitHash (secret : VestaFp) (v : Val) : VestaFp :=
  poseidonCommHash secret (encodeVal v)

/-! ## CEK Machine Types (Section 5.1) -/

/-- Value environment mapping de Bruijn indices `0, 1, ...` to bound values. -/
abbrev Env := List Val

/-- CEK control component: either an expression under evaluation or an in-progress de Bruijn
variable lookup. -/
inductive Control where
  | expr (e : Expr)
  | lookup (idx : Nat)
  deriving DecidableEq, Repr

/-- CEK continuation frames. -/
inductive Cont where
  | outermost
  | terminal
  | error
  | lookup (savedEnv : Env) (k : Cont)
  | arg (argExpr : Expr) (savedEnv : Env) (k : Cont)
  | func (fnVal : Val) (k : Cont)
  | let_ (body : Expr) (savedEnv : Env) (k : Cont)
  | if_ (thenExpr elseExpr : Expr) (savedEnv : Env) (k : Cont)
  | unop (op : Op1) (k : Cont)
  | binop1 (op : Op2) (arg2 : Expr) (savedEnv : Env) (k : Cont)
  | binop2 (op : Op2) (val1 : Val) (k : Cont)
  deriving DecidableEq, Repr

/-- Complete CEK abstract machine state. -/
structure State where
  control : Control
  env : Env
  cont : Cont
  deriving DecidableEq, Repr

namespace State

/-- Initial CEK state for evaluating `e` in the empty environment. -/
def init (e : Expr) : State :=
  ⟨.expr e, [], .outermost⟩

/-- Canonical error state (clears both `control` and `env` to avoid leaking private bindings). -/
def errorState : State :=
  ⟨.expr (.val .nil), [], .error⟩

end State

/-- Partial map from commitment digests to `(secret, payload)` preimages. -/
abbrev CommOracle := VestaFp → Option (VestaFp × Val)

/-- A commitment oracle is valid when every returned `(s, v)` hashes back to its key `h`. -/
def CommOracle.Valid (co : CommOracle) : Prop :=
  ∀ h s v, co h = some (s, v) → commitHash s v = h

/-! ## Canonical State Encodings (Section 6.2) -/

/-- Encode a CEK `Control` as a canonical tagged VM pointer. -/
def encodeControl : Control → Ptr VestaFp
  | .expr e => encodeExpr e
  | .lookup idx => ⟨VM.Tag.lookupCtrl, VestaFp.ofNat idx⟩

/-- Encode a CEK continuation `Cont` as a canonical tagged VM pointer (`tags 48..58`). -/
def encodeCont : Cont → Ptr VestaFp
  | .outermost => VM.outermostPtr
  | .terminal => VM.terminalPtr
  | .error => VM.errorContPtr
  | .lookup savedEnv k =>
    ⟨VM.Tag.lookupCont, hashPair (encodeEnv savedEnv) (encodeCont k)⟩
  | .arg argE savedEnv k =>
    ⟨VM.Tag.argCont, hashPair (mkPair (encodeExpr argE) (encodeEnv savedEnv)) (encodeCont k)⟩
  | .func fnVal k =>
    ⟨VM.Tag.funcCont, hashPair (encodeVal fnVal) (encodeCont k)⟩
  | .let_ body savedEnv k =>
    ⟨VM.Tag.letCont, hashPair (mkPair (encodeExpr body) (encodeEnv savedEnv)) (encodeCont k)⟩
  | .if_ t e savedEnv k =>
    ⟨VM.Tag.ifCont,
      hashPair (mkPair (mkPair (encodeExpr t) (encodeExpr e)) (encodeEnv savedEnv)) (encodeCont k)⟩
  | .unop op k =>
    ⟨VM.Tag.unopCont, hashPair (VM.op1Ptr op) (encodeCont k)⟩
  | .binop1 op a2 savedEnv k =>
    ⟨VM.Tag.binop1Cont,
      hashPair (mkPair (VM.op2Ptr op) (encodeExpr a2)) (mkPair (encodeEnv savedEnv) (encodeCont k))⟩
  | .binop2 op v1 k =>
    ⟨VM.Tag.binop2Cont, hashPair (mkPair (VM.op2Ptr op) (encodeVal v1)) (encodeCont k)⟩

/-- Encode a CEK `State` as the 6-wire VM state vector
`#v[ctrl.tag, ctrl.hash, env.tag, env.hash, cont.tag, cont.hash]`. -/
def encodeState (s : State) : Vector VestaFp 6 :=
  let c := encodeControl s.control
  let e := encodeEnv s.env
  let k := encodeCont s.cont
  #v[c.tag, c.hash, e.tag, e.hash, k.tag, k.hash]

/-! ## Built-in Operators (Sections 4.1, 5.2–5.3) -/

/-- Convert a Lean `Bool` to a Lurk boolean value (`true ↦ 't`, `false ↦ nil`). -/
def Val.ofBool (b : Bool) : Val :=
  if b then .sym "t" else .nil

/-- Result of evaluating a unary operator `Op1`. -/
inductive Op1Result where
  | ok (v : Val)
  | typeError
  | missingPreimage
  deriving DecidableEq, Repr

/-- Evaluate a unary built-in operator `op` on value `v` with commitment oracle `co`. -/
def evalOp1 (co : CommOracle) (op : Op1) (v : Val) : Op1Result :=
  match op with
  | .car =>
    match v with
    | .nil => .ok .nil
    | .cons a _ => .ok a
    | _ => .typeError
  | .cdr =>
    match v with
    | .nil => .ok .nil
    | .cons _ b => .ok b
    | _ => .typeError
  | .atom =>
    match v with
    | .cons _ _ => .ok .nil
    | _ => .ok (.sym "t")
  | .commit =>
    .ok (.comm (commitHash 0 v))
  | .open_ =>
    match v with
    | .comm h | .num h =>
      match co h with
      | some (_, payload) => .ok payload
      | none => .missingPreimage
    | _ => .typeError
  | .secret =>
    match v with
    | .comm h | .num h =>
      match co h with
      | some (sec, _) => .ok (.num sec)
      | none => .missingPreimage
    | _ => .typeError
  | .num =>
    match v with
    | .num x => .ok (.num x)
    | .u64 u => .ok (.num (VestaFp.ofNat u.toNat))
    | .comm h => .ok (.num h)
    | _ => .typeError
  | .u64 =>
    match v with
    | .u64 u => .ok (.u64 u)
    | .num x => .ok (.u64 (UInt64.ofNat x.toNat))
    | _ => .typeError
  | .comm =>
    match v with
    | .comm h => .ok (.comm h)
    | .num x => .ok (.comm x)
    | _ => .typeError

/-- Result of evaluating a binary operator `Op2`. -/
inductive Op2Result where
  | ok (v : Val)
  | error
  deriving DecidableEq, Repr

/-- Evaluate a binary built-in operator `op` on `(v1, v2)`. -/
def evalOp2 (op : Op2) (v1 v2 : Val) : Op2Result :=
  match op with
  | .cons => .ok (.cons v1 v2)
  | .hide =>
    match v1 with
    | .num sec => .ok (.comm (commitHash sec v2))
    | _ => .error
  | .eq => .ok (Val.ofBool (v1 == v2))
  | .numEq =>
    match v1, v2 with
    | .num a, .num b => .ok (Val.ofBool (a == b))
    | .u64 a, .u64 b => .ok (Val.ofBool (a == b))
    | _, _ => .error
  | .add =>
    match v1, v2 with
    | .num a, .num b => .ok (.num (a + b))
    | .u64 a, .u64 b => .ok (.u64 (a + b))
    | _, _ => .error
  | .sub =>
    match v1, v2 with
    | .num a, .num b => .ok (.num (a - b))
    | .u64 a, .u64 b => .ok (.u64 (a - b))
    | _, _ => .error
  | .mul =>
    match v1, v2 with
    | .num a, .num b => .ok (.num (a * b))
    | .u64 a, .u64 b => .ok (.u64 (a * b))
    | _, _ => .error
  | .div =>
    match v1, v2 with
    | .num a, .num b => if b == 0 then .error else .ok (.num (a * b.inv))
    | .u64 a, .u64 b => if b == 0 then .error else .ok (.u64 (a / b))
    | _, _ => .error
  | .mod =>
    match v1, v2 with
    | .u64 a, .u64 b => if b == 0 then .error else .ok (.u64 (a % b))
    | _, _ => .error
  | .lt =>
    match v1, v2 with
    | .u64 a, .u64 b => .ok (Val.ofBool (a < b))
    | _, _ => .error
  | .le =>
    match v1, v2 with
    | .u64 a, .u64 b => .ok (Val.ofBool (a <= b))
    | _, _ => .error
  | .gt =>
    match v1, v2 with
    | .u64 a, .u64 b => .ok (Val.ofBool (a > b))
    | _, _ => .error
  | .ge =>
    match v1, v2 with
    | .u64 a, .u64 b => .ok (Val.ofBool (a >= b))
    | _, _ => .error

/-! ## Total 1-Step CEK Transition (Section 5.3) -/

namespace CEK

/-- Non-recursive total 1-step CEK transition function.
Returns `none` only when `Op1.open_` or `Op1.secret` encounters a `Comm`/`Num` digest missing
from `co`; all runtime type/domain errors transition deterministically to `State.errorState`. -/
def step? (co : CommOracle) (s : State) : Option State :=
  -- Rule 1: Stutter on terminal / error continuations
  match s.cont with
  | .terminal | .error => some s
  | _ =>
    match s.control with
    -- Rule 2: Value continuation dispatch
    | .expr (.val v) =>
      match s.cont with
      | .outermost => some ⟨.expr (.val v), [], .terminal⟩
      | .arg argE savedEnv k => some ⟨.expr argE, savedEnv, .func v k⟩
      | .func (.closure body closedEnv) k => some ⟨.expr body, v :: closedEnv, k⟩
      | .func (.recClosure fnBody closedEnv) k =>
        some ⟨.expr fnBody, v :: .recClosure fnBody closedEnv :: closedEnv, k⟩
      | .func _ _ => some State.errorState
      | .let_ body savedEnv k => some ⟨.expr body, v :: savedEnv, k⟩
      | .if_ thenE elseE savedEnv k =>
        if v == .nil then
          some ⟨.expr elseE, savedEnv, k⟩
        else
          some ⟨.expr thenE, savedEnv, k⟩
      | .unop op k =>
        match evalOp1 co op v with
        | .ok v' => some ⟨.expr (.val v'), s.env, k⟩
        | .typeError => some State.errorState
        | .missingPreimage => none
      | .binop1 op arg2 savedEnv k => some ⟨.expr arg2, savedEnv, .binop2 op v k⟩
      | .binop2 op v1 k =>
        match evalOp2 op v1 v with
        | .ok v' => some ⟨.expr (.val v'), s.env, k⟩
        | .error => some State.errorState
      | .lookup _ _ => some State.errorState
      | .terminal | .error => some s
    -- Rule 3: Variable lookup start (4-hop: idx ∈ {0,1,2,3} resolves in 1 step; idx ≥ 4 advances 4 cells)
    | .expr (.var idx) =>
      match idx, s.env with
      | 0, v0 :: _ => some ⟨.expr (.val v0), s.env, s.cont⟩
      | 1, _ :: v1 :: _ => some ⟨.expr (.val v1), s.env, s.cont⟩
      | 2, _ :: _ :: v2 :: _ => some ⟨.expr (.val v2), s.env, s.cont⟩
      | 3, _ :: _ :: _ :: v3 :: _ => some ⟨.expr (.val v3), s.env, s.cont⟩
      | idx' + 4, _ :: _ :: _ :: _ :: rest4 => some ⟨.lookup idx', rest4, .lookup s.env s.cont⟩
      | _, _ => some State.errorState
    -- Rule 4: Variable lookup hop (4-hop)
    | .lookup idx =>
      match s.cont with
      | .lookup savedEnv origCont =>
        match idx, s.env with
        | 0, v0 :: _ => some ⟨.expr (.val v0), savedEnv, origCont⟩
        | 1, _ :: v1 :: _ => some ⟨.expr (.val v1), savedEnv, origCont⟩
        | 2, _ :: _ :: v2 :: _ => some ⟨.expr (.val v2), savedEnv, origCont⟩
        | 3, _ :: _ :: _ :: v3 :: _ => some ⟨.expr (.val v3), savedEnv, origCont⟩
        | idx' + 4, _ :: _ :: _ :: _ :: rest4 => some ⟨.lookup idx', rest4, s.cont⟩
        | _, _ => some State.errorState
      | _ => some State.errorState
    -- Rule 5: Compound expression steps
    | .expr (.lam body) => some ⟨.expr (.val (.closure body s.env)), s.env, s.cont⟩
    | .expr (.letrec fnBody body) =>
      let rv := Val.recClosure fnBody s.env
      some ⟨.expr body, rv :: s.env, s.cont⟩
    | .expr (.app fnE argE) => some ⟨.expr fnE, s.env, .arg argE s.env s.cont⟩
    | .expr (.let_ rhs body) => some ⟨.expr rhs, s.env, .let_ body s.env s.cont⟩
    | .expr (.if_ condE thenE elseE) =>
      some ⟨.expr condE, s.env, .if_ thenE elseE s.env s.cont⟩
    | .expr (.unop op argE) => some ⟨.expr argE, s.env, .unop op s.cont⟩
    | .expr (.binop op arg1 arg2) =>
      some ⟨.expr arg1, s.env, .binop1 op arg2 s.env s.cont⟩

/-- Run `n` consecutive CEK steps, returning `none` if any step is stuck on a missing commitment. -/
def stepN? (co : CommOracle) : Nat → State → Option State
  | 0, s => some s
  | n + 1, s =>
    match step? co s with
    | some s' => stepN? co n s'
    | none => none

/-- Reflexive-transitive `n`-step CEK execution relation. -/
inductive Steps (co : CommOracle) : Nat → State → State → Prop where
  | refl (s : State) : Steps co 0 s s
  | step {n : Nat} {s1 s2 s3 : State} :
      step? co s1 = some s2 → Steps co n s2 s3 → Steps co (n + 1) s1 s3

end CEK

/-! ## Executable `CommMap`-Threaded Interpreter (Section 5.4) -/

/-- Concrete map from commitment digests to `(secret, payload)` preimages. -/
abbrev CommMap := Std.HashMap VestaFp (VestaFp × Val)

/-- View a `CommMap` as a `CommOracle`. -/
def CommMap.toOracle (m : CommMap) : CommOracle :=
  fun h => m.get? h

/-- Result of fuel-bounded CEK evaluation (`evalFuel`). -/
inductive EvalResult where
  | terminal (v : Val) (steps : Nat) (comms : CommMap)
  | error (steps : Nat)
  | outOfFuel (state : State)
  | missingCommitment (hash : VestaFp)

/-- Record newly created commitments into `comms` before executing a single step. -/
def recordStepComm (s : State) (comms : CommMap) : CommMap :=
  match s.control, s.cont with
  | .expr (.val v), .unop .commit _ =>
    comms.insert (commitHash 0 v) (0, v)
  | .expr (.val v2), .binop2 .hide (.num sec) _ =>
    comms.insert (commitHash sec v2) (sec, v2)
  | _, _ => comms

/-- Extract the commitment digest when `CEK.step?` returns `none` on `open`/`secret`. -/
def missingCommHash (s : State) : VestaFp :=
  match s.control with
  | .expr (.val (.comm h)) => h
  | .expr (.val (.num h)) => h
  | _ => 0

/-- Fuel-bounded CEK interpreter that threads a `CommMap` (automatically recording every
commitment produced by `Op1.commit` and `Op2.hide` alongside any pre-seeded `initComms`). -/
def evalFuel (fuel : Nat) (e : Expr) (initComms : CommMap := {}) : EvalResult :=
  go fuel 0 (State.init e) initComms
where
  go : Nat → Nat → State → CommMap → EvalResult
    | remFuel, steps, s, comms =>
      match s.cont with
      | .terminal =>
        match s.control with
        | .expr (.val v) => .terminal v steps comms
        | _ => .error steps
      | .error => .error steps
      | _ =>
        match remFuel with
        | 0 => .outOfFuel s
        | remFuel' + 1 =>
          let comms' := recordStepComm s comms
          match CEK.step? comms.toOracle s with
          | some s' => go remFuel' (steps + 1) s' comms'
          | none => .missingCommitment (missingCommHash s)

end Lurk.Lang
