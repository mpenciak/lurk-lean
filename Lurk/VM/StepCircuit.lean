module

public import Lurk.VM.Store
public import Lurk.VM.PointerStep
public import Lurk.VM.CircuitGadgets
public import Lurk.Gadgets.Mux
public import Lurk.Nova.IVC

/-!
# Lurk CEK Step Circuit and Nova IVC Integration (`Lurk.VM.StepCircuit`)

Implements the 6-wire R1CS step circuit `lurkStepCircuit : Nova.StepCircuitWithAdvice 6 Store`
and end-to-end Pallas/Vesta Nova `RecursiveSNARK` wrappers (`setup`, `prove`, `verify`) following
`docs/lurk-design.md` Sections 7.1–7.3 (decisions D58, D59).

## Wire Layout (`arity = 6`)
`z = #v[ctrl.tag, ctrl.hash, env.tag, env.hash, cont.tag, cont.hash]`

## Verification-Friendly Modular Structure
The step circuit is decomposed into composable sub-gadgets in `Circuit VestaFp H`:
- `stepOp1`: all 9 unary operators (`Op1` codes `0..8`) using `condUnconsPair`, `condOpenComm`,
  `poseidonCommHashCompact`, and `u64Truncate`.
- `stepOp2`: all 13 binary operators (`Op2` codes `0..12`) using `poseidonHashPtrsCompact`,
  `poseidonCommHashCompact`, zero-gated `u64Add`/`u64SubLt`/`u64Mul`/`u64DivRem`, and
  safe field division (`select activeNumDiv b 1`).
- `stepValCont`: value continuation dispatch (`outermost`, `argCont`, `funcCont`, `letCont`,
  `ifCont`, `unopCont`, `binop1Cont`, `binop2Cont`, and invalid-continuation error).
- `stepVarLookup`: variable lookup start (`Tag.var`) and hop (`Tag.lookupCtrl`), sharing a single
  conditional `env` unpack.
- `stepCompoundExpr`: compound expression rules (`lam`, `letrec`, `app`, `let_`, `ifExpr`,
  `unopExpr`, `binopExpr`).
- `lurkStepBody`: top-level one-hot dispatch verified with `assertOneHotStrict`, routing
  stutter states (`terminal`/`error`) to `zIn` and dynamic errors (`isErr = 1`) to
  `PtrState.errorState`.

## Relocatability (`AUD-22`) & Inactive-Branch Safety
Every witness closure evaluates input wires solely through `Lin.eval env` and reads advice solely
through `proj : H → Store`. All pair/commitment openings and sub-modulus `U64` / division gadgets
are gated on their active selector so inactive branches never fail R1CS constraints.
-/

@[expose] public section

namespace Lurk.VM

open Lurk

/-! ## Constant Pointer & Selector Helpers -/

/-- Lift a concrete `Ptr VestaFp` to constant `Lin VestaFp` wires (0 constraints). -/
def constPtr (p : Ptr VestaFp) : Ptr (Lin VestaFp) :=
  ⟨.const p.tag, .const p.hash⟩

def nilPtrLin : Ptr (Lin VestaFp) := constPtr nilPtr
def tPtrLin : Ptr (Lin VestaFp) := constPtr tPtr
def envEmptyPtrLin : Ptr (Lin VestaFp) := constPtr envEmptyPtr
def terminalPtrLin : Ptr (Lin VestaFp) := constPtr terminalPtr
def errorContPtrLin : Ptr (Lin VestaFp) := constPtr errorContPtr

/-- Convert a boolean wire `b ∈ {0, 1}` into a Lurk boolean pointer (`1 ↦ 't`, `0 ↦ nil`)
with zero constraints (since `nilPtr = ⟨0, 0⟩`). -/
def boolPtrLin (b : Lin VestaFp) : Ptr (Lin VestaFp) :=
  ⟨.scale Tag.sym b, .scale tSymHash b⟩

/-- Candidate output of a CEK rule block before top-level error routing. -/
structure StepOut (α : Type) where
  ctrl  : Ptr α
  env   : Ptr α
  cont  : Ptr α
  isErr : α

/-- Canonical error `StepOut` (`isErr = 1`). -/
def errorStepOut : StepOut (Lin VestaFp) :=
  ⟨nilPtrLin, envEmptyPtrLin, errorContPtrLin, 1⟩

section Gadgets

variable {H : Type}

/-- Conditionally select between two `Ptr (Lin VestaFp)` values (`cond = 1 ↦ a`, `cond = 0 ↦ b`). -/
def selectPtr (cond : Lin VestaFp) (a b : Ptr (Lin VestaFp)) :
    Circuit VestaFp H (Ptr (Lin VestaFp)) := scope "selectPtr" do
  let tag ← select cond a.tag b.tag
  let hash ← select cond a.hash b.hash
  pure ⟨tag, hash⟩

/-- One-hot selector over tagged pointers (`caseSelectOneHot` on `tag` and `hash`). -/
def caseSelectOneHotPtr (cases : List (Lin VestaFp × Ptr (Lin VestaFp))) :
    Circuit VestaFp H (Ptr (Lin VestaFp)) := scope "caseSelectOneHotPtr" do
  let tag ← caseSelectOneHot (cases.map fun (c, p) => (c, p.tag))
  let hash ← caseSelectOneHot (cases.map fun (c, p) => (c, p.hash))
  pure ⟨tag, hash⟩

/-- Weighted selector over tagged pointers (`caseSelect` on `tag` and `hash`). -/
def caseSelectPtr (cases : List (Lin VestaFp × Ptr (Lin VestaFp))) :
    Circuit VestaFp H (Ptr (Lin VestaFp)) := scope "caseSelectPtr" do
  let tag ← caseSelect (cases.map fun (c, p) => (c, p.tag))
  let hash ← caseSelect (cases.map fun (c, p) => (c, p.hash))
  pure ⟨tag, hash⟩

/-- One-hot selector over `StepOut` records. -/
def caseSelectOneHotStepOut (cases : List (Lin VestaFp × StepOut (Lin VestaFp))) :
    Circuit VestaFp H (StepOut (Lin VestaFp)) := scope "caseSelectOneHotStepOut" do
  let ctrl ← caseSelectOneHotPtr (cases.map fun (c, o) => (c, o.ctrl))
  let env ← caseSelectOneHotPtr (cases.map fun (c, o) => (c, o.env))
  let cont ← caseSelectOneHotPtr (cases.map fun (c, o) => (c, o.cont))
  let isErr ← caseSelectOneHot (cases.map fun (c, o) => (c, o.isErr))
  pure ⟨ctrl, env, cont, isErr⟩

/-! ## Unary Built-in Operators (`stepOp1`) -/

/-- Evaluate all 9 unary built-in operators (`Op1` codes `0..8`) in-circuit.
Returns `(resVal, isErr)` where `isErr ∈ {0, 1}` is `1` on invalid op tag/code or type error. -/
def stepOp1 (proj : H → Store) (active : Lin VestaFp) (opPtr v : Ptr (Lin VestaFp)) :
    Circuit VestaFp H (Ptr (Lin VestaFp) × Lin VestaFp) := scope "stepOp1" do
  let params := Lang.poseidonT5Params
  let isOpTag ← isEqual opPtr.tag (.const Tag.op)
  let opValid ← boolAnd active isOpTag
  -- Op1 code selectors (0..8, mutually exclusive)
  let opCar    ← isEqual opPtr.hash (.const (VestaFp.ofNat 0))
  let opCdr    ← isEqual opPtr.hash (.const (VestaFp.ofNat 1))
  let opAtom   ← isEqual opPtr.hash (.const (VestaFp.ofNat 2))
  let opCommit ← isEqual opPtr.hash (.const (VestaFp.ofNat 3))
  let opOpen   ← isEqual opPtr.hash (.const (VestaFp.ofNat 4))
  let opSecret ← isEqual opPtr.hash (.const (VestaFp.ofNat 5))
  let opNum    ← isEqual opPtr.hash (.const (VestaFp.ofNat 6))
  let opU64    ← isEqual opPtr.hash (.const (VestaFp.ofNat 7))
  let opComm   ← isEqual opPtr.hash (.const (VestaFp.ofNat 8))
  -- Value tag selectors (mutually exclusive)
  let vIsNil  ← isEqual v.tag (.const Tag.nil)
  let vIsCons ← isEqual v.tag (.const Tag.cons)
  let vIsNum  ← isEqual v.tag (.const Tag.num)
  let vIsU64  ← isEqual v.tag (.const Tag.u64)
  let vIsComm ← isEqual v.tag (.const Tag.comm)
  let vIsNilOrCons  := vIsNil + vIsCons
  let vIsCommOrNum  := vIsComm + vIsNum
  let vIsNumOrU64   := vIsNum + vIsU64
  let vIsNumU64Comm := vIsNum + vIsU64 + vIsComm
  -- 0, 1: car / cdr (shared conditional cons unpack)
  let carOrCdrCons ← boolAnd (opCar + opCdr) vIsCons
  let activeConsUnpack ← boolAnd opValid carOrCdrCons
  let (carPtr, cdrPtr) ← condUnconsPair proj params activeConsUnpack Tag.cons v
  let carRes ← selectPtr vIsCons carPtr nilPtrLin
  let cdrRes ← selectPtr vIsCons cdrPtr nilPtrLin
  -- 2: atom
  let atomRes : Ptr (Lin VestaFp) := boolPtrLin (1 - vIsCons)
  -- 3: commit (secret = 0)
  let commitH ← poseidonCommHashCompact params 0 v
  let commitRes : Ptr (Lin VestaFp) := ⟨.const Tag.comm, commitH⟩
  -- 4, 5: open / secret (shared conditional commitment opening)
  let openOrSecretValid ← boolAnd (opOpen + opSecret) vIsCommOrNum
  let activeOpenComm ← boolAnd opValid openOrSecretValid
  let (commSec, commPayload) ← condOpenComm proj params activeOpenComm v.hash
  let openRes : Ptr (Lin VestaFp) := commPayload
  let secretRes : Ptr (Lin VestaFp) := ⟨.const Tag.num, commSec⟩
  -- 6: num cast
  let numRes : Ptr (Lin VestaFp) := ⟨.const Tag.num, v.hash⟩
  -- 7: u64 cast / truncation
  let u64Num ← boolAnd opU64 vIsNum
  let activeTrunc ← boolAnd opValid u64Num
  let truncHash ← u64Truncate activeTrunc v.hash
  let u64Hash ← select vIsNum truncHash v.hash
  let u64Res : Ptr (Lin VestaFp) := ⟨.const Tag.u64, u64Hash⟩
  -- 8: comm cast
  let commRes : Ptr (Lin VestaFp) := ⟨.const Tag.comm, v.hash⟩
  -- Combine validity and result across all 9 ops
  let okPerOp ← caseSelect [
    (opCar, vIsNilOrCons),
    (opCdr, vIsNilOrCons),
    (opAtom, 1),
    (opCommit, 1),
    (opOpen, vIsCommOrNum),
    (opSecret, vIsCommOrNum),
    (opNum, vIsNumU64Comm),
    (opU64, vIsNumOrU64),
    (opComm, vIsCommOrNum)
  ]
  let isOk ← boolAnd isOpTag okPerOp
  let resVal ← caseSelectPtr [
    (opCar, carRes),
    (opCdr, cdrRes),
    (opAtom, atomRes),
    (opCommit, commitRes),
    (opOpen, openRes),
    (opSecret, secretRes),
    (opNum, numRes),
    (opU64, u64Res),
    (opComm, commRes)
  ]
  pure (resVal, 1 - isOk)

/-! ## Binary Built-in Operators (`stepOp2`) -/

/-- Evaluate all 13 binary built-in operators (`Op2` codes `0..12`) in-circuit.
Returns `(resVal, isErr)` where `isErr ∈ {0, 1}` is `1` on invalid op tag/code, type mismatch,
or division/modulo by zero. -/
def stepOp2 (active : Lin VestaFp) (opPtr v1 v2 : Ptr (Lin VestaFp)) :
    Circuit VestaFp H (Ptr (Lin VestaFp) × Lin VestaFp) := scope "stepOp2" do
  let params := Lang.poseidonT5Params
  let isOpTag ← isEqual opPtr.tag (.const Tag.op)
  let opValid ← boolAnd active isOpTag
  -- Op2 code selectors (0..12, mutually exclusive)
  let opCons  ← isEqual opPtr.hash (.const (VestaFp.ofNat 0))
  let opHide  ← isEqual opPtr.hash (.const (VestaFp.ofNat 1))
  let opEq    ← isEqual opPtr.hash (.const (VestaFp.ofNat 2))
  let opNumEq ← isEqual opPtr.hash (.const (VestaFp.ofNat 3))
  let opAdd   ← isEqual opPtr.hash (.const (VestaFp.ofNat 4))
  let opSub   ← isEqual opPtr.hash (.const (VestaFp.ofNat 5))
  let opMul   ← isEqual opPtr.hash (.const (VestaFp.ofNat 6))
  let opDiv   ← isEqual opPtr.hash (.const (VestaFp.ofNat 7))
  let opMod   ← isEqual opPtr.hash (.const (VestaFp.ofNat 8))
  let opLt    ← isEqual opPtr.hash (.const (VestaFp.ofNat 9))
  let opLe    ← isEqual opPtr.hash (.const (VestaFp.ofNat 10))
  let opGt    ← isEqual opPtr.hash (.const (VestaFp.ofNat 11))
  let opGe    ← isEqual opPtr.hash (.const (VestaFp.ofNat 12))
  -- Operand tag and equality checks
  let v1IsNum ← isEqual v1.tag (.const Tag.num)
  let v2IsNum ← isEqual v2.tag (.const Tag.num)
  let v1IsU64 ← isEqual v1.tag (.const Tag.u64)
  let v2IsU64 ← isEqual v2.tag (.const Tag.u64)
  let bothNum ← boolAnd v1IsNum v2IsNum
  let bothU64 ← boolAnd v1IsU64 v2IsU64
  let bothNumOrU64 := bothNum + bothU64
  let tagsEq ← isEqual v1.tag v2.tag
  let hashesEq ← isEqual v1.hash v2.hash
  let ptrsEq ← boolAnd tagsEq hashesEq
  let v2HashIsZero ← isZero v2.hash
  let v2HashNonZero := 1 - v2HashIsZero
  let numOrU64Tag ← select bothNum (.const Tag.num) (.const Tag.u64)
  -- 0: cons
  let consH ← poseidonHashPtrsCompact params v1 v2
  let consRes : Ptr (Lin VestaFp) := ⟨.const Tag.cons, consH⟩
  -- 1: hide
  let hideH ← poseidonCommHashCompact params v1.hash v2
  let hideRes : Ptr (Lin VestaFp) := ⟨.const Tag.comm, hideH⟩
  -- 2: eq
  let eqRes : Ptr (Lin VestaFp) := boolPtrLin ptrsEq
  -- 3: numEq (`=`)
  let numEqRes : Ptr (Lin VestaFp) := boolPtrLin hashesEq
  -- 4: add
  let u64AddSel ← boolAnd opAdd bothU64
  let activeU64Add ← boolAnd opValid u64AddSel
  let u64AddVal ← u64Add activeU64Add v1.hash v2.hash
  let addHash ← select bothNum (v1.hash + v2.hash) u64AddVal
  let addRes : Ptr (Lin VestaFp) := ⟨numOrU64Tag, addHash⟩
  -- 5, 9..12: sub and U64 comparisons (shared single 65-bit `u64SubLt`)
  let isSubCmp ← materialize (opSub + opLt + opLe + opGt + opGe) "isSubCmp"
  let subCmpU64 ← boolAnd isSubCmp bothU64
  let activeU64SubCmp ← boolAnd opValid subCmpU64
  let swapAB := opLe + opGt
  let (subA, subB) ← condSwap swapAB v1.hash v2.hash
  let (u64SubVal, noBorrow) ← u64SubLt activeU64SubCmp subA subB
  let subHash ← select bothNum (v1.hash - v2.hash) u64SubVal
  let subRes : Ptr (Lin VestaFp) := ⟨numOrU64Tag, subHash⟩
  let ltRes : Ptr (Lin VestaFp) := boolPtrLin (1 - noBorrow)
  let leRes : Ptr (Lin VestaFp) := boolPtrLin noBorrow
  let gtRes : Ptr (Lin VestaFp) := boolPtrLin (1 - noBorrow)
  let geRes : Ptr (Lin VestaFp) := boolPtrLin noBorrow
  -- 6: mul
  let numMulVal ← mul v1.hash v2.hash
  let u64MulSel ← boolAnd opMul bothU64
  let activeU64Mul ← boolAnd opValid u64MulSel
  let u64MulVal ← u64Mul activeU64Mul v1.hash v2.hash
  let mulHash ← select bothNum numMulVal u64MulVal
  let mulRes : Ptr (Lin VestaFp) := ⟨numOrU64Tag, mulHash⟩
  -- 7, 8: div / mod (safe zero-gated field div and U64 divRem)
  let bothNumNonZero ← boolAnd bothNum v2HashNonZero
  let bothU64NonZero ← boolAnd bothU64 v2HashNonZero
  let numDivSel ← boolAnd opDiv bothNumNonZero
  let activeNumDiv ← boolAnd opValid numDivSel
  let numDivA ← mul activeNumDiv v1.hash
  let numDivB ← select activeNumDiv v2.hash 1
  let numDivQ ← divUnchecked numDivA numDivB
  let u64DivModSel ← boolAnd (opDiv + opMod) bothU64NonZero
  let activeU64DivMod ← boolAnd opValid u64DivModSel
  let (u64Q, u64R) ← u64DivRem activeU64DivMod v1.hash v2.hash
  let divOk := bothNumNonZero + bothU64NonZero
  let divHash ← select bothNum numDivQ u64Q
  let divRes : Ptr (Lin VestaFp) := ⟨numOrU64Tag, divHash⟩
  let modRes : Ptr (Lin VestaFp) := ⟨.const Tag.u64, u64R⟩
  -- Combine validity and result across all 13 ops
  let okPerOp ← caseSelect [
    (opCons, 1),
    (opHide, v1IsNum),
    (opEq, 1),
    (opNumEq, bothNumOrU64),
    (opAdd, bothNumOrU64),
    (opSub, bothNumOrU64),
    (opMul, bothNumOrU64),
    (opDiv, divOk),
    (opMod, bothU64NonZero),
    (opLt, bothU64),
    (opLe, bothU64),
    (opGt, bothU64),
    (opGe, bothU64)
  ]
  let isOk ← boolAnd isOpTag okPerOp
  let resVal ← caseSelectPtr [
    (opCons, consRes),
    (opHide, hideRes),
    (opEq, eqRes),
    (opNumEq, numEqRes),
    (opAdd, addRes),
    (opSub, subRes),
    (opMul, mulRes),
    (opDiv, divRes),
    (opMod, modRes),
    (opLt, ltRes),
    (opLe, leRes),
    (opGt, gtRes),
    (opGe, geRes)
  ]
  pure (resVal, 1 - isOk)

/-! ## Value Continuation Dispatch (`stepValCont`) -/

/-- Dispatch all non-stutter continuations when `ctrl` holds a runtime value `v` (`tags 0..7`). -/
def stepValCont (proj : H → Store) (active : Lin VestaFp)
    (v env cont : Ptr (Lin VestaFp)) :
    Circuit VestaFp H (StepOut (Lin VestaFp)) := scope "stepValCont" do
  let params := Lang.poseidonT5Params
  let isOutermost  ← isEqual cont.tag (.const Tag.outermost)
  let isArgCont    ← isEqual cont.tag (.const Tag.argCont)
  let isFuncCont   ← isEqual cont.tag (.const Tag.funcCont)
  let isLetCont    ← isEqual cont.tag (.const Tag.letCont)
  let isIfCont     ← isEqual cont.tag (.const Tag.ifCont)
  let isUnopCont   ← isEqual cont.tag (.const Tag.unopCont)
  let isBinop1Cont ← isEqual cont.tag (.const Tag.binop1Cont)
  let isBinop2Cont ← isEqual cont.tag (.const Tag.binop2Cont)
  let knownCont ← materialize
    (isOutermost + isArgCont + isFuncCont + isLetCont +
     isIfCont + isUnopCont + isBinop1Cont + isBinop2Cont) "knownValCont"
  let isOtherCont := 1 - knownCont
  -- outermost -> terminal (erases env)
  let outermostOut : StepOut (Lin VestaFp) := ⟨v, envEmptyPtrLin, terminalPtrLin, 0⟩
  -- argCont
  let activeArg ← boolAnd active isArgCont
  let (pArgEnv, argK) ← condUnconsPair proj params activeArg Tag.argCont cont
  let (argE, argSavedEnv) ← condUnconsPair proj params activeArg Tag.pair pArgEnv
  let funcKH ← poseidonHashPtrsCompact params v argK
  let argOut : StepOut (Lin VestaFp) := ⟨argE, argSavedEnv, ⟨.const Tag.funcCont, funcKH⟩, 0⟩
  -- funcCont (closure / recClosure / non-fn error)
  let activeFunc ← boolAnd active isFuncCont
  let (fnVal, fnK) ← condUnconsPair proj params activeFunc Tag.funcCont cont
  let fnIsClos ← isEqual fnVal.tag (.const Tag.closure)
  let fnIsRecClos ← isEqual fnVal.tag (.const Tag.recClosure)
  let activeClos ← boolAnd activeFunc fnIsClos
  let activeRecClos ← boolAnd activeFunc fnIsRecClos
  let (cBody, cEnv) ← condUnconsPair proj params activeClos Tag.closure fnVal
  let cNewEnvH ← poseidonHashPtrsCompact params v cEnv
  let cNewEnv : Ptr (Lin VestaFp) := ⟨.const Tag.envCons, cNewEnvH⟩
  let (rBody, rEnv) ← condUnconsPair proj params activeRecClos Tag.recClosure fnVal
  let rEnv1H ← poseidonHashPtrsCompact params fnVal rEnv
  let rEnv1 : Ptr (Lin VestaFp) := ⟨.const Tag.envCons, rEnv1H⟩
  let rEnv2H ← poseidonHashPtrsCompact params v rEnv1
  let rEnv2 : Ptr (Lin VestaFp) := ⟨.const Tag.envCons, rEnv2H⟩
  let fnBody ← selectPtr fnIsClos cBody rBody
  let fnNewEnv ← selectPtr fnIsClos cNewEnv rEnv2
  let funcOut : StepOut (Lin VestaFp) := ⟨fnBody, fnNewEnv, fnK, 1 - (fnIsClos + fnIsRecClos)⟩
  -- letCont
  let activeLet ← boolAnd active isLetCont
  let (pBodyEnv, letK) ← condUnconsPair proj params activeLet Tag.letCont cont
  let (letBody, letSavedEnv) ← condUnconsPair proj params activeLet Tag.pair pBodyEnv
  let letNewEnvH ← poseidonHashPtrsCompact params v letSavedEnv
  let letOut : StepOut (Lin VestaFp) := ⟨letBody, ⟨.const Tag.envCons, letNewEnvH⟩, letK, 0⟩
  -- ifCont
  let activeIf ← boolAnd active isIfCont
  let (pBEnv, ifK) ← condUnconsPair proj params activeIf Tag.ifCont cont
  let (pBranches, ifSavedEnv) ← condUnconsPair proj params activeIf Tag.pair pBEnv
  let (thenE, elseE) ← condUnconsPair proj params activeIf Tag.pair pBranches
  let vIsNil ← isEqual v.tag (.const Tag.nil)
  let branch ← selectPtr vIsNil elseE thenE
  let ifOut : StepOut (Lin VestaFp) := ⟨branch, ifSavedEnv, ifK, 0⟩
  -- unopCont
  let activeUnop ← boolAnd active isUnopCont
  let (op1Ptr, unopK) ← condUnconsPair proj params activeUnop Tag.unopCont cont
  let (op1Val, op1Err) ← stepOp1 proj activeUnop op1Ptr v
  let unopOut : StepOut (Lin VestaFp) := ⟨op1Val, env, unopK, op1Err⟩
  -- binop1Cont
  let activeB1 ← boolAnd active isBinop1Cont
  let (pOpA2, pEnvK) ← condUnconsPair proj params activeB1 Tag.binop1Cont cont
  let (b1OpPtr, b1Arg2) ← condUnconsPair proj params activeB1 Tag.pair pOpA2
  let (b1SavedEnv, b1K) ← condUnconsPair proj params activeB1 Tag.pair pEnvK
  let pOpV1H ← poseidonHashPtrsCompact params b1OpPtr v
  let pOpV1 : Ptr (Lin VestaFp) := ⟨.const Tag.pair, pOpV1H⟩
  let b2KH ← poseidonHashPtrsCompact params pOpV1 b1K
  let b1Out : StepOut (Lin VestaFp) := ⟨b1Arg2, b1SavedEnv, ⟨.const Tag.binop2Cont, b2KH⟩, 0⟩
  -- binop2Cont
  let activeB2 ← boolAnd active isBinop2Cont
  let (pOpV1', b2K) ← condUnconsPair proj params activeB2 Tag.binop2Cont cont
  let (b2OpPtr, b2V1) ← condUnconsPair proj params activeB2 Tag.pair pOpV1'
  let (op2Val, op2Err) ← stepOp2 activeB2 b2OpPtr b2V1 v
  let b2Out : StepOut (Lin VestaFp) := ⟨op2Val, env, b2K, op2Err⟩
  caseSelectOneHotStepOut [
    (isOutermost, outermostOut),
    (isArgCont, argOut),
    (isFuncCont, funcOut),
    (isLetCont, letOut),
    (isIfCont, ifOut),
    (isUnopCont, unopOut),
    (isBinop1Cont, b1Out),
    (isBinop2Cont, b2Out),
    (isOtherCont, errorStepOut)
  ]

/-! ## Variable Lookup Start & Hop (`stepVarLookup`) -/

/-- Handle both `Tag.var` (lookup start) and `Tag.lookupCtrl` (lookup hop), sharing a single
conditional `env` unpack. Returns `(varOut, lookupOut)`. -/
def stepVarLookup (proj : H → Store) (activeVar activeLookup : Lin VestaFp)
    (ctrl env cont : Ptr (Lin VestaFp)) :
    Circuit VestaFp H (StepOut (Lin VestaFp) × StepOut (Lin VestaFp)) := scope "stepVarLookup" do
  let params := Lang.poseidonT5Params
  let envIsCons ← isEqual env.tag (.const Tag.envCons)
  let contIsLookup ← isEqual cont.tag (.const Tag.lookupCont)
  let idxIsZero ← isZero ctrl.hash
  let lookupOk ← boolAnd contIsLookup envIsCons
  let activeVarEnv ← boolAnd activeVar envIsCons
  let activeLookupEnv ← boolAnd activeLookup lookupOk
  let activeEnvUnpack := activeVarEnv + activeLookupEnv
  let (headVal, restEnv) ← condUnconsPair proj params activeEnvUnpack Tag.envCons env
  let decIdxCtrl : Ptr (Lin VestaFp) := ⟨.const Tag.lookupCtrl, ctrl.hash - 1⟩
  -- Tag.var output
  let lkContH ← poseidonHashPtrsCompact params env cont
  let lkContNew : Ptr (Lin VestaFp) := ⟨.const Tag.lookupCont, lkContH⟩
  let varCtrl ← selectPtr idxIsZero headVal decIdxCtrl
  let varEnv ← selectPtr idxIsZero env restEnv
  let varCont ← selectPtr idxIsZero cont lkContNew
  let varOut : StepOut (Lin VestaFp) := ⟨varCtrl, varEnv, varCont, 1 - envIsCons⟩
  -- Tag.lookupCtrl output
  let activeLookupContUnpack ← boolAnd activeLookupEnv idxIsZero
  let (savedEnv, origCont) ← condUnconsPair proj params activeLookupContUnpack Tag.lookupCont cont
  let lkCtrl ← selectPtr idxIsZero headVal decIdxCtrl
  let lkEnv ← selectPtr idxIsZero savedEnv restEnv
  let lkCont ← selectPtr idxIsZero origCont cont
  let lookupOut : StepOut (Lin VestaFp) := ⟨lkCtrl, lkEnv, lkCont, 1 - lookupOk⟩
  pure (varOut, lookupOut)

/-! ## Compound Expression Rules (`stepCompoundExpr`) -/

/-- Outputs of all 7 compound expression rules (`lam`, `letrec`, `app`, `let_`, `ifExpr`,
`unopExpr`, `binopExpr`). -/
structure CompoundOuts (α : Type) where
  lam       : StepOut α
  letrec    : StepOut α
  app       : StepOut α
  let_      : StepOut α
  ifExpr    : StepOut α
  unopExpr  : StepOut α
  binopExpr : StepOut α

/-- Handle all 7 compound expression transitions (`Tag.lam` .. `Tag.binopExpr`). -/
def stepCompoundExpr (proj : H → Store)
    (activeLam activeLetrec activeApp activeLet activeIf activeUnop activeBinop : Lin VestaFp)
    (ctrl env cont : Ptr (Lin VestaFp)) :
    Circuit VestaFp H (CompoundOuts (Lin VestaFp)) := scope "stepCompoundExpr" do
  let params := Lang.poseidonT5Params
  -- lam
  let (lamBody, _) ← condUnconsPair proj params activeLam Tag.lam ctrl
  let closH ← poseidonHashPtrsCompact params lamBody env
  let lamOut : StepOut (Lin VestaFp) := ⟨⟨.const Tag.closure, closH⟩, env, cont, 0⟩
  -- letrec
  let (lrFnBody, lrBody) ← condUnconsPair proj params activeLetrec Tag.letrec ctrl
  let rvH ← poseidonHashPtrsCompact params lrFnBody env
  let rv : Ptr (Lin VestaFp) := ⟨.const Tag.recClosure, rvH⟩
  let lrEnvH ← poseidonHashPtrsCompact params rv env
  let letrecOut : StepOut (Lin VestaFp) := ⟨lrBody, ⟨.const Tag.envCons, lrEnvH⟩, cont, 0⟩
  -- app
  let (appFn, appArg) ← condUnconsPair proj params activeApp Tag.app ctrl
  let pArgEnvH ← poseidonHashPtrsCompact params appArg env
  let pArgEnv : Ptr (Lin VestaFp) := ⟨.const Tag.pair, pArgEnvH⟩
  let argKH ← poseidonHashPtrsCompact params pArgEnv cont
  let appOut : StepOut (Lin VestaFp) := ⟨appFn, env, ⟨.const Tag.argCont, argKH⟩, 0⟩
  -- let_
  let (letRhs, letBody) ← condUnconsPair proj params activeLet Tag.let_ ctrl
  let pBodyEnvH ← poseidonHashPtrsCompact params letBody env
  let pBodyEnv : Ptr (Lin VestaFp) := ⟨.const Tag.pair, pBodyEnvH⟩
  let letKH ← poseidonHashPtrsCompact params pBodyEnv cont
  let letOut : StepOut (Lin VestaFp) := ⟨letRhs, env, ⟨.const Tag.letCont, letKH⟩, 0⟩
  -- ifExpr
  let (ifCond, ifBranches) ← condUnconsPair proj params activeIf Tag.ifExpr ctrl
  let pBEnvH ← poseidonHashPtrsCompact params ifBranches env
  let pBEnv : Ptr (Lin VestaFp) := ⟨.const Tag.pair, pBEnvH⟩
  let ifKH ← poseidonHashPtrsCompact params pBEnv cont
  let ifOut : StepOut (Lin VestaFp) := ⟨ifCond, env, ⟨.const Tag.ifCont, ifKH⟩, 0⟩
  -- unopExpr
  let (uOpPtr, uArgE) ← condUnconsPair proj params activeUnop Tag.unopExpr ctrl
  let unopKH ← poseidonHashPtrsCompact params uOpPtr cont
  let unopOut : StepOut (Lin VestaFp) := ⟨uArgE, env, ⟨.const Tag.unopCont, unopKH⟩, 0⟩
  -- binopExpr
  let (bOpPtr, bArgs) ← condUnconsPair proj params activeBinop Tag.binopExpr ctrl
  let (bArg1, bArg2) ← condUnconsPair proj params activeBinop Tag.pair bArgs
  let pOpA2H ← poseidonHashPtrsCompact params bOpPtr bArg2
  let pOpA2 : Ptr (Lin VestaFp) := ⟨.const Tag.pair, pOpA2H⟩
  let pEnvKH ← poseidonHashPtrsCompact params env cont
  let pEnvK : Ptr (Lin VestaFp) := ⟨.const Tag.pair, pEnvKH⟩
  let b1KH ← poseidonHashPtrsCompact params pOpA2 pEnvK
  let binopOut : StepOut (Lin VestaFp) := ⟨bArg1, env, ⟨.const Tag.binop1Cont, b1KH⟩, 0⟩
  pure {
    lam := lamOut
    letrec := letrecOut
    app := appOut
    let_ := letOut
    ifExpr := ifOut
    unopExpr := unopOut
    binopExpr := binopOut
  }

/-! ## Top-Level CEK Step Circuit Body (`lurkStepBody`) -/

/-- Top-level 6-wire Lurk CEK step circuit body.
Computes one-hot rule selectors verified via `assertOneHotStrict`, evaluates all rule blocks
safely on inactive branches, selects the active output via `caseSelectOneHotStepOut`, and routes
dynamic errors (`isErr = 1`) to `PtrState.errorState`. -/
def lurkStepBody (proj : H → Store) (zIn : Vector (Lin VestaFp) 6) :
    Circuit VestaFp H (Vector (Lin VestaFp) 6) := scope "lurkStep" do
  let ctrl : Ptr (Lin VestaFp) := ⟨zIn[0], zIn[1]⟩
  let env  : Ptr (Lin VestaFp) := ⟨zIn[2], zIn[3]⟩
  let cont : Ptr (Lin VestaFp) := ⟨zIn[4], zIn[5]⟩
  -- Stutter detection (`terminal` or `error`)
  let isTerminal ← isEqual cont.tag (.const Tag.terminal)
  let isError ← isEqual cont.tag (.const Tag.error)
  let isStutter := isTerminal + isError
  let isRunning := 1 - isStutter
  -- Control tag classification
  let cNil     ← isEqual ctrl.tag (.const Tag.nil)
  let cCons    ← isEqual ctrl.tag (.const Tag.cons)
  let cSym     ← isEqual ctrl.tag (.const Tag.sym)
  let cNum     ← isEqual ctrl.tag (.const Tag.num)
  let cU64     ← isEqual ctrl.tag (.const Tag.u64)
  let cComm    ← isEqual ctrl.tag (.const Tag.comm)
  let cClos    ← isEqual ctrl.tag (.const Tag.closure)
  let cRecClos ← isEqual ctrl.tag (.const Tag.recClosure)
  let ctrlIsVal ← materialize
    (cNil + cCons + cSym + cNum + cU64 + cComm + cClos + cRecClos) "ctrlIsVal"
  let ctrlIsVar    ← isEqual ctrl.tag (.const Tag.var)
  let ctrlIsLookup ← isEqual ctrl.tag (.const Tag.lookupCtrl)
  let ctrlIsLam    ← isEqual ctrl.tag (.const Tag.lam)
  let ctrlIsLetrec ← isEqual ctrl.tag (.const Tag.letrec)
  let ctrlIsApp    ← isEqual ctrl.tag (.const Tag.app)
  let ctrlIsLet    ← isEqual ctrl.tag (.const Tag.let_)
  let ctrlIsIf     ← isEqual ctrl.tag (.const Tag.ifExpr)
  let ctrlIsUnop   ← isEqual ctrl.tag (.const Tag.unopExpr)
  let ctrlIsBinop  ← isEqual ctrl.tag (.const Tag.binopExpr)
  let knownCtrl ← materialize
    (ctrlIsVal + ctrlIsVar + ctrlIsLookup + ctrlIsLam + ctrlIsLetrec +
     ctrlIsApp + ctrlIsLet + ctrlIsIf + ctrlIsUnop + ctrlIsBinop) "knownCtrl"
  let ctrlIsUnknown := 1 - knownCtrl
  -- Mutually exclusive active rule selectors
  let selVal     ← boolAnd isRunning ctrlIsVal
  let selVar     ← boolAnd isRunning ctrlIsVar
  let selLookup  ← boolAnd isRunning ctrlIsLookup
  let selLam     ← boolAnd isRunning ctrlIsLam
  let selLetrec  ← boolAnd isRunning ctrlIsLetrec
  let selApp     ← boolAnd isRunning ctrlIsApp
  let selLet     ← boolAnd isRunning ctrlIsLet
  let selIf      ← boolAnd isRunning ctrlIsIf
  let selUnop    ← boolAnd isRunning ctrlIsUnop
  let selBinop   ← boolAnd isRunning ctrlIsBinop
  let selUnknown ← boolAnd isRunning ctrlIsUnknown
  assertOneHotStrict [
    isStutter, selVal, selVar, selLookup, selLam, selLetrec,
    selApp, selLet, selIf, selUnop, selBinop, selUnknown
  ]
  -- Evaluate sub-gadgets
  let stutterOut : StepOut (Lin VestaFp) := ⟨ctrl, env, cont, 0⟩
  let valOut ← stepValCont proj selVal ctrl env cont
  let (varOut, lookupOut) ← stepVarLookup proj selVar selLookup ctrl env cont
  let comp ← stepCompoundExpr proj selLam selLetrec selApp selLet selIf selUnop selBinop
    ctrl env cont
  -- Select winning output and route dynamic errors to `PtrState.errorState`
  let chosen ← caseSelectOneHotStepOut [
    (isStutter, stutterOut),
    (selVal, valOut),
    (selVar, varOut),
    (selLookup, lookupOut),
    (selLam, comp.lam),
    (selLetrec, comp.letrec),
    (selApp, comp.app),
    (selLet, comp.let_),
    (selIf, comp.ifExpr),
    (selUnop, comp.unopExpr),
    (selBinop, comp.binopExpr),
    (selUnknown, errorStepOut)
  ]
  let outCtrl ← selectPtr chosen.isErr nilPtrLin chosen.ctrl
  let outEnv ← selectPtr chosen.isErr envEmptyPtrLin chosen.env
  let outCont ← selectPtr chosen.isErr errorContPtrLin chosen.cont
  pure #v[outCtrl.tag, outCtrl.hash, outEnv.tag, outEnv.hash, outCont.tag, outCont.hash]

end Gadgets

/-! ## Nova `StepCircuitWithAdvice` & End-to-End IVC Helpers -/

/-- Lurk CEK step circuit packaged as a `Nova.StepCircuitWithAdvice 6 Store`. -/
def lurkStepCircuit : Nova.StepCircuitWithAdvice 6 Store where
  synthesize proj zIn := lurkStepBody proj zIn

/-- End-to-end Nova IVC proof bundle for a Lurk execution trace. -/
structure LurkProof where
  snark    : Nova.RecursiveSNARK 6
  z0       : Vector VestaFp 6
  zOut     : Vector VestaFp 6
  numSteps : Nat
  store    : Store

/-- Compile `lurkStepCircuit` and generate Pallas/Vesta Nova `PublicParams`. -/
def setup : Except String (Nova.PublicParams 6 Store) :=
  Nova.PublicParams.setupWithAdvice lurkStepCircuit

/-- Execute `expr` via `ptrRun` to collect the full content-addressed `Store` and step count `N ≥ 1`,
then prove all `N` steps using `Nova.RecursiveSNARK.proveStep`. -/
def prove (pp : Nova.PublicParams 6 Store) (expr : Lang.Expr) (fuel : Nat)
    (initComms : Lang.CommMap := {}) (blinding : Nova.BlindingSchedule := {}) :
    Except String LurkProof := do
  if fuel == 0 then
    throw "Lurk.VM.prove: fuel must be > 0"
  let baseStore := Store.empty.internCommMap initComms
  let (z0, store0) := baseStore.internState (Lang.State.init expr)
  let p0 := PtrState.ofVec z0
  let (pEnd, fullStore, numSteps) ← ptrRun fuel store0 p0
  if numSteps == 0 then
    throw "Lurk.VM.prove: execution took 0 steps"
  let mut snark ← Nova.RecursiveSNARK.init pp z0 fullStore blinding
  for _ in [1:numSteps] do
    snark ← Nova.RecursiveSNARK.step pp snark fullStore blinding
  let zOut := pEnd.toVec
  if snark.zi != zOut then
    throw "Lurk.VM.prove: final Nova IVC state does not match pointer VM output"
  pure { snark, z0, zOut, numSteps, store := fullStore }

/-- Verify a Nova `RecursiveSNARK` against `(pp, numSteps, z0, zOut)`. -/
def verify (pp : Nova.PublicParams 6 Store) (snark : Nova.RecursiveSNARK 6)
    (numSteps : Nat) (z0 zOut : Vector VestaFp 6) : Bool :=
  match snark.verify pp numSteps z0 with
  | .ok zi => zi == zOut
  | .error _ => false

/-- Convenience verifier for a `LurkProof` bundle. -/
def LurkProof.verify (pp : Nova.PublicParams 6 Store) (proof : LurkProof) : Bool :=
  Lurk.VM.verify pp proof.snark proof.numSteps proof.z0 proof.zOut

end Lurk.VM
