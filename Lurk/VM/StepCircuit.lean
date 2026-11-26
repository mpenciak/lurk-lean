module

public import Lurk.VM.Store
public import Lurk.VM.PointerStep
public import Lurk.VM.CircuitGadgets
public import Lurk.Gadgets.Mux
public import Lurk.Nova.IVC
public import Lurk.Nova.CompressedSNARK

/-!
# Lurk CEK Step Circuit and Nova IVC Integration (`Lurk.VM.StepCircuit`)

Implements the 6-wire R1CS step circuit `lurkStepCircuit : Nova.StepCircuitWithAdvice 6 Store`
and end-to-end Pallas/Vesta Nova `RecursiveSNARK` and `CompressedSNARK` wrappers (`setup`, `prove`,
`verify`, `compressProof`, `proveCompressed*`, `verifyCompressedClaim*`) following
`docs/lurk-design.md` Sections 7.1–7.3 and `docs/compressed-snark-design.md` §9.2 (decisions D58,
D59, D68, D83).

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
Returns `((resVal, isErr), secU64Hash)` where `isErr ∈ {0, 1}` is `1` on invalid op tag/code or
type error, advice-derived `car`/`cdr`/`open`/`secret` pointers are checked for valid value tags
(`0..7`) and canonical `nil` (`hash = 0`), and `secU64Hash` carries `commPayload.hash` when
`secret` opens a `Tag.u64` payload (and `0` otherwise) to be pooled into the single `toBits 64`
range check in `lurkStepBody` (`AUD-26`). -/
def stepOp1 (proj : H → Store) (active : Lin VestaFp) (opPtr v : Ptr (Lin VestaFp)) :
    Circuit VestaFp H ((Ptr (Lin VestaFp) × Lin VestaFp) × Lin VestaFp) := scope "stepOp1" do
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
  -- 0, 1, 3, 4, 5: shared 1-permutation Poseidon pool for car/cdr, commit, and open/secret
  let carOrCdrCons ← boolAnd (opCar + opCdr) vIsCons
  let activeConsUnpack ← boolAnd opValid carOrCdrCons
  let openOrSecretValid ← boolAnd (opOpen + opSecret) vIsCommOrNum
  let activeOpenComm ← boolAnd opValid openOrSecretValid
  let (carPtr, cdrPtr, commitH, commSec, commPayload) ←
    condOp1Poseidon proj params (opCar + opCdr) opCommit activeConsUnpack activeOpenComm v
  let carRes ← selectPtr vIsCons carPtr nilPtrLin
  let cdrRes ← selectPtr vIsCons cdrPtr nilPtrLin
  -- 2: atom
  let atomRes : Ptr (Lin VestaFp) := boolPtrLin (1 - vIsCons)
  -- 3: commit (secret = 0)
  let commitRes : Ptr (Lin VestaFp) := ⟨.const Tag.comm, commitH⟩
  -- 4, 5: open / secret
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
  -- AUD-26: enforce value tag (0..7) and canonical nil on advice-derived car/cdr/open/secret
  -- pointers, and export gated u64 hash for `secret` payload to pool with `outCtrl` in `lurkStepBody`.
  let activeOp1Advice := activeConsUnpack + activeOpenComm
  let op1AdvicePtr ← selectPtr opSecret commPayload resVal
  condAssertValTag activeOp1Advice op1AdvicePtr.tag
  condAssertNilCanon activeOp1Advice op1AdvicePtr
  let activeSecret ← boolAnd activeOpenComm opSecret
  let secU64Hash ← condU64HashGate activeSecret Tag.u64 commPayload
  pure ((resVal, 1 - isOk), secU64Hash)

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
  -- 0, 1: shared 1-permutation Poseidon pool for cons / hide
  let consOrHideH ← condOp2Poseidon params opCons v1 v2
  let consRes : Ptr (Lin VestaFp) := ⟨.const Tag.cons, consOrHideH⟩
  let hideRes : Ptr (Lin VestaFp) := ⟨.const Tag.comm, consOrHideH⟩
  -- 2: eq
  let eqRes : Ptr (Lin VestaFp) := boolPtrLin ptrsEq
  -- 3: numEq (`=`)
  let numEqRes : Ptr (Lin VestaFp) := boolPtrLin hashesEq
  -- 4..12: shared 3×64-bit U64 arithmetic pool (add, sub/lt/le/gt/ge, mul, div/mod)
  let u64AddSel ← boolAnd opAdd bothU64
  let activeU64Add ← boolAnd opValid u64AddSel
  let isSubCmp ← materialize (opSub + opLt + opLe + opGt + opGe) "isSubCmp"
  let subCmpU64 ← boolAnd isSubCmp bothU64
  let activeU64SubCmp ← boolAnd opValid subCmpU64
  let swapAB := opLe + opGt
  let (subA, subB) ← condSwap swapAB v1.hash v2.hash
  let numMulVal ← mul v1.hash v2.hash
  let u64MulSel ← boolAnd opMul bothU64
  let activeU64Mul ← boolAnd opValid u64MulSel
  let bothNumNonZero ← boolAnd bothNum v2HashNonZero
  let bothU64NonZero ← boolAnd bothU64 v2HashNonZero
  let numDivSel ← boolAnd opDiv bothNumNonZero
  let activeNumDiv ← boolAnd opValid numDivSel
  let numDivA ← mul activeNumDiv v1.hash
  let numDivB ← select activeNumDiv v2.hash 1
  let numDivQ ← divUnchecked numDivA numDivB
  let u64DivModSel ← boolAnd (opDiv + opMod) bothU64NonZero
  let activeU64DivMod ← boolAnd opValid u64DivModSel
  let (u64Lo, u64Hi, noBorrow) ← u64ArithPool
    activeU64Add activeU64SubCmp activeU64Mul activeU64DivMod
    v1.hash v2.hash subA subB
  -- 4: add
  let addHash ← select bothNum (v1.hash + v2.hash) u64Lo
  let addRes : Ptr (Lin VestaFp) := ⟨numOrU64Tag, addHash⟩
  -- 5, 9..12: sub and U64 comparisons
  let subHash ← select bothNum (v1.hash - v2.hash) u64Lo
  let subRes : Ptr (Lin VestaFp) := ⟨numOrU64Tag, subHash⟩
  let ltRes : Ptr (Lin VestaFp) := boolPtrLin (1 - noBorrow)
  let leRes : Ptr (Lin VestaFp) := boolPtrLin noBorrow
  let gtRes : Ptr (Lin VestaFp) := boolPtrLin (1 - noBorrow)
  let geRes : Ptr (Lin VestaFp) := boolPtrLin noBorrow
  -- 6: mul
  let mulHash ← select bothNum numMulVal u64Lo
  let mulRes : Ptr (Lin VestaFp) := ⟨numOrU64Tag, mulHash⟩
  -- 7, 8: div / mod
  let divOk := bothNumNonZero + bothU64NonZero
  let divHash ← select bothNum numDivQ u64Lo
  let divRes : Ptr (Lin VestaFp) := ⟨numOrU64Tag, divHash⟩
  let modRes : Ptr (Lin VestaFp) := ⟨.const Tag.u64, u64Hi⟩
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

/-- Dispatch all non-stutter continuations when `ctrl` holds a runtime value `v` (`tags 0..7`),
using a shared 5-permutation Poseidon pool (3 openings + 2 hashes instead of 23 dedicated
permutations outside `stepOp1`/`stepOp2`). Also returns `secU64Hash` from `stepOp1` for the
single pooled `toBits 64` check in `lurkStepBody` (`AUD-26`). -/
def stepValCont (proj : H → Store) (active : Lin VestaFp)
    (v env cont : Ptr (Lin VestaFp)) :
    Circuit VestaFp H (StepOut (Lin VestaFp) × Lin VestaFp) := scope "stepValCont" do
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
  -- Shared opening #1: all 7 non-outermost continuations unpack `cont` into `(k1, k2)`.
  let activeUnconsCont ← boolAnd active (knownCont - isOutermost)
  let (k1, k2) ← condUnconsHash proj params activeUnconsCont cont.hash
  -- Function value tag checks (for `funcCont`)
  let fnIsClos ← isEqual k1.tag (.const Tag.closure)
  let fnIsRecClos ← isEqual k1.tag (.const Tag.recClosure)
  let funcClosOrRec ← boolAnd isFuncCont (fnIsClos + fnIsRecClos)
  -- Shared opening #2: `arg/let/if/binop1/binop2` and `func(closure|recClosure)` all unpack `k1`.
  let pairK1Sel := isArgCont + isLetCont + isIfCont + isBinop1Cont + isBinop2Cont
  let activeU2 ← boolAnd active (pairK1Sel + funcClosOrRec)
  let (u2A, u2B) ← condUnconsHash proj params activeU2 k1.hash
  -- Shared opening #3: `ifCont` unpacks `u2A` (`pBranches`), `binop1Cont` unpacks `k2` (`pEnvK`).
  let activeU3 ← boolAnd active (isIfCont + isBinop1Cont)
  let u3Target ← selectPtr isBinop1Cont k2 u2A
  let (u3A, u3B) ← condUnconsHash proj params activeU3 u3Target.hash
  -- `ifCont` branch selection
  let vIsNil ← isEqual v.tag (.const Tag.nil)
  let branch ← selectPtr vIsNil u3B u3A
  -- `unopCont` and `binop2Cont` built-in operator dispatch
  let activeUnop ← boolAnd active isUnopCont
  let ((op1Val, op1Err), secU64Hash) ← stepOp1 proj activeUnop k1 v
  let activeB2 ← boolAnd active isBinop2Cont
  let (op2Val, op2Err) ← stepOp2 activeB2 u2A u2B v
  -- Shared hash #1:
  --   argCont: (v, k2)
  --   funcCont (closure): (v, u2B)
  --   funcCont (recClosure): (k1, u2B)
  --   letCont: (v, u2B)
  --   binop1Cont: (u2A, v)
  let funcRecClos ← boolAnd isFuncCont fnIsRecClos
  let h1A0 ← selectPtr funcRecClos k1 v
  let h1A ← selectPtr isBinop1Cont u2A h1A0
  let h1B0 ← selectPtr isArgCont k2 u2B
  let h1B ← selectPtr isBinop1Cont v h1B0
  let h1 ← poseidonHashPtrsCompact params h1A h1B
  -- Shared hash #2:
  --   funcCont (recClosure): (v, ⟨envCons, h1⟩)
  --   binop1Cont: (⟨pair, h1⟩, u3B)
  let h2A ← selectPtr isBinop1Cont ⟨.const Tag.pair, h1⟩ v
  let h2B ← selectPtr isBinop1Cont u3B ⟨.const Tag.envCons, h1⟩
  let h2 ← poseidonHashPtrsCompact params h2A h2B
  -- `funcCont` new environment hash (`closure` -> `h1`, `recClosure` -> `h2`)
  let fnNewEnvH ← select fnIsClos h1 h2
  -- Candidate outputs
  let outermostOut : StepOut (Lin VestaFp) := ⟨v, envEmptyPtrLin, terminalPtrLin, 0⟩
  let argOut : StepOut (Lin VestaFp) := ⟨u2A, u2B, ⟨.const Tag.funcCont, h1⟩, 0⟩
  let funcOut : StepOut (Lin VestaFp) :=
    ⟨u2A, ⟨.const Tag.envCons, fnNewEnvH⟩, k2, 1 - (fnIsClos + fnIsRecClos)⟩
  let letOut : StepOut (Lin VestaFp) := ⟨u2A, ⟨.const Tag.envCons, h1⟩, k2, 0⟩
  let ifOut : StepOut (Lin VestaFp) := ⟨branch, u2B, k2, 0⟩
  let unopOut : StepOut (Lin VestaFp) := ⟨op1Val, env, k2, op1Err⟩
  let b1Out : StepOut (Lin VestaFp) := ⟨u2B, u3A, ⟨.const Tag.binop2Cont, h2⟩, 0⟩
  let b2Out : StepOut (Lin VestaFp) := ⟨op2Val, env, k2, op2Err⟩
  let out ← caseSelectOneHotStepOut [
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
  pure (out, secU64Hash)

/-! ## Variable Lookup Start & Hop (`stepVarLookup`) -/

/-- Handle both `Tag.var` (lookup start) and `Tag.lookupCtrl` (lookup hop) with 4-hop environment
traversal: indices `0..3` resolve in a single step without allocating `lookupCont`, and indices
`≥ 4` advance 4 `envCons` cells per step. Uses 4 progressively-gated `condUnconsHash` slots plus
1 shared `condUnconsOrHash` slot for `lookupCont` hashing/opening. -/
def stepVarLookup (proj : H → Store) (activeVar activeLookup : Lin VestaFp)
    (ctrl env cont : Ptr (Lin VestaFp)) :
    Circuit VestaFp H (StepOut (Lin VestaFp) × StepOut (Lin VestaFp)) := scope "stepVarLookup" do
  let params := Lang.poseidonT5Params
  let contIsLookup ← isEqual cont.tag (.const Tag.lookupCont)
  let is0 ← isZero ctrl.hash
  let is1 ← isEqual ctrl.hash (.const (VestaFp.ofNat 1))
  let is2 ← isEqual ctrl.hash (.const (VestaFp.ofNat 2))
  let is3 ← isEqual ctrl.hash (.const (VestaFp.ofNat 3))
  let isLt4 := is0 + is1 + is2 + is3
  let activeLookupContOk ← boolAnd activeLookup contIsLookup
  let activeAny := activeVar + activeLookupContOk
  -- Hop 0
  let c0 ← isEqual env.tag (.const Tag.envCons)
  let act0 ← boolAnd activeAny c0
  let (v0, r0) ← condUnconsHash proj params act0 env.hash
  -- Hop 1
  let c1 ← isEqual r0.tag (.const Tag.envCons)
  let need1 ← boolAnd c0 (1 - is0)
  let ok1 ← boolAnd need1 c1
  let act1 ← boolAnd activeAny ok1
  let (v1, r1) ← condUnconsHash proj params act1 r0.hash
  -- Hop 2
  let c2 ← isEqual r1.tag (.const Tag.envCons)
  let need2 ← boolAnd ok1 (1 - is1)
  let ok2 ← boolAnd need2 c2
  let act2 ← boolAnd activeAny ok2
  let (v2, r2) ← condUnconsHash proj params act2 r1.hash
  -- Hop 3
  let c3 ← isEqual r2.tag (.const Tag.envCons)
  let need3 ← boolAnd ok2 (1 - is2)
  let ok3 ← boolAnd need3 c3
  let act3 ← boolAnd activeAny ok3
  let (v3, r3) ← condUnconsHash proj params act3 r2.hash
  -- Validity (`varOk` is a sum of 4 pairwise-disjoint booleans)
  let ok0 ← boolAnd is0 c0
  let ok1Hit ← boolAnd is1 ok1
  let ok2Hit ← boolAnd is2 ok2
  let varOk := ok0 + ok1Hit + ok2Hit + ok3
  let lookupOk ← boolAnd contIsLookup varOk
  let activeLookupOk ← boolAnd activeLookup lookupOk
  -- Shared 5th Poseidon perm: either open `cont` (`Tag.lookupCtrl` at `idx < 4`) or hash `(env, cont)` (`Tag.var` at `idx ≥ 4`).
  let activeLookupContUnpack ← boolAnd activeLookupOk isLt4
  let (savedEnv, origCont, lkContH) ←
    condUnconsOrHash proj params activeLookupContUnpack cont.hash env cont
  let lkContNew : Ptr (Lin VestaFp) := ⟨.const Tag.lookupCont, lkContH⟩
  let foundVal ← caseSelectPtr [(is0, v0), (is1, v1), (is2, v2), (is3, v3)]
  -- AUD-26: enforce valid value tag (0..7) on advice-derived variable lookup hits.
  let activeVarOk ← boolAnd activeVar varOk
  let activeVarFound ← boolAnd (activeVarOk + activeLookupOk) isLt4
  condAssertValTag activeVarFound foundVal.tag
  let decIdxCtrl : Ptr (Lin VestaFp) := ⟨.const Tag.lookupCtrl, ctrl.hash - .const (VestaFp.ofNat 4)⟩
  -- Tag.var output
  let varCtrl ← selectPtr isLt4 foundVal decIdxCtrl
  let varEnv ← selectPtr isLt4 env r3
  let varCont ← selectPtr isLt4 cont lkContNew
  let varOut : StepOut (Lin VestaFp) := ⟨varCtrl, varEnv, varCont, 1 - varOk⟩
  -- Tag.lookupCtrl output (shares `varCtrl`)
  let lkEnv ← selectPtr isLt4 savedEnv r3
  let lkCont ← selectPtr isLt4 origCont cont
  let lookupOut : StepOut (Lin VestaFp) := ⟨varCtrl, lkEnv, lkCont, 1 - lookupOk⟩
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

/-- Handle all 7 compound expression transitions (`Tag.lam` .. `Tag.binopExpr`) using a shared
5-permutation Poseidon pool (2 openings + 3 hashes instead of 21 dedicated permutations). -/
def stepCompoundExpr (proj : H → Store)
    (activeLam activeLetrec activeApp activeLet activeIf activeUnop activeBinop : Lin VestaFp)
    (ctrl env cont : Ptr (Lin VestaFp)) :
    Circuit VestaFp H (CompoundOuts (Lin VestaFp)) := scope "stepCompoundExpr" do
  let params := Lang.poseidonT5Params
  -- Shared opening #1: all 7 rules unpack `ctrl` (its tag is already dispatched by the caller).
  let activeComp := activeLam + activeLetrec + activeApp + activeLet + activeIf + activeUnop + activeBinop
  let (c1, c2) ← condUnconsHash proj params activeComp ctrl.hash
  -- Shared opening #2: only `binopExpr` unpacks `c2` (`bArgs`, `Tag.pair`) into `(bArg1, bArg2)`.
  let (bArg1, bArg2) ← condUnconsPair proj params activeBinop Tag.pair c2
  -- Shared hash #1:
  --   lam / letrec: (c1, env)
  --   app / let_ / ifExpr: (c2, env)
  --   unopExpr: (c1, cont)
  --   binopExpr: (c1, bArg2)
  let h1A ← selectPtr (activeApp + activeLet + activeIf) c2 c1
  let h1B0 ← selectPtr activeUnop cont env
  let h1B ← selectPtr activeBinop bArg2 h1B0
  let h1 ← poseidonHashPtrsCompact params h1A h1B
  -- Shared hash #2:
  --   letrec: (⟨recClosure, h1⟩, env)
  --   app / let_ / ifExpr: (⟨pair, h1⟩, cont)
  --   binopExpr: (env, cont)
  let h2A0Tag : Lin VestaFp :=
    .const Tag.pair + .scale Tag.recClosure activeLetrec - .scale Tag.pair activeLetrec
  let h2A ← selectPtr activeBinop env ⟨h2A0Tag, h1⟩
  let h2B ← selectPtr activeLetrec env cont
  let h2 ← poseidonHashPtrsCompact params h2A h2B
  -- Shared hash #3 (only `binopExpr`): (⟨pair, h1⟩, ⟨pair, h2⟩)
  let h3 ← poseidonHashPtrsCompact params ⟨.const Tag.pair, h1⟩ ⟨.const Tag.pair, h2⟩
  pure {
    lam       := ⟨⟨.const Tag.closure, h1⟩, env, cont, 0⟩
    letrec    := ⟨c2, ⟨.const Tag.envCons, h2⟩, cont, 0⟩
    app       := ⟨c1, env, ⟨.const Tag.argCont, h2⟩, 0⟩
    let_      := ⟨c1, env, ⟨.const Tag.letCont, h2⟩, 0⟩
    ifExpr    := ⟨c1, env, ⟨.const Tag.ifCont, h2⟩, 0⟩
    unopExpr  := ⟨c2, env, ⟨.const Tag.unopCont, h1⟩, 0⟩
    binopExpr := ⟨bArg1, env, ⟨.const Tag.binop1Cont, h3⟩, 0⟩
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
  let (valOut, secU64Hash) ← stepValCont proj selVal ctrl env cont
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
  -- AUD-26: enforce canonical nil (`hash = 0`) and pooled 64-bit u64 range check across all
  -- running transitions (`outCtrl`) and `secret` commitment payload (`secU64Hash`, mutually
  -- exclusive with `outCtrl.tag = Tag.u64` because `secret` outputs `Tag.num`).
  condAssertNilCanon isRunning outCtrl
  let outU64Hash ← condU64HashGate isRunning Tag.u64 outCtrl
  let _ ← toBits 64 (outU64Hash + secU64Hash)
  pure #v[outCtrl.tag, outCtrl.hash, outEnv.tag, outEnv.hash, outCont.tag, outCont.hash]

/-- Chain `rc` sequential `lurkStepBody` frames in a single circuit (`rc = 0` is identity).
Used with `rc ≥ 1` for multi-frame Nova IVC batching: because `Tag.terminal` and `Tag.error`
stutter (`s ↦ s`, D56), traces whose step count is not a multiple of `rc` pad cleanly to
`numCycles = (numSteps + rc - 1) / rc` with zero extra in-circuit padding muxes. -/
def lurkMultiStepBody (proj : H → Store) :
    (rc : Nat) → Vector (Lin VestaFp) 6 → Circuit VestaFp H (Vector (Lin VestaFp) 6)
  | 0, zIn => pure zIn
  | k + 1, zIn => do
    let zNext ← scope s!"frame_{k}" (lurkStepBody proj zIn)
    lurkMultiStepBody proj k zNext

end Gadgets

/-! ## Nova `StepCircuitWithAdvice` & End-to-End IVC Helpers -/

/-- Lurk CEK step circuit (`rc = 1`) packaged as a `Nova.StepCircuitWithAdvice 6 Store`. -/
def lurkStepCircuit : Nova.StepCircuitWithAdvice 6 Store where
  synthesize proj zIn := lurkStepBody proj zIn

/-- Multi-frame Lurk CEK step circuit (`rc` CEK steps per Nova IVC cycle). -/
def lurkMultiStepCircuit (rc : Nat) : Nova.StepCircuitWithAdvice 6 Store where
  synthesize proj zIn := lurkMultiStepBody proj rc zIn

/-- Public Nova IVC proof bundle for a Lurk execution trace (`AUD-33`).

Contains only the public proof data (`snark`, `z0`, `zOut`, `numCycles`) and omits the prover's
private `Store` (commitment secrets/payloads and heap preimages) as well as unauthenticated
execution metadata (`numSteps`, `rc`). Note that `numCycles` is an upper bound on non-stutter
cycles because `Tag.terminal` and `Tag.error` stutter (`s ↦ s`, `D56`).

**Zero-knowledge caveat (`AUD-33`)**: `Nova.RecursiveSNARK` carries the folded witness vectors
(`rW1`, `rW2`, `l_w2`) in the clear. Until milestone `E8` adds a zero-knowledge `CompressedSNARK`
(Spartan + IPA), `hide` provides **no zero-knowledge privacy** against a holder of a `LurkProof`
/ `RecursiveSNARK`: commitment secrets and private witnesses can be recovered directly from the
folded witness. -/
structure LurkProof where
  snark     : Nova.RecursiveSNARK 6
  z0        : Vector VestaFp 6
  zOut      : Vector VestaFp 6
  numCycles : Nat

/-- Prover-side output of `prove` / `proveWithRC` (`AUD-33`).

Separates the public `proof : LurkProof` from the prover's private `store` (which retains
commitment secrets/payloads and pair preimages needed to reify outputs locally) and unauthenticated
execution metadata (`numSteps`, `rc`, `completed`). Do not treat `LurkProveReport` or `store` as a
public proof artifact. -/
structure LurkProveReport where
  proof     : LurkProof
  store     : Store
  numSteps  : Nat
  rc        : Nat := 1
  completed : Bool := true

/-- Compile `lurkStepCircuit` (`rc = 1`) and generate Pallas/Vesta Nova `PublicParams`. -/
def setup : Except String (Nova.PublicParams 6 Store) :=
  Nova.PublicParams.setupWithAdvice lurkStepCircuit

/-- Compile `lurkMultiStepCircuit rc` (`rc ≥ 1`) and generate Pallas/Vesta Nova `PublicParams`. -/
def setupWithRC (rc : Nat) : Except String (Nova.PublicParams 6 Store) := do
  if rc == 0 then
    throw "Lurk.VM.setupWithRC: rc must be > 0"
  Nova.PublicParams.setupWithAdvice (lurkMultiStepCircuit rc)

/-- Run `ptrStep` up to `fuel` steps until reaching `Tag.terminal` or `Tag.error`, recording the
state vector `z_{(c+1)*rc}` at every `rc`-step Nova IVC cycle boundary (with automatic stutter
padding of the final cycle on `Tag.terminal`/`Tag.error` when `numSteps % rc ≠ 0`).

Returns an `INCOMPLETE (fuel exhausted)` error if `fuel` runs out before reaching `Tag.terminal`
or `Tag.error` (`AUD-29`). -/
def ptrRunCheckpoints (rc fuel : Nat) (store : Store) (st : PtrState) :
    Except String (PtrState × Store × Nat × Array (Vector VestaFp 6)) := do
  if rc == 0 then
    throw "Lurk.VM.ptrRunCheckpoints: rc must be > 0"
  go fuel 0 store st #[]
where
  go : Nat → Nat → Store → PtrState → Array (Vector VestaFp 6) →
      Except String (PtrState × Store × Nat × Array (Vector VestaFp 6))
    | remFuel, steps, s, cur, ckpts =>
      if cur.cont.tag == Tag.terminal || cur.cont.tag == Tag.error then
        let ckpts' := if steps > 0 && steps % rc != 0 then ckpts.push cur.toVec else ckpts
        .ok (cur, s, steps, ckpts')
      else
        match remFuel with
        | 0 =>
          throw s!"INCOMPLETE (fuel exhausted): execution did not reach terminal or error state within {steps} steps (rc={rc}, cont.tag={cur.cont.tag.toNat})"
        | remFuel' + 1 => do
          let (next, s') ← ptrStep s cur
          let steps' := steps + 1
          let ckpts' := if steps' % rc == 0 then ckpts.push next.toVec else ckpts
          go remFuel' steps' s' next ckpts'

/-- Pre-executed, completed Lurk pointer-VM trace collected by `prepareTrace` prior to Nova IVC
proving (`AUD-29`). -/
structure LurkTrace where
  z0       : Vector VestaFp 6
  zOut     : Vector VestaFp 6
  store    : Store
  numSteps : Nat
  rc       : Nat
  ckpts    : Array (Vector VestaFp 6)

/-- Validate `expr` and `initComms` (`AUD-32`), intern `Lang.State.init expr`, and run the native
pointer VM via `ptrRunCheckpoints` until reaching `Tag.terminal` or `Tag.error` (`AUD-29`).

Fails fast with an `INCOMPLETE (fuel exhausted)` error if `fuel` runs out before termination so
callers (such as the CLI) can reject incomplete runs before running Nova setup or proving. -/
def prepareTrace (rc : Nat) (expr : Lang.Expr) (fuel : Nat)
    (initComms : Lang.CommMap := {}) : Except String LurkTrace := do
  if rc == 0 then
    throw "Lurk.VM.prepareTrace: rc must be > 0"
  if fuel == 0 then
    throw "Lurk.VM.prepareTrace: fuel must be > 0"
  if !expr.isWellFormed then
    throw "Lurk.VM.prepareTrace: expression fails Expr.isWellFormed (var index >= Pasta.q or unnormalized sym \"nil\")"
  if !expr.hasShortSyms then
    throw s!"Lurk.VM.prepareTrace: expression contains a symbol exceeding {Lang.maxSymUtf8Bytes} UTF-8 bytes"
  for (_, (_, v)) in initComms.toList do
    if !v.isWellFormed then
      throw "Lurk.VM.prepareTrace: initComms value fails Val.isWellFormed"
    if !v.hasShortSyms then
      throw s!"Lurk.VM.prepareTrace: initComms value contains a symbol exceeding {Lang.maxSymUtf8Bytes} UTF-8 bytes"
  let baseStore := Store.empty.internCommMap initComms
  let (z0, store0) := baseStore.internState (Lang.State.init expr)
  let p0 := PtrState.ofVec z0
  let (pEnd, fullStore, numSteps, ckpts) ← ptrRunCheckpoints rc fuel store0 p0
  if numSteps == 0 || ckpts.isEmpty then
    throw "Lurk.VM.prepareTrace: execution took 0 steps"
  let completed := pEnd.cont.tag == Tag.terminal || pEnd.cont.tag == Tag.error
  if !completed then
    throw s!"INCOMPLETE (fuel exhausted): execution did not reach terminal or error state within {numSteps} steps (rc={rc}, cont.tag={pEnd.cont.tag.toNat})"
  pure { z0, zOut := pEnd.toVec, store := fullStore, numSteps, rc, ckpts }

/-- Prove a pre-collected `LurkTrace` using `Nova.RecursiveSNARK` with an explicit per-cycle
blinding schedule `schedule : Nat → Nova.BlindingSchedule` (cycle `0` uses `schedule 0`, cycles
`1 ≤ c < numCycles` use `schedule c`), returning a prover-side `LurkProveReport` (`AUD-18`,
`AUD-29`, `AUD-33`, `D79`). -/
def proveTraceWithBlinding (pp : Nova.PublicParams 6 Store) (trace : LurkTrace)
    (schedule : Nat → Nova.BlindingSchedule) : Except String LurkProveReport := do
  if trace.numSteps == 0 || trace.ckpts.isEmpty then
    throw "Lurk.VM.proveTraceWithBlinding: trace has 0 steps"
  let numCycles := trace.ckpts.size
  let mut snark ←
    Nova.RecursiveSNARK.init pp trace.z0 trace.store (schedule 0) (zNext? := trace.ckpts[0]?)
  for c in [1:numCycles] do
    snark ←
      Nova.RecursiveSNARK.step pp snark trace.store (schedule c) (zNext? := trace.ckpts[c]?)
  if snark.zi != trace.zOut then
    throw "Lurk.VM.proveTraceWithBlinding: final Nova IVC state does not match pointer VM output"
  let completed := trace.zOut[4] == Tag.terminal || trace.zOut[4] == Tag.error
  if !completed then
    throw s!"INCOMPLETE (fuel exhausted): trace did not reach terminal or error state (cont.tag={trace.zOut[4].toNat})"
  pure {
    proof := { snark, z0 := trace.z0, zOut := trace.zOut, numCycles }
    store := trace.store
    numSteps := trace.numSteps
    rc := trace.rc
    completed := true
  }

/-- Prove a pre-collected `LurkTrace` using `Nova.RecursiveSNARK` with a uniform `blinding`
schedule across cycles, returning a prover-side `LurkProveReport` (`AUD-29` / `AUD-33`).

**Zero-knowledge caveat (`AUD-33`)**: `LurkProof` carries raw `RecursiveSNARK` folded witnesses
in the clear; use `proveTraceCompressedIO` / `compressProofIO` for witness-free zero-knowledge
proofs (`D79`). -/
def proveTrace (pp : Nova.PublicParams 6 Store) (trace : LurkTrace)
    (blinding : Nova.BlindingSchedule := {}) : Except String LurkProveReport :=
  proveTraceWithBlinding pp trace (fun _ => blinding)

/-- Execute `expr` via `prepareTrace` with `rc ≥ 1` frames per Nova IVC cycle to collect the
full content-addressed `Store`, step count `numSteps ≥ 1`, and per-cycle checkpoints `zNext?`,
then prove all `numCycles = (numSteps + rc - 1) / rc` cycles using `Nova.RecursiveSNARK`.

Fails with an `INCOMPLETE (fuel exhausted)` error if `fuel` runs out before reaching `Tag.terminal`
or `Tag.error` (`AUD-29`). Returns a prover-side `LurkProveReport` separating the public
`proof : LurkProof` from the private `store` and local execution metadata (`AUD-33`).

**Zero-knowledge caveat (`AUD-33`)**: Until milestone `E8` (`CompressedSNARK`), `hide` provides no
zero-knowledge privacy against any party holding the returned `RecursiveSNARK` / `LurkProof`. -/
def proveWithRC (rc : Nat) (pp : Nova.PublicParams 6 Store) (expr : Lang.Expr) (fuel : Nat)
    (initComms : Lang.CommMap := {}) (blinding : Nova.BlindingSchedule := {}) :
    Except String LurkProveReport := do
  let trace ← prepareTrace rc expr fuel initComms
  proveTrace pp trace blinding

/-- Execute `expr` via `ptrRunCheckpoints 1` (`rc = 1`) and prove all `N` steps using
`Nova.RecursiveSNARK` with `zNext?` pre-supplied from the native pointer VM.

Fails with an `INCOMPLETE (fuel exhausted)` error if `fuel` runs out before reaching `Tag.terminal`
or `Tag.error` (`AUD-29`).

**Zero-knowledge caveat (`AUD-33`)**: Until milestone `E8` (`CompressedSNARK`), `hide` provides no
zero-knowledge privacy against any party holding the returned `RecursiveSNARK` / `LurkProof`. -/
def prove (pp : Nova.PublicParams 6 Store) (expr : Lang.Expr) (fuel : Nat)
    (initComms : Lang.CommMap := {}) (blinding : Nova.BlindingSchedule := {}) :
    Except String LurkProveReport :=
  proveWithRC 1 pp expr fuel initComms blinding

/-- Canonical 6-wire terminal state vector for result value `v`:
`#v[(encodeVal v).tag, (encodeVal v).hash, Tag.envEmpty, 0, Tag.terminal, 0]`, matching
`Lang.encodeState ⟨.expr (.val v), [], .terminal⟩`. -/
def encodeTerminalState (v : Lang.Val) : Vector VestaFp 6 :=
  Lang.encodeState ⟨.expr (.val v), [], .terminal⟩

/-- Low-level transition verifier: verifies that `snark` proves a valid `numCycles`-cycle Nova
IVC transition `z0 →^{numCycles} zOut` under `pp`.

**Warning (`AUD-29`)**: Checks *only* transition validity between the supplied state vectors `z0`
and `zOut`; it does **not** bind `z0` to an expression or require `zOut` to be terminal or error.
For end-to-end Lurk evaluation claims ("`expr` evaluates to `v`" / "`expr` errors"), use
`verifyClaim` / `verifyClaimChecked` or `verifyErrorClaim` / `verifyErrorClaimChecked`. -/
def verify (pp : Nova.PublicParams 6 Store) (snark : Nova.RecursiveSNARK 6)
    (numCycles : Nat) (z0 zOut : Vector VestaFp 6) : Bool :=
  match snark.verify pp numCycles z0 with
  | .ok zi => zi == zOut
  | .error _ => false

/-- Convenience low-level transition verifier for a `LurkProof` bundle.

**Warning (`AUD-29`)**: Verifies only transition validity `proof.z0 →^{proof.numCycles} proof.zOut`
against the self-reported endpoints in `proof`. It does **not** bind `proof` to an expression or
require `proof.zOut` to be terminal. For end-to-end evaluation claims, use `Lurk.VM.verifyClaim`
/ `Lurk.VM.verifyClaimChecked` or `Lurk.VM.verifyErrorClaim` / `Lurk.VM.verifyErrorClaimChecked`. -/
def LurkProof.verify (pp : Nova.PublicParams 6 Store) (proof : LurkProof) : Bool :=
  Lurk.VM.verify pp proof.snark proof.numCycles proof.z0 proof.zOut

/-- Verify a Lurk evaluation claim "`expr` evaluates to `v`" with full `PublicParams`
re-validation (`pp.isValid` via `RecursiveSNARK.verifyChecked`, `AUD-29` / `AUD-30` / `AUD-32`).

Checks:
1. `expr.isWellFormed && expr.hasShortSyms` and `v.isWellFormed && v.hasShortSyms`.
2. `proof.z0 == Lang.encodeState (Lang.State.init expr)` and
   `proof.zOut == encodeTerminalState v`.
3. `pp.isValid` and `proof.snark.verifyChecked pp proof.numCycles expectedZ0 == .ok expectedZOut`. -/
def verifyClaimChecked (pp : Nova.PublicParams 6 Store) (proof : LurkProof)
    (expr : Lang.Expr) (v : Lang.Val) : Except String Unit := do
  if !expr.isWellFormed then
    throw "Lurk.VM.verifyClaimChecked: expression fails Expr.isWellFormed"
  if !expr.hasShortSyms then
    throw s!"Lurk.VM.verifyClaimChecked: expression contains a symbol exceeding {Lang.maxSymUtf8Bytes} UTF-8 bytes"
  if !v.isWellFormed then
    throw "Lurk.VM.verifyClaimChecked: value fails Val.isWellFormed"
  if !v.hasShortSyms then
    throw s!"Lurk.VM.verifyClaimChecked: value contains a symbol exceeding {Lang.maxSymUtf8Bytes} UTF-8 bytes"
  let expectedZ0 := Lang.encodeState (Lang.State.init expr)
  let expectedZOut := encodeTerminalState v
  if proof.z0 != expectedZ0 then
    throw "Lurk.VM.verifyClaimChecked: proof.z0 does not match encodeState (State.init expr)"
  if proof.zOut != expectedZOut then
    throw "Lurk.VM.verifyClaimChecked: proof.zOut does not match terminal state for claimed value"
  let zi ← proof.snark.verifyChecked pp proof.numCycles expectedZ0
  if zi != expectedZOut then
    throw "Lurk.VM.verifyClaimChecked: verified SNARK output does not match terminal state for claimed value"
  pure ()

/-- Verify a Lurk evaluation claim "`expr` evaluates to `v`" against trusted `PublicParams`
(`AUD-29` / `AUD-32`).

Recomputes `expectedZ0 := Lang.encodeState (Lang.State.init expr)` and
`expectedZOut := encodeTerminalState v`, enforces `isWellFormed` and `hasShortSyms` on both
`expr` and `v`, checks `proof.z0 == expectedZ0 && proof.zOut == expectedZOut`, and verifies
`proof.snark.verify pp proof.numCycles expectedZ0 == .ok expectedZOut`.

Callers verifying against untrusted or externally supplied `PublicParams` should use
`verifyClaimChecked` (which additionally re-validates `pp.isValid`). -/
def verifyClaim (pp : Nova.PublicParams 6 Store) (proof : LurkProof)
    (expr : Lang.Expr) (v : Lang.Val) : Bool :=
  if !expr.isWellFormed || !expr.hasShortSyms || !v.isWellFormed || !v.hasShortSyms then
    false
  else
    let expectedZ0 := Lang.encodeState (Lang.State.init expr)
    let expectedZOut := encodeTerminalState v
    if proof.z0 != expectedZ0 || proof.zOut != expectedZOut then
      false
    else
      match proof.snark.verify pp proof.numCycles expectedZ0 with
      | .ok zi => zi == expectedZOut
      | .error _ => false

/-- Verify a Lurk error-evaluation claim "`expr` evaluates to `Lang.State.errorState`" with full
`PublicParams` re-validation (`pp.isValid` via `RecursiveSNARK.verifyChecked`, `AUD-29` / `AUD-30`
/ `AUD-32`). -/
def verifyErrorClaimChecked (pp : Nova.PublicParams 6 Store) (proof : LurkProof)
    (expr : Lang.Expr) : Except String Unit := do
  if !expr.isWellFormed then
    throw "Lurk.VM.verifyErrorClaimChecked: expression fails Expr.isWellFormed"
  if !expr.hasShortSyms then
    throw s!"Lurk.VM.verifyErrorClaimChecked: expression contains a symbol exceeding {Lang.maxSymUtf8Bytes} UTF-8 bytes"
  let expectedZ0 := Lang.encodeState (Lang.State.init expr)
  let expectedZOut := Lang.encodeState Lang.State.errorState
  if proof.z0 != expectedZ0 then
    throw "Lurk.VM.verifyErrorClaimChecked: proof.z0 does not match encodeState (State.init expr)"
  if proof.zOut != expectedZOut then
    throw "Lurk.VM.verifyErrorClaimChecked: proof.zOut does not match State.errorState"
  let zi ← proof.snark.verifyChecked pp proof.numCycles expectedZ0
  if zi != expectedZOut then
    throw "Lurk.VM.verifyErrorClaimChecked: verified SNARK output does not match State.errorState"
  pure ()

/-- Verify a Lurk error-evaluation claim "`expr` evaluates to `Lang.State.errorState`" against
trusted `PublicParams` (`AUD-29` / `AUD-32`).

Callers verifying against untrusted or externally supplied `PublicParams` should use
`verifyErrorClaimChecked` (which additionally re-validates `pp.isValid`). -/
def verifyErrorClaim (pp : Nova.PublicParams 6 Store) (proof : LurkProof)
    (expr : Lang.Expr) : Bool :=
  if !expr.isWellFormed || !expr.hasShortSyms then
    false
  else
    let expectedZ0 := Lang.encodeState (Lang.State.init expr)
    let expectedZOut := Lang.encodeState Lang.State.errorState
    if proof.z0 != expectedZ0 || proof.zOut != expectedZOut then
      false
    else
      match proof.snark.verify pp proof.numCycles expectedZ0 with
      | .ok zi => zi == expectedZOut
      | .error _ => false

/-! ## Zero-Knowledge `CompressedSNARK` Lurk Wrappers (`E8`, `D79`, `D83`) -/

/-- Witness-free, zero-knowledge compressed proof bundle for a Lurk evaluation (`D83`).
Contains only the compressed Nova SNARK (`snark`), initial/final 6-wire state endpoints `(z0, zOut)`,
and cycle count `numCycles` — never the prover's private `Store` or witness vectors. -/
structure LurkCompressedProof where
  snark     : Nova.CompressedSNARK 6
  z0        : Vector VestaFp 6
  zOut      : Vector VestaFp 6
  numCycles : Nat
  deriving BEq, DecidableEq

namespace LurkCompressedProof

def magic : ByteArray := "LRK2LC01".toUTF8
def maxSnarkBytes : Nat := 4 * 1024 * 1024

def pushUInt64LE (out : ByteArray) (v : UInt64) : ByteArray :=
  let lo := UInt32.ofNat (v.toNat &&& 0xffffffff)
  let hi := UInt32.ofNat ((v.toNat >>> 32) &&& 0xffffffff)
  Nova.CompressedCodec.pushUInt32LE (Nova.CompressedCodec.pushUInt32LE out lo) hi

def readUInt64LEAt (bytes : ByteArray) (pos : Nat) : Except String (Nat × Nat) := do
  if pos + 8 > bytes.size then
    throw "LurkCompressedProof.ofBytes: unexpected end of input reading UInt64 numCycles"
  pure ((Nova.loadUInt64LE bytes pos).toNat, pos + 8)

/-- Serialize a `LurkCompressedProof` into canonical non-malleable binary wire format:
`"LRK2LC01"` (8B) + `numCycles` (8B LE) + `z0` (6×32B LE) + `zOut` (6×32B LE) +
`snarkLen` (4B LE) + `snark.toBytes`. -/
def toBytes (p : LurkCompressedProof) : ByteArray := Id.run do
  let snarkBytes := p.snark.toBytes
  let mut out := ByteArray.emptyWithCapacity (404 + snarkBytes.size)
  out := out.append magic
  out := pushUInt64LE out p.numCycles.toUInt64
  for x in p.z0.toArray do
    out := Nova.CompressedCodec.pushVestaFp32 out x
  for x in p.zOut.toArray do
    out := Nova.CompressedCodec.pushVestaFp32 out x
  out := Nova.CompressedCodec.pushUInt32LE out snarkBytes.size.toUInt32
  out := out.append snarkBytes
  return out

/-- Deserialize a `LurkCompressedProof` from `bytes`, strictly validating `"LRK2LC01"` magic,
canonical `< Pasta.q` endpoints `(z0, zOut)`, bounded `snarkLen`, inner `CompressedSNARK.ofBytes 6`,
and exact byte consumption (zero trailing bytes). -/
def ofBytes (bytes : ByteArray) : Except String LurkCompressedProof := do
  if bytes.size < 404 then
    throw s!"LurkCompressedProof.ofBytes: input too short ({bytes.size} < 404)"
  for idx in [0:8] do
    if bytes.get! idx != magic.get! idx then
      throw "LurkCompressedProof.ofBytes: invalid magic header (expected LRK2LC01)"
  let (numCycles, pos0) ← readUInt64LEAt bytes 8
  let (z0, pos1) ← Nova.CompressedCodec.decodeVestaVectorAt 6 bytes pos0
  let (zOut, pos2) ← Nova.CompressedCodec.decodeVestaVectorAt 6 bytes pos1
  let (snarkLen, pos3) ← Nova.CompressedCodec.readUInt32LEAt bytes pos2
  if snarkLen > maxSnarkBytes then
    throw s!"LurkCompressedProof.ofBytes: snark length {snarkLen} exceeds bound {maxSnarkBytes}"
  if pos3 + snarkLen > bytes.size then
    throw "LurkCompressedProof.ofBytes: truncated inner CompressedSNARK payload"
  if pos3 + snarkLen != bytes.size then
    throw s!"LurkCompressedProof.ofBytes: {bytes.size - (pos3 + snarkLen)} trailing unparsed byte(s)"
  let snarkBytes := bytes.extract pos3 (pos3 + snarkLen)
  let snark ← Nova.CompressedSNARK.ofBytes 6 snarkBytes
  pure { snark, z0, zOut, numCycles }

/-- Low-level transition verifier for `LurkCompressedProof` (`proof.z0 →^{proof.numCycles} proof.zOut`).
Rejects `numCycles ≥ 2^64` (matching `toBytes` `UInt64` header width, `AUD-42`). For end-to-end
Lurk evaluation claims, use `verifyCompressedClaim{,Checked}` or
`verifyCompressedErrorClaim{,Checked}` (`D68`, `D83`). -/
def verify (pp : Nova.PublicParams 6 Store) (p : LurkCompressedProof) : Bool :=
  if p.numCycles >= UInt64.size then
    false
  else
    match p.snark.verify pp p.numCycles p.z0 with
    | .ok zi => zi == p.zOut
    | .error _ => false

end LurkCompressedProof

/-- Prover-side report returned by `proveCompressed*` and `proveTraceCompressedIO`, pairing the
public witness-free `proof : LurkCompressedProof` with the prover's private `store` and execution
metadata. -/
structure LurkCompressedProveReport where
  proof     : LurkCompressedProof
  store     : Store
  numSteps  : Nat
  rc        : Nat := 1
  completed : Bool := true

/-- Compress a `LurkProof` (`RecursiveSNARK`) into a witness-free `LurkCompressedProof` using
explicit `CompressRandomness` (`rand := .zero` for deterministic unit tests). Accepts arbitrary
IVC blinding schedules (use `compressProofIO` or `proveCompressedIO` for zero-knowledge proofs). -/
def compressProof (pp : Nova.PublicParams 6 Store) (proof : LurkProof)
    (rand : Nova.CompressRandomness := Nova.CompressRandomness.zero) :
    Except String LurkCompressedProof := do
  if proof.snark.i != proof.numCycles then
    throw "Lurk.VM.compressProof: LurkProof.numCycles does not match RecursiveSNARK.i"
  if proof.snark.zi != proof.zOut then
    throw "Lurk.VM.compressProof: LurkProof.zOut does not match RecursiveSNARK.zi"
  if proof.numCycles >= UInt64.size then
    throw s!"Lurk.VM.compressProof: numCycles ({proof.numCycles}) exceeds UInt64.size (AUD-42)"
  let snark ← Nova.CompressedSNARK.prove pp proof.snark rand
  pure { snark, z0 := proof.z0, zOut := proof.zOut, numCycles := proof.numCycles }

/-- Compress a blinded `LurkProof` into a zero-knowledge `LurkCompressedProof` using fresh OS
entropy (`Nova.CompressedSNARK.proveIO`). Rejects unblinded IVC proofs (`ri1 = 0`, `ri2 = 0`,
`rW1.rW = 0`, or `l_w2.rW = 0`; `AUD-41`) and `numCycles ≥ 2^64` (`AUD-42`). Callers must build
the IVC proof with non-zero per-cycle `BlindingSchedule`s (e.g., via `proveCompressedIO`,
`proveTraceCompressedIO`, or `BlindingSchedule.sample`), or use pure `compressProof` for
deterministic tests. -/
def compressProofIO (pp : Nova.PublicParams 6 Store) (proof : LurkProof) :
    IO (Except String LurkCompressedProof) := do
  if proof.snark.i != proof.numCycles then
    return .error "Lurk.VM.compressProofIO: LurkProof.numCycles does not match RecursiveSNARK.i"
  if proof.snark.zi != proof.zOut then
    return .error "Lurk.VM.compressProofIO: LurkProof.zOut does not match RecursiveSNARK.zi"
  if proof.numCycles >= UInt64.size then
    return .error s!"Lurk.VM.compressProofIO: numCycles ({proof.numCycles}) exceeds UInt64.size (AUD-42)"
  if proof.snark.ri1 == 0 || proof.snark.ri2 == 0 ||
      proof.snark.rW1.rW == 0 || proof.snark.l_w2.rW == 0 then
    return .error "Lurk.VM.compressProofIO: refusing to compress unblinded LurkProof (ri1, ri2, rW1.rW, and l_w2.rW must be non-zero for zero-knowledge; use Lurk.VM.proveCompressedIO / proveTraceCompressedIO or BlindingSchedule.sample)"
  let res ← Nova.CompressedSNARK.proveIO pp proof.snark
  pure (res.map fun snark =>
    { snark, z0 := proof.z0, zOut := proof.zOut, numCycles := proof.numCycles })

/-- Sample `numCycles` independent random `BlindingSchedule`s from `SeededRNG` (closing `AUD-18`
across IVC cycles). -/
def sampleBlindingScheduleArray (rng : Nova.SeededRNG) (numCycles : Nat) :
    Array Nova.BlindingSchedule × Nova.SeededRNG := Id.run do
  let mut out := Array.emptyWithCapacity numCycles
  let mut cur := rng
  for _ in [:numCycles] do
    let (b, nextRng) := Nova.BlindingSchedule.sample cur
    out := out.push b
    cur := nextRng
  return (out, cur)

/-- Prove and compress a pre-collected `LurkTrace` in `IO` with fresh independent OS-sampled
`BlindingSchedule` per cycle (closing `AUD-18`) and fresh `CompressRandomness` (`D79`, `D83`). -/
def proveTraceCompressedIO (pp : Nova.PublicParams 6 Store) (trace : LurkTrace) :
    IO (Except String LurkCompressedProveReport) := do
  if trace.numSteps == 0 || trace.ckpts.isEmpty then
    return .error "Lurk.VM.proveTraceCompressedIO: trace has 0 steps"
  let rng ← Nova.SeededRNG.fromOS
  let (schedules, _) := sampleBlindingScheduleArray rng trace.ckpts.size
  match proveTraceWithBlinding pp trace (fun c => schedules.getD c Nova.BlindingSchedule.zero) with
  | .error err => return .error err
  | .ok rep =>
    let compRes ← compressProofIO pp rep.proof
    pure (compRes.map fun proof =>
      { proof
        store := rep.store
        numSteps := rep.numSteps
        rc := rep.rc
        completed := rep.completed })

/-- Execute `expr` with `rc ≥ 1` frames per cycle, prove via `RecursiveSNARK`, and compress into a
`LurkCompressedProof` using explicit per-cycle `schedule` and `rand`. -/
def proveCompressedWithRC (rc : Nat) (pp : Nova.PublicParams 6 Store) (expr : Lang.Expr)
    (fuel : Nat) (initComms : Lang.CommMap := {})
    (schedule : Nat → Nova.BlindingSchedule := fun _ => {})
    (rand : Nova.CompressRandomness := {}) :
    Except String LurkCompressedProveReport := do
  let trace ← prepareTrace rc expr fuel initComms
  let rep ← proveTraceWithBlinding pp trace schedule
  let proof ← compressProof pp rep.proof rand
  pure {
    proof
    store := rep.store
    numSteps := rep.numSteps
    rc := rep.rc
    completed := rep.completed
  }

/-- Execute `expr` (`rc = 1`), prove via `RecursiveSNARK`, and compress into a `LurkCompressedProof`
using explicit per-cycle `schedule` and `rand`. -/
def proveCompressed (pp : Nova.PublicParams 6 Store) (expr : Lang.Expr) (fuel : Nat)
    (initComms : Lang.CommMap := {})
    (schedule : Nat → Nova.BlindingSchedule := fun _ => {})
    (rand : Nova.CompressRandomness := {}) :
    Except String LurkCompressedProveReport :=
  proveCompressedWithRC 1 pp expr fuel initComms schedule rand

/-- Execute `expr` with `rc ≥ 1` frames per cycle and produce a zero-knowledge `LurkCompressedProof`
with fresh OS-sampled per-cycle `BlindingSchedule`s and `CompressRandomness`. -/
def proveCompressedWithRCIO (rc : Nat) (pp : Nova.PublicParams 6 Store) (expr : Lang.Expr)
    (fuel : Nat) (initComms : Lang.CommMap := {}) :
    IO (Except String LurkCompressedProveReport) := do
  match prepareTrace rc expr fuel initComms with
  | .error err => pure (.error err)
  | .ok trace => proveTraceCompressedIO pp trace

/-- Execute `expr` (`rc = 1`) and produce a zero-knowledge `LurkCompressedProof` with fresh
OS-sampled per-cycle `BlindingSchedule`s and `CompressRandomness`. -/
def proveCompressedIO (pp : Nova.PublicParams 6 Store) (expr : Lang.Expr) (fuel : Nat)
    (initComms : Lang.CommMap := {}) :
    IO (Except String LurkCompressedProveReport) :=
  proveCompressedWithRCIO 1 pp expr fuel initComms

/-- Verify a compressed Lurk evaluation claim "`expr` evaluates to `v`" with full `PublicParams`
re-validation (`pp.isValidForCompression` via `CompressedSNARK.verifyChecked`, `D68`, `D83`,
`AUD-42`). -/
def verifyCompressedClaimChecked (pp : Nova.PublicParams 6 Store) (proof : LurkCompressedProof)
    (expr : Lang.Expr) (v : Lang.Val) : Except String Unit := do
  if proof.numCycles >= UInt64.size then
    throw s!"Lurk.VM.verifyCompressedClaimChecked: proof.numCycles ({proof.numCycles}) exceeds UInt64.size (AUD-42)"
  if !expr.isWellFormed then
    throw "Lurk.VM.verifyCompressedClaimChecked: expression fails Expr.isWellFormed"
  if !expr.hasShortSyms then
    throw s!"Lurk.VM.verifyCompressedClaimChecked: expression contains a symbol exceeding {Lang.maxSymUtf8Bytes} UTF-8 bytes"
  if !v.isWellFormed then
    throw "Lurk.VM.verifyCompressedClaimChecked: value fails Val.isWellFormed"
  if !v.hasShortSyms then
    throw s!"Lurk.VM.verifyCompressedClaimChecked: value contains a symbol exceeding {Lang.maxSymUtf8Bytes} UTF-8 bytes"
  let expectedZ0 := Lang.encodeState (Lang.State.init expr)
  let expectedZOut := encodeTerminalState v
  if proof.z0 != expectedZ0 then
    throw "Lurk.VM.verifyCompressedClaimChecked: proof.z0 does not match encodeState (State.init expr)"
  if proof.zOut != expectedZOut then
    throw "Lurk.VM.verifyCompressedClaimChecked: proof.zOut does not match terminal state for claimed value"
  let zi ← proof.snark.verifyChecked pp proof.numCycles expectedZ0
  if zi != expectedZOut then
    throw "Lurk.VM.verifyCompressedClaimChecked: verified SNARK output does not match terminal state for claimed value"
  pure ()

/-- Verify a compressed Lurk evaluation claim "`expr` evaluates to `v`" against trusted
compression-valid `PublicParams` (`D68`, `D83`, `AUD-42`). Use `verifyCompressedClaimChecked` for
untrusted `PublicParams`. -/
def verifyCompressedClaim (pp : Nova.PublicParams 6 Store) (proof : LurkCompressedProof)
    (expr : Lang.Expr) (v : Lang.Val) : Bool :=
  if proof.numCycles >= UInt64.size || !expr.isWellFormed || !expr.hasShortSyms ||
      !v.isWellFormed || !v.hasShortSyms then
    false
  else
    let expectedZ0 := Lang.encodeState (Lang.State.init expr)
    let expectedZOut := encodeTerminalState v
    if proof.z0 != expectedZ0 || proof.zOut != expectedZOut then
      false
    else
      match proof.snark.verify pp proof.numCycles expectedZ0 with
      | .ok zi => zi == expectedZOut
      | .error _ => false

/-- Verify a compressed Lurk error-evaluation claim "`expr` evaluates to `Lang.State.errorState`"
with full `PublicParams` re-validation (`pp.isValidForCompression`, `D68`, `D83`, `AUD-42`). -/
def verifyCompressedErrorClaimChecked (pp : Nova.PublicParams 6 Store)
    (proof : LurkCompressedProof) (expr : Lang.Expr) : Except String Unit := do
  if proof.numCycles >= UInt64.size then
    throw s!"Lurk.VM.verifyCompressedErrorClaimChecked: proof.numCycles ({proof.numCycles}) exceeds UInt64.size (AUD-42)"
  if !expr.isWellFormed then
    throw "Lurk.VM.verifyCompressedErrorClaimChecked: expression fails Expr.isWellFormed"
  if !expr.hasShortSyms then
    throw s!"Lurk.VM.verifyCompressedErrorClaimChecked: expression contains a symbol exceeding {Lang.maxSymUtf8Bytes} UTF-8 bytes"
  let expectedZ0 := Lang.encodeState (Lang.State.init expr)
  let expectedZOut := Lang.encodeState Lang.State.errorState
  if proof.z0 != expectedZ0 then
    throw "Lurk.VM.verifyCompressedErrorClaimChecked: proof.z0 does not match encodeState (State.init expr)"
  if proof.zOut != expectedZOut then
    throw "Lurk.VM.verifyCompressedErrorClaimChecked: proof.zOut does not match State.errorState"
  let zi ← proof.snark.verifyChecked pp proof.numCycles expectedZ0
  if zi != expectedZOut then
    throw "Lurk.VM.verifyCompressedErrorClaimChecked: verified SNARK output does not match State.errorState"
  pure ()

/-- Verify a compressed Lurk error-evaluation claim "`expr` evaluates to `Lang.State.errorState`"
against trusted compression-valid `PublicParams` (`D68`, `D83`, `AUD-42`). Use
`verifyCompressedErrorClaimChecked` for untrusted `PublicParams`. -/
def verifyCompressedErrorClaim (pp : Nova.PublicParams 6 Store) (proof : LurkCompressedProof)
    (expr : Lang.Expr) : Bool :=
  if proof.numCycles >= UInt64.size || !expr.isWellFormed || !expr.hasShortSyms then
    false
  else
    let expectedZ0 := Lang.encodeState (Lang.State.init expr)
    let expectedZOut := Lang.encodeState Lang.State.errorState
    if proof.z0 != expectedZ0 || proof.zOut != expectedZOut then
      false
    else
      match proof.snark.verify pp proof.numCycles expectedZ0 with
      | .ok zi => zi == expectedZOut
      | .error _ => false

end Lurk.VM
