module

public import Lurk.Gadgets.Bool

/-!
# Multi-way multiplexer and one-hot dispatch gadgets

Provides standard R1CS multi-way selectors for Lurk evaluation step dispatch and lookup tables:
- `select2` / `mux2`: 2-bit 4-way selector over four arbitrary wires (3 constraints, 3 allocs).
- `mux2Const`: 2-bit 4-way selector over four field constants (1 constraint, 1 alloc).
- `assertSumOne` / `assertOneHotStrict`: constrain a list of selector wires to sum to `1`
  (1 constraint assuming booleanity, or `k + 1` constraints enforcing booleanity + `k ≤ p`).
- `caseSelect`: weighted sum `Σ cᵢ · vᵢ` over `(cond, val)` pairs (`k` constraints, `k` allocs,
  fresh single-variable output when `k ≥ 1`). Selects `vⱼ` on one-hot `c` and `0` on all-zero `c`.
- `caseSelectOneHot`: one-hot selector saving 1 constraint via `v₀ + Σᵢ≥₁ cᵢ · (vᵢ - v₀)`
  (`k - 1` constraints, `k - 1` allocs for `k ≥ 1`, fresh output variable for `k ≥ 2`).
-/

@[expose] public section

namespace Lurk

variable {F H : Type} [PrimeField F]

/-- 2-bit 4-way selector: picks `c0, c1, c2, c3` for `(s1, s0) = (0,0), (0,1), (1,0), (1,1)`
respectively (`s0` is the low bit, `s1` is the high bit). Both `s0` and `s1` must already be known
to be boolean. 3 constraints, 3 allocations. -/
@[specialize] def select2 (s0 s1 c0 c1 c2 c3 : Lin F) : Circuit F H (Lin F) := scope "select2" do
  let lo ← select s0 c1 c0
  let hi ← select s0 c3 c2
  select s1 hi lo

/-- Vector-shaped 2-bit 4-way selector (`vals[s0 + 2 * s1]`). 3 constraints, 3 allocations. -/
@[specialize] def mux2 (s0 s1 : Lin F) (vals : Vector (Lin F) 4) : Circuit F H (Lin F) :=
  select2 s0 s1 vals[0] vals[1] vals[2] vals[3]

/-- 2-bit 4-way constant table lookup (`c0, c1, c2, c3` for `(s1, s0) = (0,0), (0,1), (1,0), (1,1)`).
Both `s0` and `s1` must already be known to be boolean. 1 constraint, 1 allocation. -/
@[specialize] def mux2Const (s0 s1 : Lin F) (c0 c1 c2 c3 : F) : Circuit F H (Lin F) := scope "mux2Const" do
  let s01 ← mul s0 s1
  pure (.const c0
    + .scale (c1 - c0) s0
    + .scale (c2 - c0) s1
    + .scale (c3 - c2 - c1 + c0) s01)

/-- Constrain the sum of `conds` to equal `1`. 1 constraint, 0 allocations.
Assumes each wire in `conds` is already boolean (and `conds.length ≤ p`) if full one-hotness is
intended; use `assertOneHotStrict` to enforce booleanity and `conds.length ≤ p` unconditionally. -/
def assertSumOne (conds : List (Lin F)) : Circuit F H Unit := scope "assertSumOne" do
  assertEq (Lin.sum conds) 1 "sum of one-hot selectors = 1"

/-- Assert that every wire in `xs` is boolean, using `Circuit.forList`.
`xs.length` constraints, 0 allocations. -/
def assertListBool (xs : List (Lin F)) : Circuit F H Unit :=
  scope "assertListBool" (Circuit.forList xs fun x => assertBool x "selector is boolean")

/-- Unconditionally constrain `conds` to be boolean wires summing to `1`.
`conds.length + 1` constraints, 0 allocations. Guards `conds.length ≤ PrimeField.modulus F` so
`p + 1` ones cannot wrap to `1 mod p`, guaranteeing exact one-hotness. -/
def assertOneHotStrict (conds : List (Lin F)) : Circuit F H Unit := scope "assertOneHotStrict" do
  guard (conds.length ≤ PrimeField.modulus F)
    s!"assertOneHotStrict: {conds.length} selectors exceeds field modulus {PrimeField.modulus F}"
  assertListBool conds
  assertEq (Lin.sum conds) 1 "sum of one-hot selectors = 1"

/-- Tail-accumulating inner product `acc + Σ (c, v) ∈ cases, c * v`.
Allocates a fresh output variable in the final constraint when `cases` is non-empty, preventing
`Lin` tree growth downstream without any extra constraints. -/
@[specialize] def caseSelectAux (acc : Lin F) : List (Lin F × Lin F) → Circuit F H (Lin F)
  | [] => pure acc
  | [(c, v)] => do
    let r ← alloc fun _ env => acc.eval env + c.eval env * v.eval env
    enforce c v (r - acc) "c * v = r - acc"
    pure r
  | (c, v) :: rest => do
    let t ← mul c v
    caseSelectAux (acc + t) rest

/-- Weighted selector `Σ (c, v) ∈ cases, c * v`. `cases.length` constraints, `cases.length`
allocations (0 for empty list). When `cases` is one-hot (exactly one `cⱼ = 1` and all other
`cᵢ = 0`), returns `vⱼ`; when all `cᵢ = 0`, returns `0`. Output is a single variable when
`cases` is non-empty. -/
@[specialize] def caseSelect (cases : List (Lin F × Lin F)) : Circuit F H (Lin F) :=
  scope "caseSelect" (caseSelectAux 0 cases)

/-- Vector-shaped variant of `caseSelect`. -/
@[specialize] def caseSelectVec {k : Nat} (cases : Vector (Lin F × Lin F) k) : Circuit F H (Lin F) :=
  caseSelect cases.toList

/-- One-hot selector saving 1 constraint for non-empty `cases` (`cases.length - 1` constraints,
`cases.length - 1` allocations). Assumes `Σ cᵢ = 1`; computes `v₀ + Σᵢ≥₁ cᵢ · (vᵢ - v₀)`. -/
@[specialize] def caseSelectOneHot : List (Lin F × Lin F) → Circuit F H (Lin F)
  | [] => scope "caseSelectOneHot" (pure 0)
  | (_, v0) :: rest =>
    scope "caseSelectOneHot" (caseSelectAux v0 (rest.map fun (c, v) => (c, v - v0)))

/-- Vector-shaped variant of `caseSelectOneHot`. -/
@[specialize] def caseSelectOneHotVec {k : Nat} (cases : Vector (Lin F × Lin F) k) : Circuit F H (Lin F) :=
  caseSelectOneHot cases.toList

end Lurk
