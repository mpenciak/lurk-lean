# Writing and verifying a circuit gadget

A practical guide to building, testing, profiling, and formally verifying R1CS gadgets in
(mini) Lurk 2.0. Every API named below lives in `Lurk/Circuit/` (runtime) or `proofs/LurkProofs/`
(verification).

## 1. Package split and core rules

- **Runtime package (`Lurk/`) has zero dependencies and must never import Mathlib** (D4).
  Gadgets are generic over `[PrimeField F]` (`Lurk/Field/Basic.lean`), which exposes only
  operations and no laws, and polymorphic in the advice type `H` unless they request a capability
  class (D6).
- **Proofs package (`proofs/LurkProofs/`)** imports `Lurk` and Mathlib. Specs and proofs are
  stated over `[FieldModel F]` (`proofs/LurkProofs/Field.lean`), a Mathlib `Field` equipped with
  canonical `toNat` and prime `modulus` laws that automatically instantiates `PrimeField F`.
- **Uniform circuit shape (D7)**: `Circuit F H α` builds a static `List (Op F H)` without ever
  seeing witness values. Control flow (`if`, loops, recursion) may branch only on compile-time
  parameters (such as bit-width `k`, round counts, or sponge cursor `pos`), never on wire values.
- **Lean `module` encapsulation**: keep internal representations and proof-carrying builders in a
  plain `public section` (without `@[expose]`) and expose a minimal `public theorem` equational API
  (`output_*`, `ops_*`, `size_*`) so downstream modules and linters never unfold internal `run` or
  `Array` accumulator steps during `whnf`.
- **Compile-time parameter guards (`PrimeField.modulus`, `guard`, `Op.fail`, D16)**: validate static
  soundness preconditions (such as `2 ^ k ≤ PrimeField.modulus F`, `bound ≤ PrimeField.modulus F`,
  non-zero limb moduli) with `guard cond msg` at circuit build time instead of relying solely on
  proof hypotheses. Compiling a failing `guard` (`Op.fail`) returns `.error msg`, and its
  `ConstraintsHold` semantics is `False`. Prefer canonical parameterless forms (`toBitsCanonical`)
  over passing free modulus/bound integers.
- **Safe defaults & naming (`D19`, `AUD-15`)**: default names must enforce their full invariants
  (`uncons` takes a hash gadget and enforces `p.tag = consTag`; `divChecked`, `lessThanChecked`,
  `assertOneHotStrict` check their preconditions). Mark variants that skip checks or use test-only
  hashes explicitly with `Unchecked` or `Toy` (`unconsUnchecked`, `divUnchecked`, `lessThanUnchecked`,
  `unconsCheckedToy`).
- **Central domain tags & SAFE `Transcript` (`D18`)**: register all protocol separators and hash
  tags in `Lurk/Gadgets/DomainTag.lean` (never pass ad-hoc raw tag literals), initialize Fiat-Shamir
  transcripts with SAFE static I/O-pattern binding (`Transcript.initPattern` / `initPatternLin`), and
  absorb an explicit `ppDigest` first when binding challenges to public parameters (`I16`).

## 2. Building a gadget

### Wires and free linear operations

A circuit wire has type `Lin F` (`Lurk/Circuit/Lin.lean`), an expression tree over `Var` (`.pub i`
or `.aux i`) and field constants. Additions (`+`), subtractions (`-`), negations (`-x`), scalar
multiplications (`Lin.scale c x`), constants (`0`, `1`, `.const c`, `(n : Lin F)`), and linear
combinators (`Lin.sum`, `Lin.dot`, `Lin.comb`, `Lin.sumVec`, `Lin.dotVec`) cost **zero
constraints and zero allocations**.

### Tandem style vs. hand-written hints (D10)

Every gadget owns both its constraints and its witness generation (R2):

1. **Tandem style**: allocate the output wire with the direct formula and enforce the matching
   rank-1 constraint `a * b = c` in one gadget (`mul`, `select`, `boolOr`, `boolXor`):
   ```lean
   def mul [PrimeField F] (x y : Lin F) : Circuit F H (Lin F) := do
     let z ← alloc fun _ env => x.eval env * y.eval env
     enforce x y z
     pure z
   ```
2. **By-hand hints**: allocate non-deterministic witness wire(s) with `alloc` or `allocN` (when
   one lookup produces several wires, e.g. bit decomposition or hash preimages) and constrain them
   separately (`isZero`, `assertNotZero`, `toBits`, `uncons`):
   ```lean
   def assertNotZero [PrimeField F] (x : Lin F) (label : String := "x * inv = 1") :
       Circuit F H Unit := scope "assertNotZero" do
     let inv ← alloc fun _ env => (x.eval env)⁻¹
     enforce x inv 1 label
   ```
3. **Total generators**: witness closures have type `H → Env F → F` (or `Vector F k`) and are
   total (D13). `PrimeField` requires `0⁻¹ = 0`; when advice lookup fails (e.g. missing hash
   preimage), return a default value such as zeros so the checker reports the unsatisfied
   constraint.
4. **Typed advice (D6)**: if a gadget needs prover-side data that cannot be computed from earlier
   wires (such as a hash preimage store), request it via a capability class (like
   `HasConsPreimage H F` in `Lurk/Gadgets/Cons.lean`) rather than fixing `H` to a concrete type.
   Gadgets that need no advice stay polymorphic in `{H : Type}`.

### Scopes, labels, and collection combinators

- Wrap every reusable gadget in `scope "myGadget" do ...` and pass descriptive labels to
  `enforce` (e.g. `"x * inv = 1 - b"`). Sibling scopes with the same name are automatically
  numbered apart (`isZero`, `isZero[1]`) for failure diagnostics and per-scope metrics (D11, I9).
- Prefer the structurally recursive collection combinators in `Lurk/Circuit/Basic.lean` over raw
  `for ... in` loops whenever the loop will be verified:
  - `Circuit.forList` / `Circuit.forVec` / `Circuit.forFin`: run a `Unit` gadget on each element.
  - `Circuit.mapList` / `Circuit.mapVec`: map a gadget over a list/vector, preserving length.
  - `Circuit.foldList` / `Circuit.foldVec` / `Circuit.foldFin`: thread an accumulator across steps.

  `Lurk/Circuit/Semantics.lean` and `proofs/LurkProofs/Tactics/Causality.lean` provide lifting
  lemmas for these combinators, avoiding manual `*Aux` recursion and index-offset arithmetic:
  - Elementwise `forVec` / `forList` loops lift cleanly via `constraintsHold_forVec_get`,
    `constraintsHold_forVec_of_honest`, `constraintsHold_forList_mem`, and
    `constraintsHold_forList_of_honest`; when zero-allocation loops precede later steps, rewrite
    their allocation count with `size_forList_of_zero`, `size_forVec_of_zero`, or
    `size_forFin_of_zero`, and prove causality in a few lines with `opsCausal_forVec` /
    `opsCausal_forList`.
  - `foldVec` (`foldVec_sound` / `foldVec_complete`) matches `List.foldl` specifications naturally.
    Because `foldList_sound` exposes membership `x ∈ xs` without prefix indices, zip parallel inputs
    via `Vector.ofFn` before folding (as in `merkleRootWith`), bridge index-based specs with a
    small `List.take`/prefix lemma, and instantiate `P := fun _ _ => True` in `foldVec_complete`
    when completeness relies only on static inputs.
  - `mapVec` lifts soundness/completeness via `output_mapVec_get` and
    `constraintsHold_mapVec_of_honest`, and `opsCausal_mapVec` proves `OpsCausal` directly.

### Compositional `*With` parameterization (D12, R4)

When a gadget calls a non-trivial child gadget (such as `isZero`, a hash/permutation, or curve
addition), expose a `*With` variant taking the child gadget as a parameter, alongside a default
wrapper:
```lean
def isEqualWith (isZero' : Lin F → Circuit F H (Lin F)) (xy : Lin F × Lin F) :
    Circuit F H (Lin F) :=
  scope "isEqual" (isZero' (xy.1 - xy.2))

def isEqual (x y : Lin F) : Circuit F H (Lin F) := isEqualWith isZero (x, y)
```
The parent's verification theorem depends only on the child's `Spec`, never on its internal
constraints. Any optimized child implementing the same `Spec` plugs in with zero new parent
proofs (`Lurk/Gadgets/Cons.lean`, `Curve.lean`, `NovaFold.lean`, `Transcript.lean`).

## 3. Controlling `Lin` tree blow-up (D9, B8)

Because `Lin F` is an expression tree, repeatedly mixing the same wires through linear layers
without allocating (for example, the non-S-box lanes across Poseidon's 56 partial rounds) can grow
`Lin.size` exponentially even when the normalized sparse row has only `O(r)` non-zero entries.

Three complementary tools manage this:

1. **`Lin.compact` / `Lin.compactIfLarge`** (`Lurk/Circuit/Lin.lean`): pure, **zero-constraint,
   zero-allocation** normalization that merges duplicate variables and drops zeros, keeping
   `Lin.size` proportional to `nnz`. Use this when minimizing constraint count. In proofs,
   `Lin.eval_compact` (`@[simp]` in `proofs/LurkProofs/Compiler.lean`) makes compaction invisible.
2. **`materialize` / `materializeIfLarge`** (`Lurk/Circuit/Basic.lean`): allocates one fresh
   auxiliary variable constrained by `enforce x 1 v` (1 constraint, 1 allocation). Use this when a
   dense linear combination is reused across many constraints and reducing total `nnz` is worth one
   constraint.
3. **Diagnostics (`Lurk/Circuit/Check.lean`)**: `Compiled.report` prints per-scope `constraints`,
   `allocs`, `nnz A/B/C`, and `lin nodes`, and automatically appends a `BlowupWarning` for any
   scope whose own `linNodes ≥ 64` and `linNodes > 4 * max 1 nnz`. Assert
   `compiled.blowupWarnings.isEmpty` in runtime tests to catch regressions.

## 4. Specifying a gadget: `Shape`, `Spec`, and `AssertSpec`

### Choosing a `Shape` (`Lurk/Circuit/Spec.lean`)

A `Shape (T : Type → Type)` container holds `Lin F` in a circuit and `F` in its specification,
linked by `evalShape env : T (Lin F) → T F`.

- **Built-in shapes**: `Single` (`α`), `Const X`, `UnitShape` (`Unit`), `Both S T` (`S α × T α`),
  `Pair` (`α × α`), `Triple S T U`, `Quad S T U V`, `Vec k` (`Vector α k`), `VecOf S k`,
  `ListOf S`, `ArrayOf S`.
- **Custom shapes**: for domain types (e.g. `Ptr`, `CurvePoint`, `RelaxedR1CSInstance`,
  `TranscriptState`), define a structure polymorphic in `α : Type`, give it a `Shape` instance,
  and add a `@[simp]` `evalShape_*` lemma:
  ```lean
  structure Ptr (α : Type) where
    tag : α
    hash : α

  instance : Shape Ptr := ⟨fun f p => ⟨f p.tag, f p.hash⟩⟩

  @[simp] theorem evalShape_ptr {F : Type} [PrimeField F] (env : Env F) (p : Ptr (Lin F)) :
      evalShape (In := Ptr) env p = ⟨p.tag.eval env, p.hash.eval env⟩ := rfl
  ```

### Value-returning gadgets: `Spec` and spec-first dot notation

A `Spec F H In Out` has three fields:
- `pre : In F → Prop` (default `True`): assumed by **both** `Sound` and `Complete` (e.g. booleanity
  of a selector bit `cond = 0 ∨ cond = 1`, or `onCurve b p`).
- `advice : H → In F → Prop` (default `True`): assumed by **`Complete` only**, never by `Sound`.
- `post : In F → Out F → Prop`: guaranteed by `Sound` for arbitrary (possibly malicious) witnesses.

For deterministic functional gadgets, use `Spec.ofFun f (pre := ...) (advice := ...)`.

**Spec-first dot notation (C3)**: write `mySpec.Sound main`, `mySpec.Complete main`, and
`mySpec.Implements main` rather than `Implements main mySpec`. Putting the spec first lets Lean
infer `In` and `Out` before elaborating `main`, so curried multi-argument gadgets need no wrapper:
```lean
def selectSpec : Spec F H (Triple Single Single Single) Single where
  pre := fun (c, _, _) => c = 0 ∨ c = 1
  post := fun (c, a, b) r => r = if c = 0 then b else a

theorem select_implements : selectSpec.Implements fun (c, a, b) => select c a b := ...
```

### Assertion gadgets: `AssertSpec`

For `Unit`-returning assertion gadgets (`assertEq`, `assertBool`, `assertNotZero`, `assertTag`,
`assertPtrEq`, `assertVecBool`, `assertOnCurve`, `assertLessThanConst`,
`assertLimbsLessThanConst`, `assertLimbsCanonical`), **do not** put the enforced property in
`Spec.pre` (that makes `Sound` vacuous: `P x → ConstraintsHold → P x`). Instead, use
`AssertSpec F H In` (`AssertSpec.ofProp`):
- `AssertSpec.Sound`: assumes `pre` alone and concludes `prop`.
- `AssertSpec.Complete`: assumes `pre`, `prop`, and `advice`, and concludes `ConstraintsHold`.
- `AssertSpec.toSpec`: embeds an `AssertSpec` into a `Spec F H In UnitShape` if needed.

### Soundness boundary rule of thumb

Ask: *"What if a malicious prover supplies an invalid input or bogus advice?"*
- Anything the gadget **checks** via constraints (equality, booleanity, `x ≠ 0`, `p.tag = consTag`,
  `x < bound`, `onCurve p`, `r = bitsValue rBits`) must **not** be in `pre`. For assertion gadgets
  put it in `AssertSpec.prop`; for value-returning gadgets that also check their input (such as
  `toBitsStrict`, `unconsChecked`, `novaFoldStrict`), put it in `Spec.advice` (completeness-only)
  and prove it in `post` so `Sound` holds unconditionally.
- Anything the gadget **relies on the caller** to have already constrained (such as booleanity of
  `cond` in `select`, or `2 ^ k ≤ FieldModel.modulus F` in `toBits_implements_canonical`) belongs
  in `pre` or a theorem hypothesis.

## 5. Proving correctness in `proofs/`

### Opening and closing proofs with `Tactics.lean`

Import `LurkProofs.Tactics` (which imports `LurkProofs.Field`). The dedicated `@[lurk_circuit]`
simp set avoids touching the global simp set:

- `circuit_simp [defs...]`: simplify with `@[lurk_circuit]` plus listed definitions.
- `circuit_sound [defs...]` / `circuit_complete [defs...]`: introduce standard variables
  (`n env x hpre hc` / `n h env x hpre hadv hh`) and simplify.
- `circuit_sound! [defs...]` / `circuit_complete! [defs...]` / `circuit_grind [defs...]`: simplify
  and close field/R1CS goals via `grind` (handles `isZero`, `mul`, `select`, `boolXor`, `sbox`,
  and many algebraic curve identities in one line).
- For compositional proofs, apply child specs directly via `hs.apply hpre hc` and
  `hc.apply hpre hadv hh` (or `AssertSpec.Sound.apply` / `AssertSpec.Complete.apply`), and use
  `Sound.comp` / `Complete.comp` / `Implements.comp` or `Circuit.forVec`/`mapVec`/`foldVec`
  lifting lemmas for loops.

### Bridging to executable witness generation and `R1CS.isSat`

`Sound` and `Complete` reason over the operation list `List (Op F H)`. Two proof modules close the
gap to the compiled R1CS artifact:

- **Causal witness generation and `Verified` bundles (`proofs/LurkProofs/Witness.lean`, B4,
  AUD-8)**: prove `GadgetCausal` (in `proofs/LurkProofs/Causality/<Module>.lean`) showing each
  `alloc`/`allocN` generator reads only `pub` and earlier `aux < cur`, and package `Implements` +
  `GadgetCausal` into `Verified main S` (`S.Verified main`) or `A.Verified main`. Then
  `Compiled.witgen_honest_of_extract` / `compileOps_witgen_honest` guarantees executable
  `Compiled.witgen` produces an `Honest` assignment.
- **Compiled R1CS equivalence (`proofs/LurkProofs/Compiler.lean`, B5)**: `Row.eval_toRow`,
  `compileOps_isSat_iff_constraintsHold`, `Verified.compile_{sound,complete}_isSat`,
  `AssertSpec.Verified.compile_{sound,complete}_isSat`, `Circuit.compile_{sound,complete}_isSat`,
  and `AssertSpec.compile_{sound,complete}_isSat` lift `Verified` / `Sound` / `Complete` directly
  to the compiled sparse matrices `R1CS.isSat` / `Compiled.isSat`.

## 6. Testing and pre-commit checklist

1. **Runtime tests** (`Tests/`): compile the gadget over `Pasta.PallasScalar` / `Pasta.VestaScalar`
   (`Lurk/Field/Reference.lean`), test happy paths, edge cases (zero, infinity, boundary bits),
   **forged witnesses** (`!compiled.shape.isSat ...`), missing advice, `compiled.blowupWarnings.isEmpty`,
   and print or check constraint/`linNodes` counts via `Compiled.report`.
2. **Fast iteration (`lean-beam` default)**: use `lean-beam` (MCP tools `lean_update`/`lean_goals`/
   `lean_run_at`/`lean_sync`/`lean_save`/`lean_refresh`, or the CLI wrapper `elan run v4.36.0 lean-beam`)
   as the mandatory default inner-loop for editing, tactic probing, and profiling (`--profile`). For
   multi-module edits, checkpoint upstream changes with `lean_save` and reload downstream files via
   `lean_refresh` + `lean_sync`. Do **not** run repeated batch `lake build`s or cold
   `lake env lean --stdin` / scratch-file probes while iterating; call `lean_drop_workspace` (or stop
   CLI daemons) only before the final pre-commit `lake build --wfail`.
3. **Final verification**:
   - Zero `Mathlib` imports anywhere in `Lurk/` (D4).
   - `lake build --wfail` and `lake test` pass with zero warnings.
   - `cd proofs && lake build --wfail` passes with zero `sorry` / `admit` and zero warnings.
   - `#print axioms` on every top-level theorem shows only standard Lean axioms
     (`[propext, Classical.choice, Quot.sound]`).
   - Record a review-guide entry (`RG-<n>`) in `docs/review-guide.md` highlighting top-level specs,
     preconditions, soundness boundaries, and any new `I` choices (D15).
