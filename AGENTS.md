# Instructions for agents

## Before you start

Read `PROJECT.md` and the design notes in `docs/` in full:

1. `PROJECT.md`: what we are building and the fixed constraints (Lean, Nova, the Pallas/Vesta cycle).
2. `docs/`: the design notes, split by topic:
   - `docs/README.md`: overview, entry statuses, and current state.
   - `docs/requirements.md`: settled requirements (`R`).
   - `docs/decisions.md`: confirmed design decisions (`D`).
   - `docs/open-questions.md`: proposals (`P`), unreviewed implementation choices (`I`), and open
     questions (`Q`).
   - `docs/poc-results.md`: proof-of-concept results, lessons learned, and remaining gaps.
   - `docs/proof-modernization-design.md`: authoritative proof-automation architecture (`D85`–`D88`,
     `Std.WP`/`vcgen`, `@[grind]`, `SymM`, proof-side curve/Nova/VM models).
   - `docs/prior-art.md`: surveyed external projects (read when relevant).
   - `docs/review-guide.md`: per-commit human review guides (`RG` entries; check the latest tag
     before committing).
3. `docs/TODO.md`: the list of work that is planned or under consideration. Add to it when new work
   comes up, and delete an item when it is finished.

Respect the status of each entry in `docs/`. A **Decided** entry is settled: follow it, and do
not reopen it unless you have a reason that was not considered. A **Proposed** entry is a
recommendation that Matej has not confirmed: do not build on it as if it were settled. An
**Implemented, not reviewed** entry is a choice you or an earlier agent made while writing code: it
is in the code but Matej has not confirmed it. An **Open** entry has no answer yet.

## Build and test

- **Default inner-loop workflow (`lean-beam`)**: load the `lean-beam` skill and use its MCP tools
  (`lean_update`, `lean_goals`, `lean_run_at`, `lean_hover`, `lean_sync`, `lean_save`, `lean_refresh`)—or
  the installed CLI wrapper (`elan run v4.36.0 lean-beam ...`) when MCP tools are not wired in—as the
  default workflow for all Lean editing, tactic probing, profiling (`--profile`), and error checking.
  For multi-module changes, run `lean_save` on edited upstream modules and then `lean_refresh` +
  `lean_sync` on downstream importers. Do **not** run repeated batch `lake build`s or cold
  `lake env lean --stdin` / scratch-file probes during inner-loop iteration (cold processes reload
  Mathlib and stall).
- **Final pre-commit verification only**: call `lean_drop_workspace` on affected workspace(s) (or
  stop any CLI `lean-beam` daemon and verify cleanup), then run `lake build --wfail && lake test`
  (runtime package at repository root) and `cd proofs && lake build --wfail` (proofs package; first
  build needs `lake exe cache get` to fetch Mathlib's cache).
- **Lean `module` encapsulation**: keep internal or proof-carrying structures whose reduction causes
  `whnf` or elaboration blow-ups (such as `Circuit`'s `Array` accumulator and `wf` field) in a
  plain `public section` (without `@[expose]`) and expose only a minimal `public theorem` equational
  API, expanding it only when a downstream module genuinely needs another lemma.

The runtime package must not import Mathlib or depend on any package. Proofs go in `proofs/`.

## Proof authoring guidelines (Modern Lean `v4.36.0` infrastructure)

All new and refactored proofs in `proofs/LurkProofs/` must follow `docs/proof-modernization-design.md`
and `D85`–`D88`:

### 1. Proof quality bar (short, declarative, subtractive)

- Optimize for **short, readable, refactor-resilient** proofs that reason at specification boundaries
  rather than stepping through low-level wire offsets or tactic scripts.
- **Subtractive refactoring**: when migrating or refactoring a proof, **replace and delete** old proof
  bodies (deriving any legacy public theorem names as 1-line projections). Never stack a new
  abstraction on top of an old proof; treat growing proof LOC during a refactor as a red flag.
- **Trusted boundary & resource hygiene (`D41`, `D86`)**: zero `sorry`, `admit`, `native_decide`,
  **`bv_decide`** (introduces `Lean.ofReduceBool`, violating `D41`), custom `axiom`,
  `set_option maxHeartbeats`, or `set_option maxRecDepth` overrides. `#print axioms` on every public
  theorem must contain **only** `[propext, Classical.choice, Quot.sound]`.

### 2. Circuit verification (`CircuitWP`, `Shape`, `Tactics/Sym`, `D85`)

- **Single-pass `RelocVerified`**: prove `Spec.RelocVerified` / `AssertSpec.RelocVerified` in one
  pass via `cwp_to_relocVerified` / `cwp_to_assert_relocVerified` + `vcgen` / `circuit_verify` +
  `grind` (`CircuitWP.lean`, `Tactics/Sym.lean`), deriving `.verified` / `.sound` / `.complete` /
  `.causal` as 1-line projections. Use `cwp_to_verified` only for non-relocatable circuits that
  reference `pubInput`.
- **Five mandatory `Std.WP` + `vcgen` rules**:
  1. Set `set_option experimental.vcgen true` in every file calling `vcgen`.
  2. `open scoped Std.WP`, and always qualify **`Std.WP.Triple`** and **`Std.WP.EStackEnd`** inside
     `namespace Lurk` (to avoid colliding with the 3-wire `Lurk.Triple` shape).
  3. Keep mode types (`CMode`, `VMMode`) as top-level `inductive`s (never local `let` bindings).
  4. **Never pass `Std.WP.WP.wp` to unrestricted `simp`** (`WP.trans_apply_eq` loops); unfold at
     entry boundaries via `dsimp only [Std.WP.WP.wp, cwp]` or targeted `rw [wp_circuit_eq]`.
  5. Keep `∧` and `∀ out m, n ≤ m → ...` at the **outer lattice head** of `@[spec]` preconditions
     (outside `match mode with`) so `vcgen` steps through deep `do`-blocks in $O(N)$ without
     wire-offset arithmetic.
- **Avoid mode-splitting anti-patterns**: **never** write repetitive `cases mode` /
  `| .sound | .complete | .causal` 4-way splits at every bind after `vcgen`. Factor mode-uniform
  `@[spec]` / helper lemmas and let `grind` (or `circuit_verify`) close VCs uniformly across modes.
- **Shapes & generic gadgets**: implement `LawfulShape` / `ShapeOps` (`Shape.lean`) and
  `LawfulPubShape` (following `lawfulPubShape_of_iso` in `PublicInput.lean`), and use generic
  `assertShapeEq`, `condAssertShapeEq`, and `selectShape` instead of per-record offset or mux proofs.
- **`SymM` DAG tactics (`Tactics/Sym.lean`)**: use `lurk_sym_simp`, `sym_lift_lets`, and
  `circuit_verify` for shared `let`-DAGs and straight-line coordinate arithmetic instead of
  `maxRecDepth`, `maxHeartbeats`, or `zeta := false`.

### 3. `@[grind]` & kernel-only `bv_normalize` (`D86`)

- **Prefer `grind`** over long `simp` / `rw` / `omega` / `ring` chains; when a domain lemma is
  missing, register a clean `@[grind]` rule at the defining module boundary rather than repeating
  tactic blocks.
- **Active `@[grind]` rule sets & solvers**:
  - **Fields & bounds (`Field.lean`)**: `FieldModel.instCharP` activates `Grind.Field` Gröbner-basis
    solving; `@[grind hom_pred] FieldModel.toNat_lt`, `toNat_{zero,one,natCast_of_lt}`, and
    `natCast_injective_of_lt` feed `cutsat`.
  - **Wires, booleans & transcripts**: `Lin.eval_*` / `Lin.wfBelow_*` / `Lin.noPub_*` (`Witness.lean`,
    `Compiler.lean`), `IsBool` / `bool_constraint_iff` / `isBool_mul_zero_of_sum_*`
    (`Gadgets/Basic.lean`, `Tactics.lean`), and `IOPattern.step{Absorb,AbsorbN}_mkAbsorb` /
    `stepSqueezeN_mkSqueeze` (`Gadgets/Transcript.lean`).
  - **Curve group homs (`Gadgets/CurveGroup.lean`)**:
    `toWeierstrassPoint_{inf,neg,add,double,scalarMulBits}` and `toWeierstrassPoint_injective`
    connect curve equations to `AddCommGroup`.
  - **Arrays & VM collisions**: `Lurk.Nova.ArrayLemmas` (`padPow2Zero_*`, `extract_padPow2Zero*`,
    `R1CSShape` padding bounds); `VM/Collision.lean` (`QuerySub`, `Ptr.ext`, `mkPair_inj_or_col`,
    `poseidonCommHash_inj_or_col`); `Lang/BigStep.lean` (`OracleExtends.{refl,trans}`,
    `CEK.step?_mono`, `BigStep.mono`).
- **`UInt64` & bitvectors**: use **kernel-only `bv_normalize`** together with
  `Init.Grind.Homo.UInt64` (`@[grind hom]`) — **never `bv_decide`**.
- **Large-modulus hygiene (`PastaField.lean`)**: keep `ZMod n` bridge lemmas parameterized by an
  opaque `n : ℕ` so `ring` / `simp` / `grind` never unfold 255-bit moduli (`Pasta.p`, `Pasta.q`) in
  `whnf`.

### 4. Proof-side curve, protocol & imperative models (`D87`, `D88`)

- **Proof-only unification (`D4`, `D87`)**: keep all curve/field/protocol unification models
  (`MontLimbs4Model` in `PastaField.lean`, `TonelliSqrtModel` in `Field/Sqrt.lean`,
  `FlatCurveModel` / `FlatXYZZModel` in `Curve/Model.lean`, `FlatMSMModel` in `Curve/MSM.lean`,
  and `(wLen, eLen)`-parameterized `LawfulCommitmentCurve` / `SatRelaxedAt` in
  `Nova/CommitmentModel.lean`) strictly in `proofs/LurkProofs/`. Never introduce polymorphic
  typeclasses into concrete hot loops in `Lurk/`.
- **`Except` provers/verifiers & transcripts**: verify `Except String` protocols with `Std.WP`
  `vcgen` (`except_eq_ok_of_triple_bot` with `eposts := ⊥` for completeness; `except_of_triple_top`
  with `eposts := ⊤` + named `Prop` spec `structure`s instead of positional `∧`-chains for
  soundness) and share pure `initTranscript` helpers across provers, verifiers, and theorem
  statements (`Lurk/Nova/{IPA,RelaxedNIFS,Spartan,CompressedSNARK}.lean`).
- **`Id.run do` loops & parallelism**: prove imperative loops using `Std.Do` / `Std.WP` range
  invariants (zero `__do_jp` references or copied loop bodies) and `Lurk.Util.Parallel` /
  `LurkProofs.Util.Parallel` (`parallelChunks_eq_seq`, `parallelChunkAll_eq_seq`,
  `parallelMap_eq_ofFn`).
- **Lurk VM & semantics**: verify pointer-machine execution via `VM/PointerStep.lean` (`PointerWP`
  `Except`/`Option` WP → `ExactHonestStep`), verify VM subcircuits through query-logged `VMMode` /
  semantic `PoseidonPort` coprocessor `@[scoped spec]`s in `VM/StepOps.lean` (never gate-scrape
  `Array (Op ...)` downstream), use `Lang/BigStep.lean`'s omni-WP and canonical
  `cek_steps_terminal_has_val`, and derive claim corollaries from the 4 master theorems over
  `ClaimTarget` / `ValidNovaGenerators` / `ValidNovaCompressionGenerators`
  (`VM/{NovaComposition,CompressedComposition}.lean`).

## Git commits

Keep a clean git history with small, focused commits separated by concern:

- Make one logical change per commit. Do not bundle unrelated edits, refactors, documentation
  updates, or features together.
- Keep the repository building and passing tests at every commit (`lake build` and `lake test`
  for the runtime; `cd proofs && lake build` for proofs).
- Write a clear, concise imperative subject line (for example, `Add bit-decomposition gadget`) and
  add a body explaining why when the change is not self-evident.
- Include a review guide entry in `docs/review-guide.md` and a `Review-Guide: RG-<n>` trailer in
  the commit message for every commit (see "Review guide" below).

## Review guide

Matej relies primarily on agents to implement this codebase and cannot read thousands of lines of
code per change, so every commit must come with a short **review guide** pointing out the top-level
items that your judgment suggests need human verification or validation (decision D15).

What to highlight (use judgment; not exhaustive, but these are the most crucial):

- **Top-level specifications**, both in prose (`docs/`) and in Lean (`Spec` definitions, theorem
  signatures, preconditions/assumptions, trusted boundaries/axioms, and especially ZK circuit
  specifications that govern correctness).
- **Designs and unreviewed choices**: new or modified design decisions, trade-offs, and `I` entries.
- **Library structure and infrastructure**: package/module layout, public APIs, typeclass
  boundaries, build/CI configuration, and `@[extern]` primitives.
- **Other high-leverage items**: subtle soundness boundaries, known gaps, or non-obvious
  assumptions that deserve human eyes.

What to leave out: routine boilerplate, mechanical refactors, and tactic-level proof scripts (point
to the theorem statement, its assumptions, and any axioms or gaps instead). For trivial commits, a
single bullet noting what (if anything) warrants a quick check is enough.

How to record and present it:

1. Prepend a new entry to `docs/review-guide.md` (newest first) using the next unused sequential
   tag (`RG-1`, `RG-2`, ...; never reuse a number):
   `## [RG-<n>] <commit subject> (<YYYY-MM-DD>)`.
2. Keep the list short and concrete: name the exact files, declarations, or doc entries to inspect
   and briefly state *what* to verify.
3. Add a `Review-Guide: RG-<n>` trailer to the commit message (include the `docs/review-guide.md`
   update in that same commit).
4. In your response to the user whenever you make commits, include a short **Review guide** blurb
   naming the `RG-<n>` tag(s), highlighting the key items for human review, and pointing to
   `docs/review-guide.md`.

## Keep `docs/` current

This project is design-led. The design notes in `docs/` are how context survives between sessions,
so updating them is part of the work and not an afterthought.

Update them in the same session whenever any of these happens:

- A design decision is made, changed or reversed.
- Matej states a goal, a requirement, a preference or a lesson from experience.
- A proposal is confirmed or rejected. Change its status and say why.
- An open question is answered, or a new one comes up.
- You learn something about an outside project or about Lean that affects the design.

Where entries go:

- Requirements (`R`): `docs/requirements.md`.
- Confirmed decisions (`D`): `docs/decisions.md`.
- Proposals (`P`), unreviewed implementation choices (`I`), open questions (`Q`), and answered
  questions: `docs/open-questions.md`.
- Proof-of-concept results, benchmarks, or gaps: `docs/poc-results.md`.
- Surveyed outside projects: `docs/prior-art.md`.
- Per-commit human review guides (`RG`): `docs/review-guide.md`.
- Summary of current state and code layout: `docs/README.md` ("Where things stand").
- Planned work and backlog items: `docs/TODO.md`.
- Session-by-session history of design changes: `docs/log.md`.

How to write an entry:

- Record the decision, the reason for it and the alternatives that were rejected. The reason is what a
  later reader most needs.
- Keep entries at the level of design. Do not restate what the code already says.
- Give each entry a status and a date. Use absolute dates.
- Keep the existing numbering (D for decisions, R for requirements, P for proposals, I for choices
  made while implementing, Q for open questions, RG for review guides) so that entries can be cited.
  Never reuse a number.
- When you make a design choice while writing code, record it as an `I` entry in
  `docs/open-questions.md` and tell Matej. When a proposal or `I` entry is confirmed, move it to
  `docs/decisions.md` with a new `D` number and note the old `P` or `I` number.
- Add one line to `docs/log.md` for each session that changed the design.
- Write for a reader who was not in the conversation. Use full sentences and define any term you
  introduce.

Do not create other planning or design documents outside `docs/`. Design context belongs in `docs/`.
