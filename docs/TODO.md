# To do

Things to do and things to consider, in no fixed commitment. The design notes in `docs/` record
what has been decided; this file records what has not been done yet. Nothing here is started unless
it says so.

Items marked **(Matej)** were raised by Matej on 2026-11-19. The rest were added while writing this
file, mostly from the gaps the proof of concept left open (see `docs/poc-results.md`).

When an item is finished, delete it here and record any decision it produced in `docs/decisions.md`
(and note it in `docs/log.md`).

## Suggested order

This is a proposal, not an agreement. (Items B1–B8, C1–C9, D1–D4, E1–E8, F1–F4, F5a, and F6 are
complete; see [compressed-snark-design.md](compressed-snark-design.md),
[audit-2026-11-23.md](audit-2026-11-23.md), [audit-2026-11-24.md](audit-2026-11-24.md),
[audit-2026-11-26.md](audit-2026-11-26.md), and [benchmarks.md](benchmarks.md).)

1. Proof suite modernization and automation (`G1` → `G2a`/`G2b`/`G2c`/`G2d` → `G3`; see
   [proof-modernization-design.md](proof-modernization-design.md) and `D85`–`D88`).
2. Optional probabilistic cryptographic soundness modelling (`E9`), and optional further VM
   step-count reductions (`F5` uncurrying / continuation fusion).

## G. Proof suite modernization and automation ([proof-modernization-design.md](proof-modernization-design.md))

- **G1. Wave 1 — Core foundations, `CircuitWP`, `LawfulShape`, `SymM`, & `@[grind]` API (`D85`–`D87`):**
  change `TranscriptField` to take `[PrimeField F]` as a parameter (eliminating the `PrimeField` /
  `FieldModel` diamond), register `FieldModel.charP` as an instance in `Field.lean`, generalize
  `Lin.auxBelow_compact` to `[PrimeField F]` + tag `Lin.eval_compact` with `@[lurk_circuit, grind =]`,
  build the 4-mode `Std.WP.WPMonad (Circuit F H)` (`CMode`, `RelocVerified`, `@[spec]` lifters,
  `LawfulShape`, `register_sym_simp lurk_sym_simp`, `Sym.liftLets`), add `@[grind hom]` /
  `@[grind hom_pred]` / `bv_normalize` / `Nova/ArrayLemmas.lean` sets, and factor
  `Lurk/Util/Parallel.lean` + `LurkProofs/Util/Parallel.lean`.
- **G2a. Wave 2a — Single-pass gadget verification & `Causality/*` retirement (`D85`, `D86`):**
  migrate `PublicInput.lean` and all `Gadgets/*.lean` to single-pass `cwp_to_relocVerified` +
  `vcgen` + `grind` + generic `LawfulShape` assertions/muxes, and retire
  `Causality/{Helpers,Basic..NovaAugmented}.lean` and `Causality.lean`.
- **G2b. Wave 2b — Proof-side `FlatCurveModel` & `SymM` / loop `vcgen` (`D86`–`D88`):**
  introduce `FlatCurveModel` (plus shared 4-limb Montgomery/`sqrt` proof models), unify `accumChunk`
  and `accumPrepackedChunk` in `Curve/MSM.lean`, replace `Id.run do` body copy-pastes and
  `maxRecDepth 20000`/`8000` overrides using `mvcgen`/range invariants, `Sym.liftLets`, and
  `bv_normalize` (never `bv_decide`), and collapse Vesta mirrors across `PastaField`, `Field/Sqrt`,
  `Curve/Pasta`, and `Curve/MSM`.
- **G2c. Wave 2c — `(wLen, eLen)` `LawfulCommitmentCurve` & Nova `Except` `vcgen` (`D86`–`D88`):**
  extract `initTranscript` helpers in `Lurk/Nova/{IPA,RelaxedNIFS,Spartan}.lean`, unify Pallas/Vesta
  and unpadded/padded (`RG-158`) protocol proofs via `LawfulCommitmentCurve`, replace 15-deep
  `Except String` `by_cases` pyramids and flat `∧`-chains with `vcgen` + named `Prop` `structure`s,
  and reuse `Util/Parallel.lean` across `Nova/*`.
- **G2d. Wave 2d — Verified `PointerStep`, `PoseidonPort` WP, & `BigStep` omni-WP (`D85`, `D86`, `D88`):**
  verify `Lurk/VM/PointerStep.lean` (`ptrStep`, `prepareTrace` → `ExactHonestStep`) via `vcgen`,
  add `@[grind]` `QuerySub` / `Tag` / `mkPair` rules in `VM/Collision.lean`, equip `Lang/BigStep.lean`
  with `Std.WP.WP` omni-semantics + canonical `cek_steps_terminal_has_val`, migrate
  `VM/{CircuitGadgets,StepOps,StepRules,StepSoundness}.lean` to `PoseidonPort` coprocessor `@[spec]`s
  + single-pass `vcgen` (removing gate-scraping and `maxHeartbeats 4800000`), and retire
  `Causality/VMGadgets.lean`.
- **G3. Wave 3 — End-to-end claim-matrix unification & final cleanup (`D85`, `D88`):**
  update `Nova/Augmented.lean`, delete `RelocMode` (`1,834L`) in `VM/NovaComposition.lean`, collapse
  the 32 IVC + `CompressedSNARK` claim theorems in `VM/{NovaComposition,CompressedComposition}.lean`
  into 4 master theorems via `lurkStepCircuit` ↔ `lurkMultiStepCircuit 1`, `ClaimTarget`, and
  `ValidNovaGenerators pp`, clean up `proofs/LurkProofs.lean`, and verify zero runtime benchmark
  regression and clean `#print axioms`.

## E. The rest of the proving stack

- **E9. Probabilistic / game-based cryptographic soundness modelling (Matej, D60):** explore
  modelling Poseidon collision resistance, Fiat-Shamir random-oracle reductions, Schwartz-Zippel
  sumcheck bounds, IPA rewinding-tree extraction, and Pedersen binding/hiding games using probability
  monads in `proofs/` on top of the finite-query collision-extraction and algebraic extraction proofs
  (`RG-138`, `RG-143`, `RG-144`, `D82`).

## F. Optional further VM step-count levers (high-water mark: [benchmarks.md](benchmarks.md))

- **F5 (optional follow-ups after `F5a` 4-hop lookup `RG-116`):**
  Multi-arg AST uncurrying (would revisit `D55`) or continuation push/pop fusion if further step
  reduction beyond `F5a` (`668 → 535` steps, `-19.9%`) is desired. Measure any change against
  `lake exe bench lurk` and preserve all `proofs/` theorems (`R4`).
