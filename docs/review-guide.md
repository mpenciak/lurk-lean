# Review guide

A per-commit checklist of the top-level items that warrant human verification and validation
(decision [D15](decisions.md#d15-every-commit-comes-with-a-review-guide-decided-2026-11-20)).

Because agents write most of the implementation and reviewing thousands of lines of code is not
feasible, each commit records a short list of the highest-leverage items to inspect:

- **Top-level specifications** — both in prose (`docs/`) and in Lean (`Spec`s, theorem statements,
  preconditions/assumptions, trusted boundaries, and especially ZK circuit specifications).
- **Design choices and trade-offs** — new or revised decisions and unreviewed implementation choices
  (`I` entries).
- **Library structure and infrastructure** — package/module layout, public APIs, typeclass
  boundaries, build/CI configuration, and `@[extern]` primitives.
- **Other correctness-critical items** — subtle soundness boundaries, known gaps, or non-obvious
  assumptions.

## Conventions

- Entries are tagged sequentially (`RG-1`, `RG-2`, …; numbers are never reused) and ordered
  **newest first**.
- Each commit includes a `Review-Guide: RG-<n>` trailer in its commit message so commits and entries
  cross-reference cleanly.
- Point directly to the exact files, declarations, or doc entries to check, and explain briefly what
  to verify. Skip routine boilerplate and tactic-level proof bodies.

---

## [RG-1] Add per-commit review guide requirement and documentation (2026-11-20)

- **Review-guide process and conventions** (`AGENTS.md`, "Review guide" section; `docs/review-guide.md`):
  Verify that the tagging scheme (`RG-<n>` headings paired with `Review-Guide: RG-<n>` commit
  trailers), newest-first ordering, priority categories, and response-blurb instructions match how
  you want to review agent commits.
- **Decision record** (`docs/decisions.md`, D15): Verify that D15 accurately captures the scope,
  rationale, and rejected alternatives for the review guide practice.
