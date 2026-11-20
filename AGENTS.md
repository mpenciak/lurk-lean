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
   - `docs/prior-art.md`: surveyed external projects (read when relevant).
3. `docs/TODO.md`: the list of work that is planned or under consideration. Add to it when new work
   comes up, and delete an item when it is finished.

Respect the status of each entry in `docs/`. A **Decided** entry is settled: follow it, and do
not reopen it unless you have a reason that was not considered. A **Proposed** entry is a
recommendation that Matej has not confirmed: do not build on it as if it were settled. An
**Implemented, not reviewed** entry is a choice you or an earlier agent made while writing code: it
is in the code but Matej has not confirmed it. An **Open** entry has no answer yet.

## Build and test

- Runtime package (repository root): `lake build`, then `lake test`.
- Proofs package: `cd proofs && lake build`. The first build needs `lake exe cache get` to download
  Mathlib's build cache.

The runtime package must not import Mathlib or depend on any package. Proofs go in `proofs/`.

## Git commits

Keep a clean git history with small, focused commits separated by concern:

- Make one logical change per commit. Do not bundle unrelated edits, refactors, documentation
  updates, or features together.
- Keep the repository building and passing tests at every commit (`lake build` and `lake test`
  for the runtime; `cd proofs && lake build` for proofs).
- Write a clear, concise imperative subject line (for example, `Add bit-decomposition gadget`) and
  add a body explaining why when the change is not self-evident.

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
- Summary of current state and code layout: `docs/README.md` ("Where things stand").
- Planned work and backlog items: `docs/TODO.md`.
- Session-by-session history of design changes: `docs/log.md`.

How to write an entry:

- Record the decision, the reason for it and the alternatives that were rejected. The reason is what a
  later reader most needs.
- Keep entries at the level of design. Do not restate what the code already says.
- Give each entry a status and a date. Use absolute dates.
- Keep the existing numbering (D for decisions, R for requirements, P for proposals, I for choices
  made while implementing, Q for open questions) so that entries can be cited. Never reuse a number.
- When you make a design choice while writing code, record it as an `I` entry in
  `docs/open-questions.md` and tell Matej. When a proposal or `I` entry is confirmed, move it to
  `docs/decisions.md` with a new `D` number and note the old `P` or `I` number.
- Add one line to `docs/log.md` for each session that changed the design.
- Write for a reader who was not in the conversation. Use full sentences and define any term you
  introduce.

Do not create other planning or design documents outside `docs/`. Design context belongs in `docs/`.
