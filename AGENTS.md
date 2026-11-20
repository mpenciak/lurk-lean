# Instructions for agents

## Before you start

Read these two files in full:

1. `PROJECT.md`: what we are building and the fixed constraints (Lean, Nova, the Pallas/Vesta cycle).
2. `DESIGNS.md`: the design decisions made so far, the proposals awaiting confirmation and the open
   questions.

Then read `TODO.md`, the list of work that is planned or under consideration. Add to it when new
work comes up, and delete an item when it is finished.

Respect the status of each entry in `DESIGNS.md`. A **Decided** entry is settled: follow it, and do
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

## Keep `DESIGNS.md` current

This project is design-led. `DESIGNS.md` is how context survives between sessions, so updating it is
part of the work and not an afterthought.

Update it in the same session whenever any of these happens:

- A design decision is made, changed or reversed.
- Matej states a goal, a requirement, a preference or a lesson from experience.
- A proposal is confirmed or rejected. Change its status and say why.
- An open question is answered, or a new one comes up.
- You learn something about an outside project or about Lean that affects the design.

How to write an entry:

- Record the decision, the reason for it and the alternatives that were rejected. The reason is what a
  later reader most needs.
- Keep entries at the level of design. Do not restate what the code already says.
- Give each entry a status and a date. Use absolute dates.
- Keep the existing numbering (D for decisions, R for requirements, P for proposals, I for choices
  made while implementing, Q for open questions) so that entries can be cited. Never reuse a number.
- When you make a design choice while writing code, record it as an I entry and tell Matej. When a proposal is confirmed, move it under "Decisions"
  with a new D number and note the old P number.
- Add one line to the log at the bottom for each session that changed the design.
- Write for a reader who was not in the conversation. Use full sentences and define any term you
  introduce.

Do not create other planning or design documents. Design context belongs in `DESIGNS.md`.
