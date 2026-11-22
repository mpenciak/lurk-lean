# Open questions, proposals, and unreviewed choices

Unsettled items live here: **Proposed** recommendations (`P`), **Implemented, not reviewed** choices
made while writing code (`I`), and **Open** questions (`Q`). When a proposal or implementation
choice is confirmed, move it to [decisions.md](decisions.md) with a new `D` number (noting any old
`P` or `I` number).

## Proposals

None currently awaiting confirmation. Earlier proposals P1 to P8 were confirmed or completed (see
[decisions.md](decisions.md) and [poc-results.md](poc-results.md)).

## Choices made while implementing

None currently awaiting review. Earlier choices I1 to I18 were confirmed on 2026-11-22 (see
[decisions.md](decisions.md), D22 to D39).

## Open questions

- **Q4. Reference model for field proofs.** Whether proofs about our fast field go directly to
  `ZMod p` or through CompPoly's verified Pasta fields. Bears on gap 3 (see [poc-results.md](poc-results.md)).
- **Q5. Modelling hash collision resistance** in the top-level statement about Lurk reduction.
- **Q7. What to build next.** The candidate work and a suggested order are in [TODO.md](TODO.md). The
  order has not been agreed.

## Answered questions

Q1 became D9, Q2 became D6, Q6 became D5. Q3 (variable bookkeeping in proofs) is answered in part
under "What we learned" in [poc-results.md](poc-results.md) and survives as gap 1.
