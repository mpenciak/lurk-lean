# Open questions, proposals, and unreviewed choices

Unsettled items live here: **Proposed** recommendations (`P`), **Implemented, not reviewed** choices
made while writing code (`I`), and **Open** questions (`Q`). When a proposal or implementation
choice is confirmed, move it to [decisions.md](decisions.md) with a new `D` number (noting any old
`P` or `I` number).

## Proposals

None currently awaiting confirmation. Earlier proposals P1 to P8 were confirmed or completed (see
[decisions.md](decisions.md) and [poc-results.md](poc-results.md)).

## Choices made while implementing

- **I19. Canonical square root selects the even representative (`sqrtCanonical`) (Implemented, not
  reviewed, 2026-11-22).** `PallasFp.sqrtCanonical` and `VestaFp.sqrtCanonical` return the unique
  square root `y` whose canonical representative in `[0, modulus)` is even (`(y.toLimbs4.l0 &&& 1) == 0`).
  Used by Pedersen try-and-increment hash-to-curve (`Lurk/Curve/Pedersen.lean`) so generator
  coordinates are deterministic without depending on Tonelli-Shanks's internal sign choice.
- **I20. Prefix-stable Pedersen generator domain tags and Poseidon input layout (Implemented, not
  reviewed, 2026-11-22).** `Lurk/Gadgets/DomainTag.lean` allocates four Neptune `customTag`
  identifiers (`customTag 2..5`) separating Pallas `G_i`, Pallas `H`, Vesta `G_i`, and Vesta `H`.
  `hashToCurveWithParams` feeds `#v[tag, idx, attempt]` into Neptune Poseidon `t = 3` and reads
  lane 1 as the candidate `x`-coordinate, so `GeneratorParams.generate n` is prefix-stable as `n`
  grows and `H` is independent of `n`.
- **I21. Pippenger window-width heuristic and O(1)-amortized `carryIntoWindow` (Implemented, not
  reviewed, 2026-11-22).** `Lurk/Curve/MSM.lean` computes each window's incoming signed-digit carry
  on the fly via `carryIntoWindow` (amortized O(1), zero recoded digit-matrix allocation), uses
  `optimalWindowBits` (`c = 4..16` across `n`), and runs sequentially for `n < 64` to avoid
  `Task.spawn` overhead on tiny inputs. Deeper tuning is deferred to TODO `E6` per D42.

Earlier choices I1 to I18 were confirmed on 2026-11-22 (see [decisions.md](decisions.md), D22 to D39).

## Open questions

- **Q5. Modelling hash collision resistance** in the top-level statement about Lurk reduction.
- **Q7. What to build next.** The candidate work and a suggested order are in [TODO.md](TODO.md). The
  order has not been agreed.

## Answered questions

Q1 became D9, Q2 became D6, Q4 became D41, Q6 became D5. Q3 (variable bookkeeping in proofs) is
answered in part under "What we learned" in [poc-results.md](poc-results.md) and survives as gap 1.
