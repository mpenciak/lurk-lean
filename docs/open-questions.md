# Open questions, proposals, and unreviewed choices

Unsettled items live here: **Proposed** recommendations (`P`), **Implemented, not reviewed** choices
made while writing code (`I`), and **Open** questions (`Q`). When a proposal or implementation
choice is confirmed, move it to [decisions.md](decisions.md) with a new `D` number (noting any old
`P` or `I` number).

## Proposals

None currently awaiting confirmation. Earlier proposals P1 to P8 were confirmed or completed (see
[decisions.md](decisions.md) and [poc-results.md](poc-results.md)).

## Choices made while implementing

### I37. Domain-separated `curve_branch` transcript fork for concurrent Primary/Secondary `CompressedSNARK` (Implemented, not reviewed, 2026-11-25; implements E8c)

`CompressedSNARK` (`Lurk/Nova/CompressedSNARK.lean`) initializes a shared `ByteTranscript`
(`"lurk2/nova/compressed_snark/v1"`) binding `pp.digest`, `numSteps`, `z0`, `zi`, `rU1`, `rU2`,
`l_u2`, `nifsU2.commT`, `ri1`, and `ri2`, and then forks two domain-separated sub-transcripts via
`trBase.absorbU64 "curve_branch" 0` (Primary, `Pallas`) and `trBase.absorbU64 "curve_branch" 1`
(Secondary, `Vesta`) before running `RelaxedNIFS` + `RelaxedR1CSSNARK` (`Spartan` + `IPA`).

Reason: Primary (`Pallas`) and Secondary (`Vesta`) proving and verification have no data dependency
after `rU2'` is folded by `Vesta.NIFS` and the public IVC boundary is bound into `trBase`. Forking
the transcript with an explicit `"curve_branch"` tag lets both `prove` and `verify` execute the
two curve halves concurrently via `Task.spawn` while keeping every Primary and Secondary
Fiat-Shamir challenge bound to the entire cycle statement and domain-separated from each other.
*(Audit note, 2026-11-26: verified sound in [audit-2026-11-26.md](audit-2026-11-26.md) and strictly
stronger than `microsoft/Nova`'s unlinked Primary/Secondary transcripts; ready for confirmation.)*

Earlier choices I1 to I18 were confirmed as D22 to D39, I19 to I21 were confirmed as D46 to D48,
I22 to I27 were confirmed/resolved as D61 to D66, and I28 to I36 were confirmed as D70 to D78 (see
[decisions.md](decisions.md)).

## Open questions

- **Q7. What to build next.** The candidate work and a suggested order are in [TODO.md](TODO.md). The
  order has not been agreed.

## Answered questions

Q1 became D9, Q2 became D6, Q4 became D41, Q5 became D60, Q6 became D5. Q3 (variable bookkeeping in
proofs) is answered in part under "What we learned" in [poc-results.md](poc-results.md) and survives
as gap 1.
