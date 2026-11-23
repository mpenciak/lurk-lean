# Open questions, proposals, and unreviewed choices

Unsettled items live here: **Proposed** recommendations (`P`), **Implemented, not reviewed** choices
made while writing code (`I`), and **Open** questions (`Q`). When a proposal or implementation
choice is confirmed, move it to [decisions.md](decisions.md) with a new `D` number (noting any old
`P` or `I` number).

## Proposals

None currently awaiting confirmation. Earlier proposals P1 to P8 were confirmed or completed (see
[decisions.md](decisions.md) and [poc-results.md](poc-results.md)).

## Choices made while implementing

- **I28. SHA-256 parallel tree-hash layout and 250-bit LE truncation for `computePPDigest` (Implemented, not reviewed, 2026-11-23; implements D63 / F6 / AUD-19 / AUD-24).**
  `Lurk/Nova/Digest.lean` implements pure-Lean FIPS 180-4 SHA-256 with fixed 24-byte ASCII domain
  tags (`"lurk2/nova/{shape_mat,mat_chunk,r1csShape,ck_pallas,ck__vesta,pp_digest}/v01"`),
  deterministic `4096`-row parallel matrix chunking (`ppDigestMatrixChunkRows = 4096`), canonical
  non-Montgomery `toLimbs4` little-endian encoding of field elements, and little-endian 250-bit
  truncation (`bytesToTrunc250`) embedded identically in both `VestaFp` and `PallasFp`.
- **I29. Compile-time `PublicParams` encapsulation via `private mk` + validated constructors (Implemented, not reviewed, 2026-11-23; implements D63 / AUD-19).**
  `Lurk/Nova/IVC.lean` encapsulates `PublicParams` with `private mk` and exposes validated
  `fromComponents`, `fromPrecomputed`, and `isValid`, preventing mismatched `(shape, ck, digest)`
  substitution without re-hashing ~48 MB inside `RecursiveSNARK.verify`.

Earlier choices I1 to I18 were confirmed as D22 to D39, I19 to I21
were confirmed as D46 to D48, and I22 to I27 were confirmed/resolved as D61 to D66 (see
[decisions.md](decisions.md)).

## Open questions

- **Q7. What to build next.** The candidate work and a suggested order are in [TODO.md](TODO.md). The
  order has not been agreed.

## Answered questions

Q1 became D9, Q2 became D6, Q4 became D41, Q5 became D60, Q6 became D5. Q3 (variable bookkeeping in
proofs) is answered in part under "What we learned" in [poc-results.md](poc-results.md) and survives
as gap 1.
