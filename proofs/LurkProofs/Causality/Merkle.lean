module

public import LurkProofs.Causality.Helpers
public import LurkProofs.Causality.Basic
public import LurkProofs.Causality.Bool
public import LurkProofs.Causality.Bits
public import LurkProofs.Causality.Poseidon
public import LurkProofs.Gadgets.Merkle

/-!
# Thin compatibility stub for Merkle causality & `Verified` bundles

All `*_relocVerified`, `*_verified`, `*_implements`, `*_sound`, `*_complete`, and `*_causal`
theorems for `Lurk.Gadgets.Merkle` now live in `LurkProofs.Gadgets.Merkle` via single-pass
`CircuitWP` verification (Wave 2a). This file remains as a thin re-export stub until Wave 3.
-/
