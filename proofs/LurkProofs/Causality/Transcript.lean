module

public import LurkProofs.Causality.Helpers
public import LurkProofs.Causality.Poseidon
public import LurkProofs.Gadgets.Transcript

/-!
# Thin compatibility stub for Transcript causality & `Verified` bundles

All `*_relocVerified`, `*_verified`, `*_implements`, `*_sound`, `*_complete`, and `*_causal`
theorems for `Lurk.Gadgets.Transcript` now live in `LurkProofs.Gadgets.Transcript` via single-pass
`CircuitWP` verification (Wave 2a). This file remains as a thin re-export stub until Wave 3.
-/
