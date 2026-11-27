module

public import LurkProofs.Causality.Helpers
public import LurkProofs.Causality.Basic
public import LurkProofs.Causality.Bool
public import LurkProofs.Causality.Bits
public import LurkProofs.Gadgets.NonNative

/-!
# Thin compatibility stub for NonNative causality & `Verified` bundles

All `*_relocVerified`, `*_verified`, `*_implements`, `*_sound`, `*_complete`, and `*_causal`
theorems for `Lurk.Gadgets.NonNative` now live in `LurkProofs.Gadgets.NonNative` via single-pass
`CircuitWP` verification (Wave 2a), eliminating the copy-pasted `mergeSortedAux_auxBelow` proof
using `Lin.wfBelow_compact`. This file remains as a thin re-export stub until Wave 3.
-/
