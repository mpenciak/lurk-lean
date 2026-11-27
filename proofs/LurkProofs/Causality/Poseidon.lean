module

public import LurkProofs.Causality.Helpers
public import LurkProofs.Causality.Basic
public import LurkProofs.Causality.Cons
public import LurkProofs.Gadgets.Poseidon

/-!
# Thin compatibility re-export for `LurkProofs.Causality.Poseidon`

All Poseidon gadget causality and `Verified` / `RelocVerified` theorems are now proved in a single
pass in `LurkProofs.Gadgets.Poseidon` (D85/G2a), eliminating the copy-pasted
`mergeSortedAux_auxBelow` proof in favor of `Lin.wfBelow_compact`.
-/
