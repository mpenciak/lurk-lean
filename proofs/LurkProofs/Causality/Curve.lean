module

public import LurkProofs.Causality.Helpers
public import LurkProofs.Causality.Basic
public import LurkProofs.Gadgets.Curve
public import LurkProofs.Gadgets.CurveGroup

/-!
# Thin compatibility re-export for `LurkProofs.Causality.Curve`

All curve gadget causality and `Verified` / `RelocVerified` theorems are now proved in a single
pass in `LurkProofs.Gadgets.Curve` and `LurkProofs.Gadgets.CurveGroup` (D85/G2a).
-/
