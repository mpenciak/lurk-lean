module

public import Lurk.Field.Pasta
public import Lurk.Gadgets.Cons
public import Lurk.Lang.AST

/-!
# Canonical Pointer VM Tags and Advice Interfaces (`Lurk.VM.Tag`)

Disjoint numeric `Tag` constants in `VestaFp` partitioning values (`0..7`), environments/auxiliary
nodes (`16..19`), lookup control (`24`), non-value expressions (`32..39`), and continuations
(`48..58`), together with `HasCommPreimage` for commitment opening advice.
See `docs/lurk-design.md` Sections 6.2–6.3.
-/

@[expose] public section

namespace Lurk.VM

open Lurk

/-- Advice capability that recovers `(secret, payload)` from a commitment digest `h`. -/
class HasCommPreimage (H F : Type) where
  commPreimage : H → F → Option (F × Ptr F)

namespace Tag

/-! ## Values (`0..7`) -/
def nil        : VestaFp := ((0 : Nat) : VestaFp)
def cons       : VestaFp := ((1 : Nat) : VestaFp)   -- = Lurk.consTag
def sym        : VestaFp := ((2 : Nat) : VestaFp)
def num        : VestaFp := ((3 : Nat) : VestaFp)
def u64        : VestaFp := ((4 : Nat) : VestaFp)
def comm       : VestaFp := ((5 : Nat) : VestaFp)
def closure    : VestaFp := ((6 : Nat) : VestaFp)
def recClosure : VestaFp := ((7 : Nat) : VestaFp)

/-! ## Environments & Auxiliary Nodes (`16..19`) -/
def envEmpty : VestaFp := ((16 : Nat) : VestaFp)
def envCons  : VestaFp := ((17 : Nat) : VestaFp)
def pair     : VestaFp := ((18 : Nat) : VestaFp)
def op       : VestaFp := ((19 : Nat) : VestaFp)

/-! ## Lookup Control (`24`) -/
def lookupCtrl : VestaFp := ((24 : Nat) : VestaFp)

/-! ## Non-Val `Expr` (`32..39`) -/
def var       : VestaFp := ((32 : Nat) : VestaFp)
def lam       : VestaFp := ((33 : Nat) : VestaFp)
def app       : VestaFp := ((34 : Nat) : VestaFp)
def let_      : VestaFp := ((35 : Nat) : VestaFp)
def letrec    : VestaFp := ((36 : Nat) : VestaFp)
def ifExpr    : VestaFp := ((37 : Nat) : VestaFp)
def unopExpr  : VestaFp := ((38 : Nat) : VestaFp)
def binopExpr : VestaFp := ((39 : Nat) : VestaFp)

/-! ## Continuations (`48..58`) -/
def outermost  : VestaFp := ((48 : Nat) : VestaFp)
def terminal   : VestaFp := ((49 : Nat) : VestaFp)
def error      : VestaFp := ((50 : Nat) : VestaFp)
def lookupCont : VestaFp := ((51 : Nat) : VestaFp)
def argCont    : VestaFp := ((52 : Nat) : VestaFp)
def funcCont   : VestaFp := ((53 : Nat) : VestaFp)
def letCont    : VestaFp := ((54 : Nat) : VestaFp)
def ifCont     : VestaFp := ((55 : Nat) : VestaFp)
def unopCont   : VestaFp := ((56 : Nat) : VestaFp)
def binop1Cont : VestaFp := ((57 : Nat) : VestaFp)
def binop2Cont : VestaFp := ((58 : Nat) : VestaFp)

theorem cons_eq_consTag : cons = (Lurk.consTag (F := VestaFp)) := rfl

end Tag

/-! ## Canonical Constant Pointers -/

def nilPtr : Ptr VestaFp := ⟨Tag.nil, 0⟩
def envEmptyPtr : Ptr VestaFp := ⟨Tag.envEmpty, 0⟩
def outermostPtr : Ptr VestaFp := ⟨Tag.outermost, 0⟩
def terminalPtr : Ptr VestaFp := ⟨Tag.terminal, 0⟩
def errorContPtr : Ptr VestaFp := ⟨Tag.error, 0⟩

def op1Ptr (op : Lurk.Lang.Op1) : Ptr VestaFp :=
  ⟨Tag.op, VestaFp.ofNat op.code⟩

def op2Ptr (op : Lurk.Lang.Op2) : Ptr VestaFp :=
  ⟨Tag.op, VestaFp.ofNat op.code⟩

end Lurk.VM
