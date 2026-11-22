module

public import Lurk.Circuit.Spec
public import Lurk.Gadgets.Bits
public import Lurk.Gadgets.Poseidon

/-!
# Compositional Merkle tree inclusion gadgets

Implements Merkle root computation and membership verification parameterized over any 2-to-1 hash
gadget `hash2'` (docs/decisions.md, D12), plus concrete Poseidon specializations (both materialized
and `Lin.compact`).

At each level `i` (from leaf level `0` up to `d - 1`):
- `isRight[i] = 0`: current node is the left child, hash `(cur, siblings[i])`.
- `isRight[i] = 1`: current node is the right child, hash `(siblings[i], cur)`.

Routing uses `condSwap` (1 constraint per level). `assertMerkleVerifyWith` assumes the direction
bits `isRight` are already boolean (e.g., from `toBits`), while `assertMerkleVerifyCheckedWith`
additionally enforces `assertBool` on every direction bit (+1 constraint per level) so soundness
holds unconditionally even on untrusted witness paths.
-/

@[expose] public section

namespace Lurk

/-- A Merkle authentication path of depth `d`: leaf value, sibling hashes (leaf-to-root), and
direction bits (`isRight[i] = 1` iff the current node is a right child at level `i`). -/
structure MerkleInput (d : Nat) (α : Type) where
  leaf : α
  siblings : Vector α d
  isRight : Vector α d
  deriving DecidableEq, Repr

instance {d : Nat} : Shape (MerkleInput d) where
  map f m := ⟨f m.leaf, m.siblings.map f, m.isRight.map f⟩

/-- Input for Merkle membership verification: an authentication path and the expected root. -/
structure MerkleVerifyInput (d : Nat) (α : Type) where
  path : MerkleInput d α
  root : α
  deriving DecidableEq, Repr

instance {d : Nat} : Shape (MerkleVerifyInput d) where
  map f m := ⟨Shape.map f m.path, f m.root⟩

@[simp] theorem evalShape_merkleInput {F : Type} [PrimeField F] {d : Nat}
    (env : Env F) (m : MerkleInput d (Lin F)) :
    evalShape (In := MerkleInput d) env m =
      ⟨m.leaf.eval env, m.siblings.map (Lin.eval env), m.isRight.map (Lin.eval env)⟩ := rfl

@[simp] theorem evalShape_merkleVerifyInput {F : Type} [PrimeField F] {d : Nat}
    (env : Env F) (m : MerkleVerifyInput d (Lin F)) :
    evalShape (In := MerkleVerifyInput d) env m =
      ⟨evalShape (In := MerkleInput d) env m.path, m.root.eval env⟩ := rfl

variable {F H : Type} [PrimeField F]

/-! ## Native Merkle root -/

/-- One native Merkle hashing step: hashes `(sib, cur)` if `isRight = 1`, else `(cur, sib)`. -/
def merkleStep (hash2 : F → F → F) (cur sib isRight : F) : F :=
  if isRight = 1 then hash2 sib cur else hash2 cur sib

/-- Native Merkle root after folding the first `m` levels of a depth-`d` path. -/
def merkleRootPrefix (hash2 : F → F → F) {d : Nat} (siblings isRight : Vector F d)
    (leaf : F) : Nat → F
  | 0 => leaf
  | m + 1 =>
    let cur := merkleRootPrefix hash2 siblings isRight leaf m
    merkleStep hash2 cur (siblings.getD m 0) (isRight.getD m 0)

/-- Native Merkle root of a depth-`d` authentication path under 2-to-1 hash `hash2`. -/
def merkleRoot (hash2 : F → F → F) {d : Nat} (m : MerkleInput d F) : F :=
  merkleRootPrefix hash2 m.siblings m.isRight m.leaf d

/-! ## Parameterized R1CS gadgets (D12) -/

/-- One Merkle level gadget: routes `(cur, sib)` via `condSwap` (1 constraint) and applies
`hash2'`. Requires `isRight` to be boolean. -/
def merkleStepWith (hash2' : Lin F × Lin F → Circuit F H (Lin F))
    (cur sib isRight : Lin F) : Circuit F H (Lin F) := scope "merkleStep" do
  let (left, right) ← condSwap isRight cur sib
  hash2' (left, right)

/-- Recursive helper folding the first `m` levels of a Merkle path. -/
def merkleRootLoopWith (hash2' : Lin F × Lin F → Circuit F H (Lin F)) {d : Nat}
    (siblings isRight : Vector (Lin F) d) (leaf : Lin F) : Nat → Circuit F H (Lin F)
  | 0 => pure leaf
  | m + 1 => do
    let cur ← merkleRootLoopWith hash2' siblings isRight leaf m
    merkleStepWith hash2' cur (siblings.getD m 0) (isRight.getD m 0)

/-- Compute the Merkle root of a depth-`d` authentication path using any 2-to-1 hash gadget
`hash2'`. `d * (1 + cost(hash2'))` constraints. Requires `isRight` entries to be boolean. -/
def merkleRootWith (hash2' : Lin F × Lin F → Circuit F H (Lin F)) {d : Nat}
    (m : MerkleInput d (Lin F)) : Circuit F H (Lin F) := scope "merkleRoot" do
  merkleRootLoopWith hash2' m.siblings m.isRight m.leaf d

/-- Assert Merkle membership (`merkleRoot = root`) assuming `isRight` entries are already boolean.
`d * (1 + cost(hash2')) + 1` constraints. -/
def assertMerkleVerifyWith (hash2' : Lin F × Lin F → Circuit F H (Lin F)) {d : Nat}
    (m : MerkleVerifyInput d (Lin F)) : Circuit F H Unit := scope "assertMerkleVerify" do
  let computed ← merkleRootWith hash2' m.path
  assertEq computed m.root "merkle root matches"

/-- Assert Merkle membership AND enforce booleanity of every `isRight` direction bit.
`d * (2 + cost(hash2')) + 1` constraints. Unconditionally sound even on untrusted witness paths. -/
def assertMerkleVerifyCheckedWith (hash2' : Lin F × Lin F → Circuit F H (Lin F)) {d : Nat}
    (m : MerkleVerifyInput d (Lin F)) : Circuit F H Unit := scope "assertMerkleVerifyChecked" do
  assertBitsBoolPrefix m.path.isRight d
  assertMerkleVerifyWith hash2' m

/-! ## Concrete Poseidon-backed Merkle gadgets -/

/-- Merkle root using materialized `poseidonHash2Gadget`. -/
def merkleRootPoseidon {d : Nat} (params : PoseidonParams F 3) (m : MerkleInput d (Lin F))
    (materializePeriod : Nat := 1) : Circuit F H (Lin F) :=
  merkleRootWith (fun xy => poseidonHash2Gadget params xy.1 xy.2 materializePeriod) m

/-- Merkle membership assertion using materialized `poseidonHash2Gadget` (assumes boolean
`isRight`). -/
def assertMerkleVerifyPoseidon {d : Nat} (params : PoseidonParams F 3)
    (m : MerkleVerifyInput d (Lin F)) (materializePeriod : Nat := 1) : Circuit F H Unit :=
  assertMerkleVerifyWith (fun xy => poseidonHash2Gadget params xy.1 xy.2 materializePeriod) m

/-- Checked Merkle membership assertion using materialized `poseidonHash2Gadget` (enforces boolean
`isRight` unconditionally). -/
def assertMerkleVerifyCheckedPoseidon {d : Nat} (params : PoseidonParams F 3)
    (m : MerkleVerifyInput d (Lin F)) (materializePeriod : Nat := 1) : Circuit F H Unit :=
  assertMerkleVerifyCheckedWith (fun xy => poseidonHash2Gadget params xy.1 xy.2 materializePeriod) m

/-- Merkle root using zero-extra-constraint `poseidonHash2CompactGadget` (R4/D12 refinement). -/
def merkleRootPoseidonCompact {d : Nat} (params : PoseidonParams F 3)
    (m : MerkleInput d (Lin F)) : Circuit F H (Lin F) :=
  merkleRootWith (fun xy => poseidonHash2CompactGadget params xy.1 xy.2) m

/-- Merkle membership assertion using `poseidonHash2CompactGadget` (assumes boolean `isRight`). -/
def assertMerkleVerifyPoseidonCompact {d : Nat} (params : PoseidonParams F 3)
    (m : MerkleVerifyInput d (Lin F)) : Circuit F H Unit :=
  assertMerkleVerifyWith (fun xy => poseidonHash2CompactGadget params xy.1 xy.2) m

/-- Checked Merkle membership assertion using `poseidonHash2CompactGadget` (enforces boolean
`isRight` unconditionally). -/
def assertMerkleVerifyCheckedPoseidonCompact {d : Nat} (params : PoseidonParams F 3)
    (m : MerkleVerifyInput d (Lin F)) : Circuit F H Unit :=
  assertMerkleVerifyCheckedWith (fun xy => poseidonHash2CompactGadget params xy.1 xy.2) m

end Lurk
