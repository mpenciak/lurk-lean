module

/-!
# Central Domain-Separation Tag Registry and SAFE Sponge IO-Pattern Hasher

Single source of truth for every Poseidon domain-separation tag and protocol separator in the
library (docs/decisions.md, D18, D21).

Includes:
- Neptune `HashType` domain tags (`merkleTag`, `constLenTag`, `customTag`) matching
  `lurk-lab/neptune/src/hash_type.rs`.
- SAFE sponge API (`SpongeOp`, `IOPattern`, `HASHER_BASE`, `ioPatternTag`) matching
  `lurk-lab/neptune/src/sponge/api.rs`.
- Named `UInt32` protocol domain separators (`novaNIFSDomainSep`, `novaCycleNIFSDomainSep`,
  `novaIVCStateDomainSep`, `novaPPDigestDomainSep`, `lurkConsDomainSep`, `lurkStepDomainSep`,
  `poseidonSpongeDomainSep`) and registry tag list for distinctness testing.
-/

@[expose] public section

namespace Lurk

namespace DomainTag

/-! ## Neptune `HashType` domain tags (`lurk-lab/neptune/src/hash_type.rs`) -/

/-- Neptune `HashType::MerkleTree` domain tag for fixed `arity`: `2^arity - 1`. -/
def merkleTag (arity : Nat) : Nat :=
  2 ^ arity - 1

/-- Merkle-tree domain tag for 2-to-1 Poseidon (`t = 3`, `2^2 - 1 = 3`). -/
def merkleArity2 : Nat :=
  merkleTag 2

/-- Merkle-tree domain tag for 4-to-1 Poseidon (`t = 5`, `2^4 - 1 = 15`). -/
def merkleArity4 : Nat :=
  merkleTag 4

/-- Neptune `HashType::ConstantLength n` domain tag: `n * 2^64`. -/
def constLenTag (n : Nat) : Nat :=
  n * 2 ^ 64

/-- Neptune `HashType::Custom id` domain tag: `id * 2^40` (for `1 ≤ id ≤ 256`). -/
def customTag (id : Nat) : Nat :=
  id * 2 ^ 40

/-- Neptune `HashType::Encryption` domain tag: `2^32`. -/
def encryptionTag : Nat :=
  2 ^ 32

/-! ## SAFE Sponge IO-Pattern Tagging (`lurk-lab/neptune/src/sponge/api.rs`) -/

/-- A static sponge I/O operation (count of field elements absorbed or squeezed).
Counts must fit in 31 bits (`count < 2^31`) to match Neptune's encoding. -/
inductive SpongeOp where
  | absorb (count : Nat)
  | squeeze (count : Nat)
  deriving DecidableEq, Repr

/-- Static sequence of absorb/squeeze operations bound into a SAFE sponge capacity lane. -/
abbrev IOPattern := List SpongeOp

/-- Large 128-bit prime base `2^128 - 159` used by Neptune's `sponge::api::Hasher`. -/
def HASHER_BASE : Nat :=
  2 ^ 128 - 159

/-- Modulus `2^128` for Neptune's `u128` wrapping polynomial hash. -/
def u128Mod : Nat :=
  2 ^ 128

/-- Extract the element count of a `SpongeOp`. -/
def SpongeOp.count : SpongeOp → Nat
  | .absorb n => n
  | .squeeze n => n

/-- Whether two `SpongeOp` values have the same direction (`absorb` vs `squeeze`). -/
def SpongeOp.matches : SpongeOp → SpongeOp → Bool
  | .absorb _, .absorb _ => true
  | .squeeze _, .squeeze _ => true
  | _, _ => false

/-- Coalesce two matching `SpongeOp` values by summing their counts. -/
def SpongeOp.combine : SpongeOp → SpongeOp → SpongeOp
  | .absorb a, .absorb b => .absorb (a + b)
  | .squeeze a, .squeeze b => .squeeze (a + b)
  | a, _ => a

/-- Encode a single `SpongeOp` as a 32-bit value: `Absorb n => n + 2^31`, `Squeeze n => n`. -/
def SpongeOp.encode : SpongeOp → Nat
  | .absorb n => n + 2 ^ 31
  | .squeeze n => n

/-- Internal polynomial hasher state matching Neptune's `sponge::api::Hasher`. -/
structure SafeHasher where
  xi : Nat
  state : Nat
  currentOp : SpongeOp

def SafeHasher.init : SafeHasher where
  xi := 1
  state := 0
  currentOp := .absorb 0

def SafeHasher.update (h : SafeHasher) (a : Nat) : SafeHasher :=
  let xi' := (h.xi * HASHER_BASE) % u128Mod
  let st' := (h.state + (xi' * a) % u128Mod) % u128Mod
  { h with xi := xi', state := st' }

def SafeHasher.finishOp (h : SafeHasher) : SafeHasher :=
  if h.currentOp.count == 0 then h
  else h.update h.currentOp.encode

def SafeHasher.updateOp (h : SafeHasher) (op : SpongeOp) : SafeHasher :=
  if h.currentOp.matches op then
    { h with currentOp := h.currentOp.combine op }
  else
    { h.finishOp with currentOp := op }

/-- Compute the 128-bit SAFE I/O-pattern tag matching `lurk-lab/neptune/src/sponge/api.rs`
(`IOPattern::value`): coalesces consecutive same-kind operations, skips zero-count operations,
encodes `Absorb n ↦ n + 2^31` and `Squeeze n ↦ n`, evaluates the polynomial hash at `HASHER_BASE`
modulo `2^128`, and finalizes with `domainSep.toNat`. -/
def ioPatternTag (pat : IOPattern) (domainSep : UInt32 := 0) : Nat :=
  let h := pat.foldl SafeHasher.updateOp SafeHasher.init
  (h.finishOp.update domainSep.toNat).state

/-! ## Named Protocol Domain Separators -/

/-- SAFE protocol separator for single-field Nova NIFS verifier challenges (`"NIFS"`). -/
def novaNIFSDomainSep : UInt32 := 0x4e494653

/-- SAFE protocol separator for cycle-aware Nova NIFS verifier challenges (`"NCYC"`). -/
def novaCycleNIFSDomainSep : UInt32 := 0x4e435943

/-- SAFE protocol separator for Nova IVC running-state hashes (`"IVCS"`). -/
def novaIVCStateDomainSep : UInt32 := 0x49564353

/-- Reserved SAFE protocol separator for Nova public-parameter digests (`"PPDG"`).
Off-circuit `computePPDigest` (`Lurk/Nova/Digest.lean`) switched to pure-Lean SHA-256 under D63;
this Poseidon separator remains reserved in the registry so no other protocol reuses `"PPDG"`. -/
def novaPPDigestDomainSep : UInt32 := 0x50504447

/-- SAFE protocol separator for Lurk cons-cell / pointer hashing protocols (`"CONS"`). -/
def lurkConsDomainSep : UInt32 := 0x434f4e53

/-- SAFE protocol separator for Lurk VM step-circuit transcripts (`"STEP"`). -/
def lurkStepDomainSep : UInt32 := 0x53544550

/-- SAFE protocol separator for generic Poseidon sponge calls (`"SPNG"`). -/
def poseidonSpongeDomainSep : UInt32 := 0x53504e47

/-- Custom domain tag reserved for generic non-SAFE `poseidonSponge` invocations (`id = 1`). -/
def poseidonSpongeDefaultTag : Nat := customTag 1

/-- Custom domain tag for Pallas Pedersen message generator derivation `G_i` (`id = 2`, D44). -/
def pedersenGenPallasTag : Nat := customTag 2

/-- Custom domain tag for Pallas Pedersen blinding generator derivation `H` (`id = 3`, D44). -/
def pedersenGenPallasBlindingTag : Nat := customTag 3

/-- Custom domain tag for Vesta Pedersen message generator derivation `G_i` (`id = 4`, D44). -/
def pedersenGenVestaTag : Nat := customTag 4

/-- Custom domain tag for Vesta Pedersen blinding generator derivation `H` (`id = 5`, D44). -/
def pedersenGenVestaBlindingTag : Nat := customTag 5

/-- Custom domain tag for Lurk commitment hashing `commitHash(secret, payload)` (`id = 6`, D58). -/
def lurkCommTag : Nat := customTag 6

/-- Custom domain tag for Lurk chained symbol hashing `hashSym(name)` (`id = 7`, D58). -/
def lurkSymTag : Nat := customTag 7

/-- Standard SAFE I/O pattern for single-field Nova NIFS: `ppDigest` (1 field element), `running`
(`commW` and `commE` as 3 elements each, plus `u` and `x`: 8), `fresh` (`commW` as 3 elements plus
`x`: 4) and `commT` (3 elements) are absorbed (16 elements in total), followed by 1 squeezed
challenge. -/
def novaNIFSIOPattern : IOPattern := [.absorb 16, .squeeze 1]

/-- Standard SAFE I/O pattern for cycle-aware Nova NIFS (`ppDigest`, `running`, `fresh`, `commT`,
followed by 1 squeezed challenge). Parameterized by the number of absorbed field elements
`absorbedFields`. -/
def novaCycleNIFSIOPattern (absorbedFields : Nat) : IOPattern :=
  [.absorb absorbedFields, .squeeze 1]

/-- Standard SAFE I/O pattern for Nova IVC running-state hashes (`ppDigest`, `i`, `z₀`, `zᵢ`,
running `CycleRelaxedR1CSInstance`, followed by 1 squeezed digest). Parameterized by the number of
absorbed field elements `absorbedFields`. -/
def novaIVCStateIOPattern (absorbedFields : Nat) : IOPattern :=
  [.absorb absorbedFields, .squeeze 1]

/-- Reserved SAFE I/O pattern for Poseidon-based Nova public-parameter digests.
Off-circuit `computePPDigest` (`Lurk/Nova/Digest.lean`) now uses SHA-256 (D63); retained as a
reserved entry in the Poseidon domain-tag registry (`registryEntries`). -/
def novaPPDigestIOPattern (absorbedFields : Nat) : IOPattern :=
  [.absorb absorbedFields, .squeeze 1]

/-! ## Registry Tag Lists for Distinctness Testing (D18, AUD-24) -/

/-- All named `UInt32` SAFE protocol domain separators in this registry. -/
def protocolDomainSeps : List (String × UInt32) :=
  [ ("novaNIFS", novaNIFSDomainSep)
  , ("novaCycleNIFS", novaCycleNIFSDomainSep)
  , ("novaIVCState", novaIVCStateDomainSep)
  , ("novaPPDigest", novaPPDigestDomainSep)
  , ("lurkCons", lurkConsDomainSep)
  , ("lurkStep", lurkStepDomainSep)
  , ("poseidonSponge", poseidonSpongeDomainSep) ]

/-- All allocated Neptune `customTag` capacity identifiers (`id * 2^40`). -/
def customTags : List (String × Nat) :=
  [ ("poseidonSpongeDefault", poseidonSpongeDefaultTag)
  , ("pedersenGenPallas", pedersenGenPallasTag)
  , ("pedersenGenPallasBlinding", pedersenGenPallasBlindingTag)
  , ("pedersenGenVesta", pedersenGenVestaTag)
  , ("pedersenGenVestaBlinding", pedersenGenVestaBlindingTag)
  , ("lurkComm", lurkCommTag)
  , ("lurkSym", lurkSymTag) ]

/-- Complete named list of all Poseidon capacity tags registered in `DomainTag`:
Neptune fixed/constant-length/encryption/custom tags, raw `UInt32` separator values, and
canonical SAFE `ioPatternTag` instantiations across all protocols. -/
def registryEntries : List (String × Nat) :=
  [ ("merkleArity2", merkleArity2)
  , ("merkleArity4", merkleArity4)
  , ("constLen1", constLenTag 1)
  , ("constLen2", constLenTag 2)
  , ("constLen4", constLenTag 4)
  , ("encryption", encryptionTag) ] ++
  customTags ++
  (protocolDomainSeps.map fun (name, sep) => (s!"sep:{name}", sep.toNat)) ++
  [ ("safe:novaNIFS", ioPatternTag novaNIFSIOPattern novaNIFSDomainSep)
  , ("safe:novaCycleNIFS(14)", ioPatternTag (novaCycleNIFSIOPattern 14) novaCycleNIFSDomainSep)
  , ("safe:novaCycleNIFS(30)", ioPatternTag (novaCycleNIFSIOPattern 30) novaCycleNIFSDomainSep)
  , ("safe:novaIVCState(17)", ioPatternTag (novaIVCStateIOPattern 17) novaIVCStateDomainSep)
  , ("safe:novaIVCState(18)", ioPatternTag (novaIVCStateIOPattern 18) novaIVCStateDomainSep)
  , ("safe:novaIVCState(19)", ioPatternTag (novaIVCStateIOPattern 19) novaIVCStateDomainSep)
  , ("safe:novaIVCState(20)", ioPatternTag (novaIVCStateIOPattern 20) novaIVCStateDomainSep)
  , ("safe:novaIVCState(29)", ioPatternTag (novaIVCStateIOPattern 29) novaIVCStateDomainSep)
  , ("safe:novaIVCState(30)", ioPatternTag (novaIVCStateIOPattern 30) novaIVCStateDomainSep)
  , ("safe:novaPPDigest(16)", ioPatternTag (novaPPDigestIOPattern 16) novaPPDigestDomainSep)
  , ("safe:lurkCons(1)", ioPatternTag [.absorb 1, .squeeze 1] lurkConsDomainSep)
  , ("safe:lurkStep(2)", ioPatternTag [.absorb 2, .squeeze 1] lurkStepDomainSep)
  , ("safe:poseidonSponge(0)", ioPatternTag [] poseidonSpongeDomainSep) ]

/-- Flat list of all registered `Nat` domain tags (for distinctness checks in `Nat` and finite
fields). -/
def registryTags : List Nat :=
  registryEntries.map Prod.snd

/-- All named `UInt32` protocol domain separators are pairwise distinct. -/
theorem protocolDomainSeps_distinct : (protocolDomainSeps.map Prod.snd).Nodup := by
  decide

/-- All allocated Neptune `customTag` identifiers are pairwise distinct. -/
theorem customTags_distinct : (customTags.map Prod.snd).Nodup := by
  decide

/-- Every tag in `registryTags` is pairwise distinct as a natural number. -/
theorem registryTags_distinct : registryTags.Nodup := by
  decide

end DomainTag

end Lurk
