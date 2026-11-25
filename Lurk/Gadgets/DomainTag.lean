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

/-- Exclusive upper bound `2^31` on a single (coalesced) `SpongeOp` count so that
`SpongeOp.encode` fits in 32 bits without colliding `.squeeze` with `.absorb` (AUD-36). -/
def SpongeOp.countBound : Nat :=
  2 ^ 31

/-- Whether a single `SpongeOp` has a strictly positive count fitting in 31 bits
(`0 < count < 2^31`, AUD-36). -/
def SpongeOp.valid (op : SpongeOp) : Bool :=
  decide (0 < op.count) && decide (op.count < SpongeOp.countBound)

/-- Encode a single `SpongeOp` as a 32-bit value: `Absorb n => n + 2^31`, `Squeeze n => n`.
Requires `op.valid` (`0 < count < 2^31`) for 32-bit range and injectivity; see `SpongeOp.encode?`. -/
def SpongeOp.encode : SpongeOp → Nat
  | .absorb n => n + 2 ^ 31
  | .squeeze n => n

/-- Checked 32-bit encoding of a `SpongeOp`: returns `none` if `count = 0` or `count ≥ 2^31`. -/
def SpongeOp.encode? (op : SpongeOp) : Option Nat :=
  if op.valid then some op.encode else none

theorem SpongeOp.valid_iff {op : SpongeOp} :
    op.valid = true ↔ 0 < op.count ∧ op.count < SpongeOp.countBound := by
  constructor
  · intro hv
    simp only [SpongeOp.valid, Bool.and_eq_true] at hv
    exact ⟨of_decide_eq_true hv.1, of_decide_eq_true hv.2⟩
  · intro ⟨h1, h2⟩
    simp only [SpongeOp.valid, Bool.and_eq_true]
    exact ⟨decide_eq_true h1, decide_eq_true h2⟩

theorem SpongeOp.encode_lt_u32 {op : SpongeOp} (hv : op.valid = true) :
    op.encode < 2 ^ 32 := by
  have ⟨_, hlt⟩ := SpongeOp.valid_iff.mp hv
  simp only [SpongeOp.countBound] at hlt
  cases op with
  | absorb n => simp only [SpongeOp.count] at hlt; simp only [SpongeOp.encode]; omega
  | squeeze n => simp only [SpongeOp.count] at hlt; simp only [SpongeOp.encode]; omega

theorem SpongeOp.encode_inj {op₁ op₂ : SpongeOp} (h₁ : op₁.valid = true) (h₂ : op₂.valid = true)
    (heq : op₁.encode = op₂.encode) : op₁ = op₂ := by
  have ⟨h1a, h1b⟩ := SpongeOp.valid_iff.mp h₁
  have ⟨h2a, h2b⟩ := SpongeOp.valid_iff.mp h₂
  simp only [SpongeOp.countBound] at h1b h2b
  cases op₁ <;> cases op₂ <;>
    simp only [SpongeOp.count] at h1a h1b h2a h2b <;>
    simp only [SpongeOp.encode] at heq
  · congr 1; omega
  · omega
  · omega
  · exact congrArg SpongeOp.squeeze heq

/-- Coalesce consecutive same-direction operations and drop zero-count operations, matching
the canonical operation sequence consumed by a SAFE sponge transcript. -/
def IOPattern.normalize : IOPattern → IOPattern
  | [] => []
  | op :: rest =>
      if op.count == 0 then normalize rest
      else
        match normalize rest with
        | [] => [op]
        | next :: tail =>
            if op.matches next then op.combine next :: tail
            else op :: next :: tail

/-- Validate a SAFE `IOPattern` (AUD-36):
- non-empty;
- every raw operation satisfies `0 < count < 2^31`;
- every coalesced operation in `IOPattern.normalize pat` also satisfies `0 < count < 2^31`
  (preventing adjacent same-direction counts such as `[.absorb (2^30), .absorb (2^30)]` from
  overflowing 31 bits after `SafeHasher` coalescing). -/
def IOPattern.valid (pat : IOPattern) : Bool :=
  !pat.isEmpty && pat.all SpongeOp.valid && (IOPattern.normalize pat).all SpongeOp.valid

/-- Prepend `.absorb a` to `rest` when `a > 0`, or return `rest` unchanged when `a = 0`. -/
def IOPattern.mkAbsorb (a : Nat) (rest : IOPattern) : IOPattern :=
  if a = 0 then rest else .absorb a :: rest

/-- Consume one `absorb` element from the front of a normalized remaining `IOPattern`.
Returns `some rest'` when the head is `.absorb n` with `n ≥ 1`, and `none` otherwise. -/
def IOPattern.stepAbsorb : IOPattern → Option IOPattern
  | .absorb n :: rest =>
      if n == 0 then none
      else if n == 1 then some rest
      else some (.absorb (n - 1) :: rest)
  | _ => none

/-- Consume one `squeeze` element from the front of a normalized remaining `IOPattern`.
Returns `some rest'` when the head is `.squeeze n` with `n ≥ 1`, and `none` otherwise. -/
def IOPattern.stepSqueeze : IOPattern → Option IOPattern
  | .squeeze n :: rest =>
      if n == 0 then none
      else if n == 1 then some rest
      else some (.squeeze (n - 1) :: rest)
  | _ => none

/-- Consume `m` consecutive `absorb` elements from a normalized remaining `IOPattern`.
`m = 0` is a no-op returning `some pat`. -/
def IOPattern.stepAbsorbN : Nat → IOPattern → Option IOPattern
  | 0, pat => some pat
  | m + 1, pat =>
      match pat.stepAbsorb with
      | some pat' => stepAbsorbN m pat'
      | none => none

/-- Consume `m` consecutive `squeeze` elements from a normalized remaining `IOPattern`.
`m = 0` is a no-op returning `some pat`. -/
def IOPattern.stepSqueezeN : Nat → IOPattern → Option IOPattern
  | 0, pat => some pat
  | m + 1, pat =>
      match pat.stepSqueeze with
      | some pat' => stepSqueezeN m pat'
      | none => none

@[simp] theorem IOPattern.stepAbsorbN_zero (pat : IOPattern) :
    IOPattern.stepAbsorbN 0 pat = some pat := rfl

@[simp] theorem IOPattern.stepSqueezeN_zero (pat : IOPattern) :
    IOPattern.stepSqueezeN 0 pat = some pat := rfl

@[simp] theorem IOPattern.stepAbsorbN_nil_getD (m : Nat) :
    (IOPattern.stepAbsorbN m []).getD [] = [] := by
  cases m <;> rfl

@[simp] theorem IOPattern.stepSqueezeN_nil_getD (m : Nat) :
    (IOPattern.stepSqueezeN m []).getD [] = [] := by
  cases m <;> rfl

theorem IOPattern.normalize_absorb_squeeze {n m : Nat} (hn : 0 < n) (hm : 0 < m) :
    IOPattern.normalize [.absorb n, .squeeze m] = [.absorb n, .squeeze m] := by
  have hn0 : (n == 0) = false := beq_false_of_ne (by omega)
  have hm0 : (m == 0) = false := beq_false_of_ne (by omega)
  simp [IOPattern.normalize, SpongeOp.count, SpongeOp.matches, hn0, hm0]

theorem IOPattern.valid_absorb_squeeze {n m : Nat} (hn : 0 < n) (hnB : n < SpongeOp.countBound)
    (hm : 0 < m) (hmB : m < SpongeOp.countBound) :
    IOPattern.valid [.absorb n, .squeeze m] = true := by
  rw [IOPattern.valid, IOPattern.normalize_absorb_squeeze hn hm]
  simp [SpongeOp.valid, SpongeOp.count, hn, hnB, hm, hmB]

theorem IOPattern.stepAbsorb_mkAbsorb {a : Nat} {rest : IOPattern} (ha : 0 < a) :
    IOPattern.stepAbsorb (IOPattern.mkAbsorb a rest) =
      some (IOPattern.mkAbsorb (a - 1) rest) := by
  have ha0 : a ≠ 0 := by omega
  have ha0b : (a == 0) = false := beq_false_of_ne ha0
  simp only [IOPattern.mkAbsorb, ha0, ↓reduceIte, IOPattern.stepAbsorb, ha0b, Bool.false_eq_true]
  by_cases ha1 : a = 1
  · subst ha1; simp
  · have ha1b : (a == 1) = false := beq_false_of_ne ha1
    have hsub : a - 1 ≠ 0 := by omega
    simp [ha1b, hsub]

theorem IOPattern.stepAbsorbN_mkAbsorb {m a : Nat} {rest : IOPattern} (hle : m ≤ a) :
    IOPattern.stepAbsorbN m (IOPattern.mkAbsorb a rest) =
      some (IOPattern.mkAbsorb (a - m) rest) := by
  induction m generalizing a with
  | zero => simp
  | succ m ih =>
      have ha : 0 < a := by omega
      simp only [IOPattern.stepAbsorbN, IOPattern.stepAbsorb_mkAbsorb ha]
      have hsub := ih (a := a - 1) (by omega)
      rw [hsub]
      congr 2
      omega

theorem IOPattern.stepSqueeze_one (rest : IOPattern) :
    IOPattern.stepSqueeze (.squeeze 1 :: rest) = some rest := rfl

theorem IOPattern.stepSqueeze_ge_two {n : Nat} (hn : 2 ≤ n) (rest : IOPattern) :
    IOPattern.stepSqueeze (.squeeze n :: rest) = some (.squeeze (n - 1) :: rest) := by
  have h0 : (n == 0) = false := beq_false_of_ne (by omega)
  have h1 : (n == 1) = false := beq_false_of_ne (by omega)
  simp [IOPattern.stepSqueeze, h0, h1]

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
modulo `2^128`, and finalizes with `domainSep.toNat`.

Note (AUD-36): preserves Neptune's wrapping `u128` arithmetic bit-for-bit (which is linear modulo
`2^128` across adjacent multi-op shifts). Callers should validate patterns with `IOPattern.valid`
(enforced by `Transcript.initPatternGadget` and `ioPatternTag?`); all production transcripts use
`[.absorb n, .squeeze 1]`, for which the tag is injective in `n` for `0 < n < 2^31`. -/
def ioPatternTag (pat : IOPattern) (domainSep : UInt32 := 0) : Nat :=
  let h := pat.foldl SafeHasher.updateOp SafeHasher.init
  (h.finishOp.update domainSep.toNat).state

/-- Checked SAFE I/O-pattern tag: returns `some (ioPatternTag pat domainSep)` when
`IOPattern.valid pat` holds, and `none` otherwise (AUD-36). -/
def ioPatternTag? (pat : IOPattern) (domainSep : UInt32 := 0) : Option Nat :=
  if pat.valid then some (ioPatternTag pat domainSep) else none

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

/-- Custom domain tag for Pallas IPA inner-product generator `U_ipa` (`id = 8`, D80). -/
def ipaInnerProdPallasTag : Nat := customTag 8

/-- Custom domain tag for Vesta IPA inner-product generator `U_ipa` (`id = 9`, D80). -/
def ipaInnerProdVestaTag : Nat := customTag 9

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
  , ("lurkSym", lurkSymTag)
  , ("ipaInnerProdPallas", ipaInnerProdPallasTag)
  , ("ipaInnerProdVesta", ipaInnerProdVestaTag) ]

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
