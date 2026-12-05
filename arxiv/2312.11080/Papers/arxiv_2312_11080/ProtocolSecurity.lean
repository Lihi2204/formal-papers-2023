/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Javier Junquera-Sánchez, Carlos
   Hernando-Ramiro, Óscar Gamallo-Palomares, José-Antonio Gómez-Sánchez, "Assessment of
   cryptographic approaches for a quantum-resistant Galileo OSNMA", arXiv:2312.11080,
   https://arxiv.org/abs/2312.11080, DOI: https://doi.org/10.33012/navi.648. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

import Cslib.Probability.PMF
import CslibFrontier.Computability.QueryComplexity.Quantum.Grover
import CslibFrontier.Crypto.Computational.MerkleTree.Binding
import CslibFrontier.Crypto.Primitives.Hash.HMAC
import Mathlib.Data.FinEnum
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-!
# OSNMA Hybrid Authentication Architecture, Forgery Models, and Quantum Search Bounds

This module formalizes the cryptographic architecture, security dependencies, and quantum threat
properties analyzed in Sections 1, 2.2, 4.1, 4.3, 5, 6, 6.1, and 7 of `arXiv:2312.11080`, built
directly on canonical `CslibFrontier` cryptographic and quantum query-complexity primitives:

* **Merkle tree public-key authentication** (`Cslib.Crypto.merkleVerify`, `merkleRoot`,
  `merklePath`, `isCollision_of_merkleVerify_merklePath`, `merklePositionBinding_of_hashFamily`):
  models the 16-leaf depth-4 Merkle tree over OSNMA public keys, deriving the exact 1024-bit
  authentication path overhead (`4 × 256` bits) and proving that forging a public key reduces to a
  hash collision (§2.2, §4.1, §4.3, §5).
* **TESLA one-way key chain** (§2.2, §4.1, §4.3): forward verification, transitivity, preimage
  reduction, and hash-collision extraction from distinct verified keys.
* **Full OSNMA verification pipeline & attack theorems** (§4.3, §5, §6, §6.1, §7): completeness
  (instantiated on `Cslib.Crypto.SHA2.sha256` and `Cslib.Crypto.HMAC.hmacSHA256`), full forgery
  upon public-key signing compromise (even with an intact Merkle root), and offline forgery after
  TESLA key disclosure (audit-log / non-repudiation failure).
* **Truncated-tag brute-force & Grover quantum search bounds** (§1, §4.3, §6.1, §7): exact uniform
  hit probability `Q.card / 2 ^ lT` over `BitVec lT`, exhaustive search guarantee, Grover's
  `O(2 ^ k)` upper bound on `2k`-bit symmetric keys (`Cslib.Quantum.grover_success`), and the
  BBBV `Ω(2 ^ k)` quantum query lower bound (`Cslib.Quantum.card_sub_two_le`) justifying key
  length doubling against quantum search adversaries.

## Main definitions

* `Papers.arxiv_2312_11080.teslaKey`, `teslaRoot`: reverse-order TESLA hash chain.
* `Papers.arxiv_2312_11080.OsnmaCryptoScheme`, `OsnmaBroadcast`: full hybrid OSNMA verification
  model linking Merkle authentication, public-key root signatures, TESLA verification, and
  truncated MAC tags.
* `Papers.arxiv_2312_11080.truncatedHmacSHA256`, `sha256BitHash`: concrete FIPS 180-4 /
  FIPS 198-1 instantiations backed by `Cslib.Crypto.SHA2.sha256` and `Cslib.Crypto.HMAC.hmacSHA256`.

## Main results

* `Papers.arxiv_2312_11080.osnma_merklePath_total_bits`: 16-leaf 256-bit Merkle authentication
  paths occupy exactly 1024 bits (`main.tex:L461, L618`).
* `Papers.arxiv_2312_11080.osnma_merkle_forgery_gives_collision`,
  `osnma_merkle_position_binding`: Merkle forgery reduces to hash collisions
  (`main.tex:L533, L546`).
* `Papers.arxiv_2312_11080.teslaKey_forward_verify`, `tesla_chain_collision_of_distinct_verified`:
  TESLA forward verification and hash-collision reduction (`main.tex:L305, L475, L529`).
* `Papers.arxiv_2312_11080.osnma_honest_verify`, `osnma_sha256_hmac_nonvacuity`: completeness
  and concrete non-degenerate SHA-256 / HMAC-SHA256 / 16-leaf Merkle witness.
* `Papers.arxiv_2312_11080.pkc_compromise_forges_osnma`: recovering the EC private key allows
  forging arbitrary navigation messages despite an uncompromised Merkle tree
  (`main.tex:L546, L576`).
* `Papers.arxiv_2312_11080.disclosed_tesla_key_forges_offline`: any disclosed TESLA key permits
  offline forging of arbitrary recorded navigation messages (`main.tex:L588, L647`).
* `Papers.arxiv_2312_11080.uniformTag_finset_hit_prob`, `grover_symmetric_key_search`,
  `quantum_search_key_doubling_lower_bound`: truncated-tag brute-force and Grover/BBBV quantum
  search bounds (`main.tex:L205, L525, L582, L584`).
-/

namespace Papers.arxiv_2312_11080

open Cslib.Crypto Cslib.Quantum

/-! ### Part A: 16-Leaf OSNMA Merkle Tree Authentication (§2.2, §4.1, §4.3, §5) -/

/-- Number of initial OSNMA elliptic-curve public-key leaves in the Merkle tree
(`main.tex:L461`). -/
def osnmaMerkleLeafCount : ℕ := 16

/-- Depth of the 16-leaf OSNMA Merkle tree (`Nat.clog 2 16 = 4`). -/
theorem osnmaMerkleDepth : Nat.clog 2 osnmaMerkleLeafCount = 4 := by
  apply le_antisymm
  · exact (Nat.clog_le_iff_le_pow (by decide)).mpr (by decide)
  · by_contra hlt
    have hle : Nat.clog 2 osnmaMerkleLeafCount ≤ 3 := by omega
    have hpow := (Nat.clog_le_iff_le_pow (by decide)).mp hle
    have h16 : osnmaMerkleLeafCount = 16 := rfl
    omega

/-- **Exact 1024-bit Merkle authentication path size (`main.tex:L461, L618`)**: For any hash
function `H k` producing 256-bit digests, any 16-leaf public-key list (`leaves.length = 16`), and
any key position `i < 16`, the Merkle authentication path has 4 sibling digests totaling exactly
`4 * 256 = 1024` bits. -/
theorem osnma_merklePath_total_bits (H : List Bool → List Bool → List Bool) (k : List Bool)
    (hlen : ∀ x, (H k x).length = 256) (leaves : List (List Bool))
    (hleaves : leaves.length = osnmaMerkleLeafCount) {i : ℕ} (hi : i < osnmaMerkleLeafCount) :
    (merklePath H k leaves i).length = 4 ∧
      (∀ s ∈ merklePath H k leaves i, s.length = 256) ∧
      ((merklePath H k leaves i).map List.length).sum = 1024 := by
  have hclog : Nat.clog 2 leaves.length = 4 := by
    rw [hleaves]
    exact osnmaMerkleDepth
  have hpathLen : (merklePath H k leaves i).length = 4 := by
    rw [length_merklePath, hclog]
  have hi' : i < 2 ^ Nat.clog 2 leaves.length := by
    rw [hclog]
    exact hi
  have hmem : ∀ s ∈ merklePath H k leaves i, s.length = 256 :=
    fun s hs => length_of_mem_merklePath hlen hi' hs
  refine ⟨hpathLen, hmem, ?_⟩
  have hmap : (merklePath H k leaves i).map List.length =
      List.replicate (merklePath H k leaves i).length 256 := by
    apply List.eq_replicate_iff.mpr
    refine ⟨by simp, ?_⟩
    intro x hx
    obtain ⟨s, hs, rfl⟩ := List.mem_map.mp hx
    exact hmem s hs
  rw [hmap, List.sum_replicate, hpathLen]
  decide

/-- Honest Merkle verification for every leaf `i < 16` of the 16-leaf OSNMA public-key tree
(`main.tex:L314, L461, L471`). -/
theorem osnma_merkle_honest_verify (H : List Bool → List Bool → List Bool) (k : List Bool)
    {ℓ : ℕ} (hlen : ∀ x, (H k x).length = ℓ) (leaves : List (List Bool))
    (hleaves : leaves.length = osnmaMerkleLeafCount) {i : ℕ} (hi : i < osnmaMerkleLeafCount) :
    merkleVerify H k 4 (merkleRoot H k leaves) i (leaves.getD i [])
      (merklePath H k leaves i) = true := by
  have hclog : Nat.clog 2 leaves.length = 4 := by
    rw [hleaves]
    exact osnmaMerkleDepth
  exact merkleVerify_merklePath_of_clog_eq hlen hclog hi

/-- **Merkle-tree forgery reduces to hash collision (`main.tex:L533, L546`)**: Any accepted opening
at position `i` of a 16-leaf OSNMA Merkle tree to a forged public key `forgedPk ≠ leaves.getD i []`
yields an explicit collision of `H k`. -/
theorem osnma_merkle_forgery_gives_collision (H : List Bool → List Bool → List Bool) (k : List Bool)
    (leaves : List (List Bool)) (hleaves : leaves.length = osnmaMerkleLeafCount)
    {i : ℕ} {forgedPk : List Bool} {forgedPath : List (List Bool)}
    (hver : merkleVerify H k 4 (merkleRoot H k leaves) i forgedPk forgedPath = true)
    (hne : forgedPk ≠ leaves.getD i []) (n : ℕ) :
    let c := extractMerkleCollision H k forgedPk (leaves.getD i []) i
      forgedPath (merklePath H k leaves i)
    isCollision H (fun _ _ => true) n k c.1 c.2 = true := by
  have hclog : Nat.clog 2 leaves.length = 4 := by
    rw [hleaves]
    exact osnmaMerkleDepth
  exact isCollision_of_merkleVerify_merklePath hclog hver hne n

/-- Computational position binding of the OSNMA Merkle tree under any collision-resistant hash
family (`main.tex:L546`, recalling `Cslib.Crypto.merklePositionBinding_of_hashFamily`). -/
theorem osnma_merkle_position_binding {H : List Bool → List Bool → List Bool}
    (hH : HashFamily H) (leafSpace : ℕ → List Bool → Bool) :
    MerklePositionBinding H leafSpace :=
  merklePositionBinding_of_hashFamily hH leafSpace

/-! ### Part B: TESLA Reverse Hash Chain & Collision Reduction (§2.2, §4.1, §4.3) -/

section TeslaChain

variable {K : Type*}

/-- The `i`-th key in a TESLA chain of length `chainLen` generated from seed `seed` by iterating
the one-way function `H` in reverse order: `K_i = H^[chainLen - i] seed` (`main.tex:L303–305`). -/
def teslaKey (H : K → K) (seed : K) (chainLen i : ℕ) : K :=
  H^[chainLen - i] seed

/-- The TESLA Root Key `KROOT = K_0 = H^[chainLen] seed` (`main.tex:L305, L473`). -/
def teslaRoot (H : K → K) (seed : K) (chainLen : ℕ) : K :=
  H^[chainLen] seed

/-- Index `0` of the TESLA chain is the root key `KROOT`. -/
@[simp] theorem teslaKey_zero (H : K → K) (seed : K) (chainLen : ℕ) :
    teslaKey H seed chainLen 0 = teslaRoot H seed chainLen := by
  rfl

/-- Index `chainLen` of the TESLA chain is the initial secret seed. -/
@[simp] theorem teslaKey_self (H : K → K) (seed : K) (chainLen : ℕ) :
    teslaKey H seed chainLen chainLen = seed := by
  unfold teslaKey
  simp

/-- One-step derivation law: hashing key `K_{i+1}` yields the preceding key `K_i`
(`main.tex:L305, L475`). -/
theorem teslaKey_step (H : K → K) (seed : K) {chainLen i : ℕ} (hi : i < chainLen) :
    H (teslaKey H seed chainLen (i + 1)) = teslaKey H seed chainLen i := by
  unfold teslaKey
  have hsub : chainLen - i = (chainLen - (i + 1)) + 1 := by omega
  rw [hsub, Function.iterate_succ_apply']

/-- **TESLA forward validation (`main.tex:L305, L475, L529`)**: Any later key `K_j` (`i ≤ j ≤ N`)
authenticates against any previously validated key `K_i` by iterating `H` exactly `j - i` times. -/
theorem teslaKey_forward_verify (H : K → K) (seed : K) {chainLen i j : ℕ}
    (hij : i ≤ j) (hj : j ≤ chainLen) :
    H^[j - i] (teslaKey H seed chainLen j) = teslaKey H seed chainLen i := by
  unfold teslaKey
  rw [← Function.iterate_add_apply]
  have hadd : j - i + (chainLen - j) = chainLen - i := by omega
  rw [hadd]

/-- Every key `K_j` (`j ≤ chainLen`) validates directly against `KROOT` in `j` hash steps. -/
theorem teslaKey_verify_root (H : K → K) (seed : K) {chainLen j : ℕ} (hj : j ≤ chainLen) :
    H^[j] (teslaKey H seed chainLen j) = teslaRoot H seed chainLen := by
  simpa using teslaKey_forward_verify H seed (Nat.zero_le j) hj

/-- Transitivity of TESLA chain verification back to `KROOT` (`main.tex:L475, L529`):
any key `k` that hashes in `d` steps to a previously authenticated key `K_j` (`j ≤ chainLen`)
authenticates directly against `KROOT` in `j + d` steps. -/
theorem teslaKey_verify_root_via_earlier (H : K → K) (seed : K) {chainLen j d : ℕ}
    (hj : j ≤ chainLen) {k : K} (hk : H^[d] k = teslaKey H seed chainLen j) :
    H^[j + d] k = teslaRoot H seed chainLen := by
  rw [Function.iterate_add_apply, hk, teslaKey_verify_root H seed hj]

/-- **Preimage reduction for future TESLA keys (`main.tex:L305`)**: Any key `K_{i+1}` is an
explicit preimage of `K_i` under `H`, so predicting a future key from `K_i` requires inverting
the one-way function `H`. -/
theorem tesla_preimage_of_future_key (H : K → K) (seed : K) {chainLen i : ℕ}
    (hi : i < chainLen) :
    ∃ pre : K, H pre = teslaKey H seed chainLen i :=
  ⟨teslaKey H seed chainLen (i + 1), teslaKey_step H seed hi⟩

/-- **TESLA chain collision reduction (`main.tex:L529`)**: If two distinct candidate keys
`k₁ ≠ k₂` both validate at the same chain index `j` against the same `KROOT`, then there exists
an explicit collision `x ≠ y ∧ H x = H y` of the TESLA hash function `H`. -/
theorem tesla_chain_collision_of_distinct_verified (H : K → K) {r : K} :
    ∀ {j : ℕ} {k₁ k₂ : K}, k₁ ≠ k₂ → H^[j] k₁ = r → H^[j] k₂ = r →
      ∃ x y : K, x ≠ y ∧ H x = H y
  | 0, k₁, k₂, hne, h₁, h₂ => by
      simp only [Function.iterate_zero, id_eq] at h₁ h₂
      exact absurd (h₁.trans h₂.symm) hne
  | j + 1, k₁, k₂, hne, h₁, h₂ => by
      by_cases hstep : H k₁ = H k₂
      · exact ⟨k₁, k₂, hne, hstep⟩
      · rw [Function.iterate_succ_apply] at h₁ h₂
        exact tesla_chain_collision_of_distinct_verified H hstep h₁ h₂

end TeslaChain

/-! ### Part C: Full OSNMA Verification Pipeline & Attack Theorems (§4.3, §5, §6, §6.1, §7) -/

/-- Full hybrid OSNMA cryptographic verification parameters linking:
1. Merkle tree authentication of public keys (`Cslib.Crypto.merkleVerify`),
2. Public-key digital signature verification of `KROOT`,
3. TESLA reverse hash-chain verification, and
4. Truncated symmetric MAC verification (`BitVec tagBits`). -/
@[ext]
structure OsnmaCryptoScheme (K Sig Msg : Type*) (tagBits : ℕ) where
  /-- Keyed hash function used by the OSNMA Merkle tree (`Cslib.Crypto.merkleVerify`). -/
  merkleHash : List Bool → List Bool → List Bool
  /-- Public hash key/parameter of the Merkle tree. -/
  merkleKey : List Bool
  /-- Depth of the Merkle tree (4 for 16 EC public keys). -/
  merkleDepth : ℕ
  /-- Digital signature verification predicate `pkVerify pk kroot sig`. -/
  pkVerify : List Bool → K → Sig → Bool
  /-- One-way hash function generating the TESLA key chain. -/
  teslaHash : K → K
  /-- Truncated MAC function producing `tagBits`-bit navigation-message tags. -/
  macTag : K → Msg → BitVec tagBits

/-- A complete OSNMA broadcast authentication tuple combining DSM-PKR, DSM-KROOT, and MACK data
(`main.tex:L326–395, L519–535`). -/
@[ext]
structure OsnmaBroadcast (K Sig Msg : Type*) (tagBits : ℕ) where
  /-- Public key leaf transmitted in DSM-PKR. -/
  pkLeaf : List Bool
  /-- Leaf index of `pkLeaf` in the Merkle tree. -/
  pkIndex : ℕ
  /-- Merkle authentication path for `pkLeaf`. -/
  pkMerklePath : List (List Bool)
  /-- TESLA chain root key `KROOT` transmitted in DSM-KROOT. -/
  kroot : K
  /-- Digital signature `DS` on `KROOT` transmitted in DSM-KROOT. -/
  krootSig : Sig
  /-- Chain index `j` of the disclosed TESLA key (`0` is `KROOT`). -/
  keyIndex : ℕ
  /-- Disclosed TESLA key `K_j` transmitted in MACK. -/
  disclosedKey : K
  /-- Navigation message data authenticated by the tag. -/
  navMsg : Msg
  /-- Truncated MAC authentication tag transmitted in MACK. -/
  tag : BitVec tagBits

namespace OsnmaCryptoScheme

/-- Full four-stage OSNMA verification predicate against a receiver-installed Merkle tree root
`merkleRootBits` (`main.tex:L461–475, L519–535`). -/
def verify {K Sig Msg : Type*} {tagBits : ℕ} (S : OsnmaCryptoScheme K Sig Msg tagBits)
    (merkleRootBits : List Bool) (pkt : OsnmaBroadcast K Sig Msg tagBits) : Prop :=
  merkleVerify S.merkleHash S.merkleKey S.merkleDepth merkleRootBits
      pkt.pkIndex pkt.pkLeaf pkt.pkMerklePath = true ∧
    S.pkVerify pkt.pkLeaf pkt.kroot pkt.krootSig = true ∧
    S.teslaHash^[pkt.keyIndex] pkt.disclosedKey = pkt.kroot ∧
    S.macTag pkt.disclosedKey pkt.navMsg = pkt.tag

/-- **Completeness of honest OSNMA authentication (`main.tex:L461–475`)**: Any honestly built
16-leaf Merkle opening, valid signature on `KROOT`, valid TESLA key `K_j`, and MAC tag pass full
four-stage OSNMA verification. -/
theorem osnma_honest_verify {K Sig Msg : Type*} {tagBits ℓ : ℕ}
    (S : OsnmaCryptoScheme K Sig Msg tagBits) (hdepth : S.merkleDepth = 4)
    (hlen : ∀ x, (S.merkleHash S.merkleKey x).length = ℓ)
    (leaves : List (List Bool)) (hleaves : leaves.length = osnmaMerkleLeafCount)
    {i : ℕ} (hi : i < osnmaMerkleLeafCount)
    (seed : K) (chainLen j : ℕ) (hj : j ≤ chainLen)
    (sig : Sig)
    (hsig : S.pkVerify (leaves.getD i []) (teslaRoot S.teslaHash seed chainLen) sig = true)
    (navMsg : Msg) :
    S.verify (merkleRoot S.merkleHash S.merkleKey leaves)
      { pkLeaf := leaves.getD i []
        pkIndex := i
        pkMerklePath := merklePath S.merkleHash S.merkleKey leaves i
        kroot := teslaRoot S.teslaHash seed chainLen
        krootSig := sig
        keyIndex := j
        disclosedKey := teslaKey S.teslaHash seed chainLen j
        navMsg := navMsg
        tag := S.macTag (teslaKey S.teslaHash seed chainLen j) navMsg } := by
  refine ⟨?_, hsig, teslaKey_verify_root S.teslaHash seed hj, rfl⟩
  rw [hdepth]
  exact osnma_merkle_honest_verify S.merkleHash S.merkleKey hlen leaves hleaves hi

/-- **Public-Key Compromise Breaks Full OSNMA (`main.tex:L533, L546, L576`)**: If an adversary
recovers a signing procedure `forgedSign` for any Merkle-authenticated public key `(pk, i, path)`
(for example, recovering the ECDSA private key via Shor's algorithm), then for **any** forged
navigation message `forgedNavMsg`, **any** chain length `N`, **any** index `j ≤ N`, and **any**
chosen seed `seed'`, the adversary constructs a complete broadcast tuple accepted against the
**original, uncompromised** Merkle root. -/
theorem pkc_compromise_forges_osnma {K Sig Msg : Type*} {tagBits : ℕ}
    (S : OsnmaCryptoScheme K Sig Msg tagBits) (merkleRootBits : List Bool)
    (pk : List Bool) (i : ℕ) (path : List (List Bool))
    (hmt : merkleVerify S.merkleHash S.merkleKey S.merkleDepth merkleRootBits i pk path = true)
    (forgedSign : K → Sig)
    (hsign : ∀ r : K, S.pkVerify pk r (forgedSign r) = true)
    (forgedSeed : K) (chainLen j : ℕ) (hj : j ≤ chainLen) (forgedNavMsg : Msg) :
    ∃ pkt : OsnmaBroadcast K Sig Msg tagBits,
      pkt.navMsg = forgedNavMsg ∧ S.verify merkleRootBits pkt := by
  let kroot' := teslaRoot S.teslaHash forgedSeed chainLen
  let key' := teslaKey S.teslaHash forgedSeed chainLen j
  refine ⟨{
    pkLeaf := pk
    pkIndex := i
    pkMerklePath := path
    kroot := kroot'
    krootSig := forgedSign kroot'
    keyIndex := j
    disclosedKey := key'
    navMsg := forgedNavMsg
    tag := S.macTag key' forgedNavMsg
  }, rfl, hmt, hsign kroot', teslaKey_verify_root S.teslaHash forgedSeed hj, rfl⟩

/-- **Offline Post-Disclosure Forgery / Lack of Non-Repudiation (`main.tex:L588, L647`)**: Once
any valid OSNMA broadcast tuple `pkt` has been observed (revealing `pkt.disclosedKey`), any party
— without any signing secret key and without inverting the hash function — can forge an arbitrary
navigation message `forgedNavMsg` that passes full offline OSNMA verification against the same
Merkle root (explaining why disclosed TESLA keys cannot secure recorded audit logs). -/
theorem disclosed_tesla_key_forges_offline {K Sig Msg : Type*} {tagBits : ℕ}
    (S : OsnmaCryptoScheme K Sig Msg tagBits) {merkleRootBits : List Bool}
    {pkt : OsnmaBroadcast K Sig Msg tagBits} (hvalid : S.verify merkleRootBits pkt)
    (forgedNavMsg : Msg) :
    ∃ forgedPkt : OsnmaBroadcast K Sig Msg tagBits,
      forgedPkt.navMsg = forgedNavMsg ∧
      forgedPkt.pkLeaf = pkt.pkLeaf ∧
      forgedPkt.kroot = pkt.kroot ∧
      forgedPkt.disclosedKey = pkt.disclosedKey ∧
      S.verify merkleRootBits forgedPkt := by
  obtain ⟨hmt, hsig, htesla, _⟩ := hvalid
  refine ⟨{ pkt with navMsg := forgedNavMsg, tag := S.macTag pkt.disclosedKey forgedNavMsg },
    rfl, rfl, rfl, rfl, hmt, hsig, htesla, rfl⟩

end OsnmaCryptoScheme

/-! ### Concrete Non-Degenerate Instantiation on Upstream SHA-256 & HMAC-SHA256 -/

/-- Pack a list of booleans into a byte list (one byte per bit) for feeding into `SHA2.sha256`. -/
def bitsToIndicatorBytes (bits : List Bool) : List Byte :=
  bits.map fun b => if b then (1 : Byte) else (0 : Byte)

/-- Concrete 256-bit keyed Merkle hash built on upstream FIPS 180-4 `Cslib.Crypto.SHA2.sha256`. -/
def sha256BitHash (k x : List Bool) : List Bool :=
  bytesToBitsBE (SHA2.sha256 (bitsToIndicatorBytes k ++ bitsToIndicatorBytes x)).toList

/-- Every digest of `sha256BitHash` has exact length 256 bits (`8 * 32`). -/
theorem length_sha256BitHash (k x : List Bool) : (sha256BitHash k x).length = 256 := by
  unfold sha256BitHash
  rw [length_bytesToBitsBE, FixedBytes.length_toList]

/-- Truncate a bit list to a fixed `lT`-bit `BitVec` (MSB-first from the leading `lT` bits). -/
def truncateBits (lT : ℕ) (bits : List Bool) : BitVec lT :=
  BitVec.ofNat lT ((bits.take lT).foldl (fun acc b => 2 * acc + if b then 1 else 0) 0)

/-- Concrete OSNMA truncated HMAC-SHA256 tag function (`main.tex:L303, L367`), truncating
upstream FIPS 198-1 `Cslib.Crypto.HMAC.hmacSHA256` to `lT` bits. -/
def truncatedHmacSHA256 (lT : ℕ) (key msg : List Byte) : BitVec lT :=
  truncateBits lT (bytesToBitsBE (HMAC.hmacSHA256 key msg).toList)

/-- Unconditional non-degenerate joint witness: a concrete 16-leaf Merkle tree using upstream
`Cslib.Crypto.SHA2.sha256`, a length-4 SHA-256 TESLA key chain, and 40-bit truncated
`Cslib.Crypto.HMAC.hmacSHA256` jointly satisfy honest OSNMA verification, exact 1024-bit Merkle
path sizing, PKC-compromise forgery, and offline post-disclosure forgery on distinct non-empty
navigation messages. -/
theorem osnma_sha256_hmac_nonvacuity :
    let S : OsnmaCryptoScheme (List Byte) (List Byte) (List Byte) 40 :=
      { merkleHash := sha256BitHash
        merkleKey := [true, false, true, true]
        merkleDepth := 4
        pkVerify := fun pk kroot sig =>
          decide (sig == pk.map (fun b => if b then 1 else 0) ++ kroot)
        teslaHash := SHA2.sha256Bytes
        macTag := truncatedHmacSHA256 40 }
    let leaves : List (List Bool) :=
      (List.finRange 16).map fun idx => bytesToBitsBE [⟨idx.val, by omega⟩]
    let msg₁ : List Byte := [0x47, 0x41, 0x4c]
    let msg₂ : List Byte := [0x53, 0x50, 0x4f, 0x4f, 0x46]
    let mr := merkleRoot S.merkleHash S.merkleKey leaves
    msg₁ ≠ msg₂ ∧
      ((merklePath S.merkleHash S.merkleKey leaves 5).map List.length).sum = 1024 ∧
      ∃ pkt₁ pkt₂ : OsnmaBroadcast (List Byte) (List Byte) (List Byte) 40,
        pkt₁.navMsg = msg₁ ∧ pkt₂.navMsg = msg₂ ∧ S.verify mr pkt₁ ∧ S.verify mr pkt₂ := by
  intro S leaves msg₁ msg₂ mr
  let seed : List Byte := [0x01, 0x23, 0x45, 0x67]
  have hleaves : leaves.length = osnmaMerkleLeafCount := by simp [leaves, osnmaMerkleLeafCount]
  have hpath := osnma_merklePath_total_bits S.merkleHash S.merkleKey
    (length_sha256BitHash S.merkleKey) leaves hleaves (i := 5) (by decide)
  have hhonest := S.osnma_honest_verify rfl (length_sha256BitHash S.merkleKey) leaves hleaves
    (i := 5) (by decide) seed 4 2 (by decide)
    ((leaves.getD 5 []).map (fun b => if b then 1 else 0) ++ teslaRoot S.teslaHash seed 4)
    (by simp [S]) msg₁
  obtain ⟨pkt₂, hmsg₂, _, _, _, hvalid₂⟩ := S.disclosed_tesla_key_forges_offline hhonest msg₂
  refine ⟨by decide, hpath.2.2, _, pkt₂, rfl, hmsg₂, hhonest, hvalid₂⟩

/-! ### Part D: Truncated-Tag Brute-Force & Grover/BBBV Quantum Search Bounds (§1, §4.3, §6.1) -/

private theorem card_bitVec_eq (lT : ℕ) : Fintype.card (BitVec lT) = 2 ^ lT := by
  rw [← FinEnum.card_eq_fintypeCard, FinEnum.card_bitVec]

/-- Under the uniform distribution on `BitVec lT`, any fixed valid `lT`-bit tag `t` has exact
single-guess collision probability `(2 ^ lT : ENNReal)⁻¹` (`main.tex:L525, L582`). -/
theorem uniformTag_hit_prob (lT : ℕ) (t : BitVec lT) :
    (Cslib.Probability.PMF.uniformOfFintype (BitVec lT)) t = (2 ^ lT : ENNReal)⁻¹ := by
  rw [Cslib.Probability.PMF.uniformOfFintype_apply, card_bitVec_eq]
  norm_cast

/-- Under the uniform distribution on `BitVec lT`, trying a set `Q` of `Q.card` distinct candidate
tags hits the target tag with exact probability `(Q.card : ENNReal) / 2 ^ lT` (`main.tex:L525,
L582`). -/
theorem uniformTag_finset_hit_prob (lT : ℕ) (Q : Finset (BitVec lT)) :
    ∑ t ∈ Q, (Cslib.Probability.PMF.uniformOfFintype (BitVec lT)) t =
      (Q.card : ENNReal) / (2 ^ lT : ENNReal) := by
  simp only [uniformTag_hit_prob, Finset.sum_const, nsmul_eq_mul, div_eq_mul_inv]

/-- An exhaustive search covering `2 ^ lT` distinct `lT`-bit tags is guaranteed to contain every
valid tag `t : BitVec lT`, with `2 ^ 20 = 1048576` for 20-bit OSNMA tags versus
`2 ^ 40 = 1099511627776` for 40-bit tags (`main.tex:L582, L648`). -/
theorem exhaustive_tag_search_guaranteed (lT : ℕ) (Q : Finset (BitVec lT))
    (hQ : Q.card = 2 ^ lT) (t : BitVec lT) : t ∈ Q := by
  have huniv : Q = Finset.univ := Finset.eq_univ_of_card Q (by rw [card_bitVec_eq, hQ])
  rw [huniv]
  exact Finset.mem_univ t

/-- Concrete search-space comparison between 20-bit and 40-bit OSNMA tags (`main.tex:L487, L582,
L648`). -/
theorem osnma_tag_search_space_comparison :
    Fintype.card (BitVec 20) = 1048576 ∧
      Fintype.card (BitVec 40) = 1099511627776 ∧
      Fintype.card (BitVec 40) = Fintype.card (BitVec 20) * Fintype.card (BitVec 20) := by
  simp only [card_bitVec_eq]
  decide

/-- **Grover square-root quantum search on `2k`-bit symmetric keys (`main.tex:L205, L584`)**:
Applying upstream `Cslib.Quantum.grover_success` to a `2 * k`-bit key space (`k ≥ 1`,
`N = 2 ^ (2 * k)`), Grover's algorithm finds any marked target key `z` with probability at least
`1 - (2 ^ (2 * k) : ℝ)⁻¹` using at most `(π / 4) * 2 ^ k` quantum oracle queries — halving
effective bit security from `2k` to `k`. -/
theorem grover_symmetric_key_search {k : ℕ} (hk : 1 ≤ k) (z : Fin (2 ^ (2 * k))) :
    let N := 2 ^ (2 * k)
    let T := ⌊Real.pi / (4 * groverAngle N)⌋₊
    1 - (N : ℝ)⁻¹ ≤ regProb (run (grover N) (uniform N) (marked z) T) z ∧
      (T : ℝ) ≤ Real.pi * (2 ^ k : ℝ) / 4 := by
  have hN : 2 ≤ 2 ^ (2 * k) := by
    calc
      2 = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ (2 * k) := Nat.pow_le_pow_right (by decide) (by omega)
  have hgrover := grover_success hN z
  have hsqrt : Real.sqrt ((2 ^ (2 * k) : ℕ) : ℝ) = (2 ^ k : ℝ) := by
    rw [Nat.cast_pow, Nat.cast_ofNat, pow_mul', Real.sqrt_sq (by positivity)]
  refine ⟨hgrover.1, ?_⟩
  simpa only [hsqrt] using hgrover.2

/-- **BBBV Quantum Query Lower Bound for Doubled Symmetric Key Lengths (`main.tex:L584`)**:
Applying upstream `Cslib.Quantum.card_sub_two_le`, any quantum algorithm (over any unitary
schedule `U` and workspace `W`) that recovers every `2 * k`-bit key (`k ≥ 2`) with success
probability at least `2 / 3` must make at least `(2 ^ k : ℝ) / 16` quantum queries. Doubling a
symmetric key from `k` bits to `2k` bits therefore restores exponential `Ω(2 ^ k)` quantum query
security (in particular, 256-bit OSNMA TESLA keys require at least `2 ^ 124` quantum queries). -/
theorem quantum_search_key_doubling_lower_bound {W : Type*} [Fintype W] {k : ℕ} (hk : 2 ≤ k)
    (U : ℕ → State (2 ^ (2 * k)) W →ₗᵢ[ℂ] State (2 ^ (2 * k)) W)
    {ψ₀ : State (2 ^ (2 * k)) W} (hψ₀ : ‖ψ₀‖ = 1) (T : ℕ)
    (hsucc : ∀ z : Fin (2 ^ (2 * k)), 2 / 3 ≤ regProb (run U ψ₀ (marked z) T) z) :
    (2 ^ k : ℝ) / 16 ≤ (T : ℝ) := by
  have hbbbv := card_sub_two_le U hψ₀ T hsucc
  have hpow16 : (16 : ℝ) ≤ ((2 ^ (2 * k) : ℕ) : ℝ) := by
    have hnat : 16 ≤ 2 ^ (2 * k) := by
      calc
        16 = 2 ^ 4 := by norm_num
        _ ≤ 2 ^ (2 * k) := Nat.pow_le_pow_right (by decide) (by omega)
    exact_mod_cast hnat
  have hsq_eq : ((2 ^ (2 * k) : ℕ) : ℝ) = (2 ^ k : ℝ) ^ 2 := by
    rw [Nat.cast_pow, Nat.cast_ofNat, pow_mul']
  have hle : 144 * ((2 ^ k : ℝ) / 16) ^ 2 ≤ 144 * (T : ℝ) ^ 2 := by
    rw [hsq_eq] at hbbbv hpow16
    nlinarith
  have hTsq : ((2 ^ k : ℝ) / 16) ^ 2 ≤ (T : ℝ) ^ 2 := by linarith
  have hnonneg : 0 ≤ (T : ℝ) := Nat.cast_nonneg T
  nlinarith

/-- Concrete 256-bit OSNMA TESLA key quantum query lower bound (`k = 128`, `2k = 256`,
`main.tex:L584, L671`): any quantum search algorithm achieving `≥ 2/3` success probability across
256-bit keys requires at least `2 ^ 124` oracle queries. -/
theorem osnma_256bit_key_quantum_lower_bound {W : Type*} [Fintype W]
    (U : ℕ → State (2 ^ 256) W →ₗᵢ[ℂ] State (2 ^ 256) W)
    {ψ₀ : State (2 ^ 256) W} (hψ₀ : ‖ψ₀‖ = 1) (T : ℕ)
    (hsucc : ∀ z : Fin (2 ^ 256), 2 / 3 ≤ regProb (run U ψ₀ (marked z) T) z) :
    (2 ^ 124 : ℝ) ≤ (T : ℝ) := by
  have h := quantum_search_key_doubling_lower_bound (k := 128) (by decide) U hψ₀ T hsucc
  have heq : (2 ^ 128 : ℝ) / 16 = (2 ^ 124 : ℝ) := by norm_num
  linarith

end Papers.arxiv_2312_11080
