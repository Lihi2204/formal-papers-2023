module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alessandro Pino, Davide Margaria, Andrea
   Vesco, "Combining Decentralized IDentifiers with Proof of Membership to Enable Trust in IoT
   Networks", arXiv:2310.08163, https://arxiv.org/abs/2310.08163, DOI:
   https://doi.org/10.1109/ITNAC59571.2023.10368540. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Data.Finset.Card

import Mathlib.Data.Nat.Pairing
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Merkle Tree Proof of Membership for IoT DID Networks

This module formalizes Section II (`\label{sect:MT}`, `main.tex:152-236`) and the tree
hash-count combinatorics of Section IV.A (`main.tex:418-441`) of Pino, Margaria, and Vesco,
*Combining Decentralized IDentifiers with Proof of Membership to Enable Trust in IoT Networks*
(`arXiv:2310.08163`).

## Main definitions

- `Papers.arxiv_2310_08163.MerkleTree`: full binary Merkle tree of depth `d` storing `2^d`
  Decentralized IDentifier (DID) indices at its leaves.
- `Papers.arxiv_2310_08163.TreePos`: leaf position in a full binary tree of depth `d`.
- `Papers.arxiv_2310_08163.MerkleProof`: sibling authentication path of length `d`.
- `Papers.arxiv_2310_08163.TrustedRootList`: Trusted Party (TP) signed list of trusted roots
  `{ROOT_1, ..., ROOT_N, ROOT_TP; TS; Signature_{sk_TP}}` (`main.tex:180`).
- `Papers.arxiv_2310_08163.MerkleAuthPayload` and
  `Papers.arxiv_2310_08163.verifyMerkleAuth`: nonce-authenticated DID ownership and Merkle
  proof-of-membership verification (`main.tex:192-197`).

## Main results

- `MerkleTree.leafCount_eq`, `MerkleTree.internalCount_eq`, `MerkleTree.buildHashCount_eq`:
  exact leaf (`2^d`), internal node (`2^d - 1`), and tree-construction hash (`2 * 2^d - 1`)
  counts (`main.tex:431`).
- `MerkleProof.siblings_length` and `MerkleProof.verifyHashCount_eq`: exact sibling proof
  length `d` and verification hash count `d + 1` (`main.tex:229, 436`).
- `MerkleProof.verify_authPath`: completeness of honest Merkle membership verification.
- `merkleVerify_fourLeaves_did1`: exact reproduction of the four-DID Merkle tree example
  (`main.tex:190, 195`, Fig. 3).
- `MerkleProof.verify_soundness` and `MerkleProof.verify_eq_root_iff_of_injective`:
  constructive collision extraction and binding under collision-free hashing (`main.tex:231`).
- `verifyMerkleAuth_honest`, `verifyMerkleAuth_keyRotation_noTpUpdate`,
  `verifyMerkleAuth_revocation`: completeness, TP-free intra-tree key rotation
  (`main.tex:204`), and root-list revocation (`main.tex:212`).
- `merkleMembership_nonvacuity`: unconditional non-degenerate witness on a 4-leaf DID tree.
-/

public section

namespace Papers.arxiv_2310_08163

universe u v

/-- A full binary Merkle tree of depth `d` storing `2^d` DID indices at its leaves
(`main.tex:169-173`). -/
inductive MerkleTree (α : Type u) : ℕ → Type u where
  /-- A leaf holding a single DID index. -/
  | leaf (val : α) : MerkleTree α 0
  /-- An internal node combining left and right subtrees of equal depth `d`. -/
  | node {d : ℕ} (left right : MerkleTree α d) : MerkleTree α (d + 1)

/-- A root-to-leaf path identifying one of the `2^d` leaves in a depth-`d` `MerkleTree`. -/
inductive TreePos : ℕ → Type where
  /-- The unique leaf of a depth-`0` tree. -/
  | here : TreePos 0
  /-- Descend into the left subtree. -/
  | goLeft {d : ℕ} (p : TreePos d) : TreePos (d + 1)
  /-- Descend into the right subtree. -/
  | goRight {d : ℕ} (p : TreePos d) : TreePos (d + 1)

/-- A Merkle proof of membership (sibling authentication path) of depth `d` (`main.tex:189-195`).
At each level from root down to leaf, it records whether the target leaf lies in the left or
right subtree together with the complementary sibling digest. -/
inductive MerkleProof (Digest : Type u) : ℕ → Type u where
  /-- Empty authentication path for a depth-`0` tree. -/
  | root : MerkleProof Digest 0
  /-- Target leaf is in the left subtree; `sibling` is the right subtree's root digest. -/
  | leftChild {d : ℕ} (sibling : Digest) (rest : MerkleProof Digest d) : MerkleProof Digest (d + 1)
  /-- Target leaf is in the right subtree; `sibling` is the left subtree's root digest. -/
  | rightChild {d : ℕ} (sibling : Digest) (rest : MerkleProof Digest d) :
      MerkleProof Digest (d + 1)

namespace MerkleTree

/-- Retrieve the DID index stored at leaf position `p`. -/
def leafAt {α : Type u} : {d : ℕ} → MerkleTree α d → TreePos d → α
  | _, .leaf val, .here => val
  | _, .node left _, .goLeft p => left.leafAt p
  | _, .node _ right, .goRight p => right.leafAt p

@[simp]
theorem leafAt_leaf {α : Type u} (val : α) : (MerkleTree.leaf val).leafAt .here = val := by rfl

@[simp]
theorem leafAt_node_goLeft {α : Type u} {d : ℕ} (l r : MerkleTree α d) (p : TreePos d) :
    (MerkleTree.node l r).leafAt (.goLeft p) = l.leafAt p := by rfl

@[simp]
theorem leafAt_node_goRight {α : Type u} {d : ℕ} (l r : MerkleTree α d) (p : TreePos d) :
    (MerkleTree.node l r).leafAt (.goRight p) = r.leafAt p := by rfl

/-- Number of leaves in a `MerkleTree`. -/
def leafCount {α : Type u} : {d : ℕ} → MerkleTree α d → ℕ
  | _, .leaf _ => 1
  | _, .node left right => left.leafCount + right.leafCount

/-- Number of internal (non-leaf) nodes in a `MerkleTree`. -/
def internalCount {α : Type u} : {d : ℕ} → MerkleTree α d → ℕ
  | _, .leaf _ => 0
  | _, .node left right => left.internalCount + right.internalCount + 1

/-- Total number of hash evaluations required to build a `MerkleTree` from its leaf indices:
one leaf hash per leaf plus one pair hash per internal node (`main.tex:171-172, 431`). -/
def buildHashCount {α : Type u} : {d : ℕ} → MerkleTree α d → ℕ
  | _, .leaf _ => 1
  | _, .node left right => left.buildHashCount + right.buildHashCount + 1

/-- A depth-`d` full binary Merkle tree has exactly `2^d` leaves. -/
theorem leafCount_eq {α : Type u} : {d : ℕ} → (t : MerkleTree α d) → t.leafCount = 2 ^ d
  | 0, .leaf _ => rfl
  | d + 1, .node left right => by
    simp only [leafCount, leafCount_eq left, leafCount_eq right]
    ring

/-- A depth-`d` full binary Merkle tree has exactly `2^d - 1` internal nodes. -/
theorem internalCount_eq {α : Type u} : {d : ℕ} → (t : MerkleTree α d) →
    t.internalCount = 2 ^ d - 1
  | 0, .leaf _ => rfl
  | d + 1, .node left right => by
    have hpow : 1 ≤ 2 ^ d := Nat.one_le_two_pow
    simp only [internalCount, internalCount_eq left, internalCount_eq right]
    have h2 : 2 ^ (d + 1) = 2 ^ d + 2 ^ d := by ring
    omega

/-- Total tree-construction hash count equals `leafCount + internalCount`. -/
theorem buildHashCount_eq_add {α : Type u} : {d : ℕ} → (t : MerkleTree α d) →
    t.buildHashCount = t.leafCount + t.internalCount
  | 0, .leaf _ => rfl
  | d + 1, .node left right => by
    simp only [buildHashCount, leafCount, internalCount,
      buildHashCount_eq_add left, buildHashCount_eq_add right]
    omega

/-- Building a Merkle tree with `k = 2^d` leaves requires exactly `2k - 1` hash evaluations
(`main.tex:431`). -/
theorem buildHashCount_eq {α : Type u} {d : ℕ} (t : MerkleTree α d) :
    t.buildHashCount = 2 * 2 ^ d - 1 := by
  have hpow : 1 ≤ 2 ^ d := Nat.one_le_two_pow
  rw [buildHashCount_eq_add, leafCount_eq, internalCount_eq]
  omega

/-- Building a Merkle tree requires `2 * t.leafCount - 1` hash evaluations (`main.tex:431`). -/
theorem buildHashCount_eq_two_mul_leafCount_sub_one {α : Type u} {d : ℕ} (t : MerkleTree α d) :
    t.buildHashCount = 2 * t.leafCount - 1 := by
  rw [buildHashCount_eq, leafCount_eq]

/-- Compute the Merkle root digest from leaf hash `hashLeaf` and internal pair hash `hashPair`
(`main.tex:171-172`). -/
def root {α : Type u} {D : Type v} (hashLeaf : α → D) (hashPair : D → D → D) :
    {d : ℕ} → MerkleTree α d → D
  | _, .leaf val => hashLeaf val
  | _, .node left right => hashPair (left.root hashLeaf hashPair) (right.root hashLeaf hashPair)

@[simp]
theorem root_leaf {α : Type u} {D : Type v} (hashLeaf : α → D) (hashPair : D → D → D) (val : α) :
    (MerkleTree.leaf val).root hashLeaf hashPair = hashLeaf val := by rfl

@[simp]
theorem root_node {α : Type u} {D : Type v} (hashLeaf : α → D) (hashPair : D → D → D)
    {d : ℕ} (l r : MerkleTree α d) :
    (MerkleTree.node l r).root hashLeaf hashPair =
      hashPair (l.root hashLeaf hashPair) (r.root hashLeaf hashPair) := by rfl

/-- Generate the sibling authentication path (proof of membership) for leaf position `p`
(`main.tex:189-190`). -/
def authPath {α : Type u} {D : Type v} (hashLeaf : α → D) (hashPair : D → D → D) :
    {d : ℕ} → MerkleTree α d → TreePos d → MerkleProof D d
  | _, .leaf _, .here => .root
  | _, .node left right, .goLeft p =>
      .leftChild (right.root hashLeaf hashPair) (left.authPath hashLeaf hashPair p)
  | _, .node left right, .goRight p =>
      .rightChild (left.root hashLeaf hashPair) (right.authPath hashLeaf hashPair p)

@[simp]
theorem authPath_leaf {α : Type u} {D : Type v} (hashLeaf : α → D) (hashPair : D → D → D)
    (val : α) :
    (MerkleTree.leaf val).authPath hashLeaf hashPair .here = .root := by rfl

@[simp]
theorem authPath_node_goLeft {α : Type u} {D : Type v} (hashLeaf : α → D) (hashPair : D → D → D)
    {d : ℕ} (l r : MerkleTree α d) (p : TreePos d) :
    (MerkleTree.node l r).authPath hashLeaf hashPair (.goLeft p) =
      .leftChild (r.root hashLeaf hashPair) (l.authPath hashLeaf hashPair p) := by rfl

@[simp]
theorem authPath_node_goRight {α : Type u} {D : Type v} (hashLeaf : α → D) (hashPair : D → D → D)
    {d : ℕ} (l r : MerkleTree α d) (p : TreePos d) :
    (MerkleTree.node l r).authPath hashLeaf hashPair (.goRight p) =
      .rightChild (l.root hashLeaf hashPair) (r.authPath hashLeaf hashPair p) := by rfl

/-- Construct the 4-leaf Merkle tree from four DID indices (`main.tex:161-165, 190`, Fig. 3). -/
def fourLeaves {α : Type u} (idx₁ idx₂ idx₃ idx₄ : α) : MerkleTree α 2 :=
  .node (.node (.leaf idx₁) (.leaf idx₂)) (.node (.leaf idx₃) (.leaf idx₄))

end MerkleTree

namespace MerkleProof

/-- Extract the leaf position encoded by a `MerkleProof`. -/
def pos {D : Type u} : {d : ℕ} → MerkleProof D d → TreePos d
  | _, .root => .here
  | _, .leftChild _ rest => .goLeft rest.pos
  | _, .rightChild _ rest => .goRight rest.pos

@[simp]
theorem pos_root {D : Type u} : (MerkleProof.root (Digest := D)).pos = .here := by rfl

@[simp]
theorem pos_leftChild {D : Type u} {d : ℕ} (sib : D) (rest : MerkleProof D d) :
    (MerkleProof.leftChild sib rest).pos = .goLeft rest.pos := by rfl

@[simp]
theorem pos_rightChild {D : Type u} {d : ℕ} (sib : D) (rest : MerkleProof D d) :
    (MerkleProof.rightChild sib rest).pos = .goRight rest.pos := by rfl

/-- The position recorded by an honestly generated authentication path equals `p`. -/
theorem pos_authPath {α : Type u} {D : Type v} (hashLeaf : α → D) (hashPair : D → D → D) :
    {d : ℕ} → (t : MerkleTree α d) → (p : TreePos d) →
      (t.authPath hashLeaf hashPair p).pos = p
  | 0, .leaf _, .here => rfl
  | d + 1, .node left _, .goLeft p => by
    simp only [MerkleTree.authPath_node_goLeft, pos_leftChild,
      pos_authPath hashLeaf hashPair left p]
  | d + 1, .node _ right, .goRight p => by
    simp only [MerkleTree.authPath_node_goRight, pos_rightChild,
      pos_authPath hashLeaf hashPair right p]

/-- Bottom-to-top list of sibling digests `(Sib_1, ..., Sib_d)` carried by a `MerkleProof`
(`main.tex:190`). -/
def siblings {D : Type u} : {d : ℕ} → MerkleProof D d → List D
  | _, .root => []
  | _, .leftChild sib rest => rest.siblings ++ [sib]
  | _, .rightChild sib rest => rest.siblings ++ [sib]

@[simp]
theorem siblings_root {D : Type u} : (MerkleProof.root (Digest := D)).siblings = [] := by rfl

@[simp]
theorem siblings_leftChild {D : Type u} {d : ℕ} (sib : D) (rest : MerkleProof D d) :
    (MerkleProof.leftChild sib rest).siblings = rest.siblings ++ [sib] := by rfl

@[simp]
theorem siblings_rightChild {D : Type u} {d : ℕ} (sib : D) (rest : MerkleProof D d) :
    (MerkleProof.rightChild sib rest).siblings = rest.siblings ++ [sib] := by rfl

/-- A Merkle membership proof in a tree of depth `d` (with `k = 2^d` leaves) carries exactly
`d = log_2(k)` sibling digests (`main.tex:229`). -/
theorem siblings_length {D : Type u} : {d : ℕ} → (proof : MerkleProof D d) →
    proof.siblings.length = d
  | 0, .root => rfl
  | d + 1, .leftChild _ rest => by
    simp only [siblings_leftChild, List.length_append, List.length_cons, List.length_nil,
      siblings_length rest]
  | d + 1, .rightChild _ rest => by
    simp only [siblings_rightChild, List.length_append, List.length_cons, List.length_nil,
      siblings_length rest]

/-- Number of hash evaluations performed during Merkle proof verification: one leaf hash
`H(idx)` plus one pair hash per sibling level (`main.tex:195, 436`). -/
def verifyHashCount {D : Type u} : {d : ℕ} → MerkleProof D d → ℕ
  | _, .root => 1
  | _, .leftChild _ rest => rest.verifyHashCount + 1
  | _, .rightChild _ rest => rest.verifyHashCount + 1

/-- Verifying a Merkle proof of depth `d` (`k = 2^d` leaves) requires exactly `d + 1` hash
evaluations, matching `h * (log_2(k) + 1)` (`main.tex:436`). -/
theorem verifyHashCount_eq {D : Type u} : {d : ℕ} → (proof : MerkleProof D d) →
    proof.verifyHashCount = d + 1
  | 0, .root => rfl
  | d + 1, .leftChild _ rest => by
    simp only [verifyHashCount, verifyHashCount_eq rest]
  | d + 1, .rightChild _ rest => by
    simp only [verifyHashCount, verifyHashCount_eq rest]

/-- Recompute the candidate Merkle root bottom-up from a leaf digest and a `MerkleProof`
(`main.tex:195`). -/
def verifyDigest {D : Type u} (hashPair : D → D → D) (leafHash : D) :
    {d : ℕ} → MerkleProof D d → D
  | _, .root => leafHash
  | _, .leftChild sib rest => hashPair (rest.verifyDigest hashPair leafHash) sib
  | _, .rightChild sib rest => hashPair sib (rest.verifyDigest hashPair leafHash)

@[simp]
theorem verifyDigest_root {D : Type u} (hashPair : D → D → D) (leafHash : D) :
    (MerkleProof.root (Digest := D)).verifyDigest hashPair leafHash = leafHash := by rfl

@[simp]
theorem verifyDigest_leftChild {D : Type u} {d : ℕ} (hashPair : D → D → D) (leafHash sib : D)
    (rest : MerkleProof D d) :
    (MerkleProof.leftChild sib rest).verifyDigest hashPair leafHash =
      hashPair (rest.verifyDigest hashPair leafHash) sib := by rfl

@[simp]
theorem verifyDigest_rightChild {D : Type u} {d : ℕ} (hashPair : D → D → D) (leafHash sib : D)
    (rest : MerkleProof D d) :
    (MerkleProof.rightChild sib rest).verifyDigest hashPair leafHash =
      hashPair sib (rest.verifyDigest hashPair leafHash) := by rfl

/-- Recompute the candidate Merkle root from a DID index `idx` and a `MerkleProof`
(`main.tex:194-195`). -/
def verify {α : Type u} {D : Type v} (hashLeaf : α → D) (hashPair : D → D → D)
    {d : ℕ} (idx : α) (proof : MerkleProof D d) : D :=
  proof.verifyDigest hashPair (hashLeaf idx)

@[simp]
theorem verify_root {α : Type u} {D : Type v} (hashLeaf : α → D) (hashPair : D → D → D) (idx : α) :
    (MerkleProof.root (Digest := D)).verify hashLeaf hashPair idx = hashLeaf idx := by rfl

@[simp]
theorem verify_leftChild {α : Type u} {D : Type v} (hashLeaf : α → D) (hashPair : D → D → D)
    {d : ℕ} (idx : α) (sib : D) (rest : MerkleProof D d) :
    (MerkleProof.leftChild sib rest).verify hashLeaf hashPair idx =
      hashPair (rest.verify hashLeaf hashPair idx) sib := by rfl

@[simp]
theorem verify_rightChild {α : Type u} {D : Type v} (hashLeaf : α → D) (hashPair : D → D → D)
    {d : ℕ} (idx : α) (sib : D) (rest : MerkleProof D d) :
    (MerkleProof.rightChild sib rest).verify hashLeaf hashPair idx =
      hashPair sib (rest.verify hashLeaf hashPair idx) := by rfl

/-- **Completeness of Merkle Proof of Membership** (`main.tex:189-197`): for any tree `t` of
depth `d` and any leaf position `p`, verifying `(t.leafAt p, t.authPath hashLeaf hashPair p)`
reconstructs `t.root hashLeaf hashPair`. -/
theorem verify_authPath {α : Type u} {D : Type v} (hashLeaf : α → D) (hashPair : D → D → D) :
    {d : ℕ} → (t : MerkleTree α d) → (p : TreePos d) →
      (t.authPath hashLeaf hashPair p).verify hashLeaf hashPair (t.leafAt p) =
        t.root hashLeaf hashPair
  | 0, .leaf _, .here => rfl
  | d + 1, .node left right, .goLeft p => by
    simp only [MerkleTree.authPath_node_goLeft, MerkleTree.leafAt_node_goLeft,
      verify_leftChild, MerkleTree.root_node, verify_authPath hashLeaf hashPair left p]
  | d + 1, .node left right, .goRight p => by
    simp only [MerkleTree.authPath_node_goRight, MerkleTree.leafAt_node_goRight,
      verify_rightChild, MerkleTree.root_node, verify_authPath hashLeaf hashPair right p]

end MerkleProof

/-- Existence of a collision in the internal pair hash `hashPair`. -/
def HasPairCollision {D : Type u} (hashPair : D → D → D) : Prop :=
  ∃ a₁ b₁ a₂ b₂ : D, (a₁ ≠ a₂ ∨ b₁ ≠ b₂) ∧ hashPair a₁ b₁ = hashPair a₂ b₂

/-- Existence of a collision in the leaf hash `hashLeaf`. -/
def HasLeafCollision {α : Type u} {D : Type v} (hashLeaf : α → D) : Prop :=
  ∃ x₁ x₂ : α, x₁ ≠ x₂ ∧ hashLeaf x₁ = hashLeaf x₂

/-- **Constructive Soundness / Collision Extraction** (`main.tex:195-197, 231`): whenever a
candidate pair `(idx, proof)` hashes to `t.root hashLeaf hashPair`, either `idx` is the exact
leaf of `t` at `proof.pos` and `proof` is its exact sibling authentication path, or there
exists an explicit collision in `hashPair` or `hashLeaf`. -/
theorem merkleVerify_soundness {α : Type u} {D : Type v}
    (hashLeaf : α → D) (hashPair : D → D → D) :
    {d : ℕ} → (t : MerkleTree α d) → (idx : α) → (proof : MerkleProof D d) →
      proof.verify hashLeaf hashPair idx = t.root hashLeaf hashPair →
      (idx = t.leafAt proof.pos ∧ proof = t.authPath hashLeaf hashPair proof.pos) ∨
        HasPairCollision hashPair ∨ HasLeafCollision hashLeaf
  | 0, .leaf val, idx, .root, h => by
    classical
    by_cases hidx : idx = val
    · exact Or.inl ⟨hidx, rfl⟩
    · exact Or.inr (Or.inr ⟨idx, val, hidx, h⟩)
  | d + 1, .node left right, idx, .leftChild sib rest, h => by
    classical
    simp only [MerkleProof.verify_leftChild, MerkleTree.root_node] at h
    by_cases hstep :
        rest.verify hashLeaf hashPair idx = left.root hashLeaf hashPair ∧
          sib = right.root hashLeaf hashPair
    · rcases merkleVerify_soundness hashLeaf hashPair left idx rest hstep.1 with
        ⟨hleaf, hproof⟩ | hcol | hcol
      · refine Or.inl ⟨?_, ?_⟩
        · simpa only [MerkleProof.pos_leftChild, MerkleTree.leafAt_node_goLeft] using hleaf
        · rw [MerkleProof.pos_leftChild, MerkleTree.authPath_node_goLeft, ← hstep.2, ← hproof]
      · exact Or.inr (Or.inl hcol)
      · exact Or.inr (Or.inr hcol)
    · refine Or.inr (Or.inl ⟨rest.verify hashLeaf hashPair idx, sib,
        left.root hashLeaf hashPair, right.root hashLeaf hashPair, ?_, h⟩)
      by_contra hne
      push Not at hne
      exact hstep hne
  | d + 1, .node left right, idx, .rightChild sib rest, h => by
    classical
    simp only [MerkleProof.verify_rightChild, MerkleTree.root_node] at h
    by_cases hstep :
        sib = left.root hashLeaf hashPair ∧
          rest.verify hashLeaf hashPair idx = right.root hashLeaf hashPair
    · rcases merkleVerify_soundness hashLeaf hashPair right idx rest hstep.2 with
        ⟨hleaf, hproof⟩ | hcol | hcol
      · refine Or.inl ⟨?_, ?_⟩
        · simpa only [MerkleProof.pos_rightChild, MerkleTree.leafAt_node_goRight] using hleaf
        · rw [MerkleProof.pos_rightChild, MerkleTree.authPath_node_goRight, ← hstep.1, ← hproof]
      · exact Or.inr (Or.inl hcol)
      · exact Or.inr (Or.inr hcol)
    · refine Or.inr (Or.inl ⟨sib, rest.verify hashLeaf hashPair idx,
        left.root hashLeaf hashPair, right.root hashLeaf hashPair, ?_, h⟩)
      by_contra hne
      push Not at hne
      exact hstep hne

/-- **Forgery Implies Hash Collision**: if a DID index `idx` is not stored at any leaf of `t`
yet verifies against `t.root`, then `hashPair` or `hashLeaf` has a collision. -/
theorem merkleVerify_forgery_implies_collision {α : Type u} {D : Type v}
    (hashLeaf : α → D) (hashPair : D → D → D) {d : ℕ}
    (t : MerkleTree α d) (idx : α) (proof : MerkleProof D d)
    (hver : proof.verify hashLeaf hashPair idx = t.root hashLeaf hashPair)
    (hnotmem : ∀ p : TreePos d, idx ≠ t.leafAt p) :
    HasPairCollision hashPair ∨ HasLeafCollision hashLeaf := by
  rcases merkleVerify_soundness hashLeaf hashPair t idx proof hver with
    ⟨hleaf, _⟩ | hcol | hcol
  · exact absurd hleaf (hnotmem proof.pos)
  · exact Or.inl hcol
  · exact Or.inr hcol

/-- **Exact Binding under Collision-Free Hashing**: if both `hashLeaf` and `uncurry hashPair`
are injective, verification succeeds if and only if `(idx, proof)` is the exact leaf and
authentication path at `proof.pos`. -/
theorem merkleVerify_eq_root_iff_of_injective {α : Type u} {D : Type v}
    {hashLeaf : α → D} {hashPair : D → D → D}
    (hLeafInj : Function.Injective hashLeaf)
    (hPairInj : Function.Injective (Function.uncurry hashPair))
    {d : ℕ} (t : MerkleTree α d) (idx : α) (proof : MerkleProof D d) :
    proof.verify hashLeaf hashPair idx = t.root hashLeaf hashPair ↔
      idx = t.leafAt proof.pos ∧ proof = t.authPath hashLeaf hashPair proof.pos := by
  constructor
  · intro hver
    rcases merkleVerify_soundness hashLeaf hashPair t idx proof hver with
      hgood | ⟨a₁, b₁, a₂, b₂, hne, heq⟩ | ⟨x₁, x₂, hne, heq⟩
    · exact hgood
    · have hpair : (a₁, b₁) = (a₂, b₂) := hPairInj heq
      cases hpair
      rcases hne with h1 | h2
      · exact absurd rfl h1
      · exact absurd rfl h2
    · exact absurd (hLeafInj heq) hne
  · rintro ⟨rfl, hproof⟩
    conv_lhs => rw [hproof]
    rw [MerkleProof.pos_authPath]
    exact MerkleProof.verify_authPath hashLeaf hashPair t proof.pos

/-- **Single-Hash Fixed-Length Concatenation Injectivity** (`main.tex:171-172`): when a single
hash function `H : List α → List α` is injective and produces fixed-length digests of length
`L`, defining `parent = H(child_1 | child_2)` via list concatenation is injective on pairs of
length-`L` digests. -/
theorem singleHash_fixedLength_pairInjective {α : Type u} {L : ℕ}
    {H : List α → List α} (hH : Function.Injective H) :
    Function.Injective
      (Function.uncurry fun a b : { s : List α // s.length = L } ↦ H (a.val ++ b.val)) := by
  rintro ⟨a₁, b₁⟩ ⟨a₂, b₂⟩ hEq
  have hApp : a₁.val ++ b₁.val = a₂.val ++ b₂.val := hH hEq
  have hLen : a₁.val.length = a₂.val.length := a₁.property.trans a₂.property.symm
  have ⟨ha, hb⟩ := List.append_inj hApp hLen
  exact Prod.ext (Subtype.ext ha) (Subtype.ext hb)

/-- **Four-DID Example** (`main.tex:190, 195`, Fig. 3): for a 4-leaf Merkle tree
`(idx₁, idx₂, idx₃, idx₄)`, the proof of membership for `DID₁` has siblings
`[H(idx₂), H(H(idx₃) | H(idx₄))]` and verification evaluates
`H(H(H(idx₁) | Sib₁) | Sib₂) = ROOT₁`. -/
theorem merkleVerify_fourLeaves_did1 {α : Type u} {D : Type v}
    (hashLeaf : α → D) (hashPair : D → D → D) (idx₁ idx₂ idx₃ idx₄ : α) :
    let t := MerkleTree.fourLeaves idx₁ idx₂ idx₃ idx₄
    let p : TreePos 2 := .goLeft (.goLeft .here)
    let proof := t.authPath hashLeaf hashPair p
    let sib₁ := hashLeaf idx₂
    let sib₂ := hashPair (hashLeaf idx₃) (hashLeaf idx₄)
    proof.siblings = [sib₁, sib₂] ∧
      proof.verify hashLeaf hashPair idx₁ =
        hashPair (hashPair (hashLeaf idx₁) sib₁) sib₂ ∧
      proof.verify hashLeaf hashPair idx₁ = t.root hashLeaf hashPair := by
  refine ⟨rfl, rfl, rfl⟩

/-- Trusted Party (TP) signed list of trusted Merkle roots published on the DLT at `idx_list`
(`main.tex:179-184`): `{ROOT_1, ..., ROOT_N, ROOT_TP; TS; Signature_{sk_TP}}`. -/
@[ext]
structure TrustedRootList (Digest : Type u) (Sig : Type v) where
  /-- Set of currently trusted Merkle root digests. -/
  roots : Finset Digest
  /-- Timestamp `TS` of list generation. -/
  timestamp : ℕ
  /-- TP signature `Signature_{sk_TP}` authenticating `(roots, timestamp)`. -/
  signature : Sig

/-- Authentication payload sent by node `n₁` to counterpart node `n₂` during the Operation
phase (`main.tex:192`): `(DID, proof, nonce, Sig_{sk_id}(H((Sib_1, ..., Sib_d) | nonce)))`. -/
@[ext]
structure MerkleAuthPayload (Idx : Type u) (Digest : Type v) (Nonce Sig : Type*) (d : ℕ) where
  /-- The claimed Decentralized IDentifier index. -/
  did : Idx
  /-- Merkle proof of membership for `did`. -/
  proof : MerkleProof Digest d
  /-- Fresh challenge nonce received from the verifier node to prevent replay attacks. -/
  nonce : Nonce
  /-- Node signature over the digest of `(siblings | nonce)`. -/
  signature : Sig

/-- Verification predicate executed by counterpart node `n₂` (`main.tex:183-197`):
1. verifies the TP signature on `rootList` using `pkTp`;
2. verifies `n₁`'s signature on `msgHash payload.proof.siblings payload.nonce` using `pkNode`;
3. recomputes `ROOT_1` from `payload.did` and `payload.proof` and checks membership in
   `rootList.roots`. -/
def verifyMerkleAuth {Idx Digest Nonce PK Msg Sig : Type*} {d : ℕ}
    (hashLeaf : Idx → Digest) (hashPair : Digest → Digest → Digest)
    (msgHash : List Digest → Nonce → Msg)
    (tpVerify : PK → Finset Digest → ℕ → Sig → Prop)
    (sigVerify : PK → Msg → Sig → Prop)
    (pkTp : PK) (pkNode : PK)
    (rootList : TrustedRootList Digest Sig)
    (payload : MerkleAuthPayload Idx Digest Nonce Sig d) : Prop :=
  tpVerify pkTp rootList.roots rootList.timestamp rootList.signature ∧
    sigVerify pkNode (msgHash payload.proof.siblings payload.nonce) payload.signature ∧
    payload.proof.verify hashLeaf hashPair payload.did ∈ rootList.roots

/-- Characterization of `verifyMerkleAuth`. -/
theorem verifyMerkleAuth_iff {Idx Digest Nonce PK Msg Sig : Type*} {d : ℕ}
    (hashLeaf : Idx → Digest) (hashPair : Digest → Digest → Digest)
    (msgHash : List Digest → Nonce → Msg)
    (tpVerify : PK → Finset Digest → ℕ → Sig → Prop)
    (sigVerify : PK → Msg → Sig → Prop)
    (pkTp : PK) (pkNode : PK)
    (rootList : TrustedRootList Digest Sig)
    (payload : MerkleAuthPayload Idx Digest Nonce Sig d) :
    verifyMerkleAuth hashLeaf hashPair msgHash tpVerify sigVerify pkTp pkNode rootList payload ↔
      tpVerify pkTp rootList.roots rootList.timestamp rootList.signature ∧
        sigVerify pkNode (msgHash payload.proof.siblings payload.nonce) payload.signature ∧
        payload.proof.verify hashLeaf hashPair payload.did ∈ rootList.roots := by rfl

/-- **Operation Completeness** (`main.tex:188-197`): an honest node whose Merkle root is in
the TP-signed `rootList` and that signs the nonce-bound sibling digest passes authentication. -/
theorem verifyMerkleAuth_honest {Idx Digest Nonce PK Msg Sig : Type*} {d : ℕ}
    (hashLeaf : Idx → Digest) (hashPair : Digest → Digest → Digest)
    (msgHash : List Digest → Nonce → Msg)
    (tpVerify : PK → Finset Digest → ℕ → Sig → Prop)
    (sigVerify : PK → Msg → Sig → Prop)
    (pkTp pkNode : PK) (rootList : TrustedRootList Digest Sig)
    (t : MerkleTree Idx d) (p : TreePos d) (nonce : Nonce) (sig : Sig)
    (hTp : tpVerify pkTp rootList.roots rootList.timestamp rootList.signature)
    (hRoot : t.root hashLeaf hashPair ∈ rootList.roots)
    (hSig : sigVerify pkNode
      (msgHash (t.authPath hashLeaf hashPair p).siblings nonce) sig) :
    verifyMerkleAuth hashLeaf hashPair msgHash tpVerify sigVerify pkTp pkNode rootList
      ⟨t.leafAt p, t.authPath hashLeaf hashPair p, nonce, sig⟩ := by
  refine ⟨hTp, hSig, ?_⟩
  simpa only [MerkleProof.verify_authPath] using hRoot

/-- **Secret Rotation Without TP Interaction** (`main.tex:204`): when a node rotates its
identity key pair and switches from leaf `p₁` to a new leaf `p₂` in the same Merkle tree `t`,
its root digest is unchanged and the new authentication payload verifies against the exact
same `TrustedRootList`. -/
theorem verifyMerkleAuth_keyRotation_noTpUpdate {Idx Digest Nonce PK Msg Sig : Type*} {d : ℕ}
    (hashLeaf : Idx → Digest) (hashPair : Digest → Digest → Digest)
    (msgHash : List Digest → Nonce → Msg)
    (tpVerify : PK → Finset Digest → ℕ → Sig → Prop)
    (sigVerify : PK → Msg → Sig → Prop)
    (pkTp pkNode₁ pkNode₂ : PK) (rootList : TrustedRootList Digest Sig)
    (t : MerkleTree Idx d) (p₁ p₂ : TreePos d)
    (nonce₁ nonce₂ : Nonce) (sig₁ sig₂ : Sig)
    (hOld : verifyMerkleAuth hashLeaf hashPair msgHash tpVerify sigVerify pkTp pkNode₁ rootList
      ⟨t.leafAt p₁, t.authPath hashLeaf hashPair p₁, nonce₁, sig₁⟩)
    (hNewSig : sigVerify pkNode₂
      (msgHash (t.authPath hashLeaf hashPair p₂).siblings nonce₂) sig₂) :
    verifyMerkleAuth hashLeaf hashPair msgHash tpVerify sigVerify pkTp pkNode₂ rootList
      ⟨t.leafAt p₂, t.authPath hashLeaf hashPair p₂, nonce₂, sig₂⟩ := by
  rcases hOld with ⟨hTp, _, hRootMem⟩
  rw [MerkleProof.verify_authPath] at hRootMem
  exact verifyMerkleAuth_honest hashLeaf hashPair msgHash tpVerify sigVerify pkTp pkNode₂
    rootList t p₂ nonce₂ sig₂ hTp hRootMem hNewSig

/-- **Network Update / Node Revocation** (`main.tex:212`): when the TP removes a node's Merkle
root from the trusted list (`rootList.roots.erase (t.root ...)`), no honest membership proof
from `t` can authenticate against the updated list. -/
theorem verifyMerkleAuth_revocation {Idx Digest Nonce PK Msg Sig : Type*} [DecidableEq Digest]
    {d : ℕ} (hashLeaf : Idx → Digest) (hashPair : Digest → Digest → Digest)
    (msgHash : List Digest → Nonce → Msg)
    (tpVerify : PK → Finset Digest → ℕ → Sig → Prop)
    (sigVerify : PK → Msg → Sig → Prop)
    (pkTp pkNode : PK) (rootList : TrustedRootList Digest Sig)
    (t : MerkleTree Idx d) (p : TreePos d) (nonce : Nonce) (sig tpSig' : Sig) (ts' : ℕ) :
    ¬ verifyMerkleAuth hashLeaf hashPair msgHash tpVerify sigVerify pkTp pkNode
        ⟨rootList.roots.erase (t.root hashLeaf hashPair), ts', tpSig'⟩
        ⟨t.leafAt p, t.authPath hashLeaf hashPair p, nonce, sig⟩ := by
  intro hAuth
  have hMem : t.root hashLeaf hashPair ∈ rootList.roots.erase (t.root hashLeaf hashPair) := by
    simpa only [MerkleProof.verify_authPath] using hAuth.2.2
  exact (Finset.mem_erase.mp hMem).1 rfl

/-- **Unconditional Non-Vacuity Witness for Merkle Membership**: exhibits a concrete
non-degenerate 4-leaf DID Merkle tree with four distinct DIDs, injective hashing, a
TP-signed `TrustedRootList`, and nonce-bound authentication payloads, verifying exact hash
counts, completeness, collision-free rejection of an untrusted DID, TP-free key rotation
between two distinct leaves, and post-revocation rejection. -/
theorem merkleMembership_nonvacuity :
    ∃ (t : MerkleTree ℕ 2) (hashLeaf : ℕ → ℕ) (hashPair : ℕ → ℕ → ℕ)
      (rootList : TrustedRootList ℕ ℕ),
      Function.Injective hashLeaf ∧
      Function.Injective (Function.uncurry hashPair) ∧
      t.leafCount = 4 ∧
      t.buildHashCount = 7 ∧
      t.leafAt (.goLeft (.goLeft .here)) ≠ t.leafAt (.goRight (.goRight .here)) ∧
      verifyMerkleAuth hashLeaf hashPair (fun s n ↦ s.length + n)
        (fun pk roots ts sig ↦ sig = pk + roots.card + ts)
        (fun pk m sig ↦ sig = pk + m)
        7 11 rootList
        ⟨t.leafAt (.goLeft (.goLeft .here)),
          t.authPath hashLeaf hashPair (.goLeft (.goLeft .here)), 42, 55⟩ ∧
      verifyMerkleAuth hashLeaf hashPair (fun s n ↦ s.length + n)
        (fun pk roots ts sig ↦ sig = pk + roots.card + ts)
        (fun pk m sig ↦ sig = pk + m)
        7 13 rootList
        ⟨t.leafAt (.goRight (.goRight .here)),
          t.authPath hashLeaf hashPair (.goRight (.goRight .here)), 99, 114⟩ ∧
      ¬ verifyMerkleAuth hashLeaf hashPair (fun s n ↦ s.length + n)
        (fun pk roots ts sig ↦ sig = pk + roots.card + ts)
        (fun pk m sig ↦ sig = pk + m)
        7 11 ⟨rootList.roots.erase (t.root hashLeaf hashPair), 2024, 2031⟩
        ⟨t.leafAt (.goLeft (.goLeft .here)),
          t.authPath hashLeaf hashPair (.goLeft (.goLeft .here)), 42, 55⟩ ∧
      (∀ proof : MerkleProof ℕ 2,
          proof.verify hashLeaf hashPair 99 ≠ t.root hashLeaf hashPair) := by
  let t : MerkleTree ℕ 2 := MerkleTree.fourLeaves 10 20 30 40
  let hashLeaf : ℕ → ℕ := fun n ↦ n + 1
  let hashPair : ℕ → ℕ → ℕ := Nat.pair
  let rootList : TrustedRootList ℕ ℕ := ⟨{t.root hashLeaf hashPair}, 2023, 2031⟩
  have hLeafInj : Function.Injective hashLeaf := fun _ _ h ↦ Nat.succ.inj h
  have hPairInj : Function.Injective (Function.uncurry hashPair) := by
    rintro ⟨a₁, b₁⟩ ⟨a₂, b₂⟩ h
    exact Prod.ext (congrArg Prod.fst (Nat.pair_eq_pair.mp h |>.elim fun h1 h2 ↦ Prod.ext h1 h2))
      (congrArg Prod.snd (Nat.pair_eq_pair.mp h |>.elim fun h1 h2 ↦ Prod.ext h1 h2))
  have hTp : (2031 : ℕ) = 7 + rootList.roots.card + 2023 := by
    change (2031 : ℕ) = 7 + ({t.root hashLeaf hashPair} : Finset ℕ).card + 2023
    rw [Finset.card_singleton]
  have hRootMem : t.root hashLeaf hashPair ∈ rootList.roots := Finset.mem_singleton_self _
  have hAuth1 : verifyMerkleAuth hashLeaf hashPair (fun s n ↦ s.length + n)
      (fun pk roots ts sig ↦ sig = pk + roots.card + ts)
      (fun pk m sig ↦ sig = pk + m)
      7 11 rootList
      ⟨t.leafAt (.goLeft (.goLeft .here)),
        t.authPath hashLeaf hashPair (.goLeft (.goLeft .here)), 42, 55⟩ := by
    refine verifyMerkleAuth_honest hashLeaf hashPair (fun s n ↦ s.length + n)
      (fun pk roots ts sig ↦ sig = pk + roots.card + ts)
      (fun pk m sig ↦ sig = pk + m)
      7 11 rootList t (.goLeft (.goLeft .here)) 42 55 hTp hRootMem ?_
    rw [MerkleProof.siblings_length]
  have hAuth2 : verifyMerkleAuth hashLeaf hashPair (fun s n ↦ s.length + n)
      (fun pk roots ts sig ↦ sig = pk + roots.card + ts)
      (fun pk m sig ↦ sig = pk + m)
      7 13 rootList
      ⟨t.leafAt (.goRight (.goRight .here)),
        t.authPath hashLeaf hashPair (.goRight (.goRight .here)), 99, 114⟩ := by
    refine verifyMerkleAuth_keyRotation_noTpUpdate hashLeaf hashPair (fun s n ↦ s.length + n)
      (fun pk roots ts sig ↦ sig = pk + roots.card + ts)
      (fun pk m sig ↦ sig = pk + m)
      7 11 13 rootList t (.goLeft (.goLeft .here)) (.goRight (.goRight .here))
      42 99 55 114 hAuth1 ?_
    rw [MerkleProof.siblings_length]
  have hRev : ¬ verifyMerkleAuth hashLeaf hashPair (fun s n ↦ s.length + n)
      (fun pk roots ts sig ↦ sig = pk + roots.card + ts)
      (fun pk m sig ↦ sig = pk + m)
      7 11 ⟨rootList.roots.erase (t.root hashLeaf hashPair), 2024, 2031⟩
      ⟨t.leafAt (.goLeft (.goLeft .here)),
        t.authPath hashLeaf hashPair (.goLeft (.goLeft .here)), 42, 55⟩ :=
    verifyMerkleAuth_revocation hashLeaf hashPair (fun s n ↦ s.length + n)
      (fun pk roots ts sig ↦ sig = pk + roots.card + ts)
      (fun pk m sig ↦ sig = pk + m)
      7 11 rootList t (.goLeft (.goLeft .here)) 42 55 2031 2024
  refine ⟨t, hashLeaf, hashPair, rootList, hLeafInj, hPairInj, rfl, rfl, by decide,
    hAuth1, hAuth2, hRev, ?_⟩
  intro proof hver
  have hEq := (merkleVerify_eq_root_iff_of_injective hLeafInj hPairInj t 99 proof).mp hver
  cases hpos : proof.pos with
  | goLeft p =>
    cases p with
    | goLeft q =>
      cases q
      rw [hpos] at hEq
      exact absurd hEq.1 (by decide)
    | goRight q =>
      cases q
      rw [hpos] at hEq
      exact absurd hEq.1 (by decide)
  | goRight p =>
    cases p with
    | goLeft q =>
      cases q
      rw [hpos] at hEq
      exact absurd hEq.1 (by decide)
    | goRight q =>
      cases q
      rw [hpos] at hEq
      exact absurd hEq.1 (by decide)

end Papers.arxiv_2310_08163
