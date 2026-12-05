module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vsevolod Vaskin, Dmitri Jakovlev, Fedor
   Bakharev, "Optimizing substructure search: a novel approach for efficient querying in large
   chemical databases", arXiv:2310.02022, https://arxiv.org/abs/2310.02022. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Cslib.Foundations.Data.BitString
public import Mathlib.Data.Finset.Lattice.Fold
public import Mathlib.Data.Fintype.Pi
import Mathlib.Data.List.Perm.Basic

/-!
# Core Definitions for BallTree-Based Substructure Search (`arXiv:2310.02022`)

This module formalizes the foundational objects from Section 2.1 of Vsevolod Vaskin,
Dmitri Jakovlev, and Fedor Bakharev, *Optimizing substructure search: a novel approach for
efficient querying in large chemical databases* (`arXiv:2310.02022`, `main.tex:140-166`):

- Fixed-length binary fingerprints `Fingerprint fl := Cslib.BitString fl` (`Fin fl → Bool`)
  equipped with the pointwise submask order `F₁ ≤ F₂` (`∀ i, F₁ i ≤ F₂ i`) and bitwise
  disjunction `F₁ ⊔ F₂`.
- The bitwise centroid `listCentroid L` of a list of fingerprints, satisfying
  `(listCentroid L) i = true ↔ ∃ F ∈ L, F i = true`.
- The binary `BallTree fl` index structure storing a centroid at every node and a list of
  fingerprints at every leaf, together with `BallTree.CentroidInvariant` and
  `BallTree.IsCompleteOfDepth`.

## Main definitions

- `Papers.arxiv_2310_02022.Fingerprint`: fixed-length binary string `Cslib.BitString fl`.
- `Papers.arxiv_2310_02022.listCentroid`: bitwise disjunction `⋁_{F ∈ L} F` of fingerprints.
- `Papers.arxiv_2310_02022.BallTree`: binary index tree with per-node centroids and leaf sets.
- `Papers.arxiv_2310_02022.BallTree.CentroidInvariant`: inductive centroid invariant.
- `Papers.arxiv_2310_02022.BallTree.IsCompleteOfDepth`: full binary tree of exact depth `d`.

## Main results

- `Papers.arxiv_2310_02022.listCentroid_apply_eq_true_iff`: pointwise centroid characterization
  (`main.tex:152-154`).
- `Papers.arxiv_2310_02022.BallTree.CentroidInvariant.centroid_eq_subtreeCentroid`: agreement
  between bottom-up node centroids and the leaf-wise join formula (`main.tex:154, 219`).
- `Papers.arxiv_2310_02022.BallTree.IsCompleteOfDepth.leafCount_eq` and `nodeCount_eq`:
  exact leaf and node counts `2 ^ (d - 1)` and `2 ^ d - 1` for a complete tree of depth `d`.
-/

public section

namespace Papers.arxiv_2310_02022

/-- A molecular fingerprint of fixed length `fl` (`main.tex:142`), represented canonically
as `Cslib.BitString fl` (`Fin fl → Bool`). -/
public abbrev Fingerprint (fl : ℕ) : Type := Cslib.BitString fl

/-- Pointwise characterization of the fingerprint submask relation `F₁ ≤ F₂`
(`main.tex:157`). -/
theorem fingerprint_le_iff {fl : ℕ} {f₁ f₂ : Fingerprint fl} :
    f₁ ≤ f₂ ↔ ∀ i : Fin fl, f₁ i ≤ f₂ i :=
  Iff.rfl

/-- Implication form of the fingerprint submask relation: every bit set in `f₁` is set in `f₂`. -/
theorem fingerprint_le_iff_true {fl : ℕ} {f₁ f₂ : Fingerprint fl} :
    f₁ ≤ f₂ ↔ ∀ i : Fin fl, f₁ i = true → f₂ i = true := by
  constructor
  · intro h i hi
    have hle := h i
    cases h2 : f₂ i
    · rw [hi, h2] at hle
      have hnt : ¬ (true : Bool) ≤ false := by decide
      exact absurd hle hnt
    · rfl
  · intro h i
    cases h1 : f₁ i
    · exact Bool.false_le _
    · rw [h i h1]

/-- Negation of the submask relation: `f₁ ≰ f₂` iff some coordinate is `true` in `f₁` and
`false` in `f₂`. -/
theorem fingerprint_not_le_iff {fl : ℕ} {f₁ f₂ : Fingerprint fl} :
    ¬ f₁ ≤ f₂ ↔ ∃ i : Fin fl, f₁ i = true ∧ f₂ i = false := by
  rw [fingerprint_le_iff_true]
  push Not
  constructor
  · rintro ⟨i, hi1, hi2⟩
    exact ⟨i, hi1, Bool.eq_false_iff.mpr hi2⟩
  · rintro ⟨i, hi1, hi2⟩
    exact ⟨i, hi1, by simp [hi2]⟩

/-- The bitwise disjunction (`⋁_{F ∈ L} F`) of a list of fingerprints (`main.tex:152-154, 213`).
On the empty list it returns the all-false fingerprint `⊥`. -/
@[expose]
def listCentroid {fl : ℕ} (L : List (Fingerprint fl)) : Fingerprint fl :=
  L.foldr (· ⊔ ·) ⊥

@[simp]
theorem listCentroid_nil {fl : ℕ} : listCentroid ([] : List (Fingerprint fl)) = ⊥ :=
  rfl

@[simp]
theorem listCentroid_cons {fl : ℕ} (f : Fingerprint fl) (L : List (Fingerprint fl)) :
    listCentroid (f :: L) = f ⊔ listCentroid L :=
  rfl

@[simp]
theorem listCentroid_append {fl : ℕ} (L₁ L₂ : List (Fingerprint fl)) :
    listCentroid (L₁ ++ L₂) = listCentroid L₁ ⊔ listCentroid L₂ := by
  induction L₁ with
  | nil => simp [listCentroid]
  | cons f L₁ ih =>
    rw [List.cons_append, listCentroid_cons, ih, listCentroid_cons, sup_assoc]

/-- The list centroid equals the `Finset.sup` over the underlying finite set of fingerprints. -/
theorem listCentroid_eq_finset_sup {fl : ℕ} (L : List (Fingerprint fl)) :
    listCentroid L = L.toFinset.sup id := by
  simpa [listCentroid] using List.foldr_sup_eq_sup_toFinset L

/-- Every member of `L` is a submask of `listCentroid L`. -/
theorem le_listCentroid {fl : ℕ} {L : List (Fingerprint fl)} {f : Fingerprint fl} (hf : f ∈ L) :
    f ≤ listCentroid L := by
  rw [listCentroid_eq_finset_sup]
  exact Finset.le_sup (f := id) (List.mem_toFinset.mpr hf)

/-- `listCentroid L` is the least upper bound of the fingerprints in `L`. -/
theorem listCentroid_le_iff {fl : ℕ} {L : List (Fingerprint fl)} {c : Fingerprint fl} :
    listCentroid L ≤ c ↔ ∀ f ∈ L, f ≤ c := by
  rw [listCentroid_eq_finset_sup, Finset.sup_le_iff]
  simp

/-- Pointwise characterization of the centroid (`main.tex:152-154`): bit `i` is `1` iff
there exists a fingerprint `f ∈ L` with `f i = 1`. -/
theorem listCentroid_apply_eq_true_iff {fl : ℕ} {L : List (Fingerprint fl)} {i : Fin fl} :
    listCentroid L i = true ↔ ∃ f ∈ L, f i = true := by
  induction L with
  | nil => simp
  | cons g L ih =>
    rw [listCentroid_cons, Pi.sup_apply]
    cases hg : g i
    · simp only [List.mem_cons, exists_eq_or_imp, hg, Bool.false_eq_true, false_or, ← ih]
      cases listCentroid L i <;> rfl
    · simp only [List.mem_cons, exists_eq_or_imp, hg, true_or, iff_true]
      cases listCentroid L i <;> rfl

/-- Complementary pointwise characterization: bit `i` of `listCentroid L` is `0` iff every
fingerprint in `L` has bit `i` equal to `0`. -/
theorem listCentroid_apply_eq_false_iff {fl : ℕ} {L : List (Fingerprint fl)} {i : Fin fl} :
    listCentroid L i = false ↔ ∀ f ∈ L, f i = false := by
  rw [← Bool.not_eq_true, listCentroid_apply_eq_true_iff]
  push Not
  simp [Bool.not_eq_true]

/-- Permuting the list of fingerprints leaves its centroid unchanged. -/
theorem listCentroid_perm {fl : ℕ} {L₁ L₂ : List (Fingerprint fl)} (h : L₁.Perm L₂) :
    listCentroid L₁ = listCentroid L₂ := by
  rw [listCentroid_eq_finset_sup, listCentroid_eq_finset_sup]
  congr 1
  ext f
  simp [h.mem_iff]

/-- Monotonicity of `listCentroid` under list inclusion. -/
@[gcongr]
theorem listCentroid_mono {fl : ℕ} {L₁ L₂ : List (Fingerprint fl)} (h : L₁ ⊆ L₂) :
    listCentroid L₁ ≤ listCentroid L₂ :=
  listCentroid_le_iff.mpr fun _ hf ↦ le_listCentroid (h hf)

/-- A binary BallTree (`main.tex` §2.1, lines 146–155) for substructure fingerprint search:
each leaf stores its centroid and list of fingerprints, and each internal node stores its
centroid together with left and right subtrees. -/
inductive BallTree (fl : ℕ) : Type
  /-- A leaf vertex storing its centroid and fingerprint entries (`ℓ.set`). -/
  | leaf (centroid : Fingerprint fl) (entries : List (Fingerprint fl)) : BallTree fl
  /-- An internal vertex storing its centroid and left/right subtrees (`v.left`, `v.right`). -/
  | branch (centroid : Fingerprint fl) (left right : BallTree fl) : BallTree fl

namespace BallTree

/-- The stored centroid fingerprint `v.centroid` of a tree vertex (`main.tex:151`). -/
@[expose]
def centroid {fl : ℕ} : BallTree fl → Fingerprint fl
  | .leaf c _ => c
  | .branch c _ _ => c

@[simp]
theorem centroid_leaf {fl : ℕ} (c : Fingerprint fl) (entries : List (Fingerprint fl)) :
    (BallTree.leaf c entries).centroid = c :=
  rfl

@[simp]
theorem centroid_branch {fl : ℕ} (c : Fingerprint fl) (l r : BallTree fl) :
    (BallTree.branch c l r).centroid = c :=
  rfl

/-- Boolean test for whether a vertex `v` is a leaf (`main.tex:178`). -/
@[expose]
def isLeaf {fl : ℕ} : BallTree fl → Bool
  | .leaf _ _ => true
  | .branch _ _ _ => false

@[simp]
theorem isLeaf_leaf {fl : ℕ} (c : Fingerprint fl) (entries : List (Fingerprint fl)) :
    (BallTree.leaf c entries).isLeaf = true :=
  rfl

@[simp]
theorem isLeaf_branch {fl : ℕ} (c : Fingerprint fl) (l r : BallTree fl) :
    (BallTree.branch c l r).isLeaf = false :=
  rfl

/-- The list of leaf fingerprint buckets in the subtree of `v` (`v.leaves`, `main.tex:150`). -/
@[expose]
def leaves {fl : ℕ} : BallTree fl → List (List (Fingerprint fl))
  | .leaf _ entries => [entries]
  | .branch _ l r => l.leaves ++ r.leaves

@[simp]
theorem leaves_leaf {fl : ℕ} (c : Fingerprint fl) (entries : List (Fingerprint fl)) :
    (BallTree.leaf c entries).leaves = [entries] :=
  rfl

@[simp]
theorem leaves_branch {fl : ℕ} (c : Fingerprint fl) (l r : BallTree fl) :
    (BallTree.branch c l r).leaves = l.leaves ++ r.leaves :=
  rfl

/-- Concatenation of all fingerprint entries stored across the leaves of `v`. -/
@[expose]
def allFingerprints {fl : ℕ} : BallTree fl → List (Fingerprint fl)
  | .leaf _ entries => entries
  | .branch _ l r => l.allFingerprints ++ r.allFingerprints

@[simp]
theorem allFingerprints_leaf {fl : ℕ} (c : Fingerprint fl) (entries : List (Fingerprint fl)) :
    (BallTree.leaf c entries).allFingerprints = entries :=
  rfl

@[simp]
theorem allFingerprints_branch {fl : ℕ} (c : Fingerprint fl) (l r : BallTree fl) :
    (BallTree.branch c l r).allFingerprints = l.allFingerprints ++ r.allFingerprints :=
  rfl

/-- `allFingerprints` is the flattening of all leaf buckets `v.leaves`. -/
theorem allFingerprints_eq_flatten_leaves {fl : ℕ} (v : BallTree fl) :
    v.allFingerprints = v.leaves.flatten := by
  induction v with
  | leaf c entries => simp
  | branch c l r ihl ihr => simp [ihl, ihr]

/-- The finite set `⋃_{ℓ ∈ v.leaves} ℓ.set` of all fingerprints in the subtree of `v`
(`main.tex:154, 174`). -/
@[expose]
def allFingerprintSet {fl : ℕ} (v : BallTree fl) : Finset (Fingerprint fl) :=
  v.allFingerprints.toFinset

/-- Membership characterization for `BallTree.allFingerprintSet`. -/
theorem mem_allFingerprintSet {fl : ℕ} {v : BallTree fl} {f : Fingerprint fl} :
    f ∈ v.allFingerprintSet ↔ f ∈ v.allFingerprints :=
  List.mem_toFinset

@[simp]
theorem allFingerprintSet_leaf {fl : ℕ} (c : Fingerprint fl) (entries : List (Fingerprint fl)) :
    (BallTree.leaf c entries).allFingerprintSet = entries.toFinset :=
  rfl

@[simp]
theorem allFingerprintSet_branch {fl : ℕ} (c : Fingerprint fl) (l r : BallTree fl) :
    (BallTree.branch c l r).allFingerprintSet = l.allFingerprintSet ∪ r.allFingerprintSet := by
  simp [allFingerprintSet]

/-- Set-union formula matching `⋃_{ℓ ∈ v.leaves} ℓ.set` in Algorithm 1 (`main.tex:174`). -/
theorem allFingerprintSet_eq_biUnion_leaves {fl : ℕ} (v : BallTree fl) :
    v.allFingerprintSet = v.leaves.toFinset.biUnion List.toFinset := by
  induction v with
  | leaf c entries => simp [allFingerprintSet]
  | branch c l r ihl ihr =>
    rw [allFingerprintSet_branch, leaves_branch, List.toFinset_append, Finset.union_biUnion,
      ihl, ihr]

/-- The leaf-wise join centroid `⋁_{ℓ ∈ v.leaves} ⋁_{F ∈ ℓ.set} F` defined in `main.tex:154`. -/
@[expose]
def subtreeCentroid {fl : ℕ} (v : BallTree fl) : Fingerprint fl :=
  v.leaves.toFinset.sup fun entries ↦ entries.toFinset.sup id

/-- The leaf-wise join formula equals `listCentroid v.allFingerprints`. -/
theorem subtreeCentroid_eq_listCentroid {fl : ℕ} (v : BallTree fl) :
    v.subtreeCentroid = listCentroid v.allFingerprints := by
  induction v with
  | leaf c entries =>
    simp [subtreeCentroid, listCentroid_eq_finset_sup]
  | branch c l r ihl ihr =>
    rw [subtreeCentroid, leaves_branch, List.toFinset_append, Finset.sup_union]
    rw [← subtreeCentroid, ← subtreeCentroid, ihl, ihr, allFingerprints_branch,
      listCentroid_append]

@[simp]
theorem subtreeCentroid_leaf {fl : ℕ} (c : Fingerprint fl) (entries : List (Fingerprint fl)) :
    (BallTree.leaf c entries).subtreeCentroid = listCentroid entries := by
  rw [subtreeCentroid_eq_listCentroid, allFingerprints_leaf]

@[simp]
theorem subtreeCentroid_branch {fl : ℕ} (c : Fingerprint fl) (l r : BallTree fl) :
    (BallTree.branch c l r).subtreeCentroid = l.subtreeCentroid ⊔ r.subtreeCentroid := by
  simp [subtreeCentroid_eq_listCentroid]

/-- Pointwise characterization of the subtree centroid (`main.tex:152-154`): bit `i` is `true`
iff some leaf in `v.leaves` contains a fingerprint with bit `i` equal to `true`. -/
theorem subtreeCentroid_apply_eq_true_iff {fl : ℕ} (v : BallTree fl) (i : Fin fl) :
    v.subtreeCentroid i = true ↔ ∃ ℓ ∈ v.leaves, ∃ f ∈ ℓ, f i = true := by
  rw [subtreeCentroid_eq_listCentroid, listCentroid_apply_eq_true_iff,
    allFingerprints_eq_flatten_leaves]
  simp only [List.mem_flatten]
  constructor
  · rintro ⟨f, ⟨ℓ, hℓ, hf⟩, hfi⟩
    exact ⟨ℓ, hℓ, f, hf, hfi⟩
  · rintro ⟨ℓ, hℓ, f, hf, hfi⟩
    exact ⟨f, ⟨ℓ, hℓ, hf⟩, hfi⟩

/-- The depth of a `BallTree`, where a single leaf has depth `1` (`main.tex:211, 226`). -/
@[expose]
def depth {fl : ℕ} : BallTree fl → ℕ
  | .leaf _ _ => 1
  | .branch _ l r => max l.depth r.depth + 1

@[simp]
theorem depth_leaf {fl : ℕ} (c : Fingerprint fl) (entries : List (Fingerprint fl)) :
    (BallTree.leaf c entries).depth = 1 :=
  rfl

@[simp]
theorem depth_branch {fl : ℕ} (c : Fingerprint fl) (l r : BallTree fl) :
    (BallTree.branch c l r).depth = max l.depth r.depth + 1 :=
  rfl

/-- Every `BallTree` has positive depth (`≥ 1`). -/
theorem depth_pos {fl : ℕ} (v : BallTree fl) : 1 ≤ v.depth := by
  cases v <;> simp

/-- Total number of vertices (internal nodes plus leaves) in a `BallTree`. -/
@[expose]
def nodeCount {fl : ℕ} : BallTree fl → ℕ
  | .leaf _ _ => 1
  | .branch _ l r => l.nodeCount + r.nodeCount + 1

@[simp]
theorem nodeCount_leaf {fl : ℕ} (c : Fingerprint fl) (entries : List (Fingerprint fl)) :
    (BallTree.leaf c entries).nodeCount = 1 :=
  rfl

@[simp]
theorem nodeCount_branch {fl : ℕ} (c : Fingerprint fl) (l r : BallTree fl) :
    (BallTree.branch c l r).nodeCount = l.nodeCount + r.nodeCount + 1 :=
  rfl

/-- Total number of leaves in a `BallTree`. -/
@[expose]
def leafCount {fl : ℕ} : BallTree fl → ℕ
  | .leaf _ _ => 1
  | .branch _ l r => l.leafCount + r.leafCount

@[simp]
theorem leafCount_leaf {fl : ℕ} (c : Fingerprint fl) (entries : List (Fingerprint fl)) :
    (BallTree.leaf c entries).leafCount = 1 :=
  rfl

@[simp]
theorem leafCount_branch {fl : ℕ} (c : Fingerprint fl) (l r : BallTree fl) :
    (BallTree.branch c l r).leafCount = l.leafCount + r.leafCount :=
  rfl

/-- `leafCount` equals the length of `v.leaves`. -/
theorem leafCount_eq_leaves_length {fl : ℕ} (v : BallTree fl) :
    v.leafCount = v.leaves.length := by
  induction v with
  | leaf _ _ => rfl
  | branch _ l r ihl ihr => simp [ihl, ihr]

/-- Every `BallTree` has at least one leaf. -/
theorem leafCount_pos {fl : ℕ} (v : BallTree fl) : 1 ≤ v.leafCount := by
  induction v with
  | leaf _ _ => exact le_rfl
  | branch _ l r ihl ihr =>
    rw [leafCount_branch]
    omega

/-- Full binary tree relation: `nodeCount = 2 * leafCount - 1`. -/
theorem nodeCount_eq_two_mul_leafCount_sub_one {fl : ℕ} (v : BallTree fl) :
    v.nodeCount = 2 * v.leafCount - 1 := by
  induction v with
  | leaf _ _ => rfl
  | branch _ l r ihl ihr =>
    have hl := l.leafCount_pos
    have hr := r.leafCount_pos
    simp only [nodeCount_branch, leafCount_branch]
    omega

/-- The centroid invariant (`main.tex:151-154, 213, 219`): every leaf stores the bitwise
disjunction of its entries, and every internal node stores the bitwise disjunction of its
two children's centroids. -/
inductive CentroidInvariant {fl : ℕ} : BallTree fl → Prop
  /-- A leaf's centroid is `listCentroid entries`. -/
  | leaf (entries : List (Fingerprint fl)) :
      CentroidInvariant (.leaf (listCentroid entries) entries)
  /-- An internal node's centroid is `l.centroid ⊔ r.centroid`, with both subtrees valid. -/
  | branch {l r : BallTree fl} (hl : CentroidInvariant l) (hr : CentroidInvariant r) :
      CentroidInvariant (.branch (l.centroid ⊔ r.centroid) l r)

/-- Characterization of `CentroidInvariant` at a leaf. -/
theorem centroidInvariant_leaf_iff {fl : ℕ} (c : Fingerprint fl) (entries : List (Fingerprint fl)) :
    CentroidInvariant (.leaf c entries) ↔ c = listCentroid entries := by
  constructor
  · intro h
    cases h
    rfl
  · rintro rfl
    exact .leaf entries

/-- Characterization of `CentroidInvariant` at an internal node. -/
theorem centroidInvariant_branch_iff {fl : ℕ} (c : Fingerprint fl) (l r : BallTree fl) :
    CentroidInvariant (.branch c l r) ↔
      c = l.centroid ⊔ r.centroid ∧ CentroidInvariant l ∧ CentroidInvariant r := by
  constructor
  · intro h
    cases h with
    | branch hl hr => exact ⟨rfl, hl, hr⟩
  · rintro ⟨rfl, hl, hr⟩
    exact .branch hl hr

/-- Under `CentroidInvariant`, the stored centroid `v.centroid` equals the leaf-wise join
`v.subtreeCentroid = ⋁_{ℓ ∈ v.leaves} ⋁_{F ∈ ℓ.set} F` (`main.tex:154`). -/
theorem CentroidInvariant.centroid_eq_subtreeCentroid {fl : ℕ} {v : BallTree fl}
    (hv : CentroidInvariant v) : v.centroid = v.subtreeCentroid := by
  induction hv with
  | leaf entries => simp
  | branch _ _ ihl ihr => simp [ihl, ihr]

/-- Under `CentroidInvariant`, `v.centroid = listCentroid v.allFingerprints`. -/
theorem CentroidInvariant.centroid_eq_listCentroid {fl : ℕ} {v : BallTree fl}
    (hv : CentroidInvariant v) : v.centroid = listCentroid v.allFingerprints := by
  rw [hv.centroid_eq_subtreeCentroid, subtreeCentroid_eq_listCentroid]

/-- Under `CentroidInvariant`, every fingerprint stored in `v` is a submask of `v.centroid`. -/
theorem CentroidInvariant.le_centroid {fl : ℕ} {v : BallTree fl} (hv : CentroidInvariant v)
    {f : Fingerprint fl} (hf : f ∈ v.allFingerprints) : f ≤ v.centroid := by
  rw [hv.centroid_eq_listCentroid]
  exact le_listCentroid hf

/-- Under `CentroidInvariant`, `v.centroid i = true` iff some fingerprint in `v` has bit `i`
set (`main.tex:152-154`). -/
theorem CentroidInvariant.centroid_apply_eq_true_iff {fl : ℕ} {v : BallTree fl}
    (hv : CentroidInvariant v) (i : Fin fl) :
    v.centroid i = true ↔ ∃ f ∈ v.allFingerprints, f i = true := by
  rw [hv.centroid_eq_listCentroid, listCentroid_apply_eq_true_iff]

/-- Predicate asserting that `v` is a full (complete) binary tree of exact depth `d`
(`main.tex:147, 233`): every root-to-leaf path has length `d` nodes. -/
inductive IsCompleteOfDepth {fl : ℕ} : BallTree fl → ℕ → Prop
  /-- A leaf is a complete binary tree of depth `1`. -/
  | leaf (c : Fingerprint fl) (entries : List (Fingerprint fl)) :
      IsCompleteOfDepth (.leaf c entries) 1
  /-- An internal node with two complete subtrees of depth `d` is complete of depth `d + 1`. -/
  | branch {d : ℕ} (c : Fingerprint fl) {l r : BallTree fl}
      (hl : IsCompleteOfDepth l d) (hr : IsCompleteOfDepth r d) :
      IsCompleteOfDepth (.branch c l r) (d + 1)

/-- A complete tree of depth `d` satisfies `1 ≤ d`. -/
theorem IsCompleteOfDepth.depth_pos {fl : ℕ} {v : BallTree fl} {d : ℕ}
    (hv : IsCompleteOfDepth v d) : 1 ≤ d := by
  cases hv with
  | leaf => exact le_rfl
  | branch _ hl _ => exact Nat.succ_le_succ (Nat.zero_le _)

/-- A complete tree of depth `d` has `v.depth = d`. -/
theorem IsCompleteOfDepth.depth_eq {fl : ℕ} {v : BallTree fl} {d : ℕ}
    (hv : IsCompleteOfDepth v d) : v.depth = d := by
  induction hv with
  | leaf => rfl
  | branch _ _ _ ihl ihr => simp [ihl, ihr]

/-- A complete binary tree of depth `d` has exactly `2 ^ (d - 1)` leaves. -/
theorem IsCompleteOfDepth.leafCount_eq {fl : ℕ} {v : BallTree fl} {d : ℕ}
    (hv : IsCompleteOfDepth v d) : v.leafCount = 2 ^ (d - 1) := by
  induction hv with
  | leaf => rfl
  | @branch d' _ _ _ hl _ ihl ihr =>
    have hd' : 1 ≤ d' := hl.depth_pos
    simp only [leafCount_branch, ihl, ihr, Nat.add_sub_cancel]
    have hpow : 2 ^ d' = 2 ^ (d' - 1) + 2 ^ (d' - 1) := by
      conv_lhs => rw [← Nat.sub_add_cancel hd', Nat.pow_succ, Nat.mul_two]
    exact hpow.symm

/-- A complete binary tree of depth `d` has exactly `2 ^ d - 1` nodes. -/
theorem IsCompleteOfDepth.nodeCount_eq {fl : ℕ} {v : BallTree fl} {d : ℕ}
    (hv : IsCompleteOfDepth v d) : v.nodeCount = 2 ^ d - 1 := by
  rw [nodeCount_eq_two_mul_leafCount_sub_one, hv.leafCount_eq]
  have hd : 1 ≤ d := hv.depth_pos
  have hpow : 2 * 2 ^ (d - 1) = 2 ^ d := by
    rw [mul_comm, ← pow_succ, Nat.sub_add_cancel hd]
  rw [hpow]

end BallTree

end Papers.arxiv_2310_02022
