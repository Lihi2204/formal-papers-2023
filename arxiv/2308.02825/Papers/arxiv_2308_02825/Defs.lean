module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sandip Das, Sk Samim Islam, Ritam M Mitra,
   Sanchita Paul, "Burning a binary tree and its generalization", arXiv:2308.02825,
   https://arxiv.org/abs/2308.02825. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.SimpleGraph.BootstrapPercolation.TreeCover
public import PaperLib.Combinatorics.SimpleGraph.BurningBound
public import PaperLib.Combinatorics.SimpleGraph.BurningBounds
public import PaperLib.Combinatorics.SimpleGraph.RootedTreeAut

/-!
# Preliminaries and Rooted Binary Tree Classes (`arXiv:2308.02825`, Sections 1–2)

Formalizes the preliminary definitions and foundational level-counting and closed-ball intersection
bounds from Sections 1 and 2 (`\label{sec:introduction}`, `\label{sec:Preliminaries}`) of Sandip
Das, Sk Samim Islam, Ritam M Mitra, and Sanchita Paul, *Burning a binary tree and its
generalization* (`arXiv:2308.02825v1`), on canonical `SimpleGraph` trees `(T, hT, o)`.

## Main declarations

- `Papers.«arxiv-2308.02825».vertexLevel`: the 1-indexed level `T.dist o v + 1` of a vertex `v` in a
  rooted tree `(T, o)`.
- `Papers.«arxiv-2308.02825».levelSet`, `Papers.«arxiv-2308.02825».levelFinset`,
  `Papers.«arxiv-2308.02825».sectorLevelFinset`: vertices at geodesic depth `d` from the root `o`
  (or within `hT.sector o u` at depth `r` from `u`).
- `Papers.«arxiv-2308.02825».IsParentLeaf`, `Papers.«arxiv-2308.02825».AreSiblings`: parent-leaves
  and sibling pairs in `(T, hT, o)`.
- `Papers.«arxiv-2308.02825».IsBinaryTree`, `Papers.«arxiv-2308.02825».IsFullBinaryTree`,
  `Papers.«arxiv-2308.02825».IsPerfectBinaryTree`, `Papers.«arxiv-2308.02825».IsFBTNP`: binary
  trees, full binary trees, perfect binary trees, and full binary trees that are not perfect
  (FBTNP).
- `Papers.«arxiv-2308.02825».NeedsOneLeafToBePerfect`,
  `Papers.«arxiv-2308.02825».IsCompleteBinaryTree`,
  `Papers.«arxiv-2308.02825».IsCompleteBinaryTreeMissingTwoLeaves`: complete binary trees and the
  last-level leaf conditions of Section 4 (`\label{pft}`, `\label{cbtt}`).
- `Papers.«arxiv-2308.02825».IsThreeKAryTree`, `Papers.«arxiv-2308.02825».degreeTwoCount`:
  `(3, k)`-ary trees and the count `n₂` of degree-`2` vertices from Section 6
  (`\label{sec:generaltree}`).
- `Papers.«arxiv-2308.02825».card_sectorLevelFinset_le_two_pow`,
  `Papers.«arxiv-2308.02825».card_closedBallFinset_inter_levelFinset_le`,
  `Papers.«arxiv-2308.02825».card_closedBallFinset_inter_two_levels_le`: exponential level and
  ball-intersection upper bounds used in Sections 3 and 4.
-/

public section

namespace Papers.arxiv_2308_02825

open SimpleGraph

variable {V : Type*} {T : SimpleGraph V}

/-! ### 1. Levels, Parent-Leaves, Siblings, and Degree-2 Vertex Count -/

/-- The 1-indexed level of a vertex `v` in a rooted tree `(T, o)` (`main.tex:220`: the root is at
the 1st level, and a vertex at level `i` has distance `i - 1` from the root). -/
noncomputable def vertexLevel (T : SimpleGraph V) (o v : V) : ℕ :=
  T.dist o v + 1

theorem vertexLevel_def (T : SimpleGraph V) (o v : V) :
    vertexLevel T o v = T.dist o v + 1 := by
  rfl

@[simp, grind =]
theorem vertexLevel_root (T : SimpleGraph V) (o : V) :
    vertexLevel T o o = 1 := by
  simp [vertexLevel]

@[simp]
theorem vertexLevel_sub_one (T : SimpleGraph V) (o v : V) :
    vertexLevel T o v - 1 = T.dist o v :=
  Nat.add_sub_cancel _ 1

/-- The set of vertices of `(T, o)` at geodesic depth `d` from the root `o` (level `d + 1`). -/
def levelSet (T : SimpleGraph V) (o : V) (d : ℕ) : Set V :=
  {v : V | T.dist o v = d}

theorem levelSet_def (T : SimpleGraph V) (o : V) (d : ℕ) :
    levelSet T o d = {v : V | T.dist o v = d} := by
  rfl

@[simp, grind =]
theorem mem_levelSet_iff {o v : V} {d : ℕ} :
    v ∈ levelSet T o d ↔ T.dist o v = d := by
  rfl

/-- The finite set of vertices of `(T, o)` at geodesic depth `d` from the root `o`. -/
noncomputable def levelFinset [Fintype V] (T : SimpleGraph V) (o : V) (d : ℕ) : Finset V :=
  Finset.univ.filter fun v ↦ T.dist o v = d

theorem levelFinset_def [Fintype V] (T : SimpleGraph V) (o : V) (d : ℕ) :
    levelFinset T o d = Finset.univ.filter fun v ↦ T.dist o v = d := by
  rfl

@[simp, grind =]
theorem mem_levelFinset_iff [Fintype V] {o v : V} {d : ℕ} :
    v ∈ levelFinset T o d ↔ T.dist o v = d := by
  simp [levelFinset]

@[simp]
theorem coe_levelFinset [Fintype V] (T : SimpleGraph V) (o : V) (d : ℕ) :
    (levelFinset T o d : Set V) = levelSet T o d := by
  ext v
  simp

/-- The set of descendants of `u` in `(T, o)` at geodesic distance `r` below `u`. -/
def sectorLevelSet (hT : T.IsTree) (o u : V) (r : ℕ) : Set V :=
  {w : V | w ∈ hT.sector o u ∧ T.dist u w = r}

theorem sectorLevelSet_def (hT : T.IsTree) (o u : V) (r : ℕ) :
    sectorLevelSet hT o u r = {w : V | w ∈ hT.sector o u ∧ T.dist u w = r} := by
  rfl

@[simp, grind =]
theorem mem_sectorLevelSet_iff (hT : T.IsTree) {o u w : V} {r : ℕ} :
    w ∈ sectorLevelSet hT o u r ↔ w ∈ hT.sector o u ∧ T.dist u w = r := by
  rfl

/-- The finite set of descendants of `u` in `(T, o)` at geodesic distance `r` below `u`. -/
noncomputable def sectorLevelFinset [Fintype V] (hT : T.IsTree) (o u : V) (r : ℕ) : Finset V :=
  @Finset.filter V (fun w ↦ w ∈ hT.sector o u ∧ T.dist u w = r) (Classical.decPred _) Finset.univ

theorem sectorLevelFinset_def [Fintype V] (hT : T.IsTree) (o u : V) (r : ℕ) :
    sectorLevelFinset hT o u r =
      @Finset.filter V (fun w ↦ w ∈ hT.sector o u ∧ T.dist u w = r)
        (Classical.decPred _) Finset.univ := by
  rfl

@[simp, grind =]
theorem mem_sectorLevelFinset_iff [Fintype V] (hT : T.IsTree) {o u w : V} {r : ℕ} :
    w ∈ sectorLevelFinset hT o u r ↔ w ∈ hT.sector o u ∧ T.dist u w = r := by
  simp [sectorLevelFinset_def]

@[simp]
theorem sectorLevelFinset_root [Fintype V] (hT : T.IsTree) (o : V) (r : ℕ) :
    sectorLevelFinset hT o o r = levelFinset T o r := by
  ext w
  simp [mem_sectorLevelFinset_iff]

@[simp]
theorem sectorLevelFinset_zero [Fintype V] (hT : T.IsTree) (o u : V) :
    sectorLevelFinset hT o u 0 = {u} := by
  ext w
  simp only [mem_sectorLevelFinset_iff, Finset.mem_singleton]
  constructor
  · rintro ⟨_, hd⟩
    exact (hT.connected.dist_eq_zero_iff.mp hd).symm
  · rintro rfl
    exact ⟨hT.self_mem_sector o w, dist_self⟩

/-- An internal vertex `v` is a parent-leaf in `(T, o)` if it is the parent of at least one leaf
(`main.tex:221`). -/
def IsParentLeaf (hT : T.IsTree) (o v : V) : Prop :=
  ∃ w : V, hT.IsChild o v w ∧ hT.IsLeaf o w

theorem isParentLeaf_def (hT : T.IsTree) (o v : V) :
    IsParentLeaf hT o v ↔ ∃ w : V, hT.IsChild o v w ∧ hT.IsLeaf o w := by
  rfl

@[simp, grind =]
theorem isParentLeaf_iff (hT : T.IsTree) {o v : V} :
    IsParentLeaf hT o v ↔ ∃ w : V, hT.IsChild o v w ∧ hT.IsLeaf o w := by
  rfl

/-- Two distinct vertices `u` and `v` are siblings in `(T, o)` if they share a common parent
(`main.tex:222`). -/
def AreSiblings (hT : T.IsTree) (o u v : V) : Prop :=
  u ≠ v ∧ ∃ p : V, hT.IsChild o p u ∧ hT.IsChild o p v

theorem areSiblings_def (hT : T.IsTree) (o u v : V) :
    AreSiblings hT o u v ↔ u ≠ v ∧ ∃ p : V, hT.IsChild o p u ∧ hT.IsChild o p v := by
  rfl

@[simp, grind =]
theorem areSiblings_iff (hT : T.IsTree) {o u v : V} :
    AreSiblings hT o u v ↔ u ≠ v ∧ ∃ p : V, hT.IsChild o p u ∧ hT.IsChild o p v := by
  rfl

theorem AreSiblings.symm {hT : T.IsTree} {o u v : V} (h : AreSiblings hT o u v) :
    AreSiblings hT o v u :=
  ⟨h.1.symm, let ⟨p, hpu, hpv⟩ := h.2; ⟨p, hpv, hpu⟩⟩

/-- The number `n₂` of degree-`2` vertices in a finite graph `T` (`main.tex:207, 829`). -/
noncomputable def degreeTwoCount [Fintype V] (T : SimpleGraph V) : ℕ :=
  (@Finset.filter V (fun v ↦ (T.neighborSet v).encard = 2) (Classical.decPred _) Finset.univ).card

theorem degreeTwoCount_def [Fintype V] (T : SimpleGraph V) :
    degreeTwoCount T =
      (@Finset.filter V (fun v ↦ (T.neighborSet v).encard = 2)
        (Classical.decPred _) Finset.univ).card := by
  rfl

theorem degreeTwoCount_eq_card_filter [Fintype V] (T : SimpleGraph V) [DecidableRel T.Adj] :
    degreeTwoCount T = (Finset.univ.filter fun v : V ↦ T.degree v = 2).card := by
  rw [degreeTwoCount_def]
  congr 1
  ext v
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, ← T.coe_neighborFinset v,
    Set.encard_coe_eq_coe_finsetCard, T.card_neighborFinset_eq_degree]
  norm_cast

/-! ### 2. Binary, Full, Perfect, Complete, FBTNP, and `(3, k)`-ary Trees -/

/-- A rooted tree `(T, o)` is a binary tree if every vertex has at most `2` children
(`main.tex:220`). -/
def IsBinaryTree (hT : T.IsTree) (o : V) : Prop :=
  ∀ v : V, (hT.children o v).encard ≤ 2

theorem isBinaryTree_def (hT : T.IsTree) (o : V) :
    IsBinaryTree hT o ↔ ∀ v : V, (hT.children o v).encard ≤ 2 := by
  rfl

@[simp, grind =]
theorem isBinaryTree_iff (hT : T.IsTree) {o : V} :
    IsBinaryTree hT o ↔ ∀ v : V, (hT.children o v).encard ≤ 2 := by
  rfl

theorem isBinaryTree_iff_ncard [Finite V] (hT : T.IsTree) {o : V} :
    IsBinaryTree hT o ↔ ∀ v : V, (hT.children o v).ncard ≤ 2 :=
  forall_congr' fun v ↦ by
    rw [← (Set.toFinite (hT.children o v)).cast_ncard_eq]
    norm_cast

/-- A rooted tree `(T, o)` is a full binary tree if every vertex has either `0` or `2` children
(`main.tex:179, 314`). -/
def IsFullBinaryTree (hT : T.IsTree) (o : V) : Prop :=
  ∀ v : V, (hT.children o v).encard = 0 ∨ (hT.children o v).encard = 2

theorem isFullBinaryTree_def (hT : T.IsTree) (o : V) :
    IsFullBinaryTree hT o ↔
      ∀ v : V, (hT.children o v).encard = 0 ∨ (hT.children o v).encard = 2 := by
  rfl

@[simp, grind =]
theorem isFullBinaryTree_iff (hT : T.IsTree) {o : V} :
    IsFullBinaryTree hT o ↔
      ∀ v : V, (hT.children o v).encard = 0 ∨ (hT.children o v).encard = 2 := by
  rfl

theorem isFullBinaryTree_iff_ncard [Finite V] (hT : T.IsTree) {o : V} :
    IsFullBinaryTree hT o ↔
      ∀ v : V, (hT.children o v).ncard = 0 ∨ (hT.children o v).ncard = 2 :=
  forall_congr' fun v ↦ by
    rw [← (Set.toFinite (hT.children o v)).cast_ncard_eq]
    norm_cast

theorem IsFullBinaryTree.isBinaryTree {hT : T.IsTree} {o : V} (h : IsFullBinaryTree hT o) :
    IsBinaryTree hT o := fun v ↦ by
  rcases h v with h0 | h2
  · simp [h0]
  · simp [h2]

theorem IsFullBinaryTree.ncard_children_of_isInternal [Finite V] {hT : T.IsTree} {o v : V}
    (h : IsFullBinaryTree hT o) (hv : hT.IsInternal o v) :
    (hT.children o v).ncard = 2 := by
  have hpos : 0 < (hT.children o v).ncard :=
    (Set.ncard_pos (Set.toFinite _)).mpr hv
  rcases (isFullBinaryTree_iff_ncard hT).mp h v with h0 | h2
  · omega
  · exact h2

/-- A finite rooted tree `(T, o)` is a perfect binary tree if all internal nodes have `2` children
and all leaves are at the maximum depth `hT.height o` (`main.tex:154, 249`). -/
def IsPerfectBinaryTree [Finite V] (hT : T.IsTree) (o : V) : Prop :=
  IsFullBinaryTree hT o ∧ ∀ v : V, hT.IsLeaf o v → T.dist o v = hT.height o

theorem isPerfectBinaryTree_def [Finite V] (hT : T.IsTree) (o : V) :
    IsPerfectBinaryTree hT o ↔
      IsFullBinaryTree hT o ∧ ∀ v : V, hT.IsLeaf o v → T.dist o v = hT.height o := by
  rfl

@[simp, grind =]
theorem isPerfectBinaryTree_iff [Finite V] (hT : T.IsTree) {o : V} :
    IsPerfectBinaryTree hT o ↔
      IsFullBinaryTree hT o ∧ ∀ v : V, hT.IsLeaf o v → T.dist o v = hT.height o := by
  rfl

theorem IsPerfectBinaryTree.isFullBinaryTree [Finite V] {hT : T.IsTree} {o : V}
    (h : IsPerfectBinaryTree hT o) : IsFullBinaryTree hT o := h.1

theorem IsPerfectBinaryTree.isBinaryTree [Finite V] {hT : T.IsTree} {o : V}
    (h : IsPerfectBinaryTree hT o) : IsBinaryTree hT o := h.1.isBinaryTree

/-- A finite rooted tree `(T, o)` belongs to the class `FBTNP` (Full Binary Tree Not Perfect) if it
is a full binary tree that is not perfect (`main.tex:329`). -/
def IsFBTNP [Finite V] (hT : T.IsTree) (o : V) : Prop :=
  IsFullBinaryTree hT o ∧ ¬IsPerfectBinaryTree hT o

theorem isFBTNP_def [Finite V] (hT : T.IsTree) (o : V) :
    IsFBTNP hT o ↔ IsFullBinaryTree hT o ∧ ¬IsPerfectBinaryTree hT o := by
  rfl

@[simp, grind =]
theorem isFBTNP_iff [Finite V] (hT : T.IsTree) {o : V} :
    IsFBTNP hT o ↔ IsFullBinaryTree hT o ∧ ¬IsPerfectBinaryTree hT o := by
  rfl

theorem IsFBTNP.isFullBinaryTree [Finite V] {hT : T.IsTree} {o : V} (h : IsFBTNP hT o) :
    IsFullBinaryTree hT o := h.1

theorem IsFBTNP.isBinaryTree [Finite V] {hT : T.IsTree} {o : V} (h : IsFBTNP hT o) :
    IsBinaryTree hT o := h.1.isBinaryTree

theorem IsFBTNP.not_isPerfectBinaryTree [Finite V] {hT : T.IsTree} {o : V} (h : IsFBTNP hT o) :
    ¬IsPerfectBinaryTree hT o := h.2

/-- A finite binary tree `(T, o)` of height `h` needs exactly `1` more leaf to be perfect if every
level `< h` is completely filled (`2` children at every vertex of depth `< h - 1`) and the last
level at depth `h` has `2 ^ h - 1` leaves (`main.tex:167, 281, 287`). -/
def NeedsOneLeafToBePerfect [Finite V] (hT : T.IsTree) (o : V) : Prop :=
  IsBinaryTree hT o ∧
    1 ≤ hT.height o ∧
    (∀ v : V, T.dist o v + 1 < hT.height o → (hT.children o v).ncard = 2) ∧
    (levelSet T o (hT.height o)).ncard = 2 ^ hT.height o - 1

theorem needsOneLeafToBePerfect_def [Finite V] (hT : T.IsTree) (o : V) :
    NeedsOneLeafToBePerfect hT o ↔
      IsBinaryTree hT o ∧
        1 ≤ hT.height o ∧
        (∀ v : V, T.dist o v + 1 < hT.height o → (hT.children o v).ncard = 2) ∧
        (levelSet T o (hT.height o)).ncard = 2 ^ hT.height o - 1 := by
  rfl

@[simp, grind =]
theorem needsOneLeafToBePerfect_iff [Finite V] (hT : T.IsTree) {o : V} :
    NeedsOneLeafToBePerfect hT o ↔
      IsBinaryTree hT o ∧
        1 ≤ hT.height o ∧
        (∀ v : V, T.dist o v + 1 < hT.height o → (hT.children o v).ncard = 2) ∧
        (levelSet T o (hT.height o)).ncard = 2 ^ hT.height o - 1 := by
  rfl

/-- Unlabeled structural condition satisfied by every complete binary tree (`main.tex:164, 279`):
a finite binary tree `(T, o)` in which every level `< hT.height o` is completely filled and at most
one node at depth `hT.height o - 1` has `1` child. This matches left-filled complete binary trees
exactly for height `≤ 2` and strictly generalizes them for height `≥ 3`. -/
def IsCompleteBinaryTree [Finite V] (hT : T.IsTree) (o : V) : Prop :=
  IsBinaryTree hT o ∧
    (∀ v : V, T.dist o v + 1 < hT.height o → (hT.children o v).ncard = 2) ∧
    {v : V | T.dist o v + 1 = hT.height o ∧ (hT.children o v).ncard = 1}.ncard ≤ 1

theorem isCompleteBinaryTree_def [Finite V] (hT : T.IsTree) (o : V) :
    IsCompleteBinaryTree hT o ↔
      IsBinaryTree hT o ∧
        (∀ v : V, T.dist o v + 1 < hT.height o → (hT.children o v).ncard = 2) ∧
        {v : V | T.dist o v + 1 = hT.height o ∧ (hT.children o v).ncard = 1}.ncard ≤ 1 := by
  rfl

@[simp, grind =]
theorem isCompleteBinaryTree_iff [Finite V] (hT : T.IsTree) {o : V} :
    IsCompleteBinaryTree hT o ↔
      IsBinaryTree hT o ∧
        (∀ v : V, T.dist o v + 1 < hT.height o → (hT.children o v).ncard = 2) ∧
        {v : V | T.dist o v + 1 = hT.height o ∧ (hT.children o v).ncard = 1}.ncard ≤ 1 := by
  rfl

/-- A complete binary tree of height `h` missing at least `2` leaves at its last level
(`main.tex:172, 290, 292`). -/
def IsCompleteBinaryTreeMissingTwoLeaves [Finite V] (hT : T.IsTree) (o : V) : Prop :=
  IsCompleteBinaryTree hT o ∧ (levelSet T o (hT.height o)).ncard + 2 ≤ 2 ^ hT.height o

theorem isCompleteBinaryTreeMissingTwoLeaves_def [Finite V] (hT : T.IsTree) (o : V) :
    IsCompleteBinaryTreeMissingTwoLeaves hT o ↔
      IsCompleteBinaryTree hT o ∧ (levelSet T o (hT.height o)).ncard + 2 ≤ 2 ^ hT.height o := by
  rfl

@[simp, grind =]
theorem isCompleteBinaryTreeMissingTwoLeaves_iff [Finite V] (hT : T.IsTree) {o : V} :
    IsCompleteBinaryTreeMissingTwoLeaves hT o ↔
      IsCompleteBinaryTree hT o ∧ (levelSet T o (hT.height o)).ncard + 2 ≤ 2 ^ hT.height o := by
  rfl

/-- A rooted tree `(T, o)` is a `(3, k)`-ary tree if every internal vertex has at least `2` and at
most `k` children (`main.tex:823`). -/
def IsThreeKAryTree (hT : T.IsTree) (o : V) (k : ℕ) : Prop :=
  ∀ v : V, hT.IsInternal o v → 2 ≤ (hT.children o v).encard ∧ (hT.children o v).encard ≤ k

theorem isThreeKAryTree_def (hT : T.IsTree) (o : V) (k : ℕ) :
    IsThreeKAryTree hT o k ↔
      ∀ v : V, hT.IsInternal o v →
        2 ≤ (hT.children o v).encard ∧ (hT.children o v).encard ≤ k := by
  rfl

@[simp, grind =]
theorem isThreeKAryTree_iff (hT : T.IsTree) {o : V} {k : ℕ} :
    IsThreeKAryTree hT o k ↔
      ∀ v : V, hT.IsInternal o v →
        2 ≤ (hT.children o v).encard ∧ (hT.children o v).encard ≤ k := by
  rfl

theorem isThreeKAryTree_iff_ncard [Finite V] (hT : T.IsTree) {o : V} {k : ℕ} :
    IsThreeKAryTree hT o k ↔
      ∀ v : V, hT.IsInternal o v →
        2 ≤ (hT.children o v).ncard ∧ (hT.children o v).ncard ≤ k :=
  forall_congr' fun v ↦ imp_congr_right fun _ ↦ by
    rw [← (Set.toFinite (hT.children o v)).cast_ncard_eq]
    norm_cast

theorem IsFullBinaryTree.isThreeKAryTree_two {hT : T.IsTree} {o : V}
    (h : IsFullBinaryTree hT o) : IsThreeKAryTree hT o 2 := fun v hv ↦ by
  rcases h v with h0 | h2
  · exact absurd (Set.encard_eq_zero.mp h0) hv.ne_empty
  · exact ⟨le_of_eq h2.symm, le_of_eq h2⟩

/-! ### 3. Sector Bridge Distance and Ancestor Localization -/

private lemma dist_getVert_le_sub_of_connected (hT : T.Connected) {u v : V} (p : T.Walk u v)
    {a b : ℕ} (hab : a ≤ b) (hb : b ≤ p.length) :
    T.dist (p.getVert a) (p.getVert b) ≤ b - a := by
  induction b with
  | zero =>
    obtain rfl : a = 0 := by omega
    simp
  | succ b ih =>
    by_cases hba : a = b + 1
    · subst hba; simp
    · have hadj : T.Adj (p.getVert b) (p.getVert (b + 1)) := p.adj_getVert_succ (by omega)
      have h1 := ih (by omega) (by omega)
      have h2 : T.dist (p.getVert b) (p.getVert (b + 1)) = 1 := dist_eq_one_iff_adj.mpr hadj
      have htri : T.dist (p.getVert a) (p.getVert (b + 1)) ≤
          T.dist (p.getVert a) (p.getVert b) + T.dist (p.getVert b) (p.getVert (b + 1)) :=
        hT.dist_triangle
      omega

/-- Along the unique path `hT.uniquePath u v` in a tree `T`, the distance between vertices at
indices `a ≤ b ≤ T.dist u v` is `b - a`. -/
theorem dist_uniquePath_getVert_eq_sub (hT : T.IsTree) {u v : V} {a b : ℕ}
    (hab : a ≤ b) (hb : b ≤ T.dist u v) :
    T.dist ((hT.uniquePath u v).getVert a) ((hT.uniquePath u v).getVert b) = b - a := by
  set p := hT.uniquePath u v
  have hlen : p.length = T.dist u v := hT.uniquePath_length_eq_dist u v
  have hb' : b ≤ p.length := hlen.symm ▸ hb
  have h1 : T.dist u (p.getVert a) ≤ a := by
    simpa using dist_getVert_le_sub_of_connected hT.connected p (Nat.zero_le a) (hab.trans hb')
  have h2 : T.dist (p.getVert a) (p.getVert b) ≤ b - a :=
    dist_getVert_le_sub_of_connected hT.connected p hab hb'
  have h3 : T.dist (p.getVert b) v ≤ p.length - b := by
    simpa [Walk.getVert_length] using dist_getVert_le_sub_of_connected hT.connected p hb' le_rfl
  have htri₁ : T.dist u v ≤ T.dist u (p.getVert b) + T.dist (p.getVert b) v :=
    hT.connected.dist_triangle
  have htri₂ : T.dist u (p.getVert b) ≤
      T.dist u (p.getVert a) + T.dist (p.getVert a) (p.getVert b) :=
    hT.connected.dist_triangle
  omega

/-- Any path from `x ∈ hT.sector o u` to `w ∉ hT.sector o u` for `u ≠ o` crosses the edge between
`u` and `hT.treeParent o u`. -/
theorem dist_eq_add_one_add_treeParent_of_notMem_sector (hT : T.IsTree) {o u x w : V}
    (hu : u ≠ o) (hx : x ∈ hT.sector o u) (hw : w ∉ hT.sector o u) :
    T.dist x w = T.dist x u + 1 + T.dist (hT.treeParent o u) w := by
  have hadj : T.Adj (hT.treeParent o u) u := hT.adj_treeParent hu
  have hbr : T.IsBridge s(u, hT.treeParent o u) := hT.isBridge_of_adj hadj.symm
  have hx_br : x ∈ T.bridgeReachSet u (hT.treeParent o u) := by
    rwa [← hT.sector_eq_bridgeReachSet_treeParent hu]
  have hw_br : w ∈ T.bridgeReachSet (hT.treeParent o u) u := by
    rw [← hT.compl_sector_eq_bridgeReachSet_treeParent hu]
    exact hw
  exact hT.connected.dist_eq_add_one_add_of_isBridge hbr hx_br hw_br

/-- **Ancestor-Sector Localization Lemma**: if `x ∈ hT.sector o u` and `w` satisfies
`T.dist x w + T.dist o u ≤ T.dist o w + T.dist x u + 1`, then `w ∈ hT.sector o u` and
`T.dist u w = T.dist o w - T.dist o u`. -/
theorem mem_sector_of_mem_sector_of_dist_add_dist_le (hT : T.IsTree) {o u x w : V}
    (hx : x ∈ hT.sector o u) (hd : T.dist x w + T.dist o u ≤ T.dist o w + T.dist x u + 1) :
    w ∈ hT.sector o u ∧ T.dist u w = T.dist o w - T.dist o u := by
  have hmem : w ∈ hT.sector o u := by
    by_cases hu : u = o
    · subst hu
      rw [hT.sector_root]
      trivial
    · by_contra hnot
      have hbridge := dist_eq_add_one_add_treeParent_of_notMem_sector hT hu hx hnot
      have hparent : T.dist o (hT.treeParent o u) + 1 = T.dist o u := by
        simpa [vertexLength_def] using hT.vertexLength_treeParent_add_one hu
      have htri : T.dist o w ≤ T.dist o (hT.treeParent o u) + T.dist (hT.treeParent o u) w :=
        hT.connected.dist_triangle
      omega
  refine ⟨hmem, ?_⟩
  have hadd := hT.isAncestor_iff_dist_add_dist_eq.mp hmem
  omega

/-- Every vertex `u` on `hT.uniquePath o x` at index `k ≤ T.dist o x` is an ancestor of `x` at depth
`k`. -/
theorem getVert_uniquePath_mem_sector_and_dist (hT : T.IsTree) (o x : V) {k : ℕ}
    (hk : k ≤ T.dist o x) :
    x ∈ hT.sector o ((hT.uniquePath o x).getVert k) ∧
      T.dist o ((hT.uniquePath o x).getVert k) = k := by
  have hsupp : (hT.uniquePath o x).getVert k ∈ (hT.uniquePath o x).support :=
    (hT.uniquePath o x).getVert_mem_support k
  refine ⟨(hT.isAncestor_def o _ x).mpr hsupp, ?_⟩
  simpa using dist_uniquePath_getVert_eq_sub hT (Nat.zero_le k) hk

/-! ### 4. Level Cardinality and Closed-Ball Level Intersection Bounds -/

/-- For any vertex `u` in a rooted tree `(T, o)` and any `r : ℕ`,
`sectorLevelFinset hT o u (r + 1)` is the union of `sectorLevelFinset hT o c r` over all children
`c ∈ hT.childrenFinset o u`. -/
theorem sectorLevelFinset_succ_eq_biUnion [Fintype V] [DecidableEq V] [T.LocallyFinite]
    (hT : T.IsTree) (o u : V) (r : ℕ) :
    sectorLevelFinset hT o u (r + 1) =
      (hT.childrenFinset o u).biUnion fun c ↦ sectorLevelFinset hT o c r := by
  ext w
  simp only [mem_sectorLevelFinset_iff, Finset.mem_biUnion, hT.mem_childrenFinset_iff]
  constructor
  · rintro ⟨hwu, hdist⟩
    have hwne : w ≠ u := by
      rintro rfl
      simp at hdist
    obtain ⟨c, ⟨hcu, hwc⟩, -⟩ := (hT.mem_sector_ne_iff_existsUnique_child).mp ⟨hwu, hwne⟩
    refine ⟨c, hcu, hwc, ?_⟩
    have h1 := hT.isAncestor_iff_dist_add_dist_eq.mp hwu
    have h2 := hT.isAncestor_iff_dist_add_dist_eq.mp hwc
    have h3 := (hT.isChild_iff_adj_and_dist_eq.mp hcu).2
    omega
  · rintro ⟨c, hcu, hwc, hdist⟩
    have hwu : w ∈ hT.sector o u := hT.isAncestor_trans hcu.isAncestor hwc
    refine ⟨hwu, ?_⟩
    have h1 := hT.isAncestor_iff_dist_add_dist_eq.mp hwu
    have h2 := hT.isAncestor_iff_dist_add_dist_eq.mp hwc
    have h3 := (hT.isChild_iff_adj_and_dist_eq.mp hcu).2
    omega

/-- In a binary tree `(T, o)`, every vertex `u` has at most `2 ^ r` descendants at distance `r`
below `u`. -/
theorem card_sectorLevelFinset_le_two_pow [Fintype V] (hT : T.IsTree) {o : V}
    (hbin : IsBinaryTree hT o) (u : V) (r : ℕ) :
    (sectorLevelFinset hT o u r).card ≤ 2 ^ r := by
  classical
  induction r generalizing u with
  | zero =>
    simp
  | succ r ih =>
    rw [sectorLevelFinset_succ_eq_biUnion]
    have hcard_c : (hT.childrenFinset o u).card ≤ 2 := by
      have h := (isBinaryTree_iff_ncard hT).mp hbin u
      rwa [← hT.coe_childrenFinset o u, Set.ncard_coe_finset] at h
    calc
      ((hT.childrenFinset o u).biUnion fun c ↦ sectorLevelFinset hT o c r).card
        ≤ ∑ c ∈ hT.childrenFinset o u, (sectorLevelFinset hT o c r).card := Finset.card_biUnion_le
      _ ≤ ∑ _c ∈ hT.childrenFinset o u, 2 ^ r := Finset.sum_le_sum fun c _ ↦ ih c
      _ = (hT.childrenFinset o u).card * 2 ^ r := by simp
      _ ≤ 2 * 2 ^ r := Nat.mul_le_mul_right (2 ^ r) hcard_c
      _ = 2 ^ (r + 1) := by ring

/-- In a binary tree `(T, o)`, level `d` has at most `2 ^ d` vertices. -/
theorem card_levelFinset_le_two_pow [Fintype V] (hT : T.IsTree) {o : V}
    (hbin : IsBinaryTree hT o) (d : ℕ) :
    (levelFinset T o d).card ≤ 2 ^ d := by
  rw [← sectorLevelFinset_root hT o d]
  exact card_sectorLevelFinset_le_two_pow hT hbin o d

/-- If `T.dist o x < d - r`, then `T.closedBallFinset x r` is disjoint from `levelFinset T o d`. -/
theorem closedBallFinset_inter_levelFinset_eq_empty_of_dist_lt [Fintype V] [DecidableEq V]
    (hT : T.IsTree) {o x : V} {r d : ℕ} (hlt : T.dist o x + r < d) :
    T.closedBallFinset x r ∩ levelFinset T o d = ∅ := by
  ext w
  simp only [Finset.mem_inter, hT.connected.mem_closedBallFinset_iff, mem_levelFinset_iff,
    Finset.notMem_empty, iff_false, not_and]
  intro hxw how
  have htri : T.dist o w ≤ T.dist o x + T.dist x w := hT.connected.dist_triangle
  omega

/-- If `r ≤ d` and `d - r ≤ T.dist o x`, then every vertex in
`T.closedBallFinset x r ∩ levelFinset T o d` lies in
`sectorLevelFinset hT o ((hT.uniquePath o x).getVert (d - r)) r`. -/
theorem closedBallFinset_inter_levelFinset_subset_sectorLevelFinset [Fintype V] [DecidableEq V]
    (hT : T.IsTree) {o x : V} {r d : ℕ} (hrd : r ≤ d) (hle : d - r ≤ T.dist o x) :
    T.closedBallFinset x r ∩ levelFinset T o d ⊆
      sectorLevelFinset hT o ((hT.uniquePath o x).getVert (d - r)) r := by
  intro w hw
  rw [Finset.mem_inter, hT.connected.mem_closedBallFinset_iff, mem_levelFinset_iff] at hw
  obtain ⟨hxw, how⟩ := hw
  obtain ⟨hx_sec, hdist_u⟩ := getVert_uniquePath_mem_sector_and_dist hT o x hle
  have hbound :
      T.dist x w + T.dist o ((hT.uniquePath o x).getVert (d - r)) ≤
        T.dist o w + T.dist x ((hT.uniquePath o x).getVert (d - r)) + 1 := by
    omega
  obtain ⟨hw_sec, hdist_uw⟩ :=
    mem_sector_of_mem_sector_of_dist_add_dist_le hT hx_sec hbound
  rw [mem_sectorLevelFinset_iff]
  exact ⟨hw_sec, by omega⟩

/-- **Ball-Level Intersection Bound (`main.tex:269`)**: in any binary tree `(T, o)`, a closed ball
`T.closedBallFinset x r` of radius `r` contains at most `2 ^ r` vertices at depth `d`. -/
theorem card_closedBallFinset_inter_levelFinset_le [Fintype V] [DecidableEq V] (hT : T.IsTree)
    {o : V} (hbin : IsBinaryTree hT o) (x : V) (r d : ℕ) :
    (T.closedBallFinset x r ∩ levelFinset T o d).card ≤ 2 ^ r := by
  by_cases hrd : r ≤ d
  · by_cases hlt : T.dist o x + r < d
    · rw [closedBallFinset_inter_levelFinset_eq_empty_of_dist_lt hT hlt, Finset.card_empty]
      exact Nat.zero_le _
    · have hle : d - r ≤ T.dist o x := by omega
      calc
        (T.closedBallFinset x r ∩ levelFinset T o d).card
          ≤ (sectorLevelFinset hT o ((hT.uniquePath o x).getVert (d - r)) r).card :=
            Finset.card_le_card
              (closedBallFinset_inter_levelFinset_subset_sectorLevelFinset hT hrd hle)
        _ ≤ 2 ^ r := card_sectorLevelFinset_le_two_pow hT hbin _ r
  · calc
      (T.closedBallFinset x r ∩ levelFinset T o d).card
        ≤ (levelFinset T o d).card := Finset.card_le_card Finset.inter_subset_right
      _ ≤ 2 ^ d := card_levelFinset_le_two_pow hT hbin d
      _ ≤ 2 ^ r := Nat.pow_le_pow_right (by omega) (by omega)

/-- If `d - r + 1 ≤ T.dist o x` and `1 ≤ r`, then `T.closedBallFinset x r` contains at most
`2 ^ (r - 1)` vertices at depth `d` (`main.tex:287`). -/
theorem card_closedBallFinset_inter_levelFinset_le_half_of_gt [Fintype V] [DecidableEq V]
    (hT : T.IsTree) {o : V} (hbin : IsBinaryTree hT o) {x : V} {r d : ℕ} (hr : 1 ≤ r)
    (hd : r ≤ d) (hgt : d - r + 1 ≤ T.dist o x) :
    (T.closedBallFinset x r ∩ levelFinset T o d).card ≤ 2 ^ (r - 1) := by
  set c := (hT.uniquePath o x).getVert (d - r + 1)
  have hsub : T.closedBallFinset x r ∩ levelFinset T o d ⊆ sectorLevelFinset hT o c (r - 1) := by
    intro w hw
    rw [Finset.mem_inter, hT.connected.mem_closedBallFinset_iff, mem_levelFinset_iff] at hw
    obtain ⟨hxw, how⟩ := hw
    obtain ⟨hx_sec, hdist_c⟩ := getVert_uniquePath_mem_sector_and_dist hT o x hgt
    change x ∈ hT.sector o c at hx_sec
    change T.dist o c = d - r + 1 at hdist_c
    have hbound : T.dist x w + T.dist o c ≤ T.dist o w + T.dist x c + 1 := by omega
    obtain ⟨hw_sec, hdist_cw⟩ :=
      mem_sector_of_mem_sector_of_dist_add_dist_le hT hx_sec hbound
    rw [mem_sectorLevelFinset_iff]
    exact ⟨hw_sec, by omega⟩
  exact (Finset.card_le_card hsub).trans (card_sectorLevelFinset_le_two_pow hT hbin c (r - 1))

/-- **Two-Level Ball Intersection Bound (`main.tex:287`)**: in any binary tree `(T, o)`, for `1 ≤ r`
and `1 ≤ d`, a closed ball `T.closedBallFinset x r` of radius `r` contains at most
`2 ^ r + 2 ^ (r - 1)` vertices across depths `d` and `d - 1` combined. -/
theorem card_closedBallFinset_inter_two_levels_le [Fintype V] [DecidableEq V] (hT : T.IsTree)
    {o : V} (hbin : IsBinaryTree hT o) (x : V) {r d : ℕ} (hr : 1 ≤ r) (hd : 1 ≤ d) :
    (T.closedBallFinset x r ∩ (levelFinset T o d ∪ levelFinset T o (d - 1))).card ≤
      2 ^ r + 2 ^ (r - 1) := by
  rw [Finset.inter_union_distrib_left]
  have hle_sum :
      (T.closedBallFinset x r ∩ levelFinset T o d ∪
        T.closedBallFinset x r ∩ levelFinset T o (d - 1)).card ≤
      (T.closedBallFinset x r ∩ levelFinset T o d).card +
        (T.closedBallFinset x r ∩ levelFinset T o (d - 1)).card := Finset.card_union_le _ _
  refine hle_sum.trans ?_
  by_cases hlt : T.dist o x + r < d
  · rw [closedBallFinset_inter_levelFinset_eq_empty_of_dist_lt hT hlt, Finset.card_empty, zero_add]
    exact (card_closedBallFinset_inter_levelFinset_le hT hbin x r (d - 1)).trans
      (Nat.le_add_right _ _)
  · by_cases hrd : d < r
    · have h1 : (T.closedBallFinset x r ∩ levelFinset T o d).card ≤ 2 ^ d :=
        (Finset.card_le_card Finset.inter_subset_right).trans
          (card_levelFinset_le_two_pow hT hbin d)
      have h2 : (T.closedBallFinset x r ∩ levelFinset T o (d - 1)).card ≤ 2 ^ (d - 1) :=
        (Finset.card_le_card Finset.inter_subset_right).trans
          (card_levelFinset_le_two_pow hT hbin (d - 1))
      have hp1 : 2 ^ d ≤ 2 ^ (r - 1) := Nat.pow_le_pow_right (by omega) (by omega)
      have hp2 : 2 ^ (d - 1) ≤ 2 ^ r := Nat.pow_le_pow_right (by omega) (by omega)
      omega
    · by_cases hgt : d - r + 1 ≤ T.dist o x
      · have h1 := card_closedBallFinset_inter_levelFinset_le_half_of_gt hT hbin hr (by omega) hgt
        have h2 := card_closedBallFinset_inter_levelFinset_le hT hbin x r (d - 1)
        omega
      · have heq : T.dist o x = d - r := by omega
        have h1 := card_closedBallFinset_inter_levelFinset_le hT hbin x r d
        have h2 : (T.closedBallFinset x r ∩ levelFinset T o (d - 1)).card ≤ 2 ^ (r - 1) := by
          have hsub :
              T.closedBallFinset x r ∩ levelFinset T o (d - 1) ⊆
                sectorLevelFinset hT o x (r - 1) := by
            intro w hw
            rw [Finset.mem_inter, hT.connected.mem_closedBallFinset_iff, mem_levelFinset_iff] at hw
            obtain ⟨hxw, how⟩ := hw
            have hbound : T.dist x w + T.dist o x ≤ T.dist o w + T.dist x x + 1 := by omega
            obtain ⟨hw_sec, hdist_xw⟩ :=
              mem_sector_of_mem_sector_of_dist_add_dist_le hT (hT.self_mem_sector o x) hbound
            rw [mem_sectorLevelFinset_iff]
            exact ⟨hw_sec, by omega⟩
          exact (Finset.card_le_card hsub).trans
            (card_sectorLevelFinset_le_two_pow hT hbin x (r - 1))
        omega

end Papers.arxiv_2308_02825
