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
bounds from Sections 1 and 2 (`main.tex:110, 219`) of Sandip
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
  `Papers.«arxiv-2308.02825».completeBinaryHeapGraph`,
  `Papers.«arxiv-2308.02825».IsCompleteBinaryTree`,
  `Papers.«arxiv-2308.02825».IsCompleteBinaryTreeMissingTwoLeaves`: complete binary trees and the
  last-level leaf conditions of Section 4 (`main.tex:167-174, 281-297`).
- `Papers.«arxiv-2308.02825».IsThreeKAryTree`, `Papers.«arxiv-2308.02825».degreeTwoCount`:
  `(3, k)`-ary trees and the count `n₂` of degree-`2` vertices from Section 6 (`main.tex:822-835`).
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

/-- The canonical left-filled complete binary tree on `n` vertices (`Fin n`), rooted at `0`,
where every nonzero vertex `v` has parent `(v - 1) / 2` (equivalently, each vertex `u` has left
child `2 * u + 1` and right child `2 * u + 2` whenever in bounds). -/
@[expose] def completeBinaryHeapGraph (n : ℕ) : SimpleGraph (Fin n) where
  Adj u v :=
    (0 < v.val ∧ u.val = (v.val - 1) / 2) ∨ (0 < u.val ∧ v.val = (u.val - 1) / 2)
  symm := ⟨fun _ _ h ↦ h.symm⟩
  loopless := ⟨fun u hu ↦ by rcases hu with ⟨h, he⟩ | ⟨h, he⟩ <;> omega⟩

theorem completeBinaryHeapGraph_def (n : ℕ) :
    completeBinaryHeapGraph n =
      { Adj := fun u v ↦
          (0 < v.val ∧ u.val = (v.val - 1) / 2) ∨ (0 < u.val ∧ v.val = (u.val - 1) / 2)
        symm := ⟨fun _ _ h ↦ h.symm⟩
        loopless := ⟨fun u hu ↦ by rcases hu with ⟨h, he⟩ | ⟨h, he⟩ <;> omega⟩ } :=
  rfl

theorem completeBinaryHeapGraph_adj {n : ℕ} {u v : Fin n} :
    (completeBinaryHeapGraph n).Adj u v ↔
      (0 < v.val ∧ u.val = (v.val - 1) / 2) ∨ (0 < u.val ∧ v.val = (u.val - 1) / 2) :=
  Iff.rfl

private def heapDepth : ℕ → ℕ
  | 0 => 0
  | k + 1 => heapDepth (k / 2) + 1

private lemma heapDepth_mono {a b : ℕ} (hab : a ≤ b) : heapDepth a ≤ heapDepth b := by
  induction b using Nat.strong_induction_on generalizing a with
  | ind b ih =>
    cases a with
    | zero => simp [heapDepth]
    | succ a' =>
      cases b with
      | zero => omega
      | succ b' =>
        have hdiv : a' / 2 ≤ b' / 2 := Nat.div_le_div_right (by omega)
        have hlt : b' / 2 < b' + 1 := by omega
        simp only [heapDepth]
        exact Nat.succ_le_succ (ih (b' / 2) hlt hdiv)

private lemma lt_of_heapDepth_add_one_lt {u v : ℕ} (h : heapDepth u + 1 < heapDepth v) :
    2 * u + 2 < v := by
  cases v with
  | zero => simp [heapDepth] at h
  | succ k =>
    simp only [heapDepth] at h
    by_contra hle
    have hdiv : k / 2 ≤ u := by omega
    have := heapDepth_mono hdiv
    omega

/-- For `0 < n`, `completeBinaryHeapGraph n` is a tree. -/
theorem isTree_completeBinaryHeapGraph {n : ℕ} (hn : 0 < n) :
    (completeBinaryHeapGraph n).IsTree := by
  let _ : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  rw [isTree_iff_connected_and_card]
  refine ⟨Connected.mk fun u v ↦ ?_, ?_⟩
  · have h0 : ∀ k : ℕ, ∀ hk : k < n,
        (completeBinaryHeapGraph n).Reachable ⟨0, hn⟩ ⟨k, hk⟩ := fun k ↦ by
      induction k using Nat.strong_induction_on with
      | ind k ih =>
        intro hk
        cases k with
        | zero => exact Reachable.refl _
        | succ m =>
          have hm : m / 2 < m + 1 := by omega
          have hmn : m / 2 < n := by omega
          have hadj : (completeBinaryHeapGraph n).Adj ⟨m / 2, hmn⟩ ⟨m + 1, hk⟩ :=
            Or.inl ⟨Nat.succ_pos m, by simp⟩
          exact (ih (m / 2) hm hmn).trans hadj.reachable
    exact (h0 u.val u.isLt).symm.trans (h0 v.val v.isLt)
  · classical
    let G := completeBinaryHeapGraph n
    let f : {v : Fin n // 0 < v.val} → Sym2 (Fin n) :=
      fun v ↦ s(⟨(v.1.val - 1) / 2, by omega⟩, v.1)
    have hf_inj : Function.Injective f := by
      intro u v huv
      rw [Sym2.eq_iff] at huv
      rcases huv with ⟨_, h2⟩ | ⟨h1, h2⟩
      · exact Subtype.ext h2
      · have h1v := congrArg Fin.val h1
        have h2v := congrArg Fin.val h2
        dsimp only at h1v h2v
        omega
    have himg : G.edgeFinset = Finset.univ.image f := by
      ext e
      induction e using Sym2.ind with
      | _ a b =>
        simp only [mem_edgeFinset, mem_edgeSet, Finset.mem_image, Finset.mem_univ, true_and]
        constructor
        · rintro (⟨hb, hab⟩ | ⟨ha, hba⟩)
          · refine ⟨⟨b, hb⟩, ?_⟩
            have ha' : a = ⟨(b.val - 1) / 2, by omega⟩ := Fin.ext hab
            simp [f, ha']
          · refine ⟨⟨a, ha⟩, ?_⟩
            have hb' : b = ⟨(a.val - 1) / 2, by omega⟩ := Fin.ext hba
            rw [Sym2.eq_swap]
            simp [f, hb']
        · rintro ⟨v, hv⟩
          rw [Sym2.eq_iff] at hv
          rcases hv with ⟨h1, h2⟩ | ⟨h1, h2⟩
          · left
            have h1v := congrArg Fin.val h1
            have h2v := congrArg Fin.val h2
            dsimp only at h1v h2v
            exact ⟨by have := v.2; omega, by omega⟩
          · right
            have h1v := congrArg Fin.val h1
            have h2v := congrArg Fin.val h2
            dsimp only at h1v h2v
            exact ⟨by have := v.2; omega, by omega⟩
    have hcard_pos : Fintype.card {v : Fin n // 0 < v.val} = n - 1 := by
      let e : {v : Fin n // 0 < v.val} ≃ Fin (n - 1) :=
        { toFun := fun v ↦ ⟨v.1.val - 1, by omega⟩
          invFun := fun k ↦ ⟨⟨k.val + 1, by omega⟩, by simp⟩
          left_inv := fun v ↦ Subtype.ext (Fin.ext (by dsimp only; have := v.2; omega))
          right_inv := fun k ↦ Fin.ext (by simp) }
      rw [Fintype.card_congr e, Fintype.card_fin]
    have hcard_edge : Nat.card G.edgeSet = n - 1 := by
      rw [← G.coe_edgeFinset, Nat.card_coe_set_eq, Set.ncard_coe_finset,
        himg, Finset.card_image_of_injective _ hf_inj, Finset.card_univ, hcard_pos]
    rw [hcard_edge, Nat.card_eq_fintype_card, Fintype.card_fin]
    omega

private lemma dist_completeBinaryHeapGraph_root {n : ℕ} (hn : 0 < n) (v : Fin n) :
    (completeBinaryHeapGraph n).dist ⟨0, hn⟩ v = heapDepth v.val := by
  let G := completeBinaryHeapGraph n
  have hG : G.IsTree := isTree_completeBinaryHeapGraph hn
  apply le_antisymm
  · suffices h : ∀ k : ℕ, ∀ hk : k < n, G.dist ⟨0, hn⟩ ⟨k, hk⟩ ≤ heapDepth k from
      h v.val v.isLt
    intro k
    induction k using Nat.strong_induction_on with
    | ind k ih =>
      intro hk
      cases k with
      | zero => simp [heapDepth]
      | succ m =>
        have hm : m / 2 < m + 1 := by omega
        have hmn : m / 2 < n := by omega
        have hadj : G.Adj ⟨m / 2, hmn⟩ ⟨m + 1, hk⟩ := Or.inl ⟨Nat.succ_pos m, by simp⟩
        have htri : G.dist ⟨0, hn⟩ ⟨m + 1, hk⟩ ≤
            G.dist ⟨0, hn⟩ ⟨m / 2, hmn⟩ + G.dist ⟨m / 2, hmn⟩ ⟨m + 1, hk⟩ :=
          hG.connected.dist_triangle
        have h1 : G.dist ⟨m / 2, hmn⟩ ⟨m + 1, hk⟩ = 1 := dist_eq_one_iff_adj.mpr hadj
        have hih := ih (m / 2) hm hmn
        simp only [heapDepth]
        omega
  · have hwalk :
        ∀ {a b : Fin n} (w : G.Walk a b), heapDepth b.val ≤ heapDepth a.val + w.length := by
      intro a b w
      induction w with
      | nil => exact Nat.le_add_right _ _
      | @cons x y z hadj q ih =>
        have hstep : heapDepth y.val ≤ heapDepth x.val + 1 := by
          rcases hadj with ⟨hy, hxy⟩ | ⟨hx, hyx⟩
          · obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hy)
            have hm' : y.val = m + 1 := hm
            have hdiv : x.val = m / 2 := by rw [hxy, hm']; simp
            rw [hm', hdiv]
            simp [heapDepth]
          · exact (heapDepth_mono (by omega)).trans (Nat.le_add_right _ 1)
        simp only [Walk.length_cons]
        omega
    have hlen := hwalk (hG.uniquePath ⟨0, hn⟩ v)
    rw [hG.uniquePath_length_eq_dist] at hlen
    simpa [heapDepth] using hlen

private lemma height_completeBinaryHeapGraph {n : ℕ} (hn : 0 < n) :
    (isTree_completeBinaryHeapGraph hn).height ⟨0, hn⟩ = heapDepth (n - 1) := by
  let hG := isTree_completeBinaryHeapGraph hn
  apply le_antisymm
  · rw [hG.height_le_iff]
    intro v
    rw [vertexLength_def, dist_completeBinaryHeapGraph_root]
    exact heapDepth_mono (by omega)
  · have hle := hG.vertexLength_le_height ⟨0, hn⟩ ⟨n - 1, by omega⟩
    rwa [vertexLength_def, dist_completeBinaryHeapGraph_root] at hle

private lemma children_completeBinaryHeapGraph {n : ℕ} (hn : 0 < n) (u : Fin n) :
    (isTree_completeBinaryHeapGraph hn).children ⟨0, hn⟩ u =
      {w : Fin n | w.val = 2 * u.val + 1 ∨ w.val = 2 * u.val + 2} := by
  let hG := isTree_completeBinaryHeapGraph hn
  ext w
  rw [hG.mem_children_iff, hG.isChild_iff_adj_and_dist_eq,
    dist_completeBinaryHeapGraph_root, dist_completeBinaryHeapGraph_root]
  constructor
  · rintro ⟨hadj, hdist⟩
    have hlt : u.val < w.val := by
      by_contra hle
      have := heapDepth_mono (show w.val ≤ u.val by omega)
      omega
    rcases hadj with ⟨_, hu⟩ | ⟨_, hw⟩
    · simp only [Set.mem_ofPred_eq]
      omega
    · omega
  · intro hw
    rcases hw with hw1 | hw2
    · refine ⟨Or.inl ⟨by omega, by omega⟩, ?_⟩
      obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : w.val ≠ 0)
      have hm' : w.val = m + 1 := hm
      have hdiv : m / 2 = u.val := by omega
      rw [hm']
      simp [heapDepth, hdiv]
    · refine ⟨Or.inl ⟨by omega, by omega⟩, ?_⟩
      obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : w.val ≠ 0)
      have hm' : w.val = m + 1 := hm
      have hdiv : m / 2 = u.val := by omega
      rw [hm']
      simp [heapDepth, hdiv]

/-- A finite rooted tree `(T, o)` is a complete binary tree (`main.tex:164, 279`) if every level
except possibly the last is completely filled and all nodes in the last level are filled from as
left as possible—equivalently, `(T, o)` is rooted-graph-isomorphic to `completeBinaryHeapGraph n`
rooted at `0` for some `n ≥ 1`. -/
def IsCompleteBinaryTree (_hT : T.IsTree) (o : V) : Prop :=
  ∃ (n : ℕ) (hn : 0 < n) (e : V ≃ Fin n),
    e o = ⟨0, hn⟩ ∧ ∀ u v : V, T.Adj u v ↔ (completeBinaryHeapGraph n).Adj (e u) (e v)

theorem isCompleteBinaryTree_def (hT : T.IsTree) (o : V) :
    IsCompleteBinaryTree hT o ↔
      ∃ (n : ℕ) (hn : 0 < n) (e : V ≃ Fin n),
        e o = ⟨0, hn⟩ ∧ ∀ u v : V, T.Adj u v ↔ (completeBinaryHeapGraph n).Adj (e u) (e v) := by
  rfl

@[simp, grind =]
theorem isCompleteBinaryTree_iff (hT : T.IsTree) {o : V} :
    IsCompleteBinaryTree hT o ↔
      ∃ (n : ℕ) (hn : 0 < n) (e : V ≃ Fin n),
        e o = ⟨0, hn⟩ ∧ ∀ u v : V, T.Adj u v ↔ (completeBinaryHeapGraph n).Adj (e u) (e v) := by
  rfl

private lemma ncard_children_completeBinaryHeapGraph_eq_two {n : ℕ} (hn : 0 < n) (u : Fin n)
    (hu : 2 * u.val + 2 < n) :
    ((isTree_completeBinaryHeapGraph hn).children ⟨0, hn⟩ u).ncard = 2 := by
  let c₁ : Fin n := ⟨2 * u.val + 1, by omega⟩
  let c₂ : Fin n := ⟨2 * u.val + 2, hu⟩
  have hne : c₁ ≠ c₂ := fun h ↦ by have := congrArg Fin.val h; dsimp [c₁, c₂] at this; omega
  have hset : (isTree_completeBinaryHeapGraph hn).children ⟨0, hn⟩ u = {c₁, c₂} := by
    rw [children_completeBinaryHeapGraph]
    ext w
    simp only [Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff, Fin.ext_iff, c₁, c₂]
  rw [hset, Set.ncard_pair hne]

private lemma ncard_children_completeBinaryHeapGraph_eq_zero {n : ℕ} (hn : 0 < n) (u : Fin n)
    (hu : n ≤ 2 * u.val + 1) :
    ((isTree_completeBinaryHeapGraph hn).children ⟨0, hn⟩ u).ncard = 0 := by
  have hset : (isTree_completeBinaryHeapGraph hn).children ⟨0, hn⟩ u = ∅ := by
    rw [children_completeBinaryHeapGraph]
    ext w
    simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
    omega
  rw [hset, Set.ncard_empty]

private lemma image_children_treeRootedIso {W : Type*} {G : SimpleGraph W} (hT : T.IsTree)
    {hG : G.IsTree} {o' : W} {o : V} (eIso : TreeRootedIso hT o hG o') (u : V) :
    eIso '' hT.children o u = hG.children o' (eIso u) := by
  ext w
  constructor
  · rintro ⟨x, hx, rfl⟩
    rw [hG.mem_children_iff, eIso.map_isChild_iff]
    exact hx
  · intro hw
    refine ⟨eIso.symm w, ?_, eIso.apply_symm_apply w⟩
    rw [hT.mem_children_iff, ← eIso.map_isChild_iff, eIso.apply_symm_apply]
    exact hw

private lemma ncard_children_treeRootedIso {W : Type*} {G : SimpleGraph W} (hT : T.IsTree)
    {hG : G.IsTree} {o' : W} {o : V} (eIso : TreeRootedIso hT o hG o') (u : V) :
    (hT.children o u).ncard = (hG.children o' (eIso u)).ncard := by
  rw [← image_children_treeRootedIso hT eIso u,
    Set.ncard_image_of_injective (hT.children o u) (EquivLike.injective eIso)]

theorem IsCompleteBinaryTree.isBinaryTree [Finite V] {hT : T.IsTree} {o : V}
    (hcbt : IsCompleteBinaryTree hT o) : IsBinaryTree hT o := by
  rcases hcbt with ⟨n, hn, e, heo, hadj⟩
  let eIso : TreeRootedIso hT o (isTree_completeBinaryHeapGraph hn) ⟨0, hn⟩ :=
    ⟨⟨e, fun {u v} ↦ (hadj u v).symm⟩, heo⟩
  rw [isBinaryTree_iff_ncard]
  intro v
  rw [ncard_children_treeRootedIso hT eIso v, children_completeBinaryHeapGraph]
  have hsub : {w : Fin n | w.val = 2 * (eIso v).val + 1 ∨ w.val = 2 * (eIso v).val + 2} ⊆
      ({⟨(2 * (eIso v).val + 1) % n, Nat.mod_lt _ hn⟩,
        ⟨(2 * (eIso v).val + 2) % n, Nat.mod_lt _ hn⟩} : Set (Fin n)) := by
    intro w hw
    rcases hw with hw1 | hw2
    · left; exact Fin.ext (by dsimp only; rw [← hw1, Nat.mod_eq_of_lt w.isLt])
    · right; exact Fin.ext (by dsimp only; rw [← hw2, Nat.mod_eq_of_lt w.isLt])
  refine (Set.ncard_le_ncard hsub (Set.toFinite _)).trans ?_
  exact (Set.ncard_insert_le _ _).trans (by simp [Set.ncard_singleton])

theorem IsCompleteBinaryTree.ncard_children_eq_two_of_dist_add_one_lt [Finite V] {hT : T.IsTree}
    {o : V} (hcbt : IsCompleteBinaryTree hT o) {v : V} (hv : T.dist o v + 1 < hT.height o) :
    (hT.children o v).ncard = 2 := by
  rcases hcbt with ⟨n, hn, e, heo, hadj⟩
  let eIso : TreeRootedIso hT o (isTree_completeBinaryHeapGraph hn) ⟨0, hn⟩ :=
    ⟨⟨e, fun {u w} ↦ (hadj u w).symm⟩, heo⟩
  have hdist : (completeBinaryHeapGraph n).dist ⟨0, hn⟩ (eIso v) = T.dist o v := by
    simpa [SimpleGraph.vertexLength_def] using eIso.map_vertexLength v
  have hv' : heapDepth (eIso v).val + 1 < heapDepth (n - 1) := by
    rw [← dist_completeBinaryHeapGraph_root hn (eIso v), ← height_completeBinaryHeapGraph hn,
      hdist, ← eIso.height_eq]
    exact hv
  have hlt : 2 * (eIso v).val + 2 < n - 1 := lt_of_heapDepth_add_one_lt hv'
  rw [ncard_children_treeRootedIso hT eIso v]
  exact ncard_children_completeBinaryHeapGraph_eq_two hn (eIso v) (by omega)

theorem IsCompleteBinaryTree.ncard_one_child_le_one [Finite V] {hT : T.IsTree} {o : V}
    (hcbt : IsCompleteBinaryTree hT o) :
    {v : V | T.dist o v + 1 = hT.height o ∧ (hT.children o v).ncard = 1}.ncard ≤ 1 := by
  rcases hcbt with ⟨n, hn, e, heo, hadj⟩
  let eIso : TreeRootedIso hT o (isTree_completeBinaryHeapGraph hn) ⟨0, hn⟩ :=
    ⟨⟨e, fun {u w} ↦ (hadj u w).symm⟩, heo⟩
  have hsub : Set.Subsingleton
      {v : V | T.dist o v + 1 = hT.height o ∧ (hT.children o v).ncard = 1} := by
    intro v₁ hv₁ v₂ hv₂
    have h1 : ((isTree_completeBinaryHeapGraph hn).children ⟨0, hn⟩ (eIso v₁)).ncard = 1 := by
      rw [← ncard_children_treeRootedIso hT eIso v₁]
      exact hv₁.2
    have h2 : ((isTree_completeBinaryHeapGraph hn).children ⟨0, hn⟩ (eIso v₂)).ncard = 1 := by
      rw [← ncard_children_treeRootedIso hT eIso v₂]
      exact hv₂.2
    have hlt₁ : ¬2 * (eIso v₁).val + 2 < n := fun h ↦ by
      have := ncard_children_completeBinaryHeapGraph_eq_two hn (eIso v₁) h; omega
    have hge₁ : ¬n ≤ 2 * (eIso v₁).val + 1 := fun h ↦ by
      have := ncard_children_completeBinaryHeapGraph_eq_zero hn (eIso v₁) h; omega
    have hlt₂ : ¬2 * (eIso v₂).val + 2 < n := fun h ↦ by
      have := ncard_children_completeBinaryHeapGraph_eq_two hn (eIso v₂) h; omega
    have hge₂ : ¬n ≤ 2 * (eIso v₂).val + 1 := fun h ↦ by
      have := ncard_children_completeBinaryHeapGraph_eq_zero hn (eIso v₂) h; omega
    have heq_fin : eIso v₁ = eIso v₂ := Fin.ext (by omega)
    exact (EquivLike.injective eIso) heq_fin
  rcases Set.eq_empty_or_nonempty
      {v : V | T.dist o v + 1 = hT.height o ∧ (hT.children o v).ncard = 1} with h_empty | ⟨x, hx⟩
  · rw [h_empty, Set.ncard_empty]
    omega
  · have h_sing :
        {v : V | T.dist o v + 1 = hT.height o ∧ (hT.children o v).ncard = 1} = {x} := by
      ext y
      exact ⟨fun hy ↦ hsub hy hx, fun hy ↦ by rw [Set.mem_singleton_iff] at hy; rwa [hy]⟩
    rw [h_sing, Set.ncard_singleton]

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
