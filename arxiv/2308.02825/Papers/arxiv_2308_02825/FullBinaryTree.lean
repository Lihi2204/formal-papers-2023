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

public import Papers.arxiv_2308_02825.Defs

/-!
# Full Binary Trees Not Perfect (`arXiv:2308.02825`, Section 5)

Formalizes the introductory structural results, Theorem 4 (`\label{FBTNP}`), Proposition 1
(`\label{maximalfullbinary}`), and the diametral-path subtree and sector-pruning infrastructure
from Section 5 (`\label{sec:Full Binary Tree}`) of Sandip Das, Sk Samim Islam, Ritam M Mitra, and
Sanchita Paul, *Burning a binary tree and its generalization* (`arXiv:2308.02825v1`), under
standard Lean axioms.

## Main declarations

- `Papers.«arxiv-2308.02825».isFullBinaryTree_sectorGraph`,
  `Papers.«arxiv-2308.02825».not_isPerfectBinaryTree_both_children_of_isFBTNP`: sector restriction
  and root-child decomposition for full binary trees that are not perfect (FBTNP).
- `Papers.«arxiv-2308.02825».burningNumber_le_height_of_isFBTNP`: Theorem 4 (`\label{FBTNP}`),
  showing `T.burningNumber ≤ hT.height o` for every finite FBTNP `(T, hT, o)`.
- `Papers.«arxiv-2308.02825».card_closedBallFinset_le_three_mul_two_pow_sub_two`,
  `Papers.«arxiv-2308.02825».card_le_three_mul_two_pow_sub_one_sub_two_mul_of_burningNumber_le`:
  maximal ball capacity and vertex-count bound `3 * (2 ^ k - 1) - 2 * k` for binary/subcubic trees
  burned in at most `k` steps.
- `Papers.«arxiv-2308.02825».exists_maximal_isFBTNP_burningNumber_le`,
  `Papers.«arxiv-2308.02825».exists_maximal_isFBTNP_burningNumber_eq`: Proposition 1
  (`\label{maximalfullbinary}`), constructively exhibiting for every `k ≥ 2` a maximal FBTNP on
  `3 * (2 ^ k - 1) - 2 * k` vertices with burning number `k`.
- `Papers.«arxiv-2308.02825».diametralSubtreeLeft`,
  `Papers.«arxiv-2308.02825».diametralSubtreeRight`,
  `Papers.«arxiv-2308.02825».prunedSectorSet`,
  `Papers.«arxiv-2308.02825».isTree_induce_prunedSectorSet`,
  `Papers.«arxiv-2308.02825».isFullBinaryTree_induce_prunedSectorSet`: diametral-path subtrees and
  sector pruning preserving tree and full-binary-tree structure.
-/

public section

namespace Papers.arxiv_2308_02825

open SimpleGraph

variable {V : Type*} {T : SimpleGraph V}

/-! ### 1. Sector Restriction and Root-Child Decomposition for FBTNP -/

private lemma image_val_children_sectorGraph (hT : T.IsTree) (o u : V) (x : hT.sector o u) :
    Subtype.val '' (hT.isTree_sectorGraph o u).children (hT.sectorRoot o u) x =
      hT.children o x.1 := by
  ext w
  constructor
  · rintro ⟨y, hy, rfl⟩
    rw [IsTree.mem_children_iff, hT.isChild_sectorGraph_iff] at hy
    exact hy
  · intro hw
    rw [IsTree.mem_children_iff] at hw
    have hw_mem : w ∈ hT.sector o u := hT.isAncestor_trans x.2 hw.isAncestor
    refine ⟨⟨w, hw_mem⟩, ?_, rfl⟩
    rw [IsTree.mem_children_iff, hT.isChild_sectorGraph_iff]
    exact hw

private lemma encard_children_sectorGraph (hT : T.IsTree) (o u : V) (x : hT.sector o u) :
    ((hT.isTree_sectorGraph o u).children (hT.sectorRoot o u) x).encard =
      (hT.children o x.1).encard := by
  rw [← Subtype.val_injective.encard_image, image_val_children_sectorGraph hT o u x]

/-- Any sector subtree of a binary tree is a binary tree. -/
theorem isBinaryTree_sectorGraph (hT : T.IsTree) {o : V} (hbin : IsBinaryTree hT o) (u : V) :
    IsBinaryTree (hT.isTree_sectorGraph o u) (hT.sectorRoot o u) := by
  rw [isBinaryTree_iff] at hbin ⊢
  intro x
  rw [encard_children_sectorGraph]
  exact hbin x.1

/-- Any sector subtree of a full binary tree is a full binary tree. -/
theorem isFullBinaryTree_sectorGraph (hT : T.IsTree) {o : V} (hfull : IsFullBinaryTree hT o)
    (u : V) : IsFullBinaryTree (hT.isTree_sectorGraph o u) (hT.sectorRoot o u) := by
  rw [isFullBinaryTree_iff] at hfull ⊢
  intro x
  rw [encard_children_sectorGraph]
  exact hfull x.1

/-- The closed ball of radius `hT.height o` around the root `o` covers the entire tree. -/
theorem closedBallFinset_root_height_eq_univ [Fintype V] (hT : T.IsTree) (o : V) :
    T.closedBallFinset o (hT.height o) = Finset.univ := by
  ext v
  simp only [hT.connected.mem_closedBallFinset_iff, Finset.mem_univ, iff_true]
  simpa [vertexLength_def] using hT.vertexLength_le_height o v

/-- Every finite rooted tree `(T, hT, o)` can be burned in at most `hT.height o + 1` steps by
starting fire at the root `o`. -/
theorem burningNumber_le_height_add_one [Fintype V] (hT : T.IsTree) (o : V) :
    T.burningNumber ≤ hT.height o + 1 := by
  refine T.burningNumber_le_of_isBurningSeq (x := fun _ : Fin (hT.height o + 1) ↦ o) ?_
  rw [hT.connected.isBurningSeq_succ_iff]
  intro v
  refine ⟨⟨0, Nat.zero_lt_succ _⟩, ?_⟩
  simpa [vertexLength_def] using hT.vertexLength_le_height o v

/-- Every finite FBTNP has height at least `2`. -/
theorem two_le_height_of_isFBTNP [Finite V] (hT : T.IsTree) {o : V} (hfbtnp : IsFBTNP hT o) :
    2 ≤ hT.height o := by
  by_contra hlt
  apply hfbtnp.not_isPerfectBinaryTree
  rw [isPerfectBinaryTree_iff]
  refine ⟨hfbtnp.isFullBinaryTree, fun v hv ↦ ?_⟩
  have hle : T.dist o v ≤ hT.height o := by
    simpa [vertexLength_def] using hT.vertexLength_le_height o v
  by_cases hh0 : hT.height o = 0
  · omega
  · have hh1 : hT.height o = 1 := by omega
    by_cases hvo : v = o
    · subst hvo
      obtain ⟨w, hw⟩ := hT.exists_vertexLength_eq_height v
      have hne : w ≠ v := by
        rintro rfl
        rw [vertexLength_self] at hw
        omega
      obtain ⟨c, ⟨hcv, _⟩, _⟩ :=
        hT.mem_sector_ne_iff_existsUnique_child.mp ⟨by rw [hT.sector_root]; trivial, hne⟩
      exact absurd hcv ((hT.isLeaf_iff.mp hv) c)
    · have hpos : 0 < T.dist o v := by
        simpa [vertexLength_def] using hT.vertexLength_pos_of_ne hvo
      omega

/-- The root of a finite FBTNP has two distinct children `c₁ ≠ c₂`. -/
theorem exists_children_pair_of_isFBTNP [Finite V] (hT : T.IsTree) {o : V}
    (hfbtnp : IsFBTNP hT o) :
    ∃ c₁ c₂ : V, c₁ ≠ c₂ ∧ hT.children o o = {c₁, c₂} := by
  have h2 : 2 ≤ hT.height o := two_le_height_of_isFBTNP hT hfbtnp
  obtain ⟨v, hv⟩ := hT.exists_vertexLength_eq_height o
  have hne : v ≠ o := by
    rintro rfl
    rw [vertexLength_self] at hv
    omega
  obtain ⟨c, ⟨hc, _⟩, _⟩ :=
    hT.mem_sector_ne_iff_existsUnique_child.mp ⟨by rw [hT.sector_root]; trivial, hne⟩
  have hint : hT.IsInternal o o := hT.isInternal_iff.mpr ⟨c, hc⟩
  have hcard : (hT.children o o).ncard = 2 :=
    hfbtnp.isFullBinaryTree.ncard_children_of_isInternal hint
  exact Set.ncard_eq_two.mp hcard

private lemma sector_union_of_children_pair (hT : T.IsTree) {o c₁ c₂ : V}
    (hch : hT.children o o = {c₁, c₂}) :
    hT.sector o c₁ ∪ hT.sector o c₂ = {o}ᶜ := by
  have hc₁ : hT.IsChild o o c₁ := by rw [← hT.mem_children_iff, hch]; simp
  have hc₂ : hT.IsChild o o c₂ := by rw [← hT.mem_children_iff, hch]; simp
  ext v
  simp only [Set.mem_union, Set.mem_compl_iff, Set.mem_singleton_iff]
  constructor
  · rintro (h | h) rfl
    · exact hT.notMem_sector_of_isChild hc₁ h
    · exact hT.notMem_sector_of_isChild hc₂ h
  · intro hne
    obtain ⟨c, ⟨hoc, hvc⟩, _⟩ :=
      hT.mem_sector_ne_iff_existsUnique_child.mp ⟨by rw [hT.sector_root]; trivial, hne⟩
    have hc_mem : c ∈ hT.children o o := hoc
    rw [hch] at hc_mem
    rcases hc_mem with rfl | rfl
    · exact Or.inl hvc
    · exact Or.inr hvc

/-- In a finite FBTNP `(T, hT, o)` with root children `c₁` and `c₂`, it is impossible for both
child sectors to be perfect binary trees of height `hT.height o - 1`. -/
theorem not_isPerfectBinaryTree_both_children_of_isFBTNP [Finite V] (hT : T.IsTree) {o c₁ c₂ : V}
    (hfbtnp : IsFBTNP hT o) (hch : hT.children o o = {c₁, c₂}) :
    ¬((IsPerfectBinaryTree (hT.isTree_sectorGraph o c₁) (hT.sectorRoot o c₁) ∧
        (hT.isTree_sectorGraph o c₁).height (hT.sectorRoot o c₁) = hT.height o - 1) ∧
      (IsPerfectBinaryTree (hT.isTree_sectorGraph o c₂) (hT.sectorRoot o c₂) ∧
        (hT.isTree_sectorGraph o c₂).height (hT.sectorRoot o c₂) = hT.height o - 1)) := by
  rintro ⟨⟨hp₁, hh₁⟩, ⟨hp₂, hh₂⟩⟩
  rw [isPerfectBinaryTree_iff] at hp₁ hp₂
  have h2 : 2 ≤ hT.height o := two_le_height_of_isFBTNP hT hfbtnp
  have hc₁ : hT.IsChild o o c₁ := by rw [← hT.mem_children_iff, hch]; simp
  have hc₂ : hT.IsChild o o c₂ := by rw [← hT.mem_children_iff, hch]; simp
  apply hfbtnp.not_isPerfectBinaryTree
  rw [isPerfectBinaryTree_iff]
  refine ⟨hfbtnp.isFullBinaryTree, fun v hv ↦ ?_⟩
  have hvo : v ≠ o := by
    rintro rfl
    exact (hT.isLeaf_iff.mp hv) c₁ hc₁
  have hmem : v ∈ hT.sector o c₁ ∪ hT.sector o c₂ := by
    rw [sector_union_of_children_pair hT hch]
    exact hvo
  rcases hmem with hv₁ | hv₂
  · have hleaf₁ : (hT.isTree_sectorGraph o c₁).IsLeaf (hT.sectorRoot o c₁) ⟨v, hv₁⟩ :=
      hT.isLeaf_sectorGraph_iff.mpr hv
    have hd₁ : T.dist c₁ v = hT.height o - 1 := by
      have := hp₁.2 ⟨v, hv₁⟩ hleaf₁
      rwa [hT.dist_sectorGraph, hT.coe_sectorRoot, hh₁] at this
    have hadd := hT.isAncestor_iff_dist_add_dist_eq.mp hv₁
    have hdc₁ : T.dist o c₁ = 1 := by simpa using (hT.isChild_iff_adj_and_dist_eq.mp hc₁).2
    omega
  · have hleaf₂ : (hT.isTree_sectorGraph o c₂).IsLeaf (hT.sectorRoot o c₂) ⟨v, hv₂⟩ :=
      hT.isLeaf_sectorGraph_iff.mpr hv
    have hd₂ : T.dist c₂ v = hT.height o - 1 := by
      have := hp₂.2 ⟨v, hv₂⟩ hleaf₂
      rwa [hT.dist_sectorGraph, hT.coe_sectorRoot, hh₂] at this
    have hadd := hT.isAncestor_iff_dist_add_dist_eq.mp hv₂
    have hdc₂ : T.dist o c₂ = 1 := by simpa using (hT.isChild_iff_adj_and_dist_eq.mp hc₂).2
    omega

/-! ### 2. Height Upper Bound for FBTNP -/

private lemma burningNumber_le_height_of_child_sector_burnable [Fintype V] (hT : T.IsTree)
    {o c₁ c₂ : V} [Fintype (hT.sector o c₂)] (h2 : 2 ≤ hT.height o)
    (hch : hT.children o o = {c₁, c₂})
    (hburn₂ : (hT.sectorGraph o c₂).burningNumber ≤ hT.height o - 1) :
    T.burningNumber ≤ hT.height o := by
  have hc₁ : hT.IsChild o o c₁ := by rw [← hT.mem_children_iff, hch]; simp
  have : Nonempty (hT.sector o c₂) := ⟨hT.sectorRoot o c₂⟩
  obtain ⟨y, hy⟩ := burningNumber_le_iff.mp hburn₂
  have hh₁_lt : (hT.isTree_sectorGraph o c₁).height (hT.sectorRoot o c₁) < hT.height o :=
    hT.height_sectorGraph_lt hc₁.ne_root
  let x : Fin (hT.height o) → V := fun i ↦
    if hi : i.val = 0 then c₁ else (y ⟨i.val - 1, by omega⟩).1
  refine T.burningNumber_le_of_isBurningSeq (x := x) ?_
  rw [hT.connected.isBurningSeq_iff]
  intro v
  by_cases hvo : v = o
  · subst hvo
    refine ⟨⟨0, by omega⟩, ?_⟩
    have hd : T.dist c₁ v = 1 := dist_eq_one_iff_adj.mpr hc₁.adj.symm
    simp only [x, ↓reduceDIte, Nat.sub_zero, hd]
    omega
  · have hmem : v ∈ hT.sector o c₁ ∪ hT.sector o c₂ := by
      rw [sector_union_of_children_pair hT hch]
      exact hvo
    rcases hmem with hv₁ | hv₂
    · refine ⟨⟨0, by omega⟩, ?_⟩
      simp only [x, ↓reduceDIte, Nat.sub_zero]
      have hdv : T.dist c₁ v ≤ (hT.isTree_sectorGraph o c₁).height (hT.sectorRoot o c₁) := by
        simpa [vertexLength_def, hT.dist_sectorGraph, hT.coe_sectorRoot] using
          (hT.isTree_sectorGraph o c₁).vertexLength_le_height (hT.sectorRoot o c₁) ⟨v, hv₁⟩
      omega
    · rw [(hT.isTree_sectorGraph o c₂).connected.isBurningSeq_iff] at hy
      obtain ⟨j, hj⟩ := hy ⟨v, hv₂⟩
      refine ⟨⟨j.val + 1, by omega⟩, ?_⟩
      have hne0 : ¬(j.val + 1 = 0) := Nat.succ_ne_zero _
      simp only [x, hne0, ↓reduceDIte, Nat.add_sub_cancel]
      rw [← hT.dist_sectorGraph o c₂ (y j) ⟨v, hv₂⟩]
      omega

private lemma burningNumber_le_height_of_isFBTNP_aux.{u} :
    ∀ h : ℕ, ∀ {V : Type u} [Fintype V] {T : SimpleGraph V} (hT : T.IsTree) {o : V},
      hT.height o = h → IsFBTNP hT o → T.burningNumber ≤ h := by
  intro h
  induction h using Nat.strong_induction_on with
  | ind h ih =>
    intro V _ T hT o hheight hfbtnp
    classical
    have h2 : 2 ≤ hT.height o := two_le_height_of_isFBTNP hT hfbtnp
    obtain ⟨c₁, c₂, _, hch⟩ := exists_children_pair_of_isFBTNP hT hfbtnp
    have hnot := not_isPerfectBinaryTree_both_children_of_isFBTNP hT hfbtnp hch
    have hstep : ∀ a b : V, hT.children o o = {a, b} →
        ¬(IsPerfectBinaryTree (hT.isTree_sectorGraph o b) (hT.sectorRoot o b) ∧
          (hT.isTree_sectorGraph o b).height (hT.sectorRoot o b) = hT.height o - 1) →
        T.burningNumber ≤ h := by
      intro a b hab hnb
      have hb : hT.IsChild o o b := by rw [← hT.mem_children_iff, hab]; simp
      have hlt : (hT.isTree_sectorGraph o b).height (hT.sectorRoot o b) < hT.height o :=
        hT.height_sectorGraph_lt hb.ne_root
      have hburn_b : (hT.sectorGraph o b).burningNumber ≤ hT.height o - 1 := by
        by_cases heq : (hT.isTree_sectorGraph o b).height (hT.sectorRoot o b) = hT.height o - 1
        · have hnotp : ¬IsPerfectBinaryTree (hT.isTree_sectorGraph o b) (hT.sectorRoot o b) :=
            fun hp ↦ hnb ⟨hp, heq⟩
          have hfbtnp_b : IsFBTNP (hT.isTree_sectorGraph o b) (hT.sectorRoot o b) :=
            (isFBTNP_iff _).mpr ⟨isFullBinaryTree_sectorGraph hT hfbtnp.isFullBinaryTree b, hnotp⟩
          have := ih ((hT.isTree_sectorGraph o b).height (hT.sectorRoot o b))
            (by omega) (hT.isTree_sectorGraph o b) rfl hfbtnp_b
          omega
        · have hle := burningNumber_le_height_add_one (hT.isTree_sectorGraph o b)
            (hT.sectorRoot o b)
          omega
      rw [← hheight]
      exact burningNumber_le_height_of_child_sector_burnable hT h2 hab hburn_b
    by_cases h1 : IsPerfectBinaryTree (hT.isTree_sectorGraph o c₁) (hT.sectorRoot o c₁) ∧
        (hT.isTree_sectorGraph o c₁).height (hT.sectorRoot o c₁) = hT.height o - 1
    · exact hstep c₁ c₂ hch fun h2' ↦ hnot ⟨h1, h2'⟩
    · exact hstep c₂ c₁ (by rw [hch, Set.pair_comm]) h1

/-- Every finite full binary tree that is not perfect has burning number at most its height. -/
theorem burningNumber_le_height_of_isFBTNP [Fintype V] (hT : T.IsTree) {o : V}
    (hfbtnp : IsFBTNP hT o) : T.burningNumber ≤ hT.height o :=
  burningNumber_le_height_of_isFBTNP_aux (hT.height o) hT rfl hfbtnp

/-! ### 3. Maximal Ball-Capacity Bound in Binary and Subcubic Trees -/

/-- Every vertex in a binary tree has degree at most `3`. -/
theorem ncard_neighborSet_le_three_of_isBinaryTree [Finite V] (hT : T.IsTree) {o : V}
    (hbin : IsBinaryTree hT o) (v : V) : (T.neighborSet v).ncard ≤ 3 := by
  rw [isBinaryTree_iff_ncard] at hbin
  by_cases hvo : v = o
  · subst hvo
    rw [hT.neighborSet_root_eq_children]
    exact (hbin v).trans (by omega)
  · rw [hT.neighborSet_eq_insert_children hvo,
      Set.ncard_insert_of_notMem (hT.treeParent_notMem_children hvo) (Set.toFinite _)]
    have := hbin v
    omega

private lemma levelFinset_succ_eq_biUnion [Fintype V] [DecidableEq V] [T.LocallyFinite]
    (hT : T.IsTree) (o : V) (d : ℕ) :
    levelFinset T o (d + 1) = (levelFinset T o d).biUnion fun w ↦ hT.childrenFinset o w := by
  ext v
  simp only [mem_levelFinset_iff, Finset.mem_biUnion, hT.mem_childrenFinset_iff]
  constructor
  · intro hdv
    have hvo : v ≠ o := by
      rintro rfl
      simp at hdv
    refine ⟨hT.treeParent o v, ?_, hT.isChild_treeParent hvo⟩
    have hp := hT.vertexLength_treeParent_add_one hvo
    rw [vertexLength_def, vertexLength_def] at hp
    omega
  · rintro ⟨w, hdw, hcw⟩
    have := (hT.isChild_iff_adj_and_dist_eq.mp hcw).2
    omega

private lemma card_levelFinset_succ_le_three_mul_two_pow [Fintype V] (hT : T.IsTree)
    (hdeg : ∀ v : V, (T.neighborSet v).ncard ≤ 3) (o : V) (d : ℕ) :
    (levelFinset T o (d + 1)).card ≤ 3 * 2 ^ d := by
  classical
  induction d with
  | zero =>
    rw [levelFinset_succ_eq_biUnion hT]
    have h0 : levelFinset T o 0 = {o} := by
      rw [← sectorLevelFinset_root hT, sectorLevelFinset_zero]
    rw [h0, Finset.singleton_biUnion]
    have hc : (hT.childrenFinset o o).card = (T.neighborSet o).ncard := by
      rw [← Set.ncard_coe_finset, hT.coe_childrenFinset, hT.neighborSet_root_eq_children]
    simpa [hc] using hdeg o
  | succ d ih =>
    rw [levelFinset_succ_eq_biUnion hT]
    calc
      ((levelFinset T o (d + 1)).biUnion fun w ↦ hT.childrenFinset o w).card
        ≤ ∑ w ∈ levelFinset T o (d + 1), (hT.childrenFinset o w).card := Finset.card_biUnion_le
      _ ≤ ∑ _w ∈ levelFinset T o (d + 1), 2 := by
        refine Finset.sum_le_sum fun w hw ↦ ?_
        rw [mem_levelFinset_iff] at hw
        have hwo : w ≠ o := by
          rintro rfl
          simp at hw
        have hns := hdeg w
        rw [hT.neighborSet_eq_insert_children hwo,
          Set.ncard_insert_of_notMem (hT.treeParent_notMem_children hwo) (Set.toFinite _),
          ← hT.coe_childrenFinset o w, Set.ncard_coe_finset] at hns
        omega
      _ = (levelFinset T o (d + 1)).card * 2 := by simp
      _ ≤ (3 * 2 ^ d) * 2 := Nat.mul_le_mul_right 2 ih
      _ = 3 * 2 ^ (d + 1) := by ring

/-- In any finite tree of maximum degree at most `3`, a closed ball of radius `r` contains at most
`3 * 2 ^ r - 2` vertices. -/
theorem card_closedBallFinset_le_three_mul_two_pow_sub_two [Fintype V] (hT : T.IsTree)
    (hdeg : ∀ v : V, (T.neighborSet v).ncard ≤ 3) (v : V) (r : ℕ) :
    (T.closedBallFinset v r).card ≤ 3 * 2 ^ r - 2 := by
  classical
  have hcov : T.closedBallFinset v r = (Finset.range (r + 1)).biUnion (levelFinset T v) := by
    ext w
    simp only [hT.connected.mem_closedBallFinset_iff, Finset.mem_biUnion, Finset.mem_range,
      mem_levelFinset_iff]
    constructor
    · intro h
      exact ⟨T.dist v w, by omega, rfl⟩
    · rintro ⟨d, hd, rfl⟩
      omega
  rw [hcov]
  clear hcov
  refine Finset.card_biUnion_le.trans ?_
  induction r with
  | zero =>
    have h0 : levelFinset T v 0 = {v} := by
      rw [← sectorLevelFinset_root hT, sectorLevelFinset_zero]
    simp [h0]
  | succ r ih =>
    rw [Finset.sum_range_succ]
    have hstep := card_levelFinset_succ_le_three_mul_two_pow hT hdeg v r
    have hpow_pos : 1 ≤ 2 ^ r := Nat.one_le_two_pow
    have hpow_succ : 2 ^ (r + 1) = 2 * 2 ^ r := by ring
    omega

private lemma succ_le_two_pow (m : ℕ) : m + 1 ≤ 2 ^ m := by
  induction m with
  | zero => simp
  | succ n ih =>
    have : 2 ^ (n + 1) = 2 * 2 ^ n := by ring
    omega

private lemma sum_three_mul_two_pow_sub_two (k : ℕ) :
    ∑ i : Fin k, (3 * 2 ^ (k - 1 - i.val) - 2) = 3 * (2 ^ k - 1) - 2 * k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Fin.sum_univ_succ]
    have hterm0 : 3 * 2 ^ (k + 1 - 1 - (0 : Fin (k + 1)).val) - 2 = 3 * 2 ^ k - 2 := by simp
    have htail :
        ∑ i : Fin k, (3 * 2 ^ (k + 1 - 1 - i.succ.val) - 2) =
          ∑ i : Fin k, (3 * 2 ^ (k - 1 - i.val) - 2) := by
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      have : k + 1 - 1 - i.succ.val = k - 1 - i.val := by simp only [Fin.val_succ]; omega
      rw [this]
    rw [hterm0, htail, ih]
    have hpow_ge : k + 1 ≤ 2 ^ k := succ_le_two_pow k
    have hpow_succ : 2 ^ (k + 1) = 2 * 2 ^ k := by ring
    omega

/-- Any finite tree of maximum degree at most `3` with burning number at most `k` has at most
`3 * (2 ^ k - 1) - 2 * k` vertices. -/
theorem card_le_three_mul_two_pow_sub_one_sub_two_mul_of_burningNumber_le [Fintype V]
    (hT : T.IsTree) (hdeg : ∀ v : V, (T.neighborSet v).ncard ≤ 3) {k : ℕ}
    (hburn : T.burningNumber ≤ k) :
    Fintype.card V ≤ 3 * (2 ^ k - 1) - 2 * k := by
  have : Nonempty V := hT.connected.nonempty
  obtain ⟨x, hx⟩ := burningNumber_le_iff.mp hburn
  calc
    Fintype.card V = (Finset.univ : Finset V).card := (Finset.card_univ).symm
    _ = (T.burnedFinset k x).card := by rw [← hx]
    _ ≤ ∑ i : Fin k, (T.closedBallFinset (x i) (k - 1 - i.val)).card :=
      T.card_burnedFinset_le_sum k x
    _ ≤ ∑ i : Fin k, (3 * 2 ^ (k - 1 - i.val) - 2) :=
      Finset.sum_le_sum fun i _ ↦
        card_closedBallFinset_le_three_mul_two_pow_sub_two hT hdeg (x i) (k - 1 - i.val)
    _ = 3 * (2 ^ k - 1) - 2 * k := sum_three_mul_two_pow_sub_two k

/-- Any finite binary tree with burning number at most `k` has at most `3 * (2 ^ k - 1) - 2 * k`
vertices. -/
theorem card_le_three_mul_two_pow_sub_one_sub_two_mul_of_isBinaryTree [Fintype V]
    (hT : T.IsTree) {o : V} (hbin : IsBinaryTree hT o) {k : ℕ}
    (hburn : T.burningNumber ≤ k) :
    Fintype.card V ≤ 3 * (2 ^ k - 1) - 2 * k :=
  card_le_three_mul_two_pow_sub_one_sub_two_mul_of_burningNumber_le hT
    (ncard_neighborSet_le_three_of_isBinaryTree hT hbin) hburn

/-! ### 4. Single-Edge Tree Join and Constructive Existence of Maximal FBTNP -/

private def treeJoin {V₁ V₂ : Type*} (G₁ : SimpleGraph V₁) (G₂ : SimpleGraph V₂)
    (a : V₁) (b : V₂) : SimpleGraph (V₁ ⊕ V₂) where
  Adj u v :=
    match u, v with
    | .inl x, .inl y => G₁.Adj x y
    | .inr x, .inr y => G₂.Adj x y
    | .inl x, .inr y => x = a ∧ y = b
    | .inr y, .inl x => x = a ∧ y = b
  symm := ⟨fun u v h ↦ by
    cases u <;> cases v
    · exact G₁.symm.symm _ _ h
    · exact h
    · exact h
    · exact G₂.symm.symm _ _ h⟩
  loopless := ⟨fun u h ↦ by
    cases u with
    | inl x => exact G₁.loopless.irrefl x h
    | inr y => exact G₂.loopless.irrefl y h⟩

private def treeJoinInlHom {V₁ V₂ : Type*} (G₁ : SimpleGraph V₁) (G₂ : SimpleGraph V₂)
    (a : V₁) (b : V₂) : G₁ →g treeJoin G₁ G₂ a b where
  toFun := Sum.inl
  map_rel' h := h

private def treeJoinInrHom {V₁ V₂ : Type*} (G₁ : SimpleGraph V₁) (G₂ : SimpleGraph V₂)
    (a : V₁) (b : V₂) : G₂ →g treeJoin G₁ G₂ a b where
  toFun := Sum.inr
  map_rel' h := h

private lemma isTree_bot_unit : (⊥ : SimpleGraph Unit).IsTree := by
  refine ⟨⟨fun x y ↦ by cases x; cases y; exact Reachable.refl ()⟩, fun x c hc ↦ ?_⟩
  have hlen := hc.three_le_length
  cases c with
  | nil => simp at hlen
  | cons h _ => exact h

private lemma treeJoin_adj_edge_eq_bridge_iff {V₁ V₂ : Type*} {G₁ : SimpleGraph V₁}
    {G₂ : SimpleGraph V₂} {a : V₁} {b : V₂} {x y : V₁ ⊕ V₂}
    (hxy : (treeJoin G₁ G₂ a b).Adj x y) :
    (s(x, y) = s(Sum.inl a, Sum.inr b)) ↔ x.isLeft ≠ y.isLeft := by
  cases x with
  | inl x =>
    cases y with
    | inl y =>
      simp only [Sum.isLeft_inl, ne_eq, not_true_eq_false, iff_false]
      intro h
      rcases Sym2.eq_iff.mp h with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> simp at h1 h2
    | inr y =>
      rcases hxy with ⟨rfl, rfl⟩
      simp
  | inr x =>
    cases y with
    | inl y =>
      rcases hxy with ⟨rfl, rfl⟩
      simp [Sym2.eq_swap]
    | inr y =>
      simp only [Sum.isLeft_inr, ne_eq, not_true_eq_false, iff_false]
      intro h
      rcases Sym2.eq_iff.mp h with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> simp at h1 h2

private lemma treeJoin_bridge_count_mod_two {V₁ V₂ : Type*} {G₁ : SimpleGraph V₁}
    {G₂ : SimpleGraph V₂} {a : V₁} {b : V₂} [DecidableEq V₁] [DecidableEq V₂]
    {u v : V₁ ⊕ V₂} (p : (treeJoin G₁ G₂ a b).Walk u v) :
    p.edges.count s(Sum.inl a, Sum.inr b) % 2 = if u.isLeft = v.isLeft then 0 else 1 := by
  induction p with
  | nil => simp
  | @cons x y z hxy q ih =>
    rw [Walk.edges_cons, List.count_cons]
    have hbr := treeJoin_adj_edge_eq_bridge_iff hxy
    have hbeq : ((s(x, y) == s(Sum.inl a, Sum.inr b)) = true) ↔ x.isLeft ≠ y.isLeft := by
      rw [beq_iff_eq]; exact hbr
    cases hx : x.isLeft <;> cases hy : y.isLeft <;> cases hz : z.isLeft <;>
      simp [hx, hy, hz, hbeq] at ih ⊢ <;> omega

private lemma treeJoin_walk_lift_inl_aux {V₁ V₂ : Type*} {G₁ : SimpleGraph V₁} {G₂ : SimpleGraph V₂}
    {a : V₁} {b : V₂} {u z : V₁ ⊕ V₂} (p : (treeJoin G₁ G₂ a b).Walk u z)
    (hnb : s(Sum.inl a, Sum.inr b) ∉ p.edges) :
    ∀ (x : V₁) (hu : u = Sum.inl x), ∃ (y : V₁) (hy : z = Sum.inl y) (q : G₁.Walk x y),
      p = (q.map (treeJoinInlHom G₁ G₂ a b)).copy hu.symm hy.symm := by
  induction p with
  | nil =>
    rintro x rfl
    exact ⟨x, rfl, .nil, rfl⟩
  | @cons u v w huv r ih =>
    rintro x rfl
    cases v with
    | inr y₀ =>
      have hmem : s(Sum.inl a, Sum.inr b) ∈ (Walk.cons huv r).edges := by
        rw [Walk.edges_cons, List.mem_cons]
        left
        rcases huv with ⟨rfl, rfl⟩
        rfl
      exact absurd hmem hnb
    | inl x₁ =>
      have hnb' : s(Sum.inl a, Sum.inr b) ∉ r.edges := fun h ↦
        hnb (by simp [Walk.edges_cons, h])
      obtain ⟨y, hy, q, hq⟩ := ih hnb' x₁ rfl
      have huv' : G₁.Adj x x₁ := huv
      refine ⟨y, hy, Walk.cons huv' q, ?_⟩
      subst hy
      change Walk.cons huv r = Walk.cons huv (q.map (treeJoinInlHom G₁ G₂ a b))
      exact congrArg (Walk.cons huv) hq

private lemma treeJoin_walk_lift_inr_aux {V₁ V₂ : Type*} {G₁ : SimpleGraph V₁} {G₂ : SimpleGraph V₂}
    {a : V₁} {b : V₂} {u z : V₁ ⊕ V₂} (p : (treeJoin G₁ G₂ a b).Walk u z)
    (hnb : s(Sum.inl a, Sum.inr b) ∉ p.edges) :
    ∀ (x : V₂) (hu : u = Sum.inr x), ∃ (y : V₂) (hy : z = Sum.inr y) (q : G₂.Walk x y),
      p = (q.map (treeJoinInrHom G₁ G₂ a b)).copy hu.symm hy.symm := by
  induction p with
  | nil =>
    rintro x rfl
    exact ⟨x, rfl, .nil, rfl⟩
  | @cons u v w huv r ih =>
    rintro x rfl
    cases v with
    | inl y₀ =>
      have hmem : s(Sum.inl a, Sum.inr b) ∈ (Walk.cons huv r).edges := by
        rw [Walk.edges_cons, List.mem_cons]
        left
        rcases huv with ⟨rfl, rfl⟩
        exact Sym2.eq_swap
      exact absurd hmem hnb
    | inr x₁ =>
      have hnb' : s(Sum.inl a, Sum.inr b) ∉ r.edges := fun h ↦
        hnb (by simp [Walk.edges_cons, h])
      obtain ⟨y, hy, q, hq⟩ := ih hnb' x₁ rfl
      have huv' : G₂.Adj x x₁ := huv
      refine ⟨y, hy, Walk.cons huv' q, ?_⟩
      subst hy
      change Walk.cons huv r = Walk.cons huv (q.map (treeJoinInrHom G₁ G₂ a b))
      exact congrArg (Walk.cons huv) hq

private lemma isTree_treeJoin {V₁ V₂ : Type*} {G₁ : SimpleGraph V₁} {G₂ : SimpleGraph V₂}
    (h₁ : G₁.IsTree) (h₂ : G₂.IsTree) (a : V₁) (b : V₂) :
    (treeJoin G₁ G₂ a b).IsTree := by
  classical
  have : Nonempty (V₁ ⊕ V₂) := ⟨Sum.inl a⟩
  refine ⟨⟨fun u v ↦ ?_⟩, fun v c hc ↦ ?_⟩
  · have hbr : (treeJoin G₁ G₂ a b).Reachable (Sum.inl a) (Sum.inr b) :=
      Adj.reachable ⟨rfl, rfl⟩
    cases u with
    | inl x =>
      cases v with
      | inl y => exact (h₁.connected x y).map (treeJoinInlHom G₁ G₂ a b)
      | inr y =>
        exact ((h₁.connected x a).map (treeJoinInlHom G₁ G₂ a b)).trans
          (hbr.trans ((h₂.connected b y).map (treeJoinInrHom G₁ G₂ a b)))
    | inr x =>
      cases v with
      | inl y =>
        exact ((h₂.connected x b).map (treeJoinInrHom G₁ G₂ a b)).trans
          (hbr.symm.trans ((h₁.connected a y).map (treeJoinInlHom G₁ G₂ a b)))
      | inr y => exact (h₂.connected x y).map (treeJoinInrHom G₁ G₂ a b)
  · have hmod := treeJoin_bridge_count_mod_two c
    simp only [↓reduceIte] at hmod
    have hle1 : c.edges.count s(Sum.inl a, Sum.inr b) ≤ 1 :=
      (List.nodup_iff_count_le_one.mp hc.isTrail.edges_nodup) _
    have hnb : s(Sum.inl a, Sum.inr b) ∉ c.edges := List.count_eq_zero.mp (by omega)
    cases v with
    | inl x =>
      obtain ⟨y, hy, q, hq⟩ := treeJoin_walk_lift_inl_aux c hnb x rfl
      cases hy
      change c = q.map (treeJoinInlHom G₁ G₂ a b) at hq
      subst hq
      exact h₁.isAcyclic q hc.of_map
    | inr x =>
      obtain ⟨y, hy, q, hq⟩ := treeJoin_walk_lift_inr_aux c hnb x rfl
      cases hy
      change c = q.map (treeJoinInrHom G₁ G₂ a b) at hq
      subst hq
      exact h₂.isAcyclic q hc.of_map

private lemma dist_treeJoin_inl_inl {V₁ V₂ : Type*} {G₁ : SimpleGraph V₁} {G₂ : SimpleGraph V₂}
    (h₁ : G₁.IsTree) (h₂ : G₂.IsTree) (a : V₁) (b : V₂) (x y : V₁) :
    (treeJoin G₁ G₂ a b).dist (Sum.inl x) (Sum.inl y) = G₁.dist x y := by
  have hT := isTree_treeJoin h₁ h₂ a b
  let p := (h₁.uniquePath x y).map (treeJoinInlHom G₁ G₂ a b)
  have hp : p.IsPath := by
    rw [Walk.isPath_def, Walk.support_map]
    exact (h₁.uniquePath_isPath x y).support_nodup.map Sum.inl_injective
  have hlen : p.length = G₁.dist x y := by
    rw [Walk.length_map, h₁.uniquePath_length_eq_dist]
  have heq : p = hT.uniquePath (Sum.inl x) (Sum.inl y) := hT.uniquePath_eq_of_isPath hp
  rw [← hT.uniquePath_length_eq_dist, ← heq]
  exact hlen

private lemma dist_treeJoin_inr_inr {V₁ V₂ : Type*} {G₁ : SimpleGraph V₁} {G₂ : SimpleGraph V₂}
    (h₁ : G₁.IsTree) (h₂ : G₂.IsTree) (a : V₁) (b : V₂) (x y : V₂) :
    (treeJoin G₁ G₂ a b).dist (Sum.inr x) (Sum.inr y) = G₂.dist x y := by
  have hT := isTree_treeJoin h₁ h₂ a b
  let p := (h₂.uniquePath x y).map (treeJoinInrHom G₁ G₂ a b)
  have hp : p.IsPath := by
    rw [Walk.isPath_def, Walk.support_map]
    exact (h₂.uniquePath_isPath x y).support_nodup.map Sum.inr_injective
  have hlen : p.length = G₂.dist x y := by
    rw [Walk.length_map, h₂.uniquePath_length_eq_dist]
  have heq : p = hT.uniquePath (Sum.inr x) (Sum.inr y) := hT.uniquePath_eq_of_isPath hp
  rw [← hT.uniquePath_length_eq_dist, ← heq]
  exact hlen

private lemma dist_treeJoin_inl_inr {V₁ V₂ : Type*} {G₁ : SimpleGraph V₁} {G₂ : SimpleGraph V₂}
    (h₁ : G₁.IsTree) (h₂ : G₂.IsTree) (a : V₁) (b : V₂) (x : V₁) (y : V₂) :
    (treeJoin G₁ G₂ a b).dist (Sum.inl x) (Sum.inr y) = G₁.dist x a + 1 + G₂.dist b y := by
  have hT := isTree_treeJoin h₁ h₂ a b
  let p₁ := (h₁.uniquePath x a).map (treeJoinInlHom G₁ G₂ a b)
  let p₂ := (h₂.uniquePath b y).map (treeJoinInrHom G₁ G₂ a b)
  have hbr : (treeJoin G₁ G₂ a b).Adj ((treeJoinInlHom G₁ G₂ a b) a)
      ((treeJoinInrHom G₁ G₂ a b) b) := ⟨rfl, rfl⟩
  let p := p₁.append (Walk.cons hbr p₂)
  have hp : p.IsPath := by
    rw [Walk.isPath_def, Walk.support_append, Walk.support_cons, List.tail_cons]
    refine List.nodup_append.mpr ⟨?_, ?_, ?_⟩
    · rw [Walk.support_map]
      exact (h₁.uniquePath_isPath x a).support_nodup.map Sum.inl_injective
    · rw [Walk.support_map]
      exact (h₂.uniquePath_isPath b y).support_nodup.map Sum.inr_injective
    · intro u hu v hv
      rw [Walk.support_map, List.mem_map] at hu hv
      rcases hu with ⟨u', _, rfl⟩
      rcases hv with ⟨v', _, rfl⟩
      simp [treeJoinInlHom, treeJoinInrHom]
  have hlen : p.length = G₁.dist x a + 1 + G₂.dist b y := by
    rw [Walk.length_append, Walk.length_cons, Walk.length_map, Walk.length_map,
      h₁.uniquePath_length_eq_dist, h₂.uniquePath_length_eq_dist]
    omega
  have heq : p = hT.uniquePath (Sum.inl x) (Sum.inr y) := hT.uniquePath_eq_of_isPath hp
  rw [← hT.uniquePath_length_eq_dist, ← heq]
  exact hlen

private lemma ncard_neighborSet_treeJoin_inl_eq {V₁ V₂ : Type*} [Finite V₁]
    (G₁ : SimpleGraph V₁) (G₂ : SimpleGraph V₂) (a : V₁) (b : V₂) :
    ((treeJoin G₁ G₂ a b).neighborSet (Sum.inl a)).ncard = (G₁.neighborSet a).ncard + 1 := by
  have hset : (treeJoin G₁ G₂ a b).neighborSet (Sum.inl a) =
      insert (Sum.inr b) (Sum.inl '' G₁.neighborSet a) := by
    ext u
    cases u with
    | inl y => simp [SimpleGraph.mem_neighborSet, treeJoin]
    | inr y => simp [SimpleGraph.mem_neighborSet, treeJoin, eq_comm]
  rw [hset, Set.ncard_insert_of_notMem (by simp) (Set.toFinite _),
    Set.ncard_image_of_injective _ Sum.inl_injective]

private lemma ncard_neighborSet_treeJoin_inl_ne {V₁ V₂ : Type*}
    (G₁ : SimpleGraph V₁) (G₂ : SimpleGraph V₂) (a : V₁) (b : V₂) {x : V₁} (hxa : x ≠ a) :
    ((treeJoin G₁ G₂ a b).neighborSet (Sum.inl x)).ncard = (G₁.neighborSet x).ncard := by
  have hset : (treeJoin G₁ G₂ a b).neighborSet (Sum.inl x) = Sum.inl '' G₁.neighborSet x := by
    ext u
    cases u with
    | inl y => simp [SimpleGraph.mem_neighborSet, treeJoin]
    | inr y => simp [SimpleGraph.mem_neighborSet, treeJoin, hxa]
  rw [hset, Set.ncard_image_of_injective _ Sum.inl_injective]

private lemma ncard_neighborSet_treeJoin_inr_eq {V₁ V₂ : Type*} [Finite V₂]
    (G₁ : SimpleGraph V₁) (G₂ : SimpleGraph V₂) (a : V₁) (b : V₂) :
    ((treeJoin G₁ G₂ a b).neighborSet (Sum.inr b)).ncard = (G₂.neighborSet b).ncard + 1 := by
  have hset : (treeJoin G₁ G₂ a b).neighborSet (Sum.inr b) =
      insert (Sum.inl a) (Sum.inr '' G₂.neighborSet b) := by
    ext u
    cases u with
    | inl x => simp [SimpleGraph.mem_neighborSet, treeJoin, eq_comm]
    | inr x => simp [SimpleGraph.mem_neighborSet, treeJoin]
  rw [hset, Set.ncard_insert_of_notMem (by simp) (Set.toFinite _),
    Set.ncard_image_of_injective _ Sum.inr_injective]

private lemma ncard_neighborSet_treeJoin_inr_ne {V₁ V₂ : Type*}
    (G₁ : SimpleGraph V₁) (G₂ : SimpleGraph V₂) (a : V₁) (b : V₂) {y : V₂} (hyb : y ≠ b) :
    ((treeJoin G₁ G₂ a b).neighborSet (Sum.inr y)).ncard = (G₂.neighborSet y).ncard := by
  have hset : (treeJoin G₁ G₂ a b).neighborSet (Sum.inr y) = Sum.inr '' G₂.neighborSet y := by
    ext u
    cases u with
    | inl x => simp [SimpleGraph.mem_neighborSet, treeJoin, hyb]
    | inr x => simp [SimpleGraph.mem_neighborSet, treeJoin]
  rw [hset, Set.ncard_image_of_injective _ Sum.inr_injective]

private lemma isFullBinaryTree_of_ncard_neighborSet [Finite V] (hT : T.IsTree) {o : V}
    (ho : (T.neighborSet o).ncard = 0 ∨ (T.neighborSet o).ncard = 2)
    (hv : ∀ v : V, v ≠ o → (T.neighborSet v).ncard = 1 ∨ (T.neighborSet v).ncard = 3) :
    IsFullBinaryTree hT o := by
  rw [isFullBinaryTree_iff_ncard]
  intro v
  by_cases hvo : v = o
  · subst hvo
    rwa [← hT.neighborSet_root_eq_children]
  · have hns := hv v hvo
    rw [hT.neighborSet_eq_insert_children hvo,
      Set.ncard_insert_of_notMem (hT.treeParent_notMem_children hvo) (Set.toFinite _)] at hns
    rcases hns with h1 | h3
    · exact Or.inl (by omega)
    · exact Or.inr (by omega)

private lemma isLeaf_of_ncard_neighborSet_eq_one [Finite V] (hT : T.IsTree) {o v : V}
    (hvo : v ≠ o) (hdeg : (T.neighborSet v).ncard = 1) : hT.IsLeaf o v := by
  rw [hT.neighborSet_eq_insert_children hvo,
    Set.ncard_insert_of_notMem (hT.treeParent_notMem_children hvo) (Set.toFinite _)] at hdeg
  have h0 : (hT.children o v).ncard = 0 := by omega
  rw [hT.isLeaf_def]
  exact (Set.ncard_eq_zero (Set.toFinite _)).mp h0

private lemma exists_pbt_construction (h : ℕ) :
    ∃ (W : Type) (_ : Fintype W) (G : SimpleGraph W) (_ : G.IsTree) (r l : W),
      Fintype.card W = 2 ^ (h + 1) - 1 ∧
      (∀ x : W, G.dist r x ≤ h) ∧
      G.dist r l = h ∧
      (G.neighborSet r).ncard = (if h = 0 then 0 else 2) ∧
      (∀ x : W, x ≠ r → (G.neighborSet x).ncard = 1 ∨ (G.neighborSet x).ncard = 3) ∧
      (G.neighborSet l).ncard = (if h = 0 then 0 else 1) := by
  induction h with
  | zero =>
    refine ⟨Unit, inferInstance, ⊥, isTree_bot_unit, (), (), by simp,
      fun x ↦ by cases x; simp, by simp, by simp [SimpleGraph.neighborSet],
      fun x hx ↦ by cases x; exact absurd rfl hx, by simp [SimpleGraph.neighborSet]⟩
  | succ h ih =>
    obtain ⟨W, instW, G, hG, r, l, hcard, hdist, hdistl, hdegr, hdegx, hdegl⟩ := ih
    let _ : Fintype W := instW
    let G₁ := treeJoin (⊥ : SimpleGraph Unit) G () r
    have hG₁ : G₁.IsTree := isTree_treeJoin isTree_bot_unit hG () r
    let G₂ := treeJoin G₁ G (Sum.inl ()) r
    have hG₂ : G₂.IsTree := isTree_treeJoin hG₁ hG (Sum.inl ()) r
    refine ⟨(Unit ⊕ W) ⊕ W, inferInstance, G₂, hG₂, Sum.inl (Sum.inl ()), Sum.inr l,
      ?_, ?_, ?_, ?_, ?_, ?_⟩
    · simp only [Fintype.card_sum, Fintype.card_unit, hcard]
      have h1 : 1 ≤ 2 ^ (h + 1) := Nat.one_le_two_pow
      have h2 : 2 ^ (h + 2) = 2 * 2 ^ (h + 1) := by ring
      omega
    · intro x
      rcases x with (u | x) | x
      · cases u; simp
      · simp only [G₂, G₁, dist_treeJoin_inl_inl hG₁ hG, dist_treeJoin_inl_inr isTree_bot_unit hG,
          SimpleGraph.dist_self, zero_add]
        have := hdist x; omega
      · simp only [G₂, dist_treeJoin_inl_inr hG₁ hG, SimpleGraph.dist_self, zero_add]
        have := hdist x; omega
    · simp only [G₂, dist_treeJoin_inl_inr hG₁ hG, SimpleGraph.dist_self, zero_add, hdistl]
      omega
    · simp only [G₂, G₁, ncard_neighborSet_treeJoin_inl_eq, Nat.add_eq_zero_iff,
        one_ne_zero, and_false, ↓reduceIte]
      have hbot : ((⊥ : SimpleGraph Unit).neighborSet ()).ncard = 0 := by
        simp [SimpleGraph.neighborSet]
      omega
    · intro x hxr
      rcases x with (u | x) | x
      · cases u; exact absurd rfl hxr
      · rw [ncard_neighborSet_treeJoin_inl_ne G₁ G _ _ (by simp)]
        by_cases hx : x = r
        · subst hx
          rw [ncard_neighborSet_treeJoin_inr_eq (⊥ : SimpleGraph Unit) G, hdegr]
          split_ifs <;> omega
        · rw [ncard_neighborSet_treeJoin_inr_ne (⊥ : SimpleGraph Unit) G _ _ hx]
          exact hdegx x hx
      · by_cases hx : x = r
        · subst hx
          rw [ncard_neighborSet_treeJoin_inr_eq G₁ G, hdegr]
          split_ifs <;> omega
        · rw [ncard_neighborSet_treeJoin_inr_ne G₁ G _ _ hx]
          exact hdegx x hx
    · simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte]
      by_cases hl : l = r
      · subst hl
        rw [ncard_neighborSet_treeJoin_inr_eq G₁ G]
        by_cases hh : h = 0
        · simp [hh] at hdegr; simp [hdegr]
        · rw [SimpleGraph.dist_self] at hdistl; omega
      · rw [ncard_neighborSet_treeJoin_inr_ne G₁ G _ _ hl]
        by_cases hh : h = 0
        · subst hh
          have h1 : Fintype.card W = 1 := by simpa using hcard
          have : Subsingleton W := Fintype.card_le_one_iff_subsingleton.mp (by omega)
          exact absurd (Subsingleton.elim l r) hl
        · simpa [hh] using hdegl

private lemma exists_ball3_construction (r : ℕ) (hr : 1 ≤ r) :
    ∃ (W : Type) (_ : Fintype W) (G : SimpleGraph W) (_ : G.IsTree) (c b w : W),
      Fintype.card W = 3 * 2 ^ r - 2 ∧
      (∀ x : W, G.dist c x ≤ r) ∧
      (∀ x : W, (G.neighborSet x).ncard = 1 ∨ (G.neighborSet x).ncard = 3) ∧
      (G.neighborSet b).ncard = 1 ∧
      (G.neighborSet w).ncard = 1 ∧
      G.dist b w = 2 * r := by
  obtain ⟨W₁, instW₁, G₁, hG₁, r₁, l₁, hcard₁, hdist₁, hdistl₁, hdegr₁, hdegx₁, hdegl₁⟩ :=
    exists_pbt_construction r
  obtain ⟨W₂, instW₂, G₂, hG₂, r₂, l₂, hcard₂, hdist₂, hdistl₂, hdegr₂, hdegx₂, hdegl₂⟩ :=
    exists_pbt_construction (r - 1)
  let _ : Fintype W₁ := instW₁
  let _ : Fintype W₂ := instW₂
  let G := treeJoin G₁ G₂ r₁ r₂
  have hG : G.IsTree := isTree_treeJoin hG₁ hG₂ r₁ r₂
  refine ⟨W₁ ⊕ W₂, inferInstance, G, hG, Sum.inl r₁, Sum.inr l₂, Sum.inl l₁,
    ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp only [Fintype.card_sum, hcard₁, hcard₂]
    have hr1 : r - 1 + 1 = r := by omega
    rw [hr1]
    have hpow_pos : 1 ≤ 2 ^ r := Nat.one_le_two_pow
    have hpow_succ : 2 ^ (r + 1) = 2 * 2 ^ r := by ring
    omega
  · intro x
    rcases x with x | x
    · simp only [G, dist_treeJoin_inl_inl hG₁ hG₂]; exact hdist₁ x
    · simp only [G, dist_treeJoin_inl_inr hG₁ hG₂, SimpleGraph.dist_self, zero_add]
      have := hdist₂ x; omega
  · intro x
    rcases x with x | x
    · by_cases hx : x = r₁
      · subst hx
        rw [ncard_neighborSet_treeJoin_inl_eq G₁ G₂, hdegr₁]
        have : r ≠ 0 := by omega
        simp [this]
      · rw [ncard_neighborSet_treeJoin_inl_ne G₁ G₂ _ _ hx]
        exact hdegx₁ x hx
    · by_cases hx : x = r₂
      · subst hx
        rw [ncard_neighborSet_treeJoin_inr_eq G₁ G₂, hdegr₂]
        split_ifs <;> omega
      · rw [ncard_neighborSet_treeJoin_inr_ne G₁ G₂ _ _ hx]
        exact hdegx₂ x hx
  · by_cases hlr : l₂ = r₂
    · subst hlr
      rw [ncard_neighborSet_treeJoin_inr_eq G₁ G₂]
      by_cases hr1 : r - 1 = 0
      · simp [hr1] at hdegr₂; simp [hdegr₂]
      · rw [SimpleGraph.dist_self] at hdistl₂; omega
    · rw [ncard_neighborSet_treeJoin_inr_ne G₁ G₂ _ _ hlr]
      by_cases hr1 : r - 1 = 0
      · have h1 : Fintype.card W₂ = 1 := by simpa [hr1] using hcard₂
        have : Subsingleton W₂ := Fintype.card_le_one_iff_subsingleton.mp (by omega)
        exact absurd (Subsingleton.elim l₂ r₂) hlr
      · simpa [hr1] using hdegl₂
  · have hlne : l₁ ≠ r₁ := by
      intro h; subst h
      rw [SimpleGraph.dist_self] at hdistl₁; omega
    rw [ncard_neighborSet_treeJoin_inl_ne G₁ G₂ _ _ hlne]
    have : r ≠ 0 := by omega
    simpa [this] using hdegl₁
  · rw [SimpleGraph.dist_comm, dist_treeJoin_inl_inr hG₁ hG₂,
      SimpleGraph.dist_comm (G := G₁), hdistl₁, hdistl₂]
    omega

private lemma exists_maximal_isFBTNP_type (k : ℕ) (hk : 2 ≤ k) :
    ∃ (W : Type) (_ : Fintype W) (G : SimpleGraph W) (_ : G.IsTree) (o : W),
      Fintype.card W = 3 * (2 ^ k - 1) - 2 * k ∧
      (G.neighborSet o).ncard = 2 ∧
      (∀ v : W, v ≠ o → (G.neighborSet v).ncard = 1 ∨ (G.neighborSet v).ncard = 3) ∧
      (∃ l₁ l₂ : W, l₁ ≠ o ∧ l₂ ≠ o ∧ (G.neighborSet l₁).ncard = 1 ∧
        (G.neighborSet l₂).ncard = 1 ∧ G.dist o l₁ ≠ G.dist o l₂) ∧
      G.burningNumber ≤ k := by
  induction k with
  | zero => omega
  | succ k ih =>
    by_cases hk2 : k = 1
    · subst hk2
      obtain ⟨W₁, instW₁, G₁, hG₁, c₁, b₁, w₁, hcard₁, hdist₁, hdeg₁, hdegb₁, hdegw₁, hdbw₁⟩ :=
        exists_ball3_construction 1 le_rfl
      let _ : Fintype W₁ := instW₁
      let G := treeJoin G₁ (⊥ : SimpleGraph Unit) b₁ ()
      have hG : G.IsTree := isTree_treeJoin hG₁ isTree_bot_unit b₁ ()
      have hwb : w₁ ≠ b₁ := by
        rintro rfl; rw [SimpleGraph.dist_self] at hdbw₁; omega
      refine ⟨W₁ ⊕ Unit, inferInstance, G, hG, Sum.inl b₁, ?_, ?_, ?_, ?_, ?_⟩
      · simp [hcard₁]
      · rw [ncard_neighborSet_treeJoin_inl_eq G₁ (⊥ : SimpleGraph Unit), hdegb₁]
      · intro v hvo
        rcases v with x | u
        · have hx : x ≠ b₁ := fun h ↦ hvo (congrArg Sum.inl h)
          rw [ncard_neighborSet_treeJoin_inl_ne G₁ (⊥ : SimpleGraph Unit) _ _ hx]
          exact hdeg₁ x
        · cases u
          rw [ncard_neighborSet_treeJoin_inr_eq G₁ (⊥ : SimpleGraph Unit)]
          have hbot : ((⊥ : SimpleGraph Unit).neighborSet ()).ncard = 0 := by
            simp [SimpleGraph.neighborSet]
          omega
      · refine ⟨Sum.inl w₁, Sum.inr (), by simp [hwb], by simp, ?_, ?_, ?_⟩
        · rw [ncard_neighborSet_treeJoin_inl_ne G₁ (⊥ : SimpleGraph Unit) _ _ hwb]
          exact hdegw₁
        · rw [ncard_neighborSet_treeJoin_inr_eq G₁ (⊥ : SimpleGraph Unit)]
          have hbot : ((⊥ : SimpleGraph Unit).neighborSet ()).ncard = 0 := by
            simp [SimpleGraph.neighborSet]
          omega
        · simp only [G, dist_treeJoin_inl_inl hG₁ isTree_bot_unit,
            dist_treeJoin_inl_inr hG₁ isTree_bot_unit, hdbw₁, SimpleGraph.dist_self]
          omega
      · refine G.burningNumber_le_of_isBurningSeq (x := ![Sum.inl c₁, Sum.inr ()]) ?_
        rw [hG.connected.isBurningSeq_iff]
        intro v
        rcases v with x | u
        · refine ⟨⟨0, by omega⟩, ?_⟩
          simpa [G, dist_treeJoin_inl_inl hG₁ isTree_bot_unit] using hdist₁ x
        · cases u
          exact ⟨⟨1, by omega⟩, by simp⟩
    · have hk2' : 2 ≤ k := by omega
      obtain ⟨W₂, instW₂, G₂, hG₂, o₂, hcard₂, hdego₂, hdegv₂,
        ⟨l₁, l₂, hl₁o, hl₂o, hdl₁, hdl₂, hne⟩, hburn₂⟩ := ih hk2'
      obtain ⟨W₁, instW₁, G₁, hG₁, c₁, b₁, _, hcard₁, hdist₁, hdeg₁, hdegb₁, _, _⟩ :=
        exists_ball3_construction k (by omega)
      let _ : Fintype W₁ := instW₁
      let _ : Fintype W₂ := instW₂
      let G := treeJoin G₁ G₂ b₁ o₂
      have hG : G.IsTree := isTree_treeJoin hG₁ hG₂ b₁ o₂
      refine ⟨W₁ ⊕ W₂, inferInstance, G, hG, Sum.inl b₁, ?_, ?_, ?_, ?_, ?_⟩
      · simp only [Fintype.card_sum, hcard₁, hcard₂]
        have hpow_ge : k + 1 ≤ 2 ^ k := succ_le_two_pow k
        have hpow_succ : 2 ^ (k + 1) = 2 * 2 ^ k := by ring
        omega
      · rw [ncard_neighborSet_treeJoin_inl_eq G₁ G₂, hdegb₁]
      · intro v hvo
        rcases v with x | y
        · have hx : x ≠ b₁ := fun h ↦ hvo (congrArg Sum.inl h)
          rw [ncard_neighborSet_treeJoin_inl_ne G₁ G₂ _ _ hx]
          exact hdeg₁ x
        · by_cases hy : y = o₂
          · subst hy
            rw [ncard_neighborSet_treeJoin_inr_eq G₁ G₂, hdego₂]
            exact Or.inr rfl
          · rw [ncard_neighborSet_treeJoin_inr_ne G₁ G₂ _ _ hy]
            exact hdegv₂ y hy
      · refine ⟨Sum.inr l₁, Sum.inr l₂, by simp, by simp, ?_, ?_, ?_⟩
        · rw [ncard_neighborSet_treeJoin_inr_ne G₁ G₂ _ _ hl₁o]; exact hdl₁
        · rw [ncard_neighborSet_treeJoin_inr_ne G₁ G₂ _ _ hl₂o]; exact hdl₂
        · simp only [G, dist_treeJoin_inl_inr hG₁ hG₂, SimpleGraph.dist_self, zero_add]
          omega
      · have : Nonempty W₂ := hG₂.connected.nonempty
        obtain ⟨y, hy⟩ := burningNumber_le_iff.mp hburn₂
        let x : Fin (k + 1) → W₁ ⊕ W₂ := fun i ↦
          if hi : i.val = 0 then Sum.inl c₁ else Sum.inr (y ⟨i.val - 1, by omega⟩)
        refine G.burningNumber_le_of_isBurningSeq (x := x) ?_
        rw [hG.connected.isBurningSeq_iff]
        intro v
        rcases v with u | w
        · refine ⟨⟨0, by omega⟩, ?_⟩
          simp only [x, ↓reduceDIte, Nat.add_sub_cancel, Nat.sub_zero]
          simpa [G, dist_treeJoin_inl_inl hG₁ hG₂] using hdist₁ u
        · rw [hG₂.connected.isBurningSeq_iff] at hy
          obtain ⟨j, hj⟩ := hy w
          refine ⟨⟨j.val + 1, by omega⟩, ?_⟩
          have hne0 : ¬(j.val + 1 = 0) := Nat.succ_ne_zero _
          simp only [x, hne0, ↓reduceDIte, Nat.add_sub_cancel]
          rw [show G.dist (Sum.inr (y j)) (Sum.inr w) = G₂.dist (y j) w from
            dist_treeJoin_inr_inr hG₁ hG₂ b₁ o₂ (y j) w]
          omega

private lemma isTree_of_iso {V₁ V₂ : Type*} {G₁ : SimpleGraph V₁} {G₂ : SimpleGraph V₂}
    (e : G₁ ≃g G₂) (h₂ : G₂.IsTree) : G₁.IsTree := by
  have : Nonempty V₁ := ⟨e.symm h₂.connected.nonempty.some⟩
  refine ⟨⟨fun u v ↦ ?_⟩, fun v c hc ↦ h₂.isAcyclic (c.map e.toHom) (hc.map e.injective)⟩
  simpa using (h₂.connected (e u) (e v)).map e.symm.toHom

private lemma ncard_neighborSet_of_iso {V₁ V₂ : Type*}
    {G₁ : SimpleGraph V₁} {G₂ : SimpleGraph V₂} (e : G₁ ≃g G₂) (v : V₁) :
    (G₁.neighborSet v).ncard = (G₂.neighborSet (e v)).ncard := by
  have himg : e '' G₁.neighborSet v = G₂.neighborSet (e v) := by
    ext w
    constructor
    · rintro ⟨u, hu, rfl⟩
      exact e.map_rel_iff.mpr hu
    · intro hw
      refine ⟨e.symm w, ?_, e.apply_symm_apply w⟩
      have : G₂.Adj (e v) (e (e.symm w)) := by simpa using hw
      exact e.map_rel_iff.mp this
  rw [← Set.ncard_image_of_injective _ e.injective, himg]

/-- For every `k ≥ 2`, there exists a maximal FBTNP on `Fin (3 * (2 ^ k - 1) - 2 * k)` whose
burning number equals `k`. -/
theorem exists_maximal_isFBTNP_burningNumber_eq (k : ℕ) (hk : 2 ≤ k) :
    ∃ (T : SimpleGraph (Fin (3 * (2 ^ k - 1) - 2 * k))) (hT : T.IsTree)
      (o : Fin (3 * (2 ^ k - 1) - 2 * k)),
      IsFBTNP hT o ∧ T.burningNumber = k := by
  obtain ⟨W, instW, G, hG, oW, hcard, hdego, hdegv,
    ⟨l₁, l₂, hl₁o, hl₂o, hdl₁, hdl₂, hne⟩, hburn⟩ := exists_maximal_isFBTNP_type k hk
  let _ : Fintype W := instW
  let e : Fin (3 * (2 ^ k - 1) - 2 * k) ≃ W := (Fintype.equivFinOfCardEq hcard).symm
  let T : SimpleGraph (Fin (3 * (2 ^ k - 1) - 2 * k)) := G.comap e
  let eIso : T ≃g G := ⟨e, by simp [T]⟩
  have hT : T.IsTree := isTree_of_iso eIso hG
  let o := e.symm oW
  have ho_full : IsFullBinaryTree hT o := by
    refine isFullBinaryTree_of_ncard_neighborSet hT ?_ ?_
    · rw [ncard_neighborSet_of_iso eIso o]
      exact Or.inr (by simpa [eIso, o] using hdego)
    · intro v hvo
      rw [ncard_neighborSet_of_iso eIso v]
      have hv' : e v ≠ oW := fun h ↦ hvo (by rw [← e.symm_apply_apply v, h])
      exact hdegv (e v) hv'
  have ho_notp : ¬IsPerfectBinaryTree hT o := by
    intro hp
    rw [isPerfectBinaryTree_iff] at hp
    have hleaf₁ : hT.IsLeaf o (e.symm l₁) := by
      refine isLeaf_of_ncard_neighborSet_eq_one hT (fun h ↦ hl₁o (e.symm.injective h)) ?_
      rw [ncard_neighborSet_of_iso eIso (e.symm l₁)]
      simpa [eIso] using hdl₁
    have hleaf₂ : hT.IsLeaf o (e.symm l₂) := by
      refine isLeaf_of_ncard_neighborSet_eq_one hT (fun h ↦ hl₂o (e.symm.injective h)) ?_
      rw [ncard_neighborSet_of_iso eIso (e.symm l₂)]
      simpa [eIso] using hdl₂
    have hd₁ : T.dist o (e.symm l₁) = hT.height o := hp.2 _ hleaf₁
    have hd₂ : T.dist o (e.symm l₂) = hT.height o := hp.2 _ hleaf₂
    have heq₁ : G.dist oW l₁ = T.dist o (e.symm l₁) := by
      simpa [eIso, o] using eIso.dist_eq o (e.symm l₁)
    have heq₂ : G.dist oW l₂ = T.dist o (e.symm l₂) := by
      simpa [eIso, o] using eIso.dist_eq o (e.symm l₂)
    exact hne (by omega)
  have hfbtnp : IsFBTNP hT o := (isFBTNP_iff hT).mpr ⟨ho_full, ho_notp⟩
  have hburn_le : T.burningNumber ≤ k := by
    rw [eIso.burningNumber_eq]
    exact hburn
  have hburn_ge : k ≤ T.burningNumber := by
    by_contra hlt
    have hle' : T.burningNumber ≤ k - 1 := by omega
    have hbound :=
      card_le_three_mul_two_pow_sub_one_sub_two_mul_of_isBinaryTree hT hfbtnp.isBinaryTree hle'
    rw [Fintype.card_fin] at hbound
    have hpow_ge : k ≤ 2 ^ (k - 1) := by
      have := succ_le_two_pow (k - 1)
      omega
    have hpow_k : 2 ^ k = 2 * 2 ^ (k - 1) := by
      conv_lhs => rw [show k = (k - 1) + 1 by omega, pow_succ]
      ring
    omega
  exact ⟨T, hT, o, hfbtnp, by omega⟩

/-- For every `k ≥ 2`, there exists a maximal FBTNP on `n = 3 * (2 ^ k - 1) - 2 * k` vertices
that can be burned in `k` steps. -/
theorem exists_maximal_isFBTNP_burningNumber_le (k : ℕ) (hk : 2 ≤ k) :
    ∃ (n : ℕ) (T : SimpleGraph (Fin n)) (hT : T.IsTree) (o : Fin n),
      IsFBTNP hT o ∧ n = 3 * (2 ^ k - 1) - 2 * k ∧ T.burningNumber ≤ k := by
  obtain ⟨T, hT, o, hfbtnp, hburn⟩ := exists_maximal_isFBTNP_burningNumber_eq k hk
  exact ⟨3 * (2 ^ k - 1) - 2 * k, T, hT, o, hfbtnp, rfl, le_of_eq hburn⟩

/-- **Boundary counterexample for Proposition 1 (`\label{maximalfullbinary}`, `main.tex:333-335`)
at `k = 1`**: no finite non-perfect full binary tree (`IsFBTNP`) has burning number `≤ 1` (since
any `1`-step burnable binary tree has at most `1` vertex, whereas every finite FBTNP has two
distinct root children). -/
theorem not_burningNumber_le_one_of_isFBTNP [Fintype V] (hT : T.IsTree) {o : V}
    (hfbtnp : IsFBTNP hT o) : ¬T.burningNumber ≤ 1 := by
  intro hburn
  have hcard1 : Fintype.card V ≤ 1 := by
    have hle := card_le_three_mul_two_pow_sub_one_sub_two_mul_of_isBinaryTree hT
      hfbtnp.isBinaryTree hburn
    simpa using hle
  obtain ⟨c₁, c₂, hne, _⟩ := exists_children_pair_of_isFBTNP hT hfbtnp
  have : Subsingleton V := Fintype.card_le_one_iff_subsingleton.mp hcard1
  exact hne (Subsingleton.elim c₁ c₂)

/-- Explicit negation of the literal `k = 1` case of Proposition 1 (`\label{maximalfullbinary}`,
`main.tex:333-335`): for the positive integer `k = 1`, `3 * (2 ^ 1 - 1) - 2 * 1 = 1` and no FBTNP
exists on `Fin 1` burnable in `1` step. -/
theorem not_exists_isFBTNP_fin_k_eq_one :
    ¬∃ (T : SimpleGraph (Fin (3 * (2 ^ 1 - 1) - 2 * 1))) (hT : T.IsTree)
      (o : Fin (3 * (2 ^ 1 - 1) - 2 * 1)), IsFBTNP hT o ∧ T.burningNumber ≤ 1 := by
  rintro ⟨T, hT, o, hfbtnp, hburn⟩
  exact not_burningNumber_le_one_of_isFBTNP hT hfbtnp hburn

/-! ### 5. Diametral-Path Subtrees and Sector Pruning -/

/-- The left diametral subtree `T(u_i)` rooted at `u_i`, defined as the sector `hT.sector u_d u_i`
when rooting the tree at the far endpoint `u_d` of a diametral path `(u_0, ..., u_d)`. -/
def diametralSubtreeLeft (hT : T.IsTree) (u_d u_i : V) : Set V :=
  hT.sector u_d u_i

theorem diametralSubtreeLeft_def (hT : T.IsTree) (u_d u_i : V) :
    diametralSubtreeLeft hT u_d u_i = hT.sector u_d u_i := by
  rfl

@[simp, grind =]
theorem mem_diametralSubtreeLeft_iff (hT : T.IsTree) {u_d u_i v : V} :
    v ∈ diametralSubtreeLeft hT u_d u_i ↔ v ∈ hT.sector u_d u_i := by
  rfl

/-- The right diametral subtree `T'(u_i)` rooted at `u_i`, defined as the sector `hT.sector u_0 u_i`
when rooting the tree at the initial endpoint `u_0` of a diametral path `(u_0, ..., u_d)`. -/
def diametralSubtreeRight (hT : T.IsTree) (u_0 u_i : V) : Set V :=
  hT.sector u_0 u_i

theorem diametralSubtreeRight_def (hT : T.IsTree) (u_0 u_i : V) :
    diametralSubtreeRight hT u_0 u_i = hT.sector u_0 u_i := by
  rfl

@[simp, grind =]
theorem mem_diametralSubtreeRight_iff (hT : T.IsTree) {u_0 u_i v : V} :
    v ∈ diametralSubtreeRight hT u_0 u_i ↔ v ∈ hT.sector u_0 u_i := by
  rfl

/-- For any vertex `u_i` on the unique path between `u_0` and `u_d`, the left and right diametral
subtrees cover the whole tree. -/
theorem diametralSubtreeLeft_union_right_eq_univ (hT : T.IsTree) {u_0 u_d u_i : V}
    (hui : u_i ∈ (hT.uniquePath u_0 u_d).support) :
    diametralSubtreeLeft hT u_d u_i ∪ diametralSubtreeRight hT u_0 u_i = Set.univ := by
  classical
  ext v
  simp only [Set.mem_union, mem_diametralSubtreeLeft_iff, mem_diametralSubtreeRight_iff,
    Set.mem_univ, iff_true]
  let q := (hT.uniquePath u_0 v).append (hT.uniquePath v u_d)
  have hby : q.bypass = hT.uniquePath u_0 u_d :=
    hT.uniquePath_eq_of_isPath q.bypass_isPath
  have hmem : u_i ∈ q.support := by
    rw [← hby] at hui
    exact Walk.support_bypass_subset_support q hui
  rw [Walk.mem_support_append_iff] at hmem
  rcases hmem with h1 | h2
  · exact Or.inr ((hT.isAncestor_def u_0 u_i v).mpr h1)
  · rw [← hT.uniquePath_reverse u_d v, Walk.support_reverse, List.mem_reverse] at h2
    exact Or.inl ((hT.isAncestor_def u_d u_i v).mpr h2)

/-- The pruned vertex set obtained by deleting all strict descendants of `u` in `(T, o)` while
retaining `u` itself as a leaf. -/
def prunedSectorSet (hT : T.IsTree) (o u : V) : Set V :=
  insert u (hT.sector o u)ᶜ

theorem prunedSectorSet_def (hT : T.IsTree) (o u : V) :
    prunedSectorSet hT o u = insert u (hT.sector o u)ᶜ := by
  rfl

@[simp, grind =]
theorem mem_prunedSectorSet_iff (hT : T.IsTree) {o u v : V} :
    v ∈ prunedSectorSet hT o u ↔ v = u ∨ v ∉ hT.sector o u := by
  rfl

/-- The target vertex `u` always belongs to `prunedSectorSet hT o u`. -/
theorem mem_prunedSectorSet_self (hT : T.IsTree) (o u : V) :
    u ∈ prunedSectorSet hT o u :=
  (mem_prunedSectorSet_iff hT).mpr (Or.inl rfl)

/-- The root `o` always belongs to `prunedSectorSet hT o u`. -/
theorem mem_prunedSectorSet_root (hT : T.IsTree) (o u : V) :
    o ∈ prunedSectorSet hT o u := by
  rw [mem_prunedSectorSet_iff]
  by_cases hu : o = u
  · exact Or.inl hu
  · refine Or.inr fun h ↦ hu ?_
    exact (hT.isAncestor_root_iff.mp h).symm

/-- For consecutive vertices `u_prev`, `u_next` along the path from `u_0` to `u_d`, inserting
`u_prev` into `diametralSubtreeRight hT u_0 u_next` equals `prunedSectorSet hT u_d u_prev`. -/
theorem insert_diametralSubtreeRight_eq_prunedSectorSet (hT : T.IsTree) {u_0 u_d u_prev u_next : V}
    (h1 : hT.IsChild u_0 u_prev u_next) (h2 : hT.IsChild u_d u_next u_prev) :
    insert u_prev (diametralSubtreeRight hT u_0 u_next) = prunedSectorSet hT u_d u_prev := by
  rw [prunedSectorSet_def, diametralSubtreeRight_def]
  congr 1
  rw [hT.sector_eq_bridgeReachSet_treeParent h1.ne_root,
    hT.isAncestor_treeParent_of_isChild h1,
    hT.compl_sector_eq_bridgeReachSet_treeParent h2.ne_root,
    hT.isAncestor_treeParent_of_isChild h2]

private lemma mem_prunedSectorSet_of_mem_uniquePath (hT : T.IsTree) {o u x y w : V}
    (hx : x ∈ prunedSectorSet hT o u) (hy : y ∈ prunedSectorSet hT o u)
    (hw : w ∈ (hT.uniquePath x y).support) :
    w ∈ prunedSectorSet hT o u := by
  by_contra hnot
  rw [mem_prunedSectorSet_iff] at hnot
  push Not at hnot
  obtain ⟨hwu, hw_sec⟩ := hnot
  obtain ⟨c, ⟨huc, hwc⟩, _⟩ := hT.mem_sector_ne_iff_existsUnique_child.mp ⟨hw_sec, hwu⟩
  have hx_not : x ∉ hT.sector o c := by
    intro hxc
    rw [mem_prunedSectorSet_iff] at hx
    rcases hx with rfl | hxu
    · exact hT.notMem_sector_of_isChild huc hxc
    · exact hxu (hT.isAncestor_trans huc.isAncestor hxc)
  have hy_not : y ∉ hT.sector o c := by
    intro hyc
    rw [mem_prunedSectorSet_iff] at hy
    rcases hy with rfl | hyu
    · exact hT.notMem_sector_of_isChild huc hyc
    · exact hyu (hT.isAncestor_trans huc.isAncestor hyc)
  have hdx := dist_eq_add_one_add_treeParent_of_notMem_sector hT huc.ne_root hwc hx_not
  have hdy := dist_eq_add_one_add_treeParent_of_notMem_sector hT huc.ne_root hwc hy_not
  rw [hT.isAncestor_treeParent_of_isChild huc] at hdx hdy
  have hadd := hT.dist_add_dist_eq_of_mem_uniquePath_support hw
  have htri : T.dist x y ≤ T.dist x u + T.dist u y := hT.connected.dist_triangle
  have hxw : T.dist x w = T.dist w x := SimpleGraph.dist_comm
  have hxu : T.dist x u = T.dist u x := SimpleGraph.dist_comm
  omega

private def liftWalkToPruned (hT : T.IsTree) (o u : V) :
    ∀ {x y : V} (p : T.Walk x y) (hp : ∀ w ∈ p.support, w ∈ prunedSectorSet hT o u),
      (T.induce (prunedSectorSet hT o u)).Walk ⟨x, hp x p.start_mem_support⟩
        ⟨y, hp y p.end_mem_support⟩
  | _, _, .nil, _ => .nil
  | x, _, @Walk.cons _ _ _ v _ h q, hp =>
    let hpq : ∀ w ∈ q.support, w ∈ prunedSectorSet hT o u :=
      fun w hw ↦ hp w (List.mem_cons_of_mem _ hw)
    Walk.cons (G := T.induce (prunedSectorSet hT o u))
      (u := ⟨x, hp x List.mem_cons_self⟩)
      (v := ⟨v, hpq v q.start_mem_support⟩) h (liftWalkToPruned hT o u q hpq)

private lemma length_liftWalkToPruned (hT : T.IsTree) (o u : V) {x y : V} (p : T.Walk x y)
    (hp : ∀ w ∈ p.support, w ∈ prunedSectorSet hT o u) :
    (liftWalkToPruned hT o u p hp).length = p.length := by
  induction p with
  | nil => rfl
  | cons _ q ih =>
    simp only [liftWalkToPruned, Walk.length_cons]
    exact congrArg (· + 1) (ih _)

private lemma map_liftWalkToPruned (hT : T.IsTree) (o u : V) {x y : V} (p : T.Walk x y)
    (hp : ∀ w ∈ p.support, w ∈ prunedSectorSet hT o u) :
    (liftWalkToPruned hT o u p hp).map (Embedding.induce (prunedSectorSet hT o u)).toHom = p := by
  induction p with
  | nil => rfl
  | cons h q ih =>
    simp only [liftWalkToPruned]
    exact congrArg (Walk.cons h) (ih _)

private lemma isPath_liftWalkToPruned (hT : T.IsTree) (o u : V) {x y : V} (p : T.Walk x y)
    (hp : ∀ w ∈ p.support, w ∈ prunedSectorSet hT o u) (hpath : p.IsPath) :
    (liftWalkToPruned hT o u p hp).IsPath := by
  rw [Walk.isPath_def]
  have hsupp : (liftWalkToPruned hT o u p hp).support.map Subtype.val = p.support := by
    have hmap := congrArg Walk.support (map_liftWalkToPruned hT o u p hp)
    rw [Walk.support_map] at hmap
    exact hmap
  exact List.Nodup.of_map Subtype.val (hsupp.symm ▸ hpath.support_nodup)

/-- Inducing a tree `T` on `prunedSectorSet hT o u` yields a tree. -/
theorem isTree_induce_prunedSectorSet (hT : T.IsTree) (o u : V) :
    (T.induce (prunedSectorSet hT o u)).IsTree := by
  have : Nonempty (prunedSectorSet hT o u) := ⟨⟨u, mem_prunedSectorSet_self hT o u⟩⟩
  refine ⟨⟨fun x y ↦ ⟨liftWalkToPruned hT o u (hT.uniquePath x.1 y.1)
    fun w hw ↦ mem_prunedSectorSet_of_mem_uniquePath hT x.2 y.2 hw⟩⟩, fun v c hc ↦ ?_⟩
  exact hT.isAcyclic (c.map (Embedding.induce (prunedSectorSet hT o u)).toHom)
    (hc.map Subtype.val_injective)

/-- Distances in the pruned tree equal distances in the ambient tree `T`. -/
theorem dist_induce_prunedSectorSet (hT : T.IsTree) (o u : V) (x y : prunedSectorSet hT o u) :
    (T.induce (prunedSectorSet hT o u)).dist x y = T.dist x.1 y.1 := by
  have hT' := isTree_induce_prunedSectorSet hT o u
  let q := liftWalkToPruned hT o u (hT.uniquePath x.1 y.1)
    fun w hw ↦ mem_prunedSectorSet_of_mem_uniquePath hT x.2 y.2 hw
  have hq : q.IsPath := isPath_liftWalkToPruned hT o u _ _ (hT.uniquePath_isPath x.1 y.1)
  have heq := hT'.uniquePath_eq_of_isPath hq
  rw [← hT'.uniquePath_length_eq_dist, ← heq, length_liftWalkToPruned,
    hT.uniquePath_length_eq_dist]

/-- The child relation in the pruned tree agrees with the ambient child relation. -/
theorem isChild_induce_prunedSectorSet_iff (hT : T.IsTree) (o u : V)
    {x y : prunedSectorSet hT o u} :
    (isTree_induce_prunedSectorSet hT o u).IsChild ⟨o, mem_prunedSectorSet_root hT o u⟩ x y ↔
      hT.IsChild o x.1 y.1 := by
  rw [IsTree.isChild_iff_adj_and_dist_eq, IsTree.isChild_iff_adj_and_dist_eq,
    dist_induce_prunedSectorSet, dist_induce_prunedSectorSet]
  rfl

/-- In the pruned tree `T.induce (prunedSectorSet hT o u)`, the vertex `u` is a leaf. -/
theorem isLeaf_induce_prunedSectorSet_target (hT : T.IsTree) (o u : V) :
    (isTree_induce_prunedSectorSet hT o u).IsLeaf ⟨o, mem_prunedSectorSet_root hT o u⟩
      ⟨u, mem_prunedSectorSet_self hT o u⟩ := by
  rw [IsTree.isLeaf_iff]
  intro y hy
  rw [isChild_induce_prunedSectorSet_iff] at hy
  have hy2 := (mem_prunedSectorSet_iff hT).mp y.2
  rcases hy2 with heq | hnot
  · exact hy.ne heq.symm
  · exact hnot hy.isAncestor

/-- Pruning a sector `hT.sector o u` (while keeping `u` as a leaf) preserves the full binary tree
property. -/
theorem isFullBinaryTree_induce_prunedSectorSet (hT : T.IsTree) {o : V}
    (hfull : IsFullBinaryTree hT o) (u : V) :
    IsFullBinaryTree (isTree_induce_prunedSectorSet hT o u)
      ⟨o, mem_prunedSectorSet_root hT o u⟩ := by
  rw [isFullBinaryTree_iff] at hfull ⊢
  intro x
  by_cases hxu : x.1 = u
  · refine Or.inl ?_
    have hempty :
        (isTree_induce_prunedSectorSet hT o u).children ⟨o, mem_prunedSectorSet_root hT o u⟩ x =
          ∅ := by
      have hx_eq : x = ⟨u, mem_prunedSectorSet_self hT o u⟩ := Subtype.ext hxu
      rw [hx_eq, ← IsTree.isLeaf_def]
      exact isLeaf_induce_prunedSectorSet_target hT o u
    simp [hempty]
  · have hx_not : x.1 ∉ hT.sector o u := by
      have hx2 := (mem_prunedSectorSet_iff hT).mp x.2
      rcases hx2 with h | h
      · exact absurd h hxu
      · exact h
    have himg : Subtype.val ''
        (isTree_induce_prunedSectorSet hT o u).children ⟨o, mem_prunedSectorSet_root hT o u⟩ x =
        hT.children o x.1 := by
      ext w
      constructor
      · rintro ⟨y, hy, rfl⟩
        rw [IsTree.mem_children_iff, isChild_induce_prunedSectorSet_iff] at hy
        exact hy
      · intro hw
        rw [IsTree.mem_children_iff] at hw
        have hw_mem : w ∈ prunedSectorSet hT o u := by
          rw [mem_prunedSectorSet_iff]
          by_cases hwu : w = u
          · exact Or.inl hwu
          · refine Or.inr fun hws ↦ hx_not ?_
            have := (hT.isAncestor_iff_eq_or_isAncestor_treeParent hw.ne_root).mp hws
            rcases this with h | h
            · exact absurd h.symm hwu
            · rwa [hT.isAncestor_treeParent_of_isChild hw] at h
        refine ⟨⟨w, hw_mem⟩, ?_, rfl⟩
        rw [IsTree.mem_children_iff, isChild_induce_prunedSectorSet_iff]
        exact hw
    rw [← Subtype.val_injective.encard_image, himg]
    exact hfull x.1

/-! ### 6. Concrete Non-Vacuity Witnesses -/

/-- Non-vacuity witness for the height bound and the `k = 2` maximal FBTNP on `5` vertices. -/
theorem exists_isFBTNP_fin_five_witness :
    ∃ (T : SimpleGraph (Fin 5)) (hT : T.IsTree) (o : Fin 5),
      IsFBTNP hT o ∧ T.burningNumber = 2 ∧ T.burningNumber ≤ hT.height o := by
  obtain ⟨T, hT, o, hfbtnp, hburn⟩ := exists_maximal_isFBTNP_burningNumber_eq 2 le_rfl
  exact ⟨T, hT, o, hfbtnp, hburn, burningNumber_le_height_of_isFBTNP hT hfbtnp⟩

/-- Non-vacuity witness for the `k = 3` maximal FBTNP on `15` vertices. -/
theorem exists_maximal_isFBTNP_k3_witness :
    ∃ (T : SimpleGraph (Fin 15)) (hT : T.IsTree) (o : Fin 15),
      IsFBTNP hT o ∧ T.burningNumber = 3 := by
  exact exists_maximal_isFBTNP_burningNumber_eq 3 (by omega)

/-- Non-vacuity witness showing sector pruning preserves `IsTree` and `IsFullBinaryTree` on a
nontrivial FBTNP. -/
theorem exists_prunedSectorSet_isFullBinaryTree_witness :
    ∃ (T : SimpleGraph (Fin 5)) (hT : T.IsTree) (o u : Fin 5),
      u ≠ o ∧ IsFBTNP hT o ∧
      IsFullBinaryTree (isTree_induce_prunedSectorSet hT o u)
        ⟨o, mem_prunedSectorSet_root hT o u⟩ := by
  obtain ⟨T, hT, o, hfbtnp, _⟩ := exists_maximal_isFBTNP_burningNumber_eq 2 le_rfl
  obtain ⟨c₁, _, _, hch⟩ := exists_children_pair_of_isFBTNP hT hfbtnp
  have hc₁ : hT.IsChild o o c₁ := by rw [← hT.mem_children_iff, hch]; simp
  exact ⟨T, hT, o, c₁, hc₁.ne_root, hfbtnp,
    isFullBinaryTree_induce_prunedSectorSet hT hfbtnp.isFullBinaryTree c₁⟩

end Papers.arxiv_2308_02825
