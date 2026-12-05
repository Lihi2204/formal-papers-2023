module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Simon D. Fink, Ignaz Rutter, "Constrained
   Planarity in Practice -- Engineering the Synchronized Planarity Algorithm", arXiv:2310.20632,
   https://arxiv.org/abs/2310.20632. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Combinatorics.SimpleGraph.Acyclic
public import PaperLib.Topology.JordanCurve.Enclosure
public import PaperLib.Topology.JordanCurve.PlanarGraph.Basic
public import TauCeti.Combinatorics.SimpleGraph.Connectivity.BlockCut.Forest
import Mathlib.Analysis.Convex.PathConnected
import Mathlib.Combinatorics.SimpleGraph.Finite
import Mathlib.Tactic.Linarith
import PaperLib.Topology.JordanCurve.PlanarGraph.Kuratowski
import TauCeti.Combinatorics.SimpleGraph.PathGraph

/-!
# Constrained Planarity Problem Formulations and Preliminaries

Formalizes the graph-theoretic preliminaries and the three classical constrained planarity problems
stated in Section 1 (`main.tex:145-166`, `main.tex:200-213`) and Section 2 (`main.tex:236-243`) of
Fink and Rutter, *"Constrained Planarity in Practice -- Engineering the Synchronized Planarity
Algorithm"* (`arXiv:2310.20632`):

1. **Block-vertices and BC-forests** (`main.tex:208-210`, `main.tex:379`), built directly on
   `TauCeti`'s `SimpleGraph.IsCutVertex`, `SimpleGraph.IsBlock`, and `SimpleGraph.blockCutGraph`.
2. **Level Planarity** (`main.tex:145-150`), using `SimpleGraph.IsPlanarDrawing` in `ℂ` with fixed
   vertex `y`-coordinates and strictly `y`-monotone edge curves.
3. **Clustered Planarity** (`main.tex:152-160`), using rooted cluster trees and disjoint planar
   Jordan curves (`TauCeti.IsJordanCurve`, `TauCeti.jordanInside`) whose borders cross each
   cluster-leaving edge exactly once and no other edge or border.
4. **Simultaneous Embedding with Fixed Edges (SEFE)** and **Connected SEFE** (`main.tex:162-166`,
   `main.tex:236-240`), together with a non-trivial witness on `Fin 5` separating Connected SEFE
   from union-planarity (`G₁ ⊔ G₂ = K₅`).

## Main definitions

- `Papers.arxiv_2310_20632.IsBlockVertex`: a vertex that is not a cut-vertex.
- `Papers.arxiv_2310_20632.IsLevelPlanarDrawing`, `Papers.arxiv_2310_20632.IsLevelPlanar`:
  planar drawings realizing a vertex leveling with strictly `y`-monotone edges.
- `Papers.arxiv_2310_20632.ClusterTree`, `Papers.arxiv_2310_20632.IsClusteredPlanarDrawing`,
  `Papers.arxiv_2310_20632.IsClusteredPlanar`: rooted cluster trees and clustered-planar drawings.
- `Papers.arxiv_2310_20632.IsSEFEDrawing`, `Papers.arxiv_2310_20632.IsSEFE`,
  `Papers.arxiv_2310_20632.IsConnectedSEFE`: simultaneous embeddings with fixed shared edges.

## Main results

- `Papers.arxiv_2310_20632.isBlockVertex_iff_existsUnique_isBlock_mem`: block-vertices lie in a
  unique maximal biconnected block.
- `Papers.arxiv_2310_20632.bcForest_isAcyclic`, `Papers.arxiv_2310_20632.bcForest_isTree_iff`:
  BC-forest acyclicity and connectedness equivalence.
- `Papers.arxiv_2310_20632.IsLevelPlanar.adj_level_ne`,
  `Papers.arxiv_2310_20632.isLevelPlanar_pathGraph_three`,
  `Papers.arxiv_2310_20632.not_isLevelPlanar_completeGraph_fin_three_two_levels`.
- `Papers.arxiv_2310_20632.IsClusteredPlanarDrawing.jordanStrictlyEncloses_of_isDescendant`,
  `Papers.arxiv_2310_20632.isClusteredPlanar_pathGraph_three_two_clusters`,
  `Papers.arxiv_2310_20632.not_isClusteredPlanar_completeGraph_fin_five`.
- `Papers.arxiv_2310_20632.isSEFE_of_sup_isTopologicallyPlanar`,
  `Papers.arxiv_2310_20632.exists_connectedSEFE_sup_not_isTopologicallyPlanar`.
-/

public section

namespace Papers.arxiv_2310_20632

open Complex Function Set SimpleGraph

private lemma path_segment_apply_complex (a b : ℂ) (t : unitInterval) :
    _root_.Path.segment a b t = (1 - (t : ℝ)) • a + (t : ℝ) • b := by
  change AffineMap.lineMap a b (t : ℝ) = _
  rw [AffineMap.lineMap_apply_module]

private lemma path_segment_re (a b : ℂ) (t : unitInterval) :
    (_root_.Path.segment a b t).re = (1 - (t : ℝ)) * a.re + (t : ℝ) * b.re := by
  rw [path_segment_apply_complex]; simp

private lemma path_segment_im (a b : ℂ) (t : unitInterval) :
    (_root_.Path.segment a b t).im = (1 - (t : ℝ)) * a.im + (t : ℝ) * b.im := by
  rw [path_segment_apply_complex]; simp

/-! ### 1. Block-Vertices and BC-Forests (`main.tex:208-210`, `main.tex:379`) -/

section BlockCutPreliminaries

variable {V : Type*}

/-- A vertex `v` of a simple graph `G` is a **block-vertex** (`main.tex:210`) if it is not a
cut-vertex of `G`. -/
def IsBlockVertex (G : SimpleGraph V) (v : V) : Prop :=
  ¬ G.IsCutVertex v

/-- Unfolding characterization of `IsBlockVertex`. -/
theorem isBlockVertex_iff {G : SimpleGraph V} {v : V} :
    IsBlockVertex G v ↔ ¬ G.IsCutVertex v :=
  Iff.rfl

/-- A vertex is a block-vertex if and only if it belongs to a unique maximal biconnected block
(`main.tex:208-210`). -/
theorem isBlockVertex_iff_existsUnique_isBlock_mem {G : SimpleGraph V} {v : V} :
    IsBlockVertex G v ↔ ∃! B : Set V, G.IsBlock B ∧ v ∈ B :=
  G.not_isCutVertex_iff_existsUnique_isBlock_mem

/-- The BC-forest (`SimpleGraph.blockCutGraph`) of any simple graph is acyclic (`main.tex:208`,
`main.tex:379`). -/
theorem bcForest_isAcyclic (G : SimpleGraph V) : G.blockCutGraph.IsAcyclic :=
  G.blockCutGraph_isAcyclic

/-- The BC-forest of `G` is a single BC-tree if and only if `G` is connected (`main.tex:208`). -/
theorem bcForest_isTree_iff (G : SimpleGraph V) : G.blockCutGraph.IsTree ↔ G.Connected :=
  G.blockCutGraph_isTree_iff

end BlockCutPreliminaries

/-! ### 2. Level Planarity (`main.tex:145-150`) -/

section LevelPlanarity

variable {V : Type*}

/-- A **level-planar drawing** of `(G, ℓ)` (`main.tex:145-150`) is a topological planar drawing
`(ν, γ)` of `G` in `ℂ` where each vertex `v` has imaginary part (`y`-coordinate) `ℓ v` and every
edge curve is strictly `y`-monotone. -/
def IsLevelPlanarDrawing (G : SimpleGraph V) (ℓ : V → ℕ) (ν : V → ℂ)
    (γ : ∀ ⦃u v : V⦄, G.Adj u v → _root_.Path (ν u) (ν v)) : Prop :=
  G.IsPlanarDrawing ν γ ∧
    (∀ v : V, (ν v).im = (ℓ v : ℝ)) ∧
    ∀ ⦃u v : V⦄ (h : G.Adj u v),
      StrictMono (fun t : unitInterval ↦ (γ h t).im) ∨
        StrictAnti (fun t : unitInterval ↦ (γ h t).im)

/-- Unfolding characterization of `IsLevelPlanarDrawing`. -/
theorem isLevelPlanarDrawing_iff {G : SimpleGraph V} {ℓ : V → ℕ} {ν : V → ℂ}
    {γ : ∀ ⦃u v : V⦄, G.Adj u v → _root_.Path (ν u) (ν v)} :
    IsLevelPlanarDrawing G ℓ ν γ ↔
      G.IsPlanarDrawing ν γ ∧
        (∀ v : V, (ν v).im = (ℓ v : ℝ)) ∧
        ∀ ⦃u v : V⦄ (h : G.Adj u v),
          StrictMono (fun t : unitInterval ↦ (γ h t).im) ∨
            StrictAnti (fun t : unitInterval ↦ (γ h t).im) :=
  Iff.rfl

/-- Underlying planar drawing of a level-planar drawing. -/
theorem IsLevelPlanarDrawing.isPlanarDrawing {G : SimpleGraph V} {ℓ : V → ℕ} {ν : V → ℂ}
    {γ : ∀ ⦃u v : V⦄, G.Adj u v → _root_.Path (ν u) (ν v)}
    (hD : IsLevelPlanarDrawing G ℓ ν γ) : G.IsPlanarDrawing ν γ :=
  hD.1

/-- Every vertex `v` lies on horizontal line `y = ℓ v`. -/
theorem IsLevelPlanarDrawing.im_eq_level {G : SimpleGraph V} {ℓ : V → ℕ} {ν : V → ℂ}
    {γ : ∀ ⦃u v : V⦄, G.Adj u v → _root_.Path (ν u) (ν v)}
    (hD : IsLevelPlanarDrawing G ℓ ν γ) (v : V) : (ν v).im = (ℓ v : ℝ) :=
  hD.2.1 v

/-- Every edge in a level-planar drawing is drawn strictly `y`-monotone. -/
theorem IsLevelPlanarDrawing.edge_yMonotone {G : SimpleGraph V} {ℓ : V → ℕ} {ν : V → ℂ}
    {γ : ∀ ⦃u v : V⦄, G.Adj u v → _root_.Path (ν u) (ν v)}
    (hD : IsLevelPlanarDrawing G ℓ ν γ) {u v : V} (h : G.Adj u v) :
    StrictMono (fun t : unitInterval ↦ (γ h t).im) ∨
      StrictAnti (fun t : unitInterval ↦ (γ h t).im) :=
  hD.2.2 h

/-- **Problem Level Planarity** (`main.tex:145-150`): does `(G, ℓ)` admit a level-planar drawing? -/
def IsLevelPlanar (G : SimpleGraph V) (ℓ : V → ℕ) : Prop :=
  ∃ (ν : V → ℂ) (γ : ∀ ⦃u v : V⦄, G.Adj u v → _root_.Path (ν u) (ν v)),
    IsLevelPlanarDrawing G ℓ ν γ

/-- Unfolding characterization of `IsLevelPlanar`. -/
theorem isLevelPlanar_iff {G : SimpleGraph V} {ℓ : V → ℕ} :
    IsLevelPlanar G ℓ ↔
      ∃ (ν : V → ℂ) (γ : ∀ ⦃u v : V⦄, G.Adj u v → _root_.Path (ν u) (ν v)),
        IsLevelPlanarDrawing G ℓ ν γ :=
  Iff.rfl

/-- Every level-planar drawing witnesses `IsLevelPlanar`. -/
theorem IsLevelPlanarDrawing.isLevelPlanar {G : SimpleGraph V} {ℓ : V → ℕ} {ν : V → ℂ}
    {γ : ∀ ⦃u v : V⦄, G.Adj u v → _root_.Path (ν u) (ν v)}
    (hD : IsLevelPlanarDrawing G ℓ ν γ) : IsLevelPlanar G ℓ :=
  ⟨ν, γ, hD⟩

/-- Every level-planar graph is topologically planar. -/
theorem IsLevelPlanar.isTopologicallyPlanar {G : SimpleGraph V} {ℓ : V → ℕ}
    (h : IsLevelPlanar G ℓ) : G.IsTopologicallyPlanar := by
  rcases h with ⟨ν, γ, hD⟩
  exact hD.isPlanarDrawing.isTopologicallyPlanar

/-- In any level-planar drawing, adjacent vertices occupy strictly distinct levels. -/
theorem IsLevelPlanarDrawing.adj_level_ne {G : SimpleGraph V} {ℓ : V → ℕ} {ν : V → ℂ}
    {γ : ∀ ⦃u v : V⦄, G.Adj u v → _root_.Path (ν u) (ν v)}
    (hD : IsLevelPlanarDrawing G ℓ ν γ) {u v : V} (h : G.Adj u v) : ℓ u ≠ ℓ v := by
  intro heq
  have h01 : (0 : unitInterval) < (1 : unitInterval) := by
    change (0 : ℝ) < 1
    norm_num
  have him : (γ h 0).im = (γ h 1).im := by
    rw [(γ h).source, (γ h).target, hD.im_eq_level u, hD.im_eq_level v, heq]
  rcases hD.edge_yMonotone h with hmono | hanti
  · exact (hmono h01).ne him
  · exact (hanti h01).ne' him

/-- In any level-planar instance `(G, ℓ)`, adjacent vertices have distinct levels. -/
theorem IsLevelPlanar.adj_level_ne {G : SimpleGraph V} {ℓ : V → ℕ}
    (h : IsLevelPlanar G ℓ) {u v : V} (hadj : G.Adj u v) : ℓ u ≠ ℓ v := by
  rcases h with ⟨ν, γ, hD⟩
  exact hD.adj_level_ne hadj

/-- Any straight-line planar drawing whose vertices sit at `y = ℓ v` and whose edges connect
distinct levels is automatically a level-planar drawing. -/
theorem isLevelPlanarDrawing_of_segment {G : SimpleGraph V} {ℓ : V → ℕ} {ν : V → ℂ}
    (hP : G.IsPlanarDrawing ν (fun u v _ ↦ _root_.Path.segment (ν u) (ν v)))
    (him : ∀ v : V, (ν v).im = (ℓ v : ℝ))
    (hne : ∀ ⦃u v : V⦄, G.Adj u v → ℓ u ≠ ℓ v) :
    IsLevelPlanarDrawing G ℓ ν (fun u v _ ↦ _root_.Path.segment (ν u) (ν v)) := by
  refine ⟨hP, him, fun u v h ↦ ?_⟩
  have hlt_or_gt : (ℓ u : ℝ) < (ℓ v : ℝ) ∨ (ℓ v : ℝ) < (ℓ u : ℝ) := by
    rcases Nat.lt_or_gt_of_ne (hne h) with hlt | hgt
    · exact Or.inl (Nat.cast_lt.mpr hlt)
    · exact Or.inr (Nat.cast_lt.mpr hgt)
  have hval : ∀ t : unitInterval,
      (_root_.Path.segment (ν u) (ν v) t).im =
        (1 - (t : ℝ)) * (ℓ u : ℝ) + (t : ℝ) * (ℓ v : ℝ) := fun t ↦ by
    rw [path_segment_im, him u, him v]
  rcases hlt_or_gt with hlt | hgt
  · left
    intro s t hst
    dsimp only
    rw [hval s, hval t]
    have hst' : (s : ℝ) < (t : ℝ) := hst
    nlinarith
  · right
    intro s t hst
    dsimp only
    rw [hval s, hval t]
    have hst' : (s : ℝ) < (t : ℝ) := hst
    nlinarith

/-- Non-degenerate positive witness for Level Planarity: the 3-vertex path `0 — 1 — 2` with levels
`0, 1, 2` is level-planar. -/
theorem isLevelPlanar_pathGraph_three :
    IsLevelPlanar (pathGraph 3) (fun i : Fin 3 ↦ i.val) := by
  let ν : Fin 3 → ℂ := fun i ↦ (i.val : ℝ) * Complex.I
  have hν_im : ∀ i : Fin 3, (ν i).im = (i.val : ℝ) := fun i ↦ by simp [ν]
  have hν_inj : Injective ν := by
    intro a b hab
    have him := congrArg Complex.im hab
    simp only [hν_im] at him
    exact Fin.ext (Nat.cast_injective him)
  have hseg_im : ∀ (a b : Fin 3) (t : unitInterval),
      (_root_.Path.segment (ν a) (ν b) t).im =
        (1 - (t : ℝ)) * (a.val : ℝ) + (t : ℝ) * (b.val : ℝ) := fun a b t ↦ by
    rw [path_segment_im, hν_im, hν_im]
  have hP : (pathGraph 3).IsPlanarDrawing ν
      (fun u v _ ↦ _root_.Path.segment (ν u) (ν v)) := by
    rw [isPlanarDrawing_iff]
    refine ⟨hν_inj, fun u v h ↦ _root_.Path.segment_injective_of_ne (hν_inj.ne h.ne),
      fun u v _ ↦ by rw [_root_.Path.range_segment, _root_.Path.range_segment, segment_symm],
      ?_, ?_⟩
    · intro u v h w ⟨t, ht, htw⟩
      have him := congrArg Complex.im htw
      rw [hseg_im, hν_im] at him
      have ht0 : (0 : ℝ) < (t : ℝ) := ht.1
      have ht1 : (t : ℝ) < 1 := ht.2
      rw [pathGraph_adj] at h
      fin_cases u <;> fin_cases v <;> fin_cases w <;>
        simp only [Nat.cast_zero, Nat.cast_one, Nat.cast_ofNat] at h him
      all_goals try exact False.elim (by omega)
      all_goals linarith
    · intro u v u' v' h h' hne
      rw [Set.disjoint_left]
      rintro z ⟨t, ht, rfl⟩ ⟨s, hs, hst⟩
      have him := congrArg Complex.im hst
      rw [hseg_im, hseg_im] at him
      have ht0 : (0 : ℝ) < (t : ℝ) := ht.1
      have ht1 : (t : ℝ) < 1 := ht.2
      have hs0 : (0 : ℝ) < (s : ℝ) := hs.1
      have hs1 : (s : ℝ) < 1 := hs.2
      rw [pathGraph_adj] at h h'
      fin_cases u <;> fin_cases v <;> fin_cases u' <;> fin_cases v' <;>
        simp at h h' hne him <;> linarith
  exact (isLevelPlanarDrawing_of_segment hP hν_im (fun u v h ↦ by
    rw [pathGraph_adj] at h
    fin_cases u <;> fin_cases v <;> simp at h ⊢)).isLevelPlanar

/-- Non-degenerate negative witness for Level Planarity: `K₃` with two levels `![0, 1, 0]` is not
level-planar even though `K₃` is planar. -/
theorem not_isLevelPlanar_completeGraph_fin_three_two_levels :
    ¬ IsLevelPlanar (completeGraph (Fin 3)) ![0, 1, 0] := by
  intro h
  have hadj : (completeGraph (Fin 3)).Adj 0 2 := by decide
  exact h.adj_level_ne hadj rfl

end LevelPlanarity

/-! ### 3. Clustered Planarity (`main.tex:152-160`) -/

section ClusteredPlanarity

/-- A **rooted cluster tree** (`main.tex:153`) is a tree `tree` on a cluster index type `C`
together with a distinguished root cluster `root : C`. -/
@[ext]
structure ClusterTree (C : Type*) where
  /-- The underlying tree graph on clusters. -/
  tree : SimpleGraph C
  /-- Proof that `tree` is a tree (connected and acyclic). -/
  isTree : tree.IsTree
  /-- Distinguished root cluster. -/
  root : C

namespace ClusterTree

variable {C : Type*}

/-- Cluster `d` is a **descendant** of cluster `c` in `T` (including `d = c`) when `c` lies on the
unique simple path from `T.root` to `d`. -/
def IsDescendant (T : ClusterTree C) (c d : C) : Prop :=
  ∀ p : T.tree.Walk T.root d, p.IsPath → c ∈ p.support

/-- Unfolding characterization of `ClusterTree.IsDescendant`. -/
theorem isDescendant_iff (T : ClusterTree C) (c d : C) :
    T.IsDescendant c d ↔ ∀ p : T.tree.Walk T.root d, p.IsPath → c ∈ p.support :=
  Iff.rfl

/-- Every cluster is a descendant of itself. -/
theorem isDescendant_refl (T : ClusterTree C) (c : C) : T.IsDescendant c c :=
  fun p _ ↦ p.end_mem_support

/-- Every cluster is a descendant of the root cluster. -/
theorem isDescendant_root (T : ClusterTree C) (c : C) : T.IsDescendant T.root c :=
  fun p _ ↦ p.start_mem_support

/-- Descendant transitivity in a rooted cluster tree. -/
theorem IsDescendant.trans {T : ClusterTree C} {a b c : C}
    (hab : T.IsDescendant a b) (hbc : T.IsDescendant b c) : T.IsDescendant a c := by
  classical
  intro p hp
  have hb : b ∈ p.support := hbc p hp
  have htake : (p.takeUntil b hb).IsPath := hp.takeUntil hb
  have ha : a ∈ (p.takeUntil b hb).support := hab (p.takeUntil b hb) htake
  exact Walk.support_takeUntil_subset_support p hb ha

/-- Descendant antisymmetry in a rooted cluster tree. -/
theorem IsDescendant.antisymm {T : ClusterTree C} {a b : C}
    (hab : T.IsDescendant a b) (hba : T.IsDescendant b a) : a = b := by
  classical
  obtain ⟨p, hp⟩ := T.isTree.existsUnique_path T.root b
  have ha : a ∈ p.support := hab p hp.1
  have htake_path : (p.takeUntil a ha).IsPath := hp.1.takeUntil ha
  have hb_take : b ∈ (p.takeUntil a ha).support := hba (p.takeUntil a ha) htake_path
  by_contra hne
  have hspec := p.take_spec ha
  have hnodup := hp.1.support_nodup
  rw [← hspec, Walk.support_append] at hnodup
  have hb_in_tail : b ∈ (p.dropUntil a ha).support.tail := by
    cases hq : p.dropUntil a ha with
    | nil => exact (hne rfl).elim
    | @cons x y z hxy q' =>
      simp [Walk.support_cons]
  have hdisj := List.nodup_append.mp hnodup
  exact hdisj.2.2 b hb_take b hb_in_tail rfl

/-- The vertex set enclosed by cluster `c` under assignment `assign : V → C`: all vertices mapped
to `c` or a descendant of `c` (`main.tex:157`). -/
def clusterVertices {V : Type*} (T : ClusterTree C) (assign : V → C) (c : C) : Set V :=
  {v : V | T.IsDescendant c (assign v)}

/-- Membership characterization for `ClusterTree.clusterVertices`. -/
@[simp]
theorem mem_clusterVertices_iff {V : Type*} {T : ClusterTree C} {assign : V → C} {c : C}
    {v : V} : v ∈ T.clusterVertices assign c ↔ T.IsDescendant c (assign v) :=
  Iff.rfl

/-- Descendant clusters enclose a subset of vertices of their ancestors. -/
theorem clusterVertices_mono {V : Type*} {T : ClusterTree C} {assign : V → C} {c₁ c₂ : C}
    (h : T.IsDescendant c₁ c₂) :
    T.clusterVertices assign c₂ ⊆ T.clusterVertices assign c₁ :=
  fun _ hv ↦ h.trans hv

end ClusterTree

variable {V C : Type*}

/-- A **clustered-planar drawing** of `(G, T, assign)` (`main.tex:152-160`) consists of a planar
drawing `(ν, γ)` of `G` and pairwise disjoint Jordan curves `border c` for each cluster `c : C`
such that:
1. each region `TauCeti.jordanInside (border c)` encloses exactly the vertices in
   `T.clusterVertices assign c` (with no vertex on `border c`), and
2. `border c` crosses each edge with one endpoint inside and one outside `c` **exactly once**, and
   is disjoint from every edge with both endpoints inside or both outside `c`. -/
def IsClusteredPlanarDrawing (G : SimpleGraph V) (T : ClusterTree C) (assign : V → C)
    (ν : V → ℂ) (γ : ∀ ⦃u v : V⦄, G.Adj u v → _root_.Path (ν u) (ν v))
    (border : C → Set ℂ) : Prop :=
  G.IsPlanarDrawing ν γ ∧
    (∀ c : C, TauCeti.IsJordanCurve (border c)) ∧
    (∀ c₁ c₂ : C, c₁ ≠ c₂ → Disjoint (border c₁) (border c₂)) ∧
    (∀ c : C, ∀ v : V, ν v ∉ border c) ∧
    (∀ c : C, ∀ v : V,
      ν v ∈ TauCeti.jordanInside (border c) ↔ v ∈ T.clusterVertices assign c) ∧
    (∀ c : C, ∀ ⦃u v : V⦄ (h : G.Adj u v),
      (u ∈ T.clusterVertices assign c ↔ v ∈ T.clusterVertices assign c) →
        Disjoint (Set.range (γ h)) (border c)) ∧
    (∀ c : C, ∀ ⦃u v : V⦄ (h : G.Adj u v),
      ¬ (u ∈ T.clusterVertices assign c ↔ v ∈ T.clusterVertices assign c) →
        ∃! t : unitInterval, γ h t ∈ border c)

/-- Underlying planar drawing of a clustered-planar drawing. -/
theorem IsClusteredPlanarDrawing.isPlanarDrawing {G : SimpleGraph V} {T : ClusterTree C}
    {assign : V → C} {ν : V → ℂ} {γ : ∀ ⦃u v : V⦄, G.Adj u v → _root_.Path (ν u) (ν v)}
    {border : C → Set ℂ} (hD : IsClusteredPlanarDrawing G T assign ν γ border) :
    G.IsPlanarDrawing ν γ :=
  hD.1

/-- **Problem Clustered Planarity** (`main.tex:152-160`): does `(G, T, assign)` admit a
clustered-planar drawing? -/
def IsClusteredPlanar (G : SimpleGraph V) (T : ClusterTree C) (assign : V → C) : Prop :=
  ∃ (ν : V → ℂ) (γ : ∀ ⦃u v : V⦄, G.Adj u v → _root_.Path (ν u) (ν v))
    (border : C → Set ℂ), IsClusteredPlanarDrawing G T assign ν γ border

/-- Every clustered-planar graph is topologically planar. -/
theorem IsClusteredPlanar.isTopologicallyPlanar {G : SimpleGraph V} {T : ClusterTree C}
    {assign : V → C} (h : IsClusteredPlanar G T assign) : G.IsTopologicallyPlanar := by
  rcases h with ⟨ν, γ, border, hD⟩
  exact hD.isPlanarDrawing.isTopologicallyPlanar

/-- **Strict region nesting for clusters**: if `c₂` is a proper descendant of `c₁` in `T`,
`c₂` contains at least one vertex, and `c₁` contains a vertex outside `c₂`, then the border of
`c₁` strictly encloses the border of `c₂` in `ℂ`. -/
theorem IsClusteredPlanarDrawing.jordanStrictlyEncloses_of_isDescendant {G : SimpleGraph V}
    {T : ClusterTree C} {assign : V → C} {ν : V → ℂ}
    {γ : ∀ ⦃u v : V⦄, G.Adj u v → _root_.Path (ν u) (ν v)} {border : C → Set ℂ}
    (hD : IsClusteredPlanarDrawing G T assign ν γ border) {c₁ c₂ : C}
    (hdesc : T.IsDescendant c₁ c₂) (hne : c₁ ≠ c₂)
    {v : V} (hv : v ∈ T.clusterVertices assign c₂)
    {w : V} (hw₁ : w ∈ T.clusterVertices assign c₁) (hw₂ : w ∉ T.clusterVertices assign c₂) :
    TauCeti.JordanStrictlyEncloses (border c₂) (border c₁) := by
  have hJ₁ : TauCeti.IsJordanCurve (border c₁) := hD.2.1 c₁
  have hJ₂ : TauCeti.IsJordanCurve (border c₂) := hD.2.1 c₂
  have hdisj : Disjoint (border c₂) (border c₁) := hD.2.2.1 c₂ c₁ hne.symm
  rcases hJ₂.disjoint_trichotomy hJ₁ hdisj with h21 | h12 | hsep
  · exact h21
  · exfalso
    have hw_in1 : ν w ∈ TauCeti.jordanInside (border c₁) := (hD.2.2.2.2.1 c₁ w).mpr hw₁
    have hw_in2 : ν w ∈ TauCeti.jordanInside (border c₂) :=
      (h12.jordanInside_ssubset_jordanInside hJ₁ hJ₂).1 hw_in1
    exact hw₂ ((hD.2.2.2.2.1 c₂ w).mp hw_in2)
  · exfalso
    have hv_in2 : ν v ∈ TauCeti.jordanInside (border c₂) := (hD.2.2.2.2.1 c₂ v).mpr hv
    have hv_in1 : ν v ∈ TauCeti.jordanInside (border c₁) :=
      (hD.2.2.2.2.1 c₁ v).mpr (T.clusterVertices_mono hdesc hv)
    exact Set.disjoint_left.mp hsep (TauCeti.jordanInside_subset_filledHull _ hv_in2)
      (TauCeti.jordanInside_subset_filledHull _ hv_in1)

/-- Concrete 2-cluster rooted tree on `Bool` (`false` = root, `true` = child cluster). -/
def twoClusterTree : ClusterTree Bool where
  tree := completeGraph Bool
  isTree := by
    refine ⟨?_, ?_⟩
    · refine ⟨fun a b ↦ ?_⟩
      by_cases h : a = b
      · subst h; exact ⟨Walk.nil⟩
      · exact ⟨Walk.cons h Walk.nil⟩
    · intro v p hp
      have hlen := hp.three_le_length
      have hnodup : p.support.tail.Nodup := hp.support_nodup
      have hle : p.support.tail.length ≤ Fintype.card Bool := hnodup.length_le_card
      have hplen : p.support.tail.length = p.length := by
        simp [Walk.length_support]
      rw [Fintype.card_bool] at hle
      omega
  root := false

/-- Non-degenerate positive witness for Clustered Planarity: the 3-vertex path `0 — 1 — 2` with
nested clusters `{0, 1} ⊂ {0, 1, 2}` admits an explicit clustered-planar drawing with concentric
circular cluster borders `sphere 0 1` and `sphere 0 3`. -/
theorem isClusteredPlanar_pathGraph_three_two_clusters :
    IsClusteredPlanar (pathGraph 3) twoClusterTree ![true, true, false] := by
  let assign : Fin 3 → Bool := ![true, true, false]
  let ν : Fin 3 → ℂ := ![((-1 / 2 : ℝ) : ℂ), ((1 / 2 : ℝ) : ℂ), ((2 : ℝ) : ℂ)]
  let border : Bool → Set ℂ := fun b ↦ if b then Metric.sphere 0 1 else Metric.sphere 0 3
  have hdesc : ∀ c d : Bool, twoClusterTree.IsDescendant c d ↔ c = false ∨ c = d := by
    intro c d
    constructor
    · intro h
      by_cases hc : c = false
      · exact Or.inl hc
      · right
        have hct : c = true := by cases c <;> simp_all
        subst hct
        cases d with
        | false =>
          have hmem := h Walk.nil Walk.IsPath.nil
          simp [twoClusterTree] at hmem
        | true => rfl
    · rintro (rfl | rfl)
      · exact twoClusterTree.isDescendant_root d
      · exact twoClusterTree.isDescendant_refl c
  have hν_im : ∀ i : Fin 3, (ν i).im = 0 := by
    intro i; fin_cases i <;> simp [ν]
  have hν_inj : Injective ν := by
    intro a b hab
    have hre := congrArg Complex.re hab
    fin_cases a <;> fin_cases b <;> simp [ν] at hre ⊢ <;> norm_num at hre
  have hseg_re : ∀ (a b : Fin 3) (t : unitInterval),
      (_root_.Path.segment (ν a) (ν b) t).re =
        (1 - (t : ℝ)) * (ν a).re + (t : ℝ) * (ν b).re := fun a b t ↦ path_segment_re _ _ t
  have hseg_im : ∀ (a b : Fin 3) (t : unitInterval),
      (_root_.Path.segment (ν a) (ν b) t).im = 0 := fun a b t ↦ by
    rw [path_segment_im, hν_im, hν_im]; ring
  have hseg_norm : ∀ (a b : Fin 3) (t : unitInterval),
      ‖_root_.Path.segment (ν a) (ν b) t‖ =
        |(1 - (t : ℝ)) * (ν a).re + (t : ℝ) * (ν b).re| := by
    intro a b t
    have h : _root_.Path.segment (ν a) (ν b) t =
        (((1 - (t : ℝ)) * (ν a).re + (t : ℝ) * (ν b).re : ℝ) : ℂ) := by
      apply Complex.ext
      · rw [hseg_re, Complex.ofReal_re]
      · rw [hseg_im, Complex.ofReal_im]
    rw [h, Complex.norm_real, Real.norm_eq_abs]
  have hP : (pathGraph 3).IsPlanarDrawing ν
      (fun u v _ ↦ _root_.Path.segment (ν u) (ν v)) := by
    rw [isPlanarDrawing_iff]
    refine ⟨hν_inj, fun u v h ↦ _root_.Path.segment_injective_of_ne (hν_inj.ne h.ne),
      fun u v _ ↦ by rw [_root_.Path.range_segment, _root_.Path.range_segment, segment_symm],
      ?_, ?_⟩
    · intro u v h w ⟨t, ht, htw⟩
      have hre := congrArg Complex.re htw
      rw [hseg_re] at hre
      have ht0 : (0 : ℝ) < (t : ℝ) := ht.1
      have ht1 : (t : ℝ) < 1 := ht.2
      rw [pathGraph_adj] at h
      fin_cases u <;> fin_cases v <;> fin_cases w <;> simp [ν] at h hre <;> linarith
    · intro u v u' v' h h' hne
      rw [Set.disjoint_left]
      rintro z ⟨t, ht, rfl⟩ ⟨s, hs, hst⟩
      have hre := congrArg Complex.re hst
      rw [hseg_re, hseg_re] at hre
      have ht0 : (0 : ℝ) < (t : ℝ) := ht.1
      have ht1 : (t : ℝ) < 1 := ht.2
      have hs0 : (0 : ℝ) < (s : ℝ) := hs.1
      have hs1 : (s : ℝ) < 1 := hs.2
      rw [pathGraph_adj] at h h'
      fin_cases u <;> fin_cases v <;> fin_cases u' <;> fin_cases v' <;>
        simp [ν] at h h' hne hre <;> linarith
  refine ⟨ν, (fun u v _ ↦ _root_.Path.segment (ν u) (ν v)), border, hP, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro c
    cases c
    · exact TauCeti.isJordanCurve_sphere 0 (by norm_num)
    · exact TauCeti.isJordanCurve_sphere 0 (by norm_num)
  · intro c₁ c₂ hne
    cases c₁ <;> cases c₂
    · exact (hne rfl).elim
    · rw [Set.disjoint_left]
      intro z hz1 hz2
      simp only [border, Bool.false_eq_true, ↓reduceIte, Metric.mem_sphere,
        dist_zero_right] at hz1 hz2
      linarith
    · rw [Set.disjoint_left]
      intro z hz1 hz2
      simp only [border, Bool.false_eq_true, ↓reduceIte, Metric.mem_sphere,
        dist_zero_right] at hz1 hz2
      linarith
    · exact (hne rfl).elim
  · intro c v hv
    cases c <;> fin_cases v <;> simp [border, ν] at hv <;> norm_num at hv
  · intro c v
    rw [ClusterTree.mem_clusterVertices_iff, hdesc]
    cases c with
    | false =>
      simp only [border, Bool.false_eq_true, ↓reduceIte,
        TauCeti.jordanInside_sphere 0 (by norm_num : (0 : ℝ) ≤ 3), Metric.mem_ball,
        dist_zero_right, true_or, iff_true]
      fin_cases v <;> simp [ν] <;> norm_num
    | true =>
      simp only [border, ↓reduceIte,
        TauCeti.jordanInside_sphere 0 (by norm_num : (0 : ℝ) ≤ 1), Metric.mem_ball,
        dist_zero_right]
      fin_cases v <;> simp [ν] <;> norm_num
  · intro c u v h hsame
    rw [Set.disjoint_left]
    rintro _ ⟨t, rfl⟩ hmem
    have ht0 : (0 : ℝ) ≤ (t : ℝ) := t.2.1
    have ht1 : (t : ℝ) ≤ 1 := t.2.2
    have hν0 : (ν 0).re = -1 / 2 := by simp [ν]
    have hν1 : (ν 1).re = 1 / 2 := by simp [ν]
    have hν2 : (ν 2).re = 2 := by simp [ν]
    rw [pathGraph_adj] at h
    cases c with
    | false =>
      simp only [border, Bool.false_eq_true, ↓reduceIte, Metric.mem_sphere, dist_zero_right,
        hseg_norm] at hmem
      fin_cases u <;> fin_cases v
      all_goals try exact absurd h (by decide)
      all_goals
        rcases (abs_eq (by norm_num : (0 : ℝ) ≤ 3)).mp hmem with habs | habs
        all_goals simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, hν0, hν1, hν2] at habs
        all_goals linarith
    | true =>
      simp only [ClusterTree.mem_clusterVertices_iff, hdesc, Bool.true_eq_false, false_or] at hsame
      simp only [border, ↓reduceIte, Metric.mem_sphere, dist_zero_right, hseg_norm] at hmem
      fin_cases u <;> fin_cases v
      all_goals try exact absurd h (by decide)
      all_goals try (exfalso; revert hsame; decide)
      all_goals
        rcases (abs_eq (by norm_num : (0 : ℝ) ≤ 1)).mp hmem with habs | habs
        all_goals simp only [Fin.zero_eta, Fin.mk_one, hν0, hν1] at habs
        all_goals linarith
  · intro c u v h hdiff
    rw [pathGraph_adj] at h
    cases c with
    | false =>
      exfalso
      apply hdiff
      simp [ClusterTree.mem_clusterVertices_iff, hdesc]
    | true =>
      simp only [ClusterTree.mem_clusterVertices_iff, hdesc, Bool.true_eq_false, false_or] at hdiff
      fin_cases u <;> fin_cases v
      all_goals try exact absurd h (by decide)
      all_goals try (exfalso; apply hdiff; decide)
      · have hν1 : (ν 1).re = 1 / 2 := by simp [ν]
        have hν2 : (ν 2).re = 2 := by simp [ν]
        refine ⟨⟨1 / 3, by norm_num, by norm_num⟩, ?_, ?_⟩
        · simp only [border, ↓reduceIte, Metric.mem_sphere, dist_zero_right]
          rw [hseg_norm]
          change |(1 - (1 / 3 : ℝ)) * (ν 1).re + (1 / 3 : ℝ) * (ν 2).re| = 1
          rw [hν1, hν2]
          norm_num
        · intro t ht
          simp only [border, ↓reduceIte, Metric.mem_sphere, dist_zero_right] at ht
          rw [hseg_norm] at ht
          change |(1 - (t : ℝ)) * (ν 1).re + (t : ℝ) * (ν 2).re| = 1 at ht
          rw [hν1, hν2] at ht
          have ht0 : (0 : ℝ) ≤ (t : ℝ) := t.2.1
          have ht1 : (t : ℝ) ≤ 1 := t.2.2
          apply Subtype.ext
          change (t : ℝ) = 1 / 3
          rcases (abs_eq (by norm_num : (0 : ℝ) ≤ 1)).mp ht with hpos | hneg <;> linarith
      · have hν1 : (ν 1).re = 1 / 2 := by simp [ν]
        have hν2 : (ν 2).re = 2 := by simp [ν]
        refine ⟨⟨2 / 3, by norm_num, by norm_num⟩, ?_, ?_⟩
        · simp only [border, ↓reduceIte, Metric.mem_sphere, dist_zero_right]
          rw [hseg_norm]
          change |(1 - (2 / 3 : ℝ)) * (ν 2).re + (2 / 3 : ℝ) * (ν 1).re| = 1
          rw [hν1, hν2]
          norm_num
        · intro t ht
          simp only [border, ↓reduceIte, Metric.mem_sphere, dist_zero_right] at ht
          rw [hseg_norm] at ht
          change |(1 - (t : ℝ)) * (ν 2).re + (t : ℝ) * (ν 1).re| = 1 at ht
          rw [hν1, hν2] at ht
          have ht0 : (0 : ℝ) ≤ (t : ℝ) := t.2.1
          have ht1 : (t : ℝ) ≤ 1 := t.2.2
          apply Subtype.ext
          change (t : ℝ) = 2 / 3
          rcases (abs_eq (by norm_num : (0 : ℝ) ≤ 1)).mp ht with hpos | hneg <;> linarith

/-- Non-degenerate negative witness for Clustered Planarity: `K₅` admits no clustered-planar
drawing for any cluster tree and cluster assignment. -/
theorem not_isClusteredPlanar_completeGraph_fin_five (T : ClusterTree C)
    (assign : Fin 5 → C) : ¬ IsClusteredPlanar (completeGraph (Fin 5)) T assign := fun h ↦
  not_isTopologicallyPlanar_completeGraph_fin5 h.isTopologicallyPlanar

end ClusteredPlanarity

/-! ### 4. Simultaneous Embedding with Fixed Edges (`main.tex:162-166`, `main.tex:236-240`) -/

section SEFE

variable {V : Type*}

/-- A **SEFE drawing** of `(G₁, G₂)` (`main.tex:162-166`) consists of planar drawings `(ν, γ₁)` of
`G₁` and `(ν, γ₂)` of `G₂` on the same vertex placement `ν` that agree identically on every shared
edge of `G₁ ⊓ G₂`. -/
def IsSEFEDrawing (G₁ G₂ : SimpleGraph V) (ν : V → ℂ)
    (γ₁ : ∀ ⦃u v : V⦄, G₁.Adj u v → _root_.Path (ν u) (ν v))
    (γ₂ : ∀ ⦃u v : V⦄, G₂.Adj u v → _root_.Path (ν u) (ν v)) : Prop :=
  G₁.IsPlanarDrawing ν γ₁ ∧
    G₂.IsPlanarDrawing ν γ₂ ∧
    ∀ ⦃u v : V⦄ (h₁ : G₁.Adj u v) (h₂ : G₂.Adj u v), γ₁ h₁ = γ₂ h₂

/-- **Problem SEFE** (`main.tex:162-166`): do `G₁` and `G₂` admit planar drawings inducing the same
drawing on their shared graph `G₁ ⊓ G₂`? -/
def IsSEFE (G₁ G₂ : SimpleGraph V) : Prop :=
  ∃ (ν : V → ℂ) (γ₁ : ∀ ⦃u v : V⦄, G₁.Adj u v → _root_.Path (ν u) (ν v))
    (γ₂ : ∀ ⦃u v : V⦄, G₂.Adj u v → _root_.Path (ν u) (ν v)),
    IsSEFEDrawing G₁ G₂ ν γ₁ γ₂

/-- **Problem Connected SEFE** (`main.tex:239`): SEFE restricted to instances whose shared graph
`G₁ ⊓ G₂` is connected. -/
def IsConnectedSEFE (G₁ G₂ : SimpleGraph V) : Prop :=
  (G₁ ⊓ G₂).Connected ∧ IsSEFE G₁ G₂

/-- Symmetry of SEFE in the two input graphs. -/
theorem IsSEFE.symm {G₁ G₂ : SimpleGraph V} (h : IsSEFE G₁ G₂) : IsSEFE G₂ G₁ := by
  rcases h with ⟨ν, γ₁, γ₂, h1, h2, hagree⟩
  exact ⟨ν, γ₂, γ₁, h2, h1, fun _ _ h₂ h₁ ↦ (hagree h₁ h₂).symm⟩

/-- Both input graphs of a SEFE yes-instance are topologically planar. -/
theorem IsSEFE.isTopologicallyPlanar_left {G₁ G₂ : SimpleGraph V} (h : IsSEFE G₁ G₂) :
    G₁.IsTopologicallyPlanar := by
  rcases h with ⟨ν, γ₁, _, h1, _, _⟩
  exact h1.isTopologicallyPlanar

/-- The second input graph of a SEFE yes-instance is topologically planar. -/
theorem IsSEFE.isTopologicallyPlanar_right {G₁ G₂ : SimpleGraph V} (h : IsSEFE G₁ G₂) :
    G₂.IsTopologicallyPlanar :=
  h.symm.isTopologicallyPlanar_left

/-- The shared graph `G₁ ⊓ G₂` of a SEFE yes-instance is topologically planar. -/
theorem IsSEFE.isTopologicallyPlanar_inf {G₁ G₂ : SimpleGraph V} (h : IsSEFE G₁ G₂) :
    (G₁ ⊓ G₂).IsTopologicallyPlanar := by
  rcases h with ⟨ν, γ₁, _, h1, _, _⟩
  rw [isPlanarDrawing_iff] at h1
  rw [isTopologicallyPlanar_iff]
  refine ⟨ν, fun u v huv ↦ γ₁ huv.1, ?_⟩
  rw [isPlanarDrawing_iff]
  exact ⟨h1.1, fun u v huv ↦ h1.2.1 huv.1, fun u v huv ↦ h1.2.2.1 huv.1,
    fun u v huv w ↦ h1.2.2.2.1 huv.1 w, fun u v u' v' huv huv' hne ↦
      h1.2.2.2.2 huv.1 huv'.1 hne⟩

/-- If the union graph `G₁ ⊔ G₂` is topologically planar, then `(G₁, G₂)` is a SEFE
yes-instance. -/
theorem isSEFE_of_sup_isTopologicallyPlanar {G₁ G₂ : SimpleGraph V}
    (h : (G₁ ⊔ G₂).IsTopologicallyPlanar) : IsSEFE G₁ G₂ := by
  rw [isTopologicallyPlanar_iff] at h
  rcases h with ⟨ν, γ, hD⟩
  rw [isPlanarDrawing_iff] at hD
  refine ⟨ν, fun u v h1 ↦ γ (Or.inl h1), fun u v h2 ↦ γ (Or.inr h2), ?_, ?_, fun _ _ _ _ ↦ rfl⟩
  · rw [isPlanarDrawing_iff]
    exact ⟨hD.1, fun u v h1 ↦ hD.2.1 (Or.inl h1), fun u v h1 ↦ hD.2.2.1 (Or.inl h1),
      fun u v h1 w ↦ hD.2.2.2.1 (Or.inl h1) w,
      fun u v u' v' h1 h1' hne ↦ hD.2.2.2.2 (Or.inl h1) (Or.inl h1') hne⟩
  · rw [isPlanarDrawing_iff]
    exact ⟨hD.1, fun u v h2 ↦ hD.2.1 (Or.inr h2), fun u v h2 ↦ hD.2.2.1 (Or.inr h2),
      fun u v h2 w ↦ hD.2.2.2.1 (Or.inr h2) w,
      fun u v u' v' h2 h2' hne ↦ hD.2.2.2.2 (Or.inr h2) (Or.inr h2') hne⟩

private noncomputable def sefeVert : Fin 5 → ℂ
  | 0 => (-2 : ℂ)
  | 1 => 2 * Complex.I
  | 2 => (2 : ℂ)
  | 3 => Complex.I
  | 4 => -Complex.I

private lemma sefeVert_injective : Injective sefeVert := by
  intro a b hab
  have hre := congrArg Complex.re hab
  have him := congrArg Complex.im hab
  fin_cases a <;> fin_cases b
  all_goals first
    | rfl
    | (exfalso
       simp only [sefeVert, Complex.re_ofNat, Complex.im_ofNat, Complex.neg_re, Complex.neg_im,
         Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im] at hre him
       linarith)

private noncomputable def sefeBent14 : _root_.Path (sefeVert 1) (sefeVert 4) :=
  (_root_.Path.segment (sefeVert 1) (3 : ℂ)).trans (_root_.Path.segment (3 : ℂ) (sefeVert 4))

private lemma sefeBent14_injective : Injective sefeBent14 := by
  intro s t hst
  change ((_root_.Path.segment (2 * Complex.I) 3).trans
    (_root_.Path.segment 3 (-Complex.I))) s =
    ((_root_.Path.segment (2 * Complex.I) 3).trans
      (_root_.Path.segment 3 (-Complex.I))) t at hst
  have hre := congrArg Complex.re hst
  have him := congrArg Complex.im hst
  simp only [_root_.Path.trans_apply] at hre him
  split_ifs at hre him with hs ht ht
  · apply Subtype.ext
    rw [path_segment_re, path_segment_re] at hre
    simp at hre
    linarith
  · exfalso
    rw [path_segment_im, path_segment_im] at him
    simp at him
    have hs1 : (s : ℝ) ≤ 1 / 2 := hs
    have ht1 : ¬ (t : ℝ) ≤ 1 / 2 := ht
    linarith
  · exfalso
    rw [path_segment_im, path_segment_im] at him
    simp at him
    have hs1 : ¬ (s : ℝ) ≤ 1 / 2 := hs
    have ht1 : (t : ℝ) ≤ 1 / 2 := ht
    linarith
  · apply Subtype.ext
    rw [path_segment_re, path_segment_re] at hre
    simp at hre
    linarith

private lemma sefeBent14_coords (t : unitInterval) (ht : t ∈ Set.Ioo (0 : unitInterval) 1) :
    (0 < (sefeBent14 t).re ∧ 2 < (sefeBent14 t).re + (sefeBent14 t).im ∧ 0 ≤ (sefeBent14 t).im) ∨
      (0 < (sefeBent14 t).re ∧ 2 < (sefeBent14 t).re - 2 * (sefeBent14 t).im ∧
        (sefeBent14 t).im < 0) := by
  have ht0 : (0 : ℝ) < (t : ℝ) := ht.1
  have ht1 : (t : ℝ) < 1 := ht.2
  change ((_root_.Path.segment (2 * Complex.I) 3).trans
    (_root_.Path.segment 3 (-Complex.I))) t |> fun z ↦
      (0 < z.re ∧ 2 < z.re + z.im ∧ 0 ≤ z.im) ∨ (0 < z.re ∧ 2 < z.re - 2 * z.im ∧ z.im < 0)
  simp only [_root_.Path.trans_apply]
  split_ifs with hhalf
  · left
    rw [path_segment_re, path_segment_im]
    simp only [Complex.mul_re, Complex.I_re, Complex.I_im, Complex.re_ofNat, Complex.im_ofNat,
      Complex.mul_im]
    have hle : (t : ℝ) ≤ 1 / 2 := hhalf
    constructor <;> [linarith; constructor <;> linarith]
  · right
    rw [path_segment_re, path_segment_im]
    simp only [Complex.re_ofNat, Complex.im_ofNat, Complex.neg_re, Complex.I_re, Complex.neg_im,
      Complex.I_im]
    have hgt : (1 / 2 : ℝ) < (t : ℝ) := not_le.mp hhalf
    constructor <;> [linarith; constructor <;> linarith]

private noncomputable def sefeEdgePath (u v : Fin 5) : _root_.Path (sefeVert u) (sefeVert v) :=
  if h14 : u = 1 ∧ v = 4 then
    sefeBent14.cast (by rw [h14.1]) (by rw [h14.2])
  else if h41 : u = 4 ∧ v = 1 then
    sefeBent14.symm.cast (by rw [h41.1]) (by rw [h41.2])
  else
    _root_.Path.segment (sefeVert u) (sefeVert v)

private lemma sefeEdgePath_injective {u v : Fin 5} (hne : u ≠ v) :
    Injective (sefeEdgePath u v) := by
  unfold sefeEdgePath
  split_ifs with h14 h41
  · intro s t hst; exact sefeBent14_injective hst
  · intro s t hst
    have h := sefeBent14_injective hst
    exact unitInterval.symm_involutive.injective h
  · exact _root_.Path.segment_injective_of_ne (sefeVert_injective.ne hne)

private lemma sefeEdgePath_range_symm (u v : Fin 5) :
    Set.range (sefeEdgePath v u) = Set.range (sefeEdgePath u v) := by
  fin_cases u <;> fin_cases v <;>
    simp [sefeEdgePath, _root_.Path.range_segment, segment_symm]

private lemma sefeEdgePath_vertex_notMem {u v w : Fin 5} (hne : u ≠ v) :
    sefeVert w ∉ sefeEdgePath u v '' Set.Ioo (0 : unitInterval) 1 := by
  rintro ⟨t, ht, htw⟩
  have ht0 : (0 : ℝ) < (t : ℝ) := ht.1
  have ht1 : (t : ℝ) < 1 := ht.2
  by_cases h14 : (u = 1 ∧ v = 4) ∨ (u = 4 ∧ v = 1)
  · rcases h14 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · have hc := sefeBent14_coords t ht
      change sefeBent14 t = sefeVert w at htw
      rw [htw] at hc
      fin_cases w
      all_goals
        simp only [sefeVert, Complex.re_ofNat, Complex.im_ofNat, Complex.neg_re, Complex.neg_im,
          Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im] at hc
        rcases hc with ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ <;> linarith
    · have ht' : unitInterval.symm t ∈ Set.Ioo (0 : unitInterval) 1 := by
        refine ⟨?_, ?_⟩
        · change (0 : ℝ) < 1 - (t : ℝ); linarith
        · change (1 : ℝ) - (t : ℝ) < 1; linarith
      have hc := sefeBent14_coords (unitInterval.symm t) ht'
      change sefeBent14 (unitInterval.symm t) = sefeVert w at htw
      rw [htw] at hc
      fin_cases w
      all_goals
        simp only [sefeVert, Complex.re_ofNat, Complex.im_ofNat, Complex.neg_re, Complex.neg_im,
          Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im] at hc
        rcases hc with ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ <;> linarith
  · have hseg : sefeEdgePath u v t = _root_.Path.segment (sefeVert u) (sefeVert v) t := by
      unfold sefeEdgePath
      split_ifs with h1 h2
      · exact (h14 (Or.inl h1)).elim
      · exact (h14 (Or.inr h2)).elim
      · rfl
    rw [hseg] at htw
    have hre := congrArg Complex.re htw
    have him := congrArg Complex.im htw
    rw [path_segment_re] at hre
    rw [path_segment_im] at him
    set x : ℝ := (t : ℝ)
    fin_cases u <;> fin_cases v <;> fin_cases w <;>
      simp [sefeVert] at hne h14 hre him <;> linarith

private lemma sefeSeg_disjoint_ordered {a b c d : Fin 5} (hab : a < b) (hcd : c < d)
    (hord : a < c ∨ (a = c ∧ b < d))
    (ha14 : ¬ (a = 1 ∧ b = 4)) (hc14 : ¬ (c = 1 ∧ d = 4))
    (hno : ¬ (a = 0 ∧ b = 2 ∧ c = 3 ∧ d = 4)) :
    Disjoint (_root_.Path.segment (sefeVert a) (sefeVert b) '' Set.Ioo (0 : unitInterval) 1)
      (_root_.Path.segment (sefeVert c) (sefeVert d) '' Set.Ioo (0 : unitInterval) 1) := by
  rw [Set.disjoint_left]
  rintro _ ⟨t, ht, rfl⟩ ⟨s, hs, hst⟩
  have ht0 : (0 : ℝ) < (t : ℝ) := ht.1
  have ht1 : (t : ℝ) < 1 := ht.2
  have hs0 : (0 : ℝ) < (s : ℝ) := hs.1
  have hs1 : (s : ℝ) < 1 := hs.2
  have hre := congrArg Complex.re hst
  have him := congrArg Complex.im hst
  rw [path_segment_re, path_segment_re] at hre
  rw [path_segment_im, path_segment_im] at him
  set xt : ℝ := (t : ℝ)
  set xs : ℝ := (s : ℝ)
  fin_cases a <;> fin_cases b
  all_goals try exact absurd hab (by decide)
  all_goals try exact absurd ha14 (by decide)
  all_goals fin_cases c <;> fin_cases d
  all_goals first
    | exact absurd hcd (by decide)
    | exact absurd hord (by decide)
    | exact absurd hc14 (by decide)
    | exact absurd hno (by decide)
    | (simp [sefeVert] at hre him; linarith)

private lemma unitInterval_symm_mem_Ioo {t : unitInterval}
    (ht : t ∈ Set.Ioo (0 : unitInterval) 1) :
    unitInterval.symm t ∈ Set.Ioo (0 : unitInterval) 1 := by
  have ht0 : (0 : ℝ) < (t : ℝ) := ht.1
  have ht1 : (t : ℝ) < 1 := ht.2
  exact ⟨by change (0 : ℝ) < 1 - (t : ℝ); linarith,
    by change (1 : ℝ) - (t : ℝ) < 1; linarith⟩

private lemma sefeSeg_image_Ioo_symm (a b : Fin 5) :
    _root_.Path.segment (sefeVert b) (sefeVert a) '' Set.Ioo (0 : unitInterval) 1 =
      _root_.Path.segment (sefeVert a) (sefeVert b) '' Set.Ioo (0 : unitInterval) 1 := by
  ext z
  constructor <;> rintro ⟨t, ht, rfl⟩
  · refine ⟨unitInterval.symm t, unitInterval_symm_mem_Ioo ht, ?_⟩
    rw [← _root_.Path.segment_symm]; simp
  · refine ⟨unitInterval.symm t, unitInterval_symm_mem_Ioo ht, ?_⟩
    rw [← _root_.Path.segment_symm]; simp

private lemma sefeEdgePath_disjoint_Ioo {u v u' v' : Fin 5} (hne : u ≠ v) (hne' : u' ≠ v')
    (hdiff : s(u, v) ≠ s(u', v'))
    (hno_cross : ¬ ((s(u, v) = s(0, 2) ∧ s(u', v') = s(3, 4)) ∨
      (s(u, v) = s(3, 4) ∧ s(u', v') = s(0, 2)))) :
    Disjoint (sefeEdgePath u v '' Set.Ioo (0 : unitInterval) 1)
      (sefeEdgePath u' v' '' Set.Ioo (0 : unitInterval) 1) := by
  have hbent_disj : ∀ (a b : Fin 5) (r : unitInterval) (q : unitInterval),
      a ≠ b → s(a, b) ≠ s(1, 4) → r ∈ Set.Ioo (0 : unitInterval) 1 →
      q ∈ Set.Ioo (0 : unitInterval) 1 →
      sefeBent14 q ≠ _root_.Path.segment (sefeVert a) (sefeVert b) r := by
    intro a b r q hab hne14 hr hq heq
    have hc := sefeBent14_coords q hq
    have hr0 : (0 : ℝ) < (r : ℝ) := hr.1
    have hr1 : (r : ℝ) < 1 := hr.2
    have hre : (sefeBent14 q).re = (1 - (r : ℝ)) * (sefeVert a).re + (r : ℝ) * (sefeVert b).re := by
      rw [heq, path_segment_re]
    have him : (sefeBent14 q).im = (1 - (r : ℝ)) * (sefeVert a).im + (r : ℝ) * (sefeVert b).im := by
      rw [heq, path_segment_im]
    rw [hre, him] at hc
    set xr : ℝ := (r : ℝ)
    rcases hc with ⟨hc1, hc2, hc3⟩ | ⟨hc1, hc2, hc3⟩
    · fin_cases a <;> fin_cases b <;> simp [sefeVert] at hab hne14 hc1 hc2 hc3 <;> linarith
    · fin_cases a <;> fin_cases b <;> simp [sefeVert] at hab hne14 hc1 hc2 hc3 <;> linarith
  by_cases h1 : s(u, v) = s(1, 4)
  · rw [Set.disjoint_left]
    rintro _ ⟨t, ht, rfl⟩ ⟨s, hs, hst⟩
    have h2 : s(u', v') ≠ s(1, 4) := fun h ↦ hdiff (h1.trans h.symm)
    have hseg' : sefeEdgePath u' v' s = _root_.Path.segment (sefeVert u') (sefeVert v') s := by
      unfold sefeEdgePath
      split_ifs with ha hb
      · exfalso; apply h2; rw [ha.1, ha.2]
      · exfalso; apply h2; rw [hb.1, hb.2, Sym2.eq_swap]
      · rfl
    rw [hseg'] at hst
    rcases Sym2.eq_iff.mp h1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact hbent_disj u' v' s t hne' h2 hs ht hst.symm
    · exact hbent_disj u' v' s (unitInterval.symm t) hne' h2 hs (unitInterval_symm_mem_Ioo ht)
        hst.symm
  · by_cases h2 : s(u', v') = s(1, 4)
    · rw [Set.disjoint_left]
      rintro _ ⟨t, ht, rfl⟩ ⟨s, hs, hst⟩
      have hseg : sefeEdgePath u v t = _root_.Path.segment (sefeVert u) (sefeVert v) t := by
        unfold sefeEdgePath
        split_ifs with ha hb
        · exfalso; apply h1; rw [ha.1, ha.2]
        · exfalso; apply h1; rw [hb.1, hb.2, Sym2.eq_swap]
        · rfl
      rw [hseg] at hst
      rcases Sym2.eq_iff.mp h2 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact hbent_disj u v t s hne h1 ht hs hst
      · exact hbent_disj u v t (unitInterval.symm s) hne h1 ht (unitInterval_symm_mem_Ioo hs) hst
    · have hseg_eq : ∀ (x y : Fin 5), s(x, y) ≠ s(1, 4) →
          sefeEdgePath x y '' Set.Ioo (0 : unitInterval) 1 =
            _root_.Path.segment (sefeVert x) (sefeVert y) '' Set.Ioo (0 : unitInterval) 1 := by
        intro x y hxy
        ext z
        constructor <;> rintro ⟨r, hr, rfl⟩ <;> refine ⟨r, hr, ?_⟩ <;>
          (unfold sefeEdgePath; split_ifs with ha hb
           · exfalso; apply hxy; rw [ha.1, ha.2]
           · exfalso; apply hxy; rw [hb.1, hb.2, Sym2.eq_swap]
           · rfl)
      rw [hseg_eq u v h1, hseg_eq u' v' h2]
      let a := min u v; let b := max u v
      let c := min u' v'; let d := max u' v'
      have hab : a < b := min_lt_max.mpr hne
      have hcd : c < d := min_lt_max.mpr hne'
      have hsab : s(a, b) = s(u, v) := by
        rcases lt_or_gt_of_ne hne with hlt | hgt
        · simp [a, b, min_eq_left hlt.le, max_eq_right hlt.le]
        · simp [a, b, min_eq_right hgt.le, max_eq_left hgt.le, Sym2.eq_swap]
      have hscd : s(c, d) = s(u', v') := by
        rcases lt_or_gt_of_ne hne' with hlt | hgt
        · simp [c, d, min_eq_left hlt.le, max_eq_right hlt.le]
        · simp [c, d, min_eq_right hgt.le, max_eq_left hgt.le, Sym2.eq_swap]
      have him1 : _root_.Path.segment (sefeVert u) (sefeVert v) '' Set.Ioo (0 : unitInterval) 1 =
          _root_.Path.segment (sefeVert a) (sefeVert b) '' Set.Ioo (0 : unitInterval) 1 := by
        rcases lt_or_gt_of_ne hne with hlt | hgt
        · simp [a, b, min_eq_left hlt.le, max_eq_right hlt.le]
        · have ha : a = v := min_eq_right hgt.le
          have hb : b = u := max_eq_left hgt.le
          rw [ha, hb]
          exact sefeSeg_image_Ioo_symm v u
      have him2 : _root_.Path.segment (sefeVert u') (sefeVert v') '' Set.Ioo (0 : unitInterval) 1 =
          _root_.Path.segment (sefeVert c) (sefeVert d) '' Set.Ioo (0 : unitInterval) 1 := by
        rcases lt_or_gt_of_ne hne' with hlt | hgt
        · simp [c, d, min_eq_left hlt.le, max_eq_right hlt.le]
        · have hc : c = v' := min_eq_right hgt.le
          have hd : d = u' := max_eq_left hgt.le
          rw [hc, hd]
          exact sefeSeg_image_Ioo_symm v' u'
      rw [him1, him2]
      have hne_ab_cd : (a, b) ≠ (c, d) := by
        intro heq
        rcases Prod.mk.inj heq with ⟨hac, hbd⟩
        exact hdiff (by rw [← hsab, ← hscd, hac, hbd])
      have ha14 : ¬ (a = 1 ∧ b = 4) := fun ⟨h₁, h₂⟩ ↦ h1 (by rw [← hsab, h₁, h₂])
      have hc14 : ¬ (c = 1 ∧ d = 4) := fun ⟨h₁, h₂⟩ ↦ h2 (by rw [← hscd, h₁, h₂])
      rcases lt_trichotomy a c with hac | hac | hca
      · exact sefeSeg_disjoint_ordered hab hcd (Or.inl hac) ha14 hc14
          (fun ⟨h₁, h₂, h₃, h₄⟩ ↦
            hno_cross (Or.inl ⟨by rw [← hsab, h₁, h₂], by rw [← hscd, h₃, h₄]⟩))
      · rcases lt_or_gt_of_ne (fun hbd ↦ hne_ab_cd (Prod.ext hac hbd)) with hbd | hdb
        · exact sefeSeg_disjoint_ordered hab hcd (Or.inr ⟨hac, hbd⟩) ha14 hc14
            (fun ⟨h₁, _, h₃, _⟩ ↦ by rw [hac, h₃] at h₁; exact absurd h₁ (by decide))
        · exact (sefeSeg_disjoint_ordered hcd hab (Or.inr ⟨hac.symm, hdb⟩) hc14 ha14
            (fun ⟨h₁, _, h₃, _⟩ ↦ by rw [← hac, h₃] at h₁; exact absurd h₁ (by decide))).symm
      · exact (sefeSeg_disjoint_ordered hcd hab (Or.inl hca) hc14 ha14
          (fun ⟨h₁, h₂, h₃, h₄⟩ ↦
            hno_cross (Or.inr ⟨by rw [← hsab, h₃, h₄], by rw [← hscd, h₁, h₂]⟩))).symm

/-- **Non-trivial separation between Connected SEFE and union-planarity**: there exist two graphs
`G₁, G₂` on `Fin 5` whose union `G₁ ⊔ G₂ = K₅` is non-planar, yet `(G₁, G₂)` is a Connected SEFE
yes-instance (`G₁ ⊓ G₂` is connected and both graphs admit planar drawings agreeing identically on
all 8 shared edges). -/
theorem exists_connectedSEFE_sup_not_isTopologicallyPlanar :
    ∃ G₁ G₂ : SimpleGraph (Fin 5),
      IsConnectedSEFE G₁ G₂ ∧ ¬ (G₁ ⊔ G₂).IsTopologicallyPlanar := by
  let G₁ : SimpleGraph (Fin 5) := (completeGraph (Fin 5)).deleteEdges {s(3, 4)}
  let G₂ : SimpleGraph (Fin 5) := (completeGraph (Fin 5)).deleteEdges {s(0, 2)}
  refine ⟨G₁, G₂, ⟨?_, ?_⟩, ?_⟩
  · refine ⟨fun u v ↦ ?_⟩
    have h01 : (G₁ ⊓ G₂).Adj 0 1 := by simp [G₁, G₂]
    have h12 : (G₁ ⊓ G₂).Adj 1 2 := by simp [G₁, G₂]
    have h03 : (G₁ ⊓ G₂).Adj 0 3 := by simp [G₁, G₂]
    have h04 : (G₁ ⊓ G₂).Adj 0 4 := by simp [G₁, G₂]
    have hreach0 : ∀ x : Fin 5, (G₁ ⊓ G₂).Reachable 0 x := by
      intro x
      fin_cases x
      · exact Reachable.refl 0
      · exact h01.reachable
      · exact h01.reachable.trans h12.reachable
      · exact h03.reachable
      · exact h04.reachable
    exact (hreach0 u).symm.trans (hreach0 v)
  · refine ⟨sefeVert, fun u v _ ↦ sefeEdgePath u v, fun u v _ ↦ sefeEdgePath u v, ?_, ?_,
      fun _ _ _ _ ↦ rfl⟩
    · rw [isPlanarDrawing_iff]
      refine ⟨sefeVert_injective, fun u v h ↦ sefeEdgePath_injective h.ne,
        fun u v _ ↦ sefeEdgePath_range_symm u v,
        fun u v h w ↦ sefeEdgePath_vertex_notMem h.ne,
        fun u v u' v' h h' hne ↦ sefeEdgePath_disjoint_Ioo h.ne h'.ne hne ?_⟩
      rintro (⟨_, h34⟩ | ⟨h34, _⟩)
      · exact h'.2 ⟨Set.mem_singleton_iff.mpr h34, h'.ne⟩
      · exact h.2 ⟨Set.mem_singleton_iff.mpr h34, h.ne⟩
    · rw [isPlanarDrawing_iff]
      refine ⟨sefeVert_injective, fun u v h ↦ sefeEdgePath_injective h.ne,
        fun u v _ ↦ sefeEdgePath_range_symm u v,
        fun u v h w ↦ sefeEdgePath_vertex_notMem h.ne,
        fun u v u' v' h h' hne ↦ sefeEdgePath_disjoint_Ioo h.ne h'.ne hne ?_⟩
      rintro (⟨h02, _⟩ | ⟨_, h02⟩)
      · exact h.2 ⟨Set.mem_singleton_iff.mpr h02, h.ne⟩
      · exact h'.2 ⟨Set.mem_singleton_iff.mpr h02, h'.ne⟩
  · have hsup : G₁ ⊔ G₂ = completeGraph (Fin 5) := by
      ext u v
      simp only [G₁, G₂, sup_adj, deleteEdges_adj, top_adj, Set.mem_singleton_iff]
      constructor
      · rintro (⟨hne, _⟩ | ⟨hne, _⟩) <;> exact hne
      · intro hne
        by_cases h34 : s(u, v) = s(3, 4)
        · right
          refine ⟨hne, fun h02 ↦ ?_⟩
          rw [h34] at h02
          simp at h02
        · exact Or.inl ⟨hne, h34⟩
    rw [hsup]
    exact not_isTopologicallyPlanar_completeGraph_fin5

end SEFE

end Papers.arxiv_2310_20632
