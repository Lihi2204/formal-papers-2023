module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Anastasis Kratsios, Ruiyang Hong, Haitz
   Sáez de Ocáriz Borde, "Capacity Bounds for Hyperbolic Neural Network Representations of
   Latent Tree Structures", arXiv:2308.09250 (v1), https://arxiv.org/abs/2308.09250. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.GroupTheory.HyperbolicProjectionHierarchy.TreeRealization
public import PaperLib.GroupTheory.HyperbolicProjectionHierarchy.UltrametricTree
public import PaperLib.Topology.MetricSpace.BiLipschitzDistortion
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.SetTheory.Cardinal.Basic

/-!
# Latent Tree Structures, Bi-Lipschitz Distortion, Aspect Ratio, and Weighted Realizations

This module formalizes finite weighted latent tree structures on pointclouds in Euclidean space,
their induced shortest-path metrics, combinatorial trees, vertex degrees and leaves, bi-Lipschitz
stretch/shrink bounds and distortion, Euclidean pointcloud aspect ratios, and weighted metric
$\mathbb{R}$-tree realizations with isometric vertex embeddings.

## Main declarations

- `Papers.arxiv_2308_09250.LatentTree`: weighted tree structure on a finite pointcloud in
  `EuclideanSpace ℝ (Fin n)` with symmetric positive edge weights.
- `Papers.arxiv_2308_09250.LatentTree.walkWeight`,
  `Papers.arxiv_2308_09250.LatentTree.uniquePath`,
  `Papers.arxiv_2308_09250.LatentTree.treeDist`,
  `Papers.arxiv_2308_09250.LatentTree.treeDist_eq_sInf_walks`,
  `Papers.arxiv_2308_09250.LatentTree.minEdgeWeight`: weighted walk lengths, unique paths,
  shortest-path tree metric, and minimum edge weight.
- `Papers.arxiv_2308_09250.TreeVertex`: metric space wrapper `(V, d_T)` for vertices of a latent
  tree.
- `Papers.arxiv_2308_09250.LatentTree.IsCombinatorial`,
  `Papers.arxiv_2308_09250.LatentTree.treeDist_eq_simpleGraph_dist`: unit-weight combinatorial
  trees and coincidence with `SimpleGraph.dist`.
- `Papers.arxiv_2308_09250.LatentTree.vertexDegree`,
  `Papers.arxiv_2308_09250.LatentTree.maxDegree`,
  `Papers.arxiv_2308_09250.LatentTree.IsLeaf`,
  `Papers.arxiv_2308_09250.LatentTree.leafCount`,
  `Papers.arxiv_2308_09250.LatentTree.three_le_card_of_two_le_maxDegree`,
  `Papers.arxiv_2308_09250.LatentTree.two_le_maxDegree_of_three_le_card`: degree and leaf
  invariants.
- `Papers.arxiv_2308_09250.LatentTree.HasBiLipschitzBounds`,
  `Papers.arxiv_2308_09250.LatentTree.shrinkConst`,
  `Papers.arxiv_2308_09250.LatentTree.stretchConst`,
  `Papers.arxiv_2308_09250.LatentTree.distortion`,
  `Papers.arxiv_2308_09250.LatentTree.isBiLipschitzDistortion_of_bounds`,
  `Papers.arxiv_2308_09250.LatentTree.AsymptoticallyIsometric`: bi-Lipschitz distortion,
  bridge to `Metric.IsBiLipschitzDistortion`, and asymptotic isometry.
- `Papers.arxiv_2308_09250.aspectRatio`, `Papers.arxiv_2308_09250.one_le_aspectRatio`:
  Euclidean pointcloud aspect ratio.
- `Papers.arxiv_2308_09250.ultrametricOverlap_min_le`,
  `Papers.arxiv_2308_09250.WeightedTreeRealization`,
  `Papers.arxiv_2308_09250.weightedTreeRealizationEmbed`,
  `Papers.arxiv_2308_09250.isometry_weightedTreeRealizationEmbed`,
  `Papers.arxiv_2308_09250.pointValency`: weighted $\mathbb{R}$-tree realization, isometric
  vertex embedding, and topological point valency.

## Source correspondence

- `main.tex`:
  - Section `s:Preliminaries__ss:LatentTrees`: latent tree structure, shortest-path distance
    $d_{\mathcal{T}}$, combinatorial trees, vertex degrees, and leaves.
  - Section `s:Preliminaries__ss:Representations`: bi-Lipschitz embedding bounds
    (`eq:epsilon_isometric_embedding`), stretch/shrink constants $\beta, \alpha$, and total
    distortion (`eq:distortion`).
  - Section `s:Proof__ss:UpperBound`: pointcloud aspect ratio $\mathrm{aspect}(V)$.
  - Section `s:Proof__ss:Details`: geometric realization $(X_{\mathcal{T}}, d_{X_{\mathcal{T}}})$,
    $\mathbb{R}$-tree structure, and isometric vertex embedding in Step 1 of
    `lem:ConstructionEmbeddingAtInfinity`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2308_09250

/-! ### Latent Tree Structures and Weighted Tree Metric -/

/-- A latent tree structure on a finite pointcloud `V ⊆ ℝ^n` is an acyclic connected simple
graph `adj` on `V` equipped with symmetric, strictly positive edge weights. -/
structure LatentTree {n : ℕ} (V : Finset (EuclideanSpace ℝ (Fin n))) where
  /-- Adjacency relation of the underlying tree graph on `V`. -/
  adj : SimpleGraph V
  /-- Witness that `adj` is a tree (connected and acyclic). -/
  isTree : adj.IsTree
  /-- Edge-weight function on pairs of vertices in `V`. -/
  weight : V → V → ℝ
  /-- Symmetry of edge weights. -/
  weight_symm : ∀ u v, weight u v = weight v u
  /-- Positivity of weights on edges of `adj`. -/
  weight_pos : ∀ {u v : V}, adj.Adj u v → 0 < weight u v

namespace LatentTree

section WalkAndDist

variable {n : ℕ} {V : Finset (EuclideanSpace ℝ (Fin n))} (T : LatentTree V)

/-- Total edge weight along a walk `p` in `T.adj`. -/
def walkWeight {u v : V} : T.adj.Walk u v → ℝ
  | .nil => 0
  | .cons (u := u) (v := w) _ q => T.weight u w + walkWeight q

/-- Definitional unfolding of `LatentTree.walkWeight` on the empty walk. -/
@[simp]
theorem walkWeight_nil (u : V) : T.walkWeight (.nil : T.adj.Walk u u) = 0 := rfl

/-- Definitional unfolding of `LatentTree.walkWeight` on a `cons` step. -/
@[simp]
theorem walkWeight_cons {u w v : V} (h : T.adj.Adj u w) (q : T.adj.Walk w v) :
    T.walkWeight (.cons h q) = T.weight u w + T.walkWeight q := rfl

/-- Every walk in `T.adj` has nonnegative total weight. -/
theorem walkWeight_nonneg {u v : V} (p : T.adj.Walk u v) : 0 ≤ T.walkWeight p := by
  induction p with
  | nil => exact le_rfl
  | cons h _ ih => exact add_nonneg (T.weight_pos h).le ih

/-- Every walk between distinct vertices in `T.adj` has strictly positive total weight. -/
theorem walkWeight_pos_of_ne {u v : V} (huv : u ≠ v) (p : T.adj.Walk u v) :
    0 < T.walkWeight p := by
  cases p with
  | nil => exact False.elim (huv rfl)
  | cons h q => exact add_pos_of_pos_of_nonneg (T.weight_pos h) (T.walkWeight_nonneg q)

/-- Additivity of `LatentTree.walkWeight` under walk concatenation. -/
@[simp]
theorem walkWeight_append {u w v : V} (p : T.adj.Walk u w) (q : T.adj.Walk w v) :
    T.walkWeight (p.append q) = T.walkWeight p + T.walkWeight q := by
  induction p with
  | nil => simp
  | cons h _ ih => simp [ih, add_assoc]

/-- Symmetry of `LatentTree.walkWeight` under walk reversal. -/
@[simp]
theorem walkWeight_reverse {u v : V} (p : T.adj.Walk u v) :
    T.walkWeight p.reverse = T.walkWeight p := by
  induction p with
  | nil => rfl
  | cons h _ ih =>
    rw [SimpleGraph.Walk.reverse_cons, walkWeight_append, ih, walkWeight_cons, walkWeight_nil,
      add_zero, T.weight_symm, add_comm, walkWeight_cons]

/-- Invariance of `LatentTree.walkWeight` under endpoint casting `SimpleGraph.Walk.copy`. -/
@[simp]
theorem walkWeight_copy {u v u' v' : V} (p : T.adj.Walk u v) (hu : u = u') (hv : v = v') :
    T.walkWeight (p.copy hu hv) = T.walkWeight p := by
  subst hu hv; rfl

/-- The unique simple path between `u` and `v` in `T.adj`. -/
noncomputable def uniquePath (u v : V) : T.adj.Walk u v :=
  Classical.choose (T.isTree.existsUnique_path u v)

/-- `T.uniquePath u v` is a simple path. -/
theorem uniquePath_isPath (u v : V) : (T.uniquePath u v).IsPath :=
  (Classical.choose_spec (T.isTree.existsUnique_path u v)).1

/-- Any simple path between `u` and `v` in `T.adj` equals `T.uniquePath u v`. -/
theorem uniquePath_eq_of_isPath {u v : V} {p : T.adj.Walk u v} (hp : p.IsPath) :
    T.uniquePath u v = p :=
  ((Classical.choose_spec (T.isTree.existsUnique_path u v)).2 p hp).symm

/-- The unique path from `u` to `u` is the empty walk. -/
@[simp]
theorem uniquePath_self (u : V) : T.uniquePath u u = .nil :=
  T.uniquePath_eq_of_isPath SimpleGraph.Walk.IsPath.nil

/-- Reversing `T.uniquePath u v` gives `T.uniquePath v u`. -/
theorem uniquePath_reverse (u v : V) : (T.uniquePath u v).reverse = T.uniquePath v u :=
  (T.uniquePath_eq_of_isPath (T.uniquePath_isPath u v).reverse).symm

/-- For adjacent vertices `u` and `v`, `T.uniquePath u v` is the single-edge walk. -/
theorem uniquePath_adj {u v : V} (h : T.adj.Adj u v) :
    T.uniquePath u v = .cons h .nil :=
  T.uniquePath_eq_of_isPath h.isPath_toWalk

/-- Every walk from `u` to `v` contains a simple path of no greater weight. -/
private theorem exists_isPath_walkWeight_le {u v : V} (p : T.adj.Walk u v) :
    ∃ q : T.adj.Walk u v, q.IsPath ∧ T.walkWeight q ≤ T.walkWeight p := by
  classical
  induction p with
  | nil => exact ⟨.nil, SimpleGraph.Walk.IsPath.nil, le_rfl⟩
  | @cons u w v h q ih =>
    obtain ⟨q', hq', hle⟩ := ih
    by_cases hu : u ∈ q'.support
    · refine ⟨q'.dropUntil u hu, hq'.dropUntil hu, ?_⟩
      have hspec : (q'.takeUntil u hu).append (q'.dropUntil u hu) = q' :=
        SimpleGraph.Walk.take_spec q' hu
      have hsplit : T.walkWeight q' =
          T.walkWeight (q'.takeUntil u hu) + T.walkWeight (q'.dropUntil u hu) := by
        rw [← walkWeight_append, hspec]
      have hw : 0 ≤ T.weight u w := (T.weight_pos h).le
      have htake : 0 ≤ T.walkWeight (q'.takeUntil u hu) := T.walkWeight_nonneg _
      rw [walkWeight_cons]
      linarith
    · exact ⟨.cons h q', SimpleGraph.Walk.IsPath.cons hq' hu,
        by rw [walkWeight_cons, walkWeight_cons]; linarith⟩

/-- Every walk from `u` to `v` has weight at least `T.walkWeight (T.uniquePath u v)`. -/
theorem walkWeight_uniquePath_le {u v : V} (p : T.adj.Walk u v) :
    T.walkWeight (T.uniquePath u v) ≤ T.walkWeight p := by
  obtain ⟨q, hq, hle⟩ := T.exists_isPath_walkWeight_le p
  rwa [T.uniquePath_eq_of_isPath hq]

/-- Shortest-path distance `d_T(u, v)` induced by the weighted tree `T`. -/
noncomputable def treeDist (u v : V) : ℝ :=
  T.walkWeight (T.uniquePath u v)

/-- Definitional unfolding of `LatentTree.treeDist`. -/
theorem treeDist_def (u v : V) : T.treeDist u v = T.walkWeight (T.uniquePath u v) := rfl

/-- `T.treeDist u v` equals the infimum of `T.walkWeight p` over all walks `p` from `u` to `v`. -/
theorem treeDist_eq_sInf_walks (u v : V) :
    T.treeDist u v = sInf {w : ℝ | ∃ p : T.adj.Walk u v, T.walkWeight p = w} := by
  refine le_antisymm ?_ ?_
  · refine le_csInf ⟨T.walkWeight (T.uniquePath u v), T.uniquePath u v, rfl⟩ ?_
    rintro w ⟨p, rfl⟩
    exact T.walkWeight_uniquePath_le p
  · exact csInf_le ⟨0, by rintro w ⟨p, rfl⟩; exact T.walkWeight_nonneg p⟩
      ⟨T.uniquePath u v, rfl⟩

/-- Distance from a vertex to itself is zero. -/
@[simp]
theorem treeDist_self (u : V) : T.treeDist u u = 0 := by
  simp [treeDist]

/-- Nonnegativity of `LatentTree.treeDist`. -/
theorem treeDist_nonneg (u v : V) : 0 ≤ T.treeDist u v :=
  T.walkWeight_nonneg (T.uniquePath u v)

/-- Symmetry of `LatentTree.treeDist`. -/
theorem treeDist_comm (u v : V) : T.treeDist u v = T.treeDist v u := by
  rw [treeDist, treeDist, ← T.uniquePath_reverse u v, walkWeight_reverse]

/-- Triangle inequality for `LatentTree.treeDist`. -/
theorem treeDist_triangle (u w v : V) :
    T.treeDist u v ≤ T.treeDist u w + T.treeDist w v := by
  have hle := T.walkWeight_uniquePath_le ((T.uniquePath u w).append (T.uniquePath w v))
  rwa [walkWeight_append] at hle

/-- Positivity of `LatentTree.treeDist` on distinct vertices. -/
theorem treeDist_pos_of_ne {u v : V} (huv : u ≠ v) : 0 < T.treeDist u v :=
  T.walkWeight_pos_of_ne huv (T.uniquePath u v)

/-- Two vertices have zero tree distance if and only if they are equal. -/
@[simp]
theorem treeDist_eq_zero_iff {u v : V} : T.treeDist u v = 0 ↔ u = v := by
  constructor
  · intro h
    by_contra huv
    linarith [T.treeDist_pos_of_ne huv]
  · rintro rfl
    exact T.treeDist_self u

/-- The tree distance between adjacent vertices equals their edge weight. -/
@[simp]
theorem treeDist_adj {u v : V} (h : T.adj.Adj u v) : T.treeDist u v = T.weight u v := by
  rw [treeDist, T.uniquePath_adj h, walkWeight_cons, walkWeight_nil, add_zero]

end WalkAndDist

end LatentTree

section MinEdgeWeight

variable {n : ℕ} {V : Finset (EuclideanSpace ℝ (Fin n))} (T : LatentTree V)

private lemma exists_adj_of_two_le_card (hV : 2 ≤ V.card) :
    ∃ e : V × V, T.adj.Adj e.1 e.2 := by
  classical
  have hcard : 1 < Fintype.card V := by
    rw [Fintype.card_coe]
    exact hV
  obtain ⟨u, v, huv⟩ := Fintype.one_lt_card_iff.mp hcard
  cases hp : T.uniquePath u v with
  | nil => exact False.elim (huv rfl)
  | @cons _ w _ hadj _ => exact ⟨(u, w), hadj⟩

/-- Minimum edge weight of `T` when `V` has at least two vertices. -/
noncomputable def LatentTree.minEdgeWeight (hV : 2 ≤ V.card) : ℝ :=
  @Finset.min' ℝ _
    ((@Finset.filter (V × V) (fun e : V × V ↦ T.adj.Adj e.1 e.2)
      (Classical.decPred _) Finset.univ).image fun e ↦ T.weight e.1 e.2)
    (by
      obtain ⟨e, he⟩ := exists_adj_of_two_le_card T hV
      exact ⟨T.weight e.1 e.2, Finset.mem_image.mpr
        ⟨e, (@Finset.mem_filter (V × V) _ (Classical.decPred _) Finset.univ e).mpr
          ⟨Finset.mem_univ e, he⟩, rfl⟩⟩)

/-- The minimum edge weight of `T` (for `2 ≤ V.card`) is strictly positive. -/
theorem LatentTree.minEdgeWeight_pos (hV : 2 ≤ V.card) : 0 < T.minEdgeWeight hV := by
  classical
  rw [LatentTree.minEdgeWeight, Finset.lt_min'_iff]
  rintro w hw
  rcases Finset.mem_image.mp hw with ⟨⟨u, v⟩, huv, rfl⟩
  rw [@Finset.mem_filter (V × V) _ (Classical.decPred _)] at huv
  exact T.weight_pos huv.2

/-- Every pair of distinct vertices has tree distance at least `T.minEdgeWeight hV`. -/
theorem LatentTree.minEdgeWeight_le_treeDist (hV : 2 ≤ V.card) {u v : V} (huv : u ≠ v) :
    T.minEdgeWeight hV ≤ T.treeDist u v := by
  classical
  rw [LatentTree.treeDist]
  cases hp : T.uniquePath u v with
  | nil => exact False.elim (huv rfl)
  | @cons _ w _ hadj q =>
    rw [LatentTree.walkWeight_cons]
    have hedge : (u, w) ∈ @Finset.filter (V × V) (fun e : V × V ↦ T.adj.Adj e.1 e.2)
        (Classical.decPred _) Finset.univ :=
      (@Finset.mem_filter (V × V) _ (Classical.decPred _) Finset.univ (u, w)).mpr
        ⟨Finset.mem_univ _, hadj⟩
    have hmem : T.weight u w ∈ (@Finset.filter (V × V) (fun e : V × V ↦ T.adj.Adj e.1 e.2)
        (Classical.decPred _) Finset.univ).image fun e ↦ T.weight e.1 e.2 :=
      Finset.mem_image.mpr ⟨(u, w), hedge, rfl⟩
    have hmin : T.minEdgeWeight hV ≤ T.weight u w := Finset.min'_le _ _ hmem
    linarith [T.walkWeight_nonneg q]

end MinEdgeWeight

namespace LatentTree

end LatentTree

/-! ### Metric Space Wrapper `TreeVertex` and Combinatorial Trees -/

/-- Wrapper equipping the vertex set `V` of a latent tree `T` with its shortest-path metric
`T.treeDist`. -/
@[ext]
structure TreeVertex {n : ℕ} {V : Finset (EuclideanSpace ℝ (Fin n))} (T : LatentTree V) where
  /-- Underlying point in the pointcloud `V`. -/
  val : V

/-- Metric space structure on `TreeVertex T` given by `T.treeDist`. -/
noncomputable instance instMetricSpaceTreeVertex {n : ℕ}
    {V : Finset (EuclideanSpace ℝ (Fin n))} (T : LatentTree V) :
    MetricSpace (TreeVertex T) where
  dist u v := T.treeDist u.val v.val
  dist_self u := T.treeDist_self u.val
  dist_comm u v := T.treeDist_comm u.val v.val
  dist_triangle u w v := T.treeDist_triangle u.val w.val v.val
  eq_of_dist_eq_zero h := TreeVertex.ext (T.treeDist_eq_zero_iff.mp h)

/-- Distance in `TreeVertex T` unfolds to `T.treeDist`. -/
@[simp]
theorem treeVertex_dist_eq {n : ℕ} {V : Finset (EuclideanSpace ℝ (Fin n))}
    (T : LatentTree V) (u v : TreeVertex T) :
    dist u v = T.treeDist u.val v.val := rfl

namespace LatentTree

section Combinatorial

variable {n : ℕ} {V : Finset (EuclideanSpace ℝ (Fin n))} (T : LatentTree V)

/-- A latent tree `T` is *combinatorial* if every edge of `T.adj` has weight `1`. -/
def IsCombinatorial : Prop :=
  ∀ u v, T.adj.Adj u v → T.weight u v = 1

/-- Definitional unfolding of `LatentTree.IsCombinatorial`. -/
theorem isCombinatorial_def :
    T.IsCombinatorial = ∀ u v, T.adj.Adj u v → T.weight u v = 1 := rfl

/-- Characterization of `LatentTree.IsCombinatorial`. -/
@[simp, grind =]
theorem isCombinatorial_iff :
    T.IsCombinatorial ↔ ∀ u v, T.adj.Adj u v → T.weight u v = 1 := Iff.rfl

/-- Along any walk in a combinatorial tree, `walkWeight` equals the combinatorial walk length. -/
theorem walkWeight_eq_length_of_isCombinatorial (hcomb : T.IsCombinatorial)
    {u v : V} (p : T.adj.Walk u v) :
    T.walkWeight p = (p.length : ℝ) := by
  induction p with
  | nil => simp
  | @cons a b c hadj q ih =>
    rw [walkWeight_cons, hcomb a b hadj, ih, SimpleGraph.Walk.length_cons, Nat.cast_succ,
      add_comm]

/-- In a combinatorial tree, `T.treeDist u v` coincides with the unweighted graph distance
`T.adj.dist u v`. -/
theorem treeDist_eq_simpleGraph_dist (hcomb : T.IsCombinatorial) (u v : V) :
    T.treeDist u v = (T.adj.dist u v : ℝ) := by
  obtain ⟨p, hp⟩ := T.isTree.connected.exists_walk_length_eq_dist u v
  refine le_antisymm ?_ ?_
  · calc
      T.treeDist u v = T.walkWeight (T.uniquePath u v) := rfl
      _ ≤ T.walkWeight p := T.walkWeight_uniquePath_le p
      _ = (p.length : ℝ) := T.walkWeight_eq_length_of_isCombinatorial hcomb p
      _ = (T.adj.dist u v : ℝ) := by exact_mod_cast hp
  · have hle : T.adj.dist u v ≤ (T.uniquePath u v).length :=
      T.adj.dist_le (T.uniquePath u v)
    calc
      (T.adj.dist u v : ℝ) ≤ ((T.uniquePath u v).length : ℝ) := by exact_mod_cast hle
      _ = T.walkWeight (T.uniquePath u v) :=
        (T.walkWeight_eq_length_of_isCombinatorial hcomb (T.uniquePath u v)).symm
      _ = T.treeDist u v := rfl

end Combinatorial

/-! ### Vertex Degrees, Maximum Degree, and Leaves -/

section DegreeAndLeaves

variable {n : ℕ} {V : Finset (EuclideanSpace ℝ (Fin n))} (T : LatentTree V)

/-- Degree of a vertex `v` in the latent tree `T`. -/
noncomputable def vertexDegree (v : V) : ℕ :=
  @SimpleGraph.degree V T.adj v (Fintype.ofFinite _)

/-- Definitional unfolding of `LatentTree.vertexDegree`. -/
theorem vertexDegree_def (v : V) :
    T.vertexDegree v = @SimpleGraph.degree V T.adj v (Fintype.ofFinite _) := rfl

private lemma card_neighborFinset_eq_vertexDegree (v : V) [Fintype (T.adj.neighborSet v)] :
    (T.adj.neighborFinset v).card = T.vertexDegree v := by
  rw [SimpleGraph.card_neighborFinset_eq_degree, vertexDegree]
  exact congrArg (@SimpleGraph.degree V T.adj v) (Subsingleton.elim _ _)

/-- Maximum vertex degree of the latent tree `T`. -/
noncomputable def maxDegree : ℕ :=
  have _ : Nonempty V := T.isTree.connected.nonempty
  (Finset.univ.image T.vertexDegree).max' (Finset.image_nonempty.mpr Finset.univ_nonempty)

/-- Definitional unfolding of `LatentTree.maxDegree`. -/
theorem maxDegree_def :
    T.maxDegree =
      @Finset.max' ℕ _ (Finset.univ.image T.vertexDegree)
        (Finset.image_nonempty.mpr
          (@Finset.univ_nonempty V _ T.isTree.connected.nonempty)) := rfl

/-- Every vertex degree is bounded above by `T.maxDegree`. -/
theorem vertexDegree_le_maxDegree (v : V) : T.vertexDegree v ≤ T.maxDegree :=
  Finset.le_max' _ _ (Finset.mem_image_of_mem T.vertexDegree (Finset.mem_univ v))

/-- Existence of a vertex achieving `T.maxDegree`. -/
theorem exists_vertexDegree_eq_maxDegree : ∃ v : V, T.vertexDegree v = T.maxDegree := by
  have _ : Nonempty V := T.isTree.connected.nonempty
  obtain ⟨v, _, hv⟩ :=
    Finset.mem_image.mp (Finset.max'_mem (Finset.univ.image T.vertexDegree)
      (Finset.image_nonempty.mpr Finset.univ_nonempty))
  exact ⟨v, hv⟩

/-- A vertex `v` is a *leaf* of `T` if it has degree `1`. -/
def IsLeaf (v : V) : Prop :=
  T.vertexDegree v = 1

/-- Definitional unfolding of `LatentTree.IsLeaf`. -/
theorem isLeaf_def (v : V) : T.IsLeaf v = (T.vertexDegree v = 1) := rfl

/-- Characterization of `LatentTree.IsLeaf`. -/
@[simp, grind =]
theorem isLeaf_iff (v : V) : T.IsLeaf v ↔ T.vertexDegree v = 1 := Iff.rfl

/-- Number of leaves of the latent tree `T`. -/
noncomputable def leafCount : ℕ :=
  (@Finset.filter V T.IsLeaf (Classical.decPred _) Finset.univ).card

/-- Definitional unfolding of `LatentTree.leafCount`. -/
theorem leafCount_def :
    T.leafCount = (@Finset.filter V T.IsLeaf (Classical.decPred _) Finset.univ).card := rfl

/-- Any latent tree with maximum degree at least `2` has at least `3` vertices. -/
theorem three_le_card_of_two_le_maxDegree (hdeg : 2 ≤ T.maxDegree) : 3 ≤ V.card := by
  classical
  obtain ⟨v, hv⟩ := T.exists_vertexDegree_eq_maxDegree
  have hv2 : 2 ≤ (T.adj.neighborFinset v).card := by
    rw [T.card_neighborFinset_eq_vertexDegree]
    exact hv ▸ hdeg
  obtain ⟨s, hs_sub, hs_card⟩ := Finset.exists_subset_card_eq hv2
  obtain ⟨w₁, w₂, hwne, hseq⟩ := Finset.card_eq_two.mp hs_card
  have hadj₁ : T.adj.Adj v w₁ :=
    (T.adj.mem_neighborFinset v w₁).mp (hs_sub (hseq ▸ Finset.mem_insert_self w₁ {w₂}))
  have hadj₂ : T.adj.Adj v w₂ :=
    (T.adj.mem_neighborFinset v w₂).mp
      (hs_sub (hseq ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self w₂)))
  have hvw₁ : v ≠ w₁ := hadj₁.ne
  have hvw₂ : v ≠ w₂ := hadj₂.ne
  have h3 : ({v, w₁, w₂} : Finset V).card = 3 := by
    rw [Finset.card_insert_of_notMem, Finset.card_pair hwne]
    simp [hvw₁, hvw₂]
  have hle : ({v, w₁, w₂} : Finset V).card ≤ Fintype.card V :=
    Finset.card_le_univ _
  rw [Fintype.card_coe] at hle
  linarith

private lemma two_le_vertexDegree_of_adj_of_ne {x a b : V}
    (ha : T.adj.Adj x a) (hb : T.adj.Adj x b) (hab : a ≠ b) : 2 ≤ T.vertexDegree x := by
  classical
  have hmemA : a ∈ T.adj.neighborFinset x := (T.adj.mem_neighborFinset x a).mpr ha
  have hmemB : b ∈ T.adj.neighborFinset x := (T.adj.mem_neighborFinset x b).mpr hb
  have hsub : ({a, b} : Finset V) ⊆ T.adj.neighborFinset x := by
    intro z hz
    rcases Finset.mem_insert.mp hz with rfl | hz
    · exact hmemA
    · rw [Finset.mem_singleton.mp hz]
      exact hmemB
  calc
    2 = ({a, b} : Finset V).card := (Finset.card_pair hab).symm
    _ ≤ (T.adj.neighborFinset x).card := Finset.card_le_card hsub
    _ = T.vertexDegree x := T.card_neighborFinset_eq_vertexDegree x

/-- Any latent tree on at least `3` vertices has maximum degree at least `2`. -/
theorem two_le_maxDegree_of_three_le_card (hV : 3 ≤ V.card) : 2 ≤ T.maxDegree := by
  classical
  have hcard : 3 ≤ Fintype.card V := by
    rw [Fintype.card_coe]
    exact hV
  obtain ⟨u, v, huv⟩ := Fintype.one_lt_card_iff.mp (by omega : 1 < Fintype.card V)
  have hu_mem : u ∈ (Finset.univ : Finset V) := Finset.mem_univ u
  have hv_mem : v ∈ (Finset.univ : Finset V).erase u :=
    Finset.mem_erase.mpr ⟨huv.symm, Finset.mem_univ v⟩
  have hpos : 0 < (((Finset.univ : Finset V).erase u).erase v).card := by
    rw [Finset.card_erase_of_mem hv_mem, Finset.card_erase_of_mem hu_mem, Finset.card_univ]
    omega
  obtain ⟨w, hw⟩ := Finset.card_pos.mp hpos
  have hwv : w ≠ v := (Finset.mem_erase.mp hw).1
  have hwu : w ≠ u := (Finset.mem_erase.mp (Finset.mem_erase.mp hw).2).1
  have hpp : (T.uniquePath u v).IsPath := T.uniquePath_isPath u v
  cases hp : T.uniquePath u v with
  | nil => exact False.elim (huv rfl)
  | @cons _ x _ hux q =>
    cases q with
    | nil =>
      have hrp : (T.uniquePath u w).IsPath := T.uniquePath_isPath u w
      cases hr : T.uniquePath u w with
      | nil => exact False.elim (hwu.symm rfl)
      | @cons _ y _ huy q2 =>
        cases q2 with
        | nil =>
          exact (T.two_le_vertexDegree_of_adj_of_ne hux huy hwv.symm).trans
            (T.vertexDegree_le_maxDegree u)
        | @cons _ z _ hyz q3 =>
          rw [hr] at hrp
          have hu_notMem : u ∉ (SimpleGraph.Walk.cons hyz q3).support :=
            (SimpleGraph.Walk.cons_isPath_iff huy (SimpleGraph.Walk.cons hyz q3)).mp hrp |>.2
          have hz_mem : z ∈ (SimpleGraph.Walk.cons hyz q3).support :=
            List.mem_cons_of_mem _ (SimpleGraph.Walk.start_mem_support q3)
          have huz : u ≠ z := fun h ↦ hu_notMem (h ▸ hz_mem)
          exact (T.two_le_vertexDegree_of_adj_of_ne huy.symm hyz huz).trans
            (T.vertexDegree_le_maxDegree y)
    | @cons _ y _ hxy q2 =>
      rw [hp] at hpp
      have hu_notMem : u ∉ (SimpleGraph.Walk.cons hxy q2).support :=
        (SimpleGraph.Walk.cons_isPath_iff hux (SimpleGraph.Walk.cons hxy q2)).mp hpp |>.2
      have hy_mem : y ∈ (SimpleGraph.Walk.cons hxy q2).support :=
        List.mem_cons_of_mem _ (SimpleGraph.Walk.start_mem_support q2)
      have huy : u ≠ y := fun h ↦ hu_notMem (h ▸ hy_mem)
      exact (T.two_le_vertexDegree_of_adj_of_ne hux.symm hxy huy).trans
        (T.vertexDegree_le_maxDegree x)

/-- Any latent tree with at least `3` leaves has at least `3` vertices. -/
theorem three_le_card_of_three_le_leafCount (hleaf : 3 ≤ T.leafCount) : 3 ≤ V.card := by
  classical
  have hle : T.leafCount ≤ Fintype.card V :=
    (Finset.card_filter_le Finset.univ T.IsLeaf).trans_eq Finset.card_univ
  rw [Fintype.card_coe] at hle
  exact hleaf.trans hle

/-- Any latent tree with at least `3` leaves has maximum degree at least `2`. -/
theorem two_le_maxDegree_of_three_le_leafCount (hleaf : 3 ≤ T.leafCount) : 2 ≤ T.maxDegree :=
  T.two_le_maxDegree_of_three_le_card (T.three_le_card_of_three_le_leafCount hleaf)

end DegreeAndLeaves

/-! ### Bi-Lipschitz Bounds and Distortion -/

section Distortion

variable {n : ℕ} {V : Finset (EuclideanSpace ℝ (Fin n))} (T : LatentTree V)

/-- Quantitative bi-Lipschitz embedding bounds `α d_T(u, v) ≤ dist (f u) (f v) ≤ β d_T(u, v)`
with positive shrink constant `0 < α`. -/
def HasBiLipschitzBounds {R : Type*} [PseudoMetricSpace R] (f : V → R) (α β : ℝ) : Prop :=
  0 < α ∧ ∀ u v : V,
    α * T.treeDist u v ≤ dist (f u) (f v) ∧ dist (f u) (f v) ≤ β * T.treeDist u v

/-- Definitional unfolding of `LatentTree.HasBiLipschitzBounds`. -/
theorem hasBiLipschitzBounds_def {R : Type*} [PseudoMetricSpace R] (f : V → R) (α β : ℝ) :
    T.HasBiLipschitzBounds f α β =
      (0 < α ∧ ∀ u v : V,
        α * T.treeDist u v ≤ dist (f u) (f v) ∧ dist (f u) (f v) ≤ β * T.treeDist u v) := rfl

/-- Characterization of `LatentTree.HasBiLipschitzBounds`. -/
@[simp, grind =]
theorem hasBiLipschitzBounds_iff {R : Type*} [PseudoMetricSpace R] {f : V → R} {α β : ℝ} :
    T.HasBiLipschitzBounds f α β ↔
      0 < α ∧ ∀ u v : V,
        α * T.treeDist u v ≤ dist (f u) (f v) ∧ dist (f u) (f v) ≤ β * T.treeDist u v :=
  Iff.rfl

/-- Finset of ordered pairs `(u, v)` of distinct vertices in `V`. -/
noncomputable def offDiagPairs (V : Finset (EuclideanSpace ℝ (Fin n))) : Finset (V × V) :=
  @Finset.filter (V × V) (fun p : V × V ↦ p.1 ≠ p.2) (Classical.decPred _) Finset.univ

@[simp]
theorem mem_offDiagPairs {V : Finset (EuclideanSpace ℝ (Fin n))} {p : V × V} :
    p ∈ offDiagPairs V ↔ p.1 ≠ p.2 := by
  rw [offDiagPairs, @Finset.mem_filter (V × V) _ (Classical.decPred _)]
  exact and_iff_right (Finset.mem_univ p)

private lemma offDiagPairs_nonempty_iff (V : Finset (EuclideanSpace ℝ (Fin n))) :
    (offDiagPairs V).Nonempty ↔ 2 ≤ V.card := by
  classical
  constructor
  · rintro ⟨⟨u, v⟩, huv⟩
    have hne : u ≠ v := mem_offDiagPairs.mp huv
    have h1 : 1 < Fintype.card V := Fintype.one_lt_card_iff.mpr ⟨u, v, hne⟩
    rw [Fintype.card_coe] at h1
    exact h1
  · intro hV
    have h1 : 1 < Fintype.card V := by
      rw [Fintype.card_coe]
      exact hV
    obtain ⟨u, v, huv⟩ := Fintype.one_lt_card_iff.mp h1
    exact ⟨(u, v), mem_offDiagPairs.mpr huv⟩

/-- Maximal shrinking constant `α = min_{u ≠ v} dist (f u) (f v) / d_T(u, v)` (defaulting to `1`
when `V` is a singleton). -/
noncomputable def shrinkConst {R : Type*} [PseudoMetricSpace R] (f : V → R) : ℝ :=
  if h : (offDiagPairs V).Nonempty then
    ((offDiagPairs V).image fun p ↦ dist (f p.1) (f p.2) / T.treeDist p.1 p.2).min'
      (h.image _)
  else 1

/-- Definitional unfolding of `LatentTree.shrinkConst`. -/
theorem shrinkConst_def {R : Type*} [PseudoMetricSpace R] (f : V → R) :
    T.shrinkConst f =
      if h : (offDiagPairs V).Nonempty then
        ((offDiagPairs V).image fun p ↦
          dist (f p.1) (f p.2) / T.treeDist p.1 p.2).min' (h.image _)
      else 1 := rfl

/-- Maximal stretching constant `β = max_{u ≠ v} dist (f u) (f v) / d_T(u, v)` (defaulting to
`1` when `V` is a singleton). -/
noncomputable def stretchConst {R : Type*} [PseudoMetricSpace R] (f : V → R) : ℝ :=
  if h : (offDiagPairs V).Nonempty then
    ((offDiagPairs V).image fun p ↦ dist (f p.1) (f p.2) / T.treeDist p.1 p.2).max'
      (h.image _)
  else 1

/-- Definitional unfolding of `LatentTree.stretchConst`. -/
theorem stretchConst_def {R : Type*} [PseudoMetricSpace R] (f : V → R) :
    T.stretchConst f =
      if h : (offDiagPairs V).Nonempty then
        ((offDiagPairs V).image fun p ↦
          dist (f p.1) (f p.2) / T.treeDist p.1 p.2).max' (h.image _)
      else 1 := rfl

/-- Total bi-Lipschitz distortion of `f : V → R`, equal to `β / α` when `f` is injective with
positive shrink constant, and `⊤` otherwise. -/
noncomputable def distortion {R : Type*} [PseudoMetricSpace R] (f : V → R) : ENNReal :=
  @ite _ (Function.Injective f ∧ 0 < T.shrinkConst f) (Classical.propDecidable _)
    (ENNReal.ofReal (T.stretchConst f / T.shrinkConst f)) ⊤

/-- Definitional unfolding of `LatentTree.distortion`. -/
theorem distortion_def {R : Type*} [PseudoMetricSpace R] (f : V → R) :
    T.distortion f =
      @ite _ (Function.Injective f ∧ 0 < T.shrinkConst f) (Classical.propDecidable _)
        (ENNReal.ofReal (T.stretchConst f / T.shrinkConst f)) ⊤ := rfl

/-- Nonnegativity of `T.shrinkConst f`. -/
theorem shrinkConst_nonneg {R : Type*} [PseudoMetricSpace R] (f : V → R) :
    0 ≤ T.shrinkConst f := by
  classical
  rw [shrinkConst_def]
  split_ifs with h
  · rw [Finset.le_min'_iff]
    rintro y hy
    rcases Finset.mem_image.mp hy with ⟨⟨u, v⟩, -, rfl⟩
    exact div_nonneg dist_nonneg (T.treeDist_nonneg u v)
  · exact zero_le_one

/-- `T.shrinkConst f ≤ T.stretchConst f` for every map `f : V → R`. -/
theorem shrinkConst_le_stretchConst {R : Type*} [PseudoMetricSpace R] (f : V → R) :
    T.shrinkConst f ≤ T.stretchConst f := by
  classical
  rw [shrinkConst_def, stretchConst_def]
  split_ifs with h
  · obtain ⟨p, hp⟩ := h
    have hmem : dist (f p.1) (f p.2) / T.treeDist p.1 p.2 ∈
        (offDiagPairs V).image fun q ↦ dist (f q.1) (f q.2) / T.treeDist q.1 q.2 :=
      Finset.mem_image_of_mem _ hp
    exact (Finset.min'_le _ _ hmem).trans (Finset.le_max' _ _ hmem)
  · exact le_rfl

/-- Lower distance bound in terms of `T.shrinkConst f`. -/
theorem shrinkConst_mul_le {R : Type*} [PseudoMetricSpace R] (f : V → R) (u v : V) :
    T.shrinkConst f * T.treeDist u v ≤ dist (f u) (f v) := by
  classical
  by_cases huv : u = v
  · subst huv; simp
  · have hmem : dist (f u) (f v) / T.treeDist u v ∈
        (offDiagPairs V).image fun p ↦ dist (f p.1) (f p.2) / T.treeDist p.1 p.2 :=
      Finset.mem_image.mpr ⟨(u, v), mem_offDiagPairs.mpr huv, rfl⟩
    have hmin : T.shrinkConst f ≤ dist (f u) (f v) / T.treeDist u v := by
      rw [shrinkConst_def]
      split_ifs with hne
      · exact Finset.min'_le _ _ hmem
      · exact False.elim (hne ⟨(u, v), mem_offDiagPairs.mpr huv⟩)
    exact (le_div_iff₀ (T.treeDist_pos_of_ne huv)).mp hmin

/-- Upper distance bound in terms of `T.stretchConst f`. -/
theorem le_stretchConst_mul {R : Type*} [PseudoMetricSpace R] (f : V → R) (u v : V) :
    dist (f u) (f v) ≤ T.stretchConst f * T.treeDist u v := by
  classical
  by_cases huv : u = v
  · subst huv; simp
  · have hmem : dist (f u) (f v) / T.treeDist u v ∈
        (offDiagPairs V).image fun p ↦ dist (f p.1) (f p.2) / T.treeDist p.1 p.2 :=
      Finset.mem_image.mpr ⟨(u, v), mem_offDiagPairs.mpr huv, rfl⟩
    have hmax : dist (f u) (f v) / T.treeDist u v ≤ T.stretchConst f := by
      rw [stretchConst_def]
      split_ifs with hne
      · exact Finset.le_max' _ _ hmem
      · exact False.elim (hne ⟨(u, v), mem_offDiagPairs.mpr huv⟩)
    exact (div_le_iff₀ (T.treeDist_pos_of_ne huv)).mp hmax

/-- Any map with positive shrink constant achieves `HasBiLipschitzBounds` with its own
`shrinkConst` and `stretchConst`. -/
theorem hasBiLipschitzBounds_self {R : Type*} [PseudoMetricSpace R] {f : V → R}
    (hpos : 0 < T.shrinkConst f) :
    T.HasBiLipschitzBounds f (T.shrinkConst f) (T.stretchConst f) :=
  ⟨hpos, fun u v ↦ ⟨T.shrinkConst_mul_le f u v, T.le_stretchConst_mul f u v⟩⟩

/-- Every injective map into a `MetricSpace` has strictly positive `shrinkConst`. -/
theorem shrinkConst_pos_of_injective {R : Type*} [MetricSpace R] {f : V → R}
    (hf : Function.Injective f) : 0 < T.shrinkConst f := by
  classical
  rw [shrinkConst_def]
  split_ifs with h
  · rw [Finset.lt_min'_iff]
    rintro y hy
    rcases Finset.mem_image.mp hy with ⟨⟨u, v⟩, huv, rfl⟩
    have hne : u ≠ v := mem_offDiagPairs.mp huv
    exact div_pos (dist_pos.mpr (fun heq ↦ hne (hf heq))) (T.treeDist_pos_of_ne hne)
  · exact zero_lt_one

/-- On a `MetricSpace`, `distortion` simplifies to `ENNReal.ofReal (β / α)` for injective maps. -/
theorem distortion_eq_of_injective {R : Type*} [MetricSpace R] {f : V → R}
    (hf : Function.Injective f) :
    T.distortion f = ENNReal.ofReal (T.stretchConst f / T.shrinkConst f) := by
  classical
  rw [distortion_def]
  split_ifs with h
  · rfl
  · exact False.elim (h ⟨hf, T.shrinkConst_pos_of_injective hf⟩)

/-- Any non-injective map has infinite (`⊤`) distortion. -/
theorem distortion_eq_top_of_not_injective {R : Type*} [PseudoMetricSpace R] {f : V → R}
    (hf : ¬ Function.Injective f) : T.distortion f = ⊤ := by
  classical
  rw [distortion_def]
  split_ifs with h
  · exact False.elim (hf h.1)
  · rfl

/-- Explicit `(α, β)` bi-Lipschitz bounds with `α ≤ β` imply
`T.distortion f ≤ ENNReal.ofReal (β / α)`. -/
theorem distortion_le_of_bounds {R : Type*} [PseudoMetricSpace R] {f : V → R} {α β : ℝ}
    (hf : T.HasBiLipschitzBounds f α β) (hαβ : α ≤ β) :
    T.distortion f ≤ ENNReal.ofReal (β / α) := by
  classical
  obtain ⟨hα, hbounds⟩ := hf
  have hinj : Function.Injective f := by
    intro u v heq
    by_contra huv
    have hpos : 0 < α * T.treeDist u v := mul_pos hα (T.treeDist_pos_of_ne huv)
    have hle : α * T.treeDist u v ≤ dist (f u) (f v) := (hbounds u v).1
    rw [heq, dist_self] at hle
    linarith
  rw [distortion_def]
  by_cases hne : (offDiagPairs V).Nonempty
  · have hα_le : α ≤ T.shrinkConst f := by
      rw [shrinkConst_def]
      split_ifs
      rw [Finset.le_min'_iff]
      rintro y hy
      rcases Finset.mem_image.mp hy with ⟨⟨u, v⟩, huv, rfl⟩
      have hne' : u ≠ v := mem_offDiagPairs.mp huv
      exact (le_div_iff₀ (T.treeDist_pos_of_ne hne')).mpr (hbounds u v).1
    have h_le_β : T.stretchConst f ≤ β := by
      rw [stretchConst_def]
      split_ifs
      rw [Finset.max'_le_iff]
      rintro y hy
      rcases Finset.mem_image.mp hy with ⟨⟨u, v⟩, huv, rfl⟩
      have hne' : u ≠ v := mem_offDiagPairs.mp huv
      exact (div_le_iff₀ (T.treeDist_pos_of_ne hne')).mpr (hbounds u v).2
    have hshrink_pos : 0 < T.shrinkConst f := lt_of_lt_of_le hα hα_le
    split_ifs with hcond
    · exact ENNReal.ofReal_le_ofReal (div_le_div₀ (by linarith) h_le_β hα hα_le)
    · exact False.elim (hcond ⟨hinj, hshrink_pos⟩)
  · have hshrink1 : T.shrinkConst f = 1 := by
      rw [shrinkConst_def]
      split_ifs
      rfl
    have hstretch1 : T.stretchConst f = 1 := by
      rw [stretchConst_def]
      split_ifs
      rfl
    split_ifs with hcond
    · rw [hshrink1, hstretch1, div_one]
      exact ENNReal.ofReal_le_ofReal ((one_le_div hα).mpr hαβ)
    · exact False.elim (hcond ⟨hinj, by rw [hshrink1]; exact zero_lt_one⟩)

/-- When `V` has at least two vertices, `(α, β)` bi-Lipschitz bounds imply
`T.distortion f ≤ ENNReal.ofReal (β / α)` without assuming `α ≤ β` separately. -/
theorem distortion_le_of_bounds_of_two_le_card {R : Type*} [PseudoMetricSpace R] {f : V → R}
    {α β : ℝ} (hV : 2 ≤ V.card) (hf : T.HasBiLipschitzBounds f α β) :
    T.distortion f ≤ ENNReal.ofReal (β / α) := by
  obtain ⟨⟨u, v⟩, huv⟩ := (offDiagPairs_nonempty_iff V).mpr hV
  have hne : u ≠ v := mem_offDiagPairs.mp huv
  have hpos : 0 < T.treeDist u v := T.treeDist_pos_of_ne hne
  have hle : α * T.treeDist u v ≤ β * T.treeDist u v := (hf.2 u v).1.trans (hf.2 u v).2
  exact T.distortion_le_of_bounds hf (le_of_mul_le_mul_right hle hpos)

/-- Every map `f : V → R` has distortion at least `1`. -/
theorem one_le_distortion {R : Type*} [PseudoMetricSpace R] (f : V → R) :
    1 ≤ T.distortion f := by
  classical
  rw [distortion_def]
  split_ifs with h
  · have hle : 1 ≤ T.stretchConst f / T.shrinkConst f :=
      (one_le_div h.2).mpr (T.shrinkConst_le_stretchConst f)
    simpa using ENNReal.ofReal_le_ofReal hle
  · exact le_top

/-- A latent tree `T` is *asymptotically isometrically representable* in `R` if there exists a
sequence of embeddings `f : ℕ → V → R` whose distortion converges to `1`. -/
def AsymptoticallyIsometric {n : ℕ} {V : Finset (EuclideanSpace ℝ (Fin n))}
    (T : LatentTree V) (R : Type*) [PseudoMetricSpace R] : Prop :=
  ∃ f : ℕ → V → R, Filter.Tendsto (fun k ↦ T.distortion (f k)) Filter.atTop (nhds 1)

/-- Definitional unfolding of `LatentTree.AsymptoticallyIsometric`. -/
theorem asymptoticallyIsometric_def {R : Type*} [PseudoMetricSpace R] :
    T.AsymptoticallyIsometric R =
      (∃ f : ℕ → V → R, Filter.Tendsto (fun k ↦ T.distortion (f k)) Filter.atTop (nhds 1)) :=
  rfl

/-- Characterization of `LatentTree.AsymptoticallyIsometric`. -/
@[simp, grind =]
theorem asymptoticallyIsometric_iff {R : Type*} [PseudoMetricSpace R] :
    T.AsymptoticallyIsometric R ↔
      ∃ f : ℕ → V → R, Filter.Tendsto (fun k ↦ T.distortion (f k)) Filter.atTop (nhds 1) :=
  Iff.rfl

/-- If `T` admits `(1 / λ, λ)` bi-Lipschitz embeddings into `R` for every `λ > 1`, then `T` is
asymptotically isometrically representable in `R`. -/
theorem asymptoticallyIsometric_of_forall_gt_one {R : Type*} [PseudoMetricSpace R]
    (h : ∀ lam : ℝ, 1 < lam → ∃ f : V → R, T.HasBiLipschitzBounds f (1 / lam) lam) :
    T.AsymptoticallyIsometric R := by
  classical
  choose F hF using h
  let lam : ℕ → ℝ := fun k ↦ 1 + 1 / ((k : ℝ) + 1)
  have hlam_gt : ∀ k : ℕ, 1 < lam k := fun k ↦ by
    dsimp only [lam]
    exact lt_add_of_pos_right 1 (by positivity)
  refine ⟨fun k ↦ F (lam k) (hlam_gt k), ?_⟩
  have hbound : ∀ k : ℕ,
      1 ≤ T.distortion (F (lam k) (hlam_gt k)) ∧
        T.distortion (F (lam k) (hlam_gt k)) ≤ ENNReal.ofReal (lam k / (1 / lam k)) := by
    intro k
    have h1lt : 1 < lam k := hlam_gt k
    have hinv_le : 1 / lam k ≤ lam k := by
      rw [one_div]
      exact (inv_le_one_of_one_le₀ h1lt.le).trans h1lt.le
    exact ⟨T.one_le_distortion _, T.distortion_le_of_bounds (hF (lam k) h1lt) hinv_le⟩
  have htend_lam : Filter.Tendsto lam Filter.atTop (nhds 1) := by
    have h0 : Filter.Tendsto (fun k : ℕ ↦ (1 : ℝ) / ((k : ℝ) + 1)) Filter.atTop (nhds 0) :=
      tendsto_one_div_add_atTop_nhds_zero_nat
    simpa [lam] using tendsto_const_nhds.add h0
  have htend_ratio :
      Filter.Tendsto (fun k : ℕ ↦ ENNReal.ofReal (lam k / (1 / lam k))) Filter.atTop (nhds 1) := by
    have hreal : Filter.Tendsto (fun k : ℕ ↦ lam k / (1 / lam k)) Filter.atTop (nhds 1) := by
      simpa [one_div, div_inv_eq_mul] using htend_lam.mul htend_lam
    simpa using ENNReal.tendsto_ofReal hreal
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds htend_ratio
    (fun k ↦ (hbound k).1) (fun k ↦ (hbound k).2)

/-- Quantitative bi-Lipschitz bounds on `T` induce a `Metric.IsBiLipschitzDistortion (β / α)`
witness on `TreeVertex T`. -/
theorem isBiLipschitzDistortion_of_bounds {R : Type*} [PseudoMetricSpace R] {f : V → R}
    {α β : ℝ} (hf : T.HasBiLipschitzBounds f α β) :
    Metric.IsBiLipschitzDistortion (β / α) (fun v : TreeVertex T ↦ f v.val) :=
  Metric.IsBiLipschitzDistortion.of_dist_bounds hf.1 le_rfl fun u v ↦ hf.2 u.val v.val

end Distortion

end LatentTree

/-! ### Euclidean Pointcloud Aspect Ratio -/

section AspectRatio

/-- Euclidean diameter `max_{x, y ∈ V} ‖x - y‖₂` of a finite pointcloud `V`. -/
noncomputable def euclidDiam {n : ℕ} (V : Finset (EuclideanSpace ℝ (Fin n))) : ℝ :=
  if h : (V ×ˢ V).Nonempty then
    ((V ×ˢ V).image fun p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ↦
      dist p.1 p.2).max' (h.image _)
  else 0

/-- Minimum pairwise Euclidean distance `min_{x ≠ y ∈ V} ‖x - y‖₂` (defaulting to `1` when
`V.card ≤ 1`). -/
noncomputable def euclidMinSep {n : ℕ} (V : Finset (EuclideanSpace ℝ (Fin n))) : ℝ :=
  if h : (LatentTree.offDiagPairs V).Nonempty then
    ((LatentTree.offDiagPairs V).image fun p ↦ dist p.1.1 p.2.1).min' (h.image _)
  else 1

/-- Euclidean aspect ratio `diam(V) / min_{x ≠ y} ‖x - y‖₂` of a pointcloud `V` (defaulting to `1`
when `V.card ≤ 1`). -/
noncomputable def aspectRatio {n : ℕ} (V : Finset (EuclideanSpace ℝ (Fin n))) : ℝ :=
  if (LatentTree.offDiagPairs V).Nonempty then euclidDiam V / euclidMinSep V else 1

/-- Definitional unfolding of `aspectRatio`. -/
theorem aspectRatio_def {n : ℕ} (V : Finset (EuclideanSpace ℝ (Fin n))) :
    aspectRatio V =
      if (LatentTree.offDiagPairs V).Nonempty then euclidDiam V / euclidMinSep V else 1 :=
  rfl

/-- `euclidMinSep V` is strictly positive for every finite pointcloud `V`. -/
theorem euclidMinSep_pos {n : ℕ} (V : Finset (EuclideanSpace ℝ (Fin n))) :
    0 < euclidMinSep V := by
  classical
  rw [euclidMinSep]
  split_ifs with h
  · rw [Finset.lt_min'_iff]
    rintro y hy
    rcases Finset.mem_image.mp hy with ⟨⟨u, v⟩, huv, rfl⟩
    have hne : u.1 ≠ v.1 := fun heq ↦ LatentTree.mem_offDiagPairs.mp huv (Subtype.ext heq)
    exact dist_pos.mpr hne
  · exact zero_lt_one

/-- For every pointcloud `V` with at least two points, `1 ≤ aspectRatio V`. -/
theorem one_le_aspectRatio {n : ℕ} (V : Finset (EuclideanSpace ℝ (Fin n))) :
    1 ≤ aspectRatio V := by
  classical
  rw [aspectRatio_def]
  split_ifs with h
  · obtain ⟨⟨u, v⟩, huv⟩ := h
    have hsep_pos : 0 < euclidMinSep V := euclidMinSep_pos V
    have hsep_le : euclidMinSep V ≤ dist u.1 v.1 := by
      rw [euclidMinSep]
      split_ifs with hne
      · exact Finset.min'_le _ _ (Finset.mem_image.mpr ⟨(u, v), huv, rfl⟩)
      · exact False.elim (hne ⟨(u, v), huv⟩)
    have hle_diam : dist u.1 v.1 ≤ euclidDiam V := by
      rw [euclidDiam]
      split_ifs with hprod
      · exact Finset.le_max'
          ((V ×ˢ V).image fun p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ↦
            dist p.1 p.2)
          _ (Finset.mem_image.mpr ⟨(u.1, v.1), Finset.mem_product.mpr ⟨u.2, v.2⟩, rfl⟩)
      · exact False.elim (hprod ⟨(u.1, v.1), Finset.mem_product.mpr ⟨u.2, v.2⟩⟩)
    exact (one_le_div hsep_pos).mpr (hsep_le.trans hle_diam)
  · exact le_rfl

/-- `aspectRatio V` is strictly positive for every finite pointcloud `V`. -/
theorem aspectRatio_pos {n : ℕ} (V : Finset (EuclideanSpace ℝ (Fin n))) :
    0 < aspectRatio V :=
  zero_lt_one.trans_le (one_le_aspectRatio V)

end AspectRatio

/-! ### Weighted $\mathbb{R}$-Tree Realizations and Isometric Embeddings -/

section WeightedRealization

private lemma walk_take_append_drop {α : Type*} {G : SimpleGraph α} :
    ∀ (k : ℕ) {u v : α} (p : G.Walk u v), (p.take k).append (p.drop k) = p
  | 0, _, _, p => by cases p <;> rfl
  | _ + 1, _, _, .nil => rfl
  | k + 1, _, _, .cons h q => by
    have ih : (q.take k).append (q.drop k) = q := walk_take_append_drop k q
    exact congrArg (SimpleGraph.Walk.cons h) ih

private lemma mem_support_tail_iff {α : Type*} {G : SimpleGraph α} {x y z : α}
    (w : G.Walk x y) :
    z ∈ w.support.tail ↔ ∃ i, 0 < i ∧ i ≤ w.length ∧ w.getVert i = z := by
  cases w with
  | nil => simp
  | cons h q =>
    simp only [SimpleGraph.Walk.support_cons, List.tail_cons,
      SimpleGraph.Walk.mem_support_iff_exists_getVert, SimpleGraph.Walk.length_cons]
    constructor
    · rintro ⟨i, rfl, hi⟩
      exact ⟨i + 1, Nat.succ_pos i, Nat.succ_le_succ hi, rfl⟩
    · rintro ⟨i, hipos, hi, rfl⟩
      obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hipos.ne'
      exact ⟨j, rfl, Nat.succ_le_succ_iff.mp hi⟩

private lemma support_eq_cons_tail {α : Type*} {G : SimpleGraph α} {x y : α} (w : G.Walk x y) :
    w.support = x :: w.support.tail := by
  cases w <;> rfl

private lemma mem_support_of_mem_takeUntil {α : Type*} [DecidableEq α]
    {G : SimpleGraph α} {x y m z : α}
    (w : G.Walk x y) (hm : m ∈ w.support) (hz : z ∈ (w.takeUntil m hm).support) :
    z ∈ w.support := by
  have hspec := SimpleGraph.Walk.support_append (w.takeUntil m hm) (w.dropUntil m hm)
  rw [SimpleGraph.Walk.take_spec w hm] at hspec
  rw [hspec]
  exact List.mem_append_left _ hz

private lemma mem_support_of_mem_dropUntil {α : Type*} [DecidableEq α]
    {G : SimpleGraph α} {x y m z : α}
    (w : G.Walk x y) (hm : m ∈ w.support) (hz : z ∈ (w.dropUntil m hm).support) :
    z ∈ w.support := by
  rw [support_eq_cons_tail (w.dropUntil m hm)] at hz
  rcases List.mem_cons.mp hz with rfl | hz
  · exact hm
  · have hspec := SimpleGraph.Walk.support_append (w.takeUntil m hm) (w.dropUntil m hm)
    rw [SimpleGraph.Walk.take_spec w hm] at hspec
    rw [hspec]
    exact List.mem_append_right _ hz

private lemma mem_support_tail_of_mem_takeUntil_tail {α : Type*} [DecidableEq α]
    {G : SimpleGraph α} {x y m z : α} (w : G.Walk x y) (hm : m ∈ w.support)
    (hz : z ∈ (w.takeUntil m hm).support.tail) : z ∈ w.support.tail := by
  have hspec := SimpleGraph.Walk.support_append (w.takeUntil m hm) (w.dropUntil m hm)
  rw [SimpleGraph.Walk.take_spec w hm, support_eq_cons_tail w,
    support_eq_cons_tail (w.takeUntil m hm), List.cons_append] at hspec
  have htail := (List.cons.inj hspec).2
  rw [htail]
  exact List.mem_append_left _ hz

private lemma isPath_tail {α : Type*} {G : SimpleGraph α} {x y : α} {w : G.Walk x y}
    (hw : w.IsPath) : w.tail.IsPath := by
  cases w with
  | nil => exact hw
  | cons _ _ =>
    rw [SimpleGraph.Walk.isPath_def,
      SimpleGraph.Walk.support_tail_of_not_nil _ SimpleGraph.Walk.not_nil_cons]
    exact hw.support_nodup.tail

private lemma disjoint_support_tail_of_isPath_append {α : Type*} {G : SimpleGraph α}
    {m x y : α} {u : G.Walk m x} {v : G.Walk m y} (h : (u.reverse.append v).IsPath) :
    u.support.Disjoint v.support.tail := by
  have hnd := h.support_nodup
  rw [SimpleGraph.Walk.support_append] at hnd
  intro z hzu hzv
  have hrev : z ∈ u.reverse.support :=
    (SimpleGraph.Walk.support_reverse u).symm ▸ List.mem_reverse.mpr hzu
  exact (List.nodup_append.mp hnd).2.2 z hrev z hzv rfl

private lemma disjoint_drop_support_tail_of_findGreatest {α : Type*} {G : SimpleGraph α}
    {m v₀ : α} (s : G.Walk m v₀) (P : α → Prop) [DecidablePred P]
    {z : α} (hzP : P z) :
    z ∉ (s.drop (Nat.findGreatest (fun j ↦ P (s.getVert j)) s.length)).support.tail := by
  set k : ℕ := Nat.findGreatest (fun j ↦ P (s.getVert j)) s.length
  intro hz
  obtain ⟨i, hipos, hi, rfl⟩ := (mem_support_tail_iff (s.drop k)).mp hz
  rw [SimpleGraph.Walk.drop_getVert] at hzP
  have hk_le : k ≤ s.length := Nat.findGreatest_le s.length
  have hlen : (s.drop k).length = s.length - k := SimpleGraph.Walk.drop_length s k
  have hki : k + i ≤ s.length := by omega
  have hle : k + i ≤ k :=
    Nat.le_findGreatest (P := fun j ↦ P (s.getVert j)) hki hzP
  omega

private lemma treeDist_eq_add_of_mem_support {n : ℕ}
    {V : Finset (EuclideanSpace ℝ (Fin n))} (T : LatentTree V)
    {a b m : V} {p : T.adj.Walk a b} (hp : p.IsPath) (hm : m ∈ p.support) :
    T.treeDist a b = T.treeDist a m + T.treeDist m b := by
  classical
  rw [LatentTree.treeDist, LatentTree.treeDist, LatentTree.treeDist,
    T.uniquePath_eq_of_isPath hp,
    T.uniquePath_eq_of_isPath (hp.takeUntil hm),
    T.uniquePath_eq_of_isPath (hp.dropUntil hm),
    ← LatentTree.walkWeight_append, SimpleGraph.Walk.take_spec p hm]

private lemma treeDist_eq_add_of_nat {n : ℕ}
    {V : Finset (EuclideanSpace ℝ (Fin n))} (T : LatentTree V)
    {a b : V} {p : T.adj.Walk a b} (hp : p.IsPath) (k : ℕ) :
    T.treeDist a b = T.treeDist a (p.getVert k) + T.treeDist (p.getVert k) b := by
  rw [LatentTree.treeDist, LatentTree.treeDist, LatentTree.treeDist,
    T.uniquePath_eq_of_isPath hp,
    T.uniquePath_eq_of_isPath (hp.take k),
    T.uniquePath_eq_of_isPath (hp.drop k),
    ← LatentTree.walkWeight_append, walk_take_append_drop k p]

private lemma treeDist_sub_le_add {n : ℕ}
    {V : Finset (EuclideanSpace ℝ (Fin n))} (T : LatentTree V) (v₀ m u x : V) :
    T.treeDist v₀ x - T.treeDist m x ≤ T.treeDist v₀ u + T.treeDist m u := by
  have h1 : T.treeDist v₀ x ≤ T.treeDist v₀ u + T.treeDist u x := T.treeDist_triangle v₀ u x
  have h2 : T.treeDist u x ≤ T.treeDist u m + T.treeDist m x := T.treeDist_triangle u m x
  rw [T.treeDist_comm u m] at h2
  linarith

private lemma treeDist_sub_eq_add_of_branch {n : ℕ}
    {V : Finset (EuclideanSpace ℝ (Fin n))} (T : LatentTree V)
    {v₀ m x : V} {q₁ : T.adj.Walk m x}
    {s : T.adj.Walk m v₀} (hq₁ : q₁.IsPath) (hs : s.IsPath)
    (h1s : q₁.support.Disjoint s.support.tail) :
    T.treeDist v₀ x - T.treeDist m x = T.treeDist v₀ m + T.treeDist m m := by
  have hpath : (q₁.reverse.append s).IsPath :=
    (SimpleGraph.Walk.isPath_append q₁.reverse s).mpr
      ⟨hq₁.reverse, isPath_tail hs, fun z hz₁ hz₂ ↦ by
        rw [SimpleGraph.Walk.support_reverse, List.mem_reverse] at hz₁
        exact h1s hz₁ hz₂⟩
  have hdist : T.treeDist x v₀ = T.treeDist x m + T.treeDist m v₀ := by
    rw [LatentTree.treeDist, LatentTree.treeDist, LatentTree.treeDist,
      T.uniquePath_eq_of_isPath hpath,
      T.uniquePath_eq_of_isPath hq₁.reverse,
      T.uniquePath_eq_of_isPath hs,
      LatentTree.walkWeight_append]
  rw [T.treeDist_comm x v₀, T.treeDist_comm x m, T.treeDist_comm m v₀] at hdist
  rw [T.treeDist_self m, add_zero]
  linarith

private lemma treeDist_sub_eq_add_of_branch_general {n : ℕ}
    {V : Finset (EuclideanSpace ℝ (Fin n))} (T : LatentTree V)
    {v₀ m x y u : V} {q₁ : T.adj.Walk m x} {q₂ : T.adj.Walk m y}
    {s : T.adj.Walk u v₀} (hq₁ : q₁.IsPath) (hq₂ : q₂.IsPath) (hs : s.IsPath)
    (h12 : q₁.support.Disjoint q₂.support.tail)
    (h1s : q₁.support.Disjoint s.support.tail)
    (h2s : q₂.support.Disjoint s.support.tail)
    (hu : u ∈ q₂.support) :
    T.treeDist v₀ x - T.treeDist m x = T.treeDist v₀ u + T.treeDist m u := by
  classical
  by_cases hu1 : u ∈ q₁.support
  · have hu' : u ∈ m :: q₂.support.tail := support_eq_cons_tail q₂ ▸ hu
    have hum : u = m := by
      rcases List.mem_cons.mp hu' with rfl | hu_tail
      · rfl
      · exact False.elim (h12 hu1 hu_tail)
    subst hum
    exact treeDist_sub_eq_add_of_branch T hq₁ hs h1s
  · set w : T.adj.Walk x u := q₁.reverse.append (q₂.takeUntil u hu)
    have hw_path : w.IsPath := by
      refine (SimpleGraph.Walk.isPath_append q₁.reverse (q₂.takeUntil u hu)).mpr
        ⟨hq₁.reverse, isPath_tail (hq₂.takeUntil hu), fun z hz₁ hz₂ ↦ ?_⟩
      rw [SimpleGraph.Walk.support_reverse, List.mem_reverse] at hz₁
      have hz₂' : z ∈ q₂.support.tail := mem_support_tail_of_mem_takeUntil_tail q₂ hu hz₂
      exact h12 hz₁ hz₂'
    have hws : w.support.Disjoint s.support.tail := by
      intro z hzw hzs
      have hzw' := SimpleGraph.Walk.support_append q₁.reverse (q₂.takeUntil u hu) ▸ hzw
      rcases List.mem_append.mp hzw' with hz₁ | hz₂
      · rw [SimpleGraph.Walk.support_reverse, List.mem_reverse] at hz₁
        exact h1s hz₁ hzs
      · exact h2s (mem_support_of_mem_takeUntil q₂ hu (List.mem_of_mem_tail hz₂)) hzs
    have hfull : (w.append s).IsPath :=
      (SimpleGraph.Walk.isPath_append w s).mpr ⟨hw_path, isPath_tail hs, hws⟩
    have hdist_xv₀ : T.treeDist x v₀ = T.treeDist x u + T.treeDist u v₀ := by
      rw [LatentTree.treeDist, LatentTree.treeDist, LatentTree.treeDist,
        T.uniquePath_eq_of_isPath hfull,
        T.uniquePath_eq_of_isPath hw_path,
        T.uniquePath_eq_of_isPath hs,
        LatentTree.walkWeight_append]
    have hdist_xu : T.treeDist x u = T.treeDist x m + T.treeDist m u := by
      rw [LatentTree.treeDist, LatentTree.treeDist, LatentTree.treeDist,
        T.uniquePath_eq_of_isPath hw_path,
        T.uniquePath_eq_of_isPath hq₁.reverse,
        T.uniquePath_eq_of_isPath (hq₂.takeUntil hu),
        LatentTree.walkWeight_append]
    rw [T.treeDist_comm x v₀, T.treeDist_comm u v₀] at hdist_xv₀
    rw [T.treeDist_comm x m] at hdist_xu
    linarith

/-- Ultrametric inequality for tree overlap (root-based Gromov product) on `V`. -/
theorem ultrametricOverlap_min_le {n : ℕ}
    {V : Finset (EuclideanSpace ℝ (Fin n))} (T : LatentTree V) (v₀ a b c : V) :
    min ((T.treeDist v₀ a + T.treeDist v₀ b - T.treeDist a b) / 2)
        ((T.treeDist v₀ b + T.treeDist v₀ c - T.treeDist b c) / 2) ≤
      (T.treeDist v₀ a + T.treeDist v₀ c - T.treeDist a c) / 2 := by
  classical
  set p := T.uniquePath a b
  set r := T.uniquePath a c
  have hp : p.IsPath := T.uniquePath_isPath a b
  have hr : r.IsPath := T.uniquePath_isPath a c
  set k : ℕ := Nat.findGreatest (fun j ↦ r.getVert j ∈ p.support) r.length
  set m : V := r.getVert k
  have hm_p : m ∈ p.support :=
    Nat.findGreatest_spec (P := fun j ↦ r.getVert j ∈ p.support) (Nat.zero_le _) (by simp)
  set p₁ : T.adj.Walk m a := (p.takeUntil m hm_p).reverse
  set p₂ : T.adj.Walk m b := p.dropUntil m hm_p
  set p₃ : T.adj.Walk m c := r.drop k
  have hp₁ : p₁.IsPath := (hp.takeUntil hm_p).reverse
  have hp₂ : p₂.IsPath := hp.dropUntil hm_p
  have hp₃ : p₃.IsPath := hr.drop k
  have hp₁₂_path : (p₁.reverse.append p₂).IsPath := by
    simpa [p₁, p₂, SimpleGraph.Walk.reverse_reverse, SimpleGraph.Walk.take_spec p hm_p] using hp
  have hp₁₃_path : (p₁.reverse.append p₃).IsPath := by
    have htake_eq : p.takeUntil m hm_p = r.take k := by
      rw [← T.uniquePath_eq_of_isPath (hp.takeUntil hm_p),
        ← T.uniquePath_eq_of_isPath (hr.take k)]
    simpa [p₁, p₃, SimpleGraph.Walk.reverse_reverse, htake_eq, walk_take_append_drop k r] using hr
  have hp₂₃_path : (p₂.reverse.append p₃).IsPath := by
    refine (SimpleGraph.Walk.isPath_append p₂.reverse p₃).mpr
      ⟨hp₂.reverse, isPath_tail hp₃, fun z hz₂ hz₃ ↦ ?_⟩
    rw [SimpleGraph.Walk.support_reverse, List.mem_reverse] at hz₂
    have hz₂' : z ∈ p.support := mem_support_of_mem_dropUntil p hm_p hz₂
    exact disjoint_drop_support_tail_of_findGreatest r (fun v ↦ v ∈ p.support) hz₂' hz₃
  have h12 : p₁.support.Disjoint p₂.support.tail := disjoint_support_tail_of_isPath_append hp₁₂_path
  have h21 : p₂.support.Disjoint p₁.support.tail :=
    disjoint_support_tail_of_isPath_append (by simpa using hp₁₂_path.reverse)
  have h13 : p₁.support.Disjoint p₃.support.tail := disjoint_support_tail_of_isPath_append hp₁₃_path
  have h31 : p₃.support.Disjoint p₁.support.tail :=
    disjoint_support_tail_of_isPath_append (by simpa using hp₁₃_path.reverse)
  have h23 : p₂.support.Disjoint p₃.support.tail := disjoint_support_tail_of_isPath_append hp₂₃_path
  have h32 : p₃.support.Disjoint p₂.support.tail :=
    disjoint_support_tail_of_isPath_append (by simpa using hp₂₃_path.reverse)
  have hd_ab : T.treeDist a b = T.treeDist m a + T.treeDist m b := by
    rw [treeDist_eq_add_of_mem_support T hp hm_p, T.treeDist_comm a m]
  have hd_ac : T.treeDist a c = T.treeDist m a + T.treeDist m c := by
    rw [treeDist_eq_add_of_nat T hr k, T.treeDist_comm a m]
  have hd_bc : T.treeDist b c = T.treeDist m b + T.treeDist m c := by
    rw [LatentTree.treeDist, LatentTree.treeDist, LatentTree.treeDist,
      T.uniquePath_eq_of_isPath hp₂₃_path,
      T.uniquePath_eq_of_isPath hp₂,
      T.uniquePath_eq_of_isPath hp₃,
      LatentTree.walkWeight_append, LatentTree.walkWeight_reverse]
  set s := T.uniquePath m v₀
  have hs : s.IsPath := T.uniquePath_isPath m v₀
  let P : V → Prop := fun v ↦ v ∈ p₁.support ∨ v ∈ p₂.support ∨ v ∈ p₃.support
  set k' : ℕ := Nat.findGreatest (fun j ↦ P (s.getVert j)) s.length
  set u : V := s.getVert k'
  have huP : P u :=
    Nat.findGreatest_spec (P := fun j ↦ P (s.getVert j)) (Nat.zero_le _) (by simp [P])
  have hs_drop : (s.drop k').IsPath := hs.drop k'
  have h1s : p₁.support.Disjoint (s.drop k').support.tail := fun z hz₁ hzs ↦
    disjoint_drop_support_tail_of_findGreatest s P (Or.inl hz₁) hzs
  have h2s : p₂.support.Disjoint (s.drop k').support.tail := fun z hz₂ hzs ↦
    disjoint_drop_support_tail_of_findGreatest s P (Or.inr (Or.inl hz₂)) hzs
  have h3s : p₃.support.Disjoint (s.drop k').support.tail := fun z hz₃ hzs ↦
    disjoint_drop_support_tail_of_findGreatest s P (Or.inr (Or.inr hz₃)) hzs
  have hb_le : T.treeDist v₀ b - T.treeDist m b ≤ T.treeDist v₀ u + T.treeDist m u :=
    treeDist_sub_le_add T v₀ m u b
  have hmax : T.treeDist v₀ b - T.treeDist m b ≤
      max (T.treeDist v₀ a - T.treeDist m a) (T.treeDist v₀ c - T.treeDist m c) := by
    rcases huP with hu₁ | hu₂ | hu₃
    · have hc_eq := treeDist_sub_eq_add_of_branch_general T hp₃ hp₁ hs_drop h31 h3s h1s hu₁
      exact (hb_le.trans_eq hc_eq.symm).trans (le_max_right _ _)
    · have ha_eq := treeDist_sub_eq_add_of_branch_general T hp₁ hp₂ hs_drop h12 h1s h2s hu₂
      exact (hb_le.trans_eq ha_eq.symm).trans (le_max_left _ _)
    · have ha_eq := treeDist_sub_eq_add_of_branch_general T hp₁ hp₃ hs_drop h13 h1s h3s hu₃
      exact (hb_le.trans_eq ha_eq.symm).trans (le_max_left _ _)
  rw [hd_ab, hd_ac, hd_bc]
  rcases le_max_iff.mp hmax with hba | hbc
  · exact (min_le_right _ _).trans (by linarith)
  · exact (min_le_left _ _).trans (by linarith)

/-- Ultrametric overlap data on `V` induced by a rooted latent tree `(T, v₀)`. -/
noncomputable def ultrametricOverlap {n : ℕ}
    {V : Finset (EuclideanSpace ℝ (Fin n))} (T : LatentTree V) (v₀ : V) :
    Metric.UltrametricOverlap V where
  depth u := T.treeDist v₀ u
  overlap u w := (T.treeDist v₀ u + T.treeDist v₀ w - T.treeDist u w) / 2
  overlap_nonneg u w := by
    have h := T.treeDist_triangle u v₀ w
    rw [T.treeDist_comm u v₀] at h
    linarith
  overlap_comm u w := by
    rw [T.treeDist_comm u w, add_comm (T.treeDist v₀ u)]
  overlap_self u := by
    rw [T.treeDist_self u]
    ring
  overlap_le_left u w := by
    have h := T.treeDist_triangle v₀ u w
    linarith
  min_le_overlap a b c := ultrametricOverlap_min_le T v₀ a b c

@[simp]
theorem ultrametricOverlap_depth {n : ℕ}
    {V : Finset (EuclideanSpace ℝ (Fin n))} (T : LatentTree V) (v₀ u : V) :
    (ultrametricOverlap T v₀).depth u = T.treeDist v₀ u := rfl

@[simp]
theorem ultrametricOverlap_overlap {n : ℕ}
    {V : Finset (EuclideanSpace ℝ (Fin n))} (T : LatentTree V) (v₀ u w : V) :
    (ultrametricOverlap T v₀).overlap u w =
      (T.treeDist v₀ u + T.treeDist v₀ w - T.treeDist u w) / 2 := rfl

/-- Weighted $\mathbb{R}$-tree realization `(X_T, d_{X_T})` of a latent tree `T` rooted at
`v₀ : V`. -/
def WeightedTreeRealization {n : ℕ}
    {V : Finset (EuclideanSpace ℝ (Fin n))} (T : LatentTree V) (v₀ : V) : Type :=
  Metric.UltrametricTree (ultrametricOverlap T v₀)

/-- Metric space structure on `WeightedTreeRealization T v₀`. -/
noncomputable instance instMetricSpaceWeightedTreeRealization {n : ℕ}
    {V : Finset (EuclideanSpace ℝ (Fin n))} (T : LatentTree V) (v₀ : V) :
    MetricSpace (WeightedTreeRealization T v₀) :=
  Metric.UltrametricTree.metricSpace (ultrametricOverlap T v₀)

/-- Real-tree (`IsRealTree`) instance on `WeightedTreeRealization T v₀`. -/
noncomputable instance instIsRealTreeWeightedTreeRealization {n : ℕ}
    {V : Finset (EuclideanSpace ℝ (Fin n))} (T : LatentTree V) (v₀ : V) :
    Metric.IsRealTree (WeightedTreeRealization T v₀) where
  toIsGeodesicSpace := Metric.UltrametricTree.isGeodesicSpace (ultrametricOverlap T v₀)
  isGromovHyperbolicWith_zero := by
    have _ : Nonempty V := T.isTree.connected.nonempty
    exact Metric.UltrametricTree.isGromovHyperbolicWith_zero (ultrametricOverlap T v₀)

/-- Canonical vertex embedding `TreeVertex T → WeightedTreeRealization T v₀`. -/
noncomputable def weightedTreeRealizationEmbed {n : ℕ}
    {V : Finset (EuclideanSpace ℝ (Fin n))} (T : LatentTree V) (v₀ : V) :
    TreeVertex T → WeightedTreeRealization T v₀ :=
  fun v ↦ Metric.UltrametricTree.embed (ultrametricOverlap T v₀) v.val

/-- The canonical embedding `weightedTreeRealizationEmbed T v₀` is an isometry from
`(V, d_T)` into `WeightedTreeRealization T v₀`. -/
theorem isometry_weightedTreeRealizationEmbed {n : ℕ}
    {V : Finset (EuclideanSpace ℝ (Fin n))} (T : LatentTree V) (v₀ : V) :
    Isometry (weightedTreeRealizationEmbed T v₀) := by
  refine Isometry.of_dist_eq fun u v ↦ ?_
  have hdist :
      dist (weightedTreeRealizationEmbed T v₀ u) (weightedTreeRealizationEmbed T v₀ v) =
        (ultrametricOverlap T v₀).depth u.val + (ultrametricOverlap T v₀).depth v.val -
          2 * (ultrametricOverlap T v₀).overlap u.val v.val :=
    Metric.UltrametricTree.dist_embed (ultrametricOverlap T v₀) u.val v.val
  rw [hdist, ultrametricOverlap_depth, ultrametricOverlap_depth, ultrametricOverlap_overlap,
    treeVertex_dist_eq]
  ring

@[simp]
theorem dist_weightedTreeRealizationEmbed {n : ℕ}
    {V : Finset (EuclideanSpace ℝ (Fin n))} (T : LatentTree V) (v₀ : V) (u v : V) :
    dist (weightedTreeRealizationEmbed T v₀ ⟨u⟩) (weightedTreeRealizationEmbed T v₀ ⟨v⟩) =
      T.treeDist u v :=
  (isometry_weightedTreeRealizationEmbed T v₀).dist_eq ⟨u⟩ ⟨v⟩

/-- Valency of a topological (or metric) space `X` at a point `x : X`, defined as the cardinality
of the set of connected components of `X \ {x}`. -/
noncomputable def pointValency (X : Type*) [TopologicalSpace X] (x : X) : Cardinal :=
  Cardinal.mk {C : Set X | ∃ y ∈ ({x}ᶜ : Set X), C = connectedComponentIn ({x}ᶜ : Set X) y}

/-- Definitional unfolding of `pointValency`. -/
theorem pointValency_def (X : Type*) [TopologicalSpace X] (x : X) :
    pointValency X x =
      Cardinal.mk {C : Set X | ∃ y ∈ ({x}ᶜ : Set X), C = connectedComponentIn ({x}ᶜ : Set X) y} :=
  rfl

/-- If `X \ {x}` is nonempty and preconnected, then `pointValency X x = 1`. -/
theorem pointValency_eq_one_of_isPreconnected {X : Type*} [TopologicalSpace X] (x : X)
    (hne : ({x}ᶜ : Set X).Nonempty) (hconn : IsPreconnected ({x}ᶜ : Set X)) :
    pointValency X x = 1 := by
  have hset :
      {C : Set X | ∃ y ∈ ({x}ᶜ : Set X), C = connectedComponentIn ({x}ᶜ : Set X) y} =
        {({x}ᶜ : Set X)} := by
    ext C
    simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff]
    constructor
    · rintro ⟨y, hy, rfl⟩
      exact hconn.connectedComponentIn hy
    · rintro rfl
      obtain ⟨y, hy⟩ := hne
      exact ⟨y, hy, (hconn.connectedComponentIn hy).symm⟩
  rw [pointValency_def, hset, Cardinal.mk_singleton]

end WeightedRealization

end Papers.arxiv_2308_09250
