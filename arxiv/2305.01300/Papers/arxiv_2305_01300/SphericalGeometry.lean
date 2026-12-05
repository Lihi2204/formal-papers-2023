module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Andrea Adriani, Alberto G. Setti, "The
   L^1-Liouville property on graphs", arXiv:2305.01300, https://arxiv.org/abs/2305.01300, DOI:
   https://doi.org/10.1007/s00041-023-10025-3. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2305_01300.Defs

/-!
# Combinatorial Spherical Geometry, Curvatures, Model Graphs, and Comparison Predicates

Combinatorial balls and spheres, sphere and ball measures, inner and outer curvatures, radial
Laplacian identities, boundary fluxes, weakly spherically symmetric (model) graphs, antitree
predicates, and curvature-growth comparison predicates for weighted graphs $G = (V, b, m)$,
following A. Adriani and A. G. Setti, *The $L^1$-Liouville property on graphs*
(`arXiv:2305.01300v1`).

## Main declarations

- **Balls, spheres, and measures**: `graphBall`, `graphSphere`, `sphereMeasure`, `ballMeasure`,
  `finite_graphSphere`, `finite_graphBall`, `nonempty_graphSphere_of_infinite`,
  `ballMeasure_eq_sum_sphereMeasure`, `graphBall_subset_subgraphInterior_graphBall_succ`.
- **Curvatures and radial Laplacian**: `outerCurvature`, `innerCurvature`,
  `formalLaplacian_div_of_radial`, `formalLaplacian_div_of_radial_root`, `laplacian_of_radial`,
  `laplacian_of_radial_root`.
- **Boundary flux and model graphs**: `sphereBoundaryFlux`, `IsModelGraph`,
  `modelOuterCurvature`, `modelInnerCurvature`, `outerCurvature_eq_modelOuterCurvature`,
  `innerCurvature_eq_modelInnerCurvature`, `modelOuterCurvature_mul_sphereMeasure`,
  `modelInnerCurvature_succ_mul_sphereMeasure`.
- **Antitree predicates**: `IsAntitree`, `HasNoSphereEdges`.
- **Curvature comparison predicates**: `HasStrongerCurvatureFrom`, `HasWeakerCurvatureFrom`,
  `HasStrongerCurvatureOutside`, `HasWeakerCurvatureOutside`, `HasStrongerCurvature`,
  `HasWeakerCurvature`.

## Source correspondence

Corresponds to A. Adriani and A. G. Setti, *The $L^1$-Liouville property on graphs*,
`arXiv:2305.01300v1`: Section 2 (balls, spheres, curvatures, model graphs), Section 3.1
(antitree definition and no-spherical-edges condition), and Section 4 (Definition 4.1:
stronger and weaker curvature growth comparison predicates).
-/

public section

namespace Papers.arxiv_2305_01300

open WeightedGraph

/-! ### Combinatorial Balls, Spheres, Curvatures, Boundary Flux, and Model Graphs -/

section BallsSpheresCurvatures

variable {X : Type*} {b : X → X → ℝ}

/-- The closed combinatorial ball $B_r(x_0) = \{y \in X \mid d(x_0, y) \le r\}$. -/
def graphBall (b : X → X → ℝ) (hb : IsGraphWeight b) (x₀ : X) (r : ℕ) : Set X :=
  {y | (supportGraph b hb).dist x₀ y ≤ r}

lemma graphBall_def (b : X → X → ℝ) (hb : IsGraphWeight b) (x₀ : X) (r : ℕ) :
    graphBall b hb x₀ r = {y | (supportGraph b hb).dist x₀ y ≤ r} := by
  rfl

@[simp, grind =]
lemma mem_graphBall_iff (b : X → X → ℝ) (hb : IsGraphWeight b) (x₀ : X) (r : ℕ) (y : X) :
    y ∈ graphBall b hb x₀ r ↔ (supportGraph b hb).dist x₀ y ≤ r :=
  Iff.rfl

/-- The combinatorial sphere $S_r(x_0) = \{y \in X \mid d(x_0, y) = r\}$. -/
def graphSphere (b : X → X → ℝ) (hb : IsGraphWeight b) (x₀ : X) (r : ℕ) : Set X :=
  {y | (supportGraph b hb).dist x₀ y = r}

lemma graphSphere_def (b : X → X → ℝ) (hb : IsGraphWeight b) (x₀ : X) (r : ℕ) :
    graphSphere b hb x₀ r = {y | (supportGraph b hb).dist x₀ y = r} := by
  rfl

@[simp, grind =]
lemma mem_graphSphere_iff (b : X → X → ℝ) (hb : IsGraphWeight b) (x₀ : X) (r : ℕ) (y : X) :
    y ∈ graphSphere b hb x₀ r ↔ (supportGraph b hb).dist x₀ y = r :=
  Iff.rfl

lemma mem_graphBall_self (hb : IsGraphWeight b) (x₀ : X) (r : ℕ) :
    x₀ ∈ graphBall b hb x₀ r := by
  simp

lemma mem_graphSphere_self (hb : IsGraphWeight b) (x₀ : X) :
    x₀ ∈ graphSphere b hb x₀ 0 := by
  simp

lemma graphBall_mono (hb : IsGraphWeight b) (x₀ : X) {r₁ r₂ : ℕ} (h : r₁ ≤ r₂) :
    graphBall b hb x₀ r₁ ⊆ graphBall b hb x₀ r₂ :=
  fun _ hy ↦ le_trans hy h

lemma graphSphere_subset_graphBall (hb : IsGraphWeight b) (x₀ : X) (r : ℕ) :
    graphSphere b hb x₀ r ⊆ graphBall b hb x₀ r :=
  fun _ hy ↦ le_of_eq hy

/-- On a connected graph, the sphere of radius $0$ is the singleton $\{x_0\}$. -/
theorem graphSphere_zero_of_connected (hb : IsGraphWeight b)
    (hconn : (supportGraph b hb).Connected) (x₀ : X) :
    graphSphere b hb x₀ 0 = {x₀} := by
  ext y
  rw [mem_graphSphere_iff, Set.mem_singleton_iff, hconn.dist_eq_zero_iff, eq_comm]

/-- A closed ball is the finite union of spheres of radii $k \le r$. -/
theorem graphBall_eq_biUnion_graphSphere (hb : IsGraphWeight b) (x₀ : X) (r : ℕ) :
    graphBall b hb x₀ r = ⋃ k ∈ Finset.range (r + 1), graphSphere b hb x₀ k := by
  ext y
  simp only [mem_graphBall_iff, Set.mem_iUnion, Finset.mem_range, mem_graphSphere_iff,
    Nat.lt_succ_iff]
  exact ⟨fun h ↦ ⟨(supportGraph b hb).dist x₀ y, h, rfl⟩, fun ⟨_, hk, heq⟩ ↦ heq ▸ hk⟩

/-- Spheres of distinct radii are pairwise disjoint. -/
theorem pairwise_disjoint_graphSphere (hb : IsGraphWeight b) (x₀ : X) :
    Pairwise fun r₁ r₂ : ℕ ↦ Disjoint (graphSphere b hb x₀ r₁) (graphSphere b hb x₀ r₂) :=
  fun _ _ hne ↦ Set.disjoint_left.mpr fun _ h1 h2 ↦ hne (h1.symm.trans h2)

/-- Adjacent vertices have combinatorial distances from $x_0$ differing by at most $1$. -/
theorem dist_trichotomy_of_adj (hb : IsGraphWeight b)
    (hconn : (supportGraph b hb).Connected) (x₀ : X) {x y : X}
    (hadj : (supportGraph b hb).Adj x y) :
    (supportGraph b hb).dist x₀ y = (supportGraph b hb).dist x₀ x ∨
      (supportGraph b hb).dist x₀ y = (supportGraph b hb).dist x₀ x + 1 ∨
      (supportGraph b hb).dist x₀ y + 1 = (supportGraph b hb).dist x₀ x := by
  have ht1 := hconn.dist_triangle (u := x₀) (v := x) (w := y)
  have ht2 := hconn.dist_triangle (u := x₀) (v := y) (w := x)
  rw [SimpleGraph.dist_eq_one_iff_adj.mpr hadj] at ht1
  rw [SimpleGraph.dist_eq_one_iff_adj.mpr hadj.symm] at ht2
  omega

/-- Every vertex in $S_{r+1}(x_0)$ is adjacent to some vertex in $S_r(x_0)$. -/
theorem exists_adj_graphSphere_of_succ (hb : IsGraphWeight b)
    (hconn : (supportGraph b hb).Connected) (x₀ : X) {r : ℕ} {y : X}
    (hy : y ∈ graphSphere b hb x₀ (r + 1)) :
    ∃ x ∈ graphSphere b hb x₀ r, (supportGraph b hb).Adj x y := by
  obtain ⟨p, hp⟩ := hconn.exists_walk_length_eq_dist x₀ y
  have hlen : p.length = r + 1 := hp.trans hy
  have hadj : (supportGraph b hb).Adj (p.getVert r) y := by
    have h1 := p.adj_getVert_succ (show r < p.length by omega)
    rwa [show p.getVert (r + 1) = y by rw [← hlen]; exact p.getVert_length] at h1
  have hsub := SimpleGraph.length_eq_dist_of_subwalk hp (SimpleGraph.Walk.isSubwalk_take p r)
  have htake : (p.take r).length = r := by
    rw [SimpleGraph.Walk.take_length]
    omega
  exact ⟨p.getVert r, hsub.symm.trans htake, hadj⟩

/-- On a connected locally finite weighted graph, every sphere $S_r(x_0)$ is finite. -/
theorem finite_graphSphere (hb : IsGraphWeight b) (hfin : IsLocallyFiniteWeight b)
    (hconn : (supportGraph b hb).Connected) (x₀ : X) (r : ℕ) :
    (graphSphere b hb x₀ r).Finite := by
  induction r with
  | zero =>
    rw [graphSphere_zero_of_connected hb hconn x₀]
    exact Set.finite_singleton x₀
  | succ r ih =>
    refine (ih.biUnion fun x _ ↦ hfin x).subset fun y hy ↦ ?_
    obtain ⟨x, hx, hadj⟩ := exists_adj_graphSphere_of_succ hb hconn x₀ hy
    exact Set.mem_iUnion₂.mpr ⟨x, hx, ne_of_gt hadj⟩

/-- On a connected locally finite weighted graph, every closed ball $B_r(x_0)$ is finite. -/
theorem finite_graphBall (hb : IsGraphWeight b) (hfin : IsLocallyFiniteWeight b)
    (hconn : (supportGraph b hb).Connected) (x₀ : X) (r : ℕ) :
    (graphBall b hb x₀ r).Finite := by
  rw [graphBall_eq_biUnion_graphSphere hb x₀ r]
  exact (Finset.range (r + 1)).finite_toSet.biUnion fun k _ ↦ finite_graphSphere hb hfin hconn x₀ k

/-- Combinatorial balls exhaust the vertex set $X$. -/
theorem iUnion_graphBall (hb : IsGraphWeight b) (x₀ : X) :
    ⋃ r : ℕ, graphBall b hb x₀ r = Set.univ := by
  ext y
  simp only [Set.mem_iUnion, mem_graphBall_iff, Set.mem_univ, iff_true]
  exact ⟨(supportGraph b hb).dist x₀ y, le_rfl⟩

/-- On an infinite connected locally finite weighted graph, every sphere $S_r(x_0)$ is nonempty. -/
theorem nonempty_graphSphere_of_infinite [Infinite X] (hb : IsGraphWeight b)
    (hfin : IsLocallyFiniteWeight b) (hconn : (supportGraph b hb).Connected) (x₀ : X) (r : ℕ) :
    (graphSphere b hb x₀ r).Nonempty := by
  obtain ⟨z, hz⟩ := (finite_graphBall hb hfin hconn x₀ r).infinite_compl.nonempty
  have hgt : r < (supportGraph b hb).dist x₀ z := by
    rw [Set.mem_compl_iff, mem_graphBall_iff] at hz
    omega
  obtain ⟨p, hp⟩ := hconn.exists_walk_length_eq_dist x₀ z
  have hsub := SimpleGraph.length_eq_dist_of_subwalk hp (SimpleGraph.Walk.isSubwalk_take p r)
  have htake : (p.take r).length = r := by
    rw [SimpleGraph.Walk.take_length]
    omega
  exact ⟨p.getVert r, hsub.symm.trans htake⟩

/-- On a connected graph, $B_r(x_0) \subseteq \mathrm{int}\, B_{r+1}(x_0)$. -/
theorem graphBall_subset_subgraphInterior_graphBall_succ (hb : IsGraphWeight b)
    (hconn : (supportGraph b hb).Connected) (x₀ : X) (r : ℕ) :
    graphBall b hb x₀ r ⊆ subgraphInterior b (graphBall b hb x₀ (r + 1)) := fun y hy ↦ by
  rw [mem_subgraphInterior_iff]
  refine ⟨le_trans hy (Nat.le_succ r), fun x hx ↦ ?_⟩
  by_contra hne
  have hadj : (supportGraph b hb).Adj y x := by
    rw [supportGraph_adj, hb.symm]
    exact lt_of_le_of_ne (hb.nonneg x y) (Ne.symm hne)
  have htri := dist_trichotomy_of_adj hb hconn x₀ hadj
  rw [mem_graphBall_iff] at hy hx
  omega

/-- The sphere measure $m(S_r(x_0)) = \sum_{x \in S_r(x_0)} m(x)$. -/
noncomputable def sphereMeasure (b : X → X → ℝ) (hb : IsGraphWeight b) (m : X → ℝ) (x₀ : X)
    (r : ℕ) : ℝ :=
  ∑' x : X, by classical exact if x ∈ graphSphere b hb x₀ r then m x else 0

lemma sphereMeasure_def (b : X → X → ℝ) (hb : IsGraphWeight b) (m : X → ℝ) (x₀ : X) (r : ℕ) :
    sphereMeasure b hb m x₀ r =
      ∑' x : X, by classical exact if x ∈ graphSphere b hb x₀ r then m x else 0 := by
  rfl

/-- The ball measure $m(B_r(x_0)) = \sum_{x \in B_r(x_0)} m(x)$. -/
noncomputable def ballMeasure (b : X → X → ℝ) (hb : IsGraphWeight b) (m : X → ℝ) (x₀ : X)
    (r : ℕ) : ℝ :=
  ∑' x : X, by classical exact if x ∈ graphBall b hb x₀ r then m x else 0

lemma ballMeasure_def (b : X → X → ℝ) (hb : IsGraphWeight b) (m : X → ℝ) (x₀ : X) (r : ℕ) :
    ballMeasure b hb m x₀ r =
      ∑' x : X, by classical exact if x ∈ graphBall b hb x₀ r then m x else 0 := by
  rfl

/-- Finite-sum formula for `sphereMeasure` when $S_r(x_0)$ is finite. -/
theorem sphereMeasure_eq_sum (hb : IsGraphWeight b) (m : X → ℝ) (x₀ : X) (r : ℕ)
    (hS : (graphSphere b hb x₀ r).Finite) :
    sphereMeasure b hb m x₀ r = ∑ x ∈ hS.toFinset, m x := by
  classical
  rw [sphereMeasure_def, tsum_eq_sum (s := hS.toFinset)]
  · exact Finset.sum_congr rfl fun x hx ↦ by simp [hS.mem_toFinset.mp hx]
  · intro x hx
    simp [show x ∉ graphSphere b hb x₀ r from fun h ↦ hx (hS.mem_toFinset.mpr h)]

/-- Finite-sum formula for `ballMeasure` when $B_r(x_0)$ is finite. -/
theorem ballMeasure_eq_sum (hb : IsGraphWeight b) (m : X → ℝ) (x₀ : X) (r : ℕ)
    (hB : (graphBall b hb x₀ r).Finite) :
    ballMeasure b hb m x₀ r = ∑ x ∈ hB.toFinset, m x := by
  classical
  rw [ballMeasure_def, tsum_eq_sum (s := hB.toFinset)]
  · exact Finset.sum_congr rfl fun x hx ↦ by simp [hB.mem_toFinset.mp hx]
  · intro x hx
    simp [show x ∉ graphBall b hb x₀ r from fun h ↦ hx (hB.mem_toFinset.mpr h)]

/-- At radius $0$ on a connected graph, `sphereMeasure` equals $m(x_0)$. -/
theorem sphereMeasure_zero (hb : IsGraphWeight b) (hconn : (supportGraph b hb).Connected)
    (m : X → ℝ) (x₀ : X) :
    sphereMeasure b hb m x₀ 0 = m x₀ := by
  classical
  have hS : (graphSphere b hb x₀ 0).Finite := by
    rw [graphSphere_zero_of_connected hb hconn x₀]
    exact Set.finite_singleton x₀
  rw [sphereMeasure_eq_sum hb m x₀ 0 hS]
  have hto : hS.toFinset = {x₀} := by
    ext x
    rw [hS.mem_toFinset, graphSphere_zero_of_connected hb hconn x₀,
      Set.mem_singleton_iff, Finset.mem_singleton]
  rw [hto, Finset.sum_singleton]

/-- Shell decomposition of ball measure: $m(B_r(x_0)) = \sum_{k=0}^r m(S_k(x_0))$. -/
theorem ballMeasure_eq_sum_sphereMeasure (hb : IsGraphWeight b) (hfin : IsLocallyFiniteWeight b)
    (hconn : (supportGraph b hb).Connected) (m : X → ℝ) (x₀ : X) (r : ℕ) :
    ballMeasure b hb m x₀ r = ∑ k ∈ Finset.range (r + 1), sphereMeasure b hb m x₀ k := by
  classical
  have hB := finite_graphBall hb hfin hconn x₀ r
  have hS : ∀ k, (graphSphere b hb x₀ k).Finite := finite_graphSphere hb hfin hconn x₀
  rw [ballMeasure_eq_sum hb m x₀ r hB]
  have hto : hB.toFinset = (Finset.range (r + 1)).biUnion fun k ↦ (hS k).toFinset := by
    ext x
    simp only [hB.mem_toFinset, Finset.mem_biUnion, Finset.mem_range, (hS _).mem_toFinset,
      mem_graphBall_iff, mem_graphSphere_iff, Nat.lt_succ_iff]
    exact ⟨fun h ↦ ⟨(supportGraph b hb).dist x₀ x, h, rfl⟩, fun ⟨_, hk, heq⟩ ↦ heq ▸ hk⟩
  rw [hto, Finset.sum_biUnion]
  · exact Finset.sum_congr rfl fun k _ ↦ (sphereMeasure_eq_sum hb m x₀ k (hS k)).symm
  · intro i _ j _ hij
    exact Finset.disjoint_left.mpr fun x hi hj ↦ Set.disjoint_left.mp
      (pairwise_disjoint_graphSphere hb x₀ hij) ((hS i).mem_toFinset.mp hi)
      ((hS j).mem_toFinset.mp hj)

lemma ballMeasure_succ (hb : IsGraphWeight b) (hfin : IsLocallyFiniteWeight b)
    (hconn : (supportGraph b hb).Connected) (m : X → ℝ) (x₀ : X) (r : ℕ) :
    ballMeasure b hb m x₀ (r + 1) = ballMeasure b hb m x₀ r + sphereMeasure b hb m x₀ (r + 1) := by
  rw [ballMeasure_eq_sum_sphereMeasure hb hfin hconn m x₀ (r + 1),
    ballMeasure_eq_sum_sphereMeasure hb hfin hconn m x₀ r, Finset.sum_range_succ]

/-- Positivity of `sphereMeasure` on a nonempty finite sphere when $m > 0$. -/
theorem sphereMeasure_pos (hb : IsGraphWeight b) {m : X → ℝ} (hm : ∀ x, 0 < m x) (x₀ : X)
    (r : ℕ) (hS : (graphSphere b hb x₀ r).Finite) (hne : (graphSphere b hb x₀ r).Nonempty) :
    0 < sphereMeasure b hb m x₀ r := by
  rw [sphereMeasure_eq_sum hb m x₀ r hS]
  obtain ⟨x, hx⟩ := hne
  exact Finset.sum_pos (fun y _ ↦ hm y) ⟨x, hS.mem_toFinset.mpr hx⟩

/-- Positivity of `ballMeasure` on a connected locally finite graph when $m > 0$. -/
theorem ballMeasure_pos (hb : IsGraphWeight b) (hfin : IsLocallyFiniteWeight b)
    (hconn : (supportGraph b hb).Connected) {m : X → ℝ} (hm : ∀ x, 0 < m x) (x₀ : X) (r : ℕ) :
    0 < ballMeasure b hb m x₀ r := by
  have hB := finite_graphBall hb hfin hconn x₀ r
  rw [ballMeasure_eq_sum hb m x₀ r hB]
  exact Finset.sum_pos (fun y _ ↦ hm y) ⟨x₀, hB.mem_toFinset.mpr (mem_graphBall_self hb x₀ r)⟩

/-- Outer curvature $k_+(x) = \frac{1}{m(x)} \sum_{y : d(x_0, y) = d(x_0, x) + 1} b(x, y)$. -/
noncomputable def outerCurvature (b : X → X → ℝ) (hb : IsGraphWeight b) (m : X → ℝ)
    (x₀ x : X) : ℝ :=
  (∑' y : X, if (supportGraph b hb).dist x₀ y = (supportGraph b hb).dist x₀ x + 1
    then b x y else 0) / m x

lemma outerCurvature_def (b : X → X → ℝ) (hb : IsGraphWeight b) (m : X → ℝ) (x₀ x : X) :
    outerCurvature b hb m x₀ x =
      (∑' y : X, if (supportGraph b hb).dist x₀ y = (supportGraph b hb).dist x₀ x + 1
        then b x y else 0) / m x := by
  rfl

/-- Inner curvature $k_-(x) = \frac{1}{m(x)} \sum_{y : d(x_0, y) + 1 = d(x_0, x)} b(x, y)$. -/
noncomputable def innerCurvature (b : X → X → ℝ) (hb : IsGraphWeight b) (m : X → ℝ)
    (x₀ x : X) : ℝ :=
  (∑' y : X, if (supportGraph b hb).dist x₀ y + 1 = (supportGraph b hb).dist x₀ x
    then b x y else 0) / m x

lemma innerCurvature_def (b : X → X → ℝ) (hb : IsGraphWeight b) (m : X → ℝ) (x₀ x : X) :
    innerCurvature b hb m x₀ x =
      (∑' y : X, if (supportGraph b hb).dist x₀ y + 1 = (supportGraph b hb).dist x₀ x
        then b x y else 0) / m x := by
  rfl

@[simp]
lemma innerCurvature_self (b : X → X → ℝ) (hb : IsGraphWeight b) (m : X → ℝ) (x₀ : X) :
    innerCurvature b hb m x₀ x₀ = 0 := by
  simp [innerCurvature_def]

lemma outerCurvature_nonneg (hb : IsGraphWeight b) {m : X → ℝ} (hm : ∀ x, 0 ≤ m x) (x₀ x : X) :
    0 ≤ outerCurvature b hb m x₀ x :=
  div_nonneg (tsum_nonneg fun y ↦ by split_ifs <;> [exact hb.nonneg x y; exact le_rfl]) (hm x)

lemma innerCurvature_nonneg (hb : IsGraphWeight b) {m : X → ℝ} (hm : ∀ x, 0 ≤ m x) (x₀ x : X) :
    0 ≤ innerCurvature b hb m x₀ x :=
  div_nonneg (tsum_nonneg fun y ↦ by split_ifs <;> [exact hb.nonneg x y; exact le_rfl]) (hm x)

private lemma summable_of_ite_weight (hfin : IsLocallyFiniteWeight b) (p : X → Prop)
    [DecidablePred p] (x : X) : Summable (fun y : X ↦ if p y then b x y else 0) :=
  summable_of_ne_finset_zero (s := (hfin x).toFinset) fun y hy ↦ by
    have h0 : b x y = 0 := by by_contra hne; exact hy ((hfin x).mem_toFinset.mpr hne)
    simp [h0]

/-- Radial Laplacian identity at $x \in S_r(x_0)$ ($r \ge 1$): if $f(y) = \varphi(d(x_0, y))$,
then $(L_b f)(x) / m(x) = k_+(x)(\varphi(r) - \varphi(r + 1)) +
k_-(x)(\varphi(r) - \varphi(r - 1))$. -/
theorem formalLaplacian_div_of_radial (hb : IsGraphWeight b) (hfin : IsLocallyFiniteWeight b)
    (hconn : (supportGraph b hb).Connected) (m : X → ℝ) (x₀ x : X) {r : ℕ} (hr : 1 ≤ r)
    (hx : x ∈ graphSphere b hb x₀ r) {f : X → ℝ} {φ : ℕ → ℝ}
    (hf : ∀ y, f y = φ ((supportGraph b hb).dist x₀ y)) :
    formalLaplacian b f x / m x =
      outerCurvature b hb m x₀ x * (φ r - φ (r + 1)) +
        innerCurvature b hb m x₀ x * (φ r - φ (r - 1)) := by
  have hdx : (supportGraph b hb).dist x₀ x = r := hx
  have hs1 := (summable_of_ite_weight hfin
    (fun y ↦ (supportGraph b hb).dist x₀ y = r + 1) x).mul_right (φ r - φ (r + 1))
  have hs2 := (summable_of_ite_weight hfin
    (fun y ↦ (supportGraph b hb).dist x₀ y + 1 = r) x).mul_right (φ r - φ (r - 1))
  have hterm : ∀ y : X, b x y * (f x - f y) =
      (if (supportGraph b hb).dist x₀ y = r + 1 then b x y else 0) * (φ r - φ (r + 1)) +
        (if (supportGraph b hb).dist x₀ y + 1 = r then b x y else 0) * (φ r - φ (r - 1)) := by
    intro y
    by_cases h0 : b x y = 0
    · simp [h0]
    · have hadj : (supportGraph b hb).Adj x y := lt_of_le_of_ne (hb.nonneg x y) (Ne.symm h0)
      have htri := dist_trichotomy_of_adj hb hconn x₀ hadj
      rw [hdx] at htri
      rw [hf x, hf y, hdx]
      rcases htri with heq | hup | hdn
      · simp [heq]
      · simp [hup]
        omega
      · have hdy : (supportGraph b hb).dist x₀ y = r - 1 := by omega
        simp [hdy, (by omega : r - 1 + 1 = r)]
  rw [formalLaplacian_def, tsum_congr hterm, hs1.tsum_add hs2, tsum_mul_right, tsum_mul_right,
    outerCurvature_def, innerCurvature_def, hdx]
  ring

/-- Radial Laplacian identity at the root $x_0$: if $f(y) = \varphi(d(x_0, y))$, then
$(L_b f)(x_0) / m(x_0) = k_+(x_0)(\varphi(0) - \varphi(1))$. -/
theorem formalLaplacian_div_of_radial_root (hb : IsGraphWeight b)
    (m : X → ℝ) (x₀ : X) {f : X → ℝ} {φ : ℕ → ℝ}
    (hf : ∀ y, f y = φ ((supportGraph b hb).dist x₀ y)) :
    formalLaplacian b f x₀ / m x₀ = outerCurvature b hb m x₀ x₀ * (φ 0 - φ 1) := by
  have hterm : ∀ y : X, b x₀ y * (f x₀ - f y) =
      (if (supportGraph b hb).dist x₀ y = 1 then b x₀ y else 0) * (φ 0 - φ 1) := by
    intro y
    by_cases h0 : b x₀ y = 0
    · simp [h0]
    · have hadj : (supportGraph b hb).Adj x₀ y := lt_of_le_of_ne (hb.nonneg x₀ y) (Ne.symm h0)
      rw [hf x₀, hf y, SimpleGraph.dist_self, SimpleGraph.dist_eq_one_iff_adj.mpr hadj]
      simp
  rw [formalLaplacian_def, tsum_congr hterm, tsum_mul_right, outerCurvature_def,
    SimpleGraph.dist_self, zero_add]
  ring

/-- Measure-normalized radial Laplacian identity at $x \in S_r(x_0)$ ($r \ge 1$): if
$f(y) = \varphi(d(x_0, y))$, then
$(\Delta_{b, m} f)(x) = k_+(x)(\varphi(r) - \varphi(r + 1)) +
k_-(x)(\varphi(r) - \varphi(r - 1))$. -/
theorem laplacian_of_radial (hb : IsGraphWeight b) (hfin : IsLocallyFiniteWeight b)
    (hconn : (supportGraph b hb).Connected) (m : X → ℝ) (x₀ x : X) {r : ℕ} (hr : 1 ≤ r)
    (hx : x ∈ graphSphere b hb x₀ r) {f : X → ℝ} {φ : ℕ → ℝ}
    (hf : ∀ y, f y = φ ((supportGraph b hb).dist x₀ y)) :
    weightedFormalLaplacian b m f x =
      outerCurvature b hb m x₀ x * (φ r - φ (r + 1)) +
        innerCurvature b hb m x₀ x * (φ r - φ (r - 1)) := by
  rw [weightedFormalLaplacian_apply, ← div_eq_inv_mul]
  exact formalLaplacian_div_of_radial hb hfin hconn m x₀ x hr hx hf

/-- Measure-normalized radial Laplacian identity at the root $x_0$: if $f(y) = \varphi(d(x_0, y))$,
then $(\Delta_{b, m} f)(x_0) = k_+(x_0)(\varphi(0) - \varphi(1))$. -/
theorem laplacian_of_radial_root (hb : IsGraphWeight b) (m : X → ℝ) (x₀ : X) {f : X → ℝ}
    {φ : ℕ → ℝ} (hf : ∀ y, f y = φ ((supportGraph b hb).dist x₀ y)) :
    weightedFormalLaplacian b m f x₀ = outerCurvature b hb m x₀ x₀ * (φ 0 - φ 1) := by
  rw [weightedFormalLaplacian_apply, ← div_eq_inv_mul]
  exact formalLaplacian_div_of_radial_root hb m x₀ hf

/-- Boundary flux $\partial B(r) = \sum_{x \in S_r(x_0)} \sum_{y \in S_{r+1}(x_0)} b(x, y)$. -/
noncomputable def sphereBoundaryFlux (b : X → X → ℝ) (hb : IsGraphWeight b) (x₀ : X) (r : ℕ) :
    ℝ :=
  ∑' x : X, by
    classical
    exact if x ∈ graphSphere b hb x₀ r then
      (∑' y : X, if y ∈ graphSphere b hb x₀ (r + 1) then b x y else 0) else 0

lemma sphereBoundaryFlux_def (b : X → X → ℝ) (hb : IsGraphWeight b) (x₀ : X) (r : ℕ) :
    sphereBoundaryFlux b hb x₀ r =
      ∑' x : X, by
        classical
        exact if x ∈ graphSphere b hb x₀ r then
          (∑' y : X, if y ∈ graphSphere b hb x₀ (r + 1) then b x y else 0) else 0 := by
  rfl

/-- Finite double-sum expression for `sphereBoundaryFlux`. -/
theorem sphereBoundaryFlux_eq_sum (hb : IsGraphWeight b) (x₀ : X) (r : ℕ)
    (hSr : (graphSphere b hb x₀ r).Finite) (hSr1 : (graphSphere b hb x₀ (r + 1)).Finite) :
    sphereBoundaryFlux b hb x₀ r = ∑ x ∈ hSr.toFinset, ∑ y ∈ hSr1.toFinset, b x y := by
  classical
  rw [sphereBoundaryFlux_def, tsum_eq_sum (s := hSr.toFinset)]
  · refine Finset.sum_congr rfl fun x hx ↦ ?_
    simp only [hSr.mem_toFinset.mp hx, ↓reduceIte]
    rw [tsum_eq_sum (s := hSr1.toFinset)]
    · exact Finset.sum_congr rfl fun y hy ↦ by simp [hSr1.mem_toFinset.mp hy]
    · intro y hy
      simp [show y ∉ graphSphere b hb x₀ (r + 1) from fun h ↦ hy (hSr1.mem_toFinset.mpr h)]
  · intro x hx
    simp [show x ∉ graphSphere b hb x₀ r from fun h ↦ hx (hSr.mem_toFinset.mpr h)]

/-- Reversed double-sum expression for `sphereBoundaryFlux` via symmetry of $b$. -/
theorem sphereBoundaryFlux_eq_sum_symm (hb : IsGraphWeight b) (x₀ : X) (r : ℕ)
    (hSr : (graphSphere b hb x₀ r).Finite) (hSr1 : (graphSphere b hb x₀ (r + 1)).Finite) :
    sphereBoundaryFlux b hb x₀ r = ∑ y ∈ hSr1.toFinset, ∑ x ∈ hSr.toFinset, b y x := by
  rw [sphereBoundaryFlux_eq_sum hb x₀ r hSr hSr1, Finset.sum_comm]
  exact Finset.sum_congr rfl fun y _ ↦ Finset.sum_congr rfl fun x _ ↦ hb.symm x y

/-- On an infinite connected locally finite weighted graph, $\partial B(r) > 0$ for all $r$. -/
theorem sphereBoundaryFlux_pos [Infinite X] (hb : IsGraphWeight b)
    (hfin : IsLocallyFiniteWeight b) (hconn : (supportGraph b hb).Connected) (x₀ : X) (r : ℕ) :
    0 < sphereBoundaryFlux b hb x₀ r := by
  have hSr := finite_graphSphere hb hfin hconn x₀ r
  have hSr1 := finite_graphSphere hb hfin hconn x₀ (r + 1)
  rw [sphereBoundaryFlux_eq_sum hb x₀ r hSr hSr1]
  obtain ⟨y, hy⟩ := nonempty_graphSphere_of_infinite hb hfin hconn x₀ (r + 1)
  obtain ⟨x, hx, hadj⟩ := exists_adj_graphSphere_of_succ hb hconn x₀ hy
  exact Finset.sum_pos' (fun u _ ↦ Finset.sum_nonneg fun v _ ↦ hb.nonneg u v)
    ⟨x, hSr.mem_toFinset.mpr hx, Finset.sum_pos' (fun v _ ↦ hb.nonneg x v)
      ⟨y, hSr1.mem_toFinset.mpr hy, hadj⟩⟩

/-- Weakly spherically symmetric (model) graph with root $x_0$: $k_+$ and $k_-$ are constant on
every sphere $S_r(x_0)$. -/
def IsModelGraph (b : X → X → ℝ) (hb : IsGraphWeight b) (m : X → ℝ) (x₀ : X) : Prop :=
  ∀ r : ℕ, ∀ x ∈ graphSphere b hb x₀ r, ∀ x' ∈ graphSphere b hb x₀ r,
    outerCurvature b hb m x₀ x = outerCurvature b hb m x₀ x' ∧
      innerCurvature b hb m x₀ x = innerCurvature b hb m x₀ x'

lemma isModelGraph_def (b : X → X → ℝ) (hb : IsGraphWeight b) (m : X → ℝ) (x₀ : X) :
    IsModelGraph b hb m x₀ =
      (∀ r : ℕ, ∀ x ∈ graphSphere b hb x₀ r, ∀ x' ∈ graphSphere b hb x₀ r,
        outerCurvature b hb m x₀ x = outerCurvature b hb m x₀ x' ∧
          innerCurvature b hb m x₀ x = innerCurvature b hb m x₀ x') := by
  rfl

@[simp, grind =]
lemma isModelGraph_iff (b : X → X → ℝ) (hb : IsGraphWeight b) (m : X → ℝ) (x₀ : X) :
    IsModelGraph b hb m x₀ ↔
      ∀ r : ℕ, ∀ x ∈ graphSphere b hb x₀ r, ∀ x' ∈ graphSphere b hb x₀ r,
        outerCurvature b hb m x₀ x = outerCurvature b hb m x₀ x' ∧
          innerCurvature b hb m x₀ x = innerCurvature b hb m x₀ x' :=
  Iff.rfl

/-- Radial outer curvature $\tilde{k}_+(r) = \partial B(r) / m(S_r(x_0))$ of a model graph. -/
noncomputable def modelOuterCurvature (b : X → X → ℝ) (hb : IsGraphWeight b) (m : X → ℝ)
    (x₀ : X) (r : ℕ) : ℝ :=
  sphereBoundaryFlux b hb x₀ r / sphereMeasure b hb m x₀ r

lemma modelOuterCurvature_def (b : X → X → ℝ) (hb : IsGraphWeight b) (m : X → ℝ) (x₀ : X)
    (r : ℕ) :
    modelOuterCurvature b hb m x₀ r =
      sphereBoundaryFlux b hb x₀ r / sphereMeasure b hb m x₀ r := by
  rfl

/-- Radial inner curvature $\tilde{k}_-(r)$: $0$ at $0$, $\partial B(r - 1)/m(S_r)$ at $r \ge 1$. -/
noncomputable def modelInnerCurvature (b : X → X → ℝ) (hb : IsGraphWeight b) (m : X → ℝ)
    (x₀ : X) : ℕ → ℝ
  | 0 => 0
  | r + 1 => sphereBoundaryFlux b hb x₀ r / sphereMeasure b hb m x₀ (r + 1)

@[simp, grind =]
lemma modelInnerCurvature_zero (b : X → X → ℝ) (hb : IsGraphWeight b) (m : X → ℝ) (x₀ : X) :
    modelInnerCurvature b hb m x₀ 0 = 0 := by
  rfl

@[simp, grind =]
lemma modelInnerCurvature_succ (b : X → X → ℝ) (hb : IsGraphWeight b) (m : X → ℝ) (x₀ : X)
    (r : ℕ) :
    modelInnerCurvature b hb m x₀ (r + 1) =
      sphereBoundaryFlux b hb x₀ r / sphereMeasure b hb m x₀ (r + 1) := by
  rfl

private lemma sum_outerCurvature_mul_eq_flux (hb : IsGraphWeight b)
    (hfin : IsLocallyFiniteWeight b) (hconn : (supportGraph b hb).Connected) {m : X → ℝ}
    (hm : ∀ x, m x ≠ 0) (x₀ : X) (r : ℕ) :
    ∑ x ∈ (finite_graphSphere hb hfin hconn x₀ r).toFinset,
        outerCurvature b hb m x₀ x * m x = sphereBoundaryFlux b hb x₀ r := by
  classical
  have hSr := finite_graphSphere hb hfin hconn x₀ r
  have hSr1 := finite_graphSphere hb hfin hconn x₀ (r + 1)
  rw [sphereBoundaryFlux_eq_sum hb x₀ r hSr hSr1]
  refine Finset.sum_congr rfl fun x hx ↦ ?_
  have hdx : (supportGraph b hb).dist x₀ x = r := hSr.mem_toFinset.mp hx
  rw [outerCurvature_def, div_mul_cancel₀ _ (hm x), hdx, tsum_eq_sum (s := hSr1.toFinset)]
  · exact Finset.sum_congr rfl fun y hy ↦ by
      have hdy : (supportGraph b hb).dist x₀ y = r + 1 := hSr1.mem_toFinset.mp hy
      simp [hdy]
  · intro y hy
    have hnot : (supportGraph b hb).dist x₀ y ≠ r + 1 := fun h ↦ hy (hSr1.mem_toFinset.mpr h)
    simp [hnot]

private lemma sum_innerCurvature_mul_eq_flux (hb : IsGraphWeight b)
    (hfin : IsLocallyFiniteWeight b) (hconn : (supportGraph b hb).Connected) {m : X → ℝ}
    (hm : ∀ x, m x ≠ 0) (x₀ : X) (r : ℕ) :
    ∑ y ∈ (finite_graphSphere hb hfin hconn x₀ (r + 1)).toFinset,
        innerCurvature b hb m x₀ y * m y = sphereBoundaryFlux b hb x₀ r := by
  classical
  have hSr := finite_graphSphere hb hfin hconn x₀ r
  have hSr1 := finite_graphSphere hb hfin hconn x₀ (r + 1)
  rw [sphereBoundaryFlux_eq_sum_symm hb x₀ r hSr hSr1]
  refine Finset.sum_congr rfl fun y hy ↦ ?_
  have hdy : (supportGraph b hb).dist x₀ y = r + 1 := hSr1.mem_toFinset.mp hy
  rw [innerCurvature_def, div_mul_cancel₀ _ (hm y), hdy, tsum_eq_sum (s := hSr.toFinset)]
  · exact Finset.sum_congr rfl fun x hx ↦ by
      have hdx : (supportGraph b hb).dist x₀ x = r := hSr.mem_toFinset.mp hx
      simp [hdx]
  · intro x hx
    have hnot : (supportGraph b hb).dist x₀ x ≠ r := fun h ↦ hx (hSr.mem_toFinset.mpr h)
    simp [hnot]

/-- On a connected locally finite model graph with $m > 0$, $k_+(x) = \tilde{k}_+(r)$ on
$S_r(x_0)$. -/
theorem outerCurvature_eq_modelOuterCurvature (hb : IsGraphWeight b)
    (hfin : IsLocallyFiniteWeight b) (hconn : (supportGraph b hb).Connected) {m : X → ℝ}
    (hm : ∀ x, 0 < m x) {x₀ : X} (hmod : IsModelGraph b hb m x₀) {r : ℕ} {x : X}
    (hx : x ∈ graphSphere b hb x₀ r) :
    outerCurvature b hb m x₀ x = modelOuterCurvature b hb m x₀ r := by
  have hSr := finite_graphSphere hb hfin hconn x₀ r
  have hpos := sphereMeasure_pos hb hm x₀ r hSr ⟨x, hx⟩
  rw [modelOuterCurvature_def, eq_div_iff hpos.ne', sphereMeasure_eq_sum hb m x₀ r hSr,
    Finset.mul_sum, ← sum_outerCurvature_mul_eq_flux hb hfin hconn (fun z ↦ (hm z).ne') x₀ r]
  exact Finset.sum_congr rfl fun y hy ↦ by rw [(hmod r x hx y (hSr.mem_toFinset.mp hy)).1]

/-- On a connected locally finite model graph with $m > 0$, $k_-(x) = \tilde{k}_-(r)$ on
$S_r(x_0)$. -/
theorem innerCurvature_eq_modelInnerCurvature (hb : IsGraphWeight b)
    (hfin : IsLocallyFiniteWeight b) (hconn : (supportGraph b hb).Connected) {m : X → ℝ}
    (hm : ∀ x, 0 < m x) {x₀ : X} (hmod : IsModelGraph b hb m x₀) {r : ℕ} {x : X}
    (hx : x ∈ graphSphere b hb x₀ r) :
    innerCurvature b hb m x₀ x = modelInnerCurvature b hb m x₀ r := by
  cases r with
  | zero =>
    rw [graphSphere_zero_of_connected hb hconn x₀, Set.mem_singleton_iff] at hx
    subst hx
    simp
  | succ r =>
    have hSr1 := finite_graphSphere hb hfin hconn x₀ (r + 1)
    have hpos := sphereMeasure_pos hb hm x₀ (r + 1) hSr1 ⟨x, hx⟩
    rw [modelInnerCurvature_succ, eq_div_iff hpos.ne', sphereMeasure_eq_sum hb m x₀ (r + 1) hSr1,
      Finset.mul_sum, ← sum_innerCurvature_mul_eq_flux hb hfin hconn (fun z ↦ (hm z).ne') x₀ r]
    exact Finset.sum_congr rfl fun y hy ↦ by rw [(hmod (r + 1) x hx y (hSr1.mem_toFinset.mp hy)).2]

/-- Balance identity $\tilde{k}_+(r) m(S_r(x_0)) = \partial B(r)$ when $S_r(x_0)$ is nonempty. -/
theorem modelOuterCurvature_mul_sphereMeasure (hb : IsGraphWeight b)
    (hfin : IsLocallyFiniteWeight b) (hconn : (supportGraph b hb).Connected) {m : X → ℝ}
    (hm : ∀ x, 0 < m x) (x₀ : X) (r : ℕ) (hne : (graphSphere b hb x₀ r).Nonempty) :
    modelOuterCurvature b hb m x₀ r * sphereMeasure b hb m x₀ r =
      sphereBoundaryFlux b hb x₀ r := by
  have hpos := sphereMeasure_pos hb hm x₀ r (finite_graphSphere hb hfin hconn x₀ r) hne
  rw [modelOuterCurvature_def, div_mul_cancel₀ _ hpos.ne']

/-- Balance identity $\tilde{k}_-(r + 1) m(S_{r+1}(x_0)) = \partial B(r)$ when $S_{r+1}(x_0)$
is nonempty. -/
theorem modelInnerCurvature_succ_mul_sphereMeasure (hb : IsGraphWeight b)
    (hfin : IsLocallyFiniteWeight b) (hconn : (supportGraph b hb).Connected) {m : X → ℝ}
    (hm : ∀ x, 0 < m x) (x₀ : X) (r : ℕ) (hne : (graphSphere b hb x₀ (r + 1)).Nonempty) :
    modelInnerCurvature b hb m x₀ (r + 1) * sphereMeasure b hb m x₀ (r + 1) =
      sphereBoundaryFlux b hb x₀ r := by
  have hpos := sphereMeasure_pos hb hm x₀ (r + 1) (finite_graphSphere hb hfin hconn x₀ (r + 1)) hne
  rw [modelInnerCurvature_succ, div_mul_cancel₀ _ hpos.ne']

end BallsSpheresCurvatures

/-! ### Antitree Predicates -/

section AntitreePredicates

variable {X : Type*} {b : X → X → ℝ}

/-- An antitree with root $x_0$: $m \equiv 1$, $b(x, y) \in \{0, 1\}$, and every vertex in
$S_r(x_0)$ is joined with weight $1$ to every vertex in $S_{r+1}(x_0)$. -/
def IsAntitree (b : X → X → ℝ) (hb : IsGraphWeight b) (m : X → ℝ) (x₀ : X) : Prop :=
  (∀ x, m x = 1) ∧ (∀ x y, b x y = 0 ∨ b x y = 1) ∧
    ∀ r : ℕ, ∀ x ∈ graphSphere b hb x₀ r, ∀ y ∈ graphSphere b hb x₀ (r + 1), b x y = 1

lemma isAntitree_def (b : X → X → ℝ) (hb : IsGraphWeight b) (m : X → ℝ) (x₀ : X) :
    IsAntitree b hb m x₀ =
      ((∀ x, m x = 1) ∧ (∀ x y, b x y = 0 ∨ b x y = 1) ∧
        ∀ r : ℕ, ∀ x ∈ graphSphere b hb x₀ r, ∀ y ∈ graphSphere b hb x₀ (r + 1), b x y = 1) := by
  rfl

@[simp, grind =]
lemma isAntitree_iff (b : X → X → ℝ) (hb : IsGraphWeight b) (m : X → ℝ) (x₀ : X) :
    IsAntitree b hb m x₀ ↔
      (∀ x, m x = 1) ∧ (∀ x y, b x y = 0 ∨ b x y = 1) ∧
        ∀ r : ℕ, ∀ x ∈ graphSphere b hb x₀ r, ∀ y ∈ graphSphere b hb x₀ (r + 1), b x y = 1 :=
  Iff.rfl

/-- No spherical edges with respect to $x_0$: $b(x, y) = 0$ for all $x, y \in S_r(x_0)$. -/
def HasNoSphereEdges (b : X → X → ℝ) (hb : IsGraphWeight b) (x₀ : X) : Prop :=
  ∀ r : ℕ, ∀ x ∈ graphSphere b hb x₀ r, ∀ y ∈ graphSphere b hb x₀ r, b x y = 0

lemma hasNoSphereEdges_def (b : X → X → ℝ) (hb : IsGraphWeight b) (x₀ : X) :
    HasNoSphereEdges b hb x₀ =
      (∀ r : ℕ, ∀ x ∈ graphSphere b hb x₀ r, ∀ y ∈ graphSphere b hb x₀ r, b x y = 0) := by
  rfl

@[simp, grind =]
lemma hasNoSphereEdges_iff (b : X → X → ℝ) (hb : IsGraphWeight b) (x₀ : X) :
    HasNoSphereEdges b hb x₀ ↔
      ∀ r : ℕ, ∀ x ∈ graphSphere b hb x₀ r, ∀ y ∈ graphSphere b hb x₀ r, b x y = 0 :=
  Iff.rfl

end AntitreePredicates

/-! ### Curvature Comparison Predicates -/

section CurvatureComparison

variable {X Y : Type*}
  (b : X → X → ℝ) (hb : IsGraphWeight b) (m : X → ℝ) (x₀ : X)
  (b' : Y → Y → ℝ) (hb' : IsGraphWeight b') (m' : Y → ℝ) (o : Y)

/-- Stronger curvature growth from radius $R$: $k_+(x) \ge \tilde{k}_+(r)$ and
$k_-(x) \le \tilde{k}_-(r)$ for all $r \ge R$ and $x \in S_r(x_0)$. -/
def HasStrongerCurvatureFrom (R : ℕ) : Prop :=
  ∀ r ≥ R, ∀ x ∈ graphSphere b hb x₀ r,
    modelOuterCurvature b' hb' m' o r ≤ outerCurvature b hb m x₀ x ∧
      innerCurvature b hb m x₀ x ≤ modelInnerCurvature b' hb' m' o r

lemma hasStrongerCurvatureFrom_def (R : ℕ) :
    HasStrongerCurvatureFrom b hb m x₀ b' hb' m' o R =
      (∀ r ≥ R, ∀ x ∈ graphSphere b hb x₀ r,
        modelOuterCurvature b' hb' m' o r ≤ outerCurvature b hb m x₀ x ∧
          innerCurvature b hb m x₀ x ≤ modelInnerCurvature b' hb' m' o r) := by
  rfl

@[simp, grind =]
lemma hasStrongerCurvatureFrom_iff (R : ℕ) :
    HasStrongerCurvatureFrom b hb m x₀ b' hb' m' o R ↔
      ∀ r ≥ R, ∀ x ∈ graphSphere b hb x₀ r,
        modelOuterCurvature b' hb' m' o r ≤ outerCurvature b hb m x₀ x ∧
          innerCurvature b hb m x₀ x ≤ modelInnerCurvature b' hb' m' o r :=
  Iff.rfl

/-- Weaker curvature growth from radius $R$: $k_+(x) \le \tilde{k}_+(r)$ and
$k_-(x) \ge \tilde{k}_-(r)$ for all $r \ge R$ and $x \in S_r(x_0)$. -/
def HasWeakerCurvatureFrom (R : ℕ) : Prop :=
  ∀ r ≥ R, ∀ x ∈ graphSphere b hb x₀ r,
    outerCurvature b hb m x₀ x ≤ modelOuterCurvature b' hb' m' o r ∧
      modelInnerCurvature b' hb' m' o r ≤ innerCurvature b hb m x₀ x

lemma hasWeakerCurvatureFrom_def (R : ℕ) :
    HasWeakerCurvatureFrom b hb m x₀ b' hb' m' o R =
      (∀ r ≥ R, ∀ x ∈ graphSphere b hb x₀ r,
        outerCurvature b hb m x₀ x ≤ modelOuterCurvature b' hb' m' o r ∧
          modelInnerCurvature b' hb' m' o r ≤ innerCurvature b hb m x₀ x) := by
  rfl

@[simp, grind =]
lemma hasWeakerCurvatureFrom_iff (R : ℕ) :
    HasWeakerCurvatureFrom b hb m x₀ b' hb' m' o R ↔
      ∀ r ≥ R, ∀ x ∈ graphSphere b hb x₀ r,
        outerCurvature b hb m x₀ x ≤ modelOuterCurvature b' hb' m' o r ∧
          modelInnerCurvature b' hb' m' o r ≤ innerCurvature b hb m x₀ x :=
  Iff.rfl

/-- Stronger curvature growth outside a finite set. -/
def HasStrongerCurvatureOutside : Prop :=
  ∃ (x₀ : X) (R : ℕ), HasStrongerCurvatureFrom b hb m x₀ b' hb' m' o R

lemma hasStrongerCurvatureOutside_def :
    HasStrongerCurvatureOutside b hb m b' hb' m' o =
      ∃ (x₀ : X) (R : ℕ), HasStrongerCurvatureFrom b hb m x₀ b' hb' m' o R := by
  rfl

@[simp, grind =]
lemma hasStrongerCurvatureOutside_iff :
    HasStrongerCurvatureOutside b hb m b' hb' m' o ↔
      ∃ (x₀ : X) (R : ℕ), HasStrongerCurvatureFrom b hb m x₀ b' hb' m' o R :=
  Iff.rfl

/-- Weaker curvature growth outside a finite set. -/
def HasWeakerCurvatureOutside : Prop :=
  ∃ (x₀ : X) (R : ℕ), HasWeakerCurvatureFrom b hb m x₀ b' hb' m' o R

lemma hasWeakerCurvatureOutside_def :
    HasWeakerCurvatureOutside b hb m b' hb' m' o =
      ∃ (x₀ : X) (R : ℕ), HasWeakerCurvatureFrom b hb m x₀ b' hb' m' o R := by
  rfl

@[simp, grind =]
lemma hasWeakerCurvatureOutside_iff :
    HasWeakerCurvatureOutside b hb m b' hb' m' o ↔
      ∃ (x₀ : X) (R : ℕ), HasWeakerCurvatureFrom b hb m x₀ b' hb' m' o R :=
  Iff.rfl

/-- Global stronger curvature growth ($R = 0$). -/
def HasStrongerCurvature : Prop :=
  ∃ x₀ : X, HasStrongerCurvatureFrom b hb m x₀ b' hb' m' o 0

lemma hasStrongerCurvature_def :
    HasStrongerCurvature b hb m b' hb' m' o =
      ∃ x₀ : X, HasStrongerCurvatureFrom b hb m x₀ b' hb' m' o 0 := by
  rfl

@[simp, grind =]
lemma hasStrongerCurvature_iff :
    HasStrongerCurvature b hb m b' hb' m' o ↔
      ∃ x₀ : X, HasStrongerCurvatureFrom b hb m x₀ b' hb' m' o 0 :=
  Iff.rfl

/-- Global weaker curvature growth ($R = 0$). -/
def HasWeakerCurvature : Prop :=
  ∃ x₀ : X, HasWeakerCurvatureFrom b hb m x₀ b' hb' m' o 0

lemma hasWeakerCurvature_def :
    HasWeakerCurvature b hb m b' hb' m' o =
      ∃ x₀ : X, HasWeakerCurvatureFrom b hb m x₀ b' hb' m' o 0 := by
  rfl

@[simp, grind =]
lemma hasWeakerCurvature_iff :
    HasWeakerCurvature b hb m b' hb' m' o ↔
      ∃ x₀ : X, HasWeakerCurvatureFrom b hb m x₀ b' hb' m' o 0 :=
  Iff.rfl

end CurvatureComparison

end Papers.arxiv_2305_01300
