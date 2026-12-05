module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Baojian Zhou, Yifan Sun, Reza Babanezhad,
   "Fast Online Node Labeling for Very Large Graphs", arXiv:2305.16257 (v1),
   https://arxiv.org/abs/2305.16257. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.MatrixTree.Laplacian
public import PaperLib.Combinatorics.SpectralGraph.NormalizedLaplacian
public import PaperLib.Optimization.FirstOrder.SemismoothSimplex
public import PaperLib.Probability.ProbabilityMassFunction.Basic
public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.Analysis.Matrix.PosDef

/-!
# Definitions for Online Node Labeling on Weighted Graphs (`arXiv:2305.16257v1`)

This module formalizes the core mathematical objects of Section 3 (`sec:preliminaries`),
Table 1 (`tab:graph-kernel-presentation`), and Table 2 (`tab:graph-kernel-approximation`) of
Baojian Zhou, Yifan Sun, and Reza Babanezhad, *"Fast Online Node Labeling for Very Large
Graphs"* (`arXiv:2305.16257v1`), under standard Lean axioms.

## Main declarations

* `Papers.«arxiv-2305.16257».EdgeWeightedGraph`: undirected finite simple graph equipped with a
  symmetric nonnegative edge-weight matrix supported precisely on its adjacency relation.
* `Papers.«arxiv-2305.16257».EdgeWeightedGraph.unnormLaplacian`,
  `Papers.«arxiv-2305.16257».EdgeWeightedGraph.normLaplacian`: unnormalized and normalized
  weighted graph Laplacians, bridged to `SimpleGraph.weightedLapMatrix`, `SimpleGraph.lapMatrix`,
  and `SimpleGraph.normLapMatrix`.
* `Papers.«arxiv-2305.16257».EdgeWeightedGraph.basicKernelUnnorm`,
  `Papers.«arxiv-2305.16257».EdgeWeightedGraph.basicKernelNorm`,
  `Papers.«arxiv-2305.16257».regularizedKernel`, and `kernelInv1`–`kernelInv6`: the basic and
  parameterized graph kernel matrices of Section 3.1 and Table 1.
* `Papers.«arxiv-2305.16257».simplexProjVec`, `Papers.«arxiv-2305.16257».simplexProjPMF`,
  `Papers.«arxiv-2305.16257».predSupport`, `Papers.«arxiv-2305.16257».surrogateLoss`,
  `Papers.«arxiv-2305.16257».surrogateSubgrad`: simplex-projected randomized prediction,
  prediction support, surrogate convex loss, and subgradient of Section 3.2.
* `Papers.«arxiv-2305.16257».IsAdmissibleRelaxation`: admissible relaxation functions
  (`def:admissibility`).

## Source correspondence

* `main.tex:197-201` — weighted graph, Laplacians, volume, vector support, one-hot labels.
* `main.tex:203-220` (`tab:graph-kernel-presentation`) — six parameterized graph kernels.
* `main.tex:222-241` (`equ:def:regret`, `equ:quadform`, `equ:regularized-kernel`) — 0-1 loss,
  smoothness constraint set, regularized kernel matrix, convex relaxation, and regret.
* `main.tex:261-280` (`equ:surrogate-loss`, `def:admissibility`) and `appendix.tex:823` —
  simplex-projected distribution, surrogate loss, subgradient, and admissible relaxations.

## Conventions and clarifications

* `main.tex:236` writes the convex relaxation quadratic form with `M` instead of `M⁻¹`
  (cf. `appendix.tex:850`); `IsRelaxedLabeling` uses `M⁻¹` and `IsPaperLiteralRelaxedLabeling`
  records the literal formula for disproof in `SurrogateRegret.lean`.
* `main.tex:267` refers to `S(ψ)` as the support of `ψ`; `predSupport` defines `S(ψ)` as the
  support `{i | 0 < q_i(ψ)}` of the simplex-projected prediction distribution `q(ψ)`, while
  `vecSupport` records `{i | ψ_i ≠ 0}` (see `README.md#formalization-notes`).
-/

public section

namespace Papers.arxiv_2305_16257

open Matrix BigOperators

/-! ### Diagonal scaling matrices and all-ones matrix -/

/-- Diagonal square-root matrix `diag(√s_v)` associated to a vertex weight function `s`. -/
noncomputable def sqrtDiag {V : Type*} (s : V → ℝ) : Matrix V V ℝ :=
  by classical exact Matrix.diagonal fun u ↦ Real.sqrt (s u)

/-- Unfolding identity for `sqrtDiag`. -/
theorem sqrtDiag_def {V : Type*} [DecidableEq V] (s : V → ℝ) :
    sqrtDiag s = Matrix.diagonal fun u ↦ Real.sqrt (s u) := by
  unfold sqrtDiag; convert rfl

@[simp]
theorem sqrtDiag_apply_self {V : Type*} (s : V → ℝ) (u : V) :
    sqrtDiag s u u = Real.sqrt (s u) := by
  classical
  change Matrix.diagonal (fun v ↦ Real.sqrt (s v)) u u = _
  simp

/-- Off-diagonal entries of `sqrtDiag` vanish. -/
theorem sqrtDiag_apply_of_ne {V : Type*} (s : V → ℝ) {u v : V} (h : u ≠ v) :
    sqrtDiag s u v = 0 := by
  classical
  change Matrix.diagonal (fun w ↦ Real.sqrt (s w)) u v = 0
  exact Matrix.diagonal_apply_ne _ h

/-- Diagonal inverse-square-root matrix `diag((√s_v)⁻¹)`, coinciding with the Moore-Penrose
fractional inverse `(diag(s)⁺)^{1/2}` when entries of `s` vanish. -/
noncomputable def invSqrtDiag {V : Type*} (s : V → ℝ) : Matrix V V ℝ :=
  by classical exact Matrix.diagonal fun u ↦ (Real.sqrt (s u))⁻¹

/-- Unfolding identity for `invSqrtDiag`. -/
theorem invSqrtDiag_def {V : Type*} [DecidableEq V] (s : V → ℝ) :
    invSqrtDiag s = Matrix.diagonal fun u ↦ (Real.sqrt (s u))⁻¹ := by
  unfold invSqrtDiag; convert rfl

@[simp]
theorem invSqrtDiag_apply_self {V : Type*} (s : V → ℝ) (u : V) :
    invSqrtDiag s u u = (Real.sqrt (s u))⁻¹ := by
  classical
  change Matrix.diagonal (fun v ↦ (Real.sqrt (s v))⁻¹) u u = _
  simp

/-- Off-diagonal entries of `invSqrtDiag` vanish. -/
theorem invSqrtDiag_apply_of_ne {V : Type*} (s : V → ℝ) {u v : V} (h : u ≠ v) :
    invSqrtDiag s u v = 0 := by
  classical
  change Matrix.diagonal (fun w ↦ (Real.sqrt (s w))⁻¹) u v = 0
  exact Matrix.diagonal_apply_ne _ h

/-- Diagonal entrywise inverse matrix `diag((s_v)⁻¹)`. -/
noncomputable def invDiag {V : Type*} (s : V → ℝ) : Matrix V V ℝ :=
  by classical exact Matrix.diagonal fun u ↦ (s u)⁻¹

/-- Unfolding identity for `invDiag`. -/
theorem invDiag_def {V : Type*} [DecidableEq V] (s : V → ℝ) :
    invDiag s = Matrix.diagonal fun u ↦ (s u)⁻¹ := by
  unfold invDiag; convert rfl

@[simp]
theorem invDiag_apply_self {V : Type*} (s : V → ℝ) (u : V) :
    invDiag s u u = (s u)⁻¹ := by
  classical
  change Matrix.diagonal (fun v ↦ (s v)⁻¹) u u = _
  simp

/-- Off-diagonal entries of `invDiag` vanish. -/
theorem invDiag_apply_of_ne {V : Type*} (s : V → ℝ) {u v : V} (h : u ≠ v) :
    invDiag s u v = 0 := by
  classical
  change Matrix.diagonal (fun w ↦ (s w)⁻¹) u v = 0
  exact Matrix.diagonal_apply_ne _ h

/-- Symmetry of `sqrtDiag`. -/
theorem isSymm_sqrtDiag {V : Type*} (s : V → ℝ) : (sqrtDiag s).IsSymm := by
  classical
  ext u v
  by_cases h : u = v
  · subst h; rfl
  · simp [sqrtDiag_apply_of_ne s h, sqrtDiag_apply_of_ne s (Ne.symm h)]

/-- Symmetry of `invSqrtDiag`. -/
theorem isSymm_invSqrtDiag {V : Type*} (s : V → ℝ) : (invSqrtDiag s).IsSymm := by
  classical
  ext u v
  by_cases h : u = v
  · subst h; rfl
  · simp [invSqrtDiag_apply_of_ne s h, invSqrtDiag_apply_of_ne s (Ne.symm h)]

/-- Right-inverse law `sqrtDiag s * invSqrtDiag s = 1` for strictly positive weights. -/
theorem sqrtDiag_mul_invSqrtDiag {V : Type*} [Fintype V] [DecidableEq V] {s : V → ℝ}
    (hs : ∀ u, 0 < s u) : sqrtDiag s * invSqrtDiag s = 1 := by
  rw [sqrtDiag_def, invSqrtDiag_def, Matrix.diagonal_mul_diagonal]
  ext u v
  by_cases h : u = v
  · subst h
    simp [mul_inv_cancel₀ (Real.sqrt_ne_zero'.mpr (hs u))]
  · simp [h]

/-- Left-inverse law `invSqrtDiag s * sqrtDiag s = 1` for strictly positive weights. -/
theorem invSqrtDiag_mul_sqrtDiag {V : Type*} [Fintype V] [DecidableEq V] {s : V → ℝ}
    (hs : ∀ u, 0 < s u) : invSqrtDiag s * sqrtDiag s = 1 := by
  rw [sqrtDiag_def, invSqrtDiag_def, Matrix.diagonal_mul_diagonal]
  ext u v
  by_cases h : u = v
  · subst h
    simp [inv_mul_cancel₀ (Real.sqrt_ne_zero'.mpr (hs u))]
  · simp [h]

/-- Square of `invSqrtDiag s` equals `invDiag s` for nonnegative weights. -/
theorem invSqrtDiag_mul_invSqrtDiag {V : Type*} [Fintype V] {s : V → ℝ}
    (hs : ∀ u, 0 ≤ s u) : invSqrtDiag s * invSqrtDiag s = invDiag s := by
  classical
  rw [invSqrtDiag_def, invDiag_def, Matrix.diagonal_mul_diagonal]
  congr 1; ext u
  rw [← mul_inv, Real.mul_self_sqrt (hs u)]

/-- The rank-one all-ones matrix `1 1ᵀ` indexed by `V`. -/
def allOnesMatrix (V : Type*) : Matrix V V ℝ :=
  Matrix.of fun _ _ ↦ 1

/-- Unfolding identity for `allOnesMatrix`. -/
theorem allOnesMatrix_def (V : Type*) :
    allOnesMatrix V = Matrix.of fun _ _ ↦ (1 : ℝ) := by rfl

@[simp]
theorem allOnesMatrix_apply {V : Type*} (u v : V) :
    allOnesMatrix V u v = 1 := by rfl

/-- Support `{v | x v ≠ 0}` of a real vector `x : ι → ℝ` (`main.tex:200`). -/
noncomputable def vecSupport {ι : Type*} [Fintype ι] (x : ι → ℝ) : Finset ι :=
  by classical exact Finset.univ.filter fun v ↦ x v ≠ 0

/-- Unfolding identity for `vecSupport`. -/
theorem vecSupport_def {ι : Type*} [Fintype ι] (x : ι → ℝ) :
    vecSupport x = (by classical exact Finset.univ.filter fun v ↦ x v ≠ 0) := by rfl

@[simp]
theorem mem_vecSupport_iff {ι : Type*} [Fintype ι] (x : ι → ℝ) (v : ι) :
    v ∈ vecSupport x ↔ x v ≠ 0 := by
  classical
  change v ∈ Finset.univ.filter (fun w ↦ x w ≠ 0) ↔ _
  simp

/-! ### Undirected edge-weighted graphs and Laplacians -/

/-- An undirected finite simple graph `G` equipped with a symmetric nonnegative edge-weight
matrix `W` whose strictly positive entries coincide with the edges of `G` (`main.tex:197`). -/
@[ext]
structure EdgeWeightedGraph (V : Type*) [Fintype V] where
  /-- Underlying loopless undirected simple graph. -/
  graph : SimpleGraph V
  /-- Symmetric nonnegative edge-weight matrix. -/
  weight : Matrix V V ℝ
  /-- Symmetry of the edge-weight matrix. -/
  isSymm_weight : weight.IsSymm
  /-- Nonnegativity of all edge weights. -/
  weight_nonneg : ∀ u v, 0 ≤ weight u v
  /-- Strictly positive weights occur precisely on edges of `graph`. -/
  adj_iff_weight_pos : ∀ u v, graph.Adj u v ↔ 0 < weight u v

namespace EdgeWeightedGraph

variable {V : Type*} [Fintype V] (G : EdgeWeightedGraph V)

/-- Edge weights are symmetric in their two endpoints. -/
theorem weight_comm (u v : V) : G.weight u v = G.weight v u := by
  have h := congr_fun (congr_fun G.isSymm_weight u) v
  simpa [Matrix.transpose_apply] using h.symm

@[simp]
theorem weight_diag_zero (u : V) : G.weight u u = 0 := by
  by_contra hne
  have hpos : 0 < G.weight u u := lt_of_le_of_ne (G.weight_nonneg u u) (Ne.symm hne)
  exact G.graph.loopless.irrefl u ((G.adj_iff_weight_pos u u).mpr hpos)

/-- Non-adjacent vertices carry zero edge weight. -/
theorem weight_eq_zero_of_not_adj {u v : V} (h : ¬ G.graph.Adj u v) : G.weight u v = 0 := by
  by_contra hne
  exact h ((G.adj_iff_weight_pos u v).mpr (lt_of_le_of_ne (G.weight_nonneg u v) (Ne.symm hne)))

/-- Zero edge weight characterizes non-adjacency. -/
theorem weight_eq_zero_iff_not_adj (u v : V) : G.weight u v = 0 ↔ ¬ G.graph.Adj u v := by
  constructor
  · intro hz hadj
    exact absurd hz (ne_of_gt ((G.adj_iff_weight_pos u v).mp hadj))
  · exact G.weight_eq_zero_of_not_adj

/-- Canonical unit-weight `EdgeWeightedGraph` associated to a `SimpleGraph V`. -/
noncomputable def ofSimpleGraph (H : SimpleGraph V) : EdgeWeightedGraph V where
  graph := H
  weight := by classical exact H.adjMatrix ℝ
  isSymm_weight := by classical exact H.isSymm_adjMatrix
  weight_nonneg u v := by
    classical
    rw [SimpleGraph.adjMatrix_apply]
    split_ifs <;> norm_num
  adj_iff_weight_pos u v := by
    classical
    rw [SimpleGraph.adjMatrix_apply]
    split_ifs with h <;> simp [h]

@[simp]
theorem ofSimpleGraph_graph (H : SimpleGraph V) : (ofSimpleGraph H).graph = H := by rfl

/-- Entry formula for the unit-weight adjacency matrix of `ofSimpleGraph H`. -/
theorem ofSimpleGraph_weight_apply (H : SimpleGraph V) [DecidableRel H.Adj] (u v : V) :
    (ofSimpleGraph H).weight u v = if H.Adj u v then 1 else 0 := by
  unfold ofSimpleGraph
  dsimp only
  classical
  rw [SimpleGraph.adjMatrix_apply]
  split_ifs <;> rfl

/-- Unweighted combinatorial degree `d_u = |N(u)|` of vertex `u` (`main.tex:197`). -/
noncomputable def degree (u : V) : ℕ :=
  by classical exact G.graph.degree u

/-- Unfolding identity for `degree`. -/
theorem degree_def [DecidableRel G.graph.Adj] (u : V) :
    G.degree u = G.graph.degree u := by
  unfold degree; convert rfl

/-- Neighbor finset `N(u) = {v | (u, v) ∈ E}` of vertex `u` (`main.tex:197`). -/
noncomputable def neighborFinset (u : V) : Finset V :=
  by classical exact G.graph.neighborFinset u

/-- Unfolding identity for `neighborFinset`. -/
theorem neighborFinset_def [DecidableRel G.graph.Adj] (u : V) :
    G.neighborFinset u = G.graph.neighborFinset u := by
  unfold neighborFinset; convert rfl

@[simp]
theorem mem_neighborFinset_iff (u v : V) :
    v ∈ G.neighborFinset u ↔ G.graph.Adj u v := by
  classical
  change v ∈ G.graph.neighborFinset u ↔ _
  exact SimpleGraph.mem_neighborFinset G.graph u v

@[simp]
theorem card_neighborFinset (u : V) :
    (G.neighborFinset u).card = G.degree u := by
  classical
  exact SimpleGraph.card_neighborFinset_eq_degree G.graph u

/-- Weighted degree `D_u = ∑_{v} W_{u v} = ∑_{v ∈ N(u)} W_{u v}` (`main.tex:198`). -/
def weightedDeg (u : V) : ℝ :=
  ∑ v : V, G.weight u v

/-- Unfolding identity for `weightedDeg`. -/
theorem weightedDeg_def (u : V) : G.weightedDeg u = ∑ v : V, G.weight u v := by rfl

@[simp]
theorem weightedDeg_eq_sum_neighborFinset (u : V) :
    G.weightedDeg u = ∑ v ∈ G.neighborFinset u, G.weight u v := by
  classical
  rw [weightedDeg_def]
  symm
  refine Finset.sum_subset (Finset.subset_univ _) fun v _ hv ↦ ?_
  rw [mem_neighborFinset_iff] at hv
  exact G.weight_eq_zero_of_not_adj hv

/-- Weighted degrees are nonnegative. -/
theorem weightedDeg_nonneg (u : V) : 0 ≤ G.weightedDeg u := by
  rw [weightedDeg_def]
  exact Finset.sum_nonneg fun v _ ↦ G.weight_nonneg u v

/-- Positivity of weighted degree is equivalent to positivity of combinatorial degree. -/
theorem weightedDeg_pos_iff_degree_pos (u : V) :
    0 < G.weightedDeg u ↔ 0 < G.degree u := by
  classical
  rw [weightedDeg_eq_sum_neighborFinset, ← card_neighborFinset, Finset.card_pos]
  constructor
  · intro hpos
    by_contra hemp
    rw [Finset.not_nonempty_iff_eq_empty] at hemp
    simp [hemp] at hpos
  · rintro ⟨v, hv⟩
    exact Finset.sum_pos' (fun w _ ↦ G.weight_nonneg u w)
      ⟨v, hv, (G.adj_iff_weight_pos u v).mp ((G.mem_neighborFinset_iff u v).mp hv)⟩

/-- Standing non-isolation predicate: every vertex has strictly positive weighted degree. -/
def HasPosDegrees : Prop :=
  ∀ u : V, 0 < G.weightedDeg u

@[simp]
theorem hasPosDegrees_iff :
    G.HasPosDegrees ↔ ∀ u : V, 0 < G.weightedDeg u := by rfl

/-- Predicate that all edges of `G` carry unit weight `1`. -/
def IsUnweighted : Prop :=
  ∀ u v : V, G.graph.Adj u v → G.weight u v = 1

@[simp]
theorem isUnweighted_iff :
    G.IsUnweighted ↔ ∀ u v : V, G.graph.Adj u v → G.weight u v = 1 := by rfl

/-- Every `ofSimpleGraph H` is unweighted. -/
theorem isUnweighted_ofSimpleGraph (H : SimpleGraph V) : (ofSimpleGraph H).IsUnweighted := by
  classical
  intro u v hadj
  rw [ofSimpleGraph_graph] at hadj
  rw [ofSimpleGraph_weight_apply]
  exact ite_eq_left_iff.mpr fun h ↦ absurd hadj h

/-- On an unweighted graph, weighted and combinatorial degrees agree (`main.tex:198`). -/
theorem weightedDeg_eq_degree_of_isUnweighted (hG : G.IsUnweighted) (u : V) :
    G.weightedDeg u = (G.degree u : ℝ) := by
  rw [weightedDeg_eq_sum_neighborFinset, ← card_neighborFinset]
  have h1 : ∀ v ∈ G.neighborFinset u, G.weight u v = 1 := fun v hv ↦
    hG u v ((G.mem_neighborFinset_iff u v).mp hv)
  rw [Finset.sum_congr rfl h1, Finset.sum_const, nsmul_eq_mul, mul_one]

/-- Maximum weighted degree `D_max = max_{v ∈ V} D_v` (`appendix.tex:574`). -/
def maxWeightedDeg : ℝ :=
  Finset.univ.fold max 0 G.weightedDeg

/-- Unfolding identity for `maxWeightedDeg`. -/
theorem maxWeightedDeg_def :
    G.maxWeightedDeg = Finset.univ.fold max 0 G.weightedDeg := by rfl

/-- Nonnegativity of `maxWeightedDeg`. -/
theorem maxWeightedDeg_nonneg : 0 ≤ G.maxWeightedDeg := by
  rw [maxWeightedDeg_def]
  exact (Finset.le_fold_max 0).mpr (Or.inl le_rfl)

/-- Every vertex's weighted degree is bounded above by `maxWeightedDeg`. -/
theorem weightedDeg_le_maxWeightedDeg (u : V) : G.weightedDeg u ≤ G.maxWeightedDeg := by
  rw [maxWeightedDeg_def]
  exact (Finset.le_fold_max (G.weightedDeg u)).mpr (Or.inr ⟨u, Finset.mem_univ u, le_rfl⟩)

/-- Volume `vol(S) = ∑_{v ∈ S} d_v` of a vertex subset `S` (`main.tex:199`). -/
noncomputable def subsetVolume (S : Finset V) : ℝ :=
  ∑ v ∈ S, (G.degree v : ℝ)

/-- Unfolding identity for `subsetVolume`. -/
theorem subsetVolume_def (S : Finset V) :
    G.subsetVolume S = ∑ v ∈ S, (G.degree v : ℝ) := by rfl

@[simp]
theorem subsetVolume_empty : G.subsetVolume ∅ = 0 := by
  simp [subsetVolume_def]

/-- Subset volumes are nonnegative. -/
theorem subsetVolume_nonneg (S : Finset V) : 0 ≤ G.subsetVolume S := by
  rw [subsetVolume_def]
  exact Finset.sum_nonneg fun _ _ ↦ Nat.cast_nonneg _

/-- Weighted degree diagonal matrix `D = diag(D_u)` (`main.tex:198`). -/
noncomputable def degDiag : Matrix V V ℝ :=
  by classical exact Matrix.diagonal G.weightedDeg

/-- Unfolding identity for `degDiag`. -/
theorem degDiag_def [DecidableEq V] : G.degDiag = Matrix.diagonal G.weightedDeg := by
  unfold degDiag; convert rfl

@[simp]
theorem degDiag_apply_self (u : V) : G.degDiag u u = G.weightedDeg u := by
  classical
  change Matrix.diagonal G.weightedDeg u u = _
  simp

/-- Off-diagonal entries of `degDiag` vanish. -/
theorem degDiag_apply_of_ne {u v : V} (h : u ≠ v) : G.degDiag u v = 0 := by
  classical
  change Matrix.diagonal G.weightedDeg u v = 0
  exact Matrix.diagonal_apply_ne _ h

/-- Inverse weighted degree diagonal matrix `D⁻¹ = diag(D_u⁻¹)`. -/
noncomputable def invDegDiag : Matrix V V ℝ :=
  invDiag G.weightedDeg

/-- Unfolding identity for `invDegDiag`. -/
theorem invDegDiag_def : G.invDegDiag = invDiag G.weightedDeg := by rfl

@[simp]
theorem invDegDiag_apply_self (u : V) : G.invDegDiag u u = (G.weightedDeg u)⁻¹ := by
  rw [invDegDiag_def, invDiag_apply_self]

/-- Square-root weighted degree diagonal matrix `D^{1/2} = diag(√D_u)`. -/
noncomputable def sqrtDegDiag : Matrix V V ℝ :=
  sqrtDiag G.weightedDeg

/-- Unfolding identity for `sqrtDegDiag`. -/
theorem sqrtDegDiag_def : G.sqrtDegDiag = sqrtDiag G.weightedDeg := by rfl

@[simp]
theorem sqrtDegDiag_apply_self (u : V) : G.sqrtDegDiag u u = Real.sqrt (G.weightedDeg u) := by
  rw [sqrtDegDiag_def, sqrtDiag_apply_self]

/-- Inverse square-root weighted degree matrix `D^{-1/2} = (D⁺)^{1/2}` (`main.tex:197`). -/
noncomputable def invSqrtDegDiag : Matrix V V ℝ :=
  invSqrtDiag G.weightedDeg

/-- Unfolding identity for `invSqrtDegDiag`. -/
theorem invSqrtDegDiag_def : G.invSqrtDegDiag = invSqrtDiag G.weightedDeg := by rfl

@[simp]
theorem invSqrtDegDiag_apply_self (u : V) :
    G.invSqrtDegDiag u u = (Real.sqrt (G.weightedDeg u))⁻¹ := by
  rw [invSqrtDegDiag_def, invSqrtDiag_apply_self]

/-- Unnormalized weighted graph Laplacian `ℒ = D - W` (`main.tex:197`). -/
noncomputable def unnormLaplacian : Matrix V V ℝ :=
  G.degDiag - G.weight

/-- Unfolding identity for `unnormLaplacian`. -/
theorem unnormLaplacian_def : G.unnormLaplacian = G.degDiag - G.weight := by rfl

@[simp]
theorem unnormLaplacian_apply_self (u : V) :
    G.unnormLaplacian u u = G.weightedDeg u := by
  simp [unnormLaplacian_def]

/-- Off-diagonal entries of `unnormLaplacian` equal `-W_{u v}`. -/
theorem unnormLaplacian_apply_of_ne {u v : V} (h : u ≠ v) :
    G.unnormLaplacian u v = -G.weight u v := by
  simp [unnormLaplacian_def, degDiag_apply_of_ne G h]

/-- Combinatorial degree on `ofSimpleGraph H` agrees with `H.degree`. -/
theorem degree_ofSimpleGraph (H : SimpleGraph V) [DecidableRel H.Adj] (u : V) :
    (ofSimpleGraph H).degree u = H.degree u := by
  unfold degree ofSimpleGraph
  dsimp only
  convert rfl

/-- Bridge identifying `unnormLaplacian` with `SimpleGraph.weightedLapMatrix`. -/
theorem unnormLaplacian_eq_weightedLapMatrix [DecidableEq V] :
    G.unnormLaplacian = G.graph.weightedLapMatrix (fun i j ↦ G.weight i j) := by
  classical
  ext u v
  by_cases huv : u = v
  · subst huv
    rw [unnormLaplacian_apply_self, SimpleGraph.weightedLapMatrix_apply_same,
      weightedDeg_eq_sum_neighborFinset]
    rw [← Finset.sum_filter]
    refine Finset.sum_congr ?_ fun k _ ↦ G.weight_comm u k
    ext k
    simp [G.graph.adj_comm]
  · rw [unnormLaplacian_apply_of_ne G huv, SimpleGraph.weightedLapMatrix_apply_of_ne _ _ huv]
    split_ifs with hadj
    · rfl
    · simp [G.weight_eq_zero_of_not_adj hadj]

/-- Bridge identifying `(ofSimpleGraph H).unnormLaplacian` with `H.lapMatrix ℝ`. -/
theorem unnormLaplacian_ofSimpleGraph (H : SimpleGraph V) [DecidableEq V] [DecidableRel H.Adj] :
    (ofSimpleGraph H).unnormLaplacian = H.lapMatrix ℝ := by
  ext u v
  by_cases huv : u = v
  · subst huv
    rw [unnormLaplacian_apply_self,
      weightedDeg_eq_degree_of_isUnweighted _ (isUnweighted_ofSimpleGraph H),
      degree_ofSimpleGraph]
    simp [SimpleGraph.lapMatrix, SimpleGraph.degMatrix, SimpleGraph.adjMatrix_apply]
  · rw [unnormLaplacian_apply_of_ne _ huv, ofSimpleGraph_weight_apply]
    simp [SimpleGraph.lapMatrix, SimpleGraph.degMatrix, Matrix.diagonal_apply_ne _ huv,
      SimpleGraph.adjMatrix_apply]

/-- Normalized weighted graph Laplacian `L = D^{-1/2} ℒ D^{-1/2}` (`main.tex:197`). -/
noncomputable def normLaplacian : Matrix V V ℝ :=
  G.invSqrtDegDiag * G.unnormLaplacian * G.invSqrtDegDiag

/-- Unfolding identity for `normLaplacian`. -/
theorem normLaplacian_def :
    G.normLaplacian = G.invSqrtDegDiag * G.unnormLaplacian * G.invSqrtDegDiag := by rfl

/-- Bridge identifying `(ofSimpleGraph H).normLaplacian` with `H.normLapMatrix`. -/
theorem normLaplacian_ofSimpleGraph (H : SimpleGraph V) [DecidableEq V] [DecidableRel H.Adj] :
    (ofSimpleGraph H).normLaplacian = H.normLapMatrix := by
  rw [normLaplacian_def, unnormLaplacian_ofSimpleGraph,
    SimpleGraph.normLapMatrix_eq_invSqrtDegMatrix_mul_lapMatrix_mul]
  have hd : (ofSimpleGraph H).invSqrtDegDiag = H.invSqrtDegMatrix := by
    ext u v
    by_cases huv : u = v
    · subst huv
      rw [invSqrtDegDiag_apply_self, SimpleGraph.invSqrtDegMatrix_apply_self,
        weightedDeg_eq_degree_of_isUnweighted _ (isUnweighted_ofSimpleGraph H),
        degree_ofSimpleGraph]
    · rw [invSqrtDegDiag_def, invSqrtDiag_apply_of_ne _ huv,
        H.invSqrtDegMatrix_apply_of_ne huv]
  rw [hd]

/-! ### Basic and parameterized graph kernel matrices (`main.tex` §3.1, §4.1, Table 1) -/

/-- Basic unnormalized kernel matrix `X_ℒ = (α I + ℒ)⁻¹` (`main.tex:303`). -/
noncomputable def basicKernelUnnorm (α : ℝ) : Matrix V V ℝ :=
  by classical exact (α • (1 : Matrix V V ℝ) + G.unnormLaplacian)⁻¹

/-- Unfolding identity for `basicKernelUnnorm`. -/
theorem basicKernelUnnorm_def [DecidableEq V] (α : ℝ) :
    G.basicKernelUnnorm α = (α • (1 : Matrix V V ℝ) + G.unnormLaplacian)⁻¹ := by
  unfold basicKernelUnnorm; convert rfl

/-- Right-diagonally rescaled basic unnormalized kernel `(α I + ℒ S⁻¹)⁻¹` used in Instances 4
and 5 of `appendix.tex:88, 103` when `S` is a positive diagonal matrix. -/
noncomputable def basicKernelUnnormScaled (α : ℝ) (s : V → ℝ) : Matrix V V ℝ :=
  by classical exact (α • (1 : Matrix V V ℝ) + G.unnormLaplacian * invDiag s)⁻¹

/-- Unfolding identity for `basicKernelUnnormScaled`. -/
theorem basicKernelUnnormScaled_def [DecidableEq V] (α : ℝ) (s : V → ℝ) :
    G.basicKernelUnnormScaled α s =
      (α • (1 : Matrix V V ℝ) + G.unnormLaplacian * invDiag s)⁻¹ := by
  unfold basicKernelUnnormScaled; convert rfl

/-- Basic normalized (Personalized PageRank) kernel matrix
`X_L = α (I - (1 - α) W D⁻¹)⁻¹` (`main.tex:303`). -/
noncomputable def basicKernelNorm (α : ℝ) : Matrix V V ℝ :=
  by classical exact α • ((1 : Matrix V V ℝ) - (1 - α) • (G.weight * G.invDegDiag))⁻¹

/-- Unfolding identity for `basicKernelNorm`. -/
theorem basicKernelNorm_def [DecidableEq V] (α : ℝ) :
    G.basicKernelNorm α = α • ((1 : Matrix V V ℝ) - (1 - α) • (G.weight * G.invDegDiag))⁻¹ := by
  unfold basicKernelNorm; convert rfl

/-- Kernel Instance 1 (`tab:graph-kernel-presentation`): `K⁻¹ = ℒ`. -/
noncomputable def kernelInv1 : Matrix V V ℝ := G.unnormLaplacian

/-- Unfolding identity for `kernelInv1`. -/
theorem kernelInv1_def : G.kernelInv1 = G.unnormLaplacian := by rfl

/-- Kernel Instance 2 (`tab:graph-kernel-presentation`): `K⁻¹ = L`. -/
noncomputable def kernelInv2 : Matrix V V ℝ := G.normLaplacian

/-- Unfolding identity for `kernelInv2`. -/
theorem kernelInv2_def : G.kernelInv2 = G.normLaplacian := by rfl

/-- Kernel Instance 3 (`tab:graph-kernel-presentation`): `K_β⁻¹ = I - β D^{-1/2} W D^{-1/2}`. -/
noncomputable def kernelInv3 (β : ℝ) : Matrix V V ℝ :=
  by classical exact (1 : Matrix V V ℝ) - β • (G.invSqrtDegDiag * G.weight * G.invSqrtDegDiag)

/-- Unfolding identity for `kernelInv3`. -/
theorem kernelInv3_def [DecidableEq V] (β : ℝ) :
    G.kernelInv3 β = (1 : Matrix V V ℝ) - β • (G.invSqrtDegDiag * G.weight * G.invSqrtDegDiag) := by
  unfold kernelInv3; convert rfl

/-- Kernel Instance 4 (`tab:graph-kernel-presentation`): `K_β⁻¹ = β I + S^{-1/2} ℒ S^{-1/2}`. -/
noncomputable def kernelInv4 (β : ℝ) (s : V → ℝ) : Matrix V V ℝ :=
  by classical exact β • (1 : Matrix V V ℝ) + invSqrtDiag s * G.unnormLaplacian * invSqrtDiag s

/-- Unfolding identity for `kernelInv4`. -/
theorem kernelInv4_def [DecidableEq V] (β : ℝ) (s : V → ℝ) :
    G.kernelInv4 β s =
      β • (1 : Matrix V V ℝ) + invSqrtDiag s * G.unnormLaplacian * invSqrtDiag s := by
  unfold kernelInv4; convert rfl

/-- Kernel Instance 5 (`tab:graph-kernel-presentation`): `K_β⁻¹ = S^{-1/2} (β I + ℒ) S^{-1/2}`. -/
noncomputable def kernelInv5 (β : ℝ) (s : V → ℝ) : Matrix V V ℝ :=
  by classical exact invSqrtDiag s * (β • (1 : Matrix V V ℝ) + G.unnormLaplacian) * invSqrtDiag s

/-- Unfolding identity for `kernelInv5`. -/
theorem kernelInv5_def [DecidableEq V] (β : ℝ) (s : V → ℝ) :
    G.kernelInv5 β s =
      invSqrtDiag s * (β • (1 : Matrix V V ℝ) + G.unnormLaplacian) * invSqrtDiag s := by
  unfold kernelInv5; convert rfl

/-- Kernel Instance 6 (`tab:graph-kernel-presentation`): `K_β⁻¹ = ℒ + b · 1 1ᵀ + β I`. -/
noncomputable def kernelInv6 (β b : ℝ) : Matrix V V ℝ :=
  by classical exact G.unnormLaplacian + b • allOnesMatrix V + β • (1 : Matrix V V ℝ)

/-- Unfolding identity for `kernelInv6`. -/
theorem kernelInv6_def [DecidableEq V] (β b : ℝ) :
    G.kernelInv6 β b = G.unnormLaplacian + b • allOnesMatrix V + β • (1 : Matrix V V ℝ) := by
  unfold kernelInv6; convert rfl

end EdgeWeightedGraph

/-- Regularized kernel matrix `M_{λ,β} = (K_β⁻¹ / (2λ) + I_n / (2n))⁻¹`
(`equ:regularized-kernel`, `main.tex:240`). -/
noncomputable def regularizedKernel {V : Type*} [Fintype V]
    (Kinv : Matrix V V ℝ) (lam : ℝ) : Matrix V V ℝ :=
  by classical exact
    ((1 / (2 * lam)) • Kinv + (1 / (2 * (Fintype.card V : ℝ))) • (1 : Matrix V V ℝ))⁻¹

/-- Unfolding identity for `regularizedKernel`. -/
theorem regularizedKernel_def {V : Type*} [Fintype V] [DecidableEq V]
    (Kinv : Matrix V V ℝ) (lam : ℝ) :
    regularizedKernel Kinv lam =
      ((1 / (2 * lam)) • Kinv + (1 / (2 * (Fintype.card V : ℝ))) • (1 : Matrix V V ℝ))⁻¹ := by
  unfold regularizedKernel; convert rfl

/-! ### Online node labeling, simplex projection, surrogate loss, and admissibility -/

/-- One-hot encoding vector `e_c ∈ ℝ^k` for label `c : Fin k` (`main.tex:200`). -/
def oneHot {k : ℕ} (c : Fin k) : Fin k → ℝ :=
  fun i ↦ if i = c then 1 else 0

/-- Unfolding identity for `oneHot`. -/
theorem oneHot_def {k : ℕ} (c : Fin k) :
    oneHot c = fun i ↦ if i = c then (1 : ℝ) else 0 := by rfl

@[simp]
theorem oneHot_apply {k : ℕ} (c i : Fin k) :
    oneHot c i = if i = c then 1 else 0 := by rfl

/-- Diagonal evaluation of `oneHot` equals `1`. -/
theorem oneHot_self {k : ℕ} (c : Fin k) : oneHot c c = 1 := by simp

/-- Off-support entries of `oneHot` vanish. -/
theorem oneHot_of_ne {k : ℕ} {c i : Fin k} (h : i ≠ c) : oneHot c i = 0 := by simp [h]

/-- Coordinates of `oneHot c` sum to `1`. -/
theorem sum_oneHot {k : ℕ} (c : Fin k) : ∑ i : Fin k, oneHot c i = 1 := by
  simp

/-- Multiclass 0-1 loss `ℓ(ŷ, y) = 1 - yᵀ ŷ` (`main.tex:222`). -/
def zeroOneLoss {k : ℕ} (yHat y : Fin k → ℝ) : ℝ :=
  1 - dotProduct y yHat

/-- Unfolding identity for `zeroOneLoss`. -/
theorem zeroOneLoss_def {k : ℕ} (yHat y : Fin k → ℝ) :
    zeroOneLoss yHat y = 1 - dotProduct y yHat := by rfl

@[simp]
theorem zeroOneLoss_oneHot {k : ℕ} (cHat c : Fin k) :
    zeroOneLoss (oneHot cHat) (oneHot c) = if cHat = c then 0 else 1 := by
  simp only [zeroOneLoss_def, dotProduct, oneHot_apply]
  by_cases h : cHat = c
  · subst h; simp
  · have hsum : (∑ i : Fin k, (if i = c then (1 : ℝ) else 0) * if i = cHat then 1 else 0) = 0 :=
      Finset.sum_eq_zero fun i _ ↦ by split_ifs with h1 h2 <;> simp_all
    rw [hsum]
    simp [h]

/-- Expected 0-1 loss `𝔼_{ĉ ~ q}[ℓ(e_ĉ, y)]` of a categorical prediction `q : PMF (Fin k)`. -/
noncomputable def expectedZeroOneLoss {k : ℕ} (q : PMF (Fin k)) (y : Fin k → ℝ) : ℝ :=
  ∑ c : Fin k, (q c).toReal * zeroOneLoss (oneHot c) y

/-- Unfolding identity for `expectedZeroOneLoss`. -/
theorem expectedZeroOneLoss_def {k : ℕ} (q : PMF (Fin k)) (y : Fin k → ℝ) :
    expectedZeroOneLoss q y = ∑ c : Fin k, (q c).toReal * zeroOneLoss (oneHot c) y := by rfl

/-- Allowed discrete label configurations `ℱ = {F ∈ {0, 1}^{k × V} : ∀ j, 1ᵀ F_{:,j} = 1}`
(`main.tex:224`). -/
def IsAllowedLabeling {k : ℕ} {V : Type*} (F : Matrix (Fin k) V ℝ) : Prop :=
  (∀ i j, F i j = 0 ∨ F i j = 1) ∧ ∀ j, ∑ i : Fin k, F i j = 1

@[simp]
theorem isAllowedLabeling_iff {k : ℕ} {V : Type*} {F : Matrix (Fin k) V ℝ} :
    IsAllowedLabeling F ↔ (∀ i j, F i j = 0 ∨ F i j = 1) ∧ ∀ j, ∑ i : Fin k, F i j = 1 := by
  rfl

/-- Graph quadratic smoothness functional `∑_{i=1}^k F_{i,:}ᵀ A F_{i,:}` (`main.tex:231`). -/
def quadSmoothness {k : ℕ} {V : Type*} [Fintype V]
    (A : Matrix V V ℝ) (F : Matrix (Fin k) V ℝ) : ℝ :=
  ∑ i : Fin k, dotProduct (F i) (A *ᵥ F i)

/-- Unfolding identity for `quadSmoothness`. -/
theorem quadSmoothness_def {k : ℕ} {V : Type*} [Fintype V]
    (A : Matrix V V ℝ) (F : Matrix (Fin k) V ℝ) :
    quadSmoothness A F = ∑ i : Fin k, dotProduct (F i) (A *ᵥ F i) := by rfl

/-- Smoothness-constrained discrete label set `ℱ_{λ,β}` (`equ:quadform`, `main.tex:231`). -/
def IsSmoothLabeling {k : ℕ} {V : Type*} [Fintype V]
    (Kinv : Matrix V V ℝ) (lam : ℝ) (F : Matrix (Fin k) V ℝ) : Prop :=
  IsAllowedLabeling F ∧ quadSmoothness Kinv F ≤ lam

@[simp]
theorem isSmoothLabeling_iff {k : ℕ} {V : Type*} [Fintype V]
    {Kinv : Matrix V V ℝ} {lam : ℝ} {F : Matrix (Fin k) V ℝ} :
    IsSmoothLabeling Kinv lam F ↔ IsAllowedLabeling F ∧ quadSmoothness Kinv F ≤ lam := by rfl

/-- Convex relaxation `F̄_{λ,β} = {F ∈ ℝ^{k × V} : tr(F M⁻¹ Fᵀ) ≤ 1}` (`appendix.tex:850`). -/
noncomputable def IsRelaxedLabeling {k : ℕ} {V : Type*} [Fintype V]
    (M : Matrix V V ℝ) (F : Matrix (Fin k) V ℝ) : Prop :=
  by classical exact quadSmoothness M⁻¹ F ≤ 1

/-- Unfolding equivalence for `IsRelaxedLabeling`. -/
theorem isRelaxedLabeling_def {k : ℕ} {V : Type*} [Fintype V] [DecidableEq V]
    (M : Matrix V V ℝ) (F : Matrix (Fin k) V ℝ) :
    IsRelaxedLabeling M F ↔ quadSmoothness M⁻¹ F ≤ 1 := by
  unfold IsRelaxedLabeling; convert Iff.rfl

/-- Literal uninverted display formula from `main.tex:236`, recorded for counterexample
verification in `SurrogateRegret.lean` (see `README.md#formalization-notes`). -/
def IsPaperLiteralRelaxedLabeling {k : ℕ} {V : Type*} [Fintype V]
    (M : Matrix V V ℝ) (F : Matrix (Fin k) V ℝ) : Prop :=
  quadSmoothness M F ≤ 1

@[simp]
theorem isPaperLiteralRelaxedLabeling_iff {k : ℕ} {V : Type*} [Fintype V]
    {M : Matrix V V ℝ} {F : Matrix (Fin k) V ℝ} :
    IsPaperLiteralRelaxedLabeling M F ↔ quadSmoothness M F ≤ 1 := by rfl

/-- Scaled expected regret `𝔼 ∑_t ℓ(ŷ_t, y_t) - α_k · inf_{F ∈ ℱ_{λ,K}} ∑_t ℓ(F_{:,t}, y_t)`
over an online node ordering `v : Fin n → V` (`main.tex:227, 433`, `appendix.tex:883`). -/
noncomputable def scaledOnlineRegret {k n : ℕ} {V : Type*} [Fintype V]
    (αk : ℝ) (Kinv : Matrix V V ℝ) (lam : ℝ)
    (v : Fin n → V) (q : Fin n → PMF (Fin k)) (y : Fin n → Fin k) : ℝ :=
  (∑ t : Fin n, expectedZeroOneLoss (q t) (oneHot (y t))) -
    αk * sInf ((fun F : Matrix (Fin k) V ℝ ↦
      ∑ t : Fin n, zeroOneLoss (fun i ↦ F i (v t)) (oneHot (y t))) ''
      {F | IsSmoothLabeling Kinv lam F})

/-- Unfolding identity for `scaledOnlineRegret`. -/
theorem scaledOnlineRegret_def {k n : ℕ} {V : Type*} [Fintype V]
    (αk : ℝ) (Kinv : Matrix V V ℝ) (lam : ℝ)
    (v : Fin n → V) (q : Fin n → PMF (Fin k)) (y : Fin n → Fin k) :
    scaledOnlineRegret αk Kinv lam v q y =
      (∑ t : Fin n, expectedZeroOneLoss (q t) (oneHot (y t))) -
        αk * sInf ((fun F : Matrix (Fin k) V ℝ ↦
          ∑ t : Fin n, zeroOneLoss (fun i ↦ F i (v t)) (oneHot (y t))) ''
          {F | IsSmoothLabeling Kinv lam F}) := by rfl

/-- Standard unscaled online regret (`α_k = 1`, `equ:def:regret`, `main.tex:227`). -/
noncomputable def onlineRegret {k n : ℕ} {V : Type*} [Fintype V]
    (Kinv : Matrix V V ℝ) (lam : ℝ)
    (v : Fin n → V) (q : Fin n → PMF (Fin k)) (y : Fin n → Fin k) : ℝ :=
  scaledOnlineRegret 1 Kinv lam v q y

/-- Unfolding identity for `onlineRegret`. -/
theorem onlineRegret_def {k n : ℕ} {V : Type*} [Fintype V]
    (Kinv : Matrix V V ℝ) (lam : ℝ)
    (v : Fin n → V) (q : Fin n → PMF (Fin k)) (y : Fin n → Fin k) :
    onlineRegret Kinv lam v q y = scaledOnlineRegret 1 Kinv lam v q y := by rfl

/-- Euclidean simplex projection `q(ψ) ∈ Δ_k` satisfying `q_i = max(ψ_i - τ, 0)` and
`∑_i q_i = 1` (`main.tex:261`), realized via `Optimization.projSimplex`. -/
noncomputable def simplexProjVec {k : ℕ} (ψ : Fin k → ℝ) : Fin k → ℝ :=
  fun i ↦ Optimization.projSimplex (WithLp.toLp 2 ψ) i

/-- Unfolding identity for `simplexProjVec`. -/
theorem simplexProjVec_def {k : ℕ} (ψ : Fin k → ℝ) :
    simplexProjVec ψ = fun i ↦ Optimization.projSimplex (WithLp.toLp 2 ψ) i := by rfl

@[simp]
theorem simplexProjVec_apply {k : ℕ} (ψ : Fin k → ℝ) (i : Fin k) :
    simplexProjVec ψ i = Optimization.projSimplex (WithLp.toLp 2 ψ) i := by rfl

/-- `simplexProjVec ψ` is a valid probability distribution on `Fin k`. -/
theorem isProbDist_simplexProjVec {k : ℕ} [NeZero k] (ψ : Fin k → ℝ) :
    ProbabilityTheory.IsProbDist (simplexProjVec ψ) := by
  have : Nonempty (Fin k) := Fin.pos_iff_nonempty.mp (NeZero.pos k)
  rw [ProbabilityTheory.isProbDist_iff]
  exact ⟨fun i ↦ Optimization.projSimplex_nonneg (WithLp.toLp 2 ψ) i,
    Optimization.sum_projSimplex (WithLp.toLp 2 ψ)⟩

/-- Prediction probability mass function `q_t(ψ_t) : PMF (Fin k)` (`main.tex:253, 261`). -/
noncomputable def simplexProjPMF {k : ℕ} [NeZero k] (ψ : Fin k → ℝ) : PMF (Fin k) :=
  (isProbDist_simplexProjVec ψ).toPMF

/-- Unfolding identity for `simplexProjPMF`. -/
theorem simplexProjPMF_def {k : ℕ} [NeZero k] (ψ : Fin k → ℝ) :
    simplexProjPMF ψ = (isProbDist_simplexProjVec ψ).toPMF := by rfl

@[simp]
theorem toReal_simplexProjPMF_apply {k : ℕ} [NeZero k] (ψ : Fin k → ℝ) (i : Fin k) :
    (simplexProjPMF ψ i).toReal = simplexProjVec ψ i := by
  rw [simplexProjPMF_def]
  exact ProbabilityTheory.IsProbDist.toReal_toPMF_apply (isProbDist_simplexProjVec ψ) i

/-- Support `S(ψ) = {i | 0 < q_i(ψ)}` of the simplex-projected distribution `q(ψ)`
(`main.tex:265`, Rakhlin-Sridharan 2017). -/
noncomputable def predSupport {k : ℕ} (ψ : Fin k → ℝ) : Finset (Fin k) :=
  Finset.univ.filter fun i ↦ 0 < simplexProjVec ψ i

/-- Unfolding identity for `predSupport`. -/
theorem predSupport_def {k : ℕ} (ψ : Fin k → ℝ) :
    predSupport ψ = Finset.univ.filter fun i ↦ 0 < simplexProjVec ψ i := by rfl

@[simp]
theorem mem_predSupport_iff {k : ℕ} (ψ : Fin k → ℝ) (i : Fin k) :
    i ∈ predSupport ψ ↔ 0 < simplexProjVec ψ i := by
  simp [predSupport_def]

/-- Surrogate convex loss `φ_ψ(g, e_c)` (`equ:surrogate-loss`, `main.tex:264-266`). -/
noncomputable def surrogateLoss {k : ℕ} (ψ g : Fin k → ℝ) (c : Fin k) : ℝ :=
  let S := predSupport ψ
  if c ∈ S then
    1 - g c + ((∑ i ∈ S, g i) - 1) / (S.card : ℝ)
  else
    let others := Finset.univ.erase c
    if hne : others.Nonempty then
      (1 + others.sup' hne (fun r ↦ g r - g c)) / (1 + 1 / (S.card : ℝ))
    else
      0

/-- Unfolding identity for `surrogateLoss`. -/
theorem surrogateLoss_def {k : ℕ} (ψ g : Fin k → ℝ) (c : Fin k) :
    surrogateLoss ψ g c =
      if c ∈ predSupport ψ then
        1 - g c + ((∑ i ∈ predSupport ψ, g i) - 1) / ((predSupport ψ).card : ℝ)
      else
        if hne : (Finset.univ.erase c).Nonempty then
          (1 + (Finset.univ.erase c).sup' hne (fun r ↦ g r - g c)) /
            (1 + 1 / ((predSupport ψ).card : ℝ))
        else 0 := by rfl

/-- Chosen subgradient `∇_t ∈ ∂_g φ_{ψ}(ψ, e_c)` used in `Relaxation` and `FastONL`
(`appendix.tex:823, 1039`). -/
noncomputable def surrogateSubgrad {k : ℕ} (ψ : Fin k → ℝ) (c : Fin k) : Fin k → ℝ :=
  let S := predSupport ψ
  if c ∈ S then
    fun i ↦ (if i ∈ S then (1 : ℝ) / (S.card : ℝ) else 0) - oneHot c i
  else
    let others := Finset.univ.erase c
    if hne : others.Nonempty then
      let rStar := Classical.choose (others.exists_mem_eq_sup' hne (fun r ↦ ψ r - ψ c))
      fun i ↦ (oneHot rStar i - oneHot c i) / (1 + 1 / (S.card : ℝ))
    else
      0

/-- Unfolding identity for `surrogateSubgrad`. -/
theorem surrogateSubgrad_def {k : ℕ} (ψ : Fin k → ℝ) (c : Fin k) :
    surrogateSubgrad ψ c =
      if c ∈ predSupport ψ then
        fun i ↦ (if i ∈ predSupport ψ then (1 : ℝ) / ((predSupport ψ).card : ℝ) else 0) -
          oneHot c i
      else
        if hne : (Finset.univ.erase c).Nonempty then
          let rStar := Classical.choose
            ((Finset.univ.erase c).exists_mem_eq_sup' hne (fun r ↦ ψ r - ψ c))
          fun i ↦ (oneHot rStar i - oneHot c i) / (1 + 1 / ((predSupport ψ).card : ℝ))
        else 0 := by rfl

/-- Euclidean norm `‖g‖_2 = √(∑_i g_i²)` on `Fin k → ℝ`. -/
noncomputable def l2VecNorm {k : ℕ} (g : Fin k → ℝ) : ℝ :=
  ‖WithLp.toLp 2 g‖

/-- Unfolding identity for `l2VecNorm`. -/
theorem l2VecNorm_def {k : ℕ} (g : Fin k → ℝ) :
    l2VecNorm g = ‖WithLp.toLp 2 g‖ := by rfl

/-- Squared Euclidean norm equals the sum of squared coordinates. -/
theorem l2VecNorm_sq {k : ℕ} (g : Fin k → ℝ) :
    l2VecNorm g ^ 2 = ∑ i : Fin k, g i ^ 2 := by
  rw [l2VecNorm_def, EuclideanSpace.norm_sq_eq]
  simp

/-- Admissible relaxation sequence `Rel_t(∇_{1:t})` (`def:admissibility`, `main.tex:272-280`),
expressed in exact inf-sup quantifier form free of conditionally-complete-lattice junk values:
for every `ε > 0` there exists `ψ_t ∈ ℝ^k` uniformly bounding `gᵀ ψ_t + Rel_t ≤ Rel_{t-1} + ε`
over `‖g‖_2 ≤ D`, together with the terminal condition at `t = n`. -/
def IsAdmissibleRelaxation {k n : ℕ} {V : Type*} [Fintype V]
    (D : ℝ) (Kinv : Matrix V V ℝ) (lam : ℝ) (v : Fin n → V)
    (Rel : (t : Fin (n + 1)) → (Fin t.val → Fin k → ℝ) → ℝ) : Prop :=
  (∀ (t : Fin n) (hist : Fin t.val → Fin k → ℝ),
    (∀ j, l2VecNorm (hist j) ≤ D) →
    ∀ ε : ℝ, 0 < ε → ∃ ψ : Fin k → ℝ, ∀ g : Fin k → ℝ, l2VecNorm g ≤ D →
      dotProduct g ψ + Rel t.succ (Fin.snoc hist g) ≤ Rel t.castSucc hist + ε) ∧
  ∀ (grads : Fin n → Fin k → ℝ),
    (∀ t, l2VecNorm (grads t) ≤ D) →
    ∀ F : Matrix (Fin k) V ℝ, IsSmoothLabeling Kinv lam F →
      -(∑ t : Fin n, dotProduct (grads t) (fun i ↦ F i (v t))) ≤
        Rel (Fin.last n) grads

@[simp]
theorem isAdmissibleRelaxation_iff {k n : ℕ} {V : Type*} [Fintype V]
    {D : ℝ} {Kinv : Matrix V V ℝ} {lam : ℝ} {v : Fin n → V}
    {Rel : (t : Fin (n + 1)) → (Fin t.val → Fin k → ℝ) → ℝ} :
    IsAdmissibleRelaxation D Kinv lam v Rel ↔
      (∀ (t : Fin n) (hist : Fin t.val → Fin k → ℝ),
        (∀ j, l2VecNorm (hist j) ≤ D) →
        ∀ ε : ℝ, 0 < ε → ∃ ψ : Fin k → ℝ, ∀ g : Fin k → ℝ, l2VecNorm g ≤ D →
          dotProduct g ψ + Rel t.succ (Fin.snoc hist g) ≤ Rel t.castSucc hist + ε) ∧
      ∀ (grads : Fin n → Fin k → ℝ),
        (∀ t, l2VecNorm (grads t) ≤ D) →
        ∀ F : Matrix (Fin k) V ℝ, IsSmoothLabeling Kinv lam F →
          -(∑ t : Fin n, dotProduct (grads t) (fun i ↦ F i (v t))) ≤
            Rel (Fin.last n) grads := by rfl

/-- Explicit witness score rule `ψ_t(∇_{1:t-1})` achieving the recursive admissibility
inequality `gᵀ ψ_t + Rel_t(∇_{1:t-1}, g) ≤ Rel_{t-1}(∇_{1:t-1})` (`lemma:relaxed-score`,
`appendix.tex:695-698`). -/
def IsAdmissibleScoreRule {k n : ℕ}
    (D : ℝ) (Rel : (t : Fin (n + 1)) → (Fin t.val → Fin k → ℝ) → ℝ)
    (score : (t : Fin n) → (Fin t.val → Fin k → ℝ) → Fin k → ℝ) : Prop :=
  ∀ (t : Fin n) (hist : Fin t.val → Fin k → ℝ),
    (∀ j, l2VecNorm (hist j) ≤ D) →
    ∀ g : Fin k → ℝ, l2VecNorm g ≤ D →
      dotProduct g (score t hist) + Rel t.succ (Fin.snoc hist g) ≤ Rel t.castSucc hist

@[simp]
theorem isAdmissibleScoreRule_iff {k n : ℕ}
    {D : ℝ} {Rel : (t : Fin (n + 1)) → (Fin t.val → Fin k → ℝ) → ℝ}
    {score : (t : Fin n) → (Fin t.val → Fin k → ℝ) → Fin k → ℝ} :
    IsAdmissibleScoreRule D Rel score ↔
      ∀ (t : Fin n) (hist : Fin t.val → Fin k → ℝ),
        (∀ j, l2VecNorm (hist j) ≤ D) →
        ∀ g : Fin k → ℝ, l2VecNorm g ≤ D →
          dotProduct g (score t hist) + Rel t.succ (Fin.snoc hist g) ≤
            Rel t.castSucc hist := by rfl

end Papers.arxiv_2305_16257
