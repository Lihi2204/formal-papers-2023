module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Isaac Pesenson, "Exact positive cubature
   formulas via generalized sampling on combinatorial graphs", arXiv:2307.14610,
   https://arxiv.org/abs/2307.14610. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2307_14610.SpectralPoincare

/-!
# Generalized Poincaré Inequalities on Partitioned Graphs and Sampling Frames

This module formalizes Section 4 of Isaac Pesenson's paper *Exact positive cubature formulas via
generalized sampling on combinatorial graphs* (`arXiv:2307.14610v2`):

1. **Cluster partitions and sampling families**: `ClusterPartition V J` partitioning a finite
   vertex type `V` into pairwise disjoint clusters `S_j` of cardinality at least `2` (Eq. (4.1)),
   connectedness `IsConnectedPartition G P`, cluster restriction `restrictToCluster`, indicator
   `clusterIndicator`, and sampling families `ClusterSampling P` with normalized sampling vectors
   `normalizedSampleVec P Ξ j` ($\zeta_j$, Eq. (4.3)).
2. **Local-to-global gradient bound** (Eq. (4.4)): `sum_induced_gradNorm_sq_le_gradNorm_sq`
   proving `∑ j, ‖∇_j f_j‖_{\ell^2(S_j)}^2 ≤ ‖∇ f‖_{\ell^2(G)}^2`.
3. **Generalized $\ell^2$ Poincaré inequality** (Theorem 4.1, Eq. (4.5)):
   `cluster_poincare_l2_bound` bounding `∑ j, ∑ v ∈ S_j, |f(v) - ⟪ζ_j, f⟫ χ_j(v)|^2` by
   `Θ_Ξ * ‖∇ f‖_{\ell^2(G)}^2`.
4. **Plancherel–Pólya / Hilbert frame inequalities** (Corollary 4.1, Eq. (4.7)):
   `plancherel_polya_frame_bounds` establishing the scale-invariant lower and upper frame bounds on
   `G.paleyWiener ω`, together with concrete `Fin 2` counterexamples
   (`counterexample_corollary_pp2_upper_bound`, `counterexample_corollary_pp2_lower_bound`) showing
   why the paper's unnormalized constants `a = max_j |Ψ_j(φ_{0,j})|^{-2}` and
   `c = max_j ‖ψ_j‖^2` require normalization.

## Main declarations

- `Papers.arxiv_2307_14610.ClusterPartition`,
  `Papers.arxiv_2307_14610.IsConnectedPartition`,
  `Papers.arxiv_2307_14610.ClusterSampling`: finite cluster partitions and sampling families.
- `Papers.arxiv_2307_14610.normalizedSampleVec`,
  `Papers.arxiv_2307_14610.clusterTheta`,
  `Papers.arxiv_2307_14610.maxClusterTheta`: normalized sampling functionals and cluster
  Poincaré constants.
- `Papers.arxiv_2307_14610.sum_induced_gradNorm_sq_le_gradNorm_sq`: Eq. (4.4).
- `Papers.arxiv_2307_14610.cluster_poincare_l2_bound`: Theorem 4.1.
- `Papers.arxiv_2307_14610.plancherel_polya_frame_bounds`: Corollary 4.1.
- `Papers.arxiv_2307_14610.counterexample_corollary_pp2_upper_bound`,
  `Papers.arxiv_2307_14610.counterexample_corollary_pp2_lower_bound`: concrete $K_2$
  counterexamples for the unnormalized constants in Eq. (4.7).

## Source correspondence

- Section 4:
  - Eq. (4.1): `ClusterPartition`.
  - Eqs. (4.2) and (4.3): `ClusterSampling`, `normalizedSampleVec`.
  - Eq. (4.4): `sum_induced_gradNorm_sq_le_gradNorm_sq`.
  - Theorem 4.1 (Eq. (4.5)): `cluster_poincare_l2_bound`.
  - Corollary 4.1 (Eq. (4.7)): `plancherel_polya_frame_bounds`.
-/

public section

open scoped InnerProductSpace Real

namespace Papers.arxiv_2307_14610

/-! ### Cluster Partitions and Induced Subgraph Connectedness -/

/-- A disjoint cover (partition) `{S_j}_{j ∈ J}` of a finite vertex type `V` (Eq. (4.1))
in which every cluster `S_j` has at least two vertices (`2 ≤ |S_j|`). -/
@[ext]
structure ClusterPartition (V J : Type*) [Fintype V] [Fintype J] where
  /-- The vertex subset `S_j ⊆ V` assigned to cluster index `j : J`. -/
  cluster : J → Finset V
  /-- Distinct clusters are pairwise disjoint. -/
  pairwiseDisjoint : Pairwise fun i j ↦ Disjoint (cluster i) (cluster j)
  /-- Every vertex belongs to at least one cluster. -/
  cover : ∀ v : V, ∃ j : J, v ∈ cluster j
  /-- Each cluster contains at least two vertices so its induced Laplacian has `λ_{1,j} > 0`. -/
  two_le_card : ∀ j : J, 2 ≤ (cluster j).card

namespace ClusterPartition

variable {V J : Type*} [Fintype V] [Fintype J] (P : ClusterPartition V J)

/-- Every cluster is nonempty. -/
theorem nonempty_cluster (j : J) : Nonempty (P.cluster j) :=
  (Finset.card_pos.mp (Nat.zero_lt_of_lt (P.two_le_card j))).coe_sort

/-- Every vertex `v : V` belongs to a unique cluster `P.cluster j`. -/
theorem existsUnique_mem (v : V) : ∃! j : J, v ∈ P.cluster j := by
  obtain ⟨j, hj⟩ := P.cover v
  refine ⟨j, hj, fun k hk ↦ ?_⟩
  by_contra hne
  exact Finset.disjoint_left.mp (P.pairwiseDisjoint hne) hk hj

/-- Partitioning a sum over `V` by the clusters `P.cluster j`. -/
theorem sum_clusters_eq_sum {M : Type*} [AddCommMonoid M] (f : V → M) :
    ∑ j : J, ∑ v ∈ P.cluster j, f v = ∑ v : V, f v := by
  classical
  rw [← Finset.sum_biUnion (fun i _ j _ hij ↦ P.pairwiseDisjoint hij)]
  congr 1
  ext v
  simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, iff_true]
  exact P.cover v

/-- The sum of cluster cardinalities equals `Fintype.card V`. -/
theorem sum_card_eq : ∑ j : J, (P.cluster j).card = Fintype.card V := by
  have h := P.sum_clusters_eq_sum (fun _ : V ↦ (1 : ℕ))
  simpa using h

/-- Maximum cluster cardinality `max_{j ∈ J} |S_j|` for a nonempty index type `J`. -/
noncomputable def maxCard [Nonempty J] : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty fun j : J ↦ ((P.cluster j).card : ℝ)

theorem le_maxCard [Nonempty J] (j : J) : ((P.cluster j).card : ℝ) ≤ P.maxCard :=
  Finset.le_sup' (fun i : J ↦ ((P.cluster i).card : ℝ)) (Finset.mem_univ j)

theorem maxCard_pos [Nonempty J] : 0 < P.maxCard := by
  obtain ⟨j₀⟩ := ‹Nonempty J›
  have h2 : (2 : ℝ) ≤ ((P.cluster j₀).card : ℝ) := Nat.ofNat_le_cast.mpr (P.two_le_card j₀)
  linarith [P.le_maxCard j₀]

end ClusterPartition

/-- Predicate stating that every cluster `P.cluster j` induces a connected subgraph of `G`. -/
@[expose]
def IsConnectedPartition {V J : Type*} [Fintype V] [Fintype J]
    (G : WeightedGraph V) (P : ClusterPartition V J) : Prop :=
  ∀ j : J, (G.inducedSubgraph (P.cluster j)).Connected

/-! ### Cluster Restriction, Indicators, Extensions, and Normalized Sampling Vectors -/

section ClusterSignals

variable {V J : Type*} [Fintype V] [Fintype J] (P : ClusterPartition V J)

/-- Restriction `f|_{S_j}` of a graph signal `f : EuclideanSpace ℂ V` to the cluster `P.cluster j`.
-/
@[expose]
noncomputable def restrictToCluster (j : J) (f : EuclideanSpace ℂ V) :
    EuclideanSpace ℂ (P.cluster j) :=
  WithLp.toLp 2 fun u : P.cluster j ↦ f u.1

@[simp]
theorem restrictToCluster_apply (j : J) (f : EuclideanSpace ℂ V) (u : P.cluster j) :
    restrictToCluster P j f u = f u.1 :=
  rfl

/-- Indicator signal `χ_j` of cluster `P.cluster j` in `EuclideanSpace ℂ V`. -/
noncomputable def clusterIndicator (j : J) : EuclideanSpace ℂ V :=
  WithLp.toLp 2 ((P.cluster j : Set V).indicator fun _ : V ↦ (1 : ℂ))

@[simp]
theorem clusterIndicator_apply_mem (j : J) {v : V} (hv : v ∈ P.cluster j) :
    clusterIndicator P j v = 1 :=
  Set.indicator_of_mem hv (fun _ : V ↦ (1 : ℂ))

@[simp]
theorem clusterIndicator_apply_not_mem (j : J) {v : V} (hv : v ∉ P.cluster j) :
    clusterIndicator P j v = 0 :=
  Set.indicator_of_notMem hv (fun _ : V ↦ (1 : ℂ))

/-- Extension by zero of a cluster signal `g : EuclideanSpace ℂ (P.cluster j)` to `V`. -/
noncomputable def extendClusterSignal (j : J) (g : EuclideanSpace ℂ (P.cluster j)) :
    EuclideanSpace ℂ V := by
  classical
  exact WithLp.toLp 2 fun v : V ↦ if hv : v ∈ P.cluster j then g ⟨v, hv⟩ else 0

@[simp]
theorem extendClusterSignal_apply_mem (j : J) (g : EuclideanSpace ℂ (P.cluster j))
    {v : V} (hv : v ∈ P.cluster j) :
    extendClusterSignal P j g v = g ⟨v, hv⟩ := by
  classical
  simp [extendClusterSignal, hv]

@[simp]
theorem extendClusterSignal_apply_not_mem (j : J) (g : EuclideanSpace ℂ (P.cluster j))
    {v : V} (hv : v ∉ P.cluster j) :
    extendClusterSignal P j g v = 0 := by
  classical
  simp [extendClusterSignal, hv]

/-- Inner product of an extended cluster signal with `f : EuclideanSpace ℂ V` equals the cluster
inner product with `restrictToCluster P j f`. -/
theorem inner_extendClusterSignal_eq (j : J) (g : EuclideanSpace ℂ (P.cluster j))
    (f : EuclideanSpace ℂ V) :
    ⟪extendClusterSignal P j g, f⟫_ℂ = ⟪g, restrictToCluster P j f⟫_ℂ := by
  classical
  rw [PiLp.inner_apply, PiLp.inner_apply]
  have hzero : ∀ v ∈ (Finset.univ : Finset V), v ∉ P.cluster j →
      ⟪extendClusterSignal P j g v, f v⟫_ℂ = 0 := fun v _ hv ↦ by
    simp [hv]
  rw [← Finset.sum_subset (Finset.subset_univ (P.cluster j)) hzero, ← Finset.sum_attach]
  refine Finset.sum_congr rfl fun u _ ↦ ?_
  simp [RCLike.inner_apply]

/-- Zero-extension preserves the $\ell^2$ norm of a cluster signal. -/
theorem norm_extendClusterSignal (j : J) (g : EuclideanSpace ℂ (P.cluster j)) :
    ‖extendClusterSignal P j g‖ = ‖g‖ := by
  classical
  refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
  rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
  have hzero : ∀ v ∈ (Finset.univ : Finset V), v ∉ P.cluster j →
      ‖extendClusterSignal P j g v‖ ^ 2 = 0 := fun v _ hv ↦ by
    simp [hv]
  rw [← Finset.sum_subset (Finset.subset_univ (P.cluster j)) hzero, ← Finset.sum_attach]
  refine Finset.sum_congr rfl fun u _ ↦ ?_
  simp

/-- The sum of squared norms of cluster restrictions equals `‖f‖^2`. -/
theorem sum_norm_restrictToCluster_sq (f : EuclideanSpace ℂ V) :
    ∑ j : J, ‖restrictToCluster P j f‖ ^ 2 = ‖f‖ ^ 2 := by
  simp_rw [EuclideanSpace.norm_sq_eq, restrictToCluster_apply]
  have h : ∀ j : J, (∑ i : P.cluster j, ‖f i.1‖ ^ 2) = ∑ v ∈ P.cluster j, ‖f v‖ ^ 2 :=
    fun j ↦ Finset.sum_attach (P.cluster j) (fun v ↦ ‖f v‖ ^ 2)
  simp_rw [h]
  exact P.sum_clusters_eq_sum (fun v ↦ ‖f v‖ ^ 2)

/-- A family of cluster sampling vectors `ψ_j ∈ \ell^2(S_j)` (Eq. (4.2)) whose inner
products with the normalized cluster zero eigenfunctions `φ_{0,j}` are nonzero. -/
structure ClusterSampling where
  /-- Cluster weight vector `ψ_j` supported on `P.cluster j`. -/
  ψ : ∀ j : J, EuclideanSpace ℂ (P.cluster j)
  /-- Non-orthogonality to the constant eigenfunction `φ_{0,j}` on every cluster. -/
  inner_zeroEigenfunction_ne_zero :
    ∀ j : J, ⟪ψ j, zeroEigenfunction (P.cluster j)⟫_ℂ ≠ 0

/-- The cluster Poincaré ratio `θ_j = ‖ψ_j‖^2 / |⟪ψ_j, φ_{0,j}⟫|^2`. -/
@[expose]
noncomputable def clusterPoincareRatio (Ξ : ClusterSampling P) (j : J) : ℝ :=
  poincareRatio (Ξ.ψ j)

theorem clusterPoincareRatio_def (Ξ : ClusterSampling P) (j : J) :
    clusterPoincareRatio P Ξ j = poincareRatio (Ξ.ψ j) :=
  rfl

/-- The cluster Poincaré constant `Θ_j = θ_j / λ_{1,j}`. -/
@[expose]
noncomputable def clusterTheta (G : WeightedGraph V) (Ξ : ClusterSampling P) (j : J) : ℝ :=
  clusterPoincareRatio P Ξ j / (G.inducedSubgraph (P.cluster j)).firstNonzeroEigenvalue

theorem clusterTheta_def (G : WeightedGraph V) (Ξ : ClusterSampling P) (j : J) :
    clusterTheta P G Ξ j =
      clusterPoincareRatio P Ξ j / (G.inducedSubgraph (P.cluster j)).firstNonzeroEigenvalue :=
  rfl

theorem clusterTheta_nonneg (G : WeightedGraph V) (Ξ : ClusterSampling P) (j : J) :
    0 ≤ clusterTheta P G Ξ j :=
  div_nonneg (poincareRatio_nonneg _)
    (G.inducedSubgraph (P.cluster j)).firstNonzeroEigenvalue_nonneg

/-- The global cluster Poincaré constant `Θ_Ξ = max_{j ∈ J} Θ_j` (`A_Ξ`). -/
noncomputable def maxClusterTheta [Nonempty J] (G : WeightedGraph V) (Ξ : ClusterSampling P) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty fun j : J ↦ clusterTheta P G Ξ j

theorem le_maxClusterTheta [Nonempty J] (G : WeightedGraph V) (Ξ : ClusterSampling P) (j : J) :
    clusterTheta P G Ξ j ≤ maxClusterTheta P G Ξ :=
  Finset.le_sup' (fun i : J ↦ clusterTheta P G Ξ i) (Finset.mem_univ j)

theorem maxClusterTheta_nonneg [Nonempty J] (G : WeightedGraph V) (Ξ : ClusterSampling P) :
    0 ≤ maxClusterTheta P G Ξ := by
  obtain ⟨j₀⟩ := ‹Nonempty J›
  exact (clusterTheta_nonneg P G Ξ j₀).trans (le_maxClusterTheta P G Ξ j₀)

/-- The normalized sampling vector `\zeta_j` (Eq. (4.3)) in `EuclideanSpace ℂ V`, defined so
that `⟪ζ_j, f⟫_ℂ = ⟪ψ_j, f|_{S_j}⟫_ℂ / (√|S_j| * ⟪ψ_j, φ_{0,j}⟫_ℂ)`. -/
noncomputable def normalizedSampleVec (Ξ : ClusterSampling P) (j : J) : EuclideanSpace ℂ V :=
  star ((1 : ℂ) / ((Real.sqrt ((P.cluster j).card : ℝ) : ℂ) *
    ⟪Ξ.ψ j, zeroEigenfunction (P.cluster j)⟫_ℂ)) • extendClusterSignal P j (Ξ.ψ j)

/-- Evaluation formula (Eq. (4.3)):
`⟪ζ_j, f⟫_ℂ = ⟪ψ_j, f|_{S_j}⟫_ℂ / (√|S_j| * ⟪ψ_j, φ_{0,j}⟫_ℂ)`. -/
theorem inner_normalizedSampleVec_eq (Ξ : ClusterSampling P) (j : J)
    (f : EuclideanSpace ℂ V) :
    ⟪normalizedSampleVec P Ξ j, f⟫_ℂ =
      ⟪Ξ.ψ j, restrictToCluster P j f⟫_ℂ /
        ((Real.sqrt ((P.cluster j).card : ℝ) : ℂ) *
          ⟪Ξ.ψ j, zeroEigenfunction (P.cluster j)⟫_ℂ) := by
  rw [normalizedSampleVec, inner_smul_left, starRingEnd_apply, star_star,
    inner_extendClusterSignal_eq, one_div_mul_eq_div]

/-- Each normalized sampling functional evaluates to `1` on its cluster indicator `χ_j`. -/
theorem inner_normalizedSampleVec_clusterIndicator (Ξ : ClusterSampling P) (j : J) :
    ⟪normalizedSampleVec P Ξ j, clusterIndicator P j⟫_ℂ = 1 := by
  rw [inner_normalizedSampleVec_eq]
  have h2 := P.two_le_card j
  have hcard_pos : (0 : ℝ) < ((P.cluster j).card : ℝ) := Nat.cast_pos.mpr (by omega)
  have hsqrt_ne : (Real.sqrt ((P.cluster j).card : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.sqrt_ne_zero'.mpr hcard_pos)
  have hψ0 : ⟪Ξ.ψ j, zeroEigenfunction (P.cluster j)⟫_ℂ ≠ 0 :=
    Ξ.inner_zeroEigenfunction_ne_zero j
  have hres : restrictToCluster P j (clusterIndicator P j) =
      (Real.sqrt ((P.cluster j).card : ℝ) : ℂ) • zeroEigenfunction (P.cluster j) := by
    ext u
    simp only [restrictToCluster_apply, clusterIndicator_apply_mem P j u.2,
      PiLp.smul_apply, zeroEigenfunction_apply, Fintype.card_coe, smul_eq_mul, one_div,
      Complex.ofReal_inv]
    exact (mul_inv_cancel₀ hsqrt_ne).symm
  rw [hres, inner_smul_right, mul_comm ((Real.sqrt ((P.cluster j).card : ℝ) : ℂ))]
  exact div_self (mul_ne_zero hψ0 hsqrt_ne)

/-- Squared norm of `normalizedSampleVec P Ξ j`:
`‖ζ_j‖^2 = ‖ψ_j‖^2 / (|S_j| * ‖⟪ψ_j, φ_{0,j}⟫‖^2)`. -/
theorem norm_normalizedSampleVec_sq (Ξ : ClusterSampling P) (j : J) :
    ‖normalizedSampleVec P Ξ j‖ ^ 2 =
      ‖Ξ.ψ j‖ ^ 2 / (((P.cluster j).card : ℝ) *
        ‖⟪Ξ.ψ j, zeroEigenfunction (P.cluster j)⟫_ℂ‖ ^ 2) := by
  have hcard_nonneg : (0 : ℝ) ≤ ((P.cluster j).card : ℝ) := Nat.cast_nonneg _
  rw [normalizedSampleVec, norm_smul, norm_star, norm_div, norm_one, norm_mul,
    Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _),
    norm_extendClusterSignal, mul_pow, div_pow, one_pow, mul_pow, Real.sq_sqrt hcard_nonneg,
    one_div_mul_eq_div]

/-- Cauchy–Schwarz bound for each cluster sample:
`|⟪ζ_j, f⟫|^2 ≤ ‖ζ_j‖^2 * ‖f|_{S_j}‖^2`. -/
theorem norm_inner_normalizedSampleVec_sq_le (Ξ : ClusterSampling P) (j : J)
    (f : EuclideanSpace ℂ V) :
    ‖⟪normalizedSampleVec P Ξ j, f⟫_ℂ‖ ^ 2 ≤
      ‖normalizedSampleVec P Ξ j‖ ^ 2 * ‖restrictToCluster P j f‖ ^ 2 := by
  have h2 := P.two_le_card j
  have hcard_pos : (0 : ℝ) < ((P.cluster j).card : ℝ) := Nat.cast_pos.mpr (by omega)
  rw [inner_normalizedSampleVec_eq, norm_normalizedSampleVec_sq, norm_div, div_pow, norm_mul,
    Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _), mul_pow,
    Real.sq_sqrt hcard_pos.le, div_mul_eq_mul_div]
  refine div_le_div_of_nonneg_right ?_ (by positivity)
  calc ‖⟪Ξ.ψ j, restrictToCluster P j f⟫_ℂ‖ ^ 2
      ≤ (‖Ξ.ψ j‖ * ‖restrictToCluster P j f‖) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) (norm_inner_le_norm _ _) 2
    _ = ‖Ξ.ψ j‖ ^ 2 * ‖restrictToCluster P j f‖ ^ 2 := mul_pow _ _ 2

/-- Maximum squared norm `max_{j ∈ J} ‖ζ_j‖^2` of the normalized sampling vectors. -/
noncomputable def maxSampleVecNormSq [Nonempty J] (Ξ : ClusterSampling P) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty fun j : J ↦ ‖normalizedSampleVec P Ξ j‖ ^ 2

theorem le_maxSampleVecNormSq [Nonempty J] (Ξ : ClusterSampling P) (j : J) :
    ‖normalizedSampleVec P Ξ j‖ ^ 2 ≤ maxSampleVecNormSq P Ξ :=
  Finset.le_sup' (fun i : J ↦ ‖normalizedSampleVec P Ξ i‖ ^ 2) (Finset.mem_univ j)

end ClusterSignals

/-! ### Local-to-Global Gradient Bound and Generalized $\ell^2$ Poincaré Inequality -/

section GeneralizedPoincare

variable {V J : Type*} [Fintype V] [Fintype J]

/-- **Equation (4.4)**: the sum of squared induced-cluster gradient norms is
bounded above by the global squared gradient norm:
`∑_{j ∈ J} ‖∇_j f_j‖_{\ell^2(S_j)}^2 ≤ ‖∇ f‖_{\ell^2(G)}^2`. -/
theorem sum_induced_gradNorm_sq_le_gradNorm_sq (G : WeightedGraph V) (P : ClusterPartition V J)
    (f : EuclideanSpace ℂ V) :
    ∑ j : J, (G.inducedSubgraph (P.cluster j)).gradNorm (restrictToCluster P j f) ^ 2 ≤
      G.gradNorm f ^ 2 := by
  classical
  simp_rw [WeightedGraph.gradNorm_sq, WeightedGraph.gradEnergy_def,
    WeightedGraph.inducedSubgraph_weight, restrictToCluster_apply, ← Finset.mul_sum]
  refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
  have hinner : ∀ j : J,
      (∑ u : P.cluster j, ∑ v : P.cluster j, ‖f u.1 - f v.1‖ ^ 2 * G.weight u.1 v.1) ≤
        ∑ u ∈ P.cluster j, ∑ v : V, ‖f u - f v‖ ^ 2 * G.weight u v := fun j ↦ by
    have h1 : (∑ u : P.cluster j, ∑ v : P.cluster j, ‖f u.1 - f v.1‖ ^ 2 * G.weight u.1 v.1) =
        ∑ u ∈ P.cluster j, ∑ v ∈ P.cluster j, ‖f u - f v‖ ^ 2 * G.weight u v := by
      calc (∑ u : P.cluster j, ∑ v : P.cluster j, ‖f u.1 - f v.1‖ ^ 2 * G.weight u.1 v.1)
          = ∑ u : P.cluster j, ∑ v ∈ P.cluster j, ‖f u.1 - f v‖ ^ 2 * G.weight u.1 v :=
              Finset.sum_congr rfl fun u _ ↦
                Finset.sum_attach (P.cluster j) (fun v ↦ ‖f u.1 - f v‖ ^ 2 * G.weight u.1 v)
        _ = ∑ u ∈ P.cluster j, ∑ v ∈ P.cluster j, ‖f u - f v‖ ^ 2 * G.weight u v :=
              Finset.sum_attach (P.cluster j)
                (fun u ↦ ∑ v ∈ P.cluster j, ‖f u - f v‖ ^ 2 * G.weight u v)
    rw [h1]
    exact Finset.sum_le_sum fun u _ ↦
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
        fun _ _ _ ↦ mul_nonneg (sq_nonneg _) (G.weight_nonneg _ _)
  calc ∑ j : J, ∑ u : P.cluster j, ∑ v : P.cluster j, ‖f u.1 - f v.1‖ ^ 2 * G.weight u.1 v
      ≤ ∑ j : J, ∑ u ∈ P.cluster j, ∑ v : V, ‖f u - f v‖ ^ 2 * G.weight u v :=
        Finset.sum_le_sum fun j _ ↦ hinner j
    _ = ∑ u : V, ∑ v : V, ‖f u - f v‖ ^ 2 * G.weight u v :=
        P.sum_clusters_eq_sum fun u ↦ ∑ v : V, ‖f u - f v‖ ^ 2 * G.weight u v

/-- **Theorem 4.1 (Eq. (4.5))**:
Let `G` be a finite weighted graph partitioned into connected clusters `{S_j}_{j ∈ J}` of size
at least `2`, with cluster sampling family `Ξ`. For every `f : EuclideanSpace ℂ V`,
`∑_{j ∈ J} ∑_{v ∈ S_j} ‖f v - ⟪ζ_j, f⟫_ℂ * χ_j v‖^2 ≤ Θ_Ξ * ‖∇ f‖_{\ell^2(G)}^2`. -/
theorem cluster_poincare_l2_bound [Nonempty J] (G : WeightedGraph V) (P : ClusterPartition V J)
    (hconn : IsConnectedPartition G P) (Ξ : ClusterSampling P) (f : EuclideanSpace ℂ V) :
    ∑ j : J, ∑ v ∈ P.cluster j,
        ‖f v - ⟪normalizedSampleVec P Ξ j, f⟫_ℂ * clusterIndicator P j v‖ ^ 2 ≤
      maxClusterTheta P G Ξ * G.gradNorm f ^ 2 := by
  have hcluster : ∀ j : J,
      (∑ v ∈ P.cluster j, ‖f v - ⟪normalizedSampleVec P Ξ j, f⟫_ℂ * clusterIndicator P j v‖ ^ 2) ≤
        clusterTheta P G Ξ j *
          (G.inducedSubgraph (P.cluster j)).gradNorm (restrictToCluster P j f) ^ 2 := fun j ↦ by
    have hcard_j : 2 ≤ Fintype.card (P.cluster j) := by
      rw [Fintype.card_coe]
      exact P.two_le_card j
    have hcol := (G.inducedSubgraph (P.cluster j)).norm_sub_proj_sq_le (hconn j) hcard_j
      (Ξ.inner_zeroEigenfunction_ne_zero j) (restrictToCluster P j f)
    rw [EuclideanSpace.norm_sq_eq] at hcol
    have hterm : ∀ (v : V) (hv : v ∈ P.cluster j),
        ‖f v - ⟪normalizedSampleVec P Ξ j, f⟫_ℂ * clusterIndicator P j v‖ ^ 2 =
          ‖(restrictToCluster P j f -
            (⟪Ξ.ψ j, restrictToCluster P j f⟫_ℂ / ⟪Ξ.ψ j, zeroEigenfunction (P.cluster j)⟫_ℂ) •
              zeroEigenfunction (P.cluster j)) ⟨v, hv⟩‖ ^ 2 := fun v hv ↦ by
      simp only [PiLp.sub_apply, PiLp.smul_apply, restrictToCluster_apply,
        clusterIndicator_apply_mem P j hv, mul_one, inner_normalizedSampleVec_eq,
        zeroEigenfunction_apply, Fintype.card_coe, smul_eq_mul, one_div, Complex.ofReal_inv]
      ring_nf
    have hsum_eq :
        (∑ v ∈ P.cluster j, ‖f v - ⟪normalizedSampleVec P Ξ j, f⟫_ℂ * clusterIndicator P j v‖ ^ 2) =
          ∑ x : P.cluster j,
            ‖(restrictToCluster P j f -
              (⟪Ξ.ψ j, restrictToCluster P j f⟫_ℂ / ⟪Ξ.ψ j, zeroEigenfunction (P.cluster j)⟫_ℂ) •
                zeroEigenfunction (P.cluster j)) x‖ ^ 2 := by
      rw [← Finset.sum_attach]
      exact Finset.sum_congr rfl fun x _ ↦ hterm x.1 x.2
    rw [hsum_eq]
    calc (∑ x : P.cluster j,
            ‖(restrictToCluster P j f -
              (⟪Ξ.ψ j, restrictToCluster P j f⟫_ℂ / ⟪Ξ.ψ j, zeroEigenfunction (P.cluster j)⟫_ℂ) •
                zeroEigenfunction (P.cluster j)) x‖ ^ 2)
        ≤ (‖Ξ.ψ j‖ ^ 2 / ((G.inducedSubgraph (P.cluster j)).firstNonzeroEigenvalue *
            ‖⟪Ξ.ψ j, zeroEigenfunction (P.cluster j)⟫_ℂ‖ ^ 2)) *
              (G.inducedSubgraph (P.cluster j)).gradNorm (restrictToCluster P j f) ^ 2 := hcol
      _ = clusterTheta P G Ξ j *
            (G.inducedSubgraph (P.cluster j)).gradNorm (restrictToCluster P j f) ^ 2 := by
          rw [clusterTheta_def, clusterPoincareRatio_def, poincareRatio_def]
          ring
  calc ∑ j : J, ∑ v ∈ P.cluster j,
          ‖f v - ⟪normalizedSampleVec P Ξ j, f⟫_ℂ * clusterIndicator P j v‖ ^ 2
      ≤ ∑ j : J, clusterTheta P G Ξ j *
          (G.inducedSubgraph (P.cluster j)).gradNorm (restrictToCluster P j f) ^ 2 :=
        Finset.sum_le_sum fun j _ ↦ hcluster j
    _ ≤ ∑ j : J, maxClusterTheta P G Ξ *
          (G.inducedSubgraph (P.cluster j)).gradNorm (restrictToCluster P j f) ^ 2 :=
        Finset.sum_le_sum fun j _ ↦
          mul_le_mul_of_nonneg_right (le_maxClusterTheta P G Ξ j) (sq_nonneg _)
    _ = maxClusterTheta P G Ξ *
          ∑ j : J, (G.inducedSubgraph (P.cluster j)).gradNorm (restrictToCluster P j f) ^ 2 := by
        rw [← Finset.mul_sum]
    _ ≤ maxClusterTheta P G Ξ * G.gradNorm f ^ 2 :=
        mul_le_mul_of_nonneg_left (sum_induced_gradNorm_sq_le_gradNorm_sq G P f)
          (maxClusterTheta_nonneg P G Ξ)

/-- **Corollary 4.1 (repaired scale-invariant Eq. (4.7))**:
Under the hypotheses of Theorem 4.1, let `0 ≤ ω` and `f ∈ G.paleyWiener ω`. For every `τ > 0`
satisfying `μ = ω * (1 + τ) * Θ_Ξ < 1`, the lower frame constant
`A = ((1 - μ) * τ) / ((1 + τ) * max_{j ∈ J} |S_j|)` is strictly positive and
`A * ‖f‖^2 ≤ ∑_{j ∈ J} ‖⟪ζ_j, f⟫_ℂ‖^2 ≤ (max_{j ∈ J} ‖ζ_j‖^2) * ‖f‖^2`. -/
theorem plancherel_polya_frame_bounds [Nonempty J] (G : WeightedGraph V)
    (P : ClusterPartition V J) (hconn : IsConnectedPartition G P) (Ξ : ClusterSampling P)
    {ω : ℝ} (hω : 0 ≤ ω) {f : EuclideanSpace ℂ V} (hf : f ∈ G.paleyWiener ω)
    {τ : ℝ} (hτ : 0 < τ) (hμ : ω * (1 + τ) * maxClusterTheta P G Ξ < 1) :
    0 < ((1 - ω * (1 + τ) * maxClusterTheta P G Ξ) * τ) / ((1 + τ) * P.maxCard) ∧
      ((1 - ω * (1 + τ) * maxClusterTheta P G Ξ) * τ) / ((1 + τ) * P.maxCard) * ‖f‖ ^ 2 ≤
        ∑ j : J, ‖⟪normalizedSampleVec P Ξ j, f⟫_ℂ‖ ^ 2 ∧
      ∑ j : J, ‖⟪normalizedSampleVec P Ξ j, f⟫_ℂ‖ ^ 2 ≤
        maxSampleVecNormSq P Ξ * ‖f‖ ^ 2 := by
  have h1τ_pos : 0 < 1 + τ := by linarith
  refine ⟨div_pos (mul_pos (by linarith) hτ) (mul_pos h1τ_pos P.maxCard_pos), ?_, ?_⟩
  · -- Lower frame bound via Theorem 3.3 applied to each cluster `S_j`.
    have hcluster_lb : ∀ j : J,
        ‖restrictToCluster P j f‖ ^ 2 ≤
          (1 + τ) * clusterTheta P G Ξ j *
            (G.inducedSubgraph (P.cluster j)).gradNorm (restrictToCluster P j f) ^ 2 +
          ((1 + τ) / τ) * ((P.cluster j).card : ℝ) * ‖⟪normalizedSampleVec P Ξ j, f⟫_ℂ‖ ^ 2 :=
      fun j ↦ by
        have hcard_j : 2 ≤ Fintype.card (P.cluster j) := by
          rw [Fintype.card_coe]
          exact P.two_le_card j
        have h34 := (G.inducedSubgraph (P.cluster j)).norm_sq_le_gradNorm_sq_add_inner_sq
          (hconn j) hcard_j (Ξ.inner_zeroEigenfunction_ne_zero j)
          (restrictToCluster P j f) hτ
        have h2 := P.two_le_card j
        have hcard_pos : (0 : ℝ) < ((P.cluster j).card : ℝ) := Nat.cast_pos.mpr (by omega)
        have hden_ne : ‖⟪Ξ.ψ j, zeroEigenfunction (P.cluster j)⟫_ℂ‖ ^ 2 ≠ 0 :=
          (sq_pos_of_pos (norm_pos_iff.mpr (Ξ.inner_zeroEigenfunction_ne_zero j))).ne'
        have hsample_id :
            ‖⟪Ξ.ψ j, restrictToCluster P j f⟫_ℂ‖ ^ 2 /
                ‖⟪Ξ.ψ j, zeroEigenfunction (P.cluster j)⟫_ℂ‖ ^ 2 =
              ((P.cluster j).card : ℝ) * ‖⟪normalizedSampleVec P Ξ j, f⟫_ℂ‖ ^ 2 := by
          rw [inner_normalizedSampleVec_eq, norm_div, div_pow, norm_mul, Complex.norm_real,
            Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _), mul_pow,
            Real.sq_sqrt hcard_pos.le]
          field_simp
        rw [hsample_id] at h34
        have hcoeff_eq : (1 + τ) * (‖Ξ.ψ j‖ ^ 2 /
            ((G.inducedSubgraph (P.cluster j)).firstNonzeroEigenvalue *
              ‖⟪Ξ.ψ j, zeroEigenfunction (P.cluster j)⟫_ℂ‖ ^ 2)) =
            (1 + τ) * clusterTheta P G Ξ j := by
          rw [clusterTheta_def, clusterPoincareRatio_def, poincareRatio_def]
          ring
        rw [hcoeff_eq] at h34
        linarith
    have hsum_lb : ‖f‖ ^ 2 ≤
        (1 + τ) * maxClusterTheta P G Ξ * G.gradNorm f ^ 2 +
          ((1 + τ) / τ) * P.maxCard * ∑ j : J, ‖⟪normalizedSampleVec P Ξ j, f⟫_ℂ‖ ^ 2 := by
      rw [← sum_norm_restrictToCluster_sq P f]
      calc ∑ j : J, ‖restrictToCluster P j f‖ ^ 2
          ≤ ∑ j : J, ((1 + τ) * clusterTheta P G Ξ j *
                (G.inducedSubgraph (P.cluster j)).gradNorm (restrictToCluster P j f) ^ 2 +
              ((1 + τ) / τ) * ((P.cluster j).card : ℝ) *
                ‖⟪normalizedSampleVec P Ξ j, f⟫_ℂ‖ ^ 2) :=
            Finset.sum_le_sum fun j _ ↦ hcluster_lb j
        _ = (∑ j : J, (1 + τ) * clusterTheta P G Ξ j *
                (G.inducedSubgraph (P.cluster j)).gradNorm (restrictToCluster P j f) ^ 2) +
              ∑ j : J, ((1 + τ) / τ) * ((P.cluster j).card : ℝ) *
                ‖⟪normalizedSampleVec P Ξ j, f⟫_ℂ‖ ^ 2 :=
            Finset.sum_add_distrib
        _ ≤ (∑ j : J, (1 + τ) * maxClusterTheta P G Ξ *
                (G.inducedSubgraph (P.cluster j)).gradNorm (restrictToCluster P j f) ^ 2) +
              ∑ j : J, ((1 + τ) / τ) * P.maxCard * ‖⟪normalizedSampleVec P Ξ j, f⟫_ℂ‖ ^ 2 := by
            refine add_le_add (Finset.sum_le_sum fun j _ ↦ ?_) (Finset.sum_le_sum fun j _ ↦ ?_)
            · exact mul_le_mul_of_nonneg_right
                (mul_le_mul_of_nonneg_left (le_maxClusterTheta P G Ξ j) h1τ_pos.le) (sq_nonneg _)
            · exact mul_le_mul_of_nonneg_right
                (mul_le_mul_of_nonneg_left (P.le_maxCard j) (by positivity)) (sq_nonneg _)
        _ = (1 + τ) * maxClusterTheta P G Ξ *
              ∑ j : J, (G.inducedSubgraph (P.cluster j)).gradNorm (restrictToCluster P j f) ^ 2 +
            ((1 + τ) / τ) * P.maxCard * ∑ j : J, ‖⟪normalizedSampleVec P Ξ j, f⟫_ℂ‖ ^ 2 := by
            rw [← Finset.mul_sum, ← Finset.mul_sum]
        _ ≤ (1 + τ) * maxClusterTheta P G Ξ * G.gradNorm f ^ 2 +
              ((1 + τ) / τ) * P.maxCard * ∑ j : J, ‖⟪normalizedSampleVec P Ξ j, f⟫_ℂ‖ ^ 2 :=
            add_le_add (mul_le_mul_of_nonneg_left
              (sum_induced_gradNorm_sq_le_gradNorm_sq G P f)
              (mul_nonneg h1τ_pos.le (maxClusterTheta_nonneg P G Ξ))) le_rfl
    have hbern : G.gradNorm f ^ 2 ≤ ω * ‖f‖ ^ 2 := by
      calc G.gradNorm f ^ 2 ≤ (Real.sqrt ω * ‖f‖) ^ 2 :=
            pow_le_pow_left₀ (G.gradNorm_nonneg f)
              (G.gradNorm_le_sqrt_mul_norm_of_mem_paleyWiener hω hf) 2
        _ = ω * ‖f‖ ^ 2 := by rw [mul_pow, Real.sq_sqrt hω]
    have hgrad_part : (1 + τ) * maxClusterTheta P G Ξ * G.gradNorm f ^ 2 ≤
        (ω * (1 + τ) * maxClusterTheta P G Ξ) * ‖f‖ ^ 2 := by
      calc (1 + τ) * maxClusterTheta P G Ξ * G.gradNorm f ^ 2
          ≤ (1 + τ) * maxClusterTheta P G Ξ * (ω * ‖f‖ ^ 2) :=
            mul_le_mul_of_nonneg_left hbern
              (mul_nonneg h1τ_pos.le (maxClusterTheta_nonneg P G Ξ))
        _ = (ω * (1 + τ) * maxClusterTheta P G Ξ) * ‖f‖ ^ 2 := by ring
    have hcoeff_pos : 0 < ((1 + τ) / τ) * P.maxCard :=
      mul_pos (div_pos h1τ_pos hτ) P.maxCard_pos
    have hstep : (1 - ω * (1 + τ) * maxClusterTheta P G Ξ) * ‖f‖ ^ 2 ≤
        (((1 + τ) / τ) * P.maxCard) * ∑ j : J, ‖⟪normalizedSampleVec P Ξ j, f⟫_ℂ‖ ^ 2 := by
      linarith
    rw [div_mul_eq_mul_div, div_le_iff₀ (mul_pos h1τ_pos P.maxCard_pos)]
    have hmul := mul_le_mul_of_nonneg_left hstep hτ.le
    calc (1 - ω * (1 + τ) * maxClusterTheta P G Ξ) * τ * ‖f‖ ^ 2
        = τ * ((1 - ω * (1 + τ) * maxClusterTheta P G Ξ) * ‖f‖ ^ 2) := by ring
      _ ≤ τ * ((((1 + τ) / τ) * P.maxCard) *
            ∑ j : J, ‖⟪normalizedSampleVec P Ξ j, f⟫_ℂ‖ ^ 2) := hmul
      _ = (∑ j : J, ‖⟪normalizedSampleVec P Ξ j, f⟫_ℂ‖ ^ 2) * ((1 + τ) * P.maxCard) := by
          field_simp
  · -- Upper frame bound via Cauchy–Schwarz on each cluster.
    calc ∑ j : J, ‖⟪normalizedSampleVec P Ξ j, f⟫_ℂ‖ ^ 2
        ≤ ∑ j : J, ‖normalizedSampleVec P Ξ j‖ ^ 2 * ‖restrictToCluster P j f‖ ^ 2 :=
          Finset.sum_le_sum fun j _ ↦ norm_inner_normalizedSampleVec_sq_le P Ξ j f
      _ ≤ ∑ j : J, maxSampleVecNormSq P Ξ * ‖restrictToCluster P j f‖ ^ 2 :=
          Finset.sum_le_sum fun j _ ↦
            mul_le_mul_of_nonneg_right (le_maxSampleVecNormSq P Ξ j) (sq_nonneg _)
      _ = maxSampleVecNormSq P Ξ * ∑ j : J, ‖restrictToCluster P j f‖ ^ 2 := by
          rw [← Finset.mul_sum]
      _ = maxSampleVecNormSq P Ξ * ‖f‖ ^ 2 := by rw [sum_norm_restrictToCluster_sq]

end GeneralizedPoincare

/-! ### Concrete $K_2$ Counterexamples for the Unnormalized Constants in Corollary 4.1 -/

section CounterexamplesCorollaryPP2

/-- Two-vertex complete weighted graph $K_2$ on `Fin 2` with unit edge weight. -/
def k2Graph : WeightedGraph (Fin 2) where
  weight u v := if u = v then 0 else 1
  weight_nonneg u v := by split_ifs <;> norm_num
  weight_symm u v := by
    by_cases h : u = v
    · simp [h]
    · have h' : v ≠ u := Ne.symm h
      simp [h, h']
  weight_diag u := by simp

/-- Trivial one-cluster partition of `Fin 2`. -/
def k2SinglePartition : ClusterPartition (Fin 2) Unit where
  cluster _ := Finset.univ
  pairwiseDisjoint i j hij := False.elim (hij (Subsingleton.elim i j))
  cover _ := ⟨(), Finset.mem_univ _⟩
  two_le_card _ := by simp

/-- Rescaled constant cluster sampling `ψ_0 = (α : ℂ) • φ_{0,0}` on `Fin 2`. -/
noncomputable def k2ScaledSampling (α : ℝ) (hα : α ≠ 0) :
    ClusterSampling k2SinglePartition where
  ψ _ := (α : ℂ) • zeroEigenfunction (k2SinglePartition.cluster ())
  inner_zeroEigenfunction_ne_zero _ := by
    have : Nonempty (k2SinglePartition.cluster ()) := k2SinglePartition.nonempty_cluster ()
    have hnorm : ‖zeroEigenfunction (k2SinglePartition.cluster ())‖ = 1 :=
      norm_zeroEigenfunction _
    rw [inner_smul_left, inner_self_eq_norm_sq_to_K, hnorm]
    simp [hα]

/-- **Counterexample to the literal upper bound constant `c = max_j ‖ψ_j‖^2` in Corollary 4.1
(Eq. (4.7))**: on the connected graph $K_2$ with a single cluster $S_0 = V$, taking
$\psi_0 = \frac{1}{2} \varphi_{0,0}$ and $f = \varphi_0 \in \mathbf{E}_0(K_2)$ gives
`c * ‖f‖^2 = 1/4 < 1/2 = ∑_j ‖⟪ζ_j, f⟫_ℂ‖^2`. -/
theorem counterexample_corollary_pp2_upper_bound :
    let P := k2SinglePartition
    let Ξ := k2ScaledSampling (1 / 2) (by norm_num)
    let f : EuclideanSpace ℂ (Fin 2) := zeroEigenfunction (Fin 2)
    f ∈ k2Graph.paleyWiener 0 ∧
      (Finset.univ.sup' Finset.univ_nonempty fun j : Unit ↦ ‖Ξ.ψ j‖ ^ 2) * ‖f‖ ^ 2 <
        ∑ j : Unit, ‖⟪normalizedSampleVec P Ξ j, f⟫_ℂ‖ ^ 2 := by
  intro P Ξ f
  refine ⟨?_, ?_⟩
  · rw [WeightedGraph.paleyWiener_def, Module.End.pointSpectralSubspace_eq_span]
    refine Submodule.subset_span ⟨0, Set.mem_Iic.mpr le_rfl,
      Module.End.mem_genEigenspace_one.mpr ?_, fun h0 ↦ ?_⟩
    · simp [f]
    · have hn : ‖f‖ = 1 := norm_zeroEigenfunction (Fin 2)
      rw [h0, norm_zero] at hn
      norm_num at hn
  · have : Nonempty (P.cluster ()) := P.nonempty_cluster ()
    have hnorm_f : ‖f‖ = 1 := norm_zeroEigenfunction (Fin 2)
    have hnorm_φ0 : ‖zeroEigenfunction (P.cluster ())‖ = 1 := norm_zeroEigenfunction _
    have hψ_norm : ‖Ξ.ψ ()‖ = 1 / 2 := by
      dsimp only [Ξ, k2ScaledSampling]
      rw [norm_smul, hnorm_φ0]
      norm_num
    have hζ_inner : ⟪normalizedSampleVec P Ξ (), f⟫_ℂ =
        ((1 / Real.sqrt 2 : ℝ) : ℂ) := by
      rw [inner_normalizedSampleVec_eq]
      have hres : restrictToCluster P () f = zeroEigenfunction (P.cluster ()) := by
        ext u
        simp only [restrictToCluster_apply, zeroEigenfunction_apply, Fintype.card_coe, f]
        rfl
      rw [hres]
      have hcard : ((P.cluster ()).card : ℝ) = 2 := by simp [P, k2SinglePartition]
      have hinner_ψ : ⟪Ξ.ψ (), zeroEigenfunction (P.cluster ())⟫_ℂ = (1 / 2 : ℂ) := by
        dsimp only [Ξ, k2ScaledSampling]
        rw [inner_smul_left, inner_self_eq_norm_sq_to_K, hnorm_φ0, Complex.conj_ofReal]
        norm_num
      rw [hcard, hinner_ψ]
      have hsqrt_ne : (Real.sqrt 2 : ℂ) ≠ 0 :=
        Complex.ofReal_ne_zero.mpr (Real.sqrt_ne_zero'.mpr (by norm_num))
      push_cast
      field_simp
    have hζ_sq : ‖⟪normalizedSampleVec P Ξ (), f⟫_ℂ‖ ^ 2 = 1 / 2 := by
      rw [hζ_inner, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg (by positivity), one_div, inv_pow, Real.sq_sqrt (by norm_num)]
      norm_num
    simp only [Finset.univ_unique, PUnit.default_eq_unit, Finset.sup'_singleton,
      Finset.sum_singleton, hψ_norm, hnorm_f, hζ_sq]
    norm_num

/-- **Counterexample to the literal lower bound constant `a = max_j |Ψ_j(φ_{0,j})|^{-2}` in
Corollary 4.1 (Eq. (4.7))**: on the connected graph $K_2$ with a single cluster $S_0 = V$,
taking $\psi_0 = 2 \varphi_{0,0}$, $\omega = 0$, $\tau = 1$ ($\mu = 0$), and
$f = \varphi_0 \in \mathbf{E}_0(K_2)$ gives
`∑_j ‖⟪ζ_j, f⟫_ℂ‖^2 = 1/2 < 2 = ((1 - μ) * τ) / ((1 + τ) * a) * ‖f‖^2`. -/
theorem counterexample_corollary_pp2_lower_bound :
    let P := k2SinglePartition
    let Ξ := k2ScaledSampling 2 (by norm_num)
    let f : EuclideanSpace ℂ (Fin 2) := zeroEigenfunction (Fin 2)
    let a : ℝ := Finset.univ.sup' Finset.univ_nonempty fun j : Unit ↦
      1 / ‖⟪Ξ.ψ j, zeroEigenfunction (P.cluster j)⟫_ℂ‖ ^ 2
    f ∈ k2Graph.paleyWiener 0 ∧
      ∑ j : Unit, ‖⟪normalizedSampleVec P Ξ j, f⟫_ℂ‖ ^ 2 <
        ((1 - 0 * (1 + 1) * maxClusterTheta P k2Graph Ξ) * 1) / ((1 + 1) * a) * ‖f‖ ^ 2 := by
  intro P Ξ f a
  refine ⟨?_, ?_⟩
  · rw [WeightedGraph.paleyWiener_def, Module.End.pointSpectralSubspace_eq_span]
    refine Submodule.subset_span ⟨0, Set.mem_Iic.mpr le_rfl,
      Module.End.mem_genEigenspace_one.mpr ?_, fun h0 ↦ ?_⟩
    · simp [f]
    · have hn : ‖f‖ = 1 := norm_zeroEigenfunction (Fin 2)
      rw [h0, norm_zero] at hn
      norm_num at hn
  · have : Nonempty (P.cluster ()) := P.nonempty_cluster ()
    have hnorm_f : ‖f‖ = 1 := norm_zeroEigenfunction (Fin 2)
    have hnorm_φ0 : ‖zeroEigenfunction (P.cluster ())‖ = 1 := norm_zeroEigenfunction _
    have hinner_ψ : ⟪Ξ.ψ (), zeroEigenfunction (P.cluster ())⟫_ℂ = (2 : ℂ) := by
      dsimp only [Ξ, k2ScaledSampling]
      rw [inner_smul_left, inner_self_eq_norm_sq_to_K, hnorm_φ0, Complex.conj_ofReal]
      norm_num
    have ha : a = 1 / 4 := by
      simp only [a, Finset.univ_unique, PUnit.default_eq_unit, Finset.sup'_singleton, hinner_ψ]
      norm_num
    have hζ_inner : ⟪normalizedSampleVec P Ξ (), f⟫_ℂ =
        ((1 / Real.sqrt 2 : ℝ) : ℂ) := by
      rw [inner_normalizedSampleVec_eq]
      have hres : restrictToCluster P () f = zeroEigenfunction (P.cluster ()) := by
        ext u
        simp only [restrictToCluster_apply, zeroEigenfunction_apply, Fintype.card_coe, f]
        rfl
      rw [hres]
      have hcard : ((P.cluster ()).card : ℝ) = 2 := by simp [P, k2SinglePartition]
      rw [hcard, hinner_ψ]
      have hsqrt_ne : (Real.sqrt 2 : ℂ) ≠ 0 :=
        Complex.ofReal_ne_zero.mpr (Real.sqrt_ne_zero'.mpr (by norm_num))
      push_cast
      field_simp
    have hζ_sq : ‖⟪normalizedSampleVec P Ξ (), f⟫_ℂ‖ ^ 2 = 1 / 2 := by
      rw [hζ_inner, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg (by positivity), one_div, inv_pow, Real.sq_sqrt (by norm_num)]
      norm_num
    simp only [Finset.univ_unique, PUnit.default_eq_unit, Finset.sum_singleton, hζ_sq, ha, hnorm_f]
    norm_num

end CounterexamplesCorollaryPP2

end Papers.arxiv_2307_14610
