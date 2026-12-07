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

public import Papers.arxiv_2307_14610.ClusterPoincare

/-!
# $\ell^1(G)$ Poincaré Inequalities, Weighted Sample Spaces, and Community Graphs

This module formalizes Section 5 of Isaac Pesenson's paper *Exact positive
cubature formulas via generalized sampling on combinatorial graphs* (`arXiv:2307.14610`):

1. **Cluster $\ell^1$ Poincaré constant and inequalities** (Theorem 5.1,
   Eq. (5.2), and Corollary 5.1): `clusterL1Const`
   ($C_\Xi = \sqrt{|J| \max_{j \in J} (|S_j| \Theta_j)}$), `cluster_poincare_l1_variation` on
   `G.variationSublevel ω`, and `cluster_poincare_l1_paleyWiener` on `G.paleyWiener ω`.
2. **Weighted sample space and sampling operator** (Eq. (5.4)):
   `weightedSampleL1Norm` (`|||\alpha||| = \sum_{j \in J} |\alpha_j| |S_j|`) and
   `sampleOperator`.
3. **$\ell^1$ Plancherel–Pólya norm equivalence and injectivity** (Lemma 5.2, Eq. (5.7)):
   `norm_sum_sub_sample_weighted_le`, `l1_plancherel_polya_bounds`, and
   `sampleOperator_injective_on_paleyWiener`.
4. **Inter-cluster edge invariance** (Remark 5.3):
   `interCluster_invariance_clusterL1Const` proving that `C_\Xi` depends only on the induced
   cluster subgraphs.
5. **Small Laplacian eigenvalues in community graphs** (Lemma 5.4):
   `exists_communityGraph_many_small_eigenvalues` constructing, for every `N : ℕ` and `ρ > 0`, a
   connected community graph with `N` clusters of size `2` whose Laplacian has at least `N`
   eigenvalues (counted with multiplicity) in `[0, ρ)`.

## Main declarations

- `Papers.arxiv_2307_14610.clusterL1Const`: the constant $C_\Xi$.
- `Papers.arxiv_2307_14610.cluster_poincare_l1_variation`: Theorem 5.1.
- `Papers.arxiv_2307_14610.cluster_poincare_l1_paleyWiener`: Corollary 5.1.
- `Papers.arxiv_2307_14610.weightedSampleL1Norm`,
  `Papers.arxiv_2307_14610.sampleOperator`: weighted $\ell^1(\mathbb{R}^{|J|})$ norm and
  sampling operator.
- `Papers.arxiv_2307_14610.norm_sum_sub_sample_weighted_le`,
  `Papers.arxiv_2307_14610.l1_plancherel_polya_bounds`,
  `Papers.arxiv_2307_14610.sampleOperator_injective_on_paleyWiener`: Lemma 5.2.
- `Papers.arxiv_2307_14610.interCluster_invariance_clusterL1Const`: Remark 5.3.
- `Papers.arxiv_2307_14610.exists_communityGraph_many_small_eigenvalues`: Lemma 5.4.

## Source correspondence

- Section 5:
  - Eq. (5.2): `clusterL1Const`.
  - Theorem 5.1 (Eq. (5.1)): `cluster_poincare_l1_variation`.
  - Corollary 5.1 (Eq. (5.3)):
    `cluster_poincare_l1_paleyWiener`.
  - Eq. (5.4): `weightedSampleL1Norm`, `sampleOperator`.
  - Lemma 5.2 (Eqs. (5.6)–(5.9)): `norm_sum_sub_sample_weighted_le`,
    `l1_plancherel_polya_bounds`.
  - Remark 5.3: `interCluster_invariance_clusterL1Const`.
  - Lemma 5.4: `exists_communityGraph_many_small_eigenvalues`.

## Formalization Notes

- In Section 5 (`main.tex` line 460, Eq. (5.6)), the middle term is printed as
  `\sum_j \langle \zeta_j, f \rangle ||S_j|` (missing the opening vertical bar around
  `\langle \zeta_j, f \rangle`), whereas lines 482 and 494 in its proof write
  `\sum_j |\langle \zeta_j, f \rangle| |S_j|`. Formalized with `‖⟪ζ_j, f⟫_ℂ‖ * |S_j|` in
  `l1_plancherel_polya_bounds`.
-/

public section

open scoped InnerProductSpace Real

namespace Papers.arxiv_2307_14610

/-! ### Cluster $\ell^1$ Constant $C_\Xi$ and $\ell^1$ Poincaré Inequalities -/

section ClusterL1Poincare

variable {V J : Type*} [Fintype V] [Fintype J]

/-- The cluster $\ell^1$ Poincaré constant:
`C_Ξ = √(|J| * max_{j ∈ J} (|S_j| * Θ_j))`. -/
@[expose]
noncomputable def clusterL1Const [Nonempty J] (P : ClusterPartition V J)
    (G : WeightedGraph V) (Ξ : ClusterSampling P) : ℝ :=
  Real.sqrt ((Fintype.card J : ℝ) *
    Finset.univ.sup' Finset.univ_nonempty fun j : J ↦
      ((P.cluster j).card : ℝ) * clusterTheta P G Ξ j)

theorem clusterL1Const_def [Nonempty J] (P : ClusterPartition V J)
    (G : WeightedGraph V) (Ξ : ClusterSampling P) :
    clusterL1Const P G Ξ =
      Real.sqrt ((Fintype.card J : ℝ) *
        Finset.univ.sup' Finset.univ_nonempty fun j : J ↦
          ((P.cluster j).card : ℝ) * clusterTheta P G Ξ j) :=
  rfl

theorem clusterL1Const_nonneg [Nonempty J] (P : ClusterPartition V J)
    (G : WeightedGraph V) (Ξ : ClusterSampling P) :
    0 ≤ clusterL1Const P G Ξ := by
  rw [clusterL1Const_def P G Ξ]
  exact Real.sqrt_nonneg _

theorem le_clusterL1Const_sq [Nonempty J] (P : ClusterPartition V J)
    (G : WeightedGraph V) (Ξ : ClusterSampling P) (j : J) :
    (Fintype.card J : ℝ) * (((P.cluster j).card : ℝ) * clusterTheta P G Ξ j) ≤
      clusterL1Const P G Ξ ^ 2 := by
  have hnonneg : 0 ≤ (Fintype.card J : ℝ) *
      Finset.univ.sup' Finset.univ_nonempty fun i : J ↦
        ((P.cluster i).card : ℝ) * clusterTheta P G Ξ i := by
    refine mul_nonneg (Nat.cast_nonneg _) ?_
    obtain ⟨j₀⟩ := ‹Nonempty J›
    exact (mul_nonneg (Nat.cast_nonneg _) (clusterTheta_nonneg P G Ξ j₀)).trans
      (Finset.le_sup' (fun i : J ↦ ((P.cluster i).card : ℝ) * clusterTheta P G Ξ i)
        (Finset.mem_univ j₀))
  rw [clusterL1Const_def, Real.sq_sqrt hnonneg]
  exact mul_le_mul_of_nonneg_left
    (Finset.le_sup' (fun i : J ↦ ((P.cluster i).card : ℝ) * clusterTheta P G Ξ i)
      (Finset.mem_univ j))
    (Nat.cast_nonneg _)

/-- **Theorem 5.1 (Eq. (5.1))**:
For any `0 ≤ ω` and any `f ∈ G.variationSublevel ω`,
`∑_{j ∈ J} ∑_{v ∈ S_j} ‖f v - ⟪ζ_j, f⟫_ℂ * χ_j v‖ ≤ √ω * C_Ξ * ‖f‖_{\ell^1(G)}`. -/
theorem cluster_poincare_l1_variation [Nonempty J] (G : WeightedGraph V)
    (P : ClusterPartition V J) (hconn : IsConnectedPartition G P) (Ξ : ClusterSampling P)
    {ω : ℝ} {f : EuclideanSpace ℂ V} (hf : f ∈ G.variationSublevel ω) :
    ∑ j : J, ∑ v ∈ P.cluster j,
        ‖f v - ⟪normalizedSampleVec P Ξ j, f⟫_ℂ * clusterIndicator P j v‖ ≤
      Real.sqrt ω * clusterL1Const P G Ξ * l1Norm f := by
  -- Step 1: Per-cluster Cauchy–Schwarz and Corollary 3.1 bound.
  have hcluster_l1 : ∀ j : J,
      (∑ v ∈ P.cluster j, ‖f v - ⟪normalizedSampleVec P Ξ j, f⟫_ℂ * clusterIndicator P j v‖) ≤
        Real.sqrt (((P.cluster j).card : ℝ) * clusterTheta P G Ξ j) *
          (G.inducedSubgraph (P.cluster j)).gradNorm (restrictToCluster P j f) := fun j ↦ by
    have hcs := Real.sum_mul_le_sqrt_mul_sqrt (P.cluster j) (fun _ : V ↦ (1 : ℝ))
      (fun v ↦ ‖f v - ⟪normalizedSampleVec P Ξ j, f⟫_ℂ * clusterIndicator P j v‖)
    have h1 : (∑ _v ∈ P.cluster j, (1 : ℝ) ^ 2) = ((P.cluster j).card : ℝ) := by simp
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
    have hsum_sq :
        (∑ v ∈ P.cluster j, ‖f v - ⟪normalizedSampleVec P Ξ j, f⟫_ℂ * clusterIndicator P j v‖ ^ 2) ≤
          clusterTheta P G Ξ j *
            (G.inducedSubgraph (P.cluster j)).gradNorm (restrictToCluster P j f) ^ 2 := by
      have heq :
          (∑ v ∈ P.cluster j,
            ‖f v - ⟪normalizedSampleVec P Ξ j, f⟫_ℂ * clusterIndicator P j v‖ ^ 2) =
            ∑ x : P.cluster j,
              ‖(restrictToCluster P j f -
                (⟪Ξ.ψ j, restrictToCluster P j f⟫_ℂ / ⟪Ξ.ψ j, zeroEigenfunction (P.cluster j)⟫_ℂ) •
                  zeroEigenfunction (P.cluster j)) x‖ ^ 2 := by
        rw [← Finset.sum_attach]
        exact Finset.sum_congr rfl fun x _ ↦ hterm x.1 x.2
      rw [heq]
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
    have hsqrt_le :
        Real.sqrt (∑ v ∈ P.cluster j,
            ‖f v - ⟪normalizedSampleVec P Ξ j, f⟫_ℂ * clusterIndicator P j v‖ ^ 2) ≤
          Real.sqrt (clusterTheta P G Ξ j) *
            (G.inducedSubgraph (P.cluster j)).gradNorm (restrictToCluster P j f) := by
      calc Real.sqrt (∑ v ∈ P.cluster j,
              ‖f v - ⟪normalizedSampleVec P Ξ j, f⟫_ℂ * clusterIndicator P j v‖ ^ 2)
          ≤ Real.sqrt (clusterTheta P G Ξ j *
              (G.inducedSubgraph (P.cluster j)).gradNorm (restrictToCluster P j f) ^ 2) :=
            Real.sqrt_le_sqrt hsum_sq
        _ = Real.sqrt (clusterTheta P G Ξ j) *
              (G.inducedSubgraph (P.cluster j)).gradNorm (restrictToCluster P j f) := by
            rw [Real.sqrt_mul (clusterTheta_nonneg P G Ξ j),
              Real.sqrt_sq ((G.inducedSubgraph (P.cluster j)).gradNorm_nonneg _)]
    calc (∑ v ∈ P.cluster j,
            ‖f v - ⟪normalizedSampleVec P Ξ j, f⟫_ℂ * clusterIndicator P j v‖)
        = ∑ v ∈ P.cluster j,
            1 * ‖f v - ⟪normalizedSampleVec P Ξ j, f⟫_ℂ * clusterIndicator P j v‖ := by simp
      _ ≤ Real.sqrt (∑ _v ∈ P.cluster j, (1 : ℝ) ^ 2) *
            Real.sqrt (∑ v ∈ P.cluster j,
              ‖f v - ⟪normalizedSampleVec P Ξ j, f⟫_ℂ * clusterIndicator P j v‖ ^ 2) := hcs
      _ ≤ Real.sqrt ((P.cluster j).card : ℝ) *
            (Real.sqrt (clusterTheta P G Ξ j) *
              (G.inducedSubgraph (P.cluster j)).gradNorm (restrictToCluster P j f)) := by
            rw [h1]
            exact mul_le_mul_of_nonneg_left hsqrt_le (Real.sqrt_nonneg _)
      _ = Real.sqrt (((P.cluster j).card : ℝ) * clusterTheta P G Ξ j) *
            (G.inducedSubgraph (P.cluster j)).gradNorm (restrictToCluster P j f) := by
            rw [← mul_assoc, ← Real.sqrt_mul (Nat.cast_nonneg _)]
  -- Step 2: Sum over clusters `j : J` and apply Cauchy–Schwarz over `J` + Eq..
  let M : ℝ := Finset.univ.sup' Finset.univ_nonempty fun j : J ↦
    ((P.cluster j).card : ℝ) * clusterTheta P G Ξ j
  have hM_nonneg : 0 ≤ M := by
    obtain ⟨j₀⟩ := ‹Nonempty J›
    exact (mul_nonneg (Nat.cast_nonneg _) (clusterTheta_nonneg P G Ξ j₀)).trans
      (Finset.le_sup' (fun i : J ↦ ((P.cluster i).card : ℝ) * clusterTheta P G Ξ i)
        (Finset.mem_univ j₀))
  have hcs_J := Real.sum_mul_le_sqrt_mul_sqrt (Finset.univ : Finset J) (fun _ : J ↦ (1 : ℝ))
    (fun j : J ↦ (G.inducedSubgraph (P.cluster j)).gradNorm (restrictToCluster P j f))
  have hJ1 : (∑ _j : J, (1 : ℝ) ^ 2) = (Fintype.card J : ℝ) := by simp
  have hsum_J :
      (∑ j : J, (G.inducedSubgraph (P.cluster j)).gradNorm (restrictToCluster P j f)) ≤
        Real.sqrt (Fintype.card J : ℝ) * G.gradNorm f := by
    calc (∑ j : J, (G.inducedSubgraph (P.cluster j)).gradNorm (restrictToCluster P j f))
        = ∑ j : J,
            1 * (G.inducedSubgraph (P.cluster j)).gradNorm (restrictToCluster P j f) := by simp
      _ ≤ Real.sqrt (∑ _j : J, (1 : ℝ) ^ 2) *
            Real.sqrt (∑ j : J,
              (G.inducedSubgraph (P.cluster j)).gradNorm (restrictToCluster P j f) ^ 2) := hcs_J
      _ ≤ Real.sqrt (Fintype.card J : ℝ) * Real.sqrt (G.gradNorm f ^ 2) := by
            rw [hJ1]
            exact mul_le_mul_of_nonneg_left
              (Real.sqrt_le_sqrt (sum_induced_gradNorm_sq_le_gradNorm_sq G P f))
              (Real.sqrt_nonneg _)
      _ = Real.sqrt (Fintype.card J : ℝ) * G.gradNorm f := by
            rw [Real.sqrt_sq (G.gradNorm_nonneg f)]
  have htotal_grad :
      (∑ j : J, ∑ v ∈ P.cluster j,
          ‖f v - ⟪normalizedSampleVec P Ξ j, f⟫_ℂ * clusterIndicator P j v‖) ≤
        clusterL1Const P G Ξ * G.gradNorm f := by
    calc (∑ j : J, ∑ v ∈ P.cluster j,
            ‖f v - ⟪normalizedSampleVec P Ξ j, f⟫_ℂ * clusterIndicator P j v‖)
        ≤ ∑ j : J, Real.sqrt (((P.cluster j).card : ℝ) * clusterTheta P G Ξ j) *
            (G.inducedSubgraph (P.cluster j)).gradNorm (restrictToCluster P j f) :=
          Finset.sum_le_sum fun j _ ↦ hcluster_l1 j
      _ ≤ ∑ j : J, Real.sqrt M *
            (G.inducedSubgraph (P.cluster j)).gradNorm (restrictToCluster P j f) :=
          Finset.sum_le_sum fun j _ ↦
            mul_le_mul_of_nonneg_right
              (Real.sqrt_le_sqrt
                (Finset.le_sup' (fun i : J ↦ ((P.cluster i).card : ℝ) * clusterTheta P G Ξ i)
                  (Finset.mem_univ j)))
              ((G.inducedSubgraph (P.cluster j)).gradNorm_nonneg _)
      _ = Real.sqrt M *
            ∑ j : J, (G.inducedSubgraph (P.cluster j)).gradNorm (restrictToCluster P j f) := by
          rw [← Finset.mul_sum]
      _ ≤ Real.sqrt M * (Real.sqrt (Fintype.card J : ℝ) * G.gradNorm f) :=
          mul_le_mul_of_nonneg_left hsum_J (Real.sqrt_nonneg _)
      _ = clusterL1Const P G Ξ * G.gradNorm f := by
          rw [clusterL1Const_def, ← mul_assoc, ← Real.sqrt_mul hM_nonneg, mul_comm M]
  -- Step 3: Apply `f ∈ G.variationSublevel ω` and `‖f‖_{\ell^2} ≤ ‖f‖_{\ell^1}`.
  have hvar : G.gradNorm f ≤ Real.sqrt ω * ‖f‖ :=
    (G.mem_variationSublevel_iff ω f).mp hf
  have hl2l1 : ‖f‖ ≤ l1Norm f := by
    simpa using norm_l2_le_l1Norm (f : V → ℂ)
  calc (∑ j : J, ∑ v ∈ P.cluster j,
          ‖f v - ⟪normalizedSampleVec P Ξ j, f⟫_ℂ * clusterIndicator P j v‖)
      ≤ clusterL1Const P G Ξ * G.gradNorm f := htotal_grad
    _ ≤ clusterL1Const P G Ξ * (Real.sqrt ω * l1Norm f) :=
        mul_le_mul_of_nonneg_left
          (hvar.trans (mul_le_mul_of_nonneg_left hl2l1 (Real.sqrt_nonneg _)))
          (clusterL1Const_nonneg P G Ξ)
    _ = Real.sqrt ω * clusterL1Const P G Ξ * l1Norm f := by ring

/-- **Corollary 5.1 (Eq. (5.3))**:
For any `0 ≤ ω` and any `f ∈ G.paleyWiener ω`, setting `γ = √ω * C_Ξ`,
`∑_{j ∈ J} ∑_{v ∈ S_j} ‖f v - ⟪ζ_j, f⟫_ℂ * χ_j v‖ ≤ γ * ‖f‖_{\ell^1(G)}`. -/
theorem cluster_poincare_l1_paleyWiener [Nonempty J] (G : WeightedGraph V)
    (P : ClusterPartition V J) (hconn : IsConnectedPartition G P) (Ξ : ClusterSampling P)
    {ω : ℝ} (hω : 0 ≤ ω) {f : EuclideanSpace ℂ V} (hf : f ∈ G.paleyWiener ω) :
    ∑ j : J, ∑ v ∈ P.cluster j,
        ‖f v - ⟪normalizedSampleVec P Ξ j, f⟫_ℂ * clusterIndicator P j v‖ ≤
      (Real.sqrt ω * clusterL1Const P G Ξ) * l1Norm f :=
  cluster_poincare_l1_variation G P hconn Ξ
    (G.paleyWiener_subset_variationSublevel hω hf)

/-! ### Weighted $\ell^1(\mathbb{R}^{|J|})$ Sample Norm and Lemma 5.2 -/

/-- The weighted $\ell^1(\mathbb{R}^{|J|})$ norm:
`|||\alpha||| = \sum_{j \in J} |\alpha_j| \cdot |S_j|`. -/
@[expose]
noncomputable def weightedSampleL1Norm (P : ClusterPartition V J) (α : J → ℝ) : ℝ :=
  ∑ j : J, |α j| * ((P.cluster j).card : ℝ)

theorem weightedSampleL1Norm_def (P : ClusterPartition V J) (α : J → ℝ) :
    weightedSampleL1Norm P α = ∑ j : J, |α j| * ((P.cluster j).card : ℝ) :=
  rfl

theorem weightedSampleL1Norm_nonneg (P : ClusterPartition V J) (α : J → ℝ) :
    0 ≤ weightedSampleL1Norm P α := by
  rw [weightedSampleL1Norm_def P α]
  exact Finset.sum_nonneg fun _ _ ↦ mul_nonneg (abs_nonneg _) (Nat.cast_nonneg _)

@[simp]
theorem weightedSampleL1Norm_zero (P : ClusterPartition V J) :
    weightedSampleL1Norm P 0 = 0 := by
  simp [weightedSampleL1Norm_def P]

theorem weightedSampleL1Norm_eq_zero_iff (P : ClusterPartition V J) (α : J → ℝ) :
    weightedSampleL1Norm P α = 0 ↔ α = 0 := by
  refine ⟨fun h ↦ funext fun j ↦ ?_, fun h ↦ by simp [h]⟩
  have hterm : |α j| * ((P.cluster j).card : ℝ) = 0 :=
    (Finset.sum_eq_zero_iff_of_nonneg
      (fun i _ ↦ mul_nonneg (abs_nonneg _) (Nat.cast_nonneg _))).mp h j (Finset.mem_univ j)
  have h2 := P.two_le_card j
  have hcard_ne : ((P.cluster j).card : ℝ) ≠ 0 := (Nat.cast_pos.mpr (by omega)).ne'
  exact abs_eq_zero.mp ((mul_eq_zero.mp hterm).resolve_right hcard_ne)

theorem weightedSampleL1Norm_neg (P : ClusterPartition V J) (α : J → ℝ) :
    weightedSampleL1Norm P (-α) = weightedSampleL1Norm P α := by
  simp [weightedSampleL1Norm_def P]

theorem weightedSampleL1Norm_add_le (P : ClusterPartition V J) (α β : J → ℝ) :
    weightedSampleL1Norm P (α + β) ≤ weightedSampleL1Norm P α + weightedSampleL1Norm P β := by
  simp only [weightedSampleL1Norm, Pi.add_apply, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun j _ ↦ ?_
  calc |α j + β j| * ((P.cluster j).card : ℝ)
      ≤ (|α j| + |β j|) * ((P.cluster j).card : ℝ) :=
        mul_le_mul_of_nonneg_right (abs_add_le _ _) (Nat.cast_nonneg _)
    _ = |α j| * ((P.cluster j).card : ℝ) + |β j| * ((P.cluster j).card : ℝ) := by ring

theorem weightedSampleL1Norm_smul (P : ClusterPartition V J) (c : ℝ) (α : J → ℝ) :
    weightedSampleL1Norm P (c • α) = |c| * weightedSampleL1Norm P α := by
  simp only [weightedSampleL1Norm_def P, Pi.smul_apply, smul_eq_mul, abs_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun j _ ↦ by ring

theorem abs_mul_card_le_weightedSampleL1Norm (P : ClusterPartition V J) (α : J → ℝ) (j : J) :
    |α j| * ((P.cluster j).card : ℝ) ≤ weightedSampleL1Norm P α :=
  Finset.single_le_sum (f := fun i : J ↦ |α i| * ((P.cluster i).card : ℝ))
    (fun _ _ ↦ mul_nonneg (abs_nonneg _) (Nat.cast_nonneg _)) (Finset.mem_univ j)

/-- The sampling operator `Q(f) = {⟪ζ_j, f⟫_ℂ}_{j ∈ J}`. -/
@[expose]
noncomputable def sampleOperator (P : ClusterPartition V J) (Ξ : ClusterSampling P)
    (f : EuclideanSpace ℂ V) : J → ℂ :=
  fun j ↦ ⟪normalizedSampleVec P Ξ j, f⟫_ℂ

/-- **Equation (5.7)**: for `0 ≤ ω`, `γ = √ω * C_Ξ`, and `f ∈ G.paleyWiener ω`,
`‖∑_{v ∈ V} f(v) - ∑_{j ∈ J} ⟪ζ_j, f⟫_ℂ * |S_j|‖ ≤ γ * ‖f‖_{\ell^1(G)}`. -/
theorem norm_sum_sub_sample_weighted_le [Nonempty J] (G : WeightedGraph V)
    (P : ClusterPartition V J) (hconn : IsConnectedPartition G P) (Ξ : ClusterSampling P)
    {ω : ℝ} (hω : 0 ≤ ω) {f : EuclideanSpace ℂ V} (hf : f ∈ G.paleyWiener ω) :
    ‖∑ v : V, f v - ∑ j : J, ⟪normalizedSampleVec P Ξ j, f⟫_ℂ * ((P.cluster j).card : ℂ)‖ ≤
      (Real.sqrt ω * clusterL1Const P G Ξ) * l1Norm f := by
  have hdecomp :
      (∑ v : V, f v - ∑ j : J, ⟪normalizedSampleVec P Ξ j, f⟫_ℂ * ((P.cluster j).card : ℂ)) =
        ∑ j : J, ∑ v ∈ P.cluster j,
          (f v - ⟪normalizedSampleVec P Ξ j, f⟫_ℂ * clusterIndicator P j v) := by
    rw [← P.sum_clusters_eq_sum (fun v ↦ f v), ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Finset.sum_sub_distrib]
    congr 1
    have hconst : (∑ v ∈ P.cluster j, ⟪normalizedSampleVec P Ξ j, f⟫_ℂ * clusterIndicator P j v) =
        ∑ _v ∈ P.cluster j, ⟪normalizedSampleVec P Ξ j, f⟫_ℂ :=
      Finset.sum_congr rfl fun v hv ↦ by simp [clusterIndicator_apply_mem P j hv]
    rw [hconst, Finset.sum_const, nsmul_eq_mul, mul_comm]
  rw [hdecomp]
  calc ‖∑ j : J, ∑ v ∈ P.cluster j,
          (f v - ⟪normalizedSampleVec P Ξ j, f⟫_ℂ * clusterIndicator P j v)‖
      ≤ ∑ j : J, ‖∑ v ∈ P.cluster j,
            (f v - ⟪normalizedSampleVec P Ξ j, f⟫_ℂ * clusterIndicator P j v)‖ :=
          norm_sum_le _ _
    _ ≤ ∑ j : J, ∑ v ∈ P.cluster j,
          ‖f v - ⟪normalizedSampleVec P Ξ j, f⟫_ℂ * clusterIndicator P j v‖ :=
          Finset.sum_le_sum fun j _ ↦ norm_sum_le _ _
    _ ≤ (Real.sqrt ω * clusterL1Const P G Ξ) * l1Norm f :=
          cluster_poincare_l1_paleyWiener G P hconn Ξ hω hf

/-- **Lemma 5.2 (Eq. (5.6), proved via Eqs. (5.8) and (5.9))**:
For `0 ≤ ω`, `γ = √ω * C_Ξ`, and `f ∈ G.paleyWiener ω`,
`(1 - γ) * ‖f‖_{\ell^1(G)} ≤ ∑_{j ∈ J} ‖⟪ζ_j, f⟫_ℂ‖ * |S_j| ≤ (1 + γ) * ‖f‖_{\ell^1(G)}`. -/
theorem l1_plancherel_polya_bounds [Nonempty J] (G : WeightedGraph V)
    (P : ClusterPartition V J) (hconn : IsConnectedPartition G P) (Ξ : ClusterSampling P)
    {ω : ℝ} (hω : 0 ≤ ω) {f : EuclideanSpace ℂ V} (hf : f ∈ G.paleyWiener ω) :
    (1 - Real.sqrt ω * clusterL1Const P G Ξ) * l1Norm f ≤
        ∑ j : J, ‖⟪normalizedSampleVec P Ξ j, f⟫_ℂ‖ * ((P.cluster j).card : ℝ) ∧
      ∑ j : J, ‖⟪normalizedSampleVec P Ξ j, f⟫_ℂ‖ * ((P.cluster j).card : ℝ) ≤
        (1 + Real.sqrt ω * clusterL1Const P G Ξ) * l1Norm f := by
  have herr := cluster_poincare_l1_paleyWiener G P hconn Ξ hω hf
  have hpd1 : l1Norm f ≤
      (∑ j : J, ∑ v ∈ P.cluster j,
          ‖f v - ⟪normalizedSampleVec P Ξ j, f⟫_ℂ * clusterIndicator P j v‖) +
        ∑ j : J, ‖⟪normalizedSampleVec P Ξ j, f⟫_ℂ‖ * ((P.cluster j).card : ℝ) := by
    rw [l1Norm_def, ← P.sum_clusters_eq_sum (fun v ↦ ‖f v‖), ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun j _ ↦ ?_
    have hconst : (‖⟪normalizedSampleVec P Ξ j, f⟫_ℂ‖ * ((P.cluster j).card : ℝ)) =
        ∑ _v ∈ P.cluster j, ‖⟪normalizedSampleVec P Ξ j, f⟫_ℂ‖ := by
      rw [Finset.sum_const, nsmul_eq_mul, mul_comm]
    rw [hconst, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun v hv ↦ ?_
    simpa [clusterIndicator_apply_mem P j hv, sub_add_cancel] using
      norm_add_le (f v - ⟪normalizedSampleVec P Ξ j, f⟫_ℂ * clusterIndicator P j v)
        (⟪normalizedSampleVec P Ξ j, f⟫_ℂ * clusterIndicator P j v)
  have hpd2 : (∑ j : J, ‖⟪normalizedSampleVec P Ξ j, f⟫_ℂ‖ * ((P.cluster j).card : ℝ)) ≤
      (∑ j : J, ∑ v ∈ P.cluster j,
          ‖f v - ⟪normalizedSampleVec P Ξ j, f⟫_ℂ * clusterIndicator P j v‖) +
        l1Norm f := by
    rw [l1Norm_def, ← P.sum_clusters_eq_sum (fun v ↦ ‖f v‖), ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun j _ ↦ ?_
    have hconst : (‖⟪normalizedSampleVec P Ξ j, f⟫_ℂ‖ * ((P.cluster j).card : ℝ)) =
        ∑ _v ∈ P.cluster j, ‖⟪normalizedSampleVec P Ξ j, f⟫_ℂ‖ := by
      rw [Finset.sum_const, nsmul_eq_mul, mul_comm]
    rw [hconst, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun v hv ↦ ?_
    have htri : ‖⟪normalizedSampleVec P Ξ j, f⟫_ℂ‖ ≤
        ‖f v - ⟪normalizedSampleVec P Ξ j, f⟫_ℂ‖ + ‖f v‖ := by
      rw [norm_sub_rev]
      simpa [sub_add_cancel] using
        norm_add_le (⟪normalizedSampleVec P Ξ j, f⟫_ℂ - f v) (f v)
    simpa [clusterIndicator_apply_mem P j hv] using htri
  exact ⟨by linarith, by linarith⟩

/-- When `√ω * C_Ξ < 1`, the sampling operator `sampleOperator P Ξ` is injective on
`G.paleyWiener ω`. -/
theorem sampleOperator_injective_on_paleyWiener [Nonempty J] (G : WeightedGraph V)
    (P : ClusterPartition V J) (hconn : IsConnectedPartition G P) (Ξ : ClusterSampling P)
    {ω : ℝ} (hω : 0 ≤ ω) (hγ : Real.sqrt ω * clusterL1Const P G Ξ < 1)
    {f₁ f₂ : EuclideanSpace ℂ V} (hf₁ : f₁ ∈ G.paleyWiener ω) (hf₂ : f₂ ∈ G.paleyWiener ω)
    (heq : sampleOperator P Ξ f₁ = sampleOperator P Ξ f₂) :
    f₁ = f₂ := by
  have hdiff : f₁ - f₂ ∈ G.paleyWiener ω := Submodule.sub_mem _ hf₁ hf₂
  have hlb := (l1_plancherel_polya_bounds G P hconn Ξ hω hdiff).1
  have hsample0 : ∀ j : J, ⟪normalizedSampleVec P Ξ j, f₁ - f₂⟫_ℂ = 0 := fun j ↦ by
    rw [inner_sub_right, sub_eq_zero]
    exact congrFun heq j
  simp only [hsample0, norm_zero, zero_mul, Finset.sum_const_zero] at hlb
  have h1γ : 0 < 1 - Real.sqrt ω * clusterL1Const P G Ξ := by linarith
  have hl1_le : l1Norm (f₁ - f₂ : V → ℂ) ≤ 0 := nonpos_of_mul_nonpos_right hlb h1γ
  have hl1_eq : l1Norm (f₁ - f₂ : V → ℂ) = 0 := le_antisymm hl1_le (l1Norm_nonneg _)
  rw [l1Norm_def] at hl1_eq
  ext v
  have hv : ‖(f₁ - f₂) v‖ = 0 :=
    (Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ norm_nonneg _).mp hl1_eq v (Finset.mem_univ v)
  exact sub_eq_zero.mp (norm_eq_zero.mp hv)

/-! ### Inter-Cluster Edge Invariance (Remark 5.3) -/

/-- **Remark 5.3**: if two weighted graphs `G₁, G₂` on `V` have identical edge
weights inside every cluster `P.cluster j`, then they induce identical cluster subgraphs,
identical cluster constants `Θ_j`, and identical constants `C_Ξ`. -/
theorem interCluster_invariance_clusterL1Const [Nonempty J] (P : ClusterPartition V J)
    (Ξ : ClusterSampling P) (G₁ G₂ : WeightedGraph V)
    (hintra : ∀ j : J, ∀ u ∈ P.cluster j, ∀ v ∈ P.cluster j, G₁.weight u v = G₂.weight u v) :
    (∀ j : J, G₁.inducedSubgraph (P.cluster j) = G₂.inducedSubgraph (P.cluster j)) ∧
      (∀ j : J, clusterTheta P G₁ Ξ j = clusterTheta P G₂ Ξ j) ∧
      clusterL1Const P G₁ Ξ = clusterL1Const P G₂ Ξ := by
  have hind : ∀ j : J, G₁.inducedSubgraph (P.cluster j) = G₂.inducedSubgraph (P.cluster j) :=
    fun j ↦ by
      ext u v
      exact hintra j u.1 u.2 v.1 v.2
  have htheta : ∀ j : J, clusterTheta P G₁ Ξ j = clusterTheta P G₂ Ξ j := fun j ↦ by
    simp only [clusterTheta_def, hind j]
  refine ⟨hind, htheta, ?_⟩
  simp only [clusterL1Const_def, htheta]

end ClusterL1Poincare

/-! ### Community Graphs with Many Small Laplacian Eigenvalues (Lemma 5.4) -/

section CommunityGraphs

/-- A connected community graph on `N` communities of size `2` (`Fin N × Fin 2`), with unit
intra-community edge weights and weak inter-community path weights `δ > 0`. -/
@[expose]
def communityGraph (N : ℕ) (δ : ℝ) (hδ : 0 ≤ δ) : WeightedGraph (Fin N × Fin 2) where
  weight u v :=
    if u = v then 0
    else if u.1 = v.1 then 1
    else if u.2 = 0 ∧ v.2 = 0 ∧ (u.1.1 + 1 = v.1.1 ∨ v.1.1 + 1 = u.1.1) then δ
    else 0
  weight_nonneg u v := by
    split_ifs <;> linarith
  weight_symm u v := by
    by_cases huv : u = v
    · simp [huv]
    · have hvu : v ≠ u := Ne.symm huv
      simp only [huv, ↓reduceIte, hvu]
      by_cases hc : u.1 = v.1
      · simp only [hc, ↓reduceIte]
      · have hc' : v.1 ≠ u.1 := Ne.symm hc
        simp only [hc, ↓reduceIte, hc']
        by_cases hadj : u.2 = 0 ∧ v.2 = 0 ∧ (u.1.1 + 1 = v.1.1 ∨ v.1.1 + 1 = u.1.1)
        · have hadj' : v.2 = 0 ∧ u.2 = 0 ∧ (v.1.1 + 1 = u.1.1 ∨ u.1.1 + 1 = v.1.1) :=
            ⟨hadj.2.1, hadj.1, hadj.2.2.symm⟩
          simp only [hadj, hadj']
        · have hadj' : ¬ (v.2 = 0 ∧ u.2 = 0 ∧ (v.1.1 + 1 = u.1.1 ∨ u.1.1 + 1 = v.1.1)) :=
            fun h ↦ hadj ⟨h.2.1, h.1, h.2.2.symm⟩
          simp only [hadj, hadj']
  weight_diag u := by simp

@[simp]
theorem communityGraph_weight (N : ℕ) (δ : ℝ) (hδ : 0 ≤ δ) (u v : Fin N × Fin 2) :
    (communityGraph N δ hδ).weight u v =
      if u = v then 0
      else if u.1 = v.1 then 1
      else if u.2 = 0 ∧ v.2 = 0 ∧ (u.1.1 + 1 = v.1.1 ∨ v.1.1 + 1 = u.1.1) then δ
      else 0 :=
  rfl

/-- Partition of `Fin N × Fin 2` into the `N` communities `{i} × Fin 2`. -/
@[expose]
def communityPartition (N : ℕ) : ClusterPartition (Fin N × Fin 2) (Fin N) where
  cluster i := Finset.univ.filter fun u : Fin N × Fin 2 ↦ u.1 = i
  pairwiseDisjoint i j hij := by
    dsimp only
    rw [Finset.disjoint_left]
    intro u hui huj
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hui huj
    exact hij (hui.symm.trans huj)
  cover u := ⟨u.1, by simp⟩
  two_le_card i := by
    have hcard :
        (Finset.univ.filter fun u : Fin N × Fin 2 ↦ u.1 = i).card = 2 := by
      have hsub : (Finset.univ.filter fun u : Fin N × Fin 2 ↦ u.1 = i) =
          {(i, 0), (i, 1)} := by
        ext ⟨a, b⟩
        fin_cases b <;> simp [Prod.ext_iff, eq_comm]
      have hpair_ne : ((i, (0 : Fin 2)) : Fin N × Fin 2) ≠ (i, 1) := fun h ↦ by simp at h
      rw [hsub, Finset.card_pair hpair_ne]
    omega

@[simp]
theorem mem_communityPartition_cluster_iff (N : ℕ) (i : Fin N) (u : Fin N × Fin 2) :
    u ∈ (communityPartition N).cluster i ↔ u.1 = i := by
  simp [communityPartition]

theorem communityPartition_cluster_eq (N : ℕ) (i : Fin N) :
    (communityPartition N).cluster i = {(i, 0), (i, 1)} := by
  ext ⟨a, b⟩
  fin_cases b <;> simp [Prod.ext_iff, eq_comm]

/-- Each community `{i} × Fin 2` induces a connected subgraph in `communityGraph N δ hδ`. -/
theorem isConnectedPartition_communityGraph (N : ℕ) (δ : ℝ) (hδ : 0 ≤ δ) :
    IsConnectedPartition (communityGraph N δ hδ) (communityPartition N) := by
  intro i
  have : Nonempty ((communityPartition N).cluster i) :=
    ⟨⟨(i, 0), by simp⟩⟩
  refine ⟨fun u v ↦ ?_⟩
  by_cases huv : u = v
  · subst huv; exact SimpleGraph.Reachable.refl _
  · have hc : u.1.1 = v.1.1 := by
      have hu := (mem_communityPartition_cluster_iff N i u.1).mp u.2
      have hv := (mem_communityPartition_cluster_iff N i v.1).mp v.2
      exact hu.trans hv.symm
    have hne : u.1 ≠ v.1 := Subtype.coe_ne_coe.mpr huv
    refine SimpleGraph.Adj.reachable ?_
    rw [WeightedGraph.toSimpleGraph_adj, WeightedGraph.inducedSubgraph_weight,
      communityGraph_weight]
    simp [hne, hc]

/-- For `1 ≤ N` and `0 < δ`, `communityGraph N δ hδ.le` is globally connected. -/
theorem connected_communityGraph {N : ℕ} (hN : 1 ≤ N) {δ : ℝ} (hδ : 0 < δ) :
    (communityGraph N δ hδ.le).Connected := by
  have : Nonempty (Fin N × Fin 2) := ⟨(⟨0, by omega⟩, 0)⟩
  refine ⟨fun u v ↦ ?_⟩
  have hto0 : ∀ x : Fin N × Fin 2,
      (communityGraph N δ hδ.le).toSimpleGraph.Reachable x (x.1, 0) := fun ⟨a, b⟩ ↦ by
    fin_cases b
    · exact SimpleGraph.Reachable.refl _
    · refine SimpleGraph.Adj.reachable ?_
      rw [WeightedGraph.toSimpleGraph_adj, communityGraph_weight]
      simp
  have hchain : ∀ k : ℕ, (hk : k < N) →
      (communityGraph N δ hδ.le).toSimpleGraph.Reachable (⟨0, by omega⟩, 0) (⟨k, hk⟩, 0) := by
    intro k
    induction k with
    | zero => intro _; exact SimpleGraph.Reachable.refl _
    | succ k ih =>
        intro hk
        refine (ih (by omega)).trans (SimpleGraph.Adj.reachable ?_)
        have hne_fin : (⟨k, by omega⟩ : Fin N) ≠ ⟨k + 1, hk⟩ := by
          intro h
          have hv := congrArg Fin.val h
          dsimp at hv
          omega
        rw [WeightedGraph.toSimpleGraph_adj, communityGraph_weight]
        simp [hne_fin, hδ.ne']
  exact (hto0 u).trans
    ((hchain u.1.1 u.1.2).symm.trans
      ((hchain v.1.1 v.1.2).trans (hto0 v).symm))

/-- **Lemma 5.4**: for every `N : ℕ` and every `ρ > 0`, there exist a finite
vertex type `V`, a weighted graph `G : WeightedGraph V` (connected whenever `1 ≤ N`), and a
connected partition `P : ClusterPartition V (Fin N)` into `N` communities of size `2`, such that
the interval `[0, ρ)` contains at least `N` eigenvalues (counted with multiplicity) of
`G.laplacian`. -/
theorem exists_communityGraph_many_small_eigenvalues (N : ℕ) {ρ : ℝ} (hρ : 0 < ρ) :
    ∃ (V : Type) (_ : Fintype V) (G : WeightedGraph V) (P : ClusterPartition V (Fin N)),
      (1 ≤ N → G.Connected) ∧ IsConnectedPartition G P ∧
        N ≤ (Finset.univ.filter fun i : Fin (Fintype.card V) ↦
          G.isSymmetric_laplacian.eigenvalues finrank_euclideanSpace i < ρ).card := by
  let δ : ℝ := ρ / 5
  have hδ : 0 < δ := by positivity
  let G := communityGraph N δ hδ.le
  let P := communityPartition N
  refine ⟨Fin N × Fin 2, inferInstance, G, P,
    fun hN ↦ connected_communityGraph hN hδ, isConnectedPartition_communityGraph N δ hδ.le, ?_⟩
  by_cases hN0 : N = 0
  · subst hN0; simp
  -- For `N ≥ 1`, consider the `N`-dimensional subspace `W` of community-constant signals.
  let e : Fin N → EuclideanSpace ℂ (Fin N × Fin 2) := fun i ↦
    WithLp.toLp 2 fun u : Fin N × Fin 2 ↦
      if u.1 = i then ((1 / Real.sqrt 2 : ℝ) : ℂ) else 0
  have he_ortho : Orthonormal ℂ e := by
    rw [orthonormal_iff_ite]
    intro i j
    rw [PiLp.inner_apply]
    have h2 : (0 : ℝ) ≤ 2 := by norm_num
    by_cases hij : i = j
    · subst hij
      have hterm : ∀ u : Fin N × Fin 2,
          ⟪e i u, e i u⟫_ℂ = if u.1 = i then (1 / 2 : ℂ) else 0 := fun u ↦ by
        by_cases hu : u.1 = i
        · simp only [e, hu, ↓reduceIte, RCLike.inner_apply, Complex.conj_ofReal,
            ← Complex.ofReal_mul, one_div_mul_one_div, Real.mul_self_sqrt h2]
          norm_num
        · simp [e, hu]
      simp_rw [hterm]
      have hcard : (Finset.univ.filter fun u : Fin N × Fin 2 ↦ u.1 = i).card = 2 := by
        have hsub : (Finset.univ.filter fun u : Fin N × Fin 2 ↦ u.1 = i) =
            {(i, 0), (i, 1)} := by
          ext ⟨a, b⟩
          fin_cases b <;> simp [Prod.ext_iff, eq_comm]
        have hpair_ne : ((i, (0 : Fin 2)) : Fin N × Fin 2) ≠ (i, 1) := fun h ↦ by simp at h
        rw [hsub, Finset.card_pair hpair_ne]
      simp only [↓reduceIte]
      rw [← Finset.sum_filter, Finset.sum_const, hcard]
      norm_num
    · simp only [hij, ↓reduceIte]
      refine Finset.sum_eq_zero fun u _ ↦ ?_
      by_cases hu : u.1 = i
      · simp only [e, hu, hij, ↓reduceIte, inner_zero_right]
      · simp [e, hu]
  let W : Submodule ℂ (EuclideanSpace ℂ (Fin N × Fin 2)) := Submodule.span ℂ (Set.range e)
  have hW_finrank : Module.finrank ℂ W = N := by
    rw [finrank_span_eq_card he_ortho.linearIndependent, Fintype.card_fin]
  have hW_const : ∀ f ∈ W, ∀ i : Fin N, f (i, 0) = f (i, 1) := by
    intro f hf
    refine Submodule.span_induction (fun _ ⟨i₀, hi₀⟩ i ↦ ?_) (fun _ ↦ rfl)
      (fun x y _ _ hx hy i ↦ by simp [hx i, hy i])
      (fun c x _ hx i ↦ by simp [hx i]) hf
    subst hi₀
    by_cases hi : i = i₀ <;> simp [e, hi]
  -- On `W`, the Dirichlet energy satisfies `re ⟪G.laplacian f, f⟫ ≤ 4 * δ * ‖f‖^2 < ρ * ‖f‖^2`.
  have hW_energy : ∀ f ∈ W,
      RCLike.re ⟪G.laplacian f, f⟫_ℂ ≤ 4 * δ * ‖f‖ ^ 2 := by
    intro f hf
    rw [G.re_inner_laplacian_self_eq_gradEnergy, WeightedGraph.gradEnergy_def]
    have hrow_le : ∀ u : Fin N × Fin 2,
        (∑ v : Fin N × Fin 2, ‖f u - f v‖ ^ 2 * G.weight u v) ≤
          ∑ v : Fin N × Fin 2,
            if u.1 ≠ v.1 ∧ G.weight u v ≠ 0 then
              2 * δ * ‖f u‖ ^ 2 + 2 * δ * ‖f v‖ ^ 2
            else 0 := fun u ↦ by
      refine Finset.sum_le_sum fun v _ ↦ ?_
      by_cases huv : u = v
      · subst huv; simp
      · by_cases hc : u.1 = v.1
        · have hfeq : f u = f v := by
            rcases u with ⟨a, b₁⟩
            rcases v with ⟨a', b₂⟩
            dsimp at hc
            subst hc
            fin_cases b₁ <;> fin_cases b₂ <;> simp [hW_const f hf a]
          simp only [hfeq, sub_self, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
            zero_pow, zero_mul]
          split_ifs <;> positivity
        · by_cases hw : G.weight u v = 0
          · simp [hw]
          · have hw_val : G.weight u v = δ := by
              dsimp only [G, communityGraph]
              simp only [huv, ↓reduceIte, hc]
              split_ifs with hadj
              · rfl
              · exfalso
                apply hw
                dsimp only [G, communityGraph]
                simp [huv, hc, hadj]
            have hcond : u.1 ≠ v.1 ∧ G.weight u v ≠ 0 := ⟨hc, hw⟩
            rw [ite_eq_left_iff.mpr fun hnc ↦ False.elim (hnc hcond), hw_val]
            have htri : ‖f u - f v‖ ≤ ‖f u‖ + ‖f v‖ := norm_sub_le _ _
            have hsq : ‖f u - f v‖ ^ 2 ≤ (‖f u‖ + ‖f v‖) ^ 2 :=
              pow_le_pow_left₀ (norm_nonneg _) htri 2
            have hnonneg : 0 ≤ (‖f u‖ - ‖f v‖) ^ 2 := sq_nonneg _
            nlinarith
    have hdeg_le : ∀ u : Fin N × Fin 2,
        (∑ v : Fin N × Fin 2,
          if u.1 ≠ v.1 ∧ G.weight u v ≠ 0 then (1 : ℝ) else 0) ≤ 2 := fun u ↦ by
      rcases u with ⟨a, b⟩
      fin_cases b
      · change (∑ v : Fin N × Fin 2,
            if a ≠ v.1 ∧ G.weight (a, 0) v ≠ 0 then (1 : ℝ) else 0) ≤ 2
        have hsub :
            (Finset.univ.filter fun v : Fin N × Fin 2 ↦
              a ≠ v.1 ∧ G.weight (a, 0) v ≠ 0) ⊆
              ({(⟨(a.1 + 1) % N, Nat.mod_lt _ (by omega)⟩, (0 : Fin 2)),
                (⟨(a.1 + N - 1) % N, Nat.mod_lt _ (by omega)⟩, (0 : Fin 2))} :
                Finset (Fin N × Fin 2)) := by
          intro ⟨c, d⟩ hv
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hv
          have hw_def : G.weight (a, 0) (c, d) ≠ 0 := hv.2
          dsimp only [G, communityGraph] at hw_def
          simp only [Prod.mk.injEq, hv.1, false_and, ↓reduceIte] at hw_def
          split_ifs at hw_def with hadj
          · rcases hadj with ⟨_, hd0, hstep⟩
            subst hd0
            simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq, and_true,
              Fin.ext_iff]
            rcases hstep with h1 | h2
            · left
              rw [h1, Nat.mod_eq_of_lt c.2]
            · right
              have hsum : a.1 + N - 1 = c.1 + N := by omega
              rw [hsum, Nat.add_mod_right, Nat.mod_eq_of_lt c.2]
          · exact False.elim (hw_def rfl)
        have hcard_le :
            (Finset.univ.filter fun v : Fin N × Fin 2 ↦
              a ≠ v.1 ∧ G.weight (a, 0) v ≠ 0).card ≤ 2 :=
          (Finset.card_le_card hsub).trans (Finset.card_insert_le _ _)
        have hsum_f :
            (∑ v : Fin N × Fin 2,
              if a ≠ v.1 ∧ G.weight (a, 0) v ≠ 0 then (1 : ℝ) else 0) =
              ((Finset.univ.filter fun v : Fin N × Fin 2 ↦
                a ≠ v.1 ∧ G.weight (a, 0) v ≠ 0).card : ℝ) := by
          simp [Finset.sum_boole]
        rw [hsum_f]
        exact Nat.cast_le.mpr hcard_le
      · have h0 : ∀ v : Fin N × Fin 2, ¬ (a ≠ v.1 ∧ G.weight (a, 1) v ≠ 0) := by
          intro ⟨c, d⟩ ⟨hac, hw_def⟩
          dsimp only [G, communityGraph] at hw_def
          simp [Prod.mk.injEq, hac] at hw_def
        simp [h0]
    have hcond_symm : ∀ u v : Fin N × Fin 2,
        (u.1 ≠ v.1 ∧ G.weight u v ≠ 0) ↔ (v.1 ≠ u.1 ∧ G.weight v u ≠ 0) := fun u v ↦ by
      rw [G.weight_symm]
      exact ⟨fun ⟨h1, h2⟩ ↦ ⟨h1.symm, h2⟩, fun ⟨h1, h2⟩ ↦ ⟨h1.symm, h2⟩⟩
    have hsum_u :
        (∑ u : Fin N × Fin 2, ∑ v : Fin N × Fin 2,
          if u.1 ≠ v.1 ∧ G.weight u v ≠ 0 then 2 * δ * ‖f u‖ ^ 2 else 0) ≤
          4 * δ * ‖f‖ ^ 2 := by
      have hfactor : ∀ u : Fin N × Fin 2,
          (∑ v : Fin N × Fin 2,
            if u.1 ≠ v.1 ∧ G.weight u v ≠ 0 then 2 * δ * ‖f u‖ ^ 2 else 0) =
            (2 * δ * ‖f u‖ ^ 2) *
              ∑ v : Fin N × Fin 2, if u.1 ≠ v.1 ∧ G.weight u v ≠ 0 then (1 : ℝ) else 0 :=
        fun u ↦ by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun v _ ↦ ?_
          split_ifs <;> ring
      simp_rw [hfactor]
      calc (∑ u : Fin N × Fin 2, (2 * δ * ‖f u‖ ^ 2) *
              ∑ v : Fin N × Fin 2, if u.1 ≠ v.1 ∧ G.weight u v ≠ 0 then (1 : ℝ) else 0)
          ≤ ∑ u : Fin N × Fin 2, (2 * δ * ‖f u‖ ^ 2) * 2 :=
            Finset.sum_le_sum fun u _ ↦
              mul_le_mul_of_nonneg_left (hdeg_le u) (by positivity)
        _ = 4 * δ * ∑ u : Fin N × Fin 2, ‖f u‖ ^ 2 := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun u _ ↦ by ring
        _ = 4 * δ * ‖f‖ ^ 2 := by rw [EuclideanSpace.norm_sq_eq]
    have hsum_v :
        (∑ u : Fin N × Fin 2, ∑ v : Fin N × Fin 2,
          if u.1 ≠ v.1 ∧ G.weight u v ≠ 0 then 2 * δ * ‖f v‖ ^ 2 else 0) ≤
          4 * δ * ‖f‖ ^ 2 := by
      rw [Finset.sum_comm]
      simp_rw [hcond_symm]
      exact hsum_u
    calc (1 / 2 : ℝ) * ∑ u : Fin N × Fin 2, ∑ v : Fin N × Fin 2, ‖f u - f v‖ ^ 2 * G.weight u v
        ≤ (1 / 2 : ℝ) * ∑ u : Fin N × Fin 2, ∑ v : Fin N × Fin 2,
            if u.1 ≠ v.1 ∧ G.weight u v ≠ 0 then
              2 * δ * ‖f u‖ ^ 2 + 2 * δ * ‖f v‖ ^ 2
            else 0 :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun u _ ↦ hrow_le u) (by norm_num)
      _ = (1 / 2 : ℝ) *
            ((∑ u : Fin N × Fin 2, ∑ v : Fin N × Fin 2,
                if u.1 ≠ v.1 ∧ G.weight u v ≠ 0 then 2 * δ * ‖f u‖ ^ 2 else 0) +
              ∑ u : Fin N × Fin 2, ∑ v : Fin N × Fin 2,
                if u.1 ≠ v.1 ∧ G.weight u v ≠ 0 then 2 * δ * ‖f v‖ ^ 2 else 0) := by
          congr 1
          simp_rw [← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun u _ ↦ Finset.sum_congr rfl fun v _ ↦ ?_
          split_ifs <;> ring
      _ ≤ (1 / 2 : ℝ) * (4 * δ * ‖f‖ ^ 2 + 4 * δ * ‖f‖ ^ 2) :=
          mul_le_mul_of_nonneg_left (add_le_add hsum_u hsum_v) (by norm_num)
      _ = 4 * δ * ‖f‖ ^ 2 := by ring
  -- Now compare dimensions with the span `U` of eigenvectors having eigenvalue `≥ ρ`.
  by_contra hlt
  push Not at hlt
  let b := G.isSymmetric_laplacian.eigenvectorBasis finrank_euclideanSpace
  let μ := G.isSymmetric_laplacian.eigenvalues finrank_euclideanSpace
  let S_hi : Finset (Fin (Fintype.card (Fin N × Fin 2))) :=
    Finset.univ.filter fun k ↦ ρ ≤ μ k
  let S_lo : Finset (Fin (Fintype.card (Fin N × Fin 2))) :=
    Finset.univ.filter fun k ↦ μ k < ρ
  have hpart_card : S_lo.card + S_hi.card = Fintype.card (Fin N × Fin 2) := by
    have hdisj : Disjoint S_lo S_hi := Finset.disjoint_filter.mpr fun _ _ h1 h2 ↦ not_lt.mpr h2 h1
    have hunion : S_lo ∪ S_hi = Finset.univ := by
      ext k
      simp [S_lo, S_hi, lt_or_ge (μ k) ρ]
    rw [← Finset.card_union_of_disjoint hdisj, hunion, Finset.card_univ, Fintype.card_fin]
  have hcard_V : Fintype.card (Fin N × Fin 2) = 2 * N := by simp [mul_comm]
  have hS_hi_card : N + 1 ≤ S_hi.card := by
    change S_lo.card < N at hlt
    omega
  let U : Submodule ℂ (EuclideanSpace ℂ (Fin N × Fin 2)) :=
    Submodule.span ℂ (Set.range fun k : S_hi ↦ b k.1)
  have hU_finrank : Module.finrank ℂ U = S_hi.card := by
    have hli : LinearIndependent ℂ (fun k : S_hi ↦ b k.1) :=
      b.orthonormal.linearIndependent.comp Subtype.val Subtype.val_injective
    rw [finrank_span_eq_card hli, Fintype.card_coe]
  have hdim_sum := Submodule.finrank_sup_add_finrank_inf_eq W U
  have hsup_le : Module.finrank ℂ (W ⊔ U : Submodule ℂ (EuclideanSpace ℂ (Fin N × Fin 2))) ≤
      2 * N := by
    calc Module.finrank ℂ (W ⊔ U : Submodule ℂ (EuclideanSpace ℂ (Fin N × Fin 2)))
        ≤ Module.finrank ℂ (EuclideanSpace ℂ (Fin N × Fin 2)) := Submodule.finrank_le _
      _ = Fintype.card (Fin N × Fin 2) := finrank_euclideanSpace
      _ = 2 * N := hcard_V
  have hinf_pos :
      0 < Module.finrank ℂ (W ⊓ U : Submodule ℂ (EuclideanSpace ℂ (Fin N × Fin 2))) := by
    omega
  have hne_bot : (W ⊓ U : Submodule ℂ (EuclideanSpace ℂ (Fin N × Fin 2))) ≠ ⊥ := by
    intro hbot
    rw [hbot, finrank_bot] at hinf_pos
    omega
  obtain ⟨f, hfWU, hf_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne_bot
  have hfW : f ∈ W := hfWU.1
  have hfU : f ∈ U := hfWU.2
  have hrepr_zero : ∀ k : Fin (Fintype.card (Fin N × Fin 2)), k ∉ S_hi → b.repr f k = 0 := by
    intro k hk
    refine Submodule.span_induction (fun _ ⟨i, hbi⟩ ↦ ?_) (by simp)
      (fun x y _ _ hx hy ↦ by simp [hx, hy]) (fun c x _ hx ↦ by simp [hx]) hfU
    subst hbi
    rw [b.repr_self]
    have hki : i.1 ≠ k := fun heq ↦ hk (heq ▸ i.2)
    simp [EuclideanSpace.single, hki]
  have hU_energy : ρ * ‖f‖ ^ 2 ≤ RCLike.re ⟪G.laplacian f, f⟫_ℂ := by
    rw [G.isSymmetric_laplacian.re_inner_apply_self_eq_sum_eigenvalues_mul_sq
      finrank_euclideanSpace, ← b.repr.norm_map, EuclideanSpace.norm_sq_eq, Finset.mul_sum]
    refine Finset.sum_le_sum fun k _ ↦ ?_
    by_cases hk : k ∈ S_hi
    · have hμk : ρ ≤ μ k := (Finset.mem_filter.mp hk).2
      exact mul_le_mul_of_nonneg_right hμk (sq_nonneg _)
    · have h0 : b.repr f k = 0 := hrepr_zero k hk
      simp [b, h0]
  have hnorm_sq_pos : 0 < ‖f‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hf_ne)
  have hW_lt : 4 * δ * ‖f‖ ^ 2 < ρ * ‖f‖ ^ 2 :=
    mul_lt_mul_of_pos_right (by dsimp [δ]; linarith) hnorm_sq_pos
  linarith [hW_energy f hfW]

end CommunityGraphs

end Papers.arxiv_2307_14610
