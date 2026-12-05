module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hao Zhang, "Spatial Process Approximations:
   Assessing Their Necessity", arXiv:2311.03201 (v1), https://arxiv.org/abs/2311.03201. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2311_03201.SpectralProcess

import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-!
# Pseudo-Inverse Kriging and Perturbed Low-Rank Approximation

This module formalizes Section 3 and the perturbation variance analysis from the Appendix of
`arXiv:2311.03201v1` (`JRSSB.tex`):

1. **Exact Kriging predictor (`isKrigingCoeff`, `krigingPredictor`, `exists_isKrigingCoeff`,
   `krigingPredictor_eq_predictiveProcess`)**: for any sampling configuration
   $s_1, \dots, s_n \in D$ and target location $x \in D$, any solution $\boldsymbol{\alpha}(x)$ to
   $V_n \boldsymbol{\alpha}(x) = \mathbf{k}(x)$ exists and satisfies
   $\hat{Y}(x) = \boldsymbol{\alpha}(x)^\top \mathbf{Y} = \Pi[Y(x) \mid H_n] = Y_n^*(x)$
   (`\label{kriging-pred}`).
2. **Pseudo-inverse Kriging (`pseudoKrigingSubspace`, `pseudoKrigingPredictor`,
   `pseudoKrigingPredictor_eq_eigensum`, `pseudoKriging_mse_diff_eq`,
   `pseudoKriging_mse_diff_bounds`, `pseudoKriging_mse_diff_pos_iff`)**: orthogonal projection
   $\tilde{Y}(x) = \Pi[Y(x) \mid \mathrm{span}\{Z_0, \dots, Z_{k-1}\}]$ onto the leading $k$
   principal components, its spectral representation
   $\tilde{Y}(x) = \mathbf{k}(x)^\top (\sum_{i < k} \lambda_{n,i}^{-1} \mathbf{u}_i
   \mathbf{u}_i^\top) \mathbf{Y}$, and the exact prediction MSE comparison
   $0 \le E|Y(x) - \tilde{Y}(x)|^2 - E|Y(x) - \hat{Y}(x)|^2 = \sum_{i \ge k}
   \lambda_{n,i} (\boldsymbol{\alpha}(x)^\top \mathbf{u}_i)^2 \le \|\boldsymbol{\alpha}(x)\|_2^2 \,
   \lambda_{n,k}$ (Theorem 2 / `\label{Thm-Pseudo}`).
3. **Perturbation approach (`rankKApproxMatrix`, `perturbedKrigingCovMatrix`,
   `perturbedKrigingInvMatrix`, `perturbedKrigingSamplePred`, `perturbedKriging_ese_eq`,
   `perturbedKriging_first_term_strictMono`, `perturbedKriging_second_term_antitone`)**:
   regularized rank-$k$ covariance matrix $V_{n,k} + \tau I_n$ ($\tau > 0$), its explicit inverse,
   the expected squared error identity
   $E\|\mathbf{Y} - \hat{\mathbf{Y}}\|^2 = \sum_{i < k} \frac{\lambda_{n,i}}{(1 +
   \lambda_{n,i}/\tau)^2} + \sum_{i \ge k} \lambda_{n,i}(1 - \lambda_{n,i}/\tau)^2$
   (`\label{eqn:ESE}`), and monotonicity regimes in $\tau$.

## Main declarations

* `CenteredSpatialProcess.isKrigingCoeff`, `CenteredSpatialProcess.krigingPredictor`,
  `CenteredSpatialProcess.exists_isKrigingCoeff`,
  `CenteredSpatialProcess.krigingPredictor_eq_predictiveProcess`: exact Kriging equations and
  identification with orthogonal projection onto $H_n$.
* `CenteredSpatialProcess.pseudoKrigingSubspace`, `CenteredSpatialProcess.pseudoKrigingPredictor`,
  `CenteredSpatialProcess.pseudoKrigingPredictor_eq_eigensum`,
  `CenteredSpatialProcess.pseudoKriging_mse_diff_eq`,
  `CenteredSpatialProcess.pseudoKriging_mse_diff_bounds`,
  `CenteredSpatialProcess.pseudoKriging_mse_diff_pos_iff`: Theorem 2 (`\label{Thm-Pseudo}`).
* `CenteredSpatialProcess.rankKApproxMatrix`, `CenteredSpatialProcess.perturbedKrigingCovMatrix`,
  `CenteredSpatialProcess.perturbedKrigingInvMatrix`,
  `CenteredSpatialProcess.perturbedKrigingSamplePred`,
  `CenteredSpatialProcess.perturbedKriging_ese_eq`,
  `CenteredSpatialProcess.perturbedKriging_first_term_strictMono`,
  `CenteredSpatialProcess.perturbedKriging_second_term_antitone`: perturbation MSE identity
  (`\label{eqn:ESE}`) and monotonicity properties.

## Source correspondence

* Formalized version: `arXiv:2311.03201v1` (`JRSSB.tex`).
* Section 3.1, Kriging equations (`\label{kriging-pred}`, lines 130–134): `isKrigingCoeff`,
  `krigingPredictor`, `exists_isKrigingCoeff`, `krigingPredictor_eq_predictiveProcess`.
* Section 3.1, Theorem 2 (`\label{Thm-Pseudo}`, lines 143–148):
  `pseudoKrigingPredictor_eq_eigensum`, `pseudoKriging_mse_diff_eq`,
  `pseudoKriging_mse_diff_bounds`, `pseudoKriging_mse_diff_pos_iff`.
* Section 3.3 & Appendix, Perturbation approach (`\label{eqn:ESE}`, lines 208–220 and 488–499):
  `rankKApproxMatrix`, `perturbedKrigingCovMatrix`, `perturbedKrigingInvMatrix`,
  `perturbedKrigingSamplePred`, `perturbedKriging_ese_eq`,
  `perturbedKriging_first_term_strictMono`, `perturbedKriging_second_term_antitone`.

-/

@[expose] public section

open MeasureTheory Finset Filter Topology
open scoped ENNReal NNReal InnerProductSpace Matrix

namespace Papers.arxiv_2311_03201

private lemma orthonormalBasis_sum_inner_sq_pk {ι : Type*} [Fintype ι] {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    (b : OrthonormalBasis ι ℝ E) (x : E) :
    ∑ i : ι, ⟪b i, x⟫_ℝ ^ 2 = ‖x‖ ^ 2 := by
  have htsum := b.toHilbertBasis.tsum_inner_mul_inner x x
  rw [tsum_fintype] at htsum
  have heq : (fun i : ι ↦ ⟪x, b.toHilbertBasis i⟫_ℝ * ⟪b.toHilbertBasis i, x⟫_ℝ) =
      fun i : ι ↦ ⟪b i, x⟫_ℝ ^ 2 := by
    ext i
    rw [OrthonormalBasis.coe_toHilbertBasis, real_inner_comm, sq]
  rw [heq] at htsum
  rwa [real_inner_self_eq_norm_sq] at htsum

private lemma eq_starProjection_of_mem_of_inner_eq {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (U : Submodule ℝ E) [U.HasOrthogonalProjection] {x y : E}
    (hy : y ∈ U) (hinner : ∀ w ∈ U, ⟪y, w⟫_ℝ = ⟪x, w⟫_ℝ) :
    y = U.starProjection x := by
  have horth : x - y ∈ Uᗮ := by
    rw [Submodule.mem_orthogonal]
    intro w hw
    rw [inner_sub_right, real_inner_comm x w, real_inner_comm y w, hinner w hw, sub_self]
  have hsub : y - U.starProjection x ∈ U ⊓ Uᗮ := by
    refine ⟨Submodule.sub_mem U hy (U.starProjection_apply_mem x), ?_⟩
    have hdiff : y - U.starProjection x = (x - U.starProjection x) - (x - y) := by abel
    rw [hdiff]
    exact Submodule.sub_mem Uᗮ (U.sub_starProjection_mem_orthogonal x) horth
  rw [Submodule.inf_orthogonal_eq_bot, Submodule.mem_bot, sub_eq_zero] at hsub
  exact hsub

namespace CenteredSpatialProcess

variable {d : ℕ} {Ω : Type*} [MeasureSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  (proc : CenteredSpatialProcess d Ω P)

/-! ### 1. Exact Kriging Equations and Identification with Predictive Process -/

/-- The Kriging linear system $V_n \boldsymbol{\alpha}(x) = \mathbf{k}(x)$ where
$\mathbf{k}(x) = (K(x, s_0), \dots, K(x, s_{n-1}))^\top$ (`\label{kriging-pred}`). -/
def isKrigingCoeff {n : ℕ} (s : Fin n → proc.domain) (x : proc.domain)
    (α : EuclideanSpace ℝ (Fin n)) : Prop :=
  (proc.sampleCovMatrix s).toEuclideanLin α =
    WithLp.toLp 2 fun i : Fin n ↦ proc.covKernel (x, s i)

/-- The linear Kriging predictor $\hat{Y}(x) = \boldsymbol{\alpha}^\top \mathbf{Y} =
\sum_{i=0}^{n-1} \alpha_i Y(s_i)$ (`\label{kriging-pred}`). -/
noncomputable def krigingPredictor {n : ℕ} (s : Fin n → proc.domain)
    (α : EuclideanSpace ℝ (Fin n)) : Lp ℝ 2 P :=
  ∑ i : Fin n, α.ofLp i • proc.field (s i)

/-- Unfolding equation for `CenteredSpatialProcess.krigingPredictor`. -/
theorem krigingPredictor_def {n : ℕ} (s : Fin n → proc.domain)
    (α : EuclideanSpace ℝ (Fin n)) :
    proc.krigingPredictor s α = ∑ i : Fin n, α.ofLp i • proc.field (s i) := rfl

/-- Membership of `proc.krigingPredictor s α` in the sample subspace $H_n$. -/
theorem krigingPredictor_mem_sampleSubspace {n : ℕ} (s : Fin n → proc.domain)
    (α : EuclideanSpace ℝ (Fin n)) :
    proc.krigingPredictor s α ∈ proc.sampleSubspace s :=
  Submodule.sum_mem _ fun i _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)

/-- Existence of a Kriging coefficient vector $\boldsymbol{\alpha}(x)$ solving
$V_n \boldsymbol{\alpha}(x) = \mathbf{k}(x)$ for every $x \in D$ (without requiring
invertibility of $V_n$). -/
theorem exists_isKrigingCoeff {n : ℕ} (s : Fin n → proc.domain) (x : proc.domain) :
    ∃ α : EuclideanSpace ℝ (Fin n), proc.isKrigingCoeff s x α := by
  have hmem : proc.predictiveProcess s x ∈
      Submodule.span ℝ (Set.range fun i : Fin n ↦ proc.field (s i)) :=
    proc.predictiveProcess_mem_sampleSubspace s x
  obtain ⟨c, hc⟩ := Finsupp.mem_span_range_iff_exists_finsupp.mp hmem
  let α : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 fun i : Fin n ↦ c i
  refine ⟨α, ?_⟩
  ext j
  change ((proc.sampleCovMatrix s) *ᵥ α.ofLp) j = proc.covKernel (x, s j)
  simp only [Matrix.mulVec, dotProduct, sampleCovMatrix_apply]
  have hsum_eq : ∑ i : Fin n, proc.covKernel (s j, s i) * α.ofLp i =
      ⟪proc.predictiveProcess s x, proc.field (s j)⟫_ℝ := by
    rw [← hc, Finsupp.sum_fintype c _ (fun _ ↦ by simp), sum_inner]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [inner_smul_left, conj_trivial, proc.inner_field_eq, proc.covKernel_symm (s i) (s j)]
    ring
  have hmem_j : proc.field (s j) ∈ proc.sampleSubspace s :=
    Submodule.subset_span ⟨j, rfl⟩
  rw [hsum_eq, proc.predictiveProcess_def, Submodule.inner_starProjection_left_eq_right,
    Submodule.starProjection_eq_self_iff.mpr hmem_j, proc.inner_field_eq]

/-- Any solution $\boldsymbol{\alpha}(x)$ to $V_n \boldsymbol{\alpha}(x) = \mathbf{k}(x)$
yields the orthogonal projection $\hat{Y}(x) = \Pi[Y(x) \mid H_n] = Y_n^*(x)$. -/
theorem krigingPredictor_eq_predictiveProcess {n : ℕ} {s : Fin n → proc.domain}
    {x : proc.domain} {α : EuclideanSpace ℝ (Fin n)} (hα : proc.isKrigingCoeff s x α) :
    proc.krigingPredictor s α = proc.predictiveProcess s x := by
  rw [proc.predictiveProcess_def]
  refine eq_starProjection_of_mem_of_inner_eq (proc.sampleSubspace s)
    (proc.krigingPredictor_mem_sampleSubspace s α) fun v hv ↦ ?_
  have hv_span : v ∈ Submodule.span ℝ (Set.range fun j : Fin n ↦ proc.field (s j)) := hv
  refine Submodule.span_induction (fun y hy ↦ ?_) (by simp)
    (fun a b _ _ ha hb ↦ by rw [inner_add_right, inner_add_right, ha, hb])
    (fun r a _ ha ↦ by rw [inner_smul_right, inner_smul_right, ha]) hv_span
  obtain ⟨j, rfl⟩ := hy
  have hj := congrFun (congrArg WithLp.ofLp hα) j
  change ((proc.sampleCovMatrix s) *ᵥ α.ofLp) j = proc.covKernel (x, s j) at hj
  simp only [Matrix.mulVec, dotProduct, sampleCovMatrix_apply] at hj
  rw [krigingPredictor_def, sum_inner]
  have h1 : ∑ i : Fin n, ⟪α.ofLp i • proc.field (s i), proc.field (s j)⟫_ℝ =
      proc.covKernel (x, s j) := by
    rw [← hj]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [inner_smul_left, conj_trivial, proc.inner_field_eq, proc.covKernel_symm (s i) (s j),
      mul_comm]
  rw [h1, proc.inner_field_eq]

/-! ### 2. Pseudo-Inverse Kriging Predictor and MSE Comparison (Theorem 2) -/

/-- Subspace spanned by the leading $\min(k, n)$ principal components $Z_0, \dots, Z_{\min(k,n)-1}$
of the sample vector $\mathbf{Y}$. -/
noncomputable def pseudoKrigingSubspace {n : ℕ} (s : Fin n → proc.domain) (k : ℕ) :
    Submodule ℝ (Lp ℝ 2 P) :=
  Submodule.span ℝ (Set.range fun i : Fin (min k n) ↦
    proc.principalComponent s (Fin.castLE (Nat.min_le_right k n) i))

/-- Finite-dimensionality of `proc.pseudoKrigingSubspace s k`. -/
instance instFiniteDimensionalPseudoKrigingSubspace {n : ℕ} (s : Fin n → proc.domain) (k : ℕ) :
    FiniteDimensional ℝ (proc.pseudoKrigingSubspace s k) :=
  FiniteDimensional.span_of_finite ℝ (Set.finite_range _)

/-- Completeness of `proc.pseudoKrigingSubspace s k`. -/
instance instCompleteSpacePseudoKrigingSubspace {n : ℕ} (s : Fin n → proc.domain) (k : ℕ) :
    CompleteSpace (proc.pseudoKrigingSubspace s k) :=
  FiniteDimensional.completeSpace ℝ (proc.pseudoKrigingSubspace s k)

/-- Pseudo-Kriging predictor $\tilde{Y}(x) = \Pi[Y(x) \mid \mathrm{span}\{Z_0, \dots,
Z_{\min(k,n)-1}\}]$ (`\label{Thm-Pseudo}`). -/
noncomputable def pseudoKrigingPredictor {n : ℕ} (s : Fin n → proc.domain) (k : ℕ)
    (x : proc.domain) : Lp ℝ 2 P :=
  (proc.pseudoKrigingSubspace s k).starProjection (proc.field x)

/-- Unfolding equation for `CenteredSpatialProcess.pseudoKrigingPredictor`. -/
theorem pseudoKrigingPredictor_def {n : ℕ} (s : Fin n → proc.domain) (k : ℕ)
    (x : proc.domain) :
    proc.pseudoKrigingPredictor s k x =
      (proc.pseudoKrigingSubspace s k).starProjection (proc.field x) := rfl

/-- Inner product between $Y(x)$ and the $i$-th principal component $Z_i$:
$\langle Y(x), Z_i \rangle_{L^2(P)} = \sum_{j=0}^{n-1} K(x, s_j) u_{i,j} = \mathbf{k}(x)^\top
\mathbf{u}_i$. -/
theorem inner_field_principalComponent {n : ℕ} (s : Fin n → proc.domain) (x : proc.domain)
    (i : Fin n) :
    ⟪proc.field x, proc.principalComponent s i⟫_ℝ =
      ∑ j : Fin n, proc.covKernel (x, s j) * (proc.sampleEigenvector s i).ofLp j := by
  rw [proc.principalComponent_def, inner_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [inner_smul_right, proc.inner_field_eq, mul_comm]

/-- Inclusion of `pseudoKrigingSubspace s k` in `sampleSubspace s`. -/
theorem pseudoKrigingSubspace_le_sampleSubspace {n : ℕ} (s : Fin n → proc.domain) (k : ℕ) :
    proc.pseudoKrigingSubspace s k ≤ proc.sampleSubspace s := by
  refine Submodule.span_le.mpr ?_
  rintro _ ⟨i, rfl⟩
  exact proc.principalComponent_mem_sampleSubspace s _

/-- Spectral eigensum formula for the pseudo-Kriging predictor (Theorem 2, first display of
`\label{Thm-Pseudo}`):
$\tilde{Y}(x) = \sum_{i < k} \bigl(\mathbf{k}(x)^\top \mathbf{u}_i\bigr) \lambda_{n,i}^{-1}
Z_i = \mathbf{k}(x)^\top \bigl(\sum_{i < k} \lambda_{n,i}^{-1} \mathbf{u}_i \mathbf{u}_i^\top\bigr)
\mathbf{Y}$. -/
theorem pseudoKrigingPredictor_eq_eigensum {n k : ℕ} (hk : k ≤ n) (s : Fin n → proc.domain)
    (x : proc.domain) :
    proc.pseudoKrigingPredictor s k x =
      ∑ i : Fin k,
        ((∑ j : Fin n, proc.covKernel (x, s j) *
            (proc.sampleEigenvector s (Fin.castLE hk i)).ofLp j) *
          (proc.sampleEigenvalues s (Fin.castLE hk i))⁻¹) •
          proc.principalComponent s (Fin.castLE hk i) := by
  rw [proc.pseudoKrigingPredictor_def]
  symm
  refine eq_starProjection_of_mem_of_inner_eq (proc.pseudoKrigingSubspace s k) ?_ fun v hv ↦ ?_
  · refine Submodule.sum_mem _ fun i _ ↦ Submodule.smul_mem _ _ ?_
    have hi_min : i.1 < min k n := Nat.lt_min.mpr ⟨i.2, lt_of_lt_of_le i.2 hk⟩
    exact Submodule.subset_span ⟨⟨i.1, hi_min⟩, rfl⟩
  · have hv_span : v ∈ Submodule.span ℝ (Set.range fun r : Fin (min k n) ↦
        proc.principalComponent s (Fin.castLE (Nat.min_le_right k n) r)) := hv
    refine Submodule.span_induction (fun y hy ↦ ?_) (by simp)
      (fun a b _ _ ha hb ↦ by rw [inner_add_right, inner_add_right, ha, hb])
      (fun c a _ ha ↦ by rw [inner_smul_right, inner_smul_right, ha]) hv_span
    obtain ⟨r, rfl⟩ := hy
    let r' : Fin n := Fin.castLE (Nat.min_le_right k n) r
    change ⟪∑ i : Fin k, _, proc.principalComponent s r'⟫_ℝ =
      ⟪proc.field x, proc.principalComponent s r'⟫_ℝ
    rw [sum_inner, proc.inner_field_principalComponent]
    have hr_lt_k : r.1 < k := Nat.lt_of_lt_of_le r.2 (Nat.min_le_left k n)
    let rk : Fin k := ⟨r.1, hr_lt_k⟩
    rw [Finset.sum_eq_single rk]
    · rw [inner_smul_left, conj_trivial, proc.inner_principalComponent]
      have heq_idx : Fin.castLE hk rk = r' := Fin.ext rfl
      rw [heq_idx, ite_eq_left_iff.mpr fun h ↦ (h rfl).elim]
      by_cases hlam : proc.sampleEigenvalues s r' = 0
      · have hZ0 : proc.principalComponent s r' = 0 := by
          rw [← norm_eq_zero]
          have hsq := proc.norm_sq_principalComponent s r'
          rw [hlam] at hsq
          nlinarith [norm_nonneg (proc.principalComponent s r')]
        rw [hlam, mul_zero, ← proc.inner_field_principalComponent, hZ0, inner_zero_right]
      · rw [mul_assoc, inv_mul_cancel₀ hlam, mul_one]
    · intro i _ hne
      rw [inner_smul_left, conj_trivial, proc.inner_principalComponent]
      have hne_idx : Fin.castLE hk i ≠ r' := fun h ↦ hne (Fin.castLE_inj.mp h)
      rw [ite_eq_right_iff.mpr fun h ↦ (hne_idx h).elim, mul_zero]
    · intro hrk_not
      exact (hrk_not (Finset.mem_univ rk)).elim

/-- Exact prediction MSE difference between pseudo-Kriging and exact Kriging (Theorem 2,
`\label{Thm-Pseudo}`):
$E|Y(x) - \tilde{Y}(x)|^2 - E|Y(x) - \hat{Y}(x)|^2 = \sum_{i = k}^{n-1} \lambda_{n,i}
\langle \boldsymbol{\alpha}(x), \mathbf{u}_i \rangle^2$. -/
theorem pseudoKriging_mse_diff_eq {n k : ℕ} (hk : k ≤ n) {s : Fin n → proc.domain}
    {x : proc.domain} {α : EuclideanSpace ℝ (Fin n)} (hα : proc.isKrigingCoeff s x α) :
    ‖proc.field x - proc.pseudoKrigingPredictor s k x‖ ^ 2 -
        ‖proc.field x - proc.krigingPredictor s α‖ ^ 2 =
      ∑ i : Fin n with k ≤ i.1,
        proc.sampleEigenvalues s i * ⟪α, proc.sampleEigenvector s i⟫_ℝ ^ 2 := by
  rw [proc.krigingPredictor_eq_predictiveProcess hα]
  have hsub_le : proc.pseudoKrigingSubspace s k ≤ proc.sampleSubspace s :=
    proc.pseudoKrigingSubspace_le_sampleSubspace s k
  have horth_diff : ⟪proc.field x - proc.predictiveProcess s x,
      proc.predictiveProcess s x - proc.pseudoKrigingPredictor s k x⟫_ℝ = 0 := by
    refine Submodule.inner_right_of_mem_orthogonal
      (Submodule.sub_starProjection_mem_orthogonal (proc.field x))
      (Submodule.le_orthogonal_orthogonal (K := proc.sampleSubspace s)
        (Submodule.sub_mem (proc.sampleSubspace s)
          (proc.predictiveProcess_mem_sampleSubspace s x)
          (hsub_le (Submodule.starProjection_apply_mem _ _))))
  have hpyth : ‖proc.field x - proc.pseudoKrigingPredictor s k x‖ ^ 2 -
      ‖proc.field x - proc.predictiveProcess s x‖ ^ 2 =
      ‖proc.predictiveProcess s x - proc.pseudoKrigingPredictor s k x‖ ^ 2 := by
    have h1 := norm_add_sq_real (proc.field x - proc.predictiveProcess s x)
      (proc.predictiveProcess s x - proc.pseudoKrigingPredictor s k x)
    have hsum_v : (proc.field x - proc.predictiveProcess s x) +
        (proc.predictiveProcess s x - proc.pseudoKrigingPredictor s k x) =
        proc.field x - proc.pseudoKrigingPredictor s k x := by abel
    rw [hsum_v, horth_diff] at h1
    linarith
  rw [hpyth, ← proc.krigingPredictor_eq_predictiveProcess hα,
    proc.pseudoKrigingPredictor_eq_eigensum hk]
  have hkrig_pc : proc.krigingPredictor s α =
      ∑ i : Fin n, ⟪α, proc.sampleEigenvector s i⟫_ℝ • proc.principalComponent s i := by
    rw [krigingPredictor_def]
    simp_rw [proc.sample_eq_sum_principalComponent s, Finset.smul_sum, smul_smul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [← Finset.sum_smul]
    congr 1
    rw [PiLp.inner_apply]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [RCLike.inner_apply, conj_trivial, mul_comm]
  have hcoeff_term : ∀ i : Fin k,
      (((∑ j : Fin n, proc.covKernel (x, s j) *
            (proc.sampleEigenvector s (Fin.castLE hk i)).ofLp j) *
          (proc.sampleEigenvalues s (Fin.castLE hk i))⁻¹) •
        proc.principalComponent s (Fin.castLE hk i)) =
      ⟪α, proc.sampleEigenvector s (Fin.castLE hk i)⟫_ℝ •
        proc.principalComponent s (Fin.castLE hk i) := by
    intro i
    let idx := Fin.castLE hk i
    have hk_inner : ∑ j : Fin n, proc.covKernel (x, s j) *
        (proc.sampleEigenvector s idx).ofLp j =
        proc.sampleEigenvalues s idx * ⟪α, proc.sampleEigenvector s idx⟫_ℝ := by
      have hvec : ∀ j : Fin n, proc.covKernel (x, s j) =
          ((proc.sampleCovMatrix s) *ᵥ α.ofLp) j := fun j ↦
        (congrFun (congrArg WithLp.ofLp hα) j).symm
      simp_rw [hvec]
      have hsymm_lin : ∑ j : Fin n, ((proc.sampleCovMatrix s) *ᵥ α.ofLp) j *
          (proc.sampleEigenvector s idx).ofLp j =
          ⟪α, (proc.sampleCovMatrix s).toEuclideanLin (proc.sampleEigenvector s idx)⟫_ℝ := by
        rw [PiLp.inner_apply]
        simp only [Matrix.mulVec, dotProduct, RCLike.inner_apply, conj_trivial]
        change ∑ j : Fin n, (∑ m : Fin n, proc.sampleCovMatrix s j m * α.ofLp m) *
            (proc.sampleEigenvector s idx).ofLp j =
          ∑ m : Fin n, ((proc.sampleCovMatrix s) *ᵥ (proc.sampleEigenvector s idx).ofLp) m *
            α.ofLp m
        simp only [Matrix.mulVec, dotProduct, Finset.sum_mul]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun m _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
        rw [sampleCovMatrix_apply, sampleCovMatrix_apply, proc.covKernel_symm (s j) (s m)]
        ring
      rw [hsymm_lin, proc.toEuclideanLin_sampleCovMatrix_eigenvector, inner_smul_right]
    rw [hk_inner]
    by_cases hlam : proc.sampleEigenvalues s idx = 0
    · have hZ0 : proc.principalComponent s idx = 0 := by
        rw [← norm_eq_zero]
        have hsq := proc.norm_sq_principalComponent s idx
        rw [hlam] at hsq
        nlinarith [norm_nonneg (proc.principalComponent s idx)]
      change ((proc.sampleEigenvalues s idx * ⟪α, proc.sampleEigenvector s idx⟫_ℝ) *
          (proc.sampleEigenvalues s idx)⁻¹) • proc.principalComponent s idx =
        ⟪α, proc.sampleEigenvector s idx⟫_ℝ • proc.principalComponent s idx
      simp [hlam, hZ0]
    · rw [mul_comm (proc.sampleEigenvalues s idx), mul_assoc, mul_inv_cancel₀ hlam, mul_one]
  simp_rw [hcoeff_term]
  have hhead_eq : ∑ i : Fin k, ⟪α, proc.sampleEigenvector s (Fin.castLE hk i)⟫_ℝ •
      proc.principalComponent s (Fin.castLE hk i) =
      ∑ i : Fin n with i.1 < k,
        ⟪α, proc.sampleEigenvector s i⟫_ℝ • proc.principalComponent s i := by
    refine Finset.sum_bij (fun (i : Fin k) _ ↦ Fin.castLE hk i)
      (fun i _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, i.2⟩)
      (fun _ _ _ _ h ↦ Fin.castLE_inj.mp h)
      (fun i hi ↦ ⟨⟨i.1, (Finset.mem_filter.mp hi).2⟩, Finset.mem_univ _, Fin.ext rfl⟩)
      (fun _ _ ↦ rfl)
  rw [hkrig_pc, ← Finset.sum_filter_add_sum_filter_not Finset.univ (fun i : Fin n ↦ i.1 < k),
    hhead_eq, add_sub_cancel_left]
  have hnot_lt : (Finset.univ.filter fun i : Fin n ↦ ¬ i.1 < k) =
      Finset.univ.filter fun i : Fin n ↦ k ≤ i.1 := by
    ext i; simp [not_lt]
  rw [hnot_lt, ← real_inner_self_eq_norm_sq, sum_inner]
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  rw [inner_sum, Finset.sum_eq_single i]
  · rw [inner_smul_left, inner_smul_right, conj_trivial, proc.inner_principalComponent,
      ite_eq_left_iff.mpr fun h ↦ (h rfl).elim]
    ring
  · intro l _ hli
    rw [inner_smul_left, inner_smul_right, conj_trivial, proc.inner_principalComponent,
      ite_eq_right_iff.mpr fun h ↦ (hli h.symm).elim, mul_zero, mul_zero]
  · intro hi_not
    exact (hi_not hi).elim

/-- Sharp non-strict MSE comparison bounds for pseudo-Kriging (Theorem 2, `\label{Thm-Pseudo}`):
$0 \le E|Y(x) - \tilde{Y}(x)|^2 - E|Y(x) - \hat{Y}(x)|^2 \le \|\boldsymbol{\alpha}(x)\|_2^2 \,
\lambda_{n,k}$. -/
theorem pseudoKriging_mse_diff_bounds {n k : ℕ} (hk : k < n) {s : Fin n → proc.domain}
    {x : proc.domain} {α : EuclideanSpace ℝ (Fin n)} (hα : proc.isKrigingCoeff s x α) :
    0 ≤ ‖proc.field x - proc.pseudoKrigingPredictor s k x‖ ^ 2 -
        ‖proc.field x - proc.krigingPredictor s α‖ ^ 2 ∧
      ‖proc.field x - proc.pseudoKrigingPredictor s k x‖ ^ 2 -
        ‖proc.field x - proc.krigingPredictor s α‖ ^ 2 ≤
      ‖α‖ ^ 2 * proc.sampleEigenvalues s ⟨k, hk⟩ := by
  rw [proc.pseudoKriging_mse_diff_eq hk.le hα]
  refine ⟨Finset.sum_nonneg fun i _ ↦ mul_nonneg (proc.sampleEigenvalues_nonneg s i) (sq_nonneg _),
    ?_⟩
  calc ∑ i : Fin n with k ≤ i.1,
        proc.sampleEigenvalues s i * ⟪α, proc.sampleEigenvector s i⟫_ℝ ^ 2
      ≤ ∑ i : Fin n with k ≤ i.1,
          proc.sampleEigenvalues s ⟨k, hk⟩ * ⟪α, proc.sampleEigenvector s i⟫_ℝ ^ 2 := by
        refine Finset.sum_le_sum fun i hi ↦ ?_
        have hle : (⟨k, hk⟩ : Fin n) ≤ i := Fin.le_def.mpr (Finset.mem_filter.mp hi).2
        exact mul_le_mul_of_nonneg_right (proc.sampleEigenvalues_antitone s hle) (sq_nonneg _)
    _ = proc.sampleEigenvalues s ⟨k, hk⟩ *
          ∑ i : Fin n with k ≤ i.1, ⟪α, proc.sampleEigenvector s i⟫_ℝ ^ 2 :=
        (Finset.mul_sum _ _ _).symm
    _ ≤ proc.sampleEigenvalues s ⟨k, hk⟩ * ∑ i : Fin n, ⟪α, proc.sampleEigenvector s i⟫_ℝ ^ 2 := by
        refine mul_le_mul_of_nonneg_left ?_ (proc.sampleEigenvalues_nonneg s ⟨k, hk⟩)
        exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
          fun _ _ _ ↦ sq_nonneg _
    _ = ‖α‖ ^ 2 * proc.sampleEigenvalues s ⟨k, hk⟩ := by
        have hparseval : ∑ i : Fin n, ⟪(proc.sampleEigenvectorBasis s) i, α⟫_ℝ ^ 2 = ‖α‖ ^ 2 :=
          orthonormalBasis_sum_inner_sq_pk (proc.sampleEigenvectorBasis s) α
        have heq : ∑ i : Fin n, ⟪α, proc.sampleEigenvector s i⟫_ℝ ^ 2 =
            ∑ i : Fin n, ⟪(proc.sampleEigenvectorBasis s) i, α⟫_ℝ ^ 2 := by
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [real_inner_comm]
          rfl
        rw [heq, hparseval, mul_comm]

/-- Necessary and sufficient condition for strict inequality in Theorem 2 (`\label{Thm-Pseudo}`). -/
theorem pseudoKriging_mse_diff_pos_iff {n k : ℕ} (hk : k ≤ n) {s : Fin n → proc.domain}
    {x : proc.domain} {α : EuclideanSpace ℝ (Fin n)} (hα : proc.isKrigingCoeff s x α) :
    0 < ‖proc.field x - proc.pseudoKrigingPredictor s k x‖ ^ 2 -
        ‖proc.field x - proc.krigingPredictor s α‖ ^ 2 ↔
      ∃ i : Fin n, k ≤ i.1 ∧
        0 < proc.sampleEigenvalues s i * ⟪α, proc.sampleEigenvector s i⟫_ℝ ^ 2 := by
  rw [proc.pseudoKriging_mse_diff_eq hk hα, Finset.sum_pos_iff_of_nonneg
    (fun i _ ↦ mul_nonneg (proc.sampleEigenvalues_nonneg s i) (sq_nonneg _))]
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]

/-! ### 3. Perturbation Approach Expected Squared Error (`\label{eqn:ESE}`) -/

/-- Rank-$k$ spectral truncation
$V_{n,k} = \sum_{i < k} \lambda_{n,i} \mathbf{u}_i \mathbf{u}_i^\top$
of the sample covariance matrix $V_n$. -/
noncomputable def rankKApproxMatrix {n : ℕ} (s : Fin n → proc.domain) (k : ℕ) :
    Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun a b ↦ ∑ i : Fin n with i.1 < k,
    proc.sampleEigenvalues s i *
      (proc.sampleEigenvector s i).ofLp a * (proc.sampleEigenvector s i).ofLp b

/-- Regularized rank-$k$ covariance matrix $V_{n,k} + \tau I_n$. -/
noncomputable def perturbedKrigingCovMatrix {n : ℕ} (s : Fin n → proc.domain) (k : ℕ) (τ : ℝ) :
    Matrix (Fin n) (Fin n) ℝ :=
  proc.rankKApproxMatrix s k + τ • (1 : Matrix (Fin n) (Fin n) ℝ)

/-- Spectral inverse
$(V_{n,k} + \tau I_n)^{-1} = \sum_{i=0}^{n-1} w_i^{-1} \mathbf{u}_i \mathbf{u}_i^\top$,
where $w_i = \lambda_{n,i} + \tau$ for $i < k$ and $w_i = \tau$ for $i \ge k$. -/
noncomputable def perturbedKrigingInvMatrix {n : ℕ} (s : Fin n → proc.domain) (k : ℕ) (τ : ℝ) :
    Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun a b ↦ ∑ i : Fin n,
    (if i.1 < k then proc.sampleEigenvalues s i + τ else τ)⁻¹ *
      (proc.sampleEigenvector s i).ofLp a * (proc.sampleEigenvector s i).ofLp b

private lemma sum_eigenvector_mul_self {n : ℕ} (s : Fin n → proc.domain) (a b : Fin n) :
    ∑ i : Fin n, (proc.sampleEigenvector s i).ofLp a * (proc.sampleEigenvector s i).ofLp b =
      if a = b then 1 else 0 := by
  let eigB := proc.sampleEigenvectorBasis s
  have hparseval := eigB.toHilbertBasis.tsum_inner_mul_inner (EuclideanSpace.single a (1 : ℝ))
    (EuclideanSpace.single b (1 : ℝ))
  rw [tsum_fintype] at hparseval
  have hterm : ∀ i : Fin n,
      ⟪EuclideanSpace.single a (1 : ℝ), eigB.toHilbertBasis i⟫_ℝ *
        ⟪eigB.toHilbertBasis i, EuclideanSpace.single b (1 : ℝ)⟫_ℝ =
        (proc.sampleEigenvector s i).ofLp a * (proc.sampleEigenvector s i).ofLp b := fun i ↦ by
    rw [OrthonormalBasis.coe_toHilbertBasis, EuclideanSpace.inner_single_left,
      EuclideanSpace.inner_single_right]
    simp [eigB, sampleEigenvector_def]
  simp_rw [hterm] at hparseval
  rw [hparseval, EuclideanSpace.inner_single_left]
  simp [PiLp.single_apply]

private lemma sum_eigenvector_coord_sq {n : ℕ} (s : Fin n → proc.domain) (i : Fin n) :
    ∑ c : Fin n, (proc.sampleEigenvector s i).ofLp c * (proc.sampleEigenvector s i).ofLp c = 1 := by
  have hn := (proc.orthonormal_sampleEigenvector s).1 i
  have hsq : ‖proc.sampleEigenvector s i‖ ^ 2 = 1 := by rw [hn, one_pow]
  rw [← real_inner_self_eq_norm_sq, PiLp.inner_apply] at hsq
  simpa [RCLike.inner_apply, conj_trivial, sq] using hsq

/-- Right inverse identity $(V_{n,k} + \tau I_n)(V_{n,k} + \tau I_n)^{-1} = I_n$ for $\tau > 0$. -/
theorem perturbedKrigingCovMatrix_mul_inv {n : ℕ} (s : Fin n → proc.domain) (k : ℕ) {τ : ℝ}
    (hτ : 0 < τ) :
    proc.perturbedKrigingCovMatrix s k τ * proc.perturbedKrigingInvMatrix s k τ = 1 := by
  ext a b
  simp only [perturbedKrigingCovMatrix, rankKApproxMatrix, perturbedKrigingInvMatrix,
    Matrix.mul_apply, Matrix.add_apply, Matrix.of_apply, Matrix.smul_apply, Matrix.one_apply,
    smul_eq_mul]
  have hcov_entry : ∀ c : Fin n,
      (∑ i : Fin n with i.1 < k, proc.sampleEigenvalues s i *
          (proc.sampleEigenvector s i).ofLp a * (proc.sampleEigenvector s i).ofLp c) +
        τ * (if a = c then 1 else 0) =
      ∑ i : Fin n, (if i.1 < k then proc.sampleEigenvalues s i + τ else τ) *
        (proc.sampleEigenvector s i).ofLp a * (proc.sampleEigenvector s i).ofLp c := by
    intro c
    rw [← proc.sum_eigenvector_mul_self s a c, Finset.mul_sum,
      ← Finset.sum_filter_add_sum_filter_not Finset.univ (fun i : Fin n ↦ i.1 < k)]
    rw [← add_assoc, ← Finset.sum_add_distrib]
    have h1 : ∑ i : Fin n with i.1 < k,
        (proc.sampleEigenvalues s i * (proc.sampleEigenvector s i).ofLp a *
            (proc.sampleEigenvector s i).ofLp c +
          τ * ((proc.sampleEigenvector s i).ofLp a * (proc.sampleEigenvector s i).ofLp c)) =
        ∑ i : Fin n with i.1 < k,
          (if i.1 < k then proc.sampleEigenvalues s i + τ else τ) *
            (proc.sampleEigenvector s i).ofLp a * (proc.sampleEigenvector s i).ofLp c := by
      refine Finset.sum_congr rfl fun i hi ↦ ?_
      rw [ite_eq_left_iff.mpr fun h ↦ (h (Finset.mem_filter.mp hi).2).elim]
      ring
    have h2 : ∑ i : Fin n with ¬ i.1 < k,
        τ * ((proc.sampleEigenvector s i).ofLp a * (proc.sampleEigenvector s i).ofLp c) =
        ∑ i : Fin n with ¬ i.1 < k,
          (if i.1 < k then proc.sampleEigenvalues s i + τ else τ) *
            (proc.sampleEigenvector s i).ofLp a * (proc.sampleEigenvector s i).ofLp c := by
      refine Finset.sum_congr rfl fun i hi ↦ ?_
      rw [ite_eq_right_iff.mpr fun h ↦ absurd h (Finset.mem_filter.mp hi).2]
      ring
    rw [h1, h2, Finset.sum_filter_add_sum_filter_not]
  simp_rw [hcov_entry, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  have horth_sum : ∀ i : Fin n,
      (∑ c : Fin n, ∑ l : Fin n,
        (if i.1 < k then proc.sampleEigenvalues s i + τ else τ) *
          (proc.sampleEigenvector s i).ofLp a * (proc.sampleEigenvector s i).ofLp c *
          ((if l.1 < k then proc.sampleEigenvalues s l + τ else τ)⁻¹ *
            (proc.sampleEigenvector s l).ofLp c * (proc.sampleEigenvector s l).ofLp b)) =
      (proc.sampleEigenvector s i).ofLp a * (proc.sampleEigenvector s i).ofLp b := by
    intro i
    rw [Finset.sum_comm]
    rw [Finset.sum_eq_single i]
    · have hinner := proc.sum_eigenvector_coord_sq s i
      have hfactor : (∑ c : Fin n,
          (if i.1 < k then proc.sampleEigenvalues s i + τ else τ) *
            (proc.sampleEigenvector s i).ofLp a * (proc.sampleEigenvector s i).ofLp c *
            ((if i.1 < k then proc.sampleEigenvalues s i + τ else τ)⁻¹ *
              (proc.sampleEigenvector s i).ofLp c * (proc.sampleEigenvector s i).ofLp b)) =
          ((if i.1 < k then proc.sampleEigenvalues s i + τ else τ) *
            (if i.1 < k then proc.sampleEigenvalues s i + τ else τ)⁻¹) *
            (proc.sampleEigenvector s i).ofLp a * (proc.sampleEigenvector s i).ofLp b *
            (∑ c : Fin n,
              (proc.sampleEigenvector s i).ofLp c * (proc.sampleEigenvector s i).ofLp c) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun c _ ↦ by ring
      rw [hfactor, hinner, mul_one]
      have hw_pos : 0 < (if i.1 < k then proc.sampleEigenvalues s i + τ else τ) := by
        split_ifs
        · linarith [proc.sampleEigenvalues_nonneg s i]
        · exact hτ
      rw [mul_inv_cancel₀ hw_pos.ne', one_mul]
    · intro l _ hli
      have horth : ∑ c : Fin n,
          (proc.sampleEigenvector s i).ofLp c * (proc.sampleEigenvector s l).ofLp c = 0 := by
        have h0 := (proc.orthonormal_sampleEigenvector s).inner_eq_zero (Ne.symm hli)
        rw [PiLp.inner_apply] at h0
        simpa [RCLike.inner_apply, conj_trivial, mul_comm] using h0
      have hfactor : (∑ c : Fin n,
          (if i.1 < k then proc.sampleEigenvalues s i + τ else τ) *
            (proc.sampleEigenvector s i).ofLp a * (proc.sampleEigenvector s i).ofLp c *
            ((if l.1 < k then proc.sampleEigenvalues s l + τ else τ)⁻¹ *
              (proc.sampleEigenvector s l).ofLp c * (proc.sampleEigenvector s l).ofLp b)) =
          ((if i.1 < k then proc.sampleEigenvalues s i + τ else τ) *
            (proc.sampleEigenvector s i).ofLp a *
            (if l.1 < k then proc.sampleEigenvalues s l + τ else τ)⁻¹ *
            (proc.sampleEigenvector s l).ofLp b) *
            (∑ c : Fin n,
              (proc.sampleEigenvector s i).ofLp c * (proc.sampleEigenvector s l).ofLp c) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun c _ ↦ by ring
      rw [hfactor, horth, mul_zero]
    · intro hi_not
      exact (hi_not (Finset.mem_univ i)).elim
  simp_rw [horth_sum]
  exact proc.sum_eigenvector_mul_self s a b

/-- Left inverse identity $(V_{n,k} + \tau I_n)^{-1}(V_{n,k} + \tau I_n) = I_n$ for $\tau > 0$. -/
theorem perturbedKrigingInvMatrix_mul {n : ℕ} (s : Fin n → proc.domain) (k : ℕ) {τ : ℝ}
    (hτ : 0 < τ) :
    proc.perturbedKrigingInvMatrix s k τ * proc.perturbedKrigingCovMatrix s k τ = 1 := by
  have hsymm_cov :
      (proc.perturbedKrigingCovMatrix s k τ)ᵀ = proc.perturbedKrigingCovMatrix s k τ := by
    ext a b
    simp only [perturbedKrigingCovMatrix, rankKApproxMatrix, Matrix.transpose_apply,
      Matrix.add_apply, Matrix.of_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul, eq_comm]
    congr 1
    refine Finset.sum_congr rfl fun i _ ↦ by ring
  have hsymm_inv :
      (proc.perturbedKrigingInvMatrix s k τ)ᵀ = proc.perturbedKrigingInvMatrix s k τ := by
    ext a b
    simp only [perturbedKrigingInvMatrix, Matrix.transpose_apply, Matrix.of_apply]
    refine Finset.sum_congr rfl fun i _ ↦ by ring
  have htr := congrArg Matrix.transpose (proc.perturbedKrigingCovMatrix_mul_inv s k hτ)
  rw [Matrix.transpose_mul, hsymm_cov, hsymm_inv, Matrix.transpose_one] at htr
  exact htr

/-- Perturbed low-rank sample predictor $\hat{\mathbf{Y}} = V_n (V_{n,k} + \tau I_n)^{-1}
\mathbf{Y}$ (`JRSSB.tex`, line 212). -/
noncomputable def perturbedKrigingSamplePred {n : ℕ} (s : Fin n → proc.domain) (k : ℕ) (τ : ℝ)
    (j : Fin n) : Lp ℝ 2 P :=
  ∑ m : Fin n,
    (proc.sampleCovMatrix s * proc.perturbedKrigingInvMatrix s k τ) j m • proc.field (s m)

/-- Expected squared error identity for the perturbation approach (Equation (`\label{eqn:ESE}`),
`arXiv:2311.03201v1`, line 216):
$E\|\mathbf{Y} - \hat{\mathbf{Y}}\|^2 = \sum_{i < k} \frac{\lambda_{n,i}}{(1 +
\lambda_{n,i}/\tau)^2} + \sum_{i \ge k} \lambda_{n,i}(1 - \lambda_{n,i}/\tau)^2$. -/
theorem perturbedKriging_ese_eq {n : ℕ} (s : Fin n → proc.domain) (k : ℕ) {τ : ℝ}
    (hτ : 0 < τ) :
    ∑ j : Fin n, ‖proc.field (s j) - proc.perturbedKrigingSamplePred s k τ j‖ ^ 2 =
      (∑ i : Fin n with i.1 < k,
          proc.sampleEigenvalues s i / (1 + proc.sampleEigenvalues s i / τ) ^ 2) +
        (∑ i : Fin n with k ≤ i.1,
          proc.sampleEigenvalues s i * (1 - proc.sampleEigenvalues s i / τ) ^ 2) := by
  have hpred_pc : ∀ j : Fin n,
      proc.perturbedKrigingSamplePred s k τ j =
        ∑ i : Fin n,
          (proc.sampleEigenvalues s i *
            (if i.1 < k then proc.sampleEigenvalues s i + τ else τ)⁻¹ *
            (proc.sampleEigenvector s i).ofLp j) • proc.principalComponent s i := by
    intro j
    rw [perturbedKrigingSamplePred]
    simp_rw [proc.sample_eq_sum_principalComponent s, Finset.smul_sum, smul_smul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [← Finset.sum_smul]
    congr 1
    simp only [Matrix.mul_apply, perturbedKrigingInvMatrix, Matrix.of_apply,
      Finset.sum_mul, Finset.mul_sum]
    have hswap : (∑ m : Fin n, ∑ c : Fin n, ∑ l : Fin n,
        proc.sampleCovMatrix s j c *
          ((if l.1 < k then proc.sampleEigenvalues s l + τ else τ)⁻¹ *
            (proc.sampleEigenvector s l).ofLp c * (proc.sampleEigenvector s l).ofLp m) *
          (proc.sampleEigenvector s i).ofLp m) =
        ∑ l : Fin n, ∑ m : Fin n, ∑ c : Fin n,
          proc.sampleCovMatrix s j c *
            ((if l.1 < k then proc.sampleEigenvalues s l + τ else τ)⁻¹ *
              (proc.sampleEigenvector s l).ofLp c * (proc.sampleEigenvector s l).ofLp m) *
            (proc.sampleEigenvector s i).ofLp m := by
      rw [Finset.sum_comm]
      have h1 : ∀ c : Fin n, (∑ m : Fin n, ∑ l : Fin n,
          proc.sampleCovMatrix s j c *
            ((if l.1 < k then proc.sampleEigenvalues s l + τ else τ)⁻¹ *
              (proc.sampleEigenvector s l).ofLp c * (proc.sampleEigenvector s l).ofLp m) *
            (proc.sampleEigenvector s i).ofLp m) =
          ∑ l : Fin n, ∑ m : Fin n,
            proc.sampleCovMatrix s j c *
              ((if l.1 < k then proc.sampleEigenvalues s l + τ else τ)⁻¹ *
                (proc.sampleEigenvector s l).ofLp c * (proc.sampleEigenvector s l).ofLp m) *
              (proc.sampleEigenvector s i).ofLp m := fun _ ↦ Finset.sum_comm
      simp_rw [h1]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
    rw [hswap, Finset.sum_eq_single i]
    · have hinner := proc.sum_eigenvector_coord_sq s i
      have hV_eig :
          ∑ c : Fin n, proc.sampleCovMatrix s j c * (proc.sampleEigenvector s i).ofLp c =
            proc.sampleEigenvalues s i * (proc.sampleEigenvector s i).ofLp j := by
        have hmv := congrFun (congrArg WithLp.ofLp
          (proc.toEuclideanLin_sampleCovMatrix_eigenvector s i)) j
        simpa [Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct] using hmv
      calc (∑ m : Fin n, ∑ c : Fin n,
              proc.sampleCovMatrix s j c *
                ((if i.1 < k then proc.sampleEigenvalues s i + τ else τ)⁻¹ *
                  (proc.sampleEigenvector s i).ofLp c * (proc.sampleEigenvector s i).ofLp m) *
                (proc.sampleEigenvector s i).ofLp m)
          = (∑ m : Fin n,
              (proc.sampleEigenvector s i).ofLp m * (proc.sampleEigenvector s i).ofLp m) *
              (if i.1 < k then proc.sampleEigenvalues s i + τ else τ)⁻¹ *
              (∑ c : Fin n, proc.sampleCovMatrix s j c * (proc.sampleEigenvector s i).ofLp c) := by
            rw [Finset.sum_mul, Finset.sum_mul]
            refine Finset.sum_congr rfl fun m _ ↦ ?_
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun c _ ↦ by ring
        _ = proc.sampleEigenvalues s i *
              (if i.1 < k then proc.sampleEigenvalues s i + τ else τ)⁻¹ *
              (proc.sampleEigenvector s i).ofLp j := by
            rw [hinner, one_mul, hV_eig]
            ring
    · intro l _ hli
      have horth : ∑ m : Fin n,
          (proc.sampleEigenvector s l).ofLp m * (proc.sampleEigenvector s i).ofLp m = 0 := by
        have h0 := (proc.orthonormal_sampleEigenvector s).inner_eq_zero hli
        rw [PiLp.inner_apply] at h0
        simpa [RCLike.inner_apply, conj_trivial, mul_comm] using h0
      calc (∑ m : Fin n, ∑ c : Fin n,
              proc.sampleCovMatrix s j c *
                ((if l.1 < k then proc.sampleEigenvalues s l + τ else τ)⁻¹ *
                  (proc.sampleEigenvector s l).ofLp c * (proc.sampleEigenvector s l).ofLp m) *
                (proc.sampleEigenvector s i).ofLp m)
          = (∑ m : Fin n,
              (proc.sampleEigenvector s l).ofLp m * (proc.sampleEigenvector s i).ofLp m) *
              (if l.1 < k then proc.sampleEigenvalues s l + τ else τ)⁻¹ *
              (∑ c : Fin n, proc.sampleCovMatrix s j c * (proc.sampleEigenvector s l).ofLp c) := by
            rw [Finset.sum_mul, Finset.sum_mul]
            refine Finset.sum_congr rfl fun m _ ↦ ?_
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun c _ ↦ by ring
        _ = 0 := by rw [horth, zero_mul, zero_mul]
    · intro hi_not
      exact (hi_not (Finset.mem_univ i)).elim
  have hdiff_pc : ∀ j : Fin n,
      proc.field (s j) - proc.perturbedKrigingSamplePred s k τ j =
        ∑ i : Fin n,
          ((1 - proc.sampleEigenvalues s i *
              (if i.1 < k then proc.sampleEigenvalues s i + τ else τ)⁻¹) *
            (proc.sampleEigenvector s i).ofLp j) • proc.principalComponent s i := by
    intro j
    rw [proc.sample_eq_sum_principalComponent s j, hpred_pc j, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [← sub_smul]
    congr 1
    ring
  simp_rw [hdiff_pc, ← real_inner_self_eq_norm_sq, sum_inner]
  rw [Finset.sum_comm]
  have hi_sum : ∀ i : Fin n,
      (∑ j : Fin n, ⟪((1 - proc.sampleEigenvalues s i *
            (if i.1 < k then proc.sampleEigenvalues s i + τ else τ)⁻¹) *
          (proc.sampleEigenvector s i).ofLp j) • proc.principalComponent s i,
        ∑ l : Fin n, ((1 - proc.sampleEigenvalues s l *
            (if l.1 < k then proc.sampleEigenvalues s l + τ else τ)⁻¹) *
          (proc.sampleEigenvector s l).ofLp j) • proc.principalComponent s l⟫_ℝ) =
      proc.sampleEigenvalues s i *
        (1 - proc.sampleEigenvalues s i *
          (if i.1 < k then proc.sampleEigenvalues s i + τ else τ)⁻¹) ^ 2 := by
    intro i
    have hterm : ∀ j : Fin n,
        ⟪((1 - proc.sampleEigenvalues s i *
              (if i.1 < k then proc.sampleEigenvalues s i + τ else τ)⁻¹) *
            (proc.sampleEigenvector s i).ofLp j) • proc.principalComponent s i,
          ∑ l : Fin n, ((1 - proc.sampleEigenvalues s l *
              (if l.1 < k then proc.sampleEigenvalues s l + τ else τ)⁻¹) *
            (proc.sampleEigenvector s l).ofLp j) • proc.principalComponent s l⟫_ℝ =
        proc.sampleEigenvalues s i *
          (1 - proc.sampleEigenvalues s i *
            (if i.1 < k then proc.sampleEigenvalues s i + τ else τ)⁻¹) ^ 2 *
          ((proc.sampleEigenvector s i).ofLp j * (proc.sampleEigenvector s i).ofLp j) := by
      intro j
      rw [inner_sum, Finset.sum_eq_single i]
      · rw [inner_smul_left, inner_smul_right, conj_trivial, proc.inner_principalComponent,
          ite_eq_left_iff.mpr fun h ↦ (h rfl).elim]
        ring
      · intro l _ hli
        rw [inner_smul_left, inner_smul_right, conj_trivial, proc.inner_principalComponent]
        simp [hli.symm]
      · intro hi_not
        exact (hi_not (Finset.mem_univ i)).elim
    simp_rw [hterm, ← Finset.mul_sum]
    rw [proc.sum_eigenvector_coord_sq s i, mul_one]
  simp_rw [hi_sum, ← Finset.sum_filter_add_sum_filter_not Finset.univ (fun i : Fin n ↦ i.1 < k)]
  congr 1
  · refine Finset.sum_congr rfl fun i hi ↦ ?_
    rw [ite_eq_left_iff.mpr fun h ↦ (h (Finset.mem_filter.mp hi).2).elim]
    have hlam_nn := proc.sampleEigenvalues_nonneg s i
    have h1 : 0 < proc.sampleEigenvalues s i + τ := by linarith
    have h2 : 0 < 1 + proc.sampleEigenvalues s i / τ := by positivity
    field_simp
    ring
  · have hnot_lt : (Finset.univ.filter fun i : Fin n ↦ ¬ i.1 < k) =
        Finset.univ.filter fun i : Fin n ↦ k ≤ i.1 := by
      ext i; simp [not_lt]
    rw [hnot_lt]
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    rw [ite_eq_right_iff.mpr fun h ↦ absurd h (not_lt.mpr (Finset.mem_filter.mp hi).2)]
    field_simp

/-- Strict monotonicity of the leading-$k$ perturbation error sum in $\tau > 0$ when at least one
leading eigenvalue is positive (`JRSSB.tex`, line 219). -/
theorem perturbedKriging_first_term_strictMono {n : ℕ} (s : Fin n → proc.domain) (k : ℕ)
    (hpos : ∃ i : Fin n, i.1 < k ∧ 0 < proc.sampleEigenvalues s i)
    {τ₁ τ₂ : ℝ} (hτ₁ : 0 < τ₁) (hτ₁₂ : τ₁ < τ₂) :
    (∑ i : Fin n with i.1 < k,
        proc.sampleEigenvalues s i / (1 + proc.sampleEigenvalues s i / τ₁) ^ 2) <
      ∑ i : Fin n with i.1 < k,
        proc.sampleEigenvalues s i / (1 + proc.sampleEigenvalues s i / τ₂) ^ 2 := by
  obtain ⟨i₀, hi₀_lt, hi₀_pos⟩ := hpos
  refine Finset.sum_lt_sum (fun i _ ↦ ?_)
    ⟨i₀, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi₀_lt⟩, ?_⟩
  · have hlam_nn := proc.sampleEigenvalues_nonneg s i
    have hτ₂ : 0 < τ₂ := lt_trans hτ₁ hτ₁₂
    have hd1 : 0 < 1 + proc.sampleEigenvalues s i / τ₁ := by positivity
    have hd2 : 0 < 1 + proc.sampleEigenvalues s i / τ₂ := by positivity
    have hdiv : proc.sampleEigenvalues s i / τ₂ ≤ proc.sampleEigenvalues s i / τ₁ :=
      div_le_div_of_nonneg_left hlam_nn hτ₁ hτ₁₂.le
    have hsq : (1 + proc.sampleEigenvalues s i / τ₂) ^ 2 ≤
        (1 + proc.sampleEigenvalues s i / τ₁) ^ 2 :=
      sq_le_sq.mpr (by rw [abs_of_pos hd2, abs_of_pos hd1]; linarith)
    exact div_le_div_of_nonneg_left hlam_nn (sq_pos_of_pos hd2) hsq
  · have hτ₂ : 0 < τ₂ := lt_trans hτ₁ hτ₁₂
    have hd1 : 0 < 1 + proc.sampleEigenvalues s i₀ / τ₁ := by positivity
    have hd2 : 0 < 1 + proc.sampleEigenvalues s i₀ / τ₂ := by positivity
    have hdiv : proc.sampleEigenvalues s i₀ / τ₂ < proc.sampleEigenvalues s i₀ / τ₁ :=
      div_lt_div_of_pos_left hi₀_pos hτ₁ hτ₁₂
    have hsq : (1 + proc.sampleEigenvalues s i₀ / τ₂) ^ 2 <
        (1 + proc.sampleEigenvalues s i₀ / τ₁) ^ 2 :=
      sq_lt_sq.mpr (by rw [abs_of_pos hd2, abs_of_pos hd1]; linarith)
    exact div_lt_div_of_pos_left hi₀_pos (sq_pos_of_pos hd2) hsq

/-- Antitonicity of the tail perturbation error sum for $0 < \tau_1 \le \tau_2 \le
\sum_{i \ge k} \lambda_{n,i}^3 / \sum_{i \ge k} \lambda_{n,i}^2$ (`JRSSB.tex`, line 219). -/
theorem perturbedKriging_second_term_antitone {n : ℕ} (s : Fin n → proc.domain) (k : ℕ)
    {τ₁ τ₂ : ℝ} (hτ₁ : 0 < τ₁) (hτ₁₂ : τ₁ ≤ τ₂)
    (hthr : τ₂ * (∑ i : Fin n with k ≤ i.1, proc.sampleEigenvalues s i ^ 2) ≤
      ∑ i : Fin n with k ≤ i.1, proc.sampleEigenvalues s i ^ 3) :
    (∑ i : Fin n with k ≤ i.1,
        proc.sampleEigenvalues s i * (1 - proc.sampleEigenvalues s i / τ₂) ^ 2) ≤
      ∑ i : Fin n with k ≤ i.1,
        proc.sampleEigenvalues s i * (1 - proc.sampleEigenvalues s i / τ₁) ^ 2 := by
  have hτ₂ : 0 < τ₂ := lt_of_lt_of_le hτ₁ hτ₁₂
  have hdiff_id : ∀ τ : ℝ, 0 < τ →
      (∑ i : Fin n with k ≤ i.1,
          proc.sampleEigenvalues s i * (1 - proc.sampleEigenvalues s i / τ) ^ 2) =
        (∑ i : Fin n with k ≤ i.1, proc.sampleEigenvalues s i) -
          (2 / τ) * (∑ i : Fin n with k ≤ i.1, proc.sampleEigenvalues s i ^ 2) +
          (1 / τ ^ 2) * (∑ i : Fin n with k ≤ i.1, proc.sampleEigenvalues s i ^ 3) := by
    intro τ hτ
    have hexp : ∀ i : Fin n,
        proc.sampleEigenvalues s i * (1 - proc.sampleEigenvalues s i / τ) ^ 2 =
          proc.sampleEigenvalues s i -
            (2 / τ) * proc.sampleEigenvalues s i ^ 2 +
            (1 / τ ^ 2) * proc.sampleEigenvalues s i ^ 3 := fun i ↦ by
      field_simp
      ring
    simp_rw [hexp, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
  rw [hdiff_id τ₂ hτ₂, hdiff_id τ₁ hτ₁]
  set S2 := ∑ i : Fin n with k ≤ i.1, proc.sampleEigenvalues s i ^ 2
  set S3 := ∑ i : Fin n with k ≤ i.1, proc.sampleEigenvalues s i ^ 3
  have hS2_nn : 0 ≤ S2 := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have hdiff_factor :
      ((∑ i : Fin n with k ≤ i.1, proc.sampleEigenvalues s i) - (2 / τ₁) * S2 + (1 / τ₁ ^ 2) * S3) -
      ((∑ i : Fin n with k ≤ i.1, proc.sampleEigenvalues s i) - (2 / τ₂) * S2 + (1 / τ₂ ^ 2) * S3) =
      (τ₂ - τ₁) * ((τ₁ + τ₂) * S3 - 2 * τ₁ * τ₂ * S2) / (τ₁ ^ 2 * τ₂ ^ 2) := by
    field_simp
    ring
  have hnum_nn : 0 ≤ (τ₂ - τ₁) * ((τ₁ + τ₂) * S3 - 2 * τ₁ * τ₂ * S2) := by
    refine mul_nonneg (sub_nonneg.mpr hτ₁₂) ?_
    have h1 : 2 * τ₁ * τ₂ * S2 ≤ (τ₁ + τ₂) * (τ₂ * S2) := by
      have hsq : 0 ≤ (τ₂ - τ₁) * τ₂ * S2 :=
        mul_nonneg (mul_nonneg (sub_nonneg.mpr hτ₁₂) hτ₂.le) hS2_nn
      linarith
    have h2 : (τ₁ + τ₂) * (τ₂ * S2) ≤ (τ₁ + τ₂) * S3 :=
      mul_le_mul_of_nonneg_left hthr (by linarith)
    linarith
  have hquot_nn : 0 ≤ (τ₂ - τ₁) * ((τ₁ + τ₂) * S3 - 2 * τ₁ * τ₂ * S2) / (τ₁ ^ 2 * τ₂ ^ 2) :=
    div_nonneg hnum_nn (by positivity)
  linarith

end CenteredSpatialProcess

end Papers.arxiv_2311_03201
