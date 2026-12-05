module

/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Shahab Asoodeh and Mario Diaz,
"Privacy Loss of Noisy Stochastic Gradient Descent Might Converge Even for Non-Convex Losses",
arXiv:2305.09903 (v1), https://arxiv.org/abs/2305.09903.
Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4;
no endorsement by the original authors is implied. See Papers/arxiv-2305.09903/README.md.
-/

public import Papers.arxiv_2305_09903.GaussianContraction
public import Papers.arxiv_2305_09903.HockeyStick

/-!
# Contraction Coefficient of Gaussian Kernels and Convergent Privacy Loss of Projected DP-SGD

This module formalizes Proposition 1 (the closed-form contraction coefficient of input-constrained
Gaussian Markov kernels), Section III.A (Propositions 2 and 3, Theorems 1 and 2, and the Main
Theorem establishing exponentially convergent $(\varepsilon, \delta)$-differential privacy bounds
for projected DP-SGD under Poisson sampling and sampling without replacement without convexity or
smoothness assumptions), and the Appendix A $(\varepsilon, \delta)$-conversion corollaries of
arXiv:2305.09903 (*Privacy Loss of Noisy Stochastic Gradient Descent Might Converge Even for
Non-Convex Losses* by Shahab Asoodeh and Mario Diaz):

1. **Proposition 1 (`\label{Proposition:ContractionCoefficientGaussianKernel}`, lines 180–194)**:
   exact hockey-stick divergence between $d$-dimensional isotropic Gaussian kernels
   `hockeyStickDiv_gaussianKernel`, pairwise and measure-level contraction coefficients of the
   $W$-constrained Gaussian kernel (`pairwiseContractionCoeff_gaussianKernel`,
   `contractionCoeff_gaussianKernel`: $\eta_\varepsilon(\mathsf{K}_{\mathrm{G}}^\sigma) =
   \theta_\varepsilon(\mathrm{dia}(W) / \sigma)$), and input-constrained Gaussian strong
   data-processing inequalities (`hockeyStickDiv_gaussianKernel_comp_le`,
   `hockeyStickDiv_gaussianKernel_map_le_of_eq`, `hockeyStickDiv_gaussianKernel_map_le`).
2. **Projected DP-SGD under Poisson Sampling (Section III.A.1, lines 271–300, proof lines
   526–564)**:
   Poisson sub-sampling weights `poissonBatchWeight` and combinatorial partition sums
   (`sum_poissonBatchWeight_notMem_eq`, `sum_poissonBatchWeight_mem_eq`,
   `sum_poissonBatchWeight_eq_one`), the Poisson sub-sampling operator `poissonSubsamplingOp`
   (Eq. (13)), the projected DP-SGD 1-step transition operator `projectedPoissonStepOp`,
   Proposition 2 (`hockeyStickDiv_projectedPoissonStepOp_le`), the $T$-step distribution trajectory
   `projectedPoissonIterates`, and Theorem 1 (`hockeyStickDiv_projectedPoissonIterates_le`,
   `isDifferentiallyPrivate_projectedPoissonIterates`,
   `isDifferentiallyPrivate_projectedPoissonIterates_asymptotic`).
3. **Projected DP-SGD under Sampling Without Replacement (Section III.A.2, lines 302–332, proof
   lines 566–609) and Appendix A Conversion Corollaries**:
   the fixed-size batch family `swrBatchFinset` and combinatorial counts
   (`card_swrBatchFinset`, `card_swrBatchFinset_filter_notMem`, `card_swrBatchFinset_filter_mem`),
   the sampling-without-replacement sub-sampling operator `swrSubsamplingOp` (Eq. (15)) and
   projected DP-SGD step operator `projectedSWRStepOp`, Proposition 3
   (`hockeyStickDiv_projectedSWRStepOp_le`), the $T$-step trajectory `projectedSWRIterates`,
   Theorem 2 and the Main Theorem (`hockeyStickDiv_projectedSWRIterates_le`,
   `isDifferentiallyPrivate_projectedSWRIterates`,
   `isDifferentiallyPrivate_projectedSWRIterates_asymptotic`), and the Appendix A
   $(\varepsilon, \delta)$-conversion corollaries
   (`isDifferentiallyPrivate_projectedPoissonIterates_of_theta_eq`,
   `isDifferentiallyPrivate_projectedPoissonIterates_epsQuantileUpperBound`,
   `isDifferentiallyPrivate_projectedSWRIterates_of_theta_eq`,
   `isDifferentiallyPrivate_projectedSWRIterates_epsQuantileUpperBound`).

## Main declarations

- `Papers.«arxiv-2305.09903».hockeyStickDiv_gaussianKernel`,
  `Papers.«arxiv-2305.09903».pairwiseContractionCoeff_gaussianKernel`,
  `Papers.«arxiv-2305.09903».contractionCoeff_gaussianKernel`,
  `Papers.«arxiv-2305.09903».hockeyStickDiv_gaussianKernel_comp_le`,
  `Papers.«arxiv-2305.09903».hockeyStickDiv_gaussianKernel_map_le_of_eq`,
  `Papers.«arxiv-2305.09903».hockeyStickDiv_gaussianKernel_map_le`.
- `Papers.«arxiv-2305.09903».poissonBatchWeight`,
  `Papers.«arxiv-2305.09903».poissonSubsamplingOp`,
  `Papers.«arxiv-2305.09903».projectedPoissonStepOp`,
  `Papers.«arxiv-2305.09903».hockeyStickDiv_projectedPoissonStepOp_le`,
  `Papers.«arxiv-2305.09903».projectedPoissonIterates`,
  `Papers.«arxiv-2305.09903».hockeyStickDiv_projectedPoissonIterates_le`,
  `Papers.«arxiv-2305.09903».isDifferentiallyPrivate_projectedPoissonIterates`,
  `Papers.«arxiv-2305.09903».isDifferentiallyPrivate_projectedPoissonIterates_asymptotic`.
- `Papers.«arxiv-2305.09903».swrBatchFinset`,
  `Papers.«arxiv-2305.09903».swrSubsamplingOp`,
  `Papers.«arxiv-2305.09903».projectedSWRStepOp`,
  `Papers.«arxiv-2305.09903».hockeyStickDiv_projectedSWRStepOp_le`,
  `Papers.«arxiv-2305.09903».projectedSWRIterates`,
  `Papers.«arxiv-2305.09903».hockeyStickDiv_projectedSWRIterates_le`,
  `Papers.«arxiv-2305.09903».isDifferentiallyPrivate_projectedSWRIterates`,
  `Papers.«arxiv-2305.09903».isDifferentiallyPrivate_projectedSWRIterates_asymptotic`.
- `Papers.«arxiv-2305.09903».isDifferentiallyPrivate_projectedPoissonIterates_of_theta_eq`,
  `Papers.«arxiv-2305.09903».isDifferentiallyPrivate_projectedPoissonIterates_epsQuantileUpperBound`
  `Papers.«arxiv-2305.09903».isDifferentiallyPrivate_projectedSWRIterates_of_theta_eq`,
  `Papers.«arxiv-2305.09903».isDifferentiallyPrivate_projectedSWRIterates_epsQuantileUpperBound`.

## Source correspondence

`arXiv.tex`:
- Proposition 1 `\label{Proposition:ContractionCoefficientGaussianKernel}` (lines 180–194):
  `hockeyStickDiv_gaussianKernel`, `pairwiseContractionCoeff_gaussianKernel`,
  `contractionCoeff_gaussianKernel`, `hockeyStickDiv_gaussianKernel_comp_le`.
- Section III.A.1, Eq. (13) `\label{eq:DefPsiPoissonSampling}`, Proposition 2
  `\label{Proposition:CoupledNonlinearDPIProjectedPoisson}` (Eq. (14)), and Theorem 1
  `\label{Thm:DP_SGD_Poisson}` (lines 271–300, proof lines 526–564):
  `poissonBatchWeight`, `poissonSubsamplingOp`, `projectedPoissonStepOp`,
  `hockeyStickDiv_projectedPoissonStepOp_le`, `projectedPoissonIterates`,
  `hockeyStickDiv_projectedPoissonIterates_le`, `isDifferentiallyPrivate_projectedPoissonIterates`.
- Section III.A.2, Eq. (15) `\label{eq:DefPsiSampleWithoutReplacement}`, Proposition 3
  `\label{Proposition:CoupledNonlinearDPIProjectedSWR}`, Theorem 2
  `\label{Thm:DP_SGD_Replacement}`, and Main Theorem `\label{Them_informal}` (Eq. (5), lines
  101–111, 302–332, proof lines 566–609):
  `swrBatchFinset`, `swrSubsamplingOp`, `projectedSWRStepOp`,
  `hockeyStickDiv_projectedSWRStepOp_le`, `projectedSWRIterates`,
  `hockeyStickDiv_projectedSWRIterates_le`, `isDifferentiallyPrivate_projectedSWRIterates`.
- Appendix A `\label{Appendix:ConversionPrivacyLossBounds}` (Eqs. (22)–(23), `\label{eq:eps_UB1}`
  and `\label{eq:eps_UB2}`, lines 458–485):
  `isDifferentiallyPrivate_projectedPoissonIterates_of_theta_eq`,
  `isDifferentiallyPrivate_projectedPoissonIterates_epsQuantileUpperBound`,
  `isDifferentiallyPrivate_projectedSWRIterates_of_theta_eq`,
  `isDifferentiallyPrivate_projectedSWRIterates_epsQuantileUpperBound`.
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology ENNReal NNReal BigOperators

namespace Papers.arxiv_2305_09903

/-! ### 1. Proposition 1: Contraction Coefficient of Input-Constrained Gaussian Kernels -/

/-- Exact hockey-stick divergence between two $d$-dimensional isotropic Gaussian kernels
$\mathsf{K}_{\mathrm{G}}^\sigma(x_1) = \mathcal{N}(x_1, \sigma^2 \mathbf{I}_d)$ and
$\mathsf{K}_{\mathrm{G}}^\sigma(x_2) = \mathcal{N}(x_2, \sigma^2 \mathbf{I}_d)$ for $\sigma > 0$
and $\varepsilon \ge 0$ (Proposition 1):
$$\mathsf{E}_\varepsilon(\mathsf{K}_{\mathrm{G}}^\sigma(x_1) \Vert
  \mathsf{K}_{\mathrm{G}}^\sigma(x_2)) =
  \theta_\varepsilon\!\left(\frac{\|x_1 - x_2\|}{\sigma}\right).$$ -/
theorem hockeyStickDiv_gaussianKernel {d : ℕ} {σ ε : ℝ} (hσ : 0 < σ) (hε : 0 ≤ ε)
    (x₁ x₂ : EuclideanSpace ℝ (Fin d)) :
    hockeyStickDiv ε (gaussianKernel d σ x₁) (gaussianKernel d σ x₂) =
      theta ε (‖x₁ - x₂‖ / σ) := by
  refine le_antisymm ?_ ?_
  · rw [hockeyStickDiv_le_iff ε _ _ (theta_nonneg hε (div_nonneg (norm_nonneg _) hσ.le))]
    intro A hA
    exact gaussianKernel_sub_exp_mul_le_theta hσ ε hε x₁ x₂ hA
  · by_cases h : x₁ = x₂
    · subst h
      simp [hockeyStickDiv_self_of_nonneg hε]
    · obtain ⟨A, hA, hA_eq⟩ :=
        exists_measurableSet_gaussianKernel_sub_exp_mul_eq_theta hσ ε hε x₁ x₂ h
      rw [← hA_eq]
      exact sub_exp_mul_le_hockeyStickDiv ε (gaussianKernel d σ x₁) (gaussianKernel d σ x₂) hA

/-- **Proposition 1 (`\label{Proposition:ContractionCoefficientGaussianKernel}`, pairwise form,
lines 185–193)**: for $\sigma > 0$, $\varepsilon \ge 0$, and any bounded domain
$W \subseteq \mathbb{R}^d$,
$$\sup_{x_1, x_2 \in W}
  \mathsf{E}_\varepsilon(\mathsf{K}_{\mathrm{G}}^\sigma(x_1) \Vert
    \mathsf{K}_{\mathrm{G}}^\sigma(x_2)) =
  \theta_\varepsilon\!\left(\frac{\mathrm{dia}(W)}{\sigma}\right).$$ -/
theorem pairwiseContractionCoeff_gaussianKernel {d : ℕ} {σ ε : ℝ} (hσ : 0 < σ) (hε : 0 ≤ ε)
    {W : Set (EuclideanSpace ℝ (Fin d))} (hW : Bornology.IsBounded W) :
    pairwiseContractionCoeff ε W (gaussianKernel d σ) = theta ε (Metric.diam W / σ) := by
  have h_diam_nonneg : 0 ≤ Metric.diam W := Metric.diam_nonneg
  have h_theta_nonneg : 0 ≤ theta ε (Metric.diam W / σ) :=
    theta_nonneg hε (div_nonneg h_diam_nonneg hσ.le)
  refine le_antisymm ?_ ?_
  · rw [pairwiseContractionCoeff_def]
    refine Real.iSup_le (fun w₁ ↦ Real.iSup_le (fun hw₁ ↦ Real.iSup_le (fun w₂ ↦
      Real.iSup_le (fun hw₂ ↦ ?_) h_theta_nonneg) h_theta_nonneg) h_theta_nonneg) h_theta_nonneg
    rw [hockeyStickDiv_gaussianKernel hσ hε w₁ w₂]
    have h_dist : ‖w₁ - w₂‖ ≤ Metric.diam W := by
      rw [← dist_eq_norm]
      exact Metric.dist_le_diam_of_mem hW hw₁ hw₂
    exact monotoneOn_theta_Ici hε
      (mem_Ici.mpr (div_nonneg (norm_nonneg _) hσ.le))
      (mem_Ici.mpr (div_nonneg h_diam_nonneg hσ.le))
      (div_le_div_of_nonneg_right h_dist hσ.le)
  · set c := pairwiseContractionCoeff ε W (gaussianKernel d σ)
    have hc_nonneg : 0 ≤ c := pairwiseContractionCoeff_nonneg ε W (gaussianKernel d σ)
    by_contra! h_lt
    have hD_pos : 0 < Metric.diam W := by
      by_contra! hD_le
      have hD_zero : Metric.diam W = 0 := le_antisymm hD_le h_diam_nonneg
      rw [hD_zero, zero_div, theta_zero_right] at h_lt
      exact not_lt_of_ge hc_nonneg h_lt
    have hr_pos : 0 < Metric.diam W / σ := div_pos hD_pos hσ
    have h_cont : ContinuousAt (fun D : ℝ ↦ theta ε (D / σ)) (Metric.diam W) :=
      ContinuousAt.comp (g := theta ε) (f := fun D : ℝ ↦ D / σ)
        (hasDerivAt_theta_right ε hr_pos).continuousAt (continuousAt_id.div_const σ)
    rw [Metric.continuousAt_iff] at h_cont
    obtain ⟨δ, hδ_pos, hδ⟩ :=
      h_cont (theta ε (Metric.diam W / σ) - c) (sub_pos.mpr h_lt)
    set D' : ℝ := max 0 (Metric.diam W - δ / 2)
    have hD'_nonneg : 0 ≤ D' := le_max_left 0 _
    have hD'_lt : D' < Metric.diam W := max_lt hD_pos (by linarith)
    have hD'_dist : dist D' (Metric.diam W) < δ := by
      rw [Real.dist_eq, abs_of_neg (sub_neg.mpr hD'_lt), neg_sub]
      have h_le : Metric.diam W - D' ≤ δ / 2 := by
        have h1 : Metric.diam W - δ / 2 ≤ D' := le_max_right 0 _
        linarith
      linarith
    have h_theta_D' : c < theta ε (D' / σ) := by
      have h_ball := hδ hD'_dist
      rw [Real.dist_eq] at h_ball
      linarith [(abs_lt.mp h_ball).1]
    have h_forall_dist : ∀ w₁ ∈ W, ∀ w₂ ∈ W, dist w₁ w₂ ≤ D' := by
      intro w₁ hw₁ w₂ hw₂
      have h_le_c : theta ε (dist w₁ w₂ / σ) ≤ c := by
        rw [dist_eq_norm, ← hockeyStickDiv_gaussianKernel hσ hε w₁ w₂]
        exact hockeyStickDiv_apply_le_pairwiseContractionCoeff ε W (gaussianKernel d σ) hw₁ hw₂
      have h_lt_D' : theta ε (dist w₁ w₂ / σ) < theta ε (D' / σ) :=
        h_le_c.trans_lt h_theta_D'
      by_contra! h_gt
      have h_ge : theta ε (D' / σ) ≤ theta ε (dist w₁ w₂ / σ) :=
        monotoneOn_theta_Ici hε
          (mem_Ici.mpr (div_nonneg hD'_nonneg hσ.le))
          (mem_Ici.mpr (div_nonneg dist_nonneg hσ.le))
          (div_le_div_of_nonneg_right h_gt.le hσ.le)
      exact not_lt_of_ge h_ge h_lt_D'
    have h_diam_le : Metric.diam W ≤ D' :=
      Metric.diam_le_of_forall_dist_le hD'_nonneg h_forall_dist
    exact not_lt_of_ge h_diam_le hD'_lt

/-- **Proposition 1 (`\label{Proposition:ContractionCoefficientGaussianKernel}`, lines 185–193)**:
for any measurable bounded domain $W \subseteq \mathbb{R}^d$, $\sigma > 0$, and
$\varepsilon \ge 0$, the hockey-stick contraction coefficient of the $W$-constrained Gaussian
kernel $\mathsf{K}_{\mathrm{G}}^\sigma$ is
$$\eta_\varepsilon(\mathsf{K}_{\mathrm{G}}^\sigma) =
  \theta_\varepsilon\!\left(\frac{\mathrm{dia}(W)}{\sigma}\right).$$ -/
theorem contractionCoeff_gaussianKernel {d : ℕ} {σ ε : ℝ} (hσ : 0 < σ) (hε : 0 ≤ ε)
    {W : Set (EuclideanSpace ℝ (Fin d))} (hW_meas : MeasurableSet W)
    (hW : Bornology.IsBounded W) :
    contractionCoeff ε W (gaussianKernel d σ) = theta ε (Metric.diam W / σ) := by
  rw [contractionCoeff_eq_pairwiseContractionCoeff hε hW_meas,
    pairwiseContractionCoeff_gaussianKernel hσ hε hW]

/-- Strong data-processing inequality for `gaussianKernel d σ` across two probability measures
$\mu, \nu$ supported on sets $S_1, S_2 \subseteq \mathbb{R}^d$ with pairwise distance at
most $D \ge 0$:
$$\mathsf{E}_\varepsilon(\mathsf{K}_{\mathrm{G}}^\sigma \mu \Vert
  \mathsf{K}_{\mathrm{G}}^\sigma \nu) \le
  \theta_\varepsilon\!\left(\frac{D}{\sigma}\right) \mathsf{E}_\varepsilon(\mu \Vert \nu).$$ -/
theorem hockeyStickDiv_gaussianKernel_comp_le {d : ℕ} {σ ε D : ℝ}
    (hσ : 0 < σ) (hε : 0 ≤ ε) (hD : 0 ≤ D)
    {S₁ S₂ : Set (EuclideanSpace ℝ (Fin d))}
    (μ ν : Measure (EuclideanSpace ℝ (Fin d)))
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hμ : μ S₁ᶜ = 0) (hν : ν S₂ᶜ = 0)
    (hdist : ∀ u₁ ∈ S₁, ∀ u₂ ∈ S₂, ‖u₁ - u₂‖ ≤ D) :
    hockeyStickDiv ε (gaussianKernel d σ ∘ₘ μ) (gaussianKernel d σ ∘ₘ ν) ≤
      theta ε (D / σ) * hockeyStickDiv ε μ ν := by
  refine hockeyStickDiv_comp_le_of_pairwise_le hε μ ν hμ hν (gaussianKernel d σ)
    (theta_nonneg hε (div_nonneg hD hσ.le)) fun u₁ hu₁ u₂ hu₂ ↦ ?_
  rw [hockeyStickDiv_gaussianKernel hσ hε u₁ u₂]
  exact monotoneOn_theta_Ici hε
    (mem_Ici.mpr (div_nonneg (norm_nonneg _) hσ.le))
    (mem_Ici.mpr (div_nonneg hD hσ.le))
    (div_le_div_of_nonneg_right (hdist u₁ hu₁ u₂ hu₂) hσ.le)

/-- Pullback strong data-processing inequality for `gaussianKernel d σ` along a common measurable
update map $f : \mathbb{R}^d \to \mathbb{R}^d$ with $\|f(w_1) - f(w_2)\| \le D$ for all
$w_1 \in S_1, w_2 \in S_2$ (Appendix B, lines 544, 557, 584, 596):
$$\mathsf{E}_\varepsilon(\mathsf{K}_{\mathrm{G}}^\sigma(f_* \mu) \Vert
  \mathsf{K}_{\mathrm{G}}^\sigma(f_* \nu)) \le
  \theta_\varepsilon\!\left(\frac{D}{\sigma}\right) \mathsf{E}_\varepsilon(\mu \Vert \nu).$$ -/
theorem hockeyStickDiv_gaussianKernel_map_le_of_eq {d : ℕ} {σ ε D : ℝ}
    (hσ : 0 < σ) (hε : 0 ≤ ε) (hD : 0 ≤ D)
    {S₁ S₂ : Set (EuclideanSpace ℝ (Fin d))}
    (μ ν : Measure (EuclideanSpace ℝ (Fin d)))
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hμ : μ S₁ᶜ = 0) (hν : ν S₂ᶜ = 0)
    {f : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)} (hf : Measurable f)
    (hdist : ∀ w₁ ∈ S₁, ∀ w₂ ∈ S₂, ‖f w₁ - f w₂‖ ≤ D) :
    hockeyStickDiv ε (gaussianKernel d σ ∘ₘ (μ.map f))
      (gaussianKernel d σ ∘ₘ (ν.map f)) ≤
      theta ε (D / σ) * hockeyStickDiv ε μ ν := by
  have hmap₁ : gaussianKernel d σ ∘ₘ (μ.map f) =
      (Kernel.comap (gaussianKernel d σ) f hf) ∘ₘ μ :=
    Measure.bind_map hf.aemeasurable (gaussianKernel d σ).aemeasurable
  have hmap₂ : gaussianKernel d σ ∘ₘ (ν.map f) =
      (Kernel.comap (gaussianKernel d σ) f hf) ∘ₘ ν :=
    Measure.bind_map hf.aemeasurable (gaussianKernel d σ).aemeasurable
  rw [hmap₁, hmap₂]
  refine hockeyStickDiv_comp_le_of_pairwise_le hε μ ν hμ hν
    (Kernel.comap (gaussianKernel d σ) f hf)
    (theta_nonneg hε (div_nonneg hD hσ.le)) fun w₁ hw₁ w₂ hw₂ ↦ ?_
  rw [Kernel.comap_apply, Kernel.comap_apply, hockeyStickDiv_gaussianKernel hσ hε]
  exact monotoneOn_theta_Ici hε
    (mem_Ici.mpr (div_nonneg (norm_nonneg _) hσ.le))
    (mem_Ici.mpr (div_nonneg hD hσ.le))
    (div_le_div_of_nonneg_right (hdist w₁ hw₁ w₂ hw₂) hσ.le)

/-- Pullback hockey-stick upper bound for `gaussianKernel d σ` along two distinct measurable update
maps $f_1, f_2 : \mathbb{R}^d \to \mathbb{R}^d$ satisfying $\|f_1(w_1) - f_2(w_2)\| \le D$ for all
$w_1 \in S_1, w_2 \in S_2$ (Appendix B, lines 544, 564, 584, 603):
$$\mathsf{E}_\varepsilon(\mathsf{K}_{\mathrm{G}}^\sigma((f_1)_* \mu) \Vert
  \mathsf{K}_{\mathrm{G}}^\sigma((f_2)_* \nu)) \le
  \theta_\varepsilon\!\left(\frac{D}{\sigma}\right).$$ -/
theorem hockeyStickDiv_gaussianKernel_map_le {d : ℕ} {σ ε D : ℝ}
    (hσ : 0 < σ) (hε : 0 ≤ ε) (hD : 0 ≤ D)
    {S₁ S₂ : Set (EuclideanSpace ℝ (Fin d))}
    (μ ν : Measure (EuclideanSpace ℝ (Fin d)))
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hμ : μ S₁ᶜ = 0) (hν : ν S₂ᶜ = 0)
    {f₁ f₂ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hf₁ : Measurable f₁) (hf₂ : Measurable f₂)
    (hdist : ∀ w₁ ∈ S₁, ∀ w₂ ∈ S₂, ‖f₁ w₁ - f₂ w₂‖ ≤ D) :
    hockeyStickDiv ε (gaussianKernel d σ ∘ₘ (μ.map f₁))
      (gaussianKernel d σ ∘ₘ (ν.map f₂)) ≤
      theta ε (D / σ) := by
  set θ := theta ε (D / σ)
  have hθ : 0 ≤ θ := theta_nonneg hε (div_nonneg hD hσ.le)
  rw [hockeyStickDiv_le_iff ε _ _ hθ]
  intro A hA
  have hbind₁ : (gaussianKernel d σ ∘ₘ (μ.map f₁)) A =
      ∫⁻ w₁, gaussianKernel d σ (f₁ w₁) A ∂μ := by
    rw [Measure.bind_map hf₁.aemeasurable (gaussianKernel d σ).aemeasurable,
      Measure.bind_apply hA (by fun_prop)]
  have hbind₂ : (gaussianKernel d σ ∘ₘ (ν.map f₂)) A =
      ∫⁻ w₂, gaussianKernel d σ (f₂ w₂) A ∂ν := by
    rw [Measure.bind_map hf₂.aemeasurable (gaussianKernel d σ).aemeasurable,
      Measure.bind_apply hA (by fun_prop)]
  have h_step1 : ∀ w₂ ∈ S₂,
      (gaussianKernel d σ ∘ₘ (μ.map f₁)) A ≤
        ENNReal.ofReal θ + ENNReal.ofReal (Real.exp ε) * gaussianKernel d σ (f₂ w₂) A := by
    intro w₂ hw₂
    rw [hbind₁]
    have hae₁ : ∀ᵐ w₁ ∂μ, w₁ ∈ S₁ := ae_iff.mpr hμ
    have hae_le : ∀ᵐ w₁ ∂μ,
        gaussianKernel d σ (f₁ w₁) A ≤
          ENNReal.ofReal θ + ENNReal.ofReal (Real.exp ε) * gaussianKernel d σ (f₂ w₂) A := by
      filter_upwards [hae₁] with w₁ hw₁
      have h_pair : (gaussianKernel d σ (f₁ w₁)).real A -
          Real.exp ε * (gaussianKernel d σ (f₂ w₂)).real A ≤ θ := by
        refine (gaussianKernel_sub_exp_mul_le_theta hσ ε hε (f₁ w₁) (f₂ w₂) hA).trans ?_
        exact monotoneOn_theta_Ici hε
          (mem_Ici.mpr (div_nonneg (norm_nonneg _) hσ.le))
          (mem_Ici.mpr (div_nonneg hD hσ.le))
          (div_le_div_of_nonneg_right (hdist w₁ hw₁ w₂ hw₂) hσ.le)
      have h_real : (gaussianKernel d σ (f₁ w₁)).real A ≤
          θ + Real.exp ε * (gaussianKernel d σ (f₂ w₂)).real A := by linarith
      have h_ofReal := ENNReal.ofReal_le_ofReal h_real
      rwa [ofReal_measureReal,
        ENNReal.ofReal_add hθ (mul_nonneg (Real.exp_nonneg ε) measureReal_nonneg),
        ENNReal.ofReal_mul (Real.exp_nonneg ε), ofReal_measureReal] at h_ofReal
    calc
      ∫⁻ w₁, gaussianKernel d σ (f₁ w₁) A ∂μ ≤
          ∫⁻ _w₁, (ENNReal.ofReal θ +
            ENNReal.ofReal (Real.exp ε) * gaussianKernel d σ (f₂ w₂) A) ∂μ :=
        lintegral_mono_ae hae_le
      _ = ENNReal.ofReal θ + ENNReal.ofReal (Real.exp ε) * gaussianKernel d σ (f₂ w₂) A := by
        rw [lintegral_const, measure_univ, mul_one]
  have hae₂ : ∀ᵐ w₂ ∂ν, w₂ ∈ S₂ := ae_iff.mpr hν
  have hae_le₂ : ∀ᵐ w₂ ∂ν,
      (gaussianKernel d σ ∘ₘ (μ.map f₁)) A ≤
        ENNReal.ofReal θ + ENNReal.ofReal (Real.exp ε) * gaussianKernel d σ (f₂ w₂) A := by
    filter_upwards [hae₂] with w₂ hw₂ using h_step1 w₂ hw₂
  have h_meas_f₂ : Measurable (fun w₂ ↦ gaussianKernel d σ (f₂ w₂) A) :=
    ((gaussianKernel d σ).measurable_coe hA).comp hf₂
  have h_step2 :
      (gaussianKernel d σ ∘ₘ (μ.map f₁)) A ≤
        ENNReal.ofReal θ +
          ENNReal.ofReal (Real.exp ε) * (gaussianKernel d σ ∘ₘ (ν.map f₂)) A := by
    calc
      (gaussianKernel d σ ∘ₘ (μ.map f₁)) A =
          ∫⁻ _w₂, (gaussianKernel d σ ∘ₘ (μ.map f₁)) A ∂ν := by
        rw [lintegral_const, measure_univ, mul_one]
      _ ≤ ∫⁻ w₂, (ENNReal.ofReal θ +
            ENNReal.ofReal (Real.exp ε) * gaussianKernel d σ (f₂ w₂) A) ∂ν :=
        lintegral_mono_ae hae_le₂
      _ = ENNReal.ofReal θ +
            ENNReal.ofReal (Real.exp ε) * (gaussianKernel d σ ∘ₘ (ν.map f₂)) A := by
        rw [lintegral_add_left measurable_const, lintegral_const, measure_univ, mul_one,
          lintegral_const_mul _ h_meas_f₂, ← hbind₂]
  have h_top : ENNReal.ofReal θ +
      ENNReal.ofReal (Real.exp ε) * (gaussianKernel d σ ∘ₘ (ν.map f₂)) A ≠ ⊤ :=
    ENNReal.add_ne_top.mpr ⟨ENNReal.ofReal_ne_top,
      ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top _ A)⟩
  have h_real2 := ENNReal.toReal_mono h_top h_step2
  rw [ENNReal.toReal_add ENNReal.ofReal_ne_top
      (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top _ A)),
    ENNReal.toReal_ofReal hθ, ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (Real.exp_nonneg ε)] at h_real2
  change (gaussianKernel d σ ∘ₘ (μ.map f₁)).real A ≤
    θ + Real.exp ε * (gaussianKernel d σ ∘ₘ (ν.map f₂)).real A at h_real2
  linarith

/-! ### 2. Projected DP-SGD under Poisson Sampling (Section III.A.1) -/

/-- Poisson sub-sampling batch weight $p^{|B|} (1 - p)^{n - |B|}$ for a batch
$B \subseteq \{0, \ldots, n - 1\}$
(Section III.A.1, Eq. (13), `\label{eq:DefPsiPoissonSampling}`). -/
def poissonBatchWeight (n : ℕ) (p : ℝ) (B : Finset (Fin n)) : ℝ :=
  p ^ B.card * (1 - p) ^ (n - B.card)

/-- Defining formula for `poissonBatchWeight`. -/
theorem poissonBatchWeight_def (n : ℕ) (p : ℝ) (B : Finset (Fin n)) :
    poissonBatchWeight n p B = p ^ B.card * (1 - p) ^ (n - B.card) :=
  rfl

/-- For $p \in [0, 1]$, `poissonBatchWeight n p B ≥ 0`. -/
theorem poissonBatchWeight_nonneg {n : ℕ} {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (B : Finset (Fin n)) :
    0 ≤ poissonBatchWeight n p B :=
  mul_nonneg (pow_nonneg hp0 _) (pow_nonneg (sub_nonneg.mpr hp1) _)

/-- The total sum of `poissonBatchWeight n p B` over all subsets $B \subseteq \mathrm{Fin}\,n$ is
$1$. -/
theorem sum_poissonBatchWeight_eq_one (n : ℕ) (p : ℝ) :
    (∑ B : Finset (Fin n), poissonBatchWeight n p B) = 1 := by
  have h_pow : (Finset.univ : Finset (Finset (Fin n))) =
      (Finset.univ : Finset (Fin n)).powerset := by
    ext B
    simp
  rw [h_pow]
  have h_card := Finset.sum_powerset_apply_card
    (f := fun k : ℕ ↦ p ^ k * (1 - p) ^ (n - k)) (x := (Finset.univ : Finset (Fin n)))
  simp only [Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at h_card
  change (∑ B ∈ (Finset.univ : Finset (Fin n)).powerset,
    p ^ B.card * (1 - p) ^ (n - B.card)) = 1
  rw [h_card]
  have h_binom := (add_pow p (1 - p) n).symm
  calc
    (∑ m ∈ Finset.range (n + 1), (n.choose m : ℝ) * (p ^ m * (1 - p) ^ (n - m))) =
        ∑ m ∈ Finset.range (n + 1), p ^ m * (1 - p) ^ (n - m) * (n.choose m : ℝ) :=
      Finset.sum_congr rfl fun m _ ↦ by ring
    _ = (p + (1 - p)) ^ n := h_binom
    _ = 1 := by ring

/-- The sum of `poissonBatchWeight n p B` over all batches $B$ not containing $i_0$ is $1 - p$
(Appendix B, proof of Proposition 2, lines 560–563). -/
theorem sum_poissonBatchWeight_notMem_eq (n : ℕ) (p : ℝ) (i₀ : Fin n) :
    (∑ B ∈ Finset.univ.filter (fun B : Finset (Fin n) ↦ i₀ ∉ B),
      poissonBatchWeight n p B) = 1 - p := by
  have h_filter : Finset.univ.filter (fun B : Finset (Fin n) ↦ i₀ ∉ B) =
      (Finset.univ.erase i₀).powerset := by
    ext B
    simp [Finset.subset_erase]
  have h_card_erase : (Finset.univ.erase i₀).card = n - 1 := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ i₀), Finset.card_univ, Fintype.card_fin]
  rw [h_filter]
  have h_rew :
      (∑ B ∈ (Finset.univ.erase i₀).powerset, poissonBatchWeight n p B) =
        (1 - p) * ∑ B ∈ (Finset.univ.erase i₀).powerset,
          p ^ B.card * (1 - p) ^ (n - 1 - B.card) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun B hB ↦ ?_
    have hB_le : B.card ≤ n - 1 := by
      rw [← h_card_erase]
      exact Finset.card_le_card (Finset.mem_powerset.mp hB)
    have h_sub : n - B.card = (n - 1 - B.card) + 1 := by
      have hi₀ := i₀.isLt
      omega
    rw [poissonBatchWeight_def, h_sub, pow_succ]
    ring
  rw [h_rew]
  have h_card := Finset.sum_powerset_apply_card
    (f := fun k : ℕ ↦ p ^ k * (1 - p) ^ (n - 1 - k)) (x := Finset.univ.erase i₀)
  simp only [h_card_erase, nsmul_eq_mul] at h_card
  rw [h_card]
  have h_binom := (add_pow p (1 - p) (n - 1)).symm
  have h_sum_one :
      (∑ m ∈ Finset.range (n - 1 + 1),
        ((n - 1).choose m : ℝ) * (p ^ m * (1 - p) ^ (n - 1 - m))) = 1 := by
    calc
      (∑ m ∈ Finset.range (n - 1 + 1),
          ((n - 1).choose m : ℝ) * (p ^ m * (1 - p) ^ (n - 1 - m))) =
          ∑ m ∈ Finset.range (n - 1 + 1),
            p ^ m * (1 - p) ^ (n - 1 - m) * ((n - 1).choose m : ℝ) :=
        Finset.sum_congr rfl fun m _ ↦ by ring
      _ = (p + (1 - p)) ^ (n - 1) := h_binom
      _ = 1 := by ring
  rw [h_sum_one, mul_one]

/-- The sum of `poissonBatchWeight n p B` over all batches $B$ containing $i_0$ is $p$
(Appendix B, proof of Proposition 2, lines 560–563). -/
theorem sum_poissonBatchWeight_mem_eq (n : ℕ) (p : ℝ) (i₀ : Fin n) :
    (∑ B ∈ Finset.univ.filter (fun B : Finset (Fin n) ↦ i₀ ∈ B),
      poissonBatchWeight n p B) = p := by
  have h_part := Finset.sum_filter_add_sum_filter_not Finset.univ
    (fun B : Finset (Fin n) ↦ i₀ ∈ B) (poissonBatchWeight n p)
  rw [sum_poissonBatchWeight_notMem_eq n p i₀, sum_poissonBatchWeight_eq_one n p] at h_part
  linarith

/-- Partition bound for a Poisson-weighted sum split on whether $i_0 \in B$:
if $g(B) \le A_1$ whenever $i_0 \notin B$ and $g(B) \le A_2$ whenever $i_0 \in B$, then
$\sum_{B} p^{|B|}(1 - p)^{n - |B|} g(B) \le (1 - p) A_1 + p A_2$. -/
theorem sum_poissonBatchWeight_mul_le {n : ℕ} {p A₁ A₂ : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (i₀ : Fin n) (g : Finset (Fin n) → ℝ)
    (h_notMem : ∀ B : Finset (Fin n), i₀ ∉ B → g B ≤ A₁)
    (h_mem : ∀ B : Finset (Fin n), i₀ ∈ B → g B ≤ A₂) :
    (∑ B : Finset (Fin n), poissonBatchWeight n p B * g B) ≤ (1 - p) * A₁ + p * A₂ := by
  have h_split := (Finset.sum_filter_add_sum_filter_not Finset.univ
    (fun B : Finset (Fin n) ↦ i₀ ∈ B)
    (fun B ↦ poissonBatchWeight n p B * g B)).symm
  rw [h_split, add_comm]
  have h1 : (∑ B ∈ Finset.univ.filter (fun B : Finset (Fin n) ↦ i₀ ∉ B),
      poissonBatchWeight n p B * g B) ≤ (1 - p) * A₁ := by
    calc
      (∑ B ∈ Finset.univ.filter (fun B : Finset (Fin n) ↦ i₀ ∉ B),
          poissonBatchWeight n p B * g B) ≤
          ∑ B ∈ Finset.univ.filter (fun B : Finset (Fin n) ↦ i₀ ∉ B),
            poissonBatchWeight n p B * A₁ :=
        Finset.sum_le_sum fun B hB ↦ mul_le_mul_of_nonneg_left
          (h_notMem B (Finset.mem_filter.mp hB).2) (poissonBatchWeight_nonneg hp0 hp1 B)
      _ = (1 - p) * A₁ := by
        rw [← Finset.sum_mul, sum_poissonBatchWeight_notMem_eq]
  have h2 : (∑ B ∈ Finset.univ.filter (fun B : Finset (Fin n) ↦ i₀ ∈ B),
      poissonBatchWeight n p B * g B) ≤ p * A₂ := by
    calc
      (∑ B ∈ Finset.univ.filter (fun B : Finset (Fin n) ↦ i₀ ∈ B),
          poissonBatchWeight n p B * g B) ≤
          ∑ B ∈ Finset.univ.filter (fun B : Finset (Fin n) ↦ i₀ ∈ B),
            poissonBatchWeight n p B * A₂ :=
        Finset.sum_le_sum fun B hB ↦ mul_le_mul_of_nonneg_left
          (h_mem B (Finset.mem_filter.mp hB).2) (poissonBatchWeight_nonneg hp0 hp1 B)
      _ = p * A₂ := by
        rw [← Finset.sum_mul, sum_poissonBatchWeight_mem_eq]
  exact add_le_add h1 h2

/-- Poisson sub-sampling distribution operator
$\Psi \mu = \sum_{B \subseteq [n]} p^{|B|} (1 - p)^{n - |B|} (\psi_B)_* \mu$
(Section III.A.1, Eq. (13), `\label{eq:DefPsiPoissonSampling}`). -/
def poissonSubsamplingOp {d n : ℕ} {X : Type*} (η C p : ℝ)
    (gradLoss : EuclideanSpace ℝ (Fin d) → X → EuclideanSpace ℝ (Fin d))
    (x : Fin n → X) (μ : Measure (EuclideanSpace ℝ (Fin d))) :
    Measure (EuclideanSpace ℝ (Fin d)) :=
  ∑ B : Finset (Fin n),
    ENNReal.ofReal (poissonBatchWeight n p B) •
      μ.map (projectedBatchUpdate η C gradLoss x B)

/-- Defining formula for `poissonSubsamplingOp`. -/
theorem poissonSubsamplingOp_def {d n : ℕ} {X : Type*} (η C p : ℝ)
    (gradLoss : EuclideanSpace ℝ (Fin d) → X → EuclideanSpace ℝ (Fin d))
    (x : Fin n → X) (μ : Measure (EuclideanSpace ℝ (Fin d))) :
    poissonSubsamplingOp η C p gradLoss x μ =
      ∑ B : Finset (Fin n),
        ENNReal.ofReal (poissonBatchWeight n p B) •
          μ.map (projectedBatchUpdate η C gradLoss x B) :=
  rfl

/-- Projected DP-SGD 1-step transition operator
$\mathsf{K} = \Pi \circ \mathsf{K}_{\mathrm{G}}^\sigma \circ \Psi$ under Poisson sampling
(Section III.A.1, Proposition 2, line 282; Appendix B, line 529):
$$\mathsf{K}\mu = \sum_{B \subseteq [n]} p^{|B|} (1 - p)^{n - |B|}
  \Pi_*\!\left(\mathsf{K}_{\mathrm{G}}^\sigma((\psi_B)_* \mu)\right).$$ -/
def projectedPoissonStepOp {d n : ℕ} {X : Type*} (σ η C p : ℝ)
    (proj : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (gradLoss : EuclideanSpace ℝ (Fin d) → X → EuclideanSpace ℝ (Fin d))
    (x : Fin n → X) (μ : Measure (EuclideanSpace ℝ (Fin d))) :
    Measure (EuclideanSpace ℝ (Fin d)) :=
  ∑ B : Finset (Fin n),
    ENNReal.ofReal (poissonBatchWeight n p B) •
      (gaussianKernel d σ ∘ₘ (μ.map (projectedBatchUpdate η C gradLoss x B))).map proj

/-- Defining formula for `projectedPoissonStepOp`. -/
theorem projectedPoissonStepOp_def {d n : ℕ} {X : Type*} (σ η C p : ℝ)
    (proj : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (gradLoss : EuclideanSpace ℝ (Fin d) → X → EuclideanSpace ℝ (Fin d))
    (x : Fin n → X) (μ : Measure (EuclideanSpace ℝ (Fin d))) :
    projectedPoissonStepOp σ η C p proj gradLoss x μ =
      ∑ B : Finset (Fin n),
        ENNReal.ofReal (poissonBatchWeight n p B) •
          (gaussianKernel d σ ∘ₘ (μ.map (projectedBatchUpdate η C gradLoss x B))).map proj :=
  rfl

/-- For $p \in [0, 1]$ and any probability measure $\mu$,
`projectedPoissonStepOp σ η C p proj gradLoss x μ` is a probability measure. -/
theorem isProbabilityMeasure_projectedPoissonStepOp {d n : ℕ} {X : Type*}
    {σ η C p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (proj : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (gradLoss : EuclideanSpace ℝ (Fin d) → X → EuclideanSpace ℝ (Fin d))
    (x : Fin n → X) (μ : Measure (EuclideanSpace ℝ (Fin d))) [IsProbabilityMeasure μ] :
    IsProbabilityMeasure (projectedPoissonStepOp σ η C p proj gradLoss x μ) := by
  refine ⟨?_⟩
  rw [projectedPoissonStepOp_def, sum_apply]
  have h_term : ∀ B : Finset (Fin n),
      (ENNReal.ofReal (poissonBatchWeight n p B) •
        (gaussianKernel d σ ∘ₘ (μ.map (projectedBatchUpdate η C gradLoss x B))).map proj)
        Set.univ = ENNReal.ofReal (poissonBatchWeight n p B) := by
    intro B
    rw [smul_apply, smul_eq_mul, measure_univ, mul_one]
  simp_rw [h_term]
  rw [← ENNReal.ofReal_sum_of_nonneg (fun B _ ↦ poissonBatchWeight_nonneg hp0 hp1 B),
    sum_poissonBatchWeight_eq_one, ENNReal.ofReal_one]

/-- If the projection operator `proj` maps into a measurable parameter space $W \subseteq
\mathbb{R}^d$, then `projectedPoissonStepOp` produces a measure supported on $W$
(Appendix B, line 498). -/
theorem projectedPoissonStepOp_compl_eq_zero {d n : ℕ} {X : Type*}
    (σ η C p : ℝ) {W : Set (EuclideanSpace ℝ (Fin d))} (hW_meas : MeasurableSet W)
    {proj : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hproj : Measurable proj) (hproj_mem : ∀ u, proj u ∈ W)
    (gradLoss : EuclideanSpace ℝ (Fin d) → X → EuclideanSpace ℝ (Fin d))
    (x : Fin n → X) (μ : Measure (EuclideanSpace ℝ (Fin d))) :
    projectedPoissonStepOp σ η C p proj gradLoss x μ Wᶜ = 0 := by
  have hpre : proj ⁻¹' Wᶜ = ∅ := by
    ext u
    simp [hproj_mem u]
  rw [projectedPoissonStepOp_def, sum_apply]
  refine Finset.sum_eq_zero fun B _ ↦ ?_
  rw [smul_apply, Measure.map_apply hproj hW_meas.compl, hpre, measure_empty, smul_zero]

/-- Batch-level hockey-stick divergence bound when two datasets $x, x'$ agree on all indices in
batch $B$ (Appendix B, lines 555–558 and 595–598). -/
theorem hockeyStickDiv_gaussianKernel_projectedBatchUpdate_le_of_forall_mem {d n : ℕ} {X : Type*}
    {σ η C ε : ℝ} (hσ : 0 < σ) (hη : 0 ≤ η) (hC : 0 ≤ C) (hε : 0 ≤ ε)
    {W : Set (EuclideanSpace ℝ (Fin d))} (hW : Bornology.IsBounded W)
    {gradLoss : EuclideanSpace ℝ (Fin d) → X → EuclideanSpace ℝ (Fin d)}
    (hgrad : ∀ a, Measurable (fun w ↦ gradLoss w a))
    {x x' : Fin n → X} {B : Finset (Fin n)} (hB : ∀ i ∈ B, x i = x' i)
    (μ ν : Measure (EuclideanSpace ℝ (Fin d)))
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hμ : μ Wᶜ = 0) (hν : ν Wᶜ = 0) :
    hockeyStickDiv ε
      (gaussianKernel d σ ∘ₘ (μ.map (projectedBatchUpdate η C gradLoss x B)))
      (gaussianKernel d σ ∘ₘ (ν.map (projectedBatchUpdate η C gradLoss x' B))) ≤
      theta ε ((Metric.diam W + 2 * η * C) / σ) * hockeyStickDiv ε μ ν := by
  have hD : 0 ≤ Metric.diam W + 2 * η * C :=
    add_nonneg Metric.diam_nonneg (by positivity)
  rw [← projectedBatchUpdate_eq_of_forall_mem η C gradLoss hB]
  exact hockeyStickDiv_gaussianKernel_map_le_of_eq hσ hε hD μ ν hμ hν
    (measurable_projectedBatchUpdate η C hgrad x B) fun w₁ hw₁ w₂ hw₂ ↦
    norm_projectedBatchUpdate_sub_le hW hη hC gradLoss x x B B hw₂ hw₁

/-- Batch-level hockey-stick divergence bound for arbitrary batches $B$ and datasets $x, x'$
(Appendix B, lines 564 and 603). -/
theorem hockeyStickDiv_gaussianKernel_projectedBatchUpdate_le {d n : ℕ} {X : Type*}
    {σ η C ε : ℝ} (hσ : 0 < σ) (hη : 0 ≤ η) (hC : 0 ≤ C) (hε : 0 ≤ ε)
    {W : Set (EuclideanSpace ℝ (Fin d))} (hW : Bornology.IsBounded W)
    {gradLoss : EuclideanSpace ℝ (Fin d) → X → EuclideanSpace ℝ (Fin d)}
    (hgrad : ∀ a, Measurable (fun w ↦ gradLoss w a))
    (x x' : Fin n → X) (B : Finset (Fin n))
    (μ ν : Measure (EuclideanSpace ℝ (Fin d)))
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hμ : μ Wᶜ = 0) (hν : ν Wᶜ = 0) :
    hockeyStickDiv ε
      (gaussianKernel d σ ∘ₘ (μ.map (projectedBatchUpdate η C gradLoss x B)))
      (gaussianKernel d σ ∘ₘ (ν.map (projectedBatchUpdate η C gradLoss x' B))) ≤
      theta ε ((Metric.diam W + 2 * η * C) / σ) := by
  have hD : 0 ≤ Metric.diam W + 2 * η * C :=
    add_nonneg Metric.diam_nonneg (by positivity)
  exact hockeyStickDiv_gaussianKernel_map_le hσ hε hD μ ν hμ hν
    (measurable_projectedBatchUpdate η C hgrad x B)
    (measurable_projectedBatchUpdate η C hgrad x' B) fun w₁ hw₁ w₂ hw₂ ↦
    norm_projectedBatchUpdate_sub_le hW hη hC gradLoss x' x B B hw₂ hw₁

/-- Convexity and projection data-processing step for `projectedPoissonStepOp`
(Appendix B, lines 530–536). -/
theorem hockeyStickDiv_projectedPoissonStepOp_le_sum {d n : ℕ} {X : Type*}
    {σ η C p ε : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    {proj : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)} (hproj : Measurable proj)
    (gradLoss : EuclideanSpace ℝ (Fin d) → X → EuclideanSpace ℝ (Fin d))
    (x x' : Fin n → X)
    (μ ν : Measure (EuclideanSpace ℝ (Fin d)))
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] :
    hockeyStickDiv ε (projectedPoissonStepOp σ η C p proj gradLoss x μ)
      (projectedPoissonStepOp σ η C p proj gradLoss x' ν) ≤
      ∑ B : Finset (Fin n), poissonBatchWeight n p B *
        hockeyStickDiv ε
          (gaussianKernel d σ ∘ₘ (μ.map (projectedBatchUpdate η C gradLoss x B)))
          (gaussianKernel d σ ∘ₘ (ν.map (projectedBatchUpdate η C gradLoss x' B))) := by
  rw [projectedPoissonStepOp_def, projectedPoissonStepOp_def]
  refine (hockeyStickDiv_finset_sum_smul_le ε Finset.univ (poissonBatchWeight n p)
    (fun B _ ↦ poissonBatchWeight_nonneg hp0 hp1 B)
    (fun B ↦ (gaussianKernel d σ ∘ₘ (μ.map (projectedBatchUpdate η C gradLoss x B))).map proj)
    (fun B ↦ (gaussianKernel d σ ∘ₘ
      (ν.map (projectedBatchUpdate η C gradLoss x' B))).map proj)).trans ?_
  refine Finset.sum_le_sum fun B _ ↦ ?_
  exact mul_le_mul_of_nonneg_left
    (hockeyStickDiv_map_le ε _ _ hproj)
    (poissonBatchWeight_nonneg hp0 hp1 B)

/-- **Proposition 2 (`\label{Proposition:CoupledNonlinearDPIProjectedPoisson}`, Eq. (14), lines
280–289, proof lines 526–564)**:
for adjacent datasets $x, x' : \mathrm{Fin}\,n \to X$, a bounded domain
$W \subseteq \mathbb{R}^d$, parameters $\sigma > 0$, $\eta, C \ge 0$, $p \in [0, 1]$,
$\varepsilon \ge 0$, and probability measures $\mu, \nu$ supported on $W$, the projected DP-SGD
update operators $\mathsf{K}, \mathsf{K}'$ under Poisson sampling satisfy the coupled non-linear
data-processing inequality
$$\mathsf{E}_\varepsilon(\mathsf{K}\mu \Vert \mathsf{K}'\nu) \le
  (1 - p)\,\theta_\varepsilon\!\left(\frac{\mathrm{dia}(W) + 2\eta C}{\sigma}\right)
    \mathsf{E}_\varepsilon(\mu \Vert \nu) +
  p\,\theta_\varepsilon\!\left(\frac{\mathrm{dia}(W) + 2\eta C}{\sigma}\right).$$ -/
theorem hockeyStickDiv_projectedPoissonStepOp_le {d n : ℕ} {X : Type*}
    {σ η C p ε : ℝ} (hσ : 0 < σ) (hη : 0 ≤ η) (hC : 0 ≤ C)
    (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hε : 0 ≤ ε)
    {W : Set (EuclideanSpace ℝ (Fin d))} (hW : Bornology.IsBounded W)
    {proj : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)} (hproj : Measurable proj)
    {gradLoss : EuclideanSpace ℝ (Fin d) → X → EuclideanSpace ℝ (Fin d)}
    (hgrad : ∀ a, Measurable (fun w ↦ gradLoss w a))
    {x x' : Fin n → X} (hxx' : InformationTheory.AdjacentDatasets x x')
    (μ ν : Measure (EuclideanSpace ℝ (Fin d)))
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hμ : μ Wᶜ = 0) (hν : ν Wᶜ = 0) :
    hockeyStickDiv ε (projectedPoissonStepOp σ η C p proj gradLoss x μ)
      (projectedPoissonStepOp σ η C p proj gradLoss x' ν) ≤
      (1 - p) * theta ε ((Metric.diam W + 2 * η * C) / σ) * hockeyStickDiv ε μ ν +
        p * theta ε ((Metric.diam W + 2 * η * C) / σ) := by
  rcases (InformationTheory.adjacentDatasets_iff x x').mp hxx' with ⟨i₀, hi₀⟩
  have h_conv := hockeyStickDiv_projectedPoissonStepOp_le_sum (σ := σ) (η := η) (C := C) (ε := ε)
    hp0 hp1 hproj gradLoss x x' μ ν
  have h_sum_le := sum_poissonBatchWeight_mul_le
    (A₁ := theta ε ((Metric.diam W + 2 * η * C) / σ) * hockeyStickDiv ε μ ν)
    (A₂ := theta ε ((Metric.diam W + 2 * η * C) / σ))
    hp0 hp1 i₀
    (fun B ↦ hockeyStickDiv ε
      (gaussianKernel d σ ∘ₘ (μ.map (projectedBatchUpdate η C gradLoss x B)))
      (gaussianKernel d σ ∘ₘ (ν.map (projectedBatchUpdate η C gradLoss x' B))))
    (fun B hi₀_notMem ↦
      hockeyStickDiv_gaussianKernel_projectedBatchUpdate_le_of_forall_mem hσ hη hC hε hW
        hgrad (fun i hi ↦ hi₀ i (fun h_eq ↦ hi₀_notMem (h_eq ▸ hi))) μ ν hμ hν)
    (fun B _ ↦
      hockeyStickDiv_gaussianKernel_projectedBatchUpdate_le hσ hη hC hε hW hgrad x x' B
        μ ν hμ hν)
  rw [mul_assoc]
  exact h_conv.trans h_sum_le

/-- $T$-step distribution trajectory $\mathsf{K}_T \cdots \mathsf{K}_1 \mu_0$ of projected DP-SGD
under Poisson sampling starting from initial distribution $\mu_0$ (Section III.A.1, Theorem 1). -/
def projectedPoissonIterates {d n : ℕ} {X : Type*} (σ η C p : ℝ)
    (proj : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (gradLoss : EuclideanSpace ℝ (Fin d) → X → EuclideanSpace ℝ (Fin d))
    (x : Fin n → X) (μ₀ : Measure (EuclideanSpace ℝ (Fin d))) (T : ℕ) :
    Measure (EuclideanSpace ℝ (Fin d)) :=
  iteratedKernelPushforward (fun _ ↦ projectedPoissonStepOp σ η C p proj gradLoss x) μ₀ T

/-- Defining formula for `projectedPoissonIterates`. -/
theorem projectedPoissonIterates_def {d n : ℕ} {X : Type*} (σ η C p : ℝ)
    (proj : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (gradLoss : EuclideanSpace ℝ (Fin d) → X → EuclideanSpace ℝ (Fin d))
    (x : Fin n → X) (μ₀ : Measure (EuclideanSpace ℝ (Fin d))) (T : ℕ) :
    projectedPoissonIterates σ η C p proj gradLoss x μ₀ T =
      iteratedKernelPushforward (fun _ ↦ projectedPoissonStepOp σ η C p proj gradLoss x) μ₀ T :=
  rfl

/-- Every iterate of `projectedPoissonIterates` is a probability measure. -/
theorem isProbabilityMeasure_projectedPoissonIterates {d n : ℕ} {X : Type*}
    {σ η C p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (proj : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (gradLoss : EuclideanSpace ℝ (Fin d) → X → EuclideanSpace ℝ (Fin d))
    (x : Fin n → X) (μ₀ : Measure (EuclideanSpace ℝ (Fin d))) [IsProbabilityMeasure μ₀]
    (T : ℕ) :
    IsProbabilityMeasure (projectedPoissonIterates σ η C p proj gradLoss x μ₀ T) :=
  isProbabilityMeasure_iteratedKernelPushforward _
    (fun _ μ _ ↦ isProbabilityMeasure_projectedPoissonStepOp hp0 hp1 proj gradLoss x μ) μ₀ T

/-- Every iterate of `projectedPoissonIterates` is supported on $W$ when $\mu_0(W^c) = 0$ and
$\forall u, \mathrm{proj}(u) \in W$. -/
theorem projectedPoissonIterates_compl_eq_zero {d n : ℕ} {X : Type*}
    (σ η C p : ℝ) {W : Set (EuclideanSpace ℝ (Fin d))} (hW_meas : MeasurableSet W)
    {proj : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hproj : Measurable proj) (hproj_mem : ∀ u, proj u ∈ W)
    (gradLoss : EuclideanSpace ℝ (Fin d) → X → EuclideanSpace ℝ (Fin d))
    (x : Fin n → X) (μ₀ : Measure (EuclideanSpace ℝ (Fin d))) (hμ₀ : μ₀ Wᶜ = 0) (T : ℕ) :
    projectedPoissonIterates σ η C p proj gradLoss x μ₀ T Wᶜ = 0 := by
  induction T with
  | zero =>
    simpa [projectedPoissonIterates_def] using hμ₀
  | succ t _ =>
    rw [projectedPoissonIterates_def, iteratedKernelPushforward_succ]
    exact projectedPoissonStepOp_compl_eq_zero σ η C p hW_meas hproj hproj_mem gradLoss x _

/-- **Theorem 1 (`\label{Thm:DP_SGD_Poisson}`, divergence form, lines 293–299)**:
after $T \in \mathbb{N}$ iterations, for any adjacent datasets $x, x' : \mathrm{Fin}\,n \to X$,
the hockey-stick divergence between the output distributions of projected DP-SGD under Poisson
sampling satisfies
$$\mathsf{E}_\varepsilon(\mathsf{K}_T \cdots \mathsf{K}_1 \mu_0 \Vert
  \mathsf{K}'_T \cdots \mathsf{K}'_1 \mu_0) \le
  \frac{1 - [(1 - p)\theta]^T}{1 - (1 - p)\theta}\, p\theta,$$
where $\theta = \theta_\varepsilon((\mathrm{dia}(W) + 2\eta C) / \sigma)$. -/
theorem hockeyStickDiv_projectedPoissonIterates_le {d n : ℕ} {X : Type*}
    {σ η C p ε : ℝ} (hσ : 0 < σ) (hη : 0 ≤ η) (hC : 0 ≤ C)
    (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hε : 0 ≤ ε)
    {W : Set (EuclideanSpace ℝ (Fin d))} (hW_meas : MeasurableSet W)
    (hW : Bornology.IsBounded W)
    {proj : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hproj : Measurable proj) (hproj_mem : ∀ u, proj u ∈ W)
    {gradLoss : EuclideanSpace ℝ (Fin d) → X → EuclideanSpace ℝ (Fin d)}
    (hgrad : ∀ a, Measurable (fun w ↦ gradLoss w a))
    {x x' : Fin n → X} (hxx' : InformationTheory.AdjacentDatasets x x')
    (μ₀ : Measure (EuclideanSpace ℝ (Fin d))) [IsProbabilityMeasure μ₀] (hμ₀ : μ₀ Wᶜ = 0)
    (T : ℕ) :
    hockeyStickDiv ε (projectedPoissonIterates σ η C p proj gradLoss x μ₀ T)
      (projectedPoissonIterates σ η C p proj gradLoss x' μ₀ T) ≤
      dpSgdPrivacyBound p (theta ε ((Metric.diam W + 2 * η * C) / σ)) T := by
  set θ := theta ε ((Metric.diam W + 2 * η * C) / σ)
  have h_arg_nonneg : 0 ≤ (Metric.diam W + 2 * η * C) / σ :=
    div_nonneg (add_nonneg Metric.diam_nonneg (by positivity)) hσ.le
  have hθ0 : 0 ≤ θ := theta_nonneg hε h_arg_nonneg
  have hθ1 : θ < 1 := theta_lt_one hε h_arg_nonneg
  have ha0 : 0 ≤ (1 - p) * θ := mul_nonneg (sub_nonneg.mpr hp1) hθ0
  have ha1 : (1 - p) * θ ≠ 1 := by
    have hlt : (1 - p) * θ < 1 := by
      calc
        (1 - p) * θ ≤ 1 * θ := mul_le_mul_of_nonneg_right (by linarith) hθ0
        _ < 1 := by simpa using hθ1
    exact hlt.ne
  rw [projectedPoissonIterates_def, projectedPoissonIterates_def, dpSgdPrivacyBound_def]
  refine hockeyStickDiv_iteratedKernelPushforward_const_le hε
    (fun _ ↦ projectedPoissonStepOp σ η C p proj gradLoss x)
    (fun _ ↦ projectedPoissonStepOp σ η C p proj gradLoss x')
    μ₀ ha0 ha1 (p * θ) T fun t _ ↦ ?_
  rw [← projectedPoissonIterates_def, ← projectedPoissonIterates_def]
  have h_prob_x : IsProbabilityMeasure
      (projectedPoissonIterates σ η C p proj gradLoss x μ₀ (t - 1)) :=
    isProbabilityMeasure_projectedPoissonIterates hp0 hp1 proj gradLoss x μ₀ (t - 1)
  have h_prob_x' : IsProbabilityMeasure
      (projectedPoissonIterates σ η C p proj gradLoss x' μ₀ (t - 1)) :=
    isProbabilityMeasure_projectedPoissonIterates hp0 hp1 proj gradLoss x' μ₀ (t - 1)
  have h_supp_x : projectedPoissonIterates σ η C p proj gradLoss x μ₀ (t - 1) Wᶜ = 0 :=
    projectedPoissonIterates_compl_eq_zero σ η C p hW_meas hproj hproj_mem gradLoss x μ₀ hμ₀ (t - 1)
  have h_supp_x' : projectedPoissonIterates σ η C p proj gradLoss x' μ₀ (t - 1) Wᶜ = 0 :=
    projectedPoissonIterates_compl_eq_zero σ η C p hW_meas hproj hproj_mem gradLoss x' μ₀ hμ₀
      (t - 1)
  exact hockeyStickDiv_projectedPoissonStepOp_le hσ hη hC hp0 hp1 hε hW hproj hgrad
    hxx' _ _ h_supp_x h_supp_x'

/-- **Theorem 1 (`\label{Thm:DP_SGD_Poisson}`, lines 293–299)**:
let $\varepsilon \ge 0$. After $T \in \mathbb{N}$ iterations, projected DP-SGD under Poisson
sampling is $(\varepsilon, \delta_T)$-differentially private with
$$\delta_T = \frac{1 - [(1 - p)\theta]^T}{1 - (1 - p)\theta}\, p\theta,
  \qquad \theta = \theta_\varepsilon\!\left(\frac{\mathrm{dia}(W) + 2\eta C}{\sigma}\right).$$ -/
theorem isDifferentiallyPrivate_projectedPoissonIterates {d n : ℕ} {X : Type*}
    {σ η C p ε : ℝ} (hσ : 0 < σ) (hη : 0 ≤ η) (hC : 0 ≤ C)
    (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hε : 0 ≤ ε)
    {W : Set (EuclideanSpace ℝ (Fin d))} (hW_meas : MeasurableSet W)
    (hW : Bornology.IsBounded W)
    {proj : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hproj : Measurable proj) (hproj_mem : ∀ u, proj u ∈ W)
    {gradLoss : EuclideanSpace ℝ (Fin d) → X → EuclideanSpace ℝ (Fin d)}
    (hgrad : ∀ a, Measurable (fun w ↦ gradLoss w a))
    (μ₀ : Measure (EuclideanSpace ℝ (Fin d))) [IsProbabilityMeasure μ₀] (hμ₀ : μ₀ Wᶜ = 0)
    (T : ℕ) :
    InformationTheory.IsDifferentiallyPrivate
      (fun x : Fin n → X ↦ projectedPoissonIterates σ η C p proj gradLoss x μ₀ T) ε
      (dpSgdPrivacyBound p (theta ε ((Metric.diam W + 2 * η * C) / σ)) T) := by
  rw [InformationTheory.isDifferentiallyPrivate_iff]
  intro x x' hxx'
  have : IsProbabilityMeasure (projectedPoissonIterates σ η C p proj gradLoss x μ₀ T) :=
    isProbabilityMeasure_projectedPoissonIterates hp0 hp1 proj gradLoss x μ₀ T
  have : IsProbabilityMeasure (projectedPoissonIterates σ η C p proj gradLoss x' μ₀ T) :=
    isProbabilityMeasure_projectedPoissonIterates hp0 hp1 proj gradLoss x' μ₀ T
  have h1 := hockeyStickDiv_projectedPoissonIterates_le hσ hη hC hp0 hp1 hε hW_meas hW hproj
    hproj_mem hgrad hxx' μ₀ hμ₀ T
  have h2 := hockeyStickDiv_projectedPoissonIterates_le hσ hη hC hp0 hp1 hε hW_meas hW hproj
    hproj_mem hgrad hxx'.symm μ₀ hμ₀ T
  exact (isApproxIndistinguishable_iff_hockeyStickDiv_le
    ((hockeyStickDiv_nonneg _ _ _).trans h1) _ _).mpr ⟨h1, h2⟩

/-- Horizon-independent asymptotic differential privacy of projected DP-SGD under Poisson sampling:
for every iteration count $T \in \mathbb{N}$, projected DP-SGD under Poisson sampling is
$(\varepsilon, \delta_\infty)$-differentially private with
$\delta_\infty = \frac{p\theta}{1 - (1 - p)\theta} < 1$. -/
theorem isDifferentiallyPrivate_projectedPoissonIterates_asymptotic {d n : ℕ} {X : Type*}
    {σ η C p ε : ℝ} (hσ : 0 < σ) (hη : 0 ≤ η) (hC : 0 ≤ C)
    (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hε : 0 ≤ ε)
    {W : Set (EuclideanSpace ℝ (Fin d))} (hW_meas : MeasurableSet W)
    (hW : Bornology.IsBounded W)
    {proj : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hproj : Measurable proj) (hproj_mem : ∀ u, proj u ∈ W)
    {gradLoss : EuclideanSpace ℝ (Fin d) → X → EuclideanSpace ℝ (Fin d)}
    (hgrad : ∀ a, Measurable (fun w ↦ gradLoss w a))
    (μ₀ : Measure (EuclideanSpace ℝ (Fin d))) [IsProbabilityMeasure μ₀] (hμ₀ : μ₀ Wᶜ = 0)
    (T : ℕ) :
    InformationTheory.IsDifferentiallyPrivate
      (fun x : Fin n → X ↦ projectedPoissonIterates σ η C p proj gradLoss x μ₀ T) ε
      (dpSgdAsymptoticBound p (theta ε ((Metric.diam W + 2 * η * C) / σ))) := by
  have h_arg_nonneg : 0 ≤ (Metric.diam W + 2 * η * C) / σ :=
    div_nonneg (add_nonneg Metric.diam_nonneg (by positivity)) hσ.le
  have hθ0 : 0 ≤ theta ε ((Metric.diam W + 2 * η * C) / σ) := theta_nonneg hε h_arg_nonneg
  have hθ1 : theta ε ((Metric.diam W + 2 * η * C) / σ) < 1 := theta_lt_one hε h_arg_nonneg
  exact (isDifferentiallyPrivate_projectedPoissonIterates hσ hη hC hp0 hp1 hε hW_meas hW hproj
    hproj_mem hgrad μ₀ hμ₀ T).mono le_rfl (dpSgdPrivacyBound_le_asymptotic hp0 hp1 hθ0 hθ1 T)

/-! ### 3. Projected DP-SGD under Sampling Without Replacement (Section III.A.2) and Appendix A -/

/-- The family of all batches $B \subseteq \mathrm{Fin}\,n$ of fixed cardinality $|B| = b$
(Section III.A.2, Eq. (15), `\label{eq:DefPsiSampleWithoutReplacement}`). -/
def swrBatchFinset (n b : ℕ) : Finset (Finset (Fin n)) :=
  Finset.univ.filter (fun B : Finset (Fin n) ↦ B.card = b)

/-- Defining formula for `swrBatchFinset`. -/
theorem swrBatchFinset_def (n b : ℕ) :
    swrBatchFinset n b = Finset.univ.filter (fun B : Finset (Fin n) ↦ B.card = b) :=
  rfl

/-- Membership in `swrBatchFinset n b` is equivalent to `B.card = b`. -/
@[simp, grind =]
theorem mem_swrBatchFinset {n b : ℕ} {B : Finset (Fin n)} :
    B ∈ swrBatchFinset n b ↔ B.card = b := by
  simp [swrBatchFinset]

/-- `swrBatchFinset n b` coincides with `(Finset.univ : Finset (Fin n)).powersetCard b`. -/
theorem swrBatchFinset_eq_powersetCard (n b : ℕ) :
    swrBatchFinset n b = (Finset.univ : Finset (Fin n)).powersetCard b := by
  ext B
  simp [Finset.mem_powersetCard]

/-- The number of batches in `swrBatchFinset n b` is $\binom{n}{b}$. -/
@[simp, grind =]
theorem card_swrBatchFinset (n b : ℕ) :
    (swrBatchFinset n b).card = n.choose b := by
  rw [swrBatchFinset_eq_powersetCard, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]

/-- The number of batches of size $b$ not containing $i_0 \in \mathrm{Fin}\,n$ is
$\binom{n - 1}{b}$ (Appendix B, proof of Proposition 3, lines 599–602). -/
theorem card_swrBatchFinset_filter_notMem (n b : ℕ) (i₀ : Fin n) :
    ((swrBatchFinset n b).filter (fun B : Finset (Fin n) ↦ i₀ ∉ B)).card =
      (n - 1).choose b := by
  have h_eq : (swrBatchFinset n b).filter (fun B : Finset (Fin n) ↦ i₀ ∉ B) =
      (Finset.univ.erase i₀).powersetCard b := by
    ext B
    simp [Finset.mem_powersetCard, Finset.subset_erase, and_comm]
  rw [h_eq, Finset.card_powersetCard, Finset.card_erase_of_mem (Finset.mem_univ i₀),
    Finset.card_univ, Fintype.card_fin]

/-- For $1 \le b$, the number of batches of size $b$ containing $i_0 \in \mathrm{Fin}\,n$ is
$\binom{n - 1}{b - 1}$ (Appendix B, proof of Proposition 3, lines 599–602). -/
theorem card_swrBatchFinset_filter_mem {n b : ℕ} (hb : 1 ≤ b) (i₀ : Fin n) :
    ((swrBatchFinset n b).filter (fun B : Finset (Fin n) ↦ i₀ ∈ B)).card =
      (n - 1).choose (b - 1) := by
  have hi₀ := i₀.isLt
  have hn : 1 ≤ n := by omega
  have h_add := Finset.card_filter_add_card_filter_not (s := swrBatchFinset n b)
    (p := fun B : Finset (Fin n) ↦ i₀ ∈ B)
  rw [card_swrBatchFinset_filter_notMem n b i₀, card_swrBatchFinset n b] at h_add
  have h_pascal : n.choose b = (n - 1).choose (b - 1) + (n - 1).choose b := by
    have h := Nat.choose_succ_succ (n - 1) (b - 1)
    simp only [Nat.succ_eq_add_one] at h
    rwa [Nat.sub_add_cancel hn, Nat.sub_add_cancel hb] at h
  omega

/-- Fraction of batches of size $b$ containing $i_0 \in \mathrm{Fin}\,n$: for $1 \le b \le n$,
$$\frac{|\{B \subseteq [n] : |B| = b,\, i_0 \in B\}|}{\binom{n}{b}} = \frac{b}{n}.$$ -/
theorem card_swrBatchFinset_filter_mem_div_choose {n b : ℕ} (hb1 : 1 ≤ b) (hbn : b ≤ n)
    (i₀ : Fin n) :
    (((swrBatchFinset n b).filter (fun B : Finset (Fin n) ↦ i₀ ∈ B)).card : ℝ) /
      (n.choose b : ℝ) = (b : ℝ) / (n : ℝ) := by
  have hi₀ := i₀.isLt
  have hn : 1 ≤ n := by omega
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have h_choose_pos : (0 : ℝ) < (n.choose b : ℝ) :=
    Nat.cast_pos.mpr (Nat.choose_pos hbn)
  rw [card_swrBatchFinset_filter_mem hb1 i₀, div_eq_div_iff h_choose_pos.ne' hn_pos.ne']
  have h_nat : n * (n - 1).choose (b - 1) = n.choose b * b := by
    have h := Nat.add_one_mul_choose_eq (n - 1) (b - 1)
    rwa [Nat.sub_add_cancel hn, Nat.sub_add_cancel hb1] at h
  have h_real : (n : ℝ) * ((n - 1).choose (b - 1) : ℝ) = (n.choose b : ℝ) * (b : ℝ) := by
    exact_mod_cast h_nat
  linarith

/-- Fraction of batches of size $b$ not containing $i_0 \in \mathrm{Fin}\,n$: for $1 \le b \le n$,
$$\frac{|\{B \subseteq [n] : |B| = b,\, i_0 \notin B\}|}{\binom{n}{b}} = 1 - \frac{b}{n}.$$ -/
theorem card_swrBatchFinset_filter_notMem_div_choose {n b : ℕ} (hb1 : 1 ≤ b) (hbn : b ≤ n)
    (i₀ : Fin n) :
    (((swrBatchFinset n b).filter (fun B : Finset (Fin n) ↦ i₀ ∉ B)).card : ℝ) /
      (n.choose b : ℝ) = 1 - (b : ℝ) / (n : ℝ) := by
  have h_choose_pos : (0 : ℝ) < (n.choose b : ℝ) :=
    Nat.cast_pos.mpr (Nat.choose_pos hbn)
  have h_add := Finset.card_filter_add_card_filter_not (s := swrBatchFinset n b)
    (p := fun B : Finset (Fin n) ↦ i₀ ∈ B)
  rw [card_swrBatchFinset n b] at h_add
  have h_add_real :
      (((swrBatchFinset n b).filter (fun B : Finset (Fin n) ↦ i₀ ∈ B)).card : ℝ) +
        (((swrBatchFinset n b).filter (fun B : Finset (Fin n) ↦ i₀ ∉ B)).card : ℝ) =
        (n.choose b : ℝ) := by
    exact_mod_cast h_add
  have h_mem := card_swrBatchFinset_filter_mem_div_choose hb1 hbn i₀
  have h_sum_div :
      (((swrBatchFinset n b).filter (fun B : Finset (Fin n) ↦ i₀ ∈ B)).card : ℝ) /
          (n.choose b : ℝ) +
        (((swrBatchFinset n b).filter (fun B : Finset (Fin n) ↦ i₀ ∉ B)).card : ℝ) /
          (n.choose b : ℝ) = 1 := by
    rw [← add_div, h_add_real, div_self h_choose_pos.ne']
  linarith

/-- Partition bound for a uniform sum over `swrBatchFinset n b` split on whether $i_0 \in B$:
if $g(B) \le A_1$ whenever $i_0 \notin B$ and $g(B) \le A_2$ whenever $i_0 \in B$, then
$\frac{1}{\binom{n}{b}} \sum_{|B| = b} g(B) \le (1 - \frac{b}{n}) A_1 + \frac{b}{n} A_2$. -/
theorem sum_swrBatchFinset_mul_le {n b : ℕ} (hb1 : 1 ≤ b) (hbn : b ≤ n)
    {A₁ A₂ : ℝ} (i₀ : Fin n) (g : Finset (Fin n) → ℝ)
    (h_notMem : ∀ B ∈ swrBatchFinset n b, i₀ ∉ B → g B ≤ A₁)
    (h_mem : ∀ B ∈ swrBatchFinset n b, i₀ ∈ B → g B ≤ A₂) :
    (∑ B ∈ swrBatchFinset n b, (n.choose b : ℝ)⁻¹ * g B) ≤
      (1 - (b : ℝ) / (n : ℝ)) * A₁ + ((b : ℝ) / (n : ℝ)) * A₂ := by
  have hw : 0 ≤ (n.choose b : ℝ)⁻¹ := inv_nonneg.mpr (Nat.cast_nonneg _)
  have h_split := (Finset.sum_filter_add_sum_filter_not (swrBatchFinset n b)
    (fun B : Finset (Fin n) ↦ i₀ ∈ B)
    (fun B ↦ (n.choose b : ℝ)⁻¹ * g B)).symm
  rw [h_split, add_comm]
  have h1 : (∑ B ∈ (swrBatchFinset n b).filter (fun B : Finset (Fin n) ↦ i₀ ∉ B),
      (n.choose b : ℝ)⁻¹ * g B) ≤ (1 - (b : ℝ) / (n : ℝ)) * A₁ := by
    calc
      (∑ B ∈ (swrBatchFinset n b).filter (fun B : Finset (Fin n) ↦ i₀ ∉ B),
          (n.choose b : ℝ)⁻¹ * g B) ≤
          ∑ _B ∈ (swrBatchFinset n b).filter (fun B : Finset (Fin n) ↦ i₀ ∉ B),
            (n.choose b : ℝ)⁻¹ * A₁ :=
        Finset.sum_le_sum fun B hB ↦ mul_le_mul_of_nonneg_left
          (h_notMem B (Finset.mem_filter.mp hB).1 (Finset.mem_filter.mp hB).2) hw
      _ = (1 - (b : ℝ) / (n : ℝ)) * A₁ := by
        rw [Finset.sum_const, nsmul_eq_mul, ← mul_assoc, ← div_eq_mul_inv,
          card_swrBatchFinset_filter_notMem_div_choose hb1 hbn i₀]
  have h2 : (∑ B ∈ (swrBatchFinset n b).filter (fun B : Finset (Fin n) ↦ i₀ ∈ B),
      (n.choose b : ℝ)⁻¹ * g B) ≤ ((b : ℝ) / (n : ℝ)) * A₂ := by
    calc
      (∑ B ∈ (swrBatchFinset n b).filter (fun B : Finset (Fin n) ↦ i₀ ∈ B),
          (n.choose b : ℝ)⁻¹ * g B) ≤
          ∑ _B ∈ (swrBatchFinset n b).filter (fun B : Finset (Fin n) ↦ i₀ ∈ B),
            (n.choose b : ℝ)⁻¹ * A₂ :=
        Finset.sum_le_sum fun B hB ↦ mul_le_mul_of_nonneg_left
          (h_mem B (Finset.mem_filter.mp hB).1 (Finset.mem_filter.mp hB).2) hw
      _ = ((b : ℝ) / (n : ℝ)) * A₂ := by
        rw [Finset.sum_const, nsmul_eq_mul, ← mul_assoc, ← div_eq_mul_inv,
          card_swrBatchFinset_filter_mem_div_choose hb1 hbn i₀]
  exact add_le_add h1 h2

/-- Sampling-without-replacement sub-sampling operator
$\Psi \mu = \frac{1}{\binom{n}{b}} \sum_{B \subseteq [n] : |B| = b} (\psi_B)_* \mu$
(Section III.A.2, Eq. (15), `\label{eq:DefPsiSampleWithoutReplacement}`). -/
def swrSubsamplingOp {d n : ℕ} {X : Type*} (b : ℕ) (η C : ℝ)
    (gradLoss : EuclideanSpace ℝ (Fin d) → X → EuclideanSpace ℝ (Fin d))
    (x : Fin n → X) (μ : Measure (EuclideanSpace ℝ (Fin d))) :
    Measure (EuclideanSpace ℝ (Fin d)) :=
  ∑ B ∈ swrBatchFinset n b,
    ENNReal.ofReal ((n.choose b : ℝ)⁻¹) •
      μ.map (projectedBatchUpdate η C gradLoss x B)

/-- Defining formula for `swrSubsamplingOp`. -/
theorem swrSubsamplingOp_def {d n : ℕ} {X : Type*} (b : ℕ) (η C : ℝ)
    (gradLoss : EuclideanSpace ℝ (Fin d) → X → EuclideanSpace ℝ (Fin d))
    (x : Fin n → X) (μ : Measure (EuclideanSpace ℝ (Fin d))) :
    swrSubsamplingOp b η C gradLoss x μ =
      ∑ B ∈ swrBatchFinset n b,
        ENNReal.ofReal ((n.choose b : ℝ)⁻¹) •
          μ.map (projectedBatchUpdate η C gradLoss x B) :=
  rfl

/-- Projected DP-SGD 1-step transition operator
$\mathsf{K} = \Pi \circ \mathsf{K}_{\mathrm{G}}^\sigma \circ \Psi$ under sampling without
replacement (Section III.A.2, Proposition 3, line 313; Appendix B, line 570):
$$\mathsf{K}\mu = \frac{1}{\binom{n}{b}} \sum_{B \subseteq [n] : |B| = b}
  \Pi_*\!\left(\mathsf{K}_{\mathrm{G}}^\sigma((\psi_B)_* \mu)\right).$$ -/
def projectedSWRStepOp {d n : ℕ} {X : Type*} (b : ℕ) (σ η C : ℝ)
    (proj : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (gradLoss : EuclideanSpace ℝ (Fin d) → X → EuclideanSpace ℝ (Fin d))
    (x : Fin n → X) (μ : Measure (EuclideanSpace ℝ (Fin d))) :
    Measure (EuclideanSpace ℝ (Fin d)) :=
  ∑ B ∈ swrBatchFinset n b,
    ENNReal.ofReal ((n.choose b : ℝ)⁻¹) •
      (gaussianKernel d σ ∘ₘ (μ.map (projectedBatchUpdate η C gradLoss x B))).map proj

/-- Defining formula for `projectedSWRStepOp`. -/
theorem projectedSWRStepOp_def {d n : ℕ} {X : Type*} (b : ℕ) (σ η C : ℝ)
    (proj : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (gradLoss : EuclideanSpace ℝ (Fin d) → X → EuclideanSpace ℝ (Fin d))
    (x : Fin n → X) (μ : Measure (EuclideanSpace ℝ (Fin d))) :
    projectedSWRStepOp b σ η C proj gradLoss x μ =
      ∑ B ∈ swrBatchFinset n b,
        ENNReal.ofReal ((n.choose b : ℝ)⁻¹) •
          (gaussianKernel d σ ∘ₘ (μ.map (projectedBatchUpdate η C gradLoss x B))).map proj :=
  rfl

/-- For $b \le n$ and any probability measure $\mu$,
`projectedSWRStepOp b σ η C proj gradLoss x μ` is a probability measure. -/
theorem isProbabilityMeasure_projectedSWRStepOp {d n : ℕ} {X : Type*}
    {b : ℕ} (hbn : b ≤ n) (σ η C : ℝ)
    (proj : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (gradLoss : EuclideanSpace ℝ (Fin d) → X → EuclideanSpace ℝ (Fin d))
    (x : Fin n → X) (μ : Measure (EuclideanSpace ℝ (Fin d))) [IsProbabilityMeasure μ] :
    IsProbabilityMeasure (projectedSWRStepOp b σ η C proj gradLoss x μ) := by
  refine ⟨?_⟩
  rw [projectedSWRStepOp_def, sum_apply]
  have h_term : ∀ B ∈ swrBatchFinset n b,
      (ENNReal.ofReal ((n.choose b : ℝ)⁻¹) •
        (gaussianKernel d σ ∘ₘ (μ.map (projectedBatchUpdate η C gradLoss x B))).map proj)
        Set.univ = ENNReal.ofReal ((n.choose b : ℝ)⁻¹) := by
    intro B _
    rw [smul_apply, smul_eq_mul, measure_univ, mul_one]
  rw [Finset.sum_congr rfl h_term, Finset.sum_const, card_swrBatchFinset]
  have h_choose_pos : (0 : ℝ) < (n.choose b : ℝ) :=
    Nat.cast_pos.mpr (Nat.choose_pos hbn)
  rw [← ENNReal.ofReal_nsmul, nsmul_eq_mul, mul_inv_cancel₀ h_choose_pos.ne',
    ENNReal.ofReal_one]

/-- If the projection operator `proj` maps into a measurable parameter space $W \subseteq
\mathbb{R}^d$, then `projectedSWRStepOp` produces a measure supported on $W$. -/
theorem projectedSWRStepOp_compl_eq_zero {d n : ℕ} {X : Type*}
    (b : ℕ) (σ η C : ℝ) {W : Set (EuclideanSpace ℝ (Fin d))} (hW_meas : MeasurableSet W)
    {proj : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hproj : Measurable proj) (hproj_mem : ∀ u, proj u ∈ W)
    (gradLoss : EuclideanSpace ℝ (Fin d) → X → EuclideanSpace ℝ (Fin d))
    (x : Fin n → X) (μ : Measure (EuclideanSpace ℝ (Fin d))) :
    projectedSWRStepOp b σ η C proj gradLoss x μ Wᶜ = 0 := by
  have hpre : proj ⁻¹' Wᶜ = ∅ := by
    ext u
    simp [hproj_mem u]
  rw [projectedSWRStepOp_def, sum_apply]
  refine Finset.sum_eq_zero fun B _ ↦ ?_
  rw [smul_apply, Measure.map_apply hproj hW_meas.compl, hpre, measure_empty, smul_zero]

/-- Convexity and projection data-processing step for `projectedSWRStepOp`
(Appendix B, lines 572–577). -/
theorem hockeyStickDiv_projectedSWRStepOp_le_sum {d n : ℕ} {X : Type*}
    (b : ℕ) (σ η C ε : ℝ)
    {proj : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)} (hproj : Measurable proj)
    (gradLoss : EuclideanSpace ℝ (Fin d) → X → EuclideanSpace ℝ (Fin d))
    (x x' : Fin n → X)
    (μ ν : Measure (EuclideanSpace ℝ (Fin d)))
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] :
    hockeyStickDiv ε (projectedSWRStepOp b σ η C proj gradLoss x μ)
      (projectedSWRStepOp b σ η C proj gradLoss x' ν) ≤
      ∑ B ∈ swrBatchFinset n b, (n.choose b : ℝ)⁻¹ *
        hockeyStickDiv ε
          (gaussianKernel d σ ∘ₘ (μ.map (projectedBatchUpdate η C gradLoss x B)))
          (gaussianKernel d σ ∘ₘ (ν.map (projectedBatchUpdate η C gradLoss x' B))) := by
  have hw : 0 ≤ (n.choose b : ℝ)⁻¹ := inv_nonneg.mpr (Nat.cast_nonneg _)
  rw [projectedSWRStepOp_def, projectedSWRStepOp_def]
  refine (hockeyStickDiv_finset_sum_smul_le ε (swrBatchFinset n b)
    (fun _ ↦ (n.choose b : ℝ)⁻¹) (fun _ _ ↦ hw)
    (fun B ↦ (gaussianKernel d σ ∘ₘ (μ.map (projectedBatchUpdate η C gradLoss x B))).map proj)
    (fun B ↦ (gaussianKernel d σ ∘ₘ
      (ν.map (projectedBatchUpdate η C gradLoss x' B))).map proj)).trans ?_
  refine Finset.sum_le_sum fun B _ ↦ ?_
  exact mul_le_mul_of_nonneg_left (hockeyStickDiv_map_le ε _ _ hproj) hw

/-- **Proposition 3 (`\label{Proposition:CoupledNonlinearDPIProjectedSWR}`, lines 311–317,
proof lines 567–604)**:
for adjacent datasets $x, x' : \mathrm{Fin}\,n \to X$, batch size $1 \le b \le n$, a bounded
domain $W \subseteq \mathbb{R}^d$, parameters $\sigma > 0$, $\eta, C \ge 0$, $\varepsilon \ge 0$,
and probability measures $\mu, \nu$ supported on $W$, the projected DP-SGD update operators
$\mathsf{K}, \mathsf{K}'$ under sampling without replacement satisfy
$$\mathsf{E}_\varepsilon(\mathsf{K}\mu \Vert \mathsf{K}'\nu) \le
  \left(1 - \frac{b}{n}\right)
    \theta_\varepsilon\!\left(\frac{\mathrm{dia}(W) + 2\eta C}{\sigma}\right)
    \mathsf{E}_\varepsilon(\mu \Vert \nu) +
  \frac{b}{n}\,\theta_\varepsilon\!\left(\frac{\mathrm{dia}(W) + 2\eta C}{\sigma}\right).$$ -/
theorem hockeyStickDiv_projectedSWRStepOp_le {d n : ℕ} {X : Type*}
    {b : ℕ} (hb1 : 1 ≤ b) (hbn : b ≤ n)
    {σ η C ε : ℝ} (hσ : 0 < σ) (hη : 0 ≤ η) (hC : 0 ≤ C) (hε : 0 ≤ ε)
    {W : Set (EuclideanSpace ℝ (Fin d))} (hW : Bornology.IsBounded W)
    {proj : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)} (hproj : Measurable proj)
    {gradLoss : EuclideanSpace ℝ (Fin d) → X → EuclideanSpace ℝ (Fin d)}
    (hgrad : ∀ a, Measurable (fun w ↦ gradLoss w a))
    {x x' : Fin n → X} (hxx' : InformationTheory.AdjacentDatasets x x')
    (μ ν : Measure (EuclideanSpace ℝ (Fin d)))
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hμ : μ Wᶜ = 0) (hν : ν Wᶜ = 0) :
    hockeyStickDiv ε (projectedSWRStepOp b σ η C proj gradLoss x μ)
      (projectedSWRStepOp b σ η C proj gradLoss x' ν) ≤
      (1 - (b : ℝ) / (n : ℝ)) * theta ε ((Metric.diam W + 2 * η * C) / σ) *
        hockeyStickDiv ε μ ν +
        ((b : ℝ) / (n : ℝ)) * theta ε ((Metric.diam W + 2 * η * C) / σ) := by
  rcases (InformationTheory.adjacentDatasets_iff x x').mp hxx' with ⟨i₀, hi₀⟩
  have h_conv := hockeyStickDiv_projectedSWRStepOp_le_sum b σ η C ε hproj gradLoss x x' μ ν
  have h_sum_le := sum_swrBatchFinset_mul_le
    (A₁ := theta ε ((Metric.diam W + 2 * η * C) / σ) * hockeyStickDiv ε μ ν)
    (A₂ := theta ε ((Metric.diam W + 2 * η * C) / σ))
    hb1 hbn i₀
    (fun B ↦ hockeyStickDiv ε
      (gaussianKernel d σ ∘ₘ (μ.map (projectedBatchUpdate η C gradLoss x B)))
      (gaussianKernel d σ ∘ₘ (ν.map (projectedBatchUpdate η C gradLoss x' B))))
    (fun B _ hi₀_notMem ↦
      hockeyStickDiv_gaussianKernel_projectedBatchUpdate_le_of_forall_mem hσ hη hC hε hW
        hgrad (fun i hi ↦ hi₀ i (fun h_eq ↦ hi₀_notMem (h_eq ▸ hi))) μ ν hμ hν)
    (fun B _ _ ↦
      hockeyStickDiv_gaussianKernel_projectedBatchUpdate_le hσ hη hC hε hW hgrad x x' B
        μ ν hμ hν)
  rw [mul_assoc]
  exact h_conv.trans h_sum_le

/-- $T$-step distribution trajectory $\mathsf{K}_T \cdots \mathsf{K}_1 \mu_0$ of projected DP-SGD
under sampling without replacement starting from initial distribution $\mu_0$
(Section III.A.2, Theorem 2). -/
def projectedSWRIterates {d n : ℕ} {X : Type*} (b : ℕ) (σ η C : ℝ)
    (proj : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (gradLoss : EuclideanSpace ℝ (Fin d) → X → EuclideanSpace ℝ (Fin d))
    (x : Fin n → X) (μ₀ : Measure (EuclideanSpace ℝ (Fin d))) (T : ℕ) :
    Measure (EuclideanSpace ℝ (Fin d)) :=
  iteratedKernelPushforward (fun _ ↦ projectedSWRStepOp b σ η C proj gradLoss x) μ₀ T

/-- Defining formula for `projectedSWRIterates`. -/
theorem projectedSWRIterates_def {d n : ℕ} {X : Type*} (b : ℕ) (σ η C : ℝ)
    (proj : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (gradLoss : EuclideanSpace ℝ (Fin d) → X → EuclideanSpace ℝ (Fin d))
    (x : Fin n → X) (μ₀ : Measure (EuclideanSpace ℝ (Fin d))) (T : ℕ) :
    projectedSWRIterates b σ η C proj gradLoss x μ₀ T =
      iteratedKernelPushforward (fun _ ↦ projectedSWRStepOp b σ η C proj gradLoss x) μ₀ T :=
  rfl

/-- Every iterate of `projectedSWRIterates` is a probability measure for $b \le n$. -/
theorem isProbabilityMeasure_projectedSWRIterates {d n : ℕ} {X : Type*}
    {b : ℕ} (hbn : b ≤ n) (σ η C : ℝ)
    (proj : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (gradLoss : EuclideanSpace ℝ (Fin d) → X → EuclideanSpace ℝ (Fin d))
    (x : Fin n → X) (μ₀ : Measure (EuclideanSpace ℝ (Fin d))) [IsProbabilityMeasure μ₀]
    (T : ℕ) :
    IsProbabilityMeasure (projectedSWRIterates b σ η C proj gradLoss x μ₀ T) :=
  isProbabilityMeasure_iteratedKernelPushforward _
    (fun _ μ _ ↦ isProbabilityMeasure_projectedSWRStepOp hbn σ η C proj gradLoss x μ) μ₀ T

/-- Every iterate of `projectedSWRIterates` is supported on $W$ when $\mu_0(W^c) = 0$ and
$\forall u, \mathrm{proj}(u) \in W$. -/
theorem projectedSWRIterates_compl_eq_zero {d n : ℕ} {X : Type*}
    (b : ℕ) (σ η C : ℝ) {W : Set (EuclideanSpace ℝ (Fin d))} (hW_meas : MeasurableSet W)
    {proj : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hproj : Measurable proj) (hproj_mem : ∀ u, proj u ∈ W)
    (gradLoss : EuclideanSpace ℝ (Fin d) → X → EuclideanSpace ℝ (Fin d))
    (x : Fin n → X) (μ₀ : Measure (EuclideanSpace ℝ (Fin d))) (hμ₀ : μ₀ Wᶜ = 0) (T : ℕ) :
    projectedSWRIterates b σ η C proj gradLoss x μ₀ T Wᶜ = 0 := by
  induction T with
  | zero =>
    simpa [projectedSWRIterates_def] using hμ₀
  | succ t _ =>
    rw [projectedSWRIterates_def, iteratedKernelPushforward_succ]
    exact projectedSWRStepOp_compl_eq_zero b σ η C hW_meas hproj hproj_mem gradLoss x _

/-- **Theorem 2 (`\label{Thm:DP_SGD_Replacement}`, divergence form, lines 321–327) and Main Theorem
(`\label{Them_informal}`, Eq. (5), lines 101–111)**:
after $T \in \mathbb{N}$ iterations, for any adjacent datasets $x, x' : \mathrm{Fin}\,n \to X$
and batch size $1 \le b \le n$, the hockey-stick divergence between the output distributions of
projected DP-SGD under sampling without replacement satisfies
$$\mathsf{E}_\varepsilon(\mathsf{K}_T \cdots \mathsf{K}_1 \mu_0 \Vert
  \mathsf{K}'_T \cdots \mathsf{K}'_1 \mu_0) \le
  \frac{1 - [(1 - p)\theta]^T}{1 - (1 - p)\theta}\, p\theta,$$
where $p = b / n$ and $\theta = \theta_\varepsilon((\mathrm{dia}(W) + 2\eta C) / \sigma)$. -/
theorem hockeyStickDiv_projectedSWRIterates_le {d n : ℕ} {X : Type*}
    {b : ℕ} (hb1 : 1 ≤ b) (hbn : b ≤ n)
    {σ η C ε : ℝ} (hσ : 0 < σ) (hη : 0 ≤ η) (hC : 0 ≤ C) (hε : 0 ≤ ε)
    {W : Set (EuclideanSpace ℝ (Fin d))} (hW_meas : MeasurableSet W)
    (hW : Bornology.IsBounded W)
    {proj : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hproj : Measurable proj) (hproj_mem : ∀ u, proj u ∈ W)
    {gradLoss : EuclideanSpace ℝ (Fin d) → X → EuclideanSpace ℝ (Fin d)}
    (hgrad : ∀ a, Measurable (fun w ↦ gradLoss w a))
    {x x' : Fin n → X} (hxx' : InformationTheory.AdjacentDatasets x x')
    (μ₀ : Measure (EuclideanSpace ℝ (Fin d))) [IsProbabilityMeasure μ₀] (hμ₀ : μ₀ Wᶜ = 0)
    (T : ℕ) :
    hockeyStickDiv ε (projectedSWRIterates b σ η C proj gradLoss x μ₀ T)
      (projectedSWRIterates b σ η C proj gradLoss x' μ₀ T) ≤
      dpSgdPrivacyBound ((b : ℝ) / (n : ℝ))
        (theta ε ((Metric.diam W + 2 * η * C) / σ)) T := by
  set p : ℝ := (b : ℝ) / (n : ℝ)
  set θ := theta ε ((Metric.diam W + 2 * η * C) / σ)
  have hp0 : 0 ≤ p := div_nonneg (Nat.cast_nonneg b) (Nat.cast_nonneg n)
  have hp1 : p ≤ 1 := div_le_one_of_le₀ (by exact_mod_cast hbn) (Nat.cast_nonneg n)
  have h_arg_nonneg : 0 ≤ (Metric.diam W + 2 * η * C) / σ :=
    div_nonneg (add_nonneg Metric.diam_nonneg (by positivity)) hσ.le
  have hθ0 : 0 ≤ θ := theta_nonneg hε h_arg_nonneg
  have hθ1 : θ < 1 := theta_lt_one hε h_arg_nonneg
  have ha0 : 0 ≤ (1 - p) * θ := mul_nonneg (sub_nonneg.mpr hp1) hθ0
  have ha1 : (1 - p) * θ ≠ 1 := by
    have hlt : (1 - p) * θ < 1 := by
      calc
        (1 - p) * θ ≤ 1 * θ := mul_le_mul_of_nonneg_right (by linarith) hθ0
        _ < 1 := by simpa using hθ1
    exact hlt.ne
  rw [projectedSWRIterates_def, projectedSWRIterates_def, dpSgdPrivacyBound_def]
  refine hockeyStickDiv_iteratedKernelPushforward_const_le hε
    (fun _ ↦ projectedSWRStepOp b σ η C proj gradLoss x)
    (fun _ ↦ projectedSWRStepOp b σ η C proj gradLoss x')
    μ₀ ha0 ha1 (p * θ) T fun t _ ↦ ?_
  rw [← projectedSWRIterates_def, ← projectedSWRIterates_def]
  have h_prob_x : IsProbabilityMeasure
      (projectedSWRIterates b σ η C proj gradLoss x μ₀ (t - 1)) :=
    isProbabilityMeasure_projectedSWRIterates hbn σ η C proj gradLoss x μ₀ (t - 1)
  have h_prob_x' : IsProbabilityMeasure
      (projectedSWRIterates b σ η C proj gradLoss x' μ₀ (t - 1)) :=
    isProbabilityMeasure_projectedSWRIterates hbn σ η C proj gradLoss x' μ₀ (t - 1)
  have h_supp_x : projectedSWRIterates b σ η C proj gradLoss x μ₀ (t - 1) Wᶜ = 0 :=
    projectedSWRIterates_compl_eq_zero b σ η C hW_meas hproj hproj_mem gradLoss x μ₀ hμ₀ (t - 1)
  have h_supp_x' : projectedSWRIterates b σ η C proj gradLoss x' μ₀ (t - 1) Wᶜ = 0 :=
    projectedSWRIterates_compl_eq_zero b σ η C hW_meas hproj hproj_mem gradLoss x' μ₀ hμ₀ (t - 1)
  exact hockeyStickDiv_projectedSWRStepOp_le hb1 hbn hσ hη hC hε hW hproj hgrad
    hxx' _ _ h_supp_x h_supp_x'

/-- **Theorem 2 (`\label{Thm:DP_SGD_Replacement}`, lines 321–327) and Main Theorem
(`\label{Them_informal}`, Eq. (5), lines 101–111)**:
let $\varepsilon \ge 0$ and $1 \le b \le n$. After $T \in \mathbb{N}$ iterations, projected DP-SGD
under sampling without replacement is $(\varepsilon, \delta_T)$-differentially private with
$$\delta_T = \frac{1 - [(1 - p)\theta]^T}{1 - (1 - p)\theta}\, p\theta,
  \qquad p = \frac{b}{n}, \qquad
  \theta = \theta_\varepsilon\!\left(\frac{\mathrm{dia}(W) + 2\eta C}{\sigma}\right).$$ -/
theorem isDifferentiallyPrivate_projectedSWRIterates {d n : ℕ} {X : Type*}
    {b : ℕ} (hb1 : 1 ≤ b) (hbn : b ≤ n)
    {σ η C ε : ℝ} (hσ : 0 < σ) (hη : 0 ≤ η) (hC : 0 ≤ C) (hε : 0 ≤ ε)
    {W : Set (EuclideanSpace ℝ (Fin d))} (hW_meas : MeasurableSet W)
    (hW : Bornology.IsBounded W)
    {proj : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hproj : Measurable proj) (hproj_mem : ∀ u, proj u ∈ W)
    {gradLoss : EuclideanSpace ℝ (Fin d) → X → EuclideanSpace ℝ (Fin d)}
    (hgrad : ∀ a, Measurable (fun w ↦ gradLoss w a))
    (μ₀ : Measure (EuclideanSpace ℝ (Fin d))) [IsProbabilityMeasure μ₀] (hμ₀ : μ₀ Wᶜ = 0)
    (T : ℕ) :
    InformationTheory.IsDifferentiallyPrivate
      (fun x : Fin n → X ↦ projectedSWRIterates b σ η C proj gradLoss x μ₀ T) ε
      (dpSgdPrivacyBound ((b : ℝ) / (n : ℝ))
        (theta ε ((Metric.diam W + 2 * η * C) / σ)) T) := by
  rw [InformationTheory.isDifferentiallyPrivate_iff]
  intro x x' hxx'
  have : IsProbabilityMeasure (projectedSWRIterates b σ η C proj gradLoss x μ₀ T) :=
    isProbabilityMeasure_projectedSWRIterates hbn σ η C proj gradLoss x μ₀ T
  have : IsProbabilityMeasure (projectedSWRIterates b σ η C proj gradLoss x' μ₀ T) :=
    isProbabilityMeasure_projectedSWRIterates hbn σ η C proj gradLoss x' μ₀ T
  have h1 := hockeyStickDiv_projectedSWRIterates_le hb1 hbn hσ hη hC hε hW_meas hW hproj
    hproj_mem hgrad hxx' μ₀ hμ₀ T
  have h2 := hockeyStickDiv_projectedSWRIterates_le hb1 hbn hσ hη hC hε hW_meas hW hproj
    hproj_mem hgrad hxx'.symm μ₀ hμ₀ T
  exact (isApproxIndistinguishable_iff_hockeyStickDiv_le
    ((hockeyStickDiv_nonneg _ _ _).trans h1) _ _).mpr ⟨h1, h2⟩

/-- Horizon-independent asymptotic differential privacy of projected DP-SGD under sampling without
replacement: for every iteration count $T \in \mathbb{N}$, projected DP-SGD under sampling without
replacement is $(\varepsilon, \delta_\infty)$-differentially private with
$\delta_\infty = \frac{p\theta}{1 - (1 - p)\theta} < 1$ where $p = b / n$. -/
theorem isDifferentiallyPrivate_projectedSWRIterates_asymptotic {d n : ℕ} {X : Type*}
    {b : ℕ} (hb1 : 1 ≤ b) (hbn : b ≤ n)
    {σ η C ε : ℝ} (hσ : 0 < σ) (hη : 0 ≤ η) (hC : 0 ≤ C) (hε : 0 ≤ ε)
    {W : Set (EuclideanSpace ℝ (Fin d))} (hW_meas : MeasurableSet W)
    (hW : Bornology.IsBounded W)
    {proj : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hproj : Measurable proj) (hproj_mem : ∀ u, proj u ∈ W)
    {gradLoss : EuclideanSpace ℝ (Fin d) → X → EuclideanSpace ℝ (Fin d)}
    (hgrad : ∀ a, Measurable (fun w ↦ gradLoss w a))
    (μ₀ : Measure (EuclideanSpace ℝ (Fin d))) [IsProbabilityMeasure μ₀] (hμ₀ : μ₀ Wᶜ = 0)
    (T : ℕ) :
    InformationTheory.IsDifferentiallyPrivate
      (fun x : Fin n → X ↦ projectedSWRIterates b σ η C proj gradLoss x μ₀ T) ε
      (dpSgdAsymptoticBound ((b : ℝ) / (n : ℝ))
        (theta ε ((Metric.diam W + 2 * η * C) / σ))) := by
  have hp0 : 0 ≤ (b : ℝ) / (n : ℝ) := div_nonneg (Nat.cast_nonneg b) (Nat.cast_nonneg n)
  have hp1 : (b : ℝ) / (n : ℝ) ≤ 1 := div_le_one_of_le₀ (by exact_mod_cast hbn) (Nat.cast_nonneg n)
  have h_arg_nonneg : 0 ≤ (Metric.diam W + 2 * η * C) / σ :=
    div_nonneg (add_nonneg Metric.diam_nonneg (by positivity)) hσ.le
  have hθ0 : 0 ≤ theta ε ((Metric.diam W + 2 * η * C) / σ) := theta_nonneg hε h_arg_nonneg
  have hθ1 : theta ε ((Metric.diam W + 2 * η * C) / σ) < 1 := theta_lt_one hε h_arg_nonneg
  exact (isDifferentiallyPrivate_projectedSWRIterates hb1 hbn hσ hη hC hε hW_meas hW hproj
    hproj_mem hgrad μ₀ hμ₀ T).mono le_rfl (dpSgdPrivacyBound_le_asymptotic hp0 hp1 hθ0 hθ1 T)

/-- **Appendix A implicit conversion corollary for Poisson-sampled projected DP-SGD
(Eq. (22), `\label{eq:eps_UB1}`, lines 470–475)**:
if $\varepsilon^*_\delta$ solves
$\theta_{\varepsilon^*_\delta}(r) = \frac{\delta}{p + (1 - p)\delta}$ with
$r = (\mathrm{dia}(W) + 2\eta C) / \sigma > 0$, then for every
$\varepsilon \ge \varepsilon^*_\delta$ with $\varepsilon \ge 0$ and every $T \in \mathbb{N}$,
projected DP-SGD under Poisson sampling is $(\varepsilon, \delta)$-differentially private after
$T$ iterations. -/
theorem isDifferentiallyPrivate_projectedPoissonIterates_of_theta_eq {d n : ℕ} {X : Type*}
    {σ η C p δ ε ε_star : ℝ} (hσ : 0 < σ) (hη : 0 ≤ η) (hC : 0 ≤ C)
    {W : Set (EuclideanSpace ℝ (Fin d))} (hW_meas : MeasurableSet W)
    (hW : Bornology.IsBounded W)
    (hr : 0 < (Metric.diam W + 2 * η * C) / σ)
    (hp0 : 0 < p) (hp1 : p ≤ 1) (hδ : 0 ≤ δ) (hε : 0 ≤ ε)
    (h_star : theta ε_star ((Metric.diam W + 2 * η * C) / σ) = δ / (p + (1 - p) * δ))
    (h_le : ε_star ≤ ε)
    {proj : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hproj : Measurable proj) (hproj_mem : ∀ u, proj u ∈ W)
    {gradLoss : EuclideanSpace ℝ (Fin d) → X → EuclideanSpace ℝ (Fin d)}
    (hgrad : ∀ a, Measurable (fun w ↦ gradLoss w a))
    (μ₀ : Measure (EuclideanSpace ℝ (Fin d))) [IsProbabilityMeasure μ₀] (hμ₀ : μ₀ Wᶜ = 0)
    (T : ℕ) :
    InformationTheory.IsDifferentiallyPrivate
      (fun x : Fin n → X ↦ projectedPoissonIterates σ η C p proj gradLoss x μ₀ T) ε δ :=
  (isDifferentiallyPrivate_projectedPoissonIterates hσ hη hC hp0.le hp1 hε hW_meas hW hproj
    hproj_mem hgrad μ₀ hμ₀ T).mono le_rfl
    (dpSgdPrivacyBound_le_of_eps_star_le hr hp0 hp1 hδ hε h_star h_le T)

/-- **Appendix A closed-form Gaussian quantile conversion corollary for Poisson-sampled projected
DP-SGD (Eq. (23), `\label{eq:eps_UB2}`, lines 475–479)**:
for any $\delta \in (0, 1)$, $p \in (0, 1]$, $r = (\mathrm{dia}(W) + 2\eta C) / \sigma > 0$,
$\varepsilon \ge 0$ with $\varepsilon \ge \overline{\varepsilon}_\delta(r, p)$, and every
$T \in \mathbb{N}$, projected DP-SGD under Poisson sampling is
$(\varepsilon, \delta)$-differentially private after $T$ iterations. -/
theorem isDifferentiallyPrivate_projectedPoissonIterates_epsQuantileUpperBound {d n : ℕ} {X : Type*}
    {σ η C p δ ε : ℝ} (hσ : 0 < σ) (hη : 0 ≤ η) (hC : 0 ≤ C)
    {W : Set (EuclideanSpace ℝ (Fin d))} (hW_meas : MeasurableSet W)
    (hW : Bornology.IsBounded W)
    (hr : 0 < (Metric.diam W + 2 * η * C) / σ)
    (hp0 : 0 < p) (hp1 : p ≤ 1) (hδ0 : 0 < δ) (hδ1 : δ < 1) (hε0 : 0 ≤ ε)
    (hε : epsQuantileUpperBound ((Metric.diam W + 2 * η * C) / σ) p δ ≤ ε)
    {proj : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hproj : Measurable proj) (hproj_mem : ∀ u, proj u ∈ W)
    {gradLoss : EuclideanSpace ℝ (Fin d) → X → EuclideanSpace ℝ (Fin d)}
    (hgrad : ∀ a, Measurable (fun w ↦ gradLoss w a))
    (μ₀ : Measure (EuclideanSpace ℝ (Fin d))) [IsProbabilityMeasure μ₀] (hμ₀ : μ₀ Wᶜ = 0)
    (T : ℕ) :
    InformationTheory.IsDifferentiallyPrivate
      (fun x : Fin n → X ↦ projectedPoissonIterates σ η C p proj gradLoss x μ₀ T) ε δ := by
  set r := (Metric.diam W + 2 * η * C) / σ
  have hθ0 : 0 ≤ theta ε r := theta_nonneg hε0 hr.le
  have hθ1 : theta ε r < 1 := theta_lt_one hε0 hr.le
  have hθ_le : theta ε r ≤ δ / (p + (1 - p) * δ) :=
    ((strictAnti_theta_left hr).antitone hε).trans
      (theta_epsQuantileUpperBound_lt hr hp0 hp1 hδ0 hδ1).le
  have h_bound : dpSgdPrivacyBound p (theta ε r) T ≤ δ :=
    (dpSgdPrivacyBound_le_asymptotic hp0.le hp1 hθ0 hθ1 T).trans
      ((dpSgdAsymptoticBound_le_iff hp0 hp1 hθ0 hθ1 hδ0.le).mpr hθ_le)
  exact (isDifferentiallyPrivate_projectedPoissonIterates hσ hη hC hp0.le hp1 hε0 hW_meas hW hproj
    hproj_mem hgrad μ₀ hμ₀ T).mono le_rfl h_bound

/-- **Appendix A implicit conversion corollary for projected DP-SGD under sampling without
replacement (Eq. (22), `\label{eq:eps_UB1}`, lines 461–475)**:
if $\varepsilon^*_\delta$ solves
$\theta_{\varepsilon^*_\delta}(r) = \frac{\delta}{p + (1 - p)\delta}$ with $p = b / n$ and
$r = (\mathrm{dia}(W) + 2\eta C) / \sigma > 0$, then for every
$\varepsilon \ge \varepsilon^*_\delta$ with $\varepsilon \ge 0$ and every $T \in \mathbb{N}$,
projected DP-SGD under sampling without replacement is $(\varepsilon, \delta)$-differentially
private after $T$ iterations. -/
theorem isDifferentiallyPrivate_projectedSWRIterates_of_theta_eq {d n : ℕ} {X : Type*}
    {b : ℕ} (hb1 : 1 ≤ b) (hbn : b ≤ n)
    {σ η C δ ε ε_star : ℝ} (hσ : 0 < σ) (hη : 0 ≤ η) (hC : 0 ≤ C)
    {W : Set (EuclideanSpace ℝ (Fin d))} (hW_meas : MeasurableSet W)
    (hW : Bornology.IsBounded W)
    (hr : 0 < (Metric.diam W + 2 * η * C) / σ)
    (hδ : 0 ≤ δ) (hε : 0 ≤ ε)
    (h_star : theta ε_star ((Metric.diam W + 2 * η * C) / σ) =
      δ / ((b : ℝ) / (n : ℝ) + (1 - (b : ℝ) / (n : ℝ)) * δ))
    (h_le : ε_star ≤ ε)
    {proj : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hproj : Measurable proj) (hproj_mem : ∀ u, proj u ∈ W)
    {gradLoss : EuclideanSpace ℝ (Fin d) → X → EuclideanSpace ℝ (Fin d)}
    (hgrad : ∀ a, Measurable (fun w ↦ gradLoss w a))
    (μ₀ : Measure (EuclideanSpace ℝ (Fin d))) [IsProbabilityMeasure μ₀] (hμ₀ : μ₀ Wᶜ = 0)
    (T : ℕ) :
    InformationTheory.IsDifferentiallyPrivate
      (fun x : Fin n → X ↦ projectedSWRIterates b σ η C proj gradLoss x μ₀ T) ε δ := by
  have hp0 : 0 < (b : ℝ) / (n : ℝ) :=
    div_pos (Nat.cast_pos.mpr (by omega)) (Nat.cast_pos.mpr (by omega))
  have hp1 : (b : ℝ) / (n : ℝ) ≤ 1 := div_le_one_of_le₀ (by exact_mod_cast hbn) (Nat.cast_nonneg n)
  exact (isDifferentiallyPrivate_projectedSWRIterates hb1 hbn hσ hη hC hε hW_meas hW hproj
    hproj_mem hgrad μ₀ hμ₀ T).mono le_rfl
    (dpSgdPrivacyBound_le_of_eps_star_le hr hp0 hp1 hδ hε h_star h_le T)

/-- **Appendix A closed-form Gaussian quantile conversion corollary for projected DP-SGD under
sampling without replacement (Eq. (23), `\label{eq:eps_UB2}`, lines 475–479)**:
for any $\delta \in (0, 1)$, $1 \le b \le n$, $p = b / n$,
$r = (\mathrm{dia}(W) + 2\eta C) / \sigma > 0$, $\varepsilon \ge 0$ with
$\varepsilon \ge \overline{\varepsilon}_\delta(r, p)$, and every $T \in \mathbb{N}$, projected
DP-SGD under sampling without replacement is $(\varepsilon, \delta)$-differentially private after
$T$ iterations. -/
theorem isDifferentiallyPrivate_projectedSWRIterates_epsQuantileUpperBound {d n : ℕ} {X : Type*}
    {b : ℕ} (hb1 : 1 ≤ b) (hbn : b ≤ n)
    {σ η C δ ε : ℝ} (hσ : 0 < σ) (hη : 0 ≤ η) (hC : 0 ≤ C)
    {W : Set (EuclideanSpace ℝ (Fin d))} (hW_meas : MeasurableSet W)
    (hW : Bornology.IsBounded W)
    (hr : 0 < (Metric.diam W + 2 * η * C) / σ)
    (hδ0 : 0 < δ) (hδ1 : δ < 1) (hε0 : 0 ≤ ε)
    (hε : epsQuantileUpperBound ((Metric.diam W + 2 * η * C) / σ) ((b : ℝ) / (n : ℝ)) δ ≤ ε)
    {proj : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hproj : Measurable proj) (hproj_mem : ∀ u, proj u ∈ W)
    {gradLoss : EuclideanSpace ℝ (Fin d) → X → EuclideanSpace ℝ (Fin d)}
    (hgrad : ∀ a, Measurable (fun w ↦ gradLoss w a))
    (μ₀ : Measure (EuclideanSpace ℝ (Fin d))) [IsProbabilityMeasure μ₀] (hμ₀ : μ₀ Wᶜ = 0)
    (T : ℕ) :
    InformationTheory.IsDifferentiallyPrivate
      (fun x : Fin n → X ↦ projectedSWRIterates b σ η C proj gradLoss x μ₀ T) ε δ := by
  set p : ℝ := (b : ℝ) / (n : ℝ)
  set r := (Metric.diam W + 2 * η * C) / σ
  have hp0 : 0 < p := div_pos (Nat.cast_pos.mpr (by omega)) (Nat.cast_pos.mpr (by omega))
  have hp1 : p ≤ 1 := div_le_one_of_le₀ (by exact_mod_cast hbn) (Nat.cast_nonneg n)
  have hθ0 : 0 ≤ theta ε r := theta_nonneg hε0 hr.le
  have hθ1 : theta ε r < 1 := theta_lt_one hε0 hr.le
  have hθ_le : theta ε r ≤ δ / (p + (1 - p) * δ) :=
    ((strictAnti_theta_left hr).antitone hε).trans
      (theta_epsQuantileUpperBound_lt hr hp0 hp1 hδ0 hδ1).le
  have h_bound : dpSgdPrivacyBound p (theta ε r) T ≤ δ :=
    (dpSgdPrivacyBound_le_asymptotic hp0.le hp1 hθ0 hθ1 T).trans
      ((dpSgdAsymptoticBound_le_iff hp0 hp1 hθ0 hθ1 hδ0.le).mpr hθ_le)
  exact (isDifferentiallyPrivate_projectedSWRIterates hb1 hbn hσ hη hC hε0 hW_meas hW hproj
    hproj_mem hgrad μ₀ hμ₀ T).mono le_rfl h_bound

end Papers.arxiv_2305_09903

end
