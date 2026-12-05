module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Davide Crapis, Ciamac C. Moallemi, Shouqiao
   Wang, "Optimal Dynamic Fees for Blockchain Resources", arXiv:2309.12735v1,
   https://arxiv.org/abs/2309.12735v1. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2309_12735.Model

/-!
# Uni-Dimensional and Bi-Dimensional Fee Market Implications and Empirical Performance Metrics

Formalization of Section 5 (`implications.tex`, , including Figure 1
) and Section 6 (`empirical-results.tex`, ) of
Crapis, Moallemi, and Wang (2023), *Optimal Dynamic Fees for Blockchain Resources*.

## Main declarations

- `Papers.arxiv_2309_12735.unidimOptimalUpdate`,
  `Papers.arxiv_2309_12735.add_unidimOptimalUpdate_eq_div`,
  `Papers.arxiv_2309_12735.unidimOptimalUpdate_clears_expected_demand`: uni-dimensional myopic
  optimal price update $u_k = -\beta^{-1}(a_{k+1} + \beta p_k - t)$ (Section 5.1, Eq. (10)) and
  its expected demand clearing property.
- `Papers.arxiv_2309_12735.unidimPredDemandStep`,
  `Papers.arxiv_2309_12735.unidimSignalToNoiseRatio`,
  `Papers.arxiv_2309_12735.unidimPriorWeight`, `Papers.arxiv_2309_12735.unidimObsWeight`,
  `Papers.arxiv_2309_12735.unidimPriorWeight_eq_snr_div`,
  `Papers.arxiv_2309_12735.unidimObsWeight_eq_inv_snr_add_one`: one-dimensional Kalman
  predictive demand recursion and signal-to-noise ratio $\mathrm{SNR}_k = \sigma_{\epsilon^y}^2 /
  (\alpha^2 \hat{\sigma}_k^2 + \sigma_{\epsilon^d}^2)$ weighting decomposition.
- `Papers.arxiv_2309_12735.unidimOptimalUpdate_strictMono_demand`,
  `Papers.arxiv_2309_12735.unidimOptimalUpdate_decreasing_sensitivity`,
  `Papers.arxiv_2309_12735.unidimOptimalUpdate_decreasing_sensitivity_of_pos_excess`:
  comparative statics showing the optimal update is strictly increasing in predicted demand and
  strictly decreasing in the magnitude of price sensitivity $|\beta|$.
- `Papers.arxiv_2309_12735.eip1559LearningRate`, `Papers.arxiv_2309_12735.eip1559Update`,
  `Papers.arxiv_2309_12735.targetDemandElasticity`,
  `Papers.arxiv_2309_12735.unidimOptimalPrice_eq_elasticity_form`,
  `Papers.arxiv_2309_12735.optimalEip1559StepSize`,
  `Papers.arxiv_2309_12735.eip1559Update_optimalEip1559StepSize`: EIP-1559 update rule
  (Eq. (11)), target demand elasticity $\eta_k = \beta p_k / t$, elasticity form of the optimal
  price update, and equivalence with an adaptive EIP-1559 step-size $\gamma_k^{\mathrm{opt}}$.
- `Papers.arxiv_2309_12735.bidimSensitivityMatrix`,
  `Papers.arxiv_2309_12735.predictedDemandDeviation`,
  `Papers.arxiv_2309_12735.bidimOptimalUpdateVec`,
  `Papers.arxiv_2309_12735.bidimSensitivityMatrix_mulVec_bidimOptimalUpdateVec`,
  `Papers.arxiv_2309_12735.bidimOptimalUpdateVec_clears_expected_demand`: bi-dimensional price
  sensitivity matrix $B$, predicted demand deviation $\Delta_k = a_{k+1} + B p_k - t$, and the
  expected-demand-clearing two-resource update $u_k^* = -B^{-1}\Delta_k$ (Section 5.2).
- `Papers.arxiv_2309_12735.bidimNetSensitivity1`,
  `Papers.arxiv_2309_12735.bidimOptimalUpdate1`,
  `Papers.arxiv_2309_12735.bidimOptimalUpdateVec_zero_eq_bidimOptimalUpdate1`,
  `Papers.arxiv_2309_12735.bidimOptimalUpdate1_zero_cross12`,
  `Papers.arxiv_2309_12735.bidimOptimalUpdate1_zero_cross21`,
  `Papers.arxiv_2309_12735.bidimOptimalUpdate1_complement_lt`,
  `Papers.arxiv_2309_12735.bidimOptimalUpdate1_substitute_gt`,
  `Papers.arxiv_2309_12735.lt_bidimNetSensitivity1_of_pos_cross`,
  `Papers.arxiv_2309_12735.eip4844IndependentUpdate`: Schur-complement net sensitivity
  $\beta_{11} - \beta_{21}\beta_{22}^{-1}\beta_{12}$, comparative statics for independent,
  complement, and substitute resources and the indirect feedback pathway of Figure 1, and the
  EIP-4844 decoupled update rule.
- `Papers.arxiv_2309_12735.bidimPaperDisplayedUpdateVec`,
  `Papers.arxiv_2309_12735.bidimPaperDisplayedUpdateVec_eq_neg`,
  `Papers.arxiv_2309_12735.bidimPaperDisplayedUpdateVec_doubles_deviation`,
  `Papers.arxiv_2309_12735.exists_bidimPaperDisplayedUpdate_suboptimal_counterexample`:
  comparison between the true optimal 2D update $-B^{-1}\Delta_k$ and the un-negated displayed
  formula $+B^{-1}\Delta_k$ in Section 5.2.
- `Papers.arxiv_2309_12735.sampleMean`, `Papers.arxiv_2309_12735.gasUsedBias`,
  `Papers.arxiv_2309_12735.gasUsedSD`, `Papers.arxiv_2309_12735.gasUsedRMSD`,
  `Papers.arxiv_2309_12735.gasUsedRMSD_sq_eq_bias_sq_add_sd_sq`,
  `Papers.arxiv_2309_12735.gasUsedRMSD_eq_sqrt_bias_sq_add_sd_sq`,
  `Papers.arxiv_2309_12735.exceedanceBlockFraction`, `Papers.arxiv_2309_12735.priceRMSU`,
  `Papers.arxiv_2309_12735.avg_target_sq_add_lam_priceRMSU_sq`,
  `Papers.arxiv_2309_12735.gasUsedRMSD_sq_add_lam_priceRMSU_sq_eq_finiteHorizonAvgCost`:
  empirical performance metrics from Section 6, exact bias-variance decomposition of root mean
  squared deviation, and bridge to the finite-horizon average control objective.

## Source correspondence

- Section 5.1 (`implications.tex` lines 11–56):
  - Eq. (10): `unidimOptimalUpdate`, `add_unidimOptimalUpdate_eq_div`,
    `unidimOptimalUpdate_clears_expected_demand`.
  - Predictive demand update (line 20) and item (i) (line 26): `unidimPredDemandStep`,
    `unidimSignalToNoiseRatio`, `unidimPriorWeight`, `unidimObsWeight`,
    `unidimPriorWeight_eq_snr_div`, `unidimObsWeight_eq_inv_snr_add_one`,
    `unidimPriorWeight_add_unidimObsWeight`.
  - Comparative statics item (ii) (line 27): `unidimOptimalUpdate_strictMono_demand`,
    `unidimOptimalUpdate_decreasing_sensitivity`,
    `unidimOptimalUpdate_decreasing_sensitivity_of_pos_excess`.
  - Eq. (11) (, lines 34–55): `eip1559LearningRate`, `eip1559Update`,
    `targetDemandElasticity`, `unidimOptimalPrice_eq_elasticity_form`,
    `optimalEip1559StepSize`, `eip1559Update_optimalEip1559StepSize`.
- Section 5.2 (`implications.tex` lines 57–130, Figure 1 ):
  - Matrix update (lines 61–76): `bidimSensitivityMatrix`, `det_bidimSensitivityMatrix`,
    `predictedDemandDeviation`, `bidimOptimalUpdateVec`,
    `bidimSensitivityMatrix_mulVec_bidimOptimalUpdateVec`,
    `bidimOptimalUpdateVec_clears_expected_demand`.
  - Component-1 Schur-complement update and scenarios (i)–(iii) (lines 78–96):
    `bidimNetSensitivity1`, `bidimOptimalUpdate1`,
    `bidimOptimalUpdateVec_zero_eq_bidimOptimalUpdate1`,
    `bidimOptimalUpdate1_zero_cross12`, `bidimOptimalUpdate1_zero_cross21`,
    `bidimOptimalUpdate1_complement_lt`, `bidimOptimalUpdate1_substitute_gt`,
    `lt_bidimNetSensitivity1_of_pos_cross`.
  - EIP-4844 independent update (lines 110–115): `eip4844IndependentUpdate`.
- Section 6 (`empirical-results.tex` lines 74–86, ):
  - Performance metrics: `sampleMean`, `gasUsedBias`, `gasUsedBias_eq_sampleMean_sub`,
    `gasUsedSD`, `gasUsedRMSD`, `gasUsedRMSD_sq_eq_bias_sq_add_sd_sq`,
    `gasUsedRMSD_eq_sqrt_bias_sq_add_sd_sq`, `exceedanceBlockFraction`, `priceRMSU`,
    `avg_target_sq_add_lam_priceRMSU_sq`,
    `gasUsedRMSD_sq_add_lam_priceRMSU_sq_eq_finiteHorizonAvgCost`.

## Implementation notes

In Section 5.2 (`implications.tex` lines 62–75), substituting $p_{k+1} = p_k + u_k$ into the
myopic optimal policy $p_{k+1}^* = B^{-1}(t - a_{k+1})$ of Theorem 1 gives
$u_k^* = -B^{-1}(a_{k+1} + B p_k - t) = -B^{-1}\Delta_k$, matching the uni-dimensional
update $u_k = -\beta^{-1}(a_{k+1} + \beta p_k - t)$ in Section 5.1 Eq. (10). When writing
$-B^{-1}$ explicitly for the $2 \times 2$ matrix
$B = \begin{bmatrix} \beta_{11} & \beta_{12} \\ \beta_{21} & \beta_{22} \end{bmatrix}$ in the
displayed equation on lines 62–75, both the adjugate entries and the determinant prefactor were
negated, yielding $+B^{-1}\Delta_k$ rather than $-B^{-1}\Delta_k$. The qualitative comparative
statics of Scenario (ii) hold for the negated update $u_k^* = -B^{-1}\Delta_k$
(`bidimOptimalUpdateVec`, `bidimOptimalUpdate1`), while `bidimPaperDisplayedUpdateVec` and
`exists_bidimPaperDisplayedUpdate_suboptimal_counterexample` record the comparison with the
un-negated displayed expression (see `Papers/arxiv_2309_12735/README.md`).
-/

public section

namespace Papers.arxiv_2309_12735

open Matrix MeasureTheory ProbabilityTheory

/-! ### Section 5.1: Uni-Dimensional Resource and Ethereum Gas -/

section UnidimensionalImplications

/-- Myopic optimal price update $u_k = -\beta^{-1}(a_{k+1} + \beta p_k - t)$ for a
uni-dimensional resource with constant price sensitivity $\beta$ (Section 5.1, Eq. (10),
). -/
noncomputable def unidimOptimalUpdate (β aNext pk t : ℝ) : ℝ :=
  - β⁻¹ * (aNext + β * pk - t)

/-- Definitional unfolding of `unidimOptimalUpdate β aNext pk t`. -/
lemma unidimOptimalUpdate_def (β aNext pk t : ℝ) :
    unidimOptimalUpdate β aNext pk t = - β⁻¹ * (aNext + β * pk - t) := by rfl

/-- Updating the current price $p_k$ by `unidimOptimalUpdate β aNext pk t` yields the
myopic target-clearing price $p_{k+1}^* = (t - a_{k+1}) / \beta$ when $\beta \ne 0$. -/
theorem add_unidimOptimalUpdate_eq_div {β : ℝ} (hβ : β ≠ 0) (aNext pk t : ℝ) :
    pk + unidimOptimalUpdate β aNext pk t = (t - aNext) / β := by
  rw [unidimOptimalUpdate_def]
  field_simp [hβ]
  ring

/-- The uni-dimensional optimal price update clears expected next-period demand to the target $t$:
$a_{k+1} + \beta (p_k + u_k^*) = t$ (`implications.tex` item (ii), line 27). -/
theorem unidimOptimalUpdate_clears_expected_demand {β : ℝ} (hβ : β ≠ 0) (aNext pk t : ℝ) :
    aNext + β * (pk + unidimOptimalUpdate β aNext pk t) = t := by
  rw [add_unidimOptimalUpdate_eq_div hβ, mul_div_cancel₀ _ hβ]
  ring

/-- One-dimensional Kalman predictive demand recursion
$a_{k+1} = (1 - \alpha)\mu^d + \alpha \left(
  \frac{\sigma_{\epsilon^y}^2}{\alpha^2 \hat{\sigma}_k^2 + \sigma_{\epsilon^d}^2 +
    \sigma_{\epsilon^y}^2} a_k +
  \frac{\alpha^2 \hat{\sigma}_k^2 + \sigma_{\epsilon^d}^2}{\alpha^2 \hat{\sigma}_k^2 +
    \sigma_{\epsilon^d}^2 + \sigma_{\epsilon^y}^2} (y_k - \beta p_k)
\right)$ (`implications.tex` line 20). -/
noncomputable def unidimPredDemandStep
    (α μd σdSq σySq σHatSq ak yk β pk : ℝ) : ℝ :=
  (1 - α) * μd +
    α * ((σySq / (α ^ 2 * σHatSq + σdSq + σySq)) * ak +
      ((α ^ 2 * σHatSq + σdSq) / (α ^ 2 * σHatSq + σdSq + σySq)) * (yk - β * pk))

/-- Definitional unfolding of `unidimPredDemandStep`. -/
lemma unidimPredDemandStep_def (α μd σdSq σySq σHatSq ak yk β pk : ℝ) :
    unidimPredDemandStep α μd σdSq σySq σHatSq ak yk β pk =
      (1 - α) * μd +
        α * ((σySq / (α ^ 2 * σHatSq + σdSq + σySq)) * ak +
          ((α ^ 2 * σHatSq + σdSq) / (α ^ 2 * σHatSq + σdSq + σySq)) * (yk - β * pk)) := by rfl

/-- Signal-to-noise ratio $\mathrm{SNR}_k = \sigma_{\epsilon^y}^2 /
(\alpha^2 \hat{\sigma}_k^2 + \sigma_{\epsilon^d}^2)$ governing the balance between prior belief
and new demand observations in the uni-dimensional Kalman filter (`implications.tex` item (i),
line 26). -/
noncomputable def unidimSignalToNoiseRatio (α σdSq σySq σHatSq : ℝ) : ℝ :=
  σySq / (α ^ 2 * σHatSq + σdSq)

/-- Definitional unfolding of `unidimSignalToNoiseRatio α σdSq σySq σHatSq`. -/
lemma unidimSignalToNoiseRatio_def (α σdSq σySq σHatSq : ℝ) :
    unidimSignalToNoiseRatio α σdSq σySq σHatSq = σySq / (α ^ 2 * σHatSq + σdSq) := by rfl

/-- Nonnegativity of `unidimSignalToNoiseRatio` when $\alpha^2 \hat{\sigma}_k^2 +
\sigma_{\epsilon^d}^2 > 0$ and $\sigma_{\epsilon^y}^2 \ge 0$. -/
theorem unidimSignalToNoiseRatio_nonneg {α σdSq σySq σHatSq : ℝ}
    (hpos : 0 < α ^ 2 * σHatSq + σdSq) (hσy : 0 ≤ σySq) :
    0 ≤ unidimSignalToNoiseRatio α σdSq σySq σHatSq :=
  div_nonneg hσy hpos.le

/-- Prior weight $\frac{\sigma_{\epsilon^y}^2}{\alpha^2 \hat{\sigma}_k^2 + \sigma_{\epsilon^d}^2 +
\sigma_{\epsilon^y}^2}$ assigned to the prior estimate $a_k$ in `unidimPredDemandStep`. -/
noncomputable def unidimPriorWeight (α σdSq σySq σHatSq : ℝ) : ℝ :=
  σySq / (α ^ 2 * σHatSq + σdSq + σySq)

/-- Definitional unfolding of `unidimPriorWeight α σdSq σySq σHatSq`. -/
lemma unidimPriorWeight_def (α σdSq σySq σHatSq : ℝ) :
    unidimPriorWeight α σdSq σySq σHatSq = σySq / (α ^ 2 * σHatSq + σdSq + σySq) := by rfl

/-- Observation weight $\frac{\alpha^2 \hat{\sigma}_k^2 + \sigma_{\epsilon^d}^2}{\alpha^2
\hat{\sigma}_k^2 + \sigma_{\epsilon^d}^2 + \sigma_{\epsilon^y}^2}$ assigned to the implied
demand observation $y_k - \beta p_k$ in `unidimPredDemandStep`. -/
noncomputable def unidimObsWeight (α σdSq σySq σHatSq : ℝ) : ℝ :=
  (α ^ 2 * σHatSq + σdSq) / (α ^ 2 * σHatSq + σdSq + σySq)

/-- Definitional unfolding of `unidimObsWeight α σdSq σySq σHatSq`. -/
lemma unidimObsWeight_def (α σdSq σySq σHatSq : ℝ) :
    unidimObsWeight α σdSq σySq σHatSq =
      (α ^ 2 * σHatSq + σdSq) / (α ^ 2 * σHatSq + σdSq + σySq) := by rfl

/-- Decomposition of `unidimPredDemandStep` in terms of `unidimPriorWeight` and
`unidimObsWeight`. -/
theorem unidimPredDemandStep_eq_weighted (α μd σdSq σySq σHatSq ak yk β pk : ℝ) :
    unidimPredDemandStep α μd σdSq σySq σHatSq ak yk β pk =
      (1 - α) * μd +
        α * (unidimPriorWeight α σdSq σySq σHatSq * ak +
          unidimObsWeight α σdSq σySq σHatSq * (yk - β * pk)) := by rfl

/-- The prior weight $\frac{\sigma_{\epsilon^y}^2}{\alpha^2 \hat{\sigma}_k^2 +
\sigma_{\epsilon^d}^2 + \sigma_{\epsilon^y}^2}$ equals $\frac{\mathrm{SNR}_k}{\mathrm{SNR}_k + 1}$
(`implications.tex` item (i), line 26). -/
theorem unidimPriorWeight_eq_snr_div {α σdSq σySq σHatSq : ℝ}
    (hpos : 0 < α ^ 2 * σHatSq + σdSq) (hσy : 0 ≤ σySq) :
    σySq / (α ^ 2 * σHatSq + σdSq + σySq) =
      unidimSignalToNoiseRatio α σdSq σySq σHatSq /
        (unidimSignalToNoiseRatio α σdSq σySq σHatSq + 1) := by
  rw [unidimSignalToNoiseRatio_def]
  have hne : α ^ 2 * σHatSq + σdSq ≠ 0 := hpos.ne'
  have hden : α ^ 2 * σHatSq + σdSq + σySq ≠ 0 := by linarith
  have hsnr_den : σySq / (α ^ 2 * σHatSq + σdSq) + 1 ≠ 0 := by
    have h0 : 0 ≤ σySq / (α ^ 2 * σHatSq + σdSq) := div_nonneg hσy hpos.le
    linarith
  field_simp [hne, hden, hsnr_den]
  ring

/-- The observation weight $\frac{\alpha^2 \hat{\sigma}_k^2 + \sigma_{\epsilon^d}^2}{\alpha^2
\hat{\sigma}_k^2 + \sigma_{\epsilon^d}^2 + \sigma_{\epsilon^y}^2}$ equals
$\frac{1}{\mathrm{SNR}_k + 1}$ (`implications.tex` item (i), line 26). -/
theorem unidimObsWeight_eq_inv_snr_add_one {α σdSq σySq σHatSq : ℝ}
    (hpos : 0 < α ^ 2 * σHatSq + σdSq) (hσy : 0 ≤ σySq) :
    (α ^ 2 * σHatSq + σdSq) / (α ^ 2 * σHatSq + σdSq + σySq) =
      1 / (unidimSignalToNoiseRatio α σdSq σySq σHatSq + 1) := by
  rw [unidimSignalToNoiseRatio_def]
  have hne : α ^ 2 * σHatSq + σdSq ≠ 0 := hpos.ne'
  have hden : α ^ 2 * σHatSq + σdSq + σySq ≠ 0 := by linarith
  have hsnr_den : σySq / (α ^ 2 * σHatSq + σdSq) + 1 ≠ 0 := by
    have h0 : 0 ≤ σySq / (α ^ 2 * σHatSq + σdSq) := div_nonneg hσy hpos.le
    linarith
  field_simp [hne, hden, hsnr_den]
  ring

/-- Nonnegativity of `unidimPriorWeight` when
$\alpha^2 \hat{\sigma}_k^2 + \sigma_{\epsilon^d}^2 > 0$ and $\sigma_{\epsilon^y}^2 \ge 0$. -/
theorem unidimPriorWeight_nonneg {α σdSq σySq σHatSq : ℝ}
    (hpos : 0 < α ^ 2 * σHatSq + σdSq) (hσy : 0 ≤ σySq) :
    0 ≤ unidimPriorWeight α σdSq σySq σHatSq := by
  rw [unidimPriorWeight_def]
  exact div_nonneg hσy (by linarith)

/-- Nonnegativity of `unidimObsWeight` when
$\alpha^2 \hat{\sigma}_k^2 + \sigma_{\epsilon^d}^2 > 0$ and $\sigma_{\epsilon^y}^2 \ge 0$. -/
theorem unidimObsWeight_nonneg {α σdSq σySq σHatSq : ℝ}
    (hpos : 0 < α ^ 2 * σHatSq + σdSq) (hσy : 0 ≤ σySq) :
    0 ≤ unidimObsWeight α σdSq σySq σHatSq := by
  rw [unidimObsWeight_def]
  exact div_nonneg hpos.le (by linarith)

/-- The prior and observation weights in the 1D Kalman demand update sum to $1$. -/
theorem unidimPriorWeight_add_unidimObsWeight {α σdSq σySq σHatSq : ℝ}
    (hpos : 0 < α ^ 2 * σHatSq + σdSq) (hσy : 0 ≤ σySq) :
    unidimPriorWeight α σdSq σySq σHatSq + unidimObsWeight α σdSq σySq σHatSq = 1 := by
  rw [unidimPriorWeight_def, unidimObsWeight_def, ← add_div]
  have hden : α ^ 2 * σHatSq + σdSq + σySq ≠ 0 := by linarith
  rw [add_comm σySq, div_self hden]

/-- When $\beta < 0$, the optimal price update $u_k^* = -\beta^{-1}(a_{k+1} + \beta p_k - t)$ is
strictly increasing in the predicted demand $a_{k+1}$ (`implications.tex` item (ii), line 27). -/
theorem unidimOptimalUpdate_strictMono_demand {β : ℝ} (hβ : β < 0) (pk t : ℝ) :
    StrictMono fun aNext ↦ unidimOptimalUpdate β aNext pk t := by
  intro a₁ a₂ ha
  simp only [unidimOptimalUpdate_def]
  have hβinv : 0 < -β⁻¹ := neg_pos.mpr (inv_lt_zero.mpr hβ)
  exact mul_lt_mul_of_pos_left (by linarith) hβinv

/-- For a fixed positive predicted excess demand $\Delta = a_{k+1} + \beta p_k - t > 0$, a larger
price-sensitivity magnitude $|\beta_2| > |\beta_1|$ ($\beta_1, \beta_2 < 0$) requires a strictly
smaller positive price update (`implications.tex` item (ii), line 27). -/
theorem unidimOptimalUpdate_decreasing_sensitivity_of_pos_excess
    {β₁ β₂ Δ : ℝ} (hβ₁ : β₁ < 0) (hβ₂ : β₂ < 0) (hmag : |β₁| < |β₂|) (hΔ : 0 < Δ) :
    - β₂⁻¹ * Δ < - β₁⁻¹ * Δ := by
  rw [abs_of_neg hβ₁, abs_of_neg hβ₂] at hmag
  have hpos₁ : 0 < -β₁ := neg_pos.mpr hβ₁
  have hinv : (-β₂)⁻¹ < (-β₁)⁻¹ := inv_strictAnti₀ hpos₁ hmag
  rw [inv_neg, inv_neg] at hinv
  exact mul_lt_mul_of_pos_right hinv hΔ

/-- Comparative statics of `unidimOptimalUpdate` with respect to price sensitivity magnitude:
when predicted demand at the benchmark exceeds target ($a_{k+1} - t > 0$), increasing sensitivity
magnitude from $|\beta_1|$ to $|\beta_2|$ ($\beta_1, \beta_2 < 0$) strictly decreases the required
price update (`implications.tex` item (ii), line 27). -/
theorem unidimOptimalUpdate_decreasing_sensitivity
    {β₁ β₂ aNext pk t : ℝ} (hβ₁ : β₁ < 0) (hβ₂ : β₂ < 0)
    (hmag : |β₁| < |β₂|) (hdev : 0 < aNext - t) :
    unidimOptimalUpdate (-|β₂|) (aNext - (-|β₂|) * pk) pk t <
      unidimOptimalUpdate (-|β₁|) (aNext - (-|β₁|) * pk) pk t := by
  have h₁ : -|β₁| = β₁ := by rw [abs_of_neg hβ₁, neg_neg]
  have h₂ : -|β₂| = β₂ := by rw [abs_of_neg hβ₂, neg_neg]
  rw [h₁, h₂, unidimOptimalUpdate_def, unidimOptimalUpdate_def]
  have hsimp₁ : aNext - β₁ * pk + β₁ * pk - t = aNext - t := by ring
  have hsimp₂ : aNext - β₂ * pk + β₂ * pk - t = aNext - t := by ring
  rw [hsimp₁, hsimp₂]
  exact unidimOptimalUpdate_decreasing_sensitivity_of_pos_excess hβ₁ hβ₂ hmag hdev

/-- Canonical EIP-1559 fixed learning rate $\gamma_k^{\mathrm{eip1559}} = 1 / 8$
(`implications.tex` line 37). -/
noncomputable def eip1559LearningRate : ℝ :=
  1 / 8

/-- Definitional unfolding of `eip1559LearningRate`. -/
lemma eip1559LearningRate_def : eip1559LearningRate = 1 / 8 := by rfl

/-- Positivity of `eip1559LearningRate`. -/
theorem eip1559LearningRate_pos : 0 < eip1559LearningRate := by
  rw [eip1559LearningRate_def]
  norm_num

/-- Generic EIP-1559 linear base-fee update rule
$p_{k+1} = p_k \left(1 + \gamma_k \frac{y_k - t}{t}\right)$
(Section 5.1, Eq. (11), ). -/
noncomputable def eip1559Update (γk t pk yk : ℝ) : ℝ :=
  pk * (1 + γk * ((yk - t) / t))

/-- Definitional unfolding of `eip1559Update γk t pk yk`. -/
lemma eip1559Update_def (γk t pk yk : ℝ) :
    eip1559Update γk t pk yk = pk * (1 + γk * ((yk - t) / t)) := by rfl

/-- When realized demand matches the target ($y_k = t$), `eip1559Update` leaves the price
unchanged (`eip1559Update γk t pk t = pk`). -/
@[simp] theorem eip1559Update_at_target (γk t pk : ℝ) :
    eip1559Update γk t pk t = pk := by
  simp [eip1559Update_def]

/-- Price elasticity of block $k$ demand at the target point $t$, defined by
$\eta_k = \beta p_k / t$ (`implications.tex` line 39). -/
noncomputable def targetDemandElasticity (β pk t : ℝ) : ℝ :=
  β * pk / t

/-- Definitional unfolding of `targetDemandElasticity β pk t`. -/
lemma targetDemandElasticity_def (β pk t : ℝ) :
    targetDemandElasticity β pk t = β * pk / t := by rfl

/-- When $\beta < 0$, $p_k > 0$, and $t > 0$, the target demand elasticity $\eta_k$ is strictly
negative and its absolute value is $|\eta_k| = -\beta p_k / t$. -/
theorem abs_targetDemandElasticity_of_neg {β pk t : ℝ}
    (hβ : β < 0) (hpk : 0 < pk) (ht : 0 < t) :
    |targetDemandElasticity β pk t| = -β * pk / t := by
  rw [targetDemandElasticity_def]
  have hneg : β * pk / t < 0 := div_neg_of_neg_of_pos (mul_neg_of_neg_of_pos hβ hpk) ht
  rw [abs_of_neg hneg]
  ring

/-- Elasticity representation of the uni-dimensional optimal next-period price
$p_k + u_k^* = p_k \left(1 + \frac{1}{|\eta_k|} \frac{a_{k+1} + \beta p_k - t}{t}\right)$
(`implications.tex` line 43). -/
theorem unidimOptimalPrice_eq_elasticity_form {β pk t : ℝ}
    (hβ : β < 0) (hpk : 0 < pk) (ht : 0 < t) (aNext : ℝ) :
    pk + unidimOptimalUpdate β aNext pk t =
      pk * (1 + (1 / |targetDemandElasticity β pk t|) * ((aNext + β * pk - t) / t)) := by
  rw [abs_targetDemandElasticity_of_neg hβ hpk ht, unidimOptimalUpdate_def]
  have hβne : β ≠ 0 := hβ.ne
  have hpkne : pk ≠ 0 := hpk.ne'
  have htne : t ≠ 0 := ht.ne'
  field_simp [hβne, hpkne, htne]

/-- Adaptive EIP-1559 step-size
$\gamma_k^{\mathrm{opt}} = \frac{1}{|\eta_k|} \frac{a_{k+1} + \beta p_k - t}{y_k - t}$
that makes the EIP-1559 update rule coincide with the optimal uni-dimensional price update
(`implications.tex` line 52). -/
noncomputable def optimalEip1559StepSize (β pk t aNext yk : ℝ) : ℝ :=
  (1 / |targetDemandElasticity β pk t|) * ((aNext + β * pk - t) / (yk - t))

/-- Definitional unfolding of `optimalEip1559StepSize β pk t aNext yk`. -/
lemma optimalEip1559StepSize_def (β pk t aNext yk : ℝ) :
    optimalEip1559StepSize β pk t aNext yk =
      (1 / |targetDemandElasticity β pk t|) * ((aNext + β * pk - t) / (yk - t)) := by rfl

/-- Evaluating the EIP-1559 rule `eip1559Update` with the adaptive step-size
`optimalEip1559StepSize` reproduces the optimal uni-dimensional price
$p_k + \mathrm{unidimOptimalUpdate}(\beta, a_{k+1}, p_k, t)$ whenever $y_k \ne t$
(`implications.tex` lines 50–55). -/
theorem eip1559Update_optimalEip1559StepSize {β pk t yk : ℝ}
    (hβ : β < 0) (hpk : 0 < pk) (ht : 0 < t) (hy : yk ≠ t) (aNext : ℝ) :
    eip1559Update (optimalEip1559StepSize β pk t aNext yk) t pk yk =
      pk + unidimOptimalUpdate β aNext pk t := by
  rw [unidimOptimalPrice_eq_elasticity_form hβ hpk ht aNext, eip1559Update_def,
    optimalEip1559StepSize_def]
  have hsub : yk - t ≠ 0 := sub_ne_zero.mpr hy
  congr 2
  rw [mul_assoc, div_mul_div_cancel₀ hsub]

end UnidimensionalImplications

/-! ### Section 5.2: Bi-Dimensional Resource and Ethereum Datagas -/

section BidimensionalImplications

/-- Bi-dimensional $2 \times 2$ price-sensitivity matrix
$B = \begin{bmatrix} \beta_{11} & \beta_{12} \\ \beta_{21} & \beta_{22} \end{bmatrix}$
indexed on `Fin 2` (`implications.tex` lines 61–76, Figure 1 ). -/
def bidimSensitivityMatrix (β11 β12 β21 β22 : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j ↦
    if i = 0 then (if j = 0 then β11 else β12) else (if j = 0 then β21 else β22)

/-- Definitional unfolding of `bidimSensitivityMatrix β11 β12 β21 β22`. -/
lemma bidimSensitivityMatrix_def (β11 β12 β21 β22 : ℝ) :
    bidimSensitivityMatrix β11 β12 β21 β22 =
      Matrix.of fun i j ↦
        if i = 0 then (if j = 0 then β11 else β12) else (if j = 0 then β21 else β22) := by rfl

/-- Entry `(i, j)` of `bidimSensitivityMatrix β11 β12 β21 β22`. -/
@[simp, grind =] lemma bidimSensitivityMatrix_apply (β11 β12 β21 β22 : ℝ) (i j : Fin 2) :
    bidimSensitivityMatrix β11 β12 β21 β22 i j =
      if i = 0 then (if j = 0 then β11 else β12) else (if j = 0 then β21 else β22) := by rfl

/-- Determinant $\det B = \beta_{11}\beta_{22} - \beta_{12}\beta_{21}$ of
`bidimSensitivityMatrix`. -/
theorem det_bidimSensitivityMatrix (β11 β12 β21 β22 : ℝ) :
    (bidimSensitivityMatrix β11 β12 β21 β22).det = β11 * β22 - β12 * β21 := by
  rw [Matrix.det_fin_two]
  simp

/-- Predicted demand deviation vector $\Delta_k = a_{k+1} + B p_k - t$ from the target resource
utilization vector $t$ (`implications.tex` line 77). -/
def predictedDemandDeviation {ι : Type*} [Fintype ι]
    (aNext : ι → ℝ) (B : Matrix ι ι ℝ) (pk t : ι → ℝ) : ι → ℝ :=
  aNext + B *ᵥ pk - t

/-- Definitional unfolding of `predictedDemandDeviation aNext B pk t`. -/
lemma predictedDemandDeviation_def {ι : Type*} [Fintype ι]
    (aNext : ι → ℝ) (B : Matrix ι ι ℝ) (pk t : ι → ℝ) :
    predictedDemandDeviation aNext B pk t = aNext + B *ᵥ pk - t := by rfl

/-- Coordinate `i` of `predictedDemandDeviation aNext B pk t`. -/
@[simp, grind =] lemma predictedDemandDeviation_apply {ι : Type*} [Fintype ι]
    (aNext : ι → ℝ) (B : Matrix ι ι ℝ) (pk t : ι → ℝ) (i : ι) :
    predictedDemandDeviation aNext B pk t i = aNext i + (B *ᵥ pk) i - t i := by rfl

/-- Optimal bi-dimensional price update vector
$u_k^* = -B^{-1}\Delta_k = \frac{1}{\beta_{11}\beta_{22} - \beta_{12}\beta_{21}}
  \begin{bmatrix} -\beta_{22} & \beta_{12} \\ \beta_{21} & -\beta_{11} \end{bmatrix} \Delta_k$
derived from Theorem 1 ($p_{k+1}^* = B^{-1}(t - a_{k+1}) = p_k - B^{-1}\Delta_k$). -/
noncomputable def bidimOptimalUpdateVec
    (β11 β12 β21 β22 : ℝ) (Δ : Fin 2 → ℝ) : Fin 2 → ℝ :=
  ((1 / (β11 * β22 - β12 * β21)) • bidimSensitivityMatrix (-β22) β12 β21 (-β11)) *ᵥ Δ

/-- Definitional unfolding of `bidimOptimalUpdateVec β11 β12 β21 β22 Δ`. -/
lemma bidimOptimalUpdateVec_def (β11 β12 β21 β22 : ℝ) (Δ : Fin 2 → ℝ) :
    bidimOptimalUpdateVec β11 β12 β21 β22 Δ =
      ((1 / (β11 * β22 - β12 * β21)) • bidimSensitivityMatrix (-β22) β12 β21 (-β11)) *ᵥ Δ := by rfl

/-- Coordinate `i` of `bidimOptimalUpdateVec β11 β12 β21 β22 Δ`. -/
@[simp, grind =] lemma bidimOptimalUpdateVec_apply
    (β11 β12 β21 β22 : ℝ) (Δ : Fin 2 → ℝ) (i : Fin 2) :
    bidimOptimalUpdateVec β11 β12 β21 β22 Δ i =
      (((1 / (β11 * β22 - β12 * β21)) •
        bidimSensitivityMatrix (-β22) β12 β21 (-β11)) *ᵥ Δ) i := by rfl

/-- Applying the sensitivity matrix $B$ to `bidimOptimalUpdateVec` yields $-\Delta$ whenever
$\det B = \beta_{11}\beta_{22} - \beta_{12}\beta_{21} \ne 0$. -/
theorem bidimSensitivityMatrix_mulVec_bidimOptimalUpdateVec {β11 β12 β21 β22 : ℝ}
    (hdet : β11 * β22 - β12 * β21 ≠ 0) (Δ : Fin 2 → ℝ) :
    bidimSensitivityMatrix β11 β12 β21 β22 *ᵥ bidimOptimalUpdateVec β11 β12 β21 β22 Δ = -Δ := by
  ext i
  have hcancel : (β11 * β22 - β12 * β21) * (1 / (β11 * β22 - β12 * β21)) = 1 :=
    mul_one_div_cancel hdet
  fin_cases i
  · simp only [Fin.zero_eta, bidimOptimalUpdateVec_def, Matrix.mulVec, dotProduct,
      Fin.sum_univ_two, Fin.isValue, Matrix.smul_apply, smul_eq_mul, bidimSensitivityMatrix_apply,
      ↓reduceIte, Fin.reduceEq, Pi.neg_apply]
    linear_combination -Δ 0 * hcancel
  · simp only [Fin.mk_one, bidimOptimalUpdateVec_def, Matrix.mulVec, dotProduct,
      Fin.sum_univ_two, Fin.isValue, Matrix.smul_apply, smul_eq_mul, bidimSensitivityMatrix_apply,
      ↓reduceIte, Fin.reduceEq, Pi.neg_apply]
    linear_combination -Δ 1 * hcancel

/-- The optimal bi-dimensional price update clears expected next-period resource demand for both
resources simultaneously: $a_{k+1} + B(p_k + u_k^*) = t$. -/
theorem bidimOptimalUpdateVec_clears_expected_demand {β11 β12 β21 β22 : ℝ}
    (hdet : β11 * β22 - β12 * β21 ≠ 0) (aNext pk t : Fin 2 → ℝ) :
    aNext +
      bidimSensitivityMatrix β11 β12 β21 β22 *ᵥ
        (pk + bidimOptimalUpdateVec β11 β12 β21 β22
          (predictedDemandDeviation aNext (bidimSensitivityMatrix β11 β12 β21 β22) pk t)) = t := by
  rw [Matrix.mulVec_add, bidimSensitivityMatrix_mulVec_bidimOptimalUpdateVec hdet,
    predictedDemandDeviation_def]
  abel

/-- Schur-complement net sensitivity $\beta_{11} - \beta_{21}\beta_{22}^{-1}\beta_{12}$ of
resource 1 demand to price 1 after accounting for the joint optimal adjustment of price 2
(`implications.tex` lines 79, 88, Figure 1 ). -/
noncomputable def bidimNetSensitivity1 (β11 β12 β21 β22 : ℝ) : ℝ :=
  β11 - β21 * β22⁻¹ * β12

/-- Definitional unfolding of `bidimNetSensitivity1 β11 β12 β21 β22`. -/
lemma bidimNetSensitivity1_def (β11 β12 β21 β22 : ℝ) :
    bidimNetSensitivity1 β11 β12 β21 β22 = β11 - β21 * β22⁻¹ * β12 := by rfl

/-- Relation between `bidimNetSensitivity1` and the determinant $\beta_{11}\beta_{22} -
\beta_{12}\beta_{21}$ when $\beta_{22} \ne 0$. -/
theorem bidimNetSensitivity1_eq_det_div {β11 β12 β21 β22 : ℝ} (hβ22 : β22 ≠ 0) :
    bidimNetSensitivity1 β11 β12 β21 β22 = (β11 * β22 - β12 * β21) / β22 := by
  rw [bidimNetSensitivity1_def]
  field_simp [hβ22]

/-- Optimal price update for resource 1 expressed via the Schur-complement net sensitivity:
$u_{k,1}^* = -\frac{\Delta_{k,1} - \beta_{12}\beta_{22}^{-1}\Delta_{k,2}}{\beta_{11} -
\beta_{21}\beta_{22}^{-1}\beta_{12}}$ (`implications.tex` line 79). -/
noncomputable def bidimOptimalUpdate1 (β11 β12 β21 β22 Δ1 Δ2 : ℝ) : ℝ :=
  - ((Δ1 - β12 * β22⁻¹ * Δ2) / bidimNetSensitivity1 β11 β12 β21 β22)

/-- Definitional unfolding of `bidimOptimalUpdate1 β11 β12 β21 β22 Δ1 Δ2`. -/
lemma bidimOptimalUpdate1_def (β11 β12 β21 β22 Δ1 Δ2 : ℝ) :
    bidimOptimalUpdate1 β11 β12 β21 β22 Δ1 Δ2 =
      - ((Δ1 - β12 * β22⁻¹ * Δ2) / bidimNetSensitivity1 β11 β12 β21 β22) := by rfl

/-- The first component (`0 : Fin 2`) of `bidimOptimalUpdateVec` coincides with the
Schur-complement formula `bidimOptimalUpdate1` whenever $\beta_{22} \ne 0$
(`implications.tex` lines 78–80). -/
theorem bidimOptimalUpdateVec_zero_eq_bidimOptimalUpdate1 {β11 β12 β21 β22 : ℝ}
    (hβ22 : β22 ≠ 0) (Δ : Fin 2 → ℝ) :
    bidimOptimalUpdateVec β11 β12 β21 β22 Δ 0 =
      bidimOptimalUpdate1 β11 β12 β21 β22 (Δ 0) (Δ 1) := by
  simp only [bidimOptimalUpdateVec_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two,
    Fin.isValue, Matrix.smul_apply, smul_eq_mul, bidimSensitivityMatrix_apply, ↓reduceIte,
    Fin.reduceEq, bidimOptimalUpdate1_def, bidimNetSensitivity1_eq_det_div hβ22]
  have hnum : Δ 0 - β12 * β22⁻¹ * Δ 1 = (β22 * Δ 0 - β12 * Δ 1) / β22 := by
    field_simp [hβ22]
  rw [hnum, div_div_div_cancel_right₀ hβ22]
  ring

/-- Scenario (i) (`implications.tex` lines 84–85): when resource 1 demand is independent of
price 2 ($\beta_{12} = 0$), the optimal update for price 1 reduces to the uni-dimensional formula
$-\Delta_{k,1} / \beta_{11}$. -/
theorem bidimOptimalUpdate1_zero_cross12 (β11 β21 β22 Δ1 Δ2 : ℝ) :
    bidimOptimalUpdate1 β11 0 β21 β22 Δ1 Δ2 = - Δ1 / β11 := by
  simp [bidimOptimalUpdate1_def, bidimNetSensitivity1_def, neg_div]

/-- Scenario (ii) (`implications.tex` lines 86–87): when resource 2 demand is independent of
price 1 ($\beta_{21} = 0$), the optimal update for price 1 is
$-(\Delta_{k,1} - \beta_{12}\beta_{22}^{-1}\Delta_{k,2}) / \beta_{11}$. -/
theorem bidimOptimalUpdate1_zero_cross21 (β11 β12 β22 Δ1 Δ2 : ℝ) :
    bidimOptimalUpdate1 β11 β12 0 β22 Δ1 Δ2 = - ((Δ1 - β12 * β22⁻¹ * Δ2) / β11) := by
  simp [bidimOptimalUpdate1_def, bidimNetSensitivity1_def]

/-- Scenario (ii), complement resources (`implications.tex` line 87): when $\beta_{11} < 0$,
$\beta_{22} < 0$, $\beta_{21} = 0$, and resource 2 has positive excess predicted demand
($\Delta_{k,2} > 0$), negative cross-sensitivity ($\beta_{12} < 0$, complements) adjusts the
optimal price 1 update strictly downwards relative to the uncoupled update
$-\Delta_{k,1}/\beta_{11}$. -/
theorem bidimOptimalUpdate1_complement_lt {β11 β12 β22 Δ1 Δ2 : ℝ}
    (hβ11 : β11 < 0) (hβ22 : β22 < 0) (hβ12 : β12 < 0) (hΔ2 : 0 < Δ2) :
    bidimOptimalUpdate1 β11 β12 0 β22 Δ1 Δ2 < - Δ1 / β11 := by
  rw [bidimOptimalUpdate1_zero_cross21]
  have hprod : 0 < β12 * β22⁻¹ * Δ2 :=
    mul_pos (mul_pos_of_neg_of_neg hβ12 (inv_lt_zero.mpr hβ22)) hΔ2
  have hdiv : (β12 * β22⁻¹ * Δ2) / β11 < 0 := div_neg_of_pos_of_neg hprod hβ11
  have hdecomp :
      - ((Δ1 - β12 * β22⁻¹ * Δ2) / β11) = - Δ1 / β11 + (β12 * β22⁻¹ * Δ2) / β11 := by
    ring
  linarith

/-- Scenario (ii), substitute resources (`implications.tex` line 87): when $\beta_{11} < 0$,
$\beta_{22} < 0$, $\beta_{21} = 0$, and resource 2 has positive excess predicted demand
($\Delta_{k,2} > 0$), positive cross-sensitivity ($\beta_{12} > 0$, substitutes) adjusts the
optimal price 1 update strictly upwards relative to the uncoupled update
$-\Delta_{k,1}/\beta_{11}$. -/
theorem bidimOptimalUpdate1_substitute_gt {β11 β12 β22 Δ1 Δ2 : ℝ}
    (hβ11 : β11 < 0) (hβ22 : β22 < 0) (hβ12 : 0 < β12) (hΔ2 : 0 < Δ2) :
    - Δ1 / β11 < bidimOptimalUpdate1 β11 β12 0 β22 Δ1 Δ2 := by
  rw [bidimOptimalUpdate1_zero_cross21]
  have hprod : β12 * β22⁻¹ * Δ2 < 0 :=
    mul_neg_of_neg_of_pos (mul_neg_of_pos_of_neg hβ12 (inv_lt_zero.mpr hβ22)) hΔ2
  have hdiv : 0 < (β12 * β22⁻¹ * Δ2) / β11 := div_pos_of_neg_of_neg hprod hβ11
  have hdecomp :
      - ((Δ1 - β12 * β22⁻¹ * Δ2) / β11) = - Δ1 / β11 + (β12 * β22⁻¹ * Δ2) / β11 := by
    ring
  linarith

/-- Scenario (iii) (`implications.tex` line 88, Figure 1 ): when both
cross-sensitivities are positive ($\beta_{12} > 0, \beta_{21} > 0$) and own-price sensitivity is
negative ($\beta_{22} < 0$), the indirect pathway $\beta_{21} \to \beta_{22}^{-1} \to \beta_{12}$
makes the net sensitivity $\beta_{11} - \beta_{21}\beta_{22}^{-1}\beta_{12}$ strictly greater
(less negative) than the direct own-price sensitivity $\beta_{11}$. -/
theorem lt_bidimNetSensitivity1_of_pos_cross {β11 β12 β21 β22 : ℝ}
    (hβ12 : 0 < β12) (hβ21 : 0 < β21) (hβ22 : β22 < 0) :
    β11 < bidimNetSensitivity1 β11 β12 β21 β22 := by
  rw [bidimNetSensitivity1_def]
  have hind : β21 * β22⁻¹ * β12 < 0 :=
    mul_neg_of_neg_of_pos (mul_neg_of_pos_of_neg hβ21 (inv_lt_zero.mpr hβ22)) hβ12
  linarith

/-- Decoupled bi-dimensional linear EIP-4844 price update rule updating datagas (coordinate `0`)
and execution gas (coordinate `1`) independently with fixed learning rate $1/8$
(`implications.tex` lines 110–115). -/
noncomputable def eip4844IndependentUpdate (t pk yk : Fin 2 → ℝ) : Fin 2 → ℝ :=
  fun i ↦ eip1559Update eip1559LearningRate (t i) (pk i) (yk i)

/-- Definitional unfolding of `eip4844IndependentUpdate t pk yk`. -/
lemma eip4844IndependentUpdate_def (t pk yk : Fin 2 → ℝ) :
    eip4844IndependentUpdate t pk yk =
      fun i ↦ eip1559Update eip1559LearningRate (t i) (pk i) (yk i) := by rfl

/-- Coordinate `i` of `eip4844IndependentUpdate t pk yk`. -/
@[simp, grind =] lemma eip4844IndependentUpdate_apply
    (t pk yk : Fin 2 → ℝ) (i : Fin 2) :
    eip4844IndependentUpdate t pk yk i =
      eip1559Update eip1559LearningRate (t i) (pk i) (yk i) := by rfl

/-- The un-negated displayed $2 \times 2$ price-update vector formula from Section 5.2
(`implications.tex` lines 62–75):
$\frac{1}{\beta_{12}\beta_{21} - \beta_{11}\beta_{22}}
  \begin{bmatrix} -\beta_{22} & \beta_{12} \\ \beta_{21} & -\beta_{11} \end{bmatrix} \Delta_k =
  +B^{-1}\Delta_k$. -/
noncomputable def bidimPaperDisplayedUpdateVec
    (β11 β12 β21 β22 : ℝ) (Δ : Fin 2 → ℝ) : Fin 2 → ℝ :=
  ((1 / (β12 * β21 - β11 * β22)) • bidimSensitivityMatrix (-β22) β12 β21 (-β11)) *ᵥ Δ

/-- Definitional unfolding of `bidimPaperDisplayedUpdateVec β11 β12 β21 β22 Δ`. -/
lemma bidimPaperDisplayedUpdateVec_def (β11 β12 β21 β22 : ℝ) (Δ : Fin 2 → ℝ) :
    bidimPaperDisplayedUpdateVec β11 β12 β21 β22 Δ =
      ((1 / (β12 * β21 - β11 * β22)) • bidimSensitivityMatrix (-β22) β12 β21 (-β11)) *ᵥ Δ := by rfl

/-- Coordinate `i` of `bidimPaperDisplayedUpdateVec β11 β12 β21 β22 Δ`. -/
@[simp, grind =] lemma bidimPaperDisplayedUpdateVec_apply
    (β11 β12 β21 β22 : ℝ) (Δ : Fin 2 → ℝ) (i : Fin 2) :
    bidimPaperDisplayedUpdateVec β11 β12 β21 β22 Δ i =
      (((1 / (β12 * β21 - β11 * β22)) •
        bidimSensitivityMatrix (-β22) β12 β21 (-β11)) *ᵥ Δ) i := by rfl

/-- Because `bidimPaperDisplayedUpdateVec` negates both the determinant denominator and the
adjugate matrix entries, it equals the exact negation of `bidimOptimalUpdateVec`. -/
theorem bidimPaperDisplayedUpdateVec_eq_neg (β11 β12 β21 β22 : ℝ) (Δ : Fin 2 → ℝ) :
    bidimPaperDisplayedUpdateVec β11 β12 β21 β22 Δ =
      - bidimOptimalUpdateVec β11 β12 β21 β22 Δ := by
  ext i
  simp only [bidimPaperDisplayedUpdateVec_apply, bidimOptimalUpdateVec_apply, Pi.neg_apply,
    Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.smul_apply, smul_eq_mul]
  have hdiv : 1 / (β12 * β21 - β11 * β22) = - (1 / (β11 * β22 - β12 * β21)) := by
    rw [← neg_sub (β11 * β22) (β12 * β21), div_neg]
  rw [hdiv]
  ring

/-- Multiplying `bidimPaperDisplayedUpdateVec` by $B$ produces $+\Delta$ rather than $-\Delta$. -/
theorem bidimSensitivityMatrix_mulVec_bidimPaperDisplayedUpdateVec {β11 β12 β21 β22 : ℝ}
    (hdet : β11 * β22 - β12 * β21 ≠ 0) (Δ : Fin 2 → ℝ) :
    bidimSensitivityMatrix β11 β12 β21 β22 *ᵥ
      bidimPaperDisplayedUpdateVec β11 β12 β21 β22 Δ = Δ := by
  rw [bidimPaperDisplayedUpdateVec_eq_neg, Matrix.mulVec_neg,
    bidimSensitivityMatrix_mulVec_bidimOptimalUpdateVec hdet, neg_neg]

/-- Applying `bidimPaperDisplayedUpdateVec` doubles the predicted demand deviation from target
($a_{k+1} + B(p_k + u_k^{\mathrm{disp}}) - t = 2\Delta_k$) instead of clearing it to zero. -/
theorem bidimPaperDisplayedUpdateVec_doubles_deviation {β11 β12 β21 β22 : ℝ}
    (hdet : β11 * β22 - β12 * β21 ≠ 0) (aNext pk t : Fin 2 → ℝ) :
    aNext +
      bidimSensitivityMatrix β11 β12 β21 β22 *ᵥ
        (pk + bidimPaperDisplayedUpdateVec β11 β12 β21 β22
          (predictedDemandDeviation aNext (bidimSensitivityMatrix β11 β12 β21 β22) pk t)) - t =
      (2 : ℝ) • predictedDemandDeviation aNext (bidimSensitivityMatrix β11 β12 β21 β22) pk t := by
  rw [Matrix.mulVec_add, bidimSensitivityMatrix_mulVec_bidimPaperDisplayedUpdateVec hdet]
  ext i
  simp only [predictedDemandDeviation_apply, Pi.add_apply, Pi.sub_apply, Pi.smul_apply,
    smul_eq_mul]
  ring

/-- The expected target deviation stage loss under `bidimOptimalUpdateVec` is identically zero
whenever $\det B \ne 0$. -/
theorem targetStageLoss_bidimOptimalUpdateVec_eq_zero {β11 β12 β21 β22 : ℝ}
    (hdet : β11 * β22 - β12 * β21 ≠ 0) (aNext pk t : Fin 2 → ℝ) :
    targetStageLoss
      (aNext + bidimSensitivityMatrix β11 β12 β21 β22 *ᵥ
        (pk + bidimOptimalUpdateVec β11 β12 β21 β22
          (predictedDemandDeviation aNext
            (bidimSensitivityMatrix β11 β12 β21 β22) pk t))) t = 0 := by
  rw [bidimOptimalUpdateVec_clears_expected_demand hdet, targetStageLoss_eq_zero_iff]

/-- The expected target deviation stage loss under `bidimPaperDisplayedUpdateVec` equals
$4\|\Delta_k\|_2^2$ whenever $\det B \ne 0$. -/
theorem targetStageLoss_bidimPaperDisplayedUpdateVec_eq_four_mul {β11 β12 β21 β22 : ℝ}
    (hdet : β11 * β22 - β12 * β21 ≠ 0) (aNext pk t : Fin 2 → ℝ) :
    targetStageLoss
      (aNext + bidimSensitivityMatrix β11 β12 β21 β22 *ᵥ
        (pk + bidimPaperDisplayedUpdateVec β11 β12 β21 β22
          (predictedDemandDeviation aNext (bidimSensitivityMatrix β11 β12 β21 β22) pk t))) t =
      4 * vecNormSq
        (predictedDemandDeviation aNext (bidimSensitivityMatrix β11 β12 β21 β22) pk t) := by
  rw [targetStageLoss_def, bidimPaperDisplayedUpdateVec_doubles_deviation hdet]
  simp only [vecNormSq_apply, Fin.sum_univ_two, Pi.smul_apply, smul_eq_mul]
  ring

/-- Concrete non-degenerate economic counterexample ($\beta_{11} = \beta_{22} = -2 < 0$,
$\beta_{12} = \beta_{21} = -1 < 0$, $\det B = 3 > 0$, positive prices $p_k > 0$, positive targets
$t > 0$, and positive predicted demands $a_{k+1} > 0$) demonstrating that
`bidimOptimalUpdateVec` achieves zero expected target deviation loss while the un-negated
displayed formula `bidimPaperDisplayedUpdateVec` incurs strictly positive loss
$4\|\Delta_k\|_2^2 > 0$. -/
theorem exists_bidimPaperDisplayedUpdate_suboptimal_counterexample :
    ∃ (β11 β12 β21 β22 : ℝ) (aNext pk t : Fin 2 → ℝ),
      β11 < 0 ∧ β22 < 0 ∧ β12 < 0 ∧ β21 < 0 ∧
      0 < β11 * β22 - β12 * β21 ∧
      (∀ i, 0 < pk i) ∧ (∀ i, 0 < t i) ∧ (∀ i, 0 < aNext i) ∧
      targetStageLoss
        (aNext + bidimSensitivityMatrix β11 β12 β21 β22 *ᵥ
          (pk + bidimOptimalUpdateVec β11 β12 β21 β22
            (predictedDemandDeviation aNext
              (bidimSensitivityMatrix β11 β12 β21 β22) pk t))) t = 0 ∧
      0 < targetStageLoss
        (aNext + bidimSensitivityMatrix β11 β12 β21 β22 *ᵥ
          (pk + bidimPaperDisplayedUpdateVec β11 β12 β21 β22
            (predictedDemandDeviation aNext
              (bidimSensitivityMatrix β11 β12 β21 β22) pk t))) t := by
  refine ⟨-2, -1, -1, -2, (fun _ ↦ 20), (fun _ ↦ 2), (fun _ ↦ 10),
    by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    fun _ ↦ by norm_num, fun _ ↦ by norm_num, fun _ ↦ by norm_num, ?_, ?_⟩
  · exact targetStageLoss_bidimOptimalUpdateVec_eq_zero (by norm_num) _ _ _
  · rw [targetStageLoss_bidimPaperDisplayedUpdateVec_eq_four_mul (by norm_num)]
    simp [vecNormSq_apply, Fin.sum_univ_two, predictedDemandDeviation_apply,
      Matrix.mulVec, dotProduct]
    norm_num

/-- Alias of `exists_bidimPaperDisplayedUpdate_suboptimal_counterexample`. -/
theorem exists_bidimPaperDisplayedUpdate_counterexample :
    ∃ (β11 β12 β21 β22 : ℝ) (aNext pk t : Fin 2 → ℝ),
      β11 < 0 ∧ β22 < 0 ∧ β12 < 0 ∧ β21 < 0 ∧
      0 < β11 * β22 - β12 * β21 ∧
      (∀ i, 0 < pk i) ∧ (∀ i, 0 < t i) ∧ (∀ i, 0 < aNext i) ∧
      targetStageLoss
        (aNext + bidimSensitivityMatrix β11 β12 β21 β22 *ᵥ
          (pk + bidimOptimalUpdateVec β11 β12 β21 β22
            (predictedDemandDeviation aNext
              (bidimSensitivityMatrix β11 β12 β21 β22) pk t))) t = 0 ∧
      0 < targetStageLoss
        (aNext + bidimSensitivityMatrix β11 β12 β21 β22 *ᵥ
          (pk + bidimPaperDisplayedUpdateVec β11 β12 β21 β22
            (predictedDemandDeviation aNext
              (bidimSensitivityMatrix β11 β12 β21 β22) pk t))) t :=
  exists_bidimPaperDisplayedUpdate_suboptimal_counterexample

end BidimensionalImplications

/-! ### Section 6: Empirical Performance Metrics -/

section EmpiricalMetrics

/-- Sample mean $\bar{y} = \frac{1}{T} \sum_{k=1}^T y_k$ of a finite sample of $T$ block resource
observations (`empirical-results.tex` lines 75–78). -/
noncomputable def sampleMean {T : ℕ} (y : Fin T → ℝ) : ℝ :=
  (T : ℝ)⁻¹ * ∑ k : Fin T, y k

/-- Definitional unfolding of `sampleMean y`. -/
lemma sampleMean_def {T : ℕ} (y : Fin T → ℝ) :
    sampleMean y = (T : ℝ)⁻¹ * ∑ k : Fin T, y k := by rfl

/-- Sum of deviations $\sum_{k=1}^T (y_k - \bar{y}) = 0$ from the sample mean when $T > 0$. -/
theorem sum_sub_sampleMean_eq_zero {T : ℕ} (hT : 0 < T) (y : Fin T → ℝ) :
    ∑ k : Fin T, (y k - sampleMean y) = 0 := by
  have hTne : (T : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hT.ne'
  rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul, sampleMean_def, ← mul_assoc, mul_inv_cancel₀ hTne, one_mul, sub_self]

/-- Gas Used Bias $\mathbf{Bias}(y, t) = \frac{1}{T} \sum_{k=1}^T (y_k - t)$, measuring the
average deviation of gas used from the target $t$ (`empirical-results.tex` line 75). -/
noncomputable def gasUsedBias {T : ℕ} (y : Fin T → ℝ) (t : ℝ) : ℝ :=
  (T : ℝ)⁻¹ * ∑ k : Fin T, (y k - t)

/-- Definitional unfolding of `gasUsedBias y t`. -/
lemma gasUsedBias_def {T : ℕ} (y : Fin T → ℝ) (t : ℝ) :
    gasUsedBias y t = (T : ℝ)⁻¹ * ∑ k : Fin T, (y k - t) := by rfl

/-- For a non-empty sample ($T > 0$), `gasUsedBias y t` equals the sample mean minus the target:
$\mathbf{Bias}(y, t) = \bar{y} - t$. -/
theorem gasUsedBias_eq_sampleMean_sub {T : ℕ} (hT : 0 < T) (y : Fin T → ℝ) (t : ℝ) :
    gasUsedBias y t = sampleMean y - t := by
  have hTne : (T : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hT.ne'
  rw [gasUsedBias_def, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul, mul_sub, ← sampleMean_def, ← mul_assoc,
    inv_mul_cancel₀ hTne, one_mul]

/-- Gas Used Standard Deviation
$\mathbf{SD}(y) = \sqrt{\frac{1}{T} \sum_{k=1}^T (y_k - \bar{y})^2}$
(`empirical-results.tex` line 76). -/
noncomputable def gasUsedSD {T : ℕ} (y : Fin T → ℝ) : ℝ :=
  Real.sqrt ((T : ℝ)⁻¹ * ∑ k : Fin T, (y k - sampleMean y) ^ 2)

/-- Definitional unfolding of `gasUsedSD y`. -/
lemma gasUsedSD_def {T : ℕ} (y : Fin T → ℝ) :
    gasUsedSD y = Real.sqrt ((T : ℝ)⁻¹ * ∑ k : Fin T, (y k - sampleMean y) ^ 2) := by rfl

/-- Nonnegativity of `gasUsedSD y`. -/
theorem gasUsedSD_nonneg {T : ℕ} (y : Fin T → ℝ) : 0 ≤ gasUsedSD y :=
  Real.sqrt_nonneg _

/-- Squared sample standard deviation
$\mathbf{SD}(y)^2 = \frac{1}{T} \sum_{k=1}^T (y_k - \bar{y})^2$. -/
theorem gasUsedSD_sq {T : ℕ} (y : Fin T → ℝ) :
    gasUsedSD y ^ 2 = (T : ℝ)⁻¹ * ∑ k : Fin T, (y k - sampleMean y) ^ 2 := by
  rw [gasUsedSD_def, Real.sq_sqrt]
  exact mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg T))
    (Finset.sum_nonneg fun k _ ↦ sq_nonneg _)

/-- Root Mean Squared Deviation of gas used from target
$\mathbf{RMSD}(y, t) = \sqrt{\frac{1}{T} \sum_{k=1}^T (y_k - t)^2}$
(`empirical-results.tex` lines 77–78). -/
noncomputable def gasUsedRMSD {T : ℕ} (y : Fin T → ℝ) (t : ℝ) : ℝ :=
  Real.sqrt ((T : ℝ)⁻¹ * ∑ k : Fin T, (y k - t) ^ 2)

/-- Definitional unfolding of `gasUsedRMSD y t`. -/
lemma gasUsedRMSD_def {T : ℕ} (y : Fin T → ℝ) (t : ℝ) :
    gasUsedRMSD y t = Real.sqrt ((T : ℝ)⁻¹ * ∑ k : Fin T, (y k - t) ^ 2) := by rfl

/-- Nonnegativity of `gasUsedRMSD y t`. -/
theorem gasUsedRMSD_nonneg {T : ℕ} (y : Fin T → ℝ) (t : ℝ) : 0 ≤ gasUsedRMSD y t :=
  Real.sqrt_nonneg _

/-- Squared root mean squared deviation
$\mathbf{RMSD}(y, t)^2 = \frac{1}{T} \sum_{k=1}^T (y_k - t)^2$. -/
theorem gasUsedRMSD_sq {T : ℕ} (y : Fin T → ℝ) (t : ℝ) :
    gasUsedRMSD y t ^ 2 = (T : ℝ)⁻¹ * ∑ k : Fin T, (y k - t) ^ 2 := by
  rw [gasUsedRMSD_def, Real.sq_sqrt]
  exact mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg T))
    (Finset.sum_nonneg fun k _ ↦ sq_nonneg _)

/-- Squared bias-variance decomposition of root mean squared deviation:
$\mathbf{RMSD}(y, t)^2 = \mathbf{Bias}(y, t)^2 + \mathbf{SD}(y)^2$ for $T > 0$
(`empirical-results.tex` line 78). -/
theorem gasUsedRMSD_sq_eq_bias_sq_add_sd_sq {T : ℕ} (hT : 0 < T) (y : Fin T → ℝ) (t : ℝ) :
    gasUsedRMSD y t ^ 2 = gasUsedBias y t ^ 2 + gasUsedSD y ^ 2 := by
  have hTne : (T : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hT.ne'
  rw [gasUsedRMSD_sq, gasUsedSD_sq, gasUsedBias_eq_sampleMean_sub hT]
  have hsum :
      (∑ k : Fin T, (y k - t) ^ 2) =
        (∑ k : Fin T, (y k - sampleMean y) ^ 2) +
          2 * (sampleMean y - t) * (∑ k : Fin T, (y k - sampleMean y)) +
          (T : ℝ) * (sampleMean y - t) ^ 2 := by
    have hpt : ∀ k : Fin T,
        (y k - t) ^ 2 =
          (y k - sampleMean y) ^ 2 + 2 * (sampleMean y - t) * (y k - sampleMean y) +
            (sampleMean y - t) ^ 2 := fun k ↦ by ring
    simp_rw [hpt, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  rw [hsum, sum_sub_sampleMean_eq_zero hT, mul_zero, add_zero, mul_add, ← mul_assoc,
    inv_mul_cancel₀ hTne, one_mul, add_comm]

/-- Bias-variance identity for root mean squared deviation:
$\mathbf{RMSD}(y, t) = \sqrt{\mathbf{Bias}(y, t)^2 + \mathbf{SD}(y)^2}$ for $T > 0$
(`empirical-results.tex` line 78). -/
theorem gasUsedRMSD_eq_sqrt_bias_sq_add_sd_sq {T : ℕ} (hT : 0 < T) (y : Fin T → ℝ) (t : ℝ) :
    gasUsedRMSD y t = Real.sqrt (gasUsedBias y t ^ 2 + gasUsedSD y ^ 2) := by
  rw [← gasUsedRMSD_sq_eq_bias_sq_add_sd_sq hT, Real.sqrt_sq (gasUsedRMSD_nonneg y t)]

/-- Fraction of blocks in a sample of length $T$ whose resource usage $y_k$ strictly exceeds a
threshold $c$ (e.g., $\phi_{0.95}(y)$ for $95\%$-full blocks with $c = 28.5 \times 10^6$ gas,
`empirical-results.tex` line 80). -/
noncomputable def exceedanceBlockFraction {T : ℕ} (c : ℝ) [DecidablePred (c < ·)]
    (y : Fin T → ℝ) : ℝ :=
  (T : ℝ)⁻¹ * ((Finset.univ.filter fun k : Fin T ↦ c < y k).card : ℝ)

/-- Definitional unfolding of `exceedanceBlockFraction c y`. -/
lemma exceedanceBlockFraction_def {T : ℕ} (c : ℝ) [DecidablePred (c < ·)] (y : Fin T → ℝ) :
    exceedanceBlockFraction c y =
      (T : ℝ)⁻¹ * ((Finset.univ.filter fun k : Fin T ↦ c < y k).card : ℝ) := by rfl

/-- Nonnegativity of `exceedanceBlockFraction c y`. -/
theorem exceedanceBlockFraction_nonneg {T : ℕ} (c : ℝ) [DecidablePred (c < ·)]
    (y : Fin T → ℝ) :
    0 ≤ exceedanceBlockFraction c y :=
  mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg T)) (Nat.cast_nonneg _)

/-- Upper bound `exceedanceBlockFraction c y ≤ 1`. -/
theorem exceedanceBlockFraction_le_one {T : ℕ} (c : ℝ) [DecidablePred (c < ·)]
    (y : Fin T → ℝ) :
    exceedanceBlockFraction c y ≤ 1 := by
  rw [exceedanceBlockFraction_def]
  rcases eq_or_ne T 0 with rfl | hT
  · simp
  · have hTpos : (0 : ℝ) < T := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hT)
    rw [inv_mul_le_iff₀ hTpos, mul_one]
    exact Nat.cast_le.mpr ((Finset.card_le_univ _).trans_eq (Fintype.card_fin T))

/-- Root Mean Squared Update of prices
$\mathbf{RMSU}(p) = \sqrt{\frac{1}{T} \sum_{k=0}^{T-1} (p_{k+1} - p_k)^2}$
over a sample of $T$ block transitions (`empirical-results.tex` lines 81–85). -/
noncomputable def priceRMSU (T : ℕ) (p : ℕ → ℝ) : ℝ :=
  Real.sqrt ((T : ℝ)⁻¹ * ∑ k ∈ Finset.range T, (p (k + 1) - p k) ^ 2)

/-- Definitional unfolding of `priceRMSU T p`. -/
lemma priceRMSU_def (T : ℕ) (p : ℕ → ℝ) :
    priceRMSU T p = Real.sqrt ((T : ℝ)⁻¹ * ∑ k ∈ Finset.range T, (p (k + 1) - p k) ^ 2) := by rfl

/-- Nonnegativity of `priceRMSU T p`. -/
theorem priceRMSU_nonneg (T : ℕ) (p : ℕ → ℝ) : 0 ≤ priceRMSU T p :=
  Real.sqrt_nonneg _

/-- Squared root mean squared price update
$\mathbf{RMSU}(p)^2 = \frac{1}{T} \sum_{k=0}^{T-1} (p_{k+1} - p_k)^2$. -/
theorem priceRMSU_sq (T : ℕ) (p : ℕ → ℝ) :
    priceRMSU T p ^ 2 = (T : ℝ)⁻¹ * ∑ k ∈ Finset.range T, (p (k + 1) - p k) ^ 2 := by
  rw [priceRMSU_def, Real.sq_sqrt]
  exact mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg T))
    (Finset.sum_nonneg fun k _ ↦ sq_nonneg _)

/-- The weighted combination of average squared target deviation and $\lambda \cdot
\mathbf{RMSU}(p)^2$ equals the 1D finite-horizon average quadratic control objective
$\frac{1}{T} \sum_{k=0}^{T-1} ((y_{k+1} - t)^2 + \lambda (p_{k+1} - p_k)^2)$. -/
theorem avg_target_sq_add_lam_priceRMSU_sq (T : ℕ) (lam t : ℝ) (y p : ℕ → ℝ) :
    (T : ℝ)⁻¹ * (∑ k ∈ Finset.range T, (y (k + 1) - t) ^ 2) + lam * priceRMSU T p ^ 2 =
      (T : ℝ)⁻¹ *
        ∑ k ∈ Finset.range T, ((y (k + 1) - t) ^ 2 + lam * (p (k + 1) - p k) ^ 2) := by
  rw [priceRMSU_sq, Finset.sum_add_distrib, ← Finset.mul_sum, mul_add]
  ring

/-- Bridge theorem connecting the Section 6 empirical metrics
$\mathbf{RMSD}(y, t)^2 + \lambda \mathbf{RMSU}(p)^2$ directly to the uni-dimensional
(`Unit`-indexed) finite-horizon average control objective `finiteHorizonAvgCost` from Section 2. -/
theorem gasUsedRMSD_sq_add_lam_priceRMSU_sq_eq_finiteHorizonAvgCost
    (T : ℕ) (lam t : ℝ) (y p : ℕ → ℝ) :
    gasUsedRMSD (fun k : Fin T ↦ y (k.1 + 1)) t ^ 2 + lam * priceRMSU T p ^ 2 =
      finiteHorizonAvgCost lam (fun _ : Unit ↦ t)
        (fun k _ ↦ y k) (fun k _ ↦ p k) T := by
  rw [gasUsedRMSD_sq, Fin.sum_univ_eq_sum_range (fun k ↦ (y (k + 1) - t) ^ 2) T]
  rw [avg_target_sq_add_lam_priceRMSU_sq]
  simp only [finiteHorizonAvgCost_def, finiteHorizonTotalCost_def, weightedStageLoss_apply,
    Fintype.univ_punit, Finset.sum_singleton, sq]

end EmpiricalMetrics

end Papers.arxiv_2309_12735
