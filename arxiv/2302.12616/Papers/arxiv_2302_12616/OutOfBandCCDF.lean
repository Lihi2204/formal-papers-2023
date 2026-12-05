module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: L. Yashvanth, Chandra R. Murthy, "Does an
   IRS Degrade Out-of-Band Performance?", arXiv:2302.12616 (v1),
   https://arxiv.org/abs/2302.12616, DOI: https://doi.org/10.1109/SPAWC53906.2023.10304535.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2302_12616.OutOfBandMoments
public import TauCeti.Probability.StochasticOrder

/-!
# Closed-Form CCDF of $Z_N^{(Y)}$ and Stochastic Dominance Analysis

This module formalizes Theorem 2 (`\label{thm:exact_ccdf}`), its consequences on lines 195–200,
and Proposition 1 (`\label{prop:stochastic_dominance_sub_6}`) — together with verified errata
counterexamples and sharp repairs — of L. Yashvanth and C. R. Murthy, *"Does an IRS Degrade
Out-of-Band Performance?"* (`arXiv:2302.12616v1`):

1. **Closed-Form Asymptotic CCDF of $Z_N^{(Y)}$ (`\label{thm:exact_ccdf}`)**:
   - `oobGainOffsetCCDF`, `asymptoticMeanCCDF_eq_oobGainOffsetCCDF`, `oobGainOffsetLaw`
     (asymptotic asymmetric Laplace law for $N > 0$), and `oobGainOffsetPiecewiseLaw`
     (matching Equation `\label{eq:snr_offset}` at $N = 0$ via `expMeasure β_d⁻¹`).
   - Exact CCDF and CDF identities (`measureCCDF_oobGainOffsetLaw_eq_oobGainOffsetCCDF`,
     `ccdf_eq_oobGainOffsetCCDF`, `oobGainOffsetCCDF_zero`, `cdf_oobGainOffsetLaw_zero`,
     `tendsto_oobGainOffsetCCDF_zero_one`).
2. **Repaired Asymptotic Stochastic Dominance and Erratum Counterexamples
   (`\label{prop:stochastic_dominance_sub_6}`)**:
   - Repaired asymptotic dominance for $0 < N < M$: `oobGainOffsetCCDF_le_of_le`,
     `oobGainOffsetCCDF_lt_of_lt`, `cdf_oobGainOffsetPiecewiseLaw_le_of_pos_le`,
     `exists_isCoupling_oobGainOffsetPiecewiseLaw_of_pos_le`.
   - **Erratum 1 ($N = 0$)**: under Equation `\label{eq:snr_offset}`, $Z_0^{(Y)} = |h_{d,q}|^2
     \ge 0$ a.s., so Proposition 1 fails at $N = 0$ vs. any $M > 0$ both under the Theorem 2
     asymptotic law (`measureCCDF_oobGainOffsetPiecewiseLaw_lt_zero`) and under the exact
     correlated Gaussian law (`measureCCDF_correlatedGainOffsetLaw_lt_expMeasure_zero`).
   - **Erratum 2 (exact correlated Gaussian model for $0 < N < M$ on $z < 0$)**: strict CCDF
     monotonicity holds on the nonnegative half-line $z \ge 0$
     (`measureCCDF_correlatedGainOffsetLaw_lt_of_lt_nonneg`), but fails at sufficiently negative
     $z < 0$ (`exists_neg_measureCCDF_correlatedGainOffsetLaw_gt`, concrete witness
     `correlatedGainOffsetLaw_counterexample_one_two`).
3. **Exponential-Model Channel Gain Stochastic Dominance**:
   `cdf_expMeasure_oob_le`, `measureCCDF_expMeasure_oob_ge`, `measureCCDF_expMeasure_oob_gt`,
   `exists_isCoupling_expMeasure_oob`.

## Main declarations

- `Papers.«arxiv-2302.12616».oobGainOffsetCCDF`, `Papers.«arxiv-2302.12616».oobGainOffsetLaw`,
  `Papers.«arxiv-2302.12616».oobGainOffsetPiecewiseLaw`,
  `Papers.«arxiv-2302.12616».measureCCDF_oobGainOffsetLaw_eq_oobGainOffsetCCDF`,
  `Papers.«arxiv-2302.12616».ccdf_eq_oobGainOffsetCCDF`,
  `Papers.«arxiv-2302.12616».tendsto_oobGainOffsetCCDF_zero_one`
- `Papers.«arxiv-2302.12616».oobGainOffsetCCDF_le_of_le`,
  `Papers.«arxiv-2302.12616».oobGainOffsetCCDF_lt_of_lt`,
  `Papers.«arxiv-2302.12616».cdf_oobGainOffsetLaw_le_of_le`,
  `Papers.«arxiv-2302.12616».exists_isCoupling_oobGainOffsetLaw_of_le`,
  `Papers.«arxiv-2302.12616».cdf_oobGainOffsetPiecewiseLaw_le_of_pos_le`,
  `Papers.«arxiv-2302.12616».exists_isCoupling_oobGainOffsetPiecewiseLaw_of_pos_le`
- `Papers.«arxiv-2302.12616».measureCCDF_oobGainOffsetPiecewiseLaw_lt_zero`,
  `Papers.«arxiv-2302.12616».measureCCDF_correlatedGainOffsetLaw_lt_expMeasure_zero`,
  `Papers.«arxiv-2302.12616».measureCCDF_correlatedGainOffsetLaw_lt_of_lt_nonneg`,
  `Papers.«arxiv-2302.12616».exists_neg_measureCCDF_correlatedGainOffsetLaw_gt`,
  `Papers.«arxiv-2302.12616».correlatedGainOffsetLaw_counterexample_one_two`
- `Papers.«arxiv-2302.12616».measureCCDF_expMeasure_oob_ge`,
  `Papers.«arxiv-2302.12616».measureCCDF_expMeasure_oob_gt`,
  `Papers.«arxiv-2302.12616».cdf_expMeasure_oob_le`,
  `Papers.«arxiv-2302.12616».exists_isCoupling_expMeasure_oob`

## Source correspondence

- `IRS_arxiv_june.tex` (`arXiv:2302.12616v1`):
  - Section III (`\label{sec:OOB_perf_analysis}`), Theorem 2 (`\label{thm:exact_ccdf}`) and lines
    195–198: `oobGainOffsetCCDF`, `oobGainOffsetLaw`,
    `measureCCDF_oobGainOffsetLaw_eq_oobGainOffsetCCDF`, `ccdf_eq_oobGainOffsetCCDF`,
    `oobGainOffsetCCDF_zero`, `cdf_oobGainOffsetLaw_zero`, `tendsto_oobGainOffsetCCDF_zero_one`.
  - Section III, Proposition 1 (`\label{prop:stochastic_dominance_sub_6}`):
    `oobGainOffsetCCDF_le_of_le`, `oobGainOffsetCCDF_lt_of_lt`,
    `cdf_oobGainOffsetPiecewiseLaw_le_of_pos_le`,
    `exists_isCoupling_oobGainOffsetPiecewiseLaw_of_pos_le`,
    `measureCCDF_oobGainOffsetPiecewiseLaw_lt_zero`,
    `measureCCDF_correlatedGainOffsetLaw_lt_of_lt_nonneg`,
    `exists_neg_measureCCDF_correlatedGainOffsetLaw_gt`,
    `measureCCDF_expMeasure_oob_ge`, `exists_isCoupling_expMeasure_oob`.
-/

public section

open Filter Finset MeasureTheory Matrix ProbabilityTheory Real Set TauCeti.Probability
open scoped BigOperators ComplexOrder ENNReal NNReal Topology

namespace Papers.arxiv_2302_12616

/-! ### 1. Closed-Form CCDF of $Z_N^{(Y)}$ (`\label{thm:exact_ccdf}`) and Asymmetric Laplace Law -/

section ExactCCDF

/-- Closed-form complementary cumulative distribution function $\bar{F}_{Z_N^{(Y)}}(z)$ of the OOB
channel gain offset $Z_N^{(Y)}$ for $N > 0$ with relative path-loss ratio
$\tilde{\beta} = \beta_{r,q} / \beta_{d,q}$ (`\label{thm:exact_ccdf}`):
$$\bar{F}_{Z_N^{(Y)}}(z) = \begin{cases}
1 - \dfrac{1}{N\tilde{\beta} + 2} e^{z/\beta_{d,q}}, & \text{if } z < 0, \\[8pt]
\dfrac{N\tilde{\beta} + 1}{N\tilde{\beta} + 2}
  \exp\left(-\dfrac{z}{\beta_{d,q}(1 + N\tilde{\beta})}\right), & \text{if } z \ge 0.
\end{cases}$$ -/
noncomputable def oobGainOffsetCCDF (N : ℕ) (β_d β_tilde z : ℝ) : ℝ :=
  if z < 0 then
    1 - (1 / ((N : ℝ) * β_tilde + 2)) * Real.exp (z / β_d)
  else
    (((N : ℝ) * β_tilde + 1) / ((N : ℝ) * β_tilde + 2)) *
      Real.exp (-(z / (β_d * (1 + (N : ℝ) * β_tilde))))

theorem oobGainOffsetCCDF_def (N : ℕ) (β_d β_tilde z : ℝ) :
    oobGainOffsetCCDF N β_d β_tilde z =
      if z < 0 then
        1 - (1 / ((N : ℝ) * β_tilde + 2)) * Real.exp (z / β_d)
      else
        (((N : ℝ) * β_tilde + 1) / ((N : ℝ) * β_tilde + 2)) *
          Real.exp (-(z / (β_d * (1 + (N : ℝ) * β_tilde)))) := by rfl

@[simp, grind =]
theorem oobGainOffsetCCDF_of_lt_zero (N : ℕ) (β_d β_tilde : ℝ) {z : ℝ} (hz : z < 0) :
    oobGainOffsetCCDF N β_d β_tilde z =
      1 - (1 / ((N : ℝ) * β_tilde + 2)) * Real.exp (z / β_d) := by
  rw [oobGainOffsetCCDF_def, ite_eq_left hz]

@[simp, grind =]
theorem oobGainOffsetCCDF_of_nonneg (N : ℕ) (β_d β_tilde : ℝ) {z : ℝ} (hz : 0 ≤ z) :
    oobGainOffsetCCDF N β_d β_tilde z =
      (((N : ℝ) * β_tilde + 1) / ((N : ℝ) * β_tilde + 2)) *
        Real.exp (-(z / (β_d * (1 + (N : ℝ) * β_tilde)))) := by
  rw [oobGainOffsetCCDF_def, ite_eq_right (not_lt.mpr hz)]

/-- **Mean Substitution Identity (Appendix B, line 350)**:
substituting $\mu_1 = N\beta_{r,q} + \beta_{d,q}$ and $\mu_2 = \beta_{d,q}$ into
`asymptoticMeanCCDF` (`\label{eq:CCDF_Simon1}`) yields `oobGainOffsetCCDF N β_d (β_r / β_d) z`
(`\label{thm:exact_ccdf}`). -/
theorem asymptoticMeanCCDF_eq_oobGainOffsetCCDF (N : ℕ) {β_d β_r : ℝ} (hβ_d : 0 < β_d) (z : ℝ) :
    asymptoticMeanCCDF ((N : ℝ) * β_r + β_d) β_d z =
      oobGainOffsetCCDF N β_d (β_r / β_d) z := by
  have hne : β_d ≠ 0 := hβ_d.ne'
  rw [asymptoticMeanCCDF_def, oobGainOffsetCCDF_def]
  have h1 : β_d / ((N : ℝ) * β_r + β_d + β_d) = 1 / ((N : ℝ) * (β_r / β_d) + 2) := by
    field_simp
    ring
  have h2 : ((N : ℝ) * β_r + β_d) / ((N : ℝ) * β_r + β_d + β_d) =
      ((N : ℝ) * (β_r / β_d) + 1) / ((N : ℝ) * (β_r / β_d) + 2) := by
    field_simp
    ring
  have h3 : (N : ℝ) * β_r + β_d = β_d * (1 + (N : ℝ) * (β_r / β_d)) := by
    field_simp
    ring
  split_ifs with hz
  · rw [h1]
  · rw [h2, h3]

/-- Asymptotic ($\rho_{12} \to 0$) probability law of the OOB channel gain difference
$\tilde{h}_{1,q} - \tilde{h}_{2,q}$ for $N > 0$: the asymmetric Laplace law
`asymmetricLaplaceMeasure 0 β_d⁻¹ ((N : ℝ) * β_r + β_d)⁻¹` (`\label{thm:exact_ccdf}`). -/
noncomputable def oobGainOffsetLaw (N : ℕ) (β_d β_r : ℝ) : Measure ℝ :=
  asymmetricLaplaceMeasure 0 β_d⁻¹ ((N : ℝ) * β_r + β_d)⁻¹

theorem oobGainOffsetLaw_def (N : ℕ) (β_d β_r : ℝ) :
    oobGainOffsetLaw N β_d β_r =
      asymmetricLaplaceMeasure 0 β_d⁻¹ ((N : ℝ) * β_r + β_d)⁻¹ := by rfl

instance nullSingletonClass_oobGainOffsetLaw (N : ℕ) (β_d β_r : ℝ) :
    NullSingletonClass (oobGainOffsetLaw N β_d β_r) := by
  rw [oobGainOffsetLaw_def]
  infer_instance

theorem isProbabilityMeasure_oobGainOffsetLaw (N : ℕ) {β_d β_r : ℝ}
    (hβ_d : 0 < β_d) (hβ_r : 0 ≤ β_r) :
    IsProbabilityMeasure (oobGainOffsetLaw N β_d β_r) := by
  rw [oobGainOffsetLaw_def]
  have hl : 0 < β_d⁻¹ := inv_pos.mpr hβ_d
  have hr : 0 < ((N : ℝ) * β_r + β_d)⁻¹ :=
    inv_pos.mpr (add_pos_of_nonneg_of_pos (mul_nonneg (Nat.cast_nonneg N) hβ_r) hβ_d)
  exact isProbabilityMeasure_asymmetricLaplaceMeasure hl hr 0

/-- Piecewise asymptotic law of $Z_N^{(Y)}$ faithful to Equation (11) (`\label{eq:snr_offset}`) for
all $N \in \mathbb{N}$: for $N = 0$, $Z_0^{(Y)} = |h_{d,q}|^2 \sim \mathrm{Exp}(\beta_{d,q}^{-1})$;
for $N > 0$, $Z_N^{(Y)}$ follows the Theorem 2 asymmetric Laplace law `oobGainOffsetLaw N β_d β_r`.
-/
noncomputable def oobGainOffsetPiecewiseLaw (N : ℕ) (β_d β_r : ℝ) : Measure ℝ :=
  if N = 0 then expMeasure β_d⁻¹ else oobGainOffsetLaw N β_d β_r

theorem oobGainOffsetPiecewiseLaw_def (N : ℕ) (β_d β_r : ℝ) :
    oobGainOffsetPiecewiseLaw N β_d β_r =
      if N = 0 then expMeasure β_d⁻¹ else oobGainOffsetLaw N β_d β_r := by rfl

@[simp, grind =]
theorem oobGainOffsetPiecewiseLaw_zero (β_d β_r : ℝ) :
    oobGainOffsetPiecewiseLaw 0 β_d β_r = expMeasure β_d⁻¹ := by
  simp [oobGainOffsetPiecewiseLaw_def]

@[simp, grind =]
theorem oobGainOffsetPiecewiseLaw_of_ne_zero {N : ℕ} (hN : N ≠ 0) (β_d β_r : ℝ) :
    oobGainOffsetPiecewiseLaw N β_d β_r = oobGainOffsetLaw N β_d β_r := by
  rw [oobGainOffsetPiecewiseLaw_def, ite_eq_right hN]

/-- If $\tilde{h}_{1,q} \sim \mathrm{Exp}((N\beta_r + \beta_d)^{-1})$ and
$\tilde{h}_{2,q} \sim \mathrm{Exp}(\beta_d^{-1})$ are independent, their difference
$\tilde{h}_{1,q} - \tilde{h}_{2,q}$ has law `oobGainOffsetLaw N β_d β_r`
(Appendix B, line 304). -/
theorem hasLaw_sub_oobGainOffsetLaw {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {N : ℕ} {h₁ h₂ : Ω → ℝ} {β_d β_r : ℝ}
    (hh₁ : HasLaw h₁ (expMeasure ((N : ℝ) * β_r + β_d)⁻¹) P)
    (hh₂ : HasLaw h₂ (expMeasure β_d⁻¹) P) (hind : IndepFun h₁ h₂ P) :
    HasLaw (fun ω ↦ h₁ ω - h₂ ω) (oobGainOffsetLaw N β_d β_r) P := by
  rw [oobGainOffsetLaw_def]
  simpa only [zero_add] using hind.hasLaw_asymmetricLaplaceMeasure hh₁ hh₂ 0

/-- If $H_1 \sim \mathcal{CN}(0, N\beta_r + \beta_d)$ and $H_2 \sim \mathcal{CN}(0, \beta_d)$ are
independent complex Gaussian channel variables with $0 < \beta_d$ and $0 \le \beta_r$, then the
power gain difference $\|H_1\|^2 - \|H_2\|^2$ has law `oobGainOffsetLaw N β_d β_r`
(Appendix B, lines 303–304). -/
theorem hasLaw_norm_sq_sub_oobGainOffsetLaw {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {N : ℕ} {H₁ H₂ : Ω → ℂ} {β_d β_r : ℝ} (hβ_d : 0 < β_d) (hβ_r : 0 ≤ β_r)
    (hH₁ : HasLaw H₁ (complexGaussianLaw ((N : ℝ) * β_r + β_d)) P)
    (hH₂ : HasLaw H₂ (complexGaussianLaw β_d) P) (hind : IndepFun H₁ H₂ P) :
    HasLaw (fun ω ↦ ‖H₁ ω‖ ^ 2 - ‖H₂ ω‖ ^ 2) (oobGainOffsetLaw N β_d β_r) P := by
  have hμ₁ : 0 < (N : ℝ) * β_r + β_d :=
    add_pos_of_nonneg_of_pos (mul_nonneg (Nat.cast_nonneg N) hβ_r) hβ_d
  have h1 : HasLaw (fun ω ↦ ‖H₁ ω‖ ^ 2) (expMeasure ((N : ℝ) * β_r + β_d)⁻¹) P :=
    hasLaw_norm_sq_complexGaussianLaw_of_pos hH₁ hμ₁
  have h2 : HasLaw (fun ω ↦ ‖H₂ ω‖ ^ 2) (expMeasure β_d⁻¹) P :=
    hasLaw_norm_sq_complexGaussianLaw_of_pos hH₂ hβ_d
  have hind_sq : IndepFun (fun ω ↦ ‖H₁ ω‖ ^ 2) (fun ω ↦ ‖H₂ ω‖ ^ 2) P :=
    hind.comp (φ := fun z : ℂ ↦ ‖z‖ ^ 2) (ψ := fun z : ℂ ↦ ‖z‖ ^ 2)
      (by fun_prop) (by fun_prop)
  exact hasLaw_sub_oobGainOffsetLaw h1 h2 hind_sq

/-- **Closed-Form CCDF of the OOB Channel Gain Offset Law (`\label{thm:exact_ccdf}`)**:
for $0 < \beta_{d,q}$ and $0 \le \beta_{r,q}$, the CCDF of `oobGainOffsetLaw N β_d β_r` is
`oobGainOffsetCCDF N β_d (β_r / β_d) z`. -/
theorem measureCCDF_oobGainOffsetLaw_eq_oobGainOffsetCCDF (N : ℕ) {β_d β_r : ℝ}
    (hβ_d : 0 < β_d) (hβ_r : 0 ≤ β_r) (z : ℝ) :
    measureCCDF (oobGainOffsetLaw N β_d β_r) z =
      oobGainOffsetCCDF N β_d (β_r / β_d) z := by
  let _ : IsProbabilityMeasure (oobGainOffsetLaw N β_d β_r) :=
    isProbabilityMeasure_oobGainOffsetLaw N hβ_d hβ_r
  have hμ₁ : 0 < (N : ℝ) * β_r + β_d :=
    add_pos_of_nonneg_of_pos (mul_nonneg (Nat.cast_nonneg N) hβ_r) hβ_d
  have hl : 0 < β_d⁻¹ := inv_pos.mpr hβ_d
  have hr : 0 < ((N : ℝ) * β_r + β_d)⁻¹ := inv_pos.mpr hμ₁
  rw [measureCCDF_eq_one_sub_cdf, oobGainOffsetLaw_def,
    cdf_asymmetricLaplaceMeasure_eq hl hr 0 z,
    ← asymptoticMeanCCDF_eq_oobGainOffsetCCDF N hβ_d z, asymptoticMeanCCDF_def]
  have hne₁ : (N : ℝ) * β_r + β_d ≠ 0 := hμ₁.ne'
  have hne₂ : β_d ≠ 0 := hβ_d.ne'
  have hne_sum : (N : ℝ) * β_r + β_d + β_d ≠ 0 := (add_pos hμ₁ hβ_d).ne'
  have hrl : ((N : ℝ) * β_r + β_d)⁻¹ / (β_d⁻¹ + ((N : ℝ) * β_r + β_d)⁻¹) =
      β_d / ((N : ℝ) * β_r + β_d + β_d) := by
    field_simp
  have hlr : β_d⁻¹ / (β_d⁻¹ + ((N : ℝ) * β_r + β_d)⁻¹) =
      ((N : ℝ) * β_r + β_d) / ((N : ℝ) * β_r + β_d + β_d) := by
    field_simp
  rcases lt_trichotomy z 0 with hz | rfl | hz
  · rw [ite_eq_left hz.le, ite_eq_left hz, sub_zero, hrl, inv_mul_eq_div]
  · rw [ite_eq_left le_rfl, ite_eq_right (not_lt.mpr le_rfl)]
    simp only [sub_self, mul_zero, zero_div, neg_zero, Real.exp_zero, mul_one, hrl]
    field_simp
    ring
  · rw [ite_eq_right (not_le.mpr hz), ite_eq_right (not_lt.mpr hz.le), sub_sub_cancel,
      sub_zero, hlr, inv_mul_eq_div]

/-- **Random-Variable Closed-Form CCDF of $Z_N^{(Y)}$ (`\label{thm:exact_ccdf}`)**:
for any random variable $Z_N^{(Y)}$ with law `oobGainOffsetLaw N β_d β_r` ($0 < \beta_d$,
$0 \le \beta_r$),
$\mathbb{P}(Z_N^{(Y)} \ge z) = \mathrm{oobGainOffsetCCDF}\;N\;\beta_d\;(\beta_r / \beta_d)\;z$. -/
theorem ccdf_eq_oobGainOffsetCCDF {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {N : ℕ} {Z : Ω → ℝ} {β_d β_r : ℝ} (hβ_d : 0 < β_d) (hβ_r : 0 ≤ β_r)
    (hZ : HasLaw Z (oobGainOffsetLaw N β_d β_r) P) (z : ℝ) :
    ccdf P Z z = oobGainOffsetCCDF N β_d (β_r / β_d) z := by
  rw [HasLaw.ccdf_eq_measureCCDF hZ,
    measureCCDF_oobGainOffsetLaw_eq_oobGainOffsetCCDF N hβ_d hβ_r z]

/-- **Cumulative Distribution Function of `oobGainOffsetLaw` (`\label{thm:exact_ccdf}`)**:
for $0 < \beta_d$ and $0 \le \beta_r$,
$F_{Z_N^{(Y)}}(z) = 1 - \mathrm{oobGainOffsetCCDF}\;N\;\beta_d\;(\beta_r / \beta_d)\;z$. -/
theorem cdf_oobGainOffsetLaw_eq (N : ℕ) {β_d β_r : ℝ}
    (hβ_d : 0 < β_d) (hβ_r : 0 ≤ β_r) (z : ℝ) :
    cdf (oobGainOffsetLaw N β_d β_r) z =
      1 - oobGainOffsetCCDF N β_d (β_r / β_d) z := by
  let _ : IsProbabilityMeasure (oobGainOffsetLaw N β_d β_r) :=
    isProbabilityMeasure_oobGainOffsetLaw N hβ_d hβ_r
  have h := measureCCDF_oobGainOffsetLaw_eq_oobGainOffsetCCDF N hβ_d hβ_r z
  rw [measureCCDF_eq_one_sub_cdf] at h
  linarith

/-- Nonnegativity probability $\bar{F}_{Z_N^{(Y)}}(0) = \frac{N\tilde{\beta} + 1}{N\tilde{\beta} +
2}$ (Section III, line 196). -/
@[grind =]
theorem oobGainOffsetCCDF_zero (N : ℕ) (β_d β_tilde : ℝ) :
    oobGainOffsetCCDF N β_d β_tilde 0 =
      ((N : ℝ) * β_tilde + 1) / ((N : ℝ) * β_tilde + 2) := by
  simp

/-- Equivalent form $\bar{F}_{Z_N^{(Y)}}(0) = 1 - \frac{1}{2 + N\tilde{\beta}}$
(Section III, line 196). -/
theorem oobGainOffsetCCDF_zero_eq_one_sub (N : ℕ) (β_d : ℝ) {β_tilde : ℝ}
    (hden : 2 + (N : ℝ) * β_tilde ≠ 0) :
    oobGainOffsetCCDF N β_d β_tilde 0 = 1 - 1 / (2 + (N : ℝ) * β_tilde) := by
  rw [oobGainOffsetCCDF_zero]
  have hden' : (N : ℝ) * β_tilde + 2 ≠ 0 := by
    intro h
    apply hden
    linarith
  field_simp
  ring

/-- **Negative-Offset Probability $\mathbb{P}(Z_N^{(Y)} < 0) = \frac{1}{2 + N\tilde{\beta}}$
(Section III, lines 196–198)**: for $0 < \beta_d$ and $0 \le \beta_r$, the probability that the
OOB channel gain offset is negative equals $\frac{1}{2 + N(\beta_r / \beta_d)}$. -/
theorem cdf_oobGainOffsetLaw_zero (N : ℕ) {β_d β_r : ℝ}
    (hβ_d : 0 < β_d) (hβ_r : 0 ≤ β_r) :
    cdf (oobGainOffsetLaw N β_d β_r) 0 = 1 / (2 + (N : ℝ) * (β_r / β_d)) := by
  have hden : 2 + (N : ℝ) * (β_r / β_d) ≠ 0 := by
    have : 0 ≤ (N : ℝ) * (β_r / β_d) := mul_nonneg (Nat.cast_nonneg N) (div_nonneg hβ_r hβ_d.le)
    linarith
  rw [cdf_oobGainOffsetLaw_eq N hβ_d hβ_r 0,
    oobGainOffsetCCDF_zero_eq_one_sub N β_d hden, sub_sub_cancel]

/-- Strict negative tail probability `(oobGainOffsetLaw N β_d β_r).real (Set.Iio 0)` equals
$\frac{1}{2 + N(\beta_r / \beta_d)}$ (Section III, lines 169 and 196–198). -/
theorem measureReal_Iio_zero_oobGainOffsetLaw (N : ℕ) {β_d β_r : ℝ}
    (hβ_d : 0 < β_d) (hβ_r : 0 ≤ β_r) :
    (oobGainOffsetLaw N β_d β_r).real (Set.Iio 0) = 1 / (2 + (N : ℝ) * (β_r / β_d)) := by
  let _ : IsProbabilityMeasure (oobGainOffsetLaw N β_d β_r) :=
    isProbabilityMeasure_oobGainOffsetLaw N hβ_d hβ_r
  rw [measureReal_congr Iio_ae_eq_Iic, ← cdf_eq_real,
    cdf_oobGainOffsetLaw_zero N hβ_d hβ_r]

/-- **Asymptotic Almost-Sure Nonnegativity of $Z_N^{(Y)}$ (Section III, lines 169 and 196–198)**:
for $0 < \tilde{\beta}$, $\lim_{N \to \infty} \bar{F}_{Z_N^{(Y)}}(0) = 1$. -/
theorem tendsto_oobGainOffsetCCDF_zero_one (β_d : ℝ) {β_tilde : ℝ} (hβ : 0 < β_tilde) :
    Tendsto (fun N : ℕ ↦ oobGainOffsetCCDF N β_d β_tilde 0) atTop (𝓝 1) := by
  have hrew : (fun N : ℕ ↦ oobGainOffsetCCDF N β_d β_tilde 0) =
      fun N : ℕ ↦ 1 - (2 + (N : ℝ) * β_tilde)⁻¹ := by
    funext N
    have hden : 2 + (N : ℝ) * β_tilde ≠ 0 := by
      have : 0 ≤ (N : ℝ) * β_tilde := mul_nonneg (Nat.cast_nonneg N) hβ.le
      linarith
    rw [oobGainOffsetCCDF_zero_eq_one_sub N β_d hden, one_div]
  rw [hrew]
  have hlin : Tendsto (fun N : ℕ ↦ 2 + (N : ℝ) * β_tilde) atTop atTop :=
    tendsto_atTop_add_const_left atTop 2
      (Tendsto.atTop_mul_const hβ tendsto_natCast_atTop_atTop)
  simpa only [sub_zero, Function.comp_def] using
    tendsto_const_nhds.sub (tendsto_inv_atTop_zero.comp hlin)

end ExactCCDF

/-! ### 2. Proposition 1 (`\label{prop:stochastic_dominance_sub_6}`): Repair & Counterexamples -/

section StochasticDominance

/-- **Monotonicity of $\bar{F}_{Z_N^{(Y)}}(z)$ in $N$
(Section III, line 199 and `\label{prop:stochastic_dominance_sub_6}`)**:
for $N \le M$, $0 < \beta_d$, $0 \le \tilde{\beta}$, and all $z \in \mathbb{R}$,
$\bar{F}_{Z_N^{(Y)}}(z) \le \bar{F}_{Z_M^{(Y)}}(z)$. -/
theorem oobGainOffsetCCDF_le_of_le {N M : ℕ} (hNM : N ≤ M) {β_d β_tilde : ℝ}
    (hβ_d : 0 < β_d) (hβ_tilde : 0 ≤ β_tilde) (z : ℝ) :
    oobGainOffsetCCDF N β_d β_tilde z ≤ oobGainOffsetCCDF M β_d β_tilde z := by
  have hxN : 0 ≤ (N : ℝ) * β_tilde := mul_nonneg (Nat.cast_nonneg N) hβ_tilde
  have hxNM : (N : ℝ) * β_tilde ≤ (M : ℝ) * β_tilde :=
    mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hNM) hβ_tilde
  rw [oobGainOffsetCCDF_def, oobGainOffsetCCDF_def]
  split_ifs with hz
  · have hdiv : 1 / ((M : ℝ) * β_tilde + 2) ≤ 1 / ((N : ℝ) * β_tilde + 2) :=
      one_div_le_one_div_of_le (by linarith) (by linarith)
    have hmul := mul_le_mul_of_nonneg_right hdiv (Real.exp_pos (z / β_d)).le
    linarith
  · have hz0 : 0 ≤ z := not_lt.mp hz
    have hfrac : ((N : ℝ) * β_tilde + 1) / ((N : ℝ) * β_tilde + 2) ≤
        ((M : ℝ) * β_tilde + 1) / ((M : ℝ) * β_tilde + 2) := by
      rw [div_le_div_iff₀ (by linarith) (by linarith)]
      nlinarith
    have hexp : Real.exp (-(z / (β_d * (1 + (N : ℝ) * β_tilde)))) ≤
        Real.exp (-(z / (β_d * (1 + (M : ℝ) * β_tilde)))) := by
      apply Real.exp_le_exp.mpr
      apply neg_le_neg
      exact div_le_div_of_nonneg_left hz0 (mul_pos hβ_d (by linarith))
        (mul_le_mul_of_nonneg_left (by linarith) hβ_d.le)
    exact mul_le_mul hfrac hexp (Real.exp_pos _).le (by positivity)

/-- **Strict Stochastic Dominance of $Z_M^{(Y)}$ over $Z_N^{(Y)}$ under the Theorem 2 Formula
(`\label{prop:stochastic_dominance_sub_6}`)**:
for $N < M$, $0 < \beta_d$, $0 < \tilde{\beta}$, and all $z \in \mathbb{R}$,
$\bar{F}_{Z_N^{(Y)}}(z) < \bar{F}_{Z_M^{(Y)}}(z)$. -/
theorem oobGainOffsetCCDF_lt_of_lt {N M : ℕ} (hNM : N < M) {β_d β_tilde : ℝ}
    (hβ_d : 0 < β_d) (hβ_tilde : 0 < β_tilde) (z : ℝ) :
    oobGainOffsetCCDF N β_d β_tilde z < oobGainOffsetCCDF M β_d β_tilde z := by
  have hxN : 0 ≤ (N : ℝ) * β_tilde := mul_nonneg (Nat.cast_nonneg N) hβ_tilde.le
  have hxNM : (N : ℝ) * β_tilde < (M : ℝ) * β_tilde :=
    mul_lt_mul_of_pos_right (Nat.cast_lt.mpr hNM) hβ_tilde
  rw [oobGainOffsetCCDF_def, oobGainOffsetCCDF_def]
  split_ifs with hz
  · have hdiv : 1 / ((M : ℝ) * β_tilde + 2) < 1 / ((N : ℝ) * β_tilde + 2) :=
      one_div_lt_one_div_of_lt (by linarith) (by linarith)
    have hmul := mul_lt_mul_of_pos_right hdiv (Real.exp_pos (z / β_d))
    linarith
  · have hz0 : 0 ≤ z := not_lt.mp hz
    have hfrac : ((N : ℝ) * β_tilde + 1) / ((N : ℝ) * β_tilde + 2) <
        ((M : ℝ) * β_tilde + 1) / ((M : ℝ) * β_tilde + 2) := by
      rw [div_lt_div_iff₀ (by linarith) (by linarith)]
      nlinarith
    have hexp : Real.exp (-(z / (β_d * (1 + (N : ℝ) * β_tilde)))) ≤
        Real.exp (-(z / (β_d * (1 + (M : ℝ) * β_tilde)))) := by
      apply Real.exp_le_exp.mpr
      apply neg_le_neg
      exact div_le_div_of_nonneg_left hz0 (mul_pos hβ_d (by linarith))
        (mul_le_mul_of_nonneg_left (by linarith) hβ_d.le)
    calc
      (((N : ℝ) * β_tilde + 1) / ((N : ℝ) * β_tilde + 2)) *
          Real.exp (-(z / (β_d * (1 + (N : ℝ) * β_tilde))))
        < (((M : ℝ) * β_tilde + 1) / ((M : ℝ) * β_tilde + 2)) *
          Real.exp (-(z / (β_d * (1 + (N : ℝ) * β_tilde)))) :=
        mul_lt_mul_of_pos_right hfrac (Real.exp_pos _)
      _ ≤ (((M : ℝ) * β_tilde + 1) / ((M : ℝ) * β_tilde + 2)) *
          Real.exp (-(z / (β_d * (1 + (M : ℝ) * β_tilde)))) :=
        mul_le_mul_of_nonneg_left hexp (by positivity)

/-- **Reversed CDF Comparison for `oobGainOffsetLaw` (`\label{prop:stochastic_dominance_sub_6}`)**:
for $N \le M$, $0 < \beta_d$, $0 \le \beta_r$, and all $z \in \mathbb{R}$,
$F_{Z_M^{(Y)}}(z) \le F_{Z_N^{(Y)}}(z)$. -/
theorem cdf_oobGainOffsetLaw_le_of_le {N M : ℕ} (hNM : N ≤ M) {β_d β_r : ℝ}
    (hβ_d : 0 < β_d) (hβ_r : 0 ≤ β_r) (z : ℝ) :
    cdf (oobGainOffsetLaw M β_d β_r) z ≤ cdf (oobGainOffsetLaw N β_d β_r) z := by
  rw [cdf_oobGainOffsetLaw_eq M hβ_d hβ_r z, cdf_oobGainOffsetLaw_eq N hβ_d hβ_r z]
  linarith [oobGainOffsetCCDF_le_of_le hNM hβ_d (div_nonneg hβ_r hβ_d.le) z]

/-- **Almost-Surely Ordered Coupling of `oobGainOffsetLaw`**
(`\label{prop:stochastic_dominance_sub_6}`): for $N \le M$, $0 < \beta_d$, and $0 \le \beta_r$,
there exists a coupling $\gamma$ supported a.s. on $\{w_1 \le w_2\}$. -/
theorem exists_isCoupling_oobGainOffsetLaw_of_le {N M : ℕ} (hNM : N ≤ M) {β_d β_r : ℝ}
    (hβ_d : 0 < β_d) (hβ_r : 0 ≤ β_r) :
    ∃ γ : Measure (ℝ × ℝ),
      TauCeti.IsCoupling γ (oobGainOffsetLaw N β_d β_r) (oobGainOffsetLaw M β_d β_r) ∧
        ∀ᵐ w ∂γ, w.1 ≤ w.2 := by
  let _ := isProbabilityMeasure_oobGainOffsetLaw N hβ_d hβ_r
  let _ := isProbabilityMeasure_oobGainOffsetLaw M hβ_d hβ_r
  exact (Measure.exists_isCoupling_ae_fst_le_snd_iff_cdf_le
    (oobGainOffsetLaw N β_d β_r) (oobGainOffsetLaw M β_d β_r)).mpr
      (cdf_oobGainOffsetLaw_le_of_le hNM hβ_d hβ_r)

/-- **Sharp Repair of Proposition 1 (`\label{prop:stochastic_dominance_sub_6}`) for $0 < N \le M$**:
on `oobGainOffsetPiecewiseLaw` (which equals `expMeasure β_d⁻¹` at $N = 0$ and `oobGainOffsetLaw`
for $N > 0$), first-order stochastic dominance holds for all positive $0 < N \le M$. -/
theorem cdf_oobGainOffsetPiecewiseLaw_le_of_pos_le {N M : ℕ} (hN : 0 < N) (hNM : N ≤ M)
    {β_d β_r : ℝ} (hβ_d : 0 < β_d) (hβ_r : 0 ≤ β_r) (z : ℝ) :
    cdf (oobGainOffsetPiecewiseLaw M β_d β_r) z ≤
      cdf (oobGainOffsetPiecewiseLaw N β_d β_r) z := by
  rw [oobGainOffsetPiecewiseLaw_of_ne_zero (by omega),
    oobGainOffsetPiecewiseLaw_of_ne_zero (by omega)]
  exact cdf_oobGainOffsetLaw_le_of_le hNM hβ_d hβ_r z

theorem exists_isCoupling_oobGainOffsetPiecewiseLaw_of_pos_le {N M : ℕ} (hN : 0 < N)
    (hNM : N ≤ M) {β_d β_r : ℝ} (hβ_d : 0 < β_d) (hβ_r : 0 ≤ β_r) :
    ∃ γ : Measure (ℝ × ℝ),
      TauCeti.IsCoupling γ (oobGainOffsetPiecewiseLaw N β_d β_r)
        (oobGainOffsetPiecewiseLaw M β_d β_r) ∧ ∀ᵐ w ∂γ, w.1 ≤ w.2 := by
  rw [oobGainOffsetPiecewiseLaw_of_ne_zero (by omega),
    oobGainOffsetPiecewiseLaw_of_ne_zero (by omega)]
  exact exists_isCoupling_oobGainOffsetLaw_of_le hNM hβ_d hβ_r

/-- For $0 < \beta_d$ and $z \le 0$, the CCDF of `expMeasure β_d⁻¹` equals $1$. -/
theorem measureCCDF_expMeasure_of_nonpos {β_d z : ℝ} (hβ_d : 0 < β_d) (hz : z ≤ 0) :
    measureCCDF (expMeasure β_d⁻¹) z = 1 := by
  have hr : 0 < β_d⁻¹ := inv_pos.mpr hβ_d
  let _ := isProbabilityMeasure_expMeasure hr
  rw [measureCCDF_eq_one_sub_cdf, cdf_expMeasure_eq hr z]
  rcases hz.eq_or_lt with rfl | hlt
  · simp
  · rw [ite_eq_right (not_le.mpr hlt), sub_zero]

/-- **Erratum 1 Counterexample (Theorem 2 Asymptotic Model at $N = 0$)**:
under Equation (11) (`\label{eq:snr_offset}`), $Z_0^{(Y)} = |h_{d,q}|^2 \sim
\mathrm{Exp}(\beta_{d,q}^{-1})$ has CCDF $1$ on $(-\infty, 0]$, whereas for every $M > 0$,
$\beta_d > 0$, $\beta_r \ge 0$, and $z \le 0$, the Theorem 2 asymptotic CCDF of $Z_M^{(Y)}$ is
strictly less than $1$. Thus Proposition 1 (`\label{prop:stochastic_dominance_sub_6}`) fails for
every pair $(M, 0)$ with $M > 0$. -/
theorem measureCCDF_oobGainOffsetPiecewiseLaw_lt_zero {M : ℕ} (hM : 0 < M) {β_d β_r z : ℝ}
    (hβ_d : 0 < β_d) (hβ_r : 0 ≤ β_r) (hz : z ≤ 0) :
    measureCCDF (oobGainOffsetPiecewiseLaw M β_d β_r) z <
      measureCCDF (oobGainOffsetPiecewiseLaw 0 β_d β_r) z := by
  rw [oobGainOffsetPiecewiseLaw_of_ne_zero (by omega), oobGainOffsetPiecewiseLaw_zero,
    measureCCDF_oobGainOffsetLaw_eq_oobGainOffsetCCDF M hβ_d hβ_r z,
    measureCCDF_expMeasure_of_nonpos hβ_d hz]
  have hMβ : 0 ≤ (M : ℝ) * (β_r / β_d) := mul_nonneg (Nat.cast_nonneg M) (div_nonneg hβ_r hβ_d.le)
  rcases hz.eq_or_lt with rfl | hlt
  · rw [oobGainOffsetCCDF_zero]
    rw [div_lt_one (by linarith)]
    linarith
  · rw [oobGainOffsetCCDF_of_lt_zero M β_d (β_r / β_d) hlt]
    have hpos : 0 < (1 / ((M : ℝ) * (β_r / β_d) + 2)) * Real.exp (z / β_d) :=
      mul_pos (one_div_pos.mpr (by linarith)) (Real.exp_pos _)
    linarith

/-- Explicit closed-form CCDF of the exact correlated Gaussian law
`correlatedGainOffsetLaw W β_d` for $W > 0$ and $\beta_d > 0$. -/
theorem measureCCDF_correlatedGainOffsetLaw_eq {W β_d : ℝ} (hW : 0 < W) (hβ_d : 0 < β_d) (z : ℝ) :
    measureCCDF (correlatedGainOffsetLaw W β_d) z =
      if z < 0 then
        1 - (correlatedGainOffsetNegScale W β_d /
          (correlatedGainOffsetPosScale W β_d + correlatedGainOffsetNegScale W β_d)) *
            Real.exp (z / correlatedGainOffsetNegScale W β_d)
      else
        (correlatedGainOffsetPosScale W β_d /
          (correlatedGainOffsetPosScale W β_d + correlatedGainOffsetNegScale W β_d)) *
            Real.exp (-(z / correlatedGainOffsetPosScale W β_d)) := by
  let _ := isProbabilityMeasure_correlatedGainOffsetLaw hW hβ_d
  set lp := correlatedGainOffsetPosScale W β_d
  set lm := correlatedGainOffsetNegScale W β_d
  have hlp : 0 < lp := correlatedGainOffsetPosScale_pos hW hβ_d
  have hlm : 0 < lm := correlatedGainOffsetNegScale_pos hW hβ_d
  have hne1 : lp ≠ 0 := hlp.ne'
  have hne2 : lm ≠ 0 := hlm.ne'
  have hne3 : lp + lm ≠ 0 := (add_pos hlp hlm).ne'
  rw [measureCCDF_eq_one_sub_cdf, correlatedGainOffsetLaw_def,
    cdf_asymmetricLaplaceMeasure_eq (inv_pos.mpr hlm) (inv_pos.mpr hlp) 0 z]
  have hrl : lp⁻¹ / (lm⁻¹ + lp⁻¹) = lm / (lp + lm) := by field_simp
  have hlr : lm⁻¹ / (lm⁻¹ + lp⁻¹) = lp / (lp + lm) := by field_simp
  rcases lt_trichotomy z 0 with hz | rfl | hz
  · rw [ite_eq_left hz.le, ite_eq_left hz, sub_zero, hrl, inv_mul_eq_div]
  · rw [ite_eq_left le_rfl, ite_eq_right (not_lt.mpr le_rfl), hrl]
    simp only [sub_self, mul_zero, zero_div, neg_zero, Real.exp_zero, mul_one]
    field_simp
    ring
  · rw [ite_eq_right (not_le.mpr hz), ite_eq_right (not_lt.mpr hz.le), sub_sub_cancel,
      sub_zero, hlr, inv_mul_eq_div]

/-- **Erratum 1 Counterexample (Exact Correlated Gaussian Model at $N = 0$)**:
for every $W > 0$, $\beta_d > 0$, and $z \le 0$, the exact correlated Gaussian CCDF of
$\|S + h_d\|^2 - \|h_d\|^2$ is strictly less than $1 = \bar{F}_{Z_0^{(Y)}}(z)$. -/
theorem measureCCDF_correlatedGainOffsetLaw_lt_expMeasure_zero {W β_d z : ℝ}
    (hW : 0 < W) (hβ_d : 0 < β_d) (hz : z ≤ 0) :
    measureCCDF (correlatedGainOffsetLaw W β_d) z < measureCCDF (expMeasure β_d⁻¹) z := by
  rw [measureCCDF_correlatedGainOffsetLaw_eq hW hβ_d z, measureCCDF_expMeasure_of_nonpos hβ_d hz]
  set lp := correlatedGainOffsetPosScale W β_d
  set lm := correlatedGainOffsetNegScale W β_d
  have hlp : 0 < lp := correlatedGainOffsetPosScale_pos hW hβ_d
  have hlm : 0 < lm := correlatedGainOffsetNegScale_pos hW hβ_d
  rcases hz.eq_or_lt with rfl | hlt
  · rw [ite_eq_right (not_lt.mpr le_rfl)]
    simp only [zero_div, neg_zero, Real.exp_zero, mul_one]
    rw [div_lt_one (add_pos hlp hlm)]
    linarith
  · rw [ite_eq_left hlt]
    have hpos : 0 < lm / (lp + lm) * Real.exp (z / lm) :=
      mul_pos (div_pos hlm (add_pos hlp hlm)) (Real.exp_pos _)
    linarith

/-- The positive scale $\lambda_+(W, \beta_d)$ is strictly increasing in $W > 0$. -/
theorem correlatedGainOffsetPosScale_strictMono {W₁ W₂ β_d : ℝ}
    (hW₁ : 0 < W₁) (hW : W₁ < W₂) (hβ_d : 0 < β_d) :
    correlatedGainOffsetPosScale W₁ β_d < correlatedGainOffsetPosScale W₂ β_d := by
  rw [correlatedGainOffsetPosScale_def, correlatedGainOffsetPosScale_def]
  have hlt : Real.sqrt (W₁ * (W₁ + 4 * β_d)) < Real.sqrt (W₂ * (W₂ + 4 * β_d)) :=
    Real.sqrt_lt_sqrt (by nlinarith) (by nlinarith)
  linarith

/-- The negative scale $\lambda_-(W, \beta_d)$ is **strictly increasing** in $W > 0$:
$\lambda_-(W, \beta_d) = \frac{2\beta_d}{\sqrt{1 + 4\beta_d/W} + 1}$. -/
theorem correlatedGainOffsetNegScale_strictMono {W₁ W₂ β_d : ℝ}
    (hW₁ : 0 < W₁) (hW : W₁ < W₂) (hβ_d : 0 < β_d) :
    correlatedGainOffsetNegScale W₁ β_d < correlatedGainOffsetNegScale W₂ β_d := by
  have hW₂ : 0 < W₂ := hW₁.trans hW
  set lm₁ := correlatedGainOffsetNegScale W₁ β_d
  set lm₂ := correlatedGainOffsetNegScale W₂ β_d
  set lp₁ := correlatedGainOffsetPosScale W₁ β_d
  set lp₂ := correlatedGainOffsetPosScale W₂ β_d
  have hlm₁ : 0 < lm₁ := correlatedGainOffsetNegScale_pos hW₁ hβ_d
  have hlm₂ : 0 < lm₂ := correlatedGainOffsetNegScale_pos hW₂ hβ_d
  have hlp₁ : 0 < lp₁ := correlatedGainOffsetPosScale_pos hW₁ hβ_d
  have hlp₂ : 0 < lp₂ := correlatedGainOffsetPosScale_pos hW₂ hβ_d
  -- Note lm * (lm + W) = W * β_d, so lm / (β_d - lm) = W / (lm + W) ? Even simpler:
  -- lm = β_d * W / lp, and lp / W = (1 + √(1 + 4 β_d / W)) / 2 is strictly decreasing in W!
  have hprod₁ : lp₁ * lm₁ = W₁ * β_d := correlatedGainOffsetPosScale_mul_negScale hW₁.le hβ_d.le
  have hprod₂ : lp₂ * lm₂ = W₂ * β_d := correlatedGainOffsetPosScale_mul_negScale hW₂.le hβ_d.le
  have hratio : lp₂ / W₂ < lp₁ / W₁ := by
    rw [div_lt_div_iff₀ hW₂ hW₁]
    simp only [lp₁, lp₂, correlatedGainOffsetPosScale_def]
    have hsq : Real.sqrt (W₂ * (W₂ + 4 * β_d)) * W₁ < Real.sqrt (W₁ * (W₁ + 4 * β_d)) * W₂ := by
      have h1 : Real.sqrt (W₂ * (W₂ + 4 * β_d)) * W₁ =
          Real.sqrt (W₂ * (W₂ + 4 * β_d) * W₁ ^ 2) := by
        symm
        rw [Real.sqrt_mul (by positivity), Real.sqrt_sq hW₁.le]
      have h2 : Real.sqrt (W₁ * (W₁ + 4 * β_d)) * W₂ =
          Real.sqrt (W₁ * (W₁ + 4 * β_d) * W₂ ^ 2) := by
        symm
        rw [Real.sqrt_mul (by positivity), Real.sqrt_sq hW₂.le]
      rw [h1, h2]
      have hsub : W₁ * (W₁ + 4 * β_d) * W₂ ^ 2 - W₂ * (W₂ + 4 * β_d) * W₁ ^ 2 =
          4 * β_d * W₁ * W₂ * (W₂ - W₁) := by ring
      have hpos : 0 < 4 * β_d * W₁ * W₂ * (W₂ - W₁) := by
        have hWsub : 0 < W₂ - W₁ := sub_pos.mpr hW
        positivity
      exact Real.sqrt_lt_sqrt (by positivity) (by linarith)
    linarith
  have hlm₁_eq : lm₁ = β_d / (lp₁ / W₁) := by
    rw [div_div_eq_mul_div, eq_div_iff hlp₁.ne']
    linarith
  have hlm₂_eq : lm₂ = β_d / (lp₂ / W₂) := by
    rw [div_div_eq_mul_div, eq_div_iff hlp₂.ne']
    linarith
  rw [hlm₁_eq, hlm₂_eq]
  exact div_lt_div_of_pos_left hβ_d (div_pos hlp₂ hW₂) hratio

/-- **Positive Half-Line Dominance in the Exact Correlated Gaussian Model**:
for all $0 < W_1 < W_2$, $0 < \beta_d$, and all $z \ge 0$, the CCDF of
`correlatedGainOffsetLaw W β_d` is strictly increasing in $W$. -/
theorem measureCCDF_correlatedGainOffsetLaw_lt_of_lt_nonneg {W₁ W₂ β_d z : ℝ}
    (hW₁ : 0 < W₁) (hW : W₁ < W₂) (hβ_d : 0 < β_d) (hz : 0 ≤ z) :
    measureCCDF (correlatedGainOffsetLaw W₁ β_d) z <
      measureCCDF (correlatedGainOffsetLaw W₂ β_d) z := by
  have hW₂ : 0 < W₂ := hW₁.trans hW
  rw [measureCCDF_correlatedGainOffsetLaw_eq hW₁ hβ_d z,
    measureCCDF_correlatedGainOffsetLaw_eq hW₂ hβ_d z,
    ite_eq_right (not_lt.mpr hz), ite_eq_right (not_lt.mpr hz)]
  set lp₁ := correlatedGainOffsetPosScale W₁ β_d
  set lp₂ := correlatedGainOffsetPosScale W₂ β_d
  set lm₁ := correlatedGainOffsetNegScale W₁ β_d
  set lm₂ := correlatedGainOffsetNegScale W₂ β_d
  have hlp₁ : 0 < lp₁ := correlatedGainOffsetPosScale_pos hW₁ hβ_d
  have hlp₂ : 0 < lp₂ := correlatedGainOffsetPosScale_pos hW₂ hβ_d
  have hlm₁ : 0 < lm₁ := correlatedGainOffsetNegScale_pos hW₁ hβ_d
  have hlm₂ : 0 < lm₂ := correlatedGainOffsetNegScale_pos hW₂ hβ_d
  have hlp_lt : lp₁ < lp₂ := correlatedGainOffsetPosScale_strictMono hW₁ hW hβ_d
  have hprod₁ : lp₁ * lm₁ = W₁ * β_d := correlatedGainOffsetPosScale_mul_negScale hW₁.le hβ_d.le
  have hprod₂ : lp₂ * lm₂ = W₂ * β_d := correlatedGainOffsetPosScale_mul_negScale hW₂.le hβ_d.le
  have hfrac : lp₁ / (lp₁ + lm₁) < lp₂ / (lp₂ + lm₂) := by
    rw [div_lt_div_iff₀ (add_pos hlp₁ hlm₁) (add_pos hlp₂ hlm₂)]
    -- Equivalently lp₁ * lm₂ < lp₂ * lm₁, i.e., lm₂ / lp₂ < lm₁ / lp₁.
    -- Since lp * lm = W * β_d, lm / lp = W * β_d / lp², and lp / √W is strictly increasing in W!
    have hstep : lp₁ * lm₂ < lp₂ * lm₁ := by
      have h1 : (lp₁ * lm₂) * (lp₂ * lm₁) = (lp₁ * lm₁) * (lp₂ * lm₂) := by ring
      -- Direct: lp₁² * (W₂ * β_d) < lp₂² * (W₁ * β_d) since (lp/√W)² is increasing in W
      have hsq : lp₁ ^ 2 * W₂ < lp₂ ^ 2 * W₁ := by
        -- lp² = W * (W + 2β_d + √(W(W+4β_d))) / 2
        have hlp1_sq : lp₁ ^ 2 = W₁ * (W₁ + 2 * β_d + Real.sqrt (W₁ * (W₁ + 4 * β_d))) / 2 := by
          simp only [lp₁, correlatedGainOffsetPosScale_def]
          have hs := Real.sq_sqrt (mul_pos hW₁ (by linarith : 0 < W₁ + 4 * β_d)).le
          nlinarith
        have hlp2_sq : lp₂ ^ 2 = W₂ * (W₂ + 2 * β_d + Real.sqrt (W₂ * (W₂ + 4 * β_d))) / 2 := by
          simp only [lp₂, correlatedGainOffsetPosScale_def]
          have hs := Real.sq_sqrt (mul_pos hW₂ (by linarith : 0 < W₂ + 4 * β_d)).le
          nlinarith
        rw [hlp1_sq, hlp2_sq]
        have hs_lt : Real.sqrt (W₁ * (W₁ + 4 * β_d)) < Real.sqrt (W₂ * (W₂ + 4 * β_d)) :=
          Real.sqrt_lt_sqrt (by positivity) (by nlinarith)
        nlinarith [mul_pos hW₁ hW₂]
      have hmul : lp₁ * lm₂ * (lp₁ * lp₂) < lp₂ * lm₁ * (lp₁ * lp₂) := by
        have hL : lp₁ * lm₂ * (lp₁ * lp₂) = lp₁ ^ 2 * (lp₂ * lm₂) := by ring
        have hR : lp₂ * lm₁ * (lp₁ * lp₂) = lp₂ ^ 2 * (lp₁ * lm₁) := by ring
        rw [hL, hR, hprod₁, hprod₂]
        nlinarith
      exact lt_of_mul_lt_mul_right hmul (mul_pos hlp₁ hlp₂).le
    linarith
  have hexp : Real.exp (-(z / lp₁)) ≤ Real.exp (-(z / lp₂)) := by
    apply Real.exp_le_exp.mpr
    apply neg_le_neg
    exact div_le_div_of_nonneg_left hz hlp₁ hlp_lt.le
  calc
    lp₁ / (lp₁ + lm₁) * Real.exp (-(z / lp₁))
      < lp₂ / (lp₂ + lm₂) * Real.exp (-(z / lp₁)) := mul_lt_mul_of_pos_right hfrac (Real.exp_pos _)
    _ ≤ lp₂ / (lp₂ + lm₂) * Real.exp (-(z / lp₂)) :=
      mul_le_mul_of_nonneg_left hexp (div_pos hlp₂ (add_pos hlp₂ hlm₂)).le

/-- **Erratum 2 Counterexample (Exact Correlated Gaussian Model on $z < 0$)**:
for EVERY $0 < W_1 < W_2$ and $0 < \beta_d$, there exists $z < 0$ such that the exact correlated
Gaussian CCDF strictly **decreases** from $W_1$ to $W_2$:
$$\bar{F}_{\mathrm{correlatedGainOffsetLaw}(W_2, \beta_d)}(z) <
\bar{F}_{\mathrm{correlatedGainOffsetLaw}(W_1, \beta_d)}(z).$$
In particular, without the $\rho_{12} \to 0$ decoupling of Theorem 2, $Z_M^{(Y)}$ does **not**
stochastically dominate $Z_N^{(Y)}$ on all of $\mathbb{R}$ for any $0 < N < M$. -/
theorem exists_neg_measureCCDF_correlatedGainOffsetLaw_gt {W₁ W₂ β_d : ℝ}
    (hW₁ : 0 < W₁) (hW : W₁ < W₂) (hβ_d : 0 < β_d) :
    ∃ z < 0,
      measureCCDF (correlatedGainOffsetLaw W₂ β_d) z <
        measureCCDF (correlatedGainOffsetLaw W₁ β_d) z := by
  have hW₂ : 0 < W₂ := hW₁.trans hW
  set lp₁ := correlatedGainOffsetPosScale W₁ β_d
  set lp₂ := correlatedGainOffsetPosScale W₂ β_d
  set lm₁ := correlatedGainOffsetNegScale W₁ β_d
  set lm₂ := correlatedGainOffsetNegScale W₂ β_d
  have hlp₁ : 0 < lp₁ := correlatedGainOffsetPosScale_pos hW₁ hβ_d
  have hlp₂ : 0 < lp₂ := correlatedGainOffsetPosScale_pos hW₂ hβ_d
  have hlm₁ : 0 < lm₁ := correlatedGainOffsetNegScale_pos hW₁ hβ_d
  have hlm₂ : 0 < lm₂ := correlatedGainOffsetNegScale_pos hW₂ hβ_d
  have hlm_lt : lm₁ < lm₂ := correlatedGainOffsetNegScale_strictMono hW₁ hW hβ_d
  set c₁ := lm₁ / (lp₁ + lm₁)
  set c₂ := lm₂ / (lp₂ + lm₂)
  have hc₁ : 0 < c₁ := div_pos hlm₁ (add_pos hlp₁ hlm₁)
  have hc₂ : 0 < c₂ := div_pos hlm₂ (add_pos hlp₂ hlm₂)
  set δ := lm₁⁻¹ - lm₂⁻¹
  have hδ : 0 < δ := sub_pos.mpr (inv_strictAnti₀ hlm₁ hlm_lt)
  set t := max 1 (Real.log (c₁ / c₂) / δ + 1)
  have ht_pos : 0 < t := lt_of_lt_of_le one_pos (le_max_left _ _)
  refine ⟨-t, neg_lt_zero.mpr ht_pos, ?_⟩
  rw [measureCCDF_correlatedGainOffsetLaw_eq hW₂ hβ_d (-t),
    measureCCDF_correlatedGainOffsetLaw_eq hW₁ hβ_d (-t),
    ite_eq_left (neg_lt_zero.mpr ht_pos), ite_eq_left (neg_lt_zero.mpr ht_pos)]
  have hlog : Real.log (c₁ / c₂) < t * δ := by
    have hle : Real.log (c₁ / c₂) / δ + 1 ≤ t := le_max_right _ _
    have hlt : Real.log (c₁ / c₂) / δ < t := by linarith
    exact (div_lt_iff₀ hδ).mp hlt
  have hexp : c₁ / c₂ < Real.exp (t * δ) := by
    rw [← Real.exp_log (div_pos hc₁ hc₂)]
    exact Real.exp_lt_exp.mpr hlog
  have hratio : c₁ * Real.exp (-t / lm₁) < c₂ * Real.exp (-t / lm₂) := by
    have h1 : c₁ < c₂ * Real.exp (t * δ) := by
      have := (div_lt_iff₀ hc₂).mp hexp
      linarith
    have h2 := mul_lt_mul_of_pos_right h1 (Real.exp_pos (-t / lm₁))
    have hexp_eq : Real.exp (t * δ) * Real.exp (-t / lm₁) = Real.exp (-t / lm₂) := by
      rw [← Real.exp_add]
      congr 1
      simp only [δ]
      field_simp [hlm₁.ne', hlm₂.ne']
      ring
    linarith [show c₂ * Real.exp (t * δ) * Real.exp (-t / lm₁) = c₂ * Real.exp (-t / lm₂) by
      rw [mul_assoc, hexp_eq]]
  linarith

/-- Concrete witness for Erratum 2 at $N = 1$, $M = 2$, $\beta_d = 1$, $\beta_r = 1$:
the exact correlated Gaussian law at $M = 2$ does **not** stochastically dominate that at $N = 1$
on all of $\mathbb{R}$. -/
theorem correlatedGainOffsetLaw_counterexample_one_two :
    ¬ ∀ z : ℝ, measureCCDF (correlatedGainOffsetLaw ((1 : ℕ) * (1 : ℝ)) 1) z ≤
        measureCCDF (correlatedGainOffsetLaw ((2 : ℕ) * (1 : ℝ)) 1) z := by
  intro hall
  obtain ⟨z, _, hlt⟩ := exists_neg_measureCCDF_correlatedGainOffsetLaw_gt
    (W₁ := (1 : ℕ) * (1 : ℝ)) (W₂ := (2 : ℕ) * (1 : ℝ)) (β_d := 1)
    (by norm_num) (by norm_num) one_pos
  linarith [hall z]

/-! ### 3. Exponential-Model Channel Gain Stochastic Dominance -/

/-- **Stochastic Dominance of OOB Channel Gain With vs. Without IRS — CDF Form
(`\label{prop:stochastic_dominance_sub_6}`, Section III line 208)**:
for $0 < \beta_d$, $0 \le \beta_r$, any $N \in \mathbb{N}$, and all $z \in \mathbb{R}$, the CDF of
$\mathrm{Exp}((N\beta_r + \beta_d)^{-1})$ lies below the CDF of $\mathrm{Exp}(\beta_d^{-1})$. -/
theorem cdf_expMeasure_oob_le (N : ℕ) {β_d β_r : ℝ}
    (hβ_d : 0 < β_d) (hβ_r : 0 ≤ β_r) (z : ℝ) :
    cdf (expMeasure ((N : ℝ) * β_r + β_d)⁻¹) z ≤ cdf (expMeasure β_d⁻¹) z := by
  have hμ₁ : 0 < (N : ℝ) * β_r + β_d :=
    add_pos_of_nonneg_of_pos (mul_nonneg (Nat.cast_nonneg N) hβ_r) hβ_d
  have hl : 0 < β_d⁻¹ := inv_pos.mpr hβ_d
  have hr : 0 < ((N : ℝ) * β_r + β_d)⁻¹ := inv_pos.mpr hμ₁
  rw [cdf_expMeasure_eq hr z, cdf_expMeasure_eq hl z]
  split_ifs with hz
  · have hrate : ((N : ℝ) * β_r + β_d)⁻¹ ≤ β_d⁻¹ :=
      inv_anti₀ hβ_d (le_add_of_nonneg_left (mul_nonneg (Nat.cast_nonneg N) hβ_r))
    have hexp : Real.exp (-(β_d⁻¹ * z)) ≤ Real.exp (-(((N : ℝ) * β_r + β_d)⁻¹ * z)) :=
      Real.exp_le_exp.mpr (neg_le_neg (mul_le_mul_of_nonneg_right hrate hz))
    linarith
  · exact le_rfl

/-- **Stochastic Dominance of OOB Channel Gain With vs. Without IRS — CCDF Form
(`\label{prop:stochastic_dominance_sub_6}`, Section III line 208)**:
for $0 < \beta_d$, $0 \le \beta_r$, any $N \in \mathbb{N}$, and all $z \in \mathbb{R}$,
$\bar{F}_{|h_{2,q}|^2}(z) \le \bar{F}_{|h_{1,q}|^2}(z)$. -/
theorem measureCCDF_expMeasure_oob_ge (N : ℕ) {β_d β_r : ℝ}
    (hβ_d : 0 < β_d) (hβ_r : 0 ≤ β_r) (z : ℝ) :
    measureCCDF (expMeasure β_d⁻¹) z ≤
      measureCCDF (expMeasure ((N : ℝ) * β_r + β_d)⁻¹) z := by
  have hμ₁ : 0 < (N : ℝ) * β_r + β_d :=
    add_pos_of_nonneg_of_pos (mul_nonneg (Nat.cast_nonneg N) hβ_r) hβ_d
  let _ := isProbabilityMeasure_expMeasure (inv_pos.mpr hβ_d)
  let _ := isProbabilityMeasure_expMeasure (inv_pos.mpr hμ₁)
  rw [measureCCDF_eq_one_sub_cdf, measureCCDF_eq_one_sub_cdf]
  linarith [cdf_expMeasure_oob_le N hβ_d hβ_r z]

/-- **Strict Stochastic Dominance of OOB Channel Gain With vs. Without IRS on $(0, \infty)$
(`\label{prop:stochastic_dominance_sub_6}`)**:
for $0 < N$, $0 < \beta_d$, $0 < \beta_r$, and $0 < z$,
$\bar{F}_{|h_{2,q}|^2}(z) < \bar{F}_{|h_{1,q}|^2}(z)$. -/
theorem measureCCDF_expMeasure_oob_gt {N : ℕ} (hN : 0 < N) {β_d β_r : ℝ}
    (hβ_d : 0 < β_d) (hβ_r : 0 < β_r) {z : ℝ} (hz : 0 < z) :
    measureCCDF (expMeasure β_d⁻¹) z <
      measureCCDF (expMeasure ((N : ℝ) * β_r + β_d)⁻¹) z := by
  have hN_pos : 0 < (N : ℝ) * β_r := mul_pos (Nat.cast_pos.mpr hN) hβ_r
  have hμ₁ : 0 < (N : ℝ) * β_r + β_d := add_pos hN_pos hβ_d
  have hl : 0 < β_d⁻¹ := inv_pos.mpr hβ_d
  have hr : 0 < ((N : ℝ) * β_r + β_d)⁻¹ := inv_pos.mpr hμ₁
  let _ := isProbabilityMeasure_expMeasure hl
  let _ := isProbabilityMeasure_expMeasure hr
  rw [measureCCDF_eq_one_sub_cdf, measureCCDF_eq_one_sub_cdf,
    cdf_expMeasure_eq hl z, cdf_expMeasure_eq hr z,
    ite_eq_left hz.le, ite_eq_left hz.le, sub_sub_cancel, sub_sub_cancel]
  apply Real.exp_lt_exp.mpr
  apply neg_lt_neg
  exact mul_lt_mul_of_pos_right (inv_strictAnti₀ hβ_d (lt_add_of_pos_left β_d hN_pos)) hz

/-- **Almost-Surely Ordered Coupling of OOB Channel Gains Without and With an IRS
(`\label{prop:stochastic_dominance_sub_6}`, Section III line 208)**. -/
theorem exists_isCoupling_expMeasure_oob (N : ℕ) {β_d β_r : ℝ}
    (hβ_d : 0 < β_d) (hβ_r : 0 ≤ β_r) :
    ∃ γ : Measure (ℝ × ℝ),
      TauCeti.IsCoupling γ (expMeasure β_d⁻¹) (expMeasure ((N : ℝ) * β_r + β_d)⁻¹) ∧
        ∀ᵐ w ∂γ, w.1 ≤ w.2 := by
  have hμ₁ : 0 < (N : ℝ) * β_r + β_d :=
    add_pos_of_nonneg_of_pos (mul_nonneg (Nat.cast_nonneg N) hβ_r) hβ_d
  let _ := isProbabilityMeasure_expMeasure (inv_pos.mpr hβ_d)
  let _ := isProbabilityMeasure_expMeasure (inv_pos.mpr hμ₁)
  exact (Measure.exists_isCoupling_ae_fst_le_snd_iff_cdf_le
    (expMeasure β_d⁻¹) (expMeasure ((N : ℝ) * β_r + β_d)⁻¹)).mpr
      (cdf_expMeasure_oob_le N hβ_d hβ_r)

end StochasticDominance

end Papers.arxiv_2302_12616
