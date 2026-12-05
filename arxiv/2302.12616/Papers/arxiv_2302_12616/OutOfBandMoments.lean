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

public import Papers.arxiv_2302_12616.ErgodicRate
public import TauCeti.Probability.Distributions.AsymmetricLaplace.Basic

/-!
# Out-of-Band Channel Gain Moments, Correlation, and Correlated-Exponential Difference Law

This module formalizes Equations (10)–(12) (`\label{eq:aux_RV_defn}`, `\label{eq:snr_offset}`,
`\label{eq:ccdf_notation}`) and Appendix B (`\label{sec:ccdf_proof}`, Equations (20)–(25)) of
L. Yashvanth and C. R. Murthy, *"Does an IRS Degrade Out-of-Band Performance?"*
(`arXiv:2302.12616v1`):

1. **OOB Channel Gains, Gain Offset $Z_N^{(Y)}$, and CCDF Definitions**: `oobGainWithIRS`,
   `oobGainWithoutIRS`, `oobGainOffset`, `ccdf`, `measureCCDF`, `measureCCDF_eq_one_sub_cdf`.
2. **Exact Finite-$N$ Rayleigh Channel Mixed Moment & Covariance (Appendix B, line 317)**:
   proves directly on the actual finite-$N$ Rayleigh channel variables `(h_d, f, g)` (without any
   Gaussian approximation) that
   $$\mathbb{E}[\tilde{h}_{1,q}\tilde{h}_{2,q}] = N\beta_{r,q}\beta_{d,q} + 2\beta_{d,q}^2,
     \qquad \mathrm{Cov}(\tilde{h}_{1,q}, \tilde{h}_{2,q}) = \beta_{d,q}^2,$$
   together with the Gaussian-approximation moments and power correlation coefficient
   $\rho_{12} = 1 / (1 + N(\beta_{r,q}/\beta_{d,q})) \to 0$ (`oobGainCorrelation_eq`,
   `tendsto_oobGainCorrelation_zero`).
3. **Exact Correlated-Gaussian Quadratic Form Law and Simon's CDF (`\label{eq:cdf_simon}`,
   `\label{eq:cdf_simon_parameters}`, `\label{eq:CCDF_Simon1}`)**:
   - Proves via explicit $2 \times 2$ real orthogonal diagonalization that for independent
     $S \sim \mathcal{CN}(0, W)$ and $h_d \sim \mathcal{CN}(0, \beta_d)$ ($W > 0$, $\beta_d > 0$),
     the exact law of $\|S + h_d\|^2 - \|h_d\|^2$ is the asymmetric Laplace law
     `correlatedGainOffsetLaw W β_d` with scales $\lambda_\pm(W, \beta_d) =
     \frac{1}{2}(\sqrt{W(W + 4\beta_d)} \pm W)$.
   - Proves that the exact CDF of `correlatedGainOffsetLaw (N * β_r) β_d` equals
     `simonCDF (N * β_r + β_d) β_d (Real.sqrt (oobGainCorrelation N β_d β_r)) z` (using the
     complex-Gaussian amplitude correlation $\sqrt{\rho_{12}}$), proves the finite-$N$ discrepancy
     counterexample when the squared-modulus correlation $\rho_{12}$ is plugged directly into
     `simonCDF` (`simonCDF_powerCorr_ne_exact_cdf_at_zero`), and proves that the $\rho \to 0$ limit
     yields `asymptoticMeanCCDF` (`one_sub_simonCDF_zero`, `tendsto_one_sub_simonCDF_nhds_zero`).

## Main declarations

- `Papers.«arxiv-2302.12616».oobGainWithIRS`, `Papers.«arxiv-2302.12616».oobGainWithoutIRS`,
  `Papers.«arxiv-2302.12616».oobGainOffset`, `Papers.«arxiv-2302.12616».ccdf`,
  `Papers.«arxiv-2302.12616».measureCCDF`, `Papers.«arxiv-2302.12616».measureCCDF_eq_one_sub_cdf`
- `Papers.«arxiv-2302.12616».integral_oobGainWithIRS_mul_oobGainWithoutIRS`,
  `Papers.«arxiv-2302.12616».integral_cov_oobGainWithIRS_oobGainWithoutIRS`,
  `Papers.«arxiv-2302.12616».oobGainCorrelation`,
  `Papers.«arxiv-2302.12616».oobGainCorrelation_eq`,
  `Papers.«arxiv-2302.12616».tendsto_oobGainCorrelation_zero`
- `Papers.«arxiv-2302.12616».correlatedGainOffsetPosScale`,
  `Papers.«arxiv-2302.12616».correlatedGainOffsetNegScale`,
  `Papers.«arxiv-2302.12616».correlatedGainOffsetLaw`,
  `Papers.«arxiv-2302.12616».hasLaw_norm_sq_add_sub_norm_sq_correlatedGainOffsetLaw`
- `Papers.«arxiv-2302.12616».simonGamma`, `Papers.«arxiv-2302.12616».simonAlphaPlus`,
  `Papers.«arxiv-2302.12616».simonAlphaMinus`, `Papers.«arxiv-2302.12616».simonCDF`,
  `Papers.«arxiv-2302.12616».asymptoticMeanCCDF`,
  `Papers.«arxiv-2302.12616».one_sub_simonCDF_zero`,
  `Papers.«arxiv-2302.12616».tendsto_one_sub_simonCDF_nhds_zero`,
  `Papers.«arxiv-2302.12616».cdf_correlatedGainOffsetLaw_eq_simonCDF_sqrt`,
  `Papers.«arxiv-2302.12616».simonCDF_powerCorr_ne_exact_cdf_at_zero`

## Source correspondence

- `IRS_arxiv_june.tex` (`arXiv:2302.12616v1`):
  - Section III (`\label{sec:OOB_perf_analysis}`), Equations `\label{eq:aux_RV_defn}`,
    `\label{eq:snr_offset}`, and `\label{eq:ccdf_notation}`: `oobGainWithIRS`,
    `oobGainWithoutIRS`, `oobGainOffset`, `ccdf`, `measureCCDF`.
  - Appendix B (`\label{sec:ccdf_proof}`), Equations `\label{eq:corr_coeff}`,
    `\label{eq:rho_value}`, `\label{eq:cdf_simon}`, `\label{eq:cdf_simon_parameters}`, and
    `\label{eq:CCDF_Simon1}`: `integral_oobGainWithIRS_mul_oobGainWithoutIRS`,
    `integral_cov_oobGainWithIRS_oobGainWithoutIRS`, `oobGainCorrelation_eq`,
    `tendsto_oobGainCorrelation_zero`, `correlatedGainOffsetLaw`,
    `hasLaw_norm_sq_add_sub_norm_sq_correlatedGainOffsetLaw`,
    `cdf_correlatedGainOffsetLaw_eq_simonCDF_sqrt`, `simonCDF_powerCorr_ne_exact_cdf_at_zero`,
    `one_sub_simonCDF_zero`, `tendsto_one_sub_simonCDF_nhds_zero`.
-/

public section

open Filter Finset MeasureTheory Matrix ProbabilityTheory Real Set TauCeti.Probability
open scoped BigOperators ComplexOrder ENNReal NNReal Topology

namespace Papers.arxiv_2302_12616

/-! ### 1. Out-of-Band Channel Power Gains, Gain Offset $Z_N^{(Y)}$, and CCDF Definitions -/

section OOBGainDefinitions

variable {N : ℕ}

/-- Out-of-band (OOB) channel power gain $|h_{1,q}|^2 = \left|\sum_{n=1}^N f_n^Y g_{q,n} +
h_{d,q}\right|^2$ witnessed by an OOB UE-$q$ served by BS-Y in the presence of an $N$-element IRS
(`\label{eq:aux_RV_defn}`). -/
noncomputable def oobGainWithIRS (h_d : ℂ) (f g : Fin N → ℂ) : ℝ :=
  ‖(∑ n : Fin N, f n * g n) + h_d‖ ^ 2

theorem oobGainWithIRS_def (h_d : ℂ) (f g : Fin N → ℂ) :
    oobGainWithIRS h_d f g = ‖(∑ n : Fin N, f n * g n) + h_d‖ ^ 2 := by rfl

theorem oobGainWithIRS_eq_unconfiguredChannelGain (h_d : ℂ) (f g : Fin N → ℂ) :
    oobGainWithIRS h_d f g = unconfiguredChannelGain h_d f g := by
  rw [oobGainWithIRS_def, unconfiguredChannelGain_def]

theorem oobGainWithIRS_nonneg (h_d : ℂ) (f g : Fin N → ℂ) :
    0 ≤ oobGainWithIRS h_d f g :=
  sq_nonneg _

/-- Out-of-band (OOB) channel power gain $|h_{2,q}|^2 = |h_{d,q}|^2$ witnessed by an OOB UE-$q$
served by BS-Y in the absence of the IRS (`\label{eq:aux_RV_defn}`). -/
noncomputable def oobGainWithoutIRS (h_d : ℂ) : ℝ :=
  ‖h_d‖ ^ 2

theorem oobGainWithoutIRS_def (h_d : ℂ) :
    oobGainWithoutIRS h_d = ‖h_d‖ ^ 2 := by rfl

theorem oobGainWithoutIRS_nonneg (h_d : ℂ) :
    0 ≤ oobGainWithoutIRS h_d :=
  sq_nonneg _

/-- When $N = 0$, the OOB channel power gain with an IRS reduces to the direct channel power gain
`oobGainWithoutIRS` (`\label{eq:aux_RV_defn}`). -/
@[simp, grind =]
theorem oobGainWithIRS_fin_zero (h_d : ℂ) (f g : Fin 0 → ℂ) :
    oobGainWithIRS h_d f g = oobGainWithoutIRS h_d := by
  simp [oobGainWithIRS_def, oobGainWithoutIRS_def]

/-- Instantaneous OOB channel power gain offset
$Z_N^{(Y)} = |h_{1,q}|^2 + \left(-\mathbbm{1}_{\{N \ne 0\}}\right)|h_{2,q}|^2$
comparing the OOB channel gain in the presence and absence of an $N$-element IRS
(`\label{eq:snr_offset}`). -/
noncomputable def oobGainOffset (h_d : ℂ) (f g : Fin N → ℂ) : ℝ :=
  oobGainWithIRS h_d f g + (if N ≠ 0 then -1 else 0) * oobGainWithoutIRS h_d

theorem oobGainOffset_def (h_d : ℂ) (f g : Fin N → ℂ) :
    oobGainOffset h_d f g =
      oobGainWithIRS h_d f g + (if N ≠ 0 then -1 else 0) * oobGainWithoutIRS h_d := by rfl

/-- For $N \ne 0$, the OOB channel gain offset $Z_N^{(Y)}$ is the difference
$|h_{1,q}|^2 - |h_{2,q}|^2$ (`\label{eq:snr_offset}`). -/
@[simp, grind =]
theorem oobGainOffset_of_ne_zero (hN : N ≠ 0) (h_d : ℂ) (f g : Fin N → ℂ) :
    oobGainOffset h_d f g = oobGainWithIRS h_d f g - oobGainWithoutIRS h_d := by
  rw [oobGainOffset_def, ite_eq_left hN, neg_one_mul, ← sub_eq_add_neg]

/-- For $N = 0$ (absence of the IRS), the indicator $-\mathbbm{1}_{\{N \ne 0\}}$ vanishes and
$Z_0^{(Y)} = |h_{2,q}|^2$ (`\label{eq:snr_offset}`). -/
@[simp, grind =]
theorem oobGainOffset_fin_zero (h_d : ℂ) (f g : Fin 0 → ℂ) :
    oobGainOffset h_d f g = oobGainWithoutIRS h_d := by
  simp [oobGainOffset_def]

/-- Complementary cumulative distribution function (CCDF)
$\bar{F}_X(z) = \mathbb{P}(X \ge z)$ of a real-valued random variable $X$ under measure $P$
(`\label{eq:ccdf_notation}`). -/
noncomputable def ccdf {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (X : Ω → ℝ) (z : ℝ) : ℝ :=
  P.real {ω | z ≤ X ω}

theorem ccdf_def {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (X : Ω → ℝ) (z : ℝ) :
    ccdf P X z = P.real {ω | z ≤ X ω} := by rfl

/-- Complementary cumulative distribution function $\bar{F}_\mu(z) = \mu([z, \infty))$ of a real
measure $\mu$ (`\label{eq:ccdf_notation}`). -/
noncomputable def measureCCDF (μ : Measure ℝ) (z : ℝ) : ℝ :=
  μ.real (Set.Ici z)

theorem measureCCDF_def (μ : Measure ℝ) (z : ℝ) :
    measureCCDF μ z = μ.real (Set.Ici z) := by rfl

/-- If a random variable $X$ has law $\mu$ under $P$, its CCDF equals `measureCCDF μ`. -/
theorem HasLaw.ccdf_eq_measureCCDF {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X : Ω → ℝ} {μ : Measure ℝ} (hX : HasLaw X μ P) (z : ℝ) :
    ccdf P X z = measureCCDF μ z := by
  rw [ccdf_def, measureCCDF_def, ← hX.map_eq,
    map_measureReal_apply_of_aemeasurable hX.aemeasurable measurableSet_Ici]
  rfl

/-- For an atomless real probability measure $\mu$, the CCDF satisfies
$\bar{F}_\mu(z) = 1 - F_\mu(z)$ for all $z \in \mathbb{R}$ (Appendix B, line 338). -/
theorem measureCCDF_eq_one_sub_cdf (μ : Measure ℝ) [IsProbabilityMeasure μ]
    [NullSingletonClass μ] (z : ℝ) :
    measureCCDF μ z = 1 - cdf μ z := by
  rw [measureCCDF_def, ← Set.compl_Iio, measureReal_compl measurableSet_Iio, probReal_univ,
    measureReal_congr Iio_ae_eq_Iic, cdf_eq_real]

end OOBGainDefinitions

/-! ### 2. Exact Finite-$N$ and Gaussian-Model Mixed Moments, Covariance, and $\rho_{12}$ -/

section MixedMomentsAndCorrelation

private lemma norm_sq_add_add_norm_sq_neg_add (s w : ℂ) :
    ‖s + w‖ ^ 2 + ‖-s + w‖ ^ 2 = 2 * ‖s‖ ^ 2 + 2 * ‖w‖ ^ 2 := by
  simp only [Complex.sq_norm, Complex.normSq_apply, Complex.add_re, Complex.add_im,
    Complex.neg_re, Complex.neg_im]
  ring

private lemma norm_sq_add_add_norm_sq_add_neg (s w : ℂ) :
    ‖s + w‖ ^ 2 + ‖s + (-w)‖ ^ 2 = 2 * ‖s‖ ^ 2 + 2 * ‖w‖ ^ 2 := by
  simp only [Complex.sq_norm, Complex.normSq_apply, Complex.add_re, Complex.add_im,
    Complex.neg_re, Complex.neg_im]
  ring

private lemma norm_sq_add_le_two_mul_add (s w : ℂ) :
    ‖s + w‖ ^ 2 ≤ 2 * ‖s‖ ^ 2 + 2 * ‖w‖ ^ 2 := by
  have hnonneg : 0 ≤ ‖-s + w‖ ^ 2 := sq_nonneg _
  linarith [norm_sq_add_add_norm_sq_neg_add s w]

private lemma measurePreserving_neg_fst_complexGaussianLaw (σ₁ σ₂ : ℝ) :
    MeasurePreserving (fun p : ℂ × ℂ ↦ (-p.1, p.2))
      ((complexGaussianLaw σ₁).prod (complexGaussianLaw σ₂))
      ((complexGaussianLaw σ₁).prod (complexGaussianLaw σ₂)) := by
  have h1 : MeasurePreserving (fun z : ℂ ↦ -z)
      (complexGaussianLaw σ₁) (complexGaussianLaw σ₁) :=
    ⟨by fun_prop, complexGaussianLaw_map_neg σ₁⟩
  exact h1.prod (MeasurePreserving.id (complexGaussianLaw σ₂))

/-- **Exact Mixed Moment of OOB Channel Gains on the Finite-$N$ Rayleigh Model
(Appendix B, line 317)**:
without any Gaussian approximation, for independent $h_{d,q} \sim \mathcal{CN}(0, \beta_d)$,
$\mathbf{f}^Y \sim \mathcal{CN}(\mathbf{0}, \beta_f \mathbf{I}_N)$, and
$\mathbf{g}_q \sim \mathcal{CN}(\mathbf{0}, \beta_g \mathbf{I}_N)$ ($0 \le \beta_d, \beta_f,
\beta_g$),
$$\mathbb{E}\left[\tilde{h}_{1,q}\tilde{h}_{2,q}\right] = N \beta_f \beta_g \beta_d + 2 \beta_d^2.$$
-/
theorem integral_oobGainWithIRS_mul_oobGainWithoutIRS {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {N : ℕ} {h_d : Ω → ℂ} {f g : Ω → Fin N → ℂ} {β_d β_f β_g : ℝ}
    (hh_d : HasLaw h_d (complexGaussianLaw β_d) P)
    (hf : HasLaw f (complexGaussianVecLaw N β_f) P)
    (hg : HasLaw g (complexGaussianVecLaw N β_g) P)
    (hind_fg : IndepFun f g P)
    (hind_d : IndepFun h_d (fun ω ↦ (f ω, g ω)) P)
    (hβ_d : 0 ≤ β_d) (hβ_f : 0 ≤ β_f) (hβ_g : 0 ≤ β_g) :
    (∫ ω, oobGainWithIRS (h_d ω) (f ω) (g ω) * oobGainWithoutIRS (h_d ω) ∂P) =
      (N : ℝ) * (β_f * β_g) * β_d + 2 * β_d ^ 2 := by
  let _ : IsProbabilityMeasure P := hh_d.isProbabilityMeasure
  let μfg := (complexGaussianVecLaw N β_f).prod (complexGaussianVecLaw N β_g)
  let μ := (complexGaussianLaw β_d).prod μfg
  have hjoint : HasLaw (fun ω ↦ (h_d ω, (f ω, g ω))) μ P :=
    hind_d.hasLaw_prod hh_d (hind_fg.hasLaw_prod hf hg)
  let F : ℂ × ((Fin N → ℂ) × (Fin N → ℂ)) → ℝ :=
    fun q ↦ oobGainWithIRS q.1 q.2.1 q.2.2 * oobGainWithoutIRS q.1
  have hF_meas : Measurable F := by
    simp only [F, oobGainWithIRS_def, oobGainWithoutIRS_def]
    fun_prop
  change (∫ ω, F (h_d ω, (f ω, g ω)) ∂P) = _
  rw [← integral_map hjoint.aemeasurable hF_meas.aestronglyMeasurable, hjoint.map_eq]
  have h1_int : Integrable
      (fun q : ℂ × ((Fin N → ℂ) × (Fin N → ℂ)) ↦
        2 * (‖∑ n : Fin N, q.2.1 n * q.2.2 n‖ ^ 2 * ‖q.1‖ ^ 2)) μ := by
    have hrew : (fun q : ℂ × ((Fin N → ℂ) × (Fin N → ℂ)) ↦
        2 * (‖∑ n : Fin N, q.2.1 n * q.2.2 n‖ ^ 2 * ‖q.1‖ ^ 2)) =
        fun q ↦ 2 * (‖q.1‖ ^ 2 * ‖∑ n : Fin N, q.2.1 n * q.2.2 n‖ ^ 2) := by
      funext q; ring
    rw [hrew]
    exact ((integrable_norm_sq_complexGaussianLaw β_d).mul_prod
      (integrable_norm_sq_sum_mul_prod N β_f β_g)).const_mul 2
  have h2_int : Integrable
      (fun q : ℂ × ((Fin N → ℂ) × (Fin N → ℂ)) ↦ 2 * (‖q.1‖ ^ 2) ^ 2) μ :=
    ((integrable_sq_norm_sq_complexGaussianLaw β_d).const_mul 2).comp_fst μfg
  have hF_int : Integrable F μ := by
    refine (h1_int.add h2_int).mono' hF_meas.aestronglyMeasurable (ae_of_all _ fun q ↦ ?_)
    have hnn : 0 ≤ F q := mul_nonneg (sq_nonneg _) (sq_nonneg _)
    rw [Real.norm_of_nonneg hnn]
    simp only [F, oobGainWithIRS_def, oobGainWithoutIRS_def, Pi.add_apply]
    have hle := mul_le_mul_of_nonneg_right
      (norm_sq_add_le_two_mul_add (∑ n : Fin N, q.2.1 n * q.2.2 n) q.1) (sq_nonneg ‖q.1‖)
    linarith
  have hmp1 : MeasurePreserving (fun z : ℂ ↦ -z)
      (complexGaussianLaw β_d) (complexGaussianLaw β_d) :=
    ⟨by fun_prop, complexGaussianLaw_map_neg β_d⟩
  have hmp : MeasurePreserving (fun q : ℂ × ((Fin N → ℂ) × (Fin N → ℂ)) ↦ (-q.1, q.2)) μ μ :=
    hmp1.prod (MeasurePreserving.id μfg)
  have hsymm : (∫ q, F (-q.1, q.2) ∂μ) = ∫ q, F q ∂μ := by
    have h := integral_map hmp.aemeasurable hF_meas.aestronglyMeasurable
    rw [hmp.map_eq] at h
    exact h.symm
  have hF_neg_int : Integrable (fun q ↦ F (-q.1, q.2)) μ :=
    hmp.integrable_comp_of_integrable hF_int
  have hpara (q : ℂ × ((Fin N → ℂ) × (Fin N → ℂ))) :
      F q + F (-q.1, q.2) =
        2 * (‖∑ n : Fin N, q.2.1 n * q.2.2 n‖ ^ 2 * ‖q.1‖ ^ 2) + 2 * (‖q.1‖ ^ 2) ^ 2 := by
    simp only [F, oobGainWithIRS_def, oobGainWithoutIRS_def, norm_neg]
    linear_combination
      (norm_sq_add_add_norm_sq_add_neg (∑ n : Fin N, q.2.1 n * q.2.2 n) q.1) * ‖q.1‖ ^ 2
  have hsum : (∫ q, F q ∂μ) + (∫ q, F (-q.1, q.2) ∂μ) =
      2 * ((N : ℝ) * (β_f * β_g) * β_d) + 2 * (2 * β_d ^ 2) := by
    rw [← integral_add hF_int hF_neg_int]
    simp_rw [hpara]
    rw [integral_add h1_int h2_int]
    have h1_val : (∫ q, 2 * (‖∑ n : Fin N, q.2.1 n * q.2.2 n‖ ^ 2 * ‖q.1‖ ^ 2) ∂μ) =
        2 * ((N : ℝ) * (β_f * β_g) * β_d) := by
      have hrew : (fun q : ℂ × ((Fin N → ℂ) × (Fin N → ℂ)) ↦
          2 * (‖∑ n : Fin N, q.2.1 n * q.2.2 n‖ ^ 2 * ‖q.1‖ ^ 2)) =
          fun q ↦ 2 * (‖q.1‖ ^ 2 * ‖∑ n : Fin N, q.2.1 n * q.2.2 n‖ ^ 2) := by
        funext q; ring
      rw [hrew, integral_const_mul,
        integral_prod_mul (μ := complexGaussianLaw β_d) (ν := μfg)
          (fun z : ℂ ↦ ‖z‖ ^ 2)
          (fun p : (Fin N → ℂ) × (Fin N → ℂ) ↦ ‖∑ n : Fin N, p.1 n * p.2 n‖ ^ 2),
        integral_norm_sq_complexGaussianLaw hβ_d,
        integral_norm_sq_sum_mul_prod N hβ_f hβ_g]
      ring
    have h2_val : (∫ q, 2 * (‖q.1‖ ^ 2) ^ 2 ∂μ) = 2 * (2 * β_d ^ 2) := by
      rw [integral_fun_fst (μ := complexGaussianLaw β_d) (ν := μfg)
        (fun z : ℂ ↦ 2 * (‖z‖ ^ 2) ^ 2), integral_const_mul,
        integral_sq_norm_sq_complexGaussianLaw hβ_d, probReal_univ, one_smul]
    rw [h1_val, h2_val]
  linarith

/-- **Exact Covariance of OOB Channel Gains on the Finite-$N$ Rayleigh Model
(Appendix B, Equations (20)–(21), `\label{eq:corr_coeff}`)**:
for independent $h_{d,q} \sim \mathcal{CN}(0, \beta_d)$,
$\mathbf{f}^Y \sim \mathcal{CN}(\mathbf{0}, \beta_f \mathbf{I}_N)$, and
$\mathbf{g}_q \sim \mathcal{CN}(\mathbf{0}, \beta_g \mathbf{I}_N)$ ($0 \le \beta_d, \beta_f,
\beta_g$),
$$\mathbb{E}\left[(\tilde{h}_{1,q} - (N\beta_f\beta_g + \beta_d))(\tilde{h}_{2,q} -
\beta_d)\right] = \beta_d^2.$$ -/
theorem integral_cov_oobGainWithIRS_oobGainWithoutIRS {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {N : ℕ} {h_d : Ω → ℂ} {f g : Ω → Fin N → ℂ} {β_d β_f β_g : ℝ}
    (hh_d : HasLaw h_d (complexGaussianLaw β_d) P)
    (hf : HasLaw f (complexGaussianVecLaw N β_f) P)
    (hg : HasLaw g (complexGaussianVecLaw N β_g) P)
    (hind_fg : IndepFun f g P)
    (hind_d : IndepFun h_d (fun ω ↦ (f ω, g ω)) P)
    (hβ_d : 0 ≤ β_d) (hβ_f : 0 ≤ β_f) (hβ_g : 0 ≤ β_g) :
    (∫ ω, (oobGainWithIRS (h_d ω) (f ω) (g ω) - ((N : ℝ) * (β_f * β_g) + β_d)) *
        (oobGainWithoutIRS (h_d ω) - β_d) ∂P) = β_d ^ 2 := by
  let _ : IsProbabilityMeasure P := hh_d.isProbabilityMeasure
  let μfg := (complexGaussianVecLaw N β_f).prod (complexGaussianVecLaw N β_g)
  let μ := (complexGaussianLaw β_d).prod μfg
  have hjoint : HasLaw (fun ω ↦ (h_d ω, (f ω, g ω))) μ P :=
    hind_d.hasLaw_prod hh_d (hind_fg.hasLaw_prod hf hg)
  have hint_prod : Integrable
      (fun ω ↦ oobGainWithIRS (h_d ω) (f ω) (g ω) * oobGainWithoutIRS (h_d ω)) P := by
    have h1 : Integrable
        (fun q : ℂ × ((Fin N → ℂ) × (Fin N → ℂ)) ↦
          2 * (‖q.1‖ ^ 2 * ‖∑ n : Fin N, q.2.1 n * q.2.2 n‖ ^ 2)) μ :=
      ((integrable_norm_sq_complexGaussianLaw β_d).mul_prod
        (integrable_norm_sq_sum_mul_prod N β_f β_g)).const_mul 2
    have h2 : Integrable
        (fun q : ℂ × ((Fin N → ℂ) × (Fin N → ℂ)) ↦ 2 * (‖q.1‖ ^ 2) ^ 2) μ :=
      ((integrable_sq_norm_sq_complexGaussianLaw β_d).const_mul 2).comp_fst μfg
    have hF_meas : Measurable
        (fun q : ℂ × ((Fin N → ℂ) × (Fin N → ℂ)) ↦
          oobGainWithIRS q.1 q.2.1 q.2.2 * oobGainWithoutIRS q.1) := by
      simp only [oobGainWithIRS_def, oobGainWithoutIRS_def]
      fun_prop
    have hF_int : Integrable
        (fun q : ℂ × ((Fin N → ℂ) × (Fin N → ℂ)) ↦
          oobGainWithIRS q.1 q.2.1 q.2.2 * oobGainWithoutIRS q.1) μ := by
      refine (h1.add h2).mono' hF_meas.aestronglyMeasurable (ae_of_all _ fun q ↦ ?_)
      simp only [oobGainWithIRS_def, oobGainWithoutIRS_def, Pi.add_apply]
      rw [Real.norm_of_nonneg (mul_nonneg (sq_nonneg _) (sq_nonneg _))]
      have hle := mul_le_mul_of_nonneg_right
        (norm_sq_add_le_two_mul_add (∑ n : Fin N, q.2.1 n * q.2.2 n) q.1) (sq_nonneg ‖q.1‖)
      linarith
    exact hjoint.integrable_comp hF_int
  have hint_h1 : Integrable (fun ω ↦ oobGainWithIRS (h_d ω) (f ω) (g ω)) P := by
    simpa only [oobGainWithIRS_eq_unconfiguredChannelGain] using
      integrable_unconfiguredChannelGain hh_d hf hg hind_fg hind_d
  have hint_h2 : Integrable (fun ω ↦ oobGainWithoutIRS (h_d ω)) P := by
    simpa only [oobGainWithoutIRS_def] using integrable_norm_sq_of_hasLaw_complexGaussianLaw hh_d
  have hint_h1_mul : Integrable (fun ω ↦ β_d * oobGainWithIRS (h_d ω) (f ω) (g ω)) P :=
    hint_h1.const_mul β_d
  have hint_h2_mul : Integrable
      (fun ω ↦ ((N : ℝ) * (β_f * β_g) + β_d) * oobGainWithoutIRS (h_d ω)) P :=
    hint_h2.const_mul _
  have hint_const : Integrable (fun _ : Ω ↦ ((N : ℝ) * (β_f * β_g) + β_d) * β_d) P :=
    integrable_const _
  have h12 : Integrable
      (fun ω ↦ oobGainWithIRS (h_d ω) (f ω) (g ω) * oobGainWithoutIRS (h_d ω) -
        β_d * oobGainWithIRS (h_d ω) (f ω) (g ω)) P := hint_prod.sub hint_h1_mul
  have h34 : Integrable
      (fun ω ↦ ((N : ℝ) * (β_f * β_g) + β_d) * oobGainWithoutIRS (h_d ω) -
        ((N : ℝ) * (β_f * β_g) + β_d) * β_d) P := hint_h2_mul.sub hint_const
  have hexpand :
      (fun ω ↦ (oobGainWithIRS (h_d ω) (f ω) (g ω) - ((N : ℝ) * (β_f * β_g) + β_d)) *
        (oobGainWithoutIRS (h_d ω) - β_d)) =
      fun ω ↦
        (oobGainWithIRS (h_d ω) (f ω) (g ω) * oobGainWithoutIRS (h_d ω) -
          β_d * oobGainWithIRS (h_d ω) (f ω) (g ω)) -
        (((N : ℝ) * (β_f * β_g) + β_d) * oobGainWithoutIRS (h_d ω) -
          ((N : ℝ) * (β_f * β_g) + β_d) * β_d) := by
    funext ω; ring
  have hh1_val : (∫ ω, oobGainWithIRS (h_d ω) (f ω) (g ω) ∂P) = (N : ℝ) * (β_f * β_g) + β_d := by
    simp_rw [oobGainWithIRS_eq_unconfiguredChannelGain]
    rw [integral_unconfiguredChannelGain_eq_expectedOutOfBandGain
      hh_d hf hg hind_fg hind_d hβ_d hβ_f hβ_g, expectedOutOfBandGain_def]
  have hh2_val : (∫ ω, oobGainWithoutIRS (h_d ω) ∂P) = β_d := by
    simp_rw [oobGainWithoutIRS_def]
    exact integral_norm_sq_of_hasLaw_complexGaussianLaw hh_d hβ_d
  rw [hexpand, integral_sub h12 h34, integral_sub hint_prod hint_h1_mul,
    integral_sub hint_h2_mul hint_const,
    integral_oobGainWithIRS_mul_oobGainWithoutIRS hh_d hf hg hind_fg hind_d hβ_d hβ_f hβ_g,
    integral_const_mul, hh1_val, integral_const_mul, hh2_val, integral_const]
  simp only [probReal_univ, one_smul]
  ring

private lemma two_mul_norm_sq_mul_le (s w : ℂ) :
    2 * (‖s‖ ^ 2 * ‖w‖ ^ 2) ≤ (‖s‖ ^ 2) ^ 2 + (‖w‖ ^ 2) ^ 2 := by
  have hsq : 0 ≤ (‖s‖ ^ 2 - ‖w‖ ^ 2) ^ 2 := sq_nonneg _
  linarith

private lemma integrable_two_mul_norm_sq_mul_complexGaussianLaw (σ₁ σ₂ : ℝ) :
    Integrable (fun p : ℂ × ℂ ↦ 2 * (‖p.1‖ ^ 2 * ‖p.2‖ ^ 2))
      ((complexGaussianLaw σ₁).prod (complexGaussianLaw σ₂)) := by
  have h1 : Integrable (fun p : ℂ × ℂ ↦ (‖p.1‖ ^ 2) ^ 2)
      ((complexGaussianLaw σ₁).prod (complexGaussianLaw σ₂)) :=
    (integrable_sq_norm_sq_complexGaussianLaw σ₁).comp_fst _
  have h2 : Integrable (fun p : ℂ × ℂ ↦ (‖p.2‖ ^ 2) ^ 2)
      ((complexGaussianLaw σ₁).prod (complexGaussianLaw σ₂)) :=
    (integrable_sq_norm_sq_complexGaussianLaw σ₂).comp_snd _
  refine (h1.add h2).mono' (by fun_prop) (ae_of_all _ fun p ↦ ?_)
  rw [Real.norm_of_nonneg (by positivity)]
  exact two_mul_norm_sq_mul_le p.1 p.2

private lemma integrable_norm_sq_add_complexGaussianLaw (σ₁ σ₂ : ℝ) :
    Integrable (fun p : ℂ × ℂ ↦ ‖p.1 + p.2‖ ^ 2)
      ((complexGaussianLaw σ₁).prod (complexGaussianLaw σ₂)) := by
  have h1 : Integrable (fun p : ℂ × ℂ ↦ 2 * ‖p.1‖ ^ 2)
      ((complexGaussianLaw σ₁).prod (complexGaussianLaw σ₂)) :=
    ((integrable_norm_sq_complexGaussianLaw σ₁).const_mul 2).comp_fst _
  have h2 : Integrable (fun p : ℂ × ℂ ↦ 2 * ‖p.2‖ ^ 2)
      ((complexGaussianLaw σ₁).prod (complexGaussianLaw σ₂)) :=
    ((integrable_norm_sq_complexGaussianLaw σ₂).const_mul 2).comp_snd _
  refine (h1.add h2).mono' (by fun_prop) (ae_of_all _ fun p ↦ ?_)
  rw [Real.norm_of_nonneg (sq_nonneg _)]
  exact norm_sq_add_le_two_mul_add p.1 p.2

private lemma integrable_norm_sq_add_mul_norm_sq_complexGaussianLaw (σ₁ σ₂ : ℝ) :
    Integrable (fun p : ℂ × ℂ ↦ ‖p.1 + p.2‖ ^ 2 * ‖p.2‖ ^ 2)
      ((complexGaussianLaw σ₁).prod (complexGaussianLaw σ₂)) := by
  have h1 := integrable_two_mul_norm_sq_mul_complexGaussianLaw σ₁ σ₂
  have h2 : Integrable (fun p : ℂ × ℂ ↦ 2 * (‖p.2‖ ^ 2) ^ 2)
      ((complexGaussianLaw σ₁).prod (complexGaussianLaw σ₂)) :=
    ((integrable_sq_norm_sq_complexGaussianLaw σ₂).const_mul 2).comp_snd _
  refine (h1.add h2).mono' (by fun_prop) (ae_of_all _ fun p ↦ ?_)
  rw [Real.norm_of_nonneg (mul_nonneg (sq_nonneg _) (sq_nonneg _))]
  have hbound := mul_le_mul_of_nonneg_right (norm_sq_add_le_two_mul_add p.1 p.2)
    (sq_nonneg ‖p.2‖)
  change ‖p.1 + p.2‖ ^ 2 * ‖p.2‖ ^ 2 ≤ 2 * (‖p.1‖ ^ 2 * ‖p.2‖ ^ 2) + 2 * (‖p.2‖ ^ 2) ^ 2
  linarith

/-- **Mean OOB Channel Power Gain in the Gaussian Model (Appendix B, line 310)**:
for independent $S \sim \mathcal{CN}(0, \sigma_1)$ and $h_d \sim \mathcal{CN}(0, \sigma_2)$ with
$0 \le \sigma_1$ and $0 \le \sigma_2$, $\mathbb{E}[\|S + h_d\|^2] = \sigma_1 + \sigma_2$. -/
theorem integral_norm_sq_add_complexGaussianLaw {σ₁ σ₂ : ℝ} (hσ₁ : 0 ≤ σ₁) (hσ₂ : 0 ≤ σ₂) :
    (∫ p : ℂ × ℂ, ‖p.1 + p.2‖ ^ 2
        ∂(complexGaussianLaw σ₁).prod (complexGaussianLaw σ₂)) =
      σ₁ + σ₂ := by
  let μ := (complexGaussianLaw σ₁).prod (complexGaussianLaw σ₂)
  have hint := integrable_norm_sq_add_complexGaussianLaw σ₁ σ₂
  have hmp := measurePreserving_neg_fst_complexGaussianLaw σ₁ σ₂
  have hsymm : (∫ p : ℂ × ℂ, ‖-p.1 + p.2‖ ^ 2 ∂μ) = ∫ p : ℂ × ℂ, ‖p.1 + p.2‖ ^ 2 ∂μ := by
    have h := integral_map (μ := μ) (φ := fun p : ℂ × ℂ ↦ (-p.1, p.2))
      (f := fun p : ℂ × ℂ ↦ ‖p.1 + p.2‖ ^ 2) hmp.aemeasurable (by fun_prop)
    rw [hmp.map_eq] at h
    exact h.symm
  have hint_neg : Integrable (fun p : ℂ × ℂ ↦ ‖-p.1 + p.2‖ ^ 2) μ :=
    hmp.integrable_comp_of_integrable (g := fun p : ℂ × ℂ ↦ ‖p.1 + p.2‖ ^ 2) hint
  have h1 : Integrable (fun p : ℂ × ℂ ↦ 2 * ‖p.1‖ ^ 2) μ :=
    ((integrable_norm_sq_complexGaussianLaw σ₁).const_mul 2).comp_fst _
  have h2 : Integrable (fun p : ℂ × ℂ ↦ 2 * ‖p.2‖ ^ 2) μ :=
    ((integrable_norm_sq_complexGaussianLaw σ₂).const_mul 2).comp_snd _
  have hsum : (∫ p : ℂ × ℂ, ‖p.1 + p.2‖ ^ 2 ∂μ) + (∫ p : ℂ × ℂ, ‖-p.1 + p.2‖ ^ 2 ∂μ) =
      2 * σ₁ + 2 * σ₂ := by
    rw [← integral_add hint hint_neg]
    simp_rw [norm_sq_add_add_norm_sq_neg_add]
    rw [integral_add h1 h2]
    have hfst : (∫ p : ℂ × ℂ, 2 * ‖p.1‖ ^ 2 ∂μ) = 2 * σ₁ := by
      rw [integral_fun_fst (μ := complexGaussianLaw σ₁) (ν := complexGaussianLaw σ₂)
        (fun z : ℂ ↦ 2 * ‖z‖ ^ 2), integral_const_mul,
        integral_norm_sq_complexGaussianLaw hσ₁, probReal_univ, one_smul]
    have hsnd : (∫ p : ℂ × ℂ, 2 * ‖p.2‖ ^ 2 ∂μ) = 2 * σ₂ := by
      rw [integral_fun_snd (μ := complexGaussianLaw σ₁) (ν := complexGaussianLaw σ₂)
        (fun z : ℂ ↦ 2 * ‖z‖ ^ 2), integral_const_mul,
        integral_norm_sq_complexGaussianLaw hσ₂, probReal_univ, one_smul]
    rw [hfst, hsnd]
  linarith

/-- **Cross-Moment $\mathbb{E}[\tilde{h}_{1,q}\tilde{h}_{2,q}]$ in the Gaussian Model
(Appendix B, line 317)**:
for independent $S \sim \mathcal{CN}(0, \sigma_1)$ and $h_d \sim \mathcal{CN}(0, \sigma_2)$ with
$0 \le \sigma_1$ and $0 \le \sigma_2$,
$\mathbb{E}[\|S + h_d\|^2 \|h_d\|^2] = \sigma_1 \sigma_2 + 2 \sigma_2^2$. -/
theorem integral_norm_sq_add_mul_norm_sq_complexGaussianLaw {σ₁ σ₂ : ℝ}
    (hσ₁ : 0 ≤ σ₁) (hσ₂ : 0 ≤ σ₂) :
    (∫ p : ℂ × ℂ, ‖p.1 + p.2‖ ^ 2 * ‖p.2‖ ^ 2
        ∂(complexGaussianLaw σ₁).prod (complexGaussianLaw σ₂)) =
      σ₁ * σ₂ + 2 * σ₂ ^ 2 := by
  let μ := (complexGaussianLaw σ₁).prod (complexGaussianLaw σ₂)
  have hint := integrable_norm_sq_add_mul_norm_sq_complexGaussianLaw σ₁ σ₂
  have hmp := measurePreserving_neg_fst_complexGaussianLaw σ₁ σ₂
  have hsymm : (∫ p : ℂ × ℂ, ‖-p.1 + p.2‖ ^ 2 * ‖p.2‖ ^ 2 ∂μ) =
      ∫ p : ℂ × ℂ, ‖p.1 + p.2‖ ^ 2 * ‖p.2‖ ^ 2 ∂μ := by
    have h := integral_map (μ := μ) (φ := fun p : ℂ × ℂ ↦ (-p.1, p.2))
      (f := fun p : ℂ × ℂ ↦ ‖p.1 + p.2‖ ^ 2 * ‖p.2‖ ^ 2) hmp.aemeasurable (by fun_prop)
    rw [hmp.map_eq] at h
    exact h.symm
  have hint_neg : Integrable (fun p : ℂ × ℂ ↦ ‖-p.1 + p.2‖ ^ 2 * ‖p.2‖ ^ 2) μ :=
    hmp.integrable_comp_of_integrable (g := fun p : ℂ × ℂ ↦ ‖p.1 + p.2‖ ^ 2 * ‖p.2‖ ^ 2) hint
  have h1 : Integrable (fun p : ℂ × ℂ ↦ 2 * (‖p.1‖ ^ 2 * ‖p.2‖ ^ 2)) μ :=
    integrable_two_mul_norm_sq_mul_complexGaussianLaw σ₁ σ₂
  have h2 : Integrable (fun p : ℂ × ℂ ↦ 2 * (‖p.2‖ ^ 2) ^ 2) μ :=
    ((integrable_sq_norm_sq_complexGaussianLaw σ₂).const_mul 2).comp_snd _
  have hpara (p : ℂ × ℂ) :
      ‖p.1 + p.2‖ ^ 2 * ‖p.2‖ ^ 2 + ‖-p.1 + p.2‖ ^ 2 * ‖p.2‖ ^ 2 =
        2 * (‖p.1‖ ^ 2 * ‖p.2‖ ^ 2) + 2 * (‖p.2‖ ^ 2) ^ 2 := by
    linear_combination (norm_sq_add_add_norm_sq_neg_add p.1 p.2) * ‖p.2‖ ^ 2
  have hsum :
      (∫ p : ℂ × ℂ, ‖p.1 + p.2‖ ^ 2 * ‖p.2‖ ^ 2 ∂μ) +
        (∫ p : ℂ × ℂ, ‖-p.1 + p.2‖ ^ 2 * ‖p.2‖ ^ 2 ∂μ) =
      2 * (σ₁ * σ₂) + 2 * (2 * σ₂ ^ 2) := by
    rw [← integral_add hint hint_neg]
    simp_rw [hpara]
    rw [integral_add h1 h2]
    have hprod : (∫ p : ℂ × ℂ, 2 * (‖p.1‖ ^ 2 * ‖p.2‖ ^ 2) ∂μ) = 2 * (σ₁ * σ₂) := by
      rw [integral_const_mul,
        integral_prod_mul (μ := complexGaussianLaw σ₁) (ν := complexGaussianLaw σ₂)
          (fun z : ℂ ↦ ‖z‖ ^ 2) (fun z : ℂ ↦ ‖z‖ ^ 2),
        integral_norm_sq_complexGaussianLaw hσ₁,
        integral_norm_sq_complexGaussianLaw hσ₂]
    have hsnd : (∫ p : ℂ × ℂ, 2 * (‖p.2‖ ^ 2) ^ 2 ∂μ) = 2 * (2 * σ₂ ^ 2) := by
      rw [integral_fun_snd (μ := complexGaussianLaw σ₁) (ν := complexGaussianLaw σ₂)
        (fun z : ℂ ↦ 2 * (‖z‖ ^ 2) ^ 2), integral_const_mul,
        integral_sq_norm_sq_complexGaussianLaw hσ₂, probReal_univ, one_smul]
    rw [hprod, hsnd]
  linarith

/-- **Covariance in the Gaussian Model (Appendix B, `\label{eq:corr_coeff}`)**:
for independent $S \sim \mathcal{CN}(0, \sigma_1)$ and $h_d \sim \mathcal{CN}(0, \sigma_2)$ with
$0 \le \sigma_1$ and $0 \le \sigma_2$,
$\mathbb{E}[(\|S + h_d\|^2 - (\sigma_1 + \sigma_2))(\|h_d\|^2 - \sigma_2)] = \sigma_2^2$. -/
theorem integral_cov_norm_sq_add_complexGaussianLaw {σ₁ σ₂ : ℝ} (hσ₁ : 0 ≤ σ₁) (hσ₂ : 0 ≤ σ₂) :
    (∫ p : ℂ × ℂ, (‖p.1 + p.2‖ ^ 2 - (σ₁ + σ₂)) * (‖p.2‖ ^ 2 - σ₂)
        ∂(complexGaussianLaw σ₁).prod (complexGaussianLaw σ₂)) =
      σ₂ ^ 2 := by
  let μ := (complexGaussianLaw σ₁).prod (complexGaussianLaw σ₂)
  have hint_prod : Integrable (fun p : ℂ × ℂ ↦ ‖p.1 + p.2‖ ^ 2 * ‖p.2‖ ^ 2) μ :=
    integrable_norm_sq_add_mul_norm_sq_complexGaussianLaw σ₁ σ₂
  have hint_add : Integrable (fun p : ℂ × ℂ ↦ σ₂ * ‖p.1 + p.2‖ ^ 2) μ :=
    (integrable_norm_sq_add_complexGaussianLaw σ₁ σ₂).const_mul σ₂
  have hint_snd : Integrable (fun p : ℂ × ℂ ↦ (σ₁ + σ₂) * ‖p.2‖ ^ 2) μ :=
    ((integrable_norm_sq_complexGaussianLaw σ₂).const_mul (σ₁ + σ₂)).comp_snd _
  have hint_const : Integrable (fun _ : ℂ × ℂ ↦ (σ₁ + σ₂) * σ₂) μ := integrable_const _
  have h12 : Integrable
      (fun p : ℂ × ℂ ↦ ‖p.1 + p.2‖ ^ 2 * ‖p.2‖ ^ 2 - σ₂ * ‖p.1 + p.2‖ ^ 2) μ :=
    hint_prod.sub hint_add
  have h34 : Integrable
      (fun p : ℂ × ℂ ↦ (σ₁ + σ₂) * ‖p.2‖ ^ 2 - (σ₁ + σ₂) * σ₂) μ :=
    hint_snd.sub hint_const
  have hexpand : (fun p : ℂ × ℂ ↦ (‖p.1 + p.2‖ ^ 2 - (σ₁ + σ₂)) * (‖p.2‖ ^ 2 - σ₂)) =
      fun p : ℂ × ℂ ↦
        (‖p.1 + p.2‖ ^ 2 * ‖p.2‖ ^ 2 - σ₂ * ‖p.1 + p.2‖ ^ 2) -
          ((σ₁ + σ₂) * ‖p.2‖ ^ 2 - (σ₁ + σ₂) * σ₂) := by
    funext p; ring
  have hsnd_eq : (∫ p : ℂ × ℂ, (σ₁ + σ₂) * ‖p.2‖ ^ 2 ∂μ) = (σ₁ + σ₂) * σ₂ := by
    rw [integral_fun_snd (μ := complexGaussianLaw σ₁) (ν := complexGaussianLaw σ₂)
      (fun z : ℂ ↦ (σ₁ + σ₂) * ‖z‖ ^ 2), integral_const_mul,
      integral_norm_sq_complexGaussianLaw hσ₂, probReal_univ, one_smul]
  change (∫ p : ℂ × ℂ, (‖p.1 + p.2‖ ^ 2 - (σ₁ + σ₂)) * (‖p.2‖ ^ 2 - σ₂) ∂μ) = σ₂ ^ 2
  rw [hexpand, integral_sub h12 h34,
    integral_sub hint_prod hint_add, integral_sub hint_snd hint_const,
    integral_norm_sq_add_mul_norm_sq_complexGaussianLaw hσ₁ hσ₂,
    integral_const_mul, integral_norm_sq_add_complexGaussianLaw hσ₁ hσ₂,
    hsnd_eq, integral_const]
  simp only [probReal_univ, one_smul]
  ring

/-- Correlation coefficient $\rho_{12}$ between the OOB channel power gains $\tilde{h}_{1,q}$
(with IRS) and $\tilde{h}_{2,q}$ (without IRS) defined by Appendix B Equations (20)–(21)
(`\label{eq:corr_coeff}`). -/
noncomputable def oobGainCorrelation (N : ℕ) (β_d β_r : ℝ) : ℝ :=
  (((N : ℝ) * β_r * β_d + 2 * β_d ^ 2) - ((N : ℝ) * β_r + β_d) * β_d) /
    (((N : ℝ) * β_r + β_d) * β_d)

theorem oobGainCorrelation_def (N : ℕ) (β_d β_r : ℝ) :
    oobGainCorrelation N β_d β_r =
      (((N : ℝ) * β_r * β_d + 2 * β_d ^ 2) - ((N : ℝ) * β_r + β_d) * β_d) /
        (((N : ℝ) * β_r + β_d) * β_d) := by rfl

/-- **Closed-Form Power Gain Correlation $\rho_{12}$ (Appendix B, Equation (22),
`\label{eq:rho_value}`)**: for $0 < \beta_{d,q}$,
$\rho_{12} = 1 / (1 + N(\beta_{r,q} / \beta_{d,q}))$. -/
theorem oobGainCorrelation_eq (N : ℕ) {β_d β_r : ℝ} (hβ_d : 0 < β_d) :
    oobGainCorrelation N β_d β_r = 1 / (1 + (N : ℝ) * (β_r / β_d)) := by
  have hne : β_d ≠ 0 := hβ_d.ne'
  rw [oobGainCorrelation_def]
  have hnum : ((N : ℝ) * β_r * β_d + 2 * β_d ^ 2) - ((N : ℝ) * β_r + β_d) * β_d = β_d ^ 2 := by
    ring
  have hden : ((N : ℝ) * β_r + β_d) * β_d = (1 + (N : ℝ) * (β_r / β_d)) * β_d ^ 2 := by
    field_simp
    ring
  rw [hnum, hden, mul_comm (1 + (N : ℝ) * (β_r / β_d)) (β_d ^ 2),
    ← div_div, div_self (pow_ne_zero 2 hne)]

/-- For $0 < \beta_{d,q}$ and $0 < \beta_{r,q}$, the power correlation coefficient $\rho_{12}$
decays to $0$ as the number of IRS elements $N \to \infty$ (Appendix B, lines 324 and 338). -/
theorem tendsto_oobGainCorrelation_zero {β_d β_r : ℝ} (hβ_d : 0 < β_d) (hβ_r : 0 < β_r) :
    Tendsto (fun N : ℕ ↦ oobGainCorrelation N β_d β_r) atTop (𝓝 0) := by
  simp_rw [oobGainCorrelation_eq _ hβ_d]
  have hratio : 0 < β_r / β_d := div_pos hβ_r hβ_d
  have hlin : Tendsto (fun N : ℕ ↦ 1 + (N : ℝ) * (β_r / β_d)) atTop atTop :=
    tendsto_atTop_add_const_left atTop 1
      (Tendsto.atTop_mul_const hratio tendsto_natCast_atTop_atTop)
  simpa only [one_div, Function.comp_def] using tendsto_inv_atTop_zero.comp hlin

end MixedMomentsAndCorrelation

/-! ### 3. Exact Correlated-Gaussian Quadratic Form Law and Simon's CDF (Appendix B) -/

section CorrelatedGaussianAndSimon

/-- Positive exponential scale $\lambda_+(W, \beta_d) = \frac{1}{2}(W + \sqrt{W(W + 4\beta_d)})$
of the exact asymmetric Laplace law of $\|S + h_d\|^2 - \|h_d\|^2$ for independent
$S \sim \mathcal{CN}(0, W)$ and $h_d \sim \mathcal{CN}(0, \beta_d)$. -/
noncomputable def correlatedGainOffsetPosScale (W β_d : ℝ) : ℝ :=
  (W + Real.sqrt (W * (W + 4 * β_d))) / 2

theorem correlatedGainOffsetPosScale_def (W β_d : ℝ) :
    correlatedGainOffsetPosScale W β_d = (W + Real.sqrt (W * (W + 4 * β_d))) / 2 := by rfl

/-- Negative exponential scale $\lambda_-(W, \beta_d) = \frac{1}{2}(\sqrt{W(W + 4\beta_d)} - W)$
of the exact asymmetric Laplace law of $\|S + h_d\|^2 - \|h_d\|^2$ for independent
$S \sim \mathcal{CN}(0, W)$ and $h_d \sim \mathcal{CN}(0, \beta_d)$. -/
noncomputable def correlatedGainOffsetNegScale (W β_d : ℝ) : ℝ :=
  (Real.sqrt (W * (W + 4 * β_d)) - W) / 2

theorem correlatedGainOffsetNegScale_def (W β_d : ℝ) :
    correlatedGainOffsetNegScale W β_d = (Real.sqrt (W * (W + 4 * β_d)) - W) / 2 := by rfl

theorem correlatedGainOffsetPosScale_pos {W β_d : ℝ} (hW : 0 < W) (hβ_d : 0 < β_d) :
    0 < correlatedGainOffsetPosScale W β_d := by
  rw [correlatedGainOffsetPosScale_def]
  have hdisc : 0 < W * (W + 4 * β_d) := mul_pos hW (by linarith)
  linarith [Real.sqrt_pos.mpr hdisc]

theorem correlatedGainOffsetNegScale_pos {W β_d : ℝ} (hW : 0 < W) (hβ_d : 0 < β_d) :
    0 < correlatedGainOffsetNegScale W β_d := by
  rw [correlatedGainOffsetNegScale_def]
  have hlt : W < Real.sqrt (W * (W + 4 * β_d)) := by
    nth_rw 1 [← Real.sqrt_sq hW.le]
    exact Real.sqrt_lt_sqrt (sq_nonneg W) (by nlinarith)
  linarith

theorem correlatedGainOffsetPosScale_sub_negScale (W β_d : ℝ) :
    correlatedGainOffsetPosScale W β_d - correlatedGainOffsetNegScale W β_d = W := by
  rw [correlatedGainOffsetPosScale_def, correlatedGainOffsetNegScale_def]
  ring

theorem correlatedGainOffsetPosScale_add_negScale (W β_d : ℝ) :
    correlatedGainOffsetPosScale W β_d + correlatedGainOffsetNegScale W β_d =
      Real.sqrt (W * (W + 4 * β_d)) := by
  rw [correlatedGainOffsetPosScale_def, correlatedGainOffsetNegScale_def]
  ring

theorem correlatedGainOffsetPosScale_mul_negScale {W β_d : ℝ} (hW : 0 ≤ W) (hβ_d : 0 ≤ β_d) :
    correlatedGainOffsetPosScale W β_d * correlatedGainOffsetNegScale W β_d = W * β_d := by
  rw [correlatedGainOffsetPosScale_def, correlatedGainOffsetNegScale_def]
  have hsq : Real.sqrt (W * (W + 4 * β_d)) ^ 2 = W * (W + 4 * β_d) :=
    Real.sq_sqrt (mul_nonneg hW (by linarith))
  nlinarith

/-- Exact probability law of $\|S + h_d\|^2 - \|h_d\|^2$ for independent
$S \sim \mathcal{CN}(0, W)$ and $h_d \sim \mathcal{CN}(0, \beta_d)$ ($W > 0$, $\beta_d > 0$):
the asymmetric Laplace distribution with left rate $\lambda_-(W, \beta_d)^{-1}$ and right rate
$\lambda_+(W, \beta_d)^{-1}$. -/
noncomputable def correlatedGainOffsetLaw (W β_d : ℝ) : Measure ℝ :=
  asymmetricLaplaceMeasure 0
    (correlatedGainOffsetNegScale W β_d)⁻¹ (correlatedGainOffsetPosScale W β_d)⁻¹

theorem correlatedGainOffsetLaw_def (W β_d : ℝ) :
    correlatedGainOffsetLaw W β_d =
      asymmetricLaplaceMeasure 0
        (correlatedGainOffsetNegScale W β_d)⁻¹ (correlatedGainOffsetPosScale W β_d)⁻¹ := by rfl

instance nullSingletonClass_correlatedGainOffsetLaw (W β_d : ℝ) :
    NullSingletonClass (correlatedGainOffsetLaw W β_d) := by
  rw [correlatedGainOffsetLaw_def]
  infer_instance

theorem isProbabilityMeasure_correlatedGainOffsetLaw {W β_d : ℝ}
    (hW : 0 < W) (hβ_d : 0 < β_d) :
    IsProbabilityMeasure (correlatedGainOffsetLaw W β_d) := by
  rw [correlatedGainOffsetLaw_def]
  exact isProbabilityMeasure_asymmetricLaplaceMeasure
    (inv_pos.mpr (correlatedGainOffsetNegScale_pos hW hβ_d))
    (inv_pos.mpr (correlatedGainOffsetPosScale_pos hW hβ_d)) 0

/-- **Exact Law of the Correlated Complex-Gaussian Power Gain Difference**:
for independent $S \sim \mathcal{CN}(0, W)$ and $h_d \sim \mathcal{CN}(0, \beta_d)$ with $0 < W$
and $0 < \beta_d$, the power gain offset $\|S + h_d\|^2 - \|h_d\|^2$ has the exact asymmetric
Laplace law `correlatedGainOffsetLaw W β_d`, proved by explicit $2 \times 2$ orthogonal
diagonalization of the Hermitian quadratic form. -/
theorem hasLaw_norm_sq_add_sub_norm_sq_correlatedGainOffsetLaw {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {S h_d : Ω → ℂ} {W β_d : ℝ} (hW : 0 < W) (hβ_d : 0 < β_d)
    (hS : HasLaw S (complexGaussianLaw W) P)
    (hhd : HasLaw h_d (complexGaussianLaw β_d) P)
    (hind : IndepFun S h_d P) :
    HasLaw (fun ω ↦ ‖S ω + h_d ω‖ ^ 2 - ‖h_d ω‖ ^ 2) (correlatedGainOffsetLaw W β_d) P := by
  let _ : IsProbabilityMeasure P := hhd.isProbabilityMeasure
  have hjoint : HasLaw (fun ω ↦ (S ω, h_d ω))
      ((complexGaussianLaw W).prod (complexGaussianLaw β_d)) P :=
    hind.hasLaw_prod hS hhd
  suffices hmap : ((complexGaussianLaw W).prod (complexGaussianLaw β_d)).map
      (fun p : ℂ × ℂ ↦ ‖p.1 + p.2‖ ^ 2 - ‖p.2‖ ^ 2) = correlatedGainOffsetLaw W β_d by
    have hmeas : Measurable fun p : ℂ × ℂ ↦ ‖p.1 + p.2‖ ^ 2 - ‖p.2‖ ^ 2 := by fun_prop
    exact (HasLaw.mk hmeas.aemeasurable hmap).fun_comp hjoint
  set lp := correlatedGainOffsetPosScale W β_d
  set lm := correlatedGainOffsetNegScale W β_d
  have hlp : 0 < lp := correlatedGainOffsetPosScale_pos hW hβ_d
  have hlm : 0 < lm := correlatedGainOffsetNegScale_pos hW hβ_d
  set Δ := lp + lm
  have hΔ_pos : 0 < Δ := add_pos hlp hlm
  have hΔ_eq : Δ = Real.sqrt (W * (W + 4 * β_d)) :=
    correlatedGainOffsetPosScale_add_negScale W β_d
  have hdiff : lp - lm = W := correlatedGainOffsetPosScale_sub_negScale W β_d
  have hprod : lp * lm = W * β_d := correlatedGainOffsetPosScale_mul_negScale hW.le hβ_d.le
  set c := Real.sqrt (lp / Δ)
  set s := Real.sqrt (lm / Δ)
  have hc2 : c ^ 2 = lp / Δ := Real.sq_sqrt (div_pos hlp hΔ_pos).le
  have hs2 : s ^ 2 = lm / Δ := Real.sq_sqrt (div_pos hlm hΔ_pos).le
  have hcs_sq : c ^ 2 + s ^ 2 = 1 := by
    rw [hc2, hs2, ← add_div, div_self hΔ_pos.ne']
  have hcs : c * s = Real.sqrt (W * β_d) / Δ := by
    rw [← Real.sqrt_mul (div_pos hlp hΔ_pos).le, div_mul_div_comm, hprod,
      Real.sqrt_div (mul_pos hW hβ_d).le, Real.sqrt_mul_self hΔ_pos.le]
  let μ2 : Measure (Fin 2 → ℂ) := properComplexGaussianMeasure (0 : Fin 2 → ℂ) 1
  have hμ2_pi : μ2 = Measure.pi (fun _ : Fin 2 ↦ stdComplexGaussianMeasure) :=
    properComplexGaussianMeasure_zero_one_eq_pi (Fin 2)
  -- Scale (z 0, z 1) ↦ (√W * z 0, √β_d * z 1) pushes μ2 to the product of CN(0, W) and CN(0, β_d)
  let scalePair : (Fin 2 → ℂ) → ℂ × ℂ := fun z ↦
    ((Real.sqrt W : ℂ) * z 0, (Real.sqrt β_d : ℂ) * z 1)
  have hscale_meas : Measurable scalePair := by fun_prop
  have hscale_map : μ2.map scalePair = (complexGaussianLaw W).prod (complexGaussianLaw β_d) := by
    rw [complexGaussianLaw_eq_map_sqrt_mul hW.le, complexGaussianLaw_eq_map_sqrt_mul hβ_d.le]
    have hind01 : IndepFun (fun z : Fin 2 → ℂ ↦ z 0) (fun z : Fin 2 → ℂ ↦ z 1) μ2 := by
      rw [hμ2_pi]
      exact (iIndepFun_pi fun _ ↦ aemeasurable_id).indepFun (by decide : (0 : Fin 2) ≠ 1)
    have h0 : HasLaw (fun z : Fin 2 → ℂ ↦ (Real.sqrt W : ℂ) * z 0)
        (stdComplexGaussianMeasure.map fun w ↦ (Real.sqrt W : ℂ) * w) μ2 := by
      have heval : HasLaw (fun z : Fin 2 → ℂ ↦ z 0) stdComplexGaussianMeasure μ2 := by
        rw [hμ2_pi]
        exact (measurePreserving_eval (fun _ : Fin 2 ↦ stdComplexGaussianMeasure) 0).hasLaw
      exact (HasLaw.mk (by fun_prop : Measurable fun w : ℂ ↦ (Real.sqrt W : ℂ) * w).aemeasurable
        rfl).fun_comp heval
    have h1 : HasLaw (fun z : Fin 2 → ℂ ↦ (Real.sqrt β_d : ℂ) * z 1)
        (stdComplexGaussianMeasure.map fun w ↦ (Real.sqrt β_d : ℂ) * w) μ2 := by
      have heval : HasLaw (fun z : Fin 2 → ℂ ↦ z 1) stdComplexGaussianMeasure μ2 := by
        rw [hμ2_pi]
        exact (measurePreserving_eval (fun _ : Fin 2 ↦ stdComplexGaussianMeasure) 1).hasLaw
      exact (HasLaw.mk (by fun_prop : Measurable fun w : ℂ ↦ (Real.sqrt β_d : ℂ) * w).aemeasurable
        rfl).fun_comp heval
    have hind_sc : IndepFun (fun z : Fin 2 → ℂ ↦ (Real.sqrt W : ℂ) * z 0)
        (fun z : Fin 2 → ℂ ↦ (Real.sqrt β_d : ℂ) * z 1) μ2 :=
      hind01.comp (by fun_prop) (by fun_prop)
    exact (hind_sc.hasLaw_prod h0 h1).map_eq
  -- Define 2×2 real orthogonal matrix R = ![![c, s], ![-s, c]]
  let R : Matrix (Fin 2) (Fin 2) ℂ := Matrix.of ![![(c : ℂ), (s : ℂ)], ![-(s : ℂ), (c : ℂ)]]
  have hR_unitary : R * (1 : Matrix (Fin 2) (Fin 2) ℂ) * Rᴴ = 1 := by
    have hcs_c : (c : ℂ) * c + (s : ℂ) * s = 1 := by
      have : c * c + s * s = 1 := by linarith [hcs_sq]
      exact_mod_cast this
    have hsc_c : (s : ℂ) * s + (c : ℂ) * c = 1 := by rw [add_comm]; exact hcs_c
    have h12 : -((c : ℂ) * s) + (s : ℂ) * c = 0 := by ring
    have h21 : -((s : ℂ) * c) + (c : ℂ) * s = 0 := by ring
    rw [Matrix.mul_one]
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [R, Matrix.mul_apply, Fin.sum_univ_two, Complex.conj_ofReal, hcs_c, hsc_c, h12, h21]
  have hR_map : μ2.map (fun z : Fin 2 → ℂ ↦ R *ᵥ z) = μ2 := by
    have haff := map_affine_properComplexGaussianMeasure (0 : Fin 2 → ℂ)
      (Matrix.PosSemidef.one (n := Fin 2) (R := ℂ)) R 0
    simpa only [μ2, Matrix.mulVec_zero, add_zero, hR_unitary] using haff
  -- Pointwise quadratic form diagonalization identity
  have hquad (z : Fin 2 → ℂ) :
      ‖(Real.sqrt W : ℂ) * z 0 + (Real.sqrt β_d : ℂ) * z 1‖ ^ 2 -
          ‖(Real.sqrt β_d : ℂ) * z 1‖ ^ 2 =
        lp * ‖(R *ᵥ z) 0‖ ^ 2 - lm * ‖(R *ᵥ z) 1‖ ^ 2 := by
    have hR0 : (R *ᵥ z) 0 = (c : ℂ) * z 0 + (s : ℂ) * z 1 := by
      simp [R, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
    have hR1 : (R *ᵥ z) 1 = -(s : ℂ) * z 0 + (c : ℂ) * z 1 := by
      simp [R, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
    rw [hR0, hR1]
    simp only [Complex.sq_norm, Complex.normSq_apply, Complex.add_re, Complex.add_im,
      Complex.mul_re, Complex.mul_im, Complex.neg_re, Complex.neg_im,
      Complex.ofReal_re, Complex.ofReal_im]
    have hWsq : Real.sqrt W * Real.sqrt W = W := Real.mul_self_sqrt hW.le
    have hWβ : Real.sqrt W * Real.sqrt β_d = Real.sqrt (W * β_d) :=
      (Real.sqrt_mul hW.le β_d).symm
    have hcoef0 : lp * c ^ 2 - lm * s ^ 2 = W := by
      rw [hc2, hs2]
      have hne : Δ ≠ 0 := hΔ_pos.ne'
      field_simp
      nlinarith [hdiff]
    have hcoef1 : lp * s ^ 2 - lm * c ^ 2 = 0 := by
      rw [hc2, hs2]
      have hne : Δ ≠ 0 := hΔ_pos.ne'
      field_simp
      ring
    have hcoef01 : (lp + lm) * (c * s) = Real.sqrt (W * β_d) := by
      rw [hcs]
      change Δ * (Real.sqrt (W * β_d) / Δ) = Real.sqrt (W * β_d)
      exact mul_div_cancel₀ _ hΔ_pos.ne'
    have hlhs :
        (Real.sqrt W * (z 0).re - 0 * (z 0).im + (Real.sqrt β_d * (z 1).re - 0 * (z 1).im)) *
          (Real.sqrt W * (z 0).re - 0 * (z 0).im + (Real.sqrt β_d * (z 1).re - 0 * (z 1).im)) +
        (Real.sqrt W * (z 0).im + 0 * (z 0).re + (Real.sqrt β_d * (z 1).im + 0 * (z 1).re)) *
          (Real.sqrt W * (z 0).im + 0 * (z 0).re + (Real.sqrt β_d * (z 1).im + 0 * (z 1).re)) -
        ((Real.sqrt β_d * (z 1).re - 0 * (z 1).im) * (Real.sqrt β_d * (z 1).re - 0 * (z 1).im) +
          (Real.sqrt β_d * (z 1).im + 0 * (z 1).re) * (Real.sqrt β_d * (z 1).im + 0 * (z 1).re)) =
        (Real.sqrt W * Real.sqrt W) * ((z 0).re ^ 2 + (z 0).im ^ 2) +
          2 * (Real.sqrt W * Real.sqrt β_d) * ((z 0).re * (z 1).re + (z 0).im * (z 1).im) := by
      ring
    have hrhs :
        lp * ((c * (z 0).re - 0 * (z 0).im + (s * (z 1).re - 0 * (z 1).im)) *
            (c * (z 0).re - 0 * (z 0).im + (s * (z 1).re - 0 * (z 1).im)) +
          (c * (z 0).im + 0 * (z 0).re + (s * (z 1).im + 0 * (z 1).re)) *
            (c * (z 0).im + 0 * (z 0).re + (s * (z 1).im + 0 * (z 1).re))) -
        lm * ((-s * (z 0).re - -0 * (z 0).im + (c * (z 1).re - 0 * (z 1).im)) *
            (-s * (z 0).re - -0 * (z 0).im + (c * (z 1).re - 0 * (z 1).im)) +
          (-s * (z 0).im + -0 * (z 0).re + (c * (z 1).im + 0 * (z 1).re)) *
            (-s * (z 0).im + -0 * (z 0).re + (c * (z 1).im + 0 * (z 1).re))) =
        (lp * c ^ 2 - lm * s ^ 2) * ((z 0).re ^ 2 + (z 0).im ^ 2) +
          (lp * s ^ 2 - lm * c ^ 2) * ((z 1).re ^ 2 + (z 1).im ^ 2) +
          2 * ((lp + lm) * (c * s)) * ((z 0).re * (z 1).re + (z 0).im * (z 1).im) := by
      ring
    rw [hlhs, hrhs, hWsq, hWβ, hcoef0, hcoef1, hcoef01]
    ring
  -- Compute pushforward under μ2 via R and asymmetricLaplaceMeasure
  rw [← hscale_map, Measure.map_map (by fun_prop) hscale_meas]
  have hfun : ((fun p : ℂ × ℂ ↦ ‖p.1 + p.2‖ ^ 2 - ‖p.2‖ ^ 2) ∘ scalePair) =
      (fun u : Fin 2 → ℂ ↦ lp * ‖u 0‖ ^ 2 - lm * ‖u 1‖ ^ 2) ∘ (fun z ↦ R *ᵥ z) := by
    funext z
    exact hquad z
  rw [hfun, ← Measure.map_map (by fun_prop) (by fun_prop), hR_map]
  have hind01 : IndepFun (fun u : Fin 2 → ℂ ↦ u 0) (fun u : Fin 2 → ℂ ↦ u 1) μ2 := by
    rw [hμ2_pi]
    exact (iIndepFun_pi fun _ ↦ aemeasurable_id).indepFun (by decide : (0 : Fin 2) ≠ 1)
  have hlaw0 : HasLaw (fun u : Fin 2 → ℂ ↦ lp * ‖u 0‖ ^ 2) (expMeasure lp⁻¹) μ2 := by
    have heval : HasLaw (fun u : Fin 2 → ℂ ↦ u 0) stdComplexGaussianMeasure μ2 := by
      rw [hμ2_pi]
      exact (measurePreserving_eval (fun _ : Fin 2 ↦ stdComplexGaussianMeasure) 0).hasLaw
    exact hasLaw_mul_norm_sq_of_stdComplexGaussian heval hlp
  have hlaw1 : HasLaw (fun u : Fin 2 → ℂ ↦ lm * ‖u 1‖ ^ 2) (expMeasure lm⁻¹) μ2 := by
    have heval : HasLaw (fun u : Fin 2 → ℂ ↦ u 1) stdComplexGaussianMeasure μ2 := by
      rw [hμ2_pi]
      exact (measurePreserving_eval (fun _ : Fin 2 ↦ stdComplexGaussianMeasure) 1).hasLaw
    exact hasLaw_mul_norm_sq_of_stdComplexGaussian heval hlm
  have hind_sq : IndepFun (fun u : Fin 2 → ℂ ↦ lp * ‖u 0‖ ^ 2)
      (fun u : Fin 2 → ℂ ↦ lm * ‖u 1‖ ^ 2) μ2 :=
    hind01.comp (φ := fun z : ℂ ↦ lp * ‖z‖ ^ 2) (ψ := fun z : ℂ ↦ lm * ‖z‖ ^ 2)
      (by fun_prop) (by fun_prop)
  have hal := hind_sq.hasLaw_asymmetricLaplaceMeasure hlaw0 hlaw1 0
  simpa only [zero_add, correlatedGainOffsetLaw_def] using hal.map_eq

/-- Auxiliary parameter $\gamma$ in Simon's CDF for the difference of two correlated exponential
random variables with means $\mu_1, \mu_2$ and correlation parameter $\rho$
(Appendix B, Equation (24), `\label{eq:cdf_simon_parameters}`). -/
noncomputable def simonGamma (μ₁ μ₂ ρ : ℝ) : ℝ :=
  2 * Real.sqrt ((μ₂ - μ₁) ^ 2 + 4 * μ₁ * μ₂ * (1 - ρ ^ 2)) /
    (μ₁ * μ₂ * (1 - ρ ^ 2))

theorem simonGamma_def (μ₁ μ₂ ρ : ℝ) :
    simonGamma μ₁ μ₂ ρ =
      2 * Real.sqrt ((μ₂ - μ₁) ^ 2 + 4 * μ₁ * μ₂ * (1 - ρ ^ 2)) /
        (μ₁ * μ₂ * (1 - ρ ^ 2)) := by rfl

/-- Auxiliary parameter $\alpha^+$ in Simon's CDF (Appendix B, Equation (24),
`\label{eq:cdf_simon_parameters}`). -/
noncomputable def simonAlphaPlus (μ₁ μ₂ ρ : ℝ) : ℝ :=
  simonGamma μ₁ μ₂ ρ + 2 * (μ₂ - μ₁) / (μ₁ * μ₂ * (1 - ρ ^ 2))

theorem simonAlphaPlus_def (μ₁ μ₂ ρ : ℝ) :
    simonAlphaPlus μ₁ μ₂ ρ =
      simonGamma μ₁ μ₂ ρ + 2 * (μ₂ - μ₁) / (μ₁ * μ₂ * (1 - ρ ^ 2)) := by rfl

/-- Auxiliary parameter $\alpha^-$ in Simon's CDF (Appendix B, Equation (24),
`\label{eq:cdf_simon_parameters}`). -/
noncomputable def simonAlphaMinus (μ₁ μ₂ ρ : ℝ) : ℝ :=
  simonGamma μ₁ μ₂ ρ - 2 * (μ₂ - μ₁) / (μ₁ * μ₂ * (1 - ρ ^ 2))

theorem simonAlphaMinus_def (μ₁ μ₂ ρ : ℝ) :
    simonAlphaMinus μ₁ μ₂ ρ =
      simonGamma μ₁ μ₂ ρ - 2 * (μ₂ - μ₁) / (μ₁ * μ₂ * (1 - ρ ^ 2)) := by rfl

/-- Simon's CDF for the difference of two correlated exponential random variables with means
$\mu_1, \mu_2$ and Gaussian amplitude correlation $\rho$ (Appendix B, Equation (23),
`\label{eq:cdf_simon}`). -/
noncomputable def simonCDF (μ₁ μ₂ ρ z : ℝ) : ℝ :=
  if z < 0 then
    (8 / (μ₁ * μ₂ * (1 - ρ ^ 2) * simonGamma μ₁ μ₂ ρ * simonAlphaMinus μ₁ μ₂ ρ)) *
      Real.exp (simonAlphaMinus μ₁ μ₂ ρ * z / 4)
  else
    1 - (8 / (μ₁ * μ₂ * (1 - ρ ^ 2) * simonGamma μ₁ μ₂ ρ * simonAlphaPlus μ₁ μ₂ ρ)) *
      Real.exp (-(simonAlphaPlus μ₁ μ₂ ρ * z / 4))

theorem simonCDF_def (μ₁ μ₂ ρ z : ℝ) :
    simonCDF μ₁ μ₂ ρ z =
      if z < 0 then
        (8 / (μ₁ * μ₂ * (1 - ρ ^ 2) * simonGamma μ₁ μ₂ ρ * simonAlphaMinus μ₁ μ₂ ρ)) *
          Real.exp (simonAlphaMinus μ₁ μ₂ ρ * z / 4)
      else
        1 - (8 / (μ₁ * μ₂ * (1 - ρ ^ 2) * simonGamma μ₁ μ₂ ρ * simonAlphaPlus μ₁ μ₂ ρ)) *
          Real.exp (-(simonAlphaPlus μ₁ μ₂ ρ * z / 4)) := by rfl

/-- Asymptotic CCDF $\bar{F}_{Z_N^{(Y)}}(z)$ in terms of the means $\mu_1, \mu_2$ obtained by
taking $\rho \to 0$ in Simon's CDF (Appendix B, Equation (25), `\label{eq:CCDF_Simon1}`). -/
noncomputable def asymptoticMeanCCDF (μ₁ μ₂ z : ℝ) : ℝ :=
  if z < 0 then
    1 - (μ₂ / (μ₁ + μ₂)) * Real.exp (z / μ₂)
  else
    (μ₁ / (μ₁ + μ₂)) * Real.exp (-(z / μ₁))

theorem asymptoticMeanCCDF_def (μ₁ μ₂ z : ℝ) :
    asymptoticMeanCCDF μ₁ μ₂ z =
      if z < 0 then
        1 - (μ₂ / (μ₁ + μ₂)) * Real.exp (z / μ₂)
      else
        (μ₁ / (μ₁ + μ₂)) * Real.exp (-(z / μ₁)) := by rfl

/-- **Exact Simon CDF Theorem (`\label{eq:cdf_simon}`, `\label{eq:cdf_simon_parameters}`)**:
for independent $S \sim \mathcal{CN}(0, N\beta_r)$ and $h_d \sim \mathcal{CN}(0, \beta_d)$ with
$N > 0$, $\beta_d > 0$, $\beta_r > 0$, the exact CDF of $\|S + h_d\|^2 - \|h_d\|^2$
(`correlatedGainOffsetLaw (N * β_r) β_d`) equals Simon's CDF evaluated at the complex-Gaussian
amplitude correlation $\rho_c = \sqrt{\rho_{12}} = \sqrt{1 / (1 + N\beta_r/\beta_d)}$. -/
theorem cdf_correlatedGainOffsetLaw_eq_simonCDF_sqrt {N : ℕ} (hN : 0 < N) {β_d β_r : ℝ}
    (hβ_d : 0 < β_d) (hβ_r : 0 < β_r) (z : ℝ) :
    cdf (correlatedGainOffsetLaw ((N : ℝ) * β_r) β_d) z =
      simonCDF ((N : ℝ) * β_r + β_d) β_d (Real.sqrt (oobGainCorrelation N β_d β_r)) z := by
  set W := (N : ℝ) * β_r
  have hW : 0 < W := mul_pos (Nat.cast_pos.mpr hN) hβ_r
  set μ₁ := W + β_d
  have hμ₁ : 0 < μ₁ := add_pos hW hβ_d
  set lp := correlatedGainOffsetPosScale W β_d
  set lm := correlatedGainOffsetNegScale W β_d
  have hlp : 0 < lp := correlatedGainOffsetPosScale_pos hW hβ_d
  have hlm : 0 < lm := correlatedGainOffsetNegScale_pos hW hβ_d
  have hΔ : lp + lm = Real.sqrt (W * (W + 4 * β_d)) :=
    correlatedGainOffsetPosScale_add_negScale W β_d
  have hΔ_pos : 0 < lp + lm := add_pos hlp hlm
  have hprod : lp * lm = W * β_d := correlatedGainOffsetPosScale_mul_negScale hW.le hβ_d.le
  have hρ_val : oobGainCorrelation N β_d β_r = β_d / μ₁ := by
    rw [oobGainCorrelation_eq N hβ_d]
    have hne1 : β_d ≠ 0 := hβ_d.ne'
    have hne2 : μ₁ ≠ 0 := hμ₁.ne'
    simp only [μ₁, W]
    field_simp
    ring
  have hρ_sq : (Real.sqrt (oobGainCorrelation N β_d β_r)) ^ 2 = β_d / μ₁ := by
    rw [hρ_val, Real.sq_sqrt (div_pos hβ_d hμ₁).le]
  have h1mρ : μ₁ * β_d * (1 - (Real.sqrt (oobGainCorrelation N β_d β_r)) ^ 2) = W * β_d := by
    rw [hρ_sq]
    have hne : μ₁ ≠ 0 := hμ₁.ne'
    simp only [μ₁]
    field_simp
    ring
  have hdisc : (β_d - μ₁) ^ 2 + 4 * μ₁ * β_d *
      (1 - (Real.sqrt (oobGainCorrelation N β_d β_r)) ^ 2) = W * (W + 4 * β_d) := by
    have h1 : 4 * μ₁ * β_d * (1 - (Real.sqrt (oobGainCorrelation N β_d β_r)) ^ 2) =
        4 * (W * β_d) := by
      linarith [h1mρ]
    rw [h1]
    simp only [μ₁]
    ring
  have hgamma : simonGamma μ₁ β_d (Real.sqrt (oobGainCorrelation N β_d β_r)) =
      2 * (lp + lm) / (W * β_d) := by
    rw [simonGamma_def, h1mρ, hdisc, hΔ]
  have hplus : simonAlphaPlus μ₁ β_d (Real.sqrt (oobGainCorrelation N β_d β_r)) = 4 * lp⁻¹ := by
    rw [simonAlphaPlus_def, hgamma, h1mρ]
    have hsub : β_d - μ₁ = -W := by simp only [μ₁]; ring
    rw [hsub]
    have hdiff : lp - lm = W := correlatedGainOffsetPosScale_sub_negScale W β_d
    have hneW : W * β_d ≠ 0 := (mul_pos hW hβ_d).ne'
    have hnelp : lp ≠ 0 := hlp.ne'
    field_simp
    nlinarith [hprod, hdiff]
  have hminus : simonAlphaMinus μ₁ β_d (Real.sqrt (oobGainCorrelation N β_d β_r)) = 4 * lm⁻¹ := by
    rw [simonAlphaMinus_def, hgamma, h1mρ]
    have hsub : β_d - μ₁ = -W := by simp only [μ₁]; ring
    rw [hsub]
    have hdiff : lp - lm = W := correlatedGainOffsetPosScale_sub_negScale W β_d
    have hneW : W * β_d ≠ 0 := (mul_pos hW hβ_d).ne'
    have hnelm : lm ≠ 0 := hlm.ne'
    field_simp
    nlinarith [hprod, hdiff]
  rw [correlatedGainOffsetLaw_def,
    cdf_asymmetricLaplaceMeasure_eq (inv_pos.mpr hlm) (inv_pos.mpr hlp) 0 z,
    simonCDF_def, h1mρ, hgamma, hplus, hminus]
  have hneW : W * β_d ≠ 0 := (mul_pos hW hβ_d).ne'
  have hnelp : lp ≠ 0 := hlp.ne'
  have hnelm : lm ≠ 0 := hlm.ne'
  have hneΔ : lp + lm ≠ 0 := hΔ_pos.ne'
  have hcoef_neg :
      8 / (W * β_d * (2 * (lp + lm) / (W * β_d)) * (4 * lm⁻¹)) = lp⁻¹ / (lm⁻¹ + lp⁻¹) := by
    field_simp
    ring
  have hcoef_pos :
      8 / (W * β_d * (2 * (lp + lm) / (W * β_d)) * (4 * lp⁻¹)) = lm⁻¹ / (lm⁻¹ + lp⁻¹) := by
    field_simp
    ring
  rcases lt_trichotomy z 0 with hz | rfl | hz
  · rw [ite_eq_left hz.le, ite_eq_left hz, sub_zero, hcoef_neg]
    congr 2
    ring
  · rw [ite_eq_left le_rfl, ite_eq_right (not_lt.mpr le_rfl), hcoef_pos]
    simp only [sub_self, mul_zero, zero_div, neg_zero, Real.exp_zero, mul_one]
    field_simp
    ring
  · rw [ite_eq_right (not_le.mpr hz), ite_eq_right (not_lt.mpr hz.le), sub_zero, hcoef_pos]
    congr 3
    ring

/-- **Erratum Counterexample for Appendix B Equations (23)–(24) (`\label{eq:cdf_simon}`,
`\label{eq:cdf_simon_parameters}`)**:
at $N = 1$, $\beta_d = 1$, $\beta_r = 1$, $z = 0$, the exact CDF of $\|S + h_d\|^2 - \|h_d\|^2$
(using the complex-Gaussian amplitude correlation $\sqrt{\rho_{12}} = 1/\sqrt{2}$) is
$\frac{\sqrt{5}-1}{2\sqrt{5}}$, whereas substituting the power correlation $\rho_{12} = 1/2$
directly into `simonCDF` (which squares it to $1 - \rho_{12}^2 = 3/4$) yields
$\frac{\sqrt{7}-1}{2\sqrt{7}} \neq \frac{\sqrt{5}-1}{2\sqrt{5}}$. -/
theorem simonCDF_powerCorr_ne_exact_cdf_at_zero :
    simonCDF ((1 : ℕ) * (1 : ℝ) + 1) 1 (oobGainCorrelation 1 1 1) 0 ≠
      cdf (correlatedGainOffsetLaw ((1 : ℕ) * (1 : ℝ)) 1) 0 := by
  have hρ : oobGainCorrelation 1 1 1 = 1 / 2 := by
    rw [oobGainCorrelation_eq 1 one_pos]
    norm_num
  have hlhs : simonCDF ((1 : ℕ) * (1 : ℝ) + 1) 1 (oobGainCorrelation 1 1 1) 0 =
      1 - (Real.sqrt 7 + 1) / (2 * Real.sqrt 7) := by
    rw [hρ, simonCDF_def, ite_eq_right (not_lt.mpr le_rfl)]
    simp only [Nat.cast_one, mul_zero, zero_div, neg_zero, Real.exp_zero, mul_one]
    have hg : simonGamma (1 + 1) 1 (1 / 2) = 4 * Real.sqrt 7 / 3 := by
      rw [simonGamma_def]
      have h7 : (1 - (1 + 1 : ℝ)) ^ 2 + 4 * (1 + 1) * 1 * (1 - (1 / 2) ^ 2) = 7 := by norm_num
      rw [h7]
      ring
    have hp : simonAlphaPlus (1 + 1) 1 (1 / 2) = (4 * Real.sqrt 7 - 4) / 3 := by
      rw [simonAlphaPlus_def, hg]
      ring
    rw [hg, hp]
    have hs7 : Real.sqrt 7 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
    have hs7_ne1 : Real.sqrt 7 - 1 ≠ 0 := by
      have : (1 : ℝ) < Real.sqrt 7 := by
        rw [← Real.sqrt_one]
        exact Real.sqrt_lt_sqrt zero_le_one (by norm_num)
      linarith
    have hs7_sq : Real.sqrt 7 ^ 2 = 7 := Real.sq_sqrt (by norm_num)
    congr 1
    field_simp
    nlinarith [hs7_sq]
  have hrhs : cdf (correlatedGainOffsetLaw ((1 : ℕ) * (1 : ℝ)) 1) 0 =
      (Real.sqrt 5 - 1) / (2 * Real.sqrt 5) := by
    rw [correlatedGainOffsetLaw_def,
      cdf_asymmetricLaplaceMeasure_eq
        (inv_pos.mpr (correlatedGainOffsetNegScale_pos (by norm_num) one_pos))
        (inv_pos.mpr (correlatedGainOffsetPosScale_pos (by norm_num) one_pos)) 0 0,
      ite_eq_left le_rfl]
    simp only [Nat.cast_one, one_mul, sub_self, mul_zero, Real.exp_zero, mul_one,
      correlatedGainOffsetPosScale_def, correlatedGainOffsetNegScale_def]
    have h5 : (1 : ℝ) + 4 = 5 := by norm_num
    rw [h5]
    have hs5 : Real.sqrt 5 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
    have hs5_gt1 : (1 : ℝ) < Real.sqrt 5 := by
      rw [← Real.sqrt_one]
      exact Real.sqrt_lt_sqrt zero_le_one (by norm_num)
    have hne1 : Real.sqrt 5 - 1 ≠ 0 := by linarith
    have hne2 : Real.sqrt 5 + 1 ≠ 0 := by linarith
    field_simp
    ring
  rw [hlhs, hrhs]
  intro heq
  have hs5 : 0 < Real.sqrt 5 := Real.sqrt_pos.mpr (by norm_num)
  have hs7 : 0 < Real.sqrt 7 := Real.sqrt_pos.mpr (by norm_num)
  have h1 : 1 - (Real.sqrt 7 + 1) / (2 * Real.sqrt 7) = (Real.sqrt 7 - 1) / (2 * Real.sqrt 7) := by
    field_simp
    ring
  rw [h1, div_eq_div_iff (by positivity) (by positivity)] at heq
  have hsqrt_eq : Real.sqrt 5 = Real.sqrt 7 := by nlinarith
  have h57 : (5 : ℝ) = 7 := by
    calc (5 : ℝ) = Real.sqrt 5 ^ 2 := (Real.sq_sqrt (by norm_num)).symm
      _ = Real.sqrt 7 ^ 2 := by rw [hsqrt_eq]
      _ = 7 := Real.sq_sqrt (by norm_num)
  norm_num at h57

/-- At $\rho = 0$, $\gamma(\mu_1, \mu_2, 0) = \frac{2(\mu_1 + \mu_2)}{\mu_1 \mu_2}$ for
$0 < \mu_1$ and $0 < \mu_2$ (`\label{eq:cdf_simon_parameters}`). -/
@[simp]
theorem simonGamma_zero {μ₁ μ₂ : ℝ} (hμ₁ : 0 < μ₁) (hμ₂ : 0 < μ₂) :
    simonGamma μ₁ μ₂ 0 = 2 * (μ₁ + μ₂) / (μ₁ * μ₂) := by
  rw [simonGamma_def]
  have hsq : (μ₂ - μ₁) ^ 2 + 4 * μ₁ * μ₂ * (1 - 0 ^ 2) = (μ₁ + μ₂) ^ 2 := by ring
  rw [hsq, Real.sqrt_sq (add_pos hμ₁ hμ₂).le]
  ring

/-- At $\rho = 0$, $\alpha^+(\mu_1, \mu_2, 0) = \frac{4}{\mu_1}$ for $0 < \mu_1$ and
$0 < \mu_2$ (`\label{eq:cdf_simon_parameters}`). -/
@[simp]
theorem simonAlphaPlus_zero {μ₁ μ₂ : ℝ} (hμ₁ : 0 < μ₁) (hμ₂ : 0 < μ₂) :
    simonAlphaPlus μ₁ μ₂ 0 = 4 / μ₁ := by
  have h1 : μ₁ ≠ 0 := hμ₁.ne'
  have h2 : μ₂ ≠ 0 := hμ₂.ne'
  rw [simonAlphaPlus_def, simonGamma_zero hμ₁ hμ₂]
  field_simp
  ring

/-- At $\rho = 0$, $\alpha^-(\mu_1, \mu_2, 0) = \frac{4}{\mu_2}$ for $0 < \mu_1$ and
$0 < \mu_2$ (`\label{eq:cdf_simon_parameters}`). -/
@[simp]
theorem simonAlphaMinus_zero {μ₁ μ₂ : ℝ} (hμ₁ : 0 < μ₁) (hμ₂ : 0 < μ₂) :
    simonAlphaMinus μ₁ μ₂ 0 = 4 / μ₂ := by
  have h1 : μ₁ ≠ 0 := hμ₁.ne'
  have h2 : μ₂ ≠ 0 := hμ₂.ne'
  rw [simonAlphaMinus_def, simonGamma_zero hμ₁ hμ₂]
  field_simp
  ring

/-- **Exact $\rho = 0$ Reduction of Simon's CCDF (Appendix B, Equation (25),
`\label{eq:CCDF_Simon1}`)**: for $0 < \mu_1$ and $0 < \mu_2$,
$1 - F_{Z_N^{(Y)}}(z)\big|_{\rho=0} = \mathrm{asymptoticMeanCCDF}\;\mu_1\;\mu_2\;z$. -/
theorem one_sub_simonCDF_zero {μ₁ μ₂ : ℝ} (hμ₁ : 0 < μ₁) (hμ₂ : 0 < μ₂) (z : ℝ) :
    1 - simonCDF μ₁ μ₂ 0 z = asymptoticMeanCCDF μ₁ μ₂ z := by
  have h1 : μ₁ ≠ 0 := hμ₁.ne'
  have h2 : μ₂ ≠ 0 := hμ₂.ne'
  have h12 : μ₁ + μ₂ ≠ 0 := (add_pos hμ₁ hμ₂).ne'
  rw [simonCDF_def, asymptoticMeanCCDF_def, simonGamma_zero hμ₁ hμ₂,
    simonAlphaPlus_zero hμ₁ hμ₂, simonAlphaMinus_zero hμ₁ hμ₂]
  split_ifs with hz
  · congr 1
    congr 1
    · field_simp; ring
    · congr 1; field_simp
  · rw [sub_sub_cancel]
    congr 1
    · field_simp; ring
    · congr 1; field_simp

/-- **Limit $\rho \to 0$ of Simon's CCDF (Appendix B, lines 338–349,
`\label{eq:CCDF_Simon1}`)**: for $0 < \mu_1$, $0 < \mu_2$, and every $z \in \mathbb{R}$,
$\lim_{\rho \to 0} (1 - \mathrm{simonCDF}\;\mu_1\;\mu_2\;\rho\;z) =
\mathrm{asymptoticMeanCCDF}\;\mu_1\;\mu_2\;z$. -/
theorem tendsto_one_sub_simonCDF_nhds_zero {μ₁ μ₂ : ℝ} (hμ₁ : 0 < μ₁) (hμ₂ : 0 < μ₂) (z : ℝ) :
    Tendsto (fun ρ ↦ 1 - simonCDF μ₁ μ₂ ρ z) (𝓝 0) (𝓝 (asymptoticMeanCCDF μ₁ μ₂ z)) := by
  rw [← one_sub_simonCDF_zero hμ₁ hμ₂ z]
  have hden0 : μ₁ * μ₂ * (1 - (0 : ℝ) ^ 2) ≠ 0 := by positivity
  have hgamma_cont : ContinuousAt (simonGamma μ₁ μ₂) 0 := by
    unfold simonGamma
    fun_prop (disch := exact hden0)
  have hgamma0 : simonGamma μ₁ μ₂ 0 ≠ 0 := by
    rw [simonGamma_zero hμ₁ hμ₂]
    positivity
  have hplus_cont : ContinuousAt (simonAlphaPlus μ₁ μ₂) 0 := by
    unfold simonAlphaPlus
    exact hgamma_cont.add (by fun_prop (disch := exact hden0))
  have hminus_cont : ContinuousAt (simonAlphaMinus μ₁ μ₂) 0 := by
    unfold simonAlphaMinus
    exact hgamma_cont.sub (by fun_prop (disch := exact hden0))
  have hplus0 : simonAlphaPlus μ₁ μ₂ 0 ≠ 0 := by
    rw [simonAlphaPlus_zero hμ₁ hμ₂]
    positivity
  have hminus0 : simonAlphaMinus μ₁ μ₂ 0 ≠ 0 := by
    rw [simonAlphaMinus_zero hμ₁ hμ₂]
    positivity
  have hcdf_cont : ContinuousAt (fun ρ ↦ simonCDF μ₁ μ₂ ρ z) 0 := by
    unfold simonCDF
    by_cases hz : z < 0
    · simp only [ite_eq_left hz]
      have hprod0 : μ₁ * μ₂ * (1 - (0 : ℝ) ^ 2) * simonGamma μ₁ μ₂ 0 *
          simonAlphaMinus μ₁ μ₂ 0 ≠ 0 :=
        mul_ne_zero (mul_ne_zero hden0 hgamma0) hminus0
      have h1 : ContinuousAt (fun ρ ↦
          8 / (μ₁ * μ₂ * (1 - ρ ^ 2) * simonGamma μ₁ μ₂ ρ * simonAlphaMinus μ₁ μ₂ ρ)) 0 :=
        continuousAt_const.div
          (((by fun_prop : ContinuousAt (fun ρ ↦ μ₁ * μ₂ * (1 - ρ ^ 2)) 0).mul
            hgamma_cont).mul hminus_cont) hprod0
      have h2 : ContinuousAt (fun ρ ↦ Real.exp (simonAlphaMinus μ₁ μ₂ ρ * z / 4)) 0 :=
        Real.continuous_exp.continuousAt.comp
          ((hminus_cont.mul continuousAt_const).div_const 4)
      exact h1.mul h2
    · simp only [ite_eq_right hz]
      have hprod0 : μ₁ * μ₂ * (1 - (0 : ℝ) ^ 2) * simonGamma μ₁ μ₂ 0 *
          simonAlphaPlus μ₁ μ₂ 0 ≠ 0 :=
        mul_ne_zero (mul_ne_zero hden0 hgamma0) hplus0
      have h1 : ContinuousAt (fun ρ ↦
          8 / (μ₁ * μ₂ * (1 - ρ ^ 2) * simonGamma μ₁ μ₂ ρ * simonAlphaPlus μ₁ μ₂ ρ)) 0 :=
        continuousAt_const.div
          (((by fun_prop : ContinuousAt (fun ρ ↦ μ₁ * μ₂ * (1 - ρ ^ 2)) 0).mul
            hgamma_cont).mul hplus_cont) hprod0
      have h2 : ContinuousAt (fun ρ ↦ Real.exp (-(simonAlphaPlus μ₁ μ₂ ρ * z / 4))) 0 :=
        Real.continuous_exp.continuousAt.comp
          (((hplus_cont.mul continuousAt_const).div_const 4).neg)
      exact continuousAt_const.sub (h1.mul h2)
  exact (continuousAt_const.sub hcdf_cont).tendsto

end CorrelatedGaussianAndSimon

end Papers.arxiv_2302_12616
