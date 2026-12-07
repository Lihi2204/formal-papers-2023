module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yun-Feng Lo, Yen-Chi Lee, Min-Hsiu Hsieh,
   "Capacity Bounds for Vertically-Drifted First Arrival Position Channels under a Covariance
   Constraint", arXiv:2305.02706 (v4), https://arxiv.org/abs/2305.02706v4. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Fourier.MaternKernel
public import PaperLib.InformationTheory.Entropy.Euclidean
public import Papers.arxiv_2305_02706.SystemModel

/-!
# Characteristic Function and Zero-Drift Cauchy Limit of VDFAP Distributions

Formalization of Section 3 (`\label{sec:cf}`, eqs. (5)–(7)) and Appendix A
of:
Yun-Feng Lo, Yen-Chi Lee, and Min-Hsiu Hsieh, *"Capacity Bounds for Vertically-Drifted First
Arrival Position Channels under a Covariance Constraint"*, `arXiv:2305.02706v4`.
Moments, non-independence, and stability properties (Sections 3.A and 3.B) appear in
`Papers.arxiv_2305_02706.Moments` and `Papers.arxiv_2305_02706.WeakStability`.

## Main declarations

- **Appendix A**:
  - `Papers.arxiv_2305_02706.studentTPDF`, `Papers.arxiv_2305_02706.studentTCF`,
    `Papers.arxiv_2305_02706.integral_cexp_mul_studentTPDF`: Student's $t$-distribution PDF and
    characteristic function and their Fourier transform pair identity.
  - `Papers.arxiv_2305_02706.besselK_half_eq_studentT_fourier_integral`,
    `Papers.arxiv_2305_02706.besselK_div_rpow_eq_fourier_integral`,
    `vdfapDensity_eq_fourier_integral`: Fourier integral representations of $K_{\nu/2}$,
    $K_{\nu/2}(s|\tilde{\omega}|)/(s|\tilde{\omega}|)^{\nu/2}$, and the $d$-dimensional VDFAP PDF.
  - `Papers.arxiv_2305_02706.multivariateCauchyPDF`,
    `Papers.arxiv_2305_02706.integral_cexp_inner_mul_multivariateCauchyPDF`: $(d+1)$-variate
    isotropic Cauchy PDF and its characteristic function $\exp(-\lambda\|\mathbf{w}\|)$.
- **Section 3**:
  - `Papers.arxiv_2305_02706.vdfapCF`,
    `Papers.arxiv_2305_02706.integral_cexp_inner_mul_vdfapDensity`,
    `Papers.arxiv_2305_02706.charFun_vdfapMeasure`: closed-form characteristic function
    $\Phi^{(d)}_{\boldsymbol{N}}(\boldsymbol{\omega}; u, \lambda) =
    \exp(-\lambda(\sqrt{\|\boldsymbol{\omega}\|^2 + |u|^2} - |u|))$ of
    $\mathrm{VDFAP}^{(d)}(u, \lambda)$.
  - `Papers.arxiv_2305_02706.integral_vdfapDensity_eq_one`,
    `Papers.arxiv_2305_02706.isProbabilityDensity_vdfapDensity`,
    `Papers.arxiv_2305_02706.isProbabilityMeasure_vdfapMeasure`,
    `Papers.arxiv_2305_02706.memLp_id_nat_vdfapMeasure`,
    `Papers.arxiv_2305_02706.memLp_id_vdfapMeasure`: unit total mass, canonical probability
    density witness, probability measure instance, and $L^p$ moment membership of `vdfapMeasure`.
  - `Papers.arxiv_2305_02706.tendsto_vdfapCF_zero_drift`,
    `Papers.arxiv_2305_02706.tendsto_vdfapCF_abs_zero_drift`,
    `Papers.arxiv_2305_02706.tendsto_vdfapCF_punctured_zero_drift`,
    `Papers.arxiv_2305_02706.tendsto_vdfapCF_neg_zero_drift`,
    `Papers.arxiv_2305_02706.tendsto_vdfapCF_comap_abs`,
    `Papers.arxiv_2305_02706.tendsto_charFun_vdfapMeasure_punctured_zero_drift`,
    `tendsto_charFun_vdfapMeasure_neg_zero_drift`: zero-drift Cauchy limits of both `vdfapCF` and
    `charFun (vdfapMeasure d u lam)` as $u \to 0$, $|u| \to 0^+$, and $u \to 0^-$.
-/

public section

noncomputable section

open Complex Filter MeasureTheory Metric ProbabilityTheory Real Set
open scoped ENNReal NNReal ProbabilityTheory RealInnerProductSpace Topology

namespace Papers.arxiv_2305_02706

/-! ### Appendix A: Student's $t$ FT pair and $K_{\nu/2}$ integral -/

/-- Probability density function of the univariate Student's $t$-distribution with $\nu > 0$
degrees of freedom from Appendix A:
$$f^{(\nu)}_N(n) =
\frac{\Gamma\left(\frac{\nu+1}{2}\right)}{\sqrt{\nu\pi}\,\Gamma\left(\frac{\nu}{2}\right)}
\left(1 + \frac{n^2}{\nu}\right)^{-(\nu+1)/2}.$$ -/
def studentTPDF (ν n : ℝ) : ℝ :=
  (Real.Gamma ((ν + 1) / 2) / (Real.sqrt (ν * Real.pi) * Real.Gamma (ν / 2))) *
    (1 + n ^ 2 / ν) ^ (-(ν + 1) / 2)

/-- Definitional unfolding of `studentTPDF`. -/
theorem studentTPDF_def (ν n : ℝ) :
    studentTPDF ν n =
      (Real.Gamma ((ν + 1) / 2) / (Real.sqrt (ν * Real.pi) * Real.Gamma (ν / 2))) *
        (1 + n ^ 2 / ν) ^ (-(ν + 1) / 2) := by
  rfl

/-- Characteristic function of the univariate Student's $t$-distribution with $\nu > 0$ degrees of
freedom from Appendix A:
$$\Phi^{(\nu)}_N(\omega) =
\frac{K_{\nu/2}(\sqrt{\nu}|\omega|)\,(\sqrt{\nu}|\omega|)^{\nu/2}}
{\Gamma(\nu/2)\,2^{(\nu-2)/2}}$$
for $\omega \ne 0$, and $1$ at $\omega = 0$. -/
def studentTCF (ν ω : ℝ) : ℝ :=
  if ω = 0 then 1
  else
    (Real.besselK (ν / 2) (Real.sqrt ν * |ω|) * (Real.sqrt ν * |ω|) ^ (ν / 2)) /
      (Real.Gamma (ν / 2) * (2 : ℝ) ^ ((ν - 2) / 2))

/-- Definitional unfolding of `studentTCF`. -/
theorem studentTCF_def (ν ω : ℝ) :
    studentTCF ν ω =
      if ω = 0 then 1
      else
        (Real.besselK (ν / 2) (Real.sqrt ν * |ω|) * (Real.sqrt ν * |ω|) ^ (ν / 2)) /
          (Real.Gamma (ν / 2) * (2 : ℝ) ^ ((ν - 2) / 2)) := by
  rfl

/-- Evaluation of `studentTCF` at $\omega = 0$. -/
@[simp, grind =]
theorem studentTCF_zero (ν : ℝ) : studentTCF ν 0 = 1 := by
  simp [studentTCF_def]

/-- Evaluation of `studentTCF` at $\omega \ne 0$. -/
theorem studentTCF_of_ne_zero (ν : ℝ) {ω : ℝ} (hω : ω ≠ 0) :
    studentTCF ν ω =
      (Real.besselK (ν / 2) (Real.sqrt ν * |ω|) * (Real.sqrt ν * |ω|) ^ (ν / 2)) /
        (Real.Gamma (ν / 2) * (2 : ℝ) ^ ((ν - 2) / 2)) := by
  simp [studentTCF_def, hω]

/-- Exact identification of `studentTPDF ν` with the 1D Matérn spectral density of smoothness
$\nu / 2$ and scale $\sqrt{\nu}$ for $\nu > 0$. -/
theorem studentTPDF_eq_maternSpectralDensity {ν : ℝ} (hν : 0 < ν) (n : ℝ) :
    studentTPDF ν n = Real.maternSpectralDensity 1 (ν / 2) (Real.sqrt ν) n := by
  rw [studentTPDF_def, Real.maternSpectralDensity_def]
  have hsqrt_pos : 0 < Real.sqrt ν := Real.sqrt_pos.mpr hν
  have hexp : ν / 2 + ((1 : ℕ) : ℝ) / 2 = (ν + 1) / 2 := by push_cast; ring
  have hpi : Real.pi ^ (((1 : ℕ) : ℝ) / 2) = Real.sqrt Real.pi := by
    push_cast; rw [← Real.sqrt_eq_rpow]
  have hsqrt_mul : Real.sqrt (ν * Real.pi) = Real.sqrt ν * Real.sqrt Real.pi :=
    Real.sqrt_mul hν.le Real.pi
  have hnum_pow : Real.sqrt ν ^ (2 * (ν / 2)) = ν ^ (ν / 2) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hν.le]
    congr 1
    ring
  have hden_eq : (Real.sqrt ν ^ 2 + ‖n‖ ^ 2) ^ ((ν + 1) / 2) =
      ν ^ (ν / 2) * Real.sqrt ν * (1 + n ^ 2 / ν) ^ ((ν + 1) / 2) := by
    have h1 : Real.sqrt ν ^ 2 + ‖n‖ ^ 2 = ν * (1 + n ^ 2 / ν) := by
      rw [Real.sq_sqrt hν.le, Real.norm_eq_abs, sq_abs]
      field_simp [hν.ne']
    have h2 : ν ^ ((ν + 1) / 2) = ν ^ (ν / 2) * Real.sqrt ν := by
      rw [show (ν + 1) / 2 = ν / 2 + 1 / 2 by ring, Real.rpow_add hν, ← Real.sqrt_eq_rpow]
    rw [h1, Real.mul_rpow hν.le (by positivity), h2, mul_assoc]
  have hrpow_neg : (1 + n ^ 2 / ν) ^ (-(ν + 1) / 2) =
      ((1 + n ^ 2 / ν) ^ ((ν + 1) / 2))⁻¹ := by
    rw [show -(ν + 1) / 2 = -((ν + 1) / 2) by ring, Real.rpow_neg (by positivity)]
  rw [hexp, hpi, hsqrt_mul, hnum_pow, hden_eq, hrpow_neg]
  have hν_rpow : ν ^ (ν / 2) ≠ 0 := (Real.rpow_pos_of_pos hν _).ne'
  have h1_rpow : (1 + n ^ 2 / ν) ^ ((ν + 1) / 2) ≠ 0 :=
    (Real.rpow_pos_of_pos (by positivity) _).ne'
  have hγ : Real.Gamma (ν / 2) ≠ 0 := (Real.Gamma_pos_of_pos (half_pos hν)).ne'
  have hpi_ne : Real.sqrt Real.pi ≠ 0 := (Real.sqrt_pos.mpr Real.pi_pos).ne'
  field_simp [hν_rpow, hsqrt_pos.ne', h1_rpow, hγ, hpi_ne]

/-- Exact identification of `studentTCF ν` with the 1D Matérn correlation function of smoothness
$\nu / 2$ and scale $\sqrt{\nu}$. -/
theorem studentTCF_eq_maternCorrelation (ν ω : ℝ) :
    studentTCF ν ω = Real.maternCorrelation (ν / 2) (Real.sqrt ν) ω := by
  by_cases hω : ω = 0
  · simp [hω]
  · rw [studentTCF_of_ne_zero ν hω, Real.maternCorrelation_of_ne_zero _ _ hω, Real.norm_eq_abs]
    have h2 : (2 : ℝ) ^ (1 - ν / 2) = ((2 : ℝ) ^ ((ν - 2) / 2))⁻¹ := by
      rw [show (1 : ℝ) - ν / 2 = -((ν - 2) / 2) by ring, Real.rpow_neg zero_le_two]
    rw [h2]
    ring

/-- Fourier transform pair identity between `studentTPDF` and `studentTCF` from Appendix A: for
$\nu > 0$ and $\omega \in \mathbb{R}$,
$$\int_{\mathbb{R}} e^{i \omega n} f^{(\nu)}_N(n)\,\mathrm{d}n = \Phi^{(\nu)}_N(\omega).$$ -/
theorem integral_cexp_mul_studentTPDF {ν : ℝ} (hν : 0 < ν) (ω : ℝ) :
    ∫ n : ℝ, Complex.exp ((ω * n : ℝ) * Complex.I) * (studentTPDF ν n : ℂ) =
      (studentTCF ν ω : ℂ) := by
  have h := Real.integral_cexp_inner_mul_maternSpectralDensity (E := ℝ)
    (half_pos hν) (Real.sqrt_pos.mpr hν) ω
  rw [Module.finrank_self, ← studentTCF_eq_maternCorrelation] at h
  rw [← h]
  refine integral_congr_ae (Eventually.of_forall fun n ↦ ?_)
  dsimp only
  rw [studentTPDF_eq_maternSpectralDensity hν n, Real.inner_apply, mul_comm ω n]

/-- Appendix A Fourier integral representation of $K_{\nu/2}(\sqrt{\nu}|\omega|)$, complex form:
for $\nu > 0$ and $\omega \ne 0$,
$$K_{\nu/2}(\sqrt{\nu}|\omega|) =
\frac{2^{(\nu-2)/2}\Gamma\left(\frac{\nu+1}{2}\right)}
{(\sqrt{\nu}|\omega|)^{\nu/2}\sqrt{\nu\pi}}
\int_{\mathbb{R}} \left(1 + \frac{n^2}{\nu}\right)^{-(\nu+1)/2} e^{i\omega n}\,\mathrm{d}n.$$ -/
theorem besselK_half_eq_studentT_fourier_integral_complex {ν ω : ℝ} (hν : 0 < ν) (hω : ω ≠ 0) :
    ((Real.besselK (ν / 2) (Real.sqrt ν * |ω|) : ℝ) : ℂ) =
      (((2 : ℝ) ^ ((ν - 2) / 2) * Real.Gamma ((ν + 1) / 2) /
          ((Real.sqrt ν * |ω|) ^ (ν / 2) * Real.sqrt (ν * Real.pi)) : ℝ) : ℂ) *
        ∫ n : ℝ, (((1 + n ^ 2 / ν) ^ (-(ν + 1) / 2) : ℝ) : ℂ) *
          Complex.exp ((ω * n : ℝ) * Complex.I) := by
  have hft := integral_cexp_mul_studentTPDF hν ω
  set C₁ : ℝ := Real.Gamma ((ν + 1) / 2) / (Real.sqrt (ν * Real.pi) * Real.Gamma (ν / 2))
  set C₂ : ℝ := (2 : ℝ) ^ ((ν - 2) / 2) * Real.Gamma ((ν + 1) / 2) /
    ((Real.sqrt ν * |ω|) ^ (ν / 2) * Real.sqrt (ν * Real.pi))
  have hpull : (∫ n : ℝ, Complex.exp ((ω * n : ℝ) * Complex.I) * (studentTPDF ν n : ℂ)) =
      (C₁ : ℂ) * ∫ n : ℝ, (((1 + n ^ 2 / ν) ^ (-(ν + 1) / 2) : ℝ) : ℂ) *
        Complex.exp ((ω * n : ℝ) * Complex.I) := by
    rw [← integral_const_mul]
    refine integral_congr_ae (Eventually.of_forall fun n ↦ ?_)
    dsimp only [C₁]
    rw [studentTPDF_def]
    push_cast
    ring
  rw [hpull] at hft
  have hreal : Real.besselK (ν / 2) (Real.sqrt ν * |ω|) =
      (C₂ / C₁) * studentTCF ν ω := by
    rw [studentTCF_of_ne_zero ν hω]
    dsimp only [C₁, C₂]
    have hγ1 : Real.Gamma ((ν + 1) / 2) ≠ 0 := (Real.Gamma_pos_of_pos (by positivity)).ne'
    have hγ2 : Real.Gamma (ν / 2) ≠ 0 := (Real.Gamma_pos_of_pos (half_pos hν)).ne'
    have hsqrt : Real.sqrt (ν * Real.pi) ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
    have hrpow : (Real.sqrt ν * |ω|) ^ (ν / 2) ≠ 0 :=
      (Real.rpow_pos_of_pos (mul_pos (Real.sqrt_pos.mpr hν) (abs_pos.mpr hω)) _).ne'
    have h2 : (2 : ℝ) ^ ((ν - 2) / 2) ≠ 0 := (Real.rpow_pos_of_pos two_pos _).ne'
    field_simp [hγ1, hγ2, hsqrt, hrpow, h2]
  have hC₁_ne : (C₁ : ℂ) ≠ 0 := by
    dsimp only [C₁]
    exact Complex.ofReal_ne_zero.mpr (div_pos (Real.Gamma_pos_of_pos (by positivity))
      (mul_pos (Real.sqrt_pos.mpr (by positivity)) (Real.Gamma_pos_of_pos (half_pos hν)))).ne'
  rw [hreal, Complex.ofReal_mul, ← hft, Complex.ofReal_div, ← mul_assoc,
    div_mul_cancel₀ _ hC₁_ne]

/-- Appendix A Fourier integral representation of $K_{\nu/2}(\sqrt{\nu}|\omega|)$, real-part
form. -/
theorem besselK_half_eq_studentT_fourier_integral {ν ω : ℝ} (hν : 0 < ν) (hω : ω ≠ 0) :
    Real.besselK (ν / 2) (Real.sqrt ν * |ω|) =
      ((2 : ℝ) ^ ((ν - 2) / 2) * Real.Gamma ((ν + 1) / 2) /
          ((Real.sqrt ν * |ω|) ^ (ν / 2) * Real.sqrt (ν * Real.pi))) *
        (∫ n : ℝ, (((1 + n ^ 2 / ν) ^ (-(ν + 1) / 2) : ℝ) : ℂ) *
          Complex.exp ((ω * n : ℝ) * Complex.I)).re := by
  have h := congrArg Complex.re (besselK_half_eq_studentT_fourier_integral_complex hν hω)
  rwa [Complex.ofReal_re, Complex.re_ofReal_mul] at h

/-- Appendix A rescaled Fourier integral representation of
$K_{\nu/2}(s|\tilde{\omega}|) / (s|\tilde{\omega}|)^{\nu/2}$:
for $\nu > 0$, $s > 0$, and $\tilde{\omega} \ne 0$,
$$\frac{K_{\nu/2}(s|\tilde{\omega}|)}{(s|\tilde{\omega}|)^{\nu/2}} =
\frac{2^{(\nu-2)/2}\Gamma\left(\frac{\nu+1}{2}\right)}{\sqrt{\pi}\,|\tilde{\omega}|^\nu}
\int_{\mathbb{R}} \left(s^2 + \tilde{n}^2\right)^{-(\nu+1)/2}
e^{i\tilde{\omega}\tilde{n}}\,\mathrm{d}\tilde{n}.$$ -/
theorem besselK_div_rpow_eq_fourier_integral {ν s ω_tilde : ℝ}
    (hν : 0 < ν) (hs : 0 < s) (hω : ω_tilde ≠ 0) :
    ((Real.besselK (ν / 2) (s * |ω_tilde|) / (s * |ω_tilde|) ^ (ν / 2) : ℝ) : ℂ) =
      (((2 : ℝ) ^ ((ν - 2) / 2) * Real.Gamma ((ν + 1) / 2) /
          (Real.sqrt Real.pi * |ω_tilde| ^ ν) : ℝ) : ℂ) *
        ∫ n_tilde : ℝ, (((s ^ 2 + n_tilde ^ 2) ^ (-(ν + 1) / 2) : ℝ) : ℂ) *
          Complex.exp ((ω_tilde * n_tilde : ℝ) * Complex.I) := by
  have hft := Real.integral_cexp_inner_mul_maternSpectralDensity (E := ℝ)
    (half_pos hν) hs ω_tilde
  rw [Module.finrank_self] at hft
  set C₁ : ℝ := (Real.Gamma ((ν + 1) / 2) / (Real.sqrt Real.pi * Real.Gamma (ν / 2))) * s ^ ν
  set C₂ : ℝ := (2 : ℝ) ^ ((ν - 2) / 2) * Real.Gamma ((ν + 1) / 2) /
    (Real.sqrt Real.pi * |ω_tilde| ^ ν)
  have hpull :
      (∫ n_tilde : ℝ, Complex.exp ((⟪n_tilde, ω_tilde⟫ : ℂ) * Complex.I) *
        (Real.maternSpectralDensity 1 (ν / 2) s n_tilde : ℂ)) =
      (C₁ : ℂ) * ∫ n_tilde : ℝ, (((s ^ 2 + n_tilde ^ 2) ^ (-(ν + 1) / 2) : ℝ) : ℂ) *
        Complex.exp ((ω_tilde * n_tilde : ℝ) * Complex.I) := by
    rw [← integral_const_mul]
    refine integral_congr_ae (Eventually.of_forall fun n_tilde ↦ ?_)
    dsimp only [C₁]
    rw [Real.maternSpectralDensity_def, Real.inner_apply, Real.norm_eq_abs, sq_abs]
    have hexp : ν / 2 + ((1 : ℕ) : ℝ) / 2 = (ν + 1) / 2 := by push_cast; ring
    have hpi : Real.pi ^ (((1 : ℕ) : ℝ) / 2) = Real.sqrt Real.pi := by
      push_cast; rw [← Real.sqrt_eq_rpow]
    have hs_pow : s ^ (2 * (ν / 2)) = s ^ ν := by congr 1; ring
    have hrpow_neg : (s ^ 2 + n_tilde ^ 2) ^ (-(ν + 1) / 2) =
        ((s ^ 2 + n_tilde ^ 2) ^ ((ν + 1) / 2))⁻¹ := by
      rw [show -(ν + 1) / 2 = -((ν + 1) / 2) by ring, Real.rpow_neg (by positivity)]
    rw [hexp, hpi, hs_pow, hrpow_neg, div_eq_mul_inv (s ^ ν), mul_comm ω_tilde n_tilde]
    push_cast
    ring
  rw [hpull] at hft
  have hreal : Real.besselK (ν / 2) (s * |ω_tilde|) / (s * |ω_tilde|) ^ (ν / 2) =
      (C₂ / C₁) * Real.maternCorrelation (ν / 2) s ω_tilde := by
    rw [Real.maternCorrelation_of_ne_zero _ _ hω, Real.norm_eq_abs]
    dsimp only [C₁, C₂]
    have h2_eq : (2 : ℝ) ^ (1 - ν / 2) = ((2 : ℝ) ^ ((ν - 2) / 2))⁻¹ := by
      rw [show (1 : ℝ) - ν / 2 = -((ν - 2) / 2) by ring, Real.rpow_neg zero_le_two]
    have hprod_rpow : (s * |ω_tilde|) ^ (ν / 2) * (s * |ω_tilde|) ^ (ν / 2) =
        s ^ ν * |ω_tilde| ^ ν := by
      rw [← Real.rpow_add (mul_pos hs (abs_pos.mpr hω)), add_halves,
        Real.mul_rpow hs.le (abs_nonneg ω_tilde)]
    have hγ1 : Real.Gamma ((ν + 1) / 2) ≠ 0 := (Real.Gamma_pos_of_pos (by positivity)).ne'
    have hγ2 : Real.Gamma (ν / 2) ≠ 0 := (Real.Gamma_pos_of_pos (half_pos hν)).ne'
    have hpi_ne : Real.sqrt Real.pi ≠ 0 := (Real.sqrt_pos.mpr Real.pi_pos).ne'
    have hs_ne : s ^ ν ≠ 0 := (Real.rpow_pos_of_pos hs _).ne'
    have hω_ne : |ω_tilde| ^ ν ≠ 0 := (Real.rpow_pos_of_pos (abs_pos.mpr hω) _).ne'
    have hsw_ne : (s * |ω_tilde|) ^ (ν / 2) ≠ 0 :=
      (Real.rpow_pos_of_pos (mul_pos hs (abs_pos.mpr hω)) _).ne'
    have h2_ne : (2 : ℝ) ^ ((ν - 2) / 2) ≠ 0 := (Real.rpow_pos_of_pos two_pos _).ne'
    rw [h2_eq]
    field_simp [hγ1, hγ2, hpi_ne, hs_ne, hω_ne, hsw_ne, h2_ne]
    linear_combination -Real.besselK (ν / 2) (s * |ω_tilde|) * hprod_rpow
  have hC₁_ne : (C₁ : ℂ) ≠ 0 := by
    dsimp only [C₁]
    exact Complex.ofReal_ne_zero.mpr
      (mul_pos (div_pos (Real.Gamma_pos_of_pos (by positivity))
        (mul_pos (Real.sqrt_pos.mpr Real.pi_pos) (Real.Gamma_pos_of_pos (half_pos hν))))
        (Real.rpow_pos_of_pos hs _)).ne'
  rw [hreal, Complex.ofReal_mul, ← hft, Complex.ofReal_div, ← mul_assoc,
    div_mul_cancel₀ _ hC₁_ne]

/-- Appendix A Fourier integral representation of the $d$-dimensional VDFAP probability density
function: for $u \ne 0$, $\lambda > 0$, and
$\boldsymbol{n} \in \mathbb{R}^d$,
$$f^{(d)}_{\boldsymbol{N}}(\boldsymbol{n}) =
\frac{\Gamma\left(\frac{d+2}{2}\right)}{\pi^{(d+2)/2}} \lambda e^{\lambda |u|}
\int_{\mathbb{R}} \left(\|\boldsymbol{n}\|^2 + \tilde{n}^2 + \lambda^2\right)^{-(d+2)/2}
e^{i |u| \tilde{n}}\,\mathrm{d}\tilde{n}.$$ -/
theorem vdfapDensity_eq_fourier_integral (d : ℕ) {u lam : ℝ} (hu : u ≠ 0) (hlam : 0 < lam)
    (n : EuclideanSpace ℝ (Fin d)) :
    (vdfapDensity d u lam n : ℂ) =
      ((Real.Gamma (((d : ℝ) + 2) / 2) / Real.pi ^ (((d : ℝ) + 2) / 2) *
          lam * Real.exp (lam * |u|) : ℝ) : ℂ) *
        ∫ n_tilde : ℝ,
          (((‖n‖ ^ 2 + n_tilde ^ 2 + lam ^ 2) ^ (-(((d : ℝ) + 2) / 2)) : ℝ) : ℂ) *
            Complex.exp ((|u| * n_tilde : ℝ) * Complex.I) := by
  set s : ℝ := Real.sqrt (‖n‖ ^ 2 + lam ^ 2)
  have hs : 0 < s := Real.sqrt_pos.mpr (by positivity)
  have hs_sq : s ^ 2 = ‖n‖ ^ 2 + lam ^ 2 := Real.sq_sqrt (by positivity)
  have hu_pos : 0 < |u| := abs_pos.mpr hu
  have hK := besselK_div_rpow_eq_fourier_integral (ν := (d : ℝ) + 1) (s := s) (ω_tilde := |u|)
    (by positivity) hs hu_pos.ne'
  rw [abs_of_pos hu_pos, mul_comm s |u|,
    show ((d : ℝ) + 1 + 1) / 2 = ((d : ℝ) + 2) / 2 by ring,
    show -((d : ℝ) + 1 + 1) / 2 = -(((d : ℝ) + 2) / 2) by ring] at hK
  have hint_eq :
      (∫ n_tilde : ℝ, (((s ^ 2 + n_tilde ^ 2) ^ (-(((d : ℝ) + 2) / 2)) : ℝ) : ℂ) *
        Complex.exp ((|u| * n_tilde : ℝ) * Complex.I)) =
      ∫ n_tilde : ℝ, (((‖n‖ ^ 2 + n_tilde ^ 2 + lam ^ 2) ^ (-(((d : ℝ) + 2) / 2)) : ℝ) : ℂ) *
        Complex.exp ((|u| * n_tilde : ℝ) * Complex.I) := by
    refine integral_congr_ae (Eventually.of_forall fun n_tilde ↦ ?_)
    dsimp only
    rw [hs_sq, show ‖n‖ ^ 2 + lam ^ 2 + n_tilde ^ 2 = ‖n‖ ^ 2 + n_tilde ^ 2 + lam ^ 2 by ring]
  rw [hint_eq] at hK
  have hpref :
      2 * lam * (|u| / Real.sqrt (2 * Real.pi)) ^ (d + 1) * Real.exp (lam * |u|) *
        ((2 : ℝ) ^ (((d : ℝ) + 1 - 2) / 2) * Real.Gamma (((d : ℝ) + 2) / 2) /
          (Real.sqrt Real.pi * |u| ^ ((d : ℝ) + 1))) =
      Real.Gamma (((d : ℝ) + 2) / 2) / Real.pi ^ (((d : ℝ) + 2) / 2) *
        lam * Real.exp (lam * |u|) := by
    have hu_pow : |u| ^ ((d : ℝ) + 1) = |u| ^ (d + 1) := by
      exact_mod_cast Real.rpow_natCast |u| (d + 1)
    have hsqrt2pi : Real.sqrt (2 * Real.pi) ^ (d + 1) =
        (2 : ℝ) ^ (((d : ℝ) + 1) / 2) * Real.pi ^ (((d : ℝ) + 1) / 2) := by
      rw [← Real.rpow_natCast (Real.sqrt (2 * Real.pi)) (d + 1), Real.sqrt_eq_rpow,
        ← Real.rpow_mul (by positivity), Nat.cast_add, Nat.cast_one,
        show (1 / 2 : ℝ) * ((d : ℝ) + 1) = ((d : ℝ) + 1) / 2 by ring,
        Real.mul_rpow zero_le_two Real.pi_pos.le]
    have h2_mul : (2 : ℝ) * (2 : ℝ) ^ (((d : ℝ) + 1 - 2) / 2) =
        (2 : ℝ) ^ (((d : ℝ) + 1) / 2) := by
      rw [show ((d : ℝ) + 1) / 2 = 1 + ((d : ℝ) + 1 - 2) / 2 by ring,
        Real.rpow_add two_pos, Real.rpow_one]
    have hpi_mul : Real.pi ^ (((d : ℝ) + 1) / 2) * Real.sqrt Real.pi =
        Real.pi ^ (((d : ℝ) + 2) / 2) := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_add Real.pi_pos]
      congr 1; ring
    rw [div_pow, hu_pow, hsqrt2pi]
    have hu_pow_ne : |u| ^ (d + 1) ≠ 0 := pow_ne_zero _ hu_pos.ne'
    have h2_rpow_ne : (2 : ℝ) ^ (((d : ℝ) + 1) / 2) ≠ 0 :=
      (Real.rpow_pos_of_pos two_pos _).ne'
    have hpi_rpow1_ne : Real.pi ^ (((d : ℝ) + 1) / 2) ≠ 0 :=
      (Real.rpow_pos_of_pos Real.pi_pos _).ne'
    have hpi_rpow2_ne : Real.pi ^ (((d : ℝ) + 2) / 2) ≠ 0 :=
      (Real.rpow_pos_of_pos Real.pi_pos _).ne'
    have hsqrt_pi_ne : Real.sqrt Real.pi ≠ 0 := (Real.sqrt_pos.mpr Real.pi_pos).ne'
    rw [← hpi_mul, ← h2_mul]
    field_simp [hu_pow_ne, h2_rpow_ne, hpi_rpow1_ne, hpi_rpow2_ne, hsqrt_pi_ne]
  rw [vdfapDensity_def, Complex.ofReal_mul, hK, ← mul_assoc, ← Complex.ofReal_mul, hpref]

/-! ### Appendix A: $(d+1)$-variate Cauchy PDF and CF -/

/-- Probability density function of the $(d+1)$-variate isotropic Cauchy distribution with
location $\boldsymbol{\mu} = \boldsymbol{0}$ and scale parameter $\lambda > 0$ from Appendix A:
$$f_{\mathbf{X}}(\mathbf{x}) =
\frac{\Gamma\left(\frac{d+2}{2}\right)}{\pi^{(d+2)/2}}
\frac{\lambda}{\left(\|\mathbf{x}\|^2 + \lambda^2\right)^{(d+2)/2}}.$$ -/
def multivariateCauchyPDF (d : ℕ) (lam : ℝ) (x : EuclideanSpace ℝ (Fin (d + 1))) : ℝ :=
  (Real.Gamma (((d : ℝ) + 2) / 2) / Real.pi ^ (((d : ℝ) + 2) / 2)) *
    (lam / (‖x‖ ^ 2 + lam ^ 2) ^ (((d : ℝ) + 2) / 2))

/-- Definitional unfolding of `multivariateCauchyPDF`. -/
theorem multivariateCauchyPDF_def (d : ℕ) (lam : ℝ) (x : EuclideanSpace ℝ (Fin (d + 1))) :
    multivariateCauchyPDF d lam x =
      (Real.Gamma (((d : ℝ) + 2) / 2) / Real.pi ^ (((d : ℝ) + 2) / 2)) *
        (lam / (‖x‖ ^ 2 + lam ^ 2) ^ (((d : ℝ) + 2) / 2)) := by
  rfl

/-- Exact identification of `multivariateCauchyPDF d lam` with the $(d+1)$-dimensional Matérn
spectral density of smoothness $\nu = 1/2$ and scale $\lambda$. -/
theorem multivariateCauchyPDF_eq_maternSpectralDensity (d : ℕ) (lam : ℝ)
    (x : EuclideanSpace ℝ (Fin (d + 1))) :
    multivariateCauchyPDF d lam x = Real.maternSpectralDensity (d + 1) (1 / 2) lam x := by
  rw [multivariateCauchyPDF_def, Real.maternSpectralDensity_def]
  have hexp : (1 / 2 : ℝ) + ((d + 1 : ℕ) : ℝ) / 2 = ((d : ℝ) + 2) / 2 := by push_cast; ring
  have hpi : Real.pi ^ (((d + 1 : ℕ) : ℝ) / 2) * Real.Gamma (1 / 2) =
      Real.pi ^ (((d : ℝ) + 2) / 2) := by
    rw [Real.Gamma_one_half_eq, Real.sqrt_eq_rpow, ← Real.rpow_add Real.pi_pos]
    congr 1; push_cast; ring
  have hlam_pow : lam ^ (2 * (1 / 2 : ℝ)) = lam := by
    rw [show (2 : ℝ) * (1 / 2) = 1 by ring, Real.rpow_one]
  rw [hexp, hpi, hlam_pow, add_comm (lam ^ 2) (‖x‖ ^ 2)]

/-- Characteristic function / Fourier transform of the $(d+1)$-variate Cauchy PDF from Appendix
A: for $\lambda > 0$ and $\mathbf{w} \in \mathbb{R}^{d+1}$,
$$\int_{\mathbb{R}^{d+1}} e^{i \mathbf{w}^\intercal \mathbf{x}} f_{\mathbf{X}}(\mathbf{x})\,
\mathrm{d}\mathbf{x} = \exp(-\lambda \|\mathbf{w}\|).$$ -/
theorem integral_cexp_inner_mul_multivariateCauchyPDF (d : ℕ) {lam : ℝ} (hlam : 0 < lam)
    (w : EuclideanSpace ℝ (Fin (d + 1))) :
    ∫ x : EuclideanSpace ℝ (Fin (d + 1)),
        Complex.exp ((⟪w, x⟫ : ℂ) * Complex.I) * (multivariateCauchyPDF d lam x : ℂ) =
      (Real.exp (-lam * ‖w‖) : ℂ) := by
  have h := Real.integral_cexp_inner_mul_maternSpectralDensity_euclideanSpace (d + 1)
    (by norm_num : (0 : ℝ) < 1 / 2) hlam w
  rw [Real.maternCorrelation_one_half hlam w] at h
  rw [← h]
  refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
  dsimp only
  rw [multivariateCauchyPDF_eq_maternSpectralDensity d lam x, real_inner_comm]

/-! ### Section 3: Closed-form VDFAP CF, probability measure, and Cauchy limit -/

/-- Closed-form characteristic function
$\Phi^{(d)}_{\boldsymbol{N}}(\boldsymbol{\omega}; u, \lambda)$ of the $d$-dimensional VDFAP
distribution $\mathrm{VDFAP}^{(d)}(u, \lambda)$:
$$\Phi^{(d)}_{\boldsymbol{N}}(\boldsymbol{\omega}; u, \lambda) =
\exp\left(-\lambda\left(\sqrt{\|\boldsymbol{\omega}\|^2 + |u|^2} - |u|\right)\right).$$ -/
def vdfapCF (d : ℕ) (u lam : ℝ) (ω : EuclideanSpace ℝ (Fin d)) : ℝ :=
  Real.exp (-lam * (Real.sqrt (‖ω‖ ^ 2 + |u| ^ 2) - |u|))

/-- Definitional unfolding of `vdfapCF`. -/
theorem vdfapCF_def (d : ℕ) (u lam : ℝ) (ω : EuclideanSpace ℝ (Fin d)) :
    vdfapCF d u lam ω = Real.exp (-lam * (Real.sqrt (‖ω‖ ^ 2 + |u| ^ 2) - |u|)) := by
  rfl

/-- `vdfapCF` depends on the drift parameter $u$ only through $|u|$. -/
@[simp, grind =]
theorem vdfapCF_abs_left (d : ℕ) (u lam : ℝ) (ω : EuclideanSpace ℝ (Fin d)) :
    vdfapCF d |u| lam ω = vdfapCF d u lam ω := by
  simp [vdfapCF_def]

/-- Sign invariance of `vdfapCF` in the drift parameter $u$. -/
@[simp, grind =]
theorem vdfapCF_neg_left (d : ℕ) (u lam : ℝ) (ω : EuclideanSpace ℝ (Fin d)) :
    vdfapCF d (-u) lam ω = vdfapCF d u lam ω := by
  simp [vdfapCF_def]

/-- At the origin $\boldsymbol{\omega} = \boldsymbol{0}$, the VDFAP characteristic function equals
$1$. -/
@[simp, grind =]
theorem vdfapCF_zero (d : ℕ) (u lam : ℝ) :
    vdfapCF d u lam 0 = 1 := by
  simp [vdfapCF_def, Real.sqrt_sq_eq_abs]

/-- Strict positivity of `vdfapCF d u lam ω`. -/
theorem vdfapCF_pos (d : ℕ) (u lam : ℝ) (ω : EuclideanSpace ℝ (Fin d)) :
    0 < vdfapCF d u lam ω :=
  Real.exp_pos _

/-- For $\lambda \ge 0$, `vdfapCF d u lam ω ≤ 1`. -/
theorem vdfapCF_le_one (d : ℕ) (u : ℝ) {lam : ℝ} (hlam : 0 ≤ lam)
    (ω : EuclideanSpace ℝ (Fin d)) :
    vdfapCF d u lam ω ≤ 1 := by
  rw [vdfapCF_def, Real.exp_le_one_iff]
  have hle : |u| ≤ Real.sqrt (‖ω‖ ^ 2 + |u| ^ 2) := by
    conv_lhs => rw [← Real.sqrt_sq (abs_nonneg u)]
    exact Real.sqrt_le_sqrt (by linarith [sq_nonneg ‖ω‖])
  nlinarith

/-- Radial symmetry (isotropy) of `vdfapCF`: frequency vectors with equal Euclidean norm have equal
characteristic function values. -/
theorem vdfapCF_eq_of_norm_eq (d : ℕ) (u lam : ℝ)
    {ω₁ ω₂ : EuclideanSpace ℝ (Fin d)} (h : ‖ω₁‖ = ‖ω₂‖) :
    vdfapCF d u lam ω₁ = vdfapCF d u lam ω₂ := by
  simp [vdfapCF_def, h]

/-- Evenness of `vdfapCF`: $\Phi^{(d)}_{\boldsymbol{N}}(-\boldsymbol{\omega}) =
\Phi^{(d)}_{\boldsymbol{N}}(\boldsymbol{\omega})$. -/
@[simp, grind =]
theorem vdfapCF_neg (d : ℕ) (u lam : ℝ) (ω : EuclideanSpace ℝ (Fin d)) :
    vdfapCF d u lam (-ω) = vdfapCF d u lam ω :=
  vdfapCF_eq_of_norm_eq d u lam (norm_neg ω)

/-- Appendix A Fubini reduction and Section 3
closed-form VDFAP characteristic function: for $u \ne 0$,
$\lambda > 0$, and $\boldsymbol{\omega} \in \mathbb{R}^d$,
$$\int_{\mathbb{R}^d} e^{i\boldsymbol{\omega}^\intercal \boldsymbol{n}}
f^{(d)}_{\boldsymbol{N}}(\boldsymbol{n})\,\mathrm{d}\boldsymbol{n} =
\exp\left(-\lambda\left(\sqrt{\|\boldsymbol{\omega}\|^2 + |u|^2} - |u|\right)\right).$$ -/
theorem integral_cexp_inner_mul_vdfapDensity (d : ℕ) {u lam : ℝ} (hu : u ≠ 0) (hlam : 0 < lam)
    (ω : EuclideanSpace ℝ (Fin d)) :
    ∫ n : EuclideanSpace ℝ (Fin d),
        Complex.exp ((⟪ω, n⟫ : ℂ) * Complex.I) * (vdfapDensity d u lam n : ℂ) =
      (vdfapCF d u lam ω : ℂ) := by
  let e : EuclideanSpace ℝ (Fin d) × ℝ ≃ᵐ EuclideanSpace ℝ (Fin (d + 1)) :=
    (MeasurableEquiv.toLp 2 (EuclideanSpace ℝ (Fin d) × ℝ)).trans
      (euclideanSpaceSuccEquiv d).symm.toHomeomorph.toMeasurableEquiv
  have he_apply (p : EuclideanSpace ℝ (Fin d) × ℝ) :
      e p = (euclideanSpaceSuccEquiv d).symm (WithLp.toLp 2 p) := rfl
  have he_mp : MeasurePreserving e (volume.prod volume) volume :=
    (measurePreserving_euclideanSpaceSuccEquiv_symm d).comp
      (WithLp.volume_preserving_toLp (EuclideanSpace ℝ (Fin d)) ℝ)
  let w : EuclideanSpace ℝ (Fin (d + 1)) := e (ω, |u|)
  have hw_norm : ‖w‖ = Real.sqrt (‖ω‖ ^ 2 + |u| ^ 2) := by
    dsimp only [w]
    rw [he_apply, (euclideanSpaceSuccEquiv d).symm.norm_map,
      ← Real.sqrt_sq (norm_nonneg (WithLp.toLp 2 (ω, |u|))),
      WithLp.prod_norm_sq_eq_of_L2, Real.norm_eq_abs, sq_abs]
    rfl
  have he_norm_sq (p : EuclideanSpace ℝ (Fin d) × ℝ) :
      ‖e p‖ ^ 2 = ‖p.1‖ ^ 2 + p.2 ^ 2 := by
    rw [he_apply, (euclideanSpaceSuccEquiv d).symm.norm_map, WithLp.prod_norm_sq_eq_of_L2,
      Real.norm_eq_abs, sq_abs]
    rfl
  have he_inner (p : EuclideanSpace ℝ (Fin d) × ℝ) :
      ⟪w, e p⟫ = ⟪ω, p.1⟫ + |u| * p.2 := by
    dsimp only [w]
    rw [he_apply, he_apply, (euclideanSpaceSuccEquiv d).symm.inner_map_map,
      WithLp.prod_inner_apply, Real.inner_apply]
  let G : EuclideanSpace ℝ (Fin (d + 1)) → ℂ := fun x ↦
    ((Real.exp (lam * |u|) : ℝ) : ℂ) *
      (Complex.exp ((⟪w, x⟫ : ℂ) * Complex.I) * (multivariateCauchyPDF d lam x : ℂ))
  have hG_int : Integrable G volume := by
    have hM_int : Integrable (multivariateCauchyPDF d lam) volume := by
      rw [funext (multivariateCauchyPDF_eq_maternSpectralDensity d lam)]
      simpa [finrank_euclideanSpace_fin] using
        Real.integrable_maternSpectralDensity (E := EuclideanSpace ℝ (Fin (d + 1)))
          (by norm_num : (0 : ℝ) < 1 / 2) hlam
    have hprod_int : Integrable
        (fun x : EuclideanSpace ℝ (Fin (d + 1)) ↦
          Complex.exp ((⟪w, x⟫ : ℂ) * Complex.I) * (multivariateCauchyPDF d lam x : ℂ)) volume := by
      refine hM_int.norm.mono' ?_ (Eventually.of_forall fun x ↦ ?_)
      · exact (Complex.continuous_exp.comp
          ((Complex.continuous_ofReal.comp
            (continuous_const.inner continuous_id)).mul continuous_const)).aestronglyMeasurable.mul
          (Complex.continuous_ofReal.comp_aestronglyMeasurable hM_int.aestronglyMeasurable)
      · rw [norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul, Complex.norm_real]
    exact hprod_int.const_mul _
  have hGe_int : Integrable (G ∘ e) (volume.prod volume) :=
    (he_mp.integrable_comp_emb e.measurableEmbedding).mpr hG_int
  have hGe_apply (n : EuclideanSpace ℝ (Fin d)) (n_tilde : ℝ) :
      G (e (n, n_tilde)) =
        Complex.exp ((⟪ω, n⟫ : ℂ) * Complex.I) *
          (((Real.Gamma (((d : ℝ) + 2) / 2) / Real.pi ^ (((d : ℝ) + 2) / 2) *
              lam * Real.exp (lam * |u|) : ℝ) : ℂ) *
            ((((‖n‖ ^ 2 + n_tilde ^ 2 + lam ^ 2) ^ (-(((d : ℝ) + 2) / 2)) : ℝ) : ℂ) *
              Complex.exp ((|u| * n_tilde : ℝ) * Complex.I))) := by
    dsimp only [G]
    rw [he_inner (n, n_tilde), multivariateCauchyPDF_def, he_norm_sq (n, n_tilde),
      Complex.ofReal_add, add_mul, Complex.exp_add,
      Real.rpow_neg (by positivity : 0 ≤ ‖n‖ ^ 2 + n_tilde ^ 2 + lam ^ 2),
      div_eq_mul_inv lam]
    push_cast
    ring
  calc
    (∫ n : EuclideanSpace ℝ (Fin d),
        Complex.exp ((⟪ω, n⟫ : ℂ) * Complex.I) * (vdfapDensity d u lam n : ℂ))
        = ∫ n : EuclideanSpace ℝ (Fin d), ∫ n_tilde : ℝ, G (e (n, n_tilde)) := by
          refine integral_congr_ae (Eventually.of_forall fun n ↦ ?_)
          dsimp only
          rw [vdfapDensity_eq_fourier_integral d hu hlam n, ← integral_const_mul,
            ← integral_const_mul]
          exact integral_congr_ae (Eventually.of_forall fun n_tilde ↦ (hGe_apply n n_tilde).symm)
    _ = ∫ p : EuclideanSpace ℝ (Fin d) × ℝ, G (e p) ∂(volume.prod volume) :=
          (integral_prod (G ∘ e) hGe_int).symm
    _ = ∫ x : EuclideanSpace ℝ (Fin (d + 1)), G x :=
          he_mp.integral_comp e.measurableEmbedding G
    _ = ((Real.exp (lam * |u|) : ℝ) : ℂ) *
          ∫ x : EuclideanSpace ℝ (Fin (d + 1)),
            Complex.exp ((⟪w, x⟫ : ℂ) * Complex.I) * (multivariateCauchyPDF d lam x : ℂ) :=
          integral_const_mul _ _
    _ = (vdfapCF d u lam ω : ℂ) := by
          rw [integral_cexp_inner_mul_multivariateCauchyPDF d hlam w, ← Complex.ofReal_mul,
            ← Real.exp_add, vdfapCF_def, hw_norm]
          congr 2
          ring

/-- Characteristic function `MeasureTheory.charFun` of `vdfapMeasure d u lam`: for $u \ne 0$,
$\lambda > 0$, and
$\boldsymbol{\omega} \in \mathbb{R}^d$,
$$\mathrm{charFun}(\mathrm{vdfapMeasure}(d, u, \lambda))(\boldsymbol{\omega}) =
\Phi^{(d)}_{\boldsymbol{N}}(\boldsymbol{\omega}; u, \lambda).$$ -/
theorem charFun_vdfapMeasure (d : ℕ) {u lam : ℝ} (hu : u ≠ 0) (hlam : 0 < lam)
    (ω : EuclideanSpace ℝ (Fin d)) :
    charFun (vdfapMeasure d u lam) ω = (vdfapCF d u lam ω : ℂ) := by
  rw [charFun_apply, integral_vdfapMeasure d hu hlam,
    ← integral_cexp_inner_mul_vdfapDensity d hu hlam ω]
  refine integral_congr_ae (Eventually.of_forall fun n ↦ ?_)
  dsimp only
  rw [Complex.real_smul, real_inner_comm, mul_comm]

/-- The $d$-dimensional VDFAP density integrates to $1$ over $\mathbb{R}^d$ for $u \ne 0$ and
$\lambda > 0$. -/
@[simp]
theorem integral_vdfapDensity_eq_one (d : ℕ) {u lam : ℝ} (hu : u ≠ 0) (hlam : 0 < lam) :
    ∫ n : EuclideanSpace ℝ (Fin d), vdfapDensity d u lam n = 1 := by
  have h0 := integral_cexp_inner_mul_vdfapDensity d hu hlam 0
  simp only [inner_zero_left, Complex.ofReal_zero, zero_mul, Complex.exp_zero, one_mul,
    vdfapCF_zero, Complex.ofReal_one, integral_complex_ofReal] at h0
  exact Complex.ofReal_injective h0

/-- For $u \ne 0$ and $\lambda > 0$, `vdfapDensity d u lam` is a canonical Lebesgue probability
density `InformationTheory.IsProbabilityDensity`. -/
theorem isProbabilityDensity_vdfapDensity (d : ℕ) {u lam : ℝ} (hu : u ≠ 0) (hlam : 0 < lam) :
    InformationTheory.IsProbabilityDensity (vdfapDensity d u lam) :=
  ⟨vdfapDensity_nonneg d hu hlam, integrable_vdfapDensity d hu hlam,
    integral_vdfapDensity_eq_one d hu hlam⟩

/-- For $u \ne 0$ and $\lambda > 0$, `vdfapMeasure d u lam` is a probability measure on
`EuclideanSpace ℝ (Fin d)`. -/
theorem isProbabilityMeasure_vdfapMeasure (d : ℕ) {u lam : ℝ} (hu : u ≠ 0) (hlam : 0 < lam) :
    IsProbabilityMeasure (vdfapMeasure d u lam) := by
  rw [vdfapMeasure_def]
  exact (isProbabilityDensity_vdfapDensity d hu hlam).isProbabilityMeasure_withDensity

/-- Every finite-order moment of `vdfapMeasure d u lam` belongs to $L^k$ (`MemLp id k`) for
$u \ne 0$ and $\lambda > 0$. -/
theorem memLp_id_nat_vdfapMeasure (d k : ℕ) {u lam : ℝ} (hu : u ≠ 0) (hlam : 0 < lam) :
    MemLp (id : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) k
      (vdfapMeasure d u lam) := by
  have := isProbabilityMeasure_vdfapMeasure d hu hlam
  rcases eq_zero_or_pos k with rfl | hk
  · simp [aestronglyMeasurable_id]
  · have hq0 : (k : ℝ≥0∞) ≠ 0 := Nat.cast_ne_zero.mpr hk.ne'
    have hqtop : (k : ℝ≥0∞) ≠ ∞ := ENNReal.natCast_ne_top k
    have hint : Integrable (fun n : EuclideanSpace ℝ (Fin d) ↦ ‖n‖ ^ k) (vdfapMeasure d u lam) := by
      rw [vdfapMeasure_def,
        integrable_withDensity_iff_integrable_smul'
          (measurable_vdfapDensity d hu hlam).ennreal_ofReal
          (Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top)]
      refine (integrable_norm_pow_mul_vdfapDensity d k hu hlam).congr
        (Eventually.of_forall fun n ↦ ?_)
      dsimp only
      rw [ENNReal.toReal_ofReal (vdfapDensity_nonneg d hu hlam n), smul_eq_mul, mul_comm]
    rw [← memLp_norm_rpow_iff (q := (k : ℝ≥0∞)) aestronglyMeasurable_id hq0 hqtop,
      ENNReal.div_self hq0 hqtop, ENNReal.toReal_natCast, memLp_one_iff_integrable]
    simpa only [id_eq, Real.rpow_natCast] using hint

/-- `id : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)` is square-integrable (`MemLp id 2`)
under `vdfapMeasure d u lam` for $u \ne 0$ and $\lambda > 0$. -/
theorem memLp_id_vdfapMeasure (d : ℕ) {u lam : ℝ} (hu : u ≠ 0) (hlam : 0 < lam) :
    MemLp (id : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) 2
      (vdfapMeasure d u lam) := by
  simpa using memLp_id_nat_vdfapMeasure d 2 hu hlam

/-- Zero-drift Cauchy characteristic function limit:
$$\lim_{u \to 0} \Phi^{(d)}_{\boldsymbol{N}}(\boldsymbol{\omega}; u, \lambda) =
\exp(-\lambda \|\boldsymbol{\omega}\|).$$ -/
theorem tendsto_vdfapCF_zero_drift (d : ℕ) (lam : ℝ) (ω : EuclideanSpace ℝ (Fin d)) :
    Tendsto (fun u : ℝ ↦ vdfapCF d u lam ω) (𝓝 0) (𝓝 (Real.exp (-lam * ‖ω‖))) := by
  have hcont : Continuous (fun u : ℝ ↦ vdfapCF d u lam ω) := by
    have hfun : (fun u : ℝ ↦ vdfapCF d u lam ω) =
        fun u ↦ Real.exp (-lam * (Real.sqrt (‖ω‖ ^ 2 + |u| ^ 2) - |u|)) :=
      funext fun u ↦ vdfapCF_def d u lam ω
    rw [hfun]
    fun_prop
  have h0 : vdfapCF d 0 lam ω = Real.exp (-lam * ‖ω‖) := by
    simp [vdfapCF_def, Real.sqrt_sq (norm_nonneg ω)]
  simpa [h0] using hcont.tendsto 0

/-- Right-hand $|u| \to 0^+$ form of the Cauchy characteristic function limit. -/
theorem tendsto_vdfapCF_abs_zero_drift (d : ℕ) (lam : ℝ) (ω : EuclideanSpace ℝ (Fin d)) :
    Tendsto (fun s : ℝ ↦ vdfapCF d s lam ω) (𝓝[>] 0) (𝓝 (Real.exp (-lam * ‖ω‖))) :=
  (tendsto_vdfapCF_zero_drift d lam ω).mono_left nhdsWithin_le_nhds

/-- Punctured zero-drift limit $u \to 0, u \ne 0$ of `vdfapCF`. -/
theorem tendsto_vdfapCF_punctured_zero_drift (d : ℕ) (lam : ℝ) (ω : EuclideanSpace ℝ (Fin d)) :
    Tendsto (fun u : ℝ ↦ vdfapCF d u lam ω) (𝓝[≠] 0) (𝓝 (Real.exp (-lam * ‖ω‖))) :=
  (tendsto_vdfapCF_zero_drift d lam ω).mono_left nhdsWithin_le_nhds

/-- Physical one-sided limit $u \to 0^-$ ($u < 0$) of `vdfapCF`. -/
theorem tendsto_vdfapCF_neg_zero_drift (d : ℕ) (lam : ℝ) (ω : EuclideanSpace ℝ (Fin d)) :
    Tendsto (fun u : ℝ ↦ vdfapCF d u lam ω) (𝓝[<] 0) (𝓝 (Real.exp (-lam * ‖ω‖))) :=
  (tendsto_vdfapCF_zero_drift d lam ω).mono_left nhdsWithin_le_nhds

/-- Pullback limit $\lim_{|u| \to 0^+} \Phi^{(d)}_{\boldsymbol{N}}(\boldsymbol{\omega}; u, \lambda)
= \exp(-\lambda \|\boldsymbol{\omega}\|)$. -/
theorem tendsto_vdfapCF_comap_abs (d : ℕ) (lam : ℝ) (ω : EuclideanSpace ℝ (Fin d)) :
    Tendsto (fun u : ℝ ↦ vdfapCF d u lam ω) (Filter.comap abs (𝓝[>] 0))
      (𝓝 (Real.exp (-lam * ‖ω‖))) := by
  have hrew : (fun u : ℝ ↦ vdfapCF d u lam ω) = (fun s : ℝ ↦ vdfapCF d s lam ω) ∘ abs :=
    funext fun u ↦ (vdfapCF_abs_left d u lam ω).symm
  rw [hrew]
  exact (tendsto_vdfapCF_abs_zero_drift d lam ω).comp tendsto_comap

/-- Measure-level punctured zero-drift Cauchy limit: for
$\lambda > 0$, the characteristic function of `vdfapMeasure d u lam` converges to
$\exp(-\lambda \|\boldsymbol{\omega}\|)$ as $u \to 0$ with $u \ne 0$. -/
theorem tendsto_charFun_vdfapMeasure_punctured_zero_drift (d : ℕ) {lam : ℝ} (hlam : 0 < lam)
    (ω : EuclideanSpace ℝ (Fin d)) :
    Tendsto (fun u : ℝ ↦ charFun (vdfapMeasure d u lam) ω) (𝓝[≠] 0)
      (𝓝 ((Real.exp (-lam * ‖ω‖) : ℝ) : ℂ)) := by
  have hcf :
      Tendsto (fun u : ℝ ↦ (vdfapCF d u lam ω : ℂ)) (𝓝[≠] 0)
        (𝓝 ((Real.exp (-lam * ‖ω‖) : ℝ) : ℂ)) :=
    (Complex.continuous_ofReal.continuousAt.tendsto).comp
      (tendsto_vdfapCF_punctured_zero_drift d lam ω)
  refine hcf.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with u hu
  exact (charFun_vdfapMeasure d hu hlam ω).symm

/-- Physical one-sided ($u \to 0^-$) measure-level Cauchy limit:
for $\lambda > 0$, `charFun (vdfapMeasure d u lam) ω → exp (-lam * ‖ω‖)` along `𝓝[<] 0`. -/
theorem tendsto_charFun_vdfapMeasure_neg_zero_drift (d : ℕ) {lam : ℝ} (hlam : 0 < lam)
    (ω : EuclideanSpace ℝ (Fin d)) :
    Tendsto (fun u : ℝ ↦ charFun (vdfapMeasure d u lam) ω) (𝓝[<] 0)
      (𝓝 ((Real.exp (-lam * ‖ω‖) : ℝ) : ℂ)) :=
  (tendsto_charFun_vdfapMeasure_punctured_zero_drift d hlam ω).mono_left
    (nhdsWithin_mono 0 fun _ hx ↦ hx.ne)

end Papers.arxiv_2305_02706

end
