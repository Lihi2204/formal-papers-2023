module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Donatas Surgailis, "Scaling transition for
   singular linear random fields on $\mathbb{Z}^2$: spectral approach", arXiv:2301.02015,
   https://arxiv.org/abs/2301.02015. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv-2301.02015/README.md.
-/

public import Papers.arxiv_2301_02015.LindebergCLT
public import Papers.arxiv_2301_02015.OscillatoryIntegrals

import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Basic
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Independence
import Mathlib.Probability.Distributions.Gaussian.Real
import Mathlib.Probability.Independence.Basic
import Papers.arxiv_2301_02015.RadialIntegrability

/-!
# Spectral Gaussian Limit Random Fields, FBS Properties, and Dirichlet Scaling

Formalizes the spectral Gaussian random fields $V_{0,1/\rho}$, $V_{0,\rho}$, $V_{0,\mathrm{hyp}}$
(`\eqref{V0G}`, `\eqref{Vhyp}`), Fractional Brownian Sheet self-similarity and mutual FDD
distinctness (`\label{defFBS}`), independent sums of FBS fields (`\eqref{V0neg}`), and
Dirichlet scaling helpers.

## Main declarations
- `pairKernel1D`, `spectralFactor1D`, `spectralFactor2D`, `spectralKernel2D`,
  `isCovarianceKernel_spectralKernel2D`, `spectralGaussianLaw`,
  `isNontrivialRF_spectralGaussianLaw`.
- `spectralKernel2D_prod_even`, `spectralKernel2D_rpow_prod`, `spectralKernel2D_rpow_half_left`,
  `spectralKernel2D_rpow_half_right`, `spectralKernel2D_one`.
- `isNontrivialRF_fbs`, `isMultiSelfSimilar_fbs`, `not_eqFDD_fbs_of_ne`.
- `indepFun_fst_snd_prod`, `isGaussianProcess_prod_linearComb`, `integral_prod_linearComb`,
  `covariance_prod_linearComb`, `isNontrivialRF_prod_linearComb`.
- `integral_Icc_pi_rescale`, `integral_piBox_rescale`, `tendsto_dirichlet_pair_complex`,
  `tendsto_dirichlet_super_pair`, `norm_dirichlet_pair_le`, `norm_dirichlet_super_le`.

## Source correspondence
- `arxiv_surgailis_2023_01.tex`: `\eqref{V0G}`, `\eqref{Vss,Vmss}`,
  `\eqref{BHH}`, `\eqref{kappa}`, `\eqref{V0neg}`, `\eqref{Vhyp}`, Theorems 1–4.

## Formalization notes
- None.
-/

public section

namespace Papers.arxiv_2301_02015

open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal NNReal Topology ComplexConjugate Matrix

section SpectralKernel

/-- Complex spectral factor $\psi_x(u) := \frac{1 - e^{\mathrm{i} x u}}{\mathrm{i} u}$ for
$u \ne 0$, extended by $0$ at $u = 0$. -/
noncomputable def spectralFactor1D (x u : ℝ) : ℂ :=
  (1 - Complex.exp (Complex.I * (x : ℂ) * (u : ℂ))) / (Complex.I * (u : ℂ))

theorem spectralFactor1D_def (x u : ℝ) :
    spectralFactor1D x u =
      (1 - Complex.exp (Complex.I * (x : ℂ) * (u : ℂ))) / (Complex.I * (u : ℂ)) := by
  unfold spectralFactor1D; rfl

/-- Two-dimensional product spectral factor
$\psi_{\mathbf{x}}(\mathbf{u}) = \psi_{x_1}(u_1) \psi_{x_2}(u_2)$. -/
noncomputable def spectralFactor2D (x : PosQuad) (u : ℝ × ℝ) : ℂ :=
  spectralFactor1D x.1.1 u.1 * spectralFactor1D x.1.2 u.2

theorem spectralFactor2D_def (x : PosQuad) (u : ℝ × ℝ) :
    spectralFactor2D x u = spectralFactor1D x.1.1 u.1 * spectralFactor1D x.1.2 u.2 := by
  unfold spectralFactor2D; rfl

/-- 1D spectral pair kernel
$\frac{(1 - e^{\mathrm{i} x u})(1 - e^{-\mathrm{i} y u})}{u^2}$. -/
noncomputable def pairKernel1D (x y u : ℝ) : ℂ :=
  (1 - Complex.exp (Complex.I * (x : ℂ) * (u : ℂ))) *
    (1 - Complex.exp (-Complex.I * (y : ℂ) * (u : ℂ))) / ((u : ℂ) ^ 2)

theorem pairKernel1D_def (x y u : ℝ) :
    pairKernel1D x y u =
      (1 - Complex.exp (Complex.I * (x : ℂ) * (u : ℂ))) *
        (1 - Complex.exp (-Complex.I * (y : ℂ) * (u : ℂ))) / ((u : ℂ) ^ 2) := by
  unfold pairKernel1D; rfl

theorem pairKernel1D_eq_spectralFactor (x y u : ℝ) :
    pairKernel1D x y u = spectralFactor1D x u * starRingEnd ℂ (spectralFactor1D y u) := by
  by_cases hu : u = 0
  · subst hu; simp [pairKernel1D_def, spectralFactor1D_def]
  · simp only [pairKernel1D_def, spectralFactor1D_def, map_div₀, map_sub, map_one, map_mul,
      Complex.conj_I, Complex.conj_ofReal, ← Complex.exp_conj, neg_mul]
    rw [div_mul_div_comm]
    congr 1
    have hI2 : Complex.I * (-Complex.I) = (1 : ℂ) := by
      rw [mul_neg, Complex.I_mul_I, neg_neg]
    calc (u : ℂ) ^ 2 = (Complex.I * (-Complex.I)) * (u : ℂ) ^ 2 := by rw [hI2, one_mul]
      _ = (Complex.I * (u : ℂ)) * -(Complex.I * (u : ℂ)) := by ring

theorem pairKernel1D_neg (x y u : ℝ) :
    pairKernel1D x y (-u) = starRingEnd ℂ (pairKernel1D x y u) := by
  simp only [pairKernel1D_def, map_div₀, map_mul, map_sub, map_one, map_pow, map_neg,
    ← Complex.exp_conj, Complex.conj_I, Complex.conj_ofReal, Complex.ofReal_neg]
  congr 1
  · congr 1
    · congr 2; ring
    · congr 2; ring
  · ring

theorem normSq_spectralFactor1D (x u : ℝ) :
    ‖spectralFactor1D x u‖ ^ 2 =
      Complex.normSq ((1 - Complex.exp (Complex.I * (x : ℂ) * (u : ℂ))) / (u : ℂ)) := by
  by_cases hu : u = 0
  · subst hu; simp [spectralFactor1D_def]
  · simp only [spectralFactor1D_def, ← Complex.normSq_eq_norm_sq, map_div₀, map_mul,
      Complex.normSq_I, Complex.normSq_ofReal, one_mul]

theorem normSq_spectralFactor1D_le (x : ℝ) :
    ∃ C > 0, ∀ u : ℝ, ‖spectralFactor1D x u‖ ^ 2 ≤ C * (1 + u ^ 2)⁻¹ := by
  refine ⟨max (2 * x ^ 2) 8, by positivity, fun u ↦ ?_⟩
  by_cases hu : u = 0
  · subst hu; simp [spectralFactor1D_def]
  have h1 : ‖1 - Complex.exp (Complex.I * (x : ℂ) * (u : ℂ))‖ ≤ |x| * |u| := by
    have hexp : Complex.I * (x : ℂ) * (u : ℂ) = Complex.I * ((x * u : ℝ) : ℂ) := by
      push_cast; ring
    rw [hexp]
    have hnorm := Real.norm_exp_I_mul_ofReal_sub_one_le (x := x * u)
    rw [norm_sub_rev] at hnorm
    exact hnorm.trans_eq (by rw [Real.norm_eq_abs, abs_mul])
  have h2 : ‖1 - Complex.exp (Complex.I * (x : ℂ) * (u : ℂ))‖ ≤ 2 := by
    calc ‖1 - Complex.exp (Complex.I * (x : ℂ) * (u : ℂ))‖
        ≤ ‖(1 : ℂ)‖ + ‖Complex.exp (Complex.I * (x : ℂ) * (u : ℂ))‖ := norm_sub_le _ _
      _ = 2 := by rw [norm_one, Complex.norm_exp]; simp; norm_num
  have hnorm_fac : ‖spectralFactor1D x u‖ =
      ‖1 - Complex.exp (Complex.I * (x : ℂ) * (u : ℂ))‖ / |u| := by
    rw [spectralFactor1D_def, norm_div, norm_mul, Complex.norm_I, one_mul, Complex.norm_real,
      Real.norm_eq_abs]
  rcases le_or_gt |u| 1 with hu1 | hu1
  · have hle : ‖spectralFactor1D x u‖ ^ 2 ≤ x ^ 2 := by
      rw [hnorm_fac, div_pow, div_le_iff₀ (sq_pos_of_pos (abs_pos.mpr hu)), sq_abs]
      calc ‖1 - Complex.exp (Complex.I * (x : ℂ) * (u : ℂ))‖ ^ 2
          ≤ (|x| * |u|) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) h1 2
        _ = x ^ 2 * u ^ 2 := by rw [mul_pow, sq_abs, sq_abs]
    have h1u : 1 + u ^ 2 ≤ 2 := by
      have hsq : u ^ 2 ≤ 1 := by
        rw [← sq_abs]
        nlinarith [abs_nonneg u]
      linarith
    calc ‖spectralFactor1D x u‖ ^ 2 ≤ x ^ 2 := hle
      _ = (2 * x ^ 2) * 2⁻¹ := by ring
      _ ≤ max (2 * x ^ 2) 8 * (1 + u ^ 2)⁻¹ :=
          mul_le_mul (le_max_left _ _) (inv_anti₀ (by positivity) h1u)
            (by positivity) (by positivity)
  · have hsq_pos : 0 < u ^ 2 := by
      rw [← sq_abs]
      exact sq_pos_of_pos (lt_trans zero_lt_one hu1)
    have hle : ‖spectralFactor1D x u‖ ^ 2 ≤ 4 / u ^ 2 := by
      rw [hnorm_fac, div_pow, sq_abs]
      exact div_le_div_of_nonneg_right
        ((pow_le_pow_left₀ (norm_nonneg _) h2 2).trans_eq (by norm_num)) hsq_pos.le
    have h1u : 1 + u ^ 2 ≤ 2 * u ^ 2 := by
      have : 1 ≤ u ^ 2 := by nlinarith [sq_abs u]
      linarith
    calc ‖spectralFactor1D x u‖ ^ 2 ≤ 4 / u ^ 2 := hle
      _ = 8 * (2 * u ^ 2)⁻¹ := by field_simp [hsq_pos.ne']; norm_num
      _ ≤ max (2 * x ^ 2) 8 * (1 + u ^ 2)⁻¹ :=
          mul_le_mul (le_max_right _ _) (inv_anti₀ (by positivity) h1u)
            (by positivity) (by positivity)

theorem norm_pairKernel1D_le (x y : ℝ) :
    ∃ C > 0, ∀ u : ℝ, ‖pairKernel1D x y u‖ ≤ C * (1 + u ^ 2)⁻¹ := by
  obtain ⟨Cx, _, hbx⟩ := normSq_spectralFactor1D_le x
  obtain ⟨Cy, _, hby⟩ := normSq_spectralFactor1D_le y
  refine ⟨(Cx + Cy) / 2, by positivity, fun u ↦ ?_⟩
  rw [pairKernel1D_eq_spectralFactor, norm_mul, RCLike.norm_conj]
  have ham : ‖spectralFactor1D x u‖ * ‖spectralFactor1D y u‖ ≤
      (‖spectralFactor1D x u‖ ^ 2 + ‖spectralFactor1D y u‖ ^ 2) / 2 := by
    nlinarith [sq_nonneg (‖spectralFactor1D x u‖ - ‖spectralFactor1D y u‖)]
  exact ham.trans (by linarith [hbx u, hby u])

private lemma measurable_pairKernel1D (x y : ℝ) : Measurable (pairKernel1D x y) := by
  have h : pairKernel1D x y = fun u : ℝ ↦
      (1 - Complex.exp (Complex.I * (x : ℂ) * (u : ℂ))) *
        (1 - Complex.exp (-Complex.I * (y : ℂ) * (u : ℂ))) / ((u : ℂ) ^ 2) :=
    funext (pairKernel1D_def x y)
  rw [h]; fun_prop

private lemma aestronglyMeasurable_of_mul_one_add_sq_inv {g : ℝ → ℝ}
    (hg_int : Integrable (fun u : ℝ ↦ (1 + u ^ 2)⁻¹ * g u) volume) :
    AEStronglyMeasurable g volume := by
  have hcont : Continuous fun u : ℝ ↦ 1 + u ^ 2 := by fun_prop
  have hm := hcont.aestronglyMeasurable.mul hg_int.aestronglyMeasurable
  refine hm.congr (.of_forall fun u ↦ ?_)
  have hpos : (1 + u ^ 2 : ℝ) ≠ 0 := by positivity
  dsimp only [Pi.mul_apply]
  rw [mul_inv_cancel_left₀ hpos]

private lemma integrable_pairKernel1D_re_mul {g : ℝ → ℝ}
    (hg_int : Integrable (fun u : ℝ ↦ (1 + u ^ 2)⁻¹ * g u) volume) (x y : ℝ) :
    Integrable (fun u : ℝ ↦ (pairKernel1D x y u).re * g u) volume := by
  obtain ⟨C, hC, hb⟩ := norm_pairKernel1D_le x y
  have hm : AEStronglyMeasurable (fun u : ℝ ↦ (pairKernel1D x y u).re * g u) volume :=
    (Complex.continuous_re.measurable.comp (measurable_pairKernel1D x y)).aestronglyMeasurable.mul
      (aestronglyMeasurable_of_mul_one_add_sq_inv hg_int)
  refine (hg_int.norm.const_mul C).mono' hm (.of_forall fun u ↦ ?_)
  rw [Real.norm_eq_abs, abs_mul, Real.norm_eq_abs, abs_mul,
    abs_of_pos (by positivity : 0 < (1 + u ^ 2)⁻¹)]
  have hre := (Complex.abs_re_le_norm (pairKernel1D x y u)).trans (hb u)
  calc |(pairKernel1D x y u).re| * |g u|
      ≤ (C * (1 + u ^ 2)⁻¹) * |g u| := mul_le_mul_of_nonneg_right hre (abs_nonneg _)
    _ = C * ((1 + u ^ 2)⁻¹ * |g u|) := by ring

private lemma integrable_pairKernel1D_im_mul {g : ℝ → ℝ}
    (hg_int : Integrable (fun u : ℝ ↦ (1 + u ^ 2)⁻¹ * g u) volume) (x y : ℝ) :
    Integrable (fun u : ℝ ↦ (pairKernel1D x y u).im * g u) volume := by
  obtain ⟨C, hC, hb⟩ := norm_pairKernel1D_le x y
  have hm : AEStronglyMeasurable (fun u : ℝ ↦ (pairKernel1D x y u).im * g u) volume :=
    (Complex.continuous_im.measurable.comp (measurable_pairKernel1D x y)).aestronglyMeasurable.mul
      (aestronglyMeasurable_of_mul_one_add_sq_inv hg_int)
  refine (hg_int.norm.const_mul C).mono' hm (.of_forall fun u ↦ ?_)
  rw [Real.norm_eq_abs, abs_mul, Real.norm_eq_abs, abs_mul,
    abs_of_pos (by positivity : 0 < (1 + u ^ 2)⁻¹)]
  have him := (Complex.abs_im_le_norm (pairKernel1D x y u)).trans (hb u)
  calc |(pairKernel1D x y u).im| * |g u|
      ≤ (C * (1 + u ^ 2)⁻¹) * |g u| := mul_le_mul_of_nonneg_right him (abs_nonneg _)
    _ = C * ((1 + u ^ 2)⁻¹ * |g u|) := by ring

theorem integral_pairKernel1D_im_mul_even {g : ℝ → ℝ} (hg_even : ∀ u, g (-u) = g u)
    (hg_int : Integrable (fun u : ℝ ↦ (1 + u ^ 2)⁻¹ * g u) volume) (x y : ℝ) :
    ∫ u : ℝ, (pairKernel1D x y u).im * g u = 0 := by
  have _ := integrable_pairKernel1D_im_mul hg_int x y
  let h : ℝ → ℝ := fun u ↦ (pairKernel1D x y u).im * g u
  have hodd : ∀ u : ℝ, h (-u) = -h u := fun u ↦ by
    dsimp only [h]
    rw [pairKernel1D_neg, Complex.conj_im, hg_even u, neg_mul]
  have hcomp : ∫ u : ℝ, h (-u) = ∫ u : ℝ, h u := by
    simpa [div_neg, div_one] using Measure.integral_comp_div h (-1 : ℝ)
  have hneg : ∫ u : ℝ, h (-u) = -∫ u : ℝ, h u := by
    simp_rw [hodd, integral_neg]
  change ∫ u : ℝ, h u = 0
  linarith

/-- Two-dimensional spectral covariance kernel associated to a weight $g \ge 0$ on $\mathbb{R}^2$:
$K_g(\mathbf{x}, \mathbf{y}) = \int_{\mathbb{R}^2} \mathrm{Re}(\psi_{\mathbf{x}}(\mathbf{u})
\overline{\psi_{\mathbf{y}}(\mathbf{u})}) g(\mathbf{u}) \, \mathrm{d}\mathbf{u}$. -/
noncomputable def spectralKernel2D (g : ℝ × ℝ → ℝ) (x y : PosQuad) : ℝ :=
  ∫ u : ℝ × ℝ, (pairKernel1D x.1.1 y.1.1 u.1 * pairKernel1D x.1.2 y.1.2 u.2).re * g u

theorem spectralKernel2D_def (g : ℝ × ℝ → ℝ) (x y : PosQuad) :
    spectralKernel2D g x y =
      ∫ u : ℝ × ℝ, (pairKernel1D x.1.1 y.1.1 u.1 * pairKernel1D x.1.2 y.1.2 u.2).re * g u := by
  unfold spectralKernel2D
  rfl

private lemma pairKernel1D_prod_eq_spectralFactor2D (x y : PosQuad) (u : ℝ × ℝ) :
    pairKernel1D x.1.1 y.1.1 u.1 * pairKernel1D x.1.2 y.1.2 u.2 =
      spectralFactor2D x u * starRingEnd ℂ (spectralFactor2D y u) := by
  rw [pairKernel1D_eq_spectralFactor, pairKernel1D_eq_spectralFactor,
    spectralFactor2D_def, spectralFactor2D_def, map_mul]
  ring

theorem norm_pairKernel2D_le (x y : PosQuad) :
    ∃ C > 0, ∀ u : ℝ × ℝ,
      ‖pairKernel1D x.1.1 y.1.1 u.1 * pairKernel1D x.1.2 y.1.2 u.2‖ ≤
        C * ((1 + u.1 ^ 2)⁻¹ * (1 + u.2 ^ 2)⁻¹) := by
  obtain ⟨C₁, hC₁, h1⟩ := norm_pairKernel1D_le x.1.1 y.1.1
  obtain ⟨C₂, hC₂, h2⟩ := norm_pairKernel1D_le x.1.2 y.1.2
  refine ⟨C₁ * C₂, mul_pos hC₁ hC₂, fun u ↦ ?_⟩
  calc ‖pairKernel1D x.1.1 y.1.1 u.1 * pairKernel1D x.1.2 y.1.2 u.2‖
      = ‖pairKernel1D x.1.1 y.1.1 u.1‖ * ‖pairKernel1D x.1.2 y.1.2 u.2‖ := norm_mul _ _
    _ ≤ (C₁ * (1 + u.1 ^ 2)⁻¹) * (C₂ * (1 + u.2 ^ 2)⁻¹) :=
        mul_le_mul (h1 u.1) (h2 u.2) (norm_nonneg _) (by positivity)
    _ = C₁ * C₂ * ((1 + u.1 ^ 2)⁻¹ * (1 + u.2 ^ 2)⁻¹) := by ring

theorem integrable_spectralKernel2D_integrand {g : ℝ × ℝ → ℝ}
    (hg_int : Integrable (fun u : ℝ × ℝ ↦ (1 + u.1 ^ 2)⁻¹ * (1 + u.2 ^ 2)⁻¹ * g u) volume)
    (x y : PosQuad) :
    Integrable
      (fun u : ℝ × ℝ ↦
        (pairKernel1D x.1.1 y.1.1 u.1 * pairKernel1D x.1.2 y.1.2 u.2).re * g u) volume := by
  obtain ⟨C, _, hb⟩ := norm_pairKernel2D_le x y
  have hg_meas : AEStronglyMeasurable g volume := by
    have hcont : Continuous fun u : ℝ × ℝ ↦ (1 + u.1 ^ 2) * (1 + u.2 ^ 2) := by fun_prop
    have hm := hcont.aestronglyMeasurable.mul hg_int.aestronglyMeasurable
    refine hm.congr (.of_forall fun u ↦ ?_)
    have h1 : (1 + u.1 ^ 2 : ℝ) ≠ 0 := by positivity
    have h2 : (1 + u.2 ^ 2 : ℝ) ≠ 0 := by positivity
    dsimp only [Pi.mul_apply]
    field_simp [h1, h2]
  have hm_ker : Measurable
      (fun u : ℝ × ℝ ↦ (pairKernel1D x.1.1 y.1.1 u.1 * pairKernel1D x.1.2 y.1.2 u.2).re) :=
    Complex.continuous_re.measurable.comp
      (((measurable_pairKernel1D x.1.1 y.1.1).comp measurable_fst).mul
        ((measurable_pairKernel1D x.1.2 y.1.2).comp measurable_snd))
  refine (hg_int.norm.const_mul C).mono' (hm_ker.aestronglyMeasurable.mul hg_meas)
    (.of_forall fun u ↦ ?_)
  rw [Real.norm_eq_abs, abs_mul, Real.norm_eq_abs, abs_mul,
    abs_of_pos (by positivity : 0 < (1 + u.1 ^ 2)⁻¹ * (1 + u.2 ^ 2)⁻¹)]
  have hre := (Complex.abs_re_le_norm _).trans (hb u)
  calc |(pairKernel1D x.1.1 y.1.1 u.1 * pairKernel1D x.1.2 y.1.2 u.2).re| * |g u|
      ≤ (C * ((1 + u.1 ^ 2)⁻¹ * (1 + u.2 ^ 2)⁻¹)) * |g u| :=
        mul_le_mul_of_nonneg_right hre (abs_nonneg _)
    _ = C * ((1 + u.1 ^ 2)⁻¹ * (1 + u.2 ^ 2)⁻¹ * |g u|) := by ring

/-- Positive semidefiniteness of `spectralKernel2D g` for any nonnegative spectral weight $g$
integrable against $(1 + u_1^2)^{-1} (1 + u_2^2)^{-1}$. -/
theorem isCovarianceKernel_spectralKernel2D {g : ℝ × ℝ → ℝ} (hg_nonneg : ∀ u : ℝ × ℝ, 0 ≤ g u)
    (hg_int : Integrable (fun u : ℝ × ℝ ↦ (1 + u.1 ^ 2)⁻¹ * (1 + u.2 ^ 2)⁻¹ * g u) volume) :
    IsCovarianceKernel (spectralKernel2D g) := by
  intro I
  have hsymm : (Matrix.of fun i j : I ↦ spectralKernel2D g i.1 j.1).IsHermitian := by
    refine Matrix.IsHermitian.ext fun i j ↦ ?_
    simp only [star_trivial, Matrix.of_apply]
    rw [spectralKernel2D_def, spectralKernel2D_def]
    refine integral_congr_ae (.of_forall fun u ↦ ?_)
    dsimp only
    rw [show pairKernel1D j.1.1.1 i.1.1.1 u.1 * pairKernel1D j.1.1.2 i.1.1.2 u.2 =
        spectralFactor2D j.1 u * starRingEnd ℂ (spectralFactor2D i.1 u) from
      pairKernel1D_prod_eq_spectralFactor2D j.1 i.1 u,
      show pairKernel1D i.1.1.1 j.1.1.1 u.1 * pairKernel1D i.1.1.2 j.1.1.2 u.2 =
        spectralFactor2D i.1 u * starRingEnd ℂ (spectralFactor2D j.1 u) from
      pairKernel1D_prod_eq_spectralFactor2D i.1 j.1 u]
    have hconj : spectralFactor2D j.1 u * starRingEnd ℂ (spectralFactor2D i.1 u) =
        starRingEnd ℂ (spectralFactor2D i.1 u * starRingEnd ℂ (spectralFactor2D j.1 u)) := by
      rw [map_mul, Complex.conj_conj, mul_comm]
    rw [hconj, Complex.conj_re]
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg hsymm fun v ↦ ?_
  have hint : ∀ i j : I, Integrable (fun u : ℝ × ℝ ↦
      v i * v j * ((pairKernel1D i.1.1.1 j.1.1.1 u.1 *
        pairKernel1D i.1.1.2 j.1.1.2 u.2).re * g u)) volume := fun i j ↦
    (integrable_spectralKernel2D_integrand hg_int i.1 j.1).const_mul _
  have hterm : ∀ i j : I,
      v i * ((∫ u : ℝ × ℝ, (pairKernel1D i.1.1.1 j.1.1.1 u.1 *
        pairKernel1D i.1.1.2 j.1.1.2 u.2).re * g u) * v j) =
      ∫ u : ℝ × ℝ, v i * v j * ((pairKernel1D i.1.1.1 j.1.1.1 u.1 *
        pairKernel1D i.1.1.2 j.1.1.2 u.2).re * g u) := fun i j ↦ by
    rw [mul_comm _ (v j), ← mul_assoc, integral_const_mul]
  have hinner : ∀ i : I, (∑ j : I, ∫ u : ℝ × ℝ, v i * v j *
      ((pairKernel1D i.1.1.1 j.1.1.1 u.1 *
        pairKernel1D i.1.1.2 j.1.1.2 u.2).re * g u)) =
      ∫ u : ℝ × ℝ, ∑ j : I, v i * v j *
        ((pairKernel1D i.1.1.1 j.1.1.1 u.1 *
          pairKernel1D i.1.1.2 j.1.1.2 u.2).re * g u) := fun i ↦
    (integral_finsetSum Finset.univ fun j _ ↦ hint i j).symm
  have hsum_eq : star v ⬝ᵥ ((Matrix.of fun i j : I ↦ spectralKernel2D g i.1 j.1) *ᵥ v) =
      ∫ u : ℝ × ℝ, Complex.normSq (∑ i : I, (v i : ℂ) * spectralFactor2D i.1 u) * g u := by
    simp only [dotProduct, Matrix.mulVec, Matrix.of_apply, Pi.star_apply, star_trivial,
      Finset.mul_sum]
    simp_rw [spectralKernel2D_def, hterm, hinner]
    rw [← integral_finsetSum Finset.univ fun i _ ↦
      integrable_finsetSum Finset.univ fun j _ ↦ hint i j]
    refine integral_congr_ae (.of_forall fun u ↦ ?_)
    dsimp only
    have hsq : Complex.normSq (∑ i : I, (v i : ℂ) * spectralFactor2D i.1 u) =
        ∑ i : I, ∑ j : I, v i * v j *
          (pairKernel1D i.1.1.1 j.1.1.1 u.1 * pairKernel1D i.1.1.2 j.1.1.2 u.2).re := by
      have hre : Complex.normSq (∑ i : I, (v i : ℂ) * spectralFactor2D i.1 u) =
          (starRingEnd ℂ (∑ i : I, (v i : ℂ) * spectralFactor2D i.1 u) *
            ∑ i : I, (v i : ℂ) * spectralFactor2D i.1 u).re := by
        rw [← Complex.normSq_eq_conj_mul_self, Complex.ofReal_re]
      rw [hre, map_sum, Finset.sum_mul]
      simp_rw [Finset.mul_sum]
      calc (∑ j : I, ∑ i : I,
            starRingEnd ℂ ((v j : ℂ) * spectralFactor2D j.1 u) *
              ((v i : ℂ) * spectralFactor2D i.1 u)).re
          = (∑ i : I, ∑ j : I,
              ((v i : ℂ) * (v j : ℂ)) * (spectralFactor2D i.1 u *
                starRingEnd ℂ (spectralFactor2D j.1 u))).re := by
            congr 1; rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
            rw [map_mul, Complex.conj_ofReal]; ring
        _ = ∑ i : I, ∑ j : I,
              (((v i * v j : ℝ) : ℂ) * (pairKernel1D i.1.1.1 j.1.1.1 u.1 *
                pairKernel1D i.1.1.2 j.1.1.2 u.2)).re := by
            rw [Complex.re_sum]
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            rw [Complex.re_sum]
            refine Finset.sum_congr rfl fun j _ ↦ ?_
            rw [pairKernel1D_prod_eq_spectralFactor2D i.1 j.1 u]; push_cast; rfl
        _ = ∑ i : I, ∑ j : I, v i * v j *
              (pairKernel1D i.1.1.1 j.1.1.1 u.1 * pairKernel1D i.1.1.2 j.1.1.2 u.2).re := by
            refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
            rw [Complex.re_ofReal_mul]
    rw [hsq, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ ↦ by ring
  rw [hsum_eq]
  exact integral_nonneg fun u ↦ mul_nonneg (Complex.normSq_nonneg _) (hg_nonneg u)

/-- Canonical centered Gaussian law with spectral covariance kernel `spectralKernel2D g`
(representing $V_{0, 1/\rho}$, $V_{0, \rho}$, and $V_{0, \mathrm{hyp}}$). -/
noncomputable def spectralGaussianLaw {g : ℝ × ℝ → ℝ} (hg_nonneg : ∀ u : ℝ × ℝ, 0 ≤ g u)
    (hg_int : Integrable (fun u : ℝ × ℝ ↦ (1 + u.1 ^ 2)⁻¹ * (1 + u.2 ^ 2)⁻¹ * g u) volume) :
    Measure (PosQuad → ℝ) :=
  gaussianProcessLaw 0 (spectralKernel2D g) (isCovarianceKernel_spectralKernel2D hg_nonneg hg_int)

theorem spectralGaussianLaw_def {g : ℝ × ℝ → ℝ} (hg_nonneg : ∀ u : ℝ × ℝ, 0 ≤ g u)
    (hg_int : Integrable (fun u : ℝ × ℝ ↦ (1 + u.1 ^ 2)⁻¹ * (1 + u.2 ^ 2)⁻¹ * g u) volume) :
    spectralGaussianLaw hg_nonneg hg_int =
      gaussianProcessLaw 0 (spectralKernel2D g)
        (isCovarianceKernel_spectralKernel2D hg_nonneg hg_int) := by
  unfold spectralGaussianLaw
  rfl

private lemma normSq_spectralFactor1D_one_pos {t : ℝ} (ht : t ∈ Set.Ioo (0 : ℝ) 1) :
    0 < ‖spectralFactor1D 1 t‖ ^ 2 := by
  have ht0 : t ≠ 0 := ht.1.ne'
  rw [normSq_spectralFactor1D, map_div₀, Complex.normSq_ofReal]
  have hnum : 0 < Complex.normSq (1 - Complex.exp (Complex.I * (1 : ℂ) * (t : ℂ))) := by
    have hcos : Real.cos t < 1 := by
      have hle : t ≤ Real.pi := le_trans ht.2.le (by linarith [Real.two_le_pi])
      simpa using Real.strictAntiOn_cos (Set.left_mem_Icc.mpr Real.pi_pos.le) ⟨ht.1.le, hle⟩ ht.1
    rw [mul_one, mul_comm Complex.I (t : ℂ), Complex.exp_ofReal_mul_I, Complex.normSq_apply]
    simp only [Complex.sub_re, Complex.one_re, Complex.add_re, Complex.ofReal_re,
      Complex.mul_I_re, Complex.ofReal_im, Complex.sub_im, Complex.one_im, Complex.add_im,
      Complex.mul_I_im, zero_sub]
    nlinarith [Real.sin_sq_add_cos_sq t]
  exact div_pos hnum (mul_self_pos.mpr ht0)

/-- Non-triviality of `spectralGaussianLaw` whenever $g > 0$ on $(0, 1)^2$. -/
theorem isNontrivialRF_spectralGaussianLaw {g : ℝ × ℝ → ℝ} (hg_nonneg : ∀ u : ℝ × ℝ, 0 ≤ g u)
    (hg_int : Integrable (fun u : ℝ × ℝ ↦ (1 + u.1 ^ 2)⁻¹ * (1 + u.2 ^ 2)⁻¹ * g u) volume)
    (hg_pos : ∀ u ∈ Set.Ioo (0 : ℝ) 1 ×ˢ Set.Ioo (0 : ℝ) 1, 0 < g u) :
    IsNontrivialRF (fun x ω ↦ ω x) (spectralGaussianLaw hg_nonneg hg_int) := by
  let x₀ : PosQuad := mkPosQuad 1 1 zero_lt_one zero_lt_one
  refine ⟨x₀, ?_⟩
  rw [spectralGaussianLaw_def,
    map_eval_gaussianProcessLaw 0 (spectralKernel2D g)
      (isCovarianceKernel_spectralKernel2D hg_nonneg hg_int) x₀]
  have hker_pos : 0 < spectralKernel2D g x₀ x₀ := by
    let h : ℝ × ℝ → ℝ := fun u ↦
      (pairKernel1D 1 1 u.1 * pairKernel1D 1 1 u.2).re * g u
    have hh_eq : h = fun u ↦ (‖spectralFactor1D 1 u.1‖ ^ 2 * ‖spectralFactor1D 1 u.2‖ ^ 2) *
        g u := by
      ext u
      dsimp only [h]
      rw [pairKernel1D_eq_spectralFactor 1 1 u.1, pairKernel1D_eq_spectralFactor 1 1 u.2,
        Complex.mul_conj', Complex.mul_conj']
      norm_cast
    have hh_nn : 0 ≤ᵐ[volume] h := .of_forall fun u ↦ by
      rw [hh_eq]; exact mul_nonneg (mul_nonneg (sq_nonneg _) (sq_nonneg _)) (hg_nonneg u)
    have hh_int : Integrable h volume := by
      simpa [h, x₀] using integrable_spectralKernel2D_integrand hg_int x₀ x₀
    have hsub : Set.Ioo (0 : ℝ) 1 ×ˢ Set.Ioo (0 : ℝ) 1 ⊆ Function.support h := fun u hu ↦ by
      rw [Function.mem_support, hh_eq]
      exact (mul_pos (mul_pos (normSq_spectralFactor1D_one_pos hu.1)
        (normSq_spectralFactor1D_one_pos hu.2)) (hg_pos u hu)).ne'
    have hvol : 0 < volume (Function.support h) := by
      refine lt_of_lt_of_le ?_ (measure_mono hsub)
      rw [Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Ioo, sub_zero, ENNReal.ofReal_one,
        one_mul]
      exact zero_lt_one
    exact (integral_pos_iff_support_of_nonneg_ae hh_nn hh_int).mpr hvol
  rw [← gaussianReal_zero_var 0, ne_eq, gaussianReal_ext_iff]
  rintro ⟨_, hvar⟩
  exact hker_pos.not_ge (Real.toNNReal_eq_zero.mp hvar)

theorem spectralKernel2D_prod_even {g₁ g₂ : ℝ → ℝ}
    (hg₁_even : ∀ u, g₁ (-u) = g₁ u) (hg₂_even : ∀ u, g₂ (-u) = g₂ u)
    (hg₁_int : Integrable (fun u : ℝ ↦ (1 + u ^ 2)⁻¹ * g₁ u) volume)
    (hg₂_int : Integrable (fun u : ℝ ↦ (1 + u ^ 2)⁻¹ * g₂ u) volume)
    (x y : PosQuad) :
    spectralKernel2D (fun u : ℝ × ℝ ↦ g₁ u.1 * g₂ u.2) x y =
      (∫ u₁ : ℝ, (pairKernel1D x.1.1 y.1.1 u₁).re * g₁ u₁) *
        (∫ u₂ : ℝ, (pairKernel1D x.1.2 y.1.2 u₂).re * g₂ u₂) := by
  have hre₁ := integrable_pairKernel1D_re_mul hg₁_int x.1.1 y.1.1
  have hre₂ := integrable_pairKernel1D_re_mul hg₂_int x.1.2 y.1.2
  have him₁ := integrable_pairKernel1D_im_mul hg₁_int x.1.1 y.1.1
  have him₂ := integrable_pairKernel1D_im_mul hg₂_int x.1.2 y.1.2
  rw [spectralKernel2D_def, Measure.volume_eq_prod]
  have hsplit : (fun u : ℝ × ℝ ↦
      (pairKernel1D x.1.1 y.1.1 u.1 * pairKernel1D x.1.2 y.1.2 u.2).re * (g₁ u.1 * g₂ u.2)) =
      (fun u : ℝ × ℝ ↦
        ((pairKernel1D x.1.1 y.1.1 u.1).re * g₁ u.1) *
          ((pairKernel1D x.1.2 y.1.2 u.2).re * g₂ u.2) -
        ((pairKernel1D x.1.1 y.1.1 u.1).im * g₁ u.1) *
          ((pairKernel1D x.1.2 y.1.2 u.2).im * g₂ u.2)) := by
    ext u
    rw [Complex.mul_re]
    ring
  rw [hsplit, integral_sub (hre₁.mul_prod hre₂) (him₁.mul_prod him₂),
    integral_prod_mul (fun u₁ ↦ (pairKernel1D x.1.1 y.1.1 u₁).re * g₁ u₁)
      (fun u₂ ↦ (pairKernel1D x.1.2 y.1.2 u₂).re * g₂ u₂),
    integral_prod_mul (fun u₁ ↦ (pairKernel1D x.1.1 y.1.1 u₁).im * g₁ u₁)
      (fun u₂ ↦ (pairKernel1D x.1.2 y.1.2 u₂).im * g₂ u₂),
    integral_pairKernel1D_im_mul_even hg₁_even hg₁_int x.1.1 y.1.1,
    integral_pairKernel1D_im_mul_even hg₂_even hg₂_int x.1.2 y.1.2, mul_zero, sub_zero]

private lemma integrable_one_add_sq_inv_mul_rpow {H : ℝ} (hH0 : 0 < H) (hH1 : H < 1) :
    Integrable (fun u : ℝ ↦ (1 + u ^ 2)⁻¹ * |u| ^ (1 - 2 * H)) volume := by
  simpa [mul_comm] using
    integrable_rpow_mul_one_add_sq_inv (p := 1 - 2 * H) (by linarith) (by linarith)

private lemma integral_pairKernel1D_re_mul_rpow {H x y : ℝ}
    (hH0 : 0 < H) (hH1 : H < 1) (hx : 0 < x) (hy : 0 < y) :
    ∫ u : ℝ, (pairKernel1D x y u).re * |u| ^ (1 - 2 * H) =
      fbmSpectralConst H * fbsKernel1D H x y := by
  simpa only [pairKernel1D_def] using integral_one_sub_exp_pair_rpow hH0 hH1 hx hy

private lemma integral_pairKernel1D_re_one {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    ∫ u : ℝ, (pairKernel1D x y u).re * (1 : ℝ) =
      (2 * Real.pi) * fbsKernel1D (1 / 2) x y := by
  simp only [mul_one, pairKernel1D_def, integral_one_sub_exp_pair hx hy,
    fbsKernel1D_of_ne_zero (by norm_num : (1 / 2 : ℝ) ≠ 0)]
  have hmin : (1 / 2 : ℝ) * (|x| ^ (2 * (1 / 2 : ℝ)) + |y| ^ (2 * (1 / 2 : ℝ)) -
      |x - y| ^ (2 * (1 / 2 : ℝ))) = min x y := by
    rw [show (2 * (1 / 2 : ℝ)) = 1 by norm_num, Real.rpow_one, Real.rpow_one, Real.rpow_one,
      abs_of_pos hx, abs_of_pos hy]
    rcases le_total x y with h | h
    · rw [abs_of_nonpos (sub_nonpos.mpr h), min_eq_left h]; ring
    · rw [abs_of_nonneg (sub_nonneg.mpr h), min_eq_right h]; ring
  rw [hmin]

theorem spectralKernel2D_rpow_prod {H₁ H₂ : ℝ} (hH₁0 : 0 < H₁) (hH₁1 : H₁ < 1)
    (hH₂0 : 0 < H₂) (hH₂1 : H₂ < 1) (x y : PosQuad) :
    spectralKernel2D (fun u : ℝ × ℝ ↦ |u.1| ^ (1 - 2 * H₁) * |u.2| ^ (1 - 2 * H₂)) x y =
      fbmSpectralConst H₁ * fbmSpectralConst H₂ * fbsKernel2D H₁ H₂ x y := by
  rw [spectralKernel2D_prod_even (fun _ ↦ by simp) (fun _ ↦ by simp)
      (integrable_one_add_sq_inv_mul_rpow hH₁0 hH₁1)
      (integrable_one_add_sq_inv_mul_rpow hH₂0 hH₂1),
    integral_pairKernel1D_re_mul_rpow hH₁0 hH₁1 x.2.1 y.2.1,
    integral_pairKernel1D_re_mul_rpow hH₂0 hH₂1 x.2.2 y.2.2, fbsKernel2D_def]
  ring

theorem spectralKernel2D_rpow_half_left {H₂ : ℝ} (hH₂0 : 0 < H₂) (hH₂1 : H₂ < 1) (x y : PosQuad) :
    spectralKernel2D (fun u : ℝ × ℝ ↦ |u.2| ^ (1 - 2 * H₂)) x y =
      (2 * Real.pi) * fbmSpectralConst H₂ * fbsKernel2D (1 / 2) H₂ x y := by
  have hg : (fun u : ℝ × ℝ ↦ |u.2| ^ (1 - 2 * H₂)) = fun u ↦ (1 : ℝ) * |u.2| ^ (1 - 2 * H₂) := by
    ext u; ring
  rw [hg, spectralKernel2D_prod_even (g₁ := fun _ ↦ (1 : ℝ)) (g₂ := fun u ↦ |u| ^ (1 - 2 * H₂))
      (fun _ ↦ rfl) (fun _ ↦ by simp) (by simpa using integrable_inv_one_add_sq)
      (integrable_one_add_sq_inv_mul_rpow hH₂0 hH₂1),
    integral_pairKernel1D_re_one x.2.1 y.2.1,
    integral_pairKernel1D_re_mul_rpow hH₂0 hH₂1 x.2.2 y.2.2, fbsKernel2D_def]
  ring

theorem spectralKernel2D_rpow_half_right {H₁ : ℝ} (hH₁0 : 0 < H₁) (hH₁1 : H₁ < 1) (x y : PosQuad) :
    spectralKernel2D (fun u : ℝ × ℝ ↦ |u.1| ^ (1 - 2 * H₁)) x y =
      fbmSpectralConst H₁ * (2 * Real.pi) * fbsKernel2D H₁ (1 / 2) x y := by
  have hg : (fun u : ℝ × ℝ ↦ |u.1| ^ (1 - 2 * H₁)) = fun u ↦ |u.1| ^ (1 - 2 * H₁) * (1 : ℝ) := by
    ext u; ring
  rw [hg, spectralKernel2D_prod_even (g₁ := fun u ↦ |u| ^ (1 - 2 * H₁)) (g₂ := fun _ ↦ (1 : ℝ))
      (fun _ ↦ by simp) (fun _ ↦ rfl) (integrable_one_add_sq_inv_mul_rpow hH₁0 hH₁1)
      (by simpa using integrable_inv_one_add_sq),
    integral_pairKernel1D_re_mul_rpow hH₁0 hH₁1 x.2.1 y.2.1,
    integral_pairKernel1D_re_one x.2.2 y.2.2, fbsKernel2D_def]
  ring

theorem spectralKernel2D_one (x y : PosQuad) :
    spectralKernel2D (fun _ : ℝ × ℝ ↦ (1 : ℝ)) x y =
      (2 * Real.pi) * (2 * Real.pi) * fbsKernel2D (1 / 2) (1 / 2) x y := by
  have hg : (fun _ : ℝ × ℝ ↦ (1 : ℝ)) = fun _ : ℝ × ℝ ↦ (1 : ℝ) * (1 : ℝ) := by ext; ring
  rw [hg, spectralKernel2D_prod_even (g₁ := fun _ ↦ (1 : ℝ)) (g₂ := fun _ ↦ (1 : ℝ))
      (fun _ ↦ rfl) (fun _ ↦ rfl) (by simpa using integrable_inv_one_add_sq)
      (by simpa using integrable_inv_one_add_sq),
    integral_pairKernel1D_re_one x.2.1 y.2.1, integral_pairKernel1D_re_one x.2.2 y.2.2,
    fbsKernel2D_def]
  ring

end SpectralKernel

section FBSProperties

theorem fbsKernel1D_self {H x : ℝ} (_ : 0 ≤ H) (hx : 0 < x) :
    fbsKernel1D H x x = x ^ (2 * H) := by
  by_cases hH : H = 0
  · subst hH; simp
  · rw [fbsKernel1D_of_ne_zero hH, abs_of_pos hx, sub_self, abs_zero,
      Real.zero_rpow (mul_ne_zero two_ne_zero hH), sub_zero]
    ring

theorem fbsKernel2D_self {H₁ H₂ : ℝ} (hH₁0 : 0 ≤ H₁) (hH₂0 : 0 ≤ H₂) (x : PosQuad) :
    fbsKernel2D H₁ H₂ x x = x.1.1 ^ (2 * H₁) * x.1.2 ^ (2 * H₂) := by
  rw [fbsKernel2D_def, fbsKernel1D_self hH₁0 x.2.1, fbsKernel1D_self hH₂0 x.2.2]

private lemma fbsKernel1D_scale {H lam x y : ℝ} (hlam : 0 < lam) (hx : 0 < x) (hy : 0 < y) :
    fbsKernel1D H (lam * x) (lam * y) = lam ^ (2 * H) * fbsKernel1D H x y := by
  by_cases hH : H = 0
  · subst hH
    simp only [mul_zero, Real.rpow_zero, one_mul, fbsKernel1D_zero]
    by_cases hxy : x = y
    · subst hxy; simp
    · simp [hxy, mul_left_cancel_iff_of_pos hlam |>.not.mpr hxy]
  · rw [fbsKernel1D_of_ne_zero hH, fbsKernel1D_of_ne_zero hH, ← mul_sub,
      abs_of_pos (mul_pos hlam hx), abs_of_pos (mul_pos hlam hy), abs_of_pos hx, abs_of_pos hy,
      abs_mul, abs_of_pos hlam, Real.mul_rpow hlam.le hx.le, Real.mul_rpow hlam.le hy.le,
      Real.mul_rpow hlam.le (abs_nonneg _)]
    ring

/-- Non-triviality of `fractionalBrownianSheetLaw` for all $(H_1, H_2) \in [0, 1]^2$. -/
theorem isNontrivialRF_fbs {H₁ H₂ : ℝ} (hH₁0 : 0 ≤ H₁) (hH₁1 : H₁ ≤ 1)
    (hH₂0 : 0 ≤ H₂) (hH₂1 : H₂ ≤ 1) :
    IsNontrivialRF (fun x ω ↦ ω x) (fractionalBrownianSheetLaw hH₁0 hH₁1 hH₂0 hH₂1) := by
  let x₀ : PosQuad := mkPosQuad 1 1 zero_lt_one zero_lt_one
  refine ⟨x₀, ?_⟩
  rw [fractionalBrownianSheetLaw_def,
    map_eval_gaussianProcessLaw 0 (fbsKernel2D H₁ H₂)
      (isCovarianceKernel_fbsKernel2D hH₁0 hH₁1 hH₂0 hH₂1) x₀,
    fbsKernel2D_self hH₁0 hH₂0 x₀]
  simp only [x₀, mkPosQuad_fst, mkPosQuad_snd, Real.one_rpow, mul_one, Real.toNNReal_one]
  rw [← gaussianReal_zero_var 0, ne_eq, gaussianReal_ext_iff]
  norm_num

/-- Multi-self-similarity (`\label{Vmss}`) of the Fractional Brownian Sheet $B_{H_1, H_2}$ for all
$(H_1, H_2) \in [0, 1]^2$. -/
theorem isMultiSelfSimilar_fbs {H₁ H₂ : ℝ} (hH₁0 : 0 ≤ H₁) (hH₁1 : H₁ ≤ 1)
    (hH₂0 : 0 ≤ H₂) (hH₂1 : H₂ ≤ 1) :
    IsMultiSelfSimilar H₁ H₂ (fun x ω ↦ ω x) (fractionalBrownianSheetLaw hH₁0 hH₁1 hH₂0 hH₂1) := by
  intro lam₁ lam₂ hlam₁ hlam₂ I
  let P := fractionalBrownianSheetLaw hH₁0 hH₁1 hH₂0 hH₂1
  let f : PosQuad → PosQuad := fun x ↦
    mkPosQuad (lam₁ * x.1.1) (lam₂ * x.1.2) (mul_pos hlam₁ x.2.1) (mul_pos hlam₂ x.2.2)
  let V₁ : PosQuad → (PosQuad → ℝ) → ℝ := fun x ω ↦ ω (f x)
  let V₂ : PosQuad → (PosQuad → ℝ) → ℝ := fun x ω ↦ lam₁ ^ H₁ * lam₂ ^ H₂ * ω x
  have hGP : IsGaussianProcess (fun x (ω : PosQuad → ℝ) ↦ ω x) P :=
    isGaussianProcess_eval_gaussianProcessLaw 0 _ _
  have hV₁_gp : IsGaussianProcess V₁ P := hGP.comp_right f
  have hV₂_gp : IsGaussianProcess V₂ P := hGP.smul (fun _ ↦ lam₁ ^ H₁ * lam₂ ^ H₂)
  have hV₁_meas : ∀ x, Measurable (V₁ x) := fun x ↦ measurable_pi_apply (f x)
  have hV₂_meas : ∀ x, Measurable (V₂ x) := fun x ↦ measurable_const.mul (measurable_pi_apply x)
  have hmean : ∀ x, ∫ ω, ω x ∂P = 0 := integral_eval_gaussianProcessLaw 0 _ _
  have hcov : ∀ x y, cov[fun ω ↦ ω x, fun ω ↦ ω y; P] = fbsKernel2D H₁ H₂ x y :=
    covariance_eval_gaussianProcessLaw 0 _ _
  let K : PosQuad → PosQuad → ℝ := fun x y ↦
    (lam₁ ^ (2 * H₁) * lam₂ ^ (2 * H₂)) * fbsKernel2D H₁ H₂ x y
  have hV₁_cov : ∀ x y, cov[V₁ x, V₁ y; P] = K x y := fun x y ↦ by
    dsimp only [V₁, K]
    rw [hcov (f x) (f y)]
    simp_rw [fbsKernel2D_def]
    simp only [f, mkPosQuad_fst, mkPosQuad_snd,
      fbsKernel1D_scale hlam₁ x.2.1 y.2.1, fbsKernel1D_scale hlam₂ x.2.2 y.2.2]
    ring
  have hV₂_cov : ∀ x y, cov[V₂ x, V₂ y; P] = K x y := fun x y ↦ by
    dsimp only [V₂, K]
    have h1 : lam₁ ^ H₁ * lam₁ ^ H₁ = lam₁ ^ (2 * H₁) := by
      rw [← Real.rpow_add hlam₁, two_mul]
    have h2 : lam₂ ^ H₂ * lam₂ ^ H₂ = lam₂ ^ (2 * H₂) := by
      rw [← Real.rpow_add hlam₂, two_mul]
    rw [covariance_const_mul_left, covariance_const_mul_right, hcov x y]
    calc (lam₁ ^ H₁ * lam₂ ^ H₂) * ((lam₁ ^ H₁ * lam₂ ^ H₂) * fbsKernel2D H₁ H₂ x y)
        = (lam₁ ^ H₁ * lam₁ ^ H₁) * (lam₂ ^ H₂ * lam₂ ^ H₂) * fbsKernel2D H₁ H₂ x y := by ring
      _ = (lam₁ ^ (2 * H₁) * lam₂ ^ (2 * H₂)) * fbsKernel2D H₁ H₂ x y := by rw [h1, h2]
  have hK : IsCovarianceKernel K :=
    (isCovarianceKernel_fbsKernel2D hH₁0 hH₁1 hH₂0 hH₂1).smul (by positivity)
  have hmap₁ := (map_eq_gaussianProcessLaw_of_isGaussianProcess (m := fun _ ↦ (0 : ℝ))
    hV₁_meas hV₁_gp (fun x ↦ hmean (f x)) hV₁_cov).2
  have hmap₂ := (map_eq_gaussianProcessLaw_of_isGaussianProcess (m := fun _ ↦ (0 : ℝ))
    hV₂_meas hV₂_gp (fun x ↦ by simp [V₂, integral_const_mul, hmean x]) hV₂_cov).2
  have hmap_eq : P.map (fun ω x ↦ V₁ x ω) = P.map (fun ω x ↦ V₂ x ω) := by
    rw [hmap₁, hmap₂]
  have h1 := congrArg (Measure.map I.restrict) hmap_eq
  rw [Measure.map_map (Finset.measurable_restrict I) (measurable_pi_iff.mpr hV₁_meas),
    Measure.map_map (Finset.measurable_restrict I) (measurable_pi_iff.mpr hV₂_meas)] at h1
  simpa [Function.comp_def, V₁, V₂, f] using h1

/-- Distinct Hurst-parameter pairs yield FDD-distinct Fractional Brownian Sheets up to any
scaling constants ($c_1 > 0$, $c_2 \in \mathbb{R}$). -/
theorem not_eqFDD_fbs_of_ne {H₁ H₂ H₁' H₂' c₁ c₂ : ℝ}
    (hH₁0 : 0 ≤ H₁) (hH₁1 : H₁ ≤ 1) (hH₂0 : 0 ≤ H₂) (hH₂1 : H₂ ≤ 1)
    (hH₁'0 : 0 ≤ H₁') (hH₁'1 : H₁' ≤ 1) (hH₂'0 : 0 ≤ H₂') (hH₂'1 : H₂' ≤ 1)
    (hc₁ : 0 < c₁) (hne : (H₁, H₂) ≠ (H₁', H₂')) :
    ¬ EqFDD
      (fun x ω ↦ c₁ * ω x) (fractionalBrownianSheetLaw hH₁0 hH₁1 hH₂0 hH₂1)
      (fun x ω ↦ c₂ * ω x) (fractionalBrownianSheetLaw hH₁'0 hH₁'1 hH₂'0 hH₂'1) := by
  intro heq
  let P₁ := fractionalBrownianSheetLaw hH₁0 hH₁1 hH₂0 hH₂1
  let P₂ := fractionalBrownianSheetLaw hH₁'0 hH₁'1 hH₂'0 hH₂'1
  have : IsProbabilityMeasure P₁ :=
    inferInstanceAs (IsProbabilityMeasure (gaussianProcessLaw 0 _ _))
  have : IsProbabilityMeasure P₂ :=
    inferInstanceAs (IsProbabilityMeasure (gaussianProcessLaw 0 _ _))
  have hvar_eq : ∀ x : PosQuad,
      c₁ ^ 2 * fbsKernel2D H₁ H₂ x x = c₂ ^ 2 * fbsKernel2D H₁' H₂' x x := fun x ↦ by
    have hI := heq {x}
    let F : (({x} : Finset PosQuad) → ℝ) → ℝ := fun g ↦ (g ⟨x, Finset.mem_singleton_self x⟩) ^ 2
    have hF : Measurable F := (measurable_pi_apply _).pow_const 2
    have h_int := congrArg (fun μ ↦ ∫ g, F g ∂μ) hI
    have hm₁ : Measurable (fun ω : PosQuad → ℝ ↦
        ({x} : Finset PosQuad).restrict fun z ↦ c₁ * ω z) :=
      measurable_pi_iff.mpr fun i ↦ measurable_const.mul (measurable_pi_apply i.1)
    have hm₂ : Measurable (fun ω : PosQuad → ℝ ↦
        ({x} : Finset PosQuad).restrict fun z ↦ c₂ * ω z) :=
      measurable_pi_iff.mpr fun i ↦ measurable_const.mul (measurable_pi_apply i.1)
    rw [integral_map hm₁.aemeasurable hF.aestronglyMeasurable,
      integral_map hm₂.aemeasurable hF.aestronglyMeasurable] at h_int
    have hev₁ : ∫ ω, (c₁ * ω x) ^ 2 ∂P₁ = c₁ ^ 2 * fbsKernel2D H₁ H₂ x x := by
      have hsq : (fun ω : PosQuad → ℝ ↦ (c₁ * ω x) ^ 2) = fun ω ↦ c₁ ^ 2 * (ω x * ω x) := by
        ext ω; ring
      have hcov : cov[fun ω : PosQuad → ℝ ↦ ω x, fun ω ↦ ω x; P₁] =
          fbsKernel2D H₁ H₂ x x :=
        covariance_eval_gaussianProcessLaw (0 : PosQuad → ℝ) (fbsKernel2D H₁ H₂)
          (isCovarianceKernel_fbsKernel2D hH₁0 hH₁1 hH₂0 hH₂1) x x
      have hgp : IsGaussianProcess (fun z (ω : PosQuad → ℝ) ↦ ω z) P₁ :=
        isGaussianProcess_eval_gaussianProcessLaw 0 _ _
      have hm₁_int : ∫ ω : PosQuad → ℝ, ω x ∂P₁ = 0 :=
        integral_eval_gaussianProcessLaw (0 : PosQuad → ℝ) (fbsKernel2D H₁ H₂)
          (isCovarianceKernel_fbsKernel2D hH₁0 hH₁1 hH₂0 hH₂1) x
      rw [covariance_eq_sub (hgp.hasGaussianLaw_eval x).memLp_two
          (hgp.hasGaussianLaw_eval x).memLp_two, hm₁_int, mul_zero, sub_zero] at hcov
      change ∫ ω : PosQuad → ℝ, ω x * ω x ∂P₁ = fbsKernel2D H₁ H₂ x x at hcov
      rw [hsq, integral_const_mul, hcov]
    have hev₂ : ∫ ω, (c₂ * ω x) ^ 2 ∂P₂ = c₂ ^ 2 * fbsKernel2D H₁' H₂' x x := by
      have hsq : (fun ω : PosQuad → ℝ ↦ (c₂ * ω x) ^ 2) = fun ω ↦ c₂ ^ 2 * (ω x * ω x) := by
        ext ω; ring
      have hcov : cov[fun ω : PosQuad → ℝ ↦ ω x, fun ω ↦ ω x; P₂] =
          fbsKernel2D H₁' H₂' x x :=
        covariance_eval_gaussianProcessLaw (0 : PosQuad → ℝ) (fbsKernel2D H₁' H₂')
          (isCovarianceKernel_fbsKernel2D hH₁'0 hH₁'1 hH₂'0 hH₂'1) x x
      have hgp : IsGaussianProcess (fun z (ω : PosQuad → ℝ) ↦ ω z) P₂ :=
        isGaussianProcess_eval_gaussianProcessLaw 0 _ _
      have hm₂_int : ∫ ω : PosQuad → ℝ, ω x ∂P₂ = 0 :=
        integral_eval_gaussianProcessLaw (0 : PosQuad → ℝ) (fbsKernel2D H₁' H₂')
          (isCovarianceKernel_fbsKernel2D hH₁'0 hH₁'1 hH₂'0 hH₂'1) x
      rw [covariance_eq_sub (hgp.hasGaussianLaw_eval x).memLp_two
          (hgp.hasGaussianLaw_eval x).memLp_two, hm₂_int, mul_zero, sub_zero] at hcov
      change ∫ ω : PosQuad → ℝ, ω x * ω x ∂P₂ = fbsKernel2D H₁' H₂' x x at hcov
      rw [hsq, integral_const_mul, hcov]
    dsimp only [P₁, P₂] at hev₁ hev₂
    simpa only [F, Finset.restrict_def, hev₁, hev₂] using h_int
  have h11 := hvar_eq (mkPosQuad 1 1 zero_lt_one zero_lt_one)
  rw [fbsKernel2D_self hH₁0 hH₂0, fbsKernel2D_self hH₁'0 hH₂'0] at h11
  simp only [mkPosQuad_fst, mkPosQuad_snd, Real.one_rpow, mul_one] at h11
  have h21 := hvar_eq (mkPosQuad 2 1 zero_lt_two zero_lt_one)
  rw [fbsKernel2D_self hH₁0 hH₂0, fbsKernel2D_self hH₁'0 hH₂'0] at h21
  simp only [mkPosQuad_fst, mkPosQuad_snd, Real.one_rpow, mul_one, ← h11] at h21
  have hpow1 := mul_left_cancel₀ (pow_pos hc₁ 2).ne' h21
  have hH₁_eq : H₁ = H₁' := by
    have := (Real.rpow_right_inj zero_lt_two (by norm_num : (2 : ℝ) ≠ 1)).mp hpow1
    linarith
  have h12 := hvar_eq (mkPosQuad 1 2 zero_lt_one zero_lt_two)
  rw [fbsKernel2D_self hH₁0 hH₂0, fbsKernel2D_self hH₁'0 hH₂'0] at h12
  simp only [mkPosQuad_fst, mkPosQuad_snd, Real.one_rpow, one_mul, ← h11] at h12
  have hpow2 := mul_left_cancel₀ (pow_pos hc₁ 2).ne' h12
  have hH₂_eq : H₂ = H₂' := by
    have := (Real.rpow_right_inj zero_lt_two (by norm_num : (2 : ℝ) ≠ 1)).mp hpow2
    linarith
  exact hne (Prod.ext hH₁_eq hH₂_eq)

end FBSProperties

section ProductGaussian

/-- Coordinate projections on a product probability space are mutually independent. -/
theorem indepFun_fst_snd_prod {Ω₁ Ω₂ : Type*}
    {mΩ₁ : MeasurableSpace Ω₁} {mΩ₂ : MeasurableSpace Ω₂}
    {P₁ : Measure Ω₁} [IsProbabilityMeasure P₁]
    {P₂ : Measure Ω₂} [IsProbabilityMeasure P₂] :
    IndepFun (Prod.fst : Ω₁ × Ω₂ → Ω₁) (Prod.snd : Ω₁ × Ω₂ → Ω₂) (P₁.prod P₂) :=
  indepFun_prod measurable_id measurable_id

/-- A linear combination of independent measurable Gaussian processes on a product probability
space is a Gaussian process. -/
theorem isGaussianProcess_prod_linearComb {Ω₁ Ω₂ : Type*}
    {mΩ₁ : MeasurableSpace Ω₁} {mΩ₂ : MeasurableSpace Ω₂}
    {P₁ : Measure Ω₁} [IsProbabilityMeasure P₁]
    {P₂ : Measure Ω₂} [IsProbabilityMeasure P₂]
    {V₁ : PosQuad → Ω₁ → ℝ} {V₂ : PosQuad → Ω₂ → ℝ}
    (hV₁_meas : ∀ x, Measurable (V₁ x)) (hV₂_meas : ∀ x, Measurable (V₂ x))
    (hV₁_gp : IsGaussianProcess V₁ P₁) (hV₂_gp : IsGaussianProcess V₂ P₂)
    (c₁ c₂ : ℝ) :
    IsGaussianProcess (fun x (ω : Ω₁ × Ω₂) ↦ c₁ * V₁ x ω.1 + c₂ * V₂ x ω.2) (P₁.prod P₂) where
  hasGaussianLaw I := by
    let X₁ : Ω₁ → (I → ℝ) := fun ω₁ ↦ I.restrict (V₁ · ω₁)
    let X₂ : Ω₂ → (I → ℝ) := fun ω₂ ↦ I.restrict (V₂ · ω₂)
    have hX₁_meas : Measurable X₁ := measurable_pi_iff.mpr fun i ↦ hV₁_meas i.1
    have hX₂_meas : Measurable X₂ := measurable_pi_iff.mpr fun i ↦ hV₂_meas i.1
    have hX₁_law : HasGaussianLaw (fun ω : Ω₁ × Ω₂ ↦ X₁ ω.1) (P₁.prod P₂) := by
      refine ⟨hX₁_meas.aemeasurable.comp_quasiMeasurePreserving
        Measure.quasiMeasurePreserving_fst, ?_⟩
      change IsGaussian (Measure.map (X₁ ∘ Prod.fst) (P₁.prod P₂))
      rw [← Measure.map_map hX₁_meas measurable_fst, Measure.map_fst_prod,
        measure_univ, one_smul]
      exact (hV₁_gp.hasGaussianLaw I).isGaussian_map
    have hX₂_law : HasGaussianLaw (fun ω : Ω₁ × Ω₂ ↦ X₂ ω.2) (P₁.prod P₂) := by
      refine ⟨hX₂_meas.aemeasurable.comp_quasiMeasurePreserving
        Measure.quasiMeasurePreserving_snd, ?_⟩
      change IsGaussian (Measure.map (X₂ ∘ Prod.snd) (P₁.prod P₂))
      rw [← Measure.map_map hX₂_meas measurable_snd, Measure.map_snd_prod,
        measure_univ, one_smul]
      exact (hV₂_gp.hasGaussianLaw I).isGaussian_map
    have hind : IndepFun (fun ω : Ω₁ × Ω₂ ↦ X₁ ω.1) (fun ω : Ω₁ × Ω₂ ↦ X₂ ω.2) (P₁.prod P₂) :=
      indepFun_prod hX₁_meas hX₂_meas
    have hjoint := hind.hasGaussianLaw hX₁_law hX₂_law
    let L : (I → ℝ) × (I → ℝ) →L[ℝ] (I → ℝ) :=
      c₁ • ContinuousLinearMap.fst ℝ (I → ℝ) (I → ℝ) +
        c₂ • ContinuousLinearMap.snd ℝ (I → ℝ) (I → ℝ)
    have heq : (fun ω : Ω₁ × Ω₂ ↦ I.restrict fun x ↦ c₁ * V₁ x ω.1 + c₂ * V₂ x ω.2) =
        L ∘ fun ω : Ω₁ × Ω₂ ↦ (X₁ ω.1, X₂ ω.2) := by
      ext ω i
      simp [L, X₁, X₂, Finset.restrict_def]
    rw [heq]
    exact hjoint.map L

/-- Zero mean of linear combinations of centered processes on a product probability space. -/
theorem integral_prod_linearComb {Ω₁ Ω₂ : Type*}
    {mΩ₁ : MeasurableSpace Ω₁} {mΩ₂ : MeasurableSpace Ω₂}
    {P₁ : Measure Ω₁} [IsProbabilityMeasure P₁]
    {P₂ : Measure Ω₂} [IsProbabilityMeasure P₂]
    {V₁ : PosQuad → Ω₁ → ℝ} {V₂ : PosQuad → Ω₂ → ℝ}
    (hV₁_int : ∀ x, Integrable (V₁ x) P₁) (hV₂_int : ∀ x, Integrable (V₂ x) P₂)
    (hV₁_mean : ∀ x, ∫ ω₁, V₁ x ω₁ ∂P₁ = 0) (hV₂_mean : ∀ x, ∫ ω₂, V₂ x ω₂ ∂P₂ = 0)
    (c₁ c₂ : ℝ) (x : PosQuad) :
    ∫ ω : Ω₁ × Ω₂, (c₁ * V₁ x ω.1 + c₂ * V₂ x ω.2) ∂(P₁.prod P₂) = 0 := by
  have h1 : Integrable (fun ω : Ω₁ × Ω₂ ↦ c₁ * V₁ x ω.1) (P₁.prod P₂) :=
    ((hV₁_int x).comp_fst (ν := P₂)).const_mul c₁
  have h2 : Integrable (fun ω : Ω₁ × Ω₂ ↦ c₂ * V₂ x ω.2) (P₁.prod P₂) :=
    ((hV₂_int x).comp_snd (μ := P₁)).const_mul c₂
  have hi1 : ∫ ω : Ω₁ × Ω₂, V₁ x ω.1 ∂(P₁.prod P₂) = ∫ ω₁, V₁ x ω₁ ∂P₁ := by
    rw [integral_prod _ ((hV₁_int x).comp_fst (ν := P₂))]; simp [integral_const]
  have hi2 : ∫ ω : Ω₁ × Ω₂, V₂ x ω.2 ∂(P₁.prod P₂) = ∫ ω₂, V₂ x ω₂ ∂P₂ := by
    rw [integral_prod _ ((hV₂_int x).comp_snd (μ := P₁))]; simp [integral_const]
  rw [integral_add h1 h2, integral_const_mul, integral_const_mul, hi1, hi2,
    hV₁_mean x, hV₂_mean x]
  simp

/-- Covariance of linear combinations of independent centered processes on a product space. -/
theorem covariance_prod_linearComb {Ω₁ Ω₂ : Type*}
    {mΩ₁ : MeasurableSpace Ω₁} {mΩ₂ : MeasurableSpace Ω₂}
    {P₁ : Measure Ω₁} [IsProbabilityMeasure P₁]
    {P₂ : Measure Ω₂} [IsProbabilityMeasure P₂]
    {V₁ : PosQuad → Ω₁ → ℝ} {V₂ : PosQuad → Ω₂ → ℝ}
    (hV₁_mem : ∀ x, MemLp (V₁ x) 2 P₁) (hV₂_mem : ∀ x, MemLp (V₂ x) 2 P₂)
    (hV₁_mean : ∀ x, ∫ ω₁, V₁ x ω₁ ∂P₁ = 0) (hV₂_mean : ∀ x, ∫ ω₂, V₂ x ω₂ ∂P₂ = 0)
    (c₁ c₂ : ℝ) (x y : PosQuad) :
    cov[fun ω : Ω₁ × Ω₂ ↦ c₁ * V₁ x ω.1 + c₂ * V₂ x ω.2,
        fun ω : Ω₁ × Ω₂ ↦ c₁ * V₁ y ω.1 + c₂ * V₂ y ω.2; P₁.prod P₂] =
      c₁ ^ 2 * cov[V₁ x, V₁ y; P₁] + c₂ ^ 2 * cov[V₂ x, V₂ y; P₂] := by
  let X₁ : PosQuad → Ω₁ × Ω₂ → ℝ := fun z ω ↦ V₁ z ω.1
  let X₂ : PosQuad → Ω₁ × Ω₂ → ℝ := fun z ω ↦ V₂ z ω.2
  have hX₁_mem : ∀ z, MemLp (X₁ z) 2 (P₁.prod P₂) := fun z ↦
    (hV₁_mem z).comp_measurePreserving (measurePreserving_fst (μ := P₁) (ν := P₂))
  have hX₂_mem : ∀ z, MemLp (X₂ z) 2 (P₁.prod P₂) := fun z ↦
    (hV₂_mem z).comp_measurePreserving (measurePreserving_snd (μ := P₁) (ν := P₂))
  have hX₁_mean : ∀ z, ∫ ω, X₁ z ω ∂(P₁.prod P₂) = 0 := fun z ↦ by
    dsimp only [X₁]
    rw [integral_prod _ (((hV₁_mem z).integrable one_le_two).comp_fst (ν := P₂))]
    simp [hV₁_mean z]
  have hX₂_mean : ∀ z, ∫ ω, X₂ z ω ∂(P₁.prod P₂) = 0 := fun z ↦ by
    dsimp only [X₂]
    rw [integral_prod _ (((hV₂_mem z).integrable one_le_two).comp_snd (μ := P₁))]
    simp [hV₂_mean z]
  have h_cov1 : cov[X₁ x, X₁ y; P₁.prod P₂] = cov[V₁ x, V₁ y; P₁] := by
    rw [covariance_eq_sub (hX₁_mem x) (hX₁_mem y),
      covariance_eq_sub (hV₁_mem x) (hV₁_mem y), hX₁_mean x, hX₁_mean y, hV₁_mean x, hV₁_mean y]
    simp only [mul_zero, sub_zero]
    have hprod_int : Integrable (fun ω : Ω₁ × Ω₂ ↦ V₁ x ω.1 * V₁ y ω.1) (P₁.prod P₂) :=
      ((hV₁_mem x).integrable_mul (hV₁_mem y)).comp_fst (ν := P₂)
    change ∫ ω : Ω₁ × Ω₂, V₁ x ω.1 * V₁ y ω.1 ∂(P₁.prod P₂) = ∫ ω₁, V₁ x ω₁ * V₁ y ω₁ ∂P₁
    rw [integral_prod _ hprod_int]; simp
  have h_cov2 : cov[X₂ x, X₂ y; P₁.prod P₂] = cov[V₂ x, V₂ y; P₂] := by
    rw [covariance_eq_sub (hX₂_mem x) (hX₂_mem y),
      covariance_eq_sub (hV₂_mem x) (hV₂_mem y), hX₂_mean x, hX₂_mean y, hV₂_mean x, hV₂_mean y]
    simp only [mul_zero, sub_zero]
    have hprod_int : Integrable (fun ω : Ω₁ × Ω₂ ↦ V₂ x ω.2 * V₂ y ω.2) (P₁.prod P₂) :=
      ((hV₂_mem x).integrable_mul (hV₂_mem y)).comp_snd (μ := P₁)
    change ∫ ω : Ω₁ × Ω₂, V₂ x ω.2 * V₂ y ω.2 ∂(P₁.prod P₂) = ∫ ω₂, V₂ x ω₂ * V₂ y ω₂ ∂P₂
    rw [integral_prod _ hprod_int]; simp
  have h_cross : ∀ a b : PosQuad, cov[X₁ a, X₂ b; P₁.prod P₂] = 0 := fun a b ↦ by
    have hind : IndepFun (X₁ a) (X₂ b) (P₁.prod P₂) :=
      indepFun_fst_snd_prod.comp (hV₁_mem a).aestronglyMeasurable.measurable_mk
        (hV₂_mem b).aestronglyMeasurable.measurable_mk |>.congr
        (by
          have ha := (hV₁_mem a).aestronglyMeasurable.ae_eq_mk
          exact Measure.quasiMeasurePreserving_fst.ae_eq_comp ha |>.symm)
        (by
          have hb := (hV₂_mem b).aestronglyMeasurable.ae_eq_mk
          exact Measure.quasiMeasurePreserving_snd.ae_eq_comp hb |>.symm)
    exact hind.covariance_eq_zero (hX₁_mem a) (hX₂_mem b)
  change cov[(fun ω ↦ c₁ * X₁ x ω) + (fun ω ↦ c₂ * X₂ x ω),
      (fun ω ↦ c₁ * X₁ y ω) + (fun ω ↦ c₂ * X₂ y ω); P₁.prod P₂] =
    c₁ ^ 2 * cov[V₁ x, V₁ y; P₁] + c₂ ^ 2 * cov[V₂ x, V₂ y; P₂]
  rw [covariance_add_left ((hX₁_mem x).const_mul c₁) ((hX₂_mem x).const_mul c₂)
      (((hX₁_mem y).const_mul c₁).add ((hX₂_mem y).const_mul c₂)),
    covariance_add_right ((hX₁_mem x).const_mul c₁) ((hX₁_mem y).const_mul c₁)
      ((hX₂_mem y).const_mul c₂),
    covariance_add_right ((hX₂_mem x).const_mul c₂) ((hX₁_mem y).const_mul c₁)
      ((hX₂_mem y).const_mul c₂),
    covariance_const_mul_left, covariance_const_mul_right,
    covariance_const_mul_left, covariance_const_mul_right,
    covariance_const_mul_left, covariance_const_mul_right,
    covariance_const_mul_left, covariance_const_mul_right,
    h_cross x y, covariance_comm (X₂ x) (X₁ y), h_cross y x, h_cov1, h_cov2]
  ring

theorem isNontrivialRF_prod_linearComb {Ω₁ Ω₂ : Type*}
    {mΩ₁ : MeasurableSpace Ω₁} {mΩ₂ : MeasurableSpace Ω₂}
    {P₁ : Measure Ω₁} [IsProbabilityMeasure P₁]
    {P₂ : Measure Ω₂} [IsProbabilityMeasure P₂]
    {V₁ : PosQuad → Ω₁ → ℝ} {V₂ : PosQuad → Ω₂ → ℝ}
    (hV₁_meas : ∀ x, Measurable (V₁ x)) (hV₂_meas : ∀ x, Measurable (V₂ x))
    (hV₁_gp : IsGaussianProcess V₁ P₁) (hV₂_gp : IsGaussianProcess V₂ P₂)
    (hV₁_mean : ∀ x, ∫ ω₁, V₁ x ω₁ ∂P₁ = 0) (hV₂_mean : ∀ x, ∫ ω₂, V₂ x ω₂ ∂P₂ = 0)
    {c₁ c₂ : ℝ} (hc : 0 < c₁ ∨ 0 < c₂)
    (hvar : ∀ x, 0 < Var[V₁ x; P₁] ∧ 0 < Var[V₂ x; P₂]) :
    IsNontrivialRF (fun x (ω : Ω₁ × Ω₂) ↦ c₁ * V₁ x ω.1 + c₂ * V₂ x ω.2) (P₁.prod P₂) := by
  let x₀ : PosQuad := mkPosQuad 1 1 zero_lt_one zero_lt_one
  let V : PosQuad → (Ω₁ × Ω₂) → ℝ := fun x ω ↦ c₁ * V₁ x ω.1 + c₂ * V₂ x ω.2
  have hGP := isGaussianProcess_prod_linearComb hV₁_meas hV₂_meas hV₁_gp hV₂_gp c₁ c₂
  have hmean := integral_prod_linearComb (fun x ↦ (hV₁_gp.hasGaussianLaw_eval x).integrable)
    (fun x ↦ (hV₂_gp.hasGaussianLaw_eval x).integrable) hV₁_mean hV₂_mean c₁ c₂ x₀
  have hcov := covariance_prod_linearComb (fun x ↦ (hV₁_gp.hasGaussianLaw_eval x).memLp_two)
    (fun x ↦ (hV₂_gp.hasGaussianLaw_eval x).memLp_two) hV₁_mean hV₂_mean c₁ c₂ x₀ x₀
  have hmeas_V : Measurable (V x₀) :=
    (measurable_const.mul ((hV₁_meas x₀).comp measurable_fst)).add
      (measurable_const.mul ((hV₂_meas x₀).comp measurable_snd))
  have hvar_pos : 0 < Var[V x₀; P₁.prod P₂] := by
    rw [← covariance_self hmeas_V.aemeasurable]
    dsimp only [V]
    rw [hcov, covariance_self (hV₁_meas x₀).aemeasurable,
      covariance_self (hV₂_meas x₀).aemeasurable]
    rcases hc with hc₁ | hc₂
    · exact add_pos_of_pos_of_nonneg (mul_pos (pow_pos hc₁ 2) (hvar x₀).1)
        (mul_nonneg (sq_nonneg _) (variance_nonneg _ _))
    · exact add_pos_of_nonneg_of_pos (mul_nonneg (sq_nonneg _) (variance_nonneg _ _))
        (mul_pos (pow_pos hc₂ 2) (hvar x₀).2)
  refine ⟨x₀, ?_⟩
  rw [(hGP.hasGaussianLaw_eval x₀).map_eq_gaussianReal, hmean, ← gaussianReal_zero_var 0,
    ne_eq, gaussianReal_ext_iff]
  rintro ⟨_, hv⟩
  exact hvar_pos.not_ge (Real.toNNReal_eq_zero.mp hv)

end ProductGaussian

section DirichletScaling

/-- 1D change of variables $v = u / s$ on $[-\pi, \pi]$. -/
theorem integral_Icc_pi_rescale {s : ℝ} (hs : 0 < s) (g : ℝ → ℝ) :
    s * ∫ v in Set.Icc (-Real.pi) Real.pi, g v =
      ∫ u in Set.Icc (-s * Real.pi) (s * Real.pi), g (u / s) := by
  have himg : (Set.Icc (-s * Real.pi) (s * Real.pi)).indicator (fun u ↦ g (u / s)) =
      fun u ↦ (Set.Icc (-Real.pi) Real.pi).indicator g (u / s) := by
    ext u
    have hmem : u / s ∈ Set.Icc (-Real.pi) Real.pi ↔ u ∈ Set.Icc (-s * Real.pi) (s * Real.pi) := by
      simp only [Set.mem_Icc, le_div_iff₀ hs, div_le_iff₀ hs]
      constructor <;> rintro ⟨h1, h2⟩ <;> exact ⟨by linarith, by linarith⟩
    by_cases hu : u ∈ Set.Icc (-s * Real.pi) (s * Real.pi)
    · rw [Set.indicator_of_mem hu, Set.indicator_of_mem (hmem.mpr hu)]
    · rw [Set.indicator_of_notMem hu, Set.indicator_of_notMem (mt hmem.mp hu)]
  rw [← integral_indicator measurableSet_Icc, ← integral_indicator measurableSet_Icc, himg,
    Measure.integral_comp_div ((Set.Icc (-Real.pi) Real.pi).indicator g) s,
    smul_eq_mul, abs_of_pos hs]

/-- 2D change of variables $(v_1, v_2) = (u_1 / s_1, u_2 / s_2)$ on $\Pi^2 = [-\pi, \pi]^2$. -/
theorem integral_piBox_rescale {s₁ s₂ : ℝ} (hs₁ : 0 < s₁) (hs₂ : 0 < s₂) (g : ℝ × ℝ → ℝ) :
    (s₁ * s₂) * ∫ v in piBox, g v =
      ∫ u in Set.Icc (-s₁ * Real.pi) (s₁ * Real.pi) ×ˢ
          Set.Icc (-s₂ * Real.pi) (s₂ * Real.pi),
        g (u.1 / s₁, u.2 / s₂) := by
  let T : (ℝ × ℝ) ≃ᵐ (ℝ × ℝ) :=
    { toFun := fun u ↦ (u.1 / s₁, u.2 / s₂)
      invFun := fun v ↦ (s₁ * v.1, s₂ * v.2)
      left_inv := fun u ↦ Prod.ext (div_mul_cancel₀ u.1 hs₁.ne' |>.symm ▸ by ring)
        (div_mul_cancel₀ u.2 hs₂.ne' |>.symm ▸ by ring)
      right_inv := fun v ↦ Prod.ext (mul_div_cancel_left₀ v.1 hs₁.ne')
        (mul_div_cancel_left₀ v.2 hs₂.ne')
      measurable_toFun := (measurable_fst.div_const s₁).prodMk (measurable_snd.div_const s₂)
      measurable_invFun := (measurable_const.mul measurable_fst).prodMk
        (measurable_const.mul measurable_snd) }
  have hT_map : Measure.map T (volume : Measure (ℝ × ℝ)) =
      ENNReal.ofReal (s₁ * s₂) • (volume : Measure (ℝ × ℝ)) := by
    have h1 : Measure.map (fun u₁ : ℝ ↦ u₁ / s₁) (volume : Measure ℝ) =
        ENNReal.ofReal s₁ • (volume : Measure ℝ) := by
      have hsm := Measure.map_addHaar_smul (volume : Measure ℝ) (inv_ne_zero hs₁.ne')
      simpa [div_eq_inv_mul, smul_eq_mul, abs_of_pos hs₁] using hsm
    have h2 : Measure.map (fun u₂ : ℝ ↦ u₂ / s₂) (volume : Measure ℝ) =
        ENNReal.ofReal s₂ • (volume : Measure ℝ) := by
      have hsm := Measure.map_addHaar_smul (volume : Measure ℝ) (inv_ne_zero hs₂.ne')
      simpa [div_eq_inv_mul, smul_eq_mul, abs_of_pos hs₂] using hsm
    have hm₁ : Measurable fun u₁ : ℝ ↦ u₁ / s₁ := measurable_id.div_const s₁
    have hm₂ : Measurable fun u₂ : ℝ ↦ u₂ / s₂ := measurable_id.div_const s₂
    have hmp : (Prod.map (fun u₁ : ℝ ↦ u₁ / s₁) (fun u₂ : ℝ ↦ u₂ / s₂) :
        ℝ × ℝ → ℝ × ℝ) = T := rfl
    rw [Measure.volume_eq_prod, ← hmp, ← Measure.map_prod_map volume volume hm₁ hm₂,
      h1, h2, Measure.prod_smul_left, Measure.prod_smul_right, smul_smul,
      ← ENNReal.ofReal_mul hs₁.le]
  let S : Set (ℝ × ℝ) :=
    Set.Icc (-s₁ * Real.pi) (s₁ * Real.pi) ×ˢ Set.Icc (-s₂ * Real.pi) (s₂ * Real.pi)
  have hS_meas : MeasurableSet S := measurableSet_Icc.prod measurableSet_Icc
  have hpi_meas : MeasurableSet piBox := measurableSet_Icc.prod measurableSet_Icc
  have himg : S.indicator (fun u : ℝ × ℝ ↦ g (u.1 / s₁, u.2 / s₂)) =
      fun u : ℝ × ℝ ↦ piBox.indicator g (T u) := by
    ext u
    have hmem : T u ∈ piBox ↔ u ∈ S := by
      change (u.1 / s₁, u.2 / s₂) ∈ piBox ↔ u ∈ S
      simp only [S, piBox_def, Set.mem_prod, Set.mem_Icc, le_div_iff₀ hs₁, div_le_iff₀ hs₁,
        le_div_iff₀ hs₂, div_le_iff₀ hs₂]
      constructor
      · rintro ⟨⟨h1a, h1b⟩, ⟨h2a, h2b⟩⟩
        exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩
      · rintro ⟨⟨h1a, h1b⟩, ⟨h2a, h2b⟩⟩
        exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩
    by_cases hu : u ∈ S
    · rw [Set.indicator_of_mem hu, Set.indicator_of_mem (hmem.mpr hu)]; rfl
    · rw [Set.indicator_of_notMem hu, Set.indicator_of_notMem (mt hmem.mp hu)]
  have heq := integral_map_equiv (μ := (volume : Measure (ℝ × ℝ))) T (piBox.indicator g)
  rw [hT_map, integral_smul_measure, ENNReal.toReal_ofReal (mul_pos hs₁ hs₂).le,
    smul_eq_mul, integral_indicator hpi_meas] at heq
  change (s₁ * s₂) * ∫ v in piBox, g v = ∫ u in S, g (u.1 / s₁, u.2 / s₂)
  rw [← integral_indicator hS_meas, himg, heq]

/-- Uniform squared bound on
$\lambda^{-\beta} D_{\lfloor \lambda^\beta x \rfloor}(u / \lambda^\beta)$
for $\lambda^\beta \ge \max(1, 2/x)$ and $|u| \le \lambda^\beta \pi$. -/
theorem norm_dirichlet_pair_le {x : ℝ} (hx : 0 < x) :
    ∃ C > 0, ∀ {beta lam u : ℝ}, 0 < beta → max 1 (2 / x) ≤ lam ^ beta →
      |u| ≤ lam ^ beta * Real.pi →
      Complex.normSq
          (((lam ^ beta : ℝ) : ℂ)⁻¹ * dirichletSum ⌊lam ^ beta * x⌋.toNat (u / lam ^ beta)) ≤
        C / (1 + u ^ 2) := by
  obtain ⟨C, hC, hb⟩ := normSq_inv_mul_dirichletSum_le hx
  refine ⟨C, hC, fun {beta lam u} _ hlam hu ↦ hb hlam hu⟩

/-- Scaling limit of normalized Dirichlet pair along power scale $\lambda^\beta$ ($\beta > 0$). -/
theorem tendsto_dirichlet_pair_complex {beta x y u : ℝ} (hbeta : 0 < beta)
    (hx : 0 < x) (hy : 0 < y) (hu : u ≠ 0) :
    Tendsto (fun lam : ℝ ↦
        ((lam ^ beta : ℝ) : ℂ)⁻¹ * dirichletSum ⌊lam ^ beta * x⌋.toNat (u / lam ^ beta) *
          starRingEnd ℂ
            (((lam ^ beta : ℝ) : ℂ)⁻¹ * dirichletSum ⌊lam ^ beta * y⌋.toNat (u / lam ^ beta)))
      atTop (𝓝 (pairKernel1D x y u)) := by
  have hx_lim := (tendsto_dirichletSum_scaled hx hu).comp (tendsto_rpow_atTop hbeta)
  have hy_lim := ((Complex.continuous_conj.tendsto _).comp
    ((tendsto_dirichletSum_scaled hy hu).comp (tendsto_rpow_atTop hbeta)))
  have hprod := hx_lim.mul hy_lim
  have hlim_eq :
      ((1 - Complex.exp (Complex.I * (x : ℂ) * (u : ℂ))) / (-Complex.I * (u : ℂ))) *
        starRingEnd ℂ
          ((1 - Complex.exp (Complex.I * (y : ℂ) * (u : ℂ))) / (-Complex.I * (u : ℂ))) =
        pairKernel1D x y u := by
    have hconj : starRingEnd ℂ
        ((1 - Complex.exp (Complex.I * (y : ℂ) * (u : ℂ))) / (-Complex.I * (u : ℂ))) =
        (1 - Complex.exp (-Complex.I * (y : ℂ) * (u : ℂ))) / (Complex.I * (u : ℂ)) := by
      simp only [map_div₀, map_sub, map_one, map_neg, map_mul, Complex.conj_I,
        Complex.conj_ofReal, ← Complex.exp_conj, neg_neg, neg_mul]
    rw [hconj, pairKernel1D_def, div_mul_div_comm]
    congr 1
    calc (-Complex.I * (u : ℂ)) * (Complex.I * (u : ℂ))
        = (-(Complex.I * Complex.I)) * (u : ℂ) ^ 2 := by ring
      _ = (u : ℂ) ^ 2 := by rw [Complex.I_mul_I, neg_neg, one_mul]
  rw [hlim_eq] at hprod
  exact hprod

/-- Elementary uniform bound
$\|\lambda^{-\beta} D_{\lfloor \lambda^\beta x \rfloor}(u / \lambda^\alpha)\| \le x$
for $\lambda > 0$, $x > 0$. -/
theorem norm_dirichlet_super_le {beta alpha lam x : ℝ} (hlam : 0 < lam) (hx : 0 < x) (u : ℝ) :
    ‖((lam ^ beta : ℝ) : ℂ)⁻¹ * dirichletSum ⌊lam ^ beta * x⌋.toNat (u / lam ^ alpha)‖ ≤ x := by
  have hb_pos : 0 < lam ^ beta := Real.rpow_pos_of_pos hlam beta
  rw [norm_mul, norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hb_pos]
  have h1 := norm_dirichletSum_le_nat ⌊lam ^ beta * x⌋.toNat (u / lam ^ alpha)
  have hn_le : (⌊lam ^ beta * x⌋.toNat : ℝ) ≤ lam ^ beta * x := by
    have hnn : 0 ≤ ⌊lam ^ beta * x⌋ := Int.floor_nonneg.mpr (mul_pos hb_pos hx).le
    exact_mod_cast (Int.toNat_of_nonneg hnn).symm ▸ Int.floor_le (lam ^ beta * x)
  calc (lam ^ beta)⁻¹ * ‖dirichletSum ⌊lam ^ beta * x⌋.toNat (u / lam ^ alpha)‖
      ≤ (lam ^ beta)⁻¹ * (lam ^ beta * x) :=
        mul_le_mul_of_nonneg_left (h1.trans hn_le) (by positivity)
    _ = x := by field_simp [hb_pos.ne']

/-- Super-linear scaling limit of normalized Dirichlet pair for $0 < \beta < \alpha$. -/
theorem tendsto_dirichlet_super_pair {beta alpha x y : ℝ} (hbeta : 0 < beta) (hlt : beta < alpha)
    (hx : 0 < x) (hy : 0 < y) (u : ℝ) :
    Tendsto (fun lam : ℝ ↦
        ((lam ^ beta : ℝ) : ℂ)⁻¹ * dirichletSum ⌊lam ^ beta * x⌋.toNat (u / lam ^ alpha) *
          starRingEnd ℂ
            (((lam ^ beta : ℝ) : ℂ)⁻¹ * dirichletSum ⌊lam ^ beta * y⌋.toNat (u / lam ^ alpha)))
      atTop (𝓝 ((x * y : ℝ) : ℂ)) := by
  have hratio : 1 < alpha / beta := (one_lt_div hbeta).mpr hlt
  have hsub : ∀ {z : ℝ}, 0 < z → Tendsto (fun lam : ℝ ↦
      ((lam ^ beta : ℝ) : ℂ)⁻¹ * dirichletSum ⌊lam ^ beta * z⌋.toNat (u / lam ^ alpha))
      atTop (𝓝 (z : ℂ)) := fun {z} hz ↦ by
    refine ((tendsto_dirichletSum_superScaled u hz hratio).comp
      (tendsto_rpow_atTop hbeta)).congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with lam hlam
    dsimp only [Function.comp_apply]
    rw [← Real.rpow_mul hlam.le, mul_div_cancel₀ alpha hbeta.ne']
  have hy_conj := (Complex.continuous_conj.tendsto _).comp (hsub hy)
  simpa [Complex.ofReal_mul] using (hsub hx).mul hy_conj

end DirichletScaling

end Papers.arxiv_2301_02015
