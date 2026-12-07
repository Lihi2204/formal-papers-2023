module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Frederik Broucke, Athanasios Kouroupis,
   Karl-Mikael Perfekt, "A note on Bohr’s theorem for Beurling integer systems",
   arXiv:2301.11782, https://arxiv.org/abs/2301.11782v3, DOI:
   https://doi.org/10.1007/s00208-023-02756-x. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.NumberTheory.LSeries.Beurling.Bohr
public import PaperLib.NumberTheory.LSeries.Beurling.Zeta

import Mathlib.Analysis.Real.Pi.Bounds

/-!
# Gaussian-Smoothed Perron Inversion Density for Beurling Systems

This module proves the Gaussian-smoothed Perron inversion asymptotic for the Beurling integer
counting function `Beurling.integerCounting`: whenever a Beurling prime set $P$ with
$\sigma_c(\zeta_P) \le 1$ satisfies $\zeta_P(s) = s e^{Z(s)} / (s - 1)$ on $\{\mathrm{Re}(s) > 1\}$
with $Z$ holomorphic on $\{\mathrm{Re}(s) > 1/2\}$ and
$\lVert Z(\sigma + i t) \rVert \ll_{\sigma_0} \sqrt{\log(|t| + 2)}$ for $\sigma \ge \sigma_0 > 1/2$,
the integer counting function satisfies $N_P(x) = a x + O_\varepsilon(x^{1/2 + \varepsilon})$ for
$a = \mathrm{Re}(e^{Z(1)}) > 0$ and every $\varepsilon > 0$.

## Main declarations

- `Papers.arxiv_2301_11782.gaussPerronKernel_eq_gaussianCDF`,
  `Papers.arxiv_2301_11782.gaussPerronKernel_im_eq_zero`,
  `Papers.arxiv_2301_11782.gaussPerronKernel_re_nonneg`,
  `Papers.arxiv_2301_11782.gaussPerronKernel_re_le_one`,
  `Papers.arxiv_2301_11782.gaussPerronKernel_zero`: exact Gaussian cumulative distribution
  representation of `Beurling.gaussPerronKernel`, establishing real-valuedness, $[0, 1]$-range, and
  value $1/2$ at $y = 0$.
- `Papers.arxiv_2301_11782.exp_Z_one_real_pos`: positivity and realness of the residue
  $a = \mathrm{Re}(e^{Z(1)}) > 0$ from the Dirichlet-series identity on $\{\mathrm{Re}(s) > 1\}$.
- `Papers.arxiv_2301_11782.integerCounting_sub_mul_le_of_expZ`,
  `Papers.arxiv_2301_11782.integerCounting_isBigO_of_expZ`: quantitative and asymptotic Perron
  density bounds $\lvert N_P(x) - a x \rvert \le C x^{1/2 + \varepsilon}$ for all $x \ge 1$ and
  $\varepsilon > 0$.

## Source correspondence

- `D12.tex`, Theorem 1.3, part `(iv)`, and proof line 367.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2301_11782

open PaperLib.Beurling Complex Filter Finset MeasureTheory Set
open scoped Topology

/-! ### 1. Gaussian CDF Representation of `Beurling.gaussPerronKernel` -/

private lemma integrable_gaussian_density {Ω : ℝ} (hΩ : 0 < Ω) :
    Integrable (fun u : ℝ ↦ (Ω / (2 * Real.sqrt Real.pi)) * Real.exp (-((Ω * u / 2) ^ 2))) := by
  have hb : 0 < (Ω / 2) ^ 2 := by positivity
  refine ((integrable_exp_neg_mul_sq hb).const_mul (Ω / (2 * Real.sqrt Real.pi))).congr
    (Filter.Eventually.of_forall fun u ↦ ?_)
  ring_nf

private lemma integral_gaussian_density {Ω : ℝ} (hΩ : 0 < Ω) :
    ∫ u : ℝ, (Ω / (2 * Real.sqrt Real.pi)) * Real.exp (-((Ω * u / 2) ^ 2)) = 1 := by
  have heq : (fun u : ℝ ↦ (Ω / (2 * Real.sqrt Real.pi)) * Real.exp (-((Ω * u / 2) ^ 2))) =
      fun u : ℝ ↦ (Ω / (2 * Real.sqrt Real.pi)) * Real.exp (-((Ω / 2) ^ 2) * u ^ 2) := by
    ext u; congr 2; ring
  rw [heq, integral_const_mul, integral_gaussian ((Ω / 2) ^ 2)]
  have hsq : Real.sqrt (Real.pi / (Ω / 2) ^ 2) = 2 * Real.sqrt Real.pi / Ω := by
    rw [Real.sqrt_div Real.pi_nonneg, Real.sqrt_sq (by positivity)]; field_simp [hΩ.ne']
  rw [hsq]
  have hpi_ne : Real.sqrt Real.pi ≠ 0 := (Real.sqrt_pos.mpr Real.pi_pos).ne'
  field_simp [hΩ.ne', hpi_ne]

private lemma integral_gaussian_density_Iic_zero {Ω : ℝ} (hΩ : 0 < Ω) :
    ∫ u in Set.Iic (0 : ℝ),
      (Ω / (2 * Real.sqrt Real.pi)) * Real.exp (-((Ω * u / 2) ^ 2)) = 1 / 2 := by
  let f : ℝ → ℝ := fun u ↦ (Ω / (2 * Real.sqrt Real.pi)) * Real.exp (-((Ω * u / 2) ^ 2))
  have hf_even : ∀ u : ℝ, f (-u) = f u := fun u ↦ by simp only [f]; congr 2; ring
  have hIic_eq_Ioi : (∫ u in Set.Iic (0 : ℝ), f u) = ∫ u in Set.Ioi (0 : ℝ), f u := by
    have hneg := integral_comp_neg_Ioi (c := (0 : ℝ)) (f := f)
    simp only [neg_zero] at hneg
    rw [← hneg]
    exact setIntegral_congr_fun measurableSet_Ioi fun u _ ↦ hf_even u
  have hfull : (∫ u in Set.Ioi (0 : ℝ), f u) + (∫ u in Set.Iic (0 : ℝ), f u) = 1 := by
    rw [← Set.compl_Ioi,
      MeasureTheory.integral_add_compl measurableSet_Ioi (integrable_gaussian_density hΩ)]
    exact integral_gaussian_density hΩ
  linarith

private lemma hasDerivAt_gaussPerronKernel (y : ℝ) {Ω c : ℝ} (hΩ : 0 < Ω) (hc : 0 < c) :
    HasDerivAt (fun x : ℝ ↦ gaussPerronKernel x Ω c)
      ((((Ω / (2 * Real.sqrt Real.pi)) * Real.exp (-((Ω * y / 2) ^ 2)) : ℝ) : ℂ)) y := by
  let F : ℝ → ℝ → ℂ := fun x t ↦ gaussPerronIntegrand x Ω c t
  let F' : ℝ → ℝ → ℂ := fun x t ↦
    Complex.exp ((x : ℂ) * ((c : ℂ) + (t : ℂ) * I) + (((c : ℂ) + (t : ℂ) * I) / (Ω : ℂ)) ^ 2)
  let bound : ℝ → ℝ := fun t ↦
    Real.exp ((|y| + 1) * c + c ^ 2 / Ω ^ 2) * Real.exp (-(1 / Ω ^ 2) * t ^ 2)
  have hs : Metric.ball y 1 ∈ 𝓝 y := Metric.ball_mem_nhds y zero_lt_one
  have hF_meas : ∀ᶠ x in 𝓝 y, AEStronglyMeasurable (F x) volume :=
    Filter.Eventually.of_forall fun x ↦ (integrable_gaussPerronIntegrand hΩ hc.ne').1
  have hF_int : Integrable (F y) volume := integrable_gaussPerronIntegrand hΩ hc.ne'
  have hF'_meas : AEStronglyMeasurable (F' y) volume :=
    (by fun_prop : Continuous (F' y)).aestronglyMeasurable
  have hbound_int : Integrable bound volume :=
    (integrable_exp_neg_mul_sq (by positivity : 0 < 1 / Ω ^ 2)).const_mul _
  have h_bound : ∀ᵐ t ∂volume, ∀ x ∈ Metric.ball y 1, ‖F' x t‖ ≤ bound t :=
    Filter.Eventually.of_forall fun t x hx ↦ by
      have hx_le : x ≤ |y| + 1 := by
        have hdist : |x - y| < 1 := by simpa [Real.dist_eq] using Metric.mem_ball.mp hx
        linarith [(abs_lt.mp hdist).2, le_abs_self y]
      have hre : ((x : ℂ) * ((c : ℂ) + (t : ℂ) * I) +
          (((c : ℂ) + (t : ℂ) * I) / (Ω : ℂ)) ^ 2).re =
          x * c + c ^ 2 / Ω ^ 2 + -(1 / Ω ^ 2) * t ^ 2 := by
        have hsq : (((c : ℂ) + (t : ℂ) * I) / (Ω : ℂ)) ^ 2 =
            ((c : ℂ) + (t : ℂ) * I) ^ 2 / ((Ω ^ 2 : ℝ) : ℂ) := by push_cast; rw [div_pow]
        have hw2 : (((c : ℂ) + (t : ℂ) * I) ^ 2).re = c ^ 2 - t ^ 2 := by rw [sq]; simp [sq]
        rw [hsq, Complex.add_re, Complex.div_ofReal_re, hw2]; simp; ring
      simp only [F', bound, Complex.norm_exp, hre, Real.exp_add]
      have hmul : Real.exp (x * c) ≤ Real.exp ((|y| + 1) * c) :=
        Real.exp_le_exp.mpr (by nlinarith)
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right hmul (Real.exp_nonneg _)) (Real.exp_nonneg _)
  have h_diff : ∀ᵐ t ∂volume, ∀ x ∈ Metric.ball y 1, HasDerivAt (F · t) (F' x t) x :=
    Filter.Eventually.of_forall fun t x _ ↦ by
      set w : ℂ := (c : ℂ) + (t : ℂ) * I
      have hw : w ≠ 0 := fun h ↦ hc.ne' (by simpa [w] using congrArg Complex.re h)
      have hlin : HasDerivAt (fun u : ℝ ↦ (u : ℂ) * w + (w / (Ω : ℂ)) ^ 2) w x := by
        simpa using ((Complex.ofRealCLM.hasDerivAt (x := x)).mul_const w).add_const
          ((w / (Ω : ℂ)) ^ 2)
      have hdiv := hlin.cexp.div_const w
      have hF_eq : (fun u : ℝ ↦ F u t) = fun u : ℝ ↦
          Complex.exp ((u : ℂ) * w + (w / (Ω : ℂ)) ^ 2) / w := by
        ext u; simp only [F, gaussPerronIntegrand_def, w]
      rw [hF_eq]
      exact hdiv.congr_deriv (by simp only [F', w]; exact mul_div_cancel_right₀ _ hw)
  have hderiv_int := (hasDerivAt_integral_of_dominated_loc_of_deriv_le hs hF_meas hF_int hF'_meas
    h_bound hbound_int h_diff).2
  have hker_deriv : HasDerivAt (fun x : ℝ ↦ gaussPerronKernel x Ω c)
      (((2 * Real.pi : ℝ) : ℂ)⁻¹ * ∫ t : ℝ, F' y t) y := by
    have hfun : (fun x : ℝ ↦ gaussPerronKernel x Ω c) =
        fun x : ℝ ↦ ((2 * Real.pi : ℝ) : ℂ)⁻¹ * ∫ t : ℝ, F x t :=
      funext fun x ↦ gaussPerronKernel_def x Ω c
    rw [hfun]
    exact hderiv_int.const_mul _
  refine hker_deriv.congr_deriv ?_
  have hΩ_ne : (Ω : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hΩ.ne'
  have hb_re : (-(1 : ℂ) / (Ω : ℂ) ^ 2).re < 0 := by
    have : -(1 : ℂ) / (Ω : ℂ) ^ 2 = ((-(1 / Ω ^ 2) : ℝ) : ℂ) := by push_cast; ring
    rw [this, Complex.ofReal_re]
    exact neg_lt_zero.mpr (by positivity)
  have hF'_quad : ∀ t : ℝ, F' y t = Complex.exp ((-(1 : ℂ) / (Ω : ℂ) ^ 2) * (t : ℂ) ^ 2 +
      ((y : ℂ) * I + 2 * (c : ℂ) * I / (Ω : ℂ) ^ 2) * (t : ℂ) +
      ((y : ℂ) * (c : ℂ) + (c : ℂ) ^ 2 / (Ω : ℂ) ^ 2)) := fun t ↦ by
    simp only [F']; congr 1
    field_simp [hΩ_ne]
    linear_combination ((t : ℂ) ^ 2) * Complex.I_sq
  simp_rw [hF'_quad]
  rw [integral_cexp_quadratic hb_re]
  have hneg_b : -(-(1 : ℂ) / (Ω : ℂ) ^ 2) = (((1 / Ω ^ 2 : ℝ) : ℂ)) := by push_cast; ring
  have hpi_div : (Real.pi : ℂ) / -(-(1 : ℂ) / (Ω : ℂ) ^ 2) = (((Real.pi * Ω ^ 2 : ℝ) : ℂ)) := by
    rw [hneg_b]; push_cast; field_simp [hΩ_ne]
  have hcpow_eq : ((Real.pi : ℂ) / -(-(1 : ℂ) / (Ω : ℂ) ^ 2)) ^ (1 / 2 : ℂ) =
      ((Real.sqrt Real.pi * Ω : ℝ) : ℂ) := by
    rw [hpi_div, show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by push_cast; rfl,
      ← Complex.ofReal_cpow (by positivity : (0 : ℝ) ≤ Real.pi * Ω ^ 2),
      ← Real.sqrt_eq_rpow, Real.sqrt_mul Real.pi_nonneg, Real.sqrt_sq hΩ.le]
  have hexp_arg : ((y : ℂ) * (c : ℂ) + (c : ℂ) ^ 2 / (Ω : ℂ) ^ 2) -
      ((y : ℂ) * I + 2 * (c : ℂ) * I / (Ω : ℂ) ^ 2) ^ 2 / (4 * (-(1 : ℂ) / (Ω : ℂ) ^ 2)) =
      ((-((Ω * y / 2) ^ 2) : ℝ) : ℂ) := by
    have hI2 : I ^ 2 = -1 := Complex.I_sq
    push_cast
    field_simp [hΩ_ne]
    ring_nf
    rw [hI2]
    ring
  rw [hcpow_eq, hexp_arg, ← Complex.ofReal_exp]
  have hpi_ne : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  have hsqrt_pi_ne : (Real.sqrt Real.pi : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr Real.pi_pos).ne'
  have hsqrt_sq : (Real.sqrt Real.pi : ℂ) ^ 2 = (Real.pi : ℂ) := by
    norm_cast; exact Real.sq_sqrt Real.pi_nonneg
  push_cast
  field_simp [hpi_ne, hsqrt_pi_ne]
  rw [hsqrt_sq]

private lemma hasDerivAt_gaussianCDF (y : ℝ) {Ω : ℝ} (hΩ : 0 < Ω) :
    HasDerivAt
      (fun x : ℝ ↦ ∫ u in Set.Iic x,
        (Ω / (2 * Real.sqrt Real.pi)) * Real.exp (-((Ω * u / 2) ^ 2)))
      ((Ω / (2 * Real.sqrt Real.pi)) * Real.exp (-((Ω * y / 2) ^ 2))) y := by
  let f : ℝ → ℝ := fun u ↦ (Ω / (2 * Real.sqrt Real.pi)) * Real.exp (-((Ω * u / 2) ^ 2))
  have hf_int : Integrable f := integrable_gaussian_density hΩ
  have hf_cont : Continuous f := by fun_prop
  have hsplit : ∀ x : ℝ, (∫ u in Set.Iic x, f u) =
      (∫ u in Set.Iic (0 : ℝ), f u) + ∫ u in (0 : ℝ)..x, f u := fun x ↦ by
    rcases le_total 0 x with hx | hx
    · rw [intervalIntegral.integral_of_le hx, ← Set.Iic_union_Ioc_eq_Iic hx,
        MeasureTheory.setIntegral_union (Set.Iic_disjoint_Ioc le_rfl) measurableSet_Ioc
          hf_int.integrableOn hf_int.integrableOn]
    · rw [intervalIntegral.integral_of_ge hx]
      have hadd := MeasureTheory.setIntegral_union (Set.Iic_disjoint_Ioc le_rfl) measurableSet_Ioc
        (hf_int.integrableOn (s := Set.Iic x)) (hf_int.integrableOn (s := Set.Ioc x 0))
      rw [Set.Iic_union_Ioc_eq_Iic hx] at hadd; linarith
  rw [show (fun x : ℝ ↦ ∫ u in Set.Iic x, f u) =
      fun x : ℝ ↦ (∫ u in Set.Iic (0 : ℝ), f u) + ∫ u in (0 : ℝ)..x, f u from funext hsplit]
  exact (intervalIntegral.integral_hasDerivAt_right (hf_cont.intervalIntegrable 0 y)
    (hf_cont.stronglyMeasurableAtFilter _ _) hf_cont.continuousAt).const_add _

private lemma tendsto_gaussianCDF_atBot {Ω : ℝ} (hΩ : 0 < Ω) :
    Tendsto (fun y : ℝ ↦ ∫ u in Set.Iic y,
      (Ω / (2 * Real.sqrt Real.pi)) * Real.exp (-((Ω * u / 2) ^ 2))) atBot (nhds 0) := by
  let f : ℝ → ℝ := fun u ↦ (Ω / (2 * Real.sqrt Real.pi)) * Real.exp (-((Ω * u / 2) ^ 2))
  have hf_int : Integrable f := integrable_gaussian_density hΩ
  rw [show (fun y : ℝ ↦ ∫ u in Set.Iic y, f u) = fun y : ℝ ↦ ∫ u : ℝ, (Set.Iic y).indicator f u
      from funext fun y ↦ (MeasureTheory.integral_indicator measurableSet_Iic).symm,
    show (0 : ℝ) = ∫ _ : ℝ, (0 : ℝ) by simp]
  refine MeasureTheory.tendsto_integral_filter_of_dominated_convergence
    (fun u ↦ ‖f u‖)
    (Filter.Eventually.of_forall fun y ↦ hf_int.1.indicator measurableSet_Iic)
    (Filter.Eventually.of_forall fun y ↦ Filter.Eventually.of_forall fun u ↦ by
      by_cases hu : u ∈ Set.Iic y <;> simp [hu])
    hf_int.norm ?_
  refine Filter.Eventually.of_forall fun u ↦ tendsto_const_nhds.congr' ?_
  filter_upwards [Filter.eventually_lt_atBot u] with y hy
  have hnot : u ∉ Set.Iic y := not_le.mpr hy
  simp [Set.indicator_of_notMem hnot]

private lemma tendsto_gaussPerronKernel_atBot {Ω c : ℝ} (hΩ : 0 < Ω) (hc : 0 < c) :
    Tendsto (fun y : ℝ ↦ gaussPerronKernel y Ω c) atBot (nhds 0) := by
  have hlim : Tendsto (fun y : ℝ ↦ 2 * Real.exp (-((y * Ω / 2) ^ 2))) atBot (nhds 0) := by
    have hsq : Tendsto (fun y : ℝ ↦ (y * Ω / 2) ^ 2) atBot atTop := by
      have hlin : Tendsto (fun y : ℝ ↦ y * Ω / 2) atBot atBot :=
        (tendsto_id.atBot_mul_const hΩ).atBot_div_const zero_lt_two
      have hpow : Tendsto (fun z : ℝ ↦ z ^ 2) atBot atTop := by
        simpa only [Function.comp_def, neg_sq] using
          (tendsto_pow_atTop (α := ℝ) two_ne_zero).comp tendsto_neg_atBot_atTop
      exact hpow.comp hlin
    simpa using (Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp hsq)).const_mul 2
  refine squeeze_zero_norm' ?_ hlim
  filter_upwards [Filter.eventually_lt_atBot (-(2 / Ω))] with y hy
  have hy_neg : y < 0 := hy.trans (neg_lt_zero.mpr (by positivity))
  have hprod : 2 ≤ |y| * Ω := by
    rw [abs_of_neg hy_neg]
    have := (div_lt_iff₀ hΩ).mp (by linarith : 2 / Ω < -y)
    linarith
  simpa [hy_neg.not_gt] using norm_gaussPerronKernel_sub_indicator_le hy_neg.ne hΩ hc hprod

/-- **Gaussian CDF representation of `Beurling.gaussPerronKernel`.**
For all $y \in \mathbb{R}$, $\Omega > 0$, and $c > 0$,
$$J(y, \Omega, c) = \int_{-\infty}^{y} \frac{\Omega}{2\sqrt{\pi}} e^{-(\Omega u / 2)^2}\,du.$$ -/
theorem gaussPerronKernel_eq_gaussianCDF (y : ℝ) {Ω c : ℝ} (hΩ : 0 < Ω) (hc : 0 < c) :
    gaussPerronKernel y Ω c =
      ((∫ u in Set.Iic y,
        (Ω / (2 * Real.sqrt Real.pi)) * Real.exp (-((Ω * u / 2) ^ 2)) : ℝ) : ℂ) := by
  let G : ℝ → ℝ := fun x ↦
    ∫ u in Set.Iic x, (Ω / (2 * Real.sqrt Real.pi)) * Real.exp (-((Ω * u / 2) ^ 2))
  let D : ℝ → ℂ := fun x ↦ gaussPerronKernel x Ω c - (G x : ℂ)
  have hD_deriv : ∀ x : ℝ, HasDerivAt D 0 x := fun x ↦ by
    have h1 := hasDerivAt_gaussPerronKernel x hΩ hc
    have h2 := (hasDerivAt_gaussianCDF x hΩ).ofReal_comp
    have hsub : HasDerivAt D
        ((((Ω / (2 * Real.sqrt Real.pi)) * Real.exp (-((Ω * x / 2) ^ 2)) : ℝ) : ℂ) -
          (((Ω / (2 * Real.sqrt Real.pi)) * Real.exp (-((Ω * x / 2) ^ 2)) : ℝ) : ℂ)) x :=
      h1.sub h2
    rwa [sub_self] at hsub
  have hD_const : ∀ x : ℝ, D x = D y := fun x ↦
    is_const_of_deriv_eq_zero (fun z ↦ (hD_deriv z).differentiableAt)
      (fun z ↦ (hD_deriv z).deriv) x y
  have hD_tendsto : Tendsto D atBot (nhds 0) := by
    simpa [D, G] using (tendsto_gaussPerronKernel_atBot hΩ hc).sub
      ((Complex.continuous_ofReal.tendsto 0).comp (tendsto_gaussianCDF_atBot hΩ))
  exact sub_eq_zero.mp (tendsto_nhds_unique
    (tendsto_const_nhds.congr fun x ↦ (hD_const x).symm) hD_tendsto)

/-- For $\Omega > 0$ and $c > 0$, `Beurling.gaussPerronKernel y Ω c` is real. -/
theorem gaussPerronKernel_im_eq_zero (y : ℝ) {Ω c : ℝ} (hΩ : 0 < Ω) (hc : 0 < c) :
    (gaussPerronKernel y Ω c).im = 0 := by
  rw [gaussPerronKernel_eq_gaussianCDF y hΩ hc, Complex.ofReal_im]

/-- For $\Omega > 0$ and $c > 0$, `Beurling.gaussPerronKernel y Ω c` has nonnegative real part. -/
theorem gaussPerronKernel_re_nonneg (y : ℝ) {Ω c : ℝ} (hΩ : 0 < Ω) (hc : 0 < c) :
    0 ≤ (gaussPerronKernel y Ω c).re := by
  rw [gaussPerronKernel_eq_gaussianCDF y hΩ hc, Complex.ofReal_re]
  exact setIntegral_nonneg measurableSet_Iic fun _ _ ↦ by positivity

/-- For $\Omega > 0$ and $c > 0$, `Beurling.gaussPerronKernel y Ω c` has real part at most $1$. -/
theorem gaussPerronKernel_re_le_one (y : ℝ) {Ω c : ℝ} (hΩ : 0 < Ω) (hc : 0 < c) :
    (gaussPerronKernel y Ω c).re ≤ 1 := by
  rw [gaussPerronKernel_eq_gaussianCDF y hΩ hc, Complex.ofReal_re,
    ← integral_gaussian_density hΩ]
  exact setIntegral_le_integral (integrable_gaussian_density hΩ)
    (Filter.Eventually.of_forall fun _ ↦ by positivity)

/-- Exact evaluation at $y = 0$: for $\Omega > 0$ and $c > 0$, `gaussPerronKernel 0 Ω c = 1 / 2`. -/
theorem gaussPerronKernel_zero {Ω c : ℝ} (hΩ : 0 < Ω) (hc : 0 < c) :
    gaussPerronKernel 0 Ω c = 1 / 2 := by
  rw [gaussPerronKernel_eq_gaussianCDF 0 hΩ hc, integral_gaussian_density_Iic_zero hΩ]
  push_cast; rfl

/-! ### 2. Positivity and Realness of the Residue $e^{Z(1)}$ -/

/-- If a Beurling prime set $P$ with $\sigma_c(\zeta_P) \le 1$ satisfies
$\zeta_P(s) = s e^{Z(s)} / (s - 1)$ on $\{\mathrm{Re}(s) > 1\}$ with $Z$ holomorphic on
$\{\mathrm{Re}(s) > 1/2\}$, then $e^{Z(1)}$ is real and strictly positive. -/
theorem exp_Z_one_real_pos {P : Set ℝ} (hP : IsPrimeSet P) (hσ : zetaAbscissa P ≤ 1)
    {Z : ℂ → ℂ} (hZ_diff : DifferentiableOn ℂ Z {s : ℂ | 1 / 2 < s.re})
    (hZ_eq : ∀ s : ℂ, 1 < s.re → zeta P s = s * Complex.exp (Z s) / (s - 1)) :
    (Complex.exp (Z 1)).im = 0 ∧ 0 < (Complex.exp (Z 1)).re := by
  have hreal_gt : ∀ σ : ℝ, 1 < σ →
      (Complex.exp (Z (σ : ℂ))).im = 0 ∧ 0 ≤ (Complex.exp (Z (σ : ℂ))).re := fun σ hσ1 ↦ by
    have hσ_ne : (σ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (zero_lt_one.trans hσ1).ne'
    have hσ1_ne : (σ : ℂ) - 1 ≠ 0 := sub_ne_zero.mpr (Complex.ofReal_ne_one.mpr hσ1.ne')
    have hexp_eq : Complex.exp (Z (σ : ℂ)) = (((σ - 1) / σ : ℝ) : ℂ) * zeta P (σ : ℂ) := by
      rw [hZ_eq (σ : ℂ) (by simpa using hσ1)]; push_cast; field_simp [hσ_ne, hσ1_ne]
    have habsc : zetaAbscissa P < (((σ : ℂ)).re : EReal) :=
      hσ.trans_lt (by
        rw [Complex.ofReal_re, show (1 : EReal) = ((1 : ℝ) : EReal) from rfl, EReal.coe_lt_coe_iff]
        exact hσ1)
    have htsum : zeta P (σ : ℂ) = ∑' ν : integers P, (((ν : ℝ) ^ (-σ) : ℝ) : ℂ) := by
      rw [zeta_eq_tsum hP habsc]
      refine tsum_congr fun ν ↦ ?_
      rw [← Complex.ofReal_neg, Complex.ofReal_cpow (hP.pos_of_mem_integers ν.2).le]
    have htsum_coe : (∑' ν : integers P, (((ν : ℝ) ^ (-σ) : ℝ) : ℂ)) =
        ((∑' ν : integers P, (ν : ℝ) ^ (-σ) : ℝ) : ℂ) :=
      (Complex.ofReal_tsum (f := fun ν : integers P ↦ (ν : ℝ) ^ (-σ))).symm
    rw [hexp_eq, htsum, htsum_coe, ← Complex.ofReal_mul, Complex.ofReal_im, Complex.ofReal_re]
    exact ⟨rfl, mul_nonneg (div_nonneg (by linarith) (by linarith))
      (tsum_nonneg fun ν ↦ Real.rpow_nonneg (hP.pos_of_mem_integers ν.2).le _)⟩
  have hcont_at1 : ContinuousAt (fun x : ℝ ↦ Complex.exp (Z (x : ℂ))) 1 := by
    have hopen : IsOpen {s : ℂ | 1 / 2 < s.re} := isOpen_lt continuous_const Complex.continuous_re
    have h1_mem : (1 : ℂ) ∈ {s : ℂ | 1 / 2 < s.re} := by simp; norm_num
    have hZ_cont : ContinuousAt (fun s : ℂ ↦ Complex.exp (Z s)) ((1 : ℝ) : ℂ) := by
      simpa using (hZ_diff.cexp.differentiableAt (hopen.mem_nhds h1_mem)).continuousAt
    exact hZ_cont.comp (Complex.continuous_ofReal.continuousAt (x := (1 : ℝ)))
  have htend_seq : Tendsto (fun n : ℕ ↦ (1 : ℝ) + ((n : ℝ) + 1)⁻¹) atTop (nhds 1) := by
    have h0 : Tendsto (fun n : ℕ ↦ ((n : ℝ) + 1)⁻¹) atTop (nhds 0) :=
      tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
    simpa only [add_zero] using (tendsto_const_nhds (x := (1 : ℝ))).add h0
  have htend_val : Tendsto (fun n : ℕ ↦ Complex.exp (Z (((1 : ℝ) + ((n : ℝ) + 1)⁻¹ : ℝ) : ℂ)))
      atTop (nhds (Complex.exp (Z 1))) := by
    have hcomp := hcont_at1.tendsto.comp htend_seq
    simpa only [Function.comp_def, Complex.ofReal_one] using hcomp
  have hgt : ∀ n : ℕ, 1 < (1 : ℝ) + ((n : ℝ) + 1)⁻¹ := fun n ↦
    by linarith [inv_pos.mpr (by positivity : (0 : ℝ) < (n : ℝ) + 1)]
  have him_zero : (Complex.exp (Z 1)).im = 0 :=
    tendsto_nhds_unique ((Complex.continuous_im.tendsto _).comp htend_val)
      (tendsto_const_nhds.congr fun n ↦ (hreal_gt _ (hgt n)).1.symm)
  have hre_nonneg : 0 ≤ (Complex.exp (Z 1)).re :=
    ge_of_tendsto' ((Complex.continuous_re.tendsto _).comp htend_val) fun n ↦ (hreal_gt _ (hgt n)).2
  exact ⟨him_zero, lt_of_le_of_ne hre_nonneg
    fun h0 ↦ Complex.exp_ne_zero (Z 1) (Complex.ext h0.symm him_zero)⟩

/-! ### 3. Vertical Integral Helpers -/

private lemma ofReal_add_mul_I_ne_zero {x : ℝ} (hx : x ≠ 0) (t : ℝ) :
    (x : ℂ) + (t : ℂ) * I ≠ 0 :=
  fun h ↦ hx (by simpa using congrArg Complex.re h)

private lemma continuous_one_add_abs_rpow (α : ℝ) : Continuous (fun t : ℝ ↦ (1 + |t|) ^ α) :=
  continuous_iff_continuousAt.mpr fun _ ↦
    (Real.continuousAt_rpow_const _ _ (Or.inl (by positivity))).comp
      (Continuous.continuousAt (by fun_prop))

private lemma integrable_one_add_abs_mul_exp_neg_div_sq {Ω : ℝ} (hΩ : 0 < Ω) :
    Integrable (fun t : ℝ ↦ (1 + |t|) * Real.exp (-(t ^ 2 / Ω ^ 2))) := by
  refine ((integrable_exp_neg_mul_sq (by positivity : 0 < 1 / (2 * Ω ^ 2))).const_mul
    ((1 + Ω) * Real.exp (1 / 2))).mono' (by fun_prop) (Filter.Eventually.of_forall fun t ↦ ?_)
  rw [Real.norm_of_nonneg (by positivity)]
  have h1 : 1 + |t| ≤ (1 + Ω) * (1 + |t| / Ω) := by
    have := mul_div_cancel₀ |t| hΩ.ne'; nlinarith [abs_nonneg t]
  have h2 : 1 + |t| / Ω ≤ Real.exp (1 / 2 + (|t| / Ω) ^ 2 / 2) :=
    (add_comm (|t| / Ω) 1 ▸ Real.add_one_le_exp (|t| / Ω)).trans
      (Real.exp_le_exp.mpr (by nlinarith [sq_nonneg (|t| / Ω - 1)]))
  calc (1 + |t|) * Real.exp (-(t ^ 2 / Ω ^ 2))
      ≤ (1 + Ω) * Real.exp (1 / 2 + (|t| / Ω) ^ 2 / 2) * Real.exp (-(t ^ 2 / Ω ^ 2)) :=
        mul_le_mul_of_nonneg_right
          (h1.trans (mul_le_mul_of_nonneg_left h2 (by positivity))) (Real.exp_nonneg _)
    _ = (1 + Ω) * Real.exp (1 / 2) * Real.exp (-(1 / (2 * Ω ^ 2)) * t ^ 2) := by
        rw [mul_assoc, ← Real.exp_add, mul_assoc (1 + Ω), ← Real.exp_add, div_pow, sq_abs]
        congr 2; ring

/-! ### 4. Smoothed Beurling Integer Sum and Contour-Shift Bound -/

private lemma hasSum_gaussPerronKernel_integers {P : Set ℝ} (hP : IsPrimeSet P)
    (hσ : zetaAbscissa P ≤ 1) {y Ω : ℝ} (hy : 0 < y) (hΩ : 0 < Ω) :
    HasSum (fun ν : integers P ↦ gaussPerronKernel (Real.log (y / (ν : ℝ))) Ω 2)
      (((2 * Real.pi : ℝ) : ℂ)⁻¹ * ∫ t : ℝ, zeta P ((2 : ℂ) + (t : ℂ) * I) *
        Complex.exp ((Real.log y : ℂ) * ((2 : ℂ) + (t : ℂ) * I) +
          (((2 : ℂ) + (t : ℂ) * I) / (Ω : ℂ)) ^ 2) / ((2 : ℂ) + (t : ℂ) * I)) := by
  have : Countable (integers P) := Set.countable_coe_iff.mpr hP.countable_integers
  let G : integers P → ℝ → ℂ := fun ν t ↦ gaussPerronIntegrand (Real.log (y / (ν : ℝ))) Ω 2 t
  have hG_int : ∀ ν : integers P, Integrable (G ν) := fun _ ↦
    integrable_gaussPerronIntegrand hΩ two_ne_zero
  have habsc2 : zetaAbscissa P < (((2 : ℂ)).re : EReal) :=
    hσ.trans_lt (by rw [Complex.re_ofNat]; exact EReal.coe_lt_coe_iff.mpr one_lt_two)
  have hsum_rpow : Summable (fun ν : integers P ↦ (ν : ℝ) ^ (-(2 : ℝ))) := by
    refine (summable_norm_integers_cpow_neg hP habsc2).congr fun ν ↦ ?_
    rw [Complex.norm_cpow_eq_rpow_re_of_pos (hP.pos_of_mem_integers ν.2), neg_re, Complex.re_ofNat]
  have hint_gauss := integrable_exp_neg_mul_sq (by positivity : 0 < Ω⁻¹ ^ 2)
  have hG_norm_sum : Summable (fun ν : integers P ↦ ∫ t : ℝ, ‖G ν t‖) := by
    let K : ℝ := (Real.exp (Real.log y * 2 + 2 ^ 2 / Ω ^ 2) / 2) *
      ∫ t : ℝ, Real.exp (-(Ω⁻¹ ^ 2) * t ^ 2)
    refine (hsum_rpow.mul_right K).of_nonneg_of_le (fun _ ↦ integral_nonneg fun _ ↦ norm_nonneg _)
      fun ν ↦ ?_
    have hν_pos : 0 < (ν : ℝ) := hP.pos_of_mem_integers ν.2
    have hpt : ∀ t : ℝ, ‖G ν t‖ ≤ (ν : ℝ) ^ (-(2 : ℝ)) *
        ((Real.exp (Real.log y * 2 + 2 ^ 2 / Ω ^ 2) / 2) * Real.exp (-(Ω⁻¹ ^ 2) * t ^ 2)) :=
      fun t ↦ by
        simp only [G, norm_gaussPerronIntegrand]
        have hden : 2 ≤ Real.sqrt (2 ^ 2 + t ^ 2) :=
          (Real.sqrt_sq zero_le_two).symm.le.trans (Real.sqrt_le_sqrt (by linarith [sq_nonneg t]))
        have hlog : Real.log (y / (ν : ℝ)) * 2 + (2 ^ 2 - t ^ 2) / Ω ^ 2 =
            Real.log (ν : ℝ) * (-(2 : ℝ)) + (Real.log y * 2 + 2 ^ 2 / Ω ^ 2) +
              -(Ω⁻¹ ^ 2) * t ^ 2 := by
          rw [Real.log_div hy.ne' hν_pos.ne', inv_pow]; ring
        rw [hlog, Real.exp_add, Real.exp_add, ← Real.rpow_def_of_pos hν_pos]
        calc (ν : ℝ) ^ (-(2 : ℝ)) * Real.exp (Real.log y * 2 + 2 ^ 2 / Ω ^ 2) *
              Real.exp (-(Ω⁻¹ ^ 2) * t ^ 2) / Real.sqrt (2 ^ 2 + t ^ 2)
            ≤ (ν : ℝ) ^ (-(2 : ℝ)) * Real.exp (Real.log y * 2 + 2 ^ 2 / Ω ^ 2) *
              Real.exp (-(Ω⁻¹ ^ 2) * t ^ 2) / 2 :=
              div_le_div_of_nonneg_left (by positivity) zero_lt_two hden
          _ = (ν : ℝ) ^ (-(2 : ℝ)) *
              ((Real.exp (Real.log y * 2 + 2 ^ 2 / Ω ^ 2) / 2) *
                Real.exp (-(Ω⁻¹ ^ 2) * t ^ 2)) := by ring
    exact (integral_mono (hG_int ν).norm (hint_gauss.const_mul _ |>.const_mul _) hpt).trans_eq
      (by simp only [K]; rw [integral_const_mul, integral_const_mul])
  have hFub := MeasureTheory.hasSum_integral_of_summable_integral_norm hG_int hG_norm_sum
  have htsum_eq : ∀ t : ℝ, (∑' ν : integers P, G ν t) =
      zeta P ((2 : ℂ) + (t : ℂ) * I) *
        Complex.exp ((Real.log y : ℂ) * ((2 : ℂ) + (t : ℂ) * I) +
          (((2 : ℂ) + (t : ℂ) * I) / (Ω : ℂ)) ^ 2) / ((2 : ℂ) + (t : ℂ) * I) := fun t ↦ by
    set w : ℂ := (2 : ℂ) + (t : ℂ) * I
    have hw_absc : zetaAbscissa P < (w.re : EReal) := by simpa [w] using habsc2
    have hterm : ∀ ν : integers P, G ν t = ((ν : ℝ) : ℂ) ^ (-w) *
        (Complex.exp ((Real.log y : ℂ) * w + (w / (Ω : ℂ)) ^ 2) / w) := fun ν ↦ by
      have hν_pos : 0 < (ν : ℝ) := hP.pos_of_mem_integers ν.2
      simp only [G, gaussPerronIntegrand_def, w]
      rw [Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr hν_pos.ne'),
        ← Complex.ofReal_log hν_pos.le, Real.log_div hy.ne' hν_pos.ne',
        ← mul_div_assoc, ← Complex.exp_add]
      congr 2; push_cast; ring
    simp_rw [hterm]
    rw [tsum_mul_right, ← zeta_eq_tsum hP hw_absc, ← mul_div_assoc]
  have h1 : HasSum (fun ν : integers P ↦ gaussPerronKernel (Real.log (y / (ν : ℝ))) Ω 2)
      (((2 * Real.pi : ℝ) : ℂ)⁻¹ * ∫ t : ℝ, ∑' ν : integers P, G ν t) := by
    refine (hFub.const_smul (((2 * Real.pi : ℝ) : ℂ)⁻¹)).congr_fun fun ν ↦ ?_
    simp only [smul_eq_mul, gaussPerronKernel_def, G]
  simpa only [htsum_eq] using h1

private lemma norm_exp_Z_le_rpow {Z : ℂ → ℂ} {σ₀ α C_Z : ℝ} (hα : 0 < α)
    (hCZ : ∀ σ : ℝ, σ₀ ≤ σ → ∀ t : ℝ,
      ‖Z ((σ : ℂ) + (t : ℂ) * I)‖ ≤ C_Z * Real.sqrt (Real.log (|t| + 2)))
    {σ : ℝ} (hσ : σ₀ ≤ σ) (t : ℝ) :
    ‖Complex.exp (Z ((σ : ℂ) + (t : ℂ) * I))‖ ≤
      Real.exp (C_Z ^ 2 / α) * 2 ^ α * (1 + |t|) ^ α := by
  have hL_pos : 0 < Real.log (|t| + 2) := Real.log_pos (by linarith [abs_nonneg t])
  have hu_pos : 0 < Real.sqrt α := Real.sqrt_pos.mpr hα
  have hquad : C_Z * Real.sqrt (Real.log (|t| + 2)) ≤
      C_Z ^ 2 / α + α * Real.log (|t| + 2) := by
    have hsq_nn : 0 ≤ (C_Z / Real.sqrt α - Real.sqrt α * Real.sqrt (Real.log (|t| + 2))) ^ 2 :=
      sq_nonneg _
    have hexp_sq : (C_Z / Real.sqrt α - Real.sqrt α * Real.sqrt (Real.log (|t| + 2))) ^ 2 =
        C_Z ^ 2 / α - 2 * (C_Z * Real.sqrt (Real.log (|t| + 2))) +
          α * Real.log (|t| + 2) := by
      rw [sub_sq, div_pow, mul_pow, Real.sq_sqrt hα.le, Real.sq_sqrt hL_pos.le]
      have hcancel : 2 * (C_Z / Real.sqrt α) * (Real.sqrt α * Real.sqrt (Real.log (|t| + 2))) =
          2 * (C_Z * Real.sqrt (Real.log (|t| + 2))) := by field_simp [hu_pos.ne']
      rw [hcancel]
    have hpos1 : 0 ≤ C_Z ^ 2 / α := by positivity
    have hpos2 : 0 ≤ α * Real.log (|t| + 2) := by positivity
    linarith
  rw [Complex.norm_exp]
  have hre_le : (Z ((σ : ℂ) + (t : ℂ) * I)).re ≤ C_Z ^ 2 / α + α * Real.log (|t| + 2) :=
    (Complex.re_le_norm _).trans ((hCZ σ hσ t).trans hquad)
  calc Real.exp (Z ((σ : ℂ) + (t : ℂ) * I)).re
      ≤ Real.exp (C_Z ^ 2 / α + α * Real.log (|t| + 2)) := Real.exp_le_exp.mpr hre_le
    _ = Real.exp (C_Z ^ 2 / α) * (|t| + 2) ^ α := by
        rw [Real.exp_add, Real.rpow_def_of_pos (by linarith [abs_nonneg t]), mul_comm α]
    _ ≤ Real.exp (C_Z ^ 2 / α) * (2 * (1 + |t|)) ^ α :=
        mul_le_mul_of_nonneg_left
          (Real.rpow_le_rpow (by positivity) (by linarith [abs_nonneg t]) hα.le)
          (Real.exp_nonneg _)
    _ = Real.exp (C_Z ^ 2 / α) * 2 ^ α * (1 + |t|) ^ α := by
        rw [Real.mul_rpow zero_le_two (by positivity), mul_assoc]

private lemma norm_exp_log_gauss {y Ω σ t : ℝ} (hy_pos : 0 < y) :
    ‖Complex.exp ((Real.log y : ℂ) * ((σ : ℂ) + (t : ℂ) * I) +
        (((σ : ℂ) + (t : ℂ) * I) / (Ω : ℂ)) ^ 2)‖ =
      y ^ σ * Real.exp (σ ^ 2 / Ω ^ 2) * Real.exp (-(t ^ 2 / Ω ^ 2)) := by
  rw [Complex.norm_exp]
  have hre : ((Real.log y : ℂ) * ((σ : ℂ) + (t : ℂ) * I) +
      (((σ : ℂ) + (t : ℂ) * I) / (Ω : ℂ)) ^ 2).re =
      Real.log y * σ + σ ^ 2 / Ω ^ 2 + -(t ^ 2 / Ω ^ 2) := by
    have hsq : (((σ : ℂ) + (t : ℂ) * I) / (Ω : ℂ)) ^ 2 =
        ((σ : ℂ) + (t : ℂ) * I) ^ 2 / ((Ω ^ 2 : ℝ) : ℂ) := by push_cast; rw [div_pow]
    have hw2 : (((σ : ℂ) + (t : ℂ) * I) ^ 2).re = σ ^ 2 - t ^ 2 := by rw [sq]; simp [sq]
    rw [hsq, Complex.add_re, Complex.div_ofReal_re, hw2]; simp; ring
  rw [hre, Real.exp_add, Real.exp_add, ← Real.rpow_def_of_pos hy_pos]

private lemma norm_smoothed_sum_sub_main_le {P : Set ℝ} (hP : IsPrimeSet P)
    (hσ : zetaAbscissa P ≤ 1) {Z : ℂ → ℂ}
    (hZ_diff : DifferentiableOn ℂ Z {s : ℂ | 1 / 2 < s.re})
    (hZ_eq : ∀ s : ℂ, 1 < s.re → zeta P s = s * Complex.exp (Z s) / (s - 1))
    {σ₀ α C_Z : ℝ} (hσ₀_gt : 1 / 2 < σ₀) (hσ₀_lt : σ₀ < 1) (hα_pos : 0 < α) (hα_le : α ≤ 1)
    (hCZ : ∀ σ : ℝ, σ₀ ≤ σ → ∀ t : ℝ,
      ‖Z ((σ : ℂ) + (t : ℂ) * I)‖ ≤ C_Z * Real.sqrt (Real.log (|t| + 2)))
    {y Ω : ℝ} (hy : 1 ≤ y) (hΩ : 1 ≤ Ω) :
    ‖(∑' ν : integers P, gaussPerronKernel (Real.log (y / (ν : ℝ))) Ω 2) -
        Complex.exp (Z 1) * (y : ℂ) * Complex.exp (((Ω : ℂ) ^ 2)⁻¹)‖ ≤
      ((2 * Real.pi)⁻¹ * (Real.exp (C_Z ^ 2 / α) * 2 ^ α) * (4 / min (1 - σ₀) 1)) *
        y ^ σ₀ * Real.exp (σ₀ ^ 2 / Ω ^ 2) * Ω ^ α * (2 * Real.log (1 + Ω) + 2) := by
  have hy_pos : 0 < y := zero_lt_one.trans_le hy
  have hΩ_pos : 0 < Ω := zero_lt_one.trans_le hΩ
  rw [(hasSum_gaussPerronKernel_integers hP hσ hy_pos hΩ_pos).tsum_eq]
  let E : ℂ → ℂ := fun u ↦ Complex.exp (Z (1 + u)) *
    Complex.exp ((Real.log y : ℂ) * (1 + u) + ((1 + u) / (Ω : ℂ)) ^ 2)
  have hE0 : E 0 = Complex.exp (Z 1) * (y : ℂ) * Complex.exp (((Ω : ℂ) ^ 2)⁻¹) := by
    simp only [E, add_zero, mul_one, one_div, inv_pow, Complex.exp_add]
    rw [← Complex.ofReal_exp, Real.exp_log hy_pos]; ring
  have hright_eq : (∫ t : ℝ, zeta P ((2 : ℂ) + (t : ℂ) * I) *
        Complex.exp ((Real.log y : ℂ) * ((2 : ℂ) + (t : ℂ) * I) +
          (((2 : ℂ) + (t : ℂ) * I) / (Ω : ℂ)) ^ 2) / ((2 : ℂ) + (t : ℂ) * I)) =
      ∫ t : ℝ, E ((1 : ℂ) + (t : ℂ) * I) / ((1 : ℂ) + (t : ℂ) * I) := by
    refine integral_congr_ae (Filter.Eventually.of_forall fun t ↦ ?_)
    dsimp only [E]
    have hw_ne : (2 : ℂ) + (t : ℂ) * I ≠ 0 := ofReal_add_mul_I_ne_zero two_ne_zero t
    rw [hZ_eq _ (by simp), show ((2 : ℂ) + (t : ℂ) * I) - 1 = (1 : ℂ) + (t : ℂ) * I by ring,
      show (1 : ℂ) + ((1 : ℂ) + (t : ℂ) * I) = (2 : ℂ) + (t : ℂ) * I by ring]
    field_simp [hw_ne]
  rw [hright_eq, ← hE0]
  let U : Set ℂ := {u : ℂ | -(1 / 2 : ℝ) < u.re}
  have hU_open : IsOpen U := isOpen_lt continuous_const Complex.continuous_re
  have hstrip : {u : ℂ | σ₀ - 1 ≤ u.re ∧ u.re ≤ 1} ⊆ U := fun u hu ↦ by
    simp only [U, Set.mem_ofPred_eq]; linarith [hu.1]
  have hE_diff : DifferentiableOn ℂ E U := by
    have hZ_shift : DifferentiableOn ℂ (fun u : ℂ ↦ Z (1 + u)) U :=
      hZ_diff.comp (differentiableOn_const 1 |>.add differentiableOn_id) fun u hu ↦ by
        simp only [U, Set.mem_ofPred_eq, Complex.add_re, Complex.one_re] at hu ⊢; linarith
    exact hZ_shift.cexp.mul (Differentiable.differentiableOn (by fun_prop))
  let M : ℝ := Real.exp (C_Z ^ 2 / α) * 2 ^ α
  have hE_bd : ∀ σ ∈ Set.Icc (σ₀ - 1) (1 : ℝ), ∀ t : ℝ,
      ‖E ((σ : ℂ) + (t : ℂ) * I)‖ ≤
        (M * y ^ (2 : ℝ) * Real.exp (4 / Ω ^ 2)) * (1 + |t|) * Real.exp (-(t ^ 2 / Ω ^ 2)) := by
    intro σ hσ_mem t
    have h1σ : (1 : ℂ) + ((σ : ℂ) + (t : ℂ) * I) = (((1 + σ : ℝ) : ℂ) + (t : ℂ) * I) := by
      push_cast; ring
    have hZ_bd := norm_exp_Z_le_rpow hα_pos hCZ (by linarith [hσ_mem.1] : σ₀ ≤ 1 + σ) t
    have hrpow_le1 : (1 + |t|) ^ α ≤ 1 + |t| :=
      (Real.rpow_le_rpow_of_exponent_le (by linarith [abs_nonneg t]) hα_le).trans_eq
        (Real.rpow_one _)
    simp only [E, norm_mul, h1σ, norm_exp_log_gauss hy_pos]
    have hy_le : y ^ (1 + σ) ≤ y ^ (2 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le hy (by linarith [hσ_mem.2])
    have hsq_le : (1 + σ) ^ 2 / Ω ^ 2 ≤ 4 / Ω ^ 2 :=
      div_le_div_of_nonneg_right (by nlinarith [hσ_mem.1, hσ_mem.2]) (by positivity)
    calc ‖Complex.exp (Z (((1 + σ : ℝ) : ℂ) + (t : ℂ) * I))‖ *
          (y ^ (1 + σ) * Real.exp ((1 + σ) ^ 2 / Ω ^ 2) * Real.exp (-(t ^ 2 / Ω ^ 2)))
        ≤ (M * (1 + |t|)) *
          (y ^ (2 : ℝ) * Real.exp (4 / Ω ^ 2) * Real.exp (-(t ^ 2 / Ω ^ 2))) :=
          mul_le_mul (hZ_bd.trans (mul_le_mul_of_nonneg_left hrpow_le1 (by positivity)))
            (mul_le_mul_of_nonneg_right (mul_le_mul hy_le (Real.exp_le_exp.mpr hsq_le)
              (Real.exp_nonneg _) (by positivity)) (Real.exp_nonneg _))
            (by positivity) (by positivity)
      _ = (M * y ^ (2 : ℝ) * Real.exp (4 / Ω ^ 2)) * (1 + |t|) * Real.exp (-(t ^ 2 / Ω ^ 2)) := by
          ring
  have hshift := vertical_integral_sub_residue_eq_of_neg_pos (a := σ₀ - 1) (b := 1)
    (C := M * y ^ (2 : ℝ) * Real.exp (4 / Ω ^ 2)) (by linarith) zero_lt_one (by positivity)
    hΩ_pos hU_open hstrip hE_diff hE_bd
  rw [Complex.ofReal_one] at hshift
  rw [hshift, norm_mul,
    show ‖((2 * Real.pi : ℝ) : ℂ)⁻¹‖ = (2 * Real.pi)⁻¹ by
      rw [norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by positivity)]]
  have hη_pos : 0 < 1 - σ₀ := by linarith
  have hint_dom : Integrable (fun t : ℝ ↦
      (1 + |t|) ^ α * Real.exp (-(t ^ 2 / Ω ^ 2)) / Real.sqrt ((1 - σ₀) ^ 2 + t ^ 2)) := by
    have hcont : Continuous (fun t : ℝ ↦
        (1 + |t|) ^ α * Real.exp (-(t ^ 2 / Ω ^ 2)) / Real.sqrt ((1 - σ₀) ^ 2 + t ^ 2)) :=
      ((continuous_one_add_abs_rpow α).mul (by fun_prop)).div (by fun_prop)
        fun _ ↦ (Real.sqrt_pos.mpr (by positivity)).ne'
    refine ((integrable_one_add_abs_mul_exp_neg_div_sq hΩ_pos).const_mul (1 - σ₀)⁻¹).mono'
      hcont.aestronglyMeasurable (Filter.Eventually.of_forall fun t ↦ ?_)
    rw [Real.norm_of_nonneg (by positivity)]
    have hden : 1 - σ₀ ≤ Real.sqrt ((1 - σ₀) ^ 2 + t ^ 2) :=
      (Real.sqrt_sq hη_pos.le).symm.le.trans (Real.sqrt_le_sqrt (by linarith [sq_nonneg t]))
    have hrpow : (1 + |t|) ^ α ≤ 1 + |t| :=
      (Real.rpow_le_rpow_of_exponent_le (by linarith [abs_nonneg t]) hα_le).trans_eq
        (Real.rpow_one _)
    exact (div_le_div₀ (by positivity)
      (mul_le_mul_of_nonneg_right hrpow (Real.exp_nonneg _)) hη_pos hden).trans_eq (by ring)
  have hnorm_int : ‖∫ t : ℝ, E (((σ₀ - 1 : ℝ) : ℂ) + (t : ℂ) * I) /
        (((σ₀ - 1 : ℝ) : ℂ) + (t : ℂ) * I)‖ ≤
      M * y ^ σ₀ * Real.exp (σ₀ ^ 2 / Ω ^ 2) *
        ∫ t : ℝ, (1 + |t|) ^ α * Real.exp (-(t ^ 2 / Ω ^ 2)) /
          Real.sqrt ((1 - σ₀) ^ 2 + t ^ 2) := by
    rw [← integral_const_mul]
    refine norm_integral_le_of_norm_le (hint_dom.const_mul _)
      (Filter.Eventually.of_forall fun t ↦ ?_)
    have h1σ : (1 : ℂ) + (((σ₀ - 1 : ℝ) : ℂ) + (t : ℂ) * I) = (σ₀ : ℂ) + (t : ℂ) * I := by
      push_cast; ring
    rw [norm_div, Complex.norm_add_mul_I, show (σ₀ - 1) ^ 2 = (1 - σ₀) ^ 2 by ring]
    simp only [E, h1σ, norm_mul, norm_exp_log_gauss hy_pos]
    exact (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right
      (norm_exp_Z_le_rpow hα_pos hCZ le_rfl t) (by positivity))
      (Real.sqrt_nonneg _)).trans_eq (by ring)
  have hint_le := integral_rpow_exp_neg_div_sqrt_le hη_pos hΩ hα_pos.le hα_le
  exact (mul_le_mul_of_nonneg_left
    (hnorm_int.trans (mul_le_mul_of_nonneg_left hint_le (by positivity)))
    (by positivity)).trans_eq (by ring)

/-! ### 5. Squeezing `integerCounting` Between Smoothed Sums -/

private lemma integerCounting_eq_tsum_indicator {P : Set ℝ} (hP : IsPrimeSet P) (x : ℝ) :
    (integerCounting P x : ℝ) = ∑' ν : integers P, if (ν : ℝ) ≤ x then (1 : ℝ) else 0 := by
  classical
  have hfin : {ν : integers P | (ν : ℝ) ≤ x}.Finite :=
    ((finite_integers_inter_Iic hP x).preimage Subtype.val_injective.injOn).subset
      fun ν hν ↦ ⟨ν.2, hν⟩
  let F : Finset (integers P) := hfin.toFinset
  have htsum : (∑' ν : integers P, if (ν : ℝ) ≤ x then (1 : ℝ) else 0) = ∑ ν ∈ F, (1 : ℝ) := by
    rw [tsum_eq_sum (s := F) fun ν hν ↦ by
      have hnot : ¬ (ν : ℝ) ≤ x := fun h ↦ hν (hfin.mem_toFinset.mpr h); simp [hnot]]
    refine Finset.sum_congr rfl fun ν hν ↦ ?_
    have hle : (ν : ℝ) ≤ x := hfin.mem_toFinset.mp hν; simp [hle]
  rw [htsum, Finset.sum_const, nsmul_eq_mul, mul_one, integerCounting_def]
  congr 1
  have himg : ((integers P : Set ℝ) ∩ Set.Iic x) = Subtype.val '' (F : Set (integers P)) := by
    ext y
    simp only [Set.mem_inter_iff, SetLike.mem_coe, Set.mem_Iic, Set.mem_image, F,
      hfin.mem_toFinset, Set.mem_ofPred_eq]
    exact ⟨fun ⟨hy, hyx⟩ ↦ ⟨⟨y, hy⟩, hyx, rfl⟩, fun ⟨ν, hνx, hy⟩ ↦ hy ▸ ⟨ν.2, hνx⟩⟩
  rw [himg, Set.ncard_image_of_injective _ Subtype.val_injective, Set.ncard_coe_finset]

private lemma integerCounting_mono {P : Set ℝ} (hP : IsPrimeSet P) {x y : ℝ} (hxy : x ≤ y) :
    integerCounting P x ≤ integerCounting P y := by
  rw [integerCounting_def, integerCounting_def]
  exact Set.ncard_le_ncard (Set.inter_subset_inter_right _ (Set.Iic_subset_Iic.mpr hxy))
    (finite_integers_inter_Iic hP y)

private lemma log_le_rpow_div {x δ : ℝ} (hx : 1 ≤ x) (hδ : 0 < δ) :
    Real.log x ≤ x ^ δ / δ := by
  have h1 : δ * Real.log x ≤ x ^ δ := by
    rw [Real.rpow_def_of_pos (zero_lt_one.trans_le hx), mul_comm (Real.log x) δ]
    linarith [Real.add_one_le_exp (δ * Real.log x)]
  exact (le_div_iff₀ hδ).mpr (by linarith)

private lemma exp_sub_one_le_two_mul {u : ℝ} (hu0 : 0 ≤ u) (hu1 : u ≤ 1) :
    Real.exp u - 1 ≤ 2 * u := by
  have h1 := Real.exp_bound (x := u) (n := 2) (by rw [abs_of_nonneg hu0]; exact hu1) (by norm_num)
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, pow_zero, Nat.factorial_zero,
    Nat.cast_one, div_one, zero_add, pow_one, Nat.factorial_one] at h1
  have h2 := (abs_le.mp h1).2
  have h4 : |u| ^ 2 ≤ u := by rw [abs_of_nonneg hu0]; nlinarith
  have : Real.exp u - (1 + u) ≤ (3 / 4) * u :=
    h2.trans (by norm_num; nlinarith)
  linarith

private lemma four_sqrt_log_div_sqrt_le_one {x : ℝ} (hx : Real.exp 16 ≤ x) :
    4 * Real.sqrt (Real.log x) / Real.sqrt x ≤ 1 := by
  have hx_ge1 : 1 ≤ x := (Real.one_le_exp (by norm_num)).trans hx
  have hx_pos : 0 < x := zero_lt_one.trans_le hx_ge1
  have hlog_le : Real.log x ≤ 2 * x ^ (1 / 2 : ℝ) := by
    have := log_le_rpow_div hx_ge1 (by norm_num : (0 : ℝ) < 1 / 2); linarith
  have he8 : (32 : ℝ) ≤ Real.exp 8 := by
    have hpow : (2 : ℝ) ^ 8 ≤ (Real.exp 1) ^ 8 :=
      pow_le_pow_left₀ zero_le_two (by linarith [Real.add_one_le_exp (1 : ℝ)]) 8
    rw [← Real.exp_nat_mul] at hpow; norm_num at hpow; linarith
  have hx_half_ge : 32 ≤ x ^ (1 / 2 : ℝ) := by
    have h1 := Real.rpow_le_rpow (Real.exp_nonneg 16) hx (by norm_num : (0 : ℝ) ≤ 1 / 2)
    rw [← Real.exp_mul, show (16 : ℝ) * (1 / 2) = 8 by norm_num] at h1
    exact he8.trans h1
  have h16log : 16 * Real.log x ≤ x := by
    have hmul := mul_le_mul_of_nonneg_right hx_half_ge (by positivity : 0 ≤ x ^ (1 / 2 : ℝ))
    rw [← Real.rpow_add hx_pos, show (1 / 2 : ℝ) + 1 / 2 = 1 by norm_num, Real.rpow_one] at hmul
    linarith
  rw [div_le_iff₀ (Real.sqrt_pos.mpr hx_pos), one_mul]
  refine le_of_pow_le_pow_left₀ two_ne_zero (by positivity) ?_
  rw [mul_pow, Real.sq_sqrt (Real.log_nonneg hx_ge1), Real.sq_sqrt hx_pos.le]; linarith

private lemma upper_smoothed_sum_le {P : Set ℝ} (hP : IsPrimeSet P) (hσ : zetaAbscissa P ≤ 1)
    {x Ω Δ : ℝ} (hx_pos : 0 < x) (hΩ_pos : 0 < Ω) (hΔ_pos : 0 < Δ) (hΔΩ : 2 ≤ Δ * Ω) :
    (1 - 2 * Real.exp (-((Δ * Ω / 2) ^ 2))) * (integerCounting P x : ℝ) ≤
      (∑' ν : integers P, gaussPerronKernel (Real.log (x * Real.exp Δ / (ν : ℝ))) Ω 2).re := by
  have hsum_c := (hasSum_gaussPerronKernel_integers hP hσ (mul_pos hx_pos (Real.exp_pos Δ))
    hΩ_pos).summable
  have hsum_re : Summable (fun ν : integers P ↦
      (gaussPerronKernel (Real.log (x * Real.exp Δ / (ν : ℝ))) Ω 2).re) :=
    (Complex.reCLM.hasSum hsum_c.hasSum).summable
  have hsum_re_eq : (∑' ν : integers P,
        (gaussPerronKernel (Real.log (x * Real.exp Δ / (ν : ℝ))) Ω 2).re) =
      (∑' ν : integers P, gaussPerronKernel (Real.log (x * Real.exp Δ / (ν : ℝ))) Ω 2).re :=
    (Complex.reCLM.hasSum hsum_c.hasSum).tsum_eq
  rw [integerCounting_eq_tsum_indicator hP x, ← tsum_mul_left, ← hsum_re_eq]
  have hfin_ind : Summable (fun ν : integers P ↦
      (1 - 2 * Real.exp (-((Δ * Ω / 2) ^ 2))) * (if (ν : ℝ) ≤ x then (1 : ℝ) else 0)) := by
    have hfin : {ν : integers P | (ν : ℝ) ≤ x}.Finite :=
      ((finite_integers_inter_Iic hP x).preimage Subtype.val_injective.injOn).subset
        fun ν hν ↦ ⟨ν.2, hν⟩
    exact summable_of_ne_finset_zero (s := hfin.toFinset) fun ν hν ↦ by
      have hnot : ¬ (ν : ℝ) ≤ x := fun h ↦ hν (hfin.mem_toFinset.mpr h); simp [hnot]
  refine hfin_ind.tsum_le_tsum (fun ν ↦ ?_) hsum_re
  by_cases hνx : (ν : ℝ) ≤ x
  · simp only [hνx, ↓reduceIte, mul_one]
    have hν_pos : 0 < (ν : ℝ) := hP.pos_of_mem_integers ν.2
    have hlog_ge : Δ ≤ Real.log (x * Real.exp Δ / (ν : ℝ)) := by
      rw [show x * Real.exp Δ / (ν : ℝ) = Real.exp Δ * (x / (ν : ℝ)) by ring,
        Real.log_mul (Real.exp_pos Δ).ne' (div_pos hx_pos hν_pos).ne', Real.log_exp]
      linarith [Real.log_nonneg ((one_le_div hν_pos).mpr hνx)]
    have hlog_pos : 0 < Real.log (x * Real.exp Δ / (ν : ℝ)) := hΔ_pos.trans_le hlog_ge
    have hprod : 2 ≤ |Real.log (x * Real.exp Δ / (ν : ℝ))| * Ω := by
      rw [abs_of_pos hlog_pos]; exact hΔΩ.trans (mul_le_mul_of_nonneg_right hlog_ge hΩ_pos.le)
    have hker := norm_gaussPerronKernel_sub_indicator_le hlog_pos.ne' hΩ_pos zero_lt_two hprod
    simp only [hlog_pos, ↓reduceIte] at hker
    have h1 : |((gaussPerronKernel (Real.log (x * Real.exp Δ / (ν : ℝ))) Ω 2) - 1).re| ≤
        ‖gaussPerronKernel (Real.log (x * Real.exp Δ / (ν : ℝ))) Ω 2 - 1‖ :=
      Complex.abs_re_le_norm _
    simp only [Complex.sub_re, Complex.one_re] at h1
    have hexp_le := Real.exp_le_exp.mpr
      (neg_le_neg (pow_le_pow_left₀ (by positivity) (by nlinarith :
        Δ * Ω / 2 ≤ Real.log (x * Real.exp Δ / (ν : ℝ)) * Ω / 2) 2))
    linarith [(abs_le.mp (h1.trans hker)).1]
  · simp only [hνx, ↓reduceIte, mul_zero]; exact gaussPerronKernel_re_nonneg _ hΩ_pos zero_lt_two

private lemma lower_smoothed_sum_le {P : Set ℝ} (hP : IsPrimeSet P) (hσ : zetaAbscissa P ≤ 1)
    {x Ω Δ : ℝ} (hx_pos : 0 < x) (hΩ_ge1 : 1 ≤ Ω) (hΔ_pos : 0 < Δ) (hΔΩ_ge : 4 ≤ Δ * Ω)
    (hexp_tail : Real.exp (-((Δ * Ω / 2) ^ 2)) = x ^ (-(4 : ℝ))) :
    (∑' ν : integers P, gaussPerronKernel (Real.log (x * Real.exp (-Δ) / (ν : ℝ))) Ω 2).re ≤
      (integerCounting P x : ℝ) +
        2 * x ^ (-(2 : ℝ)) * (∑' ν : integers P, (ν : ℝ) ^ (-(2 : ℝ))) := by
  have hΩ_pos : 0 < Ω := zero_lt_one.trans_le hΩ_ge1
  have hym_pos : 0 < x * Real.exp (-Δ) := mul_pos hx_pos (Real.exp_pos (-Δ))
  have hsum_c := (hasSum_gaussPerronKernel_integers hP hσ hym_pos hΩ_pos).summable
  have hsum_re : Summable (fun ν : integers P ↦
      (gaussPerronKernel (Real.log (x * Real.exp (-Δ) / (ν : ℝ))) Ω 2).re) :=
    (Complex.reCLM.hasSum hsum_c.hasSum).summable
  have hsum_re_eq : (∑' ν : integers P,
        (gaussPerronKernel (Real.log (x * Real.exp (-Δ) / (ν : ℝ))) Ω 2).re) =
      (∑' ν : integers P, gaussPerronKernel (Real.log (x * Real.exp (-Δ) / (ν : ℝ))) Ω 2).re :=
    (Complex.reCLM.hasSum hsum_c.hasSum).tsum_eq
  have habsc2 : zetaAbscissa P < (((2 : ℂ)).re : EReal) :=
    hσ.trans_lt (by rw [Complex.re_ofNat]; exact EReal.coe_lt_coe_iff.mpr one_lt_two)
  have hsum2 : Summable (fun ν : integers P ↦ (ν : ℝ) ^ (-(2 : ℝ))) := by
    refine (summable_norm_integers_cpow_neg hP habsc2).congr fun ν ↦ ?_
    rw [Complex.norm_cpow_eq_rpow_re_of_pos (hP.pos_of_mem_integers ν.2), neg_re, Complex.re_ofNat]
  rw [integerCounting_eq_tsum_indicator hP x, ← hsum_re_eq]
  have hfin_ind : Summable (fun ν : integers P ↦ if (ν : ℝ) ≤ x then (1 : ℝ) else 0) := by
    have hfin : {ν : integers P | (ν : ℝ) ≤ x}.Finite :=
      ((finite_integers_inter_Iic hP x).preimage Subtype.val_injective.injOn).subset
        fun ν hν ↦ ⟨ν.2, hν⟩
    refine summable_of_ne_finset_zero (s := hfin.toFinset) fun ν hν ↦ ?_
    have hnot : ¬ (ν : ℝ) ≤ x := fun h ↦ hν (hfin.mem_toFinset.mpr h)
    simp [hnot]
  rw [← tsum_mul_left, ← hfin_ind.tsum_add (hsum2.mul_left _)]
  refine hsum_re.tsum_le_tsum (fun ν ↦ ?_) (hfin_ind.add (hsum2.mul_left _))
  by_cases hνx : (ν : ℝ) ≤ x
  · simp only [hνx, ↓reduceIte]
    have hle1 :=
      gaussPerronKernel_re_le_one (Real.log (x * Real.exp (-Δ) / (ν : ℝ))) hΩ_pos zero_lt_two
    have hnn : 0 ≤ 2 * x ^ (-(2 : ℝ)) * (ν : ℝ) ^ (-(2 : ℝ)) := by
      have := hP.pos_of_mem_integers ν.2; positivity
    linarith
  · simp only [hνx, ↓reduceIte, zero_add]
    push Not at hνx
    have hν_pos : 0 < (ν : ℝ) := hP.pos_of_mem_integers ν.2
    have hlog_neg_eq : -Real.log (x * Real.exp (-Δ) / (ν : ℝ)) = Δ + Real.log ((ν : ℝ) / x) := by
      rw [show x * Real.exp (-Δ) / (ν : ℝ) = Real.exp (-Δ) * (x / (ν : ℝ)) by ring,
        Real.log_mul (Real.exp_pos (-Δ)).ne' (div_pos hx_pos hν_pos).ne', Real.log_exp,
        Real.log_div hx_pos.ne' hν_pos.ne', Real.log_div hν_pos.ne' hx_pos.ne']
      ring
    have hlog_ratio_nn : 0 ≤ Real.log ((ν : ℝ) / x) :=
      Real.log_nonneg ((one_le_div hx_pos).mpr hνx.le)
    have hlog_neg : Real.log (x * Real.exp (-Δ) / (ν : ℝ)) < 0 := by linarith
    have habs_ge : Δ ≤ |Real.log (x * Real.exp (-Δ) / (ν : ℝ))| := by
      rw [abs_of_neg hlog_neg, hlog_neg_eq]; linarith
    have hprod : 2 ≤ |Real.log (x * Real.exp (-Δ) / (ν : ℝ))| * Ω :=
      (by linarith : (2 : ℝ) ≤ Δ * Ω).trans (mul_le_mul_of_nonneg_right habs_ge hΩ_pos.le)
    have hker := norm_gaussPerronKernel_sub_indicator_le hlog_neg.ne hΩ_pos zero_lt_two hprod
    simp only [hlog_neg.not_gt, ↓reduceIte, sub_zero] at hker
    have hre_le : (gaussPerronKernel (Real.log (x * Real.exp (-Δ) / (ν : ℝ))) Ω 2).re ≤
        2 * Real.exp (-((Real.log (x * Real.exp (-Δ) / (ν : ℝ)) * Ω / 2) ^ 2)) :=
      (Complex.re_le_norm _).trans hker
    have hquad_ge : (Δ * Ω / 2) ^ 2 + 2 * Real.log ((ν : ℝ) / x) ≤
        (Real.log (x * Real.exp (-Δ) / (ν : ℝ)) * Ω / 2) ^ 2 := by
      have h1 : (Real.log (x * Real.exp (-Δ) / (ν : ℝ)) * Ω / 2) ^ 2 =
          ((Δ + Real.log ((ν : ℝ) / x)) * Ω / 2) ^ 2 := by
        rw [show Real.log (x * Real.exp (-Δ) / (ν : ℝ)) = -(Δ + Real.log ((ν : ℝ) / x)) by linarith]
        ring
      rw [h1]
      have hcross : 2 * Real.log ((ν : ℝ) / x) ≤ (Δ * Ω / 2) * (Real.log ((ν : ℝ) / x) * Ω) := by
        have : 2 ≤ (Δ * Ω / 2) * Ω := by nlinarith
        nlinarith
      nlinarith [sq_nonneg (Real.log ((ν : ℝ) / x) * Ω / 2)]
    have hexp_le : Real.exp (-((Real.log (x * Real.exp (-Δ) / (ν : ℝ)) * Ω / 2) ^ 2)) ≤
        x ^ (-(2 : ℝ)) * (ν : ℝ) ^ (-(2 : ℝ)) := by
      calc Real.exp (-((Real.log (x * Real.exp (-Δ) / (ν : ℝ)) * Ω / 2) ^ 2))
          ≤ Real.exp (-((Δ * Ω / 2) ^ 2 + 2 * Real.log ((ν : ℝ) / x))) :=
            Real.exp_le_exp.mpr (neg_le_neg hquad_ge)
        _ = Real.exp (-((Δ * Ω / 2) ^ 2)) * Real.exp (-(2 * Real.log ((ν : ℝ) / x))) := by
            rw [neg_add, Real.exp_add]
        _ = x ^ (-(4 : ℝ)) * ((ν : ℝ) / x) ^ (-(2 : ℝ)) := by
            rw [hexp_tail, Real.rpow_def_of_pos (div_pos hν_pos hx_pos)]; congr 2; ring
        _ = x ^ (-(2 : ℝ)) * (ν : ℝ) ^ (-(2 : ℝ)) := by
            rw [Real.div_rpow hν_pos.le hx_pos.le, div_eq_mul_inv, ← Real.rpow_neg hx_pos.le,
              neg_neg, mul_comm ((ν : ℝ) ^ (-(2 : ℝ))), ← mul_assoc,
              ← Real.rpow_add hx_pos]; norm_num
    linarith

private lemma shift_bound_for_large_x {P : Set ℝ} (hP : IsPrimeSet P) (hσ : zetaAbscissa P ≤ 1)
    {Z : ℂ → ℂ} (hZ_diff : DifferentiableOn ℂ Z {s : ℂ | 1 / 2 < s.re})
    (hZ_eq : ∀ s : ℂ, 1 < s.re → zeta P s = s * Complex.exp (Z s) / (s - 1))
    {δ C_Z x y : ℝ} (hδ_pos : 0 < δ) (hδ_le8 : δ ≤ 1 / 8)
    (hCZ : ∀ σ : ℝ, 1 / 2 + δ ≤ σ → ∀ t : ℝ,
      ‖Z ((σ : ℂ) + (t : ℂ) * I)‖ ≤ C_Z * Real.sqrt (Real.log (|t| + 2)))
    (hx : Real.exp 16 ≤ x) (hy1 : 1 ≤ y) (hy_le : y ≤ x * Real.exp 1) :
    ‖(∑' ν : integers P, gaussPerronKernel (Real.log (y / (ν : ℝ))) (Real.sqrt x) 2) -
        Complex.exp (Z 1) * (y : ℂ) * Complex.exp (((Real.sqrt x : ℂ) ^ 2)⁻¹)‖ ≤
      ((2 * Real.pi)⁻¹ * (Real.exp (C_Z ^ 2 / δ) * 2 ^ δ) * (4 / min (1 - (1 / 2 + δ)) 1) *
        Real.exp 2 * (8 / δ + 2)) * x ^ (1 / 2 + 4 * δ) := by
  have hx_ge1 : 1 ≤ x := (Real.one_le_exp (by norm_num)).trans hx
  have hx_pos : 0 < x := zero_lt_one.trans_le hx_ge1
  have hlogx_ge16 : 16 ≤ Real.log x := by
    have := Real.log_le_log (Real.exp_pos 16) hx; rwa [Real.log_exp] at this
  have hΩ_ge1 : 1 ≤ Real.sqrt x := Real.one_le_sqrt.mpr hx_ge1
  have hΩ_sq : (Real.sqrt x) ^ 2 = x := Real.sq_sqrt hx_pos.le
  have hraw := norm_smoothed_sum_sub_main_le hP hσ hZ_diff hZ_eq
    (by linarith : 1 / 2 < 1 / 2 + δ) (by linarith : 1 / 2 + δ < 1)
    hδ_pos (by linarith : δ ≤ 1) hCZ hy1 hΩ_ge1
  have hy_rpow : y ^ (1 / 2 + δ) ≤ x ^ (1 / 2 + δ) * Real.exp 1 := by
    calc y ^ (1 / 2 + δ)
        ≤ (x * Real.exp 1) ^ (1 / 2 + δ) := Real.rpow_le_rpow (by positivity) hy_le (by linarith)
      _ = x ^ (1 / 2 + δ) * (Real.exp 1) ^ (1 / 2 + δ) :=
          Real.mul_rpow hx_pos.le (Real.exp_nonneg 1)
      _ ≤ x ^ (1 / 2 + δ) * Real.exp 1 := mul_le_mul_of_nonneg_left
          ((Real.rpow_le_rpow_of_exponent_le (Real.one_le_exp zero_le_one) (by linarith)).trans_eq
            (Real.rpow_one _)) (by positivity)
  have hexp_σ : Real.exp ((1 / 2 + δ) ^ 2 / (Real.sqrt x) ^ 2) ≤ Real.exp 1 :=
    Real.exp_le_exp.mpr ((div_le_one (by positivity)).mpr (by rw [hΩ_sq]; nlinarith [hx_ge1]))
  have hlog_Ω : 2 * Real.log (1 + Real.sqrt x) + 2 ≤ (8 / δ + 2) * x ^ δ := by
    have h1Ω_le : 1 + Real.sqrt x ≤ 2 * x := by
      have hsq_le : Real.sqrt x ≤ x := (le_self_pow₀ hΩ_ge1 two_ne_zero).trans_eq hΩ_sq
      linarith
    have hlog2_le : Real.log 2 ≤ 1 := by
      have h2_le_e : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
      have := Real.log_le_log zero_lt_two h2_le_e; rwa [Real.log_exp] at this
    have hlog_le : Real.log (1 + Real.sqrt x) ≤ 2 * Real.log x := by
      have h1 := Real.log_le_log (by positivity) h1Ω_le
      rw [Real.log_mul two_ne_zero hx_pos.ne'] at h1; linarith
    have h1 : 2 * Real.log (1 + Real.sqrt x) ≤ (4 / δ) * x ^ δ := by
      have hlr := log_le_rpow_div hx_ge1 hδ_pos
      calc 2 * Real.log (1 + Real.sqrt x) ≤ 4 * Real.log x := by linarith
        _ ≤ 4 * (x ^ δ / δ) := mul_le_mul_of_nonneg_left hlr (by norm_num)
        _ = (4 / δ) * x ^ δ := by ring
    have hxδ : 1 ≤ x ^ δ := Real.one_le_rpow hx_ge1 hδ_pos.le
    have h48 : 4 / δ ≤ 8 / δ := div_le_div_of_nonneg_right (by norm_num) hδ_pos.le
    have h48x : (4 / δ) * x ^ δ ≤ (8 / δ) * x ^ δ := mul_le_mul_of_nonneg_right h48 (by positivity)
    calc 2 * Real.log (1 + Real.sqrt x) + 2
        ≤ (4 / δ) * x ^ δ + 2 * x ^ δ := by linarith
      _ ≤ (8 / δ) * x ^ δ + 2 * x ^ δ := by linarith
      _ = (8 / δ + 2) * x ^ δ := by ring
  have hΩ_rpow : (Real.sqrt x) ^ δ ≤ x ^ δ := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hx_pos.le]
    exact Real.rpow_le_rpow_of_exponent_le hx_ge1 (by linarith)
  have hpow_comb : x ^ (1 / 2 + δ) * x ^ δ * x ^ δ ≤ x ^ (1 / 2 + 4 * δ) := by
    rw [← Real.rpow_add hx_pos, ← Real.rpow_add hx_pos]
    exact Real.rpow_le_rpow_of_exponent_le hx_ge1 (by linarith)
  have hlog_nn : 0 ≤ 2 * Real.log (1 + Real.sqrt x) + 2 := by
    have : 0 ≤ Real.log (1 + Real.sqrt x) := Real.log_nonneg (by linarith)
    linarith
  have hK_nn : 0 ≤ (2 * Real.pi)⁻¹ * (Real.exp (C_Z ^ 2 / δ) * 2 ^ δ) *
      (4 / min (1 - (1 / 2 + δ)) 1) := by
    have : 0 < min (1 - (1 / 2 + δ)) 1 := lt_min (by linarith) zero_lt_one
    positivity
  have hpref_nn : 0 ≤ (2 * Real.pi)⁻¹ * (Real.exp (C_Z ^ 2 / δ) * 2 ^ δ) *
      (4 / min (1 - (1 / 2 + δ)) 1) * Real.exp 2 * (8 / δ + 2) := by positivity
  calc ‖(∑' ν : integers P, gaussPerronKernel (Real.log (y / (ν : ℝ))) (Real.sqrt x) 2) -
          Complex.exp (Z 1) * (y : ℂ) * Complex.exp (((Real.sqrt x : ℂ) ^ 2)⁻¹)‖
      ≤ ((2 * Real.pi)⁻¹ * (Real.exp (C_Z ^ 2 / δ) * 2 ^ δ) * (4 / min (1 - (1 / 2 + δ)) 1)) *
          y ^ (1 / 2 + δ) * Real.exp ((1 / 2 + δ) ^ 2 / (Real.sqrt x) ^ 2) *
          (Real.sqrt x) ^ δ * (2 * Real.log (1 + Real.sqrt x) + 2) := hraw
    _ ≤ ((2 * Real.pi)⁻¹ * (Real.exp (C_Z ^ 2 / δ) * 2 ^ δ) * (4 / min (1 - (1 / 2 + δ)) 1)) *
          (x ^ (1 / 2 + δ) * Real.exp 1) * Real.exp 1 *
          x ^ δ * ((8 / δ + 2) * x ^ δ) := by gcongr
    _ = ((2 * Real.pi)⁻¹ * (Real.exp (C_Z ^ 2 / δ) * 2 ^ δ) * (4 / min (1 - (1 / 2 + δ)) 1)) *
          (Real.exp 1 * Real.exp 1) * (8 / δ + 2) * (x ^ (1 / 2 + δ) * x ^ δ * x ^ δ) := by ring
    _ = ((2 * Real.pi)⁻¹ * (Real.exp (C_Z ^ 2 / δ) * 2 ^ δ) * (4 / min (1 - (1 / 2 + δ)) 1) *
          Real.exp 2 * (8 / δ + 2)) * (x ^ (1 / 2 + δ) * x ^ δ * x ^ δ) := by
        rw [← Real.exp_add]; norm_num
    _ ≤ ((2 * Real.pi)⁻¹ * (Real.exp (C_Z ^ 2 / δ) * 2 ^ δ) * (4 / min (1 - (1 / 2 + δ)) 1) *
          Real.exp 2 * (8 / δ + 2)) * x ^ (1 / 2 + 4 * δ) :=
        mul_le_mul_of_nonneg_left hpow_comb hpref_nn

private lemma delta_mul_x_le {x δ : ℝ} (hx : Real.exp 16 ≤ x) (hδ_pos : 0 < δ) :
    (4 * Real.sqrt (Real.log x) / Real.sqrt x) * x ≤ (4 / δ) * x ^ (1 / 2 + δ) := by
  have hx_ge1 : 1 ≤ x := (Real.one_le_exp (by norm_num)).trans hx
  have hx_pos : 0 < x := zero_lt_one.trans_le hx_ge1
  have hlogx_ge16 : 16 ≤ Real.log x := by
    have := Real.log_le_log (Real.exp_pos 16) hx; rwa [Real.log_exp] at this
  have hlogx_pos : 0 < Real.log x := by linarith
  have hsqrt_pos : 0 < Real.sqrt x := Real.sqrt_pos.mpr hx_pos
  have hsqrt_log : Real.sqrt (Real.log x) ≤ x ^ δ / δ :=
    (Real.sqrt_le_iff.mpr ⟨hlogx_pos.le, by nlinarith⟩).trans (log_le_rpow_div hx_ge1 hδ_pos)
  have hdiv_eq : x / Real.sqrt x = x ^ (1 / 2 : ℝ) := by
    calc x / Real.sqrt x = Real.sqrt x * Real.sqrt x / Real.sqrt x := by
          rw [← sq, Real.sq_sqrt hx_pos.le]
      _ = Real.sqrt x := mul_div_cancel_right₀ _ hsqrt_pos.ne'
      _ = x ^ (1 / 2 : ℝ) := Real.sqrt_eq_rpow x
  calc (4 * Real.sqrt (Real.log x) / Real.sqrt x) * x
      = 4 * Real.sqrt (Real.log x) * (x / Real.sqrt x) := by ring
    _ ≤ 4 * (x ^ δ / δ) * x ^ (1 / 2 : ℝ) := by
        rw [hdiv_eq]; exact mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left hsqrt_log (by norm_num)) (by positivity)
    _ = (4 / δ) * (x ^ (1 / 2 : ℝ) * x ^ δ) := by ring
    _ = (4 / δ) * x ^ (1 / 2 + δ) := by rw [Real.rpow_add hx_pos]

private lemma hexp_tail_eq {x : ℝ} (hx : Real.exp 16 ≤ x) :
    Real.exp (-(((4 * Real.sqrt (Real.log x) / Real.sqrt x) * Real.sqrt x / 2) ^ 2)) =
      x ^ (-(4 : ℝ)) := by
  have hx_pos : 0 < x := (Real.exp_pos 16).trans_le hx
  have hlog_nn : 0 ≤ Real.log x := Real.log_nonneg ((Real.one_le_exp (by norm_num)).trans hx)
  have hsq : ((4 * Real.sqrt (Real.log x) / Real.sqrt x) * Real.sqrt x / 2) ^ 2 =
      4 * Real.log x := by
    rw [div_mul_cancel₀ _ (Real.sqrt_pos.mpr hx_pos).ne',
      show 4 * Real.sqrt (Real.log x) / 2 = 2 * Real.sqrt (Real.log x) by ring,
      mul_pow, Real.sq_sqrt hlog_nn]; ring
  rw [hsq, Real.rpow_def_of_pos hx_pos]; congr 1; ring

private lemma main_term_re_eq {Z : ℂ → ℂ} {a x y : ℝ} (hx_pos : 0 < x)
    (hZ1_eq : Complex.exp (Z 1) = (a : ℂ)) :
    (Complex.exp (Z 1) * (y : ℂ) * Complex.exp (((Real.sqrt x : ℂ) ^ 2)⁻¹)).re =
      a * y * Real.exp (x⁻¹) := by
  have hinv : (((Real.sqrt x : ℂ) ^ 2)⁻¹) = ((x⁻¹ : ℝ) : ℂ) := by
    rw [← Complex.ofReal_pow, Real.sq_sqrt hx_pos.le, Complex.ofReal_inv]
  rw [hZ1_eq, hinv, ← Complex.ofReal_exp, ← Complex.ofReal_mul, ← Complex.ofReal_mul,
    Complex.ofReal_re]

private lemma upper_counting_sub_le {P : Set ℝ} (hP : IsPrimeSet P) (hσ : zetaAbscissa P ≤ 1)
    {Z : ℂ → ℂ} {ε δ a K_err Z2 x : ℝ} (hε : 0 < ε) (hδ_pos : 0 < δ) (hδ_le_eps : 4 * δ ≤ ε)
    (ha_pos : 0 < a) (hZ1_eq : Complex.exp (Z 1) = (a : ℂ)) (hK_err_pos : 0 < K_err)
    (hZ2_nn : 0 ≤ Z2) (hx : Real.exp 16 ≤ x)
    (hsh_p : ‖(∑' ν : integers P, gaussPerronKernel
        (Real.log (x * Real.exp (4 * Real.sqrt (Real.log x) / Real.sqrt x) / (ν : ℝ)))
          (Real.sqrt x) 2) -
        Complex.exp (Z 1) * ((x * Real.exp (4 * Real.sqrt (Real.log x) / Real.sqrt x) : ℝ) : ℂ) *
          Complex.exp (((Real.sqrt x : ℂ) ^ 2)⁻¹)‖ ≤ K_err * x ^ (1 / 2 + 4 * δ)) :
    (integerCounting P x : ℝ) - a * x ≤
      (2 * (16 * a / δ + 2 * a * Real.exp 1 + 2 * Z2 + K_err) + 4 * a) * x ^ (1 / 2 + ε) := by
  have hx_ge1 : 1 ≤ x := (Real.one_le_exp (by norm_num)).trans hx
  have hx_pos : 0 < x := zero_lt_one.trans_le hx_ge1
  have hlogx_ge16 : 16 ≤ Real.log x := by
    have := Real.log_le_log (Real.exp_pos 16) hx; rwa [Real.log_exp] at this
  have hΩ_pos : 0 < Real.sqrt x := Real.sqrt_pos.mpr hx_pos
  set Δ : ℝ := 4 * Real.sqrt (Real.log x) / Real.sqrt x
  have hΔ_pos : 0 < Δ := by positivity
  have hΔ_le1 : Δ ≤ 1 := four_sqrt_log_div_sqrt_le_one hx
  have hΔΩ_ge : 16 ≤ Δ * Real.sqrt x := by
    rw [show Δ * Real.sqrt x = 4 * Real.sqrt (Real.log x) by simp only [Δ]; field_simp [hΩ_pos.ne']]
    have : 4 ≤ Real.sqrt (Real.log x) := Real.le_sqrt_of_sq_le (by linarith); linarith
  have hupper_sum := upper_smoothed_sum_le hP hσ hx_pos hΩ_pos hΔ_pos (by linarith)
  rw [hexp_tail_eq hx] at hupper_sum
  have hpow_le_eps : x ^ (1 / 2 + 4 * δ) ≤ x ^ (1 / 2 + ε) :=
    Real.rpow_le_rpow_of_exponent_le hx_ge1 (by linarith)
  have hpow_δ_le : x ^ (1 / 2 + δ) ≤ x ^ (1 / 2 + ε) :=
    Real.rpow_le_rpow_of_exponent_le hx_ge1 (by linarith)
  have hre_err : (∑' ν : integers P, gaussPerronKernel (Real.log (x * Real.exp Δ / (ν : ℝ)))
      (Real.sqrt x) 2).re - a * (x * Real.exp Δ) * Real.exp (x⁻¹) ≤ K_err * x ^ (1 / 2 + ε) := by
    have h1 := (Complex.re_le_norm _).trans hsh_p
    rw [Complex.sub_re, main_term_re_eq hx_pos hZ1_eq] at h1
    exact h1.trans (mul_le_mul_of_nonneg_left hpow_le_eps hK_err_pos.le)
  have hmain_diff : a * (x * Real.exp Δ) * Real.exp (x⁻¹) - a * x ≤
      (16 * a / δ + 2 * a * Real.exp 1) * x ^ (1 / 2 + ε) := by
    have h1 : x * Real.exp Δ - x ≤ 2 * Δ * x := by
      have := exp_sub_one_le_two_mul hΔ_pos.le hΔ_le1
      rw [show x * Real.exp Δ - x = (Real.exp Δ - 1) * x by ring]; nlinarith
    have h2 : a * (x * Real.exp Δ - x) ≤ (8 * a / δ) * x ^ (1 / 2 + δ) :=
      (mul_le_mul_of_nonneg_left h1 ha_pos.le).trans <|
        (by ring : a * (2 * Δ * x) = 2 * a * (Δ * x)).trans_le <|
          (mul_le_mul_of_nonneg_left (delta_mul_x_le hx hδ_pos) (by positivity)).trans_eq (by ring)
    have h3 : a * (x * Real.exp Δ) * (Real.exp (x⁻¹) - 1) ≤ 2 * a * Real.exp 1 := by
      have hx_inv : Real.exp (x⁻¹) - 1 ≤ 2 / x := by
        have := exp_sub_one_le_two_mul (inv_nonneg.mpr hx_pos.le) (inv_le_one_of_one_le₀ hx_ge1)
        rwa [show 2 * x⁻¹ = 2 / x by ring] at this
      have hyp_le : x * Real.exp Δ ≤ x * Real.exp 1 :=
        mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hΔ_le1) hx_pos.le
      calc a * (x * Real.exp Δ) * (Real.exp (x⁻¹) - 1)
          ≤ a * (x * Real.exp 1) * (2 / x) :=
            mul_le_mul (mul_le_mul_of_nonneg_left hyp_le ha_pos.le) hx_inv
              (sub_nonneg.mpr (Real.one_le_exp (inv_nonneg.mpr hx_pos.le))) (by positivity)
        _ = 2 * a * Real.exp 1 := by field_simp [hx_pos.ne']
    have h2' : (8 * a / δ) * x ^ (1 / 2 + δ) ≤ (16 * a / δ) * x ^ (1 / 2 + ε) :=
      (mul_le_mul_of_nonneg_left hpow_δ_le (by positivity)).trans
        (mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right (by linarith) hδ_pos.le)
          (by positivity))
    have h3' : 2 * a * Real.exp 1 ≤ (2 * a * Real.exp 1) * x ^ (1 / 2 + ε) :=
      le_mul_of_one_le_right (by positivity) (Real.one_le_rpow hx_ge1 (by positivity))
    linarith
  set C_main : ℝ := 16 * a / δ + 2 * a * Real.exp 1 + 2 * Z2 + K_err
  have hS_p_bd : (∑' ν : integers P, gaussPerronKernel (Real.log (x * Real.exp Δ / (ν : ℝ)))
      (Real.sqrt x) 2).re - a * x ≤ C_main * x ^ (1 / 2 + ε) := by
    have : 0 ≤ 2 * Z2 * x ^ (1 / 2 + ε) := by positivity
    simp only [C_main]; linarith
  have hx4_le : 2 * x ^ (-(4 : ℝ)) ≤ 1 / 2 := by
    have h1 := Real.rpow_le_rpow_of_nonpos (Real.exp_pos 16) hx (by norm_num : -(4 : ℝ) ≤ 0)
    rw [← Real.exp_mul, show (16 : ℝ) * -(4 : ℝ) = -64 by norm_num, Real.exp_neg] at h1
    have h3 : (Real.exp 64)⁻¹ ≤ 1 / 4 := (inv_le_comm₀ (Real.exp_pos 64) (by norm_num)).mpr
      (by linarith [Real.add_one_le_exp (64 : ℝ)])
    linarith
  have hx4_mul_x : 2 * x ^ (-(4 : ℝ)) * x ≤ 2 * x ^ (1 / 2 + ε) := by
    have hpow : x ^ (-(4 : ℝ)) * x = x ^ (-(3 : ℝ)) := by
      calc x ^ (-(4 : ℝ)) * x = x ^ (-(4 : ℝ)) * x ^ (1 : ℝ) := by rw [Real.rpow_one]
        _ = x ^ (-(4 : ℝ) + 1) := (Real.rpow_add hx_pos _ _).symm
        _ = x ^ (-(3 : ℝ)) := by norm_num
    rw [mul_assoc, hpow]
    linarith [Real.rpow_le_rpow_of_exponent_le hx_ge1 (by linarith : -(3 : ℝ) ≤ 1 / 2 + ε)]
  have hN_le : (integerCounting P x : ℝ) ≤ 2 * (a * x + C_main * x ^ (1 / 2 + ε)) := by
    have := mul_le_mul_of_nonneg_right (by linarith : 1 / 2 ≤ 1 - 2 * x ^ (-(4 : ℝ)))
      (Nat.cast_nonneg (α := ℝ) (integerCounting P x))
    linarith
  have hC_main_nn : 0 ≤ C_main := by positivity
  have htail : 2 * x ^ (-(4 : ℝ)) * (integerCounting P x : ℝ) ≤
      4 * a * x ^ (1 / 2 + ε) + C_main * x ^ (1 / 2 + ε) := by
    calc 2 * x ^ (-(4 : ℝ)) * (integerCounting P x : ℝ)
        ≤ 2 * x ^ (-(4 : ℝ)) * (2 * (a * x + C_main * x ^ (1 / 2 + ε))) :=
          mul_le_mul_of_nonneg_left hN_le (by positivity)
      _ = 2 * a * (2 * x ^ (-(4 : ℝ)) * x) +
          (2 * (2 * x ^ (-(4 : ℝ)))) * (C_main * x ^ (1 / 2 + ε)) := by ring
      _ ≤ 2 * a * (2 * x ^ (1 / 2 + ε)) + 1 * (C_main * x ^ (1 / 2 + ε)) :=
          add_le_add (mul_le_mul_of_nonneg_left hx4_mul_x (by positivity))
            (mul_le_mul_of_nonneg_right (by linarith) (by positivity))
      _ = 4 * a * x ^ (1 / 2 + ε) + C_main * x ^ (1 / 2 + ε) := by ring
  linarith

private lemma lower_counting_sub_le {P : Set ℝ} (hP : IsPrimeSet P) (hσ : zetaAbscissa P ≤ 1)
    {Z : ℂ → ℂ} {ε δ a K_err x : ℝ} (hδ_pos : 0 < δ) (hδ_le_eps : 4 * δ ≤ ε)
    (ha_pos : 0 < a) (hZ1_eq : Complex.exp (Z 1) = (a : ℂ)) (hK_err_pos : 0 < K_err)
    (hx : Real.exp 16 ≤ x)
    (hsh_m : ‖(∑' ν : integers P, gaussPerronKernel
        (Real.log (x * Real.exp (-(4 * Real.sqrt (Real.log x) / Real.sqrt x)) / (ν : ℝ)))
          (Real.sqrt x) 2) -
        Complex.exp (Z 1) *
          ((x * Real.exp (-(4 * Real.sqrt (Real.log x) / Real.sqrt x)) : ℝ) : ℂ) *
          Complex.exp (((Real.sqrt x : ℂ) ^ 2)⁻¹)‖ ≤ K_err * x ^ (1 / 2 + 4 * δ)) :
    a * x - (integerCounting P x : ℝ) ≤
      (2 * (16 * a / δ + 2 * a * Real.exp 1 +
        2 * (∑' ν : integers P, (ν : ℝ) ^ (-(2 : ℝ))) + K_err) + 4 * a) * x ^ (1 / 2 + ε) := by
  have hx_ge1 : 1 ≤ x := (Real.one_le_exp (by norm_num)).trans hx
  have hx_pos : 0 < x := zero_lt_one.trans_le hx_ge1
  have hlogx_ge16 : 16 ≤ Real.log x := by
    have := Real.log_le_log (Real.exp_pos 16) hx; rwa [Real.log_exp] at this
  have hΩ_ge1 : 1 ≤ Real.sqrt x := Real.one_le_sqrt.mpr hx_ge1
  have hΩ_pos : 0 < Real.sqrt x := zero_lt_one.trans_le hΩ_ge1
  set Δ : ℝ := 4 * Real.sqrt (Real.log x) / Real.sqrt x
  have hΔ_pos : 0 < Δ := by positivity
  have hΔΩ_ge : 16 ≤ Δ * Real.sqrt x := by
    rw [show Δ * Real.sqrt x = 4 * Real.sqrt (Real.log x) by simp only [Δ]; field_simp [hΩ_pos.ne']]
    have : 4 ≤ Real.sqrt (Real.log x) := Real.le_sqrt_of_sq_le (by linarith); linarith
  have hlower_sum :=
    lower_smoothed_sum_le hP hσ hx_pos hΩ_ge1 hΔ_pos (by linarith) (hexp_tail_eq hx)
  have hpow_le_eps : x ^ (1 / 2 + 4 * δ) ≤ x ^ (1 / 2 + ε) :=
    Real.rpow_le_rpow_of_exponent_le hx_ge1 (by linarith)
  have hpow_δ_le : x ^ (1 / 2 + δ) ≤ x ^ (1 / 2 + ε) :=
    Real.rpow_le_rpow_of_exponent_le hx_ge1 (by linarith)
  have hre_err : a * (x * Real.exp (-Δ)) * Real.exp (x⁻¹) -
      (∑' ν : integers P, gaussPerronKernel (Real.log (x * Real.exp (-Δ) / (ν : ℝ)))
        (Real.sqrt x) 2).re ≤ K_err * x ^ (1 / 2 + ε) := by
    rw [norm_sub_rev] at hsh_m
    have h1 := (Complex.re_le_norm _).trans hsh_m
    rw [Complex.sub_re, main_term_re_eq hx_pos hZ1_eq] at h1
    exact h1.trans (mul_le_mul_of_nonneg_left hpow_le_eps hK_err_pos.le)
  have hmain_diff : a * x - a * (x * Real.exp (-Δ)) * Real.exp (x⁻¹) ≤
      (16 * a / δ) * x ^ (1 / 2 + ε) := by
    have hle_y : a * (x * Real.exp (-Δ)) ≤ a * (x * Real.exp (-Δ)) * Real.exp (x⁻¹) :=
      le_mul_of_one_le_right (by positivity) (Real.one_le_exp (inv_nonneg.mpr hx_pos.le))
    have h1 : x - x * Real.exp (-Δ) ≤ Δ * x := by
      rw [show x - x * Real.exp (-Δ) = (1 - Real.exp (-Δ)) * x by ring]
      exact mul_le_mul_of_nonneg_right (by linarith [Real.add_one_le_exp (-Δ)]) hx_pos.le
    have h2 : a * (x - x * Real.exp (-Δ)) ≤ (4 * a / δ) * x ^ (1 / 2 + δ) :=
      (mul_le_mul_of_nonneg_left h1 ha_pos.le).trans <|
        (mul_le_mul_of_nonneg_left (delta_mul_x_le hx hδ_pos) ha_pos.le).trans_eq (by ring)
    have h3 : (4 * a / δ) * x ^ (1 / 2 + δ) ≤ (16 * a / δ) * x ^ (1 / 2 + ε) :=
      (mul_le_mul_of_nonneg_left hpow_δ_le (by positivity)).trans
        (mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right (by linarith) hδ_pos.le)
          (by positivity))
    linarith
  set Z2 : ℝ := ∑' ν : integers P, (ν : ℝ) ^ (-(2 : ℝ))
  have hZ2_nn : 0 ≤ Z2 := tsum_nonneg fun ν ↦ Real.rpow_nonneg (hP.pos_of_mem_integers ν.2).le _
  have hx2_le : x ^ (-(2 : ℝ)) ≤ x ^ (1 / 2 + ε) :=
    Real.rpow_le_rpow_of_exponent_le hx_ge1 (by linarith)
  have htail : 2 * x ^ (-(2 : ℝ)) * Z2 ≤ 2 * Z2 * x ^ (1 / 2 + ε) := by nlinarith
  have hpos_extra : 0 ≤ (16 * a / δ + 4 * a * Real.exp 1 + 2 * Z2 + K_err + 4 * a) *
      x ^ (1 / 2 + ε) := by positivity
  linarith

private lemma integerCounting_large_x_bound {P : Set ℝ} (hP : IsPrimeSet P)
    (hσ : zetaAbscissa P ≤ 1) {Z : ℂ → ℂ}
    (hZ_diff : DifferentiableOn ℂ Z {s : ℂ | 1 / 2 < s.re})
    (hZ_eq : ∀ s : ℂ, 1 < s.re → zeta P s = s * Complex.exp (Z s) / (s - 1))
    (hZ_grow : ∀ σ₀ : ℝ, 1 / 2 < σ₀ → ∃ C > (0 : ℝ),
      ∀ σ : ℝ, σ₀ ≤ σ → ∀ t : ℝ,
        ‖Z ((σ : ℂ) + (t : ℂ) * I)‖ ≤ C * Real.sqrt (Real.log (|t| + 2)))
    {ε : ℝ} (hε : 0 < ε) :
    ∃ C > (0 : ℝ), ∀ x : ℝ, Real.exp 16 ≤ x →
      |(integerCounting P x : ℝ) - (Complex.exp (Z 1)).re * x| ≤ C * x ^ (1 / 2 + ε) := by
  obtain ⟨hZ1_im, ha_pos⟩ := exp_Z_one_real_pos hP hσ hZ_diff hZ_eq
  set a : ℝ := (Complex.exp (Z 1)).re
  have hZ1_eq : Complex.exp (Z 1) = (a : ℂ) := Complex.ext rfl hZ1_im
  set δ : ℝ := min (ε / 4) (1 / 8)
  have hδ_pos : 0 < δ := lt_min (by positivity) (by norm_num)
  have hδ_le_eps : 4 * δ ≤ ε := by linarith [min_le_left (ε / 4) (1 / 8)]
  have hδ_le8 : δ ≤ 1 / 8 := min_le_right _ _
  obtain ⟨C_Z, _, hCZ⟩ := hZ_grow (1 / 2 + δ) (by linarith)
  set Z2 : ℝ := ∑' ν : integers P, (ν : ℝ) ^ (-(2 : ℝ))
  have hZ2_nn : 0 ≤ Z2 := tsum_nonneg fun ν ↦ Real.rpow_nonneg (hP.pos_of_mem_integers ν.2).le _
  set K_err : ℝ := (2 * Real.pi)⁻¹ * (Real.exp (C_Z ^ 2 / δ) * 2 ^ δ) *
    (4 / min (1 - (1 / 2 + δ)) 1) * Real.exp 2 * (8 / δ + 2)
  have hK_err_pos : 0 < K_err := by
    have : 0 < min (1 - (1 / 2 + δ)) 1 := lt_min (by linarith) zero_lt_one; positivity
  refine ⟨2 * (16 * a / δ + 2 * a * Real.exp 1 + 2 * Z2 + K_err) + 4 * a, by positivity,
    fun x hx ↦ ?_⟩
  have hx_ge1 : 1 ≤ x := (Real.one_le_exp (by norm_num)).trans hx
  have hx_pos : 0 < x := zero_lt_one.trans_le hx_ge1
  have hΔ_le1 : 4 * Real.sqrt (Real.log x) / Real.sqrt x ≤ 1 := four_sqrt_log_div_sqrt_le_one hx
  have hyp_ge1 : 1 ≤ x * Real.exp (4 * Real.sqrt (Real.log x) / Real.sqrt x) :=
    one_le_mul_of_one_le_of_one_le hx_ge1 (Real.one_le_exp (by positivity))
  have hyp_le : x * Real.exp (4 * Real.sqrt (Real.log x) / Real.sqrt x) ≤ x * Real.exp 1 :=
    mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hΔ_le1) hx_pos.le
  have hym_ge1 : 1 ≤ x * Real.exp (-(4 * Real.sqrt (Real.log x) / Real.sqrt x)) :=
    (Real.one_le_exp (by norm_num)).trans <|
      (by rw [← Real.exp_add]; norm_num : Real.exp 15 = Real.exp 16 * Real.exp (-1)).trans_le <|
        mul_le_mul hx (Real.exp_le_exp.mpr (by linarith)) (Real.exp_nonneg _) hx_pos.le
  have hΔ_nn : 0 ≤ 4 * Real.sqrt (Real.log x) / Real.sqrt x := by positivity
  have hym_le : x * Real.exp (-(4 * Real.sqrt (Real.log x) / Real.sqrt x)) ≤ x * Real.exp 1 :=
    mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith)) hx_pos.le
  have hup := upper_counting_sub_le hP hσ hε hδ_pos hδ_le_eps ha_pos hZ1_eq hK_err_pos hZ2_nn hx
    (shift_bound_for_large_x hP hσ hZ_diff hZ_eq hδ_pos hδ_le8 hCZ hx hyp_ge1 hyp_le)
  have hlo := lower_counting_sub_le hP hσ hδ_pos hδ_le_eps ha_pos hZ1_eq hK_err_pos hx
    (shift_bound_for_large_x hP hσ hZ_diff hZ_eq hδ_pos hδ_le8 hCZ hx hym_ge1 hym_le)
  exact abs_le.mpr ⟨by linarith, hup⟩

/-! ### 6. Main Perron Density Theorems -/

/-- **Quantitative Perron density bound for Beurling integers.**
If $P$ is a Beurling prime set with $\sigma_c(\zeta_P) \le 1$ and
$\zeta_P(s) = s e^{Z(s)} / (s - 1)$ on $\{\mathrm{Re}(s) > 1\}$ where $Z$ is holomorphic on
$\{\mathrm{Re}(s) > 1/2\}$ and satisfies
$\lVert Z(\sigma + i t) \rVert \le C(\sigma_0) \sqrt{\log(|t| + 2)}$ on every closed half-plane
$\{\mathrm{Re}(s) \ge \sigma_0\}$ ($\sigma_0 > 1/2$), then for $a = \mathrm{Re}(e^{Z(1)}) > 0$ and
every $\varepsilon > 0$ there exists $C > 0$ such that
$\lvert N_P(x) - a x \rvert \le C x^{1/2 + \varepsilon}$ for all $x \ge 1$. -/
theorem integerCounting_sub_mul_le_of_expZ {P : Set ℝ} (hP : IsPrimeSet P)
    (hσ : zetaAbscissa P ≤ 1) {Z : ℂ → ℂ}
    (hZ_diff : DifferentiableOn ℂ Z {s : ℂ | 1 / 2 < s.re})
    (hZ_eq : ∀ s : ℂ, 1 < s.re → zeta P s = s * Complex.exp (Z s) / (s - 1))
    (hZ_grow : ∀ σ₀ : ℝ, 1 / 2 < σ₀ → ∃ C > (0 : ℝ),
      ∀ σ : ℝ, σ₀ ≤ σ → ∀ t : ℝ,
        ‖Z ((σ : ℂ) + (t : ℂ) * I)‖ ≤ C * Real.sqrt (Real.log (|t| + 2))) :
    ∃ a > (0 : ℝ), a = (Complex.exp (Z 1)).re ∧
      ∀ ε : ℝ, 0 < ε → ∃ C > (0 : ℝ), ∀ x : ℝ, 1 ≤ x →
        |(integerCounting P x : ℝ) - a * x| ≤ C * x ^ (1 / 2 + ε) := by
  obtain ⟨_, ha_pos⟩ := exp_Z_one_real_pos hP hσ hZ_diff hZ_eq
  refine ⟨(Complex.exp (Z 1)).re, ha_pos, rfl, fun ε hε ↦ ?_⟩
  obtain ⟨C₁, hC₁_pos, hC₁⟩ := integerCounting_large_x_bound hP hσ hZ_diff hZ_eq hZ_grow hε
  let C₂ : ℝ := (integerCounting P (Real.exp 16) : ℝ) + (Complex.exp (Z 1)).re * Real.exp 16
  refine ⟨max C₁ C₂, lt_max_of_lt_left hC₁_pos, fun x hx ↦ ?_⟩
  rcases le_or_gt (Real.exp 16) x with hbig | hsmall
  · exact (hC₁ x hbig).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity))
  · have hN_le : (integerCounting P x : ℝ) ≤ (integerCounting P (Real.exp 16) : ℝ) :=
      Nat.cast_le.mpr (integerCounting_mono hP hsmall.le)
    have hpow_ge1 : 1 ≤ x ^ (1 / 2 + ε) := Real.one_le_rpow hx (by positivity)
    have habs_le : |(integerCounting P x : ℝ) - (Complex.exp (Z 1)).re * x| ≤ C₂ := by
      refine abs_le.mpr ⟨?_, ?_⟩
      · have h1 : (Complex.exp (Z 1)).re * x ≤ (Complex.exp (Z 1)).re * Real.exp 16 :=
          mul_le_mul_of_nonneg_left hsmall.le ha_pos.le
        have h2 : (0 : ℝ) ≤ (integerCounting P x : ℝ) := Nat.cast_nonneg _
        have h3 : (0 : ℝ) ≤ (integerCounting P (Real.exp 16) : ℝ) := Nat.cast_nonneg _
        dsimp only [C₂]; linarith
      · have h1 : (0 : ℝ) ≤ (Complex.exp (Z 1)).re * x := mul_nonneg ha_pos.le (by linarith)
        have h2 : (0 : ℝ) ≤ (Complex.exp (Z 1)).re * Real.exp 16 := by positivity
        dsimp only [C₂]; linarith
    calc |(integerCounting P x : ℝ) - (Complex.exp (Z 1)).re * x|
        ≤ C₂ := habs_le
      _ ≤ max C₁ C₂ := le_max_right _ _
      _ ≤ max C₁ C₂ * x ^ (1 / 2 + ε) := le_mul_of_one_le_right (by positivity) hpow_ge1

/-- **Asymptotic `IsBigO` Perron density theorem for Beurling integers.**
Under the hypotheses of `integerCounting_sub_mul_le_of_expZ`, there exists $a > 0$ such
that $N_P(x) - a x = O_\varepsilon(x^{1/2 + \varepsilon})$ as $x \to \infty$ for every
$\varepsilon > 0$. -/
theorem integerCounting_isBigO_of_expZ {P : Set ℝ} (hP : IsPrimeSet P)
    (hσ : zetaAbscissa P ≤ 1) {Z : ℂ → ℂ}
    (hZ_diff : DifferentiableOn ℂ Z {s : ℂ | 1 / 2 < s.re})
    (hZ_eq : ∀ s : ℂ, 1 < s.re → zeta P s = s * Complex.exp (Z s) / (s - 1))
    (hZ_grow : ∀ σ₀ : ℝ, 1 / 2 < σ₀ → ∃ C > (0 : ℝ),
      ∀ σ : ℝ, σ₀ ≤ σ → ∀ t : ℝ,
        ‖Z ((σ : ℂ) + (t : ℂ) * I)‖ ≤ C * Real.sqrt (Real.log (|t| + 2))) :
    ∃ a > (0 : ℝ), ∀ ε : ℝ, 0 < ε →
      (fun x : ℝ ↦ (integerCounting P x : ℝ) - a * x) =O[atTop]
        (fun x : ℝ ↦ x ^ (1 / 2 + ε)) := by
  obtain ⟨a, ha_pos, _, hbound⟩ :=
    integerCounting_sub_mul_le_of_expZ hP hσ hZ_diff hZ_eq hZ_grow
  refine ⟨a, ha_pos, fun ε hε ↦ ?_⟩
  obtain ⟨C, _, hC⟩ := hbound ε hε
  refine Asymptotics.IsBigO.of_bound C ?_
  filter_upwards [Filter.eventually_ge_atTop (1 : ℝ)] with x hx
  rw [Real.norm_eq_abs, Real.norm_of_nonneg (Real.rpow_nonneg (by linarith) _)]
  exact hC x hx

end Papers.arxiv_2301_11782
