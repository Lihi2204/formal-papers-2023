module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Nomvelo Karabo Sibisi, "A Probabilistic Perspective on Feller, Pollard and the Complete
Monotonicity of the Mittag-Leffler Function", arXiv:2301.01466v1,
https://arxiv.org/abs/2301.01466. Original paper copyright (c) 2023 Nomvelo Karabo Sibisi,
licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original author is implied. See README.md. -/

public import PaperLib.Analysis.SpecialFunctions.MittagLeffler
public import PaperLib.Probability.JumpDirichletHeatKernel.StableSubordinator
public import Papers.arxiv_2301_01466.StablePollard
public import TauCeti.Analysis.CompletelyMonotone.Bernstein.HausdorffBernsteinWidder
public import TauCeti.Analysis.CompletelyMonotone.Composition

import PaperLib.Analysis.LaplaceTransform.LerchLaplaceUniqueness
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.MeasureTheory.Function.AEEqOfLIntegral
import Mathlib.MeasureTheory.Integral.Gamma
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Measure.OpenPos
import TauCeti.Analysis.CompletelyMonotone.Bernstein.Power
import TauCeti.Analysis.SpecialFunctions.Integrals.ExpPower
import TauCeti.MeasureTheory.Measure.WithDensity

/-!
# Polynomial Tilting and the Generalized Mittag-Leffler Distribution

This module formalizes Section 8 of Sibisi (`arXiv:2301.01466v1`), developing polynomial tilting of
the one-sided $\alpha$-stable density $f_\alpha(x \mid t)$ ($0 < \alpha < 1$, $t > 0$), the
generalized Mittag-Leffler distribution $P_{\alpha, \theta}$ for $\theta > -\alpha$, its density
and measure-level tilting relation (`eq:P_at2`) with the one-parameter Pollard distribution
$P_\alpha$, and its Laplace transform $h_{\alpha, \theta}$.

## Main declarations

All declarations below are in `Papers.arxiv_2301_01466`:

* `stableSubDensity_scale`: self-similarity scaling identity
  $f_\alpha(x \mid t) = t^{-1/\alpha} f_\alpha(x t^{-1/\alpha} \mid 1)$.
* `integrableOn_rpow_neg_mul_stableSubDensity_of_gt`,
  `integral_rpow_neg_mul_stableSubDensity`: exact moments
  $\int_0^\infty x^{-\theta} f_\alpha(x \mid t)\,dx =
  \frac{\Gamma(\theta/\alpha + 1)}{\Gamma(\theta + 1)} t^{-\theta/\alpha}$ for $\theta > -\alpha$.
* `tiltedStableDensity`, `integral_tiltedStableDensity_Ioi`: polynomially tilted stable density
  $f_{\alpha,\theta}(x \mid t)$ and its unit-mass normalization.
* `genPollardDensity`, `genPollardCDF`, `genPollardMeasure`,
  `genPollardDensity_zero_eq_pollardDensity`, `genPollardCDF_zero_eq_pollardCDF`,
  `genPollardMeasure_zero_eq_pollardMeasure`, `genPollardDensity_eq_rpow_mul_pollard`,
  `genPollardMeasure_eq_withDensity_pollardMeasure`, `isProbabilityMeasure_genPollardMeasure`:
  generalized Mittag-Leffler distribution $P_{\alpha,\theta}$, its $\theta = 0$ reduction to
  $P_\alpha$, its density/measure tilting identity (`eq:P_at2`), and its probability-measure
  properties.
* `tiltedLaplaceFun`, `mul_tiltedLaplaceFun_eq_integral_tiltedStableDensity`,
  `mul_tiltedLaplaceFun_eq_integral_stableSubDensity`: the tilted Laplace function
  $h_{\alpha,\theta}$ and its scale-mixture representations.
* `isContinuousCompletelyMonotoneOnIoi_tiltedLaplaceFun`,
  `tiltedLaplaceFun_zero_eq_mittagLefflerOne`,
  `isContinuousCompletelyMonotoneOnIoi_tiltedLaplaceFun_comp_bernstein`,
  `isContinuousCompletelyMonotoneOnIoi_tiltedLaplaceFun_mul_rpow`,
  `existsUnique_representsLaplace_tiltedLaplaceFun_mul_rpow`: complete monotonicity of
  $h_{\alpha,\theta}$, reduction $h_{\alpha,0}(x) = E_\alpha(-x)$, composition with Bernstein
  functions, and unique existence of the representing probability measure
  $Q_{\alpha,\theta}(\cdot \mid \lambda)$.

## Source correspondence

In `MittagLeffler.tex` (Section 8):
* `\label{eq:tiltedstablenormfactor}`: `integral_rpow_neg_mul_stableSubDensity`,
  `tiltedStableDensity`, `integral_tiltedStableDensity_Ioi`.
* `\label{eq:ah_at}`: `mul_tiltedLaplaceFun_eq_integral_tiltedStableDensity`,
  `mul_tiltedLaplaceFun_eq_integral_stableSubDensity`.
* `\label{eq:h_at}`: `tiltedLaplaceFun`, `representsLaplace_genPollardNNMeasure`.
* `\label{eq:P_at1}`: `genPollardDensity`, `genPollardCDF`, `genPollardMeasure`,
  `integral_genPollardDensity_Ioi`, `isProbabilityMeasure_genPollardMeasure`.
* `\label{eq:P_at2}`: `genPollardDensity_eq_rpow_mul_pollard`,
  `genPollardMeasure_eq_withDensity_pollardMeasure`.
* Section 8, item 1: `isContinuousCompletelyMonotoneOnIoi_tiltedLaplaceFun`.
* Section 8, item 2: `genPollardDensity_zero_eq_pollardDensity`, `genPollardCDF_zero_eq_pollardCDF`,
  `genPollardMeasure_zero_eq_pollardMeasure`, `tiltedLaplaceFun_zero_eq_mittagLefflerOne`.
* Section 8, item 3:
  `isContinuousCompletelyMonotoneOnIoi_tiltedLaplaceFun_comp_bernstein`,
  `isContinuousCompletelyMonotoneOnIoi_tiltedLaplaceFun_mul_rpow`,
  `existsUnique_representsLaplace_tiltedLaplaceFun_mul_rpow`.

## Formalization Notes

None.
-/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory Set Topology
open scoped ENNReal NNReal Real

namespace Papers.arxiv_2301_01466

/-! ### Self-Similarity Scaling and Moments of the One-Sided Stable Density -/

private lemma two_mul_lt_two {α : ℝ} (hα1 : α < 1) : 2 * α < 2 := by linarith

private lemma two_mul_pos {α : ℝ} (hα0 : 0 < α) : 0 < 2 * α := by linarith

private lemma two_div_two_mul {α : ℝ} (hα0 : 0 < α) : 2 / (2 * α) = 1 / α := by
  field_simp [hα0.ne']

/-- Self-similarity scaling of the one-sided $\alpha$-stable density: for $0 < \alpha < 1$,
$t > 0$, and $x \in \mathbb{R}$,
$f_\alpha(x \mid t) = t^{-1/\alpha} f_\alpha(x t^{-1/\alpha} \mid 1)$. -/
theorem stableSubDensity_scale {α t : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (ht : 0 < t) (x : ℝ) :
    stableSubDensity (2 * α) t x =
      t ^ (-1 / α) * stableSubDensity (2 * α) 1 (x * t ^ (-1 / α)) := by
  have h2α0 : 0 < 2 * α := two_mul_pos hα0
  have h2α2 : 2 * α < 2 := two_mul_lt_two hα1
  set c : ℝ := t ^ (1 / α)
  have hc_pos : 0 < c := Real.rpow_pos_of_pos ht _
  have hc_inv : t ^ (-1 / α) = c⁻¹ := by
    dsimp only [c]
    rw [neg_div, Real.rpow_neg ht.le]
  have hmap : (stableSubMeasure (2 * α) 1).map (fun s ↦ c * s) = stableSubMeasure (2 * α) t := by
    simpa only [c, two_div_two_mul hα0] using stableSubMeasure_map_scale h2α0 h2α2 ht
  rw [stableSubMeasure_eq_withDensity h2α0 h2α2 one_pos,
    stableSubMeasure_eq_withDensity h2α0 h2α2 ht] at hmap
  have hpush : (volume.withDensity fun s ↦ ENNReal.ofReal (stableSubDensity (2 * α) 1 s)).map
      (fun s ↦ c * s) =
      volume.withDensity fun y ↦
        ENNReal.ofReal (c⁻¹ * stableSubDensity (2 * α) 1 (y * c⁻¹)) := by
    let e : ℝ ≃ᵐ ℝ := (Homeomorph.mulLeft₀ c hc_pos.ne').toMeasurableEquiv
    have he_coe : (e : ℝ → ℝ) = fun s ↦ c * s := rfl
    have he_symm : (e.symm : ℝ → ℝ) = fun y ↦ c⁻¹ * y := rfl
    have hmeas : Measurable (fun y ↦ ENNReal.ofReal (stableSubDensity (2 * α) 1 (e.symm y))) :=
      ((measurable_stableSubDensity (2 * α) 1).comp e.symm.measurable).ennreal_ofReal
    rw [← he_coe, MeasurableEquiv.map_withDensity, he_coe, Real.map_volume_mul_left hc_pos.ne',
      withDensity_smul_measure, abs_of_pos (inv_pos.mpr hc_pos), ← withDensity_smul _ hmeas]
    refine withDensity_congr_ae (ae_of_all _ fun y ↦ ?_)
    rw [he_symm, Pi.smul_apply, smul_eq_mul, ← ENNReal.ofReal_mul (inv_nonneg.mpr hc_pos.le)]
    dsimp only
    rw [mul_comm c⁻¹ y]
  rw [hpush] at hmap
  have hm1 : Measurable (fun y : ℝ ↦
      ENNReal.ofReal (c⁻¹ * stableSubDensity (2 * α) 1 (y * c⁻¹))) :=
    ((measurable_stableSubDensity (2 * α) 1).comp
      (measurable_id.mul measurable_const)).const_mul _ |>.ennreal_ofReal
  have hm2 : Measurable (fun y : ℝ ↦ ENNReal.ofReal (stableSubDensity (2 * α) t y)) :=
    (measurable_stableSubDensity (2 * α) t).ennreal_ofReal
  have hae_enn := (withDensity_eq_iff_of_sigmaFinite hm1.aemeasurable hm2.aemeasurable).mp hmap
  have hae : (fun y : ℝ ↦ stableSubDensity (2 * α) t y) =ᵐ[volume]
      fun y ↦ c⁻¹ * stableSubDensity (2 * α) 1 (y * c⁻¹) := by
    filter_upwards [hae_enn] with y hy
    have hnn1 : 0 ≤ c⁻¹ * stableSubDensity (2 * α) 1 (y * c⁻¹) :=
      mul_nonneg (inv_nonneg.mpr hc_pos.le) (stableSubDensity_nonneg _ _ _)
    have hnn2 : 0 ≤ stableSubDensity (2 * α) t y := stableSubDensity_nonneg _ _ _
    exact (ENNReal.ofReal_eq_ofReal_iff hnn2 hnn1).mp hy.symm
  have hcont1 : Continuous (fun y : ℝ ↦ stableSubDensity (2 * α) t y) :=
    continuous_stableSubDensity (2 * α) t
  have hcont2 : Continuous (fun y : ℝ ↦ c⁻¹ * stableSubDensity (2 * α) 1 (y * c⁻¹)) :=
    continuous_const.mul ((continuous_stableSubDensity (2 * α) 1).comp
      (continuous_id.mul continuous_const))
  have hpt := Measure.eq_of_ae_eq hae hcont1 hcont2
  rw [hc_inv]
  exact congr_fun hpt x

private lemma gamma_ratio_pos {α θ : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (hθ : -α < θ) :
    0 < Real.Gamma (θ + 1) / Real.Gamma (θ / α + 1) := by
  have h1 : 0 < θ + 1 := by linarith
  have h2 : 0 < θ / α + 1 := by
    rw [div_add_one hα0.ne']
    exact div_pos (by linarith) hα0
  exact div_pos (Real.Gamma_pos_of_pos h1) (Real.Gamma_pos_of_pos h2)

private lemma rpow_neg_eq_gamma_inv_integral {r x : ℝ} (hr : 0 < r) (hx : 0 < x) :
    x ^ (-r) = (Real.Gamma r)⁻¹ * ∫ u in Ioi (0 : ℝ), u ^ (r - 1) * Real.exp (-(u * x)) := by
  have hint := Real.integral_rpow_mul_exp_neg_mul_Ioi hr hx
  have hswap : ∫ u in Ioi (0 : ℝ), u ^ (r - 1) * Real.exp (-(u * x)) =
      (1 / x) ^ r * Real.Gamma r := by
    simpa only [mul_comm _ x] using hint
  rw [hswap, one_div, Real.inv_rpow hx.le, ← Real.rpow_neg hx.le]
  have hΓ : Real.Gamma r ≠ 0 := (Real.Gamma_pos_of_pos hr).ne'
  field_simp [hΓ]

private lemma integrableOn_rpow_mul_exp_neg_mul {r x : ℝ} (hr : 0 < r) (hx : 0 < x) :
    IntegrableOn (fun u : ℝ ↦ u ^ (r - 1) * Real.exp (-(u * x))) (Ioi 0) volume := by
  have h0 : IntegrableOn (fun w : ℝ ↦ w ^ (r - 1) * Real.exp (-w)) (Ioi 0) volume := by
    simpa [Real.rpow_one] using
      integrableOn_rpow_mul_exp_neg_rpow (p := 1) (s := r - 1) (by linarith) one_pos
  have h1 : IntegrableOn (fun u : ℝ ↦ (x * u) ^ (r - 1) * Real.exp (-(x * u))) (Ioi 0) volume :=
    (integrableOn_Ioi_comp_mul_left_iff (fun w : ℝ ↦ w ^ (r - 1) * Real.exp (-w)) 0 hx).mpr
      (by simpa [mul_zero] using h0)
  refine IntegrableOn.congr_fun (h1.const_mul (x ^ (r - 1))⁻¹) (fun u hu ↦ ?_) measurableSet_Ioi
  rw [Real.mul_rpow hx.le (mem_Ioi.mp hu).le, mul_comm x u]
  have hxr : x ^ (r - 1) ≠ 0 := (Real.rpow_pos_of_pos hx _).ne'
  field_simp [hxr]

private lemma integral_rpow_neg_mul_stableSubDensity_pos {α θ t : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    (hθ : 0 < θ) (ht : 0 < t) :
    ∫ x in Ioi 0, x ^ (-θ) * stableSubDensity (2 * α) t x =
      Real.Gamma (θ / α + 1) / Real.Gamma (θ + 1) * t ^ (-(θ / α)) := by
  have h2α0 : 0 < 2 * α := two_mul_pos hα0
  have h2α2 : 2 * α < 2 := two_mul_lt_two hα1
  have hΓθ : 0 < Real.Gamma θ := Real.Gamma_pos_of_pos hθ
  have hint_lhs : IntegrableOn (fun x : ℝ ↦ x ^ (-θ) * stableSubDensity (2 * α) t x)
      (Ioi 0) volume :=
    integrableOn_rpow_neg_mul_stableSubDensity h2α0 h2α2 ht hθ
  have hmeas2 : Measurable (fun p : ℝ × ℝ ↦
      ENNReal.ofReal (p.2 ^ (θ - 1) * Real.exp (-(p.2 * p.1)) *
        stableSubDensity (2 * α) t p.1)) :=
    (((measurable_snd.pow_const (θ - 1)).mul
      (Real.measurable_exp.comp (measurable_snd.mul measurable_fst).neg)).mul
      ((measurable_stableSubDensity (2 * α) t).comp measurable_fst)).ennreal_ofReal
  have hmeas_inner : Measurable (fun x : ℝ ↦ ∫⁻ u in Ioi (0 : ℝ),
      ENNReal.ofReal (u ^ (θ - 1) * Real.exp (-(u * x)) * stableSubDensity (2 * α) t x)) :=
    hmeas2.lintegral_prod_right' (ν := volume.restrict (Ioi (0 : ℝ)))
  have htonelli : ∫⁻ x in Ioi (0 : ℝ), ENNReal.ofReal (x ^ (-θ) * stableSubDensity (2 * α) t x) =
      ENNReal.ofReal (Real.Gamma θ)⁻¹ *
        ∫⁻ u in Ioi (0 : ℝ), ENNReal.ofReal (u ^ (θ - 1) * Real.exp (-t * u ^ α)) := by
    have hstep1 : ∫⁻ x in Ioi (0 : ℝ),
          ENNReal.ofReal (x ^ (-θ) * stableSubDensity (2 * α) t x) =
        ENNReal.ofReal (Real.Gamma θ)⁻¹ *
          ∫⁻ x in Ioi (0 : ℝ), ∫⁻ u in Ioi (0 : ℝ),
            ENNReal.ofReal (u ^ (θ - 1) * Real.exp (-(u * x)) *
              stableSubDensity (2 * α) t x) := by
      rw [← lintegral_const_mul _ hmeas_inner]
      refine setLIntegral_congr_fun measurableSet_Ioi fun x hx ↦ ?_
      rw [rpow_neg_eq_gamma_inv_integral hθ hx, mul_assoc, ← integral_mul_const,
        ENNReal.ofReal_mul (inv_nonneg.mpr hΓθ.le),
        ofReal_integral_eq_lintegral_ofReal
          ((integrableOn_rpow_mul_exp_neg_mul hθ hx).mul_const _)
          (ae_restrict_of_forall_mem measurableSet_Ioi fun u hu ↦
            mul_nonneg (mul_nonneg (Real.rpow_nonneg hu.le _) (Real.exp_pos _).le)
              (stableSubDensity_nonneg _ _ _))]
    rw [hstep1, lintegral_lintegral_swap hmeas2.aemeasurable]
    congr 1
    refine setLIntegral_congr_fun measurableSet_Ioi fun u hu ↦ ?_
    have hm_x : Measurable (fun x : ℝ ↦ Real.exp (-(u * x)) * stableSubDensity (2 * α) t x) :=
      (Real.continuous_exp.comp (continuous_const.mul continuous_id).neg).measurable.mul
        (measurable_stableSubDensity (2 * α) t)
    have hint_x : IntegrableOn (fun x : ℝ ↦ Real.exp (-(u * x)) * stableSubDensity (2 * α) t x)
        (Ioi 0) volume := by
      refine (integrableOn_stableSubDensity (2 * α) t).mono' hm_x.aestronglyMeasurable ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
      rw [Real.norm_of_nonneg (mul_nonneg (Real.exp_pos _).le (stableSubDensity_nonneg _ _ _))]
      exact mul_le_of_le_one_left (stableSubDensity_nonneg _ _ _)
        (Real.exp_le_one_iff.mpr (by nlinarith [hu.le, hx.le]))
    have hpull : ∫⁻ x in Ioi (0 : ℝ),
          ENNReal.ofReal (u ^ (θ - 1) * Real.exp (-(u * x)) * stableSubDensity (2 * α) t x) =
        ENNReal.ofReal (u ^ (θ - 1)) * ∫⁻ x in Ioi (0 : ℝ),
          ENNReal.ofReal (Real.exp (-(u * x)) * stableSubDensity (2 * α) t x) := by
      rw [← lintegral_const_mul _ hm_x.ennreal_ofReal]
      refine setLIntegral_congr_fun measurableSet_Ioi fun x _ ↦ ?_
      rw [mul_assoc, ENNReal.ofReal_mul (Real.rpow_nonneg hu.le _)]
    rw [hpull, ← ofReal_integral_eq_lintegral_ofReal hint_x
        (ae_restrict_of_forall_mem measurableSet_Ioi fun x _ ↦
          mul_nonneg (Real.exp_pos _).le (stableSubDensity_nonneg _ _ _)),
      laplace_stableSubDensity h2α0 h2α2 ht hu.le,
      show 2 * α / 2 = α by ring, neg_mul, ← ENNReal.ofReal_mul (Real.rpow_nonneg hu.le _)]
  have houter_int : IntegrableOn (fun u : ℝ ↦ u ^ (θ - 1) * Real.exp (-t * u ^ α))
      (Ioi 0) volume := by
    have h0 := integrableOn_rpow_mul_exp_neg_rpow (p := α) (s := θ - 1) (by linarith) hα0
    set c : ℝ := t ^ (1 / α)
    have hc : 0 < c := Real.rpow_pos_of_pos ht _
    have h1 : IntegrableOn (fun u : ℝ ↦ (c * u) ^ (θ - 1) * Real.exp (-(c * u) ^ α))
        (Ioi 0) volume :=
      (integrableOn_Ioi_comp_mul_left_iff (fun w : ℝ ↦ w ^ (θ - 1) * Real.exp (-w ^ α)) 0 hc).mpr
        (by simpa [mul_zero] using h0)
    refine IntegrableOn.congr_fun (h1.const_mul (c ^ (θ - 1))⁻¹) (fun u hu ↦ ?_) measurableSet_Ioi
    rw [Real.mul_rpow hc.le (mem_Ioi.mp hu).le, Real.mul_rpow hc.le (mem_Ioi.mp hu).le]
    have hca : c ^ α = t := by
      dsimp only [c]
      rw [← Real.rpow_mul ht.le, one_div_mul_cancel hα0.ne', Real.rpow_one]
    have hcr : c ^ (θ - 1) ≠ 0 := (Real.rpow_pos_of_pos hc _).ne'
    rw [hca, neg_mul]
    field_simp [hcr]
  have hrhs_eval := integral_rpow_mul_exp_neg_mul_rpow (p := α) (q := θ - 1) (b := t)
    hα0 (by linarith) ht
  have hlhs_nn : 0 ≤ ∫ x in Ioi 0, x ^ (-θ) * stableSubDensity (2 * α) t x :=
    setIntegral_nonneg measurableSet_Ioi fun x hx ↦
      mul_nonneg (Real.rpow_nonneg hx.le _) (stableSubDensity_nonneg _ _ _)
  have houter_nn : 0 ≤ ∫ u in Ioi 0, u ^ (θ - 1) * Real.exp (-t * u ^ α) :=
    setIntegral_nonneg measurableSet_Ioi fun u hu ↦
      mul_nonneg (Real.rpow_nonneg hu.le _) (Real.exp_pos _).le
  rw [← ofReal_integral_eq_lintegral_ofReal hint_lhs
      (ae_restrict_of_forall_mem measurableSet_Ioi fun x hx ↦
        mul_nonneg (Real.rpow_nonneg hx.le _) (stableSubDensity_nonneg _ _ _)),
    ← ofReal_integral_eq_lintegral_ofReal houter_int
      (ae_restrict_of_forall_mem measurableSet_Ioi fun u hu ↦
        mul_nonneg (Real.rpow_nonneg hu.le _) (Real.exp_pos _).le),
    ← ENNReal.ofReal_mul (inv_nonneg.mpr hΓθ.le)] at htonelli
  have heq := (ENNReal.ofReal_eq_ofReal_iff hlhs_nn
    (mul_nonneg (inv_nonneg.mpr hΓθ.le) houter_nn)).mp htonelli
  rw [heq, hrhs_eval, sub_add_cancel]
  have hG1 : Real.Gamma (θ + 1) = θ * Real.Gamma θ := Real.Gamma_add_one hθ.ne'
  have hG2 : Real.Gamma (θ / α + 1) = (θ / α) * Real.Gamma (θ / α) :=
    Real.Gamma_add_one (div_pos hθ hα0).ne'
  rw [hG1, hG2, neg_div]
  have hΓθ_ne : Real.Gamma θ ≠ 0 := hΓθ.ne'
  field_simp [hθ.ne', hα0.ne', hΓθ_ne]

private lemma rpow_pos_eq_compensated_integral {q x : ℝ} (hq0 : 0 < q) (hq1 : q < 1) (hx : 0 < x) :
    x ^ q = q / Real.Gamma (1 - q) *
      ∫ u in Ioi (0 : ℝ), u ^ (-(q + 1)) * (1 - Real.exp (-(u * x))) := by
  have hint := TauCeti.integral_Ioi_rpow_neg_mul_one_sub_exp_neg_mul_rpow (p := 1) hx hq0 hq1
  have hrewrite : ∫ u in Ioi (0 : ℝ), u ^ (-(q + 1)) * (1 - Real.exp (-(u * x))) =
      x ^ q * (Real.Gamma (1 - q) / q) := by
    simpa only [Real.rpow_one, div_one, mul_comm _ x] using hint
  rw [hrewrite]
  have hΓ : Real.Gamma (1 - q) ≠ 0 := (Real.Gamma_pos_of_pos (by linarith)).ne'
  field_simp [hq0.ne', hΓ]

private lemma integrableOn_compensated_mul {q x : ℝ} (hq0 : 0 < q) (hq1 : q < 1) (hx : 0 < x) :
    IntegrableOn (fun u : ℝ ↦ u ^ (-(q + 1)) * (1 - Real.exp (-(u * x)))) (Ioi 0) volume := by
  have h0 : IntegrableOn (fun w : ℝ ↦ w ^ (-(q + 1)) * (1 - Real.exp (-w))) (Ioi 0) volume := by
    simpa only [Real.rpow_one] using
      TauCeti.integrableOn_rpow_neg_mul_one_sub_exp_neg_rpow (p := 1) hq0 hq1
  have h1 : IntegrableOn (fun u : ℝ ↦ (x * u) ^ (-(q + 1)) * (1 - Real.exp (-(x * u))))
      (Ioi 0) volume :=
    (integrableOn_Ioi_comp_mul_left_iff
      (fun w : ℝ ↦ w ^ (-(q + 1)) * (1 - Real.exp (-w))) 0 hx).mpr (by simpa [mul_zero] using h0)
  refine IntegrableOn.congr_fun (h1.const_mul (x ^ (q + 1))) (fun u hu ↦ ?_) measurableSet_Ioi
  rw [Real.mul_rpow hx.le (mem_Ioi.mp hu).le, mul_comm x u]
  have hmul : x ^ (q + 1) * x ^ (-(q + 1)) = 1 := by
    rw [← Real.rpow_add hx, add_neg_cancel, Real.rpow_zero]
  linear_combination (u ^ (-(q + 1)) * (1 - Real.exp (-(u * x)))) * hmul

private lemma integrableOn_compensated_rpow_mul {α q t : ℝ} (hq0 : 0 < q) (hqα : q < α)
    (ht : 0 < t) :
    IntegrableOn (fun u : ℝ ↦ u ^ (-(q + 1)) * (1 - Real.exp (-(t * u ^ α)))) (Ioi 0) volume := by
  have hα0 : 0 < α := hq0.trans hqα
  have h0 := TauCeti.integrableOn_rpow_neg_mul_one_sub_exp_neg_rpow (p := α) hq0 hqα
  set s : ℝ := t ^ (1 / α)
  have hs : 0 < s := Real.rpow_pos_of_pos ht _
  have h1 : IntegrableOn (fun u : ℝ ↦ (s * u) ^ (-(q + 1)) * (1 - Real.exp (-(s * u) ^ α)))
      (Ioi 0) volume :=
    (integrableOn_Ioi_comp_mul_left_iff
      (fun w : ℝ ↦ w ^ (-(q + 1)) * (1 - Real.exp (-w ^ α))) 0 hs).mpr
      (by simpa [mul_zero] using h0)
  refine IntegrableOn.congr_fun (h1.const_mul (s ^ (q + 1))) (fun u hu ↦ ?_) measurableSet_Ioi
  rw [Real.mul_rpow hs.le (mem_Ioi.mp hu).le, Real.mul_rpow hs.le (mem_Ioi.mp hu).le]
  have hsa : s ^ α = t := by
    dsimp only [s]
    rw [← Real.rpow_mul ht.le, one_div_mul_cancel hα0.ne', Real.rpow_one]
  have hmul : s ^ (q + 1) * s ^ (-(q + 1)) = 1 := by
    rw [← Real.rpow_add hs, add_neg_cancel, Real.rpow_zero]
  rw [hsa]
  linear_combination (u ^ (-(q + 1)) * (1 - Real.exp (-(t * u ^ α)))) * hmul

private lemma lintegral_rpow_pos_mul_stableSubDensity {α q t : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    (hq0 : 0 < q) (hqα : q < α) (ht : 0 < t) :
    ∫⁻ x in Ioi (0 : ℝ), ENNReal.ofReal (x ^ q * stableSubDensity (2 * α) t x) =
      ENNReal.ofReal (Real.Gamma (1 - q / α) / Real.Gamma (1 - q) * t ^ (q / α)) := by
  have h2α0 : 0 < 2 * α := two_mul_pos hα0
  have h2α2 : 2 * α < 2 := two_mul_lt_two hα1
  have hq1 : q < 1 := hqα.trans hα1
  have hc_pos : 0 < q / Real.Gamma (1 - q) :=
    div_pos hq0 (Real.Gamma_pos_of_pos (by linarith))
  have hmeas2 : Measurable (fun p : ℝ × ℝ ↦
      ENNReal.ofReal (p.2 ^ (-(q + 1)) * (1 - Real.exp (-(p.2 * p.1))) *
        stableSubDensity (2 * α) t p.1)) :=
    (((measurable_snd.pow_const (-(q + 1))).mul
      (measurable_const.sub (Real.measurable_exp.comp (measurable_snd.mul measurable_fst).neg))).mul
      ((measurable_stableSubDensity (2 * α) t).comp measurable_fst)).ennreal_ofReal
  have hmeas_inner : Measurable (fun x : ℝ ↦ ∫⁻ u in Ioi (0 : ℝ),
      ENNReal.ofReal (u ^ (-(q + 1)) * (1 - Real.exp (-(u * x))) *
        stableSubDensity (2 * α) t x)) :=
    hmeas2.lintegral_prod_right' (ν := volume.restrict (Ioi (0 : ℝ)))
  have hstep1 : ∫⁻ x in Ioi (0 : ℝ), ENNReal.ofReal (x ^ q * stableSubDensity (2 * α) t x) =
      ENNReal.ofReal (q / Real.Gamma (1 - q)) *
        ∫⁻ x in Ioi (0 : ℝ), ∫⁻ u in Ioi (0 : ℝ),
          ENNReal.ofReal (u ^ (-(q + 1)) * (1 - Real.exp (-(u * x))) *
            stableSubDensity (2 * α) t x) := by
    rw [← lintegral_const_mul _ hmeas_inner]
    refine setLIntegral_congr_fun measurableSet_Ioi fun x hx ↦ ?_
    rw [rpow_pos_eq_compensated_integral hq0 hq1 hx, mul_assoc, ← integral_mul_const,
      ENNReal.ofReal_mul hc_pos.le,
      ofReal_integral_eq_lintegral_ofReal
        ((integrableOn_compensated_mul hq0 hq1 hx).mul_const _)
        (ae_restrict_of_forall_mem measurableSet_Ioi fun u hu ↦
          mul_nonneg (mul_nonneg (Real.rpow_nonneg hu.le _)
            (sub_nonneg.mpr (Real.exp_le_one_iff.mpr (by nlinarith [hu.le, hx.le]))))
            (stableSubDensity_nonneg _ _ _))]
  rw [hstep1, lintegral_lintegral_swap hmeas2.aemeasurable]
  have hstep2 : (∫⁻ u in Ioi (0 : ℝ), ∫⁻ x in Ioi (0 : ℝ),
        ENNReal.ofReal (u ^ (-(q + 1)) * (1 - Real.exp (-(u * x))) *
          stableSubDensity (2 * α) t x)) =
      ∫⁻ u in Ioi (0 : ℝ), ENNReal.ofReal (u ^ (-(q + 1)) * (1 - Real.exp (-(t * u ^ α)))) := by
    refine setLIntegral_congr_fun measurableSet_Ioi fun u hu ↦ ?_
    have hm_x : Measurable (fun x : ℝ ↦
        (1 - Real.exp (-(u * x))) * stableSubDensity (2 * α) t x) :=
      (measurable_const.sub
        (Real.continuous_exp.comp (continuous_const.mul continuous_id).neg).measurable).mul
        (measurable_stableSubDensity (2 * α) t)
    have hint_exp : IntegrableOn (fun x : ℝ ↦ Real.exp (-(u * x)) * stableSubDensity (2 * α) t x)
        (Ioi 0) volume := by
      refine (integrableOn_stableSubDensity (2 * α) t).mono'
        ((Real.continuous_exp.comp (continuous_const.mul continuous_id).neg).measurable.mul
          (measurable_stableSubDensity (2 * α) t)).aestronglyMeasurable ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
      rw [Real.norm_of_nonneg (mul_nonneg (Real.exp_pos _).le (stableSubDensity_nonneg _ _ _))]
      exact mul_le_of_le_one_left (stableSubDensity_nonneg _ _ _)
        (Real.exp_le_one_iff.mpr (by nlinarith [hu.le, hx.le]))
    have hint_diff : IntegrableOn
        (fun x : ℝ ↦ (1 - Real.exp (-(u * x))) * stableSubDensity (2 * α) t x) (Ioi 0) volume := by
      refine IntegrableOn.congr_fun ((integrableOn_stableSubDensity (2 * α) t).sub hint_exp)
        (fun x _ ↦ by simp only [Pi.sub_apply]; ring) measurableSet_Ioi
    have heval_x : ∫ x in Ioi (0 : ℝ), (1 - Real.exp (-(u * x))) * stableSubDensity (2 * α) t x =
        1 - Real.exp (-(t * u ^ α)) := by
      calc ∫ x in Ioi (0 : ℝ), (1 - Real.exp (-(u * x))) * stableSubDensity (2 * α) t x
        _ = ∫ x in Ioi (0 : ℝ),
              (stableSubDensity (2 * α) t x -
                Real.exp (-(u * x)) * stableSubDensity (2 * α) t x) :=
            setIntegral_congr_fun measurableSet_Ioi fun x _ ↦ by ring
        _ = (∫ x in Ioi (0 : ℝ), stableSubDensity (2 * α) t x) -
              ∫ x in Ioi (0 : ℝ), Real.exp (-(u * x)) * stableSubDensity (2 * α) t x :=
            integral_sub (integrableOn_stableSubDensity (2 * α) t) hint_exp
        _ = 1 - Real.exp (-(t * u ^ α)) := by
            rw [setIntegral_stableSubDensity_Ioi h2α0 h2α2 ht,
              laplace_stableSubDensity h2α0 h2α2 ht hu.le, show 2 * α / 2 = α by ring]
    have hpull : ∫⁻ x in Ioi (0 : ℝ),
          ENNReal.ofReal (u ^ (-(q + 1)) * (1 - Real.exp (-(u * x))) *
            stableSubDensity (2 * α) t x) =
        ENNReal.ofReal (u ^ (-(q + 1))) * ∫⁻ x in Ioi (0 : ℝ),
          ENNReal.ofReal ((1 - Real.exp (-(u * x))) * stableSubDensity (2 * α) t x) := by
      rw [← lintegral_const_mul _ hm_x.ennreal_ofReal]
      refine setLIntegral_congr_fun measurableSet_Ioi fun x _ ↦ ?_
      rw [mul_assoc, ENNReal.ofReal_mul (Real.rpow_nonneg hu.le _)]
    rw [hpull, ← ofReal_integral_eq_lintegral_ofReal hint_diff
        (ae_restrict_of_forall_mem measurableSet_Ioi fun x hx ↦
          mul_nonneg (sub_nonneg.mpr (Real.exp_le_one_iff.mpr (by nlinarith [hu.le, hx.le])))
            (stableSubDensity_nonneg _ _ _)),
      heval_x, ← ENNReal.ofReal_mul (Real.rpow_nonneg hu.le _)]
  rw [hstep2]
  have houter_int := integrableOn_compensated_rpow_mul hq0 hqα ht
  rw [← ofReal_integral_eq_lintegral_ofReal houter_int
      (ae_restrict_of_forall_mem measurableSet_Ioi fun u hu ↦
        mul_nonneg (Real.rpow_nonneg hu.le _)
          (sub_nonneg.mpr (Real.exp_le_one_iff.mpr
            (neg_nonpos.mpr (mul_nonneg ht.le (Real.rpow_nonneg hu.le _))))))]
  set s : ℝ := t ^ (1 / α)
  have hs : 0 < s := Real.rpow_pos_of_pos ht _
  have heval_outer : ∫ u in Ioi (0 : ℝ), u ^ (-(q + 1)) * (1 - Real.exp (-(t * u ^ α))) =
      t ^ (q / α) * (Real.Gamma (1 - q / α) / q) := by
    have hsub := TauCeti.integral_Ioi_rpow_neg_mul_one_sub_exp_neg_mul_rpow hs hq0 hqα
    have hsq : s ^ q = t ^ (q / α) := by
      dsimp only [s]
      rw [← Real.rpow_mul ht.le, one_div_mul_eq_div]
    rw [← hsq, ← hsub]
    refine setIntegral_congr_fun measurableSet_Ioi fun u hu ↦ ?_
    rw [Real.mul_rpow hs.le hu.le]
    have hsa : s ^ α = t := by
      dsimp only [s]
      rw [← Real.rpow_mul ht.le, one_div_mul_cancel hα0.ne', Real.rpow_one]
    rw [hsa]
  rw [heval_outer, ← ENNReal.ofReal_mul hc_pos.le]
  congr 1
  have hΓ : Real.Gamma (1 - q) ≠ 0 := (Real.Gamma_pos_of_pos (by linarith)).ne'
  field_simp [hq0.ne', hΓ]

/-- Integrability of $x \mapsto x^{-\theta} f_\alpha(x \mid t)$ on $(0, \infty)$ for all
$0 < \alpha < 1$, $\theta > -\alpha$, and $t > 0$. -/
theorem integrableOn_rpow_neg_mul_stableSubDensity_of_gt {α θ t : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    (hθ : -α < θ) (ht : 0 < t) :
    IntegrableOn (fun x : ℝ ↦ x ^ (-θ) * stableSubDensity (2 * α) t x) (Ioi 0) volume := by
  have h2α0 : 0 < 2 * α := two_mul_pos hα0
  have h2α2 : 2 * α < 2 := two_mul_lt_two hα1
  rcases lt_trichotomy 0 θ with hθpos | rfl | hθneg
  · exact integrableOn_rpow_neg_mul_stableSubDensity h2α0 h2α2 ht hθpos
  · simpa only [neg_zero, Real.rpow_zero, one_mul] using integrableOn_stableSubDensity (2 * α) t
  · set q : ℝ := -θ
    have hq0 : 0 < q := by linarith
    have hqα : q < α := by linarith
    have hmeas : Measurable (fun x : ℝ ↦ x ^ q * stableSubDensity (2 * α) t x) :=
      (measurable_id.pow_const q).mul (measurable_stableSubDensity (2 * α) t)
    refine ⟨hmeas.aestronglyMeasurable, ?_⟩
    rw [HasFiniteIntegral]
    have hfin : ∫⁻ x in Ioi (0 : ℝ), ‖x ^ q * stableSubDensity (2 * α) t x‖ₑ =
        ∫⁻ x in Ioi (0 : ℝ), ENNReal.ofReal (x ^ q * stableSubDensity (2 * α) t x) := by
      refine setLIntegral_congr_fun measurableSet_Ioi fun x hx ↦ ?_
      rw [Real.eNorm_eq_ofReal (mul_nonneg (Real.rpow_nonneg hx.le _)
        (stableSubDensity_nonneg _ _ _))]
    rw [hfin, lintegral_rpow_pos_mul_stableSubDensity hα0 hα1 hq0 hqα ht]
    exact ENNReal.ofReal_lt_top

/-- Exact negative and small positive moments of the one-sided $\alpha$-stable density
(`eq:tiltedstablenormfactor`): for $0 < \alpha < 1$, $\theta > -\alpha$, and $t > 0$,
$$\int_0^\infty x^{-\theta} f_\alpha(x \mid t)\,dx =
\frac{\Gamma(\theta / \alpha + 1)}{\Gamma(\theta + 1)} t^{-\theta / \alpha}.$$ -/
theorem integral_rpow_neg_mul_stableSubDensity {α θ t : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    (hθ : -α < θ) (ht : 0 < t) :
    ∫ x in Ioi 0, x ^ (-θ) * stableSubDensity (2 * α) t x =
      Real.Gamma (θ / α + 1) / Real.Gamma (θ + 1) * t ^ (-(θ / α)) := by
  have h2α0 : 0 < 2 * α := two_mul_pos hα0
  have h2α2 : 2 * α < 2 := two_mul_lt_two hα1
  rcases lt_trichotomy 0 θ with hθpos | rfl | hθneg
  · exact integral_rpow_neg_mul_stableSubDensity_pos hα0 hα1 hθpos ht
  · simp [setIntegral_stableSubDensity_Ioi h2α0 h2α2 ht]
  · set q : ℝ := -θ
    have hq0 : 0 < q := by linarith
    have hqα : q < α := by linarith
    have hint := integrableOn_rpow_neg_mul_stableSubDensity_of_gt hα0 hα1 hθ ht
    have hlint := lintegral_rpow_pos_mul_stableSubDensity hα0 hα1 hq0 hqα ht
    rw [← ofReal_integral_eq_lintegral_ofReal hint
      (ae_restrict_of_forall_mem measurableSet_Ioi fun x hx ↦
        mul_nonneg (Real.rpow_nonneg hx.le _) (stableSubDensity_nonneg _ _ _))] at hlint
    have hlhs_nn : 0 ≤ ∫ x in Ioi 0, x ^ q * stableSubDensity (2 * α) t x :=
      setIntegral_nonneg measurableSet_Ioi fun x hx ↦
        mul_nonneg (Real.rpow_nonneg hx.le _) (stableSubDensity_nonneg _ _ _)
    have hrhs_nn : 0 ≤ Real.Gamma (1 - q / α) / Real.Gamma (1 - q) * t ^ (q / α) :=
      mul_nonneg
        (div_nonneg (Real.Gamma_pos_of_pos (by rw [sub_pos, div_lt_one hα0]; exact hqα)).le
          (Real.Gamma_pos_of_pos (by linarith [hqα.trans hα1])).le)
        (Real.rpow_nonneg ht.le _)
    have heq := (ENNReal.ofReal_eq_ofReal_iff hlhs_nn hrhs_nn).mp hlint
    have hsub1 : 1 - q / α = θ / α + 1 := by dsimp only [q]; ring
    have hsub2 : 1 - q = θ + 1 := by dsimp only [q]; ring
    have hsub3 : q / α = -(θ / α) := by dsimp only [q]; ring
    rw [hsub1, hsub2, hsub3] at heq
    exact heq

/-! ### Polynomially Tilted Stable Density -/

/-- Polynomially tilted one-sided $\alpha$-stable density (`eq:tiltedstablenormfactor`):
$$f_{\alpha,\theta}(x \mid t) =
\frac{\Gamma(\theta + 1)}{\Gamma(\theta / \alpha + 1)} t^{\theta/\alpha} x^{-\theta}
f_\alpha(x \mid t)$$
for $t > 0$ and $x > 0$, extended by $0$ elsewhere. -/
noncomputable def tiltedStableDensity (α θ t x : ℝ) : ℝ :=
  if 0 < t ∧ 0 < x then
    (Real.Gamma (θ + 1) / Real.Gamma (θ / α + 1)) * t ^ (θ / α) * x ^ (-θ) *
      stableSubDensity (2 * α) t x
  else 0

lemma tiltedStableDensity_def (α θ t x : ℝ) :
    tiltedStableDensity α θ t x =
      if 0 < t ∧ 0 < x then
        (Real.Gamma (θ + 1) / Real.Gamma (θ / α + 1)) * t ^ (θ / α) * x ^ (-θ) *
          stableSubDensity (2 * α) t x
      else 0 := rfl

lemma tiltedStableDensity_of_pos {α θ t x : ℝ} (ht : 0 < t) (hx : 0 < x) :
    tiltedStableDensity α θ t x =
      (Real.Gamma (θ + 1) / Real.Gamma (θ / α + 1)) * t ^ (θ / α) * x ^ (-θ) *
        stableSubDensity (2 * α) t x := by
  simp [tiltedStableDensity, ht, hx]

lemma tiltedStableDensity_nonneg {α θ t x : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (hθ : -α < θ) :
    0 ≤ tiltedStableDensity α θ t x := by
  rw [tiltedStableDensity]
  split_ifs with h
  · exact mul_nonneg (mul_nonneg (mul_nonneg (gamma_ratio_pos hα0 hα1 hθ).le
      (Real.rpow_nonneg h.1.le _)) (Real.rpow_nonneg h.2.le _))
      (stableSubDensity_nonneg _ _ _)
  · exact le_rfl

/-- At $\theta = 0$, the polynomially tilted stable density reduces to the untilted one-sided
$\alpha$-stable density for $0 < \alpha < 1$, $t > 0$, and $x \in \mathbb{R}$. -/
@[simp]
lemma tiltedStableDensity_zero {α t x : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (ht : 0 < t) :
    tiltedStableDensity α 0 t x = stableSubDensity (2 * α) t x := by
  by_cases hx : 0 < x
  · simp [tiltedStableDensity, ht, hx]
  · rw [tiltedStableDensity, ite_eq_right_iff.mpr fun h ↦ absurd h.2 hx,
      stableSubDensity_of_nonpos_right (two_mul_pos hα0) (two_mul_lt_two hα1) t (not_lt.mp hx)]

lemma measurable_tiltedStableDensity (α θ t : ℝ) : Measurable (tiltedStableDensity α θ t) := by
  have heq : tiltedStableDensity α θ t = fun x ↦
      if 0 < t ∧ 0 < x then
        (Real.Gamma (θ + 1) / Real.Gamma (θ / α + 1)) * t ^ (θ / α) * x ^ (-θ) *
          stableSubDensity (2 * α) t x
      else 0 := funext (tiltedStableDensity_def α θ t)
  rw [heq]
  refine Measurable.ite ?_ ?_ measurable_const
  · by_cases ht : 0 < t
    · simp only [ht, true_and]; exact measurableSet_Ioi
    · simp only [ht, false_and]; exact MeasurableSet.empty
  · exact (((measurable_const.mul measurable_const).mul
      (measurable_id.pow_const (-θ))).mul (measurable_stableSubDensity (2 * α) t))

theorem integrableOn_tiltedStableDensity {α θ t : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (hθ : -α < θ)
    (ht : 0 < t) :
    IntegrableOn (tiltedStableDensity α θ t) (Ioi 0) volume := by
  have hbase := integrableOn_rpow_neg_mul_stableSubDensity_of_gt hα0 hα1 hθ ht
  refine IntegrableOn.congr_fun
    (hbase.const_mul ((Real.Gamma (θ + 1) / Real.Gamma (θ / α + 1)) * t ^ (θ / α)))
    (fun x hx ↦ ?_) measurableSet_Ioi
  rw [tiltedStableDensity_of_pos ht (mem_Ioi.mp hx)]
  ring

/-- Unit-mass normalization of the polynomially tilted stable density (`eq:tiltedstablenormfactor`):
for $0 < \alpha < 1$, $\theta > -\alpha$, and $t > 0$,
$\int_0^\infty f_{\alpha,\theta}(x \mid t)\,dx = 1$. -/
theorem integral_tiltedStableDensity_Ioi {α θ t : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (hθ : -α < θ)
    (ht : 0 < t) :
    ∫ x in Ioi 0, tiltedStableDensity α θ t x = 1 := by
  have heq : ∫ x in Ioi 0, tiltedStableDensity α θ t x =
      ((Real.Gamma (θ + 1) / Real.Gamma (θ / α + 1)) * t ^ (θ / α)) *
        ∫ x in Ioi 0, x ^ (-θ) * stableSubDensity (2 * α) t x := by
    rw [← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioi fun x hx ↦ ?_
    rw [tiltedStableDensity_of_pos ht hx]
    ring
  rw [heq, integral_rpow_neg_mul_stableSubDensity hα0 hα1 hθ ht]
  have h1 : 0 < θ + 1 := by linarith
  have h2 : 0 < θ / α + 1 := by
    rw [div_add_one hα0.ne']
    exact div_pos (by linarith) hα0
  have hG1 : Real.Gamma (θ + 1) ≠ 0 := (Real.Gamma_pos_of_pos h1).ne'
  have hG2 : Real.Gamma (θ / α + 1) ≠ 0 := (Real.Gamma_pos_of_pos h2).ne'
  have hpow : t ^ (θ / α) * t ^ (-(θ / α)) = 1 := by
    rw [← Real.rpow_add ht, add_neg_cancel, Real.rpow_zero]
  have hGcancel : Real.Gamma (θ + 1) / Real.Gamma (θ / α + 1) *
      (Real.Gamma (θ / α + 1) / Real.Gamma (θ + 1)) = 1 := by
    rw [div_mul_div_comm, mul_comm (Real.Gamma (θ + 1)), div_self (mul_ne_zero hG2 hG1)]
  calc (Real.Gamma (θ + 1) / Real.Gamma (θ / α + 1) * t ^ (θ / α)) *
        (Real.Gamma (θ / α + 1) / Real.Gamma (θ + 1) * t ^ (-(θ / α)))
    _ = (Real.Gamma (θ + 1) / Real.Gamma (θ / α + 1) *
          (Real.Gamma (θ / α + 1) / Real.Gamma (θ + 1))) *
          (t ^ (θ / α) * t ^ (-(θ / α))) := by ring
    _ = 1 := by rw [hGcancel, hpow, mul_one]

/-! ### Generalized Mittag-Leffler Distribution $P_{\alpha, \theta}$ -/

/-- Density $p_{\alpha,\theta}(u)$ of the generalized Mittag-Leffler distribution
$P_{\alpha,\theta}$ (`eq:P_at1`):
$$p_{\alpha,\theta}(u) = \frac{\Gamma(\theta + 1)}{\Gamma(\theta / \alpha + 1)} \frac{1}{\alpha}
f_\alpha(u^{-1/\alpha} \mid 1) u^{(\theta - 1)/\alpha - 1}$$
for $u > 0$, extended by $0$ for $u \le 0$. -/
noncomputable def genPollardDensity (α θ u : ℝ) : ℝ :=
  if 0 < u then
    (Real.Gamma (θ + 1) / Real.Gamma (θ / α + 1)) * α⁻¹ *
      stableSubDensity (2 * α) 1 (u ^ (-1 / α)) * u ^ ((θ - 1) / α - 1)
  else 0

lemma genPollardDensity_def (α θ u : ℝ) :
    genPollardDensity α θ u =
      if 0 < u then
        (Real.Gamma (θ + 1) / Real.Gamma (θ / α + 1)) * α⁻¹ *
          stableSubDensity (2 * α) 1 (u ^ (-1 / α)) * u ^ ((θ - 1) / α - 1)
      else 0 := rfl

lemma genPollardDensity_of_pos {α θ u : ℝ} (hu : 0 < u) :
    genPollardDensity α θ u =
      (Real.Gamma (θ + 1) / Real.Gamma (θ / α + 1)) * α⁻¹ *
        stableSubDensity (2 * α) 1 (u ^ (-1 / α)) * u ^ ((θ - 1) / α - 1) := by
  simp [genPollardDensity, hu]

lemma genPollardDensity_of_nonpos (α θ : ℝ) {u : ℝ} (hu : u ≤ 0) :
    genPollardDensity α θ u = 0 := by
  simp [genPollardDensity, not_lt.mpr hu]

/-- Cumulative distribution function $P_{\alpha,\theta}(t) = \int_0^t p_{\alpha,\theta}(u)\,du$
for $t > 0$, extended by $0$ for $t \le 0$ (`eq:P_at1`). -/
noncomputable def genPollardCDF (α θ t : ℝ) : ℝ :=
  if 0 < t then ∫ u in Ioc 0 t, genPollardDensity α θ u else 0

lemma genPollardCDF_def (α θ t : ℝ) :
    genPollardCDF α θ t = if 0 < t then ∫ u in Ioc 0 t, genPollardDensity α θ u else 0 := rfl

/-- Probability measure $P_{\alpha,\theta}$ on $\mathbb{R}$ with Lebesgue density
`genPollardDensity α θ` (`eq:P_at1`). -/
noncomputable def genPollardMeasure (α θ : ℝ) : Measure ℝ :=
  volume.withDensity fun u ↦ ENNReal.ofReal (genPollardDensity α θ u)

lemma genPollardMeasure_def (α θ : ℝ) :
    genPollardMeasure α θ = volume.withDensity fun u ↦ ENNReal.ofReal (genPollardDensity α θ u) :=
  rfl

lemma genPollardDensity_nonneg {α θ u : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (hθ : -α < θ) :
    0 ≤ genPollardDensity α θ u := by
  rw [genPollardDensity]
  split_ifs with hu
  · exact mul_nonneg (mul_nonneg (mul_nonneg (gamma_ratio_pos hα0 hα1 hθ).le
      (inv_nonneg.mpr hα0.le)) (stableSubDensity_nonneg _ _ _)) (Real.rpow_nonneg hu.le _)
  · exact le_rfl

lemma measurable_genPollardDensity (α θ : ℝ) : Measurable (genPollardDensity α θ) := by
  have heq : genPollardDensity α θ = fun u ↦
      if 0 < u then
        (Real.Gamma (θ + 1) / Real.Gamma (θ / α + 1)) * α⁻¹ *
          stableSubDensity (2 * α) 1 (u ^ (-1 / α)) * u ^ ((θ - 1) / α - 1)
      else 0 := funext (genPollardDensity_def α θ)
  rw [heq]
  refine Measurable.ite measurableSet_Ioi ?_ measurable_const
  exact ((measurable_const.mul
    ((measurable_stableSubDensity (2 * α) 1).comp (measurable_id.pow_const (-1 / α)))).mul
    (measurable_id.pow_const ((θ - 1) / α - 1)))

/-- Section 8, item 2 (density): at $\theta = 0$, the generalized Mittag-Leffler density
coincides with the one-parameter Pollard density $p_\alpha$ (`pollardDensity`). -/
theorem genPollardDensity_zero_eq_pollardDensity (α u : ℝ) :
    genPollardDensity α 0 u = pollardDensity α u := by
  rw [genPollardDensity_def, pollardDensity_def]
  split_ifs with hu
  · simp only [zero_add, zero_div, Real.Gamma_one, div_one, one_mul, zero_sub, stableDensity_def]
  · rfl

/-- Section 8, item 2 (CDF): at $\theta = 0$, the generalized Mittag-Leffler distribution function
coincides with the one-parameter Pollard distribution function $P_\alpha(t)$ (`pollardCDF`). -/
theorem genPollardCDF_zero_eq_pollardCDF (α t : ℝ) :
    genPollardCDF α 0 t = pollardCDF α t := by
  rw [genPollardCDF_def, pollardCDF_def]
  split_ifs with ht
  · exact setIntegral_congr_fun measurableSet_Ioc fun u _ ↦
      genPollardDensity_zero_eq_pollardDensity α u
  · rfl

/-- Section 8, item 2 (measure): at $\theta = 0$, the generalized Mittag-Leffler probability
measure coincides with `pollardMeasure α`. -/
theorem genPollardMeasure_zero_eq_pollardMeasure (α : ℝ) :
    genPollardMeasure α 0 = pollardMeasure α := by
  rw [genPollardMeasure_def, pollardMeasure_def]
  congr 1; ext u
  rw [genPollardDensity_zero_eq_pollardDensity]

/-- Relation between the generalized Mittag-Leffler density and the one-parameter Pollard density
(`eq:P_at2`): for $0 < \alpha < 1$, $\theta \in \mathbb{R}$, and $u > 0$,
$$p_{\alpha,\theta}(u) =
\frac{\Gamma(\theta + 1)}{\Gamma(\theta / \alpha + 1)} u^{\theta/\alpha} p_\alpha(u).$$ -/
theorem genPollardDensity_eq_rpow_mul_pollard {α θ u : ℝ} (hα0 : 0 < α) (hu : 0 < u) :
    genPollardDensity α θ u =
      (Real.Gamma (θ + 1) / Real.Gamma (θ / α + 1)) * u ^ (θ / α) *
        pollardDensity α u := by
  rw [← genPollardDensity_zero_eq_pollardDensity, genPollardDensity_of_pos hu,
    genPollardDensity_of_pos hu]
  simp only [zero_add, zero_div, Real.Gamma_one, div_one, one_mul, zero_sub]
  have hpow : u ^ (θ / α) * u ^ (-1 / α - 1) = u ^ ((θ - 1) / α - 1) := by
    rw [← Real.rpow_add hu]
    congr 1
    field_simp [hα0.ne']
    ring
  calc (Real.Gamma (θ + 1) / Real.Gamma (θ / α + 1)) * α⁻¹ *
        stableSubDensity (2 * α) 1 (u ^ (-1 / α)) * u ^ ((θ - 1) / α - 1)
    _ = (Real.Gamma (θ + 1) / Real.Gamma (θ / α + 1)) * α⁻¹ *
          stableSubDensity (2 * α) 1 (u ^ (-1 / α)) * (u ^ (θ / α) * u ^ (-1 / α - 1)) := by
        rw [hpow]
    _ = _ := by ring

/-- Measure-level polynomial tilting identity (`eq:P_at2`, Section 8): for $0 < \alpha$ and
$\theta \in \mathbb{R}$,
$$dP_{\alpha,\theta}(t) = \frac{\Gamma(\theta + 1)}{\Gamma(\theta / \alpha + 1)}
  t^{\theta/\alpha}\,dP_\alpha(t).$$ -/
theorem genPollardMeasure_eq_withDensity_pollardMeasure {α θ : ℝ} (hα0 : 0 < α) :
    genPollardMeasure α θ =
      (pollardMeasure α).withDensity (fun t : ℝ ↦
        ENNReal.ofReal ((Real.Gamma (θ + 1) / Real.Gamma (θ / α + 1)) * t ^ (θ / α))) := by
  have hm1 : Measurable (fun u : ℝ ↦ ENNReal.ofReal (pollardDensity α u)) :=
    (measurable_pollardDensity α).ennreal_ofReal
  have hm2 : Measurable (fun u : ℝ ↦
      ENNReal.ofReal ((Real.Gamma (θ + 1) / Real.Gamma (θ / α + 1)) * u ^ (θ / α))) :=
    (measurable_const.mul (measurable_id.pow_const (θ / α))).ennreal_ofReal
  rw [genPollardMeasure_def, pollardMeasure_def, ← withDensity_mul _ hm1 hm2]
  congr 1; ext u
  dsimp only [Pi.mul_apply]
  by_cases hu : 0 < u
  · rw [genPollardDensity_eq_rpow_mul_pollard hα0 hu, mul_comm,
      ENNReal.ofReal_mul (pollardDensity_nonneg hα0 u)]
  · have hle : u ≤ 0 := not_lt.mp hu
    rw [genPollardDensity_of_nonpos α θ hle, pollardDensity_of_nonpos α hle,
      ENNReal.ofReal_zero, zero_mul]

private lemma genPollardDensity_eq_subst {α θ u : ℝ} (hα0 : 0 < α) (hu : 0 < u) :
    genPollardDensity α θ u =
      (Real.Gamma (θ + 1) / Real.Gamma (θ / α + 1)) *
        (|-1 / α| * u ^ (-1 / α - 1)) *
        ((u ^ (-1 / α)) ^ (-θ) * stableSubDensity (2 * α) 1 (u ^ (-1 / α))) := by
  rw [genPollardDensity_of_pos hu]
  have habs : |-1 / α| = α⁻¹ := by
    rw [abs_of_neg (div_neg_of_neg_of_pos (by norm_num) hα0), neg_div, neg_neg, one_div]
  have hpow : u ^ (-1 / α - 1) * (u ^ (-1 / α)) ^ (-θ) = u ^ ((θ - 1) / α - 1) := by
    rw [← Real.rpow_mul hu.le, ← Real.rpow_add hu]
    congr 1
    field_simp [hα0.ne']
    ring
  rw [habs]
  calc (Real.Gamma (θ + 1) / Real.Gamma (θ / α + 1)) * α⁻¹ *
        stableSubDensity (2 * α) 1 (u ^ (-1 / α)) * u ^ ((θ - 1) / α - 1)
    _ = (Real.Gamma (θ + 1) / Real.Gamma (θ / α + 1)) * α⁻¹ *
          stableSubDensity (2 * α) 1 (u ^ (-1 / α)) *
          (u ^ (-1 / α - 1) * (u ^ (-1 / α)) ^ (-θ)) := by rw [hpow]
    _ = _ := by ring

theorem integrableOn_genPollardDensity {α θ : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (hθ : -α < θ) :
    IntegrableOn (genPollardDensity α θ) (Ioi 0) volume := by
  have hp : (-1 / α : ℝ) ≠ 0 := div_ne_zero (by norm_num) hα0.ne'
  have himg : (fun u : ℝ ↦ u ^ (-1 / α)) '' Ioi (0 : ℝ) = Ioi (0 : ℝ) := by
    ext y
    refine ⟨?_, fun hy ↦ ⟨y ^ (-α), Real.rpow_pos_of_pos hy _, ?_⟩⟩
    · rintro ⟨u, hu, rfl⟩
      exact Real.rpow_pos_of_pos hu _
    · dsimp only
      rw [← Real.rpow_mul hy.le, show (-α) * (-1 / α) = 1 by field_simp [hα0.ne'], Real.rpow_one]
  have hbase : IntegrableOn (fun y : ℝ ↦ y ^ (-θ) * stableSubDensity (2 * α) 1 y)
      ((fun u : ℝ ↦ u ^ (-1 / α)) '' Ioi 0) volume := by
    rw [himg]
    exact integrableOn_rpow_neg_mul_stableSubDensity_of_gt hα0 hα1 hθ one_pos
  have hsub := (integrableOn_image_iff_integrableOn_abs_deriv_smul measurableSet_Ioi
    (fun u hu ↦ (Real.hasDerivAt_rpow_const (Or.inl (mem_Ioi.mp hu).ne')).hasDerivWithinAt)
    ((Real.rpow_left_injOn hp).mono Ioi_subset_Ici_self)
    (fun y : ℝ ↦ y ^ (-θ) * stableSubDensity (2 * α) 1 y)).mp hbase
  refine IntegrableOn.congr_fun
    (hsub.const_mul (Real.Gamma (θ + 1) / Real.Gamma (θ / α + 1)))
    (fun u hu ↦ ?_) measurableSet_Ioi
  rw [genPollardDensity_eq_subst hα0 (mem_Ioi.mp hu), smul_eq_mul, abs_mul,
    abs_of_nonneg (Real.rpow_nonneg (mem_Ioi.mp hu).le _)]
  ring

/-- Unit-mass normalization of the generalized Mittag-Leffler density (`eq:P_at1`): for
$0 < \alpha < 1$ and $\theta > -\alpha$, $\int_0^\infty p_{\alpha,\theta}(u)\,du = 1$. -/
theorem integral_genPollardDensity_Ioi {α θ : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (hθ : -α < θ) :
    ∫ u in Ioi 0, genPollardDensity α θ u = 1 := by
  have hp : (-1 / α : ℝ) ≠ 0 := div_ne_zero (by norm_num) hα0.ne'
  have hsub := integral_comp_rpow_Ioi
    (fun y : ℝ ↦ y ^ (-θ) * stableSubDensity (2 * α) 1 y) hp
  simp only [smul_eq_mul] at hsub
  have heq : ∫ u in Ioi 0, genPollardDensity α θ u =
      (Real.Gamma (θ + 1) / Real.Gamma (θ / α + 1)) *
        ∫ u in Ioi 0, (|-1 / α| * u ^ (-1 / α - 1)) *
          ((u ^ (-1 / α)) ^ (-θ) * stableSubDensity (2 * α) 1 (u ^ (-1 / α))) := by
    rw [← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioi fun u hu ↦ ?_
    rw [genPollardDensity_eq_subst hα0 hu]
    ring
  rw [heq, hsub, integral_rpow_neg_mul_stableSubDensity hα0 hα1 hθ one_pos, Real.one_rpow, mul_one]
  have h1 : 0 < θ + 1 := by linarith
  have h2 : 0 < θ / α + 1 := by
    rw [div_add_one hα0.ne']
    exact div_pos (by linarith) hα0
  have hG1 : Real.Gamma (θ + 1) ≠ 0 := (Real.Gamma_pos_of_pos h1).ne'
  have hG2 : Real.Gamma (θ / α + 1) ≠ 0 := (Real.Gamma_pos_of_pos h2).ne'
  rw [div_mul_div_comm, mul_comm (Real.Gamma (θ + 1)), div_self (mul_ne_zero hG2 hG1)]

/-- The generalized Mittag-Leffler measure $P_{\alpha,\theta}$ is a probability measure on
$\mathbb{R}$ for $0 < \alpha < 1$ and $\theta > -\alpha$. -/
theorem isProbabilityMeasure_genPollardMeasure {α θ : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    (hθ : -α < θ) :
    IsProbabilityMeasure (genPollardMeasure α θ) := by
  rw [isProbabilityMeasure_iff, genPollardMeasure, withDensity_apply _ MeasurableSet.univ,
    Measure.restrict_univ]
  have hsupp : ∫⁻ u, ENNReal.ofReal (genPollardDensity α θ u) =
      ∫⁻ u in Ioi (0 : ℝ), ENNReal.ofReal (genPollardDensity α θ u) := by
    rw [← lintegral_indicator measurableSet_Ioi]
    refine lintegral_congr fun u ↦ ?_
    by_cases hu : 0 < u
    · simp [hu]
    · simp [hu, genPollardDensity_of_nonpos α θ (not_lt.mp hu)]
  rw [hsupp, ← ofReal_integral_eq_lintegral_ofReal (integrableOn_genPollardDensity hα0 hα1 hθ)
      (ae_restrict_of_forall_mem measurableSet_Ioi fun u _ ↦ genPollardDensity_nonneg hα0 hα1 hθ),
    integral_genPollardDensity_Ioi hα0 hα1 hθ, ENNReal.ofReal_one]

/-! ### The Tilted Laplace Function $h_{\alpha, \theta}$ and Complete Monotonicity -/

/-- The tilted Laplace function (`eq:h_at`):
$$h_{\alpha,\theta}(y) = \int_0^\infty e^{-y u} p_{\alpha,\theta}(u)\,du.$$ -/
noncomputable def tiltedLaplaceFun (α θ y : ℝ) : ℝ :=
  ∫ u in Ioi 0, Real.exp (-(y * u)) * genPollardDensity α θ u

lemma tiltedLaplaceFun_def (α θ y : ℝ) :
    tiltedLaplaceFun α θ y = ∫ u in Ioi 0, Real.exp (-(y * u)) * genPollardDensity α θ u := rfl

/-- Value at the origin: $h_{\alpha,\theta}(0) = 1$ for $0 < \alpha < 1$ and $\theta > -\alpha$. -/
@[simp]
theorem tiltedLaplaceFun_zero {α θ : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (hθ : -α < θ) :
    tiltedLaplaceFun α θ 0 = 1 := by
  simp [tiltedLaplaceFun, integral_genPollardDensity_Ioi hα0 hα1 hθ]

/-- Pushforward of `genPollardMeasure α θ` to `ℝ≥0` via `Real.toNNReal`, used to connect
`tiltedLaplaceFun` with `TauCeti.RepresentsLaplace`. -/
noncomputable def genPollardNNMeasure (α θ : ℝ) : Measure ℝ≥0 :=
  (genPollardMeasure α θ).map Real.toNNReal

lemma genPollardNNMeasure_def (α θ : ℝ) :
    genPollardNNMeasure α θ = (genPollardMeasure α θ).map Real.toNNReal := rfl

theorem isProbabilityMeasure_genPollardNNMeasure {α θ : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    (hθ : -α < θ) :
    IsProbabilityMeasure (genPollardNNMeasure α θ) := by
  have := isProbabilityMeasure_genPollardMeasure hα0 hα1 hθ
  exact (Measure.isProbabilityMeasure_map_iff measurable_real_toNNReal.aemeasurable).mpr this

/-- `genPollardNNMeasure α θ` represents `tiltedLaplaceFun α θ` as a Laplace transform on
$[0, \infty)$ (`eq:h_at`). -/
theorem representsLaplace_genPollardNNMeasure {α θ : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    (hθ : -α < θ) :
    TauCeti.RepresentsLaplace (genPollardNNMeasure α θ) (tiltedLaplaceFun α θ) := by
  have : IsProbabilityMeasure (genPollardNNMeasure α θ) :=
    isProbabilityMeasure_genPollardNNMeasure hα0 hα1 hθ
  refine TauCeti.representsLaplace_iff.mpr ⟨inferInstance, fun y _ ↦ ?_⟩
  rw [TauCeti.laplaceTransform_apply, genPollardNNMeasure,
    integral_map_of_stronglyMeasurable measurable_real_toNNReal (by fun_prop),
    genPollardMeasure, integral_withDensity_eq_integral_toReal_smul
      (measurable_genPollardDensity α θ).ennreal_ofReal (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top),
    tiltedLaplaceFun, ← integral_indicator measurableSet_Ioi]
  congr 1
  ext u
  rw [ENNReal.toReal_ofReal (genPollardDensity_nonneg hα0 hα1 hθ), smul_eq_mul]
  by_cases hu : 0 < u
  · simp [hu, Real.coe_toNNReal u hu.le, mul_comm]
  · simp [hu, genPollardDensity_of_nonpos α θ (not_lt.mp hu)]

/-- Scale-mixture representation (`eq:ah_at`) in terms of the polynomially tilted stable density:
for $0 < \alpha < 1$, $\theta \in \mathbb{R}$, $\lambda \in \mathbb{R}$, and $x > 0$,
$$\alpha\, h_{\alpha,\theta}(\lambda x^\alpha) =
x \int_0^\infty f_{\alpha,\theta}(x \mid t) t^{-1} e^{-\lambda t}\,dt.$$ -/
theorem mul_tiltedLaplaceFun_eq_integral_tiltedStableDensity {α θ lam x : ℝ} (hα0 : 0 < α)
    (hα1 : α < 1) (hx : 0 < x) :
    α * tiltedLaplaceFun α θ (lam * x ^ α) =
      x * ∫ t in Ioi 0, tiltedStableDensity α θ t x * t⁻¹ * Real.exp (-(lam * t)) := by
  have hxα : 0 < x ^ α := Real.rpow_pos_of_pos hx α
  have hsub := integral_comp_mul_left_Ioi
    (fun u : ℝ ↦ Real.exp (-(lam * x ^ α * u)) * genPollardDensity α θ u) 0 (inv_pos.mpr hxα)
  rw [mul_zero, inv_inv, smul_eq_mul] at hsub
  have hleft : α * tiltedLaplaceFun α θ (lam * x ^ α) =
      α * ((x ^ α)⁻¹ * ∫ t in Ioi (0 : ℝ),
        Real.exp (-(lam * x ^ α * ((x ^ α)⁻¹ * t))) * genPollardDensity α θ ((x ^ α)⁻¹ * t)) := by
    rw [tiltedLaplaceFun, hsub, inv_mul_cancel_left₀ hxα.ne']
  rw [hleft, ← mul_assoc, ← integral_const_mul, ← integral_const_mul]
  refine setIntegral_congr_fun measurableSet_Ioi fun t ht ↦ ?_
  have ht_pos : 0 < t := mem_Ioi.mp ht
  have hu_pos : 0 < (x ^ α)⁻¹ * t := mul_pos (inv_pos.mpr hxα) ht_pos
  have hexp_arg : lam * x ^ α * ((x ^ α)⁻¹ * t) = lam * t := by
    rw [mul_assoc, ← mul_assoc (x ^ α), mul_inv_cancel₀ hxα.ne', one_mul]
  have hscale_arg : ((x ^ α)⁻¹ * t) ^ (-1 / α) = x * t ^ (-1 / α) := by
    rw [Real.mul_rpow (inv_pos.mpr hxα).le ht_pos.le, Real.inv_rpow hxα.le,
      ← Real.rpow_mul hx.le, show α * (-1 / α) = -1 by field_simp [hα0.ne'],
      Real.rpow_neg_one, inv_inv]
  have hscale_dens : stableSubDensity (2 * α) 1 (((x ^ α)⁻¹ * t) ^ (-1 / α)) =
      t ^ (1 / α) * stableSubDensity (2 * α) t x := by
    rw [hscale_arg, stableSubDensity_scale hα0 hα1 ht_pos x, ← mul_assoc,
      ← Real.rpow_add ht_pos, show 1 / α + -1 / α = 0 by ring, Real.rpow_zero, one_mul]
  have hpow_u : ((x ^ α)⁻¹ * t) ^ ((θ - 1) / α - 1) =
      x ^ (1 - θ + α) * t ^ ((θ - 1) / α - 1) := by
    rw [Real.mul_rpow (inv_pos.mpr hxα).le ht_pos.le, Real.inv_rpow hxα.le,
      ← Real.rpow_neg hxα.le, ← Real.rpow_mul hx.le]
    congr 2
    field_simp [hα0.ne']
    ring
  have hx_pow : (x ^ α)⁻¹ * x ^ (1 - θ + α) = x * x ^ (-θ) := by
    rw [← Real.rpow_neg hx.le, ← Real.rpow_add hx,
      show -α + (1 - θ + α) = 1 + -θ by ring, Real.rpow_add hx, Real.rpow_one]
  have ht_pow : t ^ (1 / α) * t ^ ((θ - 1) / α - 1) = t ^ (θ / α) * t⁻¹ := by
    rw [← Real.rpow_add ht_pos, ← Real.rpow_neg_one, ← Real.rpow_add ht_pos]
    congr 1
    field_simp [hα0.ne']
    ring
  rw [genPollardDensity_of_pos hu_pos, tiltedStableDensity_of_pos ht_pos hx,
    hexp_arg, hscale_dens, hpow_u]
  have hcancel_α : α * α⁻¹ = 1 := mul_inv_cancel₀ hα0.ne'
  calc α * (x ^ α)⁻¹ *
        (Real.exp (-(lam * t)) *
          (Real.Gamma (θ + 1) / Real.Gamma (θ / α + 1) * α⁻¹ *
            (t ^ (1 / α) * stableSubDensity (2 * α) t x) *
            (x ^ (1 - θ + α) * t ^ ((θ - 1) / α - 1))))
    _ = (α * α⁻¹) * (Real.Gamma (θ + 1) / Real.Gamma (θ / α + 1)) *
          ((x ^ α)⁻¹ * x ^ (1 - θ + α)) * (t ^ (1 / α) * t ^ ((θ - 1) / α - 1)) *
          stableSubDensity (2 * α) t x * Real.exp (-(lam * t)) := by ring
    _ = 1 * (Real.Gamma (θ + 1) / Real.Gamma (θ / α + 1)) *
          (x * x ^ (-θ)) * (t ^ (θ / α) * t⁻¹) *
          stableSubDensity (2 * α) t x * Real.exp (-(lam * t)) := by
        rw [hcancel_α, hx_pow, ht_pow]
    _ = x * (Real.Gamma (θ + 1) / Real.Gamma (θ / α + 1) * t ^ (θ / α) * x ^ (-θ) *
          stableSubDensity (2 * α) t x * t⁻¹ * Real.exp (-(lam * t))) := by ring

/-- Scale-mixture representation (`eq:ah_at`, second line) in terms of the untilted stable density:
for $0 < \alpha < 1$, $\theta \in \mathbb{R}$, $\lambda \in \mathbb{R}$, and $x > 0$,
$$\alpha\, h_{\alpha,\theta}(\lambda x^\alpha) =
\frac{\Gamma(\theta + 1)}{\Gamma(\theta / \alpha + 1)} x^{1 - \theta}
\int_0^\infty f_\alpha(x \mid t) t^{\theta/\alpha - 1} e^{-\lambda t}\,dt.$$ -/
theorem mul_tiltedLaplaceFun_eq_integral_stableSubDensity {α θ lam x : ℝ} (hα0 : 0 < α)
    (hα1 : α < 1) (hx : 0 < x) :
    α * tiltedLaplaceFun α θ (lam * x ^ α) =
      (Real.Gamma (θ + 1) / Real.Gamma (θ / α + 1)) * x ^ (1 - θ) *
        ∫ t in Ioi 0, stableSubDensity (2 * α) t x * t ^ (θ / α - 1) * Real.exp (-(lam * t)) := by
  rw [mul_tiltedLaplaceFun_eq_integral_tiltedStableDensity hα0 hα1 hx,
    ← integral_const_mul, ← integral_const_mul]
  refine setIntegral_congr_fun measurableSet_Ioi fun t ht ↦ ?_
  have ht_pos : 0 < t := mem_Ioi.mp ht
  rw [tiltedStableDensity_of_pos ht_pos hx]
  have hx_pow : x * x ^ (-θ) = x ^ (1 - θ) := by
    rw [show (1 - θ : ℝ) = 1 + -θ by ring, Real.rpow_add hx, Real.rpow_one]
  have ht_pow : t ^ (θ / α) * t⁻¹ = t ^ (θ / α - 1) := by
    rw [sub_eq_add_neg, Real.rpow_add ht_pos, Real.rpow_neg_one]
  calc x * (Real.Gamma (θ + 1) / Real.Gamma (θ / α + 1) * t ^ (θ / α) * x ^ (-θ) *
          stableSubDensity (2 * α) t x * t⁻¹ * Real.exp (-(lam * t)))
    _ = Real.Gamma (θ + 1) / Real.Gamma (θ / α + 1) * (x * x ^ (-θ)) *
          (stableSubDensity (2 * α) t x * (t ^ (θ / α) * t⁻¹) * Real.exp (-(lam * t))) := by
        ring
    _ = Real.Gamma (θ + 1) / Real.Gamma (θ / α + 1) * x ^ (1 - θ) *
          (stableSubDensity (2 * α) t x * t ^ (θ / α - 1) * Real.exp (-(lam * t))) := by
        rw [hx_pow, ht_pow]

/-- Section 8, item 1: $h_{\alpha,\theta}$ is continuous on $[0, \infty)$ and completely monotone
on $(0, \infty)$ for $0 < \alpha < 1$ and $\theta > -\alpha$. -/
theorem isContinuousCompletelyMonotoneOnIoi_tiltedLaplaceFun {α θ : ℝ} (hα0 : 0 < α)
    (hα1 : α < 1) (hθ : -α < θ) :
    TauCeti.IsContinuousCompletelyMonotoneOnIoi (tiltedLaplaceFun α θ) :=
  (representsLaplace_genPollardNNMeasure hα0 hα1 hθ).isContinuousCompletelyMonotoneOnIoi

/-- Section 8, item 3 (general Bernstein composition): for $0 < \alpha < 1$, $\theta > -\alpha$,
and any Bernstein function $\eta$, $x \mapsto h_{\alpha,\theta}(\eta(x))$ is continuous on
$[0, \infty)$ and completely monotone on $(0, \infty)$. -/
theorem isContinuousCompletelyMonotoneOnIoi_tiltedLaplaceFun_comp_bernstein {α θ : ℝ}
    (hα0 : 0 < α) (hα1 : α < 1) (hθ : -α < θ) {η : ℝ → ℝ} (hη : TauCeti.IsBernsteinFunction η) :
    TauCeti.IsContinuousCompletelyMonotoneOnIoi (fun x ↦ tiltedLaplaceFun α θ (η x)) :=
  (isContinuousCompletelyMonotoneOnIoi_tiltedLaplaceFun hα0 hα1 hθ).comp_isBernsteinFunction hη

/-- Section 8, item 3 (power specialization): for $0 < \alpha < 1$, $\theta > -\alpha$, and
$\lambda > 0$, $x \mapsto h_{\alpha,\theta}(\lambda x^\alpha)$ is continuous on $[0, \infty)$ and
completely monotone on $(0, \infty)$. -/
theorem isContinuousCompletelyMonotoneOnIoi_tiltedLaplaceFun_mul_rpow {α θ lam : ℝ} (hα0 : 0 < α)
    (hα1 : α < 1) (hθ : -α < θ) (hlam : 0 < lam) :
    TauCeti.IsContinuousCompletelyMonotoneOnIoi (fun x ↦ tiltedLaplaceFun α θ (lam * x ^ α)) := by
  have hη : TauCeti.IsBernsteinFunction (fun x : ℝ ↦ lam * x ^ α) := by
    have hsmul := (TauCeti.isBernsteinFunction_rpow hα0.le hα1.le).smul hlam.le
    exact hsmul.congr fun x _ ↦ rfl
  exact isContinuousCompletelyMonotoneOnIoi_tiltedLaplaceFun_comp_bernstein hα0 hα1 hθ hη

/-- Section 8, item 3 (representing distribution $Q_{\alpha,\theta}(\cdot \mid \lambda)$): for
$0 < \alpha < 1$, $\theta > -\alpha$, and $\lambda > 0$, there exists a unique finite (in fact,
probability) measure $Q$ on $\mathbb{R}_{\ge 0}$ whose Laplace transform is
$x \mapsto h_{\alpha,\theta}(\lambda x^\alpha)$. -/
theorem existsUnique_representsLaplace_tiltedLaplaceFun_mul_rpow {α θ lam : ℝ} (hα0 : 0 < α)
    (hα1 : α < 1) (hθ : -α < θ) (hlam : 0 < lam) :
    ∃! Q : Measure ℝ≥0, IsProbabilityMeasure Q ∧
      TauCeti.RepresentsLaplace Q (fun x ↦ tiltedLaplaceFun α θ (lam * x ^ α)) := by
  have hcm := isContinuousCompletelyMonotoneOnIoi_tiltedLaplaceFun_mul_rpow hα0 hα1 hθ hlam
  obtain ⟨Q, hQ, huniq⟩ := (TauCeti.hausdorff_bernstein_widder_existsUnique _).mp hcm
  have hQ0 : Q.real univ = 1 := by
    have h0 := hQ.apply_zero
    rw [Real.zero_rpow hα0.ne', mul_zero, tiltedLaplaceFun_zero hα0 hα1 hθ] at h0
    exact h0.symm
  have : IsFiniteMeasure Q := hQ.isFiniteMeasure
  have hprob : IsProbabilityMeasure Q := isProbabilityMeasure_iff_real.mpr hQ0
  exact ⟨Q, ⟨hprob, hQ⟩, fun R hR ↦ huniq R hR.2⟩

/-! ### Reduction at $\theta = 0$: $h_{\alpha, 0}(x) = E_\alpha(-x)$ -/

private lemma integrableOn_exp_neg_mul_genPollardDensity {α θ y : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    (hθ : -α < θ) (hy : 0 ≤ y) :
    IntegrableOn (fun u : ℝ ↦ Real.exp (-(y * u)) * genPollardDensity α θ u) (Ioi 0) volume := by
  refine (integrableOn_genPollardDensity hα0 hα1 hθ).mono' ?_ ?_
  · exact ((Real.continuous_exp.comp (continuous_const.mul continuous_id).neg).measurable.mul
      (measurable_genPollardDensity α θ)).aestronglyMeasurable
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
    have hnn : 0 ≤ genPollardDensity α θ u := genPollardDensity_nonneg hα0 hα1 hθ
    rw [Real.norm_of_nonneg (mul_nonneg (Real.exp_pos _).le hnn)]
    exact mul_le_of_le_one_left hnn
      (Real.exp_le_one_iff.mpr (neg_nonpos.mpr (mul_nonneg hy hu.le)))

private lemma tiltedLaplaceFun_mem_Icc {α θ y : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (hθ : -α < θ)
    (hy : 0 ≤ y) :
    0 ≤ tiltedLaplaceFun α θ y ∧ tiltedLaplaceFun α θ y ≤ 1 := by
  have hge : 0 ≤ tiltedLaplaceFun α θ y :=
    setIntegral_nonneg measurableSet_Ioi fun u _ ↦
      mul_nonneg (Real.exp_pos _).le (genPollardDensity_nonneg hα0 hα1 hθ)
  have hle : tiltedLaplaceFun α θ y ≤ 1 := by
    rw [tiltedLaplaceFun, ← integral_genPollardDensity_Ioi hα0 hα1 hθ]
    refine setIntegral_mono_on (integrableOn_exp_neg_mul_genPollardDensity hα0 hα1 hθ hy)
      (integrableOn_genPollardDensity hα0 hα1 hθ) measurableSet_Ioi fun u hu ↦ ?_
    have hnn : 0 ≤ genPollardDensity α θ u := genPollardDensity_nonneg hα0 hα1 hθ
    exact mul_le_of_le_one_left hnn
      (Real.exp_le_one_iff.mpr (neg_nonpos.mpr (mul_nonneg hy hu.le)))
  exact ⟨hge, hle⟩

private lemma integral_exp_neg_mul_x_mul_stableSubDensity {α s t : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    (hs : 0 < s) (ht : 0 < t) :
    ∫ x in Ioi (0 : ℝ), Real.exp (-(s * x)) * x * stableSubDensity (2 * α) t x =
      α * t * s ^ (α - 1) * Real.exp (-(t * s ^ α)) := by
  have h2α0 : 0 < 2 * α := two_mul_pos hα0
  have h2α2 : 2 * α < 2 := two_mul_lt_two hα1
  let F : ℝ → ℝ → ℝ := fun r x ↦ Real.exp (-(r * x)) * stableSubDensity (2 * α) t x
  let F' : ℝ → ℝ → ℝ := fun r x ↦ -(Real.exp (-(r * x)) * x * stableSubDensity (2 * α) t x)
  have hF_deriv : ∀ x ∈ Ioi (0 : ℝ), ∀ u ∈ Ioi (s / 2), HasDerivAt (F · x) (F' u x) u := by
    intro x _ u _
    have h1 : HasDerivAt (fun r : ℝ ↦ -(r * x)) (-x) u := by
      have hmul : HasDerivAt (fun r : ℝ ↦ r * x) x u := by
        simpa using (hasDerivAt_id u).mul_const x
      exact hmul.neg
    have h2 := (h1.exp).mul_const (stableSubDensity (2 * α) t x)
    refine h2.congr_deriv ?_
    dsimp only [F']
    ring
  have hbound_le : ∀ x ∈ Ioi (0 : ℝ), ∀ u ∈ Ioi (s / 2),
      ‖F' u x‖ ≤ (2 / s) * stableSubDensity (2 * α) t x := by
    intro x hx u hu
    have hux : 0 ≤ (s / 2) * x := by nlinarith [hs.le, hx.le]
    have hle_exp : Real.exp (-(u * x)) * x ≤ 2 / s := by
      have h1 : Real.exp (-(u * x)) ≤ Real.exp (-((s / 2) * x)) :=
        Real.exp_le_exp.mpr (by nlinarith [mem_Ioi.mp hu, hx.le])
      have h2 : (s / 2) * x + 1 ≤ Real.exp ((s / 2) * x) := by
        linarith [Real.add_one_le_exp ((s / 2) * x)]
      have h3 : Real.exp (-((s / 2) * x)) * ((s / 2) * x) ≤ 1 := by
        rw [Real.exp_neg, inv_mul_le_iff₀ (Real.exp_pos _), mul_one]
        linarith
      have h4 : Real.exp (-(u * x)) * ((s / 2) * x) ≤ 1 :=
        (mul_le_mul_of_nonneg_right h1 hux).trans h3
      rw [le_div_iff₀ hs]
      linarith
    dsimp only [F']
    rw [norm_neg, Real.norm_of_nonneg (mul_nonneg (mul_nonneg (Real.exp_pos _).le hx.le)
      (stableSubDensity_nonneg _ _ _))]
    exact mul_le_mul_of_nonneg_right hle_exp (stableSubDensity_nonneg _ _ _)
  have hF_meas : ∀ u : ℝ, AEStronglyMeasurable (F u) (volume.restrict (Ioi (0 : ℝ))) := fun u ↦
    ((Real.continuous_exp.comp (continuous_const.mul continuous_id).neg).measurable.mul
      (measurable_stableSubDensity (2 * α) t)).aestronglyMeasurable
  have hF_int : Integrable (F s) (volume.restrict (Ioi (0 : ℝ))) := by
    refine (integrableOn_stableSubDensity (2 * α) t).mono' (hF_meas s) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
    dsimp only [F]
    rw [Real.norm_of_nonneg (mul_nonneg (Real.exp_pos _).le (stableSubDensity_nonneg _ _ _))]
    exact mul_le_of_le_one_left (stableSubDensity_nonneg _ _ _)
      (Real.exp_le_one_iff.mpr (by nlinarith [hs.le, hx.le]))
  have hF'_meas : AEStronglyMeasurable (F' s) (volume.restrict (Ioi (0 : ℝ))) :=
    ((((Real.continuous_exp.comp (continuous_const.mul continuous_id).neg).measurable.mul
      measurable_id).mul (measurable_stableSubDensity (2 * α) t)).neg).aestronglyMeasurable
  have hdiff := hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (μ := volume.restrict (Ioi (0 : ℝ))) (F := F) (F' := F')
    (s := Ioi (s / 2)) (x₀ := s) (isOpen_Ioi.mem_nhds (half_lt_self hs))
    (Eventually.of_forall hF_meas) hF_int hF'_meas
    (ae_restrict_of_forall_mem measurableSet_Ioi hbound_le)
    ((integrableOn_stableSubDensity (2 * α) t).const_mul (2 / s))
    (ae_restrict_of_forall_mem measurableSet_Ioi hF_deriv)
  have hfun_eq : (fun r : ℝ ↦ Real.exp (-(t * r ^ α))) =ᶠ[𝓝 s]
      fun r : ℝ ↦ ∫ x in Ioi (0 : ℝ), F r x := by
    filter_upwards [isOpen_Ioi.mem_nhds hs] with r hr
    simpa only [F, show 2 * α / 2 = α by ring] using
      (laplace_stableSubDensity h2α0 h2α2 ht (mem_Ioi.mp hr).le).symm
  have hd_rhs : HasDerivAt (fun r : ℝ ↦ Real.exp (-(t * r ^ α)))
      (-(α * t * s ^ (α - 1) * Real.exp (-(t * s ^ α)))) s := by
    have h1 : HasDerivAt (fun r : ℝ ↦ -(t * r ^ α)) (-(t * (α * s ^ (α - 1)))) s :=
      ((Real.hasDerivAt_rpow_const (Or.inl hs.ne')).const_mul t).neg
    refine h1.exp.congr_deriv ?_
    ring
  have heq_deriv := (hdiff.2.congr_of_eventuallyEq hfun_eq).unique hd_rhs
  dsimp only [F'] at heq_deriv
  rw [integral_neg] at heq_deriv
  linarith

private lemma integral_exp_neg_mul_tiltedLaplaceFun_zero_rpow {α s : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    (hs : 0 < s) :
    ∫ x in Ioi (0 : ℝ), Real.exp (-(s * x)) * tiltedLaplaceFun α 0 (x ^ α) =
      s ^ (α - 1) / (s ^ α + 1) := by
  have h2α0 : 0 < 2 * α := two_mul_pos hα0
  have h2α2 : 2 * α < 2 := two_mul_lt_two hα1
  have h0gt : -α < (0 : ℝ) := by linarith
  have hcm0 : TauCeti.IsContinuousCompletelyMonotoneOnIoi
      (fun x : ℝ ↦ tiltedLaplaceFun α 0 (1 * x ^ α)) :=
    isContinuousCompletelyMonotoneOnIoi_tiltedLaplaceFun_mul_rpow hα0 hα1 h0gt one_pos
  have hcont_h : ContinuousOn (fun x : ℝ ↦ tiltedLaplaceFun α 0 (x ^ α)) (Ioi 0) := by
    simpa only [one_mul] using hcm0.continuousOn.mono Ioi_subset_Ici_self
  have hint_lhs : IntegrableOn
      (fun x : ℝ ↦ Real.exp (-(s * x)) * tiltedLaplaceFun α 0 (x ^ α)) (Ioi 0) volume := by
    have hexp_int : IntegrableOn (fun x : ℝ ↦ Real.exp (-(s * x))) (Ioi 0) volume := by
      simpa only [neg_mul] using integrableOn_exp_mul_Ioi (neg_lt_zero.mpr hs) 0
    refine hexp_int.mono'
      ((Real.continuous_exp.comp (continuous_const.mul continuous_id).neg).continuousOn.mul
        hcont_h |>.aestronglyMeasurable measurableSet_Ioi) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
    have hbx := tiltedLaplaceFun_mem_Icc hα0 hα1 h0gt (Real.rpow_nonneg hx.le α)
    rw [Real.norm_of_nonneg (mul_nonneg (Real.exp_pos _).le hbx.1)]
    exact mul_le_of_le_one_right (Real.exp_pos _).le hbx.2
  have hmeas2 : Measurable (fun p : ℝ × ℝ ↦
      ENNReal.ofReal (Real.exp (-(s * p.1)) * p.1 * stableSubDensity (2 * α) p.2 p.1 *
        p.2⁻¹ * Real.exp (-p.2))) := by
    refine Measurable.ennreal_ofReal ?_
    have hdens : Measurable (fun p : ℝ × ℝ ↦ stableSubDensity (2 * α) p.2 p.1) :=
      (measurable_uncurry_stableSubDensity h2α0 h2α2).comp measurable_swap
    exact ((((Real.measurable_exp.comp (measurable_const.mul measurable_fst).neg).mul
      measurable_fst).mul hdens).mul measurable_snd.inv).mul
      (Real.measurable_exp.comp measurable_snd.neg)
  have hstep_x : ∀ x ∈ Ioi (0 : ℝ),
      ENNReal.ofReal (α * (Real.exp (-(s * x)) * tiltedLaplaceFun α 0 (x ^ α))) =
      ∫⁻ t in Ioi (0 : ℝ), ENNReal.ofReal (Real.exp (-(s * x)) * x *
        stableSubDensity (2 * α) t x * t⁻¹ * Real.exp (-t)) := by
    intro x hx
    have hrep_x := mul_tiltedLaplaceFun_eq_integral_stableSubDensity (θ := 0) (lam := 1) hα0 hα1 hx
    simp only [one_mul, zero_add, zero_div, Real.Gamma_one, div_one, sub_zero, Real.rpow_one,
      zero_sub, Real.rpow_neg_one] at hrep_x
    have hhint : IntegrableOn
        (fun t : ℝ ↦ stableSubDensity (2 * α) t x * t⁻¹ * Real.exp (-t)) (Ioi 0) volume := by
      have hxα : 0 < x ^ α := Real.rpow_pos_of_pos hx α
      have hgen_int := integrableOn_exp_neg_mul_genPollardDensity hα0 hα1 h0gt hxα.le
      have hcomp := (integrableOn_Ioi_comp_mul_left_iff
        (fun u : ℝ ↦ Real.exp (-(x ^ α * u)) * genPollardDensity α 0 u) 0
        (inv_pos.mpr hxα)).mpr (by simpa [mul_zero] using hgen_int)
      refine IntegrableOn.congr_fun (hcomp.const_mul (α * (x ^ α)⁻¹ * x⁻¹))
        (fun t ht ↦ ?_) measurableSet_Ioi
      have ht_pos : 0 < t := mem_Ioi.mp ht
      have hu_pos : 0 < (x ^ α)⁻¹ * t := mul_pos (inv_pos.mpr hxα) ht_pos
      have hexp_arg : x ^ α * ((x ^ α)⁻¹ * t) = t := by
        rw [← mul_assoc, mul_inv_cancel₀ hxα.ne', one_mul]
      have hscale_arg : ((x ^ α)⁻¹ * t) ^ (-1 / α) = x * t ^ (-1 / α) := by
        rw [Real.mul_rpow (inv_pos.mpr hxα).le ht_pos.le, Real.inv_rpow hxα.le,
          ← Real.rpow_mul hx.le, show α * (-1 / α) = -1 by field_simp [hα0.ne'],
          Real.rpow_neg_one, inv_inv]
      have hscale_dens : stableSubDensity (2 * α) 1 (((x ^ α)⁻¹ * t) ^ (-1 / α)) =
          t ^ (1 / α) * stableSubDensity (2 * α) t x := by
        rw [hscale_arg, stableSubDensity_scale hα0 hα1 ht_pos x, ← mul_assoc,
          ← Real.rpow_add ht_pos, show 1 / α + -1 / α = 0 by ring, Real.rpow_zero, one_mul]
      have hpow_u : ((x ^ α)⁻¹ * t) ^ (-1 / α - 1) = x ^ (1 + α) * t ^ (-1 / α - 1) := by
        rw [Real.mul_rpow (inv_pos.mpr hxα).le ht_pos.le, Real.inv_rpow hxα.le,
          ← Real.rpow_neg hxα.le, ← Real.rpow_mul hx.le]
        congr 2; field_simp [hα0.ne']; ring
      have hx_pow : (x ^ α)⁻¹ * x⁻¹ * x ^ (1 + α) = 1 := by
        rw [← Real.rpow_neg hx.le, ← Real.rpow_neg_one, ← Real.rpow_add hx, ← Real.rpow_add hx,
          show -α + -1 + (1 + α) = 0 by ring, Real.rpow_zero]
      have ht_pow : t ^ (1 / α) * t ^ (-1 / α - 1) = t⁻¹ := by
        rw [← Real.rpow_add ht_pos, show 1 / α + (-1 / α - 1) = -1 by ring, Real.rpow_neg_one]
      rw [genPollardDensity_of_pos hu_pos]
      simp only [zero_add, zero_div, Real.Gamma_one, div_one, one_mul, zero_sub]
      rw [hexp_arg, hscale_dens, hpow_u]
      have hcancel_α : α * α⁻¹ = 1 := mul_inv_cancel₀ hα0.ne'
      calc α * (x ^ α)⁻¹ * x⁻¹ *
            (Real.exp (-t) *
              (α⁻¹ * (t ^ (1 / α) * stableSubDensity (2 * α) t x) *
                (x ^ (1 + α) * t ^ (-1 / α - 1))))
        _ = (α * α⁻¹) * ((x ^ α)⁻¹ * x⁻¹ * x ^ (1 + α)) *
              (t ^ (1 / α) * t ^ (-1 / α - 1)) * stableSubDensity (2 * α) t x *
              Real.exp (-t) := by ring
        _ = stableSubDensity (2 * α) t x * t⁻¹ * Real.exp (-t) := by
            rw [hcancel_α, hx_pow, ht_pow]; ring
    have hmul_eq : α * (Real.exp (-(s * x)) * tiltedLaplaceFun α 0 (x ^ α)) =
        ∫ t in Ioi (0 : ℝ), Real.exp (-(s * x)) * x *
          stableSubDensity (2 * α) t x * t⁻¹ * Real.exp (-t) := by
      calc α * (Real.exp (-(s * x)) * tiltedLaplaceFun α 0 (x ^ α))
        _ = Real.exp (-(s * x)) * (α * tiltedLaplaceFun α 0 (x ^ α)) := by ring
        _ = Real.exp (-(s * x)) * (x * ∫ t in Ioi (0 : ℝ),
              stableSubDensity (2 * α) t x * t⁻¹ * Real.exp (-t)) := by rw [hrep_x]
        _ = (Real.exp (-(s * x)) * x) * ∫ t in Ioi (0 : ℝ),
              stableSubDensity (2 * α) t x * t⁻¹ * Real.exp (-t) := by ring
        _ = ∫ t in Ioi (0 : ℝ), Real.exp (-(s * x)) * x *
              stableSubDensity (2 * α) t x * t⁻¹ * Real.exp (-t) := by
            rw [← integral_const_mul]
            refine setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ by ring
    have hmul_int : IntegrableOn (fun t : ℝ ↦ Real.exp (-(s * x)) * x *
        stableSubDensity (2 * α) t x * t⁻¹ * Real.exp (-t)) (Ioi 0) volume :=
      IntegrableOn.congr_fun (hhint.const_mul (Real.exp (-(s * x)) * x))
        (fun t _ ↦ by ring) measurableSet_Ioi
    rw [hmul_eq, ofReal_integral_eq_lintegral_ofReal hmul_int
      (ae_restrict_of_forall_mem measurableSet_Ioi fun t ht ↦
        mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (Real.exp_pos _).le hx.le)
          (stableSubDensity_nonneg _ _ _)) (inv_nonneg.mpr ht.le)) (Real.exp_pos _).le)]
  have hlint : ENNReal.ofReal (α * ∫ x in Ioi (0 : ℝ),
      Real.exp (-(s * x)) * tiltedLaplaceFun α 0 (x ^ α)) =
      ENNReal.ofReal (α * (s ^ (α - 1) / (s ^ α + 1))) := by
    rw [← integral_const_mul,
      ofReal_integral_eq_lintegral_ofReal (hint_lhs.const_mul α)
        (ae_restrict_of_forall_mem measurableSet_Ioi fun x hx ↦
          mul_nonneg hα0.le (mul_nonneg (Real.exp_pos _).le
            (tiltedLaplaceFun_mem_Icc hα0 hα1 h0gt (Real.rpow_nonneg hx.le α)).1)),
      setLIntegral_congr_fun measurableSet_Ioi hstep_x,
      lintegral_lintegral_swap hmeas2.aemeasurable]
    have hinner_t : ∀ t ∈ Ioi (0 : ℝ),
        ∫⁻ x in Ioi (0 : ℝ),
          ENNReal.ofReal (Real.exp (-(s * x)) * x * stableSubDensity (2 * α) t x *
            t⁻¹ * Real.exp (-t)) =
        ENNReal.ofReal (α * s ^ (α - 1) * Real.exp (-((s ^ α + 1) * t))) := by
      intro t ht
      have ht_pos : 0 < t := mem_Ioi.mp ht
      have hint_x : IntegrableOn
          (fun x : ℝ ↦ Real.exp (-(s * x)) * x * stableSubDensity (2 * α) t x) (Ioi 0) volume := by
        refine ((integrableOn_stableSubDensity (2 * α) t).const_mul (1 / s)).mono'
          (((Real.continuous_exp.comp (continuous_const.mul continuous_id).neg).measurable.mul
            measurable_id).mul (measurable_stableSubDensity (2 * α) t)).aestronglyMeasurable ?_
        filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
        rw [Real.norm_of_nonneg (mul_nonneg (mul_nonneg (Real.exp_pos _).le hx.le)
          (stableSubDensity_nonneg _ _ _))]
        have hle : Real.exp (-(s * x)) * x ≤ 1 / s := by
          have h1 : Real.exp (-(s * x)) * (s * x) ≤ 1 := by
            rw [Real.exp_neg, inv_mul_le_iff₀ (Real.exp_pos _), mul_one]
            linarith [Real.add_one_le_exp (s * x)]
          rw [le_div_iff₀ hs]
          linarith
        exact mul_le_mul_of_nonneg_right hle (stableSubDensity_nonneg _ _ _)
      have hint_xt : IntegrableOn (fun x : ℝ ↦ Real.exp (-(s * x)) * x *
          stableSubDensity (2 * α) t x * t⁻¹ * Real.exp (-t)) (Ioi 0) volume :=
        IntegrableOn.congr_fun (hint_x.mul_const (t⁻¹ * Real.exp (-t)))
          (fun x _ ↦ by ring) measurableSet_Ioi
      rw [← ofReal_integral_eq_lintegral_ofReal hint_xt
          (ae_restrict_of_forall_mem measurableSet_Ioi fun x hx ↦
            mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (Real.exp_pos _).le hx.le)
              (stableSubDensity_nonneg _ _ _)) (inv_nonneg.mpr ht_pos.le)) (Real.exp_pos _).le)]
      have hfactor : ∫ x in Ioi (0 : ℝ),
          Real.exp (-(s * x)) * x * stableSubDensity (2 * α) t x * t⁻¹ * Real.exp (-t) =
          (∫ x in Ioi (0 : ℝ), Real.exp (-(s * x)) * x * stableSubDensity (2 * α) t x) *
            (t⁻¹ * Real.exp (-t)) := by
        rw [← integral_mul_const]
        exact setIntegral_congr_fun measurableSet_Ioi fun x _ ↦ by ring
      rw [hfactor, integral_exp_neg_mul_x_mul_stableSubDensity hα0 hα1 hs ht_pos]
      congr 1
      have hexp : Real.exp (-(t * s ^ α)) * Real.exp (-t) = Real.exp (-((s ^ α + 1) * t)) := by
        rw [← Real.exp_add]; congr 1; ring
      calc α * t * s ^ (α - 1) * Real.exp (-(t * s ^ α)) * (t⁻¹ * Real.exp (-t))
        _ = α * (t * t⁻¹) * s ^ (α - 1) * (Real.exp (-(t * s ^ α)) * Real.exp (-t)) := by ring
        _ = α * s ^ (α - 1) * Real.exp (-((s ^ α + 1) * t)) := by
            rw [mul_inv_cancel₀ ht_pos.ne', mul_one, hexp]
    rw [setLIntegral_congr_fun measurableSet_Ioi hinner_t]
    have hr_pos : 0 < s ^ α + 1 := by positivity
    have hint_t : IntegrableOn (fun t : ℝ ↦ α * s ^ (α - 1) * Real.exp (-((s ^ α + 1) * t)))
        (Ioi 0) volume :=
      (IntegrableOn.congr_fun (integrableOn_exp_mul_Ioi (neg_lt_zero.mpr hr_pos) 0)
        (fun t _ ↦ by simp only [neg_mul]) measurableSet_Ioi).const_mul _
    rw [← ofReal_integral_eq_lintegral_ofReal hint_t
        (ae_restrict_of_forall_mem measurableSet_Ioi fun t _ ↦
          mul_nonneg (mul_nonneg hα0.le (Real.rpow_nonneg hs.le _)) (Real.exp_pos _).le),
      integral_const_mul]
    have heval_exp : ∫ t in Ioi (0 : ℝ), Real.exp (-((s ^ α + 1) * t)) = (s ^ α + 1)⁻¹ := by
      have h1 := Real.integral_rpow_mul_exp_neg_mul_Ioi one_pos hr_pos
      simpa only [sub_self, Real.rpow_zero, one_mul, Real.rpow_one, Real.Gamma_one, mul_one,
        one_div] using h1
    rw [heval_exp]
    congr 1
    ring
  have hlhs_nn : 0 ≤ α * ∫ x in Ioi (0 : ℝ), Real.exp (-(s * x)) * tiltedLaplaceFun α 0 (x ^ α) :=
    mul_nonneg hα0.le (setIntegral_nonneg measurableSet_Ioi fun x hx ↦
      mul_nonneg (Real.exp_pos _).le
        (tiltedLaplaceFun_mem_Icc hα0 hα1 h0gt (Real.rpow_nonneg hx.le α)).1)
  have hrhs_nn : 0 ≤ α * (s ^ (α - 1) / (s ^ α + 1)) := by positivity
  have heq := (ENNReal.ofReal_eq_ofReal_iff hlhs_nn hrhs_nn).mp hlint
  exact mul_left_cancel₀ hα0.ne' heq

/-- Section 8, item 2: at $\theta = 0$, the tilted Laplace function coincides with the
one-parameter Mittag-Leffler function $E_\alpha(-x)$ on $[0, \infty)$:
$$h_{\alpha, 0}(x) = E_\alpha(-x) \qquad (0 < \alpha < 1,\ x \ge 0).$$ -/
theorem tiltedLaplaceFun_zero_eq_mittagLefflerOne {α x : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    (hx : 0 ≤ x) :
    tiltedLaplaceFun α 0 x = Real.mittagLefflerOne α (-x) := by
  have h0gt : -α < (0 : ℝ) := by linarith
  rcases hx.eq_or_lt with rfl | hxpos
  · simp [tiltedLaplaceFun_zero hα0 hα1 h0gt]
  · have hcm0 : TauCeti.IsContinuousCompletelyMonotoneOnIoi
        (fun y : ℝ ↦ tiltedLaplaceFun α 0 (1 * y ^ α)) :=
      isContinuousCompletelyMonotoneOnIoi_tiltedLaplaceFun_mul_rpow hα0 hα1 h0gt one_pos
    have hf_cont : ContinuousOn (fun y : ℝ ↦ tiltedLaplaceFun α 0 (y ^ α)) (Ioi 0) := by
      simpa only [one_mul] using hcm0.continuousOn.mono Ioi_subset_Ici_self
    have hg_cont : ContinuousOn (fun y : ℝ ↦ Real.mittagLefflerOne α (-(y ^ α))) (Ioi 0) :=
      (Real.contDiff_mittagLefflerOne hα0).continuous.comp_continuousOn
        (ContinuousOn.rpow_const continuousOn_id fun y hy ↦ Or.inl (mem_Ioi.mp hy).ne').neg
    have hs0 : (2 : ℝ) > 0 := by norm_num
    have hw : |(-1 : ℝ)| < (2 : ℝ) ^ α := by
      rw [abs_neg, abs_one]
      exact Real.one_lt_rpow one_lt_two hα0
    have hf_int : IntegrableOn
        (fun y : ℝ ↦ Real.exp (-((2 : ℝ) * y)) * tiltedLaplaceFun α 0 (y ^ α)) (Ioi 0) volume := by
      have hexp_int : IntegrableOn (fun y : ℝ ↦ Real.exp (-((2 : ℝ) * y))) (Ioi 0) volume := by
        simpa only [neg_mul] using integrableOn_exp_mul_Ioi (neg_lt_zero.mpr hs0) 0
      refine hexp_int.mono'
        ((Real.continuous_exp.comp (continuous_const.mul continuous_id).neg).continuousOn.mul
          hf_cont |>.aestronglyMeasurable measurableSet_Ioi) ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with y hy
      have hby := tiltedLaplaceFun_mem_Icc hα0 hα1 h0gt (Real.rpow_nonneg hy.le α)
      rw [Real.norm_of_nonneg (mul_nonneg (Real.exp_pos _).le hby.1)]
      exact mul_le_of_le_one_right (Real.exp_pos _).le hby.2
    have hg_int : IntegrableOn
        (fun y : ℝ ↦ Real.exp (-((2 : ℝ) * y)) * Real.mittagLefflerOne α (-(y ^ α)))
        (Ioi 0) volume := by
      simpa only [neg_mul, one_mul] using
        Real.integrableOn_exp_neg_mul_mittagLefflerOne (w := -1) hα0 hs0 hw
    have hlap : ∀ s ≥ (2 : ℝ),
        ∫ y in Ioi (0 : ℝ), Real.exp (-(s * y)) * tiltedLaplaceFun α 0 (y ^ α) =
        ∫ y in Ioi (0 : ℝ), Real.exp (-(s * y)) * Real.mittagLefflerOne α (-(y ^ α)) := by
      intro s hs
      have hspos : 0 < s := lt_of_lt_of_le hs0 hs
      have hws : |(-1 : ℝ)| < s ^ α := by
        rw [abs_neg, abs_one]
        exact Real.one_lt_rpow (by linarith) hα0
      rw [integral_exp_neg_mul_tiltedLaplaceFun_zero_rpow hα0 hα1 hspos]
      have hml := Real.integral_exp_neg_mul_mittagLefflerOne (w := -1) hα0 hspos hws
      simpa only [neg_mul, one_mul, sub_neg_eq_add] using hml.symm
    have heq := eq_of_laplace_eq_of_continuousOn hf_cont hg_cont hf_int hg_int hlap
    have hy0 : 0 < x ^ (1 / α) := Real.rpow_pos_of_pos hxpos _
    have hpt := heq hy0
    have hyα : (x ^ (1 / α)) ^ α = x := by
      rw [← Real.rpow_mul hxpos.le, one_div_mul_cancel hα0.ne', Real.rpow_one]
    simpa only [hyα] using hpt

end Papers.arxiv_2301_01466
