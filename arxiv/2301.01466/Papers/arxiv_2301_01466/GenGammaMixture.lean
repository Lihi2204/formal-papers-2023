module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nomvelo Karabo Sibisi, "A Probabilistic
   Perspective on Feller, Pollard and the Complete Monotonicity of the Mittag-Leffler Function",
   arXiv:2301.01466v1, https://arxiv.org/abs/2301.01466. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Probability.Distributions.Gamma
public import Papers.arxiv_2301_01466.GammaMixture
public import Papers.arxiv_2301_01466.ThreeParamMoments

import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Three-Parameter Gamma-Mixture Density and $\mu / n \to 0$ Limit Theorem

This module develops the three-parameter Gamma-mixture density
$m_{\alpha, \beta}^\gamma(x \mid \mu, \lambda)$ and its $\mu / n \to 0$ limit theorem from
Section 5 (`\label{sec:genmain}`, `thm:ML3par`) of Nomvelo Karabo Sibisi,
*A Probabilistic Perspective on Feller, Pollard and the Complete Monotonicity of the
Mittag-Leffler Function* (`arXiv:2301.01466v1`).

## Main declarations

All declarations below are in `Papers.arxiv_2301_01466`:

* `genGammaMixtureDensity`, `genGammaMixtureDensity_def`, `genGammaMixtureDensity_nonneg`,
  `genGammaMixtureDensity_of_nonpos`: three-parameter Gamma-mixed density
  $m_{\alpha, \beta}^\gamma(x \mid \mu, \lambda)$.
* `genGammaMixtureDensity_eq_integral`, `genGammaMixtureDensity_eq_mul_div_gamma_add_one`,
  `genGammaMixtureDensity_eq_integral_causalConv`, `genGammaMixtureDensity_eq_integral_scale`:
  explicit integral representations (`eq:genmarginaldensity`–`eq:genmarginaldensity2`).
* `measurable_wThree_right`, `wThree_mul_rpow_exp_eq_scale`, `integrableOn_wThree_mul_rpow_exp`:
  measurability, scaling identity, and Gamma-weighted integrability of
  $t \mapsto w_{\alpha, \beta}^\gamma(x \mid t)$.
* `integrableOn_exp_neg_mul_genGammaMixtureDensity`, `laplace_genGammaMixtureDensity`:
  exponential-weighted integrability and exact Laplace transform (`eq:genmarginaldensityLaplace`).
* `tendsto_laplace_genGammaMixtureDensity`, `tendsto_genGammaMixtureDensity`: Laplace-side and
  pointwise $\mu / n \to 0$ limit identities (`eq:limitgenmarginaldensityLaplace`,
  `eq:limitgenmarginaldensity`).

## Source correspondence

In `MittagLeffler.tex` (`arXiv:2301.01466v1`, Section 5):
* `\label{eq:genmarginaldensity}`,
  `\label{eq:genmarginaldensity2}`: `genGammaMixtureDensity`, `genGammaMixtureDensity_eq_integral`,
  `genGammaMixtureDensity_eq_integral_causalConv`, `genGammaMixtureDensity_eq_integral_scale`.
* `\label{eq:genmarginaldensityLaplace}`: `integrableOn_exp_neg_mul_genGammaMixtureDensity`,
  `laplace_genGammaMixtureDensity`.
* `\label{eq:limitgenmarginaldensityLaplace}`, `\label{eq:limitgenmarginaldensity}`:
  `tendsto_laplace_genGammaMixtureDensity`, `tendsto_genGammaMixtureDensity`.

## Formalization Notes

None in the Gamma-mixture density and limit-theorem derivations of this module; see
`README.md#formalization-notes` for the omitted factors in the displayed statements
`(eq:ML3par)` and `(eq:PollardP3par)` in Section 5.
-/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory Set Topology
open scoped ENNReal NNReal ProbabilityTheory Real

namespace Papers.arxiv_2301_01466

/-! ### Three-Parameter Gamma-Mixture Density (`eq:genmarginaldensity`–`eq:genmarginaldensity2`) -/

/-- Three-parameter Gamma-mixture density (`eq:genmarginaldensity`):
$$m_{\alpha, \beta}^\gamma(x \mid \mu, \lambda) =
  \int_0^\infty w_{\alpha, \beta}^\gamma(x \mid t)\,dG(t \mid \mu, \lambda).$$ -/
noncomputable def genGammaMixtureDensity (α β γ μ lam x : ℝ) : ℝ :=
  ∫ t in Ioi (0 : ℝ), wThree α β γ t x ∂gammaMeasure μ lam

/-- Definitional unfolding of `genGammaMixtureDensity`. -/
lemma genGammaMixtureDensity_def (α β γ μ lam x : ℝ) :
    genGammaMixtureDensity α β γ μ lam x =
      ∫ t in Ioi (0 : ℝ), wThree α β γ t x ∂gammaMeasure μ lam := rfl

lemma genGammaMixtureDensity_nonneg {α β γ : ℝ} (hβ : α * γ < β) (μ lam x : ℝ) :
    0 ≤ genGammaMixtureDensity α β γ μ lam x :=
  setIntegral_nonneg measurableSet_Ioi fun t ht ↦ by
    rw [wThree_def]
    exact mul_nonneg (Real.rpow_nonneg (mem_Ioi.mp ht).le _)
      (causalConv_nonneg (fun _ _ ↦ riemannLiouvilleKernel_nonneg (by linarith) _)
        (fun _ _ ↦ stableSubDensity_nonneg _ _ _) x)

lemma genGammaMixtureDensity_of_nonpos {α β γ : ℝ} (μ lam : ℝ) {x : ℝ} (hx : x ≤ 0) :
    genGammaMixtureDensity α β γ μ lam x = 0 := by
  rw [genGammaMixtureDensity_def]
  exact setIntegral_eq_zero_of_forall_eq_zero fun t _ ↦ by
    rw [wThree_def, causalConv_of_nonpos _ _ hx, mul_zero]

/-- Explicit Gamma-density formula (`eq:genmarginaldensity`): for $\mu > 0$ and $\lambda > 0$,
$$m_{\alpha, \beta}^\gamma(x \mid \mu, \lambda) =
  \frac{\lambda^\mu}{\Gamma(\mu)}
  \int_0^\infty w_{\alpha, \beta}^\gamma(x \mid t)\,t^{\mu - 1} e^{-\lambda t}\,dt.$$ -/
theorem genGammaMixtureDensity_eq_integral {α β γ μ lam x : ℝ} (hμ : 0 < μ) (hlam : 0 < lam) :
    genGammaMixtureDensity α β γ μ lam x =
      (lam ^ μ / Real.Gamma μ) *
        ∫ t in Ioi (0 : ℝ), wThree α β γ t x * t ^ (μ - 1) * Real.exp (-(lam * t)) :=
  setIntegral_gammaMeasure_Ioi_eq hμ hlam (fun t ↦ wThree α β γ t x)

/-- $\Gamma(\mu + 1)$ form of `genGammaMixtureDensity` for the $\mu / n \to 0$ limit. -/
theorem genGammaMixtureDensity_eq_mul_div_gamma_add_one {α β γ μ lam x : ℝ}
    (hμ : 0 < μ) (hlam : 0 < lam) :
    genGammaMixtureDensity α β γ μ lam x =
      (μ * lam ^ μ / Real.Gamma (μ + 1)) *
        ∫ t in Ioi (0 : ℝ), wThree α β γ t x * t ^ (μ - 1) * Real.exp (-(lam * t)) :=
  setIntegral_gammaMeasure_Ioi_eq_add_one hμ hlam (fun t ↦ wThree α β γ t x)

/-- Convolution form (`eq:genmarginaldensity1`):
$$m_{\alpha, \beta}^\gamma(x \mid \mu, \lambda) = \frac{\lambda^\mu}{\Gamma(\mu)}
  \int_0^\infty \{\rho_{\alpha, \beta}^\gamma \star f_\alpha(\cdot \mid t)\}(x)\,
  t^{\gamma + \mu - 1} e^{-\lambda t}\,dt.$$ -/
theorem genGammaMixtureDensity_eq_integral_causalConv {α β γ μ lam x : ℝ}
    (hμ : 0 < μ) (hlam : 0 < lam) :
    genGammaMixtureDensity α β γ μ lam x =
      (lam ^ μ / Real.Gamma μ) * ∫ t in Ioi (0 : ℝ),
        causalConv (rhoThree α β γ) (stableSubDensity (2 * α) t) x *
          t ^ (γ + μ - 1) * Real.exp (-(lam * t)) := by
  rw [genGammaMixtureDensity_eq_integral hμ hlam]
  congr 1
  refine setIntegral_congr_fun measurableSet_Ioi fun t ht ↦ ?_
  have ht0 : 0 < t := mem_Ioi.mp ht
  have hpow : t ^ γ * t ^ (μ - 1) = t ^ (γ + μ - 1) := by
    rw [← Real.rpow_add ht0]; congr 1; ring
  rw [wThree_def]
  calc t ^ γ * causalConv (rhoThree α β γ) (stableSubDensity (2 * α) t) x *
        t ^ (μ - 1) * Real.exp (-(lam * t))
    _ = causalConv (rhoThree α β γ) (stableSubDensity (2 * α) t) x *
          (t ^ γ * t ^ (μ - 1)) * Real.exp (-(lam * t)) := by ring
    _ = _ := by rw [hpow]

/-- Unit-scale convolution form (`eq:genmarginaldensity2`): for $0 < \alpha < 1$, $\mu > 0$,
$\lambda > 0$, and $x > 0$,
$$m_{\alpha, \beta}^\gamma(x \mid \mu, \lambda) = \frac{\lambda^\mu}{\Gamma(\mu)}
  \int_0^\infty \{\rho_{\alpha, \beta}^\gamma \star f_\alpha\}(x t^{-1/\alpha})\,
  t^{(\beta - 1)/\alpha + \mu - 1} e^{-\lambda t}\,dt.$$ -/
theorem genGammaMixtureDensity_eq_integral_scale {α β γ μ lam x : ℝ}
    (hα0 : 0 < α) (hα1 : α < 1) (hμ : 0 < μ) (hlam : 0 < lam) (hx : 0 < x) :
    genGammaMixtureDensity α β γ μ lam x =
      (lam ^ μ / Real.Gamma μ) * ∫ t in Ioi (0 : ℝ),
        causalConv (rhoThree α β γ) (stableSubDensity (2 * α) 1) (x * t ^ (-1 / α)) *
          t ^ ((β - 1) / α + μ - 1) * Real.exp (-(lam * t)) := by
  rw [genGammaMixtureDensity_eq_integral hμ hlam]
  congr 1
  refine setIntegral_congr_fun measurableSet_Ioi fun t ht ↦ ?_
  have ht0 : 0 < t := mem_Ioi.mp ht
  have hpow : t ^ ((β - 1) / α) * t ^ (μ - 1) = t ^ ((β - 1) / α + μ - 1) := by
    rw [← Real.rpow_add ht0]; congr 1; ring
  rw [wThree_eq_scale_causalConv hα0 hα1 ht0 hx]
  calc t ^ ((β - 1) / α) *
        causalConv (rhoThree α β γ) (stableSubDensity (2 * α) 1) (x * t ^ (-1 / α)) *
        t ^ (μ - 1) * Real.exp (-(lam * t))
    _ = causalConv (rhoThree α β γ) (stableSubDensity (2 * α) 1) (x * t ^ (-1 / α)) *
          (t ^ ((β - 1) / α) * t ^ (μ - 1)) * Real.exp (-(lam * t)) := by ring
    _ = _ := by rw [hpow]

/-! ### Measurability, Scaling, and Integrability of $w_{\alpha, \beta}^\gamma$ -/

lemma measurable_wThree_right {α β γ : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (x : ℝ)
    (hx : 0 < x) :
    Measurable (fun t : ℝ ↦ if 0 < t then wThree α β γ t x else 0) := by
  let g := causalConv (rhoThree α β γ) (stableSubDensity (2 * α) 1)
  have hg : Measurable g := measurable_causalConv
    (measurable_riemannLiouvilleKernel (β - α * γ)) (measurable_stableSubDensity (2 * α) 1)
  have heq : (fun t : ℝ ↦ if 0 < t then wThree α β γ t x else 0) = fun t : ℝ ↦
      if 0 < t then t ^ ((β - 1) / α) * g (x * t ^ (-1 / α)) else 0 := by
    ext t; by_cases ht : 0 < t
    · simp only [ht, ite_true, wThree_eq_scale_causalConv hα0 hα1 ht hx, g]
    · simp [ht]
  rw [heq]
  exact Measurable.ite measurableSet_Ioi
    ((measurable_id.pow_const ((β - 1) / α)).mul (hg.comp (measurable_const.mul
      (measurable_id.pow_const (-1 / α))))) measurable_const

lemma wThree_mul_rpow_exp_eq_scale {α β γ x r lam : ℝ}
    (hα0 : 0 < α) (hα1 : α < 1) (hx : 0 < x) {u : ℝ} (hu : u ∈ Ioi (0 : ℝ)) :
    α * x ^ α * u ^ (-α - 1) *
        (wThree α β γ (x ^ α * u ^ (-α)) x * (x ^ α * u ^ (-α)) ^ (r - 1) *
          Real.exp (-(lam * (x ^ α * u ^ (-α))))) =
      α * x ^ (α * r + β - 1) *
        ((u ^ (-(α * r) - β) * causalConv (rhoThree α β γ) (stableSubDensity (2 * α) 1) u) *
          Real.exp (-(lam * (x ^ α * u ^ (-α))))) := by
  have hu0 : 0 < u := mem_Ioi.mp hu
  have hxα : 0 < x ^ α := Real.rpow_pos_of_pos hx α
  have ht0 : 0 < x ^ α * u ^ (-α) := mul_pos hxα (Real.rpow_pos_of_pos hu0 _)
  have harg : x * (x ^ α * u ^ (-α)) ^ (-1 / α) = u := by
    rw [Real.mul_rpow hxα.le (Real.rpow_pos_of_pos hu0 _).le, ← Real.rpow_mul hx.le,
      ← Real.rpow_mul hu0.le, show α * (-1 / α) = -1 by field_simp [hα0.ne'],
      show -α * (-1 / α) = 1 by field_simp [hα0.ne'], Real.rpow_neg_one, Real.rpow_one,
      ← mul_assoc, mul_inv_cancel₀ hx.ne', one_mul]
  rw [wThree_eq_scale_causalConv hα0 hα1 ht0 hx, harg]
  have hpow : (x ^ α * u ^ (-α)) ^ ((β - 1) / α) * (x ^ α * u ^ (-α)) ^ (r - 1) =
      x ^ (α * r + β - 1 - α) * u ^ (1 - α * r - β + α) := by
    rw [← Real.rpow_add ht0, Real.mul_rpow hxα.le (Real.rpow_pos_of_pos hu0 _).le,
      ← Real.rpow_mul hx.le, ← Real.rpow_mul hu0.le]
    congr 2 <;> [field_simp [hα0.ne']; field_simp [hα0.ne']] <;> ring
  have hxp : x ^ α * x ^ (α * r + β - 1 - α) = x ^ (α * r + β - 1) := by
    rw [← Real.rpow_add hx]; congr 1; ring
  have hup : u ^ (-α - 1) * u ^ (1 - α * r - β + α) = u ^ (-(α * r) - β) := by
    rw [← Real.rpow_add hu0]; congr 1; ring
  calc α * x ^ α * u ^ (-α - 1) *
        ((x ^ α * u ^ (-α)) ^ ((β - 1) / α) *
          causalConv (rhoThree α β γ) (stableSubDensity (2 * α) 1) u *
          (x ^ α * u ^ (-α)) ^ (r - 1) * Real.exp (-(lam * (x ^ α * u ^ (-α)))))
    _ = α * (x ^ α * ((x ^ α * u ^ (-α)) ^ ((β - 1) / α) * (x ^ α * u ^ (-α)) ^ (r - 1))) *
          u ^ (-α - 1) * causalConv (rhoThree α β γ) (stableSubDensity (2 * α) 1) u *
          Real.exp (-(lam * (x ^ α * u ^ (-α)))) := by ring
    _ = α * (x ^ α * x ^ (α * r + β - 1 - α)) * (u ^ (-α - 1) * u ^ (1 - α * r - β + α)) *
          causalConv (rhoThree α β γ) (stableSubDensity (2 * α) 1) u *
          Real.exp (-(lam * (x ^ α * u ^ (-α)))) := by rw [hpow]; ring
    _ = _ := by rw [hxp, hup]; ring

lemma integrableOn_wThree_mul_rpow_exp {α β γ x r lam : ℝ}
    (hα0 : 0 < α) (hα1 : α < 1) (hγ : 0 < γ) (hβ : α * γ < β)
    (hx : 0 < x) (hr : 0 ≤ r) (hlam : 0 ≤ lam) :
    IntegrableOn (fun t : ℝ ↦ wThree α β γ t x * t ^ (r - 1) * Real.exp (-(lam * t)))
      (Ioi 0) volume := by
  rw [integrableOn_comp_inv_rpow_Ioi_iff hα0 hx]
  have hbase := (integrableOn_rpow_neg_mul_causalConv_rhoThree hα0 hα1 hγ hβ hr).const_mul
    (α * x ^ (α * r + β - 1))
  refine hbase.mono' ?_ ?_
  · have hm_w : AEStronglyMeasurable (fun u : ℝ ↦ wThree α β γ (x ^ α * u ^ (-α)) x)
        (volume.restrict (Ioi 0)) := by
      have hw := measurable_wThree_right (α := α) (β := β) (γ := γ) hα0 hα1 x hx
      have hpos_m : Measurable (fun u : ℝ ↦ if 0 < x ^ α * u ^ (-α) then
          wThree α β γ (x ^ α * u ^ (-α)) x else 0) :=
        hw.comp (measurable_const.mul (measurable_id.pow_const (-α)))
      have heq : (fun u : ℝ ↦ wThree α β γ (x ^ α * u ^ (-α)) x) =ᵐ[volume.restrict (Ioi 0)]
          fun u : ℝ ↦ if 0 < x ^ α * u ^ (-α) then
            wThree α β γ (x ^ α * u ^ (-α)) x else 0 := by
        filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
        have ht0 : 0 < x ^ α * u ^ (-α) :=
          mul_pos (Real.rpow_pos_of_pos hx α) (Real.rpow_pos_of_pos (mem_Ioi.mp hu) _)
        rw [ite_eq_left ht0]
      exact hpos_m.aestronglyMeasurable.congr heq.symm
    have hm1 : AEStronglyMeasurable (fun u : ℝ ↦ α * x ^ α * u ^ (-α - 1))
        (volume.restrict (Ioi 0)) :=
      (measurable_const.mul (measurable_id.pow_const (-α - 1))).aestronglyMeasurable
    have hm2 : AEStronglyMeasurable (fun u : ℝ ↦ (x ^ α * u ^ (-α)) ^ (r - 1) *
        Real.exp (-(lam * (x ^ α * u ^ (-α))))) (volume.restrict (Ioi 0)) :=
      (((measurable_const.mul (measurable_id.pow_const (-α))).pow_const (r - 1)).mul
        (Real.measurable_exp.comp (measurable_const.mul
          (measurable_const.mul (measurable_id.pow_const (-α)))).neg)).aestronglyMeasurable
    exact (hm1.mul (hm_w.mul hm2)).congr (ae_of_all _ fun u ↦ by simp only [Pi.mul_apply]; ring)
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
    have hu0 : 0 < u := mem_Ioi.mp hu
    have ht0 : 0 < x ^ α * u ^ (-α) :=
      mul_pos (Real.rpow_pos_of_pos hx α) (Real.rpow_pos_of_pos hu0 _)
    rw [wThree_mul_rpow_exp_eq_scale hα0 hα1 hx hu]
    have hg_nn : 0 ≤ causalConv (rhoThree α β γ) (stableSubDensity (2 * α) 1) u :=
      causalConv_nonneg (fun _ _ ↦ riemannLiouvilleKernel_nonneg (by linarith) _)
        (fun _ _ ↦ stableSubDensity_nonneg _ _ _) u
    have hnn : 0 ≤ α * x ^ (α * r + β - 1) *
        ((u ^ (-(α * r) - β) * causalConv (rhoThree α β γ) (stableSubDensity (2 * α) 1) u) *
          Real.exp (-(lam * (x ^ α * u ^ (-α))))) :=
      mul_nonneg (mul_nonneg hα0.le (Real.rpow_nonneg hx.le _))
        (mul_nonneg (mul_nonneg (Real.rpow_nonneg hu0.le _) hg_nn) (Real.exp_pos _).le)
    rw [Real.norm_of_nonneg hnn]
    have hexp_le : Real.exp (-(lam * (x ^ α * u ^ (-α)))) ≤ 1 :=
      Real.exp_le_one_iff.mpr (neg_nonpos.mpr (mul_nonneg hlam ht0.le))
    calc α * x ^ (α * r + β - 1) *
          ((u ^ (-(α * r) - β) * causalConv (rhoThree α β γ) (stableSubDensity (2 * α) 1) u) *
            Real.exp (-(lam * (x ^ α * u ^ (-α)))))
      _ ≤ α * x ^ (α * r + β - 1) *
            ((u ^ (-(α * r) - β) *
              causalConv (rhoThree α β γ) (stableSubDensity (2 * α) 1) u) * 1) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hexp_le
            (mul_nonneg (Real.rpow_nonneg hu0.le _) hg_nn))
            (mul_nonneg hα0.le (Real.rpow_nonneg hx.le _))
      _ = α * x ^ (α * r + β - 1) *
            (u ^ (-(α * r) - β) * causalConv (rhoThree α β γ) (stableSubDensity (2 * α) 1) u) := by
          rw [mul_one]

/-! ### Laplace Transform and $\mu / n \to 0$ Limit Theorem (`thm:ML3par`) -/

private lemma lintegral_exp_neg_mul_genGammaMixtureDensity {α β γ μ lam s : ℝ}
    (hα0 : 0 < α) (hα1 : α < 1) (hγ : 0 < γ) (hβ : α * γ < β)
    (hμ : 0 < μ) (hlam : 0 < lam) (hs : 0 < s) :
    ∫⁻ x in Ioi (0 : ℝ), ENNReal.ofReal (Real.exp (-(s * x)) *
        genGammaMixtureDensity α β γ μ lam x) =
      ENNReal.ofReal (lam ^ μ * (Real.Gamma (γ + μ) / Real.Gamma μ) *
        (s ^ (α * γ - β) / (lam + s ^ α) ^ (γ + μ))) := by
  let g := causalConv (rhoThree α β γ) (stableSubDensity (2 * α) 1)
  have hg : Measurable g := measurable_causalConv
    (measurable_riemannLiouvilleKernel (β - α * γ)) (measurable_stableSubDensity (2 * α) 1)
  have hg_nn : ∀ u, 0 ≤ g u := fun u ↦
    causalConv_nonneg (fun _ _ ↦ riemannLiouvilleKernel_nonneg (by linarith) _)
      (fun _ _ ↦ stableSubDensity_nonneg _ _ _) u
  have hmeas2 : Measurable (fun p : ℝ × ℝ ↦
      ENNReal.ofReal (Real.exp (-(s * p.1)) * (p.2 ^ ((β - 1) / α) * g (p.1 * p.2 ^ (-1 / α))) *
        (lam ^ μ / Real.Gamma μ * p.2 ^ (μ - 1) * Real.exp (-(lam * p.2))))) :=
    (((Real.measurable_exp.comp (measurable_const.mul measurable_fst).neg).mul
      ((measurable_snd.pow_const ((β - 1) / α)).mul
        (hg.comp (measurable_fst.mul (measurable_snd.pow_const (-1 / α)))))).mul
      ((measurable_const.mul (measurable_snd.pow_const (μ - 1))).mul
        (Real.measurable_exp.comp (measurable_const.mul measurable_snd).neg))).ennreal_ofReal
  have hstep_x : ∀ x ∈ Ioi (0 : ℝ),
      ENNReal.ofReal (Real.exp (-(s * x)) * genGammaMixtureDensity α β γ μ lam x) =
      ∫⁻ t in Ioi (0 : ℝ), ENNReal.ofReal (Real.exp (-(s * x)) *
        (t ^ ((β - 1) / α) * g (x * t ^ (-1 / α))) *
        (lam ^ μ / Real.Gamma μ * t ^ (μ - 1) * Real.exp (-(lam * t)))) := by
    intro x hx
    have hx0 : 0 < x := mem_Ioi.mp hx
    have hint_t := integrableOn_wThree_mul_rpow_exp hα0 hα1 hγ hβ hx0 hμ.le hlam.le
    have hpull : Real.exp (-(s * x)) * genGammaMixtureDensity α β γ μ lam x =
        ∫ t in Ioi (0 : ℝ), Real.exp (-(s * x)) * wThree α β γ t x *
          (lam ^ μ / Real.Gamma μ * t ^ (μ - 1) * Real.exp (-(lam * t))) := by
      rw [genGammaMixtureDensity_eq_integral hμ hlam, ← integral_const_mul, ← integral_const_mul]
      exact setIntegral_congr_fun measurableSet_Ioi fun _ _ ↦ by ring
    have hint_xt : IntegrableOn (fun t : ℝ ↦ Real.exp (-(s * x)) * wThree α β γ t x *
        (lam ^ μ / Real.Gamma μ * t ^ (μ - 1) * Real.exp (-(lam * t)))) (Ioi 0) volume :=
      IntegrableOn.congr_fun
        (hint_t.const_mul (Real.exp (-(s * x)) * (lam ^ μ / Real.Gamma μ)))
        (fun _ _ ↦ by ring) measurableSet_Ioi
    rw [hpull, ofReal_integral_eq_lintegral_ofReal hint_xt
      (ae_restrict_of_forall_mem measurableSet_Ioi fun t ht ↦ by
        have ht0 : 0 < t := mem_Ioi.mp ht
        dsimp only
        rw [wThree_eq_scale_causalConv hα0 hα1 ht0 hx0]
        exact mul_nonneg (mul_nonneg (Real.exp_pos _).le
          (mul_nonneg (Real.rpow_nonneg ht0.le _) (hg_nn _)))
          (mul_nonneg (mul_nonneg (div_nonneg (Real.rpow_nonneg hlam.le _)
            (Real.Gamma_pos_of_pos hμ).le) (Real.rpow_nonneg ht0.le _))
            (Real.exp_pos _).le))]
    refine setLIntegral_congr_fun measurableSet_Ioi fun t ht ↦ ?_
    rw [wThree_eq_scale_causalConv hα0 hα1 (mem_Ioi.mp ht) hx0]
  rw [setLIntegral_congr_fun measurableSet_Ioi hstep_x,
    lintegral_lintegral_swap hmeas2.aemeasurable]
  have hinner_t : ∀ t ∈ Ioi (0 : ℝ),
      ∫⁻ x in Ioi (0 : ℝ), ENNReal.ofReal (Real.exp (-(s * x)) *
          (t ^ ((β - 1) / α) * g (x * t ^ (-1 / α))) *
          (lam ^ μ / Real.Gamma μ * t ^ (μ - 1) * Real.exp (-(lam * t)))) =
      ENNReal.ofReal (lam ^ μ / Real.Gamma μ * s ^ (α * γ - β) *
        (t ^ (γ + μ - 1) * Real.exp (-((lam + s ^ α) * t)))) := by
    intro t ht
    have ht0 : 0 < t := mem_Ioi.mp ht
    have hcongr_x : (∫⁻ x in Ioi (0 : ℝ), ENNReal.ofReal (Real.exp (-(s * x)) *
          (t ^ ((β - 1) / α) * g (x * t ^ (-1 / α))) *
          (lam ^ μ / Real.Gamma μ * t ^ (μ - 1) * Real.exp (-(lam * t))))) =
        ∫⁻ x in Ioi (0 : ℝ), ENNReal.ofReal (Real.exp (-(s * x)) *
          causalConv (rhoThree α β γ) (stableSubDensity (2 * α) t) x *
          (lam ^ μ / Real.Gamma μ * t ^ (γ + μ - 1) * Real.exp (-(lam * t)))) := by
      refine setLIntegral_congr_fun measurableSet_Ioi fun x hx ↦ ?_
      have hx0 : 0 < x := mem_Ioi.mp hx
      have hpow : t ^ γ * t ^ (μ - 1) = t ^ (γ + μ - 1) := by
        rw [← Real.rpow_add ht0]; congr 1; ring
      rw [← wThree_eq_scale_causalConv hα0 hα1 ht0 hx0, wThree_def, ← hpow]; congr 1; ring
    have hint_x : IntegrableOn (fun x : ℝ ↦ Real.exp (-(s * x)) *
        causalConv (rhoThree α β γ) (stableSubDensity (2 * α) t) x *
        (lam ^ μ / Real.Gamma μ * t ^ (γ + μ - 1) * Real.exp (-(lam * t)))) (Ioi 0) volume := by
      have h0 := integrableOn_exp_neg_mul_causalConv_riemannLiouvilleKernel_stableSubDensity
        (α := α) (r := β - α * γ) (t := t) (s := s) (by linarith) hs
      exact IntegrableOn.congr_fun (h0.mul_const _)
        (fun _ _ ↦ by rw [rhoThree_eq]) measurableSet_Ioi
    rw [hcongr_x, ← ofReal_integral_eq_lintegral_ofReal hint_x
      (ae_restrict_of_forall_mem measurableSet_Ioi fun x _ ↦
        mul_nonneg (mul_nonneg (Real.exp_pos _).le
          (causalConv_nonneg (fun _ _ ↦ riemannLiouvilleKernel_nonneg (by linarith) _)
            (fun _ _ ↦ stableSubDensity_nonneg _ _ _) x))
          (mul_nonneg (mul_nonneg (div_nonneg (Real.rpow_nonneg hlam.le _)
            (Real.Gamma_pos_of_pos hμ).le) (Real.rpow_nonneg ht0.le _))
            (Real.exp_pos _).le)),
      integral_mul_const]
    have hlap_x := laplace_causalConv_riemannLiouvilleKernel_stableSubDensity hα0 hα1
      (r := β - α * γ) (by linarith) ht0 hs
    rw [← rhoThree_eq] at hlap_x
    rw [hlap_x]
    congr 1
    have hexp : Real.exp (-(t * s ^ α)) * Real.exp (-(lam * t)) =
        Real.exp (-((lam + s ^ α) * t)) := by rw [← Real.exp_add]; congr 1; ring
    rw [neg_sub]
    calc s ^ (α * γ - β) * Real.exp (-(t * s ^ α)) *
          (lam ^ μ / Real.Gamma μ * t ^ (γ + μ - 1) * Real.exp (-(lam * t)))
      _ = lam ^ μ / Real.Gamma μ * s ^ (α * γ - β) *
            (t ^ (γ + μ - 1) * (Real.exp (-(t * s ^ α)) * Real.exp (-(lam * t)))) := by ring
      _ = _ := by rw [hexp]
  rw [setLIntegral_congr_fun measurableSet_Ioi hinner_t]
  have hrate : 0 < lam + s ^ α := add_pos hlam (Real.rpow_pos_of_pos hs α)
  have houter := (integrableOn_rpow_mul_exp_neg_mul_Ioi (by linarith : 0 < γ + μ) hrate).const_mul
    (lam ^ μ / Real.Gamma μ * s ^ (α * γ - β))
  rw [← ofReal_integral_eq_lintegral_ofReal houter
      (ae_restrict_of_forall_mem measurableSet_Ioi fun t ht ↦
        mul_nonneg (mul_nonneg (div_nonneg (Real.rpow_nonneg hlam.le _)
          (Real.Gamma_pos_of_pos hμ).le) (Real.rpow_nonneg hs.le _))
          (mul_nonneg (Real.rpow_nonneg (mem_Ioi.mp ht).le _) (Real.exp_pos _).le)),
    integral_const_mul, Real.integral_rpow_mul_exp_neg_mul_Ioi (by linarith : 0 < γ + μ) hrate]
  congr 1
  rw [one_div, Real.inv_rpow hrate.le]; ring

/-- Exponential-weighted integrability of $m_{\alpha, \beta}^\gamma(x \mid \mu, \lambda)$ on
$(0, \infty)$ for $0 < \alpha < 1$, $\gamma > 0$, $\alpha \gamma < \beta$, $\mu > 0$,
$\lambda > 0$, and $s > 0$. -/
theorem integrableOn_exp_neg_mul_genGammaMixtureDensity {α β γ μ lam s : ℝ}
    (hα0 : 0 < α) (hα1 : α < 1) (hγ : 0 < γ) (hβ : α * γ < β)
    (hμ : 0 < μ) (hlam : 0 < lam) (hs : 0 < s) :
    IntegrableOn (fun x : ℝ ↦ Real.exp (-(s * x)) * genGammaMixtureDensity α β γ μ lam x)
      (Ioi 0) volume := by
  let g := causalConv (rhoThree α β γ) (stableSubDensity (2 * α) 1)
  have hg : Measurable g := measurable_causalConv
    (measurable_riemannLiouvilleKernel (β - α * γ)) (measurable_stableSubDensity (2 * α) 1)
  have hker : StronglyMeasurable (fun q : ℝ × ℝ ↦ q.2 ^ ((β - 1) / α) * g (q.1 * q.2 ^ (-1 / α)) *
      q.2 ^ (μ - 1) * Real.exp (-(lam * q.2))) :=
    ((((measurable_snd.pow_const ((β - 1) / α)).mul
      (hg.comp (measurable_fst.mul (measurable_snd.pow_const (-1 / α))))).mul
      (measurable_snd.pow_const (μ - 1))).mul
      (Real.measurable_exp.comp (measurable_const.mul measurable_snd).neg)).stronglyMeasurable
  have hm_int : Measurable (fun x : ℝ ↦ lam ^ μ / Real.Gamma μ *
      ∫ t in Ioi (0 : ℝ), t ^ ((β - 1) / α) * g (x * t ^ (-1 / α)) *
        t ^ (μ - 1) * Real.exp (-(lam * t))) :=
    measurable_const.mul (hker.integral_prod_right' (ν := volume.restrict (Ioi 0))).measurable
  have heq : (fun x : ℝ ↦ genGammaMixtureDensity α β γ μ lam x) =ᵐ[volume.restrict (Ioi 0)]
      fun x : ℝ ↦ lam ^ μ / Real.Gamma μ *
        ∫ t in Ioi (0 : ℝ), t ^ ((β - 1) / α) * g (x * t ^ (-1 / α)) *
          t ^ (μ - 1) * Real.exp (-(lam * t)) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
    rw [genGammaMixtureDensity_eq_integral hμ hlam]
    congr 1
    exact setIntegral_congr_fun measurableSet_Ioi fun t ht ↦ by
      rw [wThree_eq_scale_causalConv hα0 hα1 (mem_Ioi.mp ht) (mem_Ioi.mp hx)]
  have hm : AEStronglyMeasurable
      (fun x : ℝ ↦ Real.exp (-(s * x)) * genGammaMixtureDensity α β γ μ lam x)
      (volume.restrict (Ioi 0)) :=
    (Real.measurable_exp.comp (measurable_const.mul measurable_id).neg).aestronglyMeasurable.mul
      (hm_int.aestronglyMeasurable.congr heq.symm)
  refine ⟨hm, ?_⟩
  rw [HasFiniteIntegral]
  have hsame : ∫⁻ x in Ioi (0 : ℝ),
        ‖Real.exp (-(s * x)) * genGammaMixtureDensity α β γ μ lam x‖ₑ =
      ∫⁻ x in Ioi (0 : ℝ),
        ENNReal.ofReal (Real.exp (-(s * x)) * genGammaMixtureDensity α β γ μ lam x) := by
    refine setLIntegral_congr_fun measurableSet_Ioi fun x _ ↦ ?_
    exact Real.eNorm_eq_ofReal
      (mul_nonneg (Real.exp_pos _).le (genGammaMixtureDensity_nonneg hβ μ lam x))
  rw [hsame, lintegral_exp_neg_mul_genGammaMixtureDensity hα0 hα1 hγ hβ hμ hlam hs]
  exact ENNReal.ofReal_lt_top

/-- Exact Laplace transform of $m_{\alpha, \beta}^\gamma(x \mid \mu, \lambda)$
(`eq:genmarginaldensityLaplace`): for $0 < \alpha < 1$, $\gamma > 0$, $\alpha \gamma < \beta$,
$\mu > 0$, $\lambda > 0$, and $s > 0$,
$$\int_0^\infty e^{-s x} m_{\alpha, \beta}^\gamma(x \mid \mu, \lambda)\,dx =
  \lambda^\mu \frac{\Gamma(\gamma + \mu)}{\Gamma(\mu)}
  \frac{s^{\alpha \gamma - \beta}}{(\lambda + s^\alpha)^{\gamma + \mu}}.$$ -/
theorem laplace_genGammaMixtureDensity {α β γ μ lam s : ℝ}
    (hα0 : 0 < α) (hα1 : α < 1) (hγ : 0 < γ) (hβ : α * γ < β)
    (hμ : 0 < μ) (hlam : 0 < lam) (hs : 0 < s) :
    ∫ x in Ioi (0 : ℝ), Real.exp (-(s * x)) * genGammaMixtureDensity α β γ μ lam x =
      lam ^ μ * (Real.Gamma (γ + μ) / Real.Gamma μ) *
        (s ^ (α * γ - β) / (lam + s ^ α) ^ (γ + μ)) := by
  have hint := integrableOn_exp_neg_mul_genGammaMixtureDensity hα0 hα1 hγ hβ hμ hlam hs
  have hlint := lintegral_exp_neg_mul_genGammaMixtureDensity hα0 hα1 hγ hβ hμ hlam hs
  rw [← ofReal_integral_eq_lintegral_ofReal hint
    (ae_restrict_of_forall_mem measurableSet_Ioi fun x _ ↦
      mul_nonneg (Real.exp_pos _).le (genGammaMixtureDensity_nonneg hβ μ lam x))] at hlint
  have hlhs_nn : 0 ≤ ∫ x in Ioi (0 : ℝ),
      Real.exp (-(s * x)) * genGammaMixtureDensity α β γ μ lam x :=
    setIntegral_nonneg measurableSet_Ioi fun x _ ↦
      mul_nonneg (Real.exp_pos _).le (genGammaMixtureDensity_nonneg hβ μ lam x)
  have hrhs_nn : 0 ≤ lam ^ μ * (Real.Gamma (γ + μ) / Real.Gamma μ) *
      (s ^ (α * γ - β) / (lam + s ^ α) ^ (γ + μ)) := by
    have hrate : 0 < lam + s ^ α := add_pos hlam (Real.rpow_pos_of_pos hs α)
    positivity
  exact (ENNReal.ofReal_eq_ofReal_iff hlhs_nn hrhs_nn).mp hlint

/-- Laplace-side limit (`eq:limitgenmarginaldensityLaplace`): for $0 < \alpha < 1$, $\gamma > 0$,
$\alpha \gamma < \beta$, $\mu > 0$, $\lambda > 0$, and $s > 0$,
$$\lim_{n \to \infty} \frac{n}{\mu} \int_0^\infty e^{-s x}
  m_{\alpha, \beta}^\gamma(x \mid \mu / n, \lambda)\,dx =
  \Gamma(\gamma) \frac{s^{\alpha \gamma - \beta}}{(\lambda + s^\alpha)^\gamma}.$$ -/
theorem tendsto_laplace_genGammaMixtureDensity {α β γ μ lam s : ℝ}
    (hα0 : 0 < α) (hα1 : α < 1) (hγ : 0 < γ) (hβ : α * γ < β)
    (hμ : 0 < μ) (hlam : 0 < lam) (hs : 0 < s) :
    Tendsto
      (fun n : ℕ ↦ ((n : ℝ) / μ) * ∫ x in Ioi (0 : ℝ),
        Real.exp (-(s * x)) * genGammaMixtureDensity α β γ (μ / n) lam x)
      atTop (𝓝 (Real.Gamma γ * (s ^ (α * γ - β) / (lam + s ^ α) ^ γ))) := by
  have hrate : 0 < lam + s ^ α := add_pos hlam (Real.rpow_pos_of_pos hs α)
  have hcongr : (fun n : ℕ ↦ ((n : ℝ) / μ) * ∫ x in Ioi (0 : ℝ),
        Real.exp (-(s * x)) * genGammaMixtureDensity α β γ (μ / n) lam x) =ᶠ[atTop]
      fun n : ℕ ↦ lam ^ (μ / (n : ℝ)) *
        (Real.Gamma (γ + μ / (n : ℝ)) / Real.Gamma (1 + μ / (n : ℝ))) *
        (s ^ (α * γ - β) / (lam + s ^ α) ^ (γ + μ / (n : ℝ))) := by
    filter_upwards [eventually_ge_atTop 1] with n hn
    have hn0 : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
    have hμn : 0 < μ / (n : ℝ) := div_pos hμ hn0
    rw [laplace_genGammaMixtureDensity hα0 hα1 hγ hβ hμn hlam hs,
      add_comm (1 : ℝ) (μ / (n : ℝ)), Real.Gamma_add_one hμn.ne']
    have hΓne : Real.Gamma (μ / (n : ℝ)) ≠ 0 := (Real.Gamma_pos_of_pos hμn).ne'
    field_simp [hμ.ne', hn0.ne', hΓne]
  refine Tendsto.congr' hcongr.symm ?_
  have h1 : Tendsto (fun n : ℕ ↦ lam ^ (μ / (n : ℝ))) atTop (𝓝 1) := by
    simpa only [zero_add, Real.rpow_zero] using tendsto_const_rpow_div_nat hlam 0 μ
  have h2 : Tendsto (fun n : ℕ ↦ Real.Gamma (γ + μ / (n : ℝ)) / Real.Gamma (1 + μ / (n : ℝ)))
      atTop (𝓝 (Real.Gamma γ)) := by
    have hdiv : Tendsto
        (fun n : ℕ ↦ Real.Gamma (γ + μ / (n : ℝ)) / Real.Gamma (1 + μ / (n : ℝ)))
        atTop (𝓝 (Real.Gamma γ / Real.Gamma 1)) :=
      ((tendsto_gamma_add_div_nat hγ μ).div (tendsto_gamma_add_div_nat one_pos μ)
        (by rw [Real.Gamma_one]; exact one_ne_zero)).congr fun _ ↦ rfl
    simpa only [Real.Gamma_one, div_one] using hdiv
  have h3 : Tendsto (fun n : ℕ ↦ s ^ (α * γ - β) / (lam + s ^ α) ^ (γ + μ / (n : ℝ)))
      atTop (𝓝 (s ^ (α * γ - β) / (lam + s ^ α) ^ γ)) :=
    tendsto_const_nhds.div (tendsto_const_rpow_div_nat hrate γ μ)
      (Real.rpow_pos_of_pos hrate γ).ne'
  simpa only [one_mul] using (h1.mul h2).mul h3

/-- Pointwise Gamma-mixture limit (`eq:limitgenmarginaldensity`): for $0 < \alpha < 1$,
$\gamma > 0$, $\alpha \gamma < \beta$, $\mu > 0$, $\lambda > 0$, and $x > 0$,
$$\lim_{n \to \infty} \frac{n}{\mu} m_{\alpha, \beta}^\gamma(x \mid \mu / n, \lambda) =
  \int_0^\infty w_{\alpha, \beta}^\gamma(x \mid t)\,t^{-1} e^{-\lambda t}\,dt.$$ -/
theorem tendsto_genGammaMixtureDensity {α β γ μ lam x : ℝ}
    (hα0 : 0 < α) (hα1 : α < 1) (hγ : 0 < γ) (hβ : α * γ < β)
    (hμ : 0 < μ) (hlam : 0 < lam) (hx : 0 < x) :
    Tendsto (fun n : ℕ ↦ ((n : ℝ) / μ) * genGammaMixtureDensity α β γ (μ / n) lam x)
      atTop (𝓝 (∫ t in Ioi (0 : ℝ), wThree α β γ t x * t⁻¹ * Real.exp (-(lam * t)))) := by
  have hw_nn : ∀ t ∈ Ioi (0 : ℝ), 0 ≤ wThree α β γ t x * Real.exp (-(lam * t)) := fun t ht ↦ by
    rw [wThree_def]
    exact mul_nonneg (mul_nonneg (Real.rpow_nonneg (mem_Ioi.mp ht).le _)
      (causalConv_nonneg (fun _ _ ↦ riemannLiouvilleKernel_nonneg (by linarith) _)
        (fun _ _ ↦ stableSubDensity_nonneg _ _ _) x)) (Real.exp_pos _).le
  have hlim_int : Tendsto
      (fun n : ℕ ↦ ∫ t in Ioi (0 : ℝ),
        (wThree α β γ t x * Real.exp (-(lam * t))) * t ^ (μ / ((n + 1 : ℕ) : ℝ) - 1))
      atTop (𝓝 (∫ t in Ioi (0 : ℝ), (wThree α β γ t x * Real.exp (-(lam * t))) * t⁻¹)) := by
    refine integrableOn_dominated_rpow_family hμ hw_nn ?_ ?_ fun n ↦ ?_
    · refine (integrableOn_wThree_mul_rpow_exp hα0 hα1 hγ hβ hx le_rfl hlam.le).congr_fun
        (fun _ _ ↦ by ring) measurableSet_Ioi
    · refine (integrableOn_wThree_mul_rpow_exp hα0 hα1 hγ hβ hx hμ.le hlam.le).congr_fun
        (fun _ _ ↦ by ring) measurableSet_Ioi
    · have hw := measurable_wThree_right (α := α) (β := β) (γ := γ) hα0 hα1 x hx
      have hm : Measurable (fun t : ℝ ↦ (if 0 < t then wThree α β γ t x else 0) *
          Real.exp (-(lam * t)) * t ^ (μ / ((n + 1 : ℕ) : ℝ) - 1)) :=
        (hw.mul (Real.measurable_exp.comp (measurable_id.const_mul lam).neg)).mul
          (measurable_id.pow_const (μ / ((n + 1 : ℕ) : ℝ) - 1))
      refine hm.aestronglyMeasurable.congr ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
      rw [ite_eq_left (mem_Ioi.mp ht)]
  have hlim_shift : Tendsto
      (fun n : ℕ ↦ ∫ t in Ioi (0 : ℝ),
        wThree α β γ t x * t ^ (μ / (n : ℝ) - 1) * Real.exp (-(lam * t)))
      atTop (𝓝 (∫ t in Ioi (0 : ℝ), wThree α β γ t x * t⁻¹ * Real.exp (-(lam * t)))) := by
    have hcongr_lim :
        (∫ t in Ioi (0 : ℝ), wThree α β γ t x * t⁻¹ * Real.exp (-(lam * t))) =
        ∫ t in Ioi (0 : ℝ), (wThree α β γ t x * Real.exp (-(lam * t))) * t⁻¹ :=
      setIntegral_congr_fun measurableSet_Ioi fun _ _ ↦ by ring
    rw [hcongr_lim, ← tendsto_add_atTop_iff_nat 1]
    exact hlim_int.congr fun n ↦ setIntegral_congr_fun measurableSet_Ioi fun _ _ ↦ by
      push_cast; ring
  have hpref : Tendsto (fun n : ℕ ↦ lam ^ (μ / (n : ℝ)) / Real.Gamma (1 + μ / (n : ℝ)))
      atTop (𝓝 1) := by
    have h1 : Tendsto (fun n : ℕ ↦ lam ^ (μ / (n : ℝ))) atTop (𝓝 1) := by
      simpa only [zero_add, Real.rpow_zero] using tendsto_const_rpow_div_nat hlam 0 μ
    have h2 : Tendsto (fun n : ℕ ↦ Real.Gamma (1 + μ / (n : ℝ))) atTop (𝓝 1) := by
      simpa only [Real.Gamma_one] using tendsto_gamma_add_div_nat one_pos μ
    have hdiv : Tendsto (fun n : ℕ ↦ lam ^ (μ / (n : ℝ)) / Real.Gamma (1 + μ / (n : ℝ)))
        atTop (𝓝 (1 / 1)) := (h1.div h2 one_ne_zero).congr fun _ ↦ rfl
    simpa only [div_one] using hdiv
  simpa only [one_mul] using (hpref.mul hlim_shift).congr' (by
    filter_upwards [eventually_ge_atTop 1] with n hn
    have hn0 : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
    have hμn : 0 < μ / (n : ℝ) := div_pos hμ hn0
    rw [genGammaMixtureDensity_eq_mul_div_gamma_add_one hμn hlam, add_comm (1 : ℝ) (μ / (n : ℝ))]
    field_simp [hμ.ne', hn0.ne'])

end Papers.arxiv_2301_01466
