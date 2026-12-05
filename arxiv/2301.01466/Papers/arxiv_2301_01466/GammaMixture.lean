module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Nomvelo Karabo Sibisi, "A Probabilistic Perspective on Feller, Pollard and the Complete
Monotonicity of the Mittag-Leffler Function", arXiv:2301.01466v1,
https://arxiv.org/abs/2301.01466. Original paper copyright (c) 2023 Nomvelo Karabo Sibisi,
licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original author is implied. See README.md. -/

public import Papers.arxiv_2301_01466.StablePollard

import PaperLib.Analysis.LaplaceTransform.LerchLaplaceUniqueness
import Mathlib.MeasureTheory.Integral.Gamma
import Papers.arxiv_2301_01466.Convolution

/-!
# Gamma-Mixture Limit Representation of the One-Parameter Mittag-Leffler Function

This module formalizes Section 3 of Nomvelo Karabo Sibisi,
*A Probabilistic Perspective on Feller, Pollard and the Complete Monotonicity of the
Mittag-Leffler Function* (`arXiv:2301.01466v1`).

It defines the Gamma-mixed one-sided $\alpha$-stable marginal density
$m_\alpha(x \mid \mu, \lambda) = \int_0^\infty f_\alpha(x \mid t)\,dG(t \mid \mu, \lambda)$,
establishes its explicit $\Gamma(\mu)$ and $\Gamma(\mu + 1)$ integral forms and the Laplace
transform of $x\,m_\alpha(x \mid \mu, \lambda)$, and takes the $\mu / n \to 0$ limit on both the
Laplace-transform side and the pointwise side (via dominated convergence and Lerch's uniqueness
theorem) to recover Pollard's integral representation of $E_\alpha(-\lambda x^\alpha)$. It also
exports reusable Gamma-measure integral and dominated-convergence limit lemmas.

## Main declarations

All declarations below are in `Papers.arxiv_2301_01466`:

* `setIntegral_gammaMeasure_Ioi_eq`, `setIntegral_gammaMeasure_Ioi_eq_add_one`:
  integrals against `gammaMeasure μ lam` over $(0, \infty)$ in $\Gamma(\mu)$ and
  $\Gamma(\mu + 1)$ normalizations.
* `tendsto_const_rpow_div_nat`, `tendsto_gamma_add_div_nat`,
  `integrableOn_dominated_rpow_family`:
  asymptotic limit and dominated-convergence helpers for $c + \mu / n$ power families.
* `stableGammaMixtureDensity`, `stableGammaMixtureDensity_def`,
  `stableGammaMixtureDensity_nonneg`, `stableGammaMixtureDensity_of_nonpos`:
  Gamma-mixed one-sided $\alpha$-stable density $m_\alpha(x \mid \mu, \lambda)$ and basic
  properties.
* `stableGammaMixtureDensity_eq_integral`, `stableGammaMixtureDensity_eq_mul_div_gamma_add_one`,
  `stableGammaMixtureCDF_eq_integral_density`: explicit Gamma-density formulas for
  $m_\alpha(x \mid \mu, \lambda)$ and the CDF/density relation
  $M_\alpha(x \mid \mu, \lambda) = \int_0^x m_\alpha(u \mid \mu, \lambda)\,du$.
* `integrableOn_exp_neg_mul_mul_stableGammaMixtureDensity`,
  `laplace_mul_stableGammaMixtureDensity`:
  exponential-weighted integrability and exact Laplace transform of
  $x\,m_\alpha(x \mid \mu, \lambda)$.
* `tendsto_laplace_mul_stableGammaMixtureDensity`, `tendsto_mul_stableGammaMixtureDensity`,
  `tendsto_mul_stableGammaMixtureDensity_eq_alpha_mul`,
  `tendsto_mul_stableGammaMixtureDensity_eq_alpha_mul_pollard`:
  Laplace-side and pointwise $\mu / n \to 0$ limit identities yielding the integral and Pollard
  representations of $\alpha E_\alpha(-\lambda x^\alpha)$.

## Source correspondence

In `MittagLeffler.tex` (`arXiv:2301.01466v1`, Section 3):
* `\label{eq:marginaldensity}`: `stableGammaMixtureDensity`, `stableGammaMixtureDensity_def`,
  `stableGammaMixtureDensity_nonneg`, `stableGammaMixtureDensity_of_nonpos`,
  `stableGammaMixtureDensity_eq_integral`, `stableGammaMixtureDensity_eq_mul_div_gamma_add_one`,
  `stableGammaMixtureCDF_eq_integral_density`.
* `\label{thm:main}`, `\label{eq:limitmarginaldensity}`:
  `integrableOn_exp_neg_mul_mul_stableGammaMixtureDensity`,
  `laplace_mul_stableGammaMixtureDensity`, `tendsto_laplace_mul_stableGammaMixtureDensity`,
  `tendsto_mul_stableGammaMixtureDensity`.
* `\label{eq:ML_intrep0}`: `tendsto_mul_stableGammaMixtureDensity_eq_alpha_mul`.
* `\label{eq:PollardML_intrep0}`:
  `tendsto_mul_stableGammaMixtureDensity_eq_alpha_mul_pollard` (with complete monotonicity of
  $x \mapsto E_\alpha(-x)$ established in `Papers/arxiv_2301_01466/StablePollard.lean` via
  `isContinuousCompletelyMonotoneOnIoi_mittagLefflerOne_neg`).

## Formalization Notes

None.
-/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory Set Topology
open scoped ENNReal NNReal ProbabilityTheory Real

namespace Papers.arxiv_2301_01466

/-! ### Reusable Gamma-Measure and Dominated-Convergence Helpers -/

/-- Integral of `f` against `gammaMeasure μ lam` over $(0, \infty)$ for $\mu > 0$ and
$\lambda > 0$. -/
lemma setIntegral_gammaMeasure_Ioi_eq {μ lam : ℝ} (hμ : 0 < μ) (hlam : 0 < lam)
    (f : ℝ → ℝ) :
    ∫ t in Ioi (0 : ℝ), f t ∂gammaMeasure μ lam =
      (lam ^ μ / Real.Gamma μ) *
        ∫ t in Ioi (0 : ℝ), f t * t ^ (μ - 1) * Real.exp (-(lam * t)) := by
  rw [gammaMeasure, restrict_withDensity measurableSet_Ioi,
    show gammaPDF μ lam = fun t ↦ ENNReal.ofReal (gammaPDFReal μ lam t) from rfl,
    integral_withDensity_eq_integral_toReal_smul
      ((measurable_gammaPDFReal μ lam).ennreal_ofReal)
      (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top),
    ← integral_const_mul]
  refine setIntegral_congr_fun measurableSet_Ioi fun t ht ↦ ?_
  rw [ENNReal.toReal_ofReal (gammaPDFReal_nonneg hμ hlam t), smul_eq_mul, gammaPDFReal,
    ite_eq_left (mem_Ioi.mp ht).le]
  ring

/-- Integral of `f` against `gammaMeasure μ lam` over $(0, \infty)$ in the $\Gamma(\mu + 1)$
normalization $\frac{\mu \lambda^\mu}{\Gamma(\mu + 1)} \int_0^\infty f(t)\,t^{\mu - 1}
e^{-\lambda t}\,dt$ for $\mu > 0$ and $\lambda > 0$. -/
lemma setIntegral_gammaMeasure_Ioi_eq_add_one {μ lam : ℝ} (hμ : 0 < μ) (hlam : 0 < lam)
    (f : ℝ → ℝ) :
    ∫ t in Ioi (0 : ℝ), f t ∂gammaMeasure μ lam =
      (μ * lam ^ μ / Real.Gamma (μ + 1)) *
        ∫ t in Ioi (0 : ℝ), f t * t ^ (μ - 1) * Real.exp (-(lam * t)) := by
  rw [setIntegral_gammaMeasure_Ioi_eq hμ hlam f, Real.Gamma_add_one hμ.ne']
  have hμne : μ ≠ 0 := hμ.ne'
  have hΓne : Real.Gamma μ ≠ 0 := (Real.Gamma_pos_of_pos hμ).ne'
  field_simp [hμne, hΓne]

private lemma integrableOn_exp_neg_mul_Ioi_aux {a : ℝ} (ha : 0 < a) :
    IntegrableOn (fun u : ℝ ↦ Real.exp (-(a * u))) (Ioi 0) volume := by
  simpa only [neg_mul] using integrableOn_exp_mul_Ioi (neg_lt_zero.mpr ha) 0

private lemma integral_exp_neg_mul_Ioi_aux {a : ℝ} (ha : 0 < a) :
    ∫ u in Ioi (0 : ℝ), Real.exp (-(a * u)) = a⁻¹ := by
  have h := Real.integral_rpow_mul_exp_neg_mul_Ioi one_pos ha
  simpa only [sub_self, Real.rpow_zero, one_mul, Real.rpow_one, Real.Gamma_one, mul_one,
    one_div] using h

private lemma integrableOn_exp_neg_mul_mul_stableSubDensity {α t s : ℝ} (hs : 0 < s) :
    IntegrableOn (fun x : ℝ ↦ Real.exp (-(s * x)) * (x * stableSubDensity (2 * α) t x))
      (Ioi 0) volume := by
  refine ((integrableOn_stableSubDensity (2 * α) t).const_mul s⁻¹).mono' ?_ ?_
  · exact ((Real.measurable_exp.comp (measurable_const.mul measurable_id).neg).mul
      (measurable_id.mul (measurable_stableSubDensity (2 * α) t))).aestronglyMeasurable
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
    have hx0 : 0 ≤ x := (mem_Ioi.mp hx).le
    have hnn : 0 ≤ Real.exp (-(s * x)) * (x * stableSubDensity (2 * α) t x) :=
      mul_nonneg (Real.exp_pos _).le (mul_nonneg hx0 (stableSubDensity_nonneg _ _ _))
    rw [Real.norm_of_nonneg hnn]
    have hexp : Real.exp (-(s * x)) * x ≤ s⁻¹ := by
      have h1 : s * x ≤ Real.exp (s * x) := by linarith [Real.add_one_le_exp (s * x)]
      have h2 : Real.exp (-(s * x)) * (s * x) ≤ 1 := by
        rw [Real.exp_neg, inv_mul_le_iff₀ (Real.exp_pos _), mul_one]
        exact h1
      calc Real.exp (-(s * x)) * x
        _ = s⁻¹ * (Real.exp (-(s * x)) * (s * x)) := by field_simp [hs.ne']
        _ ≤ s⁻¹ * 1 := mul_le_mul_of_nonneg_left h2 (inv_nonneg.mpr hs.le)
        _ = s⁻¹ := mul_one s⁻¹
    calc Real.exp (-(s * x)) * (x * stableSubDensity (2 * α) t x)
      _ = (Real.exp (-(s * x)) * x) * stableSubDensity (2 * α) t x := by ring
      _ ≤ s⁻¹ * stableSubDensity (2 * α) t x :=
          mul_le_mul_of_nonneg_right hexp (stableSubDensity_nonneg _ _ _)

private lemma integrableOn_comp_inv_rpow_Ioi_iff {α x : ℝ} (hα : 0 < α) (hx : 0 < x)
    (f : ℝ → ℝ) :
    IntegrableOn f (Ioi 0) volume ↔
      IntegrableOn (fun u : ℝ ↦ α * x ^ α * u ^ (-α - 1) * f (x ^ α * u ^ (-α)))
        (Ioi 0) volume := by
  have hxα : 0 < x ^ α := Real.rpow_pos_of_pos hx α
  have hp : -α ≠ 0 := neg_ne_zero.mpr hα.ne'
  have h1 : IntegrableOn f (Ioi 0) volume ↔
      IntegrableOn (fun w : ℝ ↦ f (x ^ α * w)) (Ioi 0) volume := by
    simpa only [mul_zero] using (integrableOn_Ioi_comp_mul_left_iff f 0 hxα).symm
  have h2 : IntegrableOn (fun w : ℝ ↦ f (x ^ α * w)) (Ioi 0) volume ↔
      IntegrableOn (fun u : ℝ ↦ (α * u ^ (-α - 1)) * f (x ^ α * u ^ (-α)))
        (Ioi 0) volume := by
    have h := (MeasureTheory.integrableOn_Ioi_comp_rpow_iff
      (fun w : ℝ ↦ f (x ^ α * w)) hp).symm
    refine h.trans ?_
    simp only [smul_eq_mul, abs_neg, abs_of_pos hα]
  rw [h1, h2]
  constructor
  · intro hi
    refine IntegrableOn.congr_fun (hi.const_mul (x ^ α)) (fun u _ ↦ ?_) measurableSet_Ioi
    ring
  · intro hi
    refine IntegrableOn.congr_fun (hi.const_mul (x ^ α)⁻¹) (fun u _ ↦ ?_) measurableSet_Ioi
    rw [show α * x ^ α * u ^ (-α - 1) * f (x ^ α * u ^ (-α)) =
      x ^ α * (α * u ^ (-α - 1) * f (x ^ α * u ^ (-α))) by ring, inv_mul_cancel_left₀ hxα.ne']

private lemma integral_comp_inv_rpow_Ioi {α x : ℝ} (hα : 0 < α) (hx : 0 < x) (f : ℝ → ℝ) :
    ∫ t in Ioi (0 : ℝ), f t =
      ∫ u in Ioi (0 : ℝ), α * x ^ α * u ^ (-α - 1) * f (x ^ α * u ^ (-α)) := by
  have hxα : 0 < x ^ α := Real.rpow_pos_of_pos hx α
  have hp : -α ≠ 0 := neg_ne_zero.mpr hα.ne'
  have h1 := MeasureTheory.integral_comp_mul_left_Ioi f 0 hxα
  simp only [mul_zero, smul_eq_mul] at h1
  have h2 := MeasureTheory.integral_comp_rpow_Ioi (fun w : ℝ ↦ f (x ^ α * w)) hp
  simp only [smul_eq_mul, abs_neg, abs_of_pos hα] at h2
  have h3 : ∫ t in Ioi (0 : ℝ), f t = x ^ α * ∫ w in Ioi (0 : ℝ), f (x ^ α * w) := by
    rw [h1, mul_inv_cancel_left₀ hxα.ne']
  rw [h3, ← h2, ← integral_const_mul]
  refine setIntegral_congr_fun measurableSet_Ioi fun u _ ↦ by ring

private lemma div_atTop_tendsto_zero (μ : ℝ) :
    Tendsto (fun n : ℕ ↦ μ / (n : ℝ)) atTop (𝓝 0) :=
  tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop

/-- Asymptotic limit $\lim_{n \to \infty} a^{c + \mu / n} = a^c$ for $a > 0$ and
$c, \mu \in \mathbb{R}$. -/
lemma tendsto_const_rpow_div_nat {a : ℝ} (ha : 0 < a) (c μ : ℝ) :
    Tendsto (fun n : ℕ ↦ a ^ (c + μ / (n : ℝ))) atTop (𝓝 (a ^ c)) := by
  simpa only [add_zero] using
    tendsto_const_nhds.rpow (tendsto_const_nhds.add (div_atTop_tendsto_zero μ)) (Or.inl ha.ne')

/-- Asymptotic limit $\lim_{n \to \infty} \Gamma(c + \mu / n) = \Gamma(c)$ for $c > 0$ and
$\mu \in \mathbb{R}$. -/
lemma tendsto_gamma_add_div_nat {c : ℝ} (hc : 0 < c) (μ : ℝ) :
    Tendsto (fun n : ℕ ↦ Real.Gamma (c + μ / (n : ℝ))) atTop (𝓝 (Real.Gamma c)) := by
  have hcont : ContinuousAt Real.Gamma c :=
    (Real.differentiableAt_Gamma fun m h ↦ by linarith [Nat.cast_nonneg (α := ℝ) m]).continuousAt
  have harg : Tendsto (fun n : ℕ ↦ c + μ / (n : ℝ)) atTop (𝓝 c) := by
    simpa only [add_zero] using tendsto_const_nhds.add (div_atTop_tendsto_zero μ)
  exact hcont.tendsto.comp harg

private lemma scale_arg_inv_rpow {α x u : ℝ} (hα : 0 < α) (hx : 0 < x) (hu : 0 < u) :
    x * (x ^ α * u ^ (-α)) ^ (-1 / α) = u := by
  rw [Real.mul_rpow (Real.rpow_pos_of_pos hx α).le (Real.rpow_pos_of_pos hu (-α)).le,
    ← Real.rpow_mul hx.le, ← Real.rpow_mul hu.le]
  have h1 : α * (-1 / α) = -1 := by field_simp [hα.ne']
  have h2 : -α * (-1 / α) = 1 := by field_simp [hα.ne']
  rw [h1, h2, Real.rpow_neg_one, Real.rpow_one, ← mul_assoc, mul_inv_cancel₀ hx.ne', one_mul]

private lemma integrableOn_stableDensity_rpow_mul_exp {α x r lam : ℝ}
    (hα0 : 0 < α) (hα1 : α < 1) (hx : 0 < x) (hr : 0 ≤ r) (hlam : 0 ≤ lam) :
    IntegrableOn (fun t : ℝ ↦ stableDensity α t x * t ^ (r - 1) * Real.exp (-(lam * t)))
      (Ioi 0) volume := by
  rw [integrableOn_comp_inv_rpow_Ioi_iff hα0 hx]
  have hxα : 0 < x ^ α := Real.rpow_pos_of_pos hx α
  have hbase : IntegrableOn (fun u : ℝ ↦ u ^ (-(α * r)) * stableSubDensity (2 * α) 1 u)
      (Ioi 0) volume := by
    rcases hr.eq_or_lt with rfl | hrpos
    · simpa only [mul_zero, neg_zero, Real.rpow_zero, one_mul] using
        integrableOn_stableSubDensity (2 * α) 1
    · exact integrableOn_rpow_neg_mul_stableSubDensity (by linarith) (by linarith) one_pos
        (mul_pos hα0 hrpos)
  refine (hbase.const_mul (α * x ^ (α * r - 1))).mono' ?_ ?_
  · have hm : Measurable (fun u : ℝ ↦
        α * x ^ α * u ^ (-α - 1) *
          (stableDensity α (x ^ α * u ^ (-α)) x * (x ^ α * u ^ (-α)) ^ (r - 1) *
            Real.exp (-(lam * (x ^ α * u ^ (-α)))))) := by
      have hd : Measurable (fun u : ℝ ↦ stableDensity α (x ^ α * u ^ (-α)) x) :=
        (measurable_uncurry_stableDensity hα0 hα1).comp
          ((measurable_const.mul (measurable_id.pow_const (-α))).prodMk measurable_const)
      refine ((measurable_const.mul (measurable_id.pow_const (-α - 1))).mul
        ((hd.mul ((measurable_const.mul (measurable_id.pow_const (-α))).pow_const (r - 1))).mul
          (Real.measurable_exp.comp
            ((measurable_const.mul (measurable_const.mul
              (measurable_id.pow_const (-α)))).neg))))
    exact hm.aestronglyMeasurable
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
    have hu0 : 0 < u := mem_Ioi.mp hu
    have ht0 : 0 < x ^ α * u ^ (-α) := mul_pos hxα (Real.rpow_pos_of_pos hu0 _)
    have hnn : 0 ≤ α * x ^ α * u ^ (-α - 1) *
        (stableDensity α (x ^ α * u ^ (-α)) x * (x ^ α * u ^ (-α)) ^ (r - 1) *
          Real.exp (-(lam * (x ^ α * u ^ (-α))))) :=
      mul_nonneg (mul_nonneg (mul_nonneg hα0.le hxα.le) (Real.rpow_nonneg hu0.le _))
        (mul_nonneg (mul_nonneg (stableDensity_nonneg _ _ _) (Real.rpow_nonneg ht0.le _))
          (Real.exp_pos _).le)
    rw [Real.norm_of_nonneg hnn, stableDensity_scale hα0 hα1 ht0 x,
      scale_arg_inv_rpow hα0 hx hu0, stableDensity_def]
    have hpow_t : (x ^ α * u ^ (-α)) ^ (-1 / α) * (x ^ α * u ^ (-α)) ^ (r - 1) =
        x ^ (α * r - α - 1) * u ^ (1 - α * r + α) := by
      rw [← Real.rpow_add ht0, Real.mul_rpow hxα.le (Real.rpow_pos_of_pos hu0 _).le,
        ← Real.rpow_mul hx.le, ← Real.rpow_mul hu0.le]
      congr 2 <;> [field_simp [hα0.ne']; field_simp [hα0.ne']] <;> ring
    have hexp_le : Real.exp (-(lam * (x ^ α * u ^ (-α)))) ≤ 1 :=
      Real.exp_le_one_iff.mpr (neg_nonpos.mpr (mul_nonneg hlam ht0.le))
    have hbound_eq : α * x ^ α * u ^ (-α - 1) *
        (stableSubDensity (2 * α) 1 u * (x ^ (α * r - α - 1) * u ^ (1 - α * r + α))) =
        α * x ^ (α * r - 1) * (u ^ (-(α * r)) * stableSubDensity (2 * α) 1 u) := by
      have hxpow : x ^ α * x ^ (α * r - α - 1) = x ^ (α * r - 1) := by
        rw [← Real.rpow_add hx]; congr 1; ring
      have hupow : u ^ (-α - 1) * u ^ (1 - α * r + α) = u ^ (-(α * r)) := by
        rw [← Real.rpow_add hu0]; congr 1; ring
      calc α * x ^ α * u ^ (-α - 1) *
            (stableSubDensity (2 * α) 1 u * (x ^ (α * r - α - 1) * u ^ (1 - α * r + α)))
        _ = α * (x ^ α * x ^ (α * r - α - 1)) *
              ((u ^ (-α - 1) * u ^ (1 - α * r + α)) * stableSubDensity (2 * α) 1 u) := by ring
        _ = _ := by rw [hxpow, hupow]
    calc α * x ^ α * u ^ (-α - 1) *
          (stableSubDensity (2 * α) 1 u * (x ^ α * u ^ (-α)) ^ (-1 / α) *
            (x ^ α * u ^ (-α)) ^ (r - 1) * Real.exp (-(lam * (x ^ α * u ^ (-α)))))
      _ = α * x ^ α * u ^ (-α - 1) *
            (stableSubDensity (2 * α) 1 u *
              ((x ^ α * u ^ (-α)) ^ (-1 / α) * (x ^ α * u ^ (-α)) ^ (r - 1))) *
            Real.exp (-(lam * (x ^ α * u ^ (-α)))) := by ring
      _ = α * x ^ α * u ^ (-α - 1) *
            (stableSubDensity (2 * α) 1 u * (x ^ (α * r - α - 1) * u ^ (1 - α * r + α))) *
            Real.exp (-(lam * (x ^ α * u ^ (-α)))) := by rw [hpow_t]
      _ ≤ α * x ^ α * u ^ (-α - 1) *
            (stableSubDensity (2 * α) 1 u * (x ^ (α * r - α - 1) * u ^ (1 - α * r + α))) * 1 :=
          mul_le_mul_of_nonneg_left hexp_le
            (mul_nonneg (mul_nonneg (mul_nonneg hα0.le hxα.le) (Real.rpow_nonneg hu0.le _))
              (mul_nonneg (stableSubDensity_nonneg _ _ _)
                (mul_nonneg (Real.rpow_nonneg hx.le _) (Real.rpow_nonneg hu0.le _))))
      _ = α * x ^ (α * r - 1) * (u ^ (-(α * r)) * stableSubDensity (2 * α) 1 u) := by
          rw [mul_one, hbound_eq]

/-- Dominated convergence limit for the power-weighted family
$t \mapsto f(t)\,t^{\mu / (n + 1) - 1}$ on $(0, \infty)$ as $n \to \infty$, assuming $\mu > 0$,
nonnegativity on $(0, \infty)$, endpoint integrability at $t^{-1}$ and $t^{\mu - 1}$, and
measurability of each approximant. -/
lemma integrableOn_dominated_rpow_family {f : ℝ → ℝ} {μ : ℝ} (hμ : 0 < μ)
    (hf_nn : ∀ t ∈ Ioi (0 : ℝ), 0 ≤ f t)
    (hf0 : IntegrableOn (fun t : ℝ ↦ f t * t ^ ((0 : ℝ) - 1)) (Ioi 0) volume)
    (hfμ : IntegrableOn (fun t : ℝ ↦ f t * t ^ (μ - 1)) (Ioi 0) volume)
    (hmeas : ∀ n : ℕ,
      AEStronglyMeasurable (fun t : ℝ ↦ f t * t ^ (μ / ((n + 1 : ℕ) : ℝ) - 1))
        (volume.restrict (Ioi 0))) :
    Tendsto
      (fun n : ℕ ↦ ∫ t in Ioi (0 : ℝ), f t * t ^ (μ / ((n + 1 : ℕ) : ℝ) - 1))
      atTop (𝓝 (∫ t in Ioi (0 : ℝ), f t * t⁻¹)) := by
  have hbound : IntegrableOn (fun t : ℝ ↦ f t * t ^ ((0 : ℝ) - 1) + f t * t ^ (μ - 1))
      (Ioi 0) volume := hf0.add hfμ
  have hlim_eq : ∫ t in Ioi (0 : ℝ), f t * t⁻¹ =
      ∫ t in Ioi (0 : ℝ), f t * t ^ ((0 : ℝ) - 1) := by
    refine setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ ?_
    rw [zero_sub, Real.rpow_neg_one]
  rw [hlim_eq]
  refine tendsto_integral_of_dominated_convergence _ hmeas hbound (fun n ↦ ?_) ?_
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    have ht0 : 0 < t := mem_Ioi.mp ht
    have hnpos : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := by positivity
    have hnn : 0 ≤ f t * t ^ (μ / ((n + 1 : ℕ) : ℝ) - 1) :=
      mul_nonneg (hf_nn t ht) (Real.rpow_nonneg ht0.le _)
    rw [Real.norm_of_nonneg hnn]
    rcases le_or_gt t 1 with ht1 | ht1
    · have hle : t ^ (μ / ((n + 1 : ℕ) : ℝ) - 1) ≤ t ^ ((0 : ℝ) - 1) :=
        Real.rpow_le_rpow_of_exponent_ge ht0 ht1 (by linarith [div_pos hμ hnpos])
      have h1 : f t * t ^ (μ / ((n + 1 : ℕ) : ℝ) - 1) ≤ f t * t ^ ((0 : ℝ) - 1) :=
        mul_le_mul_of_nonneg_left hle (hf_nn t ht)
      have h2 : 0 ≤ f t * t ^ (μ - 1) := mul_nonneg (hf_nn t ht) (Real.rpow_nonneg ht0.le _)
      linarith
    · have hdiv_le : μ / ((n + 1 : ℕ) : ℝ) ≤ μ :=
        div_le_self hμ.le (by exact_mod_cast Nat.succ_pos n)
      have hle : t ^ (μ / ((n + 1 : ℕ) : ℝ) - 1) ≤ t ^ (μ - 1) :=
        Real.rpow_le_rpow_of_exponent_le ht1.le (by linarith)
      have hlin : f t * t ^ (μ / ((n + 1 : ℕ) : ℝ) - 1) ≤ f t * t ^ (μ - 1) :=
        mul_le_mul_of_nonneg_left hle (hf_nn t ht)
      have h2 : 0 ≤ f t * t ^ ((0 : ℝ) - 1) :=
        mul_nonneg (hf_nn t ht) (Real.rpow_nonneg ht0.le _)
      exact le_add_of_nonneg_of_le h2 hlin
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    have ht0 : 0 < t := mem_Ioi.mp ht
    have hexp : Tendsto (fun n : ℕ ↦ μ / ((n + 1 : ℕ) : ℝ) - 1) atTop (𝓝 ((0 : ℝ) - 1)) :=
      ((div_atTop_tendsto_zero μ).comp (tendsto_add_atTop_nat 1)).sub tendsto_const_nhds
    have hpow : Tendsto (fun n : ℕ ↦ t ^ (μ / ((n + 1 : ℕ) : ℝ) - 1)) atTop
        (𝓝 (t ^ ((0 : ℝ) - 1))) :=
      tendsto_const_nhds.rpow hexp (Or.inl ht0.ne')
    exact tendsto_const_nhds.mul hpow

/-! ### Section 3: Gamma-Mixture Limit Proof -/

/-- Gamma-prior mixture density $m_\alpha(x \mid \mu, \lambda) =
\int_0^\infty f_\alpha(x \mid t)\,dG(t \mid \mu, \lambda)$ (`eq:marginaldensity`), mixing the
scale parameter $t$ of the one-sided $\alpha$-stable density against `gammaMeasure μ lam`. -/
noncomputable def stableGammaMixtureDensity (α μ lam x : ℝ) : ℝ :=
  ∫ t in Ioi (0 : ℝ), stableDensity α t x ∂gammaMeasure μ lam

/-- Definitional unfolding of `stableGammaMixtureDensity`. -/
lemma stableGammaMixtureDensity_def (α μ lam x : ℝ) :
    stableGammaMixtureDensity α μ lam x =
      ∫ t in Ioi (0 : ℝ), stableDensity α t x ∂gammaMeasure μ lam := rfl

/-- Nonnegativity of `stableGammaMixtureDensity` on $\mathbb{R}$. -/
lemma stableGammaMixtureDensity_nonneg (α μ lam x : ℝ) :
    0 ≤ stableGammaMixtureDensity α μ lam x :=
  setIntegral_nonneg measurableSet_Ioi fun t _ ↦ stableDensity_nonneg α t x

/-- Vanishing of `stableGammaMixtureDensity` for $x \le 0$ when $0 < \alpha < 1$. -/
lemma stableGammaMixtureDensity_of_nonpos {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    (μ lam : ℝ) {x : ℝ} (hx : x ≤ 0) :
    stableGammaMixtureDensity α μ lam x = 0 := by
  rw [stableGammaMixtureDensity_def]
  exact setIntegral_eq_zero_of_forall_eq_zero fun t _ ↦
    stableDensity_of_nonpos_right hα0 hα1 t hx

/-- Explicit Gamma-density formula (`eq:marginaldensity`, first form): for $\mu > 0$ and
$\lambda > 0$,
$$m_\alpha(x \mid \mu, \lambda) = \frac{\lambda^\mu}{\Gamma(\mu)}
\int_0^\infty f_\alpha(x \mid t)\,t^{\mu - 1} e^{-\lambda t}\,dt.$$ -/
theorem stableGammaMixtureDensity_eq_integral {α μ lam x : ℝ} (hμ : 0 < μ) (hlam : 0 < lam) :
    stableGammaMixtureDensity α μ lam x =
      (lam ^ μ / Real.Gamma μ) *
        ∫ t in Ioi (0 : ℝ), stableDensity α t x * t ^ (μ - 1) * Real.exp (-(lam * t)) :=
  setIntegral_gammaMeasure_Ioi_eq hμ hlam (fun t ↦ stableDensity α t x)

/-- Explicit Gamma-density formula (`eq:marginaldensity`, $\Gamma(\mu + 1)$ form): for $\mu > 0$
and $\lambda > 0$,
$$m_\alpha(x \mid \mu, \lambda) =
\frac{\mu \lambda^\mu}{\Gamma(\mu + 1)} \int_0^\infty f_\alpha(x \mid t)\,t^{\mu - 1}
e^{-\lambda t}\,dt.$$ -/
theorem stableGammaMixtureDensity_eq_mul_div_gamma_add_one {α μ lam x : ℝ}
    (hμ : 0 < μ) (hlam : 0 < lam) :
    stableGammaMixtureDensity α μ lam x =
      (μ * lam ^ μ / Real.Gamma (μ + 1)) *
        ∫ t in Ioi (0 : ℝ), stableDensity α t x * t ^ (μ - 1) * Real.exp (-(lam * t)) :=
  setIntegral_gammaMeasure_Ioi_eq_add_one hμ hlam (fun t ↦ stableDensity α t x)

/-- Cumulative distribution / marginal density relation (`eq:marginaldensity`, Section 3):
for $0 < \alpha < 1$, $\mu > 0$, $\lambda > 0$, and $x \ge 0$,
$$M_\alpha(x \mid \mu, \lambda) = \int_0^x m_\alpha(u \mid \mu, \lambda)\,du.$$ -/
theorem stableGammaMixtureCDF_eq_integral_density {α μ lam x : ℝ}
    (hα0 : 0 < α) (hα1 : α < 1) (hμ : 0 < μ) (hlam : 0 < lam) (hx : 0 ≤ x) :
    stableGammaMixtureCDF α μ lam x =
      ∫ u in Ioc (0 : ℝ) x, stableGammaMixtureDensity α μ lam u := by
  let w : ℝ → ℝ := fun t ↦ t ^ (μ - 1) * Real.exp (-(lam * t))
  have hw_nn : ∀ t ∈ Ioi (0 : ℝ), 0 ≤ w t := fun t ht ↦
    mul_nonneg (Real.rpow_nonneg (mem_Ioi.mp ht).le _) (Real.exp_pos _).le
  have hw_int : IntegrableOn w (Ioi 0) volume := by
    have hsc : IntegrableOn (fun t : ℝ ↦ Real.exp (-(lam * t)) * (lam * t) ^ (μ - 1))
        (Ioi 0) volume :=
      (integrableOn_Ioi_comp_mul_left_iff
        (fun v : ℝ ↦ Real.exp (-v) * v ^ (μ - 1)) 0 hlam).mpr
        (by simpa only [mul_zero] using Real.GammaIntegral_convergent hμ)
    refine IntegrableOn.congr_fun (hsc.const_mul (lam ^ (μ - 1))⁻¹)
      (fun t ht ↦ ?_) measurableSet_Ioi
    have ht0 : 0 < t := mem_Ioi.mp ht
    rw [Real.mul_rpow hlam.le ht0.le]
    have hne : lam ^ (μ - 1) ≠ 0 := (Real.rpow_pos_of_pos hlam _).ne'
    dsimp [w]; field_simp [hne]
  have hmeas_ker : Measurable (fun p : ℝ × ℝ ↦
      ENNReal.ofReal (stableDensity α p.2 p.1 * w p.2)) :=
    (((measurable_uncurry_stableDensity hα0 hα1).comp measurable_swap).mul
      ((measurable_snd.pow_const (μ - 1)).mul
        (Real.measurable_exp.comp (measurable_const.mul measurable_snd).neg))).ennreal_ofReal
  have hswap : ∫⁻ u in Ioc (0 : ℝ) x, ∫⁻ t in Ioi (0 : ℝ),
        ENNReal.ofReal (stableDensity α t u * w t) =
      ∫⁻ t in Ioi (0 : ℝ), ∫⁻ u in Ioc (0 : ℝ) x,
        ENNReal.ofReal (stableDensity α t u * w t) :=
    lintegral_lintegral_swap hmeas_ker.aemeasurable
  have hinner_t : ∀ t ∈ Ioi (0 : ℝ),
      (∫⁻ u in Ioc (0 : ℝ) x, ENNReal.ofReal (stableDensity α t u * w t)) =
        ENNReal.ofReal (stableCDF α t x * w t) := fun t ht ↦ by
    have ht0 : 0 < t := mem_Ioi.mp ht
    have hcongr : ∀ u ∈ Ioc (0 : ℝ) x,
        ENNReal.ofReal (stableDensity α t u * w t) =
          ENNReal.ofReal (stableDensity α t u) * ENNReal.ofReal (w t) := fun u _ ↦
      ENNReal.ofReal_mul (stableDensity_nonneg α t u)
    rw [setLIntegral_congr_fun measurableSet_Ioc hcongr, lintegral_mul_const _
      ((measurable_stableDensity α t).ennreal_ofReal),
      ← ofReal_integral_eq_lintegral_ofReal
        ((integrableOn_stableDensity α t).mono_set (@Ioc_subset_Ioi_self ℝ _ x 0))
        (ae_restrict_of_forall_mem measurableSet_Ioc fun u _ ↦ stableDensity_nonneg α t u),
      ← stableCDF_eq_Ioc hα0 hα1 t hx,
      ← ENNReal.ofReal_mul (stableCDF_nonneg α t x)]
  have hint_cdf_t : IntegrableOn (fun t : ℝ ↦ stableCDF α t x * w t) (Ioi 0) volume := by
    have hmeas_cdf : Measurable (fun t : ℝ ↦ stableCDF α t x) := by
      have heq : (fun t : ℝ ↦ stableCDF α t x) =
          fun t : ℝ ↦ ∫ u in Ioc (0 : ℝ) x, Function.uncurry (stableDensity α) (t, u) := by
        ext t; rw [stableCDF_eq_Ioc hα0 hα1 t hx]
        simp only [Function.uncurry_apply_pair]
      rw [heq]
      exact ((measurable_uncurry_stableDensity hα0 hα1).stronglyMeasurable
        |>.integral_prod_right' (ν := volume.restrict (Ioc 0 x))).measurable
    refine hw_int.mono' (hmeas_cdf.mul
      ((measurable_id.pow_const (μ - 1)).mul
        (Real.measurable_exp.comp
          (measurable_const.mul measurable_id).neg))).aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    rw [Real.norm_of_nonneg (mul_nonneg (stableCDF_nonneg α t x) (hw_nn t ht))]
    exact mul_le_of_le_one_left (hw_nn t ht) (stableCDF_le_one hα0 hα1 (mem_Ioi.mp ht) x)
  have hdouble_lt_top : (∫⁻ u in Ioc (0 : ℝ) x, ∫⁻ t in Ioi (0 : ℝ),
      ENNReal.ofReal (stableDensity α t u * w t)) < ⊤ := by
    rw [hswap, setLIntegral_congr_fun measurableSet_Ioi hinner_t,
      ← ofReal_integral_eq_lintegral_ofReal hint_cdf_t
        (ae_restrict_of_forall_mem measurableSet_Ioi fun t ht ↦
          mul_nonneg (stableCDF_nonneg α t x) (hw_nn t ht))]
    exact ENNReal.ofReal_lt_top
  have hae_fin : ∀ᵐ u ∂(volume.restrict (Ioc (0 : ℝ) x)),
      (∫⁻ t in Ioi (0 : ℝ), ENNReal.ofReal (stableDensity α t u * w t)) < ⊤ :=
    ae_lt_top (Measurable.lintegral_prod_right' hmeas_ker) hdouble_lt_top.ne
  have hcongr_u_lint : ∀ᵐ u ∂(volume.restrict (Ioc (0 : ℝ) x)),
      ENNReal.ofReal (stableGammaMixtureDensity α μ lam u) =
        ENNReal.ofReal (lam ^ μ / Real.Gamma μ) *
          ∫⁻ t in Ioi (0 : ℝ), ENNReal.ofReal (stableDensity α t u * w t) := by
    filter_upwards [hae_fin] with u hu_fin
    rw [stableGammaMixtureDensity_eq_integral hμ hlam, ENNReal.ofReal_mul (by positivity)]
    congr 1
    have hint_u : IntegrableOn (fun t : ℝ ↦ stableDensity α t u * w t) (Ioi 0) volume := by
      refine ⟨(((measurable_uncurry_stableDensity hα0 hα1).comp
        (measurable_id.prodMk measurable_const)).mul
        ((measurable_id.pow_const (μ - 1)).mul
          (Real.measurable_exp.comp
            (measurable_const.mul measurable_id).neg))).aestronglyMeasurable, ?_⟩
      rw [HasFiniteIntegral]
      have hsame : ∫⁻ t in Ioi (0 : ℝ), ‖stableDensity α t u * w t‖ₑ =
          ∫⁻ t in Ioi (0 : ℝ), ENNReal.ofReal (stableDensity α t u * w t) :=
        setLIntegral_congr_fun measurableSet_Ioi fun t ht ↦
          Real.eNorm_eq_ofReal (mul_nonneg (stableDensity_nonneg α t u) (hw_nn t ht))
      rwa [hsame]
    have hlin := ofReal_integral_eq_lintegral_ofReal hint_u
      (ae_restrict_of_forall_mem measurableSet_Ioi fun t ht ↦
        mul_nonneg (stableDensity_nonneg α t u) (hw_nn t ht))
    simpa only [w, mul_assoc] using hlin
  have hdens_int : IntegrableOn (stableGammaMixtureDensity α μ lam) (Ioc (0 : ℝ) x) volume := by
    have hmeas_dens : Measurable (stableGammaMixtureDensity α μ lam) := by
      have heq : stableGammaMixtureDensity α μ lam = fun u : ℝ ↦
          (lam ^ μ / Real.Gamma μ) * ∫ t in Ioi (0 : ℝ), stableDensity α t u * w t := by
        ext u; simpa only [w, mul_assoc] using stableGammaMixtureDensity_eq_integral hμ hlam
      rw [heq]
      have hker_s : StronglyMeasurable (fun p : ℝ × ℝ ↦ stableDensity α p.2 p.1 * w p.2) :=
        (((measurable_uncurry_stableDensity hα0 hα1).comp measurable_swap).mul
          ((measurable_snd.pow_const (μ - 1)).mul
            (Real.measurable_exp.comp
              (measurable_const.mul measurable_snd).neg))).stronglyMeasurable
      exact measurable_const.mul
        (hker_s.integral_prod_right' (ν := volume.restrict (Ioi 0))).measurable
    refine ⟨hmeas_dens.aestronglyMeasurable, ?_⟩
    rw [HasFiniteIntegral]
    have hcongr_u : ∀ᵐ u ∂(volume.restrict (Ioc (0 : ℝ) x)),
        ‖stableGammaMixtureDensity α μ lam u‖ₑ =
          ENNReal.ofReal (lam ^ μ / Real.Gamma μ) *
            ∫⁻ t in Ioi (0 : ℝ), ENNReal.ofReal (stableDensity α t u * w t) := by
      filter_upwards [hcongr_u_lint] with u hu
      rw [Real.eNorm_eq_ofReal (stableGammaMixtureDensity_nonneg α μ lam u), hu]
    rw [lintegral_congr_ae hcongr_u,
      lintegral_const_mul _ (Measurable.lintegral_prod_right' hmeas_ker)]
    exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top hdouble_lt_top
  have hlint_rhs : ENNReal.ofReal (∫ u in Ioc (0 : ℝ) x, stableGammaMixtureDensity α μ lam u) =
      ENNReal.ofReal (lam ^ μ / Real.Gamma μ) *
        ∫⁻ u in Ioc (0 : ℝ) x, ∫⁻ t in Ioi (0 : ℝ), ENNReal.ofReal (stableDensity α t u * w t) := by
    rw [ofReal_integral_eq_lintegral_ofReal hdens_int
        (ae_restrict_of_forall_mem measurableSet_Ioc fun u _ ↦
          stableGammaMixtureDensity_nonneg α μ lam u),
      lintegral_congr_ae hcongr_u_lint,
      lintegral_const_mul _ (Measurable.lintegral_prod_right' hmeas_ker)]
  have hlint_lhs : ENNReal.ofReal (stableGammaMixtureCDF α μ lam x) =
      ENNReal.ofReal (lam ^ μ / Real.Gamma μ) *
        ∫⁻ t in Ioi (0 : ℝ), ∫⁻ u in Ioc (0 : ℝ) x, ENNReal.ofReal (stableDensity α t u * w t) := by
    have hcdf_eq : stableGammaMixtureCDF α μ lam x =
        (lam ^ μ / Real.Gamma μ) * ∫ t in Ioi (0 : ℝ), stableCDF α t x * w t := by
      rw [stableGammaMixtureCDF_def, stableMixtureCDF_def, setIntegral_gammaMeasure_Ioi_eq hμ hlam]
      congr 1
      refine setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ ?_
      dsimp [w]; ring
    rw [hcdf_eq, ENNReal.ofReal_mul (by positivity),
      ofReal_integral_eq_lintegral_ofReal hint_cdf_t
        (ae_restrict_of_forall_mem measurableSet_Ioi fun t ht ↦
          mul_nonneg (stableCDF_nonneg α t x) (hw_nn t ht)),
      setLIntegral_congr_fun measurableSet_Ioi hinner_t]
  have heq_enn : ENNReal.ofReal (stableGammaMixtureCDF α μ lam x) =
      ENNReal.ofReal (∫ u in Ioc (0 : ℝ) x, stableGammaMixtureDensity α μ lam u) := by
    rw [hlint_lhs, ← hswap, ← hlint_rhs]
  exact (ENNReal.ofReal_eq_ofReal_iff
    (by
      rw [stableGammaMixtureCDF_def, stableMixtureCDF_def, setIntegral_gammaMeasure_Ioi_eq hμ hlam]
      exact mul_nonneg (by positivity)
        (setIntegral_nonneg measurableSet_Ioi fun t ht ↦
          mul_nonneg (mul_nonneg (stableCDF_nonneg α t x) (Real.rpow_nonneg (mem_Ioi.mp ht).le _))
            (Real.exp_pos _).le))
    (setIntegral_nonneg measurableSet_Ioc fun u _ ↦
      stableGammaMixtureDensity_nonneg α μ lam u)).mp heq_enn

private lemma lintegral_exp_neg_mul_mul_stableGammaMixtureDensity {α μ lam s : ℝ}
    (hα0 : 0 < α) (hα1 : α < 1) (hμ : 0 < μ) (hlam : 0 < lam) (hs : 0 < s) :
    ∫⁻ x in Ioi (0 : ℝ),
        ENNReal.ofReal (Real.exp (-(s * x)) * (x * stableGammaMixtureDensity α μ lam x)) =
      ENNReal.ofReal (lam ^ μ * μ * α * (s ^ (α - 1) / (lam + s ^ α) ^ (μ + 1))) := by
  have hmeas2 : Measurable (fun p : ℝ × ℝ ↦
      ENNReal.ofReal (Real.exp (-(s * p.1)) * p.1 * stableDensity α p.2 p.1 *
        (lam ^ μ / Real.Gamma μ * p.2 ^ (μ - 1) * Real.exp (-(lam * p.2))))) := by
    refine Measurable.ennreal_ofReal ?_
    have hdens : Measurable (fun p : ℝ × ℝ ↦ stableDensity α p.2 p.1) :=
      (measurable_uncurry_stableDensity hα0 hα1).comp measurable_swap
    exact (((Real.measurable_exp.comp (measurable_const.mul measurable_fst).neg).mul
      measurable_fst).mul hdens).mul
      ((measurable_const.mul (measurable_snd.pow_const (μ - 1))).mul
        (Real.measurable_exp.comp (measurable_const.mul measurable_snd).neg))
  have hstep_x : ∀ x ∈ Ioi (0 : ℝ),
      ENNReal.ofReal (Real.exp (-(s * x)) * (x * stableGammaMixtureDensity α μ lam x)) =
      ∫⁻ t in Ioi (0 : ℝ), ENNReal.ofReal (Real.exp (-(s * x)) * x * stableDensity α t x *
        (lam ^ μ / Real.Gamma μ * t ^ (μ - 1) * Real.exp (-(lam * t)))) := by
    intro x hx
    have hx0 : 0 < x := mem_Ioi.mp hx
    have hint_t : IntegrableOn
        (fun t : ℝ ↦ stableDensity α t x * t ^ (μ - 1) * Real.exp (-(lam * t))) (Ioi 0) volume :=
      integrableOn_stableDensity_rpow_mul_exp hα0 hα1 hx0 hμ.le hlam.le
    have hpull : Real.exp (-(s * x)) * (x * stableGammaMixtureDensity α μ lam x) =
        ∫ t in Ioi (0 : ℝ), Real.exp (-(s * x)) * x * stableDensity α t x *
          (lam ^ μ / Real.Gamma μ * t ^ (μ - 1) * Real.exp (-(lam * t))) := by
      rw [stableGammaMixtureDensity_eq_integral hμ hlam, ← integral_const_mul,
        ← integral_const_mul, ← integral_const_mul]
      refine setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ by ring
    have hint_xt : IntegrableOn (fun t : ℝ ↦ Real.exp (-(s * x)) * x * stableDensity α t x *
        (lam ^ μ / Real.Gamma μ * t ^ (μ - 1) * Real.exp (-(lam * t)))) (Ioi 0) volume :=
      IntegrableOn.congr_fun
        (hint_t.const_mul (Real.exp (-(s * x)) * x * (lam ^ μ / Real.Gamma μ)))
        (fun t _ ↦ by ring) measurableSet_Ioi
    rw [hpull, ofReal_integral_eq_lintegral_ofReal hint_xt
      (ae_restrict_of_forall_mem measurableSet_Ioi fun t ht ↦
        mul_nonneg (mul_nonneg (mul_nonneg (Real.exp_pos _).le hx0.le)
          (stableDensity_nonneg _ _ _))
          (mul_nonneg (mul_nonneg (div_nonneg (Real.rpow_nonneg hlam.le _)
            (Real.Gamma_pos_of_pos hμ).le) (Real.rpow_nonneg (mem_Ioi.mp ht).le _))
            (Real.exp_pos _).le))]
  rw [setLIntegral_congr_fun measurableSet_Ioi hstep_x,
    lintegral_lintegral_swap hmeas2.aemeasurable]
  have hinner_t : ∀ t ∈ Ioi (0 : ℝ),
      ∫⁻ x in Ioi (0 : ℝ), ENNReal.ofReal (Real.exp (-(s * x)) * x * stableDensity α t x *
        (lam ^ μ / Real.Gamma μ * t ^ (μ - 1) * Real.exp (-(lam * t)))) =
      ENNReal.ofReal (α * s ^ (α - 1) * (lam ^ μ / Real.Gamma μ) *
        (t ^ ((μ + 1) - 1) * Real.exp (-((lam + s ^ α) * t)))) := by
    intro t ht
    have ht0 : 0 < t := mem_Ioi.mp ht
    have hint_x : IntegrableOn (fun x : ℝ ↦ Real.exp (-(s * x)) * x * stableDensity α t x *
        (lam ^ μ / Real.Gamma μ * t ^ (μ - 1) * Real.exp (-(lam * t)))) (Ioi 0) volume := by
      have h0 := integrableOn_exp_neg_mul_mul_stableSubDensity (α := α) (t := t) hs
      refine IntegrableOn.congr_fun (h0.mul_const (lam ^ μ / Real.Gamma μ * t ^ (μ - 1) *
        Real.exp (-(lam * t)))) (fun x _ ↦ ?_) measurableSet_Ioi
      rw [stableDensity_def]; ring
    rw [← ofReal_integral_eq_lintegral_ofReal hint_x
      (ae_restrict_of_forall_mem measurableSet_Ioi fun x hx ↦
        mul_nonneg (mul_nonneg (mul_nonneg (Real.exp_pos _).le (mem_Ioi.mp hx).le)
          (stableDensity_nonneg _ _ _))
          (mul_nonneg (mul_nonneg (div_nonneg (Real.rpow_nonneg hlam.le _)
            (Real.Gamma_pos_of_pos hμ).le) (Real.rpow_nonneg ht0.le _))
            (Real.exp_pos _).le))]
    have hfactor : ∫ x in Ioi (0 : ℝ), Real.exp (-(s * x)) * x * stableDensity α t x *
        (lam ^ μ / Real.Gamma μ * t ^ (μ - 1) * Real.exp (-(lam * t))) =
        (∫ x in Ioi (0 : ℝ), Real.exp (-(s * x)) * (x * stableSubDensity (2 * α) t x)) *
          (lam ^ μ / Real.Gamma μ * t ^ (μ - 1) * Real.exp (-(lam * t))) := by
      rw [← integral_mul_const]
      refine setIntegral_congr_fun measurableSet_Ioi fun x _ ↦ ?_
      rw [stableDensity_def]; ring
    rw [hfactor, laplace_mul_stableSubDensity hα0 hα1 ht0 hs]
    congr 1
    have hpow : t * t ^ (μ - 1) = t ^ ((μ + 1) - 1) := by
      rw [add_sub_cancel_right, ← Real.rpow_one_add' ht0.le (by linarith)]
      congr 1; ring
    have hexp : Real.exp (-(t * s ^ α)) * Real.exp (-(lam * t)) =
        Real.exp (-((lam + s ^ α) * t)) := by
      rw [← Real.exp_add]; congr 1; ring
    calc α * t * s ^ (α - 1) * Real.exp (-(t * s ^ α)) *
          (lam ^ μ / Real.Gamma μ * t ^ (μ - 1) * Real.exp (-(lam * t)))
      _ = α * s ^ (α - 1) * (lam ^ μ / Real.Gamma μ) *
            ((t * t ^ (μ - 1)) * (Real.exp (-(t * s ^ α)) * Real.exp (-(lam * t)))) := by ring
      _ = _ := by rw [hpow, hexp]
  rw [setLIntegral_congr_fun measurableSet_Ioi hinner_t]
  have hrate : 0 < lam + s ^ α := add_pos hlam (Real.rpow_pos_of_pos hs α)
  have houter_int : IntegrableOn (fun t : ℝ ↦ α * s ^ (α - 1) * (lam ^ μ / Real.Gamma μ) *
      (t ^ ((μ + 1) - 1) * Real.exp (-((lam + s ^ α) * t)))) (Ioi 0) volume := by
    have hsc : IntegrableOn
        (fun t : ℝ ↦ Real.exp (-((lam + s ^ α) * t)) * ((lam + s ^ α) * t) ^ ((μ + 1) - 1))
        (Ioi 0) volume :=
      (integrableOn_Ioi_comp_mul_left_iff
        (fun w : ℝ ↦ Real.exp (-w) * w ^ ((μ + 1) - 1)) 0 hrate).mpr
        (by simpa only [mul_zero] using Real.GammaIntegral_convergent (by linarith : 0 < μ + 1))
    have hbase : IntegrableOn (fun t : ℝ ↦ t ^ ((μ + 1) - 1) * Real.exp (-((lam + s ^ α) * t)))
        (Ioi 0) volume := by
      refine IntegrableOn.congr_fun (hsc.const_mul ((lam + s ^ α) ^ μ)⁻¹)
        (fun t ht ↦ ?_) measurableSet_Ioi
      have ht0 : 0 < t := mem_Ioi.mp ht
      rw [add_sub_cancel_right, Real.mul_rpow hrate.le ht0.le]
      have hne : (lam + s ^ α) ^ μ ≠ 0 := (Real.rpow_pos_of_pos hrate μ).ne'
      field_simp [hne]
    exact hbase.const_mul _
  rw [← ofReal_integral_eq_lintegral_ofReal houter_int
    (ae_restrict_of_forall_mem measurableSet_Ioi fun t ht ↦
      mul_nonneg (mul_nonneg (mul_nonneg hα0.le (Real.rpow_nonneg hs.le _))
        (div_nonneg (Real.rpow_nonneg hlam.le _) (Real.Gamma_pos_of_pos hμ).le))
        (mul_nonneg (Real.rpow_nonneg (mem_Ioi.mp ht).le _) (Real.exp_pos _).le)),
    integral_const_mul, Real.integral_rpow_mul_exp_neg_mul_Ioi (by linarith : 0 < μ + 1) hrate]
  congr 1
  rw [Real.Gamma_add_one hμ.ne', one_div, Real.inv_rpow hrate.le]
  have hΓne : Real.Gamma μ ≠ 0 := (Real.Gamma_pos_of_pos hμ).ne'
  field_simp [hΓne]

/-- Exponential-weighted integrability of $x\,m_\alpha(x \mid \mu, \lambda)$ on $(0, \infty)$
for $0 < \alpha < 1$, $\mu > 0$, $\lambda > 0$, and $s > 0$. -/
theorem integrableOn_exp_neg_mul_mul_stableGammaMixtureDensity {α μ lam s : ℝ}
    (hα0 : 0 < α) (hα1 : α < 1) (hμ : 0 < μ) (hlam : 0 < lam) (hs : 0 < s) :
    IntegrableOn (fun x : ℝ ↦ Real.exp (-(s * x)) * (x * stableGammaMixtureDensity α μ lam x))
      (Ioi 0) volume := by
  have hm : AEStronglyMeasurable
      (fun x : ℝ ↦ Real.exp (-(s * x)) * (x * stableGammaMixtureDensity α μ lam x))
      (volume.restrict (Ioi 0)) := by
    have hdens : Measurable (fun x : ℝ ↦ stableGammaMixtureDensity α μ lam x) := by
      have heq : (fun x : ℝ ↦ stableGammaMixtureDensity α μ lam x) = fun x : ℝ ↦
          (lam ^ μ / Real.Gamma μ) *
            ∫ t in Ioi (0 : ℝ), stableDensity α t x * t ^ (μ - 1) * Real.exp (-(lam * t)) :=
        funext fun x ↦ stableGammaMixtureDensity_eq_integral hμ hlam
      rw [heq]
      have hker : StronglyMeasurable
          (fun q : ℝ × ℝ ↦ stableDensity α q.2 q.1 * q.2 ^ (μ - 1) * Real.exp (-(lam * q.2))) :=
        (((measurable_uncurry_stableDensity hα0 hα1).comp measurable_swap).mul
          (measurable_snd.pow_const (μ - 1))).mul
          (Real.measurable_exp.comp (measurable_const.mul measurable_snd).neg) |>.stronglyMeasurable
      exact measurable_const.mul
        (hker.integral_prod_right' (ν := volume.restrict (Ioi 0))).measurable
    exact ((Real.measurable_exp.comp (measurable_const.mul measurable_id).neg).mul
      (measurable_id.mul hdens)).aestronglyMeasurable
  refine ⟨hm, ?_⟩
  rw [HasFiniteIntegral]
  have hsame : ∫⁻ x in Ioi (0 : ℝ),
        ‖Real.exp (-(s * x)) * (x * stableGammaMixtureDensity α μ lam x)‖ₑ =
      ∫⁻ x in Ioi (0 : ℝ),
        ENNReal.ofReal (Real.exp (-(s * x)) * (x * stableGammaMixtureDensity α μ lam x)) := by
    refine setLIntegral_congr_fun measurableSet_Ioi fun x hx ↦ ?_
    exact Real.eNorm_eq_ofReal (mul_nonneg (Real.exp_pos _).le
      (mul_nonneg (mem_Ioi.mp hx).le (stableGammaMixtureDensity_nonneg _ _ _ _)))
  rw [hsame, lintegral_exp_neg_mul_mul_stableGammaMixtureDensity hα0 hα1 hμ hlam hs]
  exact ENNReal.ofReal_lt_top

/-- Exact Laplace transform of $x\,m_\alpha(x \mid \mu, \lambda)$: for $0 < \alpha < 1$, $\mu > 0$,
$\lambda > 0$, and $s > 0$,
$$\int_0^\infty e^{-s x}\,x\,m_\alpha(x \mid \mu, \lambda)\,dx
  = \lambda^\mu \mu \alpha \frac{s^{\alpha - 1}}{(\lambda + s^\alpha)^{\mu + 1}}.$$ -/
theorem laplace_mul_stableGammaMixtureDensity {α μ lam s : ℝ}
    (hα0 : 0 < α) (hα1 : α < 1) (hμ : 0 < μ) (hlam : 0 < lam) (hs : 0 < s) :
    ∫ x in Ioi (0 : ℝ), Real.exp (-(s * x)) * (x * stableGammaMixtureDensity α μ lam x) =
      lam ^ μ * μ * α * (s ^ (α - 1) / (lam + s ^ α) ^ (μ + 1)) := by
  have hint := integrableOn_exp_neg_mul_mul_stableGammaMixtureDensity hα0 hα1 hμ hlam hs
  have hlint := lintegral_exp_neg_mul_mul_stableGammaMixtureDensity hα0 hα1 hμ hlam hs
  rw [← ofReal_integral_eq_lintegral_ofReal hint
    (ae_restrict_of_forall_mem measurableSet_Ioi fun x hx ↦
      mul_nonneg (Real.exp_pos _).le (mul_nonneg (mem_Ioi.mp hx).le
        (stableGammaMixtureDensity_nonneg _ _ _ _)))] at hlint
  have hlhs_nn : 0 ≤ ∫ x in Ioi (0 : ℝ),
      Real.exp (-(s * x)) * (x * stableGammaMixtureDensity α μ lam x) :=
    setIntegral_nonneg measurableSet_Ioi fun x hx ↦
      mul_nonneg (Real.exp_pos _).le (mul_nonneg (mem_Ioi.mp hx).le
        (stableGammaMixtureDensity_nonneg _ _ _ _))
  have hrhs_nn : 0 ≤ lam ^ μ * μ * α * (s ^ (α - 1) / (lam + s ^ α) ^ (μ + 1)) := by
    have hrate : 0 < lam + s ^ α := add_pos hlam (Real.rpow_pos_of_pos hs α)
    positivity
  exact (ENNReal.ofReal_eq_ofReal_iff hlhs_nn hrhs_nn).mp hlint

/-- Laplace-side $\mu / n \to 0$ limit: for $0 < \alpha < 1$, $\mu > 0$, $\lambda > 0$, and $s > 0$,
$$\lim_{n \to \infty} \frac{n}{\mu} \int_0^\infty e^{-s x}\,x\,m_\alpha(x \mid \mu / n, \lambda)\,dx
  = \alpha \frac{s^{\alpha - 1}}{\lambda + s^\alpha}.$$ -/
theorem tendsto_laplace_mul_stableGammaMixtureDensity {α μ lam s : ℝ}
    (hα0 : 0 < α) (hα1 : α < 1) (hμ : 0 < μ) (hlam : 0 < lam) (hs : 0 < s) :
    Tendsto
      (fun n : ℕ ↦ ((n : ℝ) / μ) *
        ∫ x in Ioi (0 : ℝ), Real.exp (-(s * x)) * (x * stableGammaMixtureDensity α (μ / n) lam x))
      atTop (𝓝 (α * (s ^ (α - 1) / (lam + s ^ α)))) := by
  have hrate : 0 < lam + s ^ α := add_pos hlam (Real.rpow_pos_of_pos hs α)
  have hcongr : (fun n : ℕ ↦ ((n : ℝ) / μ) *
        ∫ x in Ioi (0 : ℝ), Real.exp (-(s * x)) * (x * stableGammaMixtureDensity α (μ / n) lam x))
      =ᶠ[atTop] fun n : ℕ ↦
        lam ^ (μ / (n : ℝ)) * α * (s ^ (α - 1) / (lam + s ^ α) ^ (μ / (n : ℝ) + 1)) := by
    filter_upwards [eventually_ge_atTop 1] with n hn
    have hn0 : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
    have hμn : 0 < μ / (n : ℝ) := div_pos hμ hn0
    rw [laplace_mul_stableGammaMixtureDensity hα0 hα1 hμn hlam hs]
    have hcancel : ((n : ℝ) / μ) * (μ / (n : ℝ)) = 1 := by field_simp [hμ.ne', hn0.ne']
    calc ((n : ℝ) / μ) * (lam ^ (μ / (n : ℝ)) * (μ / (n : ℝ)) * α *
          (s ^ (α - 1) / (lam + s ^ α) ^ (μ / (n : ℝ) + 1)))
      _ = (((n : ℝ) / μ) * (μ / (n : ℝ))) * lam ^ (μ / (n : ℝ)) * α *
            (s ^ (α - 1) / (lam + s ^ α) ^ (μ / (n : ℝ) + 1)) := by ring
      _ = _ := by rw [hcancel, one_mul]
  refine Tendsto.congr' hcongr.symm ?_
  have hlam_lim : Tendsto (fun n : ℕ ↦ lam ^ (μ / (n : ℝ))) atTop (𝓝 1) := by
    simpa only [zero_add, Real.rpow_zero] using tendsto_const_rpow_div_nat hlam 0 μ
  have hden_lim : Tendsto (fun n : ℕ ↦ (lam + s ^ α) ^ (μ / (n : ℝ) + 1)) atTop
      (𝓝 (lam + s ^ α)) := by
    simpa only [add_comm (1 : ℝ), Real.rpow_one] using
      tendsto_const_rpow_div_nat hrate 1 μ
  have hquot_lim : Tendsto (fun n : ℕ ↦ s ^ (α - 1) / (lam + s ^ α) ^ (μ / (n : ℝ) + 1)) atTop
      (𝓝 (s ^ (α - 1) / (lam + s ^ α))) :=
    tendsto_const_nhds.div hden_lim hrate.ne'
  simpa only [one_mul] using (hlam_lim.mul_const α).mul hquot_lim

/-- Pointwise Gamma-mixture limit (`eq:limitmarginaldensity`): for $0 < \alpha < 1$, $\mu > 0$,
$\lambda > 0$, and $x > 0$,
$$\lim_{n \to \infty} \frac{n}{\mu}\,x\,m_\alpha(x \mid \mu / n, \lambda)
  = x \int_0^\infty f_\alpha(x \mid t)\,t^{-1} e^{-\lambda t}\,dt.$$ -/
theorem tendsto_mul_stableGammaMixtureDensity {α μ lam x : ℝ}
    (hα0 : 0 < α) (hα1 : α < 1) (hμ : 0 < μ) (hlam : 0 < lam) (hx : 0 < x) :
    Tendsto
      (fun n : ℕ ↦ ((n : ℝ) / μ) * x * stableGammaMixtureDensity α (μ / n) lam x)
      atTop
      (𝓝 (x * ∫ t in Ioi (0 : ℝ), stableDensity α t x * t⁻¹ * Real.exp (-(lam * t)))) := by
  have hlim_int : Tendsto
      (fun n : ℕ ↦ ∫ t in Ioi (0 : ℝ),
        (stableDensity α t x * Real.exp (-(lam * t))) * t ^ (μ / ((n + 1 : ℕ) : ℝ) - 1))
      atTop
      (𝓝 (∫ t in Ioi (0 : ℝ), (stableDensity α t x * Real.exp (-(lam * t))) * t⁻¹)) := by
    refine integrableOn_dominated_rpow_family hμ
      (fun t _ ↦ mul_nonneg (stableDensity_nonneg _ _ _) (Real.exp_pos _).le) ?_ ?_ fun n ↦ ?_
    · refine (integrableOn_stableDensity_rpow_mul_exp hα0 hα1 hx le_rfl hlam.le).congr_fun
        (fun t _ ↦ by ring) measurableSet_Ioi
    · refine (integrableOn_stableDensity_rpow_mul_exp hα0 hα1 hx hμ.le hlam.le).congr_fun
        (fun t _ ↦ by ring) measurableSet_Ioi
    · exact (((measurable_uncurry_stableDensity hα0 hα1).comp
        (measurable_id.prodMk measurable_const)).mul
        (Real.measurable_exp.comp (measurable_const.mul measurable_id).neg)).mul
        (measurable_id.pow_const (μ / ((n + 1 : ℕ) : ℝ) - 1)) |>.aestronglyMeasurable
  have hlim_int_shift : Tendsto
      (fun n : ℕ ↦ ∫ t in Ioi (0 : ℝ),
        stableDensity α t x * t ^ (μ / (n : ℝ) - 1) * Real.exp (-(lam * t)))
      atTop (𝓝 (∫ t in Ioi (0 : ℝ), stableDensity α t x * t⁻¹ * Real.exp (-(lam * t)))) := by
    have hcongr_lim :
        (∫ t in Ioi (0 : ℝ), stableDensity α t x * t⁻¹ * Real.exp (-(lam * t))) =
        ∫ t in Ioi (0 : ℝ), (stableDensity α t x * Real.exp (-(lam * t))) * t⁻¹ :=
      setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ by ring
    rw [hcongr_lim, ← tendsto_add_atTop_iff_nat 1]
    refine hlim_int.congr fun n ↦ ?_
    exact setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ by push_cast; ring
  have hpref : Tendsto (fun n : ℕ ↦ lam ^ (μ / (n : ℝ)) / Real.Gamma (μ / (n : ℝ) + 1))
      atTop (𝓝 1) := by
    have h1 : Tendsto (fun n : ℕ ↦ lam ^ (μ / (n : ℝ))) atTop (𝓝 1) := by
      simpa only [zero_add, Real.rpow_zero] using tendsto_const_rpow_div_nat hlam 0 μ
    have h2 : Tendsto (fun n : ℕ ↦ Real.Gamma (μ / (n : ℝ) + 1)) atTop (𝓝 1) := by
      have h2' : Tendsto (fun n : ℕ ↦ Real.Gamma (1 + μ / (n : ℝ))) atTop (𝓝 1) := by
        simpa only [Real.Gamma_one] using tendsto_gamma_add_div_nat one_pos μ
      exact h2'.congr fun n ↦ by rw [add_comm]
    have hq : Tendsto (fun n : ℕ ↦ lam ^ (μ / (n : ℝ)) / Real.Gamma (μ / (n : ℝ) + 1))
        atTop (𝓝 (1 / 1)) := h1.div h2 one_ne_zero
    rwa [div_one] at hq
  have hprod := (hpref.mul_const x).mul hlim_int_shift
  simp only [one_mul] at hprod
  refine hprod.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  have hn0 : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  have hμn : 0 < μ / (n : ℝ) := div_pos hμ hn0
  rw [stableGammaMixtureDensity_eq_mul_div_gamma_add_one hμn hlam]
  have hcancel : ((n : ℝ) / μ) * (μ / (n : ℝ)) = 1 := by field_simp [hμ.ne', hn0.ne']
  calc lam ^ (μ / (n : ℝ)) / Real.Gamma (μ / (n : ℝ) + 1) * x *
        ∫ t in Ioi (0 : ℝ), stableDensity α t x * t ^ (μ / (n : ℝ) - 1) * Real.exp (-(lam * t))
    _ = (((n : ℝ) / μ) * (μ / (n : ℝ))) * x *
          (lam ^ (μ / (n : ℝ)) / Real.Gamma (μ / (n : ℝ) + 1)) *
          ∫ t in Ioi (0 : ℝ),
            stableDensity α t x * t ^ (μ / (n : ℝ) - 1) * Real.exp (-(lam * t)) := by
        rw [hcancel, one_mul]; ring
    _ = ((n : ℝ) / μ) * x * ((μ / (n : ℝ) * lam ^ (μ / (n : ℝ)) / Real.Gamma (μ / (n : ℝ) + 1)) *
          ∫ t in Ioi (0 : ℝ),
            stableDensity α t x * t ^ (μ / (n : ℝ) - 1) * Real.exp (-(lam * t))) := by
        ring

private lemma continuousOn_integral_stableDensity_inv_mul_exp {α lam : ℝ}
    (hα0 : 0 < α) (hα1 : α < 1) (hlam : 0 < lam) :
    ContinuousOn
      (fun x : ℝ ↦ x * ∫ t in Ioi (0 : ℝ), stableDensity α t x * t⁻¹ * Real.exp (-(lam * t)))
      (Ioi 0) := by
  have heq : EqOn
      (fun x : ℝ ↦ x * ∫ t in Ioi (0 : ℝ), stableDensity α t x * t⁻¹ * Real.exp (-(lam * t)))
      (fun x : ℝ ↦ α * ∫ u in Ioi (0 : ℝ),
        stableDensity α 1 u * Real.exp (-(lam * (x ^ α * u ^ (-α)))))
      (Ioi 0) := by
    intro x hx
    dsimp only
    have hx0 : 0 < x := mem_Ioi.mp hx
    rw [integral_comp_inv_rpow_Ioi hα0 hx0, ← integral_const_mul, ← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioi fun u hu ↦ ?_
    have hu0 : 0 < u := mem_Ioi.mp hu
    have ht0 : 0 < x ^ α * u ^ (-α) :=
      mul_pos (Real.rpow_pos_of_pos hx0 α) (Real.rpow_pos_of_pos hu0 _)
    rw [stableDensity_scale hα0 hα1 ht0 x, scale_arg_inv_rpow hα0 hx0 hu0]
    have hpow : (x ^ α * u ^ (-α)) ^ (-1 / α) * (x ^ α * u ^ (-α))⁻¹ =
        x ^ (-1 - α) * u ^ (α + 1) := by
      rw [← Real.rpow_neg_one, ← Real.rpow_add ht0,
        Real.mul_rpow (Real.rpow_pos_of_pos hx0 α).le (Real.rpow_pos_of_pos hu0 _).le,
        ← Real.rpow_mul hx0.le, ← Real.rpow_mul hu0.le]
      congr 2 <;> [field_simp [hα0.ne']; field_simp [hα0.ne']] <;> ring
    have hxp : x * x ^ α * x ^ (-1 - α) = 1 := by
      rw [← Real.rpow_one_add' hx0.le (by linarith), ← Real.rpow_add hx0]
      have : 1 + α + (-1 - α) = 0 := by ring
      rw [this, Real.rpow_zero]
    have hup : u ^ (-α - 1) * u ^ (α + 1) = 1 := by
      rw [← Real.rpow_add hu0]
      have : -α - 1 + (α + 1) = 0 := by ring
      rw [this, Real.rpow_zero]
    calc x * (α * x ^ α * u ^ (-α - 1) *
          (stableDensity α 1 u * (x ^ α * u ^ (-α)) ^ (-1 / α) * (x ^ α * u ^ (-α))⁻¹ *
            Real.exp (-(lam * (x ^ α * u ^ (-α))))))
      _ = α * (x * x ^ α) * u ^ (-α - 1) *
            (((x ^ α * u ^ (-α)) ^ (-1 / α) * (x ^ α * u ^ (-α))⁻¹) *
              (stableDensity α 1 u * Real.exp (-(lam * (x ^ α * u ^ (-α)))))) := by ring
      _ = α * (x * x ^ α * x ^ (-1 - α)) * (u ^ (-α - 1) * u ^ (α + 1)) *
            (stableDensity α 1 u * Real.exp (-(lam * (x ^ α * u ^ (-α))))) := by rw [hpow]; ring
      _ = α * (stableDensity α 1 u * Real.exp (-(lam * (x ^ α * u ^ (-α))))) := by
          rw [hxp, hup, mul_one, mul_one]
  refine ContinuousOn.congr ?_ heq
  refine continuousOn_const.mul ?_
  refine MeasureTheory.continuousOn_of_dominated (bound := fun u : ℝ ↦ stableDensity α 1 u)
    (fun x _ ↦ ?_) (fun x hx ↦ ?_) (integrableOn_stableDensity α 1) ?_
  · exact ((measurable_stableDensity α 1).mul (Real.measurable_exp.comp
      ((measurable_const.mul (measurable_const.mul
        (measurable_id.pow_const (-α)))).neg))).aestronglyMeasurable
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
    have hu0 : 0 < u := mem_Ioi.mp hu
    have hx0 : 0 < x := mem_Ioi.mp hx
    rw [Real.norm_of_nonneg (mul_nonneg (stableDensity_nonneg _ _ _) (Real.exp_pos _).le)]
    exact mul_le_of_le_one_right (stableDensity_nonneg _ _ _)
      (Real.exp_le_one_iff.mpr (neg_nonpos.mpr
        (mul_nonneg hlam.le (mul_nonneg (Real.rpow_pos_of_pos hx0 α).le
          (Real.rpow_pos_of_pos hu0 _).le))))
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with u _
    exact continuousOn_const.mul (ContinuousOn.rexp (continuousOn_const.mul
      ((ContinuousOn.rpow_const continuousOn_id fun x hx ↦ Or.inl (mem_Ioi.mp hx).ne').mul
        continuousOn_const)).neg)

private lemma lintegral_exp_neg_mul_integral_stableDensity {α lam s : ℝ}
    (hα0 : 0 < α) (hα1 : α < 1) (hlam : 0 < lam) (hs : 0 < s) :
    ∫⁻ x in Ioi (0 : ℝ), ENNReal.ofReal (Real.exp (-(s * x)) *
        (x * ∫ t in Ioi (0 : ℝ), stableDensity α t x * t⁻¹ * Real.exp (-(lam * t)))) =
      ENNReal.ofReal (α * (s ^ (α - 1) / (lam + s ^ α))) := by
  have hmeas2 : Measurable (fun p : ℝ × ℝ ↦
      ENNReal.ofReal (Real.exp (-(s * p.1)) * p.1 *
        stableDensity α p.2 p.1 * p.2⁻¹ * Real.exp (-(lam * p.2)))) := by
    refine Measurable.ennreal_ofReal ?_
    have hdens : Measurable (fun p : ℝ × ℝ ↦ stableDensity α p.2 p.1) :=
      (measurable_uncurry_stableDensity hα0 hα1).comp measurable_swap
    exact ((((Real.measurable_exp.comp (measurable_const.mul measurable_fst).neg).mul
      measurable_fst).mul hdens).mul measurable_snd.inv).mul
      (Real.measurable_exp.comp (measurable_const.mul measurable_snd).neg)
  have hstep_x : ∀ x ∈ Ioi (0 : ℝ),
      ENNReal.ofReal (Real.exp (-(s * x)) *
        (x * ∫ t in Ioi (0 : ℝ), stableDensity α t x * t⁻¹ * Real.exp (-(lam * t)))) =
      ∫⁻ t in Ioi (0 : ℝ), ENNReal.ofReal (Real.exp (-(s * x)) * x *
        stableDensity α t x * t⁻¹ * Real.exp (-(lam * t))) := by
    intro x hx
    have hx0 : 0 < x := mem_Ioi.mp hx
    have hint_t := integrableOn_stableDensity_rpow_mul_exp hα0 hα1 hx0 le_rfl hlam.le
    have hint_xt : IntegrableOn (fun t : ℝ ↦ Real.exp (-(s * x)) * x *
        stableDensity α t x * t⁻¹ * Real.exp (-(lam * t))) (Ioi 0) volume := by
      refine IntegrableOn.congr_fun (hint_t.const_mul (Real.exp (-(s * x)) * x))
        (fun t _ ↦ ?_) measurableSet_Ioi
      rw [zero_sub, Real.rpow_neg_one]; ring
    have hpull : Real.exp (-(s * x)) *
        (x * ∫ t in Ioi (0 : ℝ), stableDensity α t x * t⁻¹ * Real.exp (-(lam * t))) =
        ∫ t in Ioi (0 : ℝ), Real.exp (-(s * x)) * x *
          stableDensity α t x * t⁻¹ * Real.exp (-(lam * t)) := by
      rw [← integral_const_mul, ← integral_const_mul]
      exact setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ by ring
    rw [hpull, ofReal_integral_eq_lintegral_ofReal hint_xt
      (ae_restrict_of_forall_mem measurableSet_Ioi fun t ht ↦
        mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (Real.exp_pos _).le hx0.le)
          (stableDensity_nonneg _ _ _)) (inv_nonneg.mpr (mem_Ioi.mp ht).le)) (Real.exp_pos _).le)]
  rw [setLIntegral_congr_fun measurableSet_Ioi hstep_x,
    lintegral_lintegral_swap hmeas2.aemeasurable]
  have hinner_t : ∀ t ∈ Ioi (0 : ℝ),
      ∫⁻ x in Ioi (0 : ℝ), ENNReal.ofReal (Real.exp (-(s * x)) * x *
        stableDensity α t x * t⁻¹ * Real.exp (-(lam * t))) =
      ENNReal.ofReal (α * s ^ (α - 1) * Real.exp (-((lam + s ^ α) * t))) := by
    intro t ht
    have ht0 : 0 < t := mem_Ioi.mp ht
    have hint_x : IntegrableOn (fun x : ℝ ↦ Real.exp (-(s * x)) * x *
        stableDensity α t x * t⁻¹ * Real.exp (-(lam * t))) (Ioi 0) volume := by
      refine IntegrableOn.congr_fun
        ((integrableOn_exp_neg_mul_mul_stableSubDensity (α := α) (t := t) hs).mul_const
          (t⁻¹ * Real.exp (-(lam * t)))) (fun x _ ↦ ?_) measurableSet_Ioi
      rw [stableDensity_def]; ring
    rw [← ofReal_integral_eq_lintegral_ofReal hint_x
      (ae_restrict_of_forall_mem measurableSet_Ioi fun x hx ↦
        mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (Real.exp_pos _).le (mem_Ioi.mp hx).le)
          (stableDensity_nonneg _ _ _)) (inv_nonneg.mpr ht0.le)) (Real.exp_pos _).le)]
    have hfactor : ∫ x in Ioi (0 : ℝ), Real.exp (-(s * x)) * x *
        stableDensity α t x * t⁻¹ * Real.exp (-(lam * t)) =
        (∫ x in Ioi (0 : ℝ), Real.exp (-(s * x)) * (x * stableSubDensity (2 * α) t x)) *
          (t⁻¹ * Real.exp (-(lam * t))) := by
      rw [← integral_mul_const]
      exact setIntegral_congr_fun measurableSet_Ioi fun x _ ↦ by rw [stableDensity_def]; ring
    rw [hfactor, laplace_mul_stableSubDensity hα0 hα1 ht0 hs]
    congr 1
    have hexp : Real.exp (-(t * s ^ α)) * Real.exp (-(lam * t)) =
        Real.exp (-((lam + s ^ α) * t)) := by rw [← Real.exp_add]; congr 1; ring
    have htt : t * t⁻¹ = 1 := mul_inv_cancel₀ ht0.ne'
    calc α * t * s ^ (α - 1) * Real.exp (-(t * s ^ α)) * (t⁻¹ * Real.exp (-(lam * t)))
      _ = α * (t * t⁻¹) * s ^ (α - 1) *
            (Real.exp (-(t * s ^ α)) * Real.exp (-(lam * t))) := by ring
      _ = α * s ^ (α - 1) * Real.exp (-((lam + s ^ α) * t)) := by rw [htt, hexp]; ring
  rw [setLIntegral_congr_fun measurableSet_Ioi hinner_t]
  have hrate : 0 < lam + s ^ α := add_pos hlam (Real.rpow_pos_of_pos hs α)
  rw [← ofReal_integral_eq_lintegral_ofReal
      ((integrableOn_exp_neg_mul_Ioi_aux hrate).const_mul _)
      (ae_restrict_of_forall_mem measurableSet_Ioi fun t _ ↦
        mul_nonneg (mul_nonneg hα0.le (Real.rpow_nonneg hs.le _)) (Real.exp_pos _).le),
    integral_const_mul, integral_exp_neg_mul_Ioi_aux hrate]
  congr 1; ring

private lemma integrableOn_exp_neg_mul_integral_stableDensity {α lam s : ℝ}
    (hα0 : 0 < α) (hα1 : α < 1) (hlam : 0 < lam) (hs : 0 < s) :
    IntegrableOn (fun x : ℝ ↦ Real.exp (-(s * x)) *
        (x * ∫ t in Ioi (0 : ℝ), stableDensity α t x * t⁻¹ * Real.exp (-(lam * t))))
      (Ioi 0) volume := by
  have hm : AEStronglyMeasurable (fun x : ℝ ↦ Real.exp (-(s * x)) *
      (x * ∫ t in Ioi (0 : ℝ), stableDensity α t x * t⁻¹ * Real.exp (-(lam * t))))
      (volume.restrict (Ioi 0)) :=
    ((Continuous.continuousOn (by fun_prop)).mul
      (continuousOn_integral_stableDensity_inv_mul_exp hα0 hα1 hlam)).aestronglyMeasurable
      measurableSet_Ioi
  refine ⟨hm, ?_⟩
  rw [HasFiniteIntegral]
  have hsame : ∫⁻ x in Ioi (0 : ℝ), ‖Real.exp (-(s * x)) *
        (x * ∫ t in Ioi (0 : ℝ), stableDensity α t x * t⁻¹ * Real.exp (-(lam * t)))‖ₑ =
      ∫⁻ x in Ioi (0 : ℝ), ENNReal.ofReal (Real.exp (-(s * x)) *
        (x * ∫ t in Ioi (0 : ℝ), stableDensity α t x * t⁻¹ * Real.exp (-(lam * t)))) := by
    refine setLIntegral_congr_fun measurableSet_Ioi fun x hx ↦ ?_
    exact Real.eNorm_eq_ofReal (mul_nonneg (Real.exp_pos _).le (mul_nonneg (mem_Ioi.mp hx).le
      (setIntegral_nonneg measurableSet_Ioi fun t ht ↦
        mul_nonneg (mul_nonneg (stableDensity_nonneg _ _ _) (inv_nonneg.mpr (mem_Ioi.mp ht).le))
          (Real.exp_pos _).le)))
  rw [hsame, lintegral_exp_neg_mul_integral_stableDensity hα0 hα1 hlam hs]
  exact ENNReal.ofReal_lt_top

private lemma laplace_integral_stableDensity_inv_mul_exp {α lam s : ℝ}
    (hα0 : 0 < α) (hα1 : α < 1) (hlam : 0 < lam) (hs : 0 < s) :
    ∫ x in Ioi (0 : ℝ), Real.exp (-(s * x)) *
        (x * ∫ t in Ioi (0 : ℝ), stableDensity α t x * t⁻¹ * Real.exp (-(lam * t))) =
      α * (s ^ (α - 1) / (lam + s ^ α)) := by
  have hint := integrableOn_exp_neg_mul_integral_stableDensity hα0 hα1 hlam hs
  have hlint := lintegral_exp_neg_mul_integral_stableDensity hα0 hα1 hlam hs
  rw [← ofReal_integral_eq_lintegral_ofReal hint
    (ae_restrict_of_forall_mem measurableSet_Ioi fun x hx ↦
      mul_nonneg (Real.exp_pos _).le (mul_nonneg (mem_Ioi.mp hx).le
        (setIntegral_nonneg measurableSet_Ioi fun t ht ↦
          mul_nonneg (mul_nonneg (stableDensity_nonneg _ _ _) (inv_nonneg.mpr (mem_Ioi.mp ht).le))
            (Real.exp_pos _).le)))] at hlint
  have hlhs_nn : 0 ≤ ∫ x in Ioi (0 : ℝ), Real.exp (-(s * x)) *
      (x * ∫ t in Ioi (0 : ℝ), stableDensity α t x * t⁻¹ * Real.exp (-(lam * t))) :=
    setIntegral_nonneg measurableSet_Ioi fun x hx ↦
      mul_nonneg (Real.exp_pos _).le (mul_nonneg (mem_Ioi.mp hx).le
        (setIntegral_nonneg measurableSet_Ioi fun t ht ↦
          mul_nonneg (mul_nonneg (stableDensity_nonneg _ _ _) (inv_nonneg.mpr (mem_Ioi.mp ht).le))
            (Real.exp_pos _).le))
  have hrhs_nn : 0 ≤ α * (s ^ (α - 1) / (lam + s ^ α)) := by
    have hrate : 0 < lam + s ^ α := add_pos hlam (Real.rpow_pos_of_pos hs α)
    positivity
  exact (ENNReal.ofReal_eq_ofReal_iff hlhs_nn hrhs_nn).mp hlint

/-- Gamma-mixture limit (`thm:main`, `eq:ML_intrep0`): for $0 < \alpha < 1$, $\mu > 0$,
$\lambda > 0$, and $x > 0$, the limit
$\lim_{n \to \infty} \frac{n}{\mu} x\,m_\alpha(x \mid \mu / n, \lambda)$ equals
$\alpha E_\alpha(-\lambda x^\alpha)$, independent of $\mu > 0$, proved via the Laplace-side
limit and Lerch's uniqueness theorem. -/
theorem tendsto_mul_stableGammaMixtureDensity_eq_alpha_mul
    {α μ lam x : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (hμ : 0 < μ) (hlam : 0 < lam) (hx : 0 < x) :
    Tendsto
      (fun n : ℕ ↦ ((n : ℝ) / μ) * x * stableGammaMixtureDensity α (μ / n) lam x)
      atTop (𝓝 (α * Real.mittagLefflerOne α (-lam * x ^ α))) := by
  set s₀ : ℝ := (lam + 1) ^ (1 / α) + 1
  have hs₀ : 0 < s₀ := add_pos (Real.rpow_pos_of_pos (by linarith) _) one_pos
  have hbound : ∀ s ≥ s₀, |-lam| < s ^ α := fun s hs ↦ by
    rw [abs_neg, abs_of_pos hlam]
    have hpow := Real.rpow_lt_rpow (Real.rpow_pos_of_pos (by linarith) _).le
      (by linarith : (lam + 1) ^ (1 / α) < s) hα0
    have hinv : ((lam + 1) ^ (1 / α)) ^ α = lam + 1 := by
      rw [← Real.rpow_mul (by linarith : 0 ≤ lam + 1), one_div_mul_cancel hα0.ne', Real.rpow_one]
    linarith
  have hf_cont : ContinuousOn
      (fun y : ℝ ↦ y * ∫ t in Ioi (0 : ℝ), stableDensity α t y * t⁻¹ * Real.exp (-(lam * t)))
      (Ioi 0) :=
    continuousOn_integral_stableDensity_inv_mul_exp hα0 hα1 hlam
  have hg_cont : ContinuousOn (fun y : ℝ ↦ α * Real.mittagLefflerOne α (-lam * y ^ α)) (Ioi 0) :=
    continuousOn_const.mul ((Real.contDiff_mittagLefflerOne hα0).continuous.comp_continuousOn
      (continuousOn_const.mul (ContinuousOn.rpow_const continuousOn_id fun y hy ↦
        Or.inl (mem_Ioi.mp hy).ne')))
  have hf_int := integrableOn_exp_neg_mul_integral_stableDensity hα0 hα1 hlam hs₀
  have hg_int : IntegrableOn
      (fun y : ℝ ↦ Real.exp (-(s₀ * y)) * (α * Real.mittagLefflerOne α (-lam * y ^ α)))
      (Ioi 0) volume := by
    refine IntegrableOn.congr_fun
      ((Real.integrableOn_exp_neg_mul_mittagLefflerOne (w := -lam) hα0 hs₀
        (hbound s₀ le_rfl)).const_mul α) (fun y _ ↦ ?_) measurableSet_Ioi
    rw [neg_mul s₀ y]; ring
  have hlap : ∀ s ≥ s₀,
      ∫ y in Ioi (0 : ℝ), Real.exp (-(s * y)) *
          (y * ∫ t in Ioi (0 : ℝ), stableDensity α t y * t⁻¹ * Real.exp (-(lam * t))) =
        ∫ y in Ioi (0 : ℝ), Real.exp (-(s * y)) * (α * Real.mittagLefflerOne α (-lam * y ^ α)) := by
    intro s hs
    have hspos : 0 < s := lt_of_lt_of_le hs₀ hs
    have hpull : ∫ y in Ioi (0 : ℝ), Real.exp (-(s * y)) *
          (α * Real.mittagLefflerOne α (-lam * y ^ α)) =
        α * ∫ y in Ioi (0 : ℝ), Real.exp (-s * y) * Real.mittagLefflerOne α (-lam * y ^ α) := by
      rw [← integral_const_mul]
      refine setIntegral_congr_fun measurableSet_Ioi fun y _ ↦ ?_
      rw [neg_mul s y]; ring
    rw [laplace_integral_stableDensity_inv_mul_exp hα0 hα1 hlam hspos, hpull,
      Real.integral_exp_neg_mul_mittagLefflerOne hα0 hspos (hbound s hs), sub_neg_eq_add,
      add_comm (s ^ α) lam]
  have heq := eq_of_laplace_eq_of_continuousOn hf_cont hg_cont hf_int hg_int hlap hx
  dsimp only at heq
  rw [← heq]
  exact tendsto_mul_stableGammaMixtureDensity hα0 hα1 hμ hlam hx

/-- Pollard-integral form of the Gamma-mixture limit (`thm:main`, `eq:PollardML_intrep0`): for
$0 < \alpha < 1$, $\mu > 0$, $\lambda > 0$, and $x > 0$,
$\lim_{n \to \infty} \frac{n}{\mu} x\,m_\alpha(x \mid \mu / n, \lambda) =
\alpha \int_0^\infty e^{-\lambda x^\alpha u} p_\alpha(u)\,du$. -/
theorem tendsto_mul_stableGammaMixtureDensity_eq_alpha_mul_pollard
    {α μ lam x : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (hμ : 0 < μ) (hlam : 0 < lam) (hx : 0 < x) :
    Tendsto
      (fun n : ℕ ↦ ((n : ℝ) / μ) * x * stableGammaMixtureDensity α (μ / n) lam x)
      atTop (𝓝 (α * ∫ u in Ioi (0 : ℝ), Real.exp (-(lam * x ^ α * u)) * pollardDensity α u)) := by
  rw [← mittagLefflerOne_neg_mul_rpow_eq_laplace_pollardDensity hα0 hα1 hlam hx.le]
  exact tendsto_mul_stableGammaMixtureDensity_eq_alpha_mul hα0 hα1 hμ hlam hx

end Papers.arxiv_2301_01466
