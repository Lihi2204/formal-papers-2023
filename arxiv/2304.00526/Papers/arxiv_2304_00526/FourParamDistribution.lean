module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Nomvelo Karabo Sibisi, "Stable Densities, Fractional Integrals and the Mittag-Leffler Function",
arXiv:2304.00526v1 (2023), https://arxiv.org/abs/2304.00526v1. Original paper copyright (c) 2023
Nomvelo Karabo Sibisi, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original author is implied. See README.md. -/

public import Papers.arxiv_2304_00526.MainTheorem

/-!
# Four-Parameter Prabhakar Distribution, Complete Monotonicity, and Moments

This module formalizes Corollaries 1.1 and 1.2 of Nomvelo Karabo Sibisi, *Stable Densities,
Fractional Integrals and the Mittag-Leffler Function* (`arXiv:2304.00526v1`), under standard Lean
axioms.

## Main declarations

- **Four-parameter representing and probability distributions**: `fourParamDensity`,
  `fourParamMeasure`, `fourParamMeasureNNReal`, `fourParamProbDensity`, `fourParamProbMeasure`,
  and `fourParamProbMeasureNNReal`, together with positivity/vanishing, measurability,
  integrability, finiteness, and unit-scale / boundary density formulas
  (`fourParamDensity_of_pos`, `fourParamDensity_eq_unitScale`,
  `fourParamDensity_eq_of_sub_eq_zero`, `fourParamDensity_eq_of_sub_eq_one_sub`, and their
  `fourParamProbDensity` counterparts).
- **Corollary 1.1** (Laplace representation and complete monotonicity of
  $E_{\alpha, \beta + \theta}^{\gamma + \theta/\alpha}(-\lambda)$):
  `prabhakar_fourParam_eq_laplace`, `prabhakar_fourParam_eq_integral_explicit`,
  `prabhakar_fourParam_eq_integral_unitScale`, `prabhakar_fourParam_eq_of_sub_eq_zero`,
  `prabhakar_fourParam_eq_of_sub_eq_one_sub`, `representsLaplace_fourParamMeasureNNReal`,
  `isContinuousCompletelyMonotoneOnIoi_prabhakar_fourParam`,
  `isCompletelyMonotoneOnIoi_prabhakar_fourParam`, and the Dirac boundary
  $\alpha = 1, \beta = \gamma$ (`prabhakar_one_dirac_eq_laplace`, `representsLaplace_one_dirac`,
  `isContinuousCompletelyMonotoneOnIoi_prabhakar_one_dirac`,
  `isCompletelyMonotoneOnIoi_prabhakar_one_dirac`).
- **Corollary 1.2** (normalization, probability measure, and integer / fractional moments):
  `integral_fourParamDensity_eq`, `fourParamMeasure_univ`, `integral_fourParamProbDensity_eq`,
  `fourParamProbMeasure_univ`, `isProbabilityMeasure_fourParamProbMeasure`,
  `isProbabilityMeasure_fourParamProbMeasureNNReal`, `laplace_fourParamProbMeasure`,
  `representsLaplace_fourParamProbMeasureNNReal`, `rpow_mul_fourParamProbDensity`,
  `integrable_exp_neg_mul_rpow_fourParamProbMeasure`, `laplace_rpow_fourParamProbMeasure`,
  `laplace_rpow_fourParamProbMeasure_nonneg`, `integrable_rpow_fourParamProbMeasure`,
  `moment_rpow_fourParamProbMeasure`, `integrable_pow_fourParamProbMeasure`,
  `moment_fourParamProbMeasure`, `integrable_pow_fourParamProbMeasureNNReal`,
  `moment_fourParamProbMeasureNNReal`, and the Dirac boundary moments (`laplace_one_dirac_prob`,
  `representsLaplace_one_dirac_prob`, `laplace_rpow_one_dirac_prob`, `moment_one_dirac_prob`).

## Source correspondence

* `MittagLeffler-RL.tex`:
  - `\label{cor:ML4par}`, `\label{eq:Q4par1}`–`\label{eq:Q4par2b}`:
    `fourParamDensity`, `fourParamMeasure`, `fourParamMeasureNNReal`,
    `prabhakar_fourParam_eq_laplace`, `prabhakar_fourParam_eq_integral_explicit`,
    `prabhakar_fourParam_eq_integral_unitScale`, `prabhakar_fourParam_eq_of_sub_eq_zero`,
    `prabhakar_fourParam_eq_of_sub_eq_one_sub`, `representsLaplace_fourParamMeasureNNReal`,
    `isContinuousCompletelyMonotoneOnIoi_prabhakar_fourParam`,
    `isCompletelyMonotoneOnIoi_prabhakar_fourParam`.
  - `\label{cor:ML4parMoments}`, `\label{eq:ML4parCM}`:
    `integral_fourParamDensity_eq`, `fourParamMeasure_univ`, `fourParamProbDensity`,
    `fourParamProbMeasure`, `fourParamProbMeasureNNReal`,
    `isProbabilityMeasure_fourParamProbMeasure`,
    `isProbabilityMeasure_fourParamProbMeasureNNReal`,
    `laplace_fourParamProbMeasure`, `representsLaplace_fourParamProbMeasureNNReal`,
    `rpow_mul_fourParamProbDensity`, `laplace_rpow_fourParamProbMeasure`,
    `laplace_rpow_fourParamProbMeasure_nonneg`, `moment_rpow_fourParamProbMeasure`,
    `moment_fourParamProbMeasure`.

## Formalization Notes

None; the degenerate Dirac boundary $\alpha = 1$, $\beta = \gamma$ ($\nu = 0$), where
$\{I_+^0 f_1(\cdot \mid t)\}(1) = \delta(1 - t)$, is formalized explicitly alongside the density
regime via `Measure.dirac 1`.
-/

public section

namespace Papers.arxiv_2304_00526

open Filter MeasureTheory ProbabilityTheory Set Topology
open scoped ENNReal NNReal Real

private lemma fourParam_beta_add_theta_pos {α β γ θ : ℝ} (hβ : α * γ ≤ β)
    (hθ : -(α * γ) < θ) : 0 < β + θ := by
  linarith

private lemma fourParam_gamma_add_theta_div_pos {α γ θ : ℝ} (hα0 : 0 < α)
    (hθ : -(α * γ) < θ) : 0 < γ + θ / α := by
  have hnum : 0 < α * γ + θ := by linarith
  have heq : γ + θ / α = (α * γ + θ) / α := by field_simp [hα0.ne']
  rw [heq]
  exact div_pos hnum hα0

private lemma fourParam_shift_theta_admissible {α γ θ q : ℝ} (hα0 : 0 < α)
    (hq : -(γ + θ / α) < q) : -(α * γ) < α * q + θ := by
  have hpos : 0 < γ + q + θ / α := by linarith
  have hmul : 0 < α * (γ + q + θ / α) := mul_pos hα0 hpos
  have heq : α * (γ + q + θ / α) = α * γ + (α * q + θ) := by
    field_simp [hα0.ne']
    ring
  rw [heq] at hmul
  linarith

/-! ### 1. Four-Parameter Distribution, Probability Density, and Measures -/

/-- Density of the four-parameter representing distribution $dQ_{\alpha, \beta, \theta}^\gamma(t)$
on $(0, \infty)$: $q_{\alpha, \beta, \theta}^\gamma(t) = r_{\alpha, \gamma + \theta/\alpha}
^{\beta - \alpha \gamma}(t) = \Gamma(\gamma + \theta/\alpha)^{-1}
\{I_+^{\beta - \alpha \gamma} f_\alpha(\cdot \mid t)\}(1)\, t^{\gamma + \theta/\alpha - 1}$
for $t > 0$ (and $0$ for $t \le 0$). -/
noncomputable def fourParamDensity (α β γ θ t : ℝ) : ℝ :=
  threeParamDensity α (β - α * γ) (γ + θ / α) t

/-- Four-parameter representing measure $dQ_{\alpha, \beta, \theta}^\gamma(t)$ on $\mathbb{R}$. -/
noncomputable def fourParamMeasure (α β γ θ : ℝ) : Measure ℝ :=
  threeParamMeasure α (β - α * γ) (γ + θ / α)

/-- Four-parameter representing measure on $\mathbb{R}_{\ge 0}$ for the Hausdorff–Bernstein–Widder
Laplace-transform interface. -/
noncomputable def fourParamMeasureNNReal (α β γ θ : ℝ) : Measure ℝ≥0 :=
  toNNRealMeasure (fourParamMeasure α β γ θ)

/-- Normalized four-parameter probability density
$p_{\alpha, \beta, \theta}^\gamma(t) =
\Gamma(\beta + \theta)\, q_{\alpha, \beta, \theta}^\gamma(t)$. -/
noncomputable def fourParamProbDensity (α β γ θ t : ℝ) : ℝ :=
  Real.Gamma (β + θ) * fourParamDensity α β γ θ t

/-- Four-parameter probability measure
$dP_{\alpha, \beta, \theta}^\gamma(t) =
\Gamma(\beta + \theta)\, dQ_{\alpha, \beta, \theta}^\gamma(t)$ on $\mathbb{R}$. -/
noncomputable def fourParamProbMeasure (α β γ θ : ℝ) : Measure ℝ :=
  volume.withDensity (fun t ↦ ENNReal.ofReal (fourParamProbDensity α β γ θ t))

/-- Four-parameter probability measure on $\mathbb{R}_{\ge 0}$. -/
noncomputable def fourParamProbMeasureNNReal (α β γ θ : ℝ) : Measure ℝ≥0 :=
  toNNRealMeasure (fourParamProbMeasure α β γ θ)

/-- Definitional unfolding of `fourParamDensity`. -/
lemma fourParamDensity_def (α β γ θ t : ℝ) :
    fourParamDensity α β γ θ t = threeParamDensity α (β - α * γ) (γ + θ / α) t := by
  rw [fourParamDensity]

/-- Definitional unfolding of `fourParamMeasure`. -/
lemma fourParamMeasure_def (α β γ θ : ℝ) :
    fourParamMeasure α β γ θ = threeParamMeasure α (β - α * γ) (γ + θ / α) := by
  rw [fourParamMeasure]

/-- Explicit `withDensity` representation of `fourParamMeasure`. -/
lemma fourParamMeasure_eq_withDensity (α β γ θ : ℝ) :
    fourParamMeasure α β γ θ =
      volume.withDensity (fun t ↦ ENNReal.ofReal (fourParamDensity α β γ θ t)) := by
  rw [fourParamMeasure_def, threeParamMeasure_def]
  simp_rw [fourParamDensity_def]

/-- Definitional unfolding of `fourParamMeasureNNReal`. -/
lemma fourParamMeasureNNReal_def (α β γ θ : ℝ) :
    fourParamMeasureNNReal α β γ θ = toNNRealMeasure (fourParamMeasure α β γ θ) := by
  rw [fourParamMeasureNNReal]

/-- Identification of `fourParamMeasureNNReal` with `threeParamMeasureNNReal`. -/
lemma fourParamMeasureNNReal_eq_threeParamMeasureNNReal (α β γ θ : ℝ) :
    fourParamMeasureNNReal α β γ θ =
      threeParamMeasureNNReal α (β - α * γ) (γ + θ / α) := by
  rw [fourParamMeasureNNReal_def, fourParamMeasure_def, threeParamMeasureNNReal_def]

/-- Definitional unfolding of `fourParamProbDensity`. -/
lemma fourParamProbDensity_def (α β γ θ t : ℝ) :
    fourParamProbDensity α β γ θ t = Real.Gamma (β + θ) * fourParamDensity α β γ θ t := by
  rw [fourParamProbDensity]

/-- Definitional unfolding of `fourParamProbMeasure`. -/
lemma fourParamProbMeasure_def (α β γ θ : ℝ) :
    fourParamProbMeasure α β γ θ =
      volume.withDensity (fun t ↦ ENNReal.ofReal (fourParamProbDensity α β γ θ t)) := by
  rw [fourParamProbMeasure]

/-- Definitional unfolding of `fourParamProbMeasureNNReal`. -/
lemma fourParamProbMeasureNNReal_def (α β γ θ : ℝ) :
    fourParamProbMeasureNNReal α β γ θ = toNNRealMeasure (fourParamProbMeasure α β γ θ) := by
  rw [fourParamProbMeasureNNReal]

@[simp, grind =]
lemma fourParamDensity_of_pos {α β γ θ t : ℝ} (ht : 0 < t) :
    fourParamDensity α β γ θ t =
      (Real.Gamma (γ + θ / α))⁻¹ * rlStable α (β - α * γ) t 1 * t ^ (γ + θ / α - 1) := by
  rw [fourParamDensity_def, threeParamDensity_of_pos ht]

@[simp, grind =]
lemma fourParamDensity_of_nonpos {α β γ θ t : ℝ} (ht : t ≤ 0) :
    fourParamDensity α β γ θ t = 0 := by
  rw [fourParamDensity_def, threeParamDensity_of_nonpos ht]

@[simp, grind =]
lemma fourParamProbDensity_of_pos {α β γ θ t : ℝ} (ht : 0 < t) :
    fourParamProbDensity α β γ θ t =
      Real.Gamma (β + θ) * (Real.Gamma (γ + θ / α))⁻¹ *
        rlStable α (β - α * γ) t 1 * t ^ (γ + θ / α - 1) := by
  rw [fourParamProbDensity_def, fourParamDensity_of_pos ht]
  ring

@[simp, grind =]
lemma fourParamProbDensity_of_nonpos {α β γ θ t : ℝ} (ht : t ≤ 0) :
    fourParamProbDensity α β γ θ t = 0 := by
  rw [fourParamProbDensity_def, fourParamDensity_of_nonpos ht, mul_zero]

/-- Pointwise nonnegativity of `fourParamDensity`. -/
lemma fourParamDensity_nonneg {α β γ θ : ℝ} (hα0 : 0 < α) (hα1 : α ≤ 1)
    (hβ : α * γ ≤ β) (hαβ : α = 1 → α * γ < β) (hθ : -(α * γ) < θ) (t : ℝ) :
    0 ≤ fourParamDensity α β γ θ t := by
  rw [fourParamDensity_def]
  exact threeParamDensity_nonneg hα1 (sub_nonneg.mpr hβ) (fun h ↦ sub_pos.mpr (hαβ h))
    (fourParam_gamma_add_theta_div_pos hα0 hθ) t

/-- Pointwise nonnegativity of `fourParamProbDensity`. -/
lemma fourParamProbDensity_nonneg {α β γ θ : ℝ} (hα0 : 0 < α) (hα1 : α ≤ 1)
    (hβ : α * γ ≤ β) (hαβ : α = 1 → α * γ < β) (hθ : -(α * γ) < θ) (t : ℝ) :
    0 ≤ fourParamProbDensity α β γ θ t := by
  rw [fourParamProbDensity_def]
  have hG : 0 < Real.Gamma (β + θ) :=
    Real.Gamma_pos_of_pos (fourParam_beta_add_theta_pos hβ hθ)
  exact mul_nonneg hG.le (fourParamDensity_nonneg hα0 hα1 hβ hαβ hθ t)

/-- Measurability of `fourParamDensity α β γ θ`. -/
theorem measurable_fourParamDensity {α β γ : ℝ} (hα0 : 0 < α) (hα1 : α ≤ 1)
    (hβ : α * γ ≤ β) (hαβ : α = 1 → α * γ < β) (θ : ℝ) :
    Measurable (fourParamDensity α β γ θ) := by
  rw [show fourParamDensity α β γ θ = threeParamDensity α (β - α * γ) (γ + θ / α) from rfl]
  exact measurable_threeParamDensity hα0 hα1 (sub_nonneg.mpr hβ)
    (fun h ↦ sub_pos.mpr (hαβ h)) (γ + θ / α)

/-- Measurability of `fourParamProbDensity α β γ θ`. -/
theorem measurable_fourParamProbDensity {α β γ : ℝ} (hα0 : 0 < α) (hα1 : α ≤ 1)
    (hβ : α * γ ≤ β) (hαβ : α = 1 → α * γ < β) (θ : ℝ) :
    Measurable (fourParamProbDensity α β γ θ) :=
  measurable_const.mul (measurable_fourParamDensity hα0 hα1 hβ hαβ θ)

/-- `fourParamMeasure α β γ θ` assigns zero mass to $(-\infty, 0]$. -/
theorem fourParamMeasure_Iic_zero (α β γ θ : ℝ) : fourParamMeasure α β γ θ (Iic 0) = 0 := by
  rw [fourParamMeasure_def]
  exact threeParamMeasure_Iic_zero α (β - α * γ) (γ + θ / α)

/-- `fourParamMeasure α β γ θ` assigns zero mass to $(-\infty, 0)$. -/
theorem fourParamMeasure_Iio_zero (α β γ θ : ℝ) : fourParamMeasure α β γ θ (Iio 0) = 0 := by
  rw [fourParamMeasure_def]
  exact threeParamMeasure_Iio_zero α (β - α * γ) (γ + θ / α)

/-- `fourParamProbMeasure α β γ θ` assigns zero mass to $(-\infty, 0]$. -/
theorem fourParamProbMeasure_Iic_zero (α β γ θ : ℝ) :
    fourParamProbMeasure α β γ θ (Iic 0) = 0 := by
  rw [fourParamProbMeasure_def, withDensity_apply _ measurableSet_Iic]
  refine (setLIntegral_congr_fun measurableSet_Iic (g := fun _ ↦ 0) fun t ht ↦ ?_).trans
    lintegral_zero
  simp [fourParamProbDensity_of_nonpos ht]

/-- `fourParamProbMeasure α β γ θ` assigns zero mass to $(-\infty, 0)$. -/
theorem fourParamProbMeasure_Iio_zero (α β γ θ : ℝ) :
    fourParamProbMeasure α β γ θ (Iio 0) = 0 :=
  measure_mono_null Iio_subset_Iic_self (fourParamProbMeasure_Iic_zero α β γ θ)

/-- Scaling relation `fourParamProbMeasure = ENNReal.ofReal (Γ(β + θ)) • fourParamMeasure`. -/
theorem fourParamProbMeasure_eq_smul {α β γ θ : ℝ} (hβ : α * γ ≤ β) (hθ : -(α * γ) < θ) :
    fourParamProbMeasure α β γ θ =
      ENNReal.ofReal (Real.Gamma (β + θ)) • fourParamMeasure α β γ θ := by
  have hGnn : 0 ≤ Real.Gamma (β + θ) :=
    (Real.Gamma_pos_of_pos (fourParam_beta_add_theta_pos hβ hθ)).le
  rw [fourParamProbMeasure_def, fourParamMeasure_eq_withDensity]
  have hfun : (fun t ↦ ENNReal.ofReal (fourParamProbDensity α β γ θ t)) =
      ENNReal.ofReal (Real.Gamma (β + θ)) •
        fun t ↦ ENNReal.ofReal (fourParamDensity α β γ θ t) := by
    ext t
    rw [Pi.smul_apply, smul_eq_mul, fourParamProbDensity_def, ENNReal.ofReal_mul hGnn]
  rw [hfun, withDensity_smul' _ _ ENNReal.ofReal_ne_top]

/-- Scaling relation for `fourParamProbMeasureNNReal`. -/
theorem fourParamProbMeasureNNReal_eq_smul {α β γ θ : ℝ} (hβ : α * γ ≤ β) (hθ : -(α * γ) < θ) :
    fourParamProbMeasureNNReal α β γ θ =
      ENNReal.ofReal (Real.Gamma (β + θ)) • fourParamMeasureNNReal α β γ θ := by
  rw [fourParamProbMeasureNNReal_def, fourParamMeasureNNReal_def,
    fourParamProbMeasure_eq_smul hβ hθ, toNNRealMeasure_def, toNNRealMeasure_def,
    Measure.map_smul _ measurable_real_toNNReal.aemeasurable]

/-- Half-line integrability of `fourParamDensity` on $(0, \infty)$. -/
theorem integrableOn_fourParamDensity {α β γ θ : ℝ} (hα0 : 0 < α) (hα1 : α ≤ 1)
    (hβ : α * γ ≤ β) (hαβ : α = 1 → α * γ < β) (hθ : -(α * γ) < θ) :
    IntegrableOn (fourParamDensity α β γ θ) (Ioi (0 : ℝ)) volume := by
  rw [show fourParamDensity α β γ θ = threeParamDensity α (β - α * γ) (γ + θ / α) from rfl]
  exact integrableOn_threeParamDensity hα0 hα1 (sub_nonneg.mpr hβ)
    (fun h ↦ sub_pos.mpr (hαβ h)) (fourParam_gamma_add_theta_div_pos hα0 hθ)

/-- Half-line integrability of `fourParamProbDensity` on $(0, \infty)$. -/
theorem integrableOn_fourParamProbDensity {α β γ θ : ℝ} (hα0 : 0 < α) (hα1 : α ≤ 1)
    (hβ : α * γ ≤ β) (hαβ : α = 1 → α * γ < β) (hθ : -(α * γ) < θ) :
    IntegrableOn (fourParamProbDensity α β γ θ) (Ioi (0 : ℝ)) volume :=
  (integrableOn_fourParamDensity hα0 hα1 hβ hαβ hθ).const_mul (Real.Gamma (β + θ))

/-- Integration against `fourParamMeasure` reduces to an integral over $(0, \infty)$ against
`fourParamDensity`. -/
theorem integral_fourParamMeasure_eq_setIntegral {α β γ θ : ℝ} (hα0 : 0 < α) (hα1 : α ≤ 1)
    (hβ : α * γ ≤ β) (hαβ : α = 1 → α * γ < β) (hθ : -(α * γ) < θ) (f : ℝ → ℝ) :
    ∫ t, f t ∂(fourParamMeasure α β γ θ) =
      ∫ t in Ioi (0 : ℝ), f t * fourParamDensity α β γ θ t := by
  rw [fourParamMeasure_eq_withDensity]
  exact integral_withDensity_ofReal_eq_setIntegral_Ioi
    (measurable_fourParamDensity hα0 hα1 hβ hαβ θ)
    (fourParamDensity_nonneg hα0 hα1 hβ hαβ hθ) (fun _ ht ↦ fourParamDensity_of_nonpos ht) f

/-- Integration against `fourParamProbMeasure` reduces to an integral over $(0, \infty)$ against
`fourParamProbDensity`. -/
theorem integral_fourParamProbMeasure_eq_setIntegral {α β γ θ : ℝ} (hα0 : 0 < α) (hα1 : α ≤ 1)
    (hβ : α * γ ≤ β) (hαβ : α = 1 → α * γ < β) (hθ : -(α * γ) < θ) (f : ℝ → ℝ) :
    ∫ t, f t ∂(fourParamProbMeasure α β γ θ) =
      ∫ t in Ioi (0 : ℝ), f t * fourParamProbDensity α β γ θ t := by
  rw [fourParamProbMeasure_def]
  exact integral_withDensity_ofReal_eq_setIntegral_Ioi
    (measurable_fourParamProbDensity hα0 hα1 hβ hαβ θ)
    (fourParamProbDensity_nonneg hα0 hα1 hβ hαβ hθ)
    (fun _ ht ↦ fourParamProbDensity_of_nonpos ht) f

/-- Integrability against `fourParamProbMeasure` reduces to half-line integrability against
`fourParamProbDensity` on $(0, \infty)$. -/
theorem integrable_fourParamProbMeasure_iff {α β γ θ : ℝ} (hα0 : 0 < α) (hα1 : α ≤ 1)
    (hβ : α * γ ≤ β) (hαβ : α = 1 → α * γ < β) (hθ : -(α * γ) < θ) {f : ℝ → ℝ} :
    Integrable f (fourParamProbMeasure α β γ θ) ↔
      IntegrableOn (fun t : ℝ ↦ f t * fourParamProbDensity α β γ θ t) (Ioi (0 : ℝ)) volume := by
  rw [fourParamProbMeasure_def, integrable_withDensity_iff
      (measurable_fourParamProbDensity hα0 hα1 hβ hαβ θ).ennreal_ofReal
      (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top),
    ← integrable_indicator_iff measurableSet_Ioi]
  have hcongr : (Ioi (0 : ℝ)).indicator (fun t ↦ f t * fourParamProbDensity α β γ θ t) =
      fun t ↦ f t * (ENNReal.ofReal (fourParamProbDensity α β γ θ t)).toReal := by
    ext t
    rw [ENNReal.toReal_ofReal (fourParamProbDensity_nonneg hα0 hα1 hβ hαβ hθ t)]
    by_cases ht : 0 < t
    · simp [ht]
    · simp [ht, fourParamProbDensity_of_nonpos (not_lt.mp ht)]
  rw [hcongr]

/-- `fourParamMeasure α β γ θ` is a finite measure on $\mathbb{R}$. -/
theorem isFiniteMeasure_fourParamMeasure {α β γ θ : ℝ} (hα0 : 0 < α) (hα1 : α ≤ 1)
    (hβ : α * γ ≤ β) (hαβ : α = 1 → α * γ < β) (hθ : -(α * γ) < θ) :
    IsFiniteMeasure (fourParamMeasure α β γ θ) := by
  rw [fourParamMeasure_def]
  exact isFiniteMeasure_threeParamMeasure hα0 hα1 (sub_nonneg.mpr hβ)
    (fun h ↦ sub_pos.mpr (hαβ h)) (fourParam_gamma_add_theta_div_pos hα0 hθ)

/-- `fourParamMeasureNNReal α β γ θ` is a finite measure on $\mathbb{R}_{\ge 0}$. -/
theorem isFiniteMeasure_fourParamMeasureNNReal {α β γ θ : ℝ} (hα0 : 0 < α) (hα1 : α ≤ 1)
    (hβ : α * γ ≤ β) (hαβ : α = 1 → α * γ < β) (hθ : -(α * γ) < θ) :
    IsFiniteMeasure (fourParamMeasureNNReal α β γ θ) := by
  let _ := isFiniteMeasure_fourParamMeasure hα0 hα1 hβ hαβ hθ
  rw [fourParamMeasureNNReal_def]
  infer_instance

/-- Unit-scale density formula for `fourParamDensity`: for $0 < \alpha \le 1$,
$\alpha \gamma \le \beta$ (strict when $\alpha = 1$), $-\alpha \gamma < \theta$, and $t > 0$,
$q_{\alpha, \beta, \theta}^\gamma(t) = \Gamma(\gamma + \theta/\alpha)^{-1}
\{I_+^{\beta - \alpha \gamma} f_\alpha(\cdot \mid 1)\}(t^{-1/\alpha})
t^{(\beta + \theta - 1)/\alpha - 1}$. -/
theorem fourParamDensity_eq_unitScale {α β γ θ t : ℝ} (hα0 : 0 < α) (hα1 : α ≤ 1)
    (hβ : α * γ ≤ β) (hαβ : α = 1 → α * γ < β) (hθ : -(α * γ) < θ) (ht : 0 < t) :
    fourParamDensity α β γ θ t =
      (Real.Gamma (γ + θ / α))⁻¹ *
        rlStable α (β - α * γ) 1 (t ^ (-(1 / α))) * t ^ ((β + θ - 1) / α - 1) := by
  rw [fourParamDensity_def, threeParamDensity_eq_unitScale hα0 hα1 (sub_nonneg.mpr hβ)
    (fun h ↦ sub_pos.mpr (hαβ h)) (fourParam_gamma_add_theta_div_pos hα0 hθ) ht]
  have hexp : γ + θ / α + (β - α * γ - 1) / α - 1 = (β + θ - 1) / α - 1 := by
    field_simp [hα0.ne']
    ring
  rw [hexp]

/-- Density specialization when $\beta - \alpha \gamma = 0$, $0 < \alpha < 1$, and
$-\alpha \gamma < \theta$. -/
theorem fourParamDensity_eq_of_sub_eq_zero {α β γ θ t : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    (hβ0 : β - α * γ = 0) (hθ : -(α * γ) < θ) (ht : 0 < t) :
    fourParamDensity α β γ θ t =
      (Real.Gamma (γ + θ / α))⁻¹ *
        oneSidedStableDensity α 1 (t ^ (-(1 / α))) * t ^ ((β + θ - 1) / α - 1) := by
  rw [fourParamDensity_eq_unitScale hα0 hα1.le (by linarith) (fun h ↦ absurd h hα1.ne) hθ ht,
    hβ0, rlStable_zero_order hα1]

/-- Density specialization when $\beta - \alpha \gamma = 1 - \alpha$, $0 < \alpha < 1$, and
$-\alpha \gamma < \theta$. -/
theorem fourParamDensity_eq_of_sub_eq_one_sub {α β γ θ t : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    (hβ1 : β - α * γ = 1 - α) (hθ : -(α * γ) < θ) (ht : 0 < t) :
    fourParamDensity α β γ θ t =
      (Real.Gamma (γ + θ / α))⁻¹ * (1 / α) *
        oneSidedStableDensity α 1 (t ^ (-(1 / α))) * t ^ ((β + θ - 2) / α - 1) := by
  rw [fourParamDensity_eq_unitScale hα0 hα1.le (by linarith) (fun h ↦ absurd h hα1.ne) hθ ht, hβ1]
  have h1 := (mul_oneSidedStableDensity_eq_rlStable hα0 hα1 one_pos
    (Real.rpow_nonneg ht.le (-(1 / α)))).1
  have hrl : rlStable α (1 - α) 1 (t ^ (-(1 / α))) =
      (1 / α) * oneSidedStableDensity α 1 (t ^ (-(1 / α))) * t ^ (-(1 / α)) := by
    have heq : α * rlStable α (1 - α) 1 (t ^ (-(1 / α))) =
        t ^ (-(1 / α)) * oneSidedStableDensity α 1 (t ^ (-(1 / α))) := by
      rw [h1, mul_one]
    calc rlStable α (1 - α) 1 (t ^ (-(1 / α)))
        = α⁻¹ * (α * rlStable α (1 - α) 1 (t ^ (-(1 / α)))) := by
            rw [← mul_assoc, inv_mul_cancel₀ hα0.ne', one_mul]
      _ = (1 / α) * oneSidedStableDensity α 1 (t ^ (-(1 / α))) * t ^ (-(1 / α)) := by
            rw [heq, one_div]
            ring
  have hpow : t ^ (-(1 / α)) * t ^ ((β + θ - 1) / α - 1) = t ^ ((β + θ - 2) / α - 1) := by
    rw [← Real.rpow_add ht]
    congr 1
    field_simp [hα0.ne']
    ring
  rw [hrl]
  calc (Real.Gamma (γ + θ / α))⁻¹ *
          ((1 / α) * oneSidedStableDensity α 1 (t ^ (-(1 / α))) * t ^ (-(1 / α))) *
          t ^ ((β + θ - 1) / α - 1)
      = (Real.Gamma (γ + θ / α))⁻¹ * (1 / α) * oneSidedStableDensity α 1 (t ^ (-(1 / α))) *
          (t ^ (-(1 / α)) * t ^ ((β + θ - 1) / α - 1)) := by ring
    _ = (Real.Gamma (γ + θ / α))⁻¹ * (1 / α) * oneSidedStableDensity α 1 (t ^ (-(1 / α))) *
          t ^ ((β + θ - 2) / α - 1) := by rw [hpow]

/-- Unit-scale density formula for `fourParamProbDensity` for $0 < \alpha \le 1$,
$\alpha \gamma \le \beta$ (strict when $\alpha = 1$), $-\alpha \gamma < \theta$, and $t > 0$. -/
theorem fourParamProbDensity_eq_unitScale {α β γ θ t : ℝ} (hα0 : 0 < α) (hα1 : α ≤ 1)
    (hβ : α * γ ≤ β) (hαβ : α = 1 → α * γ < β) (hθ : -(α * γ) < θ) (ht : 0 < t) :
    fourParamProbDensity α β γ θ t =
      Real.Gamma (β + θ) * (Real.Gamma (γ + θ / α))⁻¹ *
        rlStable α (β - α * γ) 1 (t ^ (-(1 / α))) * t ^ ((β + θ - 1) / α - 1) := by
  rw [fourParamProbDensity_def, fourParamDensity_eq_unitScale hα0 hα1 hβ hαβ hθ ht]
  ring

/-- Probability density specialization when $\beta - \alpha \gamma = 0$, $0 < \alpha < 1$, and
$-\alpha \gamma < \theta$. -/
theorem fourParamProbDensity_eq_of_sub_eq_zero {α β γ θ t : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    (hβ0 : β - α * γ = 0) (hθ : -(α * γ) < θ) (ht : 0 < t) :
    fourParamProbDensity α β γ θ t =
      Real.Gamma (β + θ) * (Real.Gamma (γ + θ / α))⁻¹ *
        oneSidedStableDensity α 1 (t ^ (-(1 / α))) * t ^ ((β + θ - 1) / α - 1) := by
  rw [fourParamProbDensity_def, fourParamDensity_eq_of_sub_eq_zero hα0 hα1 hβ0 hθ ht]
  ring

/-- Probability density specialization when $\beta - \alpha \gamma = 1 - \alpha$, $0 < \alpha < 1$,
and $-\alpha \gamma < \theta$. -/
theorem fourParamProbDensity_eq_of_sub_eq_one_sub {α β γ θ t : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    (hβ1 : β - α * γ = 1 - α) (hθ : -(α * γ) < θ) (ht : 0 < t) :
    fourParamProbDensity α β γ θ t =
      Real.Gamma (β + θ) * (Real.Gamma (γ + θ / α))⁻¹ * (1 / α) *
        oneSidedStableDensity α 1 (t ^ (-(1 / α))) * t ^ ((β + θ - 2) / α - 1) := by
  rw [fourParamProbDensity_def, fourParamDensity_eq_of_sub_eq_one_sub hα0 hα1 hβ1 hθ ht]
  ring

/-! ### 2. Corollary 1.1: Laplace Representation and Complete Monotonicity -/

/-- **Corollary 1.1**: for $0 < \alpha \le 1$, $\alpha \gamma \le \beta$
(strict when $\alpha = 1$), $-\alpha \gamma < \theta$, and $\lambda \ge 0$, the Prabhakar function
$\lambda \mapsto E_{\alpha, \beta + \theta}^{\gamma + \theta/\alpha}(-\lambda)$ is the Laplace
transform of `fourParamMeasure α β γ θ`. -/
theorem prabhakar_fourParam_eq_laplace {α β γ θ lam : ℝ} (hα0 : 0 < α) (hα1 : α ≤ 1)
    (hβ : α * γ ≤ β) (hαβ : α = 1 → α * γ < β) (hθ : -(α * γ) < θ) (hlam : 0 ≤ lam) :
    Real.prabhakar α (β + θ) (γ + θ / α) (-lam) =
      ∫ t, Real.exp (-(lam * t)) ∂(fourParamMeasure α β γ θ) := by
  rw [← prabhakarKernelNeg_at_one,
    prabhakarKernelNeg_fourParam_eq_rlMixture hα0 hα1 hβ hαβ hθ hlam one_pos,
    rlMixture_at_one_eq_laplace hα0 hα1 (sub_nonneg.mpr hβ) (fun h ↦ sub_pos.mpr (hαβ h))
      (fourParam_gamma_add_theta_div_pos hα0 hθ) lam,
    fourParamMeasure_def]

/-- Explicit integral representation of $E_{\alpha, \beta + \theta}^{\gamma + \theta/\alpha}
(-\lambda)$ for $\lambda \ge 0$. -/
theorem prabhakar_fourParam_eq_integral_explicit {α β γ θ lam : ℝ} (hα0 : 0 < α) (hα1 : α ≤ 1)
    (hβ : α * γ ≤ β) (hαβ : α = 1 → α * γ < β) (hθ : -(α * γ) < θ) (hlam : 0 ≤ lam) :
    Real.prabhakar α (β + θ) (γ + θ / α) (-lam) =
      (Real.Gamma (γ + θ / α))⁻¹ *
        ∫ t in Ioi (0 : ℝ),
          Real.exp (-(lam * t)) * rlStable α (β - α * γ) t 1 * t ^ (γ + θ / α - 1) := by
  rw [prabhakar_fourParam_eq_laplace hα0 hα1 hβ hαβ hθ hlam,
    integral_fourParamMeasure_eq_setIntegral hα0 hα1 hβ hαβ hθ, ← integral_const_mul]
  refine setIntegral_congr_fun measurableSet_Ioi fun t (ht : 0 < t) ↦ ?_
  rw [fourParamDensity_of_pos ht]
  ring

/-- Unit-scale integral representation of $E_{\alpha, \beta + \theta}^{\gamma + \theta/\alpha}
(-\lambda)$ for $\lambda \ge 0$. -/
theorem prabhakar_fourParam_eq_integral_unitScale {α β γ θ lam : ℝ} (hα0 : 0 < α) (hα1 : α ≤ 1)
    (hβ : α * γ ≤ β) (hαβ : α = 1 → α * γ < β) (hθ : -(α * γ) < θ) (hlam : 0 ≤ lam) :
    Real.prabhakar α (β + θ) (γ + θ / α) (-lam) =
      (Real.Gamma (γ + θ / α))⁻¹ *
        ∫ t in Ioi (0 : ℝ),
          Real.exp (-(lam * t)) * rlStable α (β - α * γ) 1 (t ^ (-(1 / α))) *
            t ^ ((β + θ - 1) / α - 1) := by
  rw [prabhakar_fourParam_eq_laplace hα0 hα1 hβ hαβ hθ hlam,
    integral_fourParamMeasure_eq_setIntegral hα0 hα1 hβ hαβ hθ, ← integral_const_mul]
  refine setIntegral_congr_fun measurableSet_Ioi fun t (ht : 0 < t) ↦ ?_
  rw [fourParamDensity_eq_unitScale hα0 hα1 hβ hαβ hθ ht]
  ring

/-- Integral representation of $E_{\alpha, \beta + \theta}^{\gamma + \theta/\alpha}(-\lambda)$
when $\beta - \alpha \gamma = 0$ and $0 < \alpha < 1$. -/
theorem prabhakar_fourParam_eq_of_sub_eq_zero {α β γ θ lam : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    (hβ0 : β - α * γ = 0) (hθ : -(α * γ) < θ) (hlam : 0 ≤ lam) :
    Real.prabhakar α (β + θ) (γ + θ / α) (-lam) =
      (Real.Gamma (γ + θ / α))⁻¹ *
        ∫ t in Ioi (0 : ℝ),
          Real.exp (-(lam * t)) * oneSidedStableDensity α 1 (t ^ (-(1 / α))) *
            t ^ ((β + θ - 1) / α - 1) := by
  rw [prabhakar_fourParam_eq_laplace hα0 hα1.le (by linarith) (fun h ↦ absurd h hα1.ne) hθ hlam,
    integral_fourParamMeasure_eq_setIntegral hα0 hα1.le (by linarith)
      (fun h ↦ absurd h hα1.ne) hθ, ← integral_const_mul]
  refine setIntegral_congr_fun measurableSet_Ioi fun t (ht : 0 < t) ↦ ?_
  rw [fourParamDensity_eq_of_sub_eq_zero hα0 hα1 hβ0 hθ ht]
  ring

/-- Integral representation of $E_{\alpha, \beta + \theta}^{\gamma + \theta/\alpha}(-\lambda)$
when $\beta - \alpha \gamma = 1 - \alpha$ and $0 < \alpha < 1$. -/
theorem prabhakar_fourParam_eq_of_sub_eq_one_sub {α β γ θ lam : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    (hβ1 : β - α * γ = 1 - α) (hθ : -(α * γ) < θ) (hlam : 0 ≤ lam) :
    Real.prabhakar α (β + θ) (γ + θ / α) (-lam) =
      (Real.Gamma (γ + θ / α))⁻¹ * (1 / α) *
        ∫ t in Ioi (0 : ℝ),
          Real.exp (-(lam * t)) * oneSidedStableDensity α 1 (t ^ (-(1 / α))) *
            t ^ ((β + θ - 2) / α - 1) := by
  rw [prabhakar_fourParam_eq_laplace hα0 hα1.le (by linarith) (fun h ↦ absurd h hα1.ne) hθ hlam,
    integral_fourParamMeasure_eq_setIntegral hα0 hα1.le (by linarith)
      (fun h ↦ absurd h hα1.ne) hθ, ← integral_const_mul]
  refine setIntegral_congr_fun measurableSet_Ioi fun t (ht : 0 < t) ↦ ?_
  rw [fourParamDensity_eq_of_sub_eq_one_sub hα0 hα1 hβ1 hθ ht]
  ring

/-- `fourParamMeasureNNReal α β γ θ` represents
$\lambda \mapsto E_{\alpha, \beta + \theta}^{\gamma + \theta/\alpha}(-\lambda)$ via
`TauCeti.RepresentsLaplace`. -/
theorem representsLaplace_fourParamMeasureNNReal {α β γ θ : ℝ} (hα0 : 0 < α) (hα1 : α ≤ 1)
    (hβ : α * γ ≤ β) (hαβ : α = 1 → α * γ < β) (hθ : -(α * γ) < θ) :
    TauCeti.RepresentsLaplace (fourParamMeasureNNReal α β γ θ)
      (fun lam ↦ Real.prabhakar α (β + θ) (γ + θ / α) (-lam)) := by
  rw [TauCeti.representsLaplace_iff]
  refine ⟨isFiniteMeasure_fourParamMeasureNNReal hα0 hα1 hβ hαβ hθ, fun lam hlam ↦ ?_⟩
  rw [fourParamMeasureNNReal_def,
    laplaceTransform_toNNRealMeasure (fourParamMeasure_Iio_zero α β γ θ),
    prabhakar_fourParam_eq_laplace hα0 hα1 hβ hαβ hθ hlam]

/-- Dirac boundary of Corollary 1.1 ($\alpha = 1$, $\beta = \gamma$, $\nu = 0$): for
$\gamma + \theta > 0$ and all $\lambda \in \mathbb{R}$,
$E_{1, \gamma + \theta}^{\gamma + \theta/1}(-\lambda) = \Gamma(\gamma + \theta)^{-1} e^{-\lambda}
= \int e^{-\lambda t}\,d(\Gamma(\gamma + \theta)^{-1} \delta_1)(t)$. -/
theorem prabhakar_one_dirac_eq_laplace {γ θ : ℝ} (hγθ : 0 < γ + θ) (lam : ℝ) :
    Real.prabhakar 1 (γ + θ) (γ + θ / 1) (-lam) =
      ∫ t, Real.exp (-(lam * t)) ∂
        ((ENNReal.ofReal (Real.Gamma (γ + θ))⁻¹) • Measure.dirac (1 : ℝ)) := by
  have hGnn : 0 ≤ (Real.Gamma (γ + θ))⁻¹ := inv_nonneg.mpr (Real.Gamma_pos_of_pos hγθ).le
  rw [div_one, prabhakar_one_eq_gamma_inv_mul_exp hγθ (-lam), integral_smul_measure,
    ENNReal.toReal_ofReal hGnn, integral_dirac, smul_eq_mul, mul_one]

/-- In the Dirac boundary $\alpha = 1, \beta = \gamma$ ($\gamma + \theta > 0$), the scaled Dirac
measure $\Gamma(\gamma + \theta)^{-1} \delta_1$ on $\mathbb{R}_{\ge 0}$ represents
$\lambda \mapsto E_{1, \gamma + \theta}^{\gamma + \theta/1}(-\lambda)$ via
`TauCeti.RepresentsLaplace`. -/
theorem representsLaplace_one_dirac {γ θ : ℝ} (hγθ : 0 < γ + θ) :
    TauCeti.RepresentsLaplace
      ((ENNReal.ofReal (Real.Gamma (γ + θ))⁻¹) • Measure.dirac (1 : ℝ≥0))
      (fun lam ↦ Real.prabhakar 1 (γ + θ) (γ + θ / 1) (-lam)) := by
  set c : ℝ≥0 := ⟨(Real.Gamma (γ + θ))⁻¹, inv_nonneg.mpr (Real.Gamma_pos_of_pos hγθ).le⟩
  have hrep : TauCeti.RepresentsLaplace ((c : ℝ≥0∞) • Measure.dirac (1 : ℝ≥0))
      (fun lam : ℝ ↦ (c : ℝ) * Real.exp (-(lam * ((1 : ℝ≥0) : ℝ)))) :=
    (TauCeti.representsLaplace_dirac (1 : ℝ≥0)).smul c
  have hcoe : (c : ℝ≥0∞) = ENNReal.ofReal (Real.Gamma (γ + θ))⁻¹ := by
    exact (ENNReal.ofReal_eq_coe_nnreal c.2).symm
  rw [hcoe] at hrep
  refine hrep.congr fun lam _ ↦ ?_
  have hc : (c : ℝ) = (Real.Gamma (γ + θ))⁻¹ := rfl
  dsimp only
  rw [div_one, prabhakar_one_eq_gamma_inv_mul_exp hγθ (-lam), hc, NNReal.coe_one, mul_one]

/-- Complete monotonicity on $[0, \infty)$ of
$\lambda \mapsto E_{1, \gamma + \theta}^{\gamma + \theta/1}(-\lambda)$ in the Dirac boundary
case $\gamma + \theta > 0$. -/
theorem isContinuousCompletelyMonotoneOnIoi_prabhakar_one_dirac {γ θ : ℝ} (hγθ : 0 < γ + θ) :
    TauCeti.IsContinuousCompletelyMonotoneOnIoi
      (fun lam ↦ Real.prabhakar 1 (γ + θ) (γ + θ / 1) (-lam)) :=
  (representsLaplace_one_dirac hγθ).isContinuousCompletelyMonotoneOnIoi

/-- Complete monotonicity on $(0, \infty)$ of
$\lambda \mapsto E_{1, \gamma + \theta}^{\gamma + \theta/1}(-\lambda)$ in the Dirac boundary
case $\gamma + \theta > 0$. -/
theorem isCompletelyMonotoneOnIoi_prabhakar_one_dirac {γ θ : ℝ} (hγθ : 0 < γ + θ) :
    TauCeti.IsCompletelyMonotoneOnIoi
      (fun lam ↦ Real.prabhakar 1 (γ + θ) (γ + θ / 1) (-lam)) :=
  (isContinuousCompletelyMonotoneOnIoi_prabhakar_one_dirac hγθ).isCompletelyMonotoneOnIoi

/-- Complete monotonicity on $[0, \infty)$ of
$\lambda \mapsto E_{\alpha, \beta + \theta}^{\gamma + \theta/\alpha}(-\lambda)$ across the full
parameter domain $0 < \alpha \le 1$, $\alpha \gamma \le \beta$, $-\alpha \gamma < \theta$
(including the Dirac boundary $\alpha = 1, \beta = \gamma$). -/
theorem isContinuousCompletelyMonotoneOnIoi_prabhakar_fourParam {α β γ θ : ℝ} (hα0 : 0 < α)
    (hα1 : α ≤ 1) (hβ : α * γ ≤ β) (hθ : -(α * γ) < θ) :
    TauCeti.IsContinuousCompletelyMonotoneOnIoi
      (fun lam ↦ Real.prabhakar α (β + θ) (γ + θ / α) (-lam)) := by
  by_cases hdirac : α = 1 ∧ α * γ = β
  · rcases hdirac with ⟨rfl, hβ_eq⟩
    rw [one_mul] at hβ_eq
    subst hβ_eq
    have hγθ : 0 < γ + θ := by linarith
    exact isContinuousCompletelyMonotoneOnIoi_prabhakar_one_dirac hγθ
  · have hαβ : α = 1 → α * γ < β := fun h1 ↦ lt_of_le_of_ne hβ fun heq ↦ hdirac ⟨h1, heq⟩
    exact (representsLaplace_fourParamMeasureNNReal hα0 hα1 hβ hαβ
      hθ).isContinuousCompletelyMonotoneOnIoi

/-- Complete monotonicity on $(0, \infty)$ of
$\lambda \mapsto E_{\alpha, \beta + \theta}^{\gamma + \theta/\alpha}(-\lambda)$ across the full
parameter domain $0 < \alpha \le 1$, $\alpha \gamma \le \beta$, $-\alpha \gamma < \theta$. -/
theorem isCompletelyMonotoneOnIoi_prabhakar_fourParam {α β γ θ : ℝ} (hα0 : 0 < α)
    (hα1 : α ≤ 1) (hβ : α * γ ≤ β) (hθ : -(α * γ) < θ) :
    TauCeti.IsCompletelyMonotoneOnIoi
      (fun lam ↦ Real.prabhakar α (β + θ) (γ + θ / α) (-lam)) :=
  (isContinuousCompletelyMonotoneOnIoi_prabhakar_fourParam hα0 hα1 hβ
    hθ).isCompletelyMonotoneOnIoi

/-! ### 3. Corollary 1.2: Normalization, Probability Measure, and Moments -/

/-- Exact total mass of `fourParamDensity α β γ θ` on $(0, \infty)$:
$\int_0^\infty q_{\alpha, \beta, \theta}^\gamma(t)\,dt = \Gamma(\beta + \theta)^{-1}$. -/
theorem integral_fourParamDensity_eq {α β γ θ : ℝ} (hα0 : 0 < α) (hα1 : α ≤ 1) (hβ : α * γ ≤ β)
    (hαβ : α = 1 → α * γ < β) (hθ : -(α * γ) < θ) :
    ∫ t in Ioi (0 : ℝ), fourParamDensity α β γ θ t = (Real.Gamma (β + θ))⁻¹ := by
  have heq : (β - α * γ) + α * (γ + θ / α) = β + θ := by
    field_simp [hα0.ne']
    ring
  rw [show fourParamDensity α β γ θ = threeParamDensity α (β - α * γ) (γ + θ / α) from rfl,
    integral_threeParamDensity_eq hα0 hα1 (sub_nonneg.mpr hβ) (fun h ↦ sub_pos.mpr (hαβ h))
      (fourParam_gamma_add_theta_div_pos hα0 hθ), heq]

/-- Total mass of `fourParamMeasure α β γ θ` equals $\Gamma(\beta + \theta)^{-1}$. -/
theorem fourParamMeasure_univ {α β γ θ : ℝ} (hα0 : 0 < α) (hα1 : α ≤ 1) (hβ : α * γ ≤ β)
    (hαβ : α = 1 → α * γ < β) (hθ : -(α * γ) < θ) :
    fourParamMeasure α β γ θ Set.univ = ENNReal.ofReal (Real.Gamma (β + θ))⁻¹ := by
  rw [fourParamMeasure_eq_withDensity, withDensity_apply _ MeasurableSet.univ,
    Measure.restrict_univ]
  have hsplit : ∫⁻ t, ENNReal.ofReal (fourParamDensity α β γ θ t) =
      ∫⁻ t in Ioi (0 : ℝ), ENNReal.ofReal (fourParamDensity α β γ θ t) := by
    rw [← lintegral_indicator measurableSet_Ioi]
    refine lintegral_congr fun t ↦ ?_
    by_cases ht : 0 < t
    · simp [ht]
    · simp [ht, fourParamDensity_of_nonpos (not_lt.mp ht)]
  rw [hsplit, ← ofReal_integral_eq_lintegral_ofReal
      (integrableOn_fourParamDensity hα0 hα1 hβ hαβ hθ)
      (ae_restrict_of_forall_mem measurableSet_Ioi fun t _ ↦
        fourParamDensity_nonneg hα0 hα1 hβ hαβ hθ t),
    integral_fourParamDensity_eq hα0 hα1 hβ hαβ hθ]

/-- Normalization of `fourParamProbDensity α β γ θ` on $(0, \infty)$:
$\int_0^\infty p_{\alpha, \beta, \theta}^\gamma(t)\,dt = 1$. -/
theorem integral_fourParamProbDensity_eq {α β γ θ : ℝ} (hα0 : 0 < α) (hα1 : α ≤ 1)
    (hβ : α * γ ≤ β) (hαβ : α = 1 → α * γ < β) (hθ : -(α * γ) < θ) :
    ∫ t in Ioi (0 : ℝ), fourParamProbDensity α β γ θ t = 1 := by
  have hG : Real.Gamma (β + θ) ≠ 0 :=
    (Real.Gamma_pos_of_pos (fourParam_beta_add_theta_pos hβ hθ)).ne'
  rw [show fourParamProbDensity α β γ θ = fun t ↦ Real.Gamma (β + θ) * fourParamDensity α β γ θ t
      from rfl,
    integral_const_mul, integral_fourParamDensity_eq hα0 hα1 hβ hαβ hθ, mul_inv_cancel₀ hG]

/-- `fourParamProbMeasure α β γ θ` has total mass $1$. -/
theorem fourParamProbMeasure_univ {α β γ θ : ℝ} (hα0 : 0 < α) (hα1 : α ≤ 1) (hβ : α * γ ≤ β)
    (hαβ : α = 1 → α * γ < β) (hθ : -(α * γ) < θ) :
    fourParamProbMeasure α β γ θ Set.univ = 1 := by
  have hGnn : 0 ≤ Real.Gamma (β + θ) :=
    (Real.Gamma_pos_of_pos (fourParam_beta_add_theta_pos hβ hθ)).le
  have hGne : Real.Gamma (β + θ) ≠ 0 :=
    (Real.Gamma_pos_of_pos (fourParam_beta_add_theta_pos hβ hθ)).ne'
  rw [fourParamProbMeasure_eq_smul hβ hθ, smul_apply, smul_eq_mul,
    fourParamMeasure_univ hα0 hα1 hβ hαβ hθ, ← ENNReal.ofReal_mul hGnn,
    mul_inv_cancel₀ hGne, ENNReal.ofReal_one]

/-- `fourParamProbMeasure α β γ θ` is a probability measure on $\mathbb{R}$. -/
theorem isProbabilityMeasure_fourParamProbMeasure {α β γ θ : ℝ} (hα0 : 0 < α) (hα1 : α ≤ 1)
    (hβ : α * γ ≤ β) (hαβ : α = 1 → α * γ < β) (hθ : -(α * γ) < θ) :
    IsProbabilityMeasure (fourParamProbMeasure α β γ θ) :=
  ⟨fourParamProbMeasure_univ hα0 hα1 hβ hαβ hθ⟩

/-- `fourParamProbMeasureNNReal α β γ θ` is a probability measure on $\mathbb{R}_{\ge 0}$. -/
theorem isProbabilityMeasure_fourParamProbMeasureNNReal {α β γ θ : ℝ} (hα0 : 0 < α) (hα1 : α ≤ 1)
    (hβ : α * γ ≤ β) (hαβ : α = 1 → α * γ < β) (hθ : -(α * γ) < θ) :
    IsProbabilityMeasure (fourParamProbMeasureNNReal α β γ θ) := by
  let _ := isProbabilityMeasure_fourParamProbMeasure hα0 hα1 hβ hαβ hθ
  rw [fourParamProbMeasureNNReal_def]
  infer_instance

/-- **Corollary 1.2 (Laplace transform of the probability law)**: for $\lambda \ge 0$,
$\Gamma(\beta + \theta) E_{\alpha, \beta + \theta}^{\gamma + \theta/\alpha}(-\lambda) =
\int_0^\infty e^{-\lambda t}\,dP_{\alpha, \beta, \theta}^\gamma(t)$. -/
theorem laplace_fourParamProbMeasure {α β γ θ lam : ℝ} (hα0 : 0 < α) (hα1 : α ≤ 1)
    (hβ : α * γ ≤ β) (hαβ : α = 1 → α * γ < β) (hθ : -(α * γ) < θ) (hlam : 0 ≤ lam) :
    Real.Gamma (β + θ) * Real.prabhakar α (β + θ) (γ + θ / α) (-lam) =
      ∫ t, Real.exp (-(lam * t)) ∂(fourParamProbMeasure α β γ θ) := by
  have hGnn : 0 ≤ Real.Gamma (β + θ) :=
    (Real.Gamma_pos_of_pos (fourParam_beta_add_theta_pos hβ hθ)).le
  rw [fourParamProbMeasure_eq_smul hβ hθ, integral_smul_measure, ENNReal.toReal_ofReal hGnn,
    smul_eq_mul, prabhakar_fourParam_eq_laplace hα0 hα1 hβ hαβ hθ hlam]

/-- `fourParamProbMeasureNNReal α β γ θ` represents
$\lambda \mapsto \Gamma(\beta + \theta) E_{\alpha, \beta + \theta}^{\gamma + \theta/\alpha}
(-\lambda)$ via `TauCeti.RepresentsLaplace`. -/
theorem representsLaplace_fourParamProbMeasureNNReal {α β γ θ : ℝ} (hα0 : 0 < α) (hα1 : α ≤ 1)
    (hβ : α * γ ≤ β) (hαβ : α = 1 → α * γ < β) (hθ : -(α * γ) < θ) :
    TauCeti.RepresentsLaplace (fourParamProbMeasureNNReal α β γ θ)
      (fun lam ↦ Real.Gamma (β + θ) * Real.prabhakar α (β + θ) (γ + θ / α) (-lam)) := by
  set c : ℝ≥0 := ⟨Real.Gamma (β + θ),
    (Real.Gamma_pos_of_pos (fourParam_beta_add_theta_pos hβ hθ)).le⟩
  have hcoe : (c : ℝ≥0∞) = ENNReal.ofReal (Real.Gamma (β + θ)) :=
    (ENNReal.ofReal_eq_coe_nnreal c.2).symm
  rw [fourParamProbMeasureNNReal_eq_smul hβ hθ, ← hcoe]
  exact (representsLaplace_fourParamMeasureNNReal hα0 hα1 hβ hαβ hθ).smul c

/-- Complete monotonicity on $[0, \infty)$ of
$\lambda \mapsto \Gamma(\beta + \theta) E_{\alpha, \beta + \theta}^{\gamma + \theta/\alpha}
(-\lambda)$ across the full parameter domain $0 < \alpha \le 1$, $\alpha \gamma \le \beta$,
$-\alpha \gamma < \theta$. -/
theorem isContinuousCompletelyMonotoneOnIoi_gamma_mul_prabhakar_fourParam {α β γ θ : ℝ}
    (hα0 : 0 < α) (hα1 : α ≤ 1) (hβ : α * γ ≤ β) (hθ : -(α * γ) < θ) :
    TauCeti.IsContinuousCompletelyMonotoneOnIoi
      (fun lam ↦ Real.Gamma (β + θ) * Real.prabhakar α (β + θ) (γ + θ / α) (-lam)) := by
  by_cases hdirac : α = 1 ∧ α * γ = β
  · rcases hdirac with ⟨rfl, hβ_eq⟩
    rw [one_mul] at hβ_eq
    subst hβ_eq
    have hγθ : 0 < γ + θ := by linarith
    have hrep : TauCeti.RepresentsLaplace (Measure.dirac (1 : ℝ≥0))
        (fun lam ↦ Real.Gamma (γ + θ) * Real.prabhakar 1 (γ + θ) (γ + θ / 1) (-lam)) := by
      refine (TauCeti.representsLaplace_dirac (1 : ℝ≥0)).congr fun lam _ ↦ ?_
      dsimp only
      rw [div_one, prabhakar_one_eq_gamma_inv_mul_exp hγθ (-lam), NNReal.coe_one, mul_one,
        ← mul_assoc, mul_inv_cancel₀ (Real.Gamma_pos_of_pos hγθ).ne', one_mul]
    exact hrep.isContinuousCompletelyMonotoneOnIoi
  · have hαβ : α = 1 → α * γ < β := fun h1 ↦ lt_of_le_of_ne hβ fun heq ↦ hdirac ⟨h1, heq⟩
    exact (representsLaplace_fourParamProbMeasureNNReal hα0 hα1 hβ hαβ
      hθ).isContinuousCompletelyMonotoneOnIoi

/-- Complete monotonicity on $(0, \infty)$ of
$\lambda \mapsto \Gamma(\beta + \theta) E_{\alpha, \beta + \theta}^{\gamma + \theta/\alpha}
(-\lambda)$ across the full parameter domain $0 < \alpha \le 1$, $\alpha \gamma \le \beta$,
$-\alpha \gamma < \theta$. -/
theorem isCompletelyMonotoneOnIoi_gamma_mul_prabhakar_fourParam {α β γ θ : ℝ}
    (hα0 : 0 < α) (hα1 : α ≤ 1) (hβ : α * γ ≤ β) (hθ : -(α * γ) < θ) :
    TauCeti.IsCompletelyMonotoneOnIoi
      (fun lam ↦ Real.Gamma (β + θ) * Real.prabhakar α (β + θ) (γ + θ / α) (-lam)) :=
  (isContinuousCompletelyMonotoneOnIoi_gamma_mul_prabhakar_fourParam hα0 hα1 hβ
    hθ).isCompletelyMonotoneOnIoi

/-- Parameter-shift identity for power-tilted four-parameter densities: for $\alpha > 0$,
$\alpha \gamma \le \beta$, $-\alpha \gamma < \theta$, $q > -\gamma - \theta/\alpha$, and $t > 0$,
$t^q p_{\alpha, \beta, \theta}^\gamma(t) =
\frac{\Gamma(\beta + \theta)\,\Gamma(\gamma + q + \theta/\alpha)}
{\Gamma(\gamma + \theta/\alpha)\,\Gamma(\beta + \alpha q + \theta)}
p_{\alpha, \beta, \alpha q + \theta}^\gamma(t)$. -/
theorem rpow_mul_fourParamProbDensity {α β γ θ q t : ℝ} (hα0 : 0 < α) (hβ : α * γ ≤ β)
    (hθ : -(α * γ) < θ) (hq : -(γ + θ / α) < q) (ht : 0 < t) :
    t ^ q * fourParamProbDensity α β γ θ t =
      (Real.Gamma (β + θ) * Real.Gamma (γ + q + θ / α) /
        (Real.Gamma (γ + θ / α) * Real.Gamma (β + α * q + θ))) *
        fourParamProbDensity α β γ (α * q + θ) t := by
  have hθ' : -(α * γ) < α * q + θ := fourParam_shift_theta_admissible hα0 hq
  have hG_θ : Real.Gamma (γ + θ / α) ≠ 0 :=
    (Real.Gamma_pos_of_pos (fourParam_gamma_add_theta_div_pos hα0 hθ)).ne'
  have hG_q : Real.Gamma (γ + q + θ / α) ≠ 0 :=
    (Real.Gamma_pos_of_pos (by linarith : 0 < γ + q + θ / α)).ne'
  have hG_βq : Real.Gamma (β + α * q + θ) ≠ 0 :=
    (Real.Gamma_pos_of_pos (by linarith : 0 < β + α * q + θ)).ne'
  have harg : γ + (α * q + θ) / α = γ + q + θ / α := by
    field_simp [hα0.ne']
    ring
  have hpow : t ^ q * t ^ (γ + θ / α - 1) = t ^ (γ + q + θ / α - 1) := by
    rw [← Real.rpow_add ht]
    congr 1
    ring
  have hcancel : Real.Gamma (γ + q + θ / α) * (Real.Gamma (γ + q + θ / α))⁻¹ *
      ((Real.Gamma (β + α * q + θ))⁻¹ * Real.Gamma (β + α * q + θ)) *
      ((Real.Gamma (γ + θ / α))⁻¹ * Real.Gamma (γ + θ / α)) = 1 := by
    rw [mul_inv_cancel₀ hG_q, inv_mul_cancel₀ hG_βq, inv_mul_cancel₀ hG_θ, mul_one, mul_one]
  rw [fourParamProbDensity_of_pos ht, fourParamProbDensity_of_pos ht, harg,
    show β + (α * q + θ) = β + α * q + θ by ring,
    div_eq_mul_inv (Real.Gamma (β + θ) * Real.Gamma (γ + q + θ / α)), mul_inv]
  calc t ^ q * (Real.Gamma (β + θ) * (Real.Gamma (γ + θ / α))⁻¹ *
          rlStable α (β - α * γ) t 1 * t ^ (γ + θ / α - 1))
      = Real.Gamma (β + θ) * (Real.Gamma (γ + θ / α))⁻¹ * rlStable α (β - α * γ) t 1 *
          (t ^ q * t ^ (γ + θ / α - 1)) * 1 := by ring
    _ = Real.Gamma (β + θ) * (Real.Gamma (γ + θ / α))⁻¹ * rlStable α (β - α * γ) t 1 *
          t ^ (γ + q + θ / α - 1) *
          (Real.Gamma (γ + q + θ / α) * (Real.Gamma (γ + q + θ / α))⁻¹ *
            ((Real.Gamma (β + α * q + θ))⁻¹ * Real.Gamma (β + α * q + θ)) *
            ((Real.Gamma (γ + θ / α))⁻¹ * Real.Gamma (γ + θ / α))) := by
          rw [hpow, hcancel]
    _ = Real.Gamma (β + θ) * Real.Gamma (γ + q + θ / α) *
          ((Real.Gamma (γ + θ / α))⁻¹ * (Real.Gamma (β + α * q + θ))⁻¹) *
          (Real.Gamma (β + α * q + θ) * (Real.Gamma (γ + q + θ / α))⁻¹ *
            rlStable α (β - α * γ) t 1 * t ^ (γ + q + θ / α - 1)) *
          ((Real.Gamma (γ + θ / α))⁻¹ * Real.Gamma (γ + θ / α)) := by ring
    _ = Real.Gamma (β + θ) * Real.Gamma (γ + q + θ / α) *
          ((Real.Gamma (γ + θ / α))⁻¹ * (Real.Gamma (β + α * q + θ))⁻¹) *
          (Real.Gamma (β + α * q + θ) * (Real.Gamma (γ + q + θ / α))⁻¹ *
            rlStable α (β - α * γ) t 1 * t ^ (γ + q + θ / α - 1)) := by
          rw [inv_mul_cancel₀ hG_θ, mul_one]

/-- Half-line integrability of $t \mapsto e^{-\lambda t} t^q p_{\alpha, \beta, \theta}^\gamma(t)$
on $(0, \infty)$ for $\lambda \ge 0$ and $q > -\gamma - \theta/\alpha$. -/
theorem integrableOn_exp_neg_mul_rpow_fourParamProbDensity {α β γ θ q lam : ℝ} (hα0 : 0 < α)
    (hα1 : α ≤ 1) (hβ : α * γ ≤ β) (hαβ : α = 1 → α * γ < β) (hθ : -(α * γ) < θ)
    (hq : -(γ + θ / α) < q) (hlam : 0 ≤ lam) :
    IntegrableOn
      (fun t : ℝ ↦ Real.exp (-(lam * t)) * t ^ q * fourParamProbDensity α β γ θ t)
      (Ioi (0 : ℝ)) volume := by
  have hθ' : -(α * γ) < α * q + θ := fourParam_shift_theta_admissible hα0 hq
  set C : ℝ := Real.Gamma (β + θ) * Real.Gamma (γ + q + θ / α) /
    (Real.Gamma (γ + θ / α) * Real.Gamma (β + α * q + θ))
  have hCnn : 0 ≤ C := by
    have h1 : 0 < Real.Gamma (β + θ) := Real.Gamma_pos_of_pos (fourParam_beta_add_theta_pos hβ hθ)
    have h2 : 0 < Real.Gamma (γ + q + θ / α) := Real.Gamma_pos_of_pos (by linarith)
    have h3 : 0 < Real.Gamma (γ + θ / α) :=
      Real.Gamma_pos_of_pos (fourParam_gamma_add_theta_div_pos hα0 hθ)
    have h4 : 0 < Real.Gamma (β + α * q + θ) := Real.Gamma_pos_of_pos (by linarith)
    positivity
  have hmeas : AEStronglyMeasurable
      (fun t : ℝ ↦ Real.exp (-(lam * t)) * t ^ q * fourParamProbDensity α β γ θ t)
      (volume.restrict (Ioi (0 : ℝ))) :=
    (((Real.continuous_exp.comp (continuous_const.mul continuous_id).neg).measurable.mul
        (measurable_id.pow_const q)).mul
      (measurable_fourParamProbDensity hα0 hα1 hβ hαβ θ)).aestronglyMeasurable
  have hdom : IntegrableOn (fun t : ℝ ↦ C * fourParamProbDensity α β γ (α * q + θ) t)
      (Ioi (0 : ℝ)) volume :=
    (integrableOn_fourParamProbDensity hα0 hα1 hβ hαβ hθ').const_mul C
  refine hdom.mono' hmeas ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t (ht : 0 < t)
  have hnn : 0 ≤ Real.exp (-(lam * t)) * t ^ q * fourParamProbDensity α β γ θ t :=
    mul_nonneg (mul_nonneg (Real.exp_pos _).le (Real.rpow_nonneg ht.le q))
      (fourParamProbDensity_nonneg hα0 hα1 hβ hαβ hθ t)
  rw [Real.norm_of_nonneg hnn, mul_assoc, rpow_mul_fourParamProbDensity hα0 hβ hθ hq ht,
    ← mul_assoc, mul_comm (Real.exp (-(lam * t))) C, mul_assoc]
  exact mul_le_mul_of_nonneg_left
    (mul_le_of_le_one_left (fourParamProbDensity_nonneg hα0 hα1 hβ hαβ hθ' t)
      (Real.exp_le_one_iff.mpr (by nlinarith)))
    hCnn

/-- Integrability of $t \mapsto e^{-\lambda t} t^q$ against `fourParamProbMeasure α β γ θ` for
$\lambda \ge 0$ and $q > -\gamma - \theta/\alpha$. -/
theorem integrable_exp_neg_mul_rpow_fourParamProbMeasure {α β γ θ q lam : ℝ} (hα0 : 0 < α)
    (hα1 : α ≤ 1) (hβ : α * γ ≤ β) (hαβ : α = 1 → α * γ < β) (hθ : -(α * γ) < θ)
    (hq : -(γ + θ / α) < q) (hlam : 0 ≤ lam) :
    Integrable (fun t : ℝ ↦ Real.exp (-(lam * t)) * t ^ q) (fourParamProbMeasure α β γ θ) :=
  (integrable_fourParamProbMeasure_iff hα0 hα1 hβ hαβ hθ).mpr
    (integrableOn_exp_neg_mul_rpow_fourParamProbDensity hα0 hα1 hβ hαβ hθ hq hlam)

/-- **Corollary 1.2**: for $\lambda \ge 0$ and
$q > -\gamma - \theta/\alpha$,
$\int_0^\infty e^{-\lambda t} t^q\,dP_{\alpha, \beta, \theta}^\gamma(t) =
\frac{\Gamma(\beta + \theta)\,\Gamma(\gamma + q + \theta/\alpha)}{\Gamma(\gamma + \theta/\alpha)}
E_{\alpha, \beta + \alpha q + \theta}^{\gamma + q + \theta/\alpha}(-\lambda)$. -/
theorem laplace_rpow_fourParamProbMeasure {α β γ θ q lam : ℝ} (hα0 : 0 < α) (hα1 : α ≤ 1)
    (hβ : α * γ ≤ β) (hαβ : α = 1 → α * γ < β) (hθ : -(α * γ) < θ)
    (hq : -(γ + θ / α) < q) (hlam : 0 ≤ lam) :
    ∫ t, Real.exp (-(lam * t)) * t ^ q ∂(fourParamProbMeasure α β γ θ) =
      (Real.Gamma (β + θ) * Real.Gamma (γ + q + θ / α) / Real.Gamma (γ + θ / α)) *
        Real.prabhakar α (β + α * q + θ) (γ + q + θ / α) (-lam) := by
  have hθ' : -(α * γ) < α * q + θ := fourParam_shift_theta_admissible hα0 hq
  have hG_βq : Real.Gamma (β + α * q + θ) ≠ 0 :=
    (Real.Gamma_pos_of_pos (by linarith : 0 < β + α * q + θ)).ne'
  have harg : γ + (α * q + θ) / α = γ + q + θ / α := by
    field_simp [hα0.ne']
    ring
  set C : ℝ := Real.Gamma (β + θ) * Real.Gamma (γ + q + θ / α) /
    (Real.Gamma (γ + θ / α) * Real.Gamma (β + α * q + θ))
  have hcongr :
      ∫ t in Ioi (0 : ℝ),
        (Real.exp (-(lam * t)) * t ^ q) * fourParamProbDensity α β γ θ t =
      C * ∫ t in Ioi (0 : ℝ),
        Real.exp (-(lam * t)) * fourParamProbDensity α β γ (α * q + θ) t := by
    rw [← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioi fun t (ht : 0 < t) ↦ ?_
    rw [mul_assoc, rpow_mul_fourParamProbDensity hα0 hβ hθ hq ht]
    ring
  rw [integral_fourParamProbMeasure_eq_setIntegral hα0 hα1 hβ hαβ hθ, hcongr,
    ← integral_fourParamProbMeasure_eq_setIntegral hα0 hα1 hβ hαβ hθ',
    ← laplace_fourParamProbMeasure hα0 hα1 hβ hαβ hθ' hlam,
    show β + (α * q + θ) = β + α * q + θ by ring, harg]
  dsimp only [C]
  rw [div_eq_mul_inv (Real.Gamma (β + θ) * Real.Gamma (γ + q + θ / α)), mul_inv, ← mul_assoc]
  calc Real.Gamma (β + θ) * Real.Gamma (γ + q + θ / α) *
          ((Real.Gamma (γ + θ / α))⁻¹ * (Real.Gamma (β + α * q + θ))⁻¹) *
          Real.Gamma (β + α * q + θ) *
          Real.prabhakar α (β + α * q + θ) (γ + q + θ / α) (-lam)
      = Real.Gamma (β + θ) * Real.Gamma (γ + q + θ / α) * (Real.Gamma (γ + θ / α))⁻¹ *
          ((Real.Gamma (β + α * q + θ))⁻¹ * Real.Gamma (β + α * q + θ)) *
          Real.prabhakar α (β + α * q + θ) (γ + q + θ / α) (-lam) := by ring
    _ = (Real.Gamma (β + θ) * Real.Gamma (γ + q + θ / α) / Real.Gamma (γ + θ / α)) *
          Real.prabhakar α (β + α * q + θ) (γ + q + θ / α) (-lam) := by
          rw [inv_mul_cancel₀ hG_βq, mul_one,
            ← div_eq_mul_inv (Real.Gamma (β + θ) * Real.Gamma (γ + q + θ / α))]

/-- Nonnegativity in `\label{eq:ML4parCM}`: for $\lambda \ge 0$ and
$q > -\gamma - \theta/\alpha$,
$0 \le \frac{\Gamma(\beta + \theta)\,\Gamma(\gamma + q + \theta/\alpha)}
{\Gamma(\gamma + \theta/\alpha)}
E_{\alpha, \beta + \alpha q + \theta}^{\gamma + q + \theta/\alpha}(-\lambda)$. -/
theorem laplace_rpow_fourParamProbMeasure_nonneg {α β γ θ q lam : ℝ} (hα0 : 0 < α)
    (hα1 : α ≤ 1) (hβ : α * γ ≤ β) (hαβ : α = 1 → α * γ < β) (hθ : -(α * γ) < θ)
    (hq : -(γ + θ / α) < q) (hlam : 0 ≤ lam) :
    0 ≤ (Real.Gamma (β + θ) * Real.Gamma (γ + q + θ / α) / Real.Gamma (γ + θ / α)) *
      Real.prabhakar α (β + α * q + θ) (γ + q + θ / α) (-lam) := by
  rw [← laplace_rpow_fourParamProbMeasure hα0 hα1 hβ hαβ hθ hq hlam]
  refine integral_nonneg_of_ae ?_
  have hnonneg : ∀ᵐ t ∂(fourParamProbMeasure α β γ θ), 0 ≤ t := by
    rw [ae_iff]
    have hset : {a : ℝ | ¬ 0 ≤ a} = Iio 0 := by ext a; simp [not_le]
    rw [hset]
    exact fourParamProbMeasure_Iio_zero α β γ θ
  filter_upwards [hnonneg] with t ht
  exact mul_nonneg (Real.exp_pos _).le (Real.rpow_nonneg ht q)

/-- Fractional-moment integrability against `fourParamProbMeasure α β γ θ` for
$q > -\gamma - \theta/\alpha$. -/
theorem integrable_rpow_fourParamProbMeasure {α β γ θ q : ℝ} (hα0 : 0 < α) (hα1 : α ≤ 1)
    (hβ : α * γ ≤ β) (hαβ : α = 1 → α * γ < β) (hθ : -(α * γ) < θ)
    (hq : -(γ + θ / α) < q) :
    Integrable (fun t : ℝ ↦ t ^ q) (fourParamProbMeasure α β γ θ) := by
  simpa using integrable_exp_neg_mul_rpow_fourParamProbMeasure hα0 hα1 hβ hαβ hθ hq le_rfl

/-- Exact fractional $q$-th moment of `fourParamProbMeasure α β γ θ` for
$q > -\gamma - \theta/\alpha$. -/
theorem moment_rpow_fourParamProbMeasure {α β γ θ q : ℝ} (hα0 : 0 < α) (hα1 : α ≤ 1)
    (hβ : α * γ ≤ β) (hαβ : α = 1 → α * γ < β) (hθ : -(α * γ) < θ)
    (hq : -(γ + θ / α) < q) :
    ∫ t, t ^ q ∂(fourParamProbMeasure α β γ θ) =
      (Real.Gamma (β + θ) * Real.Gamma (γ + q + θ / α)) /
        (Real.Gamma (γ + θ / α) * Real.Gamma (β + α * q + θ)) := by
  have h := laplace_rpow_fourParamProbMeasure hα0 hα1 hβ hαβ hθ hq le_rfl
  simp only [zero_mul, neg_zero, Real.exp_zero, one_mul, Real.prabhakar_zero] at h
  rw [h, div_eq_mul_inv, div_eq_mul_inv, div_eq_mul_inv, mul_inv]
  ring

/-- Natural-number moment integrability against `fourParamProbMeasure α β γ θ` for all
$n \in \mathbb{N}$. -/
theorem integrable_pow_fourParamProbMeasure {α β γ θ : ℝ} (hα0 : 0 < α) (hα1 : α ≤ 1)
    (hβ : α * γ ≤ β) (hαβ : α = 1 → α * γ < β) (hθ : -(α * γ) < θ) (n : ℕ) :
    Integrable (fun t : ℝ ↦ t ^ n) (fourParamProbMeasure α β γ θ) := by
  have hq : -(γ + θ / α) < (n : ℝ) :=
    lt_of_lt_of_le (neg_lt_zero.mpr (fourParam_gamma_add_theta_div_pos hα0 hθ))
      (Nat.cast_nonneg n)
  simpa only [Real.rpow_natCast] using
    integrable_rpow_fourParamProbMeasure hα0 hα1 hβ hαβ hθ hq

/-- **Corollary 1.2**: for all $n \in \mathbb{N}$, the $n$-th moment
of `fourParamProbMeasure α β γ θ` is
$\int_0^\infty t^n\,dP_{\alpha, \beta, \theta}^\gamma(t) =
\frac{\Gamma(\beta + \theta)\,\Gamma(\gamma + n + \theta/\alpha)}
{\Gamma(\gamma + \theta/\alpha)\,\Gamma(\beta + \alpha n + \theta)}$. -/
theorem moment_fourParamProbMeasure {α β γ θ : ℝ} (hα0 : 0 < α) (hα1 : α ≤ 1) (hβ : α * γ ≤ β)
    (hαβ : α = 1 → α * γ < β) (hθ : -(α * γ) < θ) (n : ℕ) :
    ∫ t, t ^ n ∂(fourParamProbMeasure α β γ θ) =
      (Real.Gamma (β + θ) * Real.Gamma (γ + n + θ / α)) /
        (Real.Gamma (γ + θ / α) * Real.Gamma (β + α * n + θ)) := by
  have hq : -(γ + θ / α) < (n : ℝ) :=
    lt_of_lt_of_le (neg_lt_zero.mpr (fourParam_gamma_add_theta_div_pos hα0 hθ))
      (Nat.cast_nonneg n)
  simpa only [Real.rpow_natCast] using
    moment_rpow_fourParamProbMeasure hα0 hα1 hβ hαβ hθ hq

/-- Natural-number moment integrability against `fourParamProbMeasureNNReal α β γ θ`. -/
theorem integrable_pow_fourParamProbMeasureNNReal {α β γ θ : ℝ} (hα0 : 0 < α) (hα1 : α ≤ 1)
    (hβ : α * γ ≤ β) (hαβ : α = 1 → α * γ < β) (hθ : -(α * γ) < θ) (n : ℕ) :
    Integrable (fun t : ℝ≥0 ↦ (t : ℝ) ^ n) (fourParamProbMeasureNNReal α β γ θ) := by
  rw [fourParamProbMeasureNNReal_def,
    integrable_pow_toNNRealMeasure_iff (fourParamProbMeasure_Iio_zero α β γ θ)]
  exact integrable_pow_fourParamProbMeasure hα0 hα1 hβ hαβ hθ n

/-- Exact $n$-th moment of `fourParamProbMeasureNNReal α β γ θ` on $\mathbb{R}_{\ge 0}$. -/
theorem moment_fourParamProbMeasureNNReal {α β γ θ : ℝ} (hα0 : 0 < α) (hα1 : α ≤ 1)
    (hβ : α * γ ≤ β) (hαβ : α = 1 → α * γ < β) (hθ : -(α * γ) < θ) (n : ℕ) :
    ∫ t : ℝ≥0, (t : ℝ) ^ n ∂(fourParamProbMeasureNNReal α β γ θ) =
      (Real.Gamma (β + θ) * Real.Gamma (γ + n + θ / α)) /
        (Real.Gamma (γ + θ / α) * Real.Gamma (β + α * n + θ)) := by
  rw [fourParamProbMeasureNNReal_def,
    integral_pow_toNNRealMeasure (fourParamProbMeasure_Iio_zero α β γ θ),
    moment_fourParamProbMeasure hα0 hα1 hβ hαβ hθ n]

/-- Dirac boundary probability Laplace identity
($\alpha = 1, \beta = \gamma, \gamma + \theta > 0$):
$\Gamma(\gamma + \theta) E_{1, \gamma + \theta}^{\gamma + \theta/1}(-\lambda) =
\int e^{-\lambda t}\,d\delta_1(t)$. -/
theorem laplace_one_dirac_prob {γ θ : ℝ} (hγθ : 0 < γ + θ) (lam : ℝ) :
    Real.Gamma (γ + θ) * Real.prabhakar 1 (γ + θ) (γ + θ / 1) (-lam) =
      ∫ t, Real.exp (-(lam * t)) ∂(Measure.dirac (1 : ℝ)) := by
  rw [div_one, prabhakar_one_eq_gamma_inv_mul_exp hγθ (-lam), ← mul_assoc,
    mul_inv_cancel₀ (Real.Gamma_pos_of_pos hγθ).ne', one_mul, integral_dirac, mul_one]

/-- Dirac boundary probability representation on $\mathbb{R}_{\ge 0}$: `Measure.dirac 1`
represents $\lambda \mapsto \Gamma(\gamma + \theta)
E_{1, \gamma + \theta}^{\gamma + \theta/1}(-\lambda)$ when $\gamma + \theta > 0$. -/
theorem representsLaplace_one_dirac_prob {γ θ : ℝ} (hγθ : 0 < γ + θ) :
    TauCeti.RepresentsLaplace (Measure.dirac (1 : ℝ≥0))
      (fun lam ↦ Real.Gamma (γ + θ) * Real.prabhakar 1 (γ + θ) (γ + θ / 1) (-lam)) := by
  refine (TauCeti.representsLaplace_dirac (1 : ℝ≥0)).congr fun lam _ ↦ ?_
  dsimp only
  rw [div_one, prabhakar_one_eq_gamma_inv_mul_exp hγθ (-lam), NNReal.coe_one, mul_one,
    ← mul_assoc, mul_inv_cancel₀ (Real.Gamma_pos_of_pos hγθ).ne', one_mul]

/-- Fractional power-tilted Laplace identity in the Dirac boundary ($\alpha = 1, \beta = \gamma$)
for $\gamma + \theta > 0$ and $q > -\gamma - \theta$. -/
theorem laplace_rpow_one_dirac_prob {γ θ q : ℝ} (hγθ : 0 < γ + θ) (hq : -(γ + θ / 1) < q)
    (lam : ℝ) :
    ∫ t, Real.exp (-(lam * t)) * t ^ q ∂(Measure.dirac (1 : ℝ)) =
      (Real.Gamma (γ + θ) * Real.Gamma (γ + q + θ / 1) / Real.Gamma (γ + θ / 1)) *
        Real.prabhakar 1 (γ + 1 * q + θ) (γ + q + θ / 1) (-lam) := by
  have hpos : 0 < γ + q + θ := by
    rw [div_one] at hq
    linarith
  have hG1 : Real.Gamma (γ + θ) ≠ 0 := (Real.Gamma_pos_of_pos hγθ).ne'
  have hG2 : Real.Gamma (γ + q + θ) ≠ 0 := (Real.Gamma_pos_of_pos hpos).ne'
  rw [integral_dirac, mul_one, Real.one_rpow, mul_one, div_one, one_mul,
    prabhakar_one_eq_gamma_inv_mul_exp hpos (-lam)]
  have hc : Real.Gamma (γ + θ) * Real.Gamma (γ + q + θ) / Real.Gamma (γ + θ) *
      (Real.Gamma (γ + q + θ))⁻¹ = 1 := by
    rw [div_eq_mul_inv (Real.Gamma (γ + θ) * Real.Gamma (γ + q + θ))]
    calc Real.Gamma (γ + θ) * Real.Gamma (γ + q + θ) * (Real.Gamma (γ + θ))⁻¹ *
            (Real.Gamma (γ + q + θ))⁻¹
        = (Real.Gamma (γ + θ) * (Real.Gamma (γ + θ))⁻¹) *
            (Real.Gamma (γ + q + θ) * (Real.Gamma (γ + q + θ))⁻¹) := by ring
      _ = 1 := by rw [mul_inv_cancel₀ hG1, mul_inv_cancel₀ hG2, mul_one]
  calc Real.exp (-lam) = 1 * Real.exp (-lam) := (one_mul _).symm
    _ = _ := by rw [← hc]; ring

/-- Natural-number moments in the Dirac boundary ($\alpha = 1, \beta = \gamma$) equal $1$,
matching the Gamma-ratio formula in Corollary 1.2. -/
theorem moment_one_dirac_prob {γ θ : ℝ} (hγθ : 0 < γ + θ) (n : ℕ) :
    ∫ t, t ^ n ∂(Measure.dirac (1 : ℝ)) =
      (Real.Gamma (γ + θ) * Real.Gamma (γ + n + θ / 1)) /
        (Real.Gamma (γ + θ / 1) * Real.Gamma (γ + 1 * n + θ)) := by
  have hpos : 0 < γ + (n : ℝ) + θ := by
    have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    linarith
  have hG1 : Real.Gamma (γ + θ) ≠ 0 := (Real.Gamma_pos_of_pos hγθ).ne'
  have hG2 : Real.Gamma (γ + n + θ) ≠ 0 := (Real.Gamma_pos_of_pos hpos).ne'
  rw [integral_dirac, one_pow, div_one, one_mul]
  field_simp [hG1, hG2]

end Papers.arxiv_2304_00526
