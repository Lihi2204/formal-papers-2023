module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Nomvelo Karabo Sibisi, "Stable Densities, Fractional Integrals and the Mittag-Leffler Function",
arXiv:2304.00526v1 (2023), https://arxiv.org/abs/2304.00526v1. Original paper copyright (c) 2023
Nomvelo Karabo Sibisi, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original author is implied. See README.md. -/

public import Papers.arxiv_2304_00526.FourParamDistribution

import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Probability.Distributions.Stable.Cdf

/-!
# Special Cases: Pollard, Three-Parameter Prabhakar, and Generalized Mittag-Leffler Laws

This module formalizes Sections 4 and 5 (specializations $\theta = 0$ and $\theta \ne 0$) of
Nomvelo Karabo Sibisi, *Stable Densities, Fractional Integrals and the Mittag-Leffler Function*
(`arXiv:2304.00526v1`), under standard Lean axioms.

## Main declarations

- **Section 4.1 (Pollard / 1-parameter Mittag-Leffler case, $\beta = \gamma = 1$, $\theta = 0$)**:
  `pollardDensity`, `pollardMeasure`, `pollardMeasureNNReal`,
  `mittagLefflerOne_neg_mul_rpow_eq_explicit`, `mittagLefflerOne_neg_mul_rpow_eq_unitScale`,
  `mittagLefflerOne_neg_eq_laplace`, `representsLaplace_pollardMeasureNNReal`,
  `isContinuousCompletelyMonotoneOnIoi_mittagLefflerOne_neg`,
  `isCompletelyMonotoneOnIoi_mittagLefflerOne_neg`, `moment_rpow_pollardMeasure`,
  `moment_pollardMeasure`, `cdf_pollardMeasure_of_nonpos`,
  `cdf_pollardMeasure_eq_one_sub_oneSidedStableCdf`,
  `cdf_pollardMeasure_eq_one_sub_oneSidedStableCdf_scale`,
  `cdf_pollardMeasure_eq_integral_Ioi_stableDensity`, and
  `cdf_pollardMeasure_eq_one_sub_integral_stableDensity`.
- **Section 4.2 (Three-parameter Prabhakar case, $\beta \ge \alpha \gamma$, $\gamma > 0$,
  $\theta = 0$)**: `threeParamSpecialDensity`, `threeParamSpecialMeasure`,
  `threeParamSpecialMeasureNNReal`, `threeParamProbDensity`, `threeParamProbMeasure`,
  `threeParamProbMeasureNNReal`, `prabhakarKernelNeg_threeParam_eq_integral_explicit`,
  `prabhakarKernelNeg_threeParam_eq_integral_unitScale`, `prabhakar_threeParam_eq_laplace`,
  `representsLaplace_threeParamSpecialMeasureNNReal`,
  `isContinuousCompletelyMonotoneOnIoi_prabhakar_threeParam`,
  `isCompletelyMonotoneOnIoi_prabhakar_threeParam`, `laplace_threeParamProbMeasure`,
  `representsLaplace_threeParamProbMeasureNNReal`, `moment_threeParamProbMeasure`,
  `rlStable_unit_eq_integral_of_lt`, and `threeParam_conditionalDensity_scale`.
- **Section 5 (Generalized Mittag-Leffler distribution $\mathrm{ML}(\alpha, \theta)$,
  $\theta \ne 0$)**: `genMLDensity`, `genMLMeasure`, `genMLMeasureNNReal`, `genMLAltDensity`,
  `genMLAltMeasure`, `genMLAltMeasureNNReal`, `prabhakarKernelNeg_genML_eq_integral_explicit`,
  `prabhakarKernelNeg_genML_eq_integral_unitScale`, `laplace_genMLMeasure`,
  `representsLaplace_genMLMeasureNNReal`, `isContinuousCompletelyMonotoneOnIoi_genML`,
  `genMLDensity_eq_unitScale`, `genMLDensity_eq_rpow_mul_pollardDensity`,
  `laplace_rpow_genMLMeasure`, `moment_rpow_genMLMeasure`, `moment_genMLMeasure`,
  `genMLDensity_eq_unitScale_pos_theta`, `genMLDensity_eq_genMLAltDensity`,
  `genMLMeasure_eq_genMLAltMeasure`, `laplace_genMLMeasure_eq_alt`,
  `gamma_mul_prabhakar_genML_eq_alt`, `moment_genMLMeasure_pos_theta`, and
  `genMLMeasure_neg_theta_witness`.

## Source correspondence

* `MittagLeffler-RL.tex`:
  - `\label{sec:1par}`,
    `\label{eq:PollardDistribution}`: Section 4.1 declarations.
  - `\label{sec:3par}`,
    `\label{eq:rhostarstablef}`: Section 4.2 declarations.
  - `\label{sec:2par}`,
    `\label{eq:P2moments1}`: Section 5 declarations.

## Formalization Notes

None beyond the Theorem 1 origin boundary $x = 0$ when $\beta + \theta = 1$ (already noted in
`MainTheorem.lean`): `\label{eq:MLmixture}` holds on $(0, \infty)$, while at $x = 0$ the mixture
vanishes and $E_\alpha(0) = 1$. In Section 5, the Gamma-recursion forms `\label{eq:P2par4}` and
`\label{eq:P2moments1}` hold on $\theta > 0$ (where `genMLMeasure` coincides with
`genMLAltMeasure`), whereas `genMLMeasure` itself holds on the full range $\theta > -\alpha$
(`genMLMeasure_neg_theta_witness`).
-/

public section

namespace Papers.arxiv_2304_00526

open Filter MeasureTheory ProbabilityTheory Set Topology
open scoped ENNReal NNReal Real

/-! ### 1. Section 4.1: Pollard / 1-Parameter Mittag-Leffler ($\beta = \gamma = 1, \theta = 0$) -/

/-- Density of the Pollard (one-parameter Mittag-Leffler) probability distribution $P_\alpha$:
$p_\alpha(t) = p_{\alpha, 1, 0}^1(t)$. -/
noncomputable def pollardDensity (α t : ℝ) : ℝ :=
  fourParamProbDensity α 1 1 0 t

/-- Pollard (one-parameter Mittag-Leffler) probability measure $P_\alpha$ on $\mathbb{R}$. -/
noncomputable def pollardMeasure (α : ℝ) : Measure ℝ :=
  fourParamProbMeasure α 1 1 0

/-- Pollard probability measure on $\mathbb{R}_{\ge 0}$ for the `TauCeti.RepresentsLaplace`
interface. -/
noncomputable def pollardMeasureNNReal (α : ℝ) : Measure ℝ≥0 :=
  fourParamProbMeasureNNReal α 1 1 0

/-- Definitional unfolding of `pollardDensity`. -/
lemma pollardDensity_def (α t : ℝ) :
    pollardDensity α t = fourParamProbDensity α 1 1 0 t := by
  rw [pollardDensity]

/-- Definitional unfolding of `pollardMeasure`. -/
lemma pollardMeasure_def (α : ℝ) :
    pollardMeasure α = fourParamProbMeasure α 1 1 0 := by
  rw [pollardMeasure]

/-- Definitional unfolding of `pollardMeasureNNReal`. -/
lemma pollardMeasureNNReal_def (α : ℝ) :
    pollardMeasureNNReal α = fourParamProbMeasureNNReal α 1 1 0 := by
  rw [pollardMeasureNNReal]

/-- Identification of `pollardMeasureNNReal α` with `toNNRealMeasure (pollardMeasure α)`. -/
lemma pollardMeasureNNReal_eq_toNNRealMeasure (α : ℝ) :
    pollardMeasureNNReal α = toNNRealMeasure (pollardMeasure α) := by
  rw [pollardMeasureNNReal_def, fourParamProbMeasureNNReal_def, pollardMeasure_def]

/-- `withDensity` representation of `pollardMeasure α`. -/
lemma pollardMeasure_eq_withDensity (α : ℝ) :
    pollardMeasure α = volume.withDensity (fun t ↦ ENNReal.ofReal (pollardDensity α t)) := by
  rw [pollardMeasure_def, fourParamProbMeasure_def]
  simp_rw [pollardDensity_def]

@[simp, grind =]
lemma pollardDensity_of_pos {α t : ℝ} (ht : 0 < t) :
    pollardDensity α t = rlStable α (1 - α) t 1 := by
  rw [pollardDensity_def, fourParamProbDensity_of_pos ht, zero_div, add_zero, Real.Gamma_one,
    inv_one, mul_one, one_mul, mul_one, sub_self, Real.rpow_zero, mul_one]

@[simp, grind =]
lemma pollardDensity_of_nonpos {α t : ℝ} (ht : t ≤ 0) :
    pollardDensity α t = 0 := by
  rw [pollardDensity_def, fourParamProbDensity_of_nonpos ht]

/-- Conditional-scale formula for `pollardDensity`: for $0 < \alpha < 1$ and $t > 0$,
$p_\alpha(t) = \alpha^{-1} f_\alpha(1 \mid t)\, t^{-1}$. -/
theorem pollardDensity_of_pos_eq_scale {α t : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (ht : 0 < t) :
    pollardDensity α t = α⁻¹ * oneSidedStableDensity α t 1 * t⁻¹ := by
  rw [pollardDensity_of_pos ht]
  have h := (mul_oneSidedStableDensity_eq_rlStable hα0 hα1 ht zero_le_one).1
  rw [one_mul] at h
  have hnz : α * t ≠ 0 := mul_ne_zero hα0.ne' ht.ne'
  calc rlStable α (1 - α) t 1
      = (α * t)⁻¹ * (α * t * rlStable α (1 - α) t 1) := by
          rw [← mul_assoc, inv_mul_cancel₀ hnz, one_mul]
    _ = α⁻¹ * oneSidedStableDensity α t 1 * t⁻¹ := by
          rw [← h, mul_inv]
          ring

/-- Unit-scale formula for `pollardDensity`: for $0 < \alpha < 1$ and $t > 0$,
$p_\alpha(t) = \alpha^{-1} f_\alpha(t^{-1/\alpha})\, t^{-1/\alpha - 1}$. -/
theorem pollardDensity_of_pos_eq_unitScale {α t : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (ht : 0 < t) :
    pollardDensity α t =
      α⁻¹ * oneSidedStableDensity α 1 (t ^ (-(1 / α))) * t ^ (-(1 / α) - 1) := by
  rw [pollardDensity_def,
    fourParamProbDensity_eq_of_sub_eq_one_sub hα0 hα1 (by ring)
      (neg_lt_zero.mpr (mul_pos hα0 one_pos)) ht,
    zero_div, add_zero, Real.Gamma_one, inv_one, mul_one, one_mul, one_div]
  congr 2
  ring

/-- Pointwise nonnegativity of `pollardDensity` for $0 < \alpha < 1$. -/
lemma pollardDensity_nonneg {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (t : ℝ) :
    0 ≤ pollardDensity α t := by
  rw [pollardDensity_def]
  exact fourParamProbDensity_nonneg hα0 hα1.le (by linarith) (fun h ↦ absurd h hα1.ne)
    (by linarith) t

/-- Measurability of `pollardDensity α` for $0 < \alpha < 1$. -/
theorem measurable_pollardDensity {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) :
    Measurable (pollardDensity α) := by
  rw [show pollardDensity α = fourParamProbDensity α 1 1 0 from funext (pollardDensity_def α)]
  exact measurable_fourParamProbDensity hα0 hα1.le (by linarith) (fun h ↦ absurd h hα1.ne) 0

/-- Half-line integrability of `pollardDensity α` on $(0, \infty)$ for $0 < \alpha < 1$. -/
theorem integrableOn_pollardDensity {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) :
    IntegrableOn (pollardDensity α) (Ioi (0 : ℝ)) volume := by
  rw [show pollardDensity α = fourParamProbDensity α 1 1 0 from funext (pollardDensity_def α)]
  exact integrableOn_fourParamProbDensity hα0 hα1.le (by linarith) (fun h ↦ absurd h hα1.ne)
    (by linarith)

/-- Normalization of `pollardDensity α` on $(0, \infty)$ for $0 < \alpha < 1$. -/
theorem integral_pollardDensity_eq_one {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) :
    ∫ t in Ioi (0 : ℝ), pollardDensity α t = 1 := by
  rw [show pollardDensity α = fourParamProbDensity α 1 1 0 from funext (pollardDensity_def α)]
  exact integral_fourParamProbDensity_eq hα0 hα1.le (by linarith) (fun h ↦ absurd h hα1.ne)
    (by linarith)

/-- `pollardMeasure α` assigns zero mass to $(-\infty, 0]$. -/
theorem pollardMeasure_Iic_zero (α : ℝ) : pollardMeasure α (Iic 0) = 0 := by
  rw [pollardMeasure_def]
  exact fourParamProbMeasure_Iic_zero α 1 1 0

/-- `pollardMeasure α` assigns zero mass to $(-\infty, 0)$. -/
theorem pollardMeasure_Iio_zero (α : ℝ) : pollardMeasure α (Iio 0) = 0 := by
  rw [pollardMeasure_def]
  exact fourParamProbMeasure_Iio_zero α 1 1 0

/-- `pollardMeasure α` is a probability measure on $\mathbb{R}$ for $0 < \alpha < 1$. -/
theorem isProbabilityMeasure_pollardMeasure {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) :
    IsProbabilityMeasure (pollardMeasure α) := by
  rw [pollardMeasure_def]
  exact isProbabilityMeasure_fourParamProbMeasure hα0 hα1.le (by linarith)
    (fun h ↦ absurd h hα1.ne) (by linarith)

/-- `pollardMeasureNNReal α` is a probability measure on $\mathbb{R}_{\ge 0}$ for
$0 < \alpha < 1$. -/
theorem isProbabilityMeasure_pollardMeasureNNReal {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) :
    IsProbabilityMeasure (pollardMeasureNNReal α) := by
  rw [pollardMeasureNNReal_def]
  exact isProbabilityMeasure_fourParamProbMeasureNNReal hα0 hα1.le (by linarith)
    (fun h ↦ absurd h hα1.ne) (by linarith)

/-- Conditional-scale Gamma-mixture representation of $E_\alpha(-\lambda x^\alpha)$: for
$0 < \alpha < 1$, $\lambda \ge 0$, and $x > 0$,
$E_\alpha(-\lambda x^\alpha) = \frac{x}{\alpha} \int_0^\infty f_\alpha(x \mid t)\, t^{-1}
e^{-\lambda t}\,dt$. -/
theorem mittagLefflerOne_neg_mul_rpow_eq_explicit {α lam x : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    (hlam : 0 ≤ lam) (hx : 0 < x) :
    Real.mittagLefflerOne α (-lam * x ^ α) =
      (x / α) * ∫ t in Ioi (0 : ℝ),
        oneSidedStableDensity α t x * t⁻¹ * Real.exp (-(lam * t)) := by
  have h := prabhakarKernelNeg_fourParam_eq_explicit_of_sub_eq_one_sub (α := α) (β := 1) (γ := 1)
    (θ := 0) (lam := lam) (x := x) hα0 hα1 (by ring) (by linarith) hlam hx
  simp only [add_zero, zero_div, Real.Gamma_one, inv_one, one_mul,
    prabhakarKernelNeg_one_one] at h
  rw [h]
  congr 1
  refine setIntegral_congr_fun measurableSet_Ioi fun t (ht : 0 < t) ↦ ?_
  have hexp : (1 : ℝ) - 2 = -1 := by ring
  rw [hexp, Real.rpow_neg_one]

/-- Unit-scale Gamma-mixture representation of $E_\alpha(-\lambda x^\alpha)$: for
$0 < \alpha < 1$, $\lambda \ge 0$, and $x > 0$,
$E_\alpha(-\lambda x^\alpha) = \frac{x}{\alpha} \int_0^\infty
f_\alpha(x t^{-1/\alpha})\, t^{-1/\alpha - 1} e^{-\lambda t}\,dt$. -/
theorem mittagLefflerOne_neg_mul_rpow_eq_unitScale {α lam x : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    (hlam : 0 ≤ lam) (hx : 0 < x) :
    Real.mittagLefflerOne α (-lam * x ^ α) =
      (x / α) * ∫ t in Ioi (0 : ℝ),
        oneSidedStableDensity α 1 (x * t ^ (-(1 / α))) * t ^ (-(1 / α) - 1) *
          Real.exp (-(lam * t)) := by
  have h := prabhakarKernelNeg_fourParam_eq_of_sub_eq_one_sub (α := α) (β := 1) (γ := 1)
    (θ := 0) (lam := lam) (x := x) hα0 hα1 (by ring) (by linarith) hlam hx
  simp only [add_zero, zero_div, Real.Gamma_one, inv_one, one_mul,
    prabhakarKernelNeg_one_one] at h
  rw [h]
  congr 1
  refine setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ ?_
  have hexp : ((1 : ℝ) - 2) / α - 1 = -(1 / α) - 1 := by ring
  rw [hexp]

/-- Origin boundary comparison: for $\alpha > 0$, $E_\alpha(-\lambda \cdot 0^\alpha) = 1$,
whereas `rlMixture α (1 - α) 1 lam 0 = 0`. -/
theorem mittagLefflerOne_neg_mul_rpow_at_zero {α : ℝ} (hα0 : 0 < α) (hα1 : α ≤ 1) (lam : ℝ) :
    Real.mittagLefflerOne α (-lam * (0 : ℝ) ^ α) = 1 ∧
      rlMixture α (1 - α) 1 lam 0 = 0 := by
  refine ⟨?_, rlMixture_zero hα0 hα1 (by linarith) 1 lam⟩
  rw [Real.zero_rpow hα0.ne', mul_zero, Real.mittagLefflerOne_zero]

/-- **Pollard's Laplace representation**: for $0 < \alpha < 1$ and $\lambda \ge 0$,
$E_\alpha(-\lambda) = \int_0^\infty e^{-\lambda t}\,dP_\alpha(t)$. -/
theorem mittagLefflerOne_neg_eq_laplace {α lam : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (hlam : 0 ≤ lam) :
    Real.mittagLefflerOne α (-lam) = ∫ t, Real.exp (-(lam * t)) ∂(pollardMeasure α) := by
  have h := laplace_fourParamProbMeasure (α := α) (β := 1) (γ := 1) (θ := 0) (lam := lam)
    hα0 hα1.le (by linarith) (fun h ↦ absurd h hα1.ne) (by linarith) hlam
  simpa only [add_zero, zero_div, Real.Gamma_one, one_mul, prabhakar_one_one_eq_mittagLefflerOne,
    pollardMeasure_def] using h

/-- `pollardMeasureNNReal α` represents $\lambda \mapsto E_\alpha(-\lambda)$ via
`TauCeti.RepresentsLaplace` for $0 < \alpha < 1$. -/
theorem representsLaplace_pollardMeasureNNReal {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) :
    TauCeti.RepresentsLaplace (pollardMeasureNNReal α)
      (fun lam ↦ Real.mittagLefflerOne α (-lam)) := by
  have h := representsLaplace_fourParamProbMeasureNNReal (α := α) (β := 1) (γ := 1) (θ := 0)
    hα0 hα1.le (by linarith) (fun h ↦ absurd h hα1.ne) (by linarith)
  rw [← pollardMeasureNNReal_def] at h
  refine h.congr fun lam _ ↦ ?_
  dsimp only
  rw [zero_div, add_zero, Real.Gamma_one, one_mul, prabhakar_one_one_eq_mittagLefflerOne]

/-- At the boundary $\alpha = 1$, $E_1(-\lambda) = e^{-\lambda}$ is the Laplace transform of the
Dirac mass $\delta_1$ on $\mathbb{R}$. -/
theorem mittagLefflerOne_neg_one_eq_laplace_dirac (lam : ℝ) :
    Real.mittagLefflerOne 1 (-lam) = ∫ t, Real.exp (-(lam * t)) ∂(Measure.dirac (1 : ℝ)) := by
  rw [Real.mittagLefflerOne_one, integral_dirac, mul_one]

/-- At the boundary $\alpha = 1$, `Measure.dirac (1 : ℝ≥0)` represents
$\lambda \mapsto E_1(-\lambda)$ via `TauCeti.RepresentsLaplace`. -/
theorem representsLaplace_mittagLefflerOne_one :
    TauCeti.RepresentsLaplace (Measure.dirac (1 : ℝ≥0))
      (fun lam ↦ Real.mittagLefflerOne 1 (-lam)) := by
  refine (TauCeti.representsLaplace_dirac (1 : ℝ≥0)).congr fun lam _ ↦ ?_
  dsimp only
  rw [NNReal.coe_one, mul_one, Real.mittagLefflerOne_one]

/-- Complete monotonicity on $[0, \infty)$ of $\lambda \mapsto E_\alpha(-\lambda)$ for all
$0 < \alpha \le 1$. -/
theorem isContinuousCompletelyMonotoneOnIoi_mittagLefflerOne_neg {α : ℝ} (hα0 : 0 < α)
    (hα1 : α ≤ 1) :
    TauCeti.IsContinuousCompletelyMonotoneOnIoi (fun lam ↦ Real.mittagLefflerOne α (-lam)) := by
  rcases hα1.eq_or_lt with rfl | hlt
  · exact representsLaplace_mittagLefflerOne_one.isContinuousCompletelyMonotoneOnIoi
  · exact (representsLaplace_pollardMeasureNNReal hα0 hlt).isContinuousCompletelyMonotoneOnIoi

/-- Complete monotonicity on $(0, \infty)$ of $\lambda \mapsto E_\alpha(-\lambda)$ for all
$0 < \alpha \le 1$. -/
theorem isCompletelyMonotoneOnIoi_mittagLefflerOne_neg {α : ℝ} (hα0 : 0 < α) (hα1 : α ≤ 1) :
    TauCeti.IsCompletelyMonotoneOnIoi (fun lam ↦ Real.mittagLefflerOne α (-lam)) :=
  (isContinuousCompletelyMonotoneOnIoi_mittagLefflerOne_neg hα0 hα1).isCompletelyMonotoneOnIoi

/-- Fractional $q$-th moment integrability against `pollardMeasure α` for $0 < \alpha < 1$ and
$q > -1$. -/
theorem integrable_rpow_pollardMeasure {α q : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (hq : -1 < q) :
    Integrable (fun t : ℝ ↦ t ^ q) (pollardMeasure α) := by
  rw [pollardMeasure_def]
  exact integrable_rpow_fourParamProbMeasure hα0 hα1.le (by linarith) (fun h ↦ absurd h hα1.ne)
    (by linarith) (by simpa using hq)

/-- Exact fractional $q$-th moment of the Pollard distribution for $0 < \alpha < 1$ and $q > -1$:
$\int_0^\infty t^q\,dP_\alpha(t) = \Gamma(1 + q) / \Gamma(1 + \alpha q)$. -/
theorem moment_rpow_pollardMeasure {α q : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (hq : -1 < q) :
    ∫ t, t ^ q ∂(pollardMeasure α) = Real.Gamma (1 + q) / Real.Gamma (1 + α * q) := by
  have h := moment_rpow_fourParamProbMeasure (α := α) (β := 1) (γ := 1) (θ := 0) (q := q)
    hα0 hα1.le (by linarith) (fun h ↦ absurd h hα1.ne) (by linarith) (by simpa using hq)
  simpa only [add_zero, zero_div, Real.Gamma_one, one_mul, pollardMeasure_def] using h

/-- Exact $n$-th moment of the Pollard distribution for $0 < \alpha < 1$ and $n \in \mathbb{N}$:
$\int_0^\infty t^n\,dP_\alpha(t) = n! / \Gamma(1 + \alpha n)$. -/
theorem moment_pollardMeasure {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (n : ℕ) :
    ∫ t, t ^ n ∂(pollardMeasure α) = (n.factorial : ℝ) / Real.Gamma (1 + α * n) := by
  have hq : (-1 : ℝ) < (n : ℝ) := lt_of_lt_of_le (by norm_num) (Nat.cast_nonneg n)
  have h := moment_rpow_pollardMeasure hα0 hα1 hq
  simp only [Real.rpow_natCast] at h
  rw [h, add_comm 1 (n : ℝ), Real.Gamma_nat_eq_factorial]

/-- For $t \le 0$, the Pollard CDF vanishes: $P_\alpha(t) = 0$. -/
theorem cdf_pollardMeasure_of_nonpos {α t : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (ht : t ≤ 0) :
    ProbabilityTheory.cdf (pollardMeasure α) t = 0 := by
  let _ := isProbabilityMeasure_pollardMeasure hα0 hα1
  rw [ProbabilityTheory.cdf_eq_real, Measure.real_def]
  have hzero : pollardMeasure α (Iic t) = 0 :=
    measure_mono_null (Iic_subset_Iic.mpr ht) (pollardMeasure_Iic_zero α)
  rw [hzero, ENNReal.toReal_zero]

/-- Integral expression for the Pollard CDF on $[0, \infty)$: for $0 < \alpha < 1$ and $t \ge 0$,
$P_\alpha(t) = \int_{(0, t]} p_\alpha(u)\,du$. -/
theorem cdf_pollardMeasure_eq_integral_Ioc {α t : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (ht : 0 ≤ t) :
    ProbabilityTheory.cdf (pollardMeasure α) t = ∫ u in Ioc (0 : ℝ) t, pollardDensity α u := by
  let _ := isProbabilityMeasure_pollardMeasure hα0 hα1
  have hdisj : Disjoint (Iic (0 : ℝ)) (Ioc (0 : ℝ) t) :=
    disjoint_left.mpr fun _ hu1 hu2 ↦ not_lt_of_ge (mem_Iic.mp hu1) (mem_Ioc.mp hu2).1
  have hint : IntegrableOn (pollardDensity α) (Ioc (0 : ℝ) t) volume :=
    (integrableOn_pollardDensity hα0 hα1).mono_set Ioc_subset_Ioi_self
  rw [ProbabilityTheory.cdf_eq_real, Measure.real_def, ← Iic_union_Ioc_eq_Iic ht,
    measure_union hdisj measurableSet_Ioc, pollardMeasure_Iic_zero, zero_add,
    pollardMeasure_eq_withDensity, withDensity_apply _ measurableSet_Ioc,
    ← ofReal_integral_eq_lintegral_ofReal hint
      (ae_restrict_of_forall_mem measurableSet_Ioc fun u _ ↦ pollardDensity_nonneg hα0 hα1 u),
    ENNReal.toReal_ofReal (setIntegral_nonneg measurableSet_Ioc
      fun u _ ↦ pollardDensity_nonneg hα0 hα1 u)]

/-- **Pollard's CDF formula**: for $0 < \alpha < 1$ and $t > 0$,
$P_\alpha(t) = 1 - F_\alpha(t^{-1/\alpha})$. -/
theorem cdf_pollardMeasure_eq_one_sub_oneSidedStableCdf {α t : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    (ht : 0 < t) :
    ProbabilityTheory.cdf (pollardMeasure α) t = 1 - oneSidedStableCdf α 1 (t ^ (-(1 / α))) := by
  let μ₁ : Measure ℝ :=
    TauCeti.Probability.stableMeasure ((2 * α) / 2) 1
      (stableSubScale (2 * α) 1) (stableSubLoc (2 * α) 1)
  have hμ₁ : oneSidedStableMeasure α 1 = μ₁ := by
    rw [oneSidedStableMeasure_of_lt_one hα1, stableSubMeasure_def]
  have hcdf_eq : ∀ y : ℝ, oneSidedStableCdf α 1 y = ProbabilityTheory.cdf μ₁ y := fun y ↦ by
    rw [oneSidedStableCdf_def, hμ₁]
  have hα_mem : (2 * α) / 2 ∈ Ioc (0 : ℝ) 2 := ⟨by linarith, by linarith⟩
  have hβ_abs : |(1 : ℝ)| ≤ 1 := by norm_num
  have hs_pos : 0 < stableSubScale (2 * α) 1 :=
    stableSubScale_pos (by linarith) (by linarith) one_pos
  have hpdf_eq : ∀ y : ℝ,
      TauCeti.Probability.stablePDFReal ((2 * α) / 2) 1
        (stableSubScale (2 * α) 1) (stableSubLoc (2 * α) 1) y =
        oneSidedStableDensity α 1 y := fun y ↦ by
    simp [oneSidedStableDensity_def, stableSubDensity_def]
  let G : ℝ → ℝ := fun u ↦ if 0 < u then 1 - ProbabilityTheory.cdf μ₁ (u ^ (-(1 / α))) else 0
  have hderiv : ∀ u ∈ Ioo (0 : ℝ) t, HasDerivAt G (pollardDensity α u) u := by
    intro u hu
    have hu0 : 0 < u := hu.1
    have hrpow : HasDerivAt (fun v : ℝ ↦ v ^ (-(1 / α))) (-(1 / α) * u ^ (-(1 / α) - 1)) u :=
      Real.hasDerivAt_rpow_const (Or.inl hu0.ne')
    have hcdf := TauCeti.Probability.hasDerivAt_cdf_stableMeasure
      (m := stableSubLoc (2 * α) 1) hα_mem hβ_abs hs_pos (u ^ (-(1 / α)))
    have hcomp := (hcdf.comp u hrpow).const_sub (1 : ℝ)
    have hcongr : G =ᶠ[𝓝 u] fun v : ℝ ↦ 1 - ProbabilityTheory.cdf μ₁ (v ^ (-(1 / α))) := by
      filter_upwards [Ioi_mem_nhds hu0] with v (hv : 0 < v)
      simp [G, hv]
    refine (hcomp.congr_of_eventuallyEq hcongr).congr_deriv ?_
    rw [hpdf_eq, pollardDensity_of_pos_eq_unitScale hα0 hα1 hu0, one_div]
    ring
  have hint : IntervalIntegrable (pollardDensity α) volume 0 t :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le ht.le).mpr
      ((integrableOn_pollardDensity hα0 hα1).mono_set Ioc_subset_Ioi_self)
  have ha : Tendsto G (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    have hlim : Tendsto (fun u : ℝ ↦ 1 - ProbabilityTheory.cdf μ₁ (u ^ (-(1 / α))))
        (𝓝[>] (0 : ℝ)) (𝓝 0) := by
      have hpow : Tendsto (fun u : ℝ ↦ u ^ (-(1 / α))) (𝓝[>] (0 : ℝ)) atTop :=
        tendsto_rpow_neg_nhdsGT_zero (neg_lt_zero.mpr (one_div_pos.mpr hα0))
      have hc : Tendsto (fun u : ℝ ↦ ProbabilityTheory.cdf μ₁ (u ^ (-(1 / α))))
          (𝓝[>] (0 : ℝ)) (𝓝 1) :=
        (ProbabilityTheory.tendsto_cdf_atTop (μ := μ₁)).comp hpow
      simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub hc
    refine hlim.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with u (hu : 0 < u)
    simp [G, hu]
  have hb : Tendsto G (𝓝[<] t) (𝓝 (1 - oneSidedStableCdf α 1 (t ^ (-(1 / α))))) := by
    have hcont : ContinuousAt (fun u : ℝ ↦ 1 - ProbabilityTheory.cdf μ₁ (u ^ (-(1 / α)))) t := by
      have hcdf_c := TauCeti.Probability.continuous_cdf_stableMeasure
        (m := stableSubLoc (2 * α) 1) hα_mem hβ_abs hs_pos
      exact continuousAt_const.sub (hcdf_c.continuousAt.comp
        (continuousAt_id.rpow continuousAt_const (Or.inl ht.ne')))
    have hlim : Tendsto G (𝓝 t) (𝓝 (1 - oneSidedStableCdf α 1 (t ^ (-(1 / α))))) := by
      rw [hcdf_eq]
      refine hcont.tendsto.congr' ?_
      filter_upwards [Ioi_mem_nhds ht] with u (hu : 0 < u)
      simp [G, hu]
    exact hlim.mono_left nhdsWithin_le_nhds
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_tendsto ht hderiv hint ha hb
  rw [intervalIntegral.integral_of_le ht.le, sub_zero] at hftc
  rw [cdf_pollardMeasure_eq_integral_Ioc hα0 hα1 ht.le, hftc]

/-- Scaled stable-CDF form of Pollard's distribution: for $0 < \alpha < 1$ and $t > 0$,
$P_\alpha(t) = 1 - F_\alpha(1 \mid t)$. -/
theorem cdf_pollardMeasure_eq_one_sub_oneSidedStableCdf_scale {α t : ℝ} (hα0 : 0 < α)
    (hα1 : α < 1) (ht : 0 < t) :
    ProbabilityTheory.cdf (pollardMeasure α) t = 1 - oneSidedStableCdf α t 1 := by
  rw [cdf_pollardMeasure_eq_one_sub_oneSidedStableCdf hα0 hα1 ht,
    oneSidedStableCdf_eq_scale hα0 hα1.le ht 1, one_mul]

/-- Lower-tail integral form of Pollard's distribution: for $0 < \alpha < 1$ and $t > 0$,
$P_\alpha(t) = 1 - \int_0^{t^{-1/\alpha}} f_\alpha(y)\,dy$. -/
theorem cdf_pollardMeasure_eq_one_sub_integral_stableDensity {α t : ℝ} (hα0 : 0 < α)
    (hα1 : α < 1) (ht : 0 < t) :
    ProbabilityTheory.cdf (pollardMeasure α) t =
      1 - ∫ y in Ioc (0 : ℝ) (t ^ (-(1 / α))), oneSidedStableDensity α 1 y := by
  rw [cdf_pollardMeasure_eq_one_sub_oneSidedStableCdf hα0 hα1 ht,
    oneSidedStableCdf_eq_integral hα0 hα1 one_pos (Real.rpow_nonneg ht.le _)]

/-- Upper-tail integral form of Pollard's distribution: for $0 < \alpha < 1$ and $t > 0$,
$P_\alpha(t) = \int_{t^{-1/\alpha}}^\infty f_\alpha(y)\,dy$. -/
theorem cdf_pollardMeasure_eq_integral_Ioi_stableDensity {α t : ℝ} (hα0 : 0 < α)
    (hα1 : α < 1) (ht : 0 < t) :
    ProbabilityTheory.cdf (pollardMeasure α) t =
      ∫ y in Ioi (t ^ (-(1 / α))), oneSidedStableDensity α 1 y := by
  have ha : 0 < t ^ (-(1 / α)) := Real.rpow_pos_of_pos ht _
  have hunion : Ioc (0 : ℝ) (t ^ (-(1 / α))) ∪ Ioi (t ^ (-(1 / α))) = Ioi (0 : ℝ) :=
    Ioc_union_Ioi_eq_Ioi ha.le
  have hdisj : Disjoint (Ioc (0 : ℝ) (t ^ (-(1 / α)))) (Ioi (t ^ (-(1 / α)))) :=
    Ioc_disjoint_Ioi le_rfl
  have hint := integrableOn_oneSidedStableDensity α 1
  have hsplit := setIntegral_union hdisj measurableSet_Ioi
    (hint.mono_set Ioc_subset_Ioi_self) (hint.mono_set (Ioi_subset_Ioi ha.le))
  rw [hunion, setIntegral_oneSidedStableDensity_Ioi hα0 hα1 one_pos] at hsplit
  rw [cdf_pollardMeasure_eq_one_sub_integral_stableDensity hα0 hα1 ht]
  linarith

/-- Direct density-integral form of Pollard's distribution: for $0 < \alpha < 1$ and $t > 0$,
$P_\alpha(t) = \alpha^{-1} \int_0^t f_\alpha(u^{-1/\alpha}) u^{-1/\alpha - 1}\,du$. -/
theorem cdf_pollardMeasure_eq_integral_scale {α t : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (ht : 0 < t) :
    ProbabilityTheory.cdf (pollardMeasure α) t =
      α⁻¹ * ∫ u in Ioc (0 : ℝ) t,
        oneSidedStableDensity α 1 (u ^ (-(1 / α))) * u ^ (-(1 / α) - 1) := by
  rw [cdf_pollardMeasure_eq_integral_Ioc hα0 hα1 ht.le, ← integral_const_mul]
  refine setIntegral_congr_fun measurableSet_Ioc fun u (hu : u ∈ Ioc 0 t) ↦ ?_
  rw [pollardDensity_of_pos_eq_unitScale hα0 hα1 hu.1, mul_assoc]

/-! ### 2. Section 4.2: Three-Parameter Prabhakar Case ($\beta \ge \alpha \gamma, \gamma > 0$) -/

/-- Three-parameter representing density $q_{\alpha, \beta}^\gamma(t) =
q_{\alpha, \beta, 0}^\gamma(t)$ on $\mathbb{R}$. -/
noncomputable def threeParamSpecialDensity (α β γ t : ℝ) : ℝ :=
  fourParamDensity α β γ 0 t

/-- Three-parameter representing measure $dQ_{\alpha, \beta}^\gamma(t) =
dQ_{\alpha, \beta, 0}^\gamma(t)$ on $\mathbb{R}$. -/
noncomputable def threeParamSpecialMeasure (α β γ : ℝ) : Measure ℝ :=
  fourParamMeasure α β γ 0

/-- Three-parameter representing measure on $\mathbb{R}_{\ge 0}$. -/
noncomputable def threeParamSpecialMeasureNNReal (α β γ : ℝ) : Measure ℝ≥0 :=
  fourParamMeasureNNReal α β γ 0

/-- Three-parameter probability density $p_{\alpha, \beta}^\gamma(t) =
p_{\alpha, \beta, 0}^\gamma(t)$ on $\mathbb{R}$. -/
noncomputable def threeParamProbDensity (α β γ t : ℝ) : ℝ :=
  fourParamProbDensity α β γ 0 t

/-- Three-parameter probability measure $dP_{\alpha, \beta}^\gamma(t) =
dP_{\alpha, \beta, 0}^\gamma(t)$ on $\mathbb{R}$. -/
noncomputable def threeParamProbMeasure (α β γ : ℝ) : Measure ℝ :=
  fourParamProbMeasure α β γ 0

/-- Three-parameter probability measure on $\mathbb{R}_{\ge 0}$. -/
noncomputable def threeParamProbMeasureNNReal (α β γ : ℝ) : Measure ℝ≥0 :=
  fourParamProbMeasureNNReal α β γ 0

/-- Definitional unfolding of `threeParamSpecialDensity`. -/
lemma threeParamSpecialDensity_def (α β γ t : ℝ) :
    threeParamSpecialDensity α β γ t = fourParamDensity α β γ 0 t := by
  rw [threeParamSpecialDensity]

/-- Definitional unfolding of `threeParamSpecialMeasure`. -/
lemma threeParamSpecialMeasure_def (α β γ : ℝ) :
    threeParamSpecialMeasure α β γ = fourParamMeasure α β γ 0 := by
  rw [threeParamSpecialMeasure]

/-- Definitional unfolding of `threeParamSpecialMeasureNNReal`. -/
lemma threeParamSpecialMeasureNNReal_def (α β γ : ℝ) :
    threeParamSpecialMeasureNNReal α β γ = fourParamMeasureNNReal α β γ 0 := by
  rw [threeParamSpecialMeasureNNReal]

/-- Definitional unfolding of `threeParamProbDensity`. -/
lemma threeParamProbDensity_def (α β γ t : ℝ) :
    threeParamProbDensity α β γ t = fourParamProbDensity α β γ 0 t := by
  rw [threeParamProbDensity]

/-- Definitional unfolding of `threeParamProbMeasure`. -/
lemma threeParamProbMeasure_def (α β γ : ℝ) :
    threeParamProbMeasure α β γ = fourParamProbMeasure α β γ 0 := by
  rw [threeParamProbMeasure]

/-- Definitional unfolding of `threeParamProbMeasureNNReal`. -/
lemma threeParamProbMeasureNNReal_def (α β γ : ℝ) :
    threeParamProbMeasureNNReal α β γ = fourParamProbMeasureNNReal α β γ 0 := by
  rw [threeParamProbMeasureNNReal]

@[simp, grind =]
lemma threeParamSpecialDensity_of_pos {α β γ t : ℝ} (ht : 0 < t) :
    threeParamSpecialDensity α β γ t =
      (Real.Gamma γ)⁻¹ * rlStable α (β - α * γ) t 1 * t ^ (γ - 1) := by
  rw [threeParamSpecialDensity_def, fourParamDensity_of_pos ht, zero_div, add_zero]

@[simp, grind =]
lemma threeParamSpecialDensity_of_nonpos {α β γ t : ℝ} (ht : t ≤ 0) :
    threeParamSpecialDensity α β γ t = 0 := by
  rw [threeParamSpecialDensity_def, fourParamDensity_of_nonpos ht]

@[simp, grind =]
lemma threeParamProbDensity_of_pos {α β γ t : ℝ} (ht : 0 < t) :
    threeParamProbDensity α β γ t =
      Real.Gamma β * (Real.Gamma γ)⁻¹ * rlStable α (β - α * γ) t 1 * t ^ (γ - 1) := by
  rw [threeParamProbDensity_def, fourParamProbDensity_of_pos ht, zero_div, add_zero, add_zero]

@[simp, grind =]
lemma threeParamProbDensity_of_nonpos {α β γ t : ℝ} (ht : t ≤ 0) :
    threeParamProbDensity α β γ t = 0 := by
  rw [threeParamProbDensity_def, fourParamProbDensity_of_nonpos ht]

/-- Unit-scale formula for `threeParamProbDensity` for $0 < \alpha \le 1$, $\alpha \gamma \le \beta$
(strict when $\alpha = 1$), $\gamma > 0$, and $t > 0$. -/
theorem threeParamProbDensity_eq_unitScale {α β γ t : ℝ} (hα0 : 0 < α) (hα1 : α ≤ 1)
    (hβ : α * γ ≤ β) (hαβ : α = 1 → α * γ < β) (hγ : 0 < γ) (ht : 0 < t) :
    threeParamProbDensity α β γ t =
      Real.Gamma β * (Real.Gamma γ)⁻¹ *
        rlStable α (β - α * γ) 1 (t ^ (-(1 / α))) * t ^ ((β - 1) / α - 1) := by
  rw [threeParamProbDensity_def, fourParamProbDensity_eq_unitScale hα0 hα1 hβ hαβ
    (neg_lt_zero.mpr (mul_pos hα0 hγ)) ht, zero_div, add_zero, add_zero]

/-- Pointwise nonnegativity of `threeParamProbDensity`. -/
lemma threeParamProbDensity_nonneg {α β γ : ℝ} (hα0 : 0 < α) (hα1 : α ≤ 1)
    (hβ : α * γ ≤ β) (hαβ : α = 1 → α * γ < β) (hγ : 0 < γ) (t : ℝ) :
    0 ≤ threeParamProbDensity α β γ t := by
  rw [threeParamProbDensity_def]
  exact fourParamProbDensity_nonneg hα0 hα1 hβ hαβ (neg_lt_zero.mpr (mul_pos hα0 hγ)) t

/-- `threeParamProbMeasure α β γ` is a probability measure on $\mathbb{R}$. -/
theorem isProbabilityMeasure_threeParamProbMeasure {α β γ : ℝ} (hα0 : 0 < α) (hα1 : α ≤ 1)
    (hβ : α * γ ≤ β) (hαβ : α = 1 → α * γ < β) (hγ : 0 < γ) :
    IsProbabilityMeasure (threeParamProbMeasure α β γ) := by
  rw [threeParamProbMeasure_def]
  exact isProbabilityMeasure_fourParamProbMeasure hα0 hα1 hβ hαβ
    (neg_lt_zero.mpr (mul_pos hα0 hγ))

/-- `threeParamProbMeasureNNReal α β γ` is a probability measure on $\mathbb{R}_{\ge 0}$. -/
theorem isProbabilityMeasure_threeParamProbMeasureNNReal {α β γ : ℝ} (hα0 : 0 < α) (hα1 : α ≤ 1)
    (hβ : α * γ ≤ β) (hαβ : α = 1 → α * γ < β) (hγ : 0 < γ) :
    IsProbabilityMeasure (threeParamProbMeasureNNReal α β γ) := by
  rw [threeParamProbMeasureNNReal_def]
  exact isProbabilityMeasure_fourParamProbMeasureNNReal hα0 hα1 hβ hαβ
    (neg_lt_zero.mpr (mul_pos hα0 hγ))

/-- Explicit Gamma-mixture representation of the three-parameter Prabhakar kernel: for
$0 < \alpha \le 1$, $\alpha \gamma \le \beta$ (strict when $\alpha = 1$), $\gamma > 0$,
$\lambda \ge 0$, and $x > 0$,
$\mathcal{E}_{\alpha, \beta}^\gamma(x \mid \lambda) =
\Gamma(\gamma)^{-1} \int_0^\infty \{I_+^{\beta - \alpha\gamma} f_\alpha(\cdot \mid t)\}(x)\,
t^{\gamma - 1} e^{-\lambda t}\,dt$. -/
theorem prabhakarKernelNeg_threeParam_eq_integral_explicit {α β γ lam x : ℝ} (hα0 : 0 < α)
    (hα1 : α ≤ 1) (hβ : α * γ ≤ β) (hαβ : α = 1 → α * γ < β) (hγ : 0 < γ) (hlam : 0 ≤ lam)
    (hx : 0 < x) :
    prabhakarKernelNeg α β γ lam x =
      (Real.Gamma γ)⁻¹ * ∫ t in Ioi (0 : ℝ),
        rlStable α (β - α * γ) t x * t ^ (γ - 1) * Real.exp (-(lam * t)) := by
  have h := prabhakarKernelNeg_fourParam_eq_integral_explicit (α := α) (β := β) (γ := γ) (θ := 0)
    (lam := lam) (x := x) hα0 hα1 hβ hαβ (neg_lt_zero.mpr (mul_pos hα0 hγ)) hlam hx
  simpa only [zero_div, add_zero] using h

/-- Unit-scale Gamma-mixture representation of the three-parameter Prabhakar kernel: for
$0 < \alpha \le 1$, $\alpha \gamma \le \beta$ (strict when $\alpha = 1$), $\gamma > 0$,
$\lambda \ge 0$, and $x > 0$,
$\mathcal{E}_{\alpha, \beta}^\gamma(x \mid \lambda) =
\Gamma(\gamma)^{-1} \int_0^\infty
\{I_+^{\beta - \alpha\gamma} f_\alpha(\cdot \mid 1)\}(x t^{-1/\alpha})\,
t^{(\beta - 1)/\alpha - 1} e^{-\lambda t}\,dt$. -/
theorem prabhakarKernelNeg_threeParam_eq_integral_unitScale {α β γ lam x : ℝ} (hα0 : 0 < α)
    (hα1 : α ≤ 1) (hβ : α * γ ≤ β) (hαβ : α = 1 → α * γ < β) (hγ : 0 < γ) (hlam : 0 ≤ lam)
    (hx : 0 < x) :
    prabhakarKernelNeg α β γ lam x =
      (Real.Gamma γ)⁻¹ * ∫ t in Ioi (0 : ℝ),
        rlStable α (β - α * γ) 1 (x * t ^ (-(1 / α))) * t ^ ((β - 1) / α - 1) *
          Real.exp (-(lam * t)) := by
  have h := prabhakarKernelNeg_fourParam_eq_integral_unitScale (α := α) (β := β) (γ := γ) (θ := 0)
    (lam := lam) (x := x) hα0 hα1 hβ hαβ (neg_lt_zero.mpr (mul_pos hα0 hγ)) hlam hx
  simpa only [zero_div, add_zero] using h

/-- Laplace representation of the three-parameter Prabhakar function via
`threeParamSpecialMeasure α β γ`. -/
theorem prabhakar_threeParam_eq_laplace {α β γ lam : ℝ} (hα0 : 0 < α) (hα1 : α ≤ 1)
    (hβ : α * γ ≤ β) (hαβ : α = 1 → α * γ < β) (hγ : 0 < γ) (hlam : 0 ≤ lam) :
    Real.prabhakar α β γ (-lam) =
      ∫ t, Real.exp (-(lam * t)) ∂(threeParamSpecialMeasure α β γ) := by
  have h := prabhakar_fourParam_eq_laplace (α := α) (β := β) (γ := γ) (θ := 0) (lam := lam)
    hα0 hα1 hβ hαβ (neg_lt_zero.mpr (mul_pos hα0 hγ)) hlam
  simpa only [zero_div, add_zero, threeParamSpecialMeasure_def] using h

/-- `threeParamSpecialMeasureNNReal α β γ` represents $\lambda \mapsto
E_{\alpha, \beta}^\gamma(-\lambda)$ via `TauCeti.RepresentsLaplace`. -/
theorem representsLaplace_threeParamSpecialMeasureNNReal {α β γ : ℝ} (hα0 : 0 < α) (hα1 : α ≤ 1)
    (hβ : α * γ ≤ β) (hαβ : α = 1 → α * γ < β) (hγ : 0 < γ) :
    TauCeti.RepresentsLaplace (threeParamSpecialMeasureNNReal α β γ)
      (fun lam ↦ Real.prabhakar α β γ (-lam)) := by
  have h := representsLaplace_fourParamMeasureNNReal (α := α) (β := β) (γ := γ) (θ := 0)
    hα0 hα1 hβ hαβ (neg_lt_zero.mpr (mul_pos hα0 hγ))
  simpa only [zero_div, add_zero, threeParamSpecialMeasureNNReal_def] using h

/-- Complete monotonicity on $[0, \infty)$ of $\lambda \mapsto E_{\alpha, \beta}^\gamma(-\lambda)$
across $0 < \alpha \le 1$, $\alpha \gamma \le \beta$, $\gamma > 0$ (including the Dirac boundary
$\alpha = 1, \beta = \gamma$). -/
theorem isContinuousCompletelyMonotoneOnIoi_prabhakar_threeParam {α β γ : ℝ} (hα0 : 0 < α)
    (hα1 : α ≤ 1) (hβ : α * γ ≤ β) (hγ : 0 < γ) :
    TauCeti.IsContinuousCompletelyMonotoneOnIoi (fun lam ↦ Real.prabhakar α β γ (-lam)) := by
  have h := isContinuousCompletelyMonotoneOnIoi_prabhakar_fourParam (α := α) (β := β) (γ := γ)
    (θ := 0) hα0 hα1 hβ (neg_lt_zero.mpr (mul_pos hα0 hγ))
  simpa only [zero_div, add_zero] using h

/-- Complete monotonicity on $(0, \infty)$ of $\lambda \mapsto E_{\alpha, \beta}^\gamma(-\lambda)$
across $0 < \alpha \le 1$, $\alpha \gamma \le \beta$, $\gamma > 0$. -/
theorem isCompletelyMonotoneOnIoi_prabhakar_threeParam {α β γ : ℝ} (hα0 : 0 < α) (hα1 : α ≤ 1)
    (hβ : α * γ ≤ β) (hγ : 0 < γ) :
    TauCeti.IsCompletelyMonotoneOnIoi (fun lam ↦ Real.prabhakar α β γ (-lam)) :=
  (isContinuousCompletelyMonotoneOnIoi_prabhakar_threeParam
    hα0 hα1 hβ hγ).isCompletelyMonotoneOnIoi

/-- Laplace transform of the normalized three-parameter probability measure
`threeParamProbMeasure`: $\Gamma(\beta) E_{\alpha, \beta}^\gamma(-\lambda) =
\int_0^\infty e^{-\lambda t}\,dP_{\alpha, \beta}^\gamma(t)$. -/
theorem laplace_threeParamProbMeasure {α β γ lam : ℝ} (hα0 : 0 < α) (hα1 : α ≤ 1)
    (hβ : α * γ ≤ β) (hαβ : α = 1 → α * γ < β) (hγ : 0 < γ) (hlam : 0 ≤ lam) :
    Real.Gamma β * Real.prabhakar α β γ (-lam) =
      ∫ t, Real.exp (-(lam * t)) ∂(threeParamProbMeasure α β γ) := by
  have h := laplace_fourParamProbMeasure (α := α) (β := β) (γ := γ) (θ := 0) (lam := lam)
    hα0 hα1 hβ hαβ (neg_lt_zero.mpr (mul_pos hα0 hγ)) hlam
  simpa only [zero_div, add_zero, threeParamProbMeasure_def] using h

/-- `threeParamProbMeasureNNReal α β γ` represents $\lambda \mapsto
\Gamma(\beta) E_{\alpha, \beta}^\gamma(-\lambda)$ via `TauCeti.RepresentsLaplace`. -/
theorem representsLaplace_threeParamProbMeasureNNReal {α β γ : ℝ} (hα0 : 0 < α) (hα1 : α ≤ 1)
    (hβ : α * γ ≤ β) (hαβ : α = 1 → α * γ < β) (hγ : 0 < γ) :
    TauCeti.RepresentsLaplace (threeParamProbMeasureNNReal α β γ)
      (fun lam ↦ Real.Gamma β * Real.prabhakar α β γ (-lam)) := by
  have h := representsLaplace_fourParamProbMeasureNNReal (α := α) (β := β) (γ := γ) (θ := 0)
    hα0 hα1 hβ hαβ (neg_lt_zero.mpr (mul_pos hα0 hγ))
  simpa only [zero_div, add_zero, threeParamProbMeasureNNReal_def] using h

/-- Exact $n$-th moment of the three-parameter probability distribution:
$\int_0^\infty t^n\,dP_{\alpha, \beta}^\gamma(t) =
\frac{\Gamma(\beta)\,\Gamma(\gamma + n)}{\Gamma(\gamma)\,\Gamma(\beta + \alpha n)}$. -/
theorem moment_threeParamProbMeasure {α β γ : ℝ} (hα0 : 0 < α) (hα1 : α ≤ 1) (hβ : α * γ ≤ β)
    (hαβ : α = 1 → α * γ < β) (hγ : 0 < γ) (n : ℕ) :
    ∫ t, t ^ n ∂(threeParamProbMeasure α β γ) =
      (Real.Gamma β * Real.Gamma (γ + n)) / (Real.Gamma γ * Real.Gamma (β + α * n)) := by
  have h := moment_fourParamProbMeasure (α := α) (β := β) (γ := γ) (θ := 0)
    hα0 hα1 hβ hαβ (neg_lt_zero.mpr (mul_pos hα0 hγ)) n
  simpa only [zero_div, add_zero, threeParamProbMeasure_def] using h

/-- Explicit Riemann–Liouville integral formula for the unit-scale stable density: for
$0 < \alpha < 1$ and $\alpha \gamma < \beta$,
$\{I_+^{\beta - \alpha \gamma} f_\alpha\}(x) =
\Gamma(\beta - \alpha \gamma)^{-1} \int_0^x (x - u)^{\beta - \alpha \gamma - 1} f_\alpha(u)\,du$.
-/
theorem rlStable_unit_eq_integral_of_lt {α β γ x : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    (hβ : α * γ < β) :
    rlStable α (β - α * γ) 1 x =
      (Real.Gamma (β - α * γ))⁻¹ *
        ∫ u in Ioo (0 : ℝ) x, (x - u) ^ (β - α * γ - 1) * oneSidedStableDensity α 1 u := by
  rw [rlStable_of_lt_one hα1, rlIntegral_of_pos (sub_pos.mpr hβ), riemannLiouvilleIntegral_def,
    ← integral_const_mul]
  refine setIntegral_congr_fun measurableSet_Ioo fun u hu ↦ ?_
  have hdens : 0 < oneSidedStableDensity α 1 u :=
    (oneSidedStableDensity_pos_iff hα0 hα1 one_pos).mpr hu.1
  rw [smul_eq_mul, div_eq_mul_inv, ← abs_of_nonneg hdens.le, abs_of_nonneg hdens.le]
  ring

/-- `Ioc` variant of `rlStable_unit_eq_integral_of_lt` for $0 < \alpha < 1$ and
$\alpha \gamma < \beta$. -/
theorem rlStable_unit_eq_integral_Ioc_of_lt {α β γ x : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    (hβ : α * γ < β) :
    rlStable α (β - α * γ) 1 x =
      (Real.Gamma (β - α * γ))⁻¹ *
        ∫ u in Ioc (0 : ℝ) x, (x - u) ^ (β - α * γ - 1) * oneSidedStableDensity α 1 u := by
  rw [rlStable_unit_eq_integral_of_lt hα0 hα1 hβ, integral_Ioc_eq_integral_Ioo]

/-- Conditional density scaling identity: for $0 < \alpha \le 1$,
$\alpha \gamma \le \beta$ (strict when $\alpha = 1$), $t > 0$, and $x \ge 0$,
$t^\gamma \{I_+^{\beta - \alpha\gamma} f_\alpha(\cdot \mid t)\}(x) =
t^{(\beta - 1)/\alpha} \{I_+^{\beta - \alpha\gamma} f_\alpha\}(x t^{-1/\alpha})$. -/
theorem threeParam_conditionalDensity_scale {α β γ t x : ℝ} (hα0 : 0 < α) (hα1 : α ≤ 1)
    (hβ : α * γ ≤ β) (hαβ : α = 1 → α * γ < β) (ht : 0 < t) (hx : 0 ≤ x) :
    t ^ γ * rlStable α (β - α * γ) t x =
      t ^ ((β - 1) / α) * rlStable α (β - α * γ) 1 (x * t ^ (-(1 / α))) :=
  rlStable_scale_threeParam hα0 hα1 hβ hαβ ht hx

/-! ### 3. Section 5: Generalized Mittag-Leffler Law $\mathrm{ML}(\alpha, \theta)$ -/

/-- Density of the generalized Mittag-Leffler distribution $\mathrm{ML}(\alpha, \theta)$:
$p_{\alpha, \theta}(t) = p_{\alpha, 1, \theta}^1(t)$. -/
noncomputable def genMLDensity (α θ t : ℝ) : ℝ :=
  fourParamProbDensity α 1 1 θ t

/-- Generalized Mittag-Leffler probability measure $\mathrm{ML}(\alpha, \theta)$ on
$\mathbb{R}$: $P_{\alpha, \theta} = P_{\alpha, 1, \theta}^1$. -/
noncomputable def genMLMeasure (α θ : ℝ) : Measure ℝ :=
  fourParamProbMeasure α 1 1 θ

/-- Generalized Mittag-Leffler probability measure on $\mathbb{R}_{\ge 0}$. -/
noncomputable def genMLMeasureNNReal (α θ : ℝ) : Measure ℝ≥0 :=
  fourParamProbMeasureNNReal α 1 1 θ

/-- Alternative $(\beta = \gamma = 0)$ density for $\theta > 0$:
$p_{\alpha, 0, \theta}^0(t)$. -/
noncomputable def genMLAltDensity (α θ t : ℝ) : ℝ :=
  fourParamProbDensity α 0 0 θ t

/-- Alternative $(\beta = \gamma = 0)$ probability measure for $\theta > 0$:
$P_{\alpha, 0, \theta}^0$. -/
noncomputable def genMLAltMeasure (α θ : ℝ) : Measure ℝ :=
  fourParamProbMeasure α 0 0 θ

/-- Alternative $(\beta = \gamma = 0)$ probability measure on $\mathbb{R}_{\ge 0}$. -/
noncomputable def genMLAltMeasureNNReal (α θ : ℝ) : Measure ℝ≥0 :=
  fourParamProbMeasureNNReal α 0 0 θ

/-- Definitional unfolding of `genMLDensity`. -/
lemma genMLDensity_def (α θ t : ℝ) :
    genMLDensity α θ t = fourParamProbDensity α 1 1 θ t := by
  rw [genMLDensity]

/-- Definitional unfolding of `genMLMeasure`. -/
lemma genMLMeasure_def (α θ : ℝ) :
    genMLMeasure α θ = fourParamProbMeasure α 1 1 θ := by
  rw [genMLMeasure]

/-- Definitional unfolding of `genMLMeasureNNReal`. -/
lemma genMLMeasureNNReal_def (α θ : ℝ) :
    genMLMeasureNNReal α θ = fourParamProbMeasureNNReal α 1 1 θ := by
  rw [genMLMeasureNNReal]

/-- Definitional unfolding of `genMLAltDensity`. -/
lemma genMLAltDensity_def (α θ t : ℝ) :
    genMLAltDensity α θ t = fourParamProbDensity α 0 0 θ t := by
  rw [genMLAltDensity]

/-- Definitional unfolding of `genMLAltMeasure`. -/
lemma genMLAltMeasure_def (α θ : ℝ) :
    genMLAltMeasure α θ = fourParamProbMeasure α 0 0 θ := by
  rw [genMLAltMeasure]

/-- Definitional unfolding of `genMLAltMeasureNNReal`. -/
lemma genMLAltMeasureNNReal_def (α θ : ℝ) :
    genMLAltMeasureNNReal α θ = fourParamProbMeasureNNReal α 0 0 θ := by
  rw [genMLAltMeasureNNReal]

@[simp, grind =]
lemma genMLDensity_of_pos {α θ t : ℝ} (ht : 0 < t) :
    genMLDensity α θ t =
      Real.Gamma (1 + θ) * (Real.Gamma (1 + θ / α))⁻¹ *
        rlStable α (1 - α) t 1 * t ^ (1 + θ / α - 1) := by
  rw [genMLDensity_def, fourParamProbDensity_of_pos ht, mul_one]

@[simp, grind =]
lemma genMLDensity_of_nonpos {α θ t : ℝ} (ht : t ≤ 0) :
    genMLDensity α θ t = 0 := by
  rw [genMLDensity_def, fourParamProbDensity_of_nonpos ht]

@[simp, grind =]
lemma genMLAltDensity_of_pos {α θ t : ℝ} (ht : 0 < t) :
    genMLAltDensity α θ t =
      Real.Gamma θ * (Real.Gamma (θ / α))⁻¹ * rlStable α 0 t 1 * t ^ (θ / α - 1) := by
  rw [genMLAltDensity_def, fourParamProbDensity_of_pos ht, zero_add, zero_add, mul_zero, sub_zero]

@[simp, grind =]
lemma genMLAltDensity_of_nonpos {α θ t : ℝ} (ht : t ≤ 0) :
    genMLAltDensity α θ t = 0 := by
  rw [genMLAltDensity_def, fourParamProbDensity_of_nonpos ht]

/-- `genMLMeasure α θ` is a probability measure on $\mathbb{R}$ for $0 < \alpha < 1$ and
$\theta > -\alpha$. -/
theorem isProbabilityMeasure_genMLMeasure {α θ : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    (hθ : -α < θ) : IsProbabilityMeasure (genMLMeasure α θ) := by
  rw [genMLMeasure_def]
  exact isProbabilityMeasure_fourParamProbMeasure hα0 hα1.le (by linarith)
    (fun h ↦ absurd h hα1.ne) (by simpa using hθ)

/-- `genMLMeasureNNReal α θ` is a probability measure on $\mathbb{R}_{\ge 0}$ for
$0 < \alpha < 1$ and $\theta > -\alpha$. -/
theorem isProbabilityMeasure_genMLMeasureNNReal {α θ : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    (hθ : -α < θ) : IsProbabilityMeasure (genMLMeasureNNReal α θ) := by
  rw [genMLMeasureNNReal_def]
  exact isProbabilityMeasure_fourParamProbMeasureNNReal hα0 hα1.le (by linarith)
    (fun h ↦ absurd h hα1.ne) (by simpa using hθ)

/-- `genMLAltMeasure α θ` is a probability measure on $\mathbb{R}$ for $0 < \alpha < 1$ and
$\theta > 0$. -/
theorem isProbabilityMeasure_genMLAltMeasure {α θ : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    (hθ : 0 < θ) : IsProbabilityMeasure (genMLAltMeasure α θ) := by
  rw [genMLAltMeasure_def]
  exact isProbabilityMeasure_fourParamProbMeasure hα0 hα1.le (by linarith)
    (fun h ↦ absurd h hα1.ne) (by simpa using hθ)

/-- Conditional-scale mixture formula for $\mathrm{ML}(\alpha, \theta)$: for $0 < \alpha < 1$,
$-\alpha < \theta$, $\lambda \ge 0$, and $x > 0$,
$\mathcal{E}_{\alpha, 1 + \theta}^{1 + \theta / \alpha}(x \mid \lambda) =
\frac{1}{\Gamma(1 + \theta/\alpha)} \frac{x}{\alpha} \int_0^\infty
f_\alpha(x \mid t)\, t^{\theta/\alpha - 1} e^{-\lambda t}\,dt$. -/
theorem prabhakarKernelNeg_genML_eq_integral_explicit {α θ lam x : ℝ} (hα0 : 0 < α)
    (hα1 : α < 1) (hθ : -α < θ) (hlam : 0 ≤ lam) (hx : 0 < x) :
    prabhakarKernelNeg α (1 + θ) (1 + θ / α) lam x =
      (Real.Gamma (1 + θ / α))⁻¹ * (x / α) *
        ∫ t in Ioi (0 : ℝ),
          oneSidedStableDensity α t x * t ^ (θ / α - 1) * Real.exp (-(lam * t)) := by
  have h := prabhakarKernelNeg_fourParam_eq_explicit_of_sub_eq_one_sub (α := α) (β := 1) (γ := 1)
    (θ := θ) (lam := lam) (x := x) hα0 hα1 (by ring) (by simpa using hθ) hlam hx
  rw [h]
  congr 1
  refine setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ ?_
  have hexp : 1 + θ / α - 2 = θ / α - 1 := by ring
  rw [hexp]

/-- Unit-scale mixture formula for $\mathrm{ML}(\alpha, \theta)$: for $0 < \alpha < 1$,
$-\alpha < \theta$, $\lambda \ge 0$, and $x > 0$,
$\mathcal{E}_{\alpha, 1 + \theta}^{1 + \theta / \alpha}(x \mid \lambda) =
\frac{1}{\Gamma(1 + \theta/\alpha)} \frac{x}{\alpha} \int_0^\infty
f_\alpha(x t^{-1/\alpha})\, t^{(\theta - 1)/\alpha - 1} e^{-\lambda t}\,dt$. -/
theorem prabhakarKernelNeg_genML_eq_integral_unitScale {α θ lam x : ℝ} (hα0 : 0 < α)
    (hα1 : α < 1) (hθ : -α < θ) (hlam : 0 ≤ lam) (hx : 0 < x) :
    prabhakarKernelNeg α (1 + θ) (1 + θ / α) lam x =
      (Real.Gamma (1 + θ / α))⁻¹ * (x / α) *
        ∫ t in Ioi (0 : ℝ),
          oneSidedStableDensity α 1 (x * t ^ (-(1 / α))) * t ^ ((θ - 1) / α - 1) *
            Real.exp (-(lam * t)) := by
  have h := prabhakarKernelNeg_fourParam_eq_of_sub_eq_one_sub (α := α) (β := 1) (γ := 1)
    (θ := θ) (lam := lam) (x := x) hα0 hα1 (by ring) (by simpa using hθ) hlam hx
  rw [h]
  congr 1
  refine setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ ?_
  have hexp : (1 + θ - 2) / α - 1 = (θ - 1) / α - 1 := by ring
  rw [hexp]

/-- Laplace representation of the generalized Mittag-Leffler distribution: for $0 < \alpha < 1$,
$-\alpha < \theta$, and $\lambda \ge 0$,
$\Gamma(1 + \theta) E_{\alpha, 1 + \theta}^{1 + \theta/\alpha}(-\lambda) =
\int_0^\infty e^{-\lambda t}\,dP_{\alpha, \theta}(t)$. -/
theorem laplace_genMLMeasure {α θ lam : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (hθ : -α < θ)
    (hlam : 0 ≤ lam) :
    Real.Gamma (1 + θ) * Real.prabhakar α (1 + θ) (1 + θ / α) (-lam) =
      ∫ t, Real.exp (-(lam * t)) ∂(genMLMeasure α θ) := by
  rw [genMLMeasure_def]
  exact laplace_fourParamProbMeasure hα0 hα1.le (by linarith) (fun h ↦ absurd h hα1.ne)
    (by simpa using hθ) hlam

/-- `genMLMeasureNNReal α θ` represents
$\lambda \mapsto \Gamma(1 + \theta) E_{\alpha, 1 + \theta}^{1 + \theta/\alpha}(-\lambda)$ via
`TauCeti.RepresentsLaplace`. -/
theorem representsLaplace_genMLMeasureNNReal {α θ : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (hθ : -α < θ) :
    TauCeti.RepresentsLaplace (genMLMeasureNNReal α θ)
      (fun lam ↦ Real.Gamma (1 + θ) * Real.prabhakar α (1 + θ) (1 + θ / α) (-lam)) := by
  rw [genMLMeasureNNReal_def]
  exact representsLaplace_fourParamProbMeasureNNReal hα0 hα1.le (by linarith)
    (fun h ↦ absurd h hα1.ne) (by simpa using hθ)

/-- Complete monotonicity on $[0, \infty)$ of
$\lambda \mapsto E_{\alpha, 1 + \theta}^{1 + \theta/\alpha}(-\lambda)$ for $0 < \alpha \le 1$
and $-\alpha < \theta$. -/
theorem isContinuousCompletelyMonotoneOnIoi_genML {α θ : ℝ} (hα0 : 0 < α) (hα1 : α ≤ 1)
    (hθ : -α < θ) :
    TauCeti.IsContinuousCompletelyMonotoneOnIoi
      (fun lam ↦ Real.prabhakar α (1 + θ) (1 + θ / α) (-lam)) :=
  isContinuousCompletelyMonotoneOnIoi_prabhakar_fourParam (α := α) (β := 1) (γ := 1) (θ := θ)
    hα0 hα1 (by linarith) (by simpa using hθ)

/-- Complete monotonicity on $(0, \infty)$ of
$\lambda \mapsto E_{\alpha, 1 + \theta}^{1 + \theta/\alpha}(-\lambda)$ for $0 < \alpha \le 1$
and $-\alpha < \theta$. -/
theorem isCompletelyMonotoneOnIoi_genML {α θ : ℝ} (hα0 : 0 < α) (hα1 : α ≤ 1) (hθ : -α < θ) :
    TauCeti.IsCompletelyMonotoneOnIoi
      (fun lam ↦ Real.prabhakar α (1 + θ) (1 + θ / α) (-lam)) :=
  (isContinuousCompletelyMonotoneOnIoi_genML hα0 hα1 hθ).isCompletelyMonotoneOnIoi

/-- Explicit unit-scale density of $\mathrm{ML}(\alpha, \theta)$: for $0 < \alpha < 1$,
$-\alpha < \theta$, and $t > 0$,
$p_{\alpha, \theta}(t) =
\frac{\Gamma(1 + \theta)}{\Gamma(1 + \theta/\alpha)} \alpha^{-1} f_\alpha(t^{-1/\alpha})
t^{(\theta - 1)/\alpha - 1}$. -/
theorem genMLDensity_eq_unitScale {α θ t : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (hθ : -α < θ)
    (ht : 0 < t) :
    genMLDensity α θ t =
      (Real.Gamma (1 + θ) / Real.Gamma (1 + θ / α)) * α⁻¹ *
        oneSidedStableDensity α 1 (t ^ (-(1 / α))) * t ^ ((θ - 1) / α - 1) := by
  rw [genMLDensity_def,
    fourParamProbDensity_eq_of_sub_eq_one_sub hα0 hα1 (by ring) (by simpa using hθ) ht,
    div_eq_mul_inv (Real.Gamma (1 + θ)), one_div α]
  have hexp : (1 + θ - 2) / α - 1 = (θ - 1) / α - 1 := by ring
  rw [hexp]

/-- Polynomial-tilting relation with Pollard's density: for $0 < \alpha < 1$,
$\theta > -\alpha$, and $t > 0$,
$p_{\alpha, \theta}(t) = \frac{\Gamma(1 + \theta)}{\Gamma(1 + \theta/\alpha)} t^{\theta/\alpha}
p_\alpha(t)$. -/
theorem genMLDensity_eq_rpow_mul_pollardDensity {α θ t : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    (hθ : -α < θ) (ht : 0 < t) :
    genMLDensity α θ t =
      (Real.Gamma (1 + θ) / Real.Gamma (1 + θ / α)) * t ^ (θ / α) * pollardDensity α t := by
  have hG : Real.Gamma (1 + θ / α) ≠ 0 := by
    have hnum : 0 < α + θ := by linarith
    have hpos : 0 < 1 + θ / α := by
      have heq : 1 + θ / α = (α + θ) / α := by field_simp [hα0.ne']
      rw [heq]
      exact div_pos hnum hα0
    exact (Real.Gamma_pos_of_pos hpos).ne'
  rw [genMLDensity_eq_unitScale hα0 hα1 hθ ht, pollardDensity_of_pos_eq_unitScale hα0 hα1 ht]
  have hpow : t ^ (-(1 / α) - 1) * t ^ (θ / α) = t ^ ((θ - 1) / α - 1) := by
    rw [← Real.rpow_add ht]
    congr 1
    ring
  rw [← hpow]
  field_simp [hα0.ne', hG]

/-- Fractional power-tilted Laplace identity for `genMLMeasure α θ`: for $0 < \alpha < 1$,
$-\alpha < \theta$, $q > -1 - \theta/\alpha$, and $\lambda \ge 0$,
$\int_0^\infty e^{-\lambda t} t^q\,dP_{\alpha, \theta}(t) =
\frac{\Gamma(1 + \theta)\,\Gamma(1 + q + \theta/\alpha)}{\Gamma(1 + \theta/\alpha)}
E_{\alpha, 1 + \alpha q + \theta}^{1 + q + \theta/\alpha}(-\lambda)$. -/
theorem laplace_rpow_genMLMeasure {α θ q lam : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (hθ : -α < θ)
    (hq : -(1 + θ / α) < q) (hlam : 0 ≤ lam) :
    ∫ t, Real.exp (-(lam * t)) * t ^ q ∂(genMLMeasure α θ) =
      (Real.Gamma (1 + θ) * Real.Gamma (1 + q + θ / α) / Real.Gamma (1 + θ / α)) *
        Real.prabhakar α (1 + α * q + θ) (1 + q + θ / α) (-lam) := by
  rw [genMLMeasure_def]
  exact laplace_rpow_fourParamProbMeasure hα0 hα1.le (by linarith) (fun h ↦ absurd h hα1.ne)
    (by simpa using hθ) hq hlam

/-- Fractional $q$-th moment of `genMLMeasure α θ` for $0 < \alpha < 1$, $-\alpha < \theta$, and
$q > -1 - \theta/\alpha$. -/
theorem moment_rpow_genMLMeasure {α θ q : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (hθ : -α < θ)
    (hq : -(1 + θ / α) < q) :
    ∫ t, t ^ q ∂(genMLMeasure α θ) =
      (Real.Gamma (1 + θ) * Real.Gamma (1 + q + θ / α)) /
        (Real.Gamma (1 + θ / α) * Real.Gamma (1 + α * q + θ)) := by
  rw [genMLMeasure_def]
  exact moment_rpow_fourParamProbMeasure hα0 hα1.le (by linarith) (fun h ↦ absurd h hα1.ne)
    (by simpa using hθ) hq

/-- Exact $n$-th moment of the generalized Mittag-Leffler distribution: for $0 < \alpha < 1$,
$-\alpha < \theta$, and $n \in \mathbb{N}$,
$\int_0^\infty t^n\,dP_{\alpha, \theta}(t) =
\frac{\Gamma(1 + \theta)\,\Gamma(1 + n + \theta/\alpha)}
{\Gamma(1 + \theta/\alpha)\,\Gamma(1 + \alpha n + \theta)}$. -/
theorem moment_genMLMeasure {α θ : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (hθ : -α < θ) (n : ℕ) :
    ∫ t, t ^ n ∂(genMLMeasure α θ) =
      (Real.Gamma (1 + θ) * Real.Gamma (1 + n + θ / α)) /
        (Real.Gamma (1 + θ / α) * Real.Gamma (1 + α * n + θ)) := by
  rw [genMLMeasure_def]
  exact moment_fourParamProbMeasure hα0 hα1.le (by linarith) (fun h ↦ absurd h hα1.ne)
    (by simpa using hθ) n

/-- Gamma-recursion density formula for $\theta > 0$: for $0 < \alpha < 1$, $\theta > 0$, and
$t > 0$,
$p_{\alpha, \theta}(t) = \frac{\Gamma(\theta)}{\Gamma(\theta/\alpha)}
f_\alpha(t^{-1/\alpha})\, t^{(\theta - 1)/\alpha - 1}$. -/
theorem genMLDensity_eq_unitScale_pos_theta {α θ t : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    (hθ : 0 < θ) (ht : 0 < t) :
    genMLDensity α θ t =
      (Real.Gamma θ / Real.Gamma (θ / α)) *
        oneSidedStableDensity α 1 (t ^ (-(1 / α))) * t ^ ((θ - 1) / α - 1) := by
  have hθ_div : θ / α ≠ 0 := (div_pos hθ hα0).ne'
  have hG1 : Real.Gamma (1 + θ) = θ * Real.Gamma θ := by
    rw [add_comm 1 θ, Real.Gamma_add_one hθ.ne']
  have hG2 : Real.Gamma (1 + θ / α) = (θ / α) * Real.Gamma (θ / α) := by
    rw [add_comm 1 (θ / α), Real.Gamma_add_one hθ_div]
  have hratio : (Real.Gamma (1 + θ) / Real.Gamma (1 + θ / α)) * α⁻¹ =
      Real.Gamma θ / Real.Gamma (θ / α) := by
    rw [hG1, hG2]
    field_simp [hα0.ne', hθ.ne']
  rw [genMLDensity_eq_unitScale hα0 hα1 (by linarith) ht, hratio]

/-- Unit-scale density formula for `genMLAltDensity` ($\beta = \gamma = 0$) when $0 < \alpha < 1$,
$\theta > 0$, and $t > 0$. -/
theorem genMLAltDensity_eq_unitScale {α θ t : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (hθ : 0 < θ)
    (ht : 0 < t) :
    genMLAltDensity α θ t =
      (Real.Gamma θ / Real.Gamma (θ / α)) *
        oneSidedStableDensity α 1 (t ^ (-(1 / α))) * t ^ ((θ - 1) / α - 1) := by
  rw [genMLAltDensity_def,
    fourParamProbDensity_eq_of_sub_eq_zero hα0 hα1 (by ring) (by simpa using hθ) ht,
    zero_add, zero_add, div_eq_mul_inv (Real.Gamma θ)]

/-- Pointwise coincidence of `genMLDensity` ($\beta = \gamma = 1$) and `genMLAltDensity`
($\beta = \gamma = 0$) when $0 < \alpha < 1$ and $\theta > 0$. -/
theorem genMLDensity_eq_genMLAltDensity {α θ : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (hθ : 0 < θ) :
    genMLDensity α θ = genMLAltDensity α θ := by
  ext t
  by_cases ht : 0 < t
  · rw [genMLDensity_eq_unitScale_pos_theta hα0 hα1 hθ ht,
      genMLAltDensity_eq_unitScale hα0 hα1 hθ ht]
  · have hle : t ≤ 0 := not_lt.mp ht
    rw [genMLDensity_of_nonpos hle, genMLAltDensity_of_nonpos hle]

/-- Measure-level coincidence $P_{\alpha, 1, \theta}^1 = P_{\alpha, 0, \theta}^0$ for
$0 < \alpha < 1$ and $\theta > 0$. -/
theorem genMLMeasure_eq_genMLAltMeasure {α θ : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (hθ : 0 < θ) :
    genMLMeasure α θ = genMLAltMeasure α θ := by
  rw [genMLMeasure_def, genMLAltMeasure_def, fourParamProbMeasure_def, fourParamProbMeasure_def]
  have hfun : (fun t ↦ fourParamProbDensity α 1 1 θ t) =
      fun t ↦ fourParamProbDensity α 0 0 θ t := by
    ext t
    rw [← genMLDensity_def, ← genMLAltDensity_def, genMLDensity_eq_genMLAltDensity hα0 hα1 hθ]
  simp_rw [hfun]

/-- Laplace-transform coincidence for $\theta > 0$ and $\lambda \ge 0$:
$\Gamma(1 + \theta) E_{\alpha, 1 + \theta}^{1 + \theta/\alpha}(-\lambda) =
\Gamma(\theta) E_{\alpha, \theta}^{\theta/\alpha}(-\lambda)$. -/
theorem laplace_genMLMeasure_eq_alt {α θ lam : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (hθ : 0 < θ)
    (hlam : 0 ≤ lam) :
    Real.Gamma (1 + θ) * Real.prabhakar α (1 + θ) (1 + θ / α) (-lam) =
      Real.Gamma θ * Real.prabhakar α θ (θ / α) (-lam) := by
  rw [laplace_genMLMeasure hα0 hα1 (by linarith) hlam,
    genMLMeasure_eq_genMLAltMeasure hα0 hα1 hθ, genMLAltMeasure_def]
  have h := laplace_fourParamProbMeasure (α := α) (β := 0) (γ := 0) (θ := θ) (lam := lam)
    hα0 hα1.le (by linarith) (fun h ↦ absurd h hα1.ne) (by simpa using hθ) hlam
  simpa only [zero_add] using h.symm

/-- Series-level Gamma-recursion identity for all $z \in \mathbb{R}$ when $\alpha > 0$ and
$\theta > 0$:
$\Gamma(1 + \theta) E_{\alpha, 1 + \theta}^{1 + \theta/\alpha}(z) =
\Gamma(\theta) E_{\alpha, \theta}^{\theta/\alpha}(z)$. -/
theorem gamma_mul_prabhakar_genML_eq_alt {α θ : ℝ} (hα0 : 0 < α) (hθ : 0 < θ) (z : ℝ) :
    Real.Gamma (1 + θ) * Real.prabhakar α (1 + θ) (1 + θ / α) z =
      Real.Gamma θ * Real.prabhakar α θ (θ / α) z := by
  have hθa : 0 < θ / α := div_pos hθ hα0
  have h1θa : 0 < 1 + θ / α := by linarith
  rw [prabhakar_eq_gamma_div_tsum hα0 h1θa, prabhakar_eq_gamma_div_tsum hα0 hθa,
    ← mul_assoc, ← mul_assoc, ← tsum_mul_left, ← tsum_mul_left]
  refine tsum_congr fun k ↦ ?_
  have hk_nn : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  have h1 : 0 < θ / α + k := by linarith
  have h2 : 0 < α * k + θ := by nlinarith
  have hGθ : Real.Gamma θ ≠ 0 := (Real.Gamma_pos_of_pos hθ).ne'
  have hGθa : Real.Gamma (θ / α) ≠ 0 := (Real.Gamma_pos_of_pos hθa).ne'
  have hG1 : Real.Gamma (θ / α + k) ≠ 0 := (Real.Gamma_pos_of_pos h1).ne'
  have hG2 : Real.Gamma (α * k + θ) ≠ 0 := (Real.Gamma_pos_of_pos h2).ne'
  have hR1 : Real.Gamma (1 + θ) = θ * Real.Gamma θ := by
    rw [add_comm 1 θ, Real.Gamma_add_one hθ.ne']
  have hR2 : Real.Gamma (1 + θ / α) = (θ / α) * Real.Gamma (θ / α) := by
    rw [add_comm 1 (θ / α), Real.Gamma_add_one hθa.ne']
  have hR3 : Real.Gamma (1 + θ / α + k) = (θ / α + k) * Real.Gamma (θ / α + k) := by
    rw [show (1 + θ / α + (k : ℝ)) = (θ / α + k) + 1 by ring, Real.Gamma_add_one h1.ne']
  have hR4 : Real.Gamma (α * k + (1 + θ)) = (α * k + θ) * Real.Gamma (α * k + θ) := by
    rw [show (α * (k : ℝ) + (1 + θ)) = (α * k + θ) + 1 by ring, Real.Gamma_add_one h2.ne']
  rw [hR1, hR2, hR3, hR4]
  field_simp [hα0.ne', hθ.ne', hGθ, hGθa, hG1, hG2, h1.ne', h2.ne']
  ring

/-- Reduced moment formula for $\theta > 0$: for $0 < \alpha < 1$, $\theta > 0$, and
$n \in \mathbb{N}$,
$\int_0^\infty t^n\,dP_{\alpha, \theta}(t) =
\frac{\Gamma(\theta)\,\Gamma(n + \theta/\alpha)}
{\Gamma(\theta/\alpha)\,\Gamma(\alpha n + \theta)}$. -/
theorem moment_genMLMeasure_pos_theta {α θ : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (hθ : 0 < θ)
    (n : ℕ) :
    ∫ t, t ^ n ∂(genMLMeasure α θ) =
      (Real.Gamma θ * Real.Gamma (n + θ / α)) /
        (Real.Gamma (θ / α) * Real.Gamma (α * n + θ)) := by
  rw [genMLMeasure_eq_genMLAltMeasure hα0 hα1 hθ, genMLAltMeasure_def]
  have h := moment_fourParamProbMeasure (α := α) (β := 0) (γ := 0) (θ := θ)
    hα0 hα1.le (by linarith) (fun h ↦ absurd h hα1.ne) (by simpa using hθ) n
  simpa only [zero_add] using h

/-- Negative-$\theta$ non-vacuity and distinction witness (`-\alpha < \theta < 0`): at
$\alpha = 1/2$ and $\theta = -1/4$, `genMLMeasure (1 / 2) (-1 / 4)` is a genuine probability
measure with first moment $\Gamma(3/4)\Gamma(3/2) / (\Gamma(1/2)\Gamma(5/4))$, whereas the
$(\beta = \gamma = 0)$ condition $\theta > 0$ fails. -/
theorem genMLMeasure_neg_theta_witness :
    (-(1 / 2 : ℝ) < -1 / 4 ∧ (-1 / 4 : ℝ) < 0) ∧
      IsProbabilityMeasure (genMLMeasure (1 / 2) (-1 / 4)) ∧
      ∫ t, t ∂(genMLMeasure (1 / 2) (-1 / 4)) =
        (Real.Gamma (3 / 4) * Real.Gamma (3 / 2)) /
          (Real.Gamma (1 / 2) * Real.Gamma (5 / 4)) := by
  refine ⟨by norm_num,
    isProbabilityMeasure_genMLMeasure (by norm_num) (by norm_num) (by norm_num), ?_⟩
  have hm := moment_genMLMeasure (α := 1 / 2) (θ := -1 / 4)
    (by norm_num) (by norm_num) (by norm_num) 1
  have hpow : (fun t : ℝ ↦ t ^ (1 : ℕ)) = fun t ↦ t := funext pow_one
  rw [hpow] at hm
  rw [hm]
  norm_num

end Papers.arxiv_2304_00526
