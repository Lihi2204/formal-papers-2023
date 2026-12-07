module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yi Song, Kai Wan, Zhenyu Liao, Giuseppe
   Caire, "An Achievable and Analytic Solution to Information Bottleneck for Gaussian Mixtures",
   arXiv:2302.03549 (v3), https://arxiv.org/abs/2302.03549. Original paper copyright (c) 2023
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2302_03549.SoftQuantizationChannel

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Convex.Integral
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.InformationTheory.KullbackLeibler.DataProcessing
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Probability.Kernel.Composition.MeasureCompProd
import TauCeti.Analysis.SpecialFunctions.Artanh
import TauCeti.InformationTheory.KullbackLeibler.Variational
import TauCeti.Probability.Distributions.Gaussian.Affine
import TauCeti.Probability.Distributions.Gaussian.Moments

/-!
# Soft Quantization Achievable Rate Bounds and Limiting Regimes

Closed-form relaxations of the soft-quantization variational complexity bound via two global lower
bounds on $\ln \cosh(x)$, quadratic and linear gain inversions $\alpha_{\mathrm{lb}_1}$ and
$\alpha_{\mathrm{lb}_2}$, the resulting achievable lower bounds on $I^\star(Y; T)$, and exact
consistency at $R = 0$ and as $R \to \infty$ from `arXiv:2302.03549v3` under standard Lean axioms.

## Main declarations
* `sqrt_one_add_sq_sub_one_le_log_cosh`, `convexOn_sqrt_one_add_mul_sq`, `softUpperBound1`,
  `toReal_ibComplexity_softQuantKernel_le_bound1`, `alphaLb1`, `softUpperBound1_alphaLb1`,
  `softQuantRateLb1`: first $\ln \cosh$ relaxation, two-stage Jensen bound, and quadratic root.
* `abs_sub_log_two_le_log_cosh`, `gaussianQ_neg_mul_le`, `integral_abs_gaussianReal_unit`,
  `softUpperBound2`, `toReal_ibComplexity_softQuantKernel_le_bound2`, `alphaLb2`,
  `softUpperBound2_alphaLb2`, `softQuantRateLb2`: second $\ln \cosh$ relaxation, folded-Gaussian
  expectation, Mills-ratio tail bound, and root for $R \ge \ln 2$.
* `softQuantRateLb1_le_ibOptimalRate`, `softQuantRateLb2_le_ibOptimalRate`,
  `softQuantAchievableRate`, `prop_soft_quant`: achievable IB lower bounds across $[0, \infty)$.
* `alphaLb1_zero`, `softQuantRelevance_zero`, `softQuantRateLb1_zero`, `tendsto_alphaLb1_atTop`,
  `tendsto_alphaLb2_atTop`, `tendsto_softQuantRelevance_atTop`, `tendsto_softQuantRateLb1_atTop`,
  `tendsto_softQuantRateLb2_atTop`, `tendsto_softQuantAchievableRate_atTop`: limiting regimes.

## Source correspondence
* `\label{eq:by convexity of f}`, `\label{eq:b_delta}` (`paper_v7.tex:579-601, 662-663, 3443-3498`):
  `sqrt_one_add_sq_sub_one_le_log_cosh`, `convexOn_sqrt_one_add_mul_sq`,
  `sqrt_sub_one_le_integral_log_cosh_gaussianReal`, `sqrt_one_add_mul_softMomentG_sq_le_integral`,
  `softUpperBound1`, `toReal_ibComplexity_softQuantKernel_le_bound1`,
  `ibComplexity_softQuantKernel_le_bound1`, `alphaLb1`, `alphaLb1_denom_pos`,
  `alphaLb1_discriminant_pos`, `alphaLb1_radicand_num_nonneg`, `softUpperBound1_alphaLb1`,
  `softQuantRateLb1`.
* `\label{eq:LB_2_original_bound}`,
  `\label{eq:alpha_2}` (`paper_v7.tex:603-651, 664, 3500-3511`):
  `abs_sub_log_two_le_log_cosh`, `sub_log_two_le_log_cosh`, `gaussianQ_neg_mul_le`,
  `integral_abs_gaussianReal_unit`, `integral_abs_gaussianReal_soft`,
  `mul_abs_le_integral_abs_gaussianReal`, `softUpperBound2`,
  `toReal_ibComplexity_softQuantKernel_le_bound2`, `ibComplexity_softQuantKernel_le_bound2`,
  `alphaLb2`, `alphaLb2_denom_pos`, `softUpperBound2_alphaLb2`, `softQuantRateLb2`.
* `\label{theo:main-results}`, `\label{eq:alpha}` (`paper_v7.tex:657-668`):
  `softQuantRateLb1_le_ibSoftQuantOptimalRate`, `softQuantRateLb1_le_ibOptimalRate`,
  `softQuantRateLb2_le_ibSoftQuantOptimalRate`, `softQuantRateLb2_le_ibOptimalRate`,
  `softQuantAchievableRate`, `softQuantAchievableRate_le_ibSoftQuantOptimalRate`,
  `softQuantAchievableRate_le_ibOptimalRate`, `prop_soft_quant_of_log_two_le`,
  `prop_soft_quant_of_lt_log_two`, `prop_soft_quant`.
* `\label{rem:limiting_cases_soft}`, `\label{ch:extreme_points}` (`paper_v7.tex:670-674,
  3623-3632`): `alphaLb1_zero`, `softQuantRelevance_zero`, `softQuantRelevance_zero_left`,
  `softQuantRateLb1_zero`, `softQuantAchievableRate_zero`, `tendsto_alphaLb1_atTop`,
  `tendsto_alphaLb2_atTop`, `tendsto_softQuantRelevance_atTop`, `tendsto_softQuantRateLb1_atTop`,
  `tendsto_softQuantRateLb2_atTop`, `tendsto_softQuantAchievableRate_atTop`.

## Formalization Notes
None.
-/

public section
open Filter InformationTheory MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal NNReal Topology
namespace Papers.arxiv_2302_03549
/-! ### First hyperbolic-cosine relaxation, two-stage Jensen bound, and quadratic root -/
private lemma self_le_sinh_of_nonneg {x : ℝ} (hx : 0 ≤ x) : x ≤ sinh x := by
  let g : ℝ → ℝ := fun t ↦ sinh t - t
  have hmono : MonotoneOn g (Ici 0) :=
    monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ici 0) (by dsimp [g]; fun_prop)
      (fun t _ ↦ ((hasDerivAt_sinh t).sub (hasDerivAt_id t)).hasDerivWithinAt)
      (fun t _ ↦ sub_nonneg.mpr (one_le_cosh t))
  have h0 : g 0 ≤ g x := hmono (mem_Ici.mpr le_rfl) hx hx
  dsimp [g] at h0; rw [sinh_zero, sub_zero] at h0; linarith
/-- Global hyperbolic-cosine lower bound $\sqrt{1 + x^2} - 1 \le \ln \cosh(x)$ for all $x$. -/
theorem sqrt_one_add_sq_sub_one_le_log_cosh (x : ℝ) :
    sqrt (1 + x ^ 2) - 1 ≤ log (cosh x) := by
  have hnonneg : ∀ t : ℝ, 0 ≤ t → sqrt (1 + t ^ 2) - 1 ≤ log (cosh t) := fun t ht ↦ by
    let φ : ℝ → ℝ := fun u ↦ log (cosh u) - (sqrt (1 + u ^ 2) - 1)
    have hcont : Continuous φ :=
      (Continuous.log continuous_cosh fun u ↦ (cosh_pos u).ne').sub
        ((continuous_const.add (continuous_id.pow 2)).sqrt.sub continuous_const)
    have hderiv : ∀ u : ℝ, HasDerivAt φ (sinh u / cosh u - u / sqrt (1 + u ^ 2)) u := fun u ↦ by
      have hs : HasDerivAt (fun u : ℝ ↦ sqrt (1 + u ^ 2)) (u / sqrt (1 + u ^ 2)) u := by
        convert HasDerivAt.sqrt ((hasDerivAt_const u (1 : ℝ)).add (hasDerivAt_pow 2 u))
          (by positivity : (1 : ℝ) + u ^ 2 ≠ 0) using 1
        dsimp only [Pi.add_apply]; ring
      exact ((hasDerivAt_cosh u).log (cosh_pos u).ne').sub (hs.sub_const 1)
    have hmono : MonotoneOn φ (Ici 0) :=
      monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ici 0) hcont.continuousOn
        (fun u _ ↦ (hderiv u).hasDerivWithinAt) fun u hu ↦ by
          have hu0 : 0 ≤ u := interior_subset hu
          have hsh : u ≤ sinh u := self_le_sinh_of_nonneg hu0
          rw [sub_nonneg, div_le_div_iff₀ (by positivity) (cosh_pos u)]
          refine le_of_sq_le_sq ?_ (mul_nonneg (hu0.trans hsh) (sqrt_nonneg _))
          have hcsq : cosh u ^ 2 = 1 + sinh u ^ 2 := by linarith [cosh_sq_sub_sinh_sq u]
          rw [mul_pow, mul_pow, hcsq, sq_sqrt (by positivity : 0 ≤ 1 + u ^ 2)]
          nlinarith [sq_nonneg u, sq_nonneg (sinh u)]
    have h0 : φ 0 ≤ φ t := hmono (mem_Ici.mpr le_rfl) ht ht
    dsimp [φ] at h0
    rw [cosh_zero, log_one, zero_pow two_ne_zero, add_zero, sqrt_one, sub_self, sub_zero] at h0
    linarith
  rcases le_total 0 x with hx | hx
  · exact hnonneg x hx
  · have h := hnonneg (-x) (neg_nonneg.mpr hx); rwa [neg_sq, cosh_neg] at h
/-- Global convexity of $t \mapsto \sqrt{1 + c^2 t^2}$ on $\mathbb{R}$. -/
theorem convexOn_sqrt_one_add_mul_sq (c : ℝ) :
    ConvexOn ℝ univ (fun t : ℝ ↦ sqrt (1 + c ^ 2 * t ^ 2)) := by
  refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩; simp only [smul_eq_mul]
  set u := c * x; set v := c * y
  have huv : 1 + u * v ≤ sqrt (1 + u ^ 2) * sqrt (1 + v ^ 2) := by
    refine le_of_sq_le_sq ?_ (by positivity)
    rw [mul_pow, sq_sqrt (by positivity), sq_sqrt (by positivity)]; nlinarith [sq_nonneg (u - v)]
  have hlhs : 1 + c ^ 2 * (a * x + b * y) ^ 2 =
      a ^ 2 * (1 + u ^ 2) + b ^ 2 * (1 + v ^ 2) + 2 * a * b * (1 + u * v) := by
    have h1 : (a + b) ^ 2 = 1 := by rw [hab, one_pow]
    dsimp [u, v]; linear_combination -h1
  refine le_of_sq_le_sq ?_ (by positivity)
  rw [sq_sqrt (by positivity : 0 ≤ 1 + c ^ 2 * (a * x + b * y) ^ 2), hlhs, add_sq, mul_pow a,
    mul_pow b, sq_sqrt (by positivity), sq_sqrt (by positivity)]
  have hab_nn : 0 ≤ 2 * a * b := by positivity
  simp only [u, v, mul_pow] at huv ⊢; nlinarith
private lemma integrable_sqrt_one_add_mul_sq_gaussianReal (c m : ℝ) :
    Integrable (fun t : ℝ ↦ sqrt (1 + c ^ 2 * t ^ 2)) (gaussianReal m 1) := by
  refine ((integrable_const (1 : ℝ)).add
    ((TauCeti.Probability.integrable_abs_gaussianReal m 1).const_mul |c|)).mono'
    ((continuous_const.add (continuous_const.mul (continuous_id.pow 2))).sqrt.aestronglyMeasurable)
    (Eventually.of_forall fun t ↦ ?_)
  dsimp only [Pi.add_apply]; rw [norm_of_nonneg (sqrt_nonneg _)]
  refine le_of_sq_le_sq ?_ (by positivity)
  rw [sq_sqrt (by positivity), add_sq, one_pow, mul_pow, sq_abs, sq_abs]
  nlinarith [mul_nonneg (abs_nonneg c) (abs_nonneg t)]
/-- First Jensen stage: under $T \sim \mathcal{N}(\alpha u, 1)$, $\mathbb{E}[\ln \cosh(\alpha T)]
\ge \sqrt{1 + \alpha^4 u^2} - 1$. -/
theorem sqrt_sub_one_le_integral_log_cosh_gaussianReal (α u : ℝ) :
    sqrt (1 + α ^ 4 * u ^ 2) - 1 ≤ ∫ t, log (cosh (α * t)) ∂gaussianReal (α * u) 1 := by
  have hjen := (convexOn_sqrt_one_add_mul_sq α).map_integral_le
    ((continuous_const.add (continuous_const.mul (continuous_id.pow 2))).sqrt.continuousOn)
    isClosed_univ (Eventually.of_forall fun _ ↦ mem_univ _)
    ((memLp_id_gaussianReal 2).integrable one_le_two)
    (integrable_sqrt_one_add_mul_sq_gaussianReal α (α * u))
  simp only [id_eq, integral_id_gaussianReal] at hjen
  rw [show α ^ 2 * (α * u) ^ 2 = α ^ 4 * u ^ 2 by ring] at hjen
  have hmono : ∫ t, (sqrt (1 + α ^ 2 * t ^ 2) - 1) ∂gaussianReal (α * u) 1 ≤
      ∫ t, log (cosh (α * t)) ∂gaussianReal (α * u) 1 :=
    integral_mono ((integrable_sqrt_one_add_mul_sq_gaussianReal α (α * u)).sub
      (integrable_const 1)) (integrable_log_cosh_gaussianReal α (α * u)) fun t ↦ by
        simpa [mul_pow] using sqrt_one_add_sq_sub_one_le_log_cosh (α * t)
  rw [integral_sub (integrable_sqrt_one_add_mul_sq_gaussianReal α (α * u)) (integrable_const 1),
    integral_const, probReal_univ, one_smul] at hmono
  linarith
private lemma integrable_sqrt_tanhGmmMeasure (β α : ℝ) :
    Integrable (fun u : ℝ ↦ sqrt (1 + α ^ 4 * u ^ 2)) (tanhGmmMeasure β) := by
  refine (integrable_const (sqrt (1 + α ^ 4))).mono'
    ((continuous_const.add (continuous_const.mul (continuous_id.pow 2))).sqrt.aestronglyMeasurable)
    ?_
  filter_upwards [ae_abs_lt_one_tanhGmmMeasure β] with u hu
  rw [norm_of_nonneg (sqrt_nonneg _)]
  have hu2 : u ^ 2 ≤ 1 := by rw [← sq_abs]; nlinarith [abs_nonneg u]
  exact sqrt_le_sqrt (by nlinarith [sq_nonneg (α ^ 2)])
/-- Second Jensen stage: $\sqrt{1 + \alpha^4 g(\beta)^2} \le
\mathbb{E}[\sqrt{1 + \alpha^4 \widehat{X}^2}]$. -/
theorem sqrt_one_add_mul_softMomentG_sq_le_integral (β α : ℝ) :
    sqrt (1 + α ^ 4 * (softMomentG β) ^ 2) ≤
      ∫ u, sqrt (1 + α ^ 4 * u ^ 2) ∂tanhGmmMeasure β := by
  have hg_int : Integrable (fun u : ℝ ↦ sqrt (1 + (α ^ 2) ^ 2 * |u| ^ 2)) (tanhGmmMeasure β) := by
    simpa [sq_abs, ← pow_mul] using integrable_sqrt_tanhGmmMeasure β α
  have hjen := (convexOn_sqrt_one_add_mul_sq (α ^ 2)).map_integral_le
    ((continuous_const.add (continuous_const.mul (continuous_id.pow 2))).sqrt.continuousOn)
    isClosed_univ (Eventually.of_forall fun _ ↦ mem_univ _)
    (integrable_abs_tanhGmmMeasure β) hg_int
  simpa only [← softMomentG_def, sq_abs, ← pow_mul] using hjen
/-- First analytic complexity upper bound $\frac{\alpha^2}{2}(1 + f(\beta)) -
\sqrt{1 + \alpha^4 g(\beta)^2} + 1$. -/
noncomputable def softUpperBound1 (β α : ℝ) : ℝ :=
  α ^ 2 / 2 * (1 + softMomentF β) - sqrt (1 + α ^ 4 * (softMomentG β) ^ 2) + 1
lemma softUpperBound1_def (β α : ℝ) : softUpperBound1 β α =
    α ^ 2 / 2 * (1 + softMomentF β) - sqrt (1 + α ^ 4 * (softMomentG β) ^ 2) + 1 := by rfl
/-- Real-valued complexity bound $I(X; T) \le \mathrm{softUpperBound1}(\beta, \alpha)$. -/
theorem toReal_ibComplexity_softQuantKernel_le_bound1 (β α : ℝ) :
    (ibComplexity β (softQuantKernel β α)).toReal ≤ softUpperBound1 β α := by
  have h1 : ∫ u, (sqrt (1 + α ^ 4 * u ^ 2) - 1) ∂tanhGmmMeasure β ≤
      ∫ u, (∫ t, log (cosh (α * t)) ∂gaussianReal (α * u) 1) ∂tanhGmmMeasure β :=
    integral_mono ((integrable_sqrt_tanhGmmMeasure β α).sub (integrable_const 1))
      (integrable_integral_log_cosh_tanhGmmMeasure β α)
      (sqrt_sub_one_le_integral_log_cosh_gaussianReal α)
  rw [integral_sub (integrable_sqrt_tanhGmmMeasure β α) (integrable_const 1), integral_const,
    probReal_univ, one_smul] at h1
  rw [softUpperBound1_def]
  linarith [toReal_ibComplexity_softQuantKernel_le_variational β α,
    sqrt_one_add_mul_softMomentG_sq_le_integral β α]
/-- Extended-nonnegative complexity bound $I(X; T) \le \mathrm{softUpperBound1}(\beta, \alpha)$. -/
theorem ibComplexity_softQuantKernel_le_bound1 (β α : ℝ) :
    ibComplexity β (softQuantKernel β α) ≤ ENNReal.ofReal (softUpperBound1 β α) := by
  rw [← ENNReal.ofReal_toReal (ibComplexity_softQuantKernel_ne_top β α)]
  exact ENNReal.ofReal_le_ofReal (toReal_ibComplexity_softQuantKernel_le_bound1 β α)
/-- Closed-form gain $\alpha_{\mathrm{lb}_1}(\beta, R)$ solving $\mathrm{softUpperBound1}(\beta,
\alpha) = R$ for $R \ge 0$. -/
noncomputable def alphaLb1 (β R : ℝ) : ℝ :=
  sqrt (((R - 1) * (1 + softMomentF β) +
    sqrt ((1 + softMomentF β) ^ 2 + 4 * (softMomentG β) ^ 2 * (R ^ 2 - 2 * R))) /
    (((1 + softMomentF β) ^ 2 - 4 * (softMomentG β) ^ 2) / 2))
lemma alphaLb1_def (β R : ℝ) : alphaLb1 β R =
    sqrt (((R - 1) * (1 + softMomentF β) +
      sqrt ((1 + softMomentF β) ^ 2 + 4 * (softMomentG β) ^ 2 * (R ^ 2 - 2 * R))) /
      (((1 + softMomentF β) ^ 2 - 4 * (softMomentG β) ^ 2) / 2)) := by rfl
theorem alphaLb1_nonneg (β R : ℝ) : 0 ≤ alphaLb1 β R := sqrt_nonneg _
/-- Strict positivity of the denominator $\frac{(1 + f(\beta))^2 - 4 g(\beta)^2}{2}$ of
$\alpha_{\mathrm{lb}_1}^2$. -/
theorem alphaLb1_denom_pos (β : ℝ) :
    0 < ((1 + softMomentF β) ^ 2 - 4 * (softMomentG β) ^ 2) / 2 := by
  have hminus := one_add_softMomentF_sub_two_softMomentG_pos β
  have hplus : 0 < 1 + softMomentF β + 2 * softMomentG β := by
    linarith [softMomentF_nonneg β, softMomentG_nonneg β]
  have hprod := mul_pos hminus hplus
  linarith
/-- Strict positivity of the quadratic discriminant $\Delta = (1 + f(\beta))^2 +
4 g(\beta)^2 (R^2 - 2R)$ for every $R \in \mathbb{R}$. -/
theorem alphaLb1_discriminant_pos (β R : ℝ) :
    0 < (1 + softMomentF β) ^ 2 + 4 * (softMomentG β) ^ 2 * (R ^ 2 - 2 * R) := by
  have hd := alphaLb1_denom_pos β
  have hsq : 0 ≤ 4 * (softMomentG β) ^ 2 * (R - 1) ^ 2 := by positivity
  linarith
/-- Nonnegativity of the numerator $(R - 1)(1 + f(\beta)) + \sqrt{\Delta}$ of
$\alpha_{\mathrm{lb}_1}^2$ for all $R \ge 0$. -/
theorem alphaLb1_radicand_num_nonneg (β : ℝ) {R : ℝ} (hR : 0 ≤ R) :
    0 ≤ (R - 1) * (1 + softMomentF β) +
      sqrt ((1 + softMomentF β) ^ 2 + 4 * (softMomentG β) ^ 2 * (R ^ 2 - 2 * R)) := by
  have hA : 0 < 1 + softMomentF β := by linarith [softMomentF_nonneg β]
  rcases le_or_gt 1 R with h1 | h1
  · exact add_nonneg (mul_nonneg (sub_nonneg.mpr h1) hA.le) (sqrt_nonneg _)
  · have hb_nn : 0 ≤ (1 - R) * (1 + softMomentF β) := mul_nonneg (by linarith) hA.le
    have hdiff : ((1 - R) * (1 + softMomentF β)) ^ 2 ≤
        (1 + softMomentF β) ^ 2 + 4 * (softMomentG β) ^ 2 * (R ^ 2 - 2 * R) := by
      have hR2 : R * (2 - R) ≥ 0 := mul_nonneg hR (by linarith)
      nlinarith [alphaLb1_denom_pos β]
    have hle := (sqrt_sq hb_nn).symm.trans_le (sqrt_le_sqrt hdiff)
    linarith
/-- Exact quadratic root identity $\mathrm{softUpperBound1}(\beta, \alpha_{\mathrm{lb}_1}(\beta,
R)) = R$ for all $R \ge 0$. -/
theorem softUpperBound1_alphaLb1 (β : ℝ) {R : ℝ} (hR : 0 ≤ R) :
    softUpperBound1 β (alphaLb1 β R) = R := by
  set A := 1 + softMomentF β; set G := softMomentG β
  set Δ := A ^ 2 + 4 * G ^ 2 * (R ^ 2 - 2 * R); set D := (A ^ 2 - 4 * G ^ 2) / 2
  have hA : 0 < A := by dsimp [A]; linarith [softMomentF_nonneg β]
  have hD : 0 < D := alphaLb1_denom_pos β
  have hD2 : A ^ 2 - 4 * G ^ 2 ≠ 0 := by dsimp [D] at hD; linarith
  have hΔ : 0 < Δ := alphaLb1_discriminant_pos β R
  have hnum : 0 ≤ (R - 1) * A + sqrt Δ := alphaLb1_radicand_num_nonneg β hR
  set x := ((R - 1) * A + sqrt Δ) / D
  have hx_sq : (alphaLb1 β R) ^ 2 = x := by rw [alphaLb1_def]; exact sq_sqrt (div_nonneg hnum hD.le)
  have hx_pow4 : (alphaLb1 β R) ^ 4 = x ^ 2 := by
    rw [show (alphaLb1 β R) ^ 4 = ((alphaLb1 β R) ^ 2) ^ 2 by ring, hx_sq]
  have hlhs_nn : 0 ≤ x / 2 * A + 1 - R := by
    have heq : x / 2 * A + 1 - R = (A * sqrt Δ + 4 * G ^ 2 * (R - 1)) / (A ^ 2 - 4 * G ^ 2) := by
      dsimp [x, D]; field_simp [hD2]; ring
    rw [heq]; refine div_nonneg ?_ (by dsimp [D] at hD; linarith)
    rcases le_or_gt 1 R with h1 | h1
    · exact add_nonneg (by positivity) (mul_nonneg (by positivity) (by linarith))
    · have hcmp : (4 * G ^ 2 * (1 - R)) ^ 2 ≤ (A * sqrt Δ) ^ 2 := by
        rw [mul_pow A, sq_sqrt hΔ.le]
        have hpos1 : 0 < A ^ 2 - 4 * G ^ 2 := by dsimp [D] at hD; linarith
        have hpos2 : 0 ≤ A ^ 2 + 4 * G ^ 2 * (R - 1) ^ 2 := by positivity
        have hid : A ^ 2 * Δ - (4 * G ^ 2 * (1 - R)) ^ 2 =
            (A ^ 2 - 4 * G ^ 2) * (A ^ 2 + 4 * G ^ 2 * (R - 1) ^ 2) := by dsimp [Δ]; ring
        nlinarith
      have hle := le_of_sq_le_sq hcmp (mul_nonneg hA.le (sqrt_nonneg _))
      linarith
  have hquad : 1 + x ^ 2 * G ^ 2 = (x / 2 * A + 1 - R) ^ 2 := by
    dsimp only [x, D]; field_simp [hD2]; ring_nf
    rw [sq_sqrt hΔ.le]; dsimp only [Δ]; ring
  rw [softUpperBound1_def, hx_sq, hx_pow4, hquad, sqrt_sq hlhs_nn]; dsimp [A]; ring
/-- First soft-quantization achievable rate $I_3(\alpha_{\mathrm{lb}_1}) =
I(Y; T)\big|_{\alpha = \alpha_{\mathrm{lb}_1}(\beta, R)}$. -/
noncomputable def softQuantRateLb1 (β R : ℝ) : ℝ := softQuantRelevance β (alphaLb1 β R)
lemma softQuantRateLb1_def (β R : ℝ) :
    softQuantRateLb1 β R = softQuantRelevance β (alphaLb1 β R) := by rfl
/-! ### Second hyperbolic-cosine relaxation, folded-Gaussian expectation, and high-rate root -/
/-- Global linear lower bound $|x| - \ln 2 \le \ln \cosh(x)$ for all $x \in \mathbb{R}$. -/
theorem abs_sub_log_two_le_log_cosh (x : ℝ) : |x| - log 2 ≤ log (cosh x) := by
  have hc : exp |x| / 2 ≤ cosh x := by
    have habs : cosh |x| = cosh x := by
      rcases le_total 0 x with hx | hx
      · rw [abs_of_nonneg hx]
      · rw [abs_of_nonpos hx, cosh_neg]
    rw [← habs, cosh_eq]; linarith [exp_pos (-|x|)]
  have hlog := log_le_log (by positivity) hc
  rwa [log_div (exp_ne_zero _) two_ne_zero, log_exp] at hlog
/-- Linear lower bound $x - \ln 2 \le \ln \cosh(x)$ for all $x \in \mathbb{R}$. -/
theorem sub_log_two_le_log_cosh (x : ℝ) : x - log 2 ≤ log (cosh x) :=
  (sub_le_sub_right (le_abs_self x) _).trans (abs_sub_log_two_le_log_cosh x)
/-- Gaussian Mills-ratio tail upper bound $Q(-\alpha u) \le \frac{-\exp(-\alpha^2 u^2 / 2)}{\alpha
u \sqrt{2\pi}}$ for $\alpha > 0$ and $u < 0$. -/
theorem gaussianQ_neg_mul_le {α u : ℝ} (hα : 0 < α) (hu : u < 0) :
    gaussianQ (-(α * u)) ≤
      (α * u * sqrt (2 * π))⁻¹ * (-Real.exp (-(α ^ 2 * u ^ 2 / 2))) := by
  have hy : 0 < -(α * u) := neg_pos.mpr (mul_neg_of_pos_of_neg hα hu)
  have hdiv : gaussianQ (-(α * u)) ≤ gaussianPDFReal 0 1 (-(α * u)) / (-(α * u)) :=
    (le_div_iff₀' hy).mpr (mul_gaussianQ_lt_gaussianPDFReal (-(α * u))).le
  refine hdiv.trans_eq ?_
  rw [gaussianPDFReal]; simp only [NNReal.coe_one, mul_one, sub_zero]
  have hne : α * u ≠ 0 := mul_ne_zero hα.ne' hu.ne
  have hs : sqrt (2 * π) ≠ 0 := (sqrt_pos.mpr two_pi_pos).ne'
  rw [show -(-(α * u)) ^ 2 / 2 = -(α ^ 2 * u ^ 2 / 2) by ring]; field_simp [hne, hs]
private lemma integrable_mul_gaussianPDFReal :
    Integrable (fun s : ℝ ↦ s * gaussianPDFReal 0 1 s) := by
  have h1 : Integrable (fun s : ℝ ↦ s) (gaussianReal 0 1) :=
    (memLp_id_gaussianReal 2).integrable one_le_two
  rw [gaussianReal_of_var_ne_zero 0 one_ne_zero, integrable_withDensity_iff
    (measurable_gaussianPDF 0 1) (Eventually.of_forall fun _ ↦ gaussianPDF_lt_top)] at h1
  exact h1.congr (Eventually.of_forall fun s ↦ by dsimp only; rw [toReal_gaussianPDF])
private lemma setIntegral_mul_gaussianPDFReal_Ioi (a : ℝ) :
    ∫ s in Ioi a, s * gaussianPDFReal 0 1 s = gaussianPDFReal 0 1 a := by
  let F : ℝ → ℝ := fun s ↦ -((sqrt (2 * π))⁻¹ * Real.exp (-s ^ 2 / 2))
  have hFeq : ∀ s, gaussianPDFReal 0 1 s = -F s := fun s ↦ by simp [F, gaussianPDFReal]
  have hderiv : ∀ s ∈ Ici a, HasDerivAt F (s * gaussianPDFReal 0 1 s) s := fun s _ ↦ by
    have hd : HasDerivAt (fun t : ℝ ↦ -t ^ 2 / 2) (-s) s := by
      convert (((hasDerivAt_pow 2 s).neg).div_const 2) using 1; ring
    convert ((hd.exp.const_mul (sqrt (2 * π))⁻¹).neg) using 1; rw [hFeq s]; dsimp [F]; ring
  have hlim : Tendsto F atTop (𝓝 0) := by
    have hexp : Tendsto (fun s : ℝ ↦ Real.exp (-s ^ 2 / 2)) atTop (𝓝 0) :=
      tendsto_exp_atBot.comp ((tendsto_neg_atTop_atBot.comp
        ((tendsto_pow_atTop (by norm_num : 2 ≠ 0)).comp tendsto_id)).atBot_div_const zero_lt_two)
    simpa [F] using (hexp.const_mul (sqrt (2 * π))⁻¹).neg
  rw [integral_Ioi_of_hasDerivAt_of_tendsto' hderiv integrable_mul_gaussianPDFReal.integrableOn
    hlim, zero_sub, hFeq a]
/-- Exact folded-Gaussian first absolute moment $\mathbb{E}_{T \sim \mathcal{N}(m, 1)}[|T|] =
2 \phi(|m|) + |m|(1 - 2 Q(|m|))$. -/
theorem integral_abs_gaussianReal_unit (m : ℝ) :
    ∫ t, |t| ∂gaussianReal m 1 =
      2 * gaussianPDFReal 0 1 |m| + |m| * (1 - 2 * gaussianQ |m|) := by
  have hmap : gaussianReal m 1 = (gaussianReal 0 1).map (fun s ↦ s + m) := by
    simpa using (gaussianReal_map_add_const (μ := 0) (v := 1) m).symm
  rw [hmap, integral_map (by fun_prop) continuous_abs.aestronglyMeasurable]
  have hsplit : (fun s : ℝ ↦ |s + m|) =
      fun s ↦ -(s + m) + (Ioi (-m)).indicator (fun s ↦ 2 * (s + m)) s := by
    ext s; by_cases hs : -m < s
    · rw [indicator_of_mem hs, abs_of_pos (by linarith)]; ring
    · rw [indicator_of_notMem hs, abs_of_nonpos (by linarith)]; ring
  have hid_int : Integrable (fun s : ℝ ↦ s) (gaussianReal 0 1) :=
    (memLp_id_gaussianReal 2).integrable one_le_two
  have hint1 : Integrable (fun s : ℝ ↦ -(s + m)) (gaussianReal 0 1) :=
    (hid_int.add (integrable_const m)).neg
  have hint2 : Integrable ((Ioi (-m)).indicator fun s : ℝ ↦ 2 * (s + m)) (gaussianReal 0 1) :=
    ((hid_int.add (integrable_const m)).const_mul 2).indicator measurableSet_Ioi
  rw [hsplit, integral_add hint1 hint2, integral_neg, integral_add hid_int (integrable_const m),
    integral_id_gaussianReal, integral_const, probReal_univ, one_smul, zero_add]
  have hwd : (∫ s, (Ioi (-m)).indicator (fun s ↦ 2 * (s + m)) s ∂gaussianReal 0 1) =
      2 * ∫ s in Ioi (-m), (s * gaussianPDFReal 0 1 s + m * gaussianPDFReal 0 1 s) := by
    rw [gaussianReal_of_var_ne_zero 0 one_ne_zero,
      integral_withDensity_eq_integral_toReal_smul (measurable_gaussianPDF 0 1)
        (Eventually.of_forall fun _ ↦ gaussianPDF_lt_top), ← integral_indicator measurableSet_Ioi,
      ← integral_const_mul]
    refine integral_congr_ae (Eventually.of_forall fun s ↦ ?_)
    by_cases hs : s ∈ Ioi (-m)
    · simp only [hs, indicator_of_mem, toReal_gaussianPDF, smul_eq_mul]; ring
    · simp [hs]
  have hm_int : IntegrableOn (fun s : ℝ ↦ m * gaussianPDFReal 0 1 s) (Ioi (-m)) :=
    ((integrable_gaussianPDFReal 0 1).const_mul m).integrableOn
  rw [hwd, integral_add integrable_mul_gaussianPDFReal.integrableOn hm_int,
    setIntegral_mul_gaussianPDFReal_Ioi (-m), integral_const_mul,
    ← gaussianQ_eq_integral_gaussianPDFReal (-m), gaussianQ_neg]
  have hpdf_abs : gaussianPDFReal 0 1 (-m) = gaussianPDFReal 0 1 |m| := by
    rcases le_total 0 m with hm | hm
    · rw [abs_of_nonneg hm, TauCeti.Probability.gaussianPDFReal_neg, neg_zero]
    · rw [abs_of_nonpos hm]
  rw [hpdf_abs]
  rcases le_total 0 m with hm | hm
  · rw [abs_of_nonneg hm]; ring
  · rw [abs_of_nonpos hm, gaussianQ_neg]; ring
/-- Folded-Gaussian expectation for $T \mid \widehat{X} = u \sim \mathcal{N}(\alpha u, 1)$ when
$\alpha \ge 0$. -/
theorem integral_abs_gaussianReal_soft {α : ℝ} (hα : 0 ≤ α) (u : ℝ) :
    ∫ t, |t| ∂gaussianReal (α * u) 1 =
      2 * gaussianPDFReal 0 1 (α * |u|) + α * |u| * (1 - 2 * gaussianQ (α * |u|)) := by
  rw [integral_abs_gaussianReal_unit (α * u), abs_mul, abs_of_nonneg hα]
/-- Lower bound $\alpha |u| \le \mathbb{E}_{T \sim \mathcal{N}(\alpha u, 1)}[|T|]$ deduced from the
folded-Gaussian formula and Mills-ratio tail bound. -/
theorem mul_abs_le_integral_abs_gaussianReal {α : ℝ} (hα : 0 ≤ α) (u : ℝ) :
    α * |u| ≤ ∫ t, |t| ∂gaussianReal (α * u) 1 := by
  rw [integral_abs_gaussianReal_soft hα u]
  linarith [mul_gaussianQ_lt_gaussianPDFReal (α * |u|)]
/-- Second analytic complexity upper bound $\alpha^2(\frac{1}{2} + \frac{f(\beta)}{2} - g(\beta)) +
\ln 2$. -/
noncomputable def softUpperBound2 (β α : ℝ) : ℝ :=
  α ^ 2 * (1 / 2 + softMomentF β / 2 - softMomentG β) + log 2
lemma softUpperBound2_def (β α : ℝ) : softUpperBound2 β α =
    α ^ 2 * (1 / 2 + softMomentF β / 2 - softMomentG β) + log 2 := by rfl
/-- Real-valued complexity bound $I(X; T) \le \mathrm{softUpperBound2}(\beta, \alpha)$. -/
theorem toReal_ibComplexity_softQuantKernel_le_bound2 (β α : ℝ) :
    (ibComplexity β (softQuantKernel β α)).toReal ≤ softUpperBound2 β α := by
  have hpt (u : ℝ) : α ^ 2 * |u| - log 2 ≤
      ∫ t, log (cosh (α * t)) ∂gaussianReal (α * u) 1 := by
    have h1 : ∫ t, (|α * t| - log 2) ∂gaussianReal (α * u) 1 ≤
        ∫ t, log (cosh (α * t)) ∂gaussianReal (α * u) 1 :=
      integral_mono (((TauCeti.Probability.integrable_abs_gaussianReal (α * u) 1).const_mul |α|
        |>.congr (Eventually.of_forall fun t ↦ (abs_mul α t).symm)).sub (integrable_const _))
        (integrable_log_cosh_gaussianReal α (α * u)) fun t ↦ abs_sub_log_two_le_log_cosh (α * t)
    have h2 : ∫ t, (|α * t| - log 2) ∂gaussianReal (α * u) 1 =
        |α| * (∫ t, |t| ∂gaussianReal (α * u) 1) - log 2 := by
      rw [show (fun t : ℝ ↦ |α * t| - log 2) = fun t ↦ |α| * |t| - log 2 by ext t; rw [abs_mul],
        integral_sub ((TauCeti.Probability.integrable_abs_gaussianReal (α * u) 1).const_mul |α|)
          (integrable_const _), integral_const_mul, integral_const, probReal_univ, one_smul]
    have h3 : |α| * (|α| * |u|) ≤ |α| * ∫ t, |t| ∂gaussianReal (α * u) 1 := by
      refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg α)
      rw [integral_abs_gaussianReal_unit (α * u), abs_mul]
      linarith [mul_gaussianQ_lt_gaussianPDFReal (|α| * |u|)]
    rw [← mul_assoc, ← sq, sq_abs] at h3; linarith
  have hint_lhs : Integrable (fun u : ℝ ↦ α ^ 2 * |u| - log 2) (tanhGmmMeasure β) :=
    ((integrable_abs_tanhGmmMeasure β).const_mul (α ^ 2)).sub (integrable_const _)
  have hint_ineq := integral_mono hint_lhs (integrable_integral_log_cosh_tanhGmmMeasure β α) hpt
  rw [integral_sub ((integrable_abs_tanhGmmMeasure β).const_mul (α ^ 2)) (integrable_const _),
    integral_const_mul, ← softMomentG_def, integral_const, probReal_univ, one_smul] at hint_ineq
  rw [softUpperBound2_def]; linarith [toReal_ibComplexity_softQuantKernel_le_variational β α]
/-- Extended-nonnegative complexity bound $I(X; T) \le \mathrm{softUpperBound2}(\beta, \alpha)$. -/
theorem ibComplexity_softQuantKernel_le_bound2 (β α : ℝ) :
    ibComplexity β (softQuantKernel β α) ≤ ENNReal.ofReal (softUpperBound2 β α) := by
  rw [← ENNReal.ofReal_toReal (ibComplexity_softQuantKernel_ne_top β α)]
  exact ENNReal.ofReal_le_ofReal (toReal_ibComplexity_softQuantKernel_le_bound2 β α)
/-- Closed-form gain $\alpha_{\mathrm{lb}_2}(\beta, R)$ solving $\mathrm{softUpperBound2}(\beta,
\alpha) = R$ for $R \ge \ln 2$. -/
noncomputable def alphaLb2 (β R : ℝ) : ℝ :=
  sqrt ((R - log 2) / (1 / 2 + softMomentF β / 2 - softMomentG β))
lemma alphaLb2_def (β R : ℝ) : alphaLb2 β R =
    sqrt ((R - log 2) / (1 / 2 + softMomentF β / 2 - softMomentG β)) := by rfl
theorem alphaLb2_nonneg (β R : ℝ) : 0 ≤ alphaLb2 β R := sqrt_nonneg _
/-- Strict positivity of the denominator $\frac{1}{2} + \frac{f(\beta)}{2} - g(\beta)$ of
$\alpha_{\mathrm{lb}_2}^2$. -/
theorem alphaLb2_denom_pos (β : ℝ) : 0 < 1 / 2 + softMomentF β / 2 - softMomentG β := by
  linarith [one_add_softMomentF_sub_two_softMomentG_pos β]
/-- Exact root identity $\mathrm{softUpperBound2}(\beta, \alpha_{\mathrm{lb}_2}(\beta, R)) = R$ for
all $R \ge \ln 2$. -/
theorem softUpperBound2_alphaLb2 (β : ℝ) {R : ℝ} (hR : log 2 ≤ R) :
    softUpperBound2 β (alphaLb2 β R) = R := by
  have hd := alphaLb2_denom_pos β
  rw [softUpperBound2_def, alphaLb2_def, sq_sqrt (div_nonneg (sub_nonneg.mpr hR) hd.le),
    div_mul_cancel₀ _ hd.ne', sub_add_cancel]
/-- Second soft-quantization achievable rate $I_4(\alpha_{\mathrm{lb}_2}) =
I(Y; T)\big|_{\alpha = \alpha_{\mathrm{lb}_2}(\beta, R)}$. -/
noncomputable def softQuantRateLb2 (β R : ℝ) : ℝ := softQuantRelevance β (alphaLb2 β R)
lemma softQuantRateLb2_def (β R : ℝ) :
    softQuantRateLb2 β R = softQuantRelevance β (alphaLb2 β R) := by rfl
/-! ### Achievable information bottleneck rate bounds via soft quantization -/
/-- At $\alpha = \alpha_{\mathrm{lb}_1}(\beta, R)$, soft quantization satisfies $I(X; T) \le R$ for
all $R \ge 0$. -/
theorem ibComplexity_softQuantKernel_alphaLb1_le (β : ℝ) {R : ℝ} (hR : 0 ≤ R) :
    ibComplexity β (softQuantKernel β (alphaLb1 β R)) ≤ ENNReal.ofReal R :=
  (ibComplexity_softQuantKernel_le_bound1 β (alphaLb1 β R)).trans_eq
    (by rw [softUpperBound1_alphaLb1 β hR])
/-- First soft-quantization rate lower bound on the soft-quantization subproblem for $R \ge 0$. -/
theorem softQuantRateLb1_le_ibSoftQuantOptimalRate (β : ℝ) {R : ℝ} (hR : 0 ≤ R) :
    softQuantRateLb1 β R ≤ ibSoftQuantOptimalRate β R :=
  softQuantRelevance_le_ibSoftQuantOptimalRate β R (alphaLb1_nonneg β R)
    (ibComplexity_softQuantKernel_alphaLb1_le β hR)
/-- First soft-quantization rate lower bound on $I^\star(Y; T)$ for all $R \ge 0$. -/
theorem softQuantRateLb1_le_ibOptimalRate (β : ℝ) {R : ℝ} (hR : 0 ≤ R) :
    softQuantRateLb1 β R ≤ ibOptimalRate β R :=
  (softQuantRateLb1_le_ibSoftQuantOptimalRate β hR).trans
    (ibSoftQuantOptimalRate_le_ibOptimalRate β R)
/-- At $\alpha = \alpha_{\mathrm{lb}_2}(\beta, R)$, soft quantization satisfies $I(X; T) \le R$ for
$R \ge \ln 2$. -/
theorem ibComplexity_softQuantKernel_alphaLb2_le (β : ℝ) {R : ℝ} (hR : log 2 ≤ R) :
    ibComplexity β (softQuantKernel β (alphaLb2 β R)) ≤ ENNReal.ofReal R :=
  (ibComplexity_softQuantKernel_le_bound2 β (alphaLb2 β R)).trans_eq
    (by rw [softUpperBound2_alphaLb2 β hR])
/-- Second soft-quantization rate lower bound on the soft-quantization subproblem for
$R \ge \ln 2$. -/
theorem softQuantRateLb2_le_ibSoftQuantOptimalRate (β : ℝ) {R : ℝ} (hR : log 2 ≤ R) :
    softQuantRateLb2 β R ≤ ibSoftQuantOptimalRate β R :=
  softQuantRelevance_le_ibSoftQuantOptimalRate β R (alphaLb2_nonneg β R)
    (ibComplexity_softQuantKernel_alphaLb2_le β hR)
/-- Second soft-quantization rate lower bound on $I^\star(Y; T)$ for all $R \ge \ln 2$. -/
theorem softQuantRateLb2_le_ibOptimalRate (β : ℝ) {R : ℝ} (hR : log 2 ≤ R) :
    softQuantRateLb2 β R ≤ ibOptimalRate β R :=
  (softQuantRateLb2_le_ibSoftQuantOptimalRate β hR).trans
    (ibSoftQuantOptimalRate_le_ibOptimalRate β R)
/-- Piecewise combined soft-quantization achievable rate across $R \in [0, \infty)$. -/
noncomputable def softQuantAchievableRate (β R : ℝ) : ℝ :=
  if log 2 ≤ R then max (softQuantRateLb1 β R) (softQuantRateLb2 β R) else softQuantRateLb1 β R
lemma softQuantAchievableRate_def (β R : ℝ) : softQuantAchievableRate β R =
    if log 2 ≤ R then max (softQuantRateLb1 β R) (softQuantRateLb2 β R)
    else softQuantRateLb1 β R := by rfl
theorem softQuantAchievableRate_of_log_two_le (β : ℝ) {R : ℝ} (hR : log 2 ≤ R) :
    softQuantAchievableRate β R = max (softQuantRateLb1 β R) (softQuantRateLb2 β R) := by
  rw [softQuantAchievableRate_def]; split_ifs; rfl
theorem softQuantAchievableRate_of_lt_log_two (β : ℝ) {R : ℝ} (hR : R < log 2) :
    softQuantAchievableRate β R = softQuantRateLb1 β R := by
  have hnot : ¬ log 2 ≤ R := not_le.mpr hR; rw [softQuantAchievableRate_def]; split_ifs; rfl
/-- For $R \ge \ln 2$, $\max(I_3(\alpha_{\mathrm{lb}_1}), I_4(\alpha_{\mathrm{lb}_2}))$ lower-bounds
both the soft-quantization optimal rate and $I^\star(Y; T)$. -/
theorem prop_soft_quant_of_log_two_le (β : ℝ) {R : ℝ} (hR : log 2 ≤ R) :
    max (softQuantRateLb1 β R) (softQuantRateLb2 β R) ≤ ibSoftQuantOptimalRate β R ∧
      max (softQuantRateLb1 β R) (softQuantRateLb2 β R) ≤ ibOptimalRate β R := by
  have hR0 : 0 ≤ R := (log_nonneg (by norm_num)).trans hR
  exact ⟨max_le (softQuantRateLb1_le_ibSoftQuantOptimalRate β hR0)
    (softQuantRateLb2_le_ibSoftQuantOptimalRate β hR),
    max_le (softQuantRateLb1_le_ibOptimalRate β hR0) (softQuantRateLb2_le_ibOptimalRate β hR)⟩
/-- For $0 \le R < \ln 2$, the combined soft-quantization rate equals $I_3(\alpha_{\mathrm{lb}_1})$
and lower-bounds both the soft-quantization optimal rate and $I^\star(Y; T)$. -/
theorem prop_soft_quant_of_lt_log_two (β : ℝ) {R : ℝ} (hR₀ : 0 ≤ R) (hR : R < log 2) :
    softQuantAchievableRate β R = softQuantRateLb1 β R ∧
      softQuantRateLb1 β R ≤ ibSoftQuantOptimalRate β R ∧
      softQuantRateLb1 β R ≤ ibOptimalRate β R :=
  ⟨softQuantAchievableRate_of_lt_log_two β hR, softQuantRateLb1_le_ibSoftQuantOptimalRate β hR₀,
   softQuantRateLb1_le_ibOptimalRate β hR₀⟩
/-- Lower bound of `softQuantAchievableRate` on the soft-quantization optimal rate for $R \ge 0$. -/
theorem softQuantAchievableRate_le_ibSoftQuantOptimalRate (β : ℝ) {R : ℝ} (hR : 0 ≤ R) :
    softQuantAchievableRate β R ≤ ibSoftQuantOptimalRate β R := by
  rw [softQuantAchievableRate_def]; split_ifs with hlog
  · exact (prop_soft_quant_of_log_two_le β hlog).1
  · exact softQuantRateLb1_le_ibSoftQuantOptimalRate β hR
/-- Lower bound of `softQuantAchievableRate` on $I^\star(Y; T)$ for all $R \ge 0$. -/
theorem softQuantAchievableRate_le_ibOptimalRate (β : ℝ) {R : ℝ} (hR : 0 ≤ R) :
    softQuantAchievableRate β R ≤ ibOptimalRate β R :=
  (softQuantAchievableRate_le_ibSoftQuantOptimalRate β hR).trans
    (ibSoftQuantOptimalRate_le_ibOptimalRate β R)
/-- Analytic soft-quantization achievable lower bound on $I^\star(Y; T)$ across both regimes $R \ge
\ln 2$ and $0 \le R < \ln 2$. -/
theorem prop_soft_quant (β : ℝ) {R : ℝ} (hR : 0 ≤ R) :
    (if log 2 ≤ R then max (softQuantRateLb1 β R) (softQuantRateLb2 β R)
      else softQuantRateLb1 β R) ≤ ibSoftQuantOptimalRate β R ∧
    (if log 2 ≤ R then max (softQuantRateLb1 β R) (softQuantRateLb2 β R)
      else softQuantRateLb1 β R) ≤ ibOptimalRate β R :=
  ⟨softQuantAchievableRate_le_ibSoftQuantOptimalRate β hR,
   softQuantAchievableRate_le_ibOptimalRate β hR⟩
/-! ### Limiting regimes at zero complexity and as rate tends to infinity -/
/-- At $R = 0$, the first analytic gain root vanishes: $\alpha_{\mathrm{lb}_1}(\beta, 0) = 0$. -/
@[simp] theorem alphaLb1_zero (β : ℝ) : alphaLb1 β 0 = 0 := by
  have hA : 0 ≤ 1 + softMomentF β := by linarith [softMomentF_nonneg β]
  rw [alphaLb1_def, show (0 : ℝ) ^ 2 - 2 * 0 = 0 by ring, mul_zero, add_zero, sqrt_sq hA]
  ring_nf; exact sqrt_zero
/-- At zero gain $\alpha = 0$, the soft quantization channel carries zero relevance. -/
@[simp] theorem softQuantRelevance_zero (β : ℝ) : softQuantRelevance β 0 = 0 := by
  rw [softQuantRelevance_def, show softQuantKernel β 0 = Kernel.const ℝ (gaussianReal 0 1) by
    ext x s _; simp, ibRelevance_const]
/-- At $\beta = 0$, the soft quantization channel carries zero relevance for every gain $\alpha$. -/
@[simp] theorem softQuantRelevance_zero_left (α : ℝ) : softQuantRelevance 0 α = 0 := by
  rw [softQuantRelevance_def, show softQuantKernel 0 α = Kernel.const ℝ (gaussianReal 0 1) by
    ext x s _; simp, ibRelevance_const]
/-- At $R = 0$, the first soft-quantization achievable rate vanishes. -/
@[simp] theorem softQuantRateLb1_zero (β : ℝ) : softQuantRateLb1 β 0 = 0 := by
  rw [softQuantRateLb1_def, alphaLb1_zero, softQuantRelevance_zero]
/-- At $R = 0$, the combined soft-quantization achievable rate vanishes. -/
@[simp] theorem softQuantAchievableRate_zero (β : ℝ) : softQuantAchievableRate β 0 = 0 := by
  rw [softQuantAchievableRate_of_lt_log_two β (log_pos one_lt_two), softQuantRateLb1_zero]
/-- As $R \to \infty$, the first analytic gain $\alpha_{\mathrm{lb}_1}(\beta, R) \to \infty$. -/
theorem tendsto_alphaLb1_atTop (β : ℝ) : Tendsto (alphaLb1 β) atTop atTop := by
  have hA : 0 < 1 + softMomentF β := by linarith [softMomentF_nonneg β]
  have hD : 0 < ((1 + softMomentF β) ^ 2 - 4 * (softMomentG β) ^ 2) / 2 := alphaLb1_denom_pos β
  have hlin : Tendsto (fun R : ℝ ↦ ((1 + softMomentF β) / (((1 + softMomentF β) ^ 2 -
      4 * (softMomentG β) ^ 2) / 2)) * (R - 1)) atTop atTop := by
    simpa [sub_eq_add_neg] using
      (tendsto_atTop_add_const_right atTop (-1) tendsto_id).const_mul_atTop (div_pos hA hD)
  refine tendsto_sqrt_atTop.comp (tendsto_atTop_mono' atTop ?_ hlin)
  filter_upwards [eventually_ge_atTop (1 : ℝ)] with R _; rw [mul_comm, ← mul_div_assoc]
  exact div_le_div_of_nonneg_right (le_add_of_nonneg_right (sqrt_nonneg _)) hD.le
/-- As $R \to \infty$, the second analytic gain $\alpha_{\mathrm{lb}_2}(\beta, R) \to \infty$. -/
theorem tendsto_alphaLb2_atTop (β : ℝ) : Tendsto (alphaLb2 β) atTop atTop := by
  have hD : 0 < 1 / 2 + softMomentF β / 2 - softMomentG β := alphaLb2_denom_pos β
  refine tendsto_sqrt_atTop.comp ?_
  simpa [div_eq_inv_mul, sub_eq_add_neg] using
    (tendsto_atTop_add_const_right atTop (-log 2) tendsto_id).const_mul_atTop (inv_pos.mpr hD)
private lemma rescaled_softQuantKernel_bind_eq_prod_map (P : Measure ℝ) (β : ℝ) {α : ℝ}
    (hα : α ≠ 0) :
    ((softQuantKernel β α).map (α⁻¹ * ·)) ∘ₘ P =
      (P.prod (gaussianReal 0 1)).map (fun p : ℝ × ℝ ↦ tanh (β * p.1) + α⁻¹ * p.2) := by
  have hm : Measurable (fun t : ℝ ↦ α⁻¹ * t) := measurable_const_mul α⁻¹
  have hg : Measurable (fun p : ℝ × ℝ ↦ tanh (β * p.1) + α⁻¹ * p.2) := by fun_prop
  ext s hs; rw [Measure.bind_apply hs (Kernel.measurable _).aemeasurable, Measure.map_apply hg hs,
    Measure.prod_apply (hg hs)]; refine lintegral_congr fun x ↦ ?_
  rw [Kernel.map_apply' _ hm x hs, softQuantKernel_apply, ← Measure.map_apply hm hs,
    show gaussianReal 0 1 (Prod.mk x ⁻¹' ((fun p : ℝ × ℝ ↦ tanh (β * p.1) + α⁻¹ * p.2) ⁻¹' s)) =
      ((gaussianReal 0 1).map (fun z : ℝ ↦ tanh (β * x) + α⁻¹ * z)) s by
        rw [Measure.map_apply (by fun_prop) hs]; rfl,
    gaussianReal_map_const_mul, TauCeti.Probability.gaussianReal_map_const_add_const_mul,
    inv_mul_cancel_left₀ hα, mul_zero, add_zero]
private noncomputable def rescaledSoftProb (P : Measure ℝ) [IsProbabilityMeasure P]
    (β α : ℝ) : ProbabilityMeasure ℝ :=
  have : IsMarkovKernel ((softQuantKernel β α).map (α⁻¹ * ·)) :=
    Kernel.IsMarkovKernel.map _ (measurable_const_mul _)
  (((softQuantKernel β α).map (α⁻¹ * ·)) ∘ₘ P).toProbabilityMeasure
private lemma coe_rescaledSoftProb (P : Measure ℝ) [IsProbabilityMeasure P] (β α : ℝ) :
    (rescaledSoftProb P β α : Measure ℝ) = ((softQuantKernel β α).map (α⁻¹ * ·)) ∘ₘ P := by rfl
private noncomputable def tanhMapProb (P : Measure ℝ) [IsProbabilityMeasure P]
    (β : ℝ) : ProbabilityMeasure ℝ :=
  have : IsProbabilityMeasure (P.map (tanhObsMap β)) :=
    ⟨by rw [Measure.map_apply (measurable_tanhObsMap β) MeasurableSet.univ, preimage_univ,
          measure_univ]⟩
  (P.map (tanhObsMap β)).toProbabilityMeasure
private lemma coe_tanhMapProb (P : Measure ℝ) [IsProbabilityMeasure P] (β : ℝ) :
    (tanhMapProb P β : Measure ℝ) = P.map (tanhObsMap β) := by rfl
private lemma tendsto_rescaledSoftProb (P : Measure ℝ) [IsProbabilityMeasure P] (β : ℝ) :
    Tendsto (rescaledSoftProb P β) atTop (𝓝 (tanhMapProb P β)) := by
  rw [ProbabilityMeasure.tendsto_iff_forall_integral_tendsto]; intro f
  simp only [coe_rescaledSoftProb, coe_tanhMapProb]
  have hev : ∀ᶠ α : ℝ in atTop,
      (∫ y, (f : ℝ → ℝ) y ∂(((softQuantKernel β α).map (α⁻¹ * ·)) ∘ₘ P)) =
        ∫ p : ℝ × ℝ, f (tanh (β * p.1) + α⁻¹ * p.2) ∂(P.prod (gaussianReal 0 1)) := by
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with α hα
    rw [rescaled_softQuantKernel_bind_eq_prod_map P β hα.ne',
      integral_map (by fun_prop) f.continuous.aestronglyMeasurable]
  have hlim : Tendsto (fun α : ℝ ↦
      ∫ p : ℝ × ℝ, f (tanh (β * p.1) + α⁻¹ * p.2) ∂(P.prod (gaussianReal 0 1))) atTop
      (𝓝 (∫ p : ℝ × ℝ, f (tanh (β * p.1)) ∂(P.prod (gaussianReal 0 1)))) :=
    tendsto_integral_filter_of_dominated_convergence (fun _ ↦ ‖f‖)
      (Eventually.of_forall fun _ ↦ (f.continuous.comp (by fun_prop)).aestronglyMeasurable)
      (Eventually.of_forall fun _ ↦ ae_of_all _ fun _ ↦ f.norm_coe_le_norm _)
      (integrable_const ‖f‖) (ae_of_all _ fun p ↦ by
        have hpt : Tendsto (fun α : ℝ ↦ tanh (β * p.1) + α⁻¹ * p.2) atTop (𝓝 (tanh (β * p.1))) := by
          simpa using tendsto_const_nhds.add (tendsto_inv_atTop_zero.mul_const p.2)
        exact (f.continuous.tendsto (tanh (β * p.1))).comp hpt)
  have hrhs : ∫ p : ℝ × ℝ, (f : ℝ → ℝ) (tanh (β * p.1)) ∂(P.prod (gaussianReal 0 1)) =
      ∫ u, (f : ℝ → ℝ) u ∂(P.map (tanhObsMap β)) := by
    have hf_int : Integrable (fun p : ℝ × ℝ ↦ (f : ℝ → ℝ) (tanh (β * p.1)))
        (P.prod (gaussianReal 0 1)) := (integrable_const ‖f‖).mono'
      (f.continuous.comp (by fun_prop)).aestronglyMeasurable
      (ae_of_all _ fun _ ↦ f.norm_coe_le_norm _)
    rw [integral_prod _ hf_int, integral_map (measurable_tanhObsMap β).aemeasurable
      f.continuous.aestronglyMeasurable]
    simp [integral_const, probReal_univ]
  rw [← hrhs]; exact hlim.congr' (hev.mono fun _ h ↦ h.symm)
private lemma mutualInfo_uniformBoolMeasure_compProd_eq_sum {κ : Kernel Bool ℝ}
    [IsMarkovKernel κ] :
    (mutualInfo (uniformBoolMeasure ⊗ₘ κ)).toReal =
      2⁻¹ * (klDiv (κ false) (κ ∘ₘ uniformBoolMeasure)).toReal +
        2⁻¹ * (klDiv (κ true) (κ ∘ₘ uniformBoolMeasure)).toReal := by
  have hmi : mutualInfo (uniformBoolMeasure ⊗ₘ κ) = ((2⁻¹ : ℝ≥0) : ℝ≥0∞) *
      klDiv (κ false) (κ ∘ₘ uniformBoolMeasure) + ((2⁻¹ : ℝ≥0) : ℝ≥0∞) *
      klDiv (κ true) (κ ∘ₘ uniformBoolMeasure) := by
    rw [← channelMutualInfo_def, channelMutualInfo_eq_lintegral_klDiv]
    nth_rw 1 [uniformBoolMeasure_def]; simp [lintegral_dirac, ENNReal.smul_def, smul_eq_mul]
  have hfin (b : Bool) : klDiv (κ b) (κ ∘ₘ uniformBoolMeasure) ≠ ∞ :=
    ((klDiv_apply_comp_uniformBoolMeasure_le_log_two κ b).trans_lt ENNReal.ofReal_lt_top).ne
  rw [hmi, ENNReal.toReal_add (ENNReal.mul_ne_top ENNReal.coe_ne_top (hfin false))
    (ENNReal.mul_ne_top ENNReal.coe_ne_top (hfin true)), ENNReal.toReal_mul, ENNReal.toReal_mul]
  simp
private lemma uniformBoolMeasure_compProd_map (η : Kernel Bool ℝ) [IsMarkovKernel η]
    {g : ℝ → ℝ} (hg : Measurable g) :
    uniformBoolMeasure ⊗ₘ η.map g = (uniformBoolMeasure ⊗ₘ η).map (Prod.map id g) := by
  have : IsMarkovKernel (η.map g) := Kernel.IsMarkovKernel.map _ hg
  refine Measure.ext_prod fun {s t} hs ht ↦ ?_
  rw [Measure.compProd_apply (hs.prod ht),
    Measure.map_apply (measurable_id.prodMap hg) (hs.prod ht),
    show Prod.map id g ⁻¹' (s ×ˢ t) = s ×ˢ (g ⁻¹' t) by ext ⟨a, b⟩; simp,
    Measure.compProd_apply (hs.prod (hg ht))]
  exact lintegral_congr fun b ↦ by by_cases hb : b ∈ s <;> simp [hb, Kernel.map_apply' _ hg b ht]
private lemma mutualInfo_awgnBpskKernel_map_tanhObsMap {β : ℝ} (hβ : β ≠ 0) :
    (mutualInfo (uniformBoolMeasure ⊗ₘ ((awgnBpskKernel β).map (tanhObsMap β)))).toReal =
      mutualInfoYX β := by
  let e := tanhObsMap β
  let r : ℝ → ℝ := fun u ↦ if u ∈ Ioo (-1 : ℝ) 1 then β⁻¹ * artanh u else 0
  have he : Measurable e := measurable_tanhObsMap β
  have hr : Measurable r := ContinuousOn.measurable_piecewise
    (continuousOn_const.mul continuousOn_artanh) continuousOn_const measurableSet_Ioo
  have her : Function.LeftInverse r e := fun x ↦ by
    dsimp [r, e]; split_ifs with h
    · rw [tanhObsMap_apply, artanh_tanh, inv_mul_cancel_left₀ hβ]
    · exact absurd (tanhObsMap_mem_Ioo β x) h
  have : IsMarkovKernel ((awgnBpskKernel β).map e) := Kernel.IsMarkovKernel.map _ he
  have hkr : ((awgnBpskKernel β).map e).map r = awgnBpskKernel β := by
    ext b s hs; rw [Kernel.map_apply' _ hr b hs, Kernel.map_apply' _ he b (hr hs)]
    rw [show e ⁻¹' (r ⁻¹' s) = s by ext x; simp [her x]]
  rw [mutualInfoYX_def, bpskAwgnJoint_def]; congr 1; apply le_antisymm
  · rw [uniformBoolMeasure_compProd_map _ he]; exact mutualInfo_map_prodMap_le _ measurable_id he
  · nth_rw 1 [← hkr, uniformBoolMeasure_compProd_map _ hr]
    exact mutualInfo_map_prodMap_le _ measurable_id hr
/-- As the gain $\alpha \to \infty$, the soft-quantization relevance $I(Y; T)$ converges to the full
source-observation mutual information $I(Y; X)$. -/
theorem tendsto_softQuantRelevance_atTop (β : ℝ) :
    Tendsto (softQuantRelevance β) atTop (𝓝 (mutualInfoYX β)) := by
  by_cases hβ : β = 0
  · subst hβ; simp only [mutualInfoYX_zero]
    exact tendsto_const_nhds.congr fun α ↦ (softQuantRelevance_zero_left α).symm
  · rw [tendsto_order]; refine ⟨fun c hc ↦ ?_, fun c hc ↦ Eventually.of_forall fun α ↦ by
      rw [softQuantRelevance_def]
      exact (ibRelevance_le_mutualInfoYX β (softQuantKernel β α)).trans_lt hc⟩
    let η₀ : Kernel Bool ℝ := (awgnBpskKernel β).map (tanhObsMap β)
    have : IsMarkovKernel η₀ := Kernel.IsMarkovKernel.map _ (measurable_tanhObsMap β)
    let κ : ℝ → Kernel Bool ℝ := fun α ↦ (softQuantKernel β α).map (α⁻¹ * ·) ∘ₖ awgnBpskKernel β
    have hκ_mk (α : ℝ) : IsMarkovKernel (κ α) := by
      have : IsMarkovKernel ((softQuantKernel β α).map (α⁻¹ * ·)) :=
        Kernel.IsMarkovKernel.map _ (measurable_const_mul _)
      dsimp [κ]; infer_instance
    let L (b : Bool) : ℝ := (klDiv (η₀ b) (η₀ ∘ₘ uniformBoolMeasure)).toReal
    have hsum : mutualInfoYX β = 2⁻¹ * L false + 2⁻¹ * L true := by
      rw [← mutualInfo_awgnBpskKernel_map_tanhObsMap hβ]
      exact mutualInfo_uniformBoolMeasure_compProd_eq_sum
    have hlsc (b : Bool) {r : ℝ} (hr : r < L b) :
        ∀ᶠ α : ℝ in atTop, r < (klDiv (κ α b) (κ α ∘ₘ uniformBoolMeasure)).toReal := by
      rcases lt_or_ge r 0 with hr0 | hr0
      · exact Eventually.of_forall fun α ↦ hr0.trans_le ENNReal.toReal_nonneg
      · have hη_b : η₀ b = (awgnBpskKernel β b).map (tanhObsMap β) :=
          Kernel.map_apply _ (measurable_tanhObsMap β) b
        have hη_m : η₀ ∘ₘ uniformBoolMeasure = (gmmMeasure β).map (tanhObsMap β) := by
          ext s hs; rw [Measure.bind_apply hs (Kernel.measurable _).aemeasurable,
            Measure.map_apply (measurable_tanhObsMap β) hs, gmmMeasure_def,
            Measure.bind_apply (measurable_tanhObsMap β hs) (Kernel.measurable _).aemeasurable]
          exact lintegral_congr fun a ↦ Kernel.map_apply' _ (measurable_tanhObsMap β) a hs
        have h_enn : ENNReal.ofReal r <
            klDiv (tanhMapProb (awgnBpskKernel β b) β : Measure ℝ)
              (tanhMapProb (gmmMeasure β) β : Measure ℝ) := by
          rw [coe_tanhMapProb, coe_tanhMapProb, ← hη_b, ← hη_m]
          have hfin : klDiv (η₀ b) (η₀ ∘ₘ uniformBoolMeasure) ≠ ∞ :=
            ((klDiv_apply_comp_uniformBoolMeasure_le_log_two η₀ b).trans_lt
              ENNReal.ofReal_lt_top).ne
          rw [← ENNReal.ofReal_toReal hfin]
          exact (ENNReal.ofReal_lt_ofReal_iff_of_nonneg hr0).mpr hr
        have hpair := (tendsto_rescaledSoftProb (awgnBpskKernel β b) β).prodMk_nhds
          (tendsto_rescaledSoftProb (gmmMeasure β) β)
        have hev_kl := TauCeti.lowerSemicontinuous_klDiv_probabilityMeasure
          (tanhMapProb (awgnBpskKernel β b) β, tanhMapProb (gmmMeasure β) β) _ h_enn
        filter_upwards [hpair.eventually hev_kl] with α hα_lt
        have := hκ_mk α
        have hκ_b : κ α b = ((softQuantKernel β α).map (α⁻¹ * ·)) ∘ₘ awgnBpskKernel β b :=
          Kernel.comp_apply _ _ b
        have hκ_m : κ α ∘ₘ uniformBoolMeasure =
            ((softQuantKernel β α).map (α⁻¹ * ·)) ∘ₘ gmmMeasure β := by
          rw [← Measure.comp_assoc, ← gmmMeasure_def]
        simp only [coe_rescaledSoftProb, ← hκ_b, ← hκ_m] at hα_lt
        have hfin : klDiv (κ α b) (κ α ∘ₘ uniformBoolMeasure) ≠ ∞ :=
          ((klDiv_apply_comp_uniformBoolMeasure_le_log_two (κ α) b).trans_lt
            ENNReal.ofReal_lt_top).ne
        exact (ENNReal.ofReal_lt_iff_lt_toReal hr0 hfin).mp hα_lt
    let ε := (mutualInfoYX β - c) / 2
    have hε : 0 < ε := by dsimp [ε]; linarith
    filter_upwards [eventually_gt_atTop (0 : ℝ), hlsc false (sub_lt_self (L false) hε),
      hlsc true (sub_lt_self (L true) hε)] with α hα hf ht
    have := hκ_mk α
    have hrel : softQuantRelevance β α =
        (mutualInfo (uniformBoolMeasure ⊗ₘ κ α)).toReal := by
      have hinv : Function.LeftInverse (fun u : ℝ ↦ α * u) (fun u : ℝ ↦ α⁻¹ * u) :=
        fun u ↦ mul_inv_cancel_left₀ hα.ne' u
      rw [softQuantRelevance_def, ← ibRelevance_map_of_leftInverse β (softQuantKernel β α)
        (measurable_const_mul α⁻¹) (measurable_const_mul α) hinv, ibRelevance_def]
    rw [hrel, mutualInfo_uniformBoolMeasure_compProd_eq_sum]
    dsimp only [ε] at hf ht; linarith
/-- As $R \to \infty$, the first soft-quantization achievable rate $I_3(\alpha_{\mathrm{lb}_1})$
converges to $I(Y; X)$. -/
theorem tendsto_softQuantRateLb1_atTop (β : ℝ) :
    Tendsto (softQuantRateLb1 β) atTop (𝓝 (mutualInfoYX β)) :=
  (tendsto_softQuantRelevance_atTop β).comp (tendsto_alphaLb1_atTop β)
/-- As $R \to \infty$, the second soft-quantization achievable rate $I_4(\alpha_{\mathrm{lb}_2})$
converges to $I(Y; X)$. -/
theorem tendsto_softQuantRateLb2_atTop (β : ℝ) :
    Tendsto (softQuantRateLb2 β) atTop (𝓝 (mutualInfoYX β)) :=
  (tendsto_softQuantRelevance_atTop β).comp (tendsto_alphaLb2_atTop β)
/-- As $R \to \infty$, the combined soft-quantization achievable rate converges to $I(Y; X)$. -/
theorem tendsto_softQuantAchievableRate_atTop (β : ℝ) :
    Tendsto (softQuantAchievableRate β) atTop (𝓝 (mutualInfoYX β)) := by
  have hmax : Tendsto (fun R : ℝ ↦ max (softQuantRateLb1 β R) (softQuantRateLb2 β R))
      atTop (𝓝 (mutualInfoYX β)) := by
    simpa [max_self] using (tendsto_softQuantRateLb1_atTop β).max (tendsto_softQuantRateLb2_atTop β)
  refine hmax.congr' ?_
  filter_upwards [eventually_ge_atTop (log 2)] with R hR
  exact (softQuantAchievableRate_of_log_two_le β hR).symm
end Papers.arxiv_2302_03549
