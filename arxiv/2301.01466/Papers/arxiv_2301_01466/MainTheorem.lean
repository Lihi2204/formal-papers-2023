module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nomvelo Karabo Sibisi, "A Probabilistic
   Perspective on Feller, Pollard and the Complete Monotonicity of the Mittag-Leffler Function",
   arXiv:2301.01466v2, https://arxiv.org/abs/2301.01466. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2301_01466.AlternativeRep
public import Papers.arxiv_2301_01466.HybridSpectral
public import Papers.arxiv_2301_01466.ThreeParamPollard
public import TauCeti.Analysis.CompletelyMonotone.Composition

import PaperLib.Analysis.SpecialFunctions.MittagLeffler
import Mathlib.Analysis.SpecialFunctions.Gamma.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import TauCeti.Analysis.CompletelyMonotone.Bernstein.Power

/-!
# Two-Parameter Pollard Representation, Bernstein Composition, and Source Discrepancies

This module completes the formalization of Nomvelo Karabo Sibisi, *A Probabilistic Perspective on
Feller, Pollard and the Complete Monotonicity of the Mittag-Leffler Function*
(`arXiv:2301.01466v2`), covering:

* **Section 4.2** (`\label{sec:2par}`, `thm:ML2par`): the two-parameter Pollard density
  $p_{\alpha, \beta}$ (`pollardTwoDensity`), distribution function $P_{\alpha, \beta}$
  (`pollardTwoCDF`), finite representing measures `pollardTwoMeasure` and `pollardTwoNNMeasure` of
  total mass $\Gamma(\beta)^{-1}$, their $\beta = 1$ reduction to the one-parameter Pollard
  distribution, the Laplace representation of $E_{\alpha, \beta}(-\lambda x^\alpha)$ (`eq:ML2par`),
  and complete monotonicity of $x \mapsto E_{\alpha, \beta}(-x)$ for $0 < \alpha < 1$ and
  $\beta > \alpha$.
* **Section 5 specialization**: reduction of the three-parameter Pollard density, CDF, measure,
  and Gamma-mixture density at $\gamma = \beta = 1$ to the one-parameter Pollard distribution and
  `stableGammaMixtureDensity`.
* **Section 7** (`\label{sec:consequence}`, `\label{def:Bernstein}`–`\label{eq:Qabg}`): Bernstein
  function composition (`TauCeti.IsBernsteinFunction` and
  `TauCeti.IsContinuousCompletelyMonotoneOnIoi.comp_isBernsteinFunction`), complete monotonicity of
  $E_{\alpha, \beta}^\gamma(-\eta(x))$ and $E_{\alpha, \beta}^\gamma(-\lambda x^\alpha)$, unique
  existence and total mass $\Gamma(\beta)^{-1}$ of the representing measure
  $Q_{\alpha, \beta}^\gamma(\cdot \mid \lambda)$ on $\mathbb{R}_{\ge 0}$, and its identification
  with $R_{\alpha, 1}^\gamma(\cdot \mid \lambda)$ (`spectralMeasureR α 1 γ lam`) when $\beta = 1$.
* **Source discrepancies verification**: compiling counterexamples for the omitted $\Gamma(\gamma)
  x^{\beta - 1}$ factor in `(eq:ML3par)`, the omitted $1 / \Gamma(\gamma)$ factor in the first line
  of `(eq:PollardP3par)`, divergence of `(eq:LaplaceML)` at $s = 0$, failure of complete
  monotonicity of $x^{\beta - 1} E_{\alpha, \beta}^\gamma(-\lambda x^\alpha)$ for $\beta > 1$,
  negativity and non-integrability of $r_{\alpha, \beta}^\gamma$ for $\beta \ge \alpha \gamma + 1$,
  divergence of `(eq:StieltjesSabg)` for $1 / 2 < \alpha < 1$, and signedness of
  $s_{\alpha, \beta}^\gamma$.

## Main declarations

All declarations below are in `Papers.arxiv_2301_01466`:

* `pollardTwoDensity`, `pollardTwoCDF`, `pollardTwoMeasure`, `pollardTwoNNMeasure`:
  two-parameter Pollard density, CDF, and finite representing measures of total mass
  $\Gamma(\beta)^{-1}$.
* `pollardTwoCDF_eq_integral_wTwo`, `pollardTwoCDF_eq_integral_causalConv`,
  `pollardTwoCDF_eq_integral_scale_causalConv`: equivalent integral representations of
  $P_{\alpha, \beta}$ (`eq:PollardP2par`).
* `pollardTwoDensity_one_eq_pollardDensity`, `pollardTwoCDF_one_eq_pollardCDF`,
  `pollardTwoMeasure_one_eq_pollardMeasure`, `pollardThreeDensity_one_one_eq_pollardDensity`,
  `pollardThreeCDF_one_one_eq_pollardCDF`, `pollardThreeMeasure_one_one_eq_pollardMeasure`,
  `mul_genGammaMixtureDensity_one_one_eq`: $\beta = 1$ and $\gamma = \beta = 1$ specializations.
* `mittagLeffler_neg_mul_rpow_eq_laplace_pollardTwoDensity`,
  `mittagLeffler_neg_eq_laplace_pollardTwoDensity`, `representsLaplace_pollardTwoNNMeasure`,
  `isContinuousCompletelyMonotoneOnIoi_mittagLeffler_neg`: Laplace representation and complete
  monotonicity of $x \mapsto E_{\alpha, \beta}(-x)$ (`thm:ML2par`).
* `isBernsteinFunction_mul_rpow`, `isContinuousCompletelyMonotoneOnIoi_prabhakar_neg_comp`,
  `isContinuousCompletelyMonotoneOnIoi_prabhakar_neg_mul_rpow`,
  `existsUnique_representsLaplace_prabhakar_neg_mul_rpow`,
  `measure_univ_of_representsLaplace_prabhakar`,
  `eq_spectralMeasureR_beta_one_of_representsLaplace`: Bernstein composition (`thm:composition`),
  existence/uniqueness of $Q_{\alpha, \beta}^\gamma$ (`eq:Qabg`), and $Q_{\alpha, 1}^\gamma =
  R_{\alpha, 1}^\gamma$.
* `erratum_eq_ML3par_counterexample_scale`, `erratum_eq_ML3par_counterexample_gamma`,
  `erratum_eq_PollardP3par_counterexample`, `erratum_eq_LaplaceML_zero_not_integrableOn`,
  `erratum_rpow_mul_prabhakar_not_completelyMonotone_of_gt_one`,
  `erratum_spectralDensityR_neg_and_not_integrableOn_of_ge_add_one`,
  `erratum_eq_StieltjesSabg_not_integrableOn_of_gt_half`,
  `erratum_spectralDensityS_signed`: compiling counterexamples for the source discrepancies
  documented in `README.md#formalization-notes`.

## Source correspondence

In `MittagLeffler.tex` (`arXiv:2301.01466v2`, Sections 4.2, 5, 6, 7):
* `\label{thm:ML2par}`, `\label{eq:PollardP2par}`: `pollardTwoDensity`,
  `pollardTwoCDF`, `pollardTwoMeasure`, `pollardTwoNNMeasure`,
  `pollardTwoCDF_eq_integral_wTwo`, `pollardTwoCDF_eq_integral_causalConv`,
  `pollardTwoCDF_eq_integral_scale_causalConv`,
  `mittagLeffler_neg_mul_rpow_eq_laplace_pollardTwoDensity`,
  `isContinuousCompletelyMonotoneOnIoi_mittagLeffler_neg`.
* `\label{def:Bernstein}`,
  `\label{eq:Qabg}`: `isBernsteinFunction_mul_rpow`,
  `isContinuousCompletelyMonotoneOnIoi_prabhakar_neg_comp`,
  `isContinuousCompletelyMonotoneOnIoi_prabhakar_neg_mul_rpow`,
  `existsUnique_representsLaplace_prabhakar_neg_mul_rpow`,
  `measure_univ_of_representsLaplace_prabhakar`,
  `eq_spectralMeasureR_beta_one_of_representsLaplace`.

## Formalization Notes

Compiling counterexamples for `(eq:ML3par)`, `(eq:PollardP3par)`, `(eq:LaplaceML)` at $s = 0$,
and the Section 6 parameter-boundary regimes are provided at the end of this module; see
`README.md#formalization-notes` for full source line references.
-/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory Set Topology
open scoped ENNReal NNReal ProbabilityTheory Real

namespace Papers.arxiv_2301_01466

/-! ### Section 4.2: Two-Parameter Pollard Representation (`thm:ML2par`) -/

/-- Two-parameter Pollard density $p_{\alpha, \beta}(u) = p_{\alpha, \beta}^1(u)$
(`eq:PollardP2par`):
$$p_{\alpha, \beta}(u) = \{\rho_{\alpha, \beta} \star f_\alpha\}(u^{-1/\alpha})\,
  u^{(\beta - 1)/\alpha - 1}$$
for $u > 0$, extended by $0$ for $u \le 0$. Total mass is $\Gamma(\beta)^{-1}$. -/
noncomputable def pollardTwoDensity (α β u : ℝ) : ℝ :=
  if 0 < u then
    causalConv (rhoTwo α β) (stableSubDensity (2 * α) 1) (u ^ (-1 / α)) *
      u ^ ((β - 1) / α - 1)
  else 0

lemma pollardTwoDensity_def (α β u : ℝ) :
    pollardTwoDensity α β u =
      if 0 < u then
        causalConv (rhoTwo α β) (stableSubDensity (2 * α) 1) (u ^ (-1 / α)) *
          u ^ ((β - 1) / α - 1)
      else 0 := rfl

@[simp]
lemma pollardTwoDensity_of_pos (α β : ℝ) {u : ℝ} (hu : 0 < u) :
    pollardTwoDensity α β u =
      causalConv (rhoTwo α β) (stableSubDensity (2 * α) 1) (u ^ (-1 / α)) *
        u ^ ((β - 1) / α - 1) :=
  ite_eq_left hu

@[simp]
lemma pollardTwoDensity_of_nonpos (α β : ℝ) {u : ℝ} (hu : u ≤ 0) :
    pollardTwoDensity α β u = 0 :=
  ite_eq_right (not_lt.mpr hu)

lemma pollardTwoDensity_nonneg {α β : ℝ} (hβ : α < β) (u : ℝ) :
    0 ≤ pollardTwoDensity α β u := by
  rw [pollardTwoDensity_def]
  split_ifs with hu
  · exact mul_nonneg
      (causalConv_nonneg (fun _ _ ↦ riemannLiouvilleKernel_nonneg (by linarith) _)
        (fun _ _ ↦ stableSubDensity_nonneg _ _ _) _) (Real.rpow_nonneg hu.le _)
  · exact le_rfl

@[fun_prop]
theorem measurable_pollardTwoDensity (α β : ℝ) : Measurable (pollardTwoDensity α β) := by
  have hg : Measurable (causalConv (rhoTwo α β) (stableSubDensity (2 * α) 1)) :=
    measurable_causalConv (measurable_riemannLiouvilleKernel (β - α))
      (measurable_stableSubDensity (2 * α) 1)
  refine Measurable.ite measurableSet_Ioi ?_ measurable_const
  exact (hg.comp (measurable_id.pow_const (-1 / α))).mul
    (measurable_id.pow_const ((β - 1) / α - 1))

/-- Identification of `pollardTwoDensity α β` with the $\gamma = 1$ specialization
`pollardThreeDensity α β 1`. -/
theorem pollardTwoDensity_eq_pollardThreeDensity_one (α β u : ℝ) :
    pollardTwoDensity α β u = pollardThreeDensity α β 1 u := by
  rw [pollardTwoDensity_def, pollardThreeDensity_def]
  split_ifs with hu
  · simp only [Real.Gamma_one, inv_one, one_mul, causalConv_def, rhoThree_one]
  · rfl

/-- Two-parameter Pollard distribution function (`eq:PollardP2par`):
$P_{\alpha, \beta}(t) = \int_0^t p_{\alpha, \beta}(u)\,du$ for $t > 0$, extended by $0$ for
$t \le 0$. -/
noncomputable def pollardTwoCDF (α β t : ℝ) : ℝ :=
  if 0 < t then ∫ u in Ioc (0 : ℝ) t, pollardTwoDensity α β u else 0

lemma pollardTwoCDF_def (α β t : ℝ) :
    pollardTwoCDF α β t =
      if 0 < t then ∫ u in Ioc (0 : ℝ) t, pollardTwoDensity α β u else 0 := rfl

@[simp]
lemma pollardTwoCDF_of_pos (α β : ℝ) {t : ℝ} (ht : 0 < t) :
    pollardTwoCDF α β t = ∫ u in Ioc (0 : ℝ) t, pollardTwoDensity α β u :=
  ite_eq_left ht

@[simp]
lemma pollardTwoCDF_of_nonpos (α β : ℝ) {t : ℝ} (ht : t ≤ 0) :
    pollardTwoCDF α β t = 0 :=
  ite_eq_right (not_lt.mpr ht)

theorem pollardTwoCDF_eq_pollardThreeCDF_one (α β t : ℝ) :
    pollardTwoCDF α β t = pollardThreeCDF α β 1 t := by
  rw [pollardTwoCDF_def, pollardThreeCDF_def]
  split_ifs with ht
  · exact setIntegral_congr_fun measurableSet_Ioc fun u _ ↦
      pollardTwoDensity_eq_pollardThreeDensity_one α β u
  · rfl

/-- First integral formula in `eq:PollardP2par`:
$P_{\alpha, \beta}(t) = \int_0^t w_{\alpha, \beta}(1 \mid u)\,u^{-1}\,du$. -/
theorem pollardTwoCDF_eq_integral_wTwo {α β : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (t : ℝ) :
    pollardTwoCDF α β t = ∫ u in Ioc (0 : ℝ) t, wTwo α β u 1 * u⁻¹ := by
  rw [pollardTwoCDF_eq_pollardThreeCDF_one, pollardThreeCDF_eq_integral_wThree hα0 hα1 t]
  simp only [Real.Gamma_one, inv_one, one_mul, wTwo_def]

/-- Second integral formula in `eq:PollardP2par`:
$P_{\alpha, \beta}(t) = \int_0^t \{\rho_{\alpha, \beta} \star f_\alpha(\cdot \mid u)\}(1)\,du$. -/
theorem pollardTwoCDF_eq_integral_causalConv {α β : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (t : ℝ) :
    pollardTwoCDF α β t =
      ∫ u in Ioc (0 : ℝ) t, causalConv (rhoTwo α β) (stableSubDensity (2 * α) u) 1 := by
  rw [pollardTwoCDF_eq_integral_wTwo hα0 hα1 t]
  refine setIntegral_congr_fun measurableSet_Ioc fun u hu ↦ ?_
  rw [wTwo_eq_mul_causalConv, mul_comm u, mul_assoc, mul_inv_cancel₀ hu.1.ne', mul_one]

/-- Third integral formula in `eq:PollardP2par`:
$P_{\alpha, \beta}(t) = \int_0^t \{\rho_{\alpha, \beta} \star f_\alpha\}(u^{-1/\alpha})\,
u^{(\beta - 1)/\alpha - 1}\,du$. -/
theorem pollardTwoCDF_eq_integral_scale_causalConv (α β t : ℝ) :
    pollardTwoCDF α β t = ∫ u in Ioc (0 : ℝ) t,
      causalConv (rhoTwo α β) (stableSubDensity (2 * α) 1) (u ^ (-1 / α)) *
        u ^ ((β - 1) / α - 1) := by
  by_cases ht : 0 < t
  · rw [pollardTwoCDF_of_pos α β ht]
    exact setIntegral_congr_fun measurableSet_Ioc fun u hu ↦ pollardTwoDensity_of_pos α β hu.1
  · have hle : t ≤ 0 := not_lt.mp ht
    rw [pollardTwoCDF_of_nonpos α β hle, Ioc_eq_empty_of_le hle, setIntegral_empty]

/-- Finite Borel measure on $\mathbb{R}$ with two-parameter Pollard density $p_{\alpha, \beta}$. -/
noncomputable def pollardTwoMeasure (α β : ℝ) : Measure ℝ :=
  volume.withDensity fun u ↦ ENNReal.ofReal (pollardTwoDensity α β u)

lemma pollardTwoMeasure_def (α β : ℝ) :
    pollardTwoMeasure α β =
      volume.withDensity fun u ↦ ENNReal.ofReal (pollardTwoDensity α β u) := rfl

/-- Pushforward of `pollardTwoMeasure α β` to `ℝ≥0` via `Real.toNNReal`. -/
noncomputable def pollardTwoNNMeasure (α β : ℝ) : Measure ℝ≥0 :=
  (pollardTwoMeasure α β).map Real.toNNReal

lemma pollardTwoNNMeasure_def (α β : ℝ) :
    pollardTwoNNMeasure α β = (pollardTwoMeasure α β).map Real.toNNReal := rfl

theorem pollardTwoMeasure_eq_pollardThreeMeasure_one (α β : ℝ) :
    pollardTwoMeasure α β = pollardThreeMeasure α β 1 := by
  rw [pollardTwoMeasure_def, pollardThreeMeasure_def]
  congr 1; ext u
  rw [pollardTwoDensity_eq_pollardThreeDensity_one]

theorem pollardTwoNNMeasure_eq_pollardThreeNNMeasure_one (α β : ℝ) :
    pollardTwoNNMeasure α β = pollardThreeNNMeasure α β 1 := by
  rw [pollardTwoNNMeasure_def, pollardThreeNNMeasure_def,
    pollardTwoMeasure_eq_pollardThreeMeasure_one]

theorem integrableOn_pollardTwoDensity {α β : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (hβ : α < β) :
    IntegrableOn (pollardTwoDensity α β) (Ioi 0) volume := by
  have h := integrableOn_pollardThreeDensity hα0 hα1 one_pos (by linarith : α * 1 < β)
  exact h.congr_fun (fun u _ ↦ (pollardTwoDensity_eq_pollardThreeDensity_one α β u).symm)
    measurableSet_Ioi

theorem integral_pollardTwoDensity_Ioi {α β : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (hβ : α < β) :
    ∫ u in Ioi (0 : ℝ), pollardTwoDensity α β u = (Real.Gamma β)⁻¹ := by
  have h := integral_pollardThreeDensity_Ioi hα0 hα1 one_pos (by linarith : α * 1 < β)
  rw [← h]
  exact setIntegral_congr_fun measurableSet_Ioi fun u _ ↦
    pollardTwoDensity_eq_pollardThreeDensity_one α β u

theorem isFiniteMeasure_pollardTwoMeasure {α β : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (hβ : α < β) :
    IsFiniteMeasure (pollardTwoMeasure α β) := by
  rw [pollardTwoMeasure_eq_pollardThreeMeasure_one]
  exact isFiniteMeasure_pollardThreeMeasure hα0 hα1 one_pos (by linarith : α * 1 < β)

/-- Scaled two-parameter Pollard Laplace representation (`eq:ML2par`): for $0 < \alpha < 1$,
$\alpha < \beta$, $\lambda \ge 0$, and $x \ge 0$,
$$E_{\alpha, \beta}(-\lambda x^\alpha) =
  \int_0^\infty e^{-\lambda x^\alpha u} p_{\alpha, \beta}(u)\,du.$$ -/
theorem mittagLeffler_neg_mul_rpow_eq_laplace_pollardTwoDensity {α β lam x : ℝ}
    (hα0 : 0 < α) (hα1 : α < 1) (hβ : α < β) (hlam : 0 ≤ lam) (hx : 0 ≤ x) :
    Real.mittagLeffler α β (-lam * x ^ α) =
      ∫ u in Ioi (0 : ℝ), Real.exp (-(lam * x ^ α * u)) * pollardTwoDensity α β u := by
  rw [← Real.prabhakar_one_gamma,
    prabhakar_neg_mul_rpow_eq_laplace_pollardThreeDensity hα0 hα1 one_pos
      (by linarith : α * 1 < β) hlam hx]
  refine setIntegral_congr_fun measurableSet_Ioi fun u _ ↦ ?_
  rw [pollardTwoDensity_eq_pollardThreeDensity_one]

/-- Unscaled two-parameter Pollard Laplace representation: for $0 < \alpha < 1$, $\alpha < \beta$,
and $x \ge 0$,
$$E_{\alpha, \beta}(-x) = \int_0^\infty e^{-x u} p_{\alpha, \beta}(u)\,du.$$ -/
theorem mittagLeffler_neg_eq_laplace_pollardTwoDensity {α β x : ℝ}
    (hα0 : 0 < α) (hα1 : α < 1) (hβ : α < β) (hx : 0 ≤ x) :
    Real.mittagLeffler α β (-x) =
      ∫ u in Ioi (0 : ℝ), Real.exp (-(x * u)) * pollardTwoDensity α β u := by
  simpa only [Real.one_rpow, mul_one] using
    mittagLeffler_neg_mul_rpow_eq_laplace_pollardTwoDensity hα0 hα1 hβ hx zero_le_one

/-- The finite measure `pollardTwoNNMeasure α β` on $\mathbb{R}_{\ge 0}$ represents
$x \mapsto E_{\alpha, \beta}(-x)$ as a Laplace transform on $[0, \infty)$. -/
theorem representsLaplace_pollardTwoNNMeasure {α β : ℝ}
    (hα0 : 0 < α) (hα1 : α < 1) (hβ : α < β) :
    TauCeti.RepresentsLaplace (pollardTwoNNMeasure α β)
      (fun x : ℝ ↦ Real.mittagLeffler α β (-x)) := by
  have h := representsLaplace_pollardThreeNNMeasure hα0 hα1 one_pos (by linarith : α * 1 < β)
  rw [← pollardTwoNNMeasure_eq_pollardThreeNNMeasure_one] at h
  simpa only [Real.prabhakar_one_gamma] using h

/-- Complete monotonicity of $x \mapsto E_{\alpha, \beta}(-x)$ on $(0, \infty)$ (with continuity
on $[0, \infty)$) for $0 < \alpha < 1$ and $\alpha < \beta$ (`thm:ML2par`). -/
theorem isContinuousCompletelyMonotoneOnIoi_mittagLeffler_neg {α β : ℝ}
    (hα0 : 0 < α) (hα1 : α < 1) (hβ : α < β) :
    TauCeti.IsContinuousCompletelyMonotoneOnIoi (fun x : ℝ ↦ Real.mittagLeffler α β (-x)) :=
  (representsLaplace_pollardTwoNNMeasure hα0 hα1 hβ).isContinuousCompletelyMonotoneOnIoi

/-! ### $\beta = 1$ and $\gamma = \beta = 1$ Specializations -/

/-- At $\beta = 1$, the two-parameter Pollard density $p_{\alpha, 1}(u)$ coincides with the
one-parameter Pollard density $p_\alpha(u)$ for $0 < \alpha < 1$. -/
theorem pollardTwoDensity_one_eq_pollardDensity {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (u : ℝ) :
    pollardTwoDensity α 1 u = pollardDensity α u := by
  by_cases hu : 0 < u
  · rw [pollardTwoDensity_of_pos α 1 hu, pollardDensity_eq_stableDensity_one hα0 hα1 hu,
      stableDensity_def, show ((1 : ℝ) - 1) / α - 1 = -1 by ring, Real.rpow_neg_one]
    exact (pollardOne_density_eq_scale_causalConv hα0 hα1 hu).symm
  · have hle : u ≤ 0 := not_lt.mp hu
    rw [pollardTwoDensity_of_nonpos α 1 hle, pollardDensity_of_nonpos α hle]

/-- At $\beta = 1$, the two-parameter Pollard distribution function $P_{\alpha, 1}(t)$ coincides
with the one-parameter Pollard distribution function $P_\alpha(t)$ for $0 < \alpha < 1$. -/
theorem pollardTwoCDF_one_eq_pollardCDF {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (t : ℝ) :
    pollardTwoCDF α 1 t = pollardCDF α t := by
  by_cases ht : 0 < t
  · rw [pollardTwoCDF_of_pos α 1 ht, pollardCDF_of_pos α ht]
    exact setIntegral_congr_fun measurableSet_Ioc fun u _ ↦
      pollardTwoDensity_one_eq_pollardDensity hα0 hα1 u
  · have hle : t ≤ 0 := not_lt.mp ht
    rw [pollardTwoCDF_of_nonpos α 1 hle, pollardCDF_of_nonpos α hle]

/-- At $\beta = 1$, `pollardTwoMeasure α 1` coincides with `pollardMeasure α` for $0 < \alpha < 1$.
-/
theorem pollardTwoMeasure_one_eq_pollardMeasure {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) :
    pollardTwoMeasure α 1 = pollardMeasure α := by
  rw [pollardTwoMeasure_def, pollardMeasure_def]
  congr 1; ext u
  rw [pollardTwoDensity_one_eq_pollardDensity hα0 hα1 u]

/-- At $\beta = \gamma = 1$, the three-parameter Pollard density $p_{\alpha, 1}^1(u)$ coincides
with the one-parameter Pollard density $p_\alpha(u)$ for $0 < \alpha < 1$. -/
theorem pollardThreeDensity_one_one_eq_pollardDensity {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    (u : ℝ) :
    pollardThreeDensity α 1 1 u = pollardDensity α u := by
  rw [← pollardTwoDensity_eq_pollardThreeDensity_one,
    pollardTwoDensity_one_eq_pollardDensity hα0 hα1 u]

/-- At $\beta = \gamma = 1$, the three-parameter Pollard distribution function $P_{\alpha, 1}^1(t)$
coincides with the one-parameter Pollard distribution function $P_\alpha(t)$ for $0 < \alpha < 1$.
-/
theorem pollardThreeCDF_one_one_eq_pollardCDF {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (t : ℝ) :
    pollardThreeCDF α 1 1 t = pollardCDF α t := by
  rw [← pollardTwoCDF_eq_pollardThreeCDF_one, pollardTwoCDF_one_eq_pollardCDF hα0 hα1 t]

/-- At $\beta = \gamma = 1$, `pollardThreeMeasure α 1 1` coincides with `pollardMeasure α` for
$0 < \alpha < 1$. -/
theorem pollardThreeMeasure_one_one_eq_pollardMeasure {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) :
    pollardThreeMeasure α 1 1 = pollardMeasure α := by
  rw [← pollardTwoMeasure_eq_pollardThreeMeasure_one,
    pollardTwoMeasure_one_eq_pollardMeasure hα0 hα1]

/-- Reduction of the three-parameter Gamma-mixture density $m_{\alpha, 1}^1(x \mid \mu, \lambda)$
to the one-parameter Gamma-mixture density $m_\alpha(x \mid \mu, \lambda)$ (Section 5,
$\beta = \gamma = 1$): for $0 < \alpha < 1$, $\mu > 0$, $\lambda > 0$, and $x \in \mathbb{R}$,
$$\alpha\,m_{\alpha, 1}^1(x \mid \mu, \lambda) = x\,m_\alpha(x \mid \mu, \lambda).$$ -/
theorem mul_genGammaMixtureDensity_one_one_eq {α μ lam : ℝ}
    (hα0 : 0 < α) (hα1 : α < 1) (hμ : 0 < μ) (hlam : 0 < lam) (x : ℝ) :
    α * genGammaMixtureDensity α 1 1 μ lam x = x * stableGammaMixtureDensity α μ lam x := by
  by_cases hx : 0 < x
  · rw [genGammaMixtureDensity_eq_integral hμ hlam, stableGammaMixtureDensity_eq_integral hμ hlam,
      mul_left_comm α, mul_left_comm x]
    congr 1
    rw [← integral_const_mul, ← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioi fun t ht ↦ ?_
    have ht0 : 0 < t := mem_Ioi.mp ht
    have hw : α * wThree α 1 1 t x = x * stableDensity α t x := by
      rw [stableDensity_def, ← mul_wOne_eq_mul_stableSubDensity hα0 hα1 ht0 hx, wOne_def,
        wThree_def, Real.rpow_one]
    calc α * (wThree α 1 1 t x * t ^ (μ - 1) * Real.exp (-(lam * t)))
        = (α * wThree α 1 1 t x) * t ^ (μ - 1) * Real.exp (-(lam * t)) := by ring
      _ = (x * stableDensity α t x) * t ^ (μ - 1) * Real.exp (-(lam * t)) := by rw [hw]
      _ = x * (stableDensity α t x * t ^ (μ - 1) * Real.exp (-(lam * t))) := by ring
  · have hle : x ≤ 0 := not_lt.mp hx
    rw [genGammaMixtureDensity_of_nonpos μ lam hle,
      stableGammaMixtureDensity_of_nonpos hα0 hα1 μ lam hle, mul_zero, mul_zero]

/-! ### Section 7: Bernstein Composition and $Q_{\alpha, \beta}^\gamma$ (`thm:composition`) -/

/-- Example in `def:Bernstein`: $x \mapsto \lambda x^\alpha$ is a Bernstein function on
$(0, \infty)$ (continuous on $[0, \infty)$) for $0 \le \alpha \le 1$ and $\lambda \ge 0$. -/
theorem isBernsteinFunction_mul_rpow {α lam : ℝ}
    (hα0 : 0 ≤ α) (hα1 : α ≤ 1) (hlam : 0 ≤ lam) :
    TauCeti.IsBernsteinFunction (fun x : ℝ ↦ lam * x ^ α) :=
  (TauCeti.isBernsteinFunction_rpow hα0 hα1).smul hlam

/-- Composition of $E_{\alpha, \beta}^\gamma(-x)$ with a Bernstein function (`thm:composition`,
part 1): if $0 < \alpha < 1$, $\gamma > 0$, $\alpha \gamma < \beta$, and $\eta$ is a Bernstein
function (`TauCeti.IsBernsteinFunction η`), then $x \mapsto E_{\alpha, \beta}^\gamma(-\eta(x))$ is
completely monotone on $(0, \infty)$ and continuous on $[0, \infty)$. -/
theorem isContinuousCompletelyMonotoneOnIoi_prabhakar_neg_comp {α β γ : ℝ} {η : ℝ → ℝ}
    (hα0 : 0 < α) (hα1 : α < 1) (hγ : 0 < γ) (hβ : α * γ < β)
    (hη : TauCeti.IsBernsteinFunction η) :
    TauCeti.IsContinuousCompletelyMonotoneOnIoi
      (fun x : ℝ ↦ Real.prabhakar α β γ (-η x)) :=
  (isContinuousCompletelyMonotoneOnIoi_prabhakar_neg hα0 hα1 hγ hβ).comp_isBernsteinFunction hη

/-- Complete monotonicity of stretched Prabhakar functions (`thm:composition`, part 2): for
$0 < \alpha < 1$, $\gamma > 0$, $\alpha \gamma < \beta$, $0 \le \alpha' \le 1$, and
$\lambda \ge 0$, the function $x \mapsto E_{\alpha, \beta}^\gamma(-\lambda x^{\alpha'})$ is
completely monotone on $(0, \infty)$ and continuous on $[0, \infty)$ (specializing at
$\alpha' = \alpha$ to $E_{\alpha, \beta}^\gamma(-\lambda x^\alpha)$). -/
theorem isContinuousCompletelyMonotoneOnIoi_prabhakar_neg_mul_rpow {α β γ α' lam : ℝ}
    (hα0 : 0 < α) (hα1 : α < 1) (hγ : 0 < γ) (hβ : α * γ < β)
    (hα'0 : 0 ≤ α') (hα'1 : α' ≤ 1) (hlam : 0 ≤ lam) :
    TauCeti.IsContinuousCompletelyMonotoneOnIoi
      (fun x : ℝ ↦ Real.prabhakar α β γ (-lam * x ^ α')) := by
  have h := isContinuousCompletelyMonotoneOnIoi_prabhakar_neg_comp hα0 hα1 hγ hβ
    (isBernsteinFunction_mul_rpow hα'0 hα'1 hlam)
  simpa only [Function.comp_apply, neg_mul] using h

/-- Existence and uniqueness of the representing finite Borel measure
$Q_{\alpha, \beta}^\gamma(\cdot \mid \lambda)$ on $\mathbb{R}_{\ge 0}$ (`eq:Qabg`): for
$0 < \alpha < 1$, $\gamma > 0$, $\alpha \gamma < \beta$, and $\lambda \ge 0$, there exists a
unique measure $Q$ on $\mathbb{R}_{\ge 0}$ satisfying
$$E_{\alpha, \beta}^\gamma(-\lambda x^\alpha) = \int_0^\infty e^{-x t}\,dQ(t)
  \qquad (x \ge 0).$$ -/
theorem existsUnique_representsLaplace_prabhakar_neg_mul_rpow {α β γ lam : ℝ}
    (hα0 : 0 < α) (hα1 : α < 1) (hγ : 0 < γ) (hβ : α * γ < β) (hlam : 0 ≤ lam) :
    ∃! Q : Measure ℝ≥0,
      TauCeti.RepresentsLaplace Q (fun x : ℝ ↦ Real.prabhakar α β γ (-lam * x ^ α)) :=
  (TauCeti.hausdorff_bernstein_widder_existsUnique _).mp
    (isContinuousCompletelyMonotoneOnIoi_prabhakar_neg_mul_rpow
      hα0 hα1 hγ hβ hα0.le hα1.le hlam)

/-- Total mass of any representing measure $Q$ for $x \mapsto E_{\alpha, \beta}^\gamma
(-\lambda x^\alpha)$ (`eq:Qabg`) equals $\Gamma(\beta)^{-1}$ (hence $Q$ is a probability
measure when $\beta = 1$). -/
theorem measure_univ_of_representsLaplace_prabhakar {α β γ lam : ℝ}
    (hα0 : 0 < α) {Q : Measure ℝ≥0}
    (hQ : TauCeti.RepresentsLaplace Q (fun x : ℝ ↦ Real.prabhakar α β γ (-lam * x ^ α))) :
    Q.real univ = (Real.Gamma β)⁻¹ := by
  have h0 := hQ.eq_laplaceTransform le_rfl
  rw [TauCeti.laplaceTransform_zero, Real.zero_rpow hα0.ne', mul_zero,
    Real.prabhakar_zero] at h0
  exact h0.symm

/-- Equality $Q_{\alpha, 1}^\gamma(\cdot \mid \lambda) = R_{\alpha, 1}^\gamma(\cdot \mid \lambda)$
at $\beta = 1$ (Section 7, lines 1393–1394): for $0 < \alpha < 1$, $\gamma > 0$,
$\alpha \gamma < 1$, and $\lambda > 0$, any measure $Q$ representing
$x \mapsto E_{\alpha, 1}^\gamma(-\lambda x^\alpha)$ coincides with `spectralMeasureR α 1 γ lam`. -/
theorem eq_spectralMeasureR_beta_one_of_representsLaplace {α γ lam : ℝ}
    (hα0 : 0 < α) (hα1 : α < 1) (hγ : 0 < γ) (hαγ : α * γ < 1) (hlam : 0 < lam)
    {Q : Measure ℝ≥0}
    (hQ : TauCeti.RepresentsLaplace Q (fun x : ℝ ↦ Real.prabhakar α 1 γ (-lam * x ^ α))) :
    Q = spectralMeasureR α 1 γ lam :=
  hQ.unique (representsLaplace_spectralMeasureR_beta_one hα0 hα1 hγ hαγ.le hlam)

/-! ### Compiling Counterexamples for Source Discrepancies -/

private lemma integral_wThree_inv_mul_exp_pos {α β γ lam x : ℝ}
    (hα0 : 0 < α) (hα1 : α < 1) (hγ : 0 < γ) (hβ : α * γ < β)
    (hlam : 0 < lam) (hx : 0 < x) :
    0 < ∫ t in Ioi (0 : ℝ), wThree α β γ t x * t⁻¹ * Real.exp (-(lam * t)) := by
  have hnn : 0 ≤ᶠ[ae (volume.restrict (Ioi (0 : ℝ)))]
      fun t : ℝ ↦ wThree α β γ t x * t⁻¹ * Real.exp (-(lam * t)) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    rw [wThree_def]
    exact mul_nonneg (mul_nonneg (mul_nonneg (Real.rpow_nonneg (mem_Ioi.mp ht).le _)
      (causalConv_nonneg (fun _ _ ↦ riemannLiouvilleKernel_nonneg (by linarith) _)
        (fun _ _ ↦ stableSubDensity_nonneg _ _ _) x)) (inv_nonneg.mpr (mem_Ioi.mp ht).le))
      (Real.exp_pos _).le
  have hint := integrableOn_wThree_mul_rpow_exp hα0 hα1 hγ hβ hx le_rfl hlam.le
  have hint' : IntegrableOn (fun t : ℝ ↦ wThree α β γ t x * t⁻¹ * Real.exp (-(lam * t)))
      (Ioi 0) volume :=
    hint.congr_fun (fun _ _ ↦ by dsimp only; rw [zero_sub, Real.rpow_neg_one]) measurableSet_Ioi
  rw [setIntegral_pos_iff_support_of_nonneg_ae hnn hint']
  have hsub : Ioi (0 : ℝ) ⊆
      Function.support (fun t : ℝ ↦ wThree α β γ t x * t⁻¹ * Real.exp (-(lam * t))) ∩ Ioi 0 := by
    intro t ht
    have ht0 : 0 < t := mem_Ioi.mp ht
    refine ⟨?_, ht⟩
    rw [Function.mem_support, wThree_def]
    have hc : 0 < causalConv (rhoThree α β γ) (stableSubDensity (2 * α) t) x := by
      rw [rhoThree_eq]
      exact causalConv_riemannLiouvilleKernel_stableSubDensity_pos hα0 hα1 (by linarith) ht0 hx
    exact (mul_pos (mul_pos (mul_pos (Real.rpow_pos_of_pos ht0 _) hc) (inv_pos.mpr ht0))
      (Real.exp_pos _)).ne'
  exact lt_of_lt_of_le (by simp) (measure_mono hsub)

/-- **Erratum 1 counterexample (spatial scaling)**: `(eq:ML3par)` in Section 5 omits the factor
$\Gamma(\gamma) x^{\beta - 1}$ on the left-hand side. At $\alpha = 1/2$, $\beta = 2$,
$\gamma = 1$, $\lambda = 1$, $x = 2$, the right-hand side equals
$2 \cdot E_{1/2, 2}^1(-\sqrt{2}) \ne E_{1/2, 2}^1(-\sqrt{2})$. -/
theorem erratum_eq_ML3par_counterexample_scale :
    ¬ (Real.prabhakar (1 / 2) 2 1 (-1 * (2 : ℝ) ^ ((1 : ℝ) / 2)) =
      ∫ t in Ioi (0 : ℝ), wThree (1 / 2) 2 1 t 2 * t⁻¹ * Real.exp (-(1 * t))) := by
  have hα0 : (0 : ℝ) < 1 / 2 := by norm_num
  have hα1 : (1 : ℝ) / 2 < 1 := by norm_num
  have hβ : (1 : ℝ) / 2 * 1 < 2 := by norm_num
  have hrep := gamma_mul_rpow_mul_prabhakar_eq_integral_wThree
    hα0 hα1 one_pos hβ one_pos (by norm_num : (0 : ℝ) < 2)
  have hpos := integral_wThree_inv_mul_exp_pos
    hα0 hα1 one_pos hβ one_pos (by norm_num : (0 : ℝ) < 2)
  rw [Real.Gamma_one, one_mul, show (2 : ℝ) - 1 = 1 by norm_num, Real.rpow_one] at hrep
  linarith

/-- **Erratum 1 counterexample ($\Gamma(\gamma)$ factor)**: even at $x = 1$, `(eq:ML3par)` omits
the factor $\Gamma(\gamma)$ on the left-hand side. At $\alpha = 1/2$, $\beta = 2$, $\gamma = 3$,
$\lambda = 1$, $x = 1$, the right-hand side equals $\Gamma(3)\,E_{1/2, 2}^3(-1) =
2\,E_{1/2, 2}^3(-1) \ne E_{1/2, 2}^3(-1)$. -/
theorem erratum_eq_ML3par_counterexample_gamma :
    ¬ (Real.prabhakar (1 / 2) 2 3 (-1 * (1 : ℝ) ^ ((1 : ℝ) / 2)) =
      ∫ t in Ioi (0 : ℝ), wThree (1 / 2) 2 3 t 1 * t⁻¹ * Real.exp (-(1 * t))) := by
  have hα0 : (0 : ℝ) < 1 / 2 := by norm_num
  have hα1 : (1 : ℝ) / 2 < 1 := by norm_num
  have hγ : (0 : ℝ) < 3 := by norm_num
  have hβ : (1 : ℝ) / 2 * 3 < 2 := by norm_num
  have hrep := gamma_mul_rpow_mul_prabhakar_eq_integral_wThree hα0 hα1 hγ hβ one_pos one_pos
  have hpos := integral_wThree_inv_mul_exp_pos hα0 hα1 hγ hβ one_pos one_pos
  have hΓ3 : Real.Gamma 3 = 2 := by
    rw [show (3 : ℝ) = ((2 : ℕ) : ℝ) + 1 by norm_num, Real.Gamma_nat_eq_factorial]
    norm_num
  rw [hΓ3, Real.one_rpow, one_mul] at hrep
  linarith

/-- **Erratum 2 counterexample**: the first line of `(eq:PollardP3par)` in Section 5 omits the
factor $1 / \Gamma(\gamma)$ present in the remaining lines. At $\alpha = 1/2$, $\beta = 2$,
$\gamma = 3$, $t = 1$, the first expression equals
$\Gamma(3)\,P_{1/2, 2}^3(1) = 2\,P_{1/2, 2}^3(1) > P_{1/2, 2}^3(1)$. -/
theorem erratum_eq_PollardP3par_counterexample :
    ¬ (∫ u in Ioc (0 : ℝ) 1, wThree (1 / 2) 2 3 u 1 * u⁻¹ =
      (Real.Gamma 3)⁻¹ * ∫ u in Ioc (0 : ℝ) 1,
        causalConv (rhoThree (1 / 2) 2 3) (stableSubDensity (2 * (1 / 2)) u) 1 *
          u ^ ((3 : ℝ) - 1)) := by
  have hα0 : (0 : ℝ) < 1 / 2 := by norm_num
  have hα1 : (1 : ℝ) / 2 < 1 := by norm_num
  have hγ : (0 : ℝ) < 3 := by norm_num
  have hβ : (1 : ℝ) / 2 * 3 < 2 := by norm_num
  have h1 := pollardThreeCDF_eq_integral_wThree (β := 2) (γ := 3) hα0 hα1 1
  have h2 := pollardThreeCDF_eq_integral_causalConv (β := 2) (γ := 3) hα0 hα1 1
  have hΓ3 : Real.Gamma 3 = 2 := by
    rw [show (3 : ℝ) = ((2 : ℕ) : ℝ) + 1 by norm_num, Real.Gamma_nat_eq_factorial]
    norm_num
  have hpos : 0 < ∫ u in Ioc (0 : ℝ) 1, pollardThreeDensity (1 / 2) 2 3 u := by
    have hnn : 0 ≤ᶠ[ae (volume.restrict (Ioc (0 : ℝ) 1))]
        fun u : ℝ ↦ pollardThreeDensity (1 / 2) 2 3 u :=
      ae_of_all _ fun u ↦ pollardThreeDensity_nonneg hγ hβ u
    have hint := (integrableOn_pollardThreeDensity hα0 hα1 hγ hβ).mono_set
      (@Ioc_subset_Ioi_self ℝ _ 1 0)
    rw [setIntegral_pos_iff_support_of_nonneg_ae hnn hint]
    have hsub : Ioo (0 : ℝ) 1 ⊆
        Function.support (pollardThreeDensity (1 / 2) 2 3) ∩ Ioc 0 1 := by
      intro u hu
      refine ⟨?_, Ioo_subset_Ioc_self hu⟩
      rw [Function.mem_support, pollardThreeDensity_of_pos _ _ _ hu.1]
      have hc : 0 < causalConv (rhoThree (1 / 2) 2 3)
          (stableSubDensity (2 * (1 / 2)) 1) (u ^ (-1 / ((1 : ℝ) / 2))) := by
        rw [rhoThree_eq]
        exact causalConv_riemannLiouvilleKernel_stableSubDensity_pos hα0 hα1 (by linarith) one_pos
          (Real.rpow_pos_of_pos hu.1 _)
      exact (mul_pos (mul_pos (inv_pos.mpr (Real.Gamma_pos_of_pos hγ)) hc)
        (Real.rpow_pos_of_pos hu.1 _)).ne'
    exact lt_of_lt_of_le (by simp) (measure_mono hsub)
  rw [pollardThreeCDF_of_pos _ _ _ one_pos, hΓ3] at h1 h2
  intro hfalse
  rw [hΓ3] at hfalse
  linarith

/-- **Erratum 4 counterexample (`eq:LaplaceML` at $s = 0$, Section 1.1)**: the Laplace integral
$\int_0^\infty e^{-s x} E_\alpha(-\lambda x^\alpha)\,dx = s^{\alpha - 1} / (\lambda + s^\alpha)$
diverges at $s = 0$ (where the paper states $\mathrm{Re}(s) \ge 0$). At $\alpha = 1/2$,
$\lambda = 1$, $s = 0$, the nonnegative integrand $x \mapsto E_{1/2}(-x^{1/2})$ is not Lebesgue
integrable on $(0, \infty)$. -/
theorem erratum_eq_LaplaceML_zero_not_integrableOn :
    ¬ IntegrableOn
      (fun x : ℝ ↦ Real.exp (-(0 * x)) * Real.mittagLefflerOne (1 / 2) (-1 * x ^ ((1 : ℝ) / 2)))
      (Ioi 0) volume := by
  intro hint
  have hα0 : (0 : ℝ) < 1 / 2 := by norm_num
  have hα1 : (1 : ℝ) / 2 < 1 := by norm_num
  set C : ℝ := ∫ x in Ioi (0 : ℝ),
    Real.exp (-(0 * x)) * Real.mittagLefflerOne (1 / 2) (-1 * x ^ ((1 : ℝ) / 2))
  have hE_nn : ∀ x ∈ Ioi (0 : ℝ), 0 ≤ Real.mittagLefflerOne (1 / 2) (-1 * x ^ ((1 : ℝ) / 2)) := by
    intro x hx
    rw [mittagLefflerOne_neg_mul_rpow_eq_laplace_pollardDensity hα0 hα1 one_pos (mem_Ioi.mp hx).le]
    exact setIntegral_nonneg measurableSet_Ioi fun u _ ↦
      mul_nonneg (Real.exp_pos _).le (pollardDensity_nonneg hα0 u)
  have hC_nn : 0 ≤ C := setIntegral_nonneg measurableSet_Ioi fun x hx ↦
    mul_nonneg (Real.exp_pos _).le (hE_nn x hx)
  set r : ℝ := (2 * (C + 1))⁻¹
  have hr_pos : 0 < r := inv_pos.mpr (by linarith)
  have hr_le : r ≤ 1 := inv_le_one_of_one_le₀ (by linarith)
  set s : ℝ := r ^ 2
  have hs_pos : 0 < s := sq_pos_of_pos hr_pos
  have hs_rpow : s ^ ((1 : ℝ) / 2) = r := by
    dsimp [s]
    rw [← Real.rpow_natCast r 2, ← Real.rpow_mul hr_pos.le]
    norm_num
  have hs_neg_rpow : s ^ (((1 : ℝ) / 2) - 1) = r⁻¹ := by
    rw [show ((1 : ℝ) / 2) - 1 = -((1 : ℝ) / 2) by norm_num, Real.rpow_neg hs_pos.le, hs_rpow]
  have hlap := integral_exp_neg_mul_mittagLefflerOne_of_pos hα0 hα1 one_pos hs_pos
  have hle : ∫ x in Ioi (0 : ℝ),
        Real.exp (-(s * x)) * Real.mittagLefflerOne (1 / 2) (-1 * x ^ ((1 : ℝ) / 2)) ≤ C := by
    refine setIntegral_mono_on (integrableOn_exp_neg_mul_mittagLefflerOne_of_pos hα0 hα1 one_pos
      hs_pos) hint measurableSet_Ioi fun x hx ↦ ?_
    have hexp : Real.exp (-(s * x)) ≤ Real.exp (-(0 * x)) :=
      Real.exp_le_exp.mpr (by nlinarith [mem_Ioi.mp hx])
    exact mul_le_mul_of_nonneg_right hexp (hE_nn x hx)
  rw [hlap, hs_neg_rpow, hs_rpow] at hle
  have hlow : C + 1 ≤ r⁻¹ / (1 + r) := by
    rw [le_div_iff₀ (by linarith : 0 < 1 + r)]
    have hinv : r⁻¹ = 2 * (C + 1) := inv_inv (2 * (C + 1))
    rw [hinv]
    nlinarith
  linarith

/-- **Erratum 5 counterexample ($\beta > 1$ in Section 6)**: $x \mapsto x^{\beta - 1}
E_{\alpha, \beta}^\gamma(-\lambda x^\alpha)$ is not completely monotone on $(0, \infty)$ when
$\beta > 1$ (since its first derivative at $x > 0$ equals
$x^{\beta - 2} E_{\alpha, \beta - 1}^\gamma(-\lambda x^\alpha)$, which is positive near $0$).
At $\alpha = 1/2$, $\beta = 2$, $\gamma = 1$, $\lambda = 1$, the function fails
`TauCeti.IsCompletelyMonotoneOnIoi`. -/
theorem erratum_rpow_mul_prabhakar_not_completelyMonotone_of_gt_one :
    ¬ TauCeti.IsCompletelyMonotoneOnIoi
      (fun x : ℝ ↦ x ^ ((2 : ℝ) - 1) * Real.prabhakar (1 / 2) 2 1 (-1 * x ^ ((1 : ℝ) / 2))) := by
  intro hcm
  have hα0 : (0 : ℝ) < 1 / 2 := by norm_num
  have hle_zero : ∀ t : ℝ, 0 < t → Real.prabhakar (1 / 2) 1 1 (-1 * t ^ ((1 : ℝ) / 2)) ≤ 0 := by
    intro t ht
    have hderiv : HasDerivAt
        (fun x : ℝ ↦ x ^ ((2 : ℝ) - 1) * Real.prabhakar (1 / 2) 2 1 (-1 * x ^ ((1 : ℝ) / 2)))
        (t ^ ((2 : ℝ) - 2) * Real.prabhakar (1 / 2) ((2 : ℝ) - 1) 1 (-1 * t ^ ((1 : ℝ) / 2))) t :=
      Real.hasDerivAt_rpow_mul_prabhakar hα0 2 1 (-1) ht
    have hle := hcm.deriv_nonpos ht
    rw [hderiv.deriv] at hle
    simpa [sub_self, Real.rpow_zero, show (2 : ℝ) - 1 = 1 by norm_num] using hle
  have hcont : Continuous fun t : ℝ ↦ Real.prabhakar (1 / 2) 1 1 (-1 * t ^ ((1 : ℝ) / 2)) :=
    (Real.contDiff_prabhakar hα0 1 1).continuous.comp
      (continuous_const.mul (continuous_id.rpow_const fun _ ↦ Or.inr (by norm_num)))
  have hlim : Tendsto (fun n : ℕ ↦
      Real.prabhakar (1 / 2) 1 1 (-1 * (((n : ℝ) + 1)⁻¹) ^ ((1 : ℝ) / 2)))
      atTop (𝓝 (Real.prabhakar (1 / 2) 1 1 0)) := by
    have h0 : Tendsto (fun n : ℕ ↦ ((n : ℝ) + 1)⁻¹) atTop (𝓝 (0 : ℝ)) :=
      tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
    have hcomp := (hcont.tendsto 0).comp h0
    simpa [Function.comp_def, Real.zero_rpow hα0.ne'] using hcomp
  have hle0 : Real.prabhakar (1 / 2) 1 1 0 ≤ 0 :=
    le_of_tendsto hlim (Eventually.of_forall fun n ↦ hle_zero _ (by positivity))
  rw [Real.prabhakar_zero, Real.Gamma_one, inv_one] at hle0
  linarith

/-- **Erratum 5 counterexample ($\beta \ge \alpha \gamma + 1$ in Section 6)**: at
$\alpha = 1/2$, $\beta = 2$, $\gamma = 1$, $\lambda = 1$ (where $\beta = 2 > \alpha\gamma + 1 =
3/2$), the spectral density $r_{1/2, 2}^1(u \mid 1) = -\pi^{-1} u^{-3/2} / (1 + u)$ is strictly
negative on $(0, \infty)$ and $u \mapsto e^{-u} r_{1/2, 2}^1(u \mid 1)$ fails to be Lebesgue
integrable on $(0, \infty)$. -/
theorem erratum_spectralDensityR_neg_and_not_integrableOn_of_ge_add_one :
    (∀ u > 0, spectralDensityR (1 / 2) 2 1 1 u < 0) ∧
      ¬ IntegrableOn (fun u : ℝ ↦ Real.exp (-u) * spectralDensityR (1 / 2) 2 1 1 u)
        (Ioi 0) volume := by
  have hformula : ∀ u > 0,
      spectralDensityR (1 / 2) 2 1 1 u = -(Real.pi⁻¹ * (u ^ (-(3 / 2 : ℝ)) / (1 + u))) := by
    intro u hu
    rw [spectralDensityR_of_pos (1 / 2) 2 1 1 hu]
    have h1 : (1 / 2 : ℝ) * 1 - 2 = -(3 / 2 : ℝ) := by norm_num
    have hpi_half : Real.pi * ((1 : ℝ) / 2) = Real.pi / 2 := by ring
    have he1 : Complex.exp (-((Real.pi * ((1 : ℝ) / 2) : ℝ) : ℂ) * Complex.I) = -Complex.I := by
      rw [hpi_half, show -((Real.pi / 2 : ℝ) : ℂ) * Complex.I =
        ((-(Real.pi / 2) : ℝ) : ℂ) * Complex.I by push_cast; ring, Complex.exp_mul_I]
      simp
    have he3 : Complex.exp (-((Real.pi * (-(3 / 2 : ℝ)) : ℝ) : ℂ) * Complex.I) = -Complex.I := by
      rw [show -((Real.pi * (-(3 / 2 : ℝ)) : ℝ) : ℂ) * Complex.I =
        (Real.pi : ℂ) * Complex.I + ((Real.pi / 2 : ℝ) : ℂ) * Complex.I by push_cast; ring,
        Complex.exp_add, Complex.exp_pi_mul_I, Complex.exp_ofReal_mul_I]
      simp
    have hu_sq : (u ^ ((1 : ℝ) / 2)) ^ 2 = u := by
      rw [← Real.rpow_natCast (u ^ ((1 : ℝ) / 2)) 2, ← Real.rpow_mul hu.le]
      norm_num
    have him : (((u ^ (-(3 / 2 : ℝ)) : ℝ) : ℂ) * (-Complex.I) /
        ((1 : ℂ) + ((u ^ ((1 : ℝ) / 2) : ℝ) : ℂ) * (-Complex.I)) ^ (1 : ℂ)).im =
        -(u ^ (-(3 / 2 : ℝ)) / (1 + u)) := by
      rw [Complex.cpow_one, Complex.div_im]
      have hnorm : Complex.normSq ((1 : ℂ) + ((u ^ ((1 : ℝ) / 2) : ℝ) : ℂ) * (-Complex.I)) =
          1 + u := by
        rw [Complex.normSq_apply]
        simp only [Complex.add_re, Complex.one_re, Complex.mul_re, Complex.ofReal_re,
          Complex.neg_re, Complex.I_re, mul_zero, Complex.ofReal_im, Complex.neg_im,
          Complex.I_im, sub_self, add_zero, Complex.add_im, Complex.one_im,
          Complex.mul_im, mul_neg, mul_one, zero_add]
        nlinarith [hu_sq]
      rw [hnorm]
      simp only [Complex.mul_im, Complex.ofReal_re, Complex.neg_im, Complex.I_im, mul_neg,
        mul_one, Complex.ofReal_im, Complex.neg_re, Complex.I_re, add_zero,
        Complex.add_re, Complex.one_re, mul_zero, sub_self, Complex.mul_re, Complex.add_im,
        Complex.one_im, zero_add]
      ring
    rw [h1, he1, he3]
    simp only [Complex.ofReal_one]
    rw [him]
    ring
  refine ⟨fun u hu ↦ ?_, fun hint ↦ ?_⟩
  · rw [hformula u hu]
    have hpos : 0 < Real.pi⁻¹ * (u ^ (-(3 / 2 : ℝ)) / (1 + u)) := by
      have hp : 0 < u ^ (-(3 / 2 : ℝ)) := Real.rpow_pos_of_pos hu _
      have hd : 0 < 1 + u := by linarith
      exact mul_pos (inv_pos.mpr Real.pi_pos) (div_pos hp hd)
    linarith
  · have hIoo : IntegrableOn (fun u : ℝ ↦ Real.exp (-u) * spectralDensityR (1 / 2) 2 1 1 u)
        (Ioo 0 1) volume :=
      hint.mono_set (fun u hu ↦ hu.1)
    have hpow : IntegrableOn (fun u : ℝ ↦ u ^ (-(3 / 2 : ℝ))) (Ioo 0 1) volume := by
      refine (hIoo.norm.const_mul (2 * Real.pi * Real.exp 1)).mono'
        (measurable_id.pow_const _).aestronglyMeasurable ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with u hu
      have hu0 : 0 < u := hu.1
      have hu1 : u < 1 := hu.2
      rw [Real.norm_of_nonneg (Real.rpow_nonneg hu0.le _), hformula u hu0, Real.norm_eq_abs,
        abs_mul, abs_neg, abs_of_pos (Real.exp_pos _), abs_of_pos (by
          have hp : 0 < u ^ (-(3 / 2 : ℝ)) := Real.rpow_pos_of_pos hu0 _
          exact mul_pos (inv_pos.mpr Real.pi_pos) (div_pos hp (by linarith)))]
      have hexp : Real.exp (-1) ≤ Real.exp (-u) := Real.exp_le_exp.mpr (by linarith)
      have hden : (2 : ℝ)⁻¹ ≤ (1 + u)⁻¹ := inv_anti₀ (by linarith) (by linarith)
      have h1 : 2 * Real.pi * Real.exp 1 *
          (Real.exp (-1) * (Real.pi⁻¹ * (u ^ (-(3 / 2 : ℝ)) * (2 : ℝ)⁻¹))) =
          u ^ (-(3 / 2 : ℝ)) := by
        have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
        have he : Real.exp 1 * Real.exp (-1) = 1 := by
          rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
        calc 2 * Real.pi * Real.exp 1 *
              (Real.exp (-1) * (Real.pi⁻¹ * (u ^ (-(3 / 2 : ℝ)) * (2 : ℝ)⁻¹)))
            = (Real.exp 1 * Real.exp (-1)) * (Real.pi * Real.pi⁻¹) * (2 * (2 : ℝ)⁻¹) *
                u ^ (-(3 / 2 : ℝ)) := by ring
          _ = u ^ (-(3 / 2 : ℝ)) := by rw [he, mul_inv_cancel₀ hpi]; norm_num
      have h2 : Real.exp (-1) * (Real.pi⁻¹ * (u ^ (-(3 / 2 : ℝ)) * (2 : ℝ)⁻¹)) ≤
          Real.exp (-u) * (Real.pi⁻¹ * (u ^ (-(3 / 2 : ℝ)) / (1 + u))) := by
        rw [div_eq_mul_inv]
        refine mul_le_mul hexp ?_ (by positivity) (Real.exp_pos _).le
        exact mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left hden (Real.rpow_nonneg hu0.le _)) (by positivity)
      calc u ^ (-(3 / 2 : ℝ))
          = 2 * Real.pi * Real.exp 1 *
              (Real.exp (-1) * (Real.pi⁻¹ * (u ^ (-(3 / 2 : ℝ)) * (2 : ℝ)⁻¹))) := h1.symm
        _ ≤ 2 * Real.pi * Real.exp 1 *
              (Real.exp (-u) * (Real.pi⁻¹ * (u ^ (-(3 / 2 : ℝ)) / (1 + u)))) :=
            mul_le_mul_of_nonneg_left h2 (by positivity)
    have hiff := (intervalIntegral.integrableOn_Ioo_rpow_iff (s := -(3 / 2 : ℝ)) one_pos).mp hpow
    linarith

/-- **Erratum 6 counterexample (`eq:StieltjesSabg` for $1 / 2 < \alpha < 1$)**: when
$\alpha = 3 / 4 > 1 / 2$, $\cos(\pi \alpha) = -\sqrt{2} / 2 < 0$, so
$s_{3/4, 1}^1(u \mid 1)$ grows exponentially as $\exp((\sqrt{2} / 2) u^{3/4})$ with oscillatory
factor $\sin((\sqrt{2} / 2) u^{3/4} + \pi / 4)$. Consequently, the Stieltjes integrand
$u \mapsto (1 + u)^{-1} s_{3/4, 1}^1(u \mid 1)$ is not Lebesgue integrable on $(0, \infty)$. -/
theorem erratum_eq_StieltjesSabg_not_integrableOn_of_gt_half :
    ¬ IntegrableOn (fun u : ℝ ↦ (1 + u)⁻¹ * spectralDensityS (3 / 4) 1 1 1 u) (Ioi 0) volume := by
  intro hint
  set c : ℝ := Real.sqrt 2 / 2
  have hc_pos : 0 < c := by positivity
  have hcos : Real.cos (Real.pi * (3 / 4)) = -c := by
    rw [show Real.pi * ((3 : ℝ) / 4) = Real.pi - Real.pi / 4 by ring, Real.cos_pi_sub,
      Real.cos_pi_div_four]
  have hsin : Real.sin (Real.pi * (3 / 4)) = c := by
    rw [show Real.pi * ((3 : ℝ) / 4) = Real.pi - Real.pi / 4 by ring, Real.sin_pi_sub,
      Real.sin_pi_div_four]
  have hformula : ∀ u > 0,
      |(1 + u)⁻¹ * spectralDensityS (3 / 4) 1 1 1 u| =
        Real.pi⁻¹ * (1 + u)⁻¹ * u ^ (-(1 / 4 : ℝ)) * Real.exp (c * u ^ ((3 : ℝ) / 4)) *
          |Real.sin (c * u ^ ((3 : ℝ) / 4) + Real.pi / 4)| := by
    intro u hu
    rw [spectralDensityS_eq_real (3 / 4) 1 1 1 hu, hcos, hsin]
    have h1 : (3 / 4 : ℝ) * 1 - 1 = -(1 / 4 : ℝ) := by norm_num
    have h2 : -(1 * u ^ ((3 : ℝ) / 4) * -c) = c * u ^ ((3 : ℝ) / 4) := by ring
    have h3 : 1 * u ^ ((3 : ℝ) / 4) * c - Real.pi * (-(1 / 4 : ℝ)) =
        c * u ^ ((3 : ℝ) / 4) + Real.pi / 4 := by ring
    rw [h1, h2, h3, abs_mul, abs_mul, abs_mul, abs_mul, abs_of_pos (inv_pos.mpr (by linarith)),
      abs_of_pos (inv_pos.mpr Real.pi_pos), abs_of_pos (Real.rpow_pos_of_pos hu _),
      abs_of_pos (Real.exp_pos _)]
    ring
  set M : ℝ := ∫ u in Ioi (0 : ℝ), ‖(1 + u)⁻¹ * spectralDensityS (3 / 4) 1 1 1 u‖
  have hM_nn : 0 ≤ M := setIntegral_nonneg measurableSet_Ioi fun _ _ ↦ norm_nonneg _
  have hdom : ∀ a b : ℝ, 0 < a → a ≤ b →
      ∫ u in Ioc a b, |(1 + u)⁻¹ * spectralDensityS (3 / 4) 1 1 1 u| ≤ M := fun a b ha _ ↦ by
    have hsub : Ioc a b ⊆ Ioi (0 : ℝ) := fun u hu ↦ lt_trans ha hu.1
    dsimp [M]
    simpa only [Real.norm_eq_abs] using setIntegral_mono_set hint.norm
      (ae_of_all _ fun _ ↦ norm_nonneg _) hsub.eventuallySubset
  have h_unbounded : ∀ K : ℝ, ∃ N : ℕ, 1 ≤ N ∧ K < (Real.exp (2 * Real.pi * (N : ℝ))) /
      ((2 * Real.pi * (N : ℝ) + Real.pi / 2) / c) ^ 3 := by
    intro K
    set A : ℝ := (2 * Real.pi + Real.pi / 2) / c
    have hA : 0 < A := by positivity
    have hlim : Tendsto (fun n : ℕ ↦ (Real.exp (2 * Real.pi * (n : ℝ))) / (A * (n : ℝ)) ^ 3)
        atTop atTop := by
      have h1 := Real.tendsto_exp_div_pow_atTop 3
      have hlin : Tendsto (fun n : ℕ ↦ 2 * Real.pi * (n : ℝ)) atTop atTop :=
        (tendsto_const_mul_atTop_of_pos (by positivity : 0 < 2 * Real.pi)).mpr
          tendsto_natCast_atTop_atTop
      have h2 := h1.comp hlin
      have hconst : 0 < (2 * Real.pi) ^ 3 / A ^ 3 := by positivity
      have h3 := Filter.Tendsto.const_mul_atTop hconst h2
      refine h3.congr' ?_
      filter_upwards [eventually_ge_atTop (1 : ℕ)] with n hn
      have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      have hpi : (2 * Real.pi) ^ 3 ≠ 0 := by positivity
      have hA3 : A ^ 3 ≠ 0 := by positivity
      dsimp only [Function.comp_def]
      field_simp [hn0, hpi, hA3]
    obtain ⟨N, hN⟩ := ((tendsto_atTop.mp hlim (K + 1)).and (eventually_ge_atTop (1 : ℕ))).exists
    refine ⟨N, hN.2, ?_⟩
    have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast hN.2
    have hle : (2 * Real.pi * (N : ℝ) + Real.pi / 2) / c ≤ A * (N : ℝ) := by
      dsimp [A]
      rw [div_mul_eq_mul_div, div_le_div_iff_of_pos_right hc_pos]
      nlinarith [Real.pi_pos]
    have hden_pos : 0 < ((2 * Real.pi * (N : ℝ) + Real.pi / 2) / c) ^ 3 := by positivity
    have hpow_le : ((2 * Real.pi * (N : ℝ) + Real.pi / 2) / c) ^ 3 ≤ (A * (N : ℝ)) ^ 3 :=
      pow_le_pow_left₀ (by positivity) hle 3
    have hdiv_le : Real.exp (2 * Real.pi * (N : ℝ)) / (A * (N : ℝ)) ^ 3 ≤
        Real.exp (2 * Real.pi * (N : ℝ)) / ((2 * Real.pi * (N : ℝ) + Real.pi / 2) / c) ^ 3 :=
      div_le_div_of_nonneg_left (Real.exp_pos _).le hden_pos hpow_le
    linarith [hN.1]
  set K₀ : ℝ := (M + 1) * (4 * Real.pi * c⁻¹ * (2 / Real.pi))
  obtain ⟨N, hN1, hKN⟩ := h_unbounded (max K₀ 1)
  have hN_pos : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
  set θ₁ : ℝ := 2 * Real.pi * (N : ℝ)
  set θ₂ : ℝ := 2 * Real.pi * (N : ℝ) + Real.pi / 2
  set a : ℝ := (θ₁ / c) ^ ((4 : ℝ) / 3)
  set b : ℝ := (θ₂ / c) ^ ((4 : ℝ) / 3)
  have hθ₁_pos : 0 < θ₁ := by positivity
  have hθ₂_gt : θ₁ < θ₂ := by dsimp [θ₁, θ₂]; linarith [Real.pi_pos]
  have ha_pos : 0 < a := Real.rpow_pos_of_pos (div_pos hθ₁_pos hc_pos) _
  have hab : a < b := Real.rpow_lt_rpow (div_pos hθ₁_pos hc_pos).le
    (div_lt_div_of_pos_right hθ₂_gt hc_pos) (by norm_num)
  have ha_pow : c * a ^ ((3 : ℝ) / 4) = θ₁ := by
    dsimp [a]
    rw [← Real.rpow_mul (div_pos hθ₁_pos hc_pos).le, show (4 : ℝ) / 3 * (3 / 4) = 1 by norm_num,
      Real.rpow_one, mul_div_cancel₀ _ hc_pos.ne']
  have hb_pow : c * b ^ ((3 : ℝ) / 4) = θ₂ := by
    dsimp [b]
    rw [← Real.rpow_mul (div_pos (lt_trans hθ₁_pos hθ₂_gt) hc_pos).le,
      show (4 : ℝ) / 3 * (3 / 4) = 1 by norm_num, Real.rpow_one, mul_div_cancel₀ _ hc_pos.ne']
  have hθ₁_ge_one : 1 ≤ θ₁ / c := by
    rw [one_le_div hc_pos]
    have hsqrt2 : Real.sqrt 2 ≤ 2 := by
      rw [Real.sqrt_le_left zero_le_two]; norm_num
    have hN1r : (1 : ℝ) ≤ N := by exact_mod_cast hN1
    have hpi_ge : (1 : ℝ) ≤ Real.pi := by linarith [Real.two_le_pi]
    dsimp [θ₁, c]
    nlinarith
  have ha_ge_one : 1 ≤ a := Real.one_le_rpow hθ₁_ge_one (by norm_num)
  have hb_gt_one : 1 < b := lt_of_le_of_lt ha_ge_one hab
  have hba_len : Real.pi / (2 * c) ≤ b - a := by
    have hbase : 1 ≤ θ₁ / c := hθ₁_ge_one
    have h1 : θ₂ / c - θ₁ / c = Real.pi / (2 * c) := by dsimp [θ₁, θ₂]; ring
    have hdiff : θ₂ / c - θ₁ / c ≤ (θ₂ / c) ^ ((4 : ℝ) / 3) - (θ₁ / c) ^ ((4 : ℝ) / 3) := by
      let g : ℝ → ℝ := fun t ↦ t ^ ((4 : ℝ) / 3) - t
      have hg_deriv : ∀ t ∈ Icc (θ₁ / c) (θ₂ / c),
          HasDerivAt g (((4 : ℝ) / 3) * t ^ (((4 : ℝ) / 3) - 1) - 1) t := fun t ht ↦ by
        have ht0 : 0 < t := lt_of_lt_of_le (div_pos hθ₁_pos hc_pos) ht.1
        exact (Real.hasDerivAt_rpow_const (Or.inl ht0.ne')).sub (hasDerivAt_id t)
      have hg_mono : MonotoneOn g (Icc (θ₁ / c) (θ₂ / c)) := by
        refine monotoneOn_of_deriv_nonneg (convex_Icc _ _)
          (fun t ht ↦ (hg_deriv t ht).continuousAt.continuousWithinAt)
          (fun t ht ↦ (hg_deriv t (interior_subset ht)).differentiableAt.differentiableWithinAt)
          (fun t ht ↦ ?_)
        have ht' := interior_subset ht
        rw [(hg_deriv t ht').deriv]
        have ht1 : 1 ≤ t := le_trans hbase ht'.1
        have hp : 1 ≤ t ^ (((4 : ℝ) / 3) - 1) := Real.one_le_rpow ht1 (by norm_num)
        linarith
      have hle := hg_mono (left_mem_Icc.mpr (div_le_div_of_nonneg_right hθ₂_gt.le hc_pos.le))
        (right_mem_Icc.mpr (div_le_div_of_nonneg_right hθ₂_gt.le hc_pos.le))
        (div_le_div_of_nonneg_right hθ₂_gt.le hc_pos.le)
      dsimp [g] at hle
      linarith
    linarith
  have hpoint : ∀ u ∈ Ioc a b,
      Real.pi⁻¹ * (2 * b)⁻¹ * b ^ (-(1 / 4 : ℝ)) * Real.exp θ₁ * c ≤
        |(1 + u)⁻¹ * spectralDensityS (3 / 4) 1 1 1 u| := by
    intro u hu
    have hu0 : 0 < u := lt_trans ha_pos hu.1
    rw [hformula u hu0]
    have hu_le_b : u ≤ b := hu.2
    have h1u : (2 * b)⁻¹ ≤ (1 + u)⁻¹ := inv_anti₀ (by linarith) (by linarith)
    have hpow_u : b ^ (-(1 / 4 : ℝ)) ≤ u ^ (-(1 / 4 : ℝ)) :=
      Real.rpow_le_rpow_of_nonpos hu0 hu_le_b (by norm_num)
    have harg_lo : θ₁ ≤ c * u ^ ((3 : ℝ) / 4) := by
      rw [← ha_pow]
      exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow ha_pos.le hu.1.le (by norm_num)) hc_pos.le
    have harg_hi : c * u ^ ((3 : ℝ) / 4) ≤ θ₂ := by
      rw [← hb_pow]
      exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hu0.le hu.2 (by norm_num)) hc_pos.le
    have hexp_u : Real.exp θ₁ ≤ Real.exp (c * u ^ ((3 : ℝ) / 4)) := Real.exp_le_exp.mpr harg_lo
    have hsin_u : c ≤ |Real.sin (c * u ^ ((3 : ℝ) / 4) + Real.pi / 4)| := by
      set φ : ℝ := c * u ^ ((3 : ℝ) / 4) - θ₁ + Real.pi / 4
      have hper : Real.sin (c * u ^ ((3 : ℝ) / 4) + Real.pi / 4) = Real.sin φ := by
        have hshift : c * u ^ ((3 : ℝ) / 4) + Real.pi / 4 = φ + (N : ℕ) * (2 * Real.pi) := by
          dsimp [φ, θ₁]; ring
        rw [hshift, Real.sin_add_nat_mul_two_pi]
      rw [hper]
      have hφ_lo : Real.pi / 4 ≤ φ := by dsimp [φ]; linarith
      have hφ_hi : φ ≤ 3 * Real.pi / 4 := by dsimp [φ, θ₁, θ₂] at harg_hi ⊢; linarith
      have hsin_ge : c ≤ Real.sin φ := by
        rcases le_or_gt φ (Real.pi / 2) with hle | hgt
        · rw [show c = Real.sin (Real.pi / 4) from Real.sin_pi_div_four.symm]
          exact Real.strictMonoOn_sin.monotoneOn
            ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
            ⟨by linarith [Real.pi_pos], hle⟩ hφ_lo
        · have hsub : Real.pi / 4 ≤ Real.pi - φ := by linarith
          have hsub_hi : Real.pi - φ ≤ Real.pi / 2 := by linarith
          rw [← Real.sin_pi_sub, show c = Real.sin (Real.pi / 4) from Real.sin_pi_div_four.symm]
          exact Real.strictMonoOn_sin.monotoneOn
            ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
            ⟨by linarith [Real.pi_pos], hsub_hi⟩ hsub
      exact hsin_ge.trans (le_abs_self _)
    have hnn1 : 0 ≤ Real.pi⁻¹ * (2 * b)⁻¹ * b ^ (-(1 / 4 : ℝ)) * Real.exp θ₁ := by positivity
    have hnn2 : 0 ≤ Real.pi⁻¹ * (2 * b)⁻¹ * b ^ (-(1 / 4 : ℝ)) := by positivity
    have hnn3 : 0 ≤ Real.pi⁻¹ * (2 * b)⁻¹ := by positivity
    refine mul_le_mul (mul_le_mul (mul_le_mul ?_ hpow_u (by positivity) ?_) hexp_u
      (Real.exp_pos _).le (by positivity)) hsin_u hc_pos.le (by positivity)
    · exact mul_le_mul_of_nonneg_left h1u (by positivity)
    · exact mul_nonneg (by positivity) (inv_nonneg.mpr (by linarith))
  have hint_const : IntegrableOn
      (fun _ : ℝ ↦ Real.pi⁻¹ * (2 * b)⁻¹ * b ^ (-(1 / 4 : ℝ)) * Real.exp θ₁ * c)
      (Ioc a b) volume := integrableOn_const (by simp)
  have hint_abs : IntegrableOn (fun u : ℝ ↦ |(1 + u)⁻¹ * spectralDensityS (3 / 4) 1 1 1 u|)
      (Ioc a b) volume := by
    have hmono_int : IntegrableOn
        (fun u : ℝ ↦ ‖(1 + u)⁻¹ * spectralDensityS (3 / 4) 1 1 1 u‖) (Ioc a b) volume :=
      IntegrableOn.mono_set hint.norm (fun u (hu : u ∈ Ioc a b) ↦ lt_trans ha_pos hu.1)
    simpa only [Real.norm_eq_abs] using hmono_int
  have hmono := setIntegral_mono_on hint_const hint_abs measurableSet_Ioc hpoint
  have hconst_eval :
      ∫ _ in Ioc a b, Real.pi⁻¹ * (2 * b)⁻¹ * b ^ (-(1 / 4 : ℝ)) * Real.exp θ₁ * c =
        (b - a) * (Real.pi⁻¹ * (2 * b)⁻¹ * b ^ (-(1 / 4 : ℝ)) * Real.exp θ₁ * c) := by
    rw [setIntegral_const, Measure.real_def, Real.volume_Ioc,
      ENNReal.toReal_ofReal (sub_nonneg.mpr hab.le), smul_eq_mul]
  rw [hconst_eval] at hmono
  have hlow_int : (Real.pi / (2 * c)) *
      (Real.pi⁻¹ * (2 * b)⁻¹ * b ^ (-(1 / 4 : ℝ)) * Real.exp θ₁ * c) ≤ M := by
    refine le_trans ?_ (hmono.trans (hdom a b ha_pos hab.le))
    exact mul_le_mul_of_nonneg_right hba_len (by positivity)
  have hsimp : (Real.pi / (2 * c)) *
      (Real.pi⁻¹ * (2 * b)⁻¹ * b ^ (-(1 / 4 : ℝ)) * Real.exp θ₁ * c) =
      Real.exp θ₁ / (4 * b * b ^ ((1 : ℝ) / 4)) := by
    rw [Real.rpow_neg (lt_trans zero_lt_one hb_gt_one).le]
    have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
    have hcn : c ≠ 0 := hc_pos.ne'
    have hbn : b ≠ 0 := (lt_trans zero_lt_one hb_gt_one).ne'
    have hbp : b ^ ((1 : ℝ) / 4) ≠ 0 :=
      (Real.rpow_pos_of_pos (lt_trans zero_lt_one hb_gt_one) _).ne'
    field_simp [hpi, hcn, hbn, hbp]
    ring
  rw [hsimp] at hlow_int
  have hb_cube : b * b ^ ((1 : ℝ) / 4) ≤ (θ₂ / c) ^ 3 := by
    have hθ₂_ge1 : 1 ≤ θ₂ / c := le_trans hθ₁_ge_one
      (div_le_div_of_nonneg_right hθ₂_gt.le hc_pos.le)
    have hmul : b * b ^ ((1 : ℝ) / 4) = (θ₂ / c) ^ ((5 : ℝ) / 3) := by
      dsimp [b]
      rw [← Real.rpow_mul (by positivity : 0 ≤ θ₂ / c),
        show (4 : ℝ) / 3 * (1 / 4) = 1 / 3 by norm_num,
        ← Real.rpow_add (by positivity : 0 < θ₂ / c)]
      norm_num
    rw [hmul, ← Real.rpow_natCast (θ₂ / c) 3]
    exact Real.rpow_le_rpow_of_exponent_le hθ₂_ge1 (by norm_num)
  have hdiv_ge :
      Real.exp θ₁ / (4 * (θ₂ / c) ^ 3) ≤ Real.exp θ₁ / (4 * b * b ^ ((1 : ℝ) / 4)) := by
    have hpos_b : 0 < 4 * b * b ^ ((1 : ℝ) / 4) := by positivity
    refine div_le_div_of_nonneg_left (Real.exp_pos _).le hpos_b ?_
    nlinarith
  have hfinal_le : Real.exp θ₁ / (θ₂ / c) ^ 3 ≤ 4 * M := by
    have h1 := hdiv_ge.trans hlow_int
    have h2 : Real.exp θ₁ / (4 * (θ₂ / c) ^ 3) = (Real.exp θ₁ / (θ₂ / c) ^ 3) / 4 := by
      rw [div_div, mul_comm]
    rw [h2] at h1
    linarith
  have hK0_ge : 4 * M < K₀ := by
    dsimp [K₀]
    have h4pi : 4 * Real.pi * c⁻¹ * (2 / Real.pi) = 8 * c⁻¹ := by
      have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
      field_simp [hpi]
      ring
    rw [h4pi]
    have hc_le_one : c ≤ 1 := by
      dsimp [c]
      have hsqrt2 : Real.sqrt 2 ≤ 2 := by rw [Real.sqrt_le_left zero_le_two]; norm_num
      linarith
    have hc_inv : 1 ≤ c⁻¹ := one_le_inv₀ hc_pos |>.mpr hc_le_one
    nlinarith
  have hKN' : K₀ < Real.exp θ₁ / (θ₂ / c) ^ 3 := lt_of_le_of_lt (le_max_left _ _) hKN
  linarith

/-- **Erratum 7 counterexample (signedness of $s_{\alpha, \beta}^\gamma$ in Section 6)**: even
within the paper's positive parameter regime $0 < \alpha < 1/2$, $\gamma > 0$,
$\alpha \gamma < \beta < 1$, $t > 0$, the oscillatory spectral function
$u \mapsto s_{\alpha, \beta}^\gamma(u \mid t)$ changes sign on $(0, \infty)$ and is therefore
not a probability or nonnegative density. At $\alpha = 1/3$, $\beta = 1/2$, $\gamma = 1$, $t = 1$,
and $u = (\pi / \sin(\pi / 3))^3 > 0$, we have $s_{1/3, 1/2}^1(u \mid 1) < 0$. -/
theorem erratum_spectralDensityS_signed :
    spectralDensityS (1 / 3) (1 / 2) 1 1 ((Real.pi / Real.sin (Real.pi * (1 / 3))) ^ (3 : ℝ)) <
      0 := by
  have hsin_pos : 0 < Real.sin (Real.pi * (1 / 3)) := by
    rw [show Real.pi * ((1 : ℝ) / 3) = Real.pi / 3 by ring, Real.sin_pi_div_three]
    positivity
  set r : ℝ := Real.pi / Real.sin (Real.pi * (1 / 3))
  have hr_pos : 0 < r := div_pos Real.pi_pos hsin_pos
  set u : ℝ := r ^ (3 : ℝ)
  have hu_pos : 0 < u := Real.rpow_pos_of_pos hr_pos _
  rw [spectralDensityS_eq_real (1 / 3) (1 / 2) 1 1 hu_pos]
  have hu_pow : u ^ ((1 : ℝ) / 3) = r := by
    dsimp [u]
    rw [← Real.rpow_mul hr_pos.le]
    norm_num
  have harg : 1 * u ^ ((1 : ℝ) / 3) * Real.sin (Real.pi * (1 / 3)) -
      Real.pi * ((1 / 3) * 1 - (1 / 2)) = Real.pi / 6 + Real.pi := by
    rw [hu_pow, one_mul]
    dsimp [r]
    rw [div_mul_cancel₀ _ hsin_pos.ne']
    ring
  rw [harg, Real.sin_add_pi, Real.sin_pi_div_six]
  have hpref_pos : 0 < Real.pi⁻¹ * (u ^ ((1 / 3 : ℝ) * 1 - (1 / 2)) *
      Real.exp (-(1 * u ^ ((1 : ℝ) / 3) * Real.cos (Real.pi * (1 / 3))))) := by
    have h1 : 0 < u ^ ((1 / 3 : ℝ) * 1 - (1 / 2)) := Real.rpow_pos_of_pos hu_pos _
    exact mul_pos (inv_pos.mpr Real.pi_pos) (mul_pos h1 (Real.exp_pos _))
  nlinarith

end Papers.arxiv_2301_01466
