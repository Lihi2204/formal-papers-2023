module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Manuel M. Müller, Henry W. J. Reeve,
   Timothy I. Cannings, Richard J. Samworth, "Isotonic subgroup selection", arXiv:2305.04852
   (v1), https://arxiv.org/abs/2305.04852. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Probability.Coupling.MaximalCoupling
public import PaperLib.Probability.StatisticalMechanics.LocalSpecification
public import PaperLib.Statistics.Sequential.SubgaussianMixture
public import Mathlib.Order.Antichain
public import Mathlib.Probability.Independence.Basic
public import Papers.arxiv_2305_04852.DefsBase

import PaperLib.InformationTheory.KullbackLeibler.BinaryJeffreys
import PaperLib.InformationTheory.KullbackLeibler.Gaussian
import PaperLib.InformationTheory.KullbackLeibler.GaussianShiftTesting
import PaperLib.InformationTheory.KullbackLeibler.ProductTotalVariation
import PaperLib.Probability.GaussianTail.MillsRatio
import PaperLib.Probability.GaussianTail.TaylorBounds
import PaperLib.Statistics.Sequential.WaldIdentity
import Mathlib.Analysis.Calculus.Monotone
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import TauCeti.InformationTheory.KullbackLeibler.ChainRule
import TauCeti.Probability.Distributions.Gaussian.Cdf
import TauCeti.Probability.Quantile

/-!
# Auxiliary Analytic, Sequential, Gaussian Testing, Coupling, and Poset Results

This module formalizes the auxiliary analytical, probabilistic, information-theoretic, and
combinatorial lemmas for Müller, Reeve, Cannings, and Samworth (`arXiv:2305.04852`), proved under
standard Lean axioms.

## Main declarations

* `Papers.«arxiv-2305.04852».logPlus`, `Papers.«arxiv-2305.04852».logPlus_mul_le`,
  `Papers.«arxiv-2305.04852».logPlus_rpow_le`, `Papers.«arxiv-2305.04852».log_mul_le_of_two_le`,
  `Papers.«arxiv-2305.04852».log_mul_le_of_exp_one_le`,
  `Papers.«arxiv-2305.04852».logPlus_mul_le_add`: truncated logarithm `\log_+(x) = \log(x \vee e)`
  and multiplicative/power growth bounds.
* `Papers.«arxiv-2305.04852».issLILBoundary`, `Papers.«arxiv-2305.04852».issNMBoundary`,
  `Papers.«arxiv-2305.04852».howard_uniform_bound_lil`,
  `Papers.«arxiv-2305.04852».howard_uniform_bound_nm`,
  `Papers.«arxiv-2305.04852».lilPValueTerm_le_iff_issLILBoundary_le`,
  `Papers.«arxiv-2305.04852».pHatTerm_le_iff_issLILBoundary_le`,
  `Papers.«arxiv-2305.04852».pHat_le_iff_exists_issLILBoundary_le`: stitched iterated-logarithm
  and normal-mixture uniform boundaries for independent `1`-sub-Gaussian sequences, together with
  exact algebraic boundary inversion for `pHatTerm` and `pHat`.
* `Papers.«arxiv-2305.04852».gaussian_testing_power_le_half`,
  `Papers.«arxiv-2305.04852».gaussian_testing_covariate_shift_zero_ge`: Neyman–Pearson and
  Pinsker testing bounds for univariate i.i.d. Gaussian shifts and covariate-localized Gaussian
  mean shifts.
* `Papers.«arxiv-2305.04852».probTvDist_le_measureReal_ne_of_hasLaw`,
  `Papers.«arxiv-2305.04852».probTvDist_eq_dobrushinCoupling_compl_diagonal`,
  `Papers.«arxiv-2305.04852».exists_hasLaw_measureReal_ne_eq_probTvDist`,
  `Papers.«arxiv-2305.04852».probTvDist_eq_iInf_coupling`,
  `Papers.«arxiv-2305.04852».isLeast_coupling_compl_diagonal_probTvDist`,
  `Papers.«arxiv-2305.04852».probTvDist_pi_le_sum`,
  `Papers.«arxiv-2305.04852».probTvDist_pi_const_le_mul`: Dobrushin maximal-coupling duality for
  normalized total variation distance and product-measure total-variation subadditivity on general
  measurable spaces.
* `Papers.«arxiv-2305.04852».exists_antichain_grid_card_ge`: discrete grid antichain width lower
  bound `|\mathbb{W}_{q, d}| \ge q^{d - 1} / d` on `Fin d → Fin q`.

## Source correspondence

* Appendix, Auxiliary Results (`ISS.tex` lines 2848–3018):
  - Lemma 36 (`\label{lemma:howard_uniform_bound}`, lines 2849–2872): `issLILBoundary`,
    `issNMBoundary`, `howard_uniform_bound_lil`, `howard_uniform_bound_nm`.
  - Lemma 38 (`\label{Lemma:GaussianTesting}`, lines 2901–2920): `gaussian_testing_power_le_half`.
  - Corollary 39 (`\label{Cor:GaussianTesting2}`, lines 2923–2949):
    `gaussian_testing_covariate_shift_zero_ge`.
  - Lemma 40 (`\label{lemma:TVProductMeasure}`, lines 2953–2973):
    `probTvDist_eq_iInf_coupling`, `isLeast_coupling_compl_diagonal_probTvDist`,
    `exists_hasLaw_measureReal_ne_eq_probTvDist`, `probTvDist_pi_le_sum`,
    `probTvDist_pi_const_le_mul`.
  - Lemma 41 (`\label{lemma:log_logplus_facts}`, lines 2998–3017): `logPlus`, `logPlus_mul_le`,
    `logPlus_rpow_le`, `log_mul_le_of_two_le`, `log_mul_le_of_exp_one_le`, `logPlus_mul_le_add`.
* Appendix, Minimax Lower Bound Preliminaries (`ISS.tex` lines 1455–1458):
  `exists_antichain_grid_card_ge`.
-/

public section

open Filter MeasureTheory ProbabilityTheory Set TauCeti
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2305_04852

/-! ### Section 1: Truncated Logarithm `logPlus` and Growth Inequalities -/

/-- Truncated natural logarithm `\log_+(x) = \log(\max(x, e))`. -/
noncomputable def logPlus (x : ℝ) : ℝ :=
  Real.log (max x (Real.exp 1))

/-- Definitional formula for `logPlus`. -/
lemma logPlus_def (x : ℝ) : logPlus x = Real.log (max x (Real.exp 1)) := by
  rfl

/-- On `(-∞, e]`, `logPlus` evaluates identically to `1`. -/
@[simp]
lemma logPlus_of_le_exp_one {x : ℝ} (hx : x ≤ Real.exp 1) : logPlus x = 1 := by
  rw [logPlus, max_eq_right hx, Real.log_exp]

/-- On `[e, ∞)`, `logPlus` coincides with `Real.log`. -/
lemma logPlus_of_exp_one_le {x : ℝ} (hx : Real.exp 1 ≤ x) : logPlus x = Real.log x := by
  rw [logPlus, max_eq_left hx]

/-- `logPlus` is bounded below by `1` at every real argument. -/
lemma one_le_logPlus (x : ℝ) : 1 ≤ logPlus x := by
  nth_rw 1 [← Real.log_exp 1]
  rw [logPlus]
  exact Real.log_le_log (Real.exp_pos 1) (le_max_right x (Real.exp 1))

/-- Strict positivity of `logPlus` across `ℝ`. -/
lemma logPlus_pos (x : ℝ) : 0 < logPlus x :=
  zero_lt_one.trans_le (one_le_logPlus x)

/-- For positive `x`, `Real.log x` is bounded above by `logPlus x`. -/
lemma le_logPlus_of_pos {x : ℝ} (hx : 0 < x) : Real.log x ≤ logPlus x := by
  rw [logPlus]
  exact Real.log_le_log hx (le_max_left x (Real.exp 1))

/-- `logPlus` is monotone on `ℝ`. -/
lemma monotone_logPlus : Monotone logPlus := fun x y hxy ↦ by
  rw [logPlus, logPlus]
  exact Real.log_le_log ((Real.exp_pos 1).trans_le (le_max_right x (Real.exp 1)))
    (max_le_max_right (Real.exp 1) hxy)

/-- Multiplicative linear scaling bound `\log_+(x y) \le y \log_+(x)` for `x > 0` and `y \ge 1`. -/
theorem logPlus_mul_le {x y : ℝ} (hx : 0 < x) (hy : 1 ≤ y) :
    logPlus (x * y) ≤ y * logPlus x := by
  rcases le_or_gt (x * y) (Real.exp 1) with hxy | hxy
  · rw [logPlus_of_le_exp_one hxy]
    calc (1 : ℝ) ≤ y * 1 := by linarith
      _ ≤ y * logPlus x := mul_le_mul_of_nonneg_left (one_le_logPlus x) (zero_le_one.trans hy)
  · have hy_pos : 0 < y := zero_lt_one.trans_le hy
    rw [logPlus_of_exp_one_le hxy.le, Real.log_mul hx.ne' hy_pos.ne']
    have hlog_x : Real.log x ≤ logPlus x := le_logPlus_of_pos hx
    have hlog_y : Real.log y ≤ y - 1 := Real.log_le_sub_one_of_pos hy_pos
    have hmul : (y - 1) * 1 ≤ (y - 1) * logPlus x :=
      mul_le_mul_of_nonneg_left (one_le_logPlus x) (sub_nonneg.mpr hy)
    linarith

/-- Power scaling bound `\log_+(x^a) \le a \log_+(x)` for `x > 0` and `a \ge 1`. -/
theorem logPlus_rpow_le {x a : ℝ} (hx : 0 < x) (ha : 1 ≤ a) :
    logPlus (x ^ a) ≤ a * logPlus x := by
  have hmax_pos : 0 < max x (Real.exp 1) :=
    (Real.exp_pos 1).trans_le (le_max_right x (Real.exp 1))
  have hxa : x ^ a ≤ (max x (Real.exp 1)) ^ a :=
    Real.rpow_le_rpow hx.le (le_max_left x (Real.exp 1)) (zero_le_one.trans ha)
  have hea : Real.exp 1 ≤ (max x (Real.exp 1)) ^ a := by
    calc Real.exp 1 = (Real.exp 1) ^ (1 : ℝ) := (Real.rpow_one (Real.exp 1)).symm
      _ ≤ (Real.exp 1) ^ a :=
          Real.rpow_le_rpow_of_exponent_le (Real.one_le_exp zero_le_one) ha
      _ ≤ (max x (Real.exp 1)) ^ a :=
          Real.rpow_le_rpow (Real.exp_nonneg 1) (le_max_right x (Real.exp 1))
            (zero_le_one.trans ha)
  rw [logPlus, logPlus, ← Real.log_rpow hmax_pos]
  exact Real.log_le_log ((Real.exp_pos 1).trans_le (le_max_right _ _)) (max_le hxa hea)

private lemma log_two_gt_693_div_1000 : (693 / 1000 : ℝ) < Real.log 2 := by
  rw [Real.lt_log_iff_exp_lt two_pos]
  have h1 : (1 / 2 : ℝ) < Real.expNegTaylorPoly 8 (693 / 1000) := by
    rw [Real.expNegTaylorPoly_def]
    simp [Finset.sum_range_succ, Nat.factorial]
    norm_num
  have h2 := h1.trans_le (Real.expNegTaylorPoly_even_le_exp_neg 4 (t := 693 / 1000) (by norm_num))
  have hmul := mul_lt_mul_of_pos_left h2 (mul_pos two_pos (Real.exp_pos (693 / 1000 : ℝ)))
  have hexp : 2 * Real.exp (693 / 1000 : ℝ) * Real.exp (-(693 / 1000 : ℝ)) = 2 := by
    rw [mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, mul_one]
  linarith

/-- Logarithmic product bound `\log(x y) \le y \log x` for `x \ge 2` and `y \ge 2`. -/
theorem log_mul_le_of_two_le {x y : ℝ} (hx : 2 ≤ x) (hy : 2 ≤ y) :
    Real.log (x * y) ≤ y * Real.log x := by
  have hx_pos : 0 < x := two_pos.trans_le hx
  have hy_pos : 0 < y := two_pos.trans_le hy
  let f : ℝ → ℝ := fun z ↦ (z - 1) * Real.log 2 - Real.log z
  have hf_deriv : ∀ z ∈ Ici (2 : ℝ), HasDerivAt f (Real.log 2 - z⁻¹) z := fun z hz ↦ by
    have hz_pos : 0 < z := two_pos.trans_le hz
    have d1 : HasDerivAt (fun u : ℝ ↦ (u - 1) * Real.log 2) (Real.log 2) z :=
      (((hasDerivAt_id z).sub_const 1).mul_const (Real.log 2)).congr_deriv (by ring)
    exact d1.sub (Real.hasDerivAt_log hz_pos.ne')
  have hf_mono : MonotoneOn f (Ici 2) :=
    monotoneOn_of_deriv_nonneg (convex_Ici 2)
      (fun z hz ↦ (hf_deriv z hz).continuousAt.continuousWithinAt)
      (fun z hz ↦ (hf_deriv z (interior_subset hz)).differentiableAt.differentiableWithinAt)
      fun z hz ↦ by
        have hz2 : (2 : ℝ) ≤ z := interior_subset hz
        rw [(hf_deriv z hz2).deriv]
        have hinv : z⁻¹ ≤ (1 / 2 : ℝ) := by
          rw [one_div]
          exact inv_anti₀ two_pos hz2
        linarith [log_two_gt_693_div_1000]
  have hf2 : f 2 = 0 := by dsimp [f]; ring
  have hfy : 0 ≤ f y := hf2 ▸ hf_mono (le_rfl : (2 : ℝ) ∈ Ici 2) hy hy
  have hlog_y : Real.log y ≤ (y - 1) * Real.log 2 := by dsimp [f] at hfy; linarith
  have hlog_x : Real.log 2 ≤ Real.log x := Real.log_le_log two_pos hx
  have hmul : (y - 1) * Real.log 2 ≤ (y - 1) * Real.log x :=
    mul_le_mul_of_nonneg_left hlog_x (by linarith)
  rw [Real.log_mul hx_pos.ne' hy_pos.ne']
  linarith

/-- Logarithmic product bound `\log(x y) \le y \log x` for `x \ge e` and `y \ge 1`. -/
theorem log_mul_le_of_exp_one_le {x y : ℝ} (hx : Real.exp 1 ≤ x) (hy : 1 ≤ y) :
    Real.log (x * y) ≤ y * Real.log x := by
  have hx_pos : 0 < x := (Real.exp_pos 1).trans_le hx
  have hy_pos : 0 < y := zero_lt_one.trans_le hy
  have hx_log : 1 ≤ Real.log x := by
    rw [← Real.log_exp 1]
    exact Real.log_le_log (Real.exp_pos 1) hx
  have hy_log : Real.log y ≤ y - 1 := Real.log_le_sub_one_of_pos hy_pos
  have hmul : (y - 1) * 1 ≤ (y - 1) * Real.log x :=
    mul_le_mul_of_nonneg_left hx_log (sub_nonneg.mpr hy)
  rw [Real.log_mul hx_pos.ne' hy_pos.ne']
  linarith

/-- Subadditivity `\log_+(x y) \le \log_+(x) + \log_+(y)` for `x > 0` and `y > 0`. -/
theorem logPlus_mul_le_add {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    logPlus (x * y) ≤ logPlus x + logPlus y := by
  rcases le_or_gt (x * y) (Real.exp 1) with hxy | hxy
  · rw [logPlus_of_le_exp_one hxy]
    linarith [one_le_logPlus x, one_le_logPlus y]
  · rw [logPlus_of_exp_one_le hxy.le, Real.log_mul hx.ne' hy.ne']
    exact add_le_add (le_logPlus_of_pos hx) (le_logPlus_of_pos hy)

/-! ### Section 2: Uniform Sub-Gaussian Martingale Boundaries and `pHatTerm` Inversion -/

/-- Stitched iterated-logarithm boundary
`u_\alpha(k) = 1.7 \sqrt{k (\log \log (2 k) + 0.72 \log (5.2 / \alpha))}` for unit-variance
sub-Gaussian partial sums. -/
noncomputable def issLILBoundary (α : ℝ) (k : ℕ) : ℝ :=
  ProbabilityTheory.howardLILBoundary 1 α k

/-- Bridge identifying `issLILBoundary` with `ProbabilityTheory.howardLILBoundary 1`. -/
lemma issLILBoundary_eq_howardLILBoundary (α : ℝ) (k : ℕ) :
    issLILBoundary α k = ProbabilityTheory.howardLILBoundary 1 α k := by
  rfl

/-- Explicit decimal formula for `issLILBoundary`. -/
lemma issLILBoundary_def (α : ℝ) (k : ℕ) :
    issLILBoundary α k =
      (1.7 : ℝ) * Real.sqrt ((k : ℝ) *
        (Real.log (Real.log (2 * (k : ℝ))) + (0.72 : ℝ) * Real.log ((5.2 : ℝ) / α))) := by
  rw [issLILBoundary_eq_howardLILBoundary, ProbabilityTheory.howardLILBoundary_def, one_mul]

/-- At step `k = 0`, `issLILBoundary` vanishes. -/
@[simp]
lemma issLILBoundary_zero (α : ℝ) : issLILBoundary α 0 = 0 := by
  rw [issLILBoundary_def]
  simp

/-- Nonnegativity of `issLILBoundary`. -/
lemma issLILBoundary_nonneg (α : ℝ) (k : ℕ) : 0 ≤ issLILBoundary α k :=
  ProbabilityTheory.howardLILBoundary_nonneg 1 α k

/-- Normal-mixture uniform boundary
`u^{\mathrm{NM}}_{\alpha, \rho}(k) =
  \sqrt{2 (k + \rho) \log(\frac{1}{2\alpha}\sqrt{\frac{k+\rho}{\rho}} + 1)}`
for unit-variance sub-Gaussian partial sums. -/
noncomputable def issNMBoundary (α ρ : ℝ) (k : ℕ) : ℝ :=
  ProbabilityTheory.normalMixtureBoundary 1 ρ α k

/-- Bridge identifying `issNMBoundary` with `ProbabilityTheory.normalMixtureBoundary 1`. -/
lemma issNMBoundary_eq_normalMixtureBoundary (α ρ : ℝ) (k : ℕ) :
    issNMBoundary α ρ k = ProbabilityTheory.normalMixtureBoundary 1 ρ α k := by
  rfl

/-- Explicit closed-form formula for `issNMBoundary`. -/
lemma issNMBoundary_def (α ρ : ℝ) (k : ℕ) :
    issNMBoundary α ρ k =
      Real.sqrt (2 * ((k : ℝ) + ρ) *
        Real.log (1 / (2 * α) * Real.sqrt (((k : ℝ) + ρ) / ρ) + 1)) := by
  rw [issNMBoundary_eq_normalMixtureBoundary, ProbabilityTheory.normalMixtureBoundary_def]
  have hmul : 2 * 1 * ((k : ℝ) + ρ) = 2 * ((k : ℝ) + ρ) := by ring
  have hdiv : ((k : ℝ) + ρ) / (4 * ρ) = (1 / 4 : ℝ) * (((k : ℝ) + ρ) / ρ) := by ring
  have hs4 : Real.sqrt (1 / 4 : ℝ) = 1 / 2 := by
    rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 1 / 2)]
    congr 1
    norm_num
  have hrt : Real.sqrt (((k : ℝ) + ρ) / (4 * ρ)) / α =
      1 / (2 * α) * Real.sqrt (((k : ℝ) + ρ) / ρ) := by
    rw [hdiv, Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 1 / 4), hs4]
    ring
  rw [hmul, hrt, add_comm 1]

/-- At prior parameter `ρ = 0`, `issNMBoundary` vanishes. -/
@[simp]
lemma issNMBoundary_zero_right (α : ℝ) (k : ℕ) : issNMBoundary α 0 k = 0 := by
  rw [issNMBoundary_def]
  simp

/-- Nonnegativity of `issNMBoundary`. -/
lemma issNMBoundary_nonneg (α ρ : ℝ) (k : ℕ) : 0 ≤ issNMBoundary α ρ k :=
  ProbabilityTheory.normalMixtureBoundary_nonneg 1 ρ α k

/-- Strict positivity of `issLILBoundary α k` for `α ∈ (0, 1]` and `k ≥ 1`. -/
lemma issLILBoundary_pos {α : ℝ} {k : ℕ} (hα0 : 0 < α) (hα1 : α ≤ 1) (hk : 1 ≤ k) :
    0 < issLILBoundary α k := by
  rw [issLILBoundary_def]
  refine mul_pos (by norm_num) (Real.sqrt_pos.mpr ?_)
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk
  have h2k : (2 : ℝ) ≤ 2 * (k : ℝ) := by
    have hk1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
    linarith
  have hl1 : Real.log (693 / 1000) < Real.log (Real.log (2 * (k : ℝ))) :=
    Real.log_lt_log (by norm_num) (log_two_gt_693_div_1000.trans_le (Real.log_le_log two_pos h2k))
  have hl693 : (-1 : ℝ) < Real.log (693 / 1000) := by
    rw [Real.lt_log_iff_exp_lt (by norm_num)]
    have ht := Real.exp_neg_lt_expNegTaylorPoly_odd 1 (t := 1) one_pos
    rw [Real.expNegTaylorPoly_def] at ht
    simp [Finset.sum_range_succ, Nat.factorial] at ht
    linarith
  have h52_le : (5.2 : ℝ) ≤ (5.2 : ℝ) / α := by
    rw [le_div_iff₀ hα0]
    linarith
  have hlog_52 : (8 / 5 : ℝ) < Real.log 5.2 := by
    rw [Real.lt_log_iff_exp_lt (by norm_num)]
    have ht : (5 / 26 : ℝ) < Real.expNegTaylorPoly 8 (8 / 5) := by
      rw [Real.expNegTaylorPoly_def]
      simp [Finset.sum_range_succ, Nat.factorial]
      norm_num
    have hexp := ht.trans_le (Real.expNegTaylorPoly_even_le_exp_neg 4 (t := 8 / 5) (by norm_num))
    have hm := mul_lt_mul_of_pos_left hexp
      (mul_pos (by norm_num : (0 : ℝ) < 5.2) (Real.exp_pos (8 / 5 : ℝ)))
    have heq : (5.2 : ℝ) * Real.exp (8 / 5 : ℝ) * Real.exp (-(8 / 5 : ℝ)) = 5.2 := by
      rw [mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, mul_one]
    linarith
  have hl2 : (8 / 5 : ℝ) < Real.log ((5.2 : ℝ) / α) :=
    hlog_52.trans_le (Real.log_le_log (by norm_num) h52_le)
  exact mul_pos hk_pos (by linarith)

private lemma exists_measurable_condSubgaussian_of_iIndepFun
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
    {Z : ℕ → Ω → ℝ} (hindep : iIndepFun Z P) (hsubG : ∀ j, HasSubgaussianMGF (Z j) 1 P) :
    ∃ (Z' : ℕ → Ω → ℝ) (ℱ : Filtration ℕ mΩ),
      (∀ᵐ ω ∂P, ∀ j : ℕ, Z j ω = Z' j ω) ∧
      (∀ n, StronglyMeasurable[ℱ (n + 1)] (Z' n)) ∧
      (∀ (lam : ℝ), 0 ≤ lam → ∀ n, Integrable (fun ω ↦ Real.exp (lam * Z' n ω)) P) ∧
      (∀ (lam : ℝ), 0 ≤ lam → ∀ n, P[fun ω ↦ Real.exp (lam * Z' n ω) | ℱ n] ≤ᵐ[P]
        fun _ ↦ Real.exp (1 * lam ^ 2 / 2)) := by
  let Z' : ℕ → Ω → ℝ := fun j ↦ (hsubG j).aemeasurable.mk (Z j)
  have hZ'_meas : ∀ j, Measurable (Z' j) := fun j ↦ (hsubG j).aemeasurable.measurable_mk
  have hZ'_ae : ∀ j, Z j =ᵐ[P] Z' j := fun j ↦ (hsubG j).aemeasurable.ae_eq_mk
  have hZ'_subG : ∀ j, HasSubgaussianMGF (Z' j) 1 P := fun j ↦ (hsubG j).congr (hZ'_ae j)
  have hZ'_indep : iIndepFun Z' P := hindep.congr hZ'_ae
  let ℱ : Filtration ℕ mΩ := ProbabilityTheory.prefixFiltration Z' hZ'_meas
  have hsm : ∀ n, StronglyMeasurable[ℱ (n + 1)] (Z' n) := fun n ↦
    (ProbabilityTheory.measurable_prefixFiltration_succ Z' hZ'_meas n).stronglyMeasurable
  have hint : ∀ (lam : ℝ), 0 ≤ lam → ∀ n, Integrable (fun ω ↦ Real.exp (lam * Z' n ω)) P :=
    fun lam _ n ↦ (hZ'_subG n).integrable_exp_mul lam
  have hmgf : ∀ (lam : ℝ), 0 ≤ lam → ∀ n, P[fun ω ↦ Real.exp (lam * Z' n ω) | ℱ n] ≤ᵐ[P]
      fun _ ↦ Real.exp (1 * lam ^ 2 / 2) := fun lam _ n ↦ by
    have hce := ProbabilityTheory.condExp_comp_of_indep hsm
      (hZ'_indep.indep_prefixFiltration hZ'_meas)
      (fun x : ℝ ↦ Real.exp (lam * x)) (by fun_prop) n
    have hbound : ∫ ω, Real.exp (lam * Z' n ω) ∂P ≤ Real.exp (1 * lam ^ 2 / 2) := by
      simpa [ProbabilityTheory.mgf] using (hZ'_subG n).mgf_le lam
    filter_upwards [hce] with ω hω
    exact hω.trans_le hbound
  exact ⟨Z', ℱ, ae_all_iff.mpr hZ'_ae, hsm, hint, hmgf⟩

/-- Uniform infinite-horizon stitched iterated-logarithm crossing bound for mutually independent
`1`-sub-Gaussian random variables: for every `α ∈ (0, 1)`,
`P.real {ω | ∃ k ≥ 1, issLILBoundary α k ≤ ∑ j ∈ range k, Z j ω} ≤ α`. -/
theorem howard_uniform_bound_lil
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
    {Z : ℕ → Ω → ℝ} (hindep : iIndepFun Z P) (hsubG : ∀ j, HasSubgaussianMGF (Z j) 1 P)
    {α : ℝ} (hα : α ∈ Set.Ioo (0 : ℝ) 1) :
    P.real {ω | ∃ k : ℕ, 1 ≤ k ∧ issLILBoundary α k ≤ ∑ j ∈ Finset.range k, Z j ω} ≤ α := by
  obtain ⟨Z', ℱ, hall, hsm, hint, hmgf⟩ :=
    exists_measurable_condSubgaussian_of_iIndepFun hindep hsubG
  have heq : P {ω | ∃ k : ℕ, 1 ≤ k ∧ issLILBoundary α k ≤ ∑ j ∈ Finset.range k, Z j ω} =
      P {ω | ∃ k : ℕ, 1 ≤ k ∧
        ProbabilityTheory.howardLILBoundary 1 α k ≤ ∑ j ∈ Finset.range k, Z' j ω} := by
    refine measure_congr (hall.mono fun ω hω ↦ ?_)
    simp only [mem_ofPred_eq, issLILBoundary_eq_howardLILBoundary, hω]
  have hreal_eq :
      P.real {ω | ∃ k : ℕ, 1 ≤ k ∧ issLILBoundary α k ≤ ∑ j ∈ Finset.range k, Z j ω} =
        P.real {ω | ∃ k : ℕ, 1 ≤ k ∧
          ProbabilityTheory.howardLILBoundary 1 α k ≤ ∑ j ∈ Finset.range k, Z' j ω} := by
    simp only [Measure.real, heq]
  rw [hreal_eq]
  exact ProbabilityTheory.measureReal_exists_pos_sum_ge_howardLILBoundary_le
    one_pos hα.1 hα.2 hsm hint hmgf

/-- Uniform infinite-horizon normal-mixture crossing bound for mutually independent
`1`-sub-Gaussian random variables: for every `α ∈ (0, 1)` and `ρ > 0`,
`P.real {ω | ∃ k ≥ 1, issNMBoundary α ρ k ≤ ∑ j ∈ range k, Z j ω} ≤ α`. -/
theorem howard_uniform_bound_nm
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
    {Z : ℕ → Ω → ℝ} (hindep : iIndepFun Z P) (hsubG : ∀ j, HasSubgaussianMGF (Z j) 1 P)
    {α ρ : ℝ} (hα : α ∈ Set.Ioo (0 : ℝ) 1) (hρ : 0 < ρ) :
    P.real {ω | ∃ k : ℕ, 1 ≤ k ∧ issNMBoundary α ρ k ≤ ∑ j ∈ Finset.range k, Z j ω} ≤ α := by
  obtain ⟨Z', ℱ, hall, hsm, hint, hmgf⟩ :=
    exists_measurable_condSubgaussian_of_iIndepFun hindep hsubG
  have heq : P {ω | ∃ k : ℕ, 1 ≤ k ∧ issNMBoundary α ρ k ≤ ∑ j ∈ Finset.range k, Z j ω} =
      P {ω | ∃ k : ℕ, 1 ≤ k ∧
        ProbabilityTheory.normalMixtureBoundary 1 ρ α k ≤ ∑ j ∈ Finset.range k, Z' j ω} := by
    refine measure_congr (hall.mono fun ω hω ↦ ?_)
    simp only [mem_ofPred_eq, issNMBoundary_eq_normalMixtureBoundary, hω]
  have hreal_eq :
      P.real {ω | ∃ k : ℕ, 1 ≤ k ∧ issNMBoundary α ρ k ≤ ∑ j ∈ Finset.range k, Z j ω} =
        P.real {ω | ∃ k : ℕ, 1 ≤ k ∧
          ProbabilityTheory.normalMixtureBoundary 1 ρ α k ≤ ∑ j ∈ Finset.range k, Z' j ω} := by
    simp only [Measure.real, heq]
  rw [hreal_eq]
  exact ProbabilityTheory.measureReal_exists_pos_sum_ge_normalMixtureBoundary_le
    one_pos hρ hα.1 hsm hint hmgf

/-- Exact algebraic equivalence between the iterated-logarithm `p`-value term at step `k ≥ 1` and
the boundary condition `issLILBoundary α k ≤ S` for `α ∈ (0, 1]`. -/
theorem lilPValueTerm_le_iff_issLILBoundary_le {S α : ℝ} {k : ℕ}
    (hk : 1 ≤ k) (hα0 : 0 < α) (hα1 : α ≤ 1) :
    (52 / 10 : ℝ) *
        Real.exp (-(max S 0) ^ 2 / ((20808 / 10000 : ℝ) * (k : ℝ)) +
          Real.log (Real.log (2 * (k : ℝ))) / (72 / 100 : ℝ)) ≤ α ↔
      issLILBoundary α k ≤ S := by
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk
  have hden_pos : 0 < (20808 / 10000 : ℝ) * (k : ℝ) := by positivity
  have hu_pos : 0 < issLILBoundary α k := issLILBoundary_pos hα0 hα1 hk
  set L : ℝ := Real.log (Real.log (2 * (k : ℝ)))
  have hrad_nn : 0 ≤ (k : ℝ) * (L + (0.72 : ℝ) * Real.log ((5.2 : ℝ) / α)) := by
    by_contra hneg
    push Not at hneg
    have hzero : issLILBoundary α k = 0 := by
      rw [issLILBoundary_def, Real.sqrt_eq_zero_of_nonpos hneg.le, mul_zero]
    linarith
  have hu_sq : issLILBoundary α k ^ 2 / ((20808 / 10000 : ℝ) * (k : ℝ)) =
      L / (72 / 100 : ℝ) + Real.log ((52 / 10 : ℝ) / α) := by
    rw [issLILBoundary_def, mul_pow, Real.sq_sqrt hrad_nn]
    have h52 : (5.2 : ℝ) = 52 / 10 := by norm_num
    rw [h52]
    field_simp [hk_pos.ne']
    ring
  have hlog_inv : Real.log (α / (52 / 10 : ℝ)) = -Real.log ((52 / 10 : ℝ) / α) := by
    rw [← Real.log_inv, inv_div]
  constructor
  · intro hle
    have hexp_le : Real.exp (-(max S 0) ^ 2 / ((20808 / 10000 : ℝ) * (k : ℝ)) +
        L / (72 / 100 : ℝ)) ≤ α / (52 / 10 : ℝ) := by
      rw [le_div_iff₀ (by norm_num : (0 : ℝ) < 52 / 10), mul_comm]
      exact hle
    have hlog_le : -(max S 0) ^ 2 / ((20808 / 10000 : ℝ) * (k : ℝ)) + L / (72 / 100 : ℝ) ≤
        -Real.log ((52 / 10 : ℝ) / α) := by
      have h1 := Real.log_le_log (Real.exp_pos _) hexp_le
      rwa [Real.log_exp, hlog_inv] at h1
    have hdiv_le : issLILBoundary α k ^ 2 / ((20808 / 10000 : ℝ) * (k : ℝ)) ≤
        max S 0 ^ 2 / ((20808 / 10000 : ℝ) * (k : ℝ)) := by
      rw [hu_sq]
      have hneg_div : -(max S 0) ^ 2 / ((20808 / 10000 : ℝ) * (k : ℝ)) =
          -(max S 0 ^ 2 / ((20808 / 10000 : ℝ) * (k : ℝ))) := neg_div _ _
      linarith
    have hsq_le : issLILBoundary α k ^ 2 ≤ max S 0 ^ 2 :=
      (div_le_div_iff_of_pos_right hden_pos).mp hdiv_le
    have hmax_ge : issLILBoundary α k ≤ max S 0 :=
      le_of_sq_le_sq hsq_le (le_max_right S 0)
    rcases le_total 0 S with hS | hS
    · rwa [max_eq_left hS] at hmax_ge
    · rw [max_eq_right hS] at hmax_ge
      linarith
  · intro hS_ge
    have hS_nn : 0 ≤ S := hu_pos.le.trans hS_ge
    have hmax_eq : max S 0 = S := max_eq_left hS_nn
    have hsq_le : issLILBoundary α k ^ 2 ≤ max S 0 ^ 2 := by
      rw [hmax_eq]
      exact pow_le_pow_left₀ hu_pos.le hS_ge 2
    have hdiv_le : issLILBoundary α k ^ 2 / ((20808 / 10000 : ℝ) * (k : ℝ)) ≤
        max S 0 ^ 2 / ((20808 / 10000 : ℝ) * (k : ℝ)) :=
      (div_le_div_iff_of_pos_right hden_pos).mpr hsq_le
    rw [hu_sq] at hdiv_le
    have hexp_arg : -(max S 0) ^ 2 / ((20808 / 10000 : ℝ) * (k : ℝ)) + L / (72 / 100 : ℝ) ≤
        Real.log (α / (52 / 10 : ℝ)) := by
      rw [hlog_inv]
      have hneg_div : -(max S 0) ^ 2 / ((20808 / 10000 : ℝ) * (k : ℝ)) =
          -(max S 0 ^ 2 / ((20808 / 10000 : ℝ) * (k : ℝ))) := neg_div _ _
      linarith
    have hexp_le : Real.exp (-(max S 0) ^ 2 / ((20808 / 10000 : ℝ) * (k : ℝ)) +
        L / (72 / 100 : ℝ)) ≤ α / (52 / 10 : ℝ) :=
      (Real.exp_le_exp.mpr hexp_arg).trans_eq (Real.exp_log (by positivity))
    linarith

/-- Specialization of `lilPValueTerm_le_iff_issLILBoundary_le` to `pHatTerm`: for `k ≥ 1` and
`α ∈ (0, 1]`, `pHatTerm x σ τ 𝒟 k ≤ α ↔ issLILBoundary α k ≤ martingaleSum x σ τ 𝒟 k`. -/
theorem pHatTerm_le_iff_issLILBoundary_le {d n : ℕ} {x : Fin d → ℝ} {σ τ α : ℝ}
    {𝒟 : Sample d n} {k : ℕ} (hk : 1 ≤ k) (hα0 : 0 < α) (hα1 : α ≤ 1) :
    pHatTerm x σ τ 𝒟 k ≤ α ↔ issLILBoundary α k ≤ martingaleSum x σ τ 𝒟 k := by
  rw [pHatTerm_def]
  exact lilPValueTerm_le_iff_issLILBoundary_le hk hα0 hα1

/-- Equivalence characterizing `pHat x σ τ 𝒟 ≤ α` for `α ∈ (0, 1)` by boundary crossing of
`martingaleSum x σ τ 𝒟 k` above `issLILBoundary α k` at some `k ∈ [1, lowerCount x ...]`. -/
theorem pHat_le_iff_exists_issLILBoundary_le {d n : ℕ} {x : Fin d → ℝ} {σ τ α : ℝ}
    {𝒟 : Sample d n} (hα0 : 0 < α) (hα1 : α < 1) :
    pHat x σ τ 𝒟 ≤ α ↔
      ∃ k ∈ Finset.Icc 1 (lowerCount x (sampleCovariates 𝒟)),
        issLILBoundary α k ≤ martingaleSum x σ τ 𝒟 k := by
  rw [pHat_le_iff hα1]
  refine exists_congr fun k ↦ and_congr_right fun hk ↦ ?_
  exact pHatTerm_le_iff_issLILBoundary_le (Finset.mem_Icc.mp hk).1 hα0 hα1.le

/-! ### Section 3: Gaussian Shift Testing Lower Bounds -/

private lemma half_mul_exp_neg_le_gaussianQ {z : ℝ} (hz : (13 / 20 : ℝ) ≤ z) :
    (1 / 2 : ℝ) * Real.exp (-(16 / 10 : ℝ) * z ^ 2) ≤ ProbabilityTheory.gaussianQ z := by
  let G : ℝ → ℝ := fun u ↦ ProbabilityTheory.gaussianQ u * Real.exp ((16 / 10 : ℝ) * u ^ 2)
  have hG_deriv : ∀ u : ℝ, HasDerivAt G
      (Real.exp ((16 / 10 : ℝ) * u ^ 2) *
        ((16 / 5 : ℝ) * u * ProbabilityTheory.gaussianQ u - gaussianPDFReal 0 1 u)) u := fun u ↦ by
    have dQ := ProbabilityTheory.hasDerivAt_gaussianQ u
    have dexp : HasDerivAt (fun v : ℝ ↦ Real.exp ((16 / 10 : ℝ) * v ^ 2))
        ((16 / 5 : ℝ) * u * Real.exp ((16 / 10 : ℝ) * u ^ 2)) u := by
      exact (((hasDerivAt_pow 2 u).const_mul (16 / 10 : ℝ)).exp).congr_deriv (by ring)
    exact (dQ.mul dexp).congr_deriv (by ring)
  have hG_mono : MonotoneOn G (Ici (13 / 20)) :=
    monotoneOn_of_deriv_nonneg (convex_Ici (13 / 20))
      (fun u _ ↦ (hG_deriv u).continuousAt.continuousWithinAt)
      (fun u _ ↦ (hG_deriv u).differentiableAt.differentiableWithinAt)
      fun u hu ↦ by
        have hu0 : (13 / 20 : ℝ) ≤ u := interior_subset hu
        rw [(hG_deriv u).deriv]
        refine mul_nonneg (Real.exp_nonneg _) (sub_nonneg.mpr ?_)
        have hbirn := (ProbabilityTheory.two_mul_gaussianPDFReal_div_sqrt_add_lt_gaussianQ u).le
        have hden_pos : 0 < Real.sqrt (u ^ 2 + 4) + u :=
          add_pos_of_pos_of_nonneg (Real.sqrt_pos.mpr (by positivity)) (by linarith)
        have hsq : u ^ 2 + 4 ≤ ((27 / 5 : ℝ) * u) ^ 2 := by nlinarith
        have hsqrt_le : Real.sqrt (u ^ 2 + 4) ≤ (27 / 5 : ℝ) * u :=
          (Real.sqrt_le_sqrt hsq).trans_eq (Real.sqrt_sq (by linarith))
        have hsum_le : Real.sqrt (u ^ 2 + 4) + u ≤ (32 / 5 : ℝ) * u := by linarith
        have hphi_nn : 0 ≤ gaussianPDFReal 0 1 u := gaussianPDFReal_nonneg 0 1 u
        have h1 : gaussianPDFReal 0 1 u ≤
            (16 / 5 : ℝ) * u * (2 * gaussianPDFReal 0 1 u / (Real.sqrt (u ^ 2 + 4) + u)) := by
          rw [mul_div_assoc', le_div_iff₀ hden_pos]
          nlinarith
        exact h1.trans (mul_le_mul_of_nonneg_left hbirn (by linarith))
  have hG_base : (1 / 2 : ℝ) ≤ G (13 / 20) := by
    dsimp [G]
    have hQ := ProbabilityTheory.gaussianQ_eq_half_sub_intervalIntegral (13 / 20)
    have hint_le : (∫ u in (0 : ℝ)..(13 / 20), Real.exp (-u ^ 2 / 2)) ≤
        Real.gaussianTailTaylorPoly 3 (13 / 20) :=
      Real.integral_le_gaussianTailTaylorPoly_odd 1 (by norm_num)
    have hpoly3 : Real.gaussianTailTaylorPoly 3 (13 / 20) ≤ 60713 / 100000 := by
      rw [Real.gaussianTailTaylorPoly_def]
      simp [Finset.sum_range_succ, Nat.factorial]
      norm_num
    have hint_nn : 0 ≤ ∫ u in (0 : ℝ)..(13 / 20), Real.exp (-u ^ 2 / 2) :=
      intervalIntegral.integral_nonneg (by norm_num) fun _ _ ↦ Real.exp_nonneg _
    have hmul_le : (Real.sqrt (2 * Real.pi))⁻¹ *
        (∫ u in (0 : ℝ)..(13 / 20), Real.exp (-u ^ 2 / 2)) ≤
        (0.3989422805 : ℝ) * (60713 / 100000) :=
      mul_le_mul Real.inv_sqrt_two_pi_lt.le (hint_le.trans hpoly3) hint_nn (by norm_num)
    have hQ_ge : (25779 / 100000 : ℝ) ≤ ProbabilityTheory.gaussianQ (13 / 20) := by
      rw [hQ]
      linarith
    have hexp_neg_le : Real.exp (-(169 / 250 : ℝ)) ≤ 51 / 100 := by
      have ht := Real.exp_neg_le_expNegTaylorPoly_odd 2 (t := 169 / 250) (by norm_num)
      rw [Real.expNegTaylorPoly_def] at ht
      simp [Finset.sum_range_succ, Nat.factorial] at ht
      linarith
    have hexp_prod : Real.exp ((16 / 10 : ℝ) * (13 / 20 : ℝ) ^ 2) *
        Real.exp (-(169 / 250 : ℝ)) = 1 := by
      rw [← Real.exp_add,
        show (16 / 10 : ℝ) * (13 / 20 : ℝ) ^ 2 + -(169 / 250 : ℝ) = 0 by norm_num, Real.exp_zero]
    have hexp_ge : (100 / 51 : ℝ) ≤ Real.exp ((16 / 10 : ℝ) * (13 / 20 : ℝ) ^ 2) := by
      have hm := mul_le_mul_of_nonneg_left hexp_neg_le
        (Real.exp_nonneg ((16 / 10 : ℝ) * (13 / 20 : ℝ) ^ 2))
      linarith
    calc (1 / 2 : ℝ) ≤ (25779 / 100000 : ℝ) * (100 / 51 : ℝ) := by norm_num
      _ ≤ ProbabilityTheory.gaussianQ (13 / 20) *
            Real.exp ((16 / 10 : ℝ) * (13 / 20 : ℝ) ^ 2) :=
          mul_le_mul hQ_ge hexp_ge (by norm_num) (ProbabilityTheory.gaussianQ_nonneg _)
  have hGz : (1 / 2 : ℝ) ≤ G z :=
    hG_base.trans (hG_mono (le_rfl : (13 / 20 : ℝ) ∈ Ici (13 / 20)) hz hz)
  have hmul := mul_le_mul_of_nonneg_right hGz (Real.exp_nonneg (-(16 / 10 : ℝ) * z ^ 2))
  have hcancel : G z * Real.exp (-(16 / 10 : ℝ) * z ^ 2) = ProbabilityTheory.gaussianQ z := by
    dsimp [G]
    rw [mul_assoc, ← Real.exp_add,
      show (16 / 10 : ℝ) * z ^ 2 + -(16 / 10 : ℝ) * z ^ 2 = 0 by ring, Real.exp_zero, mul_one]
  rwa [hcancel] at hmul

private lemma zero_one_valued_integral_and_compl {Ω : Type*} [MeasurableSpace Ω]
    {ψ : Ω → ℝ} (hψ_m : Measurable ψ) (hψ_val : ∀ z, ψ z = 0 ∨ ψ z = 1) :
    MeasurableSet {z | ψ z = 1} ∧
      (∀ z, 0 ≤ ψ z) ∧ (∀ z, ψ z ≤ 1) ∧
      {z | ψ z = 0} = ({z | ψ z = 1})ᶜ ∧
      ∀ (P : Measure Ω) [IsProbabilityMeasure P], ∫ z, ψ z ∂P = P.real {z | ψ z = 1} := by
  have hm1 : MeasurableSet {z | ψ z = 1} := hψ_m (measurableSet_singleton 1)
  refine ⟨hm1, fun z ↦ ?_, fun z ↦ ?_, ?_, fun P _ ↦ ?_⟩
  · rcases hψ_val z with h0 | h1
    · linarith
    · linarith
  · rcases hψ_val z with h0 | h1
    · linarith
    · linarith
  · ext z
    simp only [mem_ofPred_eq, mem_compl_iff]
    rcases hψ_val z with h0 | h1
    · simp [h0]
    · simp [h1]
  · have hind : ψ =ᵐ[P] ({w | ψ w = 1}).indicator 1 :=
      Eventually.of_forall fun z ↦ by
        rcases hψ_val z with h0 | h1
        · simp [h0]
        · simp [h1]
    rw [integral_congr_ae hind]
    exact integral_indicator_one hm1

/-- Univariate i.i.d. Gaussian shift testing bound: for `α ∈ (0, 1 / 4]`, `σ > 0`, `n ≥ 1`, and
`Δ ∈ (0, (σ / √(1.6 * n)) * √(log (1 / (2 * α)))]`, any Borel measurable `{0, 1}`-valued test `ψ`
on `Fin n → ℝ` of Type I size at most `α` under `N(0, σ^2)^n` has power at most `1 / 2` under
`N(Δ, σ^2)^n`. -/
theorem gaussian_testing_power_le_half
    {α σ Δ : ℝ} {n : ℕ} (hα : α ∈ Set.Ioc (0 : ℝ) (1 / 4)) (hσ : 0 < σ) (hn : 1 ≤ n)
    (hΔ : Δ ∈ Set.Ioc (0 : ℝ)
      (σ / Real.sqrt ((16 / 10 : ℝ) * (n : ℝ)) * Real.sqrt (Real.log (1 / (2 * α)))))
    {ψ : (Fin n → ℝ) → ℝ} (hψ_meas : Measurable ψ) (hψ_val : ∀ z, ψ z = 0 ∨ ψ z = 1)
    (hsize : (Measure.pi fun _ : Fin n ↦ gaussianReal 0 ⟨σ ^ 2, sq_nonneg σ⟩).real
      {z | ψ z = 1} ≤ α) :
    (Measure.pi fun _ : Fin n ↦ gaussianReal Δ ⟨σ ^ 2, sq_nonneg σ⟩).real
      {z | ψ z = 1} ≤ 1 / 2 := by
  set v : ℝ≥0 := ⟨σ ^ 2, sq_nonneg σ⟩
  have hv_ne : v ≠ 0 := by
    intro h0
    have : (v : ℝ) = 0 := congrArg NNReal.toReal h0
    exact (sq_pos_of_pos hσ).ne' this
  obtain ⟨_, hψ0, hψ1, _, hint_eq⟩ := zero_one_valued_integral_and_compl hψ_meas hψ_val
  have hsize_int : ∫ z, ψ z ∂(Measure.pi fun _ : Fin n ↦ gaussianReal 0 v) ≤ α := by
    rwa [hint_eq]
  have hnp := InformationTheory.integral_test_pi_gaussianReal_shift_le_cdf
    (fun _ : Fin n ↦ (0 : ℝ)) (fun _ : Fin n ↦ Δ) hv_ne ⟨hα.1, by linarith [hα.2]⟩
    hψ_meas hψ0 hψ1 hsize_int
  simp only [zero_add] at hnp
  rw [← hint_eq]
  refine hnp.trans ?_
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  have hsum_sq : Real.sqrt (∑ _i : Fin n, Δ ^ 2) / Real.sqrt (v : ℝ) =
      Real.sqrt (n : ℝ) * Δ / σ := by
    have hv_sqrt : Real.sqrt (v : ℝ) = σ := Real.sqrt_sq hσ.le
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      Real.sqrt_mul (Nat.cast_nonneg n), Real.sqrt_sq hΔ.1.le, hv_sqrt]
  rw [hsum_sq]
  let zα : ℝ := Real.sqrt (Real.log (1 / (2 * α)) / (16 / 10 : ℝ))
  have h2α_ge : 2 ≤ 1 / (2 * α) := by
    rw [le_div_iff₀ (by linarith [hα.1])]
    linarith [hα.2]
  have hlog_ge : Real.log 2 ≤ Real.log (1 / (2 * α)) := Real.log_le_log two_pos h2α_ge
  have hzα_ge : (13 / 20 : ℝ) ≤ zα := by
    dsimp [zα]
    rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 13 / 20)]
    refine Real.sqrt_le_sqrt ?_
    rw [le_div_iff₀ (by norm_num : (0 : ℝ) < 16 / 10)]
    linarith [log_two_gt_693_div_1000]
  have hshift_le : Real.sqrt (n : ℝ) * Δ / σ ≤ zα := by
    have hrt16 : 0 < Real.sqrt ((16 / 10 : ℝ) * (n : ℝ)) := Real.sqrt_pos.mpr (by positivity)
    have h1 := (div_le_iff₀ hσ).mpr (by
      calc Real.sqrt (n : ℝ) * Δ
          ≤ Real.sqrt (n : ℝ) * (σ / Real.sqrt ((16 / 10 : ℝ) * (n : ℝ)) *
              Real.sqrt (Real.log (1 / (2 * α)))) :=
            mul_le_mul_of_nonneg_left hΔ.2 (Real.sqrt_nonneg _)
        _ = (Real.sqrt (n : ℝ) / Real.sqrt ((16 / 10 : ℝ) * (n : ℝ)) *
              Real.sqrt (Real.log (1 / (2 * α)))) * σ := by ring)
    refine h1.trans_eq ?_
    dsimp [zα]
    rw [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 16 / 10) (n : ℝ),
      Real.sqrt_div (le_trans (Real.log_nonneg one_le_two) hlog_ge)]
    field_simp [(Real.sqrt_pos.mpr hn_pos).ne',
      (Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 16 / 10)).ne']
  have hQ_ge : α ≤ ProbabilityTheory.gaussianQ zα := by
    have hexp_eq : (1 / 2 : ℝ) * Real.exp (-(16 / 10 : ℝ) * zα ^ 2) = α := by
      have hz_sq : zα ^ 2 = Real.log (1 / (2 * α)) / (16 / 10 : ℝ) :=
        Real.sq_sqrt (div_nonneg (le_trans (Real.log_nonneg one_le_two) hlog_ge) (by norm_num))
      rw [hz_sq,
        show -(16 / 10 : ℝ) * (Real.log (1 / (2 * α)) / (16 / 10 : ℝ)) =
          -Real.log (1 / (2 * α)) by field_simp,
        Real.exp_neg, Real.exp_log (by positivity)]
      field_simp [hα.1.ne']
    exact hexp_eq ▸ half_mul_exp_neg_le_gaussianQ hzα_ge
  have hcdf_neg : α ≤ cdf (gaussianReal 0 1) (-zα) := by
    rwa [← ProbabilityTheory.gaussianQ_eq_cdf_neg]
  have hq_le : (gaussianReal 0 1).quantile α ≤ -zα :=
    (Measure.quantile_le_iff (gaussianReal 0 1) hα.1 (by linarith [hα.2])).mpr hcdf_neg
  have harg_nonpos : (gaussianReal 0 1).quantile α + Real.sqrt (n : ℝ) * Δ / σ ≤ 0 := by
    linarith
  exact ((TauCeti.Probability.strictMono_cdf_gaussianReal 0 one_ne_zero).monotone
    harg_nonpos).trans_eq (TauCeti.Probability.cdf_gaussianReal_self 0 one_ne_zero)

/-- Covariate-localized Gaussian shift testing lower bound: for `α ∈ (0, 2 / 3]`, `σ > 0`, `t : ℝ`,
`n ≥ 1`, `p ∈ [8 / n, 1]`, and `Δ ∈ (0, (σ / √(3.2 * n * p)) * √(logPlus (1 / (5 * α)))]`, if `S`
is a Borel subset of `Fin d → ℝ` with marginal probability `p = μ.real S` and `κ₀, κ₁` are Markov
kernels agreeing outside `S` with `κ₀ x = N(t, σ^2)` and `κ₁ x = N(t + Δ, σ^2)` on `S`, then any
measurable `{0, 1}`-valued test `ψ` on `Fin n → (Fin d → ℝ) × ℝ` satisfying
`((μ ⊗ₘ κ₀)^n).real {𝒟 | ψ 𝒟 = 1} ≤ α` satisfies `1 / 20 ≤ ((μ ⊗ₘ κ₁)^n).real {𝒟 | ψ 𝒟 = 0}`. -/
theorem gaussian_testing_covariate_shift_zero_ge
    {α σ t p Δ : ℝ} {d n : ℕ} (hα : α ∈ Set.Ioc (0 : ℝ) (2 / 3)) (hσ : 0 < σ) (hn : 1 ≤ n)
    (hp : p ∈ Set.Icc (8 / (n : ℝ)) 1)
    (hΔ : Δ ∈ Set.Ioc (0 : ℝ)
      (σ / Real.sqrt ((32 / 10 : ℝ) * (n : ℝ) * p) * Real.sqrt (logPlus (1 / (5 * α)))))
    {S : Set (Fin d → ℝ)} (hS : MeasurableSet S)
    (μ : Measure (Fin d → ℝ)) [IsProbabilityMeasure μ] (hp_eq : p = μ.real S)
    (κ₀ κ₁ : Kernel (Fin d → ℝ) ℝ) [IsMarkovKernel κ₀] [IsMarkovKernel κ₁]
    (hoff : ∀ x ∉ S, κ₀ x = κ₁ x)
    (hcell : ∀ x ∈ S,
      κ₀ x = gaussianReal t ⟨σ ^ 2, sq_nonneg σ⟩ ∧
        κ₁ x = gaussianReal (t + Δ) ⟨σ ^ 2, sq_nonneg σ⟩)
    {ψ : (Fin n → (Fin d → ℝ) × ℝ) → ℝ} (hψ_meas : Measurable ψ)
    (hψ_val : ∀ 𝒟, ψ 𝒟 = 0 ∨ ψ 𝒟 = 1)
    (hsize : (Measure.pi fun _ : Fin n ↦ μ ⊗ₘ κ₀).real {𝒟 | ψ 𝒟 = 1} ≤ α) :
    1 / 20 ≤ (Measure.pi fun _ : Fin n ↦ μ ⊗ₘ κ₁).real {𝒟 | ψ 𝒟 = 0} := by
  let v : ℝ≥0 := ⟨σ ^ 2, sq_nonneg σ⟩
  have hv_ne : v ≠ 0 := by
    intro h0
    have : (v : ℝ) = 0 := congrArg NNReal.toReal h0
    exact (sq_pos_of_pos hσ).ne' this
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  have hnp : 8 ≤ (n : ℝ) * μ.real S := by
    rw [← hp_eq]
    have h1 := (div_le_iff₀ hn_pos).mp hp.1
    linarith
  have hp_pos : 0 < p := by
    have hp8 : 0 < 8 / (n : ℝ) := div_pos (by norm_num) hn_pos
    exact hp8.trans_le hp.1
  have hΔ_sq : (16 / 5 : ℝ) * (n : ℝ) * p * Δ ^ 2 ≤ σ ^ 2 * logPlus (1 / (5 * α)) := by
    have hden_pos : 0 < (32 / 10 : ℝ) * (n : ℝ) * p := by positivity
    have hle_sq := pow_le_pow_left₀ hΔ.1.le hΔ.2 2
    rw [mul_pow, div_pow, Real.sq_sqrt hden_pos.le, Real.sq_sqrt (logPlus_pos _).le,
      div_mul_eq_mul_div] at hle_sq
    have hmul := (le_div_iff₀ hden_pos).mp hle_sq
    linarith
  obtain ⟨hm1, hψ0, hψ1, hcompl, hint_eq⟩ := zero_one_valued_integral_and_compl hψ_meas hψ_val
  set P₀ := Measure.pi fun _ : Fin n ↦ μ ⊗ₘ κ₀
  set P₁ := Measure.pi fun _ : Fin n ↦ μ ⊗ₘ κ₁
  rcases le_or_gt α (1 / 4) with hα4 | hα4
  · have hcell_bound : (16 / 5 : ℝ) * (n : ℝ) * μ.real S * Δ ^ 2 ≤
        (v : ℝ) * Real.log (max (Real.exp 1) (1 / (5 * α))) := by
      have hv_coe : (v : ℝ) = σ ^ 2 := rfl
      rw [← hp_eq, hv_coe, max_comm, ← logPlus_def]
      exact hΔ_sq
    have hsize_int : ∫ 𝒟, ψ 𝒟 ∂P₀ ≤ α := by rwa [hint_eq]
    have hpow := InformationTheory.integral_test_pi_compProd_gaussianReal_cell_shift_le
      μ hS hnp κ₀ κ₁ (fun _ ↦ t) hv_ne hα.1 hα4 (fun x hx ↦ (hoff x hx).symm)
      (fun x hx ↦ (hcell x hx).1) (fun x hx ↦ (hcell x hx).2)
      hcell_bound hψ_meas hψ0 hψ1 hsize_int
    rw [hint_eq] at hpow
    rw [hcompl, probReal_compl_eq_one_sub hm1]
    linarith
  · have h5α_le : 1 / (5 * α) ≤ Real.exp 1 := by
      have h1 : 1 / (5 * α) < 4 / 5 := by
        rw [div_lt_div_iff₀ (by positivity) (by norm_num)]
        linarith
      have he1 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
      linarith
    rw [logPlus_of_le_exp_one h5α_le, mul_one] at hΔ_sq
    have hkl_pt : ∀ x : Fin d → ℝ, InformationTheory.klDiv (κ₀ x) (κ₁ x) =
        S.indicator (fun _ ↦ ENNReal.ofReal (Δ ^ 2 / (2 * σ ^ 2))) x := fun x ↦ by
      by_cases hx : x ∈ S
      · rw [Set.indicator_of_mem hx, (hcell x hx).1, (hcell x hx).2,
          InformationTheory.klDiv_gaussianReal_same_var t (t + Δ) hv_ne]
        congr 1
        have hv_coe : (v : ℝ) = σ ^ 2 := rfl
        rw [hv_coe]
        ring
      · rw [Set.indicator_of_notMem hx, hoff x hx, InformationTheory.klDiv_self]
    have hkl_single : InformationTheory.klDiv (μ ⊗ₘ κ₀) (μ ⊗ₘ κ₁) =
        ENNReal.ofReal (p * Δ ^ 2 / (2 * σ ^ 2)) := by
      rw [TauCeti.klDiv_compProd_right]
      simp_rw [hkl_pt]
      rw [lintegral_indicator_const hS, hp_eq, ← ofReal_measureReal,
        ← ENNReal.ofReal_mul (by positivity)]
      congr 1
      ring
    have hkl_pi : InformationTheory.klDiv P₀ P₁ =
        ENNReal.ofReal ((n : ℝ) * p * Δ ^ 2 / (2 * σ ^ 2)) := by
      rw [InformationTheory.klDiv_pi_const (μ ⊗ₘ κ₀) (μ ⊗ₘ κ₁), Fintype.card_fin, hkl_single,
        ← ENNReal.ofReal_natCast n, ← ENNReal.ofReal_mul (Nat.cast_nonneg n)]
      congr 1
      ring
    have htv_le : ProbabilityTheory.probTvDist P₀ P₁ ≤ 7 / 25 := by
      refine (InformationTheory.probTvDist_le_sqrt_half_klDiv
        (by rw [hkl_pi]; exact ENNReal.ofReal_ne_top)).trans ?_
      rw [hkl_pi, ENNReal.toReal_ofReal (by positivity)]
      rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 7 / 25)]
      refine Real.sqrt_le_sqrt ?_
      have hdiv : ((n : ℝ) * p * Δ ^ 2 / (2 * σ ^ 2)) / 2 ≤ 5 / 64 := by
        rw [div_div, div_le_iff₀ (by positivity)]
        linarith
      linarith
    have hdiff := ProbabilityTheory.abs_measureReal_sub_le_probTvDist P₀ P₁ hm1.compl
    have hP0_zero : 1 - α ≤ P₀.real ({𝒟 | ψ 𝒟 = 1})ᶜ := by
      rw [probReal_compl_eq_one_sub hm1]
      linarith
    rw [hcompl]
    linarith [abs_le.mp hdiff, hα.2]

/-! ### Section 4: Maximal Couplings and Product-Measure Total Variation Subadditivity -/

/-- Random-variable coupling inequality in `[0, 1]`-normalized total variation: if `ξ` has law `P`
and `η` has law `Q` on a probability space `(Ω, P₀)` and `X` has measurable diagonal, then
`probTvDist P Q ≤ P₀.real {ω | ξ ω ≠ η ω}`. -/
theorem probTvDist_le_measureReal_ne_of_hasLaw
    {Ω X : Type*} [MeasurableSpace Ω] [MeasurableSpace X] [MeasurableEq X]
    {P₀ : Measure Ω} [IsFiniteMeasure P₀] {ξ η : Ω → X} {P Q : Measure X}
    (hξ : HasLaw ξ P P₀) (hη : HasLaw η Q P₀) :
    ProbabilityTheory.probTvDist P Q ≤ P₀.real {ω | ξ ω ≠ η ω} := by
  have h := ProbabilityTheory.tvDist_le_two_mul_measureReal_ne_of_hasLaw hξ hη
  rw [ProbabilityTheory.probTvDist_def]
  linarith

/-- Exact off-diagonal disagreement identity for Dobrushin's maximal coupling of two probability
measures `P` and `Q`: `(dobrushinCoupling P Q).real (diagonal X)ᶜ = probTvDist P Q`. -/
theorem probTvDist_eq_dobrushinCoupling_compl_diagonal
    {X : Type*} [MeasurableSpace X] [MeasurableEq X]
    (P Q : Measure X) [IsProbabilityMeasure P] [IsProbabilityMeasure Q] :
    ProbabilityTheory.probTvDist P Q =
      (ProbabilityTheory.dobrushinCoupling P Q).real (Set.diagonal X)ᶜ := by
  have h := ProbabilityTheory.two_mul_dobrushinCoupling_real_compl_diagonal (μ := P) (ν := Q)
    (by simp)
  rw [ProbabilityTheory.probTvDist_def]
  linarith

/-- Existence of a coupled pair of random variables `(ξ, η)` defined on a common probability space
with marginals `P` and `Q` attaining `γ.real {ω | ξ ω ≠ η ω} = probTvDist P Q`. -/
theorem exists_hasLaw_measureReal_ne_eq_probTvDist
    {X : Type*} [MeasurableSpace X] [MeasurableEq X]
    (P Q : Measure X) [IsProbabilityMeasure P] [IsProbabilityMeasure Q] :
    let γ := ProbabilityTheory.dobrushinCoupling P Q
    IsProbabilityMeasure γ ∧
      HasLaw Prod.fst P γ ∧
      HasLaw Prod.snd Q γ ∧
      γ.real {z : X × X | z.1 ≠ z.2} = ProbabilityTheory.probTvDist P Q := by
  dsimp only
  have hmax : ProbabilityTheory.IsMaximalCoupling (ProbabilityTheory.dobrushinCoupling P Q) P Q :=
    ProbabilityTheory.isMaximalCoupling_dobrushinCoupling (by simp)
  have hcpl := hmax.isCoupling
  refine ⟨inferInstance, ⟨measurable_fst.aemeasurable, hcpl.measurePreserving_fst.map_eq⟩,
    ⟨measurable_snd.aemeasurable, hcpl.measurePreserving_snd.map_eq⟩, ?_⟩
  have hset : {z : X × X | z.1 ≠ z.2} = (Set.diagonal X)ᶜ := by
    ext ⟨x, y⟩
    simp
  rw [hset, probTvDist_eq_dobrushinCoupling_compl_diagonal P Q]

/-- Exact infimum duality for `[0, 1]`-normalized total variation over bundled probability
couplings `TauCeti.Coupling μ ν`. -/
theorem probTvDist_eq_iInf_coupling
    {X : Type*} [MeasurableSpace X] [MeasurableEq X] (μ ν : ProbabilityMeasure X) :
    ProbabilityTheory.probTvDist μ.toMeasure ν.toMeasure =
      ⨅ γ : TauCeti.Coupling μ ν, (γ.1 : Measure (X × X)).real (Set.diagonal X)ᶜ := by
  rw [ProbabilityTheory.probTvDist_def, ProbabilityTheory.tvDist_eq_two_mul_iInf_coupling μ ν]
  ring

/-- Attainment of the coupling disagreement infimum `probTvDist μ.toMeasure ν.toMeasure` over
`TauCeti.Coupling μ ν`. -/
theorem isLeast_coupling_compl_diagonal_probTvDist
    {X : Type*} [MeasurableSpace X] [MeasurableEq X] (μ ν : ProbabilityMeasure X) :
    IsLeast (Set.range fun γ : TauCeti.Coupling μ ν ↦
      (γ.1 : Measure (X × X)).real (Set.diagonal X)ᶜ)
      (ProbabilityTheory.probTvDist μ.toMeasure ν.toMeasure) := by
  have hleast := ProbabilityTheory.isLeast_dobrushinProbabilityCoupling_real_compl_diagonal μ ν
  have heq : (((ProbabilityTheory.dobrushinProbabilityCoupling μ ν).1 : Measure (X × X)).real
      (Set.diagonal X)ᶜ) = ProbabilityTheory.probTvDist μ.toMeasure ν.toMeasure := by
    rw [ProbabilityTheory.coe_dobrushinProbabilityCoupling,
      probTvDist_eq_dobrushinCoupling_compl_diagonal]
  rwa [heq] at hleast

private lemma probTvDist_le_of_forall_measurableSet
    {E : Type*} [MeasurableSpace E] (μ ν : Measure E)
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] {c : ℝ} (hc : 0 ≤ c)
    (h : ∀ B : Set E, MeasurableSet B → |μ.real B - ν.real B| ≤ c) :
    ProbabilityTheory.probTvDist μ ν ≤ c := by
  rw [ProbabilityTheory.probTvDist_eq_iSup_abs_measureReal_sub]
  refine ciSup_le fun B ↦ ?_
  by_cases hB : MeasurableSet B
  · simpa [ciSup_pos hB] using h B hB
  · simp [hB, hc]

private lemma probTvDist_map_le {E F : Type*} [MeasurableSpace E] [MeasurableSpace F]
    (μ ν : Measure E) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {f : E → F} (hf : Measurable f) :
    ProbabilityTheory.probTvDist (μ.map f) (ν.map f) ≤ ProbabilityTheory.probTvDist μ ν := by
  let _ : IsProbabilityMeasure (μ.map f) :=
    (Measure.isProbabilityMeasure_map_iff hf.aemeasurable).mpr inferInstance
  let _ : IsProbabilityMeasure (ν.map f) :=
    (Measure.isProbabilityMeasure_map_iff hf.aemeasurable).mpr inferInstance
  refine probTvDist_le_of_forall_measurableSet (μ.map f) (ν.map f)
    (ProbabilityTheory.probTvDist_nonneg μ ν) fun B hB ↦ ?_
  rw [Measure.real, Measure.real, Measure.map_apply hf hB, Measure.map_apply hf hB,
    ← Measure.real, ← Measure.real]
  exact ProbabilityTheory.abs_measureReal_sub_le_probTvDist μ ν (hB.preimage hf)

private lemma probTvDist_prod_right_le {A B : Type*} [MeasurableSpace A] [MeasurableSpace B]
    (μ : Measure A) (ν₁ ν₂ : Measure B)
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν₁] [IsProbabilityMeasure ν₂] :
    ProbabilityTheory.probTvDist (μ.prod ν₁) (μ.prod ν₂) ≤ ProbabilityTheory.probTvDist ν₁ ν₂ := by
  refine probTvDist_le_of_forall_measurableSet (μ.prod ν₁) (μ.prod ν₂)
    (ProbabilityTheory.probTvDist_nonneg ν₁ ν₂) fun E hE ↦ ?_
  have hslice_eq (ν : Measure B) [IsProbabilityMeasure ν] :
      (μ.prod ν).real E = ∫ a, ν.real (Prod.mk a ⁻¹' E) ∂μ := by
    rw [Measure.real, Measure.prod_apply hE,
      ← integral_toReal (measurable_measure_prodMk_left hE).aemeasurable
        (Eventually.of_forall fun _ ↦ measure_lt_top ν _)]
    rfl
  have hslice_int (ν : Measure B) [IsProbabilityMeasure ν] :
      Integrable (fun a : A ↦ ν.real (Prod.mk a ⁻¹' E)) μ :=
    Integrable.of_mem_Icc 0 1 (measurable_measure_prodMk_left hE).ennreal_toReal.aemeasurable
      (Eventually.of_forall fun _ ↦
        ⟨measureReal_nonneg, (measureReal_mono (Set.subset_univ _)).trans_eq probReal_univ⟩)
  rw [hslice_eq ν₁, hslice_eq ν₂, ← integral_sub (hslice_int ν₁) (hslice_int ν₂)]
  calc |∫ a, (ν₁.real (Prod.mk a ⁻¹' E) - ν₂.real (Prod.mk a ⁻¹' E)) ∂μ|
      ≤ ∫ a, |ν₁.real (Prod.mk a ⁻¹' E) - ν₂.real (Prod.mk a ⁻¹' E)| ∂μ := by
        simpa [Real.norm_eq_abs] using norm_integral_le_integral_norm
          fun a ↦ ν₁.real (Prod.mk a ⁻¹' E) - ν₂.real (Prod.mk a ⁻¹' E)
    _ ≤ ∫ _a, ProbabilityTheory.probTvDist ν₁ ν₂ ∂μ := by
        refine integral_mono ((hslice_int ν₁).sub (hslice_int ν₂)).abs (integrable_const _)
          fun a ↦ ProbabilityTheory.abs_measureReal_sub_le_probTvDist ν₁ ν₂
            (hE.preimage measurable_prodMk_left)
    _ = ProbabilityTheory.probTvDist ν₁ ν₂ := by simp

private lemma probTvDist_prod_left_le {A B : Type*} [MeasurableSpace A] [MeasurableSpace B]
    (μ₁ μ₂ : Measure A) (ν : Measure B)
    [IsProbabilityMeasure μ₁] [IsProbabilityMeasure μ₂] [IsProbabilityMeasure ν] :
    ProbabilityTheory.probTvDist (μ₁.prod ν) (μ₂.prod ν) ≤ ProbabilityTheory.probTvDist μ₁ μ₂ := by
  have hs1 : μ₁.prod ν = (ν.prod μ₁).map Prod.swap := Measure.prod_swap.symm
  have hs2 : μ₂.prod ν = (ν.prod μ₂).map Prod.swap := Measure.prod_swap.symm
  rw [hs1, hs2]
  exact (probTvDist_map_le (ν.prod μ₁) (ν.prod μ₂) measurable_swap).trans
    (probTvDist_prod_right_le ν μ₁ μ₂)

/-- Product-measure subadditivity of `[0, 1]`-normalized total variation distance on arbitrary
measurable spaces `X : Fin n → Type*`:
`probTvDist (Measure.pi P) (Measure.pi Q) ≤ ∑ i : Fin n, probTvDist (P i) (Q i)`. -/
theorem probTvDist_pi_le_sum.{u} {n : ℕ} {X : Fin n → Type u} [∀ i, MeasurableSpace (X i)]
    (P Q : ∀ i : Fin n, Measure (X i))
    [∀ i, IsProbabilityMeasure (P i)] [∀ i, IsProbabilityMeasure (Q i)] :
    ProbabilityTheory.probTvDist (Measure.pi P) (Measure.pi Q) ≤
      ∑ i : Fin n, ProbabilityTheory.probTvDist (P i) (Q i) := by
  suffices ∀ (m : ℕ) {Y : Fin m → Type u} [∀ i, MeasurableSpace (Y i)]
      (R S : ∀ i : Fin m, Measure (Y i))
      [∀ i, IsProbabilityMeasure (R i)] [∀ i, IsProbabilityMeasure (S i)],
      ProbabilityTheory.probTvDist (Measure.pi R) (Measure.pi S) ≤
        ∑ i : Fin m, ProbabilityTheory.probTvDist (R i) (S i) from this n P Q
  intro m
  induction m with
  | zero =>
    intro Y _ R S _ _
    simp only [Finset.univ_eq_empty, Finset.sum_empty]
    refine probTvDist_le_of_forall_measurableSet (Measure.pi R) (Measure.pi S) le_rfl fun B _ ↦ ?_
    let _ : Unique (∀ i : Fin 0, Y i) := inferInstance
    by_cases hd : (default : ∀ i : Fin 0, Y i) ∈ B
    · have hB : B = Set.univ :=
        Set.eq_univ_of_forall fun x ↦ Subsingleton.elim default x ▸ hd
      rw [hB]
      simp
    · have hB : B = ∅ :=
        Set.eq_empty_of_forall_notMem fun x hx ↦ hd (Subsingleton.elim x default ▸ hx)
      rw [hB]
      simp
  | succ k ih =>
    intro Y _ R S _ _
    have hpiR : IsProbabilityMeasure (Measure.pi fun j : Fin k ↦ R j.succ) :=
      Measure.pi.instIsProbabilityMeasure _
    have hpiS : IsProbabilityMeasure (Measure.pi fun j : Fin k ↦ S j.succ) :=
      Measure.pi.instIsProbabilityMeasure _
    have hRR : IsProbabilityMeasure ((R 0).prod (Measure.pi fun j : Fin k ↦ R j.succ)) :=
      @Measure.prod.instIsProbabilityMeasure _ _ _ _ (R 0) _ inferInstance hpiR
    have hRS : IsProbabilityMeasure ((R 0).prod (Measure.pi fun j : Fin k ↦ S j.succ)) :=
      @Measure.prod.instIsProbabilityMeasure _ _ _ _ (R 0) _ inferInstance hpiS
    have hSS : IsProbabilityMeasure ((S 0).prod (Measure.pi fun j : Fin k ↦ S j.succ)) :=
      @Measure.prod.instIsProbabilityMeasure _ _ _ _ (S 0) _ inferInstance hpiS
    let e := MeasurableEquiv.piFinSuccAbove Y 0
    let M : Measure (∀ i : Fin (k + 1), Y i) :=
      ((R 0).prod (Measure.pi fun j : Fin k ↦ S j.succ)).map e.symm
    have hM : IsProbabilityMeasure M :=
      (Measure.isProbabilityMeasure_map_iff e.symm.measurable.aemeasurable).mpr hRS
    have hR_eq : Measure.pi R = ((R 0).prod (Measure.pi fun j : Fin k ↦ R j.succ)).map e.symm :=
      (measurePreserving_piFinSuccAbove R 0).symm.map_eq.symm
    have hS_eq : Measure.pi S = ((S 0).prod (Measure.pi fun j : Fin k ↦ S j.succ)).map e.symm :=
      (measurePreserving_piFinSuccAbove S 0).symm.map_eq.symm
    have h1 : ProbabilityTheory.probTvDist (Measure.pi R) M ≤
        ProbabilityTheory.probTvDist
          (Measure.pi fun j : Fin k ↦ R j.succ) (Measure.pi fun j : Fin k ↦ S j.succ) := by
      rw [hR_eq]
      exact (@probTvDist_map_le _ _ _ _ _ _ hRR hRS _ e.symm.measurable).trans
        (@probTvDist_prod_right_le _ _ _ _ (R 0) _ _ inferInstance hpiR hpiS)
    have h2 : ProbabilityTheory.probTvDist M (Measure.pi S) ≤
        ProbabilityTheory.probTvDist (R 0) (S 0) := by
      rw [hS_eq]
      exact (@probTvDist_map_le _ _ _ _ _ _ hRS hSS _ e.symm.measurable).trans
        (@probTvDist_prod_left_le _ _ _ _ (R 0) (S 0) _ inferInstance inferInstance hpiS)
    calc ProbabilityTheory.probTvDist (Measure.pi R) (Measure.pi S)
        ≤ ProbabilityTheory.probTvDist (Measure.pi R) M +
            ProbabilityTheory.probTvDist M (Measure.pi S) :=
          @ProbabilityTheory.probTvDist_triangle _ _ (Measure.pi R) M (Measure.pi S)
            ⟨hM.measure_univ.trans_lt ENNReal.one_lt_top⟩
      _ ≤ ProbabilityTheory.probTvDist
            (Measure.pi fun j : Fin k ↦ R j.succ) (Measure.pi fun j : Fin k ↦ S j.succ) +
            ProbabilityTheory.probTvDist (R 0) (S 0) := add_le_add h1 h2
      _ ≤ (∑ j : Fin k, ProbabilityTheory.probTvDist (R j.succ) (S j.succ)) +
            ProbabilityTheory.probTvDist (R 0) (S 0) :=
          add_le_add (ih (fun j ↦ R j.succ) (fun j ↦ S j.succ)) le_rfl
      _ = ∑ i : Fin (k + 1), ProbabilityTheory.probTvDist (R i) (S i) := by
          rw [Fin.sum_univ_succ, add_comm]

/-- I.i.d. product-measure total-variation subadditivity on an arbitrary measurable space `X`:
`probTvDist (P^n) (Q^n) ≤ n * probTvDist P Q`. -/
theorem probTvDist_pi_const_le_mul {X : Type*} [MeasurableSpace X]
    (P Q : Measure X) [IsProbabilityMeasure P] [IsProbabilityMeasure Q] (n : ℕ) :
    ProbabilityTheory.probTvDist (Measure.pi fun _ : Fin n ↦ P) (Measure.pi fun _ : Fin n ↦ Q) ≤
      (n : ℝ) * ProbabilityTheory.probTvDist P Q := by
  simpa using probTvDist_pi_le_sum (fun _ : Fin n ↦ P) (fun _ : Fin n ↦ Q)

/-! ### Section 5: Discrete Grid Coordinate-Sum Antichain Width Lower Bound -/

/-- For every dimension `d ≥ 1` and grid resolution `q ≥ 1`, the finite poset `Fin d → Fin q`
with the coordinatewise partial order admits a nonempty antichain `W` of cardinality at least
`q ^ (d - 1) / d`. -/
theorem exists_antichain_grid_card_ge {d q : ℕ} (hd : 1 ≤ d) (hq : 1 ≤ q) :
    ∃ W : Finset (Fin d → Fin q),
      IsAntichain (· ≤ ·) (W : Set (Fin d → Fin q)) ∧
      1 ≤ W.card ∧
      ((q : ℝ) ^ (d - 1)) / (d : ℝ) ≤ (W.card : ℝ) := by
  let coordSum : (Fin d → Fin q) → ℕ := fun v ↦ ∑ j : Fin d, (v j).val
  let fiber : ℕ → Finset (Fin d → Fin q) := fun s ↦ Finset.univ.filter fun v ↦ coordSum v = s
  let S_idx : Finset ℕ := Finset.range (d * (q - 1) + 1)
  have hS_ne : S_idx.Nonempty := ⟨0, Finset.mem_range.mpr (Nat.succ_pos _)⟩
  obtain ⟨s₀, hs₀_mem, hs₀_max⟩ := S_idx.exists_max_image (fun s ↦ (fiber s).card) hS_ne
  have hcoord_mem : ∀ v : Fin d → Fin q, coordSum v ∈ S_idx := fun v ↦ by
    rw [Finset.mem_range, Nat.lt_succ_iff]
    have hle : ∑ j : Fin d, (v j).val ≤ ∑ _j : Fin d, (q - 1) :=
      Finset.sum_le_sum fun j _ ↦ Nat.le_sub_one_of_lt (v j).isLt
    simpa using hle
  have hsum_cards : ∑ s ∈ S_idx, (fiber s).card = q ^ d := by
    have hbi : S_idx.biUnion fiber = Finset.univ := by
      ext v
      simp only [Finset.mem_biUnion, Finset.mem_univ, iff_true]
      exact ⟨coordSum v, hcoord_mem v, Finset.mem_filter.mpr ⟨Finset.mem_univ v, rfl⟩⟩
    have hdisj : (S_idx : Set ℕ).PairwiseDisjoint fiber := fun a _ b _ hab ↦
      Finset.disjoint_left.mpr fun v hva hvb ↦
        hab ((Finset.mem_filter.mp hva).2.symm.trans (Finset.mem_filter.mp hvb).2)
    have hc := Finset.card_biUnion hdisj
    rw [hbi, Finset.card_univ, Fintype.card_pi, Finset.prod_const, Finset.card_univ,
      Fintype.card_fin] at hc
    simpa using hc.symm
  have hqd_le : q ^ d ≤ (d * (q - 1) + 1) * (fiber s₀).card := by
    calc q ^ d = ∑ s ∈ S_idx, (fiber s).card := hsum_cards.symm
      _ ≤ ∑ _s ∈ S_idx, (fiber s₀).card := Finset.sum_le_sum fun s hs ↦ hs₀_max s hs
      _ = (d * (q - 1) + 1) * (fiber s₀).card := by simp [S_idx]
  have hcard_pos : 1 ≤ (fiber s₀).card := by
    have hqd_pos : 1 ≤ q ^ d := Nat.one_le_pow d q hq
    by_contra h0
    have hcz : (fiber s₀).card = 0 := by omega
    rw [hcz, mul_zero] at hqd_le
    omega
  have hanti : IsAntichain (· ≤ ·) (fiber s₀ : Set (Fin d → Fin q)) := by
    intro u hu v hv huv hle
    have hu_sum : ∑ j : Fin d, (u j).val = s₀ := (Finset.mem_filter.mp hu).2
    have hv_sum : ∑ j : Fin d, (v j).val = s₀ := (Finset.mem_filter.mp hv).2
    have hcoord_le : ∀ j ∈ (Finset.univ : Finset (Fin d)), (u j).val ≤ (v j).val :=
      fun j _ ↦ hle j
    have hall_eq := (Finset.sum_eq_sum_iff_of_le hcoord_le).mp (hu_sum.trans hv_sum.symm)
    exact huv (funext fun j ↦ Fin.ext (hall_eq j (Finset.mem_univ j)))
  refine ⟨fiber s₀, hanti, hcard_pos, ?_⟩
  have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd
  rw [div_le_iff₀ hd_pos]
  rcases eq_or_lt_of_le hq with rfl | hq2
  · simp only [Nat.cast_one, one_pow]
    have h1 : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
    have h2 : (1 : ℝ) ≤ ((fiber s₀).card : ℝ) := by exact_mod_cast hcard_pos
    nlinarith
  · have hcoef_le : d * (q - 1) + 1 ≤ d * q := by
      have hmul : d * (q - 1) + d = d * q := by
        calc d * (q - 1) + d = d * (q - 1 + 1) := by ring
          _ = d * q := by rw [Nat.sub_add_cancel hq]
      omega
    have hnat_bound : q ^ (d - 1) * q ≤ (fiber s₀).card * d * q := by
      calc q ^ (d - 1) * q = q ^ (d - 1 + 1) := (pow_succ q (d - 1)).symm
        _ = q ^ d := by rw [Nat.sub_add_cancel hd]
        _ ≤ (d * (q - 1) + 1) * (fiber s₀).card := hqd_le
        _ ≤ (d * q) * (fiber s₀).card := Nat.mul_le_mul_right _ hcoef_le
        _ = (fiber s₀).card * d * q := by ring
    have hnat_le : q ^ (d - 1) ≤ (fiber s₀).card * d :=
      Nat.le_of_mul_le_mul_right hnat_bound (Nat.zero_lt_of_lt hq2)
    exact_mod_cast hnat_le

end Papers.arxiv_2305_04852
