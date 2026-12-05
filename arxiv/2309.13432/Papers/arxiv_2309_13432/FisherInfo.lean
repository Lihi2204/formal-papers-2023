module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Aojun Li, Keying Ye, Min Wang, "Objective
   Bayesian analysis for the generalized exponential distribution", arXiv:2309.13432 (v1),
   https://arxiv.org/abs/2309.13432. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.InformationTheory.FisherInformation.Multivariate.Basic
public import Mathlib.Data.Matrix.Basic
public import Papers.arxiv_2309_13432.Basic
public import TauCeti.Analysis.SpecialFunctions.Gamma.Real

import PaperLib.Analysis.SpecialFunctions.BetaLogarithm
import PaperLib.Analysis.SpecialFunctions.Polygamma
import PaperLib.InformationTheory.FisherInformation.Score.Tensorization
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Function.JacobianOneDim
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import TauCeti.Probability.Density

/-!
# Fisher Information Matrix Derivation for the Generalized Exponential Distribution

Derives $I(\alpha, \lambda)$ for $\mathrm{GE}(\alpha, \lambda)$ from Section 2 of Li, Ye, and
Wang (`arXiv:2309.13432v1`) under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`): `geFisherLambdaScale`, `geFisherInfoMatrix`, `geScoreAlpha`, `geScoreLambda`,
`geScoreAlphaLp`, `geScoreLambdaLp`, `geScoreOp`, `hasLinearScoreOpAt_geMeasure`,
`integral_geScoreAlpha_eq_zero`, `integral_geScoreLambda_eq_zero`, `fisherMatrix_geScoreOp_eq`,
`geSampleMeasure`, `geSampleScoreOp`, `hasLinearScoreOpAt_geSampleMeasure`,
`fisherMatrix_geSampleScoreOp_eq`, `posDef_geFisherInfoMatrix`,
`indepJeffreysPrior_prop_sqrt_diag`.

Source: `Version_1.tex`.
Source discrepancies: None.
-/

public section
noncomputable section
namespace Papers.arxiv_2309_13432

open Filter MeasureTheory ProbabilityTheory Real Set
open scoped BigOperators ENNReal NNReal Topology InnerProductSpace Matrix

/-! ### Section 1: Closed-form Fisher information matrix for GE -/

/-- The $(2, 2)$-entry scale factor in the Fisher information matrix of
$\mathrm{GE}(\alpha, \lambda)$. -/
def geFisherLambdaScale (α : ℝ) : ℝ :=
  let C := eulerMascheroniConstant; let ψ := digamma α; let ψ' := deriv digamma α
  1 + α * (π ^ 2 - 6 * ψ' - 12 * C - 12 * ψ + 6 * C ^ 2 + 12 * C * ψ + 6 * ψ ^ 2) /
    (6 * (α - 2))
theorem geFisherLambdaScale_def (α : ℝ) : geFisherLambdaScale α = 1 + α * (π ^ 2 -
    6 * deriv digamma α - 12 * eulerMascheroniConstant - 12 * digamma α + 6 *
    eulerMascheroniConstant ^ 2 + 12 * eulerMascheroniConstant * digamma α + 6 * digamma α ^ 2) /
    (6 * (α - 2)) := (rfl)
@[simp, grind =] theorem geFisherLambdaScale_one : geFisherLambdaScale 1 = 1 := by
  rw [geFisherLambdaScale_def, digamma_one, ← polygamma_one, polygamma_one_one]; ring

/-- Fisher information matrix $I(\alpha, \lambda)$ for a sample of size $n$ from
$\mathrm{GE}(\alpha, \lambda)$. -/
def geFisherInfoMatrix (n : ℕ) (α lam : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j : Fin 2 ↦ match i, j with
    | 0, 0 => (n : ℝ) / α ^ 2
    | 0, 1 | 1, 0 => (n : ℝ) * (digamma 2 - digamma (α + 1)) / (lam * (α - 1))
    | 1, 1 => (n : ℝ) / lam ^ 2 * geFisherLambdaScale α
theorem geFisherInfoMatrix_def (n : ℕ) (α lam : ℝ) : geFisherInfoMatrix n α lam =
    Matrix.of fun i j : Fin 2 ↦ match i, j with
      | 0, 0 => (n : ℝ) / α ^ 2
      | 0, 1 | 1, 0 => (n : ℝ) * (digamma 2 - digamma (α + 1)) / (lam * (α - 1))
      | 1, 1 => (n : ℝ) / lam ^ 2 * geFisherLambdaScale α := (rfl)
@[simp, grind =] theorem geFisherInfoMatrix_zero_zero (n : ℕ) (α lam : ℝ) :
    geFisherInfoMatrix n α lam 0 0 = (n : ℝ) / α ^ 2 := (rfl)
@[simp, grind =] theorem geFisherInfoMatrix_zero_one (n : ℕ) (α lam : ℝ) : geFisherInfoMatrix
    n α lam 0 1 = (n : ℝ) * (digamma 2 - digamma (α + 1)) / (lam * (α - 1)) := (rfl)
@[simp, grind =] theorem geFisherInfoMatrix_one_zero (n : ℕ) (α lam : ℝ) : geFisherInfoMatrix
    n α lam 1 0 = (n : ℝ) * (digamma 2 - digamma (α + 1)) / (lam * (α - 1)) := (rfl)
@[simp, grind =] theorem geFisherInfoMatrix_one_one (n : ℕ) (α lam : ℝ) :
    geFisherInfoMatrix n α lam 1 1 = (n : ℝ) / lam ^ 2 * geFisherLambdaScale α := (rfl)
theorem isSymm_geFisherInfoMatrix (n : ℕ) (α lam : ℝ) : (geFisherInfoMatrix n α lam).IsSymm := by
  ext i j; fin_cases i <;> fin_cases j <;> simp
theorem sqrt_geFisherInfoMatrix_zero_zero (n : ℕ) {α : ℝ} (hα : 0 < α) (lam : ℝ) :
    sqrt (geFisherInfoMatrix n α lam 0 0) = sqrt (n : ℝ) / α := by
  rw [geFisherInfoMatrix_zero_zero, sqrt_div (Nat.cast_nonneg n), sqrt_sq hα.le]
theorem sqrt_geFisherInfoMatrix_one_one (n : ℕ) (α : ℝ) {lam : ℝ} (hlam : 0 < lam) :
    sqrt (geFisherInfoMatrix n α lam 1 1) = sqrt ((n : ℝ) * geFisherLambdaScale α) / lam := by
  rw [geFisherInfoMatrix_one_one, div_mul_eq_mul_div, sqrt_div' _ (sq_nonneg lam),
    sqrt_sq hlam.le]

/-! ### Section 2: GE score functions, change of variables, $L^2$ membership, and zero mean -/

/-- Pointwise $\alpha$-score $\partial_\alpha \ln f(x; \alpha, \lambda)$ for $x > 0$ ($0$ on
$x \le 0$). -/
def geScoreAlpha (α lam x : ℝ) : ℝ := if 0 < x then 1 / α + log (1 - exp (-lam * x)) else 0
theorem geScoreAlpha_def (α lam x : ℝ) :
    geScoreAlpha α lam x = if 0 < x then 1 / α + log (1 - exp (-lam * x)) else 0 := (rfl)
@[simp, grind =] theorem geScoreAlpha_of_pos {α lam x : ℝ} (hx : 0 < x) :
    geScoreAlpha α lam x = 1 / α + log (1 - exp (-lam * x)) := by simp [geScoreAlpha_def, hx]
@[simp, grind =] theorem geScoreAlpha_of_nonpos {α lam x : ℝ} (hx : x ≤ 0) :
    geScoreAlpha α lam x = 0 := by simp [geScoreAlpha_def, not_lt.mpr hx]
@[fun_prop] theorem measurable_geScoreAlpha (α lam : ℝ) : Measurable (geScoreAlpha α lam) :=
  funext (geScoreAlpha_def α lam) ▸
    Measurable.ite measurableSet_Ioi (by fun_prop) measurable_const

/-- Pointwise $\lambda$-score $\partial_\lambda \ln f(x; \alpha, \lambda)$ for $x > 0$ ($0$ on
$x \le 0$). -/
def geScoreLambda (α lam x : ℝ) : ℝ :=
  if 0 < x then 1 / lam + (α - 1) * x * exp (-lam * x) / (1 - exp (-lam * x)) - x else 0
theorem geScoreLambda_def (α lam x : ℝ) : geScoreLambda α lam x = if 0 < x then
    1 / lam + (α - 1) * x * exp (-lam * x) / (1 - exp (-lam * x)) - x else 0 := (rfl)
@[simp, grind =] theorem geScoreLambda_of_pos {α lam x : ℝ} (hx : 0 < x) : geScoreLambda α lam x =
    1 / lam + (α - 1) * x * exp (-lam * x) / (1 - exp (-lam * x)) - x := by
  simp [geScoreLambda_def, hx]
@[simp, grind =] theorem geScoreLambda_of_nonpos {α lam x : ℝ} (hx : x ≤ 0) :
    geScoreLambda α lam x = 0 := by simp [geScoreLambda_def, not_lt.mpr hx]
@[fun_prop] theorem measurable_geScoreLambda (α lam : ℝ) : Measurable (geScoreLambda α lam) :=
  funext (geScoreLambda_def α lam) ▸
    Measurable.ite measurableSet_Ioi (by fun_prop) measurable_const

private lemma withDensity_gePDFReal (α lam : ℝ) :
    geMeasure α lam = volume.withDensity (fun x ↦ ENNReal.ofReal (gePDFReal α lam x)) :=
  geMeasure_def α lam ▸ congrArg _ (funext (gePDF_def α lam))
private lemma hasDerivAt_one_sub_exp_neg_mul (lam x : ℝ) :
    HasDerivAt (fun y : ℝ ↦ 1 - exp (-lam * y)) (lam * exp (-lam * x)) x :=
  (((hasDerivAt_id x).const_mul (-lam)).exp.const_sub 1).congr_deriv (by dsimp; ring)
private lemma image_one_sub_exp_neg_mul_Ioi {lam : ℝ} (hlam : 0 < lam) :
    (fun x : ℝ ↦ 1 - exp (-lam * x)) '' Ioi 0 = Ioo 0 1 := by
  ext t; refine ⟨fun ⟨x, hx, h⟩ ↦ h ▸ ⟨one_sub_exp_neg_mul_pos hlam hx,
    one_sub_exp_neg_mul_lt_one lam x⟩, fun ⟨ht0, ht1⟩ ↦ ?_⟩
  have h1t : 0 < 1 - t := sub_pos.mpr ht1
  refine ⟨-log (1 - t) / lam, div_pos (neg_pos.mpr (log_neg h1t (by linarith))) hlam, ?_⟩
  dsimp; rw [show -lam * (-log (1 - t) / lam) = log (1 - t) by field_simp [hlam.ne'],
    exp_log h1t]; ring
private lemma injOn_one_sub_exp_neg_mul_Ioi {lam : ℝ} (hlam : 0 < lam) :
    InjOn (fun x : ℝ ↦ 1 - exp (-lam * x)) (Ioi 0) := fun _ _ _ _ h ↦
  mul_left_cancel₀ (neg_ne_zero.mpr hlam.ne') (exp_injective (by linarith))
private lemma neg_log_one_sub_one_sub_exp_div {lam : ℝ} (hlam : lam ≠ 0) (x : ℝ) :
    -log (1 - (1 - exp (-lam * x))) / lam = x := by
  rw [show 1 - (1 - exp (-lam * x)) = exp (-lam * x) by ring, log_exp]; field_simp [hlam]

/-- Change-of-variables bridge for Bochner integrals under `geMeasure α lam`. -/
theorem integral_geMeasure_eq_integral_Ioo {α lam : ℝ} (hα : 0 < α) (hlam : 0 < lam)
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] (g : ℝ → F) :
    ∫ x, g x ∂(geMeasure α lam) =
      ∫ t in Ioo (0 : ℝ) 1, (α * t ^ (α - 1)) • g (-log (1 - t) / lam) := by
  rw [withDensity_gePDFReal, TauCeti.Probability.integral_withDensity_ofReal
      (measurable_gePDFReal α lam).aemeasurable (ae_of_all _ (gePDFReal_nonneg hα hlam)),
    ← setIntegral_eq_integral_of_forall_compl_eq_zero (s := Ioi (0 : ℝ))
      fun x hx ↦ by rw [gePDFReal_of_nonpos (not_lt.mp hx), zero_smul],
    ← image_one_sub_exp_neg_mul_Ioi hlam, integral_image_eq_integral_abs_deriv_smul (F := F)
      measurableSet_Ioi (fun x _ ↦ (hasDerivAt_one_sub_exp_neg_mul lam x).hasDerivWithinAt)
      (injOn_one_sub_exp_neg_mul_Ioi hlam)]
  exact setIntegral_congr_fun measurableSet_Ioi fun x hx ↦ by
    rw [abs_of_pos (mul_pos hlam (exp_pos _)), smul_smul, gePDFReal_of_pos hx,
      neg_log_one_sub_one_sub_exp_div hlam.ne' x]; congr 1; ring

/-- `ℝ≥0∞`-valued change-of-variables bridge for Lebesgue integrals under `geMeasure α lam`. -/
theorem lintegral_geMeasure_eq_lintegral_Ioo {α lam : ℝ} (hα : 0 < α) (hlam : 0 < lam)
    (g : ℝ → ℝ≥0∞) : ∫⁻ x, g x ∂(geMeasure α lam) =
      ∫⁻ t in Ioo (0 : ℝ) 1, ENNReal.ofReal (α * t ^ (α - 1)) * g (-log (1 - t) / lam) := by
  rw [geMeasure_def, lintegral_withDensity_eq_lintegral_mul_non_measurable₀ volume
      (measurable_gePDF α lam).aemeasurable (ae_of_all _ fun x ↦ gePDF_def α lam x ▸
        ENNReal.ofReal_lt_top), ← lintegral_add_compl _ measurableSet_Ioi, compl_Ioi,
    (setLIntegral_congr_fun measurableSet_Iic fun x (hx : x ≤ 0) ↦ by
      simp [Pi.mul_apply, gePDF_of_nonpos hx]).trans lintegral_zero, add_zero,
    ← image_one_sub_exp_neg_mul_Ioi hlam, lintegral_image_eq_lintegral_abs_deriv_mul
      measurableSet_Ioi (fun x _ ↦ (hasDerivAt_one_sub_exp_neg_mul lam x).hasDerivWithinAt)
      (injOn_one_sub_exp_neg_mul_Ioi hlam)]
  refine setLIntegral_congr_fun measurableSet_Ioi fun x hx ↦ ?_
  dsimp [Pi.mul_apply]; rw [abs_of_pos (mul_pos hlam (exp_pos _)), gePDF_def,
    gePDFReal_of_pos hx, neg_log_one_sub_one_sub_exp_div hlam.ne' x, ← mul_assoc,
    mul_comm (ENNReal.ofReal (lam * exp (-lam * x))), ← ENNReal.ofReal_mul
      (mul_nonneg hα.le (rpow_nonneg (one_sub_exp_neg_mul_pos hlam hx).le _))]
  congr 2; ring

private lemma integrable_geMeasure_iff_Ioo {α lam : ℝ} (hα : 0 < α) (hlam : 0 < lam)
    {g : ℝ → ℝ} : Integrable g (geMeasure α lam) ↔
      IntegrableOn (fun t : ℝ ↦ (α * t ^ (α - 1)) * g (-log (1 - t) / lam)) (Ioo 0 1) := by
  rw [withDensity_gePDFReal, TauCeti.Probability.integrable_withDensity_ofReal_iff
      (measurable_gePDFReal α lam).aemeasurable (ae_of_all _ (gePDFReal_nonneg hα hlam)),
    show (fun x ↦ gePDFReal α lam x • g x) = (Ioi (0 : ℝ)).indicator
      (fun x ↦ gePDFReal α lam x • g x) from funext fun x ↦ by
        by_cases hx : 0 < x <;> [simp [hx]; simp [hx, gePDFReal_of_nonpos (not_lt.mp hx)]],
    integrable_indicator_iff measurableSet_Ioi, ← image_one_sub_exp_neg_mul_Ioi hlam,
    integrableOn_image_iff_integrableOn_abs_deriv_smul (F := ℝ) measurableSet_Ioi
      (fun x _ ↦ (hasDerivAt_one_sub_exp_neg_mul lam x).hasDerivWithinAt)
      (injOn_one_sub_exp_neg_mul_Ioi hlam)]
  exact integrableOn_congr_fun (fun x hx ↦ by
    rw [abs_of_pos (mul_pos hlam (exp_pos _)), smul_eq_mul, smul_eq_mul, gePDFReal_of_pos hx,
      neg_log_one_sub_one_sub_exp_div hlam.ne' x]; ring) measurableSet_Ioi
private lemma neg_log_le_inv_mul_rpow_neg {w r : ℝ} (hw : 0 < w) (hr : 0 < r) :
    -log w ≤ r⁻¹ * w ^ (-r) := by
  have : r * (-log w) ≤ w ^ (-r) := by
    rw [rpow_def_of_pos hw, show log w * -r = r * (-log w) by ring]
    linarith [add_one_le_exp (r * (-log w))]
  exact (by field_simp [hr.ne'] : -log w = r⁻¹ * (r * (-log w))).trans_le (by gcongr)
private lemma geScoreAlpha_comp_exp_sub {α lam t : ℝ} (hlam : 0 < lam) (ht : t ∈ Ioo (0 : ℝ) 1) :
    geScoreAlpha α lam (-log (1 - t) / lam) = 1 / α + log t := by
  have h1t : 0 < 1 - t := sub_pos.mpr ht.2
  rw [geScoreAlpha_of_pos (div_pos (neg_pos.mpr (log_neg h1t (by linarith [ht.1]))) hlam),
    show -lam * (-log (1 - t) / lam) = log (1 - t) by field_simp [hlam.ne'], exp_log h1t,
    sub_sub_cancel]

/-- For $\alpha > 0$ and $\lambda > 0$, `geScoreAlpha α lam` belongs to
$L^2(\mathrm{GE}(\alpha, \lambda))$. -/
theorem memLp_geScoreAlpha {α lam : ℝ} (hα : 0 < α) (hlam : 0 < lam) :
    MemLp (geScoreAlpha α lam) 2 (geMeasure α lam) := by
  rw [memLp_two_iff_integrable_sq (measurable_geScoreAlpha α lam).aestronglyMeasurable,
    integrable_geMeasure_iff_Ioo hα hlam]
  refine (((intervalIntegral.integrableOn_Ioo_rpow_iff zero_lt_one).mpr
    (by linarith : -1 < α / 2 - 1)).const_mul (25 / α)).mono'
    (Measurable.aestronglyMeasurable (by fun_prop)) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
  have htm : 0 ≤ α * t ^ (α - 1) := mul_nonneg hα.le (rpow_nonneg ht.1.le _)
  have hlog : -log t ≤ (4 / α) * t ^ (-(α / 4)) := by
    simpa only [show (α / 4)⁻¹ = 4 / α by field_simp [hα.ne']] using
      neg_log_le_inv_mul_rpow_neg ht.1 (by positivity : 0 < α / 4)
  have h1r := one_le_rpow_of_pos_of_le_one_of_nonpos ht.1 ht.2.le (by linarith : -(α / 4) ≤ 0)
  have hsq : (1 / α + log t) ^ 2 ≤ ((5 / α) * t ^ (-(α / 4))) ^ 2 := by
    rw [← sq_abs (1 / α + log t)]; gcongr; refine (abs_add_le _ _).trans ?_
    rw [abs_of_pos (one_div_pos.mpr hα), abs_of_neg (log_neg ht.1 ht.2)]
    linarith [le_mul_of_one_le_right (by positivity : 0 ≤ 1 / α) h1r,
      show (5 / α) * t ^ (-(α / 4)) = (1 / α + 4 / α) * t ^ (-(α / 4)) by ring]
  rw [geScoreAlpha_comp_exp_sub hlam ht, Real.norm_of_nonneg (mul_nonneg htm (sq_nonneg _))]
  refine (mul_le_mul_of_nonneg_left hsq htm).trans_eq ?_
  rw [mul_pow, ← rpow_natCast (t ^ (-(α / 4))) 2, ← rpow_mul ht.1.le, mul_assoc,
    mul_left_comm (t ^ (α - 1)), ← rpow_add ht.1, show α - 1 + -(α / 4) * (2 : ℕ) = α / 2 - 1
      by ring]; field_simp [hα.ne']; ring

private noncomputable def geScoreLambdaReduced (α t : ℝ) : ℝ :=
  1 + log (1 - t) - (α - 1) * ((1 - t) * log (1 - t) / t)
private lemma geScoreLambda_comp_exp_sub {α lam t : ℝ} (hlam : 0 < lam) (ht : t ∈ Ioo (0 : ℝ) 1) :
    geScoreLambda α lam (-log (1 - t) / lam) = (1 / lam) * geScoreLambdaReduced α t := by
  have h1t : 0 < 1 - t := sub_pos.mpr ht.2
  rw [geScoreLambda_of_pos (div_pos (neg_pos.mpr (log_neg h1t (by linarith [ht.1]))) hlam),
    show -lam * (-log (1 - t) / lam) = log (1 - t) by field_simp [hlam.ne'], exp_log h1t]
  dsimp [geScoreLambdaReduced]; field_simp [hlam.ne', ht.1.ne']; ring

/-- For $\alpha > 0$ and $\lambda > 0$, `geScoreLambda α lam` belongs to
$L^2(\mathrm{GE}(\alpha, \lambda))$. -/
theorem memLp_geScoreLambda {α lam : ℝ} (hα : 0 < α) (hlam : 0 < lam) :
    MemLp (geScoreLambda α lam) 2 (geMeasure α lam) := by
  rw [memLp_two_iff_integrable_sq (measurable_geScoreLambda α lam).aestronglyMeasurable,
    integrable_geMeasure_iff_Ioo hα hlam]
  refine (((((intervalIntegral.integrableOn_Ioo_rpow_iff zero_lt_one).mpr
    (by linarith : -1 < α - 1)).add (Real.integrableOn_rpow_sub_one_mul_sq_log_one_sub hα)).add
    ((Real.integrableOn_rpow_sub_three_mul_one_sub_mul_sq_log_one_sub hα).const_mul
      ((α - 1) ^ 2))).const_mul (α * (3 / lam ^ 2))).mono'
    (Measurable.aestronglyMeasurable (by fun_prop)) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
  have := rpow_nonneg ht.1.le (α - 1); have := rpow_nonneg ht.1.le (α - 3)
  have h1t_sq : (1 - t) ^ 2 ≤ 1 - t := by nlinarith [ht.1, ht.2]
  have hpow : t ^ (α - 1) / t ^ (2 : ℕ) = t ^ (α - 3) := by
    rw [← rpow_natCast t 2, ← rpow_sub ht.1]; congr 1; ring
  set u := log (1 - t); set w := (α - 1) * ((1 - t) * u / t)
  rw [geScoreLambda_comp_exp_sub hlam ht, Real.norm_of_nonneg (by positivity)]
  refine (show (α * t ^ (α - 1)) * ((1 / lam) * geScoreLambdaReduced α t) ^ 2 ≤ (α * (3 /
      lam ^ 2)) * (t ^ (α - 1) + t ^ (α - 1) * u ^ 2 + (α - 1) ^ 2 * (t ^ (α - 3) * (1 - t) ^ 2
      * u ^ 2)) from ?_).trans (by dsimp [Pi.add_apply, u]; gcongr)
  rw [show (α * t ^ (α - 1)) * ((1 / lam) * geScoreLambdaReduced α t) ^ 2 = (α / lam ^ 2 *
      t ^ (α - 1)) * (geScoreLambdaReduced α t) ^ 2 by ring, show (α * (3 / lam ^ 2)) *
      (t ^ (α - 1) + t ^ (α - 1) * u ^ 2 + (α - 1) ^ 2 * (t ^ (α - 3) * (1 - t) ^ 2 * u ^ 2)) =
      (α / lam ^ 2 * t ^ (α - 1)) * (3 * (1 + u ^ 2 + w ^ 2)) by dsimp [w]; rw [← hpow]; ring]
  exact mul_le_mul_of_nonneg_left (by
    dsimp [geScoreLambdaReduced]; nlinarith [sq_nonneg (1 - u), sq_nonneg (1 + w),
      sq_nonneg (u + w)]) (by positivity)

/-- Element of $L^2(\mathrm{GE}(\alpha, \lambda))$ representing `geScoreAlpha α lam`. -/
def geScoreAlphaLp (α lam : ℝ) : Lp ℝ 2 (geMeasure α lam) := by
  classical exact if h : 0 < α ∧ 0 < lam then
    (memLp_geScoreAlpha h.1 h.2).toLp (geScoreAlpha α lam) else 0
/-- Element of $L^2(\mathrm{GE}(\alpha, \lambda))$ representing `geScoreLambda α lam`. -/
def geScoreLambdaLp (α lam : ℝ) : Lp ℝ 2 (geMeasure α lam) := by
  classical exact if h : 0 < α ∧ 0 < lam then
    (memLp_geScoreLambda h.1 h.2).toLp (geScoreLambda α lam) else 0
theorem geScoreAlphaLp_eq_toLp {α lam : ℝ} (hα : 0 < α) (hlam : 0 < lam) :
    geScoreAlphaLp α lam = (memLp_geScoreAlpha hα hlam).toLp (geScoreAlpha α lam) := by
  classical exact dite_eq_left_of_eq_true (eq_true ⟨hα, hlam⟩)
theorem geScoreLambdaLp_eq_toLp {α lam : ℝ} (hα : 0 < α) (hlam : 0 < lam) :
    geScoreLambdaLp α lam = (memLp_geScoreLambda hα hlam).toLp (geScoreLambda α lam) := by
  classical exact dite_eq_left_of_eq_true (eq_true ⟨hα, hlam⟩)
theorem coeFn_geScoreAlphaLp {α lam : ℝ} (hα : 0 < α) (hlam : 0 < lam) :
    (geScoreAlphaLp α lam : ℝ → ℝ) =ᵐ[geMeasure α lam] geScoreAlpha α lam :=
  (geScoreAlphaLp_eq_toLp hα hlam).symm ▸ MemLp.coeFn_toLp _
theorem coeFn_geScoreLambdaLp {α lam : ℝ} (hα : 0 < α) (hlam : 0 < lam) :
    (geScoreLambdaLp α lam : ℝ → ℝ) =ᵐ[geMeasure α lam] geScoreLambda α lam :=
  (geScoreLambdaLp_eq_toLp hα hlam).symm ▸ MemLp.coeFn_toLp _

/-- Continuous linear score operator $v \mapsto v_0 \, s_\alpha + v_1 \, s_\lambda$. -/
def geScoreOp (α lam : ℝ) : (Fin 2 → ℝ) →L[ℝ] Lp ℝ 2 (geMeasure α lam) :=
  let p := ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ)
  (p 0).smulRight (geScoreAlphaLp α lam) + (p 1).smulRight (geScoreLambdaLp α lam)
@[simp, grind =] theorem geScoreOp_apply (α lam : ℝ) (v : Fin 2 → ℝ) :
    geScoreOp α lam v = v 0 • geScoreAlphaLp α lam + v 1 • geScoreLambdaLp α lam := (rfl)
theorem geScoreOp_single_zero (α lam : ℝ) :
    geScoreOp α lam (Pi.single 0 1) = geScoreAlphaLp α lam := by simp
theorem geScoreOp_single_one (α lam : ℝ) :
    geScoreOp α lam (Pi.single 1 1) = geScoreLambdaLp α lam := by simp
theorem coeFn_geScoreOp {α lam : ℝ} (hα : 0 < α) (hlam : 0 < lam) (v : Fin 2 → ℝ) :
    (geScoreOp α lam v : ℝ → ℝ) =ᵐ[geMeasure α lam]
      fun x ↦ v 0 * geScoreAlpha α lam x + v 1 * geScoreLambda α lam x := by
  filter_upwards [Lp.coeFn_add (v 0 • geScoreAlphaLp α lam) (v 1 • geScoreLambdaLp α lam),
    Lp.coeFn_smul (v 0) (geScoreAlphaLp α lam), Lp.coeFn_smul (v 1) (geScoreLambdaLp α lam),
    coeFn_geScoreAlphaLp hα hlam, coeFn_geScoreLambdaLp hα hlam] with x ha h0 h1 hs0 hs1
  simp only [geScoreOp_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul] at ha h0 h1 ⊢
  rw [ha, h0, h1, hs0, hs1]

/-! ### Section 3: Quadratic-mean differentiability (`HasLinearScoreOpAt`) -/

private noncomputable def geSqrtDeriv (a b α lam x : ℝ) : ℝ :=
  (1 / 2) * (a * geScoreAlpha α lam x + b * geScoreLambda α lam x) * √(gePDFReal α lam x)
private def geBox (α lam a b δ : ℝ) : Prop := ∀ u ∈ Ioo (-δ) δ,
  α / 2 < α + u * a ∧ α + u * a < 2 * α ∧ lam / 2 < lam + u * b ∧ lam + u * b < 2 * lam
private lemma one_sub_exp_neg_ge_div_one_add {y : ℝ} (hy : 0 ≤ y) :
    y / (1 + y) ≤ 1 - exp (-y) := by
  have h1y : (0 : ℝ) < 1 + y := by linarith
  have hexp : exp (-y) ≤ 1 / (1 + y) :=
    (exp_neg y).symm ▸ (one_div (1 + y)).symm ▸ inv_anti₀ h1y (by linarith [add_one_le_exp y])
  linarith [show 1 - 1 / (1 + y) = y / (1 + y) by field_simp [h1y.ne']; ring]
private lemma gePDFReal_deriv_alg (α lam a b x ex t tp : ℝ) (hα : α ≠ 0) (hlam : lam ≠ 0)
    (ht : t ≠ 0) :
    ((a * lam + α * b) * tp + α * lam * (-(-b * x * ex) * (α - 1) * (tp / t) +
      a * tp * log t)) * ex + α * lam * tp * (-b * x * ex) =
    (a * (1 / α + log t) + b * (1 / lam + (α - 1) * x * ex / t - x)) * (α * lam * tp * ex) := by
  field_simp [hα, hlam, ht]; ring
private lemma hasDerivAt_sqrt_gePDFReal {α lam a b x δ : ℝ} (hα : 0 < α) (hlam : 0 < lam)
    (hx : 0 < x) (hbox : geBox α lam a b δ) {u : ℝ} (hu : u ∈ Ioo (-δ) δ) :
    HasDerivAt (fun t : ℝ ↦ √(gePDFReal (α + t * a) (lam + t * b) x))
      (geSqrtDeriv a b (α + u * a) (lam + u * b) x) u := by
  have hαu : 0 < α + u * a := (by linarith [(hbox u hu).1])
  have hlamu : 0 < lam + u * b := (by linarith [(hbox u hu).2.2.1])
  have h1e := one_sub_exp_neg_mul_pos hlamu hx; have hfpos := gePDFReal_pos hαu hlamu hx
  have hd (c d : ℝ) : HasDerivAt (fun t : ℝ ↦ c + t * d) d u :=
    (((hasDerivAt_id u).mul_const d).const_add c).congr_deriv (by simp)
  have hd_exp : HasDerivAt (fun t ↦ exp (-(lam + t * b) * x))
      (-b * x * exp (-(lam + u * b) * x)) u :=
    (((hd lam b).neg.mul_const x).exp).congr_deriv (by dsimp; ring)
  have hd_pdf : HasDerivAt (fun t : ℝ ↦ gePDFReal (α + t * a) (lam + t * b) x)
      ((a * geScoreAlpha (α + u * a) (lam + u * b) x + b * geScoreLambda (α + u * a)
        (lam + u * b) x) * gePDFReal (α + u * a) (lam + u * b) x) u := by
    rw [show (fun t : ℝ ↦ gePDFReal (α + t * a) (lam + t * b) x) = fun t ↦ (α + t * a) *
        (lam + t * b) * (1 - exp (-(lam + t * b) * x)) ^ (α + t * a - 1) *
        exp (-(lam + t * b) * x) from funext fun _ ↦ gePDFReal_of_pos hx]
    refine ((((hd α a).mul (hd lam b)).mul ((hd_exp.const_sub 1).rpow ((hd α a).sub_const 1)
      h1e)).mul hd_exp).congr_deriv ?_
    dsimp [Pi.mul_apply]; rw [gePDFReal_of_pos hx, geScoreAlpha_of_pos hx,
      geScoreLambda_of_pos hx, rpow_sub_one h1e.ne' (α + u * a - 1)]
    exact gePDFReal_deriv_alg (α + u * a) (lam + u * b) a b x _ _ _ hαu.ne' hlamu.ne' h1e.ne'
  rw [show (fun t : ℝ ↦ √(gePDFReal (α + t * a) (lam + t * b) x)) = fun t ↦
    (gePDFReal (α + t * a) (lam + t * b) x) ^ (1 / 2 : ℝ) from funext fun _ ↦ sqrt_eq_rpow _]
  refine (hd_pdf.rpow_const (Or.inl hfpos.ne')).congr_deriv ?_
  rw [rpow_sub_one hfpos.ne', ← sqrt_eq_rpow, geSqrtDeriv]
  linear_combination (1 / 2 * (a * geScoreAlpha (α + u * a) (lam + u * b) x +
    b * geScoreLambda (α + u * a) (lam + u * b) x)) *
    mul_div_cancel₀ (√(gePDFReal (α + u * a) (lam + u * b) x)) hfpos.ne'
private lemma geDQM_box {α lam : ℝ} (hα : 0 < α) (hlam : 0 < lam) (a b : ℝ) :
    ∃ δ > 0, geBox α lam a b δ := by
  refine ⟨min (α / (2 * (|a| + 1))) (lam / (2 * (|b| + 1))), by positivity, fun u hu ↦ ?_⟩
  have hbd {c d : ℝ} (hc : 0 < c) (hm : |u| < c / (2 * (|d| + 1))) : |u * d| < c / 2 := by
    rw [abs_mul]; refine (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right zero_le_one)
      (abs_nonneg u)).trans_lt ?_; rwa [← lt_div_iff₀ (by positivity : 0 < |d| + 1), div_div]
  obtain ⟨_, _⟩ := abs_lt.mp (hbd hα ((abs_lt.mpr hu).trans_le (min_le_left _ _)))
  obtain ⟨_, _⟩ := abs_lt.mp (hbd hlam ((abs_lt.mpr hu).trans_le (min_le_right _ _)))
  exact ⟨by linarith, by linarith, by linarith, by linarith⟩
private lemma geSqrtDeriv_sq_le {a b α' lam' x A B P : ℝ} (hα' : 0 < α') (hlam' : 0 < lam')
    (hs1 : |geScoreAlpha α' lam' x| ≤ A) (hs2 : |geScoreLambda α' lam' x| ≤ B)
    (hpdf : gePDFReal α' lam' x ≤ P) :
    (geSqrtDeriv a b α' lam' x) ^ 2 ≤ (1 / 4) * (|a| * A + |b| * B) ^ 2 * P := by
  have hsq : |a * geScoreAlpha α' lam' x + b * geScoreLambda α' lam' x| ≤ |a| * A + |b| * B :=
    (abs_add_le _ _).trans (by rw [abs_mul, abs_mul]; gcongr)
  rw [geSqrtDeriv, mul_pow, mul_pow, sq_sqrt (gePDFReal_nonneg hα' hlam' x),
    ← sq_abs (a * geScoreAlpha α' lam' x + b * geScoreLambda α' lam' x),
    show (1 / 2 : ℝ) ^ 2 = 1 / 4 by norm_num]
  gcongr; exact gePDFReal_nonneg hα' hlam' x
private lemma abs_geScoreAlpha_le {α α' lam' x : ℝ} (hα : 0 < α) (hα' : α / 2 < α')
    (hlam' : 0 < lam') (hx : 0 < x) :
    |geScoreAlpha α' lam' x| ≤ 2 / α + (-log (1 - exp (-lam' * x))) := by
  rw [geScoreAlpha_of_pos hx]
  have h1 : 1 / α' ≤ 2 / α := (div_le_div_iff₀ (by linarith) hα).mpr (by linarith)
  have h2 := (abs_add_le (1 / α') (log (1 - exp (-lam' * x)))).trans_eq (by rw [abs_of_pos
    (one_div_pos.mpr (by linarith)), abs_of_neg (log_neg (one_sub_exp_neg_mul_pos hlam' hx)
    (one_sub_exp_neg_mul_lt_one _ _))])
  linarith
private lemma abs_geScoreLambda_le {α lam α' lam' x : ℝ} (hα : 0 < α) (hlam : 0 < lam)
    (hα'1 : α / 2 < α') (hα'2 : α' < 2 * α) (hl'1 : lam / 2 < lam') (hx : 0 < x) :
    |geScoreLambda α' lam' x| ≤ 2 / lam + (2 * α + 1) * (x / (1 - exp (-lam' * x))) + x := by
  have hlam' : 0 < lam' := (by linarith); have hw0 := one_sub_exp_neg_mul_pos hlam' hx
  have h1 : 1 / lam' ≤ 2 / lam := (div_le_div_iff₀ hlam' hlam).mpr (by linarith)
  have h2 : |α' - 1| ≤ 2 * α + 1 := abs_le.mpr ⟨by linarith, by linarith⟩
  have h3 : exp (-lam' * x) ≤ 1 := exp_le_one_iff.mpr (by nlinarith)
  have h4 : |1 / lam' + (α' - 1) * x * exp (-lam' * x) / (1 - exp (-lam' * x)) - x| ≤
      1 / lam' + |α' - 1| * (x / (1 - exp (-lam' * x))) * exp (-lam' * x) + x := by
    refine (abs_sub _ _).trans ?_; rw [abs_of_pos hx]; gcongr; refine (abs_add_le _ _).trans ?_
    rw [abs_of_pos (one_div_pos.mpr hlam'), abs_div, abs_mul, abs_mul, abs_of_pos hw0,
      abs_of_pos hx, abs_of_pos (exp_pos _)]; ring_nf; rfl
  have : 0 ≤ x / (1 - exp (-lam' * x)) := div_nonneg hx.le hw0.le
  rw [geScoreLambda_of_pos hx]
  linarith [(by gcongr : |α' - 1| * (x / (1 - exp (-lam' * x))) * exp (-lam' * x) ≤
    (2 * α + 1) * (x / (1 - exp (-lam' * x))) * 1)]
private lemma uniform_deriv_sq_bound_Ioc {α lam a b : ℝ} (hα : 0 < α) (hlam : 0 < lam) :
    ∃ C > 0, ∀ {α' lam' x : ℝ}, α / 2 < α' → α' < 2 * α → lam / 2 < lam' → lam' < 2 * lam →
      x ∈ Ioc 0 1 → (geSqrtDeriv a b α' lam' x) ^ 2 ≤ C * x ^ min (α / 4 - 1) 0 := by
  let Blam : ℝ := 2 / lam + (2 * α + 1) * (2 * (1 + 2 * lam) / lam) + 1
  let B1 : ℝ := |a| * (10 / α) + |b| * Blam
  let c0 : ℝ := (lam / 2) / (1 + 2 * lam); let p : ℝ := min (α / 4 - 1) 0
  refine ⟨α * lam * B1 ^ 2 * c0 ^ p + 1, by positivity, fun {α' lam' x} hα'1 hα'2 hl'1 hl'2
      hx ↦ ?_⟩
  have hα' : 0 < α' := (by linarith); have hlam' : 0 < lam' := (by linarith)
  have hx0 : 0 < x := hx.1; have hx1 : x ≤ 1 := hx.2; let w : ℝ := 1 - exp (-lam' * x)
  have hw0 := one_sub_exp_neg_mul_pos hlam' hx0; have hw1 := one_sub_exp_neg_mul_lt_one lam' x
  have hcw : c0 * x ≤ w := by
    refine (show c0 * x ≤ (lam' * x) / (1 + lam' * x) by
      dsimp [c0]; rw [div_mul_eq_mul_div]
      exact div_le_div₀ (by positivity) (by nlinarith) (by positivity) (by nlinarith)).trans ?_
    simpa only [w, neg_mul] using one_sub_exp_neg_ge_div_one_add (by positivity : 0 ≤ lam' * x)
  have hwr : 1 ≤ w ^ (-(α / 8)) := one_le_rpow_of_pos_of_le_one_of_nonpos hw0 hw1.le (by linarith)
  have hsα : |geScoreAlpha α' lam' x| ≤ (10 / α) * w ^ (-(α / 8)) := by
    have := abs_geScoreAlpha_le hα hα'1 hlam' hx0
    have := le_mul_of_one_le_right (by positivity : 0 ≤ 2 / α) hwr
    have h3 : -log w ≤ (8 / α) * w ^ (-(α / 8)) := by
      simpa only [show (α / 8)⁻¹ = 8 / α by field_simp [hα.ne']] using
        neg_log_le_inv_mul_rpow_neg hw0 (by positivity : 0 < α / 8)
    linarith [show (10 / α) * w ^ (-(α / 8)) = (2 / α + 8 / α) * w ^ (-(α / 8)) by ring]
  have hslam : |geScoreLambda α' lam' x| ≤ Blam * w ^ (-(α / 8)) := by
    have := abs_geScoreLambda_le hα hlam hα'1 hα'2 hl'1 hx0
    have hdiv : x / w ≤ 2 * (1 + 2 * lam) / lam := (div_le_iff₀ hw0).mpr
      ((mul_le_mul_of_nonneg_left hcw (by positivity)).trans_eq'
        (by dsimp [c0]; field_simp [hlam.ne']))
    exact (by dsimp [Blam]; nlinarith : |geScoreLambda α' lam' x| ≤ Blam).trans
      (le_mul_of_one_le_right (by positivity) hwr)
  have hpdf : gePDFReal α' lam' x ≤ 4 * α * lam * w ^ (α' - 1) := by
    rw [gePDFReal_of_pos hx0]; have := exp_le_one_iff.mpr (by nlinarith : -lam' * x ≤ 0)
    have := rpow_nonneg hw0.le (α' - 1)
    exact (by gcongr : α' * lam' * w ^ (α' - 1) * exp (-lam' * x) ≤
      (2 * α) * (2 * lam) * w ^ (α' - 1) * 1).trans_eq (by ring)
  have hpow : (w ^ (-(α / 8))) ^ 2 * w ^ (α' - 1) ≤ c0 ^ p * x ^ p := by
    rw [← rpow_natCast _ 2, ← rpow_mul hw0.le, ← rpow_add hw0,
      show -(α / 8) * (2 : ℕ) + (α' - 1) = α' - 1 - α / 4 by ring]
    exact (rpow_le_rpow_of_exponent_ge hw0 hw1.le (by linarith [min_le_left (α / 4 - 1) 0])).trans
      ((rpow_le_rpow_of_nonpos (mul_pos (by positivity) hx0) hcw (min_le_right _ _)).trans_eq
        (mul_rpow (by positivity) hx0.le))
  have hmain : (geSqrtDeriv a b α' lam' x) ^ 2 ≤ α * lam * B1 ^ 2 * (c0 ^ p * x ^ p) :=
    (geSqrtDeriv_sq_le hα' hlam' hsα hslam hpdf).trans ((mul_le_mul_of_nonneg_left hpow
      (by positivity)).trans_eq' (by dsimp [B1]; ring))
  have := rpow_nonneg hx0.le p; nlinarith
private lemma uniform_deriv_sq_bound_Ici {α lam a b : ℝ} (hα : 0 < α) (hlam : 0 < lam) :
    ∃ C > 0, ∀ {α' lam' x : ℝ}, α / 2 < α' → α' < 2 * α → lam / 2 < lam' → lam' < 2 * lam →
      1 ≤ x → (geSqrtDeriv a b α' lam' x) ^ 2 ≤ C * (x ^ 2 * exp (-(lam / 2) * x)) := by
  let δw : ℝ := 1 - exp (-(lam / 2))
  have hδw : 0 < δw := by
    simpa only [mul_one] using one_sub_exp_neg_mul_pos (half_pos hlam) one_pos
  have hδw1 : δw < 1 := by simpa only [mul_one] using one_sub_exp_neg_mul_lt_one (lam / 2) 1
  let B2 : ℝ := |a| * (2 / α - log δw) + |b| * (2 / lam + (2 * α + 1) / δw + 1)
  refine ⟨α * lam * B2 ^ 2 * δw⁻¹ + 1, by positivity, fun {α' lam' x} hα'1 hα'2 hl'1 hl'2 hx ↦ ?_⟩
  have hα' : 0 < α' := (by linarith); have hlam' : 0 < lam' := (by linarith)
  have hx0 : 0 < x := (by linarith); let w : ℝ := 1 - exp (-lam' * x)
  have hw0 := one_sub_exp_neg_mul_pos hlam' hx0; have hw1 := one_sub_exp_neg_mul_lt_one lam' x
  have hdw : δw ≤ w := sub_le_sub_left (exp_le_exp.mpr (by nlinarith)) 1
  have hsα : |geScoreAlpha α' lam' x| ≤ (2 / α - log δw) * x := by
    have := abs_geScoreAlpha_le hα hα'1 hlam' hx0; have := neg_le_neg (log_le_log hδw hdw)
    have h4 : 0 ≤ 2 / α - log δw := sub_nonneg.mpr ((log_neg hδw hδw1).le.trans (by positivity))
    exact (by linarith : |geScoreAlpha α' lam' x| ≤ 2 / α - log δw).trans
      (le_mul_of_one_le_right h4 hx)
  have hslam : |geScoreLambda α' lam' x| ≤ (2 / lam + (2 * α + 1) / δw + 1) * x := by
    have := abs_geScoreLambda_le hα hlam hα'1 hα'2 hl'1 hx0
    have := le_mul_of_one_le_right (by positivity : 0 ≤ 2 / lam) hx
    have h2 : (2 * α + 1) * (x / w) ≤ ((2 * α + 1) / δw) * x := (mul_le_mul_of_nonneg_left
      (div_le_div_of_nonneg_left hx0.le hδw hdw) (by positivity)).trans_eq (by ring)
    linarith
  have hpdf : gePDFReal α' lam' x ≤ 4 * α * lam * δw⁻¹ * exp (-(lam / 2) * x) := by
    rw [gePDFReal_of_pos hx0]
    have := (rpow_le_rpow_of_exponent_ge hw0 hw1.le (by linarith : -1 ≤ α' - 1)).trans
      ((rpow_le_rpow_of_nonpos hδw hdw (by norm_num : (-1 : ℝ) ≤ 0)).trans_eq (rpow_neg_one δw))
    have := exp_le_exp.mpr (by nlinarith : -lam' * x ≤ -(lam / 2) * x)
    exact (by gcongr : α' * lam' * w ^ (α' - 1) * exp (-lam' * x) ≤
      (2 * α) * (2 * lam) * δw⁻¹ * exp (-(lam / 2) * x)).trans_eq (by ring)
  have hmain : (geSqrtDeriv a b α' lam' x) ^ 2 ≤
      α * lam * B2 ^ 2 * δw⁻¹ * (x ^ 2 * exp (-(lam / 2) * x)) :=
    (geSqrtDeriv_sq_le hα' hlam' hsα hslam hpdf).trans_eq (by dsimp [B2]; ring)
  have : 0 ≤ x ^ 2 * exp (-(lam / 2) * x) := (by positivity); nlinarith
private lemma integrableOn_geDQMDom {α lam : ℝ} (hα : 0 < α) (hlam : 0 < lam) (C₁ C₂ : ℝ) :
    Integrable ((Ioc (0 : ℝ) 1).indicator (fun x ↦ C₁ * x ^ min (α / 4 - 1) 0) +
      (Ioi (1 : ℝ)).indicator (fun x ↦ C₂ * (x ^ 2 * exp (-(lam / 2) * x)))) volume := by
  have hi1 : IntegrableOn (fun x : ℝ ↦ C₁ * x ^ min (α / 4 - 1) 0) (Ioc 0 1) :=
    ((intervalIntegral.integrableOn_Ioo_rpow_iff zero_lt_one).mpr
      (lt_min (by linarith) (by norm_num))).congr_set_ae Ioo_ae_eq_Ioc.symm |>.const_mul C₁
  have hi2 : IntegrableOn (fun x : ℝ ↦ x ^ 2 * exp (-(lam / 2) * x)) (Ioi 1) := by
    refine ((integrableOn_exp_mul_Ioi (by linarith : -(lam / 4) < 0) 1).const_mul
      (64 / lam ^ 2)).mono' (Measurable.aestronglyMeasurable (by fun_prop)) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
    have hx0 : 0 ≤ x := by linarith [mem_Ioi.mp hx]
    have hy0 : (lam / 8) * x ≤ exp ((lam / 8) * x) := by linarith [add_one_le_exp ((lam / 8) * x)]
    have hy : ((lam / 8) * x) ^ 2 ≤ exp ((lam / 4) * x) :=
      (pow_le_pow_left₀ (by positivity) hy0 2).trans_eq (by rw [← exp_nat_mul]; congr 1; ring)
    rw [Real.norm_of_nonneg (by positivity)]
    exact (show x ^ 2 * exp (-(lam / 2) * x) = (64 / lam ^ 2) * (((lam / 8) * x) ^ 2 *
      exp (-(lam / 2) * x)) by field_simp [hlam.ne']; ring).trans_le ((mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_right hy (by positivity)) (by positivity)).trans_eq
      (by rw [← exp_add]; congr 2; ring))
  exact ((integrable_indicator_iff measurableSet_Ioc).mpr hi1).add
    ((integrable_indicator_iff measurableSet_Ioi).mpr (hi2.const_mul C₂))
private lemma mvt_Ioo {φ φ' : ℝ → ℝ} {δ u : ℝ} (hu : u ∈ Ioo (-δ) δ) (hu0 : u ≠ 0)
    (hφ : ∀ t ∈ Ioo (-δ) δ, HasDerivAt φ (φ' t) t) :
    ∃ ξ ∈ Ioo (-δ) δ, (φ u - φ 0) / u = φ' ξ := by
  have hδ : 0 < δ := by linarith [hu.1, hu.2]
  rcases lt_or_gt_of_ne hu0 with hun | hup
  · have hs : Icc u 0 ⊆ Ioo (-δ) δ := fun _ h ↦ ⟨by linarith [h.1, hu.1], by linarith [h.2]⟩
    obtain ⟨ξ, hξ, hm⟩ := exists_hasDerivAt_eq_slope φ φ' hun (fun _ h ↦ (hφ _
      (hs h)).continuousAt.continuousWithinAt) fun _ h ↦ hφ _ (hs (Ioo_subset_Icc_self h))
    exact ⟨ξ, hs (Ioo_subset_Icc_self hξ),
      by rw [show (φ u - φ 0) / u = (φ 0 - φ u) / (0 - u) by ring, hm]⟩
  · have hs : Icc 0 u ⊆ Ioo (-δ) δ := fun _ h ↦ ⟨by linarith [h.1], by linarith [h.2, hu.2]⟩
    obtain ⟨ξ, hξ, hm⟩ := exists_hasDerivAt_eq_slope φ φ' hup (fun _ h ↦ (hφ _
      (hs h)).continuousAt.continuousWithinAt) fun _ h ↦ hφ _ (hs (Ioo_subset_Icc_self h))
    exact ⟨ξ, hs (Ioo_subset_Icc_self hξ), by simpa using hm.symm⟩
private lemma rnDeriv_geMeasure (α lam : ℝ) :
    (geMeasure α lam).rnDeriv volume =ᵐ[volume] gePDF α lam :=
  geMeasure_def α lam ▸ Measure.rnDeriv_withDensity volume (measurable_gePDF α lam)

/-- Quadratic-mean differentiability of $\theta = (\alpha, \lambda) \mapsto \mathrm{GE}(\alpha,
\lambda)$ at any interior point $(\alpha, \lambda) \in (0, \infty)^2$ with linear score operator
`geScoreOp α lam`. -/
theorem hasLinearScoreOpAt_geMeasure {α lam : ℝ} (hα : 0 < α) (hlam : 0 < lam) :
    InformationTheory.HasLinearScoreOpAt (fun θ : Fin 2 → ℝ ↦ geMeasure (θ 0) (θ 1))
      ![α, lam] (geScoreOp α lam) := by
  have := isProbabilityMeasure_geMeasure hα hlam
  refine InformationTheory.hasLinearScoreOpAt_iff.mpr fun v ↦ ?_
  set a := v 0; set b := v 1; obtain ⟨δ, hδ, hbox⟩ := geDQM_box hα hlam a b
  have hprob : ∀ᶠ t in 𝓝 (0 : ℝ), IsProbabilityMeasure
      (geMeasure ((![α, lam] + t • v) 0) ((![α, lam] + t • v) 1)) :=
    Filter.eventually_of_mem (Ioo_mem_nhds (by linarith : -δ < 0) hδ) fun t ht ↦ by
      obtain ⟨ha1, _, hb1, _⟩ := hbox t ht
      simpa [smul_eq_mul] using isProbabilityMeasure_geMeasure (by linarith) (by linarith)
  refine InformationTheory.hasDirectionalScoreAt_iff.mpr ⟨by simpa using this, hprob, ?_⟩
  obtain ⟨C₁, hC₁, hb1⟩ := uniform_deriv_sq_bound_Ioc (a := a) (b := b) hα hlam
  obtain ⟨C₂, hC₂, hb2⟩ := uniform_deriv_sq_bound_Ici (a := a) (b := b) hα hlam
  let D : ℝ → ℝ := (Ioc (0 : ℝ) 1).indicator (fun x ↦ C₁ * x ^ min (α / 4 - 1) 0) +
    (Ioi (1 : ℝ)).indicator (fun x ↦ C₂ * (x ^ 2 * exp (-(lam / 2) * x)))
  have hD_bd {ξ x : ℝ} (hξ : ξ ∈ Ioo (-δ) δ) (hx : 0 < x) :
      (geSqrtDeriv a b (α + ξ * a) (lam + ξ * b) x) ^ 2 ≤ D x := by
    obtain ⟨h1, h2, h3, h4⟩ := hbox ξ hξ
    by_cases hx1 : x ≤ 1
    · simp only [D, Pi.add_apply, indicator_of_mem (s := Ioc (0 : ℝ) 1) ⟨hx, hx1⟩,
        indicator_of_notMem (s := Ioi (1 : ℝ)) (not_lt.mpr hx1), add_zero]
      exact hb1 h1 h2 h3 h4 ⟨hx, hx1⟩
    · simp only [D, Pi.add_apply, indicator_of_notMem (fun h ↦ hx1 h.2 : x ∉ Ioc (0 : ℝ) 1),
        indicator_of_mem (s := Ioi (1 : ℝ)) (not_le.mp hx1), zero_add]
      exact hb2 h1 h2 h3 h4 (not_le.mp hx1).le
  have ht_ev : ∀ᶠ t in 𝓝[≠] (0 : ℝ), t ∈ Ioo (-δ) δ ∧ t ≠ 0 :=
    (eventually_nhdsWithin_of_eventually_nhds (Ioo_mem_nhds (by linarith : -δ < 0) hδ)).and
      self_mem_nhdsWithin
  let g : ℝ → ℝ → ℝ := fun t x ↦ if 0 < x then
    ((√(gePDFReal (α + t * a) (lam + t * b) x) - √(gePDFReal α lam x)) / t -
      geSqrtDeriv a b α lam x) ^ 2 else 0
  have hint := tendsto_integral_filter_of_dominated_convergence (F := g) (f := fun _ ↦ 0)
    (fun x ↦ 4 * D x) (Eventually.of_forall fun _ ↦ (Measurable.ite measurableSet_Ioi
      (by simp only [geSqrtDeriv]; fun_prop) measurable_const).aestronglyMeasurable)
    (ht_ev.mono fun t ⟨ht, ht0⟩ ↦ Eventually.of_forall fun x ↦ by
      by_cases hx : 0 < x
      · simp only [g, hx, ↓reduceIte, Real.norm_of_nonneg (sq_nonneg _)]
        obtain ⟨ξ, hξ, hslope⟩ := mvt_Ioo ht ht0 fun s hs ↦
          hasDerivAt_sqrt_gePDFReal hα hlam hx hbox hs
        have hbξ := hD_bd hξ hx; have hb0 : (geSqrtDeriv a b α lam x) ^ 2 ≤ D x := by
          simpa using hD_bd ⟨by linarith, hδ⟩ hx
        rw [show (√(gePDFReal (α + t * a) (lam + t * b) x) - √(gePDFReal α lam x)) / t =
          geSqrtDeriv a b (α + ξ * a) (lam + ξ * b) x by simpa using hslope]
        nlinarith [sq_nonneg (geSqrtDeriv a b (α + ξ * a) (lam + ξ * b) x +
          geSqrtDeriv a b α lam x)]
      · have hDn : 0 ≤ D x := add_nonneg (indicator_nonneg (fun y (hy : y ∈ Ioc (0 : ℝ) 1) ↦
            mul_nonneg hC₁.le (rpow_nonneg hy.1.le _)) x) (indicator_nonneg (fun _ _ ↦ by
            positivity) x)
        simp only [g, hx, ↓reduceIte, norm_zero]; linarith)
    ((integrableOn_geDQMDom hα hlam C₁ C₂).const_mul 4) (Eventually.of_forall fun x ↦ by
      by_cases hx : 0 < x
      · have hd0 : HasDerivAt (fun s : ℝ ↦ √(gePDFReal (α + s * a) (lam + s * b) x))
            (geSqrtDeriv a b α lam x) 0 := by
          simpa using hasDerivAt_sqrt_gePDFReal hα hlam hx hbox ⟨by linarith, hδ⟩
        have hslope : Tendsto (fun t ↦ (√(gePDFReal (α + t * a) (lam + t * b) x) -
            √(gePDFReal α lam x)) / t) (𝓝[≠] 0) (𝓝 (geSqrtDeriv a b α lam x)) := by
          simpa only [zero_add, add_zero, zero_mul, smul_eq_mul, div_eq_inv_mul] using
            hd0.tendsto_slope_zero
        simpa only [g, hx, ↓reduceIte, sub_self, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
          zero_pow] using (hslope.sub_const (geSqrtDeriv a b α lam x)).pow 2
      · simp only [g, hx, ↓reduceIte, tendsto_const_nhds_iff])
  simp only [integral_zero] at hint
  have hae_score : ∀ᵐ x ∂volume, 0 < x →
      (geScoreOp α lam v : ℝ → ℝ) x = a * geScoreAlpha α lam x + b * geScoreLambda α lam x := by
    filter_upwards [Measure.ae_rnDeriv_ne_zero_imp_of_ae volume (coeFn_geScoreOp hα hlam v),
      rnDeriv_geMeasure α lam] with x h1 h2 hx
    exact h1 (h2 ▸ gePDF_def α lam x ▸ (ENNReal.ofReal_pos.mpr (gePDFReal_pos hα hlam hx)).ne')
  refine hint.congr' (ht_ev.mono fun t ⟨ht, ht0⟩ ↦ ?_)
  obtain ⟨ha1, _, hb1, _⟩ := hbox t ht
  have hαt : 0 < α + t * a := (by linarith); have hlamt : 0 < lam + t * b := (by linarith)
  have := isProbabilityMeasure_geMeasure hαt hlamt
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Matrix.cons_val_zero, Matrix.cons_val_one]
  rw [MeasureTheory.dqmRemainderSq_eq_integral_of_ac
    (geMeasure_def α lam ▸ withDensity_absolutelyContinuous _ _)
    (geMeasure_def _ _ ▸ withDensity_absolutelyContinuous _ _), ← integral_const_mul]
  refine integral_congr_ae ?_
  filter_upwards [rnDeriv_geMeasure α lam, rnDeriv_geMeasure (α + t * a) (lam + t * b),
    hae_score] with x hP hQ hS
  rw [hP, hQ, gePDF_def, gePDF_def, ENNReal.toReal_ofReal (gePDFReal_nonneg hα hlam x),
    ENNReal.toReal_ofReal (gePDFReal_nonneg hαt hlamt x)]
  by_cases hx : 0 < x
  · have hSx := hS hx; simp only [g, hx, ↓reduceIte, geSqrtDeriv]
    erw [hSx]; rw [← mul_pow]; congr 1; field_simp [ht0]
  · simp [g, hx, gePDFReal_of_nonpos (not_lt.mp hx)]

/-- The $\alpha$-score has mean zero under $\mathrm{GE}(\alpha, \lambda)$. -/
theorem integral_geScoreAlpha_eq_zero {α lam : ℝ} (hα : 0 < α) (hlam : 0 < lam) :
    ∫ x, geScoreAlpha α lam x ∂(geMeasure α lam) = 0 := by
  have h0 : ∫ x, (geScoreOp α lam (Pi.single 0 1)) x ∂(geMeasure α lam) = 0 :=
    (hasLinearScoreOpAt_geMeasure hα hlam).integral_eq_zero _
  rwa [geScoreOp_single_zero, integral_congr_ae (coeFn_geScoreAlphaLp hα hlam)] at h0

/-- The $\lambda$-score has mean zero under $\mathrm{GE}(\alpha, \lambda)$. -/
theorem integral_geScoreLambda_eq_zero {α lam : ℝ} (hα : 0 < α) (hlam : 0 < lam) :
    ∫ x, geScoreLambda α lam x ∂(geMeasure α lam) = 0 := by
  have h0 : ∫ x, (geScoreOp α lam (Pi.single 1 1)) x ∂(geMeasure α lam) = 0 :=
    (hasLinearScoreOpAt_geMeasure hα hlam).integral_eq_zero _
  rwa [geScoreOp_single_one, integral_congr_ae (coeFn_geScoreLambdaLp hα hlam)] at h0

/-! ### Section 4: Exact inner products and Fisher information matrix -/

private lemma integral_Ioo_zero_one_eq_zero_of_tendsto {f f' : ℝ → ℝ}
    (hd : ∀ t ∈ Ioo (0 : ℝ) 1, HasDerivAt f (f' t) t) (hi : IntegrableOn f' (Ioo 0 1))
    (h0 : Tendsto f (𝓝[>] 0) (𝓝 0)) (h1 : Tendsto f (𝓝[<] 1) (𝓝 0)) :
    ∫ t in Ioo (0 : ℝ) 1, f' t = 0 := by
  simpa [intervalIntegral.integral_of_le zero_le_one, integral_Ioc_eq_integral_Ioo] using
    intervalIntegral.integral_eq_sub_of_hasDerivAt_of_tendsto zero_lt_one hd
      ((intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one).mpr hi) h0 h1
private lemma tendsto_rpow0 {p : ℝ} (hp : 0 < p) : Tendsto (fun t : ℝ ↦ t ^ p) (𝓝[>] 0) (𝓝 0) :=
  (tendsto_nhdsWithin_of_tendsto_nhds tendsto_id).rpow_const_nhds_zero hp
private lemma tendsto_sub1_one : Tendsto (fun t : ℝ ↦ 1 - t) (𝓝[<] 1) (𝓝 0) := by
  simpa using (by fun_prop : ContinuousAt (fun t : ℝ ↦ 1 - t) 1).tendsto.mono_left
    nhdsWithin_le_nhds
private noncomputable def geIBPWeight (α t : ℝ) : ℝ := -t ^ (α - 1) * (1 - t) * log (1 - t)
private lemma hasDerivAt_geIBPWeight {α t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1) :
    HasDerivAt (geIBPWeight α) (t ^ (α - 1) * geScoreLambdaReduced α t) t := by
  have ht0 := ht.1.ne'; have h1t := (sub_pos.mpr ht.2).ne'
  have hsub : HasDerivAt (fun u : ℝ ↦ 1 - u) (-1) t := (hasDerivAt_id t).const_sub 1
  rw [show geIBPWeight α = fun u : ℝ ↦ (-u ^ (α - 1)) * ((1 - u) * log (1 - u)) from
    funext fun _ ↦ by simp [geIBPWeight, mul_assoc]]
  refine (((Real.hasDerivAt_rpow_const (p := α - 1) (Or.inl ht0)).neg).mul
    (hsub.mul (hsub.log h1t))).congr_deriv ?_
  have hr : t ^ (α - 1) = t ^ (α - 2) * t := by rw [← rpow_add_one ht0 (α - 2)]; congr 1; ring
  dsimp [geScoreLambdaReduced]; rw [show α - 1 - 1 = α - 2 by ring, hr]; field_simp [ht0, h1t]
  ring
private lemma norm_geIBPWeight_le {α t : ℝ} (ht : t ∈ Ioo (0 : ℝ) (1 / 2)) :
    |geIBPWeight α t| ≤ 2 * t ^ α := by
  have h1t : 0 < 1 - t := by linarith [ht.2]
  have hlog : |log (1 - t)| ≤ 2 * t := by
    rw [abs_of_neg (log_neg h1t (by linarith [ht.1]))]; have := one_sub_inv_le_log_of_pos h1t
    have : (1 - t)⁻¹ - 1 = t / (1 - t) := by field_simp [h1t.ne']; ring
    linarith [(div_le_iff₀ h1t).mpr (by nlinarith [ht.1, ht.2] : t ≤ 2 * t * (1 - t))]
  have hr : t ^ (α - 1) * t = t ^ α := by rw [← rpow_add_one ht.1.ne' (α - 1)]; congr 1; ring
  have htp := rpow_nonneg ht.1.le (α - 1)
  rw [geIBPWeight, abs_mul, abs_mul, abs_neg, abs_of_nonneg htp, abs_of_nonneg h1t.le]
  exact (mul_le_mul (mul_le_of_le_one_right htp (by linarith [ht.1])) hlog (abs_nonneg _)
    htp).trans_eq (by rw [← hr]; ring)
private lemma tendsto_geIBPWeight_nhdsGT_zero {α : ℝ} (hα : 0 < α) :
    Tendsto (geIBPWeight α) (𝓝[>] 0) (𝓝 0) :=
  squeeze_zero_norm' (Filter.eventually_of_mem (Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1 / 2))
    fun _ ht ↦ by simpa only [Real.norm_eq_abs] using norm_geIBPWeight_le ht)
    (by simpa only [mul_zero] using (tendsto_rpow0 hα).const_mul 2)
private lemma tendsto_geIBPWeight_nhdsLT_one (α : ℝ) :
    Tendsto (geIBPWeight α) (𝓝[<] 1) (𝓝 0) := by
  have hlog : Tendsto (fun t : ℝ ↦ (1 - t) * log (1 - t)) (𝓝[<] 1) (𝓝 0) :=
    ((tendsto_log_mul_rpow_nhdsGT_zero one_pos).comp (tendsto_nhdsWithin_iff.mpr
      ⟨tendsto_sub1_one, eventually_mem_nhdsWithin.mono fun _ ↦ sub_pos.mpr⟩)).congr'
      (Eventually.of_forall fun _ ↦ by dsimp; rw [rpow_one, mul_comm])
  have hrp : Tendsto (fun t : ℝ ↦ t ^ (α - 1)) (𝓝[<] 1) (𝓝 1) := by
    simpa using (continuousAt_rpow_const 1 (α - 1) (Or.inl one_ne_zero)).tendsto.mono_left
      nhdsWithin_le_nhds
  simpa only [mul_zero] using (hrp.neg.mul hlog).congr'
    (Eventually.of_forall fun _ ↦ by simp [geIBPWeight, mul_assoc])
private noncomputable def geF1 (α t : ℝ) : ℝ := (1 / α + log t) * geIBPWeight α t
private lemma hasDerivAt_geF1 {α t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1) : HasDerivAt (geF1 α)
    (t ^ (α - 1) * ((1 / α + log t) * geScoreLambdaReduced α t) -
      t ^ (α - 2) * (1 - t) * log (1 - t)) t := by
  have hl : HasDerivAt (fun u : ℝ ↦ 1 / α + log u) t⁻¹ t := by
    simpa only [zero_add] using (hasDerivAt_log ht.1.ne').const_add (1 / α)
  refine (hl.mul (hasDerivAt_geIBPWeight ht)).congr_deriv ?_
  have hr : t⁻¹ * (-t ^ (α - 1)) = -t ^ (α - 2) := by
    rw [mul_neg, ← rpow_neg_one, ← rpow_add ht.1, show (-1 : ℝ) + (α - 1) = α - 2 by ring]
  dsimp [geIBPWeight]; linear_combination (1 - t) * log (1 - t) * hr
private lemma tendsto_geF1_nhdsGT_zero {α : ℝ} (hα : 0 < α) :
    Tendsto (geF1 α) (𝓝[>] 0) (𝓝 0) := by
  have hlog : Tendsto (fun t : ℝ ↦ 2 * (|log t| * t ^ α)) (𝓝[>] 0) (𝓝 0) :=
    ((tendsto_log_mul_rpow_nhdsGT_zero hα).norm.const_mul 2).congr'
      (eventually_nhdsWithin_of_forall fun t (ht : 0 < t) ↦ by
        rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (rpow_nonneg ht.le α)]) |>.trans (by simp)
  refine squeeze_zero_norm' (Filter.eventually_of_mem (Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) <
    1 / 2)) fun t ht ↦ ?_) (by simpa only [mul_zero, add_zero] using
      ((tendsto_rpow0 hα).const_mul (2 / α)).add hlog)
  have h1 := (abs_add_le (1 / α) (log t)).trans_eq (by rw [abs_of_pos (one_div_pos.mpr hα)])
  rw [Real.norm_eq_abs, geF1, abs_mul]; exact (mul_le_mul h1 (norm_geIBPWeight_le (α := α) ht)
    (abs_nonneg _) (by positivity)).trans_eq (by ring)
private lemma tendsto_geF1_nhdsLT_one {α : ℝ} : Tendsto (geF1 α) (𝓝[<] 1) (𝓝 0) := by
  have hl : Tendsto (fun t : ℝ ↦ 1 / α + log t) (𝓝[<] 1) (𝓝 (1 / α)) := by
    simpa only [log_one, add_zero] using (by fun_prop (disch := norm_num) : ContinuousAt
      (fun t : ℝ ↦ 1 / α + log t) 1).tendsto.mono_left nhdsWithin_le_nhds
  change Tendsto (fun t : ℝ ↦ (1 / α + log t) * geIBPWeight α t) (𝓝[<] 1) (𝓝 0)
  simpa only [mul_zero] using hl.mul (tendsto_geIBPWeight_nhdsLT_one α)
private lemma inner_geMeasure_eq_Ioo {α lam : ℝ} (hα : 0 < α) (hlam : 0 < lam)
    (u v : Lp ℝ 2 (geMeasure α lam)) {f g : ℝ → ℝ} (hu : (u : ℝ → ℝ) =ᵐ[geMeasure α lam] f)
    (hv : (v : ℝ → ℝ) =ᵐ[geMeasure α lam] g) : ⟪u, v⟫_ℝ = ∫ t in Ioo (0 : ℝ) 1,
      (α * t ^ (α - 1)) * (f (-log (1 - t) / lam) * g (-log (1 - t) / lam)) := by
  have hae : (fun x : ℝ ↦ ⟪(u : ℝ → ℝ) x, (v : ℝ → ℝ) x⟫_ℝ) =ᵐ[geMeasure α lam]
      fun x ↦ f x * g x := hu.mp <| hv.mono fun _ hvu hu' ↦ by simp [hu', hvu, mul_comm]
  rw [L2.inner_def, integral_congr_ae hae, integral_geMeasure_eq_integral_Ioo hα hlam]
  exact setIntegral_congr_fun measurableSet_Ioo fun _ _ ↦ by rw [smul_eq_mul]

/-- $\langle s_\alpha, s_\alpha \rangle_{L^2(\mathrm{GE}(\alpha, \lambda))} = 1 / \alpha^2$. -/
theorem inner_geScoreAlphaLp_self {α lam : ℝ} (hα : 0 < α) (hlam : 0 < lam) :
    ⟪geScoreAlphaLp α lam, geScoreAlphaLp α lam⟫_ℝ = 1 / α ^ 2 := by
  rw [inner_geMeasure_eq_Ioo hα hlam _ _ (coeFn_geScoreAlphaLp hα hlam)
      (coeFn_geScoreAlphaLp hα hlam), setIntegral_congr_fun measurableSet_Ioo
      (g := fun t ↦ (α * t ^ (α - 1)) * (1 / α + log t) ^ 2)
      fun t ht ↦ by rw [geScoreAlpha_comp_exp_sub hlam ht, ← sq]]
  have hint : IntegrableOn (fun t : ℝ ↦ (α * t ^ (α - 1)) * (1 / α + log t) ^ 2) (Ioo 0 1) :=
    ((integrable_geMeasure_iff_Ioo hα hlam).mp (memLp_geScoreAlpha hα hlam).integrable_sq
      ).congr_fun (fun t ht ↦ by dsimp; rw [geScoreAlpha_comp_exp_sub hlam ht]) measurableSet_Ioo
  let F₀ : ℝ → ℝ := fun t ↦ t ^ α * ((log t) ^ 2 + 1 / α ^ 2)
  have hderiv : ∀ t ∈ Ioo (0 : ℝ) 1, HasDerivAt F₀ ((α * t ^ (α - 1)) * (1 / α + log t) ^ 2) t :=
    fun t ht ↦ by
    have hlog : HasDerivAt (fun u : ℝ ↦ (log u) ^ 2 + 1 / α ^ 2) (2 * log t * t⁻¹) t :=
      (((hasDerivAt_log ht.1.ne').pow 2).add_const _).congr_deriv (by simp)
    refine ((Real.hasDerivAt_rpow_const (Or.inl ht.1.ne')).mul hlog).congr_deriv ?_
    have hr : t ^ α * t⁻¹ = t ^ (α - 1) := by rw [← rpow_neg_one, ← rpow_add ht.1, sub_eq_add_neg]
    have halg : α * t ^ (α - 1) * ((log t) ^ 2 + 1 / α ^ 2) + t ^ (α - 1) * (2 * log t) =
        α * t ^ (α - 1) * (1 / α + log t) ^ 2 := by field_simp [hα.ne']; ring
    linear_combination (2 * log t) * hr + halg
  have ht2 : Tendsto (fun t : ℝ ↦ t ^ α * (log t) ^ 2) (𝓝[>] 0) (𝓝 0) := by
    have h := tendsto_log_mul_rpow_nhdsGT_zero (by positivity : 0 < α / 2)
    simpa only [mul_zero] using (h.mul h).congr' (eventually_nhdsWithin_of_forall fun (t : ℝ)
      (ht : 0 < t) ↦ by
      rw [← sq, mul_pow, sq (t ^ (α / 2)), ← Real.rpow_add ht, add_halves]; ring)
  have h0 : Tendsto F₀ (𝓝[>] 0) (𝓝 0) := by
    change Tendsto (fun t : ℝ ↦ t ^ α * ((log t) ^ 2 + 1 / α ^ 2)) (𝓝[>] 0) (𝓝 0)
    simpa only [zero_mul, add_zero, mul_add] using ht2.add ((tendsto_rpow0 hα).mul_const _)
  have h1 : Tendsto F₀ (𝓝[<] 1) (𝓝 (1 / α ^ 2)) := by
    simpa [F₀] using (by fun_prop (disch := norm_num) : ContinuousAt F₀ 1).tendsto.mono_left
      nhdsWithin_le_nhds
  simpa [intervalIntegral.integral_of_le zero_le_one, integral_Ioc_eq_integral_Ioo] using
    intervalIntegral.integral_eq_sub_of_hasDerivAt_of_tendsto zero_lt_one hderiv
      ((intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one).mpr hint) h0 h1

/-- $\langle s_\alpha, s_\lambda \rangle_{L^2(\mathrm{GE}(\alpha, \lambda))} =
\frac{\psi(2) - \psi(\alpha + 1)}{\lambda(\alpha - 1)}$ for $\alpha > 0, \alpha \neq 1$. -/
theorem inner_geScoreAlphaLp_geScoreLambdaLp {α lam : ℝ} (hα : 0 < α) (hα1 : α ≠ 1)
    (hlam : 0 < lam) : ⟪geScoreAlphaLp α lam, geScoreLambdaLp α lam⟫_ℝ =
      (digamma 2 - digamma (α + 1)) / (lam * (α - 1)) := by
  rw [inner_geMeasure_eq_Ioo hα hlam _ _ (coeFn_geScoreAlphaLp hα hlam)
    (coeFn_geScoreLambdaLp hα hlam)]
  have ht_int : IntegrableOn (fun t : ℝ ↦ t ^ (α - 1) * ((1 / α + log t) *
      geScoreLambdaReduced α t)) (Ioo 0 1) := by
    refine IntegrableOn.congr_fun (((integrable_geMeasure_iff_Ioo hα hlam).mp
      ((memLp_geScoreAlpha hα hlam).integrable_mul (memLp_geScoreLambda hα hlam))).const_mul
      (lam / α)) (fun t ht ↦ ?_) measurableSet_Ioo
    dsimp [Pi.mul_apply]; rw [geScoreAlpha_comp_exp_sub hlam ht,
      geScoreLambda_comp_exp_sub hlam ht]; field_simp [hα.ne', hlam.ne']
  have hstep := Real.integrableOn_rpow_sub_two_mul_one_sub_mul_log_one_sub hα
  have hftc := integral_Ioo_zero_one_eq_zero_of_tendsto (fun _ ht ↦ hasDerivAt_geF1 ht)
    (ht_int.sub hstep) (tendsto_geF1_nhdsGT_zero hα) tendsto_geF1_nhdsLT_one
  rw [integral_sub ht_int hstep] at hftc
  rw [setIntegral_congr_fun measurableSet_Ioo (g := fun t ↦ (α / lam) * (t ^ (α - 1) *
      ((1 / α + log t) * geScoreLambdaReduced α t))) fun t ht ↦ by
      rw [geScoreAlpha_comp_exp_sub hlam ht, geScoreLambda_comp_exp_sub hlam ht]; ring,
    integral_const_mul, sub_eq_zero.mp hftc,
    Real.integral_rpow_sub_two_mul_one_sub_mul_log_one_sub hα hα1]
  have hα1' : α - 1 ≠ 0 := sub_ne_zero.mpr hα1; field_simp [hα.ne', hlam.ne', hα1']

/-- $\langle s_\lambda, s_\lambda \rangle_{L^2(\mathrm{GE}(\alpha, \lambda))} =
\mathrm{geFisherLambdaScale}(\alpha) / \lambda^2$ for $\alpha > 0, \alpha \neq 1, 2$. -/
theorem inner_geScoreLambdaLp_self {α lam : ℝ} (hα : 0 < α) (hα1 : α ≠ 1) (hα2 : α ≠ 2)
    (hlam : 0 < lam) :
    ⟪geScoreLambdaLp α lam, geScoreLambdaLp α lam⟫_ℝ = geFisherLambdaScale α / lam ^ 2 := by
  rw [inner_geMeasure_eq_Ioo hα hlam _ _ (coeFn_geScoreLambdaLp hα hlam)
    (coeFn_geScoreLambdaLp hα hlam)]
  have hi0 : IntegrableOn (fun t : ℝ ↦ t ^ (α - 1)) (Ioo 0 1) :=
    (intervalIntegral.integrableOn_Ioo_rpow_iff zero_lt_one).mpr (by linarith)
  have hi1 := (Real.integrableOn_rpow_sub_one_mul_log_one_sub hα).const_mul 2
  have hi2 := (Real.integrableOn_rpow_sub_one_mul_sq_log_one_sub hα).const_mul (α ^ 2)
  have hi3 := (Real.integrableOn_rpow_sub_two_mul_one_sub_mul_log_one_sub hα).const_mul
    (2 * (α - 1))
  have hi4 := (Real.integrableOn_rpow_sub_two_mul_sq_log_one_sub hα).const_mul (α ^ 2 - 1)
  have hi5 := (Real.integrableOn_rpow_sub_three_mul_one_sub_mul_sq_log_one_sub hα).const_mul
    ((α - 1) ^ 2)
  have hcongr : EqOn (fun t : ℝ ↦ (α * t ^ (α - 1)) * (geScoreLambda α lam (-log (1 - t) / lam) *
      geScoreLambda α lam (-log (1 - t) / lam))) (fun t : ℝ ↦ (α / lam ^ 2) * (t ^ (α - 1) +
      2 * (t ^ (α - 1) * log (1 - t)) + α ^ 2 * (t ^ (α - 1) * (log (1 - t)) ^ 2) -
      2 * (α - 1) * (t ^ (α - 2) * (1 - t) * log (1 - t)) - (α ^ 2 - 1) * (t ^ (α - 2) *
      (log (1 - t)) ^ 2) + (α - 1) ^ 2 * (t ^ (α - 3) * (1 - t) * (log (1 - t)) ^ 2)))
      (Ioo 0 1) := fun t ht ↦ by
    have hr1 : t ^ (α - 2) = t ^ (α - 1) * t⁻¹ := by
      rw [← rpow_neg_one, ← rpow_add ht.1]; congr 1; ring
    have hr2 : t ^ (α - 3) = t ^ (α - 1) * (t ^ 2)⁻¹ := by
      rw [← rpow_natCast t 2, ← rpow_neg ht.1.le, ← rpow_add ht.1]; congr 1; ring
    dsimp; rw [geScoreLambda_comp_exp_sub hlam ht]; dsimp [geScoreLambdaReduced]; rw [hr1, hr2]
    field_simp [ht.1.ne', hlam.ne']; ring
  have hi0_eq : ∫ t in Ioo (0 : ℝ) 1, t ^ (α - 1) = 1 / α := by
    rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le zero_le_one,
      integral_rpow (Or.inl (by linarith)), sub_add_cancel, one_rpow, zero_rpow hα.ne', sub_zero]
  have hdα : digamma (α + 1) = digamma α + 1 / α :=
    digamma_apply_add_one fun m _ ↦ by linarith [Nat.cast_nonneg (α := ℝ) m]
  have hpα : polygamma 1 (α + 1) = polygamma 1 α - 1 / α ^ 2 :=
    (Real.polygamma_add_one_of_pos le_rfl hα).trans (by norm_num [Nat.factorial_one]; ring)
  have hdig2 : digamma 2 = 1 - eulerMascheroniConstant := by
    have h := digamma_apply_add_one (x := 1) fun m _ ↦ by linarith [Nat.cast_nonneg (α := ℝ) m]
    rw [show (1 : ℝ) + 1 = 2 by norm_num, digamma_one] at h; norm_num at h; linarith
  have hs1 := integral_add hi0 hi1; have hs2 := integral_add (hi0.add hi1) hi2
  have hs3 := integral_sub ((hi0.add hi1).add hi2) hi3
  have hs4 := integral_sub (((hi0.add hi1).add hi2).sub hi3) hi4
  have hs5 := integral_add ((((hi0.add hi1).add hi2).sub hi3).sub hi4) hi5
  simp only [Pi.add_apply, Pi.sub_apply] at hs1 hs2 hs3 hs4 hs5
  rw [setIntegral_congr_fun measurableSet_Ioo hcongr, integral_const_mul, hs5, hs4, hs3, hs2, hs1,
    integral_const_mul, integral_const_mul, integral_const_mul, integral_const_mul,
    integral_const_mul, hi0_eq, Real.integral_rpow_sub_one_mul_log_one_sub hα,
    Real.integral_rpow_sub_one_mul_sq_log_one_sub hα,
    Real.integral_rpow_sub_two_mul_one_sub_mul_log_one_sub hα hα1,
    Real.integral_rpow_sub_two_mul_sq_log_one_sub hα hα1,
    Real.integral_rpow_sub_three_mul_one_sub_mul_sq_log_one_sub hα hα1 hα2,
    geFisherLambdaScale_def, ← polygamma_one α, hdα, hpα, hdig2]
  have hα1' : α - 1 ≠ 0 := sub_ne_zero.mpr hα1; have hα2' : α - 2 ≠ 0 := sub_ne_zero.mpr hα2
  field_simp [hα.ne', hα1', hα2', hlam.ne']; ring

/-- Exact single-observation Fisher matrix identity. -/
theorem fisherMatrix_geScoreOp_eq {α lam : ℝ} (hα : 0 < α) (hα1 : α ≠ 1) (hα2 : α ≠ 2)
    (hlam : 0 < lam) :
    InformationTheory.fisherMatrix (geScoreOp α lam) = geFisherInfoMatrix 1 α lam := by
  ext i j; revert i j
  refine Fin.forall_fin_two.mpr ⟨Fin.forall_fin_two.mpr ⟨?_, ?_⟩, Fin.forall_fin_two.mpr ⟨?_, ?_⟩⟩
    <;> simp only [InformationTheory.fisherMatrix_apply, geScoreOp_single_zero,
      geScoreOp_single_one, geFisherInfoMatrix_zero_zero, geFisherInfoMatrix_zero_one,
      geFisherInfoMatrix_one_zero, geFisherInfoMatrix_one_one, Nat.cast_one]
  · exact inner_geScoreAlphaLp_self hα hlam
  · rw [inner_geScoreAlphaLp_geScoreLambdaLp hα hα1 hlam, one_mul]
  · rw [real_inner_comm, inner_geScoreAlphaLp_geScoreLambdaLp hα hα1 hlam, one_mul]
  · rw [inner_geScoreLambdaLp_self hα hα1 hα2 hlam]; ring

/-! ### Section 5: Sample i.i.d. scaling, positive definiteness, Jeffreys proportionality -/

/-- Product measure of an i.i.d. size-$n$ sample from $\mathrm{GE}(\alpha, \lambda)$. -/
def geSampleMeasure (n : ℕ) (α lam : ℝ) : Measure (Fin n → ℝ) :=
  Measure.pi fun _ ↦ geMeasure α lam
theorem geSampleMeasure_def (n : ℕ) (α lam : ℝ) :
    geSampleMeasure n α lam = Measure.pi fun _ ↦ geMeasure α lam := (rfl)
theorem isProbabilityMeasure_geSampleMeasure (n : ℕ) {α lam : ℝ} (hα : 0 < α) (hlam : 0 < lam) :
    IsProbabilityMeasure (geSampleMeasure n α lam) := by
  have := isProbabilityMeasure_geMeasure hα hlam; rw [geSampleMeasure_def]; infer_instance
private lemma mp_eval_geSample (n : ℕ) {α lam : ℝ} (hα : 0 < α) (hlam : 0 < lam) (i : Fin n) :
    MeasurePreserving (Function.eval i) (geSampleMeasure n α lam) (geMeasure α lam) := by
  have := isProbabilityMeasure_geMeasure hα hlam; exact geSampleMeasure_def n α lam ▸
    measurePreserving_eval _ i

/-- Continuous linear score operator on an i.i.d. sample of size $n$ from
$\mathrm{GE}(\alpha, \lambda)$. -/
def geSampleScoreOp (n : ℕ) (α lam : ℝ) :
    (Fin 2 → ℝ) →L[ℝ] Lp ℝ 2 (geSampleMeasure n α lam) := by
  classical
  exact if h : 0 < α ∧ 0 < lam then (∑ i : Fin n, (Lp.compMeasurePreservingₗᵢ ℝ
    (Function.eval i) (mp_eval_geSample n h.1 h.2 i)).toContinuousLinearMap).comp
    (geScoreOp α lam) else 0
private lemma coeFn_geSampleScoreOp {n : ℕ} {α lam : ℝ} (hα : 0 < α) (hlam : 0 < lam)
    (v : Fin 2 → ℝ) : (geSampleScoreOp n α lam v : (Fin n → ℝ) → ℝ) =ᵐ[geSampleMeasure n α lam]
      fun x : Fin n → ℝ ↦ ∑ i : Fin n, (geScoreOp α lam v) (x i) := by
  rw [show geSampleScoreOp n α lam = (∑ i : Fin n, (Lp.compMeasurePreservingₗᵢ ℝ (Function.eval i)
    (mp_eval_geSample n hα hlam i)).toContinuousLinearMap).comp (geScoreOp α lam) by
    classical exact dite_eq_left_of_eq_true (eq_true ⟨hα, hlam⟩),
    ContinuousLinearMap.comp_apply, sum_apply]
  filter_upwards [Lp.coeFn_fun_finsetSum Finset.univ fun i ↦ Lp.compMeasurePreserving _
      (mp_eval_geSample n hα hlam i) (geScoreOp α lam v), ae_all_iff.mpr fun i ↦
      Lp.coeFn_compMeasurePreserving (geScoreOp α lam v) (mp_eval_geSample n hα hlam i)]
    with x h1 h2
  exact h1.trans (Finset.sum_congr rfl fun i _ ↦ h2 i)
private lemma coeFn_cast {Ω : Type*} [MeasurableSpace Ω] {P₁ P₂ : Measure Ω} (hP : P₁ = P₂)
    (u : Lp ℝ 2 P₂) : ((hP.symm ▸ u : Lp ℝ 2 P₁) : Ω → ℝ) =ᵐ[P₁] u := by subst hP; rfl
private lemma ae_cast {Ω : Type*} [MeasurableSpace Ω] {P₁ P₂ : Measure Ω} (hP : P₁ = P₂)
    (u : Lp ℝ 2 P₂) {g : Ω → ℝ} (hg : g =ᵐ[P₂] u) :
    g =ᵐ[P₁] ((hP.symm ▸ u : Lp ℝ 2 P₁) : Ω → ℝ) := by subst hP; exact hg
private lemma dqm_cast {Ω : Type*} [MeasurableSpace Ω] {P₁ P₂ Q : Measure Ω} (hP : P₁ = P₂)
    (t : ℝ) (u : Lp ℝ 2 P₂) : MeasureTheory.dqmRemainderSq P₁ Q t (hP.symm ▸ u) =
      MeasureTheory.dqmRemainderSq P₂ Q t u := by subst hP; rfl
private lemma norm_cast {Ω : Type*} [MeasurableSpace Ω] {P₁ P₂ : Measure Ω} (hP : P₁ = P₂)
    (u : Lp ℝ 2 P₂) : ‖hP.symm ▸ u‖ = ‖u‖ := by subst hP; rfl
private lemma ge_path0 (α lam : ℝ) (v : Fin 2 → ℝ) : geMeasure ((![α, lam] + (0 : ℝ) • v) 0)
    ((![α, lam] + (0 : ℝ) • v) 1) = geMeasure α lam := by simp
private lemma geS_path0 (n : ℕ) (α lam : ℝ) (v : Fin 2 → ℝ) : geSampleMeasure n
    ((![α, lam] + (0 : ℝ) • v) 0) ((![α, lam] + (0 : ℝ) • v) 1) = geSampleMeasure n α lam := by
  simp
private lemma hasScoreAt_ge_path {α lam : ℝ} (hα : 0 < α) (hlam : 0 < lam) (v : Fin 2 → ℝ) :
    InformationTheory.HasScoreAt (fun t : ℝ ↦ geMeasure ((![α, lam] + t • v) 0)
      ((![α, lam] + t • v) 1)) 0 ((ge_path0 α lam v).symm ▸ geScoreOp α lam v) := by
  have hdir := InformationTheory.hasDirectionalScoreAt_iff.mp
    (InformationTheory.hasLinearScoreOpAt_iff.mp (hasLinearScoreOpAt_geMeasure hα hlam) v)
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at hdir
  refine InformationTheory.hasScoreAt_iff.mpr ⟨ge_path0 α lam v ▸
    isProbabilityMeasure_geMeasure hα hlam, by simpa only [zero_add] using hdir.2.1,
    hdir.2.2.congr' (Eventually.of_forall fun t ↦ by
      dsimp only; rw [zero_add, dqm_cast (ge_path0 α lam v)]; rfl)⟩
private lemma hasScoreAt_geSample_path (n : ℕ) {α lam : ℝ} (hα : 0 < α) (hlam : 0 < lam)
    (v : Fin 2 → ℝ) : InformationTheory.HasScoreAt (fun t : ℝ ↦ geSampleMeasure n
      ((![α, lam] + t • v) 0) ((![α, lam] + t • v) 1)) 0 ((geS_path0 n α lam v).symm ▸
      geSampleScoreOp n α lam v) := by
  have hs1 := hasScoreAt_ge_path hα hlam v; have := hs1.isProbabilityMeasure
  refine (hs1.pi (ι := Fin n)).congr_nhds (Eventually.of_forall fun _ ↦
      (geSampleMeasure_def n _ _).symm) (((MemLp.coeFn_toLp (hs1.memLp_pi_sum (Fin n))).trans
      (h := fun ω : Fin n → ℝ ↦ ∑ i : Fin n, (geScoreOp α lam v) (ω i)) ?_).trans ?_)
  · filter_upwards [ae_all_iff.mpr fun i ↦ (measurePreserving_eval _ i).quasiMeasurePreserving
      |>.ae_eq_comp (coeFn_cast (ge_path0 α lam v) (geScoreOp α lam v))] with ω hω
    exact Finset.sum_congr rfl fun i _ ↦ hω i
  · rw [← geSampleMeasure_def]
    exact ae_cast (geS_path0 n α lam v) _ (coeFn_geSampleScoreOp (n := n) hα hlam v).symm

/-- Quadratic-mean differentiability for an i.i.d. size-$n$ sample from
$\mathrm{GE}(\alpha, \lambda)$. -/
theorem hasLinearScoreOpAt_geSampleMeasure (n : ℕ) {α lam : ℝ} (hα : 0 < α) (hlam : 0 < lam) :
    InformationTheory.HasLinearScoreOpAt (fun θ : Fin 2 → ℝ ↦ geSampleMeasure n (θ 0) (θ 1))
      ![α, lam] (geSampleScoreOp n α lam) := by
  refine InformationTheory.hasLinearScoreOpAt_iff.mpr fun v ↦ ?_
  have hs := InformationTheory.hasScoreAt_iff.mp (hasScoreAt_geSample_path n hα hlam v)
  exact InformationTheory.hasDirectionalScoreAt_iff.mpr ⟨isProbabilityMeasure_geSampleMeasure n
    hα hlam, by simpa only [zero_add] using hs.2.1, hs.2.2.congr' (Eventually.of_forall fun t ↦
    by dsimp only; rw [zero_add, dqm_cast (geS_path0 n α lam v)]; rfl)⟩

/-- Exact $n$-fold Fisher matrix identity via tensorization. -/
theorem fisherMatrix_geSampleScoreOp_eq (n : ℕ) {α lam : ℝ} (hα : 0 < α) (hα1 : α ≠ 1)
    (hα2 : α ≠ 2) (hlam : 0 < lam) :
    InformationTheory.fisherMatrix (geSampleScoreOp n α lam) = geFisherInfoMatrix n α lam := by
  have hnsq (v : Fin 2 → ℝ) :
      ‖geSampleScoreOp n α lam v‖ ^ 2 = (n : ℝ) * ‖geScoreOp α lam v‖ ^ 2 := by
    have h1 := hasScoreAt_ge_path hα hlam v; have hs := hasScoreAt_geSample_path n hα hlam v
    have hfi := h1.fisherInfo_pi (ι := Fin n)
    rw [InformationTheory.fisherInfo_congr_nhds (Eventually.of_forall fun _ ↦
        (geSampleMeasure_def n _ _).symm), hs.fisherInfo_eq, h1.fisherInfo_eq, Fintype.card_fin,
      norm_cast (ge_path0 α lam v), norm_cast (geS_path0 n α lam v), ← ENNReal.ofReal_natCast,
      ← ENNReal.ofReal_mul (Nat.cast_nonneg n)] at hfi
    simpa [ENNReal.toReal_ofReal (sq_nonneg _), ENNReal.toReal_ofReal (by positivity :
      0 ≤ (n : ℝ) * ‖geScoreOp α lam v‖ ^ 2)] using congrArg ENNReal.toReal hfi
  have hinner (v w : Fin 2 → ℝ) : ⟪geSampleScoreOp n α lam v, geSampleScoreOp n α lam w⟫_ℝ =
      (n : ℝ) * ⟪geScoreOp α lam v, geScoreOp α lam w⟫_ℝ := by
    simp only [real_inner_eq_norm_add_mul_self_sub_norm_mul_self_sub_norm_mul_self_div_two,
      ← map_add, ← sq, hnsq]; ring
  rw [show InformationTheory.fisherMatrix (geSampleScoreOp n α lam) = (n : ℝ) •
      InformationTheory.fisherMatrix (geScoreOp α lam) by ext i j; simp
      [InformationTheory.fisherMatrix_apply, hinner], fisherMatrix_geScoreOp_eq hα hα1 hα2 hlam]
  ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.smul_apply, smul_eq_mul] <;> ring

/-- Linear independence of the $\mathrm{GE}(\alpha, \lambda)$ score components. -/
theorem injective_geScoreOp {α lam : ℝ} (hα : 0 < α) (hlam : 0 < lam) :
    Function.Injective (geScoreOp α lam) := by
  have := isProbabilityMeasure_geMeasure hα hlam; rw [injective_iff_map_eq_zero]; intro v hv
  set a := v 0; set b := v 1
  let f : ℝ → ℝ := fun x ↦ a * geScoreAlpha α lam x + b * geScoreLambda α lam x
  have hae : ∀ᵐ x ∂volume, x ∈ Ioi (0 : ℝ) → f x = 0 := by
    filter_upwards [Measure.ae_rnDeriv_ne_zero_imp_of_ae volume ((coeFn_geScoreOp hα hlam v
      ).symm.trans (hv ▸ Lp.coeFn_zero ℝ 2 (geMeasure α lam))), rnDeriv_geMeasure α lam]
      with x hxr hxe hx
    exact hxr (hxe ▸ gePDF_def α lam x ▸ (ENNReal.ofReal_pos.mpr (gePDFReal_pos hα hlam hx)).ne')
  have hfc : ContinuousOn f (Ioi 0) := (by fun_prop (disch := intro x hx; exact
    (one_sub_exp_neg_mul_pos hlam hx).ne') : ContinuousOn (fun x : ℝ ↦ a * (1 / α + log
      (1 - exp (-lam * x))) + b * (1 / lam + (α - 1) * x * exp (-lam * x) /
      (1 - exp (-lam * x)) - x)) (Ioi 0)).congr fun x hx ↦ by
      simp only [f, geScoreAlpha_of_pos hx, geScoreLambda_of_pos hx]
  have hfz : ∀ x ∈ Ioi (0 : ℝ), f x = 0 := fun x hx ↦ by_contra fun hfx ↦ by
    obtain ⟨δ, hδ, hb⟩ := Metric.continuousOn_iff.mp hfc x hx |f x| (abs_pos.mpr hfx)
    exact ((isOpen_Ioi.inter Metric.isOpen_ball).measure_pos volume ⟨x, hx,
      Metric.mem_ball_self hδ⟩).ne' (measure_mono_null (fun y hy ↦ by
        simp only [Set.mem_ofPred_eq, not_imp]; refine ⟨hy.1, fun h0 ↦ lt_irrefl |f x| ?_⟩
        simpa [h0, dist_zero_left, Real.norm_eq_abs] using hb y hy.1 hy.2) (ae_iff.mp hae))
  have hb0 : b = 0 := by
    have hden : Tendsto (fun x : ℝ ↦ 1 - exp (-lam * x)) atTop (𝓝 1) := by
      simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub (tendsto_exp_atBot.comp
        (Tendsto.const_mul_atTop_of_neg (neg_lt_zero.mpr hlam) tendsto_id))
    have hxexp : Tendsto (fun x : ℝ ↦ x * exp (-lam * x)) atTop (𝓝 0) :=
      (show Tendsto (fun x : ℝ ↦ lam⁻¹ * ((lam * x) * exp (-(lam * x)))) atTop (𝓝 0) from by
        simpa using ((Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 1).comp
          (Tendsto.const_mul_atTop hlam tendsto_id)).const_mul lam⁻¹).congr'
        (Eventually.of_forall fun _ ↦ by field_simp [hlam.ne'])
    have hlim : Tendsto (fun x : ℝ ↦ f x * x⁻¹) atTop (𝓝 (-b)) := by
      have h1 := (((((tendsto_const_nhds (x := 1 / α)).add (hden.log one_ne_zero)).const_mul
        a).add (((tendsto_const_nhds (x := 1 / lam)).add ((hxexp.const_mul (α - 1)).div hden
        one_ne_zero)).const_mul b)).mul tendsto_inv_atTop_zero).sub_const b
      rw [mul_zero, zero_sub] at h1
      exact h1.congr' (Filter.eventually_of_mem (eventually_gt_atTop (0 : ℝ)) fun x hx ↦ by
        dsimp [f, Pi.div_apply]; rw [geScoreAlpha_of_pos hx, geScoreLambda_of_pos hx,
          ← mul_assoc (α - 1) x]; linear_combination b * mul_inv_cancel₀ hx.ne')
    exact neg_eq_zero.mp (tendsto_nhds_unique hlim ((tendsto_const_nhds (x := 0)).congr'
      (Filter.eventually_of_mem (eventually_gt_atTop (0 : ℝ)) fun x hx ↦
        (mul_eq_zero_of_left (hfz x hx) _).symm)))
  have ha0 : a = 0 := by
    have he (c : ℝ) (hc : 0 < c) : 1 - exp (-lam * (log c / lam)) = 1 - c⁻¹ := by
      rw [show -lam * (log c / lam) = -log c by field_simp [hlam.ne'], exp_neg, exp_log hc]
    have hx (c : ℝ) (hc : 1 < c) : 0 < log c / lam := div_pos (log_pos hc) hlam
    have h1 := hfz _ (hx 2 one_lt_two); have h2 := hfz _ (hx 3 (by norm_num))
    simp only [f, hb0, zero_mul, add_zero, geScoreAlpha_of_pos (hx 2 one_lt_two),
      geScoreAlpha_of_pos (hx 3 (by norm_num)), he 2 (by norm_num), he 3 (by norm_num)] at h1 h2
    exact (mul_eq_zero.mp (by linarith : a * (log (1 - 2⁻¹) - log (1 - 3⁻¹)) = 0)).resolve_right
      (sub_ne_zero.mpr (log_lt_log (by norm_num) (by norm_num)).ne)
  ext i; fin_cases i <;> simp [a, b, ha0, hb0]

/-- Strict positive definiteness of `geFisherInfoMatrix n α lam`. -/
theorem posDef_geFisherInfoMatrix {n : ℕ} (hn : 1 ≤ n) {α lam : ℝ} (hα : 0 < α) (hα1 : α ≠ 1)
    (hα2 : α ≠ 2) (hlam : 0 < lam) : (geFisherInfoMatrix n α lam).PosDef := by
  have h1 : (geFisherInfoMatrix 1 α lam).PosDef := (fisherMatrix_geScoreOp_eq hα hα1 hα2 hlam
    ).symm ▸ (InformationTheory.posDef_fisherMatrix_iff_injective (geScoreOp α lam)).mpr
      (injective_geScoreOp hα hlam)
  rw [Matrix.posDef_iff_dotProduct_mulVec]
  refine ⟨Matrix.isHermitian_iff_isSymm.mpr (isSymm_geFisherInfoMatrix n α lam), fun x hx ↦ ?_⟩
  rw [show geFisherInfoMatrix n α lam = (n : ℝ) • geFisherInfoMatrix 1 α lam by
      ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.smul_apply, smul_eq_mul] <;> ring,
    Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul]
  exact mul_pos (by exact_mod_cast hn) ((Matrix.posDef_iff_dotProduct_mulVec.mp h1).2 hx)

/-- Positivity of the $(2, 2)$ scale factor `geFisherLambdaScale α`. -/
theorem geFisherLambdaScale_pos {α : ℝ} (hα : 0 < α) (hα2 : α ≠ 2) :
    0 < geFisherLambdaScale α := by
  by_cases hα1 : α = 1
  · subst hα1; rw [geFisherLambdaScale_one]; exact one_pos
  · simpa using (posDef_geFisherInfoMatrix (n := 1) le_rfl hα hα1 hα2 one_pos).diag_pos (i := 1)

/-- Proportionality of the independence Jeffreys prior to the square root of the diagonal
entries of the Fisher information matrix. -/
theorem indepJeffreysPrior_prop_sqrt_diag {n : ℕ} (hn : 1 ≤ n) {α lam : ℝ} (hα : 0 < α)
    (hα1 : α ≠ 1) (hα2 : α ≠ 2) (hlam : 0 < lam) :
    sqrt (geFisherInfoMatrix n α lam 0 0) * sqrt (geFisherInfoMatrix n α lam 1 1) =
      (n : ℝ) * sqrt (geFisherLambdaScale α) * indepJeffreysPrior α lam ∧
      0 < (n : ℝ) * sqrt (geFisherLambdaScale α) := by
  have hpos : 0 < geFisherLambdaScale α := by
    have hd := (posDef_geFisherInfoMatrix hn hα hα1 hα2 hlam).diag_pos (i := 1)
    rw [geFisherInfoMatrix_one_one] at hd; exact (mul_pos_iff_of_pos_left (by positivity)).mp hd
  refine ⟨?_, mul_pos (by exact_mod_cast hn) (sqrt_pos.mpr hpos)⟩
  rw [sqrt_geFisherInfoMatrix_zero_zero n hα lam, sqrt_geFisherInfoMatrix_one_one n α hlam,
    sqrt_mul (Nat.cast_nonneg n), indepJeffreysPrior_def, show (sqrt (n : ℝ) / α) *
      (sqrt (n : ℝ) * sqrt (geFisherLambdaScale α) / lam) = (sqrt (n : ℝ) * sqrt (n : ℝ)) *
      sqrt (geFisherLambdaScale α) * (1 / (α * lam)) by ring, mul_self_sqrt (Nat.cast_nonneg n)]

end Papers.arxiv_2309_13432

