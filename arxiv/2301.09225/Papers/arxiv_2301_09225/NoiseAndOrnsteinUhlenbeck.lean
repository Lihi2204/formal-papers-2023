module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Max-Olivier Hongler, Daniele Rinaldo,
   "Skew-Normal Diffusions", arXiv:2301.09225 (v4), https://arxiv.org/abs/2301.09225. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.Diffusion.DoobTransform
public import PaperLib.Probability.Diffusion.LampertiTransform
public import PaperLib.Probability.Distributions.ExtendedSkewNormal
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import TauCeti.Probability.BrownianMotion.Filtered

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.MeasureTheory.Function.ConditionalExpectation.PullOut
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.CharacteristicFunction.Basic
import Mathlib.Probability.Distributions.Gaussian.Real
import TauCeti.MeasureTheory.Measure.WithDensity
import TauCeti.Probability.BrownianMotion.Martingale
import TauCeti.Probability.Distributions.Gaussian.Affine
import TauCeti.Probability.Distributions.Gaussian.Moments
import TauCeti.Probability.Independence.CondExp

/-!
# Skew-Normal Noise Sources, Ornstein–Uhlenbeck Filtering, and Lamperti Transforms

Formalization of Section 4.2 (Corollary 4) and Appendix D, together with the autonomous
Lamperti-transform Doob-measure extension, of Max-Olivier Hongler and Daniele Rinaldo,
*Skew-Normal Diffusions* (`arXiv:2301.09225 (v4)`, dated 2025-11-19), under standard Lean axioms.

## Main declarations

- **OU process driven by skew-normal noise (Section 4.2, Corollary 4, Appendix D)**:
  `ouNoiseZProcess`, `ouNoiseXProcess`, `existsUnique_ouNoiseZProcess`,
  `existsUnique_ouNoiseXProcess`, `stronglyAdapted_ouNoiseZProcess`,
  `stronglyAdapted_ouNoiseXProcess`, `ouBivariateGaussianPDF`, `ouNoiseJointPDF`,
  `ouNoiseSkewCoeff`, `ouNoiseMarginalPDF`, `ouNoiseDelta_pos`, `ouNoiseJointPDF_satisfies_kfe`,
  `integral_ouNoiseJointPDF_eq_ouNoiseMarginalPDF`, `ouNoiseMarginalPDF_eq_skewNormalPDF`,
  `integral_ouNoiseMarginalPDF_eq_one`, `integral_integral_ouNoiseJointPDF_eq_one`,
  `tendsto_integral_ouNoiseMarginalPDF_nhdsGT`, `tendsto_ouNoiseSkewCoeff_nhdsGT`,
  `tendsto_ouNoiseMarginalPDF_nhdsGT`.
- **Lamperti transform extension (autonomous positive bounded $C^1$ volatility, $\psi_t = 1$,
  built on `PaperLib.Probability.Diffusion.LampertiTransform`)**:
  `lampertiDoobDensity`, `lampertiBrownianProcess`, `lampertiDoobMeasure`,
  `isProbabilityMeasure_lampertiDoobMeasure`, `map_lampertiDoobMeasure_eq`,
  `map_lampertiDoobMeasure_const_eq`, `klDiv_lampertiDoobMeasure_le`.

## Source correspondence

- `skn_new_version_final.tex` (`arXiv:2301.09225 (v4)`,
  2025-11-19): Section 4.2 (Corollary 4, Eqs. (32)–(34)) and Appendix D (Eqs. (59)–(67)), plus
  the autonomous Lamperti-transform extension of Proposition 1 (Section 2).
-/

public section

noncomputable section

open Filter InformationTheory MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal NNReal Topology Interval

namespace Papers.arxiv_2301_09225

/-! ### Auxiliary Ornstein–Uhlenbeck variance, covariance, and limit functions -/

/-- Stationary OU variance $v_-(\lambda, t) = (1 - e^{-2\lambda t}) / (2\lambda)$. -/
@[expose] def ouVarMinus (lam t : ℝ) : ℝ := (1 - Real.exp (-2 * lam * t)) / (2 * lam)

/-- Definitional formula for `ouVarMinus`. -/
theorem ouVarMinus_def (lam t : ℝ) :
    ouVarMinus lam t = (1 - Real.exp (-2 * lam * t)) / (2 * lam) := rfl
/-- Value of `ouVarMinus` at `t = 0`. -/
@[simp, grind =] theorem ouVarMinus_zero (lam : ℝ) :
    ouVarMinus lam 0 = 0 := by simp [ouVarMinus_def]
/-- Strict positivity of `ouVarMinus` for `lam > 0` and `t > 0`. -/
theorem ouVarMinus_pos {lam t : ℝ} (hlam : 0 < lam) (ht : 0 < t) : 0 < ouVarMinus lam t :=
  div_pos (sub_pos.mpr (Real.exp_lt_one_iff.mpr (by nlinarith))) (by positivity)
/-- Nonnegativity of `ouVarMinus` for `lam > 0` and `t ≥ 0`. -/
theorem ouVarMinus_nonneg {lam t : ℝ} (hlam : 0 < lam) (ht : 0 ≤ t) : 0 ≤ ouVarMinus lam t := by
  rcases ht.eq_or_lt with rfl | ht' <;> [simp; exact (ouVarMinus_pos hlam ht').le]

/-- Repulsive OU mean $m_+(\lambda, x_0, t) = x_0 e^{\lambda t}$. -/
@[expose] def ouSkewMeanPlus (lam x₀ t : ℝ) : ℝ := x₀ * Real.exp (lam * t)

/-- Definitional formula for `ouSkewMeanPlus`. -/
theorem ouSkewMeanPlus_def (lam x₀ t : ℝ) : ouSkewMeanPlus lam x₀ t = x₀ * Real.exp (lam * t) := rfl
/-- Value of `ouSkewMeanPlus` at `t = 0`. -/
@[simp, grind =] theorem ouSkewMeanPlus_zero (lam x₀ : ℝ) : ouSkewMeanPlus lam x₀ 0 = x₀ := by
  simp [ouSkewMeanPlus_def]

/-- Repulsive OU variance $v_+(\lambda, t) = (e^{2\lambda t} - 1) / (2\lambda)$. -/
@[expose] def ouSkewVarPlus (lam t : ℝ) : ℝ := (Real.exp (2 * lam * t) - 1) / (2 * lam)

/-- Definitional formula for `ouSkewVarPlus`. -/
theorem ouSkewVarPlus_def (lam t : ℝ) :
    ouSkewVarPlus lam t = (Real.exp (2 * lam * t) - 1) / (2 * lam) := rfl
/-- Value of `ouSkewVarPlus` at `t = 0`. -/
@[simp, grind =] theorem ouSkewVarPlus_zero (lam : ℝ) : ouSkewVarPlus lam 0 = 0 := by
  simp [ouSkewVarPlus_def]
/-- Strict positivity of `ouSkewVarPlus` for `lam > 0` and `t > 0`. -/
theorem ouSkewVarPlus_pos {lam t : ℝ} (hlam : 0 < lam) (ht : 0 < t) : 0 < ouSkewVarPlus lam t :=
  div_pos (sub_pos.mpr (Real.one_lt_exp_iff.mpr (by nlinarith))) (by positivity)
/-- Nonnegativity of `ouSkewVarPlus` for `lam > 0` and `t ≥ 0`. -/
theorem ouSkewVarPlus_nonneg {lam t : ℝ} (hlam : 0 < lam) (ht : 0 ≤ t) :
    0 ≤ ouSkewVarPlus lam t := by
  rcases ht.eq_or_lt with rfl | ht' <;> [simp; exact (ouSkewVarPlus_pos hlam ht').le]
/-- Exponential relation `v_+(lam, t) = exp (2 * lam * t) * v_-(lam, t)`. -/
theorem ouSkewVarPlus_eq_exp_mul_ouVarMinus (lam t : ℝ) :
    ouSkewVarPlus lam t = Real.exp (2 * lam * t) * ouVarMinus lam t := by
  rw [ouSkewVarPlus_def, ouVarMinus_def, mul_div_assoc', mul_sub, mul_one, ← Real.exp_add,
    show 2 * lam * t + -2 * lam * t = 0 by ring, Real.exp_zero]

/-- Repulsive OU standard deviation $\sigma_+(\lambda, t) = \sqrt{v_+(\lambda, t)}$. -/
@[expose] def ouSkewStdPlus (lam t : ℝ) : ℝ := Real.sqrt (ouSkewVarPlus lam t)

/-- Definitional formula for `ouSkewStdPlus`. -/
theorem ouSkewStdPlus_def (lam t : ℝ) : ouSkewStdPlus lam t = Real.sqrt (ouSkewVarPlus lam t) := rfl
/-- Value of `ouSkewStdPlus` at `t = 0`. -/
@[simp, grind =] theorem ouSkewStdPlus_zero (lam : ℝ) : ouSkewStdPlus lam 0 = 0 := by
  simp [ouSkewStdPlus_def]
/-- Strict positivity of `ouSkewStdPlus` for `lam > 0` and `t > 0`. -/
theorem ouSkewStdPlus_pos {lam t : ℝ} (hlam : 0 < lam) (ht : 0 < t) : 0 < ouSkewStdPlus lam t :=
  Real.sqrt_pos.mpr (ouSkewVarPlus_pos hlam ht)

/-- Cross-covariance integral $h(\lambda, t) = -(e^{\lambda t} - 1)/\lambda$. -/
@[expose] def ouNoiseH (lam t : ℝ) : ℝ := -(Real.exp (lam * t) - 1) / lam

/-- Definitional formula for `ouNoiseH`. -/
theorem ouNoiseH_def (lam t : ℝ) : ouNoiseH lam t = -(Real.exp (lam * t) - 1) / lam := rfl
/-- Strict positivity of `-ouNoiseH` for `lam > 0` and `t > 0`. -/
theorem neg_ouNoiseH_pos {lam t : ℝ} (hlam : 0 < lam) (ht : 0 < t) : 0 < -ouNoiseH lam t := by
  rw [ouNoiseH_def, neg_div, neg_neg]
  exact div_pos (sub_pos.mpr (Real.one_lt_exp_iff.mpr (mul_pos hlam ht))) hlam

/-- Auxiliary determinant $\Delta(\lambda, t) = t\,b(\lambda, t) - h(\lambda, t)^2$. -/
@[expose] def ouNoiseDelta (lam t : ℝ) : ℝ := t * ouSkewVarPlus lam t - ouNoiseH lam t ^ 2

/-- Definitional formula for `ouNoiseDelta`. -/
theorem ouNoiseDelta_def (lam t : ℝ) :
    ouNoiseDelta lam t = t * ouSkewVarPlus lam t - ouNoiseH lam t ^ 2 := rfl

/-- Strict positivity of $\Delta(\lambda, t) > 0$ for $\lambda > 0$ and $t > 0$. -/
theorem ouNoiseDelta_pos {lam t : ℝ} (hlam : 0 < lam) (ht : 0 < t) : 0 < ouNoiseDelta lam t := by
  rw [ouNoiseDelta_def, ouSkewVarPlus_def, ouNoiseH_def]
  set v : ℝ := lam * t / 2; have hv : 0 < v := by positivity
  let g : ℝ → ℝ := fun s ↦ s * (Real.exp s + Real.exp (-s)) - (Real.exp s - Real.exp (-s))
  have hg_d : ∀ s : ℝ, HasDerivAt g (s * (Real.exp s - Real.exp (-s))) s := fun s ↦
    (((hasDerivAt_id' s).fun_mul ((hasDerivAt_id' s).exp.fun_add
      (hasDerivAt_id' s).fun_neg.exp)).fun_sub
      ((hasDerivAt_id' s).exp.fun_sub (hasDerivAt_id' s).fun_neg.exp)).congr_deriv (by ring)
  have hg_mono : StrictMonoOn g (Ici 0) :=
    strictMonoOn_of_hasDerivWithinAt_pos (convex_Ici (0 : ℝ))
      (fun s _ ↦ (hg_d s).continuousAt.continuousWithinAt)
      (fun s _ ↦ (hg_d s).hasDerivWithinAt) fun s hs ↦ by
        rw [interior_Ici] at hs
        exact mul_pos hs.out (sub_pos.mpr (Real.exp_lt_exp.mpr (by linarith [hs.out])))
  have hgv : 0 < g v := (show g 0 = 0 by simp [g]) ▸ hg_mono (mem_Ici.mpr le_rfl)
    (mem_Ici.mpr hv.le) hv
  have hnum_pos : 0 < (2 * Real.exp v * (Real.exp (lam * t) - 1)) * g v :=
    mul_pos (mul_pos (by positivity) (sub_pos.mpr (Real.one_lt_exp_iff.mpr (mul_pos hlam ht)))) hgv
  have h2v : Real.exp v * Real.exp v = Real.exp (lam * t) := by
    rw [← Real.exp_add]; congr 1; dsimp only [v]; ring
  have hnegv : Real.exp v * Real.exp (-v) = 1 := by
    rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
  have hexp2 : Real.exp (lam * t) ^ 2 = Real.exp (2 * lam * t) := by
    rw [← Real.exp_nat_mul]; congr 1; ring
  have hgv_mul : 2 * Real.exp v * g v =
      (lam * t) * (Real.exp (lam * t) + 1) - 2 * (Real.exp (lam * t) - 1) := by
    rw [show 2 * Real.exp v * g v = (2 * v) * (Real.exp v * Real.exp v + Real.exp v * Real.exp (-v))
      - 2 * (Real.exp v * Real.exp v - Real.exp v * Real.exp (-v)) by dsimp only [g]; ring,
      show 2 * v = lam * t by dsimp only [v]; ring, h2v, hnegv]
  have hcomb : (2 * Real.exp v * (Real.exp (lam * t) - 1)) * g v = 2 * lam ^ 2 *
      (t * ((Real.exp (2 * lam * t) - 1) / (2 * lam)) - (-(Real.exp (lam * t) - 1) / lam) ^ 2) := by
    rw [show (2 * Real.exp v * (Real.exp (lam * t) - 1)) * g v =
        (Real.exp (lam * t) - 1) * (2 * Real.exp v * g v) by ring, hgv_mul,
      show (Real.exp (lam * t) - 1) * ((lam * t) * (Real.exp (lam * t) + 1) -
        2 * (Real.exp (lam * t) - 1)) = (lam * t) * (Real.exp (lam * t) ^ 2 - 1) -
        2 * (Real.exp (lam * t) - 1) ^ 2 by ring, hexp2]; field_simp [hlam.ne']
  rw [hcomb] at hnum_pos; nlinarith [sq_pos_of_pos hlam]

/-- Strict positivity of `T * ouSkewVarPlus lam t - ouNoiseH lam t ^ 2` for `0 < t < T`. -/
theorem mul_ouSkewVarPlus_sub_ouNoiseH_sq_pos {lam T t : ℝ} (hlam : 0 < lam)
    (ht : 0 < t) (htT : t < T) : 0 < T * ouSkewVarPlus lam t - ouNoiseH lam t ^ 2 := by
  have h1 := mul_pos (sub_pos.mpr htT) (ouSkewVarPlus_pos hlam ht)
  have h2 := ouNoiseDelta_pos hlam ht; rw [ouNoiseDelta_def] at h2; linarith

/-- Covariance $\mathrm{cov}(X_t, Z_t) = (1 - e^{-\lambda t}) / \lambda$. -/
@[expose] def ouNoiseCov (lam t : ℝ) : ℝ := (1 - Real.exp (-lam * t)) / lam

/-- Definitional formula for `ouNoiseCov`. -/
theorem ouNoiseCov_def (lam t : ℝ) : ouNoiseCov lam t = (1 - Real.exp (-lam * t)) / lam := rfl
/-- Exponential relation `ouNoiseCov lam t = exp (-lam * t) * (-ouNoiseH lam t)`. -/
theorem ouNoiseCov_eq_exp_mul_neg_ouNoiseH (lam t : ℝ) :
    ouNoiseCov lam t = Real.exp (-lam * t) * (-ouNoiseH lam t) := by
  rw [ouNoiseCov_def, ouNoiseH_def, neg_div, neg_neg, mul_div_assoc', mul_sub, mul_one,
    ← Real.exp_add]; simp
/-- Strict positivity of `ouNoiseCov` for `lam > 0` and `t > 0`. -/
theorem ouNoiseCov_pos {lam t : ℝ} (hlam : 0 < lam) (ht : 0 < t) : 0 < ouNoiseCov lam t :=
  ouNoiseCov_eq_exp_mul_neg_ouNoiseH lam t ▸ mul_pos (Real.exp_pos _) (neg_ouNoiseH_pos hlam ht)

/-- Correlation $\rho(\lambda, t) = \mathrm{cov}(\lambda, t) / \sqrt{v_-(\lambda, t)\,t}$. -/
@[expose] def ouNoiseCorr (lam t : ℝ) : ℝ := ouNoiseCov lam t / Real.sqrt (ouVarMinus lam t * t)

/-- Definitional formula for `ouNoiseCorr`. -/
theorem ouNoiseCorr_def (lam t : ℝ) :
    ouNoiseCorr lam t = ouNoiseCov lam t / Real.sqrt (ouVarMinus lam t * t) := rfl

/-- Strict sub-unit correlation $|\rho(\lambda, t)| < 1$ for $\lambda > 0$ and $t > 0$. -/
theorem abs_ouNoiseCorr_lt_one {lam t : ℝ} (hlam : 0 < lam) (ht : 0 < t) :
    |ouNoiseCorr lam t| < 1 := by
  have hv1 := ouVarMinus_pos hlam ht; have hcov := ouNoiseCov_pos hlam ht
  have h1 : Real.exp (-lam * t) ^ 2 = Real.exp (-2 * lam * t) := by
    rw [← Real.exp_nat_mul]; congr 1; ring
  have h2 : Real.exp (-2 * lam * t) * Real.exp (2 * lam * t) = 1 := by
    rw [← Real.exp_add, show -2 * lam * t + 2 * lam * t = 0 by ring, Real.exp_zero]
  have hdet : ouVarMinus lam t * t - ouNoiseCov lam t ^ 2 =
      Real.exp (-2 * lam * t) * ouNoiseDelta lam t := by
    rw [ouNoiseDelta_def, ouSkewVarPlus_eq_exp_mul_ouVarMinus, ouNoiseCov_eq_exp_mul_neg_ouNoiseH,
      mul_pow, neg_sq, h1, mul_sub, mul_left_comm t, ← mul_assoc _ (Real.exp (2 * lam * t)), h2,
      one_mul]; ring
  have hdet_pos : 0 < ouVarMinus lam t * t - ouNoiseCov lam t ^ 2 :=
    hdet ▸ mul_pos (Real.exp_pos _) (ouNoiseDelta_pos hlam ht)
  have hrho_pos : 0 < ouNoiseCorr lam t :=
    ouNoiseCorr_def lam t ▸ div_pos hcov (Real.sqrt_pos.mpr (mul_pos hv1 ht))
  rw [abs_of_pos hrho_pos, ouNoiseCorr_def, div_lt_one (Real.sqrt_pos.mpr (mul_pos hv1 ht))]
  exact Real.lt_sqrt_of_sq_lt (by linarith)

private lemma tendsto_exp_mul_sub_one_div (a : ℝ) :
    Tendsto (fun lam : ℝ ↦ (Real.exp (a * lam) - 1) / lam) (𝓝[>] 0) (𝓝 a) := by
  have hd : HasDerivAt (fun lam : ℝ ↦ Real.exp (a * lam)) a 0 := by
    simpa [mul_zero, Real.exp_zero] using
      ((hasDerivAt_const (0 : ℝ) a).fun_mul (hasDerivAt_id' (0 : ℝ))).exp
  exact ((hasDerivAt_iff_tendsto_slope.mp hd).mono_left (nhdsGT_le_nhdsNE (0 : ℝ))).congr
    fun lam ↦ by simp [slope, mul_zero, Real.exp_zero, sub_zero, div_eq_inv_mul]

/-- Limit of `ouVarMinus lam t` as `lam → 0+` equals `t`. -/
theorem tendsto_ouVarMinus_nhdsGT (t : ℝ) :
    Tendsto (fun lam : ℝ ↦ ouVarMinus lam t) (𝓝[>] 0) (𝓝 t) := by
  have h1 := (tendsto_exp_mul_sub_one_div (-2 * t)).neg.div_const 2
  rw [show -(-2 * t) / 2 = t by ring] at h1
  exact h1.congr fun lam ↦ by rw [ouVarMinus_def, show (-2 * t) * lam = -2 * lam * t by ring]; ring

/-- Limit of `-ouNoiseH lam t` as `lam → 0+` equals `t`. -/
theorem tendsto_neg_ouNoiseH_nhdsGT (t : ℝ) :
    Tendsto (fun lam : ℝ ↦ -ouNoiseH lam t) (𝓝[>] 0) (𝓝 t) :=
  (tendsto_exp_mul_sub_one_div t).congr fun lam ↦ by
    rw [ouNoiseH_def, show t * lam = lam * t by ring]; ring

/-- Limit of `ouSkewVarPlus lam t` as `lam → 0+` equals `t`. -/
theorem tendsto_ouSkewVarPlus_nhdsGT (t : ℝ) :
    Tendsto (fun lam : ℝ ↦ ouSkewVarPlus lam t) (𝓝[>] 0) (𝓝 t) := by
  have h1 := (tendsto_exp_mul_sub_one_div (2 * t)).div_const 2
  rw [show (2 * t) / 2 = t by ring] at h1
  exact h1.congr fun lam ↦ by rw [ouSkewVarPlus_def, show (2 * t) * lam = 2 * lam * t by ring]; ring

private lemma integral_stdGaussianPDF_mul_stdGaussianCDF_affine (a c : ℝ) :
    ∫ y : ℝ, stdGaussianPDF y * stdGaussianCDF (a * y + c) =
      stdGaussianCDF (c / Real.sqrt (1 + a ^ 2)) := by
  let τ : ℝ := c / Real.sqrt (1 + a ^ 2)
  have hτ_mul : τ * Real.sqrt (1 + a ^ 2) = c :=
    div_mul_cancel₀ c (Real.sqrt_pos.mpr (by positivity)).ne'
  rw [show (fun y : ℝ ↦ stdGaussianPDF y * stdGaussianCDF (a * y + c)) =
      fun y ↦ stdGaussianCDF τ * extendedSkewNormalPDF 0 1 a τ y from funext fun y ↦ by
    rw [extendedSkewNormalPDF_of_pos one_pos, div_one, one_mul, sub_zero, div_one, hτ_mul]
    field_simp [stdGaussianCDF_ne_zero τ],
    integral_const_mul, integral_extendedSkewNormalPDF_eq_one one_pos, mul_one]

/-! ### Ornstein–Uhlenbeck process driven by skew-normal noise (pathwise system & densities) -/

/-- Drift of the time-dependent skew-normal noise diffusion $Z_t^\pm$ on $[0, T)$. -/
@[expose] def ouNoiseZDrift (sgn T s z : ℝ) : ℝ :=
  (sgn / Real.sqrt (T - s)) * inverseMillsRatio (sgn * z / Real.sqrt (T - s))

/-- Definitional formula for `ouNoiseZDrift`. -/
theorem ouNoiseZDrift_def (sgn T s z : ℝ) : ouNoiseZDrift sgn T s z =
    (sgn / Real.sqrt (T - s)) * inverseMillsRatio (sgn * z / Real.sqrt (T - s)) := rfl

/-- Joint continuity of `ouNoiseZDrift sgn T` on `[0, T₀] × ℝ` for `T₀ < T`. -/
theorem continuousOn_ouNoiseZDrift {T T₀ : ℝ} (hT₀ : T₀ < T) (sgn : ℝ) :
    ContinuousOn (Function.uncurry (ouNoiseZDrift sgn T)) (Icc 0 T₀ ×ˢ univ) := by
  refine ContinuousOn.mul ?_ (continuous_inverseMillsRatio.comp_continuousOn ?_) <;>
    [exact continuousOn_const.div
      (continuous_sqrt.comp (continuous_const.sub continuous_fst)).continuousOn
      fun p hp ↦ (Real.sqrt_pos.mpr (sub_pos.mpr (hp.1.2.trans_lt hT₀))).ne';
     exact (continuous_const.mul continuous_snd).continuousOn.div
      (continuous_sqrt.comp (continuous_const.sub continuous_fst)).continuousOn
      fun p hp ↦ (Real.sqrt_pos.mpr (sub_pos.mpr (hp.1.2.trans_lt hT₀))).ne']

/-- Uniform spatial Lipschitz bound for `ouNoiseZDrift sgn T s` on `[0, T₀]`. -/
theorem lipschitzWith_ouNoiseZDrift {T T₀ sgn : ℝ} (hT₀ : T₀ < T)
    (hsgn : sgn = 1 ∨ sgn = -1) :
    ∀ s ∈ Icc 0 T₀, LipschitzWith ⟨(T - T₀)⁻¹, inv_nonneg.mpr (sub_pos.mpr hT₀).le⟩
      (ouNoiseZDrift sgn T s) := fun s hs ↦ LipschitzWith.of_dist_le_mul fun z₁ z₂ ↦ by
  have hsT : 0 < T - s := sub_pos.mpr (hs.2.trans_lt hT₀)
  have hsqrt_pos := Real.sqrt_pos.mpr hsT
  have hinv_le : (T - s)⁻¹ ≤ (T - T₀)⁻¹ := inv_anti₀ (sub_pos.mpr hT₀) (by linarith [hs.2])
  have hsgn_abs : |sgn| = 1 := by rcases hsgn with rfl | rfl <;> norm_num
  have hlip := abs_inverseMillsRatio_sub_le
    (sgn * z₁ / Real.sqrt (T - s)) (sgn * z₂ / Real.sqrt (T - s))
  rw [Real.dist_eq, Real.dist_eq, ouNoiseZDrift_def, ouNoiseZDrift_def, ← mul_sub, abs_mul,
    abs_div, hsgn_abs, abs_of_pos hsqrt_pos]
  have harg : |sgn * z₁ / Real.sqrt (T - s) - sgn * z₂ / Real.sqrt (T - s)| =
      |z₁ - z₂| / Real.sqrt (T - s) := by
    rw [← sub_div, ← mul_sub, abs_div, abs_mul, hsgn_abs, one_mul, abs_of_pos hsqrt_pos]
  calc (1 / Real.sqrt (T - s)) *
        |inverseMillsRatio (sgn * z₁ / Real.sqrt (T - s)) -
          inverseMillsRatio (sgn * z₂ / Real.sqrt (T - s))|
      ≤ (1 / Real.sqrt (T - s)) * (|z₁ - z₂| / Real.sqrt (T - s)) := by
          gcongr; simpa only [harg] using hlip
    _ = (T - s)⁻¹ * |z₁ - z₂| := by field_simp [hsqrt_pos.ne']; rw [Real.sq_sqrt hsT.le]
    _ ≤ (T - T₀)⁻¹ * |z₁ - z₂| := mul_le_mul_of_nonneg_right hinv_le (abs_nonneg _)

/-- Canonical pathwise skew-normal noise driver $Z_t^\pm$ on $[0, T_0]$ starting from $Z_0 = 0$. -/
@[expose] def ouNoiseZProcess (sgn T : ℝ) (w : ℝ → ℝ) (T₀ t : ℝ) : ℝ :=
  timeInhomogSDESolution (ouNoiseZDrift sgn T) T₀ 0 w t

/-- Definitional formula for `ouNoiseZProcess`. -/
theorem ouNoiseZProcess_def (sgn T : ℝ) (w : ℝ → ℝ) (T₀ t : ℝ) :
    ouNoiseZProcess sgn T w T₀ t = timeInhomogSDESolution (ouNoiseZDrift sgn T) T₀ 0 w t := rfl

/-- Ornstein–Uhlenbeck trajectory $X_t = x_0 e^{-\lambda t} + Z_t - \lambda \int_0^t
e^{-\lambda(t-s)} Z_s\,\mathrm{d}s$ driven by a continuous noise path $Z$. -/
@[expose] def ouNoiseXProcess (lam x₀ : ℝ) (Z : ℝ → ℝ) (t : ℝ) : ℝ :=
  x₀ * Real.exp (-lam * t) + Z t - lam * ∫ s in (0 : ℝ)..t, Real.exp (-lam * (t - s)) * Z s

/-- Definitional formula for `ouNoiseXProcess`. -/
theorem ouNoiseXProcess_def (lam x₀ : ℝ) (Z : ℝ → ℝ) (t : ℝ) : ouNoiseXProcess lam x₀ Z t =
    x₀ * Real.exp (-lam * t) + Z t -
      lam * ∫ s in (0 : ℝ)..t, Real.exp (-lam * (t - s)) * Z s := rfl

/-- Pathwise existence and uniqueness on $[0, T_0]$ ($0 \le T_0 < T$) for `ouNoiseZProcess`. -/
theorem existsUnique_ouNoiseZProcess {T T₀ sgn : ℝ} (hT₀_nonneg : 0 ≤ T₀) (hT₀ : T₀ < T)
    (hsgn : sgn = 1 ∨ sgn = -1) {w : ℝ → ℝ} (hw : ContinuousOn w (Icc 0 T₀)) :
    SolvesTimeInhomogAdditiveSDE (ouNoiseZDrift sgn T) T₀ 0 w (ouNoiseZProcess sgn T w T₀) ∧
      ∀ Z' : ℝ → ℝ, SolvesTimeInhomogAdditiveSDE (ouNoiseZDrift sgn T) T₀ 0 w Z' →
        EqOn Z' (ouNoiseZProcess sgn T w T₀) (Icc 0 T₀) :=
  ⟨solvesTimeInhomogAdditiveSDE_timeInhomogSDESolution hT₀_nonneg
      (continuousOn_ouNoiseZDrift hT₀ sgn) (lipschitzWith_ouNoiseZDrift hT₀ hsgn) hw,
    fun _ hZ' ↦ eqOn_of_solvesTimeInhomogAdditiveSDE hT₀_nonneg
      (continuousOn_ouNoiseZDrift hT₀ sgn) (lipschitzWith_ouNoiseZDrift hT₀ hsgn) hZ'
      (solvesTimeInhomogAdditiveSDE_timeInhomogSDESolution hT₀_nonneg
        (continuousOn_ouNoiseZDrift hT₀ sgn) (lipschitzWith_ouNoiseZDrift hT₀ hsgn) hw)⟩

/-- Pathwise existence and uniqueness on $[0, T_0]$ for `ouNoiseXProcess lam x₀ Z`. -/
theorem existsUnique_ouNoiseXProcess (lam x₀ : ℝ) {T₀ : ℝ} (hT₀ : 0 ≤ T₀) {Z : ℝ → ℝ}
    (hZ_cont : ContinuousOn Z (Icc 0 T₀)) (hZ0 : Z 0 = 0) :
    SolvesTimeInhomogAdditiveSDE (fun _ x ↦ -lam * x) T₀ x₀ Z (ouNoiseXProcess lam x₀ Z) ∧
      ∀ X' : ℝ → ℝ, SolvesTimeInhomogAdditiveSDE (fun _ x ↦ -lam * x) T₀ x₀ Z X' →
        EqOn X' (ouNoiseXProcess lam x₀ Z) (Icc 0 T₀) := by
  let Zc : ℝ → ℝ := fun s ↦ Z (max 0 (min T₀ s))
  have hZc_eq : EqOn Zc Z (Icc 0 T₀) := fun s hs ↦ by
    simp [Zc, min_eq_right hs.2, max_eq_right hs.1]
  have hZc_cont : Continuous Zc := hZ_cont.comp_continuous (continuous_const.max
    (continuous_const.min continuous_id)) fun s ↦ ⟨le_max_left _ _, max_le hT₀ (min_le_left _ _)⟩
  let g : ℝ → ℝ := fun s ↦ rexp (lam * s) * Zc s
  have hg_cont : Continuous g :=
    (Real.continuous_exp.comp (continuous_const.mul continuous_id)).mul hZc_cont
  let H : ℝ → ℝ := fun u ↦ rexp (-lam * u) * ∫ s in (0 : ℝ)..u, g s
  have hexp_d : ∀ u : ℝ, HasDerivAt (fun r : ℝ ↦ rexp (-lam * r)) (-lam * rexp (-lam * u)) u :=
    fun u ↦ (((hasDerivAt_const u (-lam)).fun_mul (hasDerivAt_id' u)).exp).congr_deriv (by ring)
  have hH_d : ∀ u : ℝ, HasDerivAt H (-lam * H u + Zc u) u := fun u ↦ by
    refine ((hexp_d u).fun_mul (hg_cont.integral_hasStrictDerivAt 0 u).hasDerivAt).congr_deriv ?_
    have hcan : rexp (-lam * u) * rexp (lam * u) = 1 := by
      rw [← exp_add, show -lam * u + lam * u = 0 by ring, exp_zero]
    dsimp only [H, g]
    rw [show (-lam * rexp (-lam * u)) * (∫ s in (0 : ℝ)..u, rexp (lam * s) * Zc s) +
        rexp (-lam * u) * (rexp (lam * u) * Zc u) = -lam * (rexp (-lam * u) *
        ∫ s in (0 : ℝ)..u, rexp (lam * s) * Zc s) + (rexp (-lam * u) * rexp (lam * u)) * Zc u
        by ring, hcan, one_mul]
  have hX_eq : EqOn (ouNoiseXProcess lam x₀ Z) (fun u ↦ x₀ * rexp (-lam * u) + Zc u - lam * H u)
      (Icc 0 T₀) := fun u hu ↦ by
    dsimp only; rw [ouNoiseXProcess_def, hZc_eq hu,
      show ∫ s in (0 : ℝ)..u, rexp (-lam * (u - s)) * Z s =
        rexp (-lam * u) * ∫ s in (0 : ℝ)..u, g s by
      rw [← intervalIntegral.integral_const_mul]
      exact intervalIntegral.integral_congr fun s hs ↦ by
        rw [uIcc_of_le hu.1] at hs; dsimp only [g]
        rw [← hZc_eq ⟨hs.1, hs.2.trans hu.2⟩, show -lam * (u - s) = -lam * u + lam * s by ring,
          exp_add]; ring]
  have hH_cont : Continuous H := (Real.continuous_exp.comp (continuous_const.mul continuous_id)).mul
    (intervalIntegral.continuous_primitive (fun a b ↦ hg_cont.intervalIntegrable a b) 0)
  have hsolve : SolvesTimeInhomogAdditiveSDE (fun _ x ↦ -lam * x) T₀ x₀ Z
      (ouNoiseXProcess lam x₀ Z) := by
    refine ⟨ContinuousOn.congr ((((continuous_const.mul (Real.continuous_exp.comp
      (continuous_const.mul continuous_id))).add hZc_cont).sub
      (continuous_const.mul hH_cont)).continuousOn) hX_eq, fun t ht ↦ ?_⟩
    rw [hZ0, sub_zero, hX_eq ht]
    have hi1 : IntervalIntegrable (fun u ↦ -lam * (x₀ * rexp (-lam * u))) volume 0 t :=
      (continuous_const.mul (continuous_const.mul (Real.continuous_exp.comp
        (continuous_const.mul continuous_id)))).intervalIntegrable 0 t
    have hi2 : IntervalIntegrable (fun u ↦ -lam * (-lam * H u + Zc u)) volume 0 t :=
      (continuous_const.mul ((continuous_const.mul hH_cont).add hZc_cont)).intervalIntegrable 0 t
    have hftc1 : ∫ u in (0 : ℝ)..t, (-lam * (x₀ * rexp (-lam * u))) = x₀ * rexp (-lam * t) - x₀ :=
      by simpa using intervalIntegral.integral_eq_sub_of_hasDerivAt (fun u _ ↦
        ((hasDerivAt_const u x₀).fun_mul (hexp_d u)).congr_deriv (by ring)) hi1
    have hftc2 : ∫ u in (0 : ℝ)..t, (-lam * (-lam * H u + Zc u)) = -lam * H t := by
      simpa [H] using intervalIntegral.integral_eq_sub_of_hasDerivAt (fun u _ ↦
        ((hasDerivAt_const u (-lam)).fun_mul (hH_d u)).congr_deriv (by ring)) hi2
    have hint_eq : ∫ u in (0 : ℝ)..t, (-lam * ouNoiseXProcess lam x₀ Z u) =
        ∫ u in (0 : ℝ)..t, (-lam * (x₀ * rexp (-lam * u)) + (-lam * (-lam * H u + Zc u))) :=
      intervalIntegral.integral_congr fun u hu ↦ by
        rw [uIcc_of_le ht.1] at hu; rw [hX_eq ⟨hu.1, hu.2.trans ht.2⟩]; ring
    dsimp only; rw [hint_eq, intervalIntegral.integral_add hi1 hi2, hftc1, hftc2, hZc_eq ht]; ring
  exact ⟨hsolve, fun X' hX' ↦ eqOn_of_solvesTimeInhomogAdditiveSDE (K := ⟨|lam|, abs_nonneg _⟩)
    hT₀ (by fun_prop) (fun _ _ ↦ LipschitzWith.of_dist_le_mul fun a b ↦ by
      rw [Real.dist_eq, Real.dist_eq, ← mul_sub, abs_mul, abs_neg]; rfl) hX' hsolve⟩

/-- Filtration measurability of `ouNoiseZProcess` at time `t ∈ [0, T₀]`. -/
theorem stronglyAdapted_ouNoiseZProcess {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {T : ℝ} {T₀ : ℝ≥0} {sgn : ℝ} (hT₀ : (T₀ : ℝ) < T)
    (hsgn : sgn = 1 ∨ sgn = -1) {w : ℝ≥0 → Ω → ℝ} (hw_adap : Adapted ℱ w)
    (hw_cont : ∀ ω, ContinuousOn (fun s : ℝ ↦ w s.toNNReal ω) (Icc 0 (T₀ : ℝ)))
    {t : ℝ} (ht : t ∈ Icc (0 : ℝ) (T₀ : ℝ)) :
    Measurable[ℱ t.toNNReal]
      (fun ω ↦ ouNoiseZProcess sgn T (fun s ↦ w s.toNNReal ω) (T₀ : ℝ) t) :=
  stronglyAdapted_timeInhomogSDESolution (continuousOn_ouNoiseZDrift hT₀ sgn)
    (lipschitzWith_ouNoiseZDrift hT₀ hsgn) hw_adap hw_cont ht

/-- Filtration measurability of `ouNoiseXProcess` driven by `ouNoiseZProcess` on `[0, T₀]`. -/
theorem stronglyAdapted_ouNoiseXProcess {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {lam x₀ T : ℝ} {T₀ : ℝ≥0} {sgn : ℝ} (hT₀ : (T₀ : ℝ) < T)
    (hsgn : sgn = 1 ∨ sgn = -1) {w : ℝ≥0 → Ω → ℝ} (hw_adap : Adapted ℱ w)
    (hw_cont : ∀ ω, ContinuousOn (fun s : ℝ ↦ w s.toNNReal ω) (Icc 0 (T₀ : ℝ)))
    {t : ℝ} (ht : t ∈ Icc (0 : ℝ) (T₀ : ℝ)) :
    Measurable[ℱ t.toNNReal] (fun ω ↦ ouNoiseXProcess lam x₀
      (ouNoiseZProcess sgn T (fun s ↦ w s.toNNReal ω) (T₀ : ℝ)) t) := by
  let Z : Ω → ℝ → ℝ := fun ω s ↦ ouNoiseZProcess sgn T (fun r ↦ w r.toNNReal ω) (T₀ : ℝ) s
  let Zc : ℝ≥0 → Ω → ℝ := fun s ω ↦ Z ω (min (s : ℝ) (T₀ : ℝ))
  have hZc_adap : Adapted ℱ Zc := fun s ↦ (stronglyAdapted_ouNoiseZProcess hT₀ hsgn hw_adap hw_cont
    ⟨le_min s.coe_nonneg T₀.coe_nonneg, min_le_right _ _⟩).mono
    (ℱ.mono (Real.toNNReal_le_iff_le_coe.mpr (min_le_left _ _))) le_rfl
  have hZc_cont : ∀ ω, ContinuousOn (fun s : ℝ ↦ Zc s.toNNReal ω) (Icc 0 (T₀ : ℝ)) := fun ω ↦
    (existsUnique_ouNoiseZProcess T₀.coe_nonneg hT₀ hsgn (hw_cont ω)).1.continuousOn.congr
      fun s hs ↦ by dsimp only [Zc, Z]; rw [Real.coe_toNNReal s hs.1, min_eq_left hs.2]
  have hlin_cont : ContinuousOn (Function.uncurry fun (_ : ℝ) (x : ℝ) ↦ -lam * x)
      (Icc 0 (T₀ : ℝ) ×ˢ univ) := by fun_prop
  have hlin_lip : ∀ s ∈ Icc 0 (T₀ : ℝ), LipschitzWith ⟨|lam|, abs_nonneg _⟩
      (fun x : ℝ ↦ -lam * x) := fun _ _ ↦ LipschitzWith.of_dist_le_mul fun a b ↦ by
    rw [Real.dist_eq, Real.dist_eq, ← mul_sub, abs_mul, abs_neg]; rfl
  have hmX := stronglyAdapted_timeInhomogSDESolution (y₀ := x₀) hlin_cont hlin_lip hZc_adap
    hZc_cont ht
  rw [show (fun ω ↦ ouNoiseXProcess lam x₀ (Z ω) t) = fun ω ↦
      timeInhomogSDESolution (fun _ x ↦ -lam * x) (T₀ : ℝ) x₀ (fun s ↦ Zc s.toNNReal ω) t from
    funext fun ω ↦ by
      have hZsol := (existsUnique_ouNoiseZProcess T₀.coe_nonneg hT₀ hsgn (hw_cont ω)).1
      have hXsol := (existsUnique_ouNoiseXProcess lam x₀ T₀.coe_nonneg hZsol.continuousOn
        (hZsol.apply_zero T₀.coe_nonneg)).1
      have hXsol' : SolvesTimeInhomogAdditiveSDE (fun _ x ↦ -lam * x) (T₀ : ℝ) x₀
          (fun s ↦ Zc s.toNNReal ω) (ouNoiseXProcess lam x₀ (Z ω)) :=
        ⟨hXsol.continuousOn, fun s hs ↦ by
          change ouNoiseXProcess lam x₀ (Z ω) s = (x₀ + ∫ u in (0 : ℝ)..s,
            -lam * ouNoiseXProcess lam x₀ (Z ω) u) + (Zc s.toNNReal ω - Zc (0 : ℝ).toNNReal ω)
          rw [show Zc s.toNNReal ω = Z ω s by dsimp only [Zc]; rw [Real.coe_toNNReal s hs.1,
            min_eq_left hs.2], show Zc (0 : ℝ).toNNReal ω = Z ω 0 by dsimp only [Zc]; simp]
          exact hXsol.eq_at hs⟩
      exact eqOn_of_solvesTimeInhomogAdditiveSDE T₀.coe_nonneg hlin_cont hlin_lip hXsol'
        (solvesTimeInhomogAdditiveSDE_timeInhomogSDESolution T₀.coe_nonneg hlin_cont hlin_lip
          (hZc_cont ω)) ht]
  exact hmX

/-- Centered bivariate Gaussian density with variances $v_1, v_2$ and correlation $\rho$. -/
@[expose] def ouBivariateGaussianPDF (v₁ v₂ rho x y : ℝ) : ℝ :=
  (2 * π * √(v₁ * v₂ * (1 - rho ^ 2)))⁻¹ *
    rexp (-(x ^ 2 / v₁ - 2 * rho * x * y / √(v₁ * v₂) + y ^ 2 / v₂) / (2 * (1 - rho ^ 2)))

/-- Definitional formula for `ouBivariateGaussianPDF`. -/
theorem ouBivariateGaussianPDF_def (v₁ v₂ rho x y : ℝ) : ouBivariateGaussianPDF v₁ v₂ rho x y =
    (2 * π * √(v₁ * v₂ * (1 - rho ^ 2)))⁻¹ *
      rexp (-(x ^ 2 / v₁ - 2 * rho * x * y / √(v₁ * v₂) + y ^ 2 / v₂) /
        (2 * (1 - rho ^ 2))) := rfl

private lemma ouBivariateGaussianPDF_split {v₁ v₂ rho : ℝ} (hv₁ : 0 < v₁) (hv₂ : 0 < v₂)
    (hrho : |rho| < 1) (x y : ℝ) :
    let w : ℝ≥0 := NNReal.mk (v₂ * (1 - rho ^ 2))
      (mul_nonneg hv₂.le (by nlinarith [abs_lt.mp hrho]))
    ouBivariateGaussianPDF v₁ v₂ rho x y = ((1 / √v₁) * stdGaussianPDF (x / √v₁)) *
      gaussianPDFReal (rho * (√v₂ / √v₁) * x) w y := by
  have h1rho : 0 < 1 - rho ^ 2 := by nlinarith [abs_lt.mp hrho]
  have hs₁ := sqrt_pos.mpr hv₁; have hs₂ := sqrt_pos.mpr hv₂
  have hc := sqrt_pos.mpr h1rho; have hs2π := sqrt_pos.mpr (by positivity : 0 < 2 * π)
  intro w
  have hpref : (2 * π * √(v₁ * v₂ * (1 - rho ^ 2)))⁻¹ =
      (1 / √v₁) * (√(2 * π))⁻¹ * (√(2 * π * (w : ℝ)))⁻¹ := by
    change _ = (1 / √v₁) * (√(2 * π))⁻¹ * (√(2 * π * (v₂ * (1 - rho ^ 2))))⁻¹
    rw [sqrt_mul (mul_pos hv₁ hv₂).le (1 - rho ^ 2), sqrt_mul hv₁.le v₂,
      sqrt_mul (by positivity) (v₂ * (1 - rho ^ 2)), sqrt_mul hv₂.le (1 - rho ^ 2)]
    field_simp [hs₁.ne', hs₂.ne', hc.ne', hs2π.ne', pi_ne_zero]; rw [sq_sqrt (by positivity)]
  have hexp : -(x ^ 2 / v₁ - 2 * rho * x * y / √(v₁ * v₂) + y ^ 2 / v₂) / (2 * (1 - rho ^ 2)) =
      -(x / √v₁) ^ 2 / 2 + -(y - rho * (√v₂ / √v₁) * x) ^ 2 / (2 * (w : ℝ)) := by
    change _ = -(x / √v₁) ^ 2 / 2 +
      -(y - rho * (√v₂ / √v₁) * x) ^ 2 / (2 * (v₂ * (1 - rho ^ 2)))
    have hc1 : 2 * rho * x * y / (√v₁ * √v₂) = 2 * rho * x * y * √v₁ * √v₂ / (v₁ * v₂) := by
      field_simp [hs₁.ne', hs₂.ne', hv₁.ne', hv₂.ne']; rw [sq_sqrt hv₁.le, sq_sqrt hv₂.le]
    have h1 : (x / √v₁) ^ 2 = x ^ 2 / v₁ := by rw [div_pow, sq_sqrt hv₁.le]
    have h2 : (y - rho * (√v₂ / √v₁) * x) ^ 2 =
        y ^ 2 - 2 * rho * x * y * √v₂ / √v₁ + rho ^ 2 * x ^ 2 * v₂ / v₁ := by
      rw [sub_sq, mul_pow, mul_pow, div_pow, sq_sqrt hv₁.le, sq_sqrt hv₂.le]; ring
    have hc2 : 2 * rho * x * y * √v₂ / √v₁ = 2 * rho * x * y * (√v₁ * √v₂) / v₁ := by
      field_simp [hs₁.ne', hv₁.ne']; rw [sq_sqrt hv₁.le]
    rw [sqrt_mul hv₁.le v₂, hc1, h1, h2, hc2]; field_simp [hv₁.ne', hv₂.ne', h1rho.ne']; ring
  rw [ouBivariateGaussianPDF, hpref, hexp, exp_add, stdGaussianPDF_eq, gaussianPDFReal_def]; ring

/-- Joint transition density of the 2D OU process driven by skew-normal noise on $t \in (0, T)$. -/
@[expose] def ouNoiseJointPDF (sgn lam T x₀ t x z : ℝ) : ℝ :=
  2 * stdGaussianCDF (sgn * z / √(T - t)) *
    ouBivariateGaussianPDF (ouVarMinus lam t) t (ouNoiseCorr lam t) (x - x₀ * rexp (-lam * t)) z

/-- Definitional formula for `ouNoiseJointPDF`. -/
theorem ouNoiseJointPDF_def (sgn lam T x₀ t x z : ℝ) : ouNoiseJointPDF sgn lam T x₀ t x z =
    2 * stdGaussianCDF (sgn * z / √(T - t)) * ouBivariateGaussianPDF (ouVarMinus lam t) t
      (ouNoiseCorr lam t) (x - x₀ * rexp (-lam * t)) z := rfl

/-- Skewness slope factor of the marginal OU skew-normal law. -/
@[expose] def ouNoiseSkewCoeff (lam T t : ℝ) : ℝ :=
  rexp (lam * t) * (-ouNoiseH lam t) /
    √(ouSkewVarPlus lam t * (T * ouSkewVarPlus lam t - ouNoiseH lam t ^ 2))

/-- Definitional formula for `ouNoiseSkewCoeff`. -/
theorem ouNoiseSkewCoeff_def (lam T t : ℝ) : ouNoiseSkewCoeff lam T t = rexp (lam * t) *
    (-ouNoiseH lam t) / √(ouSkewVarPlus lam t *
      (T * ouSkewVarPlus lam t - ouNoiseH lam t ^ 2)) := rfl

/-- Strict positivity of `ouNoiseSkewCoeff` for `lam > 0` and `0 < t < T`. -/
theorem ouNoiseSkewCoeff_pos {lam T t : ℝ} (hlam : 0 < lam) (ht : 0 < t) (htT : t < T) :
    0 < ouNoiseSkewCoeff lam T t := by
  rw [ouNoiseSkewCoeff_def]
  have h1 := neg_ouNoiseH_pos hlam ht; have h2 := ouSkewVarPlus_pos hlam ht
  have h3 := mul_ouSkewVarPlus_sub_ouNoiseH_sq_pos hlam ht htT; positivity

/-- Marginal transition probability density of the Ornstein–Uhlenbeck process driven by
skew-normal noise on $t \in (0, T)$ (Corollary 4, Eq. (33)). -/
@[expose] def ouNoiseMarginalPDF (sgn lam T x₀ t x : ℝ) : ℝ :=
  (1 / (π * √(ouVarMinus lam t))) * rexp (-(x - x₀ * rexp (-lam * t)) ^ 2 /
    (2 * ouVarMinus lam t)) *
    gaussianTailIntegral (sgn * ouNoiseSkewCoeff lam T t * (x - x₀ * rexp (-lam * t)))

/-- Definitional formula for `ouNoiseMarginalPDF`. -/
theorem ouNoiseMarginalPDF_def (sgn lam T x₀ t x : ℝ) : ouNoiseMarginalPDF sgn lam T x₀ t x =
    (1 / (π * √(ouVarMinus lam t))) * rexp (-(x - x₀ * rexp (-lam * t)) ^ 2 /
      (2 * ouVarMinus lam t)) * gaussianTailIntegral (sgn * ouNoiseSkewCoeff lam T t *
        (x - x₀ * rexp (-lam * t))) := rfl

private def ouJointGaussianFactor (lam x₀ t x z : ℝ) : ℝ :=
  (rexp (lam * t) / (2 * π * √(ouNoiseDelta lam t))) *
    rexp ((-t * (x * rexp (lam * t) - x₀) ^ 2 +
      2 * (-ouNoiseH lam t) * (x * rexp (lam * t) - x₀) * z -
      ouSkewVarPlus lam t * z ^ 2) / (2 * ouNoiseDelta lam t))

private lemma ouBivariateGaussianPDF_ou_eq_ouJointGaussianFactor {lam x₀ t x z : ℝ}
    (hlam : 0 < lam) (ht : 0 < t) : ouBivariateGaussianPDF (ouVarMinus lam t) t
      (ouNoiseCorr lam t) (x - x₀ * rexp (-lam * t)) z =
        ouJointGaussianFactor lam x₀ t x z := by
  have hv1 := ouVarMinus_pos hlam ht; have hdelta := ouNoiseDelta_pos hlam ht
  have h1 : rexp (-lam * t) ^ 2 = rexp (-2 * lam * t) := by rw [← exp_nat_mul]; congr 1; ring
  have h2 : rexp (-2 * lam * t) * rexp (2 * lam * t) = 1 := by
    rw [← exp_add, show -2 * lam * t + 2 * lam * t = 0 by ring, exp_zero]
  have hdet : ouVarMinus lam t * t * (1 - ouNoiseCorr lam t ^ 2) =
      rexp (-2 * lam * t) * ouNoiseDelta lam t := by
    rw [ouNoiseCorr_def, div_pow, sq_sqrt (mul_pos hv1 ht).le, ouNoiseDelta_def,
      ouSkewVarPlus_eq_exp_mul_ouVarMinus, ouNoiseCov_eq_exp_mul_neg_ouNoiseH, mul_pow, neg_sq, h1,
      show ouVarMinus lam t * t * (1 - rexp (-2 * lam * t) * ouNoiseH lam t ^ 2 /
        (ouVarMinus lam t * t)) = ouVarMinus lam t * t - rexp (-2 * lam * t) *
        ouNoiseH lam t ^ 2 by field_simp [(mul_pos hv1 ht).ne'],
      mul_sub, mul_left_comm t, ← mul_assoc _ (rexp (2 * lam * t)), h2, one_mul]; ring
  have hsqrt : √(ouVarMinus lam t * t * (1 - ouNoiseCorr lam t ^ 2)) =
      rexp (-lam * t) * √(ouNoiseDelta lam t) := by
    rw [hdet, sqrt_mul (exp_pos _).le, ← h1, sqrt_sq (exp_pos _).le]
  have hpref : (2 * π * √(ouVarMinus lam t * t * (1 - ouNoiseCorr lam t ^ 2)))⁻¹ =
      rexp (lam * t) / (2 * π * √(ouNoiseDelta lam t)) := by
    rw [hsqrt, mul_left_comm, mul_inv, show (rexp (-lam * t))⁻¹ = rexp (lam * t) by
      rw [← exp_neg, show -(-lam * t) = lam * t by ring], div_eq_mul_inv]
  have hy : (x - x₀ * rexp (-lam * t)) * rexp (lam * t) = x * rexp (lam * t) - x₀ := by
    rw [sub_mul, mul_assoc, show rexp (-lam * t) * rexp (lam * t) = 1 by
      rw [← exp_add, show -lam * t + lam * t = 0 by ring, exp_zero], mul_one]
  have hexp_eq : -((x - x₀ * rexp (-lam * t)) ^ 2 / ouVarMinus lam t -
        2 * ouNoiseCorr lam t * (x - x₀ * rexp (-lam * t)) * z / √(ouVarMinus lam t * t) +
        z ^ 2 / t) / (2 * (1 - ouNoiseCorr lam t ^ 2)) = (-t * (x * rexp (lam * t) - x₀) ^ 2 +
        2 * (-ouNoiseH lam t) * (x * rexp (lam * t) - x₀) * z - ouSkewVarPlus lam t * z ^ 2) /
        (2 * ouNoiseDelta lam t) := by
    have hden : 1 - ouNoiseCorr lam t ^ 2 =
        rexp (-2 * lam * t) * ouNoiseDelta lam t / (ouVarMinus lam t * t) := by
      rw [← hdet]; field_simp [(mul_pos hv1 ht).ne']
    have h3 : rexp (lam * t) ^ 2 = rexp (2 * lam * t) := by rw [← exp_nat_mul]; congr 1; ring
    have h4 : rexp (-2 * lam * t) = (rexp (lam * t) ^ 2)⁻¹ := by
      rw [h3, ← exp_neg]; congr 1; ring
    have hvt := mul_self_sqrt (mul_pos hv1 ht).le
    rw [← hy, hden, ouNoiseCorr_def, ouNoiseCov_eq_exp_mul_neg_ouNoiseH,
      ouSkewVarPlus_eq_exp_mul_ouVarMinus, show 2 * (rexp (-lam * t) * (-ouNoiseH lam t) /
        √(ouVarMinus lam t * t)) * (x - x₀ * rexp (-lam * t)) * z / √(ouVarMinus lam t * t) =
        2 * (rexp (-lam * t) * (-ouNoiseH lam t)) * (x - x₀ * rexp (-lam * t)) * z /
          (ouVarMinus lam t * t) by
        rw [show 2 * (rexp (-lam * t) * (-ouNoiseH lam t) / √(ouVarMinus lam t * t)) *
              (x - x₀ * rexp (-lam * t)) * z = 2 * (rexp (-lam * t) * (-ouNoiseH lam t)) *
              (x - x₀ * rexp (-lam * t)) * z / √(ouVarMinus lam t * t) by ring, div_div, hvt],
      ← h3, h4]
    have hpm : rexp (-(lam * t)) * rexp (lam * t) = 1 := by
      rw [← exp_add, neg_add_cancel, exp_zero]
    field_simp [hv1.ne', ht.ne', hdelta.ne', (exp_pos (lam * t)).ne']
    set u := x - x₀ * rexp (-(lam * t))
    rw [show -((u * (t * u - -(rexp (-(lam * t)) * 2 * ouNoiseH lam t * z)) +
          ouVarMinus lam t * z ^ 2) * rexp (lam * t)) =
        -(u * (t * u * rexp (lam * t) + 2 * ouNoiseH lam t * z *
          (rexp (-(lam * t)) * rexp (lam * t))) +
          ouVarMinus lam t * z ^ 2 * rexp (lam * t)) by ring, hpm, mul_one]; ring
  rw [ouBivariateGaussianPDF, ouJointGaussianFactor, hpref, hexp_eq]

private lemma ouJointGaussianFactor_satisfies_kfe {lam x₀ t x z : ℝ}
    (hlam : 0 < lam) (ht : 0 < t) :
    let G := ouJointGaussianFactor lam x₀
    HasDerivAt (fun s ↦ G s x z) (lam * G t x z + lam * x * deriv (fun y ↦ G t y z) x +
      (1 / 2 : ℝ) * deriv (deriv (fun y ↦ G t y z)) x +
      deriv (fun y ↦ deriv (fun w ↦ G t y w) z) x +
      (1 / 2 : ℝ) * deriv (deriv (fun w ↦ G t x w)) z) t ∧
    HasDerivAt (fun y ↦ G t y z) (deriv (fun y ↦ G t y z) x) x ∧
    HasDerivAt (deriv (fun y ↦ G t y z)) (deriv (deriv (fun y ↦ G t y z)) x) x ∧
    HasDerivAt (fun w ↦ G t x w) (deriv (fun w ↦ G t x w) z) z ∧
    HasDerivAt (deriv (fun w ↦ G t x w)) (deriv (deriv (fun w ↦ G t x w)) z) z ∧
    HasDerivAt (fun y ↦ deriv (fun w ↦ G t y w) z)
      (deriv (fun y ↦ deriv (fun w ↦ G t y w) z) x) x := by
  let G := ouJointGaussianFactor lam x₀
  set b := ouSkewVarPlus lam t; set k := -ouNoiseH lam t; set Δ := ouNoiseDelta lam t
  have hΔ_pos : 0 < Δ := ouNoiseDelta_pos hlam ht
  have he1 : HasDerivAt (fun s ↦ rexp (lam * s)) (lam * rexp (lam * t)) t := by
    simpa [mul_comm] using ((hasDerivAt_const t lam).fun_mul (hasDerivAt_id' t)).exp
  have hb_d : HasDerivAt (fun s ↦ ouSkewVarPlus lam s) (rexp (2 * lam * t)) t :=
    (((((hasDerivAt_const t (2 * lam)).fun_mul (hasDerivAt_id' t)).exp).sub_const 1).div_const
      (2 * lam)).congr_deriv (by field_simp [hlam.ne']; ring)
  have hk_d : HasDerivAt (fun s ↦ -ouNoiseH lam s) (rexp (lam * t)) t := by
    rw [show (fun s ↦ -ouNoiseH lam s) = fun s ↦ (rexp (lam * s) - 1) / lam from
      funext fun s ↦ by rw [ouNoiseH_def]; ring]
    exact ((he1.sub_const 1).div_const lam).congr_deriv (by field_simp [hlam.ne'])
  set Δ' := b + t * rexp (2 * lam * t) - 2 * k * rexp (lam * t)
  have hΔ_d : HasDerivAt (fun s ↦ ouNoiseDelta lam s) Δ' t := by
    rw [show (fun s ↦ ouNoiseDelta lam s) = fun s ↦ s * ouSkewVarPlus lam s - (-ouNoiseH lam s) ^ 2
      from funext fun s ↦ by rw [ouNoiseDelta_def]; ring]
    exact (((hasDerivAt_id' t).fun_mul hb_d).fun_sub (hk_d.fun_pow 2)).congr_deriv
      (by dsimp only [Δ', b, k]; ring)
  let c : ℝ → ℝ := fun s ↦ rexp (lam * s) / (2 * π * √(ouNoiseDelta lam s))
  have hc_d : HasDerivAt c (c t * (lam - Δ' / (2 * Δ))) t := by
    refine (he1.fun_div ((hΔ_d.sqrt hΔ_pos.ne').const_mul (2 * π)) (by positivity)).congr_deriv ?_
    have hsq : √(ouNoiseDelta lam t) ^ 2 = Δ := sq_sqrt hΔ_pos.le
    have hsq3 : √(ouNoiseDelta lam t) ^ 3 = Δ * √(ouNoiseDelta lam t) := by rw [pow_succ, hsq]
    have hgoal : c t * (lam - Δ' / (2 * Δ)) = rexp (lam * t) / (2 * π * √(ouNoiseDelta lam t)) *
        (lam - Δ' / (2 * √(ouNoiseDelta lam t) ^ 2)) := by dsimp only [c]; rw [hsq]
    rw [hgoal]; field_simp [(sqrt_pos.mpr hΔ_pos).ne', pi_ne_zero]
    rw [hsq, hsq3]; field_simp [hΔ_pos.ne', (sqrt_pos.mpr hΔ_pos).ne']
  let y_fn : ℝ → ℝ → ℝ := fun s u ↦ u * rexp (lam * s) - x₀
  let E : ℝ → ℝ → ℝ → ℝ := fun s u w ↦ (-s * y_fn s u ^ 2 + 2 * (-ouNoiseH lam s) *
    y_fn s u * w - ouSkewVarPlus lam s * w ^ 2) / (2 * ouNoiseDelta lam s)
  have hy_t : HasDerivAt (fun s ↦ y_fn s x) (lam * x * rexp (lam * t)) t :=
    (((hasDerivAt_const t x).fun_mul he1).sub_const x₀).congr_deriv (by ring)
  set y₀ := y_fn t x; set N₀ := -t * y₀ ^ 2 + 2 * k * y₀ * z - b * z ^ 2
  set N₀' := -y₀ ^ 2 - 2 * t * y₀ * (lam * x * rexp (lam * t)) +
    2 * rexp (lam * t) * y₀ * z + 2 * k * (lam * x * rexp (lam * t)) * z -
    rexp (2 * lam * t) * z ^ 2
  have hN_t : HasDerivAt (fun s ↦ -s * y_fn s x ^ 2 + 2 * (-ouNoiseH lam s) * y_fn s x * z -
      ouSkewVarPlus lam s * z ^ 2) N₀' t :=
    ((((hasDerivAt_id' t).fun_neg).fun_mul (hy_t.fun_pow 2)).fun_add
      ((((hasDerivAt_const t 2).fun_mul hk_d).fun_mul hy_t).fun_mul
        (hasDerivAt_const t z))).fun_sub
      (hb_d.fun_mul (hasDerivAt_const t (z ^ 2))) |>.congr_deriv (by dsimp only [N₀', y₀, k]; ring)
  have hE_t : HasDerivAt (fun s ↦ E s x z) ((N₀' * (2 * Δ) - N₀ * (2 * Δ')) / (2 * Δ) ^ 2) t :=
    (hN_t.fun_div ((hasDerivAt_const t 2).fun_mul hΔ_d) (by positivity)).congr_deriv
      (by dsimp only [N₀, Δ, b, k, y₀]; ring)
  have hG_t : HasDerivAt (fun s ↦ G s x z)
      (G t x z * ((lam - Δ' / (2 * Δ)) + (N₀' * (2 * Δ) - N₀ * (2 * Δ')) / (2 * Δ) ^ 2)) t :=
    (hc_d.fun_mul hE_t.exp).congr_deriv (by rw [show G t x z = c t * rexp (E t x z) from rfl]; ring)
  let A_x : ℝ → ℝ → ℝ := fun u w ↦ rexp (lam * t) * (-t * y_fn t u + k * w) / Δ
  let A_z : ℝ → ℝ → ℝ := fun u w ↦ (k * y_fn t u - b * w) / Δ
  have hy_u : ∀ u : ℝ, HasDerivAt (fun v ↦ y_fn t v) (rexp (lam * t)) u := fun u ↦
    (((hasDerivAt_id' u).fun_mul (hasDerivAt_const u (rexp (lam * t)))).sub_const
      x₀).congr_deriv (by ring)
  have hG_x_all : ∀ u w : ℝ, HasDerivAt (fun v ↦ G t v w) (A_x u w * G t u w) u := fun u w ↦ by
    have hEu : HasDerivAt (fun v ↦ E t v w) (A_x u w) u :=
      (((((hasDerivAt_const u (-t)).fun_mul ((hy_u u).fun_pow 2)).fun_add
        (((hasDerivAt_const u (2 * k)).fun_mul (hy_u u)).fun_mul
          (hasDerivAt_const u w))).sub_const (b * w ^ 2)).div_const (2 * Δ)).congr_deriv
        (by dsimp only [A_x]; field_simp [hΔ_pos.ne']; ring)
    exact ((hasDerivAt_const u (c t)).fun_mul hEu.exp).congr_deriv
      (by rw [show G t u w = c t * rexp (E t u w) from rfl]; ring)
  have hG_z_all : ∀ u w : ℝ, HasDerivAt (fun r ↦ G t u r) (A_z u w * G t u w) w := fun u w ↦ by
    have hEw : HasDerivAt (fun r ↦ E t u r) (A_z u w) w :=
      ((((hasDerivAt_const w (-t * y_fn t u ^ 2)).fun_add
        ((hasDerivAt_const w (2 * k * y_fn t u)).fun_mul (hasDerivAt_id' w))).fun_sub
        ((hasDerivAt_const w b).fun_mul ((hasDerivAt_id' w).fun_pow 2))).div_const
        (2 * Δ)).congr_deriv (by dsimp only [A_z]; field_simp [hΔ_pos.ne']; ring)
    exact ((hasDerivAt_const w (c t)).fun_mul hEw.exp).congr_deriv
      (by rw [show G t u w = c t * rexp (E t u w) from rfl]; ring)
  have hAx_x : HasDerivAt (fun u ↦ A_x u z) (-t * rexp (2 * lam * t) / Δ) x := by
    refine (((hasDerivAt_const x (rexp (lam * t))).fun_mul
      (((hasDerivAt_const x (-t)).fun_mul (hy_u x)).add_const (k * z))).div_const Δ).congr_deriv ?_
    have hsq : rexp (lam * t) * rexp (lam * t) = rexp (2 * lam * t) := by
      rw [← exp_add]; congr 1; ring
    rw [zero_mul, zero_add, zero_mul, zero_add,
      show rexp (lam * t) * (-t * rexp (lam * t)) = -t * rexp (2 * lam * t) by rw [← hsq]; ring]
  have hAz_z : HasDerivAt (fun w ↦ A_z x w) (-b / Δ) z :=
    (((hasDerivAt_const z b).fun_mul (hasDerivAt_id' z)).const_sub (k * y_fn t x)).div_const
      Δ |>.congr_deriv (by ring)
  have hAz_x : HasDerivAt (fun u ↦ A_z u z) (k * rexp (lam * t) / Δ) x :=
    (((hasDerivAt_const x k).fun_mul (hy_u x)).sub_const (b * z)).div_const Δ |>.congr_deriv
      (by ring)
  have hGxx : HasDerivAt (deriv (fun v ↦ G t v z))
      ((-t * rexp (2 * lam * t) / Δ + A_x x z ^ 2) * G t x z) x := by
    rw [show deriv (fun v ↦ G t v z) = fun u ↦ A_x u z * G t u z from
      funext fun u ↦ (hG_x_all u z).deriv]
    exact (hAx_x.fun_mul (hG_x_all x z)).congr_deriv (by ring)
  have hGzz : HasDerivAt (deriv (fun w ↦ G t x w)) ((-b / Δ + A_z x z ^ 2) * G t x z) z := by
    rw [show deriv (fun w ↦ G t x w) = fun w ↦ A_z x w * G t x w from
      funext fun w ↦ (hG_z_all x w).deriv]
    exact (hAz_z.fun_mul (hG_z_all x z)).congr_deriv (by ring)
  have hGxz : HasDerivAt (fun u ↦ deriv (fun w ↦ G t u w) z)
      ((k * rexp (lam * t) / Δ + A_z x z * A_x x z) * G t x z) x := by
    rw [show (fun u ↦ deriv (fun w ↦ G t u w) z) = fun u ↦ A_z u z * G t u z from
      funext fun u ↦ (hG_z_all u z).deriv]
    exact (hAz_x.fun_mul (hG_x_all x z)).congr_deriv (by ring)
  have hGx := hG_x_all x z; have hGz := hG_z_all x z
  refine ⟨?_, hGx.deriv ▸ hGx, hGxx.deriv ▸ hGxx, hGz.deriv ▸ hGz, hGzz.deriv ▸ hGzz,
    hGxz.deriv ▸ hGxz⟩
  rw [hGx.deriv, hGxx.deriv, hGxz.deriv, hGzz.deriv]; refine hG_t.congr_deriv ?_
  have hΔ_eq : Δ = t * b - k ^ 2 := by dsimp only [Δ, b, k]; rw [ouNoiseDelta_def]; ring
  have hexp2 : rexp (2 * lam * t) = rexp (lam * t) ^ 2 := by rw [← exp_nat_mul]; congr 1; ring
  have hyx : lam * x * rexp (lam * t) = lam * (y₀ + x₀) := by dsimp only [y₀, y_fn]; ring
  dsimp only [A_x, A_z, Δ', N₀, N₀']; rw [show y_fn t x = y₀ from rfl, hexp2, hyx]
  field_simp [hΔ_pos.ne']; rw [hΔ_eq]; ring

/-- **2D Kolmogorov forward equation** for `ouNoiseJointPDF` on $t \in (0, T)$. -/
theorem ouNoiseJointPDF_satisfies_kfe {sgn lam T x₀ t x z : ℝ} (hlam : 0 < lam)
    (ht : 0 < t) (htT : t < T) (hsgn : sgn = 1 ∨ sgn = -1) :
    let P := fun s y w ↦ ouNoiseJointPDF sgn lam T x₀ s y w
    let bZ := fun s w ↦ ouNoiseZDrift sgn T s w
    deriv (fun s ↦ P s x z) t = -deriv (fun y ↦ (-lam * y + bZ t z) * P t y z) x -
      deriv (fun w ↦ bZ t w * P t x w) z + (1 / 2 : ℝ) * deriv (deriv (fun y ↦ P t y z)) x +
      deriv (fun y ↦ deriv (fun w ↦ P t y w) z) x +
      (1 / 2 : ℝ) * deriv (deriv (fun w ↦ P t x w)) z := by
  dsimp only; have hsgn2 : sgn ^ 2 = 1 := by rcases hsgn with rfl | rfl <;> norm_num
  have hTt : 0 < T - t := sub_pos.mpr htT
  let P := ouNoiseJointPDF sgn lam T x₀; let G := ouJointGaussianFactor lam x₀
  let Φ : ℝ → ℝ → ℝ := fun s w ↦ stdGaussianCDF (sgn * w / √(T - s))
  let φ : ℝ → ℝ → ℝ := fun s w ↦ stdGaussianPDF (sgn * w / √(T - s))
  have hP_nhds : ∀ s ∈ Ioo 0 T, ∀ y w : ℝ, P s y w = 2 * Φ s w * G s y w := fun s hs y w ↦ by
    rw [show P s y w = ouNoiseJointPDF sgn lam T x₀ s y w from rfl, ouNoiseJointPDF_def,
      ouBivariateGaussianPDF_ou_eq_ouJointGaussianFactor hlam hs.1]
  have hΦ_t : HasDerivAt (fun s ↦ Φ s z) (φ t z * (sgn * z / (2 * (T - t) * √(T - t)))) t := by
    have hsqrt : HasDerivAt (fun s ↦ √(T - s)) ((2 * √(T - t))⁻¹ * (-1)) t := by
      convert ((hasDerivAt_id' t).const_sub T).sqrt hTt.ne' using 1; ring
    have harg : HasDerivAt (fun s ↦ sgn * z / √(T - s)) (sgn * z / (2 * (T - t) * √(T - t))) t := by
      refine ((hasDerivAt_const t (sgn * z)).fun_mul (hsqrt.inv (sqrt_pos.mpr hTt).ne')).congr_deriv
        ?_
      field_simp [hTt.ne', (sqrt_pos.mpr hTt).ne']; rw [sq_sqrt hTt.le]; ring
    exact (hasDerivAt_stdGaussianCDF _).comp t harg
  have hΦ_z : ∀ w : ℝ, HasDerivAt (Φ t) ((sgn / √(T - t)) * φ t w) w := fun w ↦ by
    have harg : HasDerivAt (fun r ↦ sgn * r / √(T - t)) (sgn / √(T - t)) w :=
      (((hasDerivAt_const w sgn).fun_mul (hasDerivAt_id' w)).div_const √(T - t)).congr_deriv
        (by ring)
    exact ((hasDerivAt_stdGaussianCDF _).comp w harg).congr_deriv (by ring)
  have hΦ_zz : HasDerivAt (deriv (Φ t)) (-(sgn * z / ((T - t) * √(T - t))) * φ t z) z := by
    rw [show deriv (Φ t) = fun w ↦ (sgn / √(T - t)) * φ t w from funext fun w ↦ (hΦ_z w).deriv]
    have harg : HasDerivAt (fun r ↦ sgn * r / √(T - t)) (sgn / √(T - t)) z :=
      (((hasDerivAt_const z sgn).fun_mul (hasDerivAt_id' z)).div_const √(T - t)).congr_deriv
        (by ring)
    refine ((hasDerivAt_const z (sgn / √(T - t))).fun_mul
      ((hasDerivAt_stdGaussianPDF _).comp z harg)).congr_deriv ?_
    dsimp only [φ, Function.comp_apply]; field_simp [(sqrt_pos.mpr hTt).ne', hTt.ne']
    rw [sq_sqrt hTt.le, show sgn ^ 3 = sgn * sgn ^ 2 by ring, hsgn2, mul_one]; ring
  have hΦ_bZ : ∀ w : ℝ, ouNoiseZDrift sgn T t w * Φ t w = (sgn / √(T - t)) * φ t w := fun w ↦ by
    rw [ouNoiseZDrift_def, inverseMillsRatio_def]; dsimp only [φ, Φ]
    field_simp [stdGaussianCDF_ne_zero _]
  rcases ouJointGaussianFactor_satisfies_kfe (x₀ := x₀) (x := x) (z := z) hlam ht with
    ⟨hGt, hGx, hGxx, hGz, hGzz, hGxz⟩
  have hP_eq_t := hP_nhds t ⟨ht, htT⟩
  have hPt_d : HasDerivAt (fun s ↦ P s x z)
      (2 * (φ t z * (sgn * z / (2 * (T - t) * √(T - t)))) * G t x z +
        2 * Φ t z * deriv (fun s ↦ G s x z) t) t :=
    ((((hasDerivAt_const t 2).fun_mul hΦ_t).fun_mul hGt).congr_deriv
      (by rw [hGt.deriv]; ring)).congr_of_eventuallyEq (by
        filter_upwards [isOpen_Ioo.mem_nhds ⟨ht, htT⟩] with s hs; exact hP_nhds s hs x z)
  have hPx_d : HasDerivAt (fun y ↦ P t y z) (2 * Φ t z * deriv (fun y ↦ G t y z) x) x := by
    rw [show (fun y ↦ P t y z) = fun y ↦ 2 * Φ t z * G t y z from funext fun y ↦ hP_eq_t y z]
    exact ((hasDerivAt_const x (2 * Φ t z)).fun_mul hGx).congr_deriv (by ring)
  have hd_x : deriv (fun y ↦ P t y z) = fun y ↦ 2 * Φ t z * deriv (fun u ↦ G t u z) y :=
    funext fun y ↦ by
      rw [show (fun u ↦ P t u z) = fun u ↦ 2 * Φ t z * G t u z from funext fun u ↦ hP_eq_t u z,
        deriv_const_mul _ (ouJointGaussianFactor_satisfies_kfe (x₀ := x₀) (x := y) (z := z)
          hlam ht).2.1.differentiableAt]
  have hPxx_d : HasDerivAt (deriv (fun y ↦ P t y z))
      (2 * Φ t z * deriv (deriv (fun y ↦ G t y z)) x) x := by
    rw [hd_x]; exact ((hasDerivAt_const x (2 * Φ t z)).fun_mul hGxx).congr_deriv (by ring)
  have hPz_fn : deriv (fun w ↦ P t x w) = fun w ↦ 2 * ((sgn / √(T - t)) * φ t w) * G t x w +
      2 * Φ t w * deriv (fun r ↦ G t x r) w := funext fun w ↦ by
    have hGr := (ouJointGaussianFactor_satisfies_kfe (x₀ := x₀) (x := x) (z := w) hlam ht).2.2.2.1
    rw [show (fun r ↦ P t x r) = fun r ↦ 2 * Φ t r * G t x r from funext fun r ↦ hP_eq_t x r,
      (((hasDerivAt_const w 2).fun_mul (hΦ_z w)).fun_mul hGr).deriv]; ring
  have hφ_d : HasDerivAt (fun w ↦ (sgn / √(T - t)) * φ t w)
      (-(sgn * z / ((T - t) * √(T - t))) * φ t z) z := by
    simpa only [show deriv (Φ t) = fun w ↦ (sgn / √(T - t)) * φ t w from
      funext fun w ↦ (hΦ_z w).deriv] using hΦ_zz
  have hPzz_d : HasDerivAt (deriv (fun w ↦ P t x w))
      (2 * (-(sgn * z / ((T - t) * √(T - t))) * φ t z) * G t x z +
        4 * ((sgn / √(T - t)) * φ t z) * deriv (fun r ↦ G t x r) z +
        2 * Φ t z * deriv (deriv (fun w ↦ G t x w)) z) z := by
    rw [hPz_fn]; exact ((((hasDerivAt_const z 2).fun_mul hφ_d).fun_mul hGz).fun_add
      (((hasDerivAt_const z 2).fun_mul (hΦ_z z)).fun_mul hGzz)).congr_deriv (by ring)
  have hPxz_d : HasDerivAt (fun y ↦ deriv (fun w ↦ P t y w) z)
      (2 * ((sgn / √(T - t)) * φ t z) * deriv (fun y ↦ G t y z) x +
        2 * Φ t z * deriv (fun y ↦ deriv (fun w ↦ G t y w) z) x) x := by
    rw [show (fun y ↦ deriv (fun w ↦ P t y w) z) = fun y ↦ 2 * ((sgn / √(T - t)) * φ t z) *
        G t y z + 2 * Φ t z * deriv (fun w ↦ G t y w) z from funext fun y ↦ by
      have hGyz := (ouJointGaussianFactor_satisfies_kfe (x₀ := x₀) (x := y) (z := z)
        hlam ht).2.2.2.1
      rw [show (fun w ↦ P t y w) = fun w ↦ 2 * Φ t w * G t y w from funext fun w ↦ hP_eq_t y w,
        (((hasDerivAt_const z 2).fun_mul (hΦ_z z)).fun_mul hGyz).deriv]; ring]
    exact (((hasDerivAt_const x (2 * ((sgn / √(T - t)) * φ t z))).fun_mul hGx).fun_add
      ((hasDerivAt_const x (2 * Φ t z)).fun_mul hGxz)).congr_deriv (by ring)
  have hflux_x : HasDerivAt (fun y ↦ (-lam * y + ouNoiseZDrift sgn T t z) * P t y z)
      ((-lam) * (2 * Φ t z * G t x z) + (-lam * x + ouNoiseZDrift sgn T t z) *
        (2 * Φ t z * deriv (fun y ↦ G t y z) x)) x := by
    have hd : HasDerivAt (fun y ↦ -lam * y + ouNoiseZDrift sgn T t z) (-lam) x :=
      (((hasDerivAt_const x (-lam)).fun_mul (hasDerivAt_id' x)).add_const
        (ouNoiseZDrift sgn T t z)).congr_deriv (by ring)
    exact (hd.fun_mul hPx_d).congr_deriv (by rw [hP_eq_t x z])
  have hflux_z : HasDerivAt (fun w ↦ ouNoiseZDrift sgn T t w * P t x w)
      (2 * (-(sgn * z / ((T - t) * √(T - t))) * φ t z) * G t x z +
        2 * ((sgn / √(T - t)) * φ t z) * deriv (fun w ↦ G t x w) z) z := by
    have hfun : (fun w ↦ ouNoiseZDrift sgn T t w * P t x w) =
        fun w ↦ 2 * ((sgn / √(T - t)) * φ t w) * G t x w := funext fun w ↦ by
      rw [hP_eq_t x w, show ouNoiseZDrift sgn T t w * (2 * Φ t w * G t x w) =
        2 * (ouNoiseZDrift sgn T t w * Φ t w) * G t x w by ring, hΦ_bZ w]
    rw [hfun]; exact (((hasDerivAt_const z 2).fun_mul hφ_d).fun_mul hGz).congr_deriv (by ring)
  change deriv (fun s ↦ P s x z) t = -deriv (fun y ↦ (-lam * y + ouNoiseZDrift sgn T t z) *
      P t y z) x - deriv (fun w ↦ ouNoiseZDrift sgn T t w * P t x w) z +
    (1 / 2 : ℝ) * deriv (deriv (fun y ↦ P t y z)) x +
    deriv (fun y ↦ deriv (fun w ↦ P t y w) z) x +
    (1 / 2 : ℝ) * deriv (deriv (fun w ↦ P t x w)) z
  rw [hPt_d.deriv, hflux_x.deriv, hflux_z.deriv, hPxx_d.deriv, hPxz_d.deriv, hPzz_d.deriv,
    hGt.deriv, show 2 * (T - t) * √(T - t) = 2 * ((T - t) * √(T - t)) by ring]
  have hcancel : ouNoiseZDrift sgn T t z * Φ t z = (sgn / √(T - t)) * φ t z := hΦ_bZ z
  rw [show (-lam * x + ouNoiseZDrift sgn T t z) * (2 * Φ t z * deriv (fun y ↦ G t y z) x) =
      -lam * x * (2 * Φ t z * deriv (fun y ↦ G t y z) x) +
        2 * (ouNoiseZDrift sgn T t z * Φ t z) * deriv (fun y ↦ G t y z) x by ring, hcancel]
  field_simp [hTt.ne', (sqrt_pos.mpr hTt).ne']; ring

/-- Exact marginalization of `ouNoiseJointPDF` over $z \in \mathbb{R}$ gives
`ouNoiseMarginalPDF`. -/
theorem integral_ouNoiseJointPDF_eq_ouNoiseMarginalPDF {sgn lam T x₀ t x : ℝ}
    (hlam : 0 < lam) (ht : 0 < t) (htT : t < T) (hsgn : sgn = 1 ∨ sgn = -1) :
    ∫ z : ℝ, ouNoiseJointPDF sgn lam T x₀ t x z = ouNoiseMarginalPDF sgn lam T x₀ t x := by
  have hsgn2 : sgn ^ 2 = 1 := by rcases hsgn with rfl | rfl <;> norm_num
  have hv1 := ouVarMinus_pos hlam ht; have hb := ouSkewVarPlus_pos hlam ht
  have hrho := abs_ouNoiseCorr_lt_one hlam ht
  have h1rho : 0 < 1 - ouNoiseCorr lam t ^ 2 := by nlinarith [abs_lt.mp hrho]
  set u := x - x₀ * rexp (-lam * t)
  set mz := ouNoiseCorr lam t * (√t / √(ouVarMinus lam t)) * u
  let wz : ℝ≥0 := NNReal.mk (t * (1 - ouNoiseCorr lam t ^ 2)) (mul_nonneg ht.le h1rho.le)
  have hσ₁ := sqrt_pos.mpr hv1; have hσ₂ := sqrt_pos.mpr ht
  have hsw_pos : 0 < √(wz : ℝ) := sqrt_pos.mpr (mul_pos ht h1rho)
  simp_rw [fun z ↦ show ouNoiseJointPDF sgn lam T x₀ t x z = (2 * ((1 / √(ouVarMinus lam t)) *
      stdGaussianPDF (u / √(ouVarMinus lam t)))) * (gaussianPDFReal mz wz z *
      stdGaussianCDF (sgn * z / √(T - t))) by
      rw [ouNoiseJointPDF_def, ouBivariateGaussianPDF_split hv1 ht hrho u z]; ring,
    integral_const_mul]
  have hchange : ∫ z : ℝ, gaussianPDFReal mz wz z * stdGaussianCDF (sgn * z / √(T - t)) =
      ∫ y : ℝ, stdGaussianPDF y * stdGaussianCDF ((sgn * √(wz : ℝ) / √(T - t)) * y +
        (sgn * mz / √(T - t))) := by
    let g : ℝ → ℝ := fun y ↦ stdGaussianPDF y *
      stdGaussianCDF ((sgn * √(wz : ℝ) / √(T - t)) * y + (sgn * mz / √(T - t)))
    rw [show (fun z : ℝ ↦ gaussianPDFReal mz wz z * stdGaussianCDF (sgn * z / √(T - t))) =
        fun z ↦ (√(wz : ℝ))⁻¹ * g ((√(wz : ℝ))⁻¹ * (z - mz)) from funext fun z ↦ by
      rw [TauCeti.Probability.gaussianPDFReal_eq_gaussianPDFReal_zero_one, ← stdGaussianPDF_def]
      dsimp only [g]
      have hlin : (sgn * √(wz : ℝ) / √(T - t)) * ((√(wz : ℝ))⁻¹ * (z - mz)) +
          (sgn * mz / √(T - t)) = sgn * z / √(T - t) := by
        field_simp [hsw_pos.ne', (sqrt_pos.mpr (sub_pos.mpr htT)).ne']; ring
      rw [hlin, show (z - mz) / √(wz : ℝ) = (√(wz : ℝ))⁻¹ * (z - mz) from by
        rw [div_eq_mul_inv, mul_comm], div_eq_mul_inv]; ring,
      integral_const_mul, integral_sub_right_eq_self (fun z ↦ g ((√(wz : ℝ))⁻¹ * z)) mz,
      Measure.integral_comp_mul_left g (√(wz : ℝ))⁻¹, smul_eq_mul, inv_inv, abs_of_pos hsw_pos,
      ← mul_assoc, inv_mul_cancel₀ hsw_pos.ne', one_mul]
  rw [hchange, integral_stdGaussianPDF_mul_stdGaussianCDF_affine]
  have h2e : rexp (-lam * t) ^ 2 = rexp (-2 * lam * t) := by rw [← exp_nat_mul]; congr 1; ring
  have he_can : rexp (-2 * lam * t) * rexp (2 * lam * t) = 1 := by
    rw [← exp_add, show -2 * lam * t + 2 * lam * t = 0 by ring, exp_zero]
  have hwz_val : (wz : ℝ) = ouNoiseDelta lam t / ouSkewVarPlus lam t := by
    simp only [wz, NNReal.coe_mk, ouNoiseCorr_def, div_pow, sq_sqrt (mul_pos hv1 ht).le,
      ouNoiseDelta_def, ouSkewVarPlus_eq_exp_mul_ouVarMinus, ouNoiseCov_eq_exp_mul_neg_ouNoiseH,
      mul_pow, neg_sq, h2e]
    have hnum : rexp (2 * lam * t) * (t * ouVarMinus lam t - rexp (-2 * lam * t) *
          ouNoiseH lam t ^ 2) = t * (rexp (2 * lam * t) * ouVarMinus lam t) -
          ouNoiseH lam t ^ 2 := by
      rw [mul_sub, mul_left_comm t, ← mul_assoc _ (rexp (-2 * lam * t)),
        mul_comm (rexp (2 * lam * t)) (rexp (-2 * lam * t)), he_can, one_mul]
    rw [show t * (1 - rexp (-2 * lam * t) * ouNoiseH lam t ^ 2 / (ouVarMinus lam t * t)) =
        (t * ouVarMinus lam t - rexp (-2 * lam * t) * ouNoiseH lam t ^ 2) /
          ouVarMinus lam t by field_simp [hv1.ne', ht.ne'], ← hnum]
    field_simp [hv1.ne', (exp_pos (2 * lam * t)).ne']
  have hmz_val : mz = rexp (lam * t) * (-ouNoiseH lam t) / ouSkewVarPlus lam t * u := by
    dsimp only [mz]; rw [ouNoiseCorr_def, ouNoiseCov_eq_exp_mul_neg_ouNoiseH,
      ouSkewVarPlus_eq_exp_mul_ouVarMinus, sqrt_mul hv1.le t]
    have h1 : rexp (-lam * t) * rexp (2 * lam * t) = rexp (lam * t) := by
      rw [← exp_add]; congr 1; ring
    rw [show rexp (-lam * t) * (-ouNoiseH lam t) / (√(ouVarMinus lam t) * √t) *
        (√t / √(ouVarMinus lam t)) * u = rexp (-lam * t) * (-ouNoiseH lam t) /
        ouVarMinus lam t * u by field_simp [hσ₁.ne', hσ₂.ne']; rw [sq_sqrt hv1.le]; ring,
      show rexp (-lam * t) * (-ouNoiseH lam t) / ouVarMinus lam t * u = (rexp (2 * lam * t) *
        (rexp (-lam * t) * (-ouNoiseH lam t)) * u) / (rexp (2 * lam * t) * ouVarMinus lam t) by
        field_simp [(exp_pos (2 * lam * t)).ne', hv1.ne'],
      ← mul_assoc _ (rexp (-lam * t)), mul_comm (rexp (2 * lam * t)) (rexp (-lam * t)), h1]; ring
  have harg_eq : (sgn * mz / √(T - t)) / √(1 + (sgn * √(wz : ℝ) / √(T - t)) ^ 2) =
      sgn * ouNoiseSkewCoeff lam T t * u := by
    have hTt := sub_pos.mpr htT; have hTb := mul_ouSkewVarPlus_sub_ouNoiseH_sq_pos hlam ht htT
    have hrad : 1 + (sgn * √(wz : ℝ) / √(T - t)) ^ 2 =
        (T * ouSkewVarPlus lam t - ouNoiseH lam t ^ 2) / ((T - t) * ouSkewVarPlus lam t) := by
      rw [div_pow, mul_pow, sq_sqrt wz.coe_nonneg, sq_sqrt hTt.le, hsgn2, one_mul, hwz_val,
        ouNoiseDelta_def]; field_simp [hb.ne', hTt.ne']; ring
    rw [hrad, hmz_val, sqrt_div hTb.le, sqrt_mul hTt.le, ouNoiseSkewCoeff_def, sqrt_mul hb.le]
    field_simp [hb.ne', (sqrt_pos.mpr hTt).ne', (sqrt_pos.mpr hb).ne', (sqrt_pos.mpr hTb).ne']
    rw [sq_sqrt hb.le]; ring
  have hs2π : √(2 * π) ≠ 0 := (sqrt_pos.mpr (by positivity)).ne'
  rw [harg_eq, ouNoiseMarginalPDF_def, stdGaussianPDF_eq,
    show stdGaussianCDF (sgn * ouNoiseSkewCoeff lam T t * u) = (√(2 * π))⁻¹ *
      gaussianTailIntegral (sgn * ouNoiseSkewCoeff lam T t * u) by
      rw [gaussianTailIntegral_eq_sqrt_two_pi_mul_stdGaussianCDF]; field_simp [hs2π],
    div_pow, sq_sqrt hv1.le, show u = x - x₀ * rexp (-lam * t) from rfl,
    show -((x - x₀ * rexp (-lam * t)) ^ 2 / ouVarMinus lam t) / 2 =
      -(x - x₀ * rexp (-lam * t)) ^ 2 / (2 * ouVarMinus lam t) by ring]
  field_simp [hσ₁.ne', hs2π, pi_ne_zero]; rw [sq_sqrt (by positivity)]

/-- Identification of `ouNoiseMarginalPDF` with canonical
`TauCeti.Probability.skewNormalPDFReal`. -/
theorem ouNoiseMarginalPDF_eq_skewNormalPDF {sgn lam T x₀ t x : ℝ} (hlam : 0 < lam)
    (ht : 0 < t) (htT : t < T) :
    ouNoiseMarginalPDF sgn lam T x₀ t x =
      TauCeti.Probability.skewNormalPDFReal (x₀ * rexp (-lam * t)) √(ouVarMinus lam t)
        (sgn * (-ouNoiseH lam t / √(T * ouSkewVarPlus lam t - ouNoiseH lam t ^ 2))) x := by
  have hv1 := ouVarMinus_pos hlam ht; have hσ₁ := sqrt_pos.mpr hv1
  have hb := ouSkewVarPlus_pos hlam ht
  have hTb := mul_ouSkewVarPlus_sub_ouNoiseH_sq_pos hlam ht htT
  rw [ouNoiseMarginalPDF_def, TauCeti.Probability.skewNormalPDFReal_of_pos hσ₁,
    ← stdGaussianPDF_def, ← stdGaussianCDF_def, stdGaussianPDF_eq, ouNoiseSkewCoeff_def]
  have hσ₁_eq : √(ouVarMinus lam t) = rexp (-lam * t) * √(ouSkewVarPlus lam t) := by
    rw [ouSkewVarPlus_eq_exp_mul_ouVarMinus, sqrt_mul (exp_pos _).le,
      show rexp (2 * lam * t) = rexp (lam * t) ^ 2 by rw [← exp_nat_mul]; congr 1; ring,
      sqrt_sq (exp_pos _).le, ← mul_assoc, show rexp (-lam * t) * rexp (lam * t) = 1 by
        rw [← exp_add, show -lam * t + lam * t = 0 by ring, exp_zero], one_mul]
  have harg : (sgn * (-ouNoiseH lam t / √(T * ouSkewVarPlus lam t - ouNoiseH lam t ^ 2))) *
        ((x - x₀ * rexp (-lam * t)) / √(ouVarMinus lam t)) =
      sgn * (rexp (lam * t) * (-ouNoiseH lam t) /
        √(ouSkewVarPlus lam t * (T * ouSkewVarPlus lam t - ouNoiseH lam t ^ 2))) *
        (x - x₀ * rexp (-lam * t)) := by
    rw [hσ₁_eq, sqrt_mul hb.le]
    have hpm : rexp (-(lam * t)) * rexp (lam * t) = 1 := by
      rw [← exp_add, neg_add_cancel, exp_zero]
    field_simp [(exp_pos (-lam * t)).ne', (sqrt_pos.mpr hb).ne', (sqrt_pos.mpr hTb).ne']
    have hpm2 : -(sgn * ouNoiseH lam t * (x - x₀ * rexp (-(lam * t)))) =
        -(sgn * ouNoiseH lam t * (x - x₀ * rexp (-(lam * t))) *
          (rexp (-(lam * t)) * rexp (lam * t))) := by rw [hpm, mul_one]
    rw [hpm2]; ring
  rw [harg]
  have hs : √(2 * π) ≠ 0 := (sqrt_pos.mpr (by positivity)).ne'
  rw [show stdGaussianCDF (sgn * (rexp (lam * t) * (-ouNoiseH lam t) /
      √(ouSkewVarPlus lam t * (T * ouSkewVarPlus lam t - ouNoiseH lam t ^ 2))) *
      (x - x₀ * rexp (-lam * t))) = (√(2 * π))⁻¹ * gaussianTailIntegral (sgn *
      (rexp (lam * t) * (-ouNoiseH lam t) / √(ouSkewVarPlus lam t *
        (T * ouSkewVarPlus lam t - ouNoiseH lam t ^ 2))) * (x - x₀ * rexp (-lam * t))) by
      rw [gaussianTailIntegral_eq_sqrt_two_pi_mul_stdGaussianCDF]; field_simp [hs],
    div_pow, sq_sqrt hv1.le]
  field_simp [hσ₁.ne', hs, pi_ne_zero]; rw [sq_sqrt (by positivity)]; ring

/-- Unit integral normalization of `ouNoiseMarginalPDF` for `0 < t < T`. -/
theorem integral_ouNoiseMarginalPDF_eq_one {sgn lam T x₀ t : ℝ} (hlam : 0 < lam)
    (ht : 0 < t) (htT : t < T) : ∫ x : ℝ, ouNoiseMarginalPDF sgn lam T x₀ t x = 1 := by
  simp_rw [ouNoiseMarginalPDF_eq_skewNormalPDF hlam ht htT]
  exact TauCeti.Probability.integral_skewNormalPDFReal (sqrt_pos.mpr (ouVarMinus_pos hlam ht)) _ _

/-- Unit double-integral normalization of `ouNoiseJointPDF` for `0 < t < T`. -/
theorem integral_integral_ouNoiseJointPDF_eq_one {sgn lam T x₀ t : ℝ} (hlam : 0 < lam)
    (ht : 0 < t) (htT : t < T) (hsgn : sgn = 1 ∨ sgn = -1) :
    ∫ x : ℝ, ∫ z : ℝ, ouNoiseJointPDF sgn lam T x₀ t x z = 1 := by
  simp_rw [integral_ouNoiseJointPDF_eq_ouNoiseMarginalPDF hlam ht htT hsgn]
  exact integral_ouNoiseMarginalPDF_eq_one hlam ht htT

/-- **Weak Dirac initial condition for Corollary 4**: as $t \to 0^+$, the marginal transition
density `ouNoiseMarginalPDF sgn lam T x₀ t` converges weakly to $\delta_{x_0}$ against every
bounded continuous test function. -/
theorem tendsto_integral_ouNoiseMarginalPDF_nhdsGT {sgn lam T x₀ : ℝ} (hlam : 0 < lam)
    (hT : 0 < T) {f : ℝ → ℝ} (hf_cont : Continuous f) (hf_bdd : ∃ B : ℝ, ∀ x, |f x| ≤ B) :
    Tendsto (fun t : ℝ ↦ ∫ x, ouNoiseMarginalPDF sgn lam T x₀ t x * f x) (𝓝[>] 0) (𝓝 (f x₀)) := by
  have hξ : Tendsto (fun t : ℝ ↦ x₀ * rexp (-lam * t)) (𝓝[>] 0) (𝓝 x₀) := by
    simpa [mul_zero, exp_zero, mul_one] using
      ((by fun_prop : Continuous fun t : ℝ ↦ x₀ * rexp (-lam * t)).tendsto 0).mono_left
        nhdsWithin_le_nhds
  have hω : Tendsto (fun t : ℝ ↦ √(ouVarMinus lam t)) (𝓝[>] 0) (𝓝 0) := by
    have hv : Tendsto (fun t : ℝ ↦ ouVarMinus lam t) (𝓝[>] 0) (𝓝 0) := by
      simpa [ouVarMinus_def, mul_zero, exp_zero, sub_self, zero_div] using
        ((by fun_prop : Continuous fun t : ℝ ↦ (1 - rexp (-2 * lam * t)) / (2 * lam)).tendsto
          0).mono_left nhdsWithin_le_nhds
    simpa [sqrt_zero] using hv.sqrt
  have hω_pos : ∀ᶠ t : ℝ in 𝓝[>] 0, 0 < √(ouVarMinus lam t) :=
    eventually_nhdsWithin_of_forall fun _ ht ↦ sqrt_pos.mpr (ouVarMinus_pos hlam ht)
  have hlim := tendsto_integral_extendedSkewNormalPDF_mul
    (α := fun t ↦ sgn * (-ouNoiseH lam t / √(T * ouSkewVarPlus lam t - ouNoiseH lam t ^ 2)))
    (τ := fun _ ↦ 0) hξ hω hω_pos ⟨0, Eventually.of_forall fun _ ↦ le_rfl⟩ hf_cont hf_bdd
  refine hlim.congr' ?_
  filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (Iio_mem_nhds hT)] with t ht htT
  refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
  dsimp only
  rw [extendedSkewNormalPDF_zero_tau, ouNoiseMarginalPDF_eq_skewNormalPDF hlam ht htT]

/-- Low-mean-reversion limit $\lambda \to 0^+$ of `ouNoiseSkewCoeff lam T t`. -/
theorem tendsto_ouNoiseSkewCoeff_nhdsGT {T t : ℝ} (ht : 0 < t) (htT : t < T) :
    Tendsto (fun lam : ℝ ↦ ouNoiseSkewCoeff lam T t) (𝓝[>] 0) (𝓝 (1 / √(T - t))) := by
  have hexp : Tendsto (fun lam : ℝ ↦ rexp (lam * t)) (𝓝[>] 0) (𝓝 1) := by
    have hc : Continuous (fun lam : ℝ ↦ rexp (lam * t)) :=
      Real.continuous_exp.comp (continuous_mul_const t)
    simpa [zero_mul, exp_zero] using (hc.tendsto (0 : ℝ)).mono_left nhdsWithin_le_nhds
  have hh := tendsto_neg_ouNoiseH_nhdsGT t; have hb := tendsto_ouSkewVarPlus_nhdsGT t
  have hden : Tendsto (fun lam : ℝ ↦ √(ouSkewVarPlus lam t *
      (T * ouSkewVarPlus lam t - ouNoiseH lam t ^ 2))) (𝓝[>] 0) (𝓝 (t * √(T - t))) := by
    have hh' : Tendsto (fun lam : ℝ ↦ ouNoiseH lam t) (𝓝[>] 0) (𝓝 (-t)) := by simpa using hh.neg
    have hsqrt := (hb.mul (((tendsto_const_nhds (x := T)).mul hb).sub (hh'.pow 2))).sqrt
    have hsq : √(t * (T * t - (-t) ^ 2)) = t * √(T - t) := by
      rw [show t * (T * t - (-t) ^ 2) = t ^ 2 * (T - t) by ring, sqrt_mul (sq_nonneg t),
        sqrt_sq ht.le]
    rwa [hsq] at hsqrt
  have hlim := ((hexp.mul hh).div hden (mul_pos ht (sqrt_pos.mpr (sub_pos.mpr htT))).ne').congr
    fun lam ↦ (ouNoiseSkewCoeff_def lam T t).symm
  have h1 : 1 * t / (t * √(T - t)) = 1 / √(T - t) := by field_simp [ht.ne']
  rwa [h1] at hlim

/-- Low-mean-reversion limit $\lambda \to 0^+$ of `ouNoiseMarginalPDF sgn lam T x₀ t x`. -/
theorem tendsto_ouNoiseMarginalPDF_nhdsGT {sgn T x₀ t x : ℝ} (ht : 0 < t) (htT : t < T) :
    Tendsto (fun lam : ℝ ↦ ouNoiseMarginalPDF sgn lam T x₀ t x) (𝓝[>] 0)
      (𝓝 (TauCeti.Probability.skewNormalPDFReal x₀ √t (sgn * √(t / (T - t))) x)) := by
  have hm : Tendsto (fun lam : ℝ ↦ x₀ * rexp (-lam * t)) (𝓝[>] 0) (𝓝 x₀) := by
    have hc : Continuous (fun lam : ℝ ↦ x₀ * rexp (-lam * t)) :=
      continuous_const.mul (Real.continuous_exp.comp (continuous_neg.mul continuous_const))
    simpa [neg_zero, zero_mul, exp_zero, mul_one] using
      (hc.tendsto (0 : ℝ)).mono_left nhdsWithin_le_nhds
  have hv := tendsto_ouVarMinus_nhdsGT t; have hsk := tendsto_ouNoiseSkewCoeff_nhdsGT ht htT
  have h1 := (tendsto_const_nhds (x := (1 : ℝ))).div ((tendsto_const_nhds (x := π)).mul hv.sqrt)
    (mul_pos pi_pos (sqrt_pos.mpr ht)).ne'
  have h2 := (Real.continuous_exp.tendsto (-(x - x₀) ^ 2 / (2 * t))).comp
    (((((tendsto_const_nhds (x := x)).sub hm).pow 2).neg).div
      ((tendsto_const_nhds (x := (2 : ℝ))).mul hv) (by positivity))
  have h3 := (contDiff_gaussianTailIntegral (n := 1)).continuous.continuousAt.tendsto.comp
    (((tendsto_const_nhds (x := sgn)).mul hsk).mul ((tendsto_const_nhds (x := x)).sub hm))
  have htarget : (1 / (π * √t)) * rexp (-(x - x₀) ^ 2 / (2 * t)) *
      gaussianTailIntegral (sgn * (1 / √(T - t)) * (x - x₀)) =
      TauCeti.Probability.skewNormalPDFReal x₀ √t (sgn * √(t / (T - t))) x := by
    have hσ := sqrt_pos.mpr ht; have hs : √(2 * π) ≠ 0 := (sqrt_pos.mpr (by positivity)).ne'
    rw [TauCeti.Probability.skewNormalPDFReal_of_pos hσ, ← stdGaussianPDF_def,
      ← stdGaussianCDF_def, stdGaussianPDF_eq,
      show (sgn * √(t / (T - t))) * ((x - x₀) / √t) = sgn * (1 / √(T - t)) * (x - x₀) by
        rw [sqrt_div ht.le]; field_simp [hσ.ne'],
      show stdGaussianCDF (sgn * (1 / √(T - t)) * (x - x₀)) = (√(2 * π))⁻¹ *
        gaussianTailIntegral (sgn * (1 / √(T - t)) * (x - x₀)) by
        rw [gaussianTailIntegral_eq_sqrt_two_pi_mul_stdGaussianCDF]; field_simp [hs],
      div_pow, sq_sqrt ht.le]
    field_simp [hσ.ne', hs, pi_ne_zero]; rw [sq_sqrt (by positivity)]; ring
  rw [← htarget]
  exact ((h1.mul h2).mul h3).congr fun lam ↦ (ouNoiseMarginalPDF_def sgn lam T x₀ t x).symm

/-! ### Lamperti transform extension (autonomous bounded positive $C^1$ volatility) -/

/-- Normalized Lamperti Doob Radon–Nikodym density
$\Phi\bigl(\mathrm{sgn}\,\Lambda(z)/\sqrt{T-t}\bigr) /
\Phi\bigl(\mathrm{sgn}\,\Lambda(z_0)/\sqrt{T}\bigr)$ built on canonical
`ProbabilityTheory.lampertiTransform`. -/
@[expose] def lampertiDoobDensity (σ : ℝ → ℝ) (a sgn T z₀ t z : ℝ) : ℝ :=
  stdGaussianCDF (sgn * ProbabilityTheory.lampertiTransform σ a z / √(T - t)) /
    stdGaussianCDF (sgn * ProbabilityTheory.lampertiTransform σ a z₀ / √T)

/-- Definitional formula for `lampertiDoobDensity`. -/
theorem lampertiDoobDensity_def (σ : ℝ → ℝ) (a sgn T z₀ t z : ℝ) :
    lampertiDoobDensity σ a sgn T z₀ t z =
      stdGaussianCDF (sgn * ProbabilityTheory.lampertiTransform σ a z / √(T - t)) /
        stdGaussianCDF (sgn * ProbabilityTheory.lampertiTransform σ a z₀ / √T) := rfl

/-- Autonomous Lamperti-transformed Brownian process
$Z_t = \Lambda^{-1}(\Lambda(z_0) + W_t)$ built on canonical `ProbabilityTheory.lampertiInv`. -/
@[expose] def lampertiBrownianProcess {Ω : Type*} (σ : ℝ → ℝ) (a z₀ : ℝ) (W : ℝ≥0 → Ω → ℝ)
    (t : ℝ≥0) (ω : Ω) : ℝ :=
  ProbabilityTheory.lampertiInv σ a (ProbabilityTheory.lampertiTransform σ a z₀ + W t ω)

/-- Definitional formula for `lampertiBrownianProcess`. -/
theorem lampertiBrownianProcess_def {Ω : Type*} (σ : ℝ → ℝ) (a z₀ : ℝ) (W : ℝ≥0 → Ω → ℝ)
    (t : ℝ≥0) (ω : Ω) : lampertiBrownianProcess σ a z₀ W t ω =
      ProbabilityTheory.lampertiInv σ a (ProbabilityTheory.lampertiTransform σ a z₀ + W t ω) := rfl

/-- Autonomous Lamperti Doob measure on $\Omega$ tilted by `lampertiDoobDensity` along
`lampertiBrownianProcess`. -/
@[expose] def lampertiDoobMeasure {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (σ : ℝ → ℝ)
    (a sgn T z₀ : ℝ) (W : ℝ≥0 → Ω → ℝ) (t : ℝ≥0) : Measure Ω :=
  P.withDensity fun ω ↦ ENNReal.ofReal
    (lampertiDoobDensity σ a sgn T z₀ (t : ℝ) (lampertiBrownianProcess σ a z₀ W t ω))

/-- Definitional formula for `lampertiDoobMeasure`. -/
theorem lampertiDoobMeasure_def {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (σ : ℝ → ℝ)
    (a sgn T z₀ : ℝ) (W : ℝ≥0 → Ω → ℝ) (t : ℝ≥0) : lampertiDoobMeasure P σ a sgn T z₀ W t =
      P.withDensity fun ω ↦ ENNReal.ofReal
        (lampertiDoobDensity σ a sgn T z₀ (t : ℝ) (lampertiBrownianProcess σ a z₀ W t ω)) := rfl

private lemma lampertiTransform_lampertiBrownianProcess {Ω : Type*} {σ : ℝ → ℝ} {C : ℝ}
    (hσ : ContDiff ℝ 1 σ) (hσ_pos : ∀ z, 0 < σ z) (hσ_le : ∀ z, σ z ≤ C)
    (a z₀ : ℝ) (W : ℝ≥0 → Ω → ℝ) (t : ℝ≥0) (ω : Ω) :
    ProbabilityTheory.lampertiTransform σ a (lampertiBrownianProcess σ a z₀ W t ω) =
      ProbabilityTheory.lampertiTransform σ a z₀ + W t ω := by
  rw [lampertiBrownianProcess_def,
    ProbabilityTheory.lampertiInv_eq_lampertiOrderIsoOfBounded_symm hσ hσ_pos hσ_le a,
    ProbabilityTheory.self_lampertiOrderIsoOfBounded_symm_apply]

private lemma lampertiDoobDensity_eval_process {Ω : Type*} {σ : ℝ → ℝ} {C : ℝ}
    (hσ : ContDiff ℝ 1 σ) (hσ_pos : ∀ z, 0 < σ z) (hσ_le : ∀ z, σ z ≤ C)
    (a sgn T z₀ : ℝ) (W : ℝ≥0 → Ω → ℝ) (t : ℝ≥0) (ω : Ω) :
    lampertiDoobDensity σ a sgn T z₀ (t : ℝ) (lampertiBrownianProcess σ a z₀ W t ω) =
      stdGaussianCDF (sgn * (ProbabilityTheory.lampertiTransform σ a z₀ + W t ω) / √(T - t)) /
        stdGaussianCDF (sgn * ProbabilityTheory.lampertiTransform σ a z₀ / √T) := by
  rw [lampertiDoobDensity_def,
    lampertiTransform_lampertiBrownianProcess hσ hσ_pos hσ_le a z₀ W t ω]

private lemma integral_stdGaussianCDF_affine_gaussianReal (a b m : ℝ) (v : ℝ≥0) :
    ∫ y, stdGaussianCDF (a * y + b) ∂gaussianReal m v =
      stdGaussianCDF ((a * m + b) / √(1 + a ^ 2 * (v : ℝ))) := by
  rcases eq_or_ne v 0 with rfl | hv0
  · simp [NNReal.coe_zero, mul_zero, add_zero, sqrt_one, div_one]
  · have hv : 0 < (v : ℝ) := NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr hv0)
    have hσ := sqrt_pos.mpr hv
    rw [gaussianReal_of_var_ne_zero m hv0]
    have hpt : ∀ y : ℝ, (gaussianPDF m v y).toReal * stdGaussianCDF (a * y + b) =
        (√(v : ℝ))⁻¹ * (stdGaussianPDF ((√(v : ℝ))⁻¹ * (y - m)) *
          stdGaussianCDF ((a * √(v : ℝ)) * ((√(v : ℝ))⁻¹ * (y - m)) + (a * m + b))) :=
      fun y ↦ by
        rw [gaussianPDF_def, ENNReal.toReal_ofReal (gaussianPDFReal_nonneg _ _ _),
          TauCeti.Probability.gaussianPDFReal_eq_gaussianPDFReal_zero_one, ← stdGaussianPDF_def]
        have h1 : (y - m) / √(v : ℝ) = (√(v : ℝ))⁻¹ * (y - m) := by rw [div_eq_inv_mul]
        have h2 : a * √(v : ℝ) * ((√(v : ℝ))⁻¹ * (y - m)) + (a * m + b) = a * y + b := by
          field_simp [hσ.ne']; ring
        rw [h1, h2]; ring
    simp_rw [integral_withDensity_eq_integral_toReal_smul (measurable_gaussianPDF m v)
      (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top), smul_eq_mul, hpt, integral_const_mul,
      integral_sub_right_eq_self (fun z ↦ stdGaussianPDF ((√(v : ℝ))⁻¹ * z) *
        stdGaussianCDF (a * √(v : ℝ) * ((√(v : ℝ))⁻¹ * z) + (a * m + b))) m,
      Measure.integral_comp_mul_left (fun u ↦ stdGaussianPDF u *
        stdGaussianCDF (a * √(v : ℝ) * u + (a * m + b))) (√(v : ℝ))⁻¹,
      smul_eq_mul, inv_inv, abs_of_pos hσ, ← mul_assoc, inv_mul_cancel₀ hσ.ne', one_mul,
      integral_stdGaussianPDF_mul_stdGaussianCDF_affine, mul_pow, sq_sqrt hv.le]

/-- For every autonomous bounded positive $C^1$ volatility $\sigma$ and $t < T$,
`lampertiDoobMeasure` is a probability measure. -/
theorem isProbabilityMeasure_lampertiDoobMeasure {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {W : ℝ≥0 → Ω → ℝ} (hW : IsPreBrownianReal W P) {σ : ℝ → ℝ} {C : ℝ}
    (hσ : ContDiff ℝ 1 σ) (hσ_pos : ∀ z, 0 < σ z) (hσ_le : ∀ z, σ z ≤ C)
    (a : ℝ) {sgn T : ℝ} (hsgn : sgn = 1 ∨ sgn = -1) (z₀ : ℝ) {t : ℝ≥0} (ht : (t : ℝ) < T) :
    IsProbabilityMeasure (lampertiDoobMeasure P σ a sgn T z₀ W t) := by
  let y₀ : ℝ := ProbabilityTheory.lampertiTransform σ a z₀
  have hmeas : Measurable fun y : ℝ ↦
      stdGaussianCDF (sgn / √(T - t) * y + sgn * y₀ / √(T - t)) :=
    continuous_stdGaussianCDF.measurable.comp (by fun_prop)
  have hcomp : (fun ω ↦ lampertiDoobDensity σ a sgn T z₀ (t : ℝ)
      (lampertiBrownianProcess σ a z₀ W t ω)) =
      (fun y : ℝ ↦ stdGaussianCDF (sgn / √(T - t) * y + sgn * y₀ / √(T - t)) /
        stdGaussianCDF (sgn * y₀ / √T)) ∘ W t := funext fun ω ↦ by
    dsimp only [Function.comp_apply, y₀]
    rw [lampertiDoobDensity_eval_process hσ hσ_pos hσ_le]; ring_nf
  have hint : Integrable (fun ω ↦ lampertiDoobDensity σ a sgn T z₀ (t : ℝ)
      (lampertiBrownianProcess σ a z₀ W t ω)) P := by
    have := (hW.hasLaw_eval 0).isProbabilityMeasure
    refine Integrable.of_mem_Icc 0 (stdGaussianCDF (sgn * y₀ / √T))⁻¹ ?_ (ae_of_all _ fun ω ↦ ?_)
    · rw [hcomp]; exact (hmeas.div_const _).comp_aemeasurable (hW.aemeasurable t)
    · rw [lampertiDoobDensity_eval_process hσ hσ_pos hσ_le, div_eq_mul_inv]
      exact ⟨mul_nonneg (stdGaussianCDF_nonneg _) (inv_nonneg.mpr (stdGaussianCDF_nonneg _)),
        mul_le_of_le_one_left (inv_nonneg.mpr (stdGaussianCDF_nonneg _))
          (stdGaussianCDF_lt_one _).le⟩
  have hmass : ∫ ω, lampertiDoobDensity σ a sgn T z₀ (t : ℝ)
      (lampertiBrownianProcess σ a z₀ W t ω) ∂P = 1 := by
    simp_rw [lampertiDoobDensity_eval_process hσ hσ_pos hσ_le, integral_div]
    have hcomp' : (fun ω ↦ stdGaussianCDF (sgn * (y₀ + W t ω) / √(T - t))) =
        (fun y : ℝ ↦ stdGaussianCDF (sgn / √(T - t) * y + sgn * y₀ / √(T - t))) ∘ W t :=
      funext fun ω ↦ by dsimp only [Function.comp_apply]; ring_nf
    rw [hcomp', (hW.hasLaw_eval t).integral_comp hmeas.aestronglyMeasurable,
      integral_stdGaussianCDF_affine_gaussianReal]
    have hT0 : 0 < T := lt_of_le_of_lt t.coe_nonneg ht
    have hsq1 : sgn ^ 2 = 1 := by rcases hsgn with rfl | rfl <;> norm_num
    have hrad : √(1 + (sgn / √(T - t)) ^ 2 * (t : ℝ)) = √T / √(T - t) := by
      rw [div_pow, hsq1, sq_sqrt (sub_pos.mpr ht).le,
        show 1 + 1 / (T - t) * (t : ℝ) = T / (T - t) by field_simp [(sub_pos.mpr ht).ne']; ring,
        sqrt_div hT0.le]
    rw [mul_zero, zero_add, hrad, div_div_div_cancel_right₀ (sqrt_pos.mpr (sub_pos.mpr ht)).ne',
      div_self (stdGaussianCDF_ne_zero _)]
  refine ⟨?_⟩
  rw [lampertiDoobMeasure_def, withDensity_apply _ MeasurableSet.univ,
    Measure.restrict_univ, ← ofReal_integral_eq_lintegral_ofReal hint ?_, hmass, ENNReal.ofReal_one]
  exact ae_of_all _ fun ω ↦ by
    change (0 : ℝ) ≤
      lampertiDoobDensity σ a sgn T z₀ (t : ℝ) (lampertiBrownianProcess σ a z₀ W t ω)
    rw [lampertiDoobDensity_def]
    exact div_nonneg (stdGaussianCDF_nonneg _) (stdGaussianCDF_nonneg _)

/-- Under `lampertiDoobMeasure`, the Lamperti coordinate $\Lambda(Z_t)$ has the exact extended
skew-normal law `extendedSkewNormalMeasure (Λ z₀) (√t) (sgn * √(t/(T-t))) (sgn * Λ z₀ / √T)`,
and $Z_t$ itself has its pushforward law under $\Lambda^{-1}$. -/
theorem map_lampertiDoobMeasure_eq {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {W : ℝ≥0 → Ω → ℝ} (hW : IsPreBrownianReal W P) {σ : ℝ → ℝ} {C : ℝ}
    (hσ : ContDiff ℝ 1 σ) (hσ_pos : ∀ z, 0 < σ z) (hσ_le : ∀ z, σ z ≤ C)
    (a : ℝ) {sgn T : ℝ} (hsgn : sgn = 1 ∨ sgn = -1) (z₀ : ℝ) {t : ℝ≥0} (ht0 : 0 < t)
    (htT : (t : ℝ) < T) :
    (lampertiDoobMeasure P σ a sgn T z₀ W t).map
        (fun ω ↦ ProbabilityTheory.lampertiTransform σ a (lampertiBrownianProcess σ a z₀ W t ω)) =
      extendedSkewNormalMeasure (ProbabilityTheory.lampertiTransform σ a z₀) (√(t : ℝ))
        (sgn * √((t : ℝ) / (T - (t : ℝ))))
        (sgn * ProbabilityTheory.lampertiTransform σ a z₀ / √T) ∧
    (lampertiDoobMeasure P σ a sgn T z₀ W t).map (lampertiBrownianProcess σ a z₀ W t) =
      (extendedSkewNormalMeasure (ProbabilityTheory.lampertiTransform σ a z₀) (√(t : ℝ))
        (sgn * √((t : ℝ) / (T - (t : ℝ))))
        (sgn * ProbabilityTheory.lampertiTransform σ a z₀ / √T)).map
          (ProbabilityTheory.lampertiInv σ a) := by
  let y₀ : ℝ := ProbabilityTheory.lampertiTransform σ a z₀
  let Y : Ω → ℝ := fun ω ↦ y₀ + W t ω
  let φ : ℝ → ℝ := fun y ↦ stdGaussianCDF (sgn * y / √(T - t)) / stdGaussianCDF (sgn * y₀ / √T)
  have hY_ae : AEMeasurable Y P := aemeasurable_const.add (hW.aemeasurable t)
  let Y' : Ω → ℝ := hY_ae.mk Y
  have hY'_meas : Measurable Y' := hY_ae.measurable_mk
  have hYY' : Y =ᵐ[P] Y' := hY_ae.ae_eq_mk
  have hφ : Measurable φ := (continuous_stdGaussianCDF.measurable.comp (by fun_prop)).div_const _
  have hmap_P : P.map Y' = gaussianReal y₀ t := by
    rw [← Measure.map_congr hYY']
    simpa only [Y, zero_add] using (gaussianReal_const_add (hW.hasLaw_eval t) y₀).map_eq
  have hQ_eq : lampertiDoobMeasure P σ a sgn T z₀ W t =
      P.withDensity (fun ω ↦ ENNReal.ofReal (φ (Y' ω))) := by
    rw [lampertiDoobMeasure_def]
    refine withDensity_congr_ae (hYY'.mono fun ω hω ↦ congrArg ENNReal.ofReal ?_)
    rw [lampertiDoobDensity_eval_process hσ hσ_pos hσ_le a sgn T z₀ W t ω]; exact congrArg φ hω
  have hQ_ac : lampertiDoobMeasure P σ a sgn T z₀ W t ≪ P :=
    hQ_eq ▸ withDensity_absolutelyContinuous P _
  have hY_map : (lampertiDoobMeasure P σ a sgn T z₀ W t).map Y =
      extendedSkewNormalMeasure y₀ (√(t : ℝ)) (sgn * √((t : ℝ) / (T - (t : ℝ))))
        (sgn * y₀ / √T) := by
    rw [Measure.map_congr (hQ_ac.ae_eq hYY'), hQ_eq]
    change (P.withDensity ((fun y ↦ ENNReal.ofReal (φ y)) ∘ Y')).map Y' = _
    rw [Measure.map_withDensity_comp hY'_meas hφ.ennreal_ofReal, hmap_P,
      gaussianReal_of_var_ne_zero y₀ ht0.ne',
      ← withDensity_mul _ (measurable_gaussianPDF y₀ t) hφ.ennreal_ofReal,
      extendedSkewNormalMeasure_def]
    congr 1; ext y; simp only [Pi.mul_apply, gaussianPDF_def]
    rw [← ENNReal.ofReal_mul (gaussianPDFReal_nonneg _ _ _)]; congr 1
    have hT0 : 0 < T := lt_of_le_of_lt t.coe_nonneg htT
    have hTt : 0 < T - t := sub_pos.mpr htT
    have hsq1 : sgn ^ 2 = 1 := by rcases hsgn with rfl | rfl <;> norm_num
    have hrad : √(1 + (sgn * √((t : ℝ) / (T - t))) ^ 2) = √T / √(T - t) := by
      rw [mul_pow, hsq1, one_mul, sq_sqrt (div_nonneg t.coe_nonneg hTt.le),
        show 1 + (t : ℝ) / (T - t) = T / (T - t) by field_simp [hTt.ne']; ring, sqrt_div hT0.le]
    have harg : (sgn * √((t : ℝ) / (T - t))) * ((y - y₀) / √(t : ℝ)) +
        (sgn * y₀ / √T) * √(1 + (sgn * √((t : ℝ) / (T - t))) ^ 2) = sgn * y / √(T - t) := by
      rw [hrad, sqrt_div t.coe_nonneg]
      field_simp [(sqrt_pos.mpr hT0).ne', (sqrt_pos.mpr hTt).ne',
        (Real.sqrt_pos.mpr (NNReal.coe_pos.mpr ht0)).ne']; ring
    rw [TauCeti.Probability.gaussianPDFReal_eq_gaussianPDFReal_zero_one, ← stdGaussianPDF_def,
      extendedSkewNormalPDF_of_pos (Real.sqrt_pos.mpr (NNReal.coe_pos.mpr ht0)), harg]; ring
  have hLam_eq : (fun ω ↦ ProbabilityTheory.lampertiTransform σ a
      (lampertiBrownianProcess σ a z₀ W t ω)) = Y :=
    funext fun ω ↦ lampertiTransform_lampertiBrownianProcess hσ hσ_pos hσ_le a z₀ W t ω
  have hΨ_meas : Measurable (ProbabilityTheory.lampertiInv σ a) := by
    rw [ProbabilityTheory.lampertiInv_eq_lampertiOrderIsoOfBounded_symm hσ hσ_pos hσ_le a]
    exact (ProbabilityTheory.lampertiOrderIsoOfBounded hσ hσ_pos hσ_le a).symm.continuous.measurable
  refine ⟨by rwa [hLam_eq], ?_⟩
  rw [← hY_map, Measure.map_congr (hQ_ac.ae_eq hYY'), Measure.map_map hΨ_meas hY'_meas]
  exact Measure.map_congr (hQ_ac.ae_eq (hYY'.mono fun ω hω ↦ congrArg _ hω))

/-- Constant-volatility specialization of `map_lampertiDoobMeasure_eq`: for
$\sigma(z) \equiv c > 0$, $Z_t = c(x_0 + W_t)$ has the scaled extended skew-normal law
`extendedSkewNormalMeasure (c * x₀) (c * √t) (sgn * √(t / (T - t))) (sgn * x₀ / √T)`. -/
theorem map_lampertiDoobMeasure_const_eq {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {W : ℝ≥0 → Ω → ℝ} (hW : IsPreBrownianReal W P)
    {sgn T : ℝ} (hsgn : sgn = 1 ∨ sgn = -1) (x₀ : ℝ) {c : ℝ} (hc : 0 < c) {t : ℝ≥0}
    (ht0 : 0 < t) (htT : (t : ℝ) < T) :
    (lampertiDoobMeasure P (fun _ ↦ c) 0 sgn T (c * x₀) W t).map (fun ω ↦ c * (x₀ + W t ω)) =
      extendedSkewNormalMeasure (c * x₀) (c * √(t : ℝ))
        (sgn * √((t : ℝ) / (T - (t : ℝ)))) (sgn * x₀ / √T) := by
  have hσ : ContDiff ℝ 1 (fun _ : ℝ ↦ c) := contDiff_const
  let X : Ω → ℝ := fun ω ↦ c * (x₀ + W t ω)
  let φ : ℝ → ℝ := fun z ↦ lampertiDoobDensity (fun _ ↦ c) 0 sgn T (c * x₀) (t : ℝ) z
  let v : ℝ≥0 := ⟨c ^ 2 * t, by positivity⟩
  have hX_ae : AEMeasurable X P :=
    aemeasurable_const.mul (aemeasurable_const.add (hW.aemeasurable t))
  let X' : Ω → ℝ := hX_ae.mk X
  have hX'_meas : Measurable X' := hX_ae.measurable_mk
  have hXX' : X =ᵐ[P] X' := hX_ae.ae_eq_mk
  have hlam_c : ∀ z : ℝ, ProbabilityTheory.lampertiTransform (fun _ ↦ c) 0 z = z / c := fun z ↦ by
    rw [ProbabilityTheory.lampertiTransform_const, sub_zero]
  have hlam0 : ProbabilityTheory.lampertiTransform (fun _ ↦ c) 0 (c * x₀) = x₀ := by
    rw [hlam_c, mul_div_cancel_left₀ _ hc.ne']
  have hinv : ProbabilityTheory.lampertiInv (fun _ ↦ c) 0 = fun y ↦ c * y := by
    rw [ProbabilityTheory.lampertiInv_eq_lampertiOrderIsoOfBounded_symm hσ (fun _ ↦ hc)
      (fun _ ↦ le_rfl) 0]
    ext y
    apply (ProbabilityTheory.lampertiOrderIsoOfBounded hσ (fun _ ↦ hc)
      (fun _ ↦ le_rfl) 0).injective
    rw [OrderIso.apply_symm_apply, ProbabilityTheory.lampertiOrderIsoOfBounded_apply,
      hlam_c, mul_div_cancel_left₀ _ hc.ne']
  have hφ : Measurable φ := (continuous_stdGaussianCDF.measurable.comp
    (by simpa only [hlam_c] using (by fun_prop : Measurable fun z : ℝ ↦
      sgn * (z / c) / √(T - t)))).div_const _
  have hQ_eq : lampertiDoobMeasure P (fun _ ↦ c) 0 sgn T (c * x₀) W t =
      P.withDensity (fun ω ↦ ENNReal.ofReal (φ (X' ω))) := by
    rw [lampertiDoobMeasure_def]
    refine withDensity_congr_ae (hXX'.mono fun ω hω ↦ congrArg ENNReal.ofReal ?_)
    have hZ : lampertiBrownianProcess (fun _ ↦ c) 0 (c * x₀) W t ω = X ω := by
      rw [lampertiBrownianProcess_def, hinv, hlam0]
    rw [hZ]; exact congrArg φ hω
  have hQ_ac : lampertiDoobMeasure P (fun _ ↦ c) 0 sgn T (c * x₀) W t ≪ P :=
    hQ_eq ▸ withDensity_absolutelyContinuous P _
  have hmap_P : P.map X' = gaussianReal (c * x₀) v := by
    rw [← Measure.map_congr hXX']
    have hY_ae : AEMeasurable (fun ω ↦ x₀ + W t ω) P := aemeasurable_const.add (hW.aemeasurable t)
    let Y' := hY_ae.mk (fun ω ↦ x₀ + W t ω)
    have hY'eq : (fun ω ↦ x₀ + W t ω) =ᵐ[P] Y' := hY_ae.ae_eq_mk
    rw [Measure.map_congr (hY'eq.mono fun ω hω ↦ congrArg (c * ·) hω),
      show (fun ω ↦ c * Y' ω) = (fun u ↦ c * u) ∘ Y' from rfl,
      ← Measure.map_map (measurable_const_mul c) hY_ae.measurable_mk,
      ← Measure.map_congr hY'eq,
      (gaussianReal_const_add (hW.hasLaw_eval t) x₀).map_eq, zero_add, gaussianReal_map_const_mul]
    exact congrArg (gaussianReal (c * x₀)) (NNReal.coe_injective rfl)
  have hv_ne : v ≠ 0 := by rw [← NNReal.coe_ne_zero]; exact (mul_pos (sq_pos_of_pos hc) ht0).ne'
  rw [Measure.map_congr (hQ_ac.ae_eq hXX'), hQ_eq]
  change (P.withDensity ((fun z ↦ ENNReal.ofReal (φ z)) ∘ X')).map X' = _
  rw [Measure.map_withDensity_comp hX'_meas hφ.ennreal_ofReal, hmap_P,
    gaussianReal_of_var_ne_zero (c * x₀) hv_ne,
    ← withDensity_mul _ (measurable_gaussianPDF _ _) hφ.ennreal_ofReal,
    extendedSkewNormalMeasure_def]
  congr 1; ext z; simp only [Pi.mul_apply, gaussianPDF_def]
  rw [← ENNReal.ofReal_mul (gaussianPDFReal_nonneg _ _ _)]; congr 1
  have hT0 : 0 < T := lt_of_le_of_lt t.coe_nonneg htT
  have hTt : 0 < T - t := sub_pos.mpr htT
  have hsq1 : sgn ^ 2 = 1 := by rcases hsgn with rfl | rfl <;> norm_num
  have hω : √(v : ℝ) = c * √(t : ℝ) := by
    rw [show (v : ℝ) = c ^ 2 * t from rfl, sqrt_mul (sq_nonneg c), sqrt_sq hc.le]
  have hrad : √(1 + (sgn * √((t : ℝ) / (T - t))) ^ 2) = √T / √(T - t) := by
    rw [mul_pow, hsq1, one_mul, sq_sqrt (div_nonneg t.coe_nonneg hTt.le),
      show 1 + (t : ℝ) / (T - t) = T / (T - t) by field_simp [hTt.ne']; ring, sqrt_div hT0.le]
  have harg : (sgn * √((t : ℝ) / (T - t))) * ((z - c * x₀) / (c * √(t : ℝ))) +
      (sgn * x₀ / √T) * √(1 + (sgn * √((t : ℝ) / (T - t))) ^ 2) = sgn * (z / c) / √(T - t) := by
    rw [hrad, sqrt_div t.coe_nonneg]
    field_simp [hc.ne', (sqrt_pos.mpr hT0).ne', (sqrt_pos.mpr hTt).ne',
      (Real.sqrt_pos.mpr (NNReal.coe_pos.mpr ht0)).ne']; ring
  rw [TauCeti.Probability.gaussianPDFReal_eq_gaussianPDFReal_zero_one, ← stdGaussianPDF_def,
    show φ z = stdGaussianCDF (sgn * (z / c) / √(T - t)) / stdGaussianCDF (sgn * x₀ / √T) by
      dsimp only [φ]; rw [lampertiDoobDensity_def, hlam_c, hlam0],
    hω, extendedSkewNormalPDF_of_pos (mul_pos hc (Real.sqrt_pos.mpr (NNReal.coe_pos.mpr ht0))),
    harg]; ring

/-- KL divergence variational optimality for `lampertiDoobMeasure` under any autonomous bounded
positive $C^1$ volatility $\sigma$ and $t < T$. -/
theorem klDiv_lampertiDoobMeasure_le {Ω : Type*} [MeasurableSpace Ω]
    {P Q' : Measure Ω} [IsProbabilityMeasure Q'] {W : ℝ≥0 → Ω → ℝ}
    (hW : IsPreBrownianReal W P) {σ : ℝ → ℝ} {C : ℝ}
    (hσ : ContDiff ℝ 1 σ) (hσ_pos : ∀ z, 0 < σ z) (hσ_le : ∀ z, σ z ≤ C)
    (a : ℝ) {sgn T : ℝ} (hsgn : sgn = 1 ∨ sgn = -1) (z₀ : ℝ) {t : ℝ≥0} (htT : (t : ℝ) < T)
    (hmap : Q'.map (lampertiBrownianProcess σ a z₀ W t) =
      (lampertiDoobMeasure P σ a sgn T z₀ W t).map (lampertiBrownianProcess σ a z₀ W t))
    (hkl : klDiv Q' P ≠ ⊤) :
    klDiv (lampertiDoobMeasure P σ a sgn T z₀ W t) P =
        ENNReal.ofReal (∫ ω, Real.log (lampertiDoobDensity σ a sgn T z₀ (t : ℝ)
          (lampertiBrownianProcess σ a z₀ W t ω)) ∂(lampertiDoobMeasure P σ a sgn T z₀ W t)) ∧
      klDiv (lampertiDoobMeasure P σ a sgn T z₀ W t) P ≤ klDiv Q' P ∧
      (klDiv (lampertiDoobMeasure P σ a sgn T z₀ W t) P = klDiv Q' P ↔
        Q' = lampertiDoobMeasure P σ a sgn T z₀ W t) := by
  have := (hW.hasLaw_eval 0).isProbabilityMeasure
  let Z : Ω → ℝ := lampertiBrownianProcess σ a z₀ W t
  let φ : ℝ → ℝ := fun z ↦ lampertiDoobDensity σ a sgn T z₀ (t : ℝ) z
  let y₀ : ℝ := ProbabilityTheory.lampertiTransform σ a z₀
  have hΨ_meas : Measurable (ProbabilityTheory.lampertiInv σ a) := by
    rw [ProbabilityTheory.lampertiInv_eq_lampertiOrderIsoOfBounded_symm hσ hσ_pos hσ_le a]
    exact (ProbabilityTheory.lampertiOrderIsoOfBounded hσ hσ_pos hσ_le a).symm.continuous.measurable
  have hZ : AEMeasurable Z P :=
    hΨ_meas.comp_aemeasurable (aemeasurable_const.add (hW.aemeasurable t))
  have hLam_meas : Measurable (ProbabilityTheory.lampertiTransform σ a) :=
    (ProbabilityTheory.contDiff_lampertiTransform hσ hσ_pos a).continuous.measurable
  have hφ : Measurable φ := (continuous_stdGaussianCDF.measurable.comp
    ((measurable_const.mul hLam_meas).div_const _)).div_const _
  have hφ_pos : ∀ z : ℝ, 0 < φ z := fun z ↦ div_pos (stdGaussianCDF_pos _) (stdGaussianCDF_pos _)
  have hmem_fn : ∀ ω, φ (Z ω) ∈ Icc 0 (stdGaussianCDF (sgn * y₀ / √T))⁻¹ := fun ω ↦ by
    change lampertiDoobDensity σ a sgn T z₀ (t : ℝ) (lampertiBrownianProcess σ a z₀ W t ω) ∈ _
    rw [lampertiDoobDensity_def, div_eq_mul_inv]
    exact ⟨mul_nonneg (stdGaussianCDF_nonneg _) (inv_nonneg.mpr (stdGaussianCDF_nonneg _)),
      mul_le_of_le_one_left (inv_nonneg.mpr (stdGaussianCDF_nonneg _))
        (stdGaussianCDF_lt_one _).le⟩
  have hφ_int : Integrable (fun ω ↦ φ (Z ω)) P :=
    Integrable.of_mem_Icc 0 (stdGaussianCDF (sgn * y₀ / √T))⁻¹ (hφ.comp_aemeasurable hZ)
      (ae_of_all _ hmem_fn)
  have hφ_mass : ∫ ω, φ (Z ω) ∂P = 1 := by
    have hu :=
      (isProbabilityMeasure_lampertiDoobMeasure hW hσ hσ_pos hσ_le a hsgn z₀ htT).measure_univ
    rw [lampertiDoobMeasure_def, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
      ← ofReal_integral_eq_lintegral_ofReal hφ_int (ae_of_all _ fun ω ↦ (hφ_pos (Z ω)).le),
      ENNReal.ofReal_eq_one] at hu
    exact hu
  obtain ⟨B, hB⟩ := (isCompact_Icc (a := (0 : ℝ))
    (b := (stdGaussianCDF (sgn * y₀ / √T))⁻¹)).image continuous_mul_log |>.isBounded.exists_norm_le
  have hφlog_int : Integrable (fun ω ↦ Real.log (φ (Z ω)) * φ (Z ω)) P :=
    Integrable.of_bound
      ((hφ.comp_aemeasurable hZ).log.mul (hφ.comp_aemeasurable hZ)).aestronglyMeasurable B
      (ae_of_all _ fun ω ↦ by rw [mul_comm]; exact hB _ ⟨φ (Z ω), hmem_fn ω, rfl⟩)
  exact klDiv_withDensity_le_of_map_eq_ae hZ hφ hφ_pos hφ_int hφ_mass hφlog_int hmap hkl

end Papers.arxiv_2301_09225

end
