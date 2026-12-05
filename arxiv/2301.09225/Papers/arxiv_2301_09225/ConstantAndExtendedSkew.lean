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
public import PaperLib.Probability.Distributions.ExtendedSkewNormal
public import Mathlib.Analysis.Calculus.Deriv.Basic

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import TauCeti.Probability.Distributions.Gaussian.Affine

/-!
# Constant-Skewness and Extended-Class Skew-Normal Diffusions

This module formalizes under standard Lean axioms the constant-skewness and extended-class
skew-normal diffusions connected to Section 3 and Appendix A of Max-Olivier Hongler and Daniele
Rinaldo, *Skew-Normal Diffusions* (`arXiv:2301.09225 (v4)`, dated 2025-11-19), including pathwise
SDE existence, uniqueness, and strong adaptedness on $[0, T]$, exact Kolmogorov forward equations,
the compatibility ODE system, special-case diffusions, the two-time Doob transition kernel and
Chapman–Kolmogorov semigroup, translated initial conditions, and truncated-Gaussian first-moment
drift representations.

## Main declarations

- **Constant-skewness diffusions**: `constSkewPsi`, `constSkewPsi_mem_Ioc`, `constSkewDrift`,
  `constSkewDrift_eq_psi_mul_deriv_log`, `lipschitzWith_constSkewDrift`,
  `existsUnique_solvesTimeInhomogAdditiveSDE_constSkew`, `stronglyAdapted_constSkewSDESolution`,
  `constSkewPDF`, `constSkewPDF_eq_skewNormalPDF`, `integral_constSkewPDF_eq_one`,
  `kolmogorovForwardUnitOp_constSkewPDF_eq_zero`.
- **Extended skew-normal class and compatibility ODE (Proposition 2, Appendix A)**:
  `extendedClassPDF`, `extendedClassPDF_eq_skewNormalPDF`, `integral_extendedClassPDF_eq_one`,
  `extendedClassDrift`, `extendedClassDrift_eq_psi_mul_deriv_log`,
  `kolmogorovForwardUnitOp_extendedClassPDF_eq`,
  `kolmogorovForwardUnitOp_extendedClassPDF_eq_zero`, `extendedClassODE_iff_lambda`,
  `existsUnique_solvesTimeInhomogAdditiveSDE_extendedClass`,
  `stronglyAdapted_extendedClassSDESolution`.
- **Special cases (Corollary 2, constant correlation, and constant skewness) and translations**:
  `hasDerivAt_timeVarSkewAlpha`, `kolmogorovForwardUnitOp_timeVarSkew_eq_zero`,
  `hasDerivAt_constSkewAlpha`, `constCorrAlpha_eq_lambda`, `hasDerivAt_constCorrAlpha`,
  `kolmogorovForwardUnitOp_constCorr_eq_zero`, `kolmogorovForwardUnitOp_translate`,
  `kolmogorovForwardUnitOp_translated_extendedClassPDF_eq_zero`,
  `integral_translated_extendedClassPDF_eq_one`.
- **Two-time Doob kernel and semigroup**: `timeVarDoobKernel`,
  `backwardDiffusionOp_timeVarH_eq_zero`, `integral_gaussianTailIntegral_mul_gaussianPDFReal`,
  `integral_timeVarDoobKernel_eq_one`, `integral_gaussianPDFReal_mul_gaussianPDFReal`,
  `chapmanKolmogorov_timeVarDoobKernel`.
- **Truncated-Gaussian drift identities (Section 3.2, Proposition 3, Remark 4)**:
  `inverseMillsRatio_eq_truncatedGaussian_Ioi`, `inverseMillsRatio_eq_truncatedGaussian_Iic`,
  `neg_inverseMillsRatio_neg_eq_truncatedGaussian_Ioi`,
  `neg_inverseMillsRatio_neg_eq_truncatedGaussian_Iic`,
  `inverseMillsRatio_eq_stdTruncatedGaussian_Ioi`,
  `inverseMillsRatio_eq_stdTruncatedGaussian_Iic`,
  `extendedClassDrift_eq_truncatedGaussian_Ioi`, `extendedClassDrift_eq_truncatedGaussian_Iic`,
  `extendedClassDrift_eq_stdTruncatedGaussian_Ioi`,
  `extendedClassDrift_eq_stdTruncatedGaussian_Iic`.

## Source correspondence

From `skn_new_version_final.tex` (`arXiv:2301.09225 (v4)`,
2025-11-19):
- **Section 3.1 & Appendix A** (Eqs. (24)–(26), Eqs. (49)–(53)):
  Proposition 2 (`extendedClassPDF`, `extendedClassDrift`,
  `kolmogorovForwardUnitOp_extendedClassPDF_eq_zero`, `extendedClassODE_iff_lambda`, pathwise SDE
  results), Remark 3, and Corollary 2 (`kolmogorovForwardUnitOp_timeVarSkew_eq_zero`, constant
  correlation `kolmogorovForwardUnitOp_constCorr_eq_zero`, and constant skewness `constSkewPsi` /
  `constSkewDrift` / `constSkewPDF`).
- **Two-time Doob semigroup & translations**: `timeVarDoobKernel`,
  `backwardDiffusionOp_timeVarH_eq_zero`, Chapman–Kolmogorov semigroup, and translated initial
  conditions (`kolmogorovForwardUnitOp_translated_extendedClassPDF_eq_zero`).
- **Section 3.2** (Eqs. (27)–(29)):
  Proposition 3 and Remark 4 (truncated-Gaussian dynamic censoring drift
  identities).
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2301_09225

/-! ### Private calculus helpers -/

private lemma sq_of_eq_one_or_neg_one {sgn : ℝ} (hsgn : sgn = 1 ∨ sgn = -1) : sgn ^ 2 = 1 := by
  rcases hsgn with rfl | rfl <;> norm_num

private lemma hasDerivAt_log_gaussianTailIntegral_mul (a x : ℝ) :
    HasDerivAt (fun y ↦ Real.log (gaussianTailIntegral (a * y)))
      (a * inverseMillsRatio (a * x)) x := by
  have h1 : HasDerivAt (fun y : ℝ ↦ a * y) a x := by
    simpa only [mul_one] using (hasDerivAt_id' x).const_mul a
  have h2 : HasDerivAt (fun y : ℝ ↦ gaussianTailIntegral (a * y))
      (Real.exp (-(a * x) ^ 2 / 2) * a) x := by
    simpa only [Function.comp_def] using (hasDerivAt_gaussianTailIntegral (a * x)).comp x h1
  refine (h2.log (gaussianTailIntegral_ne_zero (a * x))).congr_deriv ?_
  rw [inverseMillsRatio_eq_exp_div_gaussianTailIntegral]
  ring

private lemma hasDerivAt_inv_pi_sqrt {t : ℝ} (ht : 0 < t) :
    HasDerivAt (fun s : ℝ ↦ (Real.pi * Real.sqrt s)⁻¹)
      (-(2 * t)⁻¹ * (Real.pi * Real.sqrt t)⁻¹) t := by
  have hsq_pos : 0 < Real.sqrt t := Real.sqrt_pos.mpr ht
  have hpi_sq_ne : Real.pi * Real.sqrt t ≠ 0 := mul_ne_zero Real.pi_ne_zero hsq_pos.ne'
  have h1 : HasDerivAt (fun s : ℝ ↦ Real.pi * Real.sqrt s)
      (Real.pi * (1 / (2 * Real.sqrt t))) t :=
    ((hasDerivAt_id' t).sqrt ht.ne').const_mul Real.pi
  refine (h1.inv hpi_sq_ne).congr_deriv ?_
  have hsq2 : Real.sqrt t ^ 2 = t := Real.sq_sqrt ht.le
  field_simp [hpi_sq_ne, hsq_pos.ne', ht.ne', Real.pi_ne_zero]
  rw [hsq2]

private lemma hasDerivAt_exp_neg_sq_div_two_mul {t : ℝ} (ht : 0 < t) (x : ℝ) :
    HasDerivAt (fun s : ℝ ↦ Real.exp (-x ^ 2 / (2 * s)))
      ((x ^ 2 / (2 * t ^ 2)) * Real.exp (-x ^ 2 / (2 * t))) t := by
  have h2t : 0 < 2 * t := by positivity
  have hlin : HasDerivAt (fun s : ℝ ↦ 2 * s) 2 t := by
    simpa only [mul_one] using (hasDerivAt_id' t).const_mul 2
  have harg : HasDerivAt (fun s : ℝ ↦ -x ^ 2 / (2 * s)) (x ^ 2 / (2 * t ^ 2)) t := by
    refine ((hasDerivAt_const t (-x ^ 2)).fun_div hlin h2t.ne').congr_deriv ?_
    field_simp [ht.ne']
    ring
  refine harg.exp.congr_deriv ?_
  ring

private lemma hasDerivAt_exp_neg_sq_div_two_mul_space (t y : ℝ) :
    HasDerivAt (fun z : ℝ ↦ Real.exp (-z ^ 2 / (2 * t)))
      ((-y / t) * Real.exp (-y ^ 2 / (2 * t))) y := by
  by_cases ht : t = 0
  · subst ht
    simpa using hasDerivAt_const y (1 : ℝ)
  have harg : HasDerivAt (fun z : ℝ ↦ -z ^ 2 / (2 * t)) (-y / t) y := by
    refine ((((hasDerivAt_id' y).fun_pow 2).fun_neg).div_const (2 * t)).congr_deriv ?_
    field_simp [ht]
    ring
  refine harg.exp.congr_deriv ?_
  ring

private lemma hasDerivAt_exp_neg_mul_sq_div_two (a x : ℝ) :
    HasDerivAt (fun y : ℝ ↦ Real.exp (-(a * y) ^ 2 / 2))
      ((-a ^ 2 * x) * Real.exp (-(a * x) ^ 2 / 2)) x := by
  have hlin : HasDerivAt (fun y : ℝ ↦ a * y) a x := by
    simpa only [mul_one] using (hasDerivAt_id' x).const_mul a
  have harg : HasDerivAt (fun y : ℝ ↦ -(a * y) ^ 2 / 2) (-a ^ 2 * x) x := by
    refine ((((hlin.fun_pow 2).fun_neg).div_const 2)).congr_deriv ?_
    ring
  refine harg.exp.congr_deriv ?_
  ring

/-! ### Constant-skewness diffusions -/

section ConstantSkewness

/-- Time-dependent drift damping factor $\psi_t = (2 + \alpha^2 t) / (2(1 + \alpha^2 t))$ for
constant-skewness diffusions. -/
@[expose] def constSkewPsi (α t : ℝ) : ℝ :=
  (2 + α ^ 2 * t) / (2 * (1 + α ^ 2 * t))

/-- Definitional formula for `constSkewPsi`. -/
theorem constSkewPsi_def (α t : ℝ) :
    constSkewPsi α t = (2 + α ^ 2 * t) / (2 * (1 + α ^ 2 * t)) :=
  rfl

/-- Initial value `constSkewPsi α 0 = 1`. -/
@[simp, grind =]
theorem constSkewPsi_zero (α : ℝ) : constSkewPsi α 0 = 1 := by
  rw [constSkewPsi_def]
  ring

/-- Value at zero skewness `constSkewPsi 0 t = 1`. -/
@[simp, grind =]
theorem constSkewPsi_zero_skew (t : ℝ) : constSkewPsi 0 t = 1 := by
  rw [constSkewPsi_def]
  ring

/-- Range bound $1/2 < \psi_t \le 1$ for `constSkewPsi` when $t \ge 0$. -/
theorem constSkewPsi_mem_Ioc (α : ℝ) {t : ℝ} (ht : 0 ≤ t) :
    1 / 2 < constSkewPsi α t ∧ constSkewPsi α t ≤ 1 := by
  rw [constSkewPsi_def]
  have hnn : 0 ≤ α ^ 2 * t := mul_nonneg (sq_nonneg α) ht
  have hden : 0 < 1 + α ^ 2 * t := by linarith
  constructor
  · rw [div_lt_div_iff₀ (by positivity) (by positivity)]
    linarith
  · rw [div_le_one (by positivity)]
    linarith

/-- Positivity of `constSkewPsi` for $t \ge 0$. -/
theorem constSkewPsi_pos (α : ℝ) {t : ℝ} (ht : 0 ≤ t) : 0 < constSkewPsi α t :=
  lt_trans (by norm_num) (constSkewPsi_mem_Ioc α ht).1

/-- Drift $\mu(t, x) = \mathrm{sgn}\,\alpha\,\psi_t\,r(\mathrm{sgn}\,\alpha\,x)$ of the
constant-skewness diffusion SDE. -/
@[expose] def constSkewDrift (sgn α t x : ℝ) : ℝ :=
  sgn * α * constSkewPsi α t * inverseMillsRatio (sgn * α * x)

/-- Definitional formula for `constSkewDrift`. -/
theorem constSkewDrift_def (sgn α t x : ℝ) :
    constSkewDrift sgn α t x =
      sgn * α * constSkewPsi α t * inverseMillsRatio (sgn * α * x) :=
  rfl

/-- Representation of `constSkewDrift` as $\psi_t \partial_x \log \int_{-\infty}^{\pm \alpha x}
e^{-s^2/2}\,\mathrm{d}s$. -/
theorem constSkewDrift_eq_psi_mul_deriv_log (sgn α t x : ℝ) :
    constSkewDrift sgn α t x =
      constSkewPsi α t * deriv (fun y ↦ Real.log (gaussianTailIntegral (sgn * α * y))) x := by
  rw [constSkewDrift_def, (hasDerivAt_log_gaussianTailIntegral_mul (sgn * α) x).deriv]
  ring

/-- Uniform spatial `‖α‖₊ ^ 2`-Lipschitz continuity of `constSkewDrift sgn α t` for all $t \ge 0$
and $\mathrm{sgn} \in \{1, -1\}$. -/
theorem lipschitzWith_constSkewDrift {sgn : ℝ} (hsgn : sgn = 1 ∨ sgn = -1) (α : ℝ) {t : ℝ}
    (ht : 0 ≤ t) :
    LipschitzWith (‖α‖₊ ^ 2) (constSkewDrift sgn α t) := by
  refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
  rw [Real.dist_eq, Real.dist_eq, constSkewDrift_def, constSkewDrift_def, ← mul_sub]
  have hpsi := constSkewPsi_mem_Ioc α ht
  have hpsi_pos : 0 < constSkewPsi α t := constSkewPsi_pos α ht
  have hsgn_abs : |sgn| = 1 := by rcases hsgn with rfl | rfl <;> norm_num
  have hlip := abs_inverseMillsRatio_sub_le (sgn * α * x) (sgn * α * y)
  have harg : |sgn * α * x - sgn * α * y| = |α| * |x - y| := by
    rw [← mul_sub, abs_mul, abs_mul, hsgn_abs, one_mul]
  have hpref : |sgn * α * constSkewPsi α t| ≤ |α| := by
    rw [abs_mul, abs_mul, hsgn_abs, one_mul, abs_of_pos hpsi_pos]
    exact mul_le_of_le_one_right (abs_nonneg α) hpsi.2
  rw [abs_mul]
  calc |sgn * α * constSkewPsi α t| *
        |inverseMillsRatio (sgn * α * x) - inverseMillsRatio (sgn * α * y)|
      ≤ |α| * (|α| * |x - y|) :=
        mul_le_mul hpref (hlip.trans_eq harg) (abs_nonneg _) (abs_nonneg α)
    _ = ((‖α‖₊ ^ 2 : ℝ≥0) : ℝ) * |x - y| := by
        rw [NNReal.coe_pow, coe_nnNorm, Real.norm_eq_abs]
        ring

/-- Joint continuity of `constSkewDrift sgn α` on $[0, T] \times \mathbb{R}$. -/
theorem continuousOn_uncurry_constSkewDrift (sgn α T : ℝ) :
    ContinuousOn (Function.uncurry (constSkewDrift sgn α)) (Set.Icc 0 T ×ˢ Set.univ) := by
  have hden : ∀ p ∈ Set.Icc (0 : ℝ) T ×ˢ (Set.univ : Set ℝ), 2 * (1 + α ^ 2 * p.1) ≠ 0 := by
    intro p hp
    have hnn : 0 ≤ α ^ 2 * p.1 := mul_nonneg (sq_nonneg α) hp.1.1
    linarith
  have hpsi : ContinuousOn (fun p : ℝ × ℝ ↦ constSkewPsi α p.1) (Set.Icc 0 T ×ˢ Set.univ) := by
    simp_rw [constSkewPsi_def]
    exact ((continuous_const.add (continuous_const.mul continuous_fst)).continuousOn).div
      ((continuous_const.mul
        (continuous_const.add (continuous_const.mul continuous_fst))).continuousOn) hden
  have hmills : ContinuousOn (fun p : ℝ × ℝ ↦ inverseMillsRatio (sgn * α * p.2))
      (Set.Icc 0 T ×ˢ Set.univ) :=
    (continuous_inverseMillsRatio.comp (continuous_const.mul continuous_snd)).continuousOn
  have heq : Function.uncurry (constSkewDrift sgn α) =
      fun p : ℝ × ℝ ↦ sgn * α * constSkewPsi α p.1 * inverseMillsRatio (sgn * α * p.2) := by
    ext ⟨t, x⟩
    rfl
  rw [heq]
  exact ((continuousOn_const.mul hpsi).mul hmills)

/-- Pathwise existence and uniqueness on $[0, T]$ ($T \ge 0$) for the constant-skewness
additive-noise SDE driven by any continuous path. -/
theorem existsUnique_solvesTimeInhomogAdditiveSDE_constSkew {sgn : ℝ} (hsgn : sgn = 1 ∨ sgn = -1)
    (α : ℝ) {T : ℝ} (hT : 0 ≤ T) (y₀ : ℝ) {w : ℝ → ℝ} (hw : ContinuousOn w (Set.Icc 0 T)) :
    ∃ Y : ℝ → ℝ, SolvesTimeInhomogAdditiveSDE (constSkewDrift sgn α) T y₀ w Y ∧
      ∀ Y' : ℝ → ℝ, SolvesTimeInhomogAdditiveSDE (constSkewDrift sgn α) T y₀ w Y' →
        Set.EqOn Y' Y (Set.Icc 0 T) :=
  existsUnique_solvesTimeInhomogAdditiveSDE hT (continuousOn_uncurry_constSkewDrift sgn α T)
    (fun _ hs ↦ lipschitzWith_constSkewDrift hsgn α hs.1) hw

/-- Strong filtration adaptedness on $[0, T]$ for the canonical pathwise solution of the
constant-skewness SDE driven by an adapted continuous process. -/
theorem stronglyAdapted_constSkewSDESolution {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {sgn : ℝ} (hsgn : sgn = 1 ∨ sgn = -1) (α : ℝ) (T : ℝ≥0)
    (y₀ : ℝ) {w : ℝ≥0 → Ω → ℝ} (hw_adap : Adapted ℱ w)
    (hw_cont : ∀ ω, ContinuousOn (fun s : ℝ ↦ w s.toNNReal ω) (Set.Icc 0 (T : ℝ)))
    {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) (T : ℝ)) :
    Measurable[ℱ t.toNNReal]
      (fun ω ↦ timeInhomogSDESolution (constSkewDrift sgn α) (T : ℝ) y₀
        (fun s ↦ w s.toNNReal ω) t) :=
  stronglyAdapted_timeInhomogSDESolution (continuousOn_uncurry_constSkewDrift sgn α (T : ℝ))
    (fun _ hs ↦ lipschitzWith_constSkewDrift hsgn α hs.1) hw_adap hw_cont ht

/-- Transition probability density $Q^\pm(x, t) = \frac{1}{\pi\sqrt{t}} e^{-x^2/(2t)}
\int_{-\infty}^{\pm \alpha x} e^{-s^2/2}\,\mathrm{d}s$ of the constant-skewness diffusion. -/
@[expose] def constSkewPDF (sgn α t x : ℝ) : ℝ :=
  (1 / (Real.pi * Real.sqrt t)) * Real.exp (-x ^ 2 / (2 * t)) *
    gaussianTailIntegral (sgn * α * x)

/-- Definitional formula for `constSkewPDF`. -/
theorem constSkewPDF_def (sgn α t x : ℝ) :
    constSkewPDF sgn α t x =
      (1 / (Real.pi * Real.sqrt t)) * Real.exp (-x ^ 2 / (2 * t)) *
        gaussianTailIntegral (sgn * α * x) :=
  rfl

/-- Identification of `constSkewPDF` with Azzalini's canonical skew-normal density
`TauCeti.Probability.skewNormalPDFReal 0 (√t) (sgn * α * √t)` for $t > 0$. -/
theorem constSkewPDF_eq_skewNormalPDF (sgn α : ℝ) {t : ℝ} (ht : 0 < t) (x : ℝ) :
    constSkewPDF sgn α t x =
      TauCeti.Probability.skewNormalPDFReal 0 (Real.sqrt t) (sgn * α * Real.sqrt t) x := by
  have hst : 0 < Real.sqrt t := Real.sqrt_pos.mpr ht
  have hs2pi : 0 < Real.sqrt (2 * Real.pi) := Real.sqrt_pos.mpr (by positivity)
  have h2pi_sq : Real.sqrt (2 * Real.pi) ^ 2 = 2 * Real.pi := Real.sq_sqrt (by positivity)
  have harg : (sgn * α * Real.sqrt t) * (x / Real.sqrt t) = sgn * α * x := by
    field_simp [hst.ne']
  have hexp : -(x / Real.sqrt t) ^ 2 / 2 = -x ^ 2 / (2 * t) := by
    rw [div_pow, Real.sq_sqrt ht.le]
    ring
  rw [constSkewPDF_def, TauCeti.Probability.skewNormalPDFReal_of_pos hst, sub_zero,
    ← stdGaussianPDF_def, ← stdGaussianCDF_def, stdGaussianPDF_eq,
    gaussianTailIntegral_eq_sqrt_two_pi_mul_stdGaussianCDF, harg, hexp]
  calc (1 / (Real.pi * Real.sqrt t)) * Real.exp (-x ^ 2 / (2 * t)) *
        (Real.sqrt (2 * Real.pi) * stdGaussianCDF (sgn * α * x))
      = (Real.sqrt (2 * Real.pi) ^ 2 / (Real.pi * Real.sqrt t)) *
          ((Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-x ^ 2 / (2 * t))) *
          stdGaussianCDF (sgn * α * x) := by
        field_simp [hs2pi.ne', Real.pi_ne_zero, hst.ne']
    _ = (2 / Real.sqrt t) * ((Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-x ^ 2 / (2 * t))) *
          stdGaussianCDF (sgn * α * x) := by
        rw [h2pi_sq]
        field_simp [Real.pi_ne_zero, hst.ne']

/-- Normalization $\int_{\mathbb{R}} Q^\pm(x, t)\,\mathrm{d}x = 1$ for every $t > 0$. -/
theorem integral_constSkewPDF_eq_one (sgn α : ℝ) {t : ℝ} (ht : 0 < t) :
    ∫ x, constSkewPDF sgn α t x = 1 := by
  simp_rw [constSkewPDF_eq_skewNormalPDF sgn α ht]
  exact TauCeti.Probability.integral_skewNormalPDFReal (Real.sqrt_pos.mpr ht) _ _

end ConstantSkewness

/-! ### Extended class of skew-normal diffusions and compatibility ODE -/

section ExtendedClass

/-- Extended-class skew-normal transition density $Q^\pm(x, t) = \frac{1}{\pi\sqrt{t}}
e^{-x^2/(2t)} \int_{-\infty}^{\pm \alpha_t x} e^{-s^2/2}\,\mathrm{d}s$. -/
@[expose] def extendedClassPDF (sgn : ℝ) (α : ℝ → ℝ) (t x : ℝ) : ℝ :=
  (1 / (Real.pi * Real.sqrt t)) * Real.exp (-x ^ 2 / (2 * t)) *
    gaussianTailIntegral (sgn * α t * x)

/-- Definitional formula for `extendedClassPDF`. -/
theorem extendedClassPDF_def (sgn : ℝ) (α : ℝ → ℝ) (t x : ℝ) :
    extendedClassPDF sgn α t x =
      (1 / (Real.pi * Real.sqrt t)) * Real.exp (-x ^ 2 / (2 * t)) *
        gaussianTailIntegral (sgn * α t * x) :=
  rfl

/-- Constant-skewness density as a special case of `extendedClassPDF`. -/
theorem constSkewPDF_eq_extendedClassPDF (sgn α t x : ℝ) :
    constSkewPDF sgn α t x = extendedClassPDF sgn (fun _ ↦ α) t x :=
  rfl

/-- Identification of `extendedClassPDF` with canonical `TauCeti.Probability.skewNormalPDFReal`
for $t > 0$. -/
theorem extendedClassPDF_eq_skewNormalPDF (sgn : ℝ) (α : ℝ → ℝ) {t : ℝ} (ht : 0 < t) (x : ℝ) :
    extendedClassPDF sgn α t x =
      TauCeti.Probability.skewNormalPDFReal 0 (Real.sqrt t) (sgn * α t * Real.sqrt t) x :=
  constSkewPDF_eq_skewNormalPDF sgn (α t) ht x

/-- Normalization $\int_{\mathbb{R}} Q^\pm(x, t)\,\mathrm{d}x = 1$ for `extendedClassPDF` when
$t > 0$. -/
theorem integral_extendedClassPDF_eq_one (sgn : ℝ) (α : ℝ → ℝ) {t : ℝ} (ht : 0 < t) :
    ∫ x, extendedClassPDF sgn α t x = 1 :=
  integral_constSkewPDF_eq_one sgn (α t) ht

/-- Extended-class drift $\mu(t, x) = \mathrm{sgn}\,\psi_t\,\alpha_t\,r(\mathrm{sgn}\,\alpha_t x)$.
-/
@[expose] def extendedClassDrift (sgn : ℝ) (ψ α : ℝ → ℝ) (t x : ℝ) : ℝ :=
  sgn * ψ t * α t * inverseMillsRatio (sgn * α t * x)

/-- Definitional formula for `extendedClassDrift`. -/
theorem extendedClassDrift_def (sgn : ℝ) (ψ α : ℝ → ℝ) (t x : ℝ) :
    extendedClassDrift sgn ψ α t x =
      sgn * ψ t * α t * inverseMillsRatio (sgn * α t * x) :=
  rfl

/-- Constant-skewness drift as a special case of `extendedClassDrift`. -/
theorem constSkewDrift_eq_extendedClassDrift (sgn α t x : ℝ) :
    constSkewDrift sgn α t x = extendedClassDrift sgn (constSkewPsi α) (fun _ ↦ α) t x := by
  rw [constSkewDrift_def, extendedClassDrift_def]
  ring

/-- Logarithmic-derivative representation of `extendedClassDrift`. -/
theorem extendedClassDrift_eq_psi_mul_deriv_log (sgn : ℝ) (ψ α : ℝ → ℝ) (t x : ℝ) :
    extendedClassDrift sgn ψ α t x =
      ψ t * deriv (fun y ↦ Real.log (gaussianTailIntegral (sgn * α t * y))) x := by
  rw [extendedClassDrift_def, (hasDerivAt_log_gaussianTailIntegral_mul (sgn * α t) x).deriv]
  ring

private lemma hasDerivAt_extendedClassPDF_time {sgn : ℝ} {α : ℝ → ℝ} {t α' : ℝ} (ht : 0 < t)
    (hα : HasDerivAt α α' t) (x : ℝ) :
    HasDerivAt (fun s ↦ extendedClassPDF sgn α s x)
      ((-(1 / (2 * t)) + x ^ 2 / (2 * t ^ 2)) * extendedClassPDF sgn α t x +
        (Real.pi * Real.sqrt t)⁻¹ * Real.exp (-x ^ 2 / (2 * t)) *
          (sgn * α' * x * Real.exp (-(sgn * α t * x) ^ 2 / 2))) t := by
  have h1 := hasDerivAt_inv_pi_sqrt ht
  have h2 := hasDerivAt_exp_neg_sq_div_two_mul ht x
  have h3 : HasDerivAt (fun s : ℝ ↦ gaussianTailIntegral (sgn * α s * x))
      (Real.exp (-(sgn * α t * x) ^ 2 / 2) * (sgn * α' * x)) t := by
    simpa only [Function.comp_def] using
      (hasDerivAt_gaussianTailIntegral (sgn * α t * x)).comp t ((hα.const_mul sgn).mul_const x)
  have hfun : (fun s : ℝ ↦ extendedClassPDF sgn α s x) =
      fun s ↦ (Real.pi * Real.sqrt s)⁻¹ * Real.exp (-x ^ 2 / (2 * s)) *
        gaussianTailIntegral (sgn * α s * x) := by
    ext s
    rw [extendedClassPDF_def, one_div]
  rw [hfun]
  refine ((h1.fun_mul h2).fun_mul h3).congr_deriv ?_
  rw [extendedClassPDF_def, one_div]
  ring

private lemma hasDerivAt_extendedClassPDF_space {sgn : ℝ} (hsgn : sgn = 1 ∨ sgn = -1) (a : ℝ)
    (t y : ℝ) :
    HasDerivAt (fun z ↦ extendedClassPDF sgn (fun _ ↦ a) t z)
      ((-y / t) * extendedClassPDF sgn (fun _ ↦ a) t y +
        sgn * a * (Real.pi * Real.sqrt t)⁻¹ * Real.exp (-y ^ 2 / (2 * t)) *
          Real.exp (-(a * y) ^ 2 / 2)) y := by
  have h1 : HasDerivAt (fun z : ℝ ↦ (Real.pi * Real.sqrt t)⁻¹ * Real.exp (-z ^ 2 / (2 * t)))
      ((Real.pi * Real.sqrt t)⁻¹ * ((-y / t) * Real.exp (-y ^ 2 / (2 * t)))) y :=
    (hasDerivAt_exp_neg_sq_div_two_mul_space t y).const_mul _
  have hlin : HasDerivAt (fun z : ℝ ↦ sgn * a * z) (sgn * a) y := by
    simpa only [mul_one] using (hasDerivAt_id' y).const_mul (sgn * a)
  have h2 : HasDerivAt (fun z : ℝ ↦ gaussianTailIntegral (sgn * a * z))
      (Real.exp (-(sgn * a * y) ^ 2 / 2) * (sgn * a)) y := by
    simpa only [Function.comp_def] using (hasDerivAt_gaussianTailIntegral (sgn * a * y)).comp y hlin
  have hfun : (fun z : ℝ ↦ extendedClassPDF sgn (fun _ ↦ a) t z) =
      fun z ↦ ((Real.pi * Real.sqrt t)⁻¹ * Real.exp (-z ^ 2 / (2 * t))) *
        gaussianTailIntegral (sgn * a * z) := by
    ext z
    rw [extendedClassPDF_def, one_div]
  rw [hfun]
  refine (h1.fun_mul h2).congr_deriv ?_
  have hsgn2 : (sgn * a * y) ^ 2 = (a * y) ^ 2 := by
    rw [show (sgn * a * y) ^ 2 = sgn ^ 2 * (a * y) ^ 2 by ring, sq_of_eq_one_or_neg_one hsgn,
      one_mul]
  rw [extendedClassPDF_def, one_div, hsgn2]
  ring

private lemma hasDerivAt_deriv_extendedClassPDF_space {sgn : ℝ} (hsgn : sgn = 1 ∨ sgn = -1)
    (a : ℝ) {t : ℝ} (ht : 0 < t) (x : ℝ) :
    HasDerivAt (deriv (extendedClassPDF sgn (fun _ ↦ a) t))
      ((-(1 / t) + x ^ 2 / t ^ 2) * extendedClassPDF sgn (fun _ ↦ a) t x -
        sgn * a * x * (2 / t + a ^ 2) * (Real.pi * Real.sqrt t)⁻¹ *
          Real.exp (-x ^ 2 / (2 * t)) * Real.exp (-(a * x) ^ 2 / 2)) x := by
  have hfn : deriv (extendedClassPDF sgn (fun _ ↦ a) t) =
      fun y ↦ (-y / t) * extendedClassPDF sgn (fun _ ↦ a) t y +
        sgn * a * (Real.pi * Real.sqrt t)⁻¹ *
          (Real.exp (-y ^ 2 / (2 * t)) * Real.exp (-(a * y) ^ 2 / 2)) := by
    ext y
    rw [(hasDerivAt_extendedClassPDF_space hsgn a t y).deriv]
    ring
  rw [hfn]
  have hneg_div : HasDerivAt (fun y : ℝ ↦ -y / t) (-1 / t) x := by
    refine (((hasDerivAt_id' x).fun_neg).div_const t).congr_deriv ?_
    ring
  have hterm1 := hneg_div.fun_mul (hasDerivAt_extendedClassPDF_space hsgn a t x)
  have hterm2 := ((hasDerivAt_exp_neg_sq_div_two_mul_space t x).fun_mul
    (hasDerivAt_exp_neg_mul_sq_div_two a x)).const_mul (sgn * a * (Real.pi * Real.sqrt t)⁻¹)
  refine (hterm1.fun_add hterm2).congr_deriv ?_
  field_simp [ht.ne']
  ring

private lemma hasDerivAt_extendedClassDrift_mul_pdf {sgn : ℝ} (hsgn : sgn = 1 ∨ sgn = -1)
    (ψ a : ℝ) {t : ℝ} (ht : 0 < t) (x : ℝ) :
    HasDerivAt
      (fun y ↦ extendedClassDrift sgn (fun _ ↦ ψ) (fun _ ↦ a) t y *
        extendedClassPDF sgn (fun _ ↦ a) t y)
      (-sgn * ψ * a * x * (1 / t + a ^ 2) * (Real.pi * Real.sqrt t)⁻¹ *
        Real.exp (-x ^ 2 / (2 * t)) * Real.exp (-(a * x) ^ 2 / 2)) x := by
  have hfun : (fun y : ℝ ↦ extendedClassDrift sgn (fun _ ↦ ψ) (fun _ ↦ a) t y *
      extendedClassPDF sgn (fun _ ↦ a) t y) =
      fun y ↦ sgn * ψ * a * (Real.pi * Real.sqrt t)⁻¹ *
        (Real.exp (-y ^ 2 / (2 * t)) * Real.exp (-(a * y) ^ 2 / 2)) := by
    ext y
    rw [extendedClassDrift_def, extendedClassPDF_def,
      inverseMillsRatio_eq_exp_div_gaussianTailIntegral, one_div]
    have hne := gaussianTailIntegral_ne_zero (sgn * a * y)
    rw [show (sgn * a * y) ^ 2 = sgn ^ 2 * (a * y) ^ 2 by ring, sq_of_eq_one_or_neg_one hsgn,
      one_mul]
    field_simp [hne]
  rw [hfun]
  have hd := ((hasDerivAt_exp_neg_sq_div_two_mul_space t x).fun_mul
    (hasDerivAt_exp_neg_mul_sq_div_two a x)).const_mul
    (sgn * ψ * a * (Real.pi * Real.sqrt t)⁻¹)
  refine hd.congr_deriv ?_
  field_simp [ht.ne']
  ring

/-- Exact residual of the Kolmogorov forward operator for the extended-class density and drift:
at any $(t, x)$ with $t > 0$ and $\mathrm{sgn} \in \{1, -1\}$, the operator equals a nonzero
Gaussian weight times $\alpha'(t) - \bigl((\psi_t - 1/2)\alpha_t^3 + \frac{\psi_t - 1}{t}\alpha_t
\bigr)$. -/
theorem kolmogorovForwardUnitOp_extendedClassPDF_eq {sgn : ℝ} {ψ α : ℝ → ℝ} {t α' : ℝ}
    (ht : 0 < t) (hsgn : sgn = 1 ∨ sgn = -1) (hα : HasDerivAt α α' t) (x : ℝ) :
    kolmogorovForwardUnitOp (extendedClassDrift sgn ψ α) (extendedClassPDF sgn α) t x =
      sgn * x * (Real.pi * Real.sqrt t)⁻¹ * Real.exp (-x ^ 2 / (2 * t)) *
        Real.exp (-(α t * x) ^ 2 / 2) *
          (α' - ((ψ t - 1 / 2) * α t ^ 3 + ((ψ t - 1) / t) * α t)) := by
  rw [kolmogorovForwardUnitOp_apply]
  have htime := (hasDerivAt_extendedClassPDF_time (sgn := sgn) ht hα x).deriv
  have hflux_eq : (fun y ↦ extendedClassDrift sgn ψ α t y * extendedClassPDF sgn α t y) =
      fun y ↦ extendedClassDrift sgn (fun _ ↦ ψ t) (fun _ ↦ α t) t y *
        extendedClassPDF sgn (fun _ ↦ α t) t y := rfl
  have hq_eq : extendedClassPDF sgn α t = extendedClassPDF sgn (fun _ ↦ α t) t := rfl
  have hflux := (hasDerivAt_extendedClassDrift_mul_pdf hsgn (ψ t) (α t) ht x).deriv
  have hxx := (hasDerivAt_deriv_extendedClassPDF_space hsgn (α t) ht x).deriv
  rw [htime, hflux_eq, hflux, hq_eq, hxx]
  rw [show (sgn * α t * x) ^ 2 = sgn ^ 2 * (α t * x) ^ 2 by ring, sq_of_eq_one_or_neg_one hsgn,
    one_mul]
  field_simp [ht.ne']
  ring

/-- **Kolmogorov forward equation for the extended skew-normal diffusion class**: if $t > 0$,
$\mathrm{sgn} \in \{1, -1\}$, and $\alpha$ satisfies the compatibility ODE
$\alpha'(t) = (\psi_t - 1/2)\alpha_t^3 + \frac{\psi_t - 1}{t}\alpha_t$, then the extended density
solves the Fokker–Planck PDE at $(t, x)$. -/
theorem kolmogorovForwardUnitOp_extendedClassPDF_eq_zero {sgn : ℝ} {ψ α : ℝ → ℝ} {t α' : ℝ}
    (ht : 0 < t) (hsgn : sgn = 1 ∨ sgn = -1) (hα : HasDerivAt α α' t)
    (hode : α' = (ψ t - 1 / 2) * α t ^ 3 + ((ψ t - 1) / t) * α t) (x : ℝ) :
    kolmogorovForwardUnitOp (extendedClassDrift sgn ψ α) (extendedClassPDF sgn α) t x = 0 := by
  rw [kolmogorovForwardUnitOp_extendedClassPDF_eq ht hsgn hα x, hode, sub_self, mul_zero]

/-- **Kolmogorov forward equation for the constant-skewness diffusion**: for every
$\mathrm{sgn} \in \{1, -1\}$, $\alpha \in \mathbb{R}$, $t > 0$, and $x \in \mathbb{R}$, the
constant-skewness density solves the Fokker–Planck equation with drift `constSkewDrift`. -/
theorem kolmogorovForwardUnitOp_constSkewPDF_eq_zero {sgn : ℝ} (hsgn : sgn = 1 ∨ sgn = -1)
    (α : ℝ) {t : ℝ} (ht : 0 < t) (x : ℝ) :
    kolmogorovForwardUnitOp (constSkewDrift sgn α) (constSkewPDF sgn α) t x = 0 := by
  have hdrift : constSkewDrift sgn α = extendedClassDrift sgn (constSkewPsi α) (fun _ ↦ α) := by
    ext s y
    exact constSkewDrift_eq_extendedClassDrift sgn α s y
  have hpdf : constSkewPDF sgn α = extendedClassPDF sgn (fun _ ↦ α) := rfl
  rw [hdrift, hpdf]
  refine kolmogorovForwardUnitOp_extendedClassPDF_eq_zero ht hsgn (hasDerivAt_const t α) ?_ x
  rw [constSkewPsi_def]
  have hden : 1 + α ^ 2 * t ≠ 0 := by
    have : 0 ≤ α ^ 2 * t := mul_nonneg (sq_nonneg α) ht.le
    linarith
  field_simp [ht.ne', hden]
  ring

/-- **Equivalent $\Lambda$-parameterization of the extended-class ODE**: if $t > 0$,
$|\Lambda(t)| < 1$, $\Lambda$ is differentiable at $t$ with derivative $\Lambda'$, and
$\alpha(s) = \Lambda(s) / \sqrt{s(1 - \Lambda(s)^2)}$ near $t$, then $\alpha$ solves the
compatibility ODE at $t$ if and only if $\Lambda' = \frac{\psi(t) - 1/2}{t}\Lambda(t)$. -/
theorem extendedClassODE_iff_lambda {ψ α Λ : ℝ → ℝ} {t Λ' : ℝ} (ht : 0 < t)
    (hΛ_lt : |Λ t| < 1) (hΛ : HasDerivAt Λ Λ' t)
    (hα_eq : ∀ᶠ s in 𝓝 t, α s = Λ s / Real.sqrt (s * (1 - Λ s ^ 2))) :
    HasDerivAt α ((ψ t - 1 / 2) * α t ^ 3 + ((ψ t - 1) / t) * α t) t ↔
      Λ' = ((ψ t - 1 / 2) / t) * Λ t := by
  have hΛ_abs := abs_lt.mp hΛ_lt
  have h1Λ : 0 < 1 - Λ t ^ 2 := by nlinarith [hΛ_abs.1, hΛ_abs.2]
  have hD_pos : 0 < t * (1 - Λ t ^ 2) := mul_pos ht h1Λ
  have hsqD_pos : 0 < Real.sqrt (t * (1 - Λ t ^ 2)) := Real.sqrt_pos.mpr hD_pos
  have hsq2 : Real.sqrt (t * (1 - Λ t ^ 2)) ^ 2 = t * (1 - Λ t ^ 2) := Real.sq_sqrt hD_pos.le
  have hD_deriv : HasDerivAt (fun s : ℝ ↦ s * (1 - Λ s ^ 2))
      ((1 - Λ t ^ 2) - 2 * t * Λ t * Λ') t := by
    have h1 : HasDerivAt (fun s : ℝ ↦ 1 - Λ s ^ 2) (-(2 * Λ t * Λ')) t := by
      refine ((hasDerivAt_const t (1 : ℝ)).fun_sub (hΛ.fun_pow 2)).congr_deriv ?_
      ring
    refine ((hasDerivAt_id' t).fun_mul h1).congr_deriv ?_
    ring
  set α' : ℝ :=
    (2 * t * Λ' - Λ t * (1 - Λ t ^ 2)) /
      (2 * (t * (1 - Λ t ^ 2)) * Real.sqrt (t * (1 - Λ t ^ 2)))
  have hα_deriv : HasDerivAt α α' t := by
    refine ((hΛ.fun_div (hD_deriv.sqrt hD_pos.ne') hsqD_pos.ne').congr_of_eventuallyEq
      hα_eq).congr_deriv ?_
    dsimp only [α']
    field_simp [hD_pos.ne', hsqD_pos.ne']
    rw [hsq2]; ring
  have hiff : α' = (ψ t - 1 / 2) * α t ^ 3 + ((ψ t - 1) / t) * α t ↔
      Λ' = ((ψ t - 1 / 2) / t) * Λ t := by
    rw [hα_eq.self_of_nhds]
    dsimp only [α']
    have hmul_eq : ((ψ t - 1 / 2) * (Λ t / Real.sqrt (t * (1 - Λ t ^ 2))) ^ 3 +
          ((ψ t - 1) / t) * (Λ t / Real.sqrt (t * (1 - Λ t ^ 2)))) *
          (2 * (t * (1 - Λ t ^ 2)) * Real.sqrt (t * (1 - Λ t ^ 2))) =
        Λ t ^ 3 + (2 * ψ t - 2) * Λ t := by
      field_simp [ht.ne', h1Λ.ne', hsqD_pos.ne']; rw [hsq2]; ring
    have hden : 2 * (t * (1 - Λ t ^ 2)) * Real.sqrt (t * (1 - Λ t ^ 2)) ≠ 0 := by positivity
    rw [div_eq_iff hden, hmul_eq]
    constructor <;> intro h
    · field_simp [ht.ne']; linarith
    · rw [h]; field_simp [ht.ne']; ring
  exact ⟨fun h ↦ hiff.mp (hα_deriv.unique h), fun h ↦ hα_deriv.congr_deriv (hiff.mpr h)⟩

/-- Spatial Lipschitz constant $|\psi(s)| \alpha(s)^2 \le K$ for `extendedClassDrift sgn ψ α s`
when $\mathrm{sgn} \in \{1, -1\}$. -/
theorem lipschitzWith_extendedClassDrift_of_bound {sgn : ℝ} (hsgn : sgn = 1 ∨ sgn = -1)
    {ψ α : ℝ → ℝ} {s : ℝ} {K : ℝ≥0} (hK : |ψ s| * α s ^ 2 ≤ (K : ℝ)) :
    LipschitzWith K (extendedClassDrift sgn ψ α s) := by
  refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
  rw [Real.dist_eq, Real.dist_eq, extendedClassDrift_def, extendedClassDrift_def, ← mul_sub]
  have hsgn_abs : |sgn| = 1 := by rcases hsgn with rfl | rfl <;> norm_num
  have hlip := abs_inverseMillsRatio_sub_le (sgn * α s * x) (sgn * α s * y)
  have harg : |sgn * α s * x - sgn * α s * y| = |α s| * |x - y| := by
    rw [← mul_sub, abs_mul, abs_mul, hsgn_abs, one_mul]
  have hpref : |sgn * ψ s * α s| = |ψ s| * |α s| := by
    rw [abs_mul, abs_mul, hsgn_abs, one_mul]
  rw [abs_mul, hpref]
  calc |ψ s| * |α s| *
        |inverseMillsRatio (sgn * α s * x) - inverseMillsRatio (sgn * α s * y)|
      ≤ (|ψ s| * |α s|) * (|α s| * |x - y|) :=
        mul_le_mul_of_nonneg_left (hlip.trans_eq harg) (by positivity)
    _ = (|ψ s| * α s ^ 2) * |x - y| := by rw [← mul_assoc, mul_assoc |ψ s|, ← sq, sq_abs]
    _ ≤ (K : ℝ) * |x - y| := mul_le_mul_of_nonneg_right hK (abs_nonneg _)

/-- Uniform spatial Lipschitz constant on $[0, T]$ for `extendedClassDrift sgn ψ α` when $\psi$
and $\alpha$ are continuous on $[0, T]$. -/
theorem exists_lipschitzWith_extendedClassDrift_on {sgn : ℝ} (hsgn : sgn = 1 ∨ sgn = -1)
    {ψ α : ℝ → ℝ} {T : ℝ} (hT : 0 ≤ T) (hψ : ContinuousOn ψ (Set.Icc 0 T))
    (hα : ContinuousOn α (Set.Icc 0 T)) :
    ∃ K : ℝ≥0, ∀ s ∈ Set.Icc 0 T, LipschitzWith K (extendedClassDrift sgn ψ α s) := by
  have hcont : ContinuousOn (fun s : ℝ ↦ |ψ s| * α s ^ 2) (Set.Icc 0 T) :=
    hψ.abs.mul (hα.pow 2)
  rcases isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr hT) hcont with ⟨s₀, _, hmax⟩
  exact ⟨NNReal.mk (|ψ s₀| * α s₀ ^ 2) (by positivity),
    fun s hs ↦ lipschitzWith_extendedClassDrift_of_bound hsgn (hmax hs)⟩

/-- Joint continuity of `extendedClassDrift sgn ψ α` on $[0, T] \times \mathbb{R}$ when $\psi$ and
$\alpha$ are continuous on $[0, T]$. -/
theorem continuousOn_uncurry_extendedClassDrift (sgn : ℝ) {ψ α : ℝ → ℝ} {T : ℝ}
    (hψ : ContinuousOn ψ (Set.Icc 0 T)) (hα : ContinuousOn α (Set.Icc 0 T)) :
    ContinuousOn (Function.uncurry (extendedClassDrift sgn ψ α)) (Set.Icc 0 T ×ˢ Set.univ) := by
  have hψp : ContinuousOn (fun p : ℝ × ℝ ↦ ψ p.1) (Set.Icc 0 T ×ˢ Set.univ) :=
    hψ.comp continuousOn_fst fun _ hp ↦ hp.1
  have hαp : ContinuousOn (fun p : ℝ × ℝ ↦ α p.1) (Set.Icc 0 T ×ˢ Set.univ) :=
    hα.comp continuousOn_fst fun _ hp ↦ hp.1
  have hmills : ContinuousOn (fun p : ℝ × ℝ ↦ inverseMillsRatio (sgn * α p.1 * p.2))
      (Set.Icc 0 T ×ˢ Set.univ) :=
    continuous_inverseMillsRatio.comp_continuousOn
      ((continuousOn_const.mul hαp).mul continuousOn_snd)
  have heq : Function.uncurry (extendedClassDrift sgn ψ α) =
      fun p : ℝ × ℝ ↦ sgn * ψ p.1 * α p.1 * inverseMillsRatio (sgn * α p.1 * p.2) := rfl
  rw [heq]
  exact (((continuousOn_const.mul hψp).mul hαp).mul hmills)

/-- Pathwise existence and uniqueness on $[0, T]$ ($T \ge 0$) for the extended-class SDE when
$\psi$ and $\alpha$ are continuous on $[0, T]$. -/
theorem existsUnique_solvesTimeInhomogAdditiveSDE_extendedClass {sgn : ℝ}
    (hsgn : sgn = 1 ∨ sgn = -1) {ψ α : ℝ → ℝ} {T : ℝ} (hT : 0 ≤ T)
    (hψ : ContinuousOn ψ (Set.Icc 0 T)) (hα : ContinuousOn α (Set.Icc 0 T)) (y₀ : ℝ)
    {w : ℝ → ℝ} (hw : ContinuousOn w (Set.Icc 0 T)) :
    ∃ Y : ℝ → ℝ, SolvesTimeInhomogAdditiveSDE (extendedClassDrift sgn ψ α) T y₀ w Y ∧
      ∀ Y' : ℝ → ℝ, SolvesTimeInhomogAdditiveSDE (extendedClassDrift sgn ψ α) T y₀ w Y' →
        Set.EqOn Y' Y (Set.Icc 0 T) := by
  rcases exists_lipschitzWith_extendedClassDrift_on hsgn hT hψ hα with ⟨K, hK⟩
  exact existsUnique_solvesTimeInhomogAdditiveSDE hT
    (continuousOn_uncurry_extendedClassDrift sgn hψ hα) hK hw

/-- Strong filtration adaptedness on $[0, T]$ for the canonical pathwise solution of the
extended-class SDE when $\psi$ and $\alpha$ are continuous on $[0, T]$. -/
theorem stronglyAdapted_extendedClassSDESolution {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {sgn : ℝ} (hsgn : sgn = 1 ∨ sgn = -1) {ψ α : ℝ → ℝ} (T : ℝ≥0)
    (hψ : ContinuousOn ψ (Set.Icc 0 (T : ℝ))) (hα : ContinuousOn α (Set.Icc 0 (T : ℝ)))
    (y₀ : ℝ) {w : ℝ≥0 → Ω → ℝ} (hw_adap : Adapted ℱ w)
    (hw_cont : ∀ ω, ContinuousOn (fun s : ℝ ↦ w s.toNNReal ω) (Set.Icc 0 (T : ℝ)))
    {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) (T : ℝ)) :
    Measurable[ℱ t.toNNReal]
      (fun ω ↦ timeInhomogSDESolution (extendedClassDrift sgn ψ α) (T : ℝ) y₀
        (fun s ↦ w s.toNNReal ω) t) := by
  rcases exists_lipschitzWith_extendedClassDrift_on hsgn T.coe_nonneg hψ hα with ⟨K, hK⟩
  exact stronglyAdapted_timeInhomogSDESolution (continuousOn_uncurry_extendedClassDrift sgn hψ hα)
    hK hw_adap hw_cont ht

end ExtendedClass

/-! ### Special cases of the extended class -/

section SpecialCases

/-- Time-varying finite-horizon skewness $\alpha_t = 1 / \sqrt{T - t}$ ($t < T$) solves the
compatibility ODE with $\psi_t = 1$. -/
theorem hasDerivAt_timeVarSkewAlpha {T t : ℝ} (ht : t < T) :
    HasDerivAt (fun s : ℝ ↦ 1 / Real.sqrt (T - s))
      ((1 - 1 / 2) * (1 / Real.sqrt (T - t)) ^ 3 +
        ((1 - 1) / t) * (1 / Real.sqrt (T - t))) t := by
  have hTt : 0 < T - t := sub_pos.mpr ht
  have hsq_pos : 0 < Real.sqrt (T - t) := Real.sqrt_pos.mpr hTt
  have hlin : HasDerivAt (fun s : ℝ ↦ T - s) (-1) t := by
    simpa using (hasDerivAt_const t T).fun_sub (hasDerivAt_id' t)
  have hinv := (hlin.sqrt hTt.ne').inv hsq_pos.ne'
  rw [show (fun s : ℝ ↦ 1 / Real.sqrt (T - s)) = fun s ↦ (Real.sqrt (T - s))⁻¹ from
    funext fun s ↦ one_div _]
  refine hinv.congr_deriv ?_
  have hsq2 : Real.sqrt (T - t) ^ 2 = T - t := Real.sq_sqrt hTt.le
  field_simp [hsq_pos.ne']
  rw [hsq2]
  ring

/-- Time-varying finite-horizon skewness $\alpha_t = 1 / \sqrt{T - t}$ ($0 < t < T$) with
$\psi_t = 1$ solves the Kolmogorov forward equation. -/
theorem kolmogorovForwardUnitOp_timeVarSkew_eq_zero {sgn : ℝ} (hsgn : sgn = 1 ∨ sgn = -1)
    {T t : ℝ} (ht₀ : 0 < t) (htT : t < T) (x : ℝ) :
    kolmogorovForwardUnitOp
      (extendedClassDrift sgn (fun _ ↦ 1) (fun s ↦ 1 / Real.sqrt (T - s)))
      (extendedClassPDF sgn (fun s ↦ 1 / Real.sqrt (T - s))) t x = 0 :=
  kolmogorovForwardUnitOp_extendedClassPDF_eq_zero ht₀ hsgn (hasDerivAt_timeVarSkewAlpha htT) rfl x

/-- Constant skewness $\alpha_t = \alpha$ solves the compatibility ODE with
$\psi_t = \mathrm{constSkewPsi}(\alpha, t)$ for all $t > 0$. -/
theorem hasDerivAt_constSkewAlpha (α : ℝ) {t : ℝ} (ht : 0 < t) :
    HasDerivAt (fun _ : ℝ ↦ α)
      ((constSkewPsi α t - 1 / 2) * α ^ 3 + ((constSkewPsi α t - 1) / t) * α) t := by
  have hden : 1 + α ^ 2 * t ≠ 0 := by
    have : 0 ≤ α ^ 2 * t := mul_nonneg (sq_nonneg α) ht.le
    linarith
  have hzero : (constSkewPsi α t - 1 / 2) * α ^ 3 + ((constSkewPsi α t - 1) / t) * α = 0 := by
    rw [constSkewPsi_def]
    field_simp [ht.ne', hden]
    ring
  rw [hzero]
  exact hasDerivAt_const t α

/-- Algebraic equivalence between the constant-correlation skewness parameter
$C / (\sqrt{1 - C^2}\sqrt{t})$ and the $\Lambda$-parameterization with constant $\Lambda_t = C$. -/
theorem constCorrAlpha_eq_lambda (C : ℝ) {t : ℝ} (ht : 0 ≤ t) :
    C / (Real.sqrt (1 - C ^ 2) * Real.sqrt t) = C / Real.sqrt (t * (1 - C ^ 2)) := by
  rw [mul_comm (Real.sqrt (1 - C ^ 2)), ← Real.sqrt_mul ht]

/-- Constant-correlation skewness $\alpha_t = C / (\sqrt{1 - C^2}\sqrt{t})$ ($|C| < 1$, $t > 0$)
solves the compatibility ODE with $\psi_t = 1 / 2$. -/
theorem hasDerivAt_constCorrAlpha {C t : ℝ} (hC : |C| < 1) (ht : 0 < t) :
    HasDerivAt (fun s : ℝ ↦ C / (Real.sqrt (1 - C ^ 2) * Real.sqrt s))
      ((1 / 2 - 1 / 2) * (C / (Real.sqrt (1 - C ^ 2) * Real.sqrt t)) ^ 3 +
        ((1 / 2 - 1) / t) * (C / (Real.sqrt (1 - C ^ 2) * Real.sqrt t))) t := by
  have hα_eq : ∀ᶠ s in 𝓝 t,
      C / (Real.sqrt (1 - C ^ 2) * Real.sqrt s) = C / Real.sqrt (s * (1 - C ^ 2)) := by
    filter_upwards [Ioi_mem_nhds ht] with s hs
    exact constCorrAlpha_eq_lambda C hs.le
  exact (extendedClassODE_iff_lambda (ψ := fun _ ↦ 1 / 2) ht hC (hasDerivAt_const t C)
    hα_eq).mpr (by ring)

/-- Constant-correlation skewness $\alpha_t = C / (\sqrt{1 - C^2}\sqrt{t})$ ($|C| < 1$, $t > 0$)
with $\psi_t = 1 / 2$ solves the Kolmogorov forward equation. -/
theorem kolmogorovForwardUnitOp_constCorr_eq_zero {sgn : ℝ} (hsgn : sgn = 1 ∨ sgn = -1)
    {C t : ℝ} (hC : |C| < 1) (ht : 0 < t) (x : ℝ) :
    kolmogorovForwardUnitOp
      (extendedClassDrift sgn (fun _ ↦ 1 / 2)
        (fun s ↦ C / (Real.sqrt (1 - C ^ 2) * Real.sqrt s)))
      (extendedClassPDF sgn (fun s ↦ C / (Real.sqrt (1 - C ^ 2) * Real.sqrt s))) t x = 0 :=
  kolmogorovForwardUnitOp_extendedClassPDF_eq_zero ht hsgn (hasDerivAt_constCorrAlpha hC ht) rfl x

end SpecialCases

/-! ### Two-time Doob transition kernel and Chapman–Kolmogorov semigroup -/

section DoobSemigroup

/-- Two-time Doob transition kernel
$Q_{s, t}(x, y) = \frac{\Phi(\pm y / \sqrt{T - t})}{\Phi(\pm x / \sqrt{T - s})} p_{t - s}(y - x)$
for the $\psi_t = 1$, $\alpha_t = 1 / \sqrt{T - t}$ skew-normal diffusion on $[0, T)$. -/
@[expose] def timeVarDoobKernel (sgn T s t x y : ℝ) : ℝ :=
  (gaussianTailIntegral (sgn * y / Real.sqrt (T - t)) /
      gaussianTailIntegral (sgn * x / Real.sqrt (T - s))) *
    gaussianPDFReal x (Real.toNNReal (t - s)) y

/-- Definitional formula for `timeVarDoobKernel`. -/
theorem timeVarDoobKernel_def (sgn T s t x y : ℝ) :
    timeVarDoobKernel sgn T s t x y =
      (gaussianTailIntegral (sgn * y / Real.sqrt (T - t)) /
          gaussianTailIntegral (sgn * x / Real.sqrt (T - s))) *
        gaussianPDFReal x (Real.toNNReal (t - s)) y :=
  rfl

/-- Strict positivity of `timeVarDoobKernel` for $s < t$. -/
theorem timeVarDoobKernel_pos (sgn T : ℝ) {s t : ℝ} (hst : s < t) (x y : ℝ) :
    0 < timeVarDoobKernel sgn T s t x y := by
  have hv : Real.toNNReal (t - s) ≠ 0 := by
    rw [ne_eq, Real.toNNReal_eq_zero, not_le]
    exact sub_pos.mpr hst
  rw [timeVarDoobKernel_def]
  exact mul_pos (div_pos (gaussianTailIntegral_pos _) (gaussianTailIntegral_pos _))
    (gaussianPDFReal_pos x _ y hv)

/-- Nonnegativity of `timeVarDoobKernel`. -/
theorem timeVarDoobKernel_nonneg (sgn T s t x y : ℝ) :
    0 ≤ timeVarDoobKernel sgn T s t x y := by
  rw [timeVarDoobKernel_def]
  exact mul_nonneg (div_nonneg (gaussianTailIntegral_nonneg _) (gaussianTailIntegral_nonneg _))
    (gaussianPDFReal_nonneg _ _ _)

/-- The time-reversed Gaussian tail function $h(t, x) = \int_{-\infty}^{\mathrm{sgn}\,x /
\sqrt{T - t}} e^{-s^2/2}\,\mathrm{d}s$ solves the backward heat equation for $t < T$ and
$\mathrm{sgn} \in \{1, -1\}$. -/
theorem backwardDiffusionOp_timeVarH_eq_zero {sgn : ℝ} (hsgn : sgn = 1 ∨ sgn = -1)
    {T t : ℝ} (ht : t < T) (x : ℝ) :
    backwardDiffusionOp (fun _ _ ↦ 0) (fun _ _ ↦ 1)
      (fun s y ↦ gaussianTailIntegral (sgn * y / Real.sqrt (T - s))) t x = 0 := by
  rw [backwardDiffusionOp_apply]
  have hTt : 0 < T - t := sub_pos.mpr ht
  have hsq : 0 < Real.sqrt (T - t) := Real.sqrt_pos.mpr hTt
  have hsq2 : Real.sqrt (T - t) ^ 2 = T - t := Real.sq_sqrt hTt.le
  have harg_t : HasDerivAt (fun s : ℝ ↦ sgn * x / Real.sqrt (T - s))
      (sgn * x / (2 * (T - t) * Real.sqrt (T - t))) t := by
    have hlin : HasDerivAt (fun s : ℝ ↦ T - s) (-1) t := by
      simpa using (hasDerivAt_const t T).fun_sub (hasDerivAt_id' t)
    refine ((hasDerivAt_const t (sgn * x)).fun_div (hlin.sqrt hTt.ne') hsq.ne').congr_deriv ?_
    field_simp [hsq.ne']
    rw [hsq2]
    ring
  have ht_deriv : HasDerivAt
      (fun s : ℝ ↦ gaussianTailIntegral (sgn * x / Real.sqrt (T - s)))
      (Real.exp (-(sgn * x / Real.sqrt (T - t)) ^ 2 / 2) *
        (sgn * x / (2 * (T - t) * Real.sqrt (T - t)))) t := by
    simpa only [Function.comp_def] using (hasDerivAt_gaussianTailIntegral _).comp t harg_t
  have hx_fun : deriv (fun z : ℝ ↦ gaussianTailIntegral (sgn * z / Real.sqrt (T - t))) =
      fun y ↦ (sgn / Real.sqrt (T - t)) * Real.exp (-(sgn * y / Real.sqrt (T - t)) ^ 2 / 2) := by
    ext y
    have hlin : HasDerivAt (fun z : ℝ ↦ sgn * z / Real.sqrt (T - t))
        (sgn / Real.sqrt (T - t)) y := by
      refine (((hasDerivAt_id' y).const_mul sgn).div_const (Real.sqrt (T - t))).congr_deriv ?_
      ring
    have hd : HasDerivAt (fun z : ℝ ↦ gaussianTailIntegral (sgn * z / Real.sqrt (T - t)))
        (Real.exp (-(sgn * y / Real.sqrt (T - t)) ^ 2 / 2) * (sgn / Real.sqrt (T - t))) y := by
      simpa only [Function.comp_def] using (hasDerivAt_gaussianTailIntegral _).comp y hlin
    rw [hd.deriv]
    ring
  have harg_x : HasDerivAt (fun y : ℝ ↦ -(sgn * y / Real.sqrt (T - t)) ^ 2 / 2)
      (-(x / (T - t))) x := by
    have hlin : HasDerivAt (fun y : ℝ ↦ sgn * y / Real.sqrt (T - t))
        (sgn / Real.sqrt (T - t)) x := by
      refine (((hasDerivAt_id' x).const_mul sgn).div_const (Real.sqrt (T - t))).congr_deriv ?_
      ring
    refine (((hlin.fun_pow 2).fun_neg).div_const 2).congr_deriv ?_
    rw [show (sgn * x / Real.sqrt (T - t)) ^ (2 - 1) = sgn * x / Real.sqrt (T - t) by norm_num]
    field_simp [hsq.ne', hTt.ne']
    rw [sq_of_eq_one_or_neg_one hsgn, hsq2]
    ring
  have hxx_deriv : HasDerivAt
      (deriv (fun z : ℝ ↦ gaussianTailIntegral (sgn * z / Real.sqrt (T - t))))
      ((sgn / Real.sqrt (T - t)) *
        (Real.exp (-(sgn * x / Real.sqrt (T - t)) ^ 2 / 2) * (-(x / (T - t))))) x := by
    rw [hx_fun]
    exact harg_x.exp.const_mul _
  rw [ht_deriv.deriv, hxx_deriv.deriv]
  field_simp [hTt.ne', hsq.ne']
  ring

/-- Gaussian expectation of `gaussianTailIntegral (a * y)`:
$\int_{\mathbb{R}} \left(\int_{-\infty}^{ay} e^{-s^2/2}\,\mathrm{d}s\right) \phi_{m, v}(y)\,
\mathrm{d}y = \int_{-\infty}^{am / \sqrt{1 + a^2 v}} e^{-s^2/2}\,\mathrm{d}s$ for $v \ne 0$. -/
theorem integral_gaussianTailIntegral_mul_gaussianPDFReal (a m : ℝ) {v : ℝ≥0} (hv : v ≠ 0) :
    ∫ y : ℝ, gaussianTailIntegral (a * y) * gaussianPDFReal m v y =
      gaussianTailIntegral (a * m / Real.sqrt (1 + a ^ 2 * (v : ℝ))) := by
  have hv_pos : 0 < (v : ℝ) := NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr hv)
  set σ : ℝ := Real.sqrt (v : ℝ)
  have hσ_sq : σ ^ 2 = (v : ℝ) := Real.sq_sqrt hv_pos.le
  set r : ℝ := Real.sqrt (1 + a ^ 2 * (v : ℝ))
  have hr_pos : 0 < r := Real.sqrt_pos.mpr (by positivity)
  have hr_sq : r ^ 2 = 1 + a ^ 2 * (v : ℝ) := Real.sq_sqrt (by positivity)
  have hcomb : (1 / r) ^ 2 + (-(a * σ / r)) ^ 2 = 1 := by
    rw [neg_sq, div_pow, div_pow, mul_pow, hσ_sq, hr_sq]
    field_simp
  have hlaw := TauCeti.Probability.gaussianReal_map_linear_combination (1 / r) (-(a * σ / r)) hcomb
  let μ : Measure ℝ := gaussianReal 0 1
  let τ : ℝ := a * m / r
  let S : Set (ℝ × ℝ) := {p : ℝ × ℝ | (1 / r) * p.1 + (-(a * σ / r)) * p.2 ≤ τ}
  have hS_meas : MeasurableSet S := measurableSet_le (by fun_prop) measurable_const
  have hS_iff : ∀ p : ℝ × ℝ, p ∈ S ↔ p.1 ≤ a * (m + σ * p.2) := fun p ↦ by
    simp only [S, Set.mem_ofPred_eq, τ]
    rw [show (1 / r) * p.1 + (-(a * σ / r)) * p.2 = (p.1 - a * σ * p.2) / r by ring,
      div_le_div_iff_of_pos_right hr_pos]
    constructor <;> intro h <;> linarith
  have hcdf_eq : stdGaussianCDF τ = (μ.prod μ).real S := by
    rw [stdGaussianCDF_def, cdf_eq_real, ← hlaw,
      map_measureReal_apply (by fun_prop) measurableSet_Iic]
    rfl
  have hFubini : (μ.prod μ).real S = ∫ z : ℝ, stdGaussianCDF (a * (m + σ * z)) ∂μ := by
    rw [← integral_indicator_one hS_meas]
    rw [integral_prod_symm (S.indicator (1 : ℝ × ℝ → ℝ))
      ((integrable_const (1 : ℝ)).indicator hS_meas)]
    refine integral_congr_ae (ae_of_all _ fun z ↦ ?_)
    have hslice : (fun w : ℝ ↦ S.indicator (1 : ℝ × ℝ → ℝ) (w, z)) =
        (Set.Iic (a * (m + σ * z))).indicator (1 : ℝ → ℝ) := by
      ext w
      simp only [Set.indicator_apply, Pi.one_apply, Set.mem_Iic, hS_iff]
    dsimp only
    rw [hslice, integral_indicator_one measurableSet_Iic, ← cdf_eq_real, ← stdGaussianCDF_def]
  have hmap : μ.map (fun z : ℝ ↦ m + σ * z) = gaussianReal m v := by
    rw [TauCeti.Probability.gaussianReal_map_const_add_const_mul]
    simp only [mul_zero, add_zero, mul_one]
    congr 1
    exact NNReal.coe_injective hσ_sq
  have hdens : ∫ z : ℝ, stdGaussianCDF (a * (m + σ * z)) ∂μ =
      ∫ y : ℝ, stdGaussianCDF (a * y) * gaussianPDFReal m v y := by
    have hcont : Continuous (fun y : ℝ ↦ stdGaussianCDF (a * y)) :=
      continuous_stdGaussianCDF.comp (continuous_const.mul continuous_id)
    calc ∫ z : ℝ, stdGaussianCDF (a * (m + σ * z)) ∂μ
        = ∫ y : ℝ, stdGaussianCDF (a * y) ∂(μ.map fun z ↦ m + σ * z) :=
          (integral_map (by fun_prop) hcont.aestronglyMeasurable).symm
      _ = ∫ y : ℝ, stdGaussianCDF (a * y) ∂gaussianReal m v := by rw [hmap]
      _ = ∫ y : ℝ, stdGaussianCDF (a * y) * gaussianPDFReal m v y := by
          rw [integral_gaussianReal_eq_integral_smul hv]
          congr 1
          ext y
          rw [smul_eq_mul, mul_comm]
  have hmul := congrArg (fun z ↦ Real.sqrt (2 * Real.pi) * z)
    (hcdf_eq.trans (hFubini.trans hdens))
  rw [← integral_const_mul] at hmul
  simp_rw [← mul_assoc, ← gaussianTailIntegral_eq_sqrt_two_pi_mul_stdGaussianCDF] at hmul
  exact hmul.symm

/-- **Kernel normalization** for the $\psi_t = 1$ Doob transition kernel:
$\int_{\mathbb{R}} Q_{s, t}(x, y)\,\mathrm{d}y = 1$ for every $s < t < T$,
$\mathrm{sgn} \in \{1, -1\}$, and $x \in \mathbb{R}$. -/
theorem integral_timeVarDoobKernel_eq_one {sgn : ℝ} (hsgn : sgn = 1 ∨ sgn = -1) {T s t : ℝ}
    (hst : s < t) (ht : t < T) (x : ℝ) :
    ∫ y : ℝ, timeVarDoobKernel sgn T s t x y = 1 := by
  have hTs : 0 < T - s := sub_pos.mpr (hst.trans ht)
  have hTt : 0 < T - t := sub_pos.mpr ht
  have hts : 0 < t - s := sub_pos.mpr hst
  set v : ℝ≥0 := Real.toNNReal (t - s)
  have hv : v ≠ 0 := by rw [ne_eq, Real.toNNReal_eq_zero, not_le]; exact hts
  have hv_coe : (v : ℝ) = t - s := Real.coe_toNNReal (t - s) hts.le
  have hpt : ∀ y : ℝ, timeVarDoobKernel sgn T s t x y =
      (gaussianTailIntegral (sgn * x / Real.sqrt (T - s)))⁻¹ *
        (gaussianTailIntegral ((sgn / Real.sqrt (T - t)) * y) * gaussianPDFReal x v y) :=
    fun y ↦ by
      rw [timeVarDoobKernel_def, show sgn * y / Real.sqrt (T - t) = (sgn / Real.sqrt (T - t)) * y
        by ring]
      ring
  simp_rw [hpt, integral_const_mul,
    integral_gaussianTailIntegral_mul_gaussianPDFReal (sgn / Real.sqrt (T - t)) x hv]
  have hrad : (sgn / Real.sqrt (T - t)) * x /
      Real.sqrt (1 + (sgn / Real.sqrt (T - t)) ^ 2 * (v : ℝ)) =
      sgn * x / Real.sqrt (T - s) := by
    have h1 : 1 + (sgn / Real.sqrt (T - t)) ^ 2 * (v : ℝ) = (T - s) / (T - t) := by
      rw [div_pow, sq_of_eq_one_or_neg_one hsgn, Real.sq_sqrt hTt.le, hv_coe]
      field_simp [hTt.ne']
      ring
    rw [h1, Real.sqrt_div hTs.le]
    field_simp [(Real.sqrt_pos.mpr hTt).ne']
  rw [hrad, inv_mul_cancel₀ (gaussianTailIntegral_ne_zero _)]

/-- Convolution identity for Gaussian probability densities:
$\int_{\mathbb{R}} \phi_{x, v_1}(y)\,\phi_{y, v_2}(z)\,\mathrm{d}y = \phi_{x, v_1 + v_2}(z)$
for $v_1, v_2 \ne 0$. -/
theorem integral_gaussianPDFReal_mul_gaussianPDFReal (x z : ℝ) {v₁ v₂ : ℝ≥0} (hv₁ : v₁ ≠ 0)
    (hv₂ : v₂ ≠ 0) :
    ∫ y : ℝ, gaussianPDFReal x v₁ y * gaussianPDFReal y v₂ z = gaussianPDFReal x (v₁ + v₂) z := by
  have hv₁_pos : 0 < (v₁ : ℝ) := NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr hv₁)
  have hv₂_pos : 0 < (v₂ : ℝ) := NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr hv₂)
  have hsum_pos : 0 < (v₁ : ℝ) + (v₂ : ℝ) := add_pos hv₁_pos hv₂_pos
  set v' : ℝ≥0 := NNReal.mk (((v₁ : ℝ) * (v₂ : ℝ)) / ((v₁ : ℝ) + (v₂ : ℝ))) (by positivity)
  have hv'_coe : (v' : ℝ) = ((v₁ : ℝ) * (v₂ : ℝ)) / ((v₁ : ℝ) + (v₂ : ℝ)) := rfl
  have hv' : v' ≠ 0 := by
    rw [← NNReal.coe_ne_zero, hv'_coe]
    exact (div_pos (mul_pos hv₁_pos hv₂_pos) hsum_pos).ne'
  set m' : ℝ := ((v₂ : ℝ) * x + (v₁ : ℝ) * z) / ((v₁ : ℝ) + (v₂ : ℝ))
  have hpt : ∀ y : ℝ, gaussianPDFReal x v₁ y * gaussianPDFReal y v₂ z =
      gaussianPDFReal x (v₁ + v₂) z * gaussianPDFReal m' v' y := fun y ↦ by
    simp only [gaussianPDFReal_def, NNReal.coe_add]
    have hpre :
        (Real.sqrt (2 * Real.pi * (v₁ : ℝ)))⁻¹ * (Real.sqrt (2 * Real.pi * (v₂ : ℝ)))⁻¹ =
          (Real.sqrt (2 * Real.pi * ((v₁ : ℝ) + (v₂ : ℝ))))⁻¹ *
            (Real.sqrt (2 * Real.pi * (v' : ℝ)))⁻¹ := by
      rw [← mul_inv, ← mul_inv, ← Real.sqrt_mul (by positivity), ← Real.sqrt_mul (by positivity),
        hv'_coe]
      congr 2
      field_simp [hsum_pos.ne']
    have hexp :
        -(y - x) ^ 2 / (2 * (v₁ : ℝ)) + -(z - y) ^ 2 / (2 * (v₂ : ℝ)) =
          -(z - x) ^ 2 / (2 * ((v₁ : ℝ) + (v₂ : ℝ))) + -(y - m') ^ 2 / (2 * (v' : ℝ)) := by
      rw [hv'_coe]
      dsimp only [m']
      field_simp [hv₁_pos.ne', hv₂_pos.ne', hsum_pos.ne']
      ring
    rw [mul_mul_mul_comm, ← Real.exp_add, hpre, hexp, Real.exp_add]
    ring
  simp_rw [hpt, integral_const_mul, integral_gaussianPDFReal_eq_one m' hv', mul_one]

/-- **Chapman–Kolmogorov semigroup identity** for the $\psi_t = 1$ Doob transition kernel:
$\int_{\mathbb{R}} Q_{s, u}(x, y)\,Q_{u, t}(y, z)\,\mathrm{d}y = Q_{s, t}(x, z)$ for $s < u < t$.
-/
theorem chapmanKolmogorov_timeVarDoobKernel (sgn T : ℝ) {s u t : ℝ} (hsu : s < u) (hut : u < t)
    (x z : ℝ) :
    ∫ y : ℝ, timeVarDoobKernel sgn T s u x y * timeVarDoobKernel sgn T u t y z =
      timeVarDoobKernel sgn T s t x z := by
  have hus : 0 < u - s := sub_pos.mpr hsu
  have htu : 0 < t - u := sub_pos.mpr hut
  have hts : 0 < t - s := sub_pos.mpr (hsu.trans hut)
  have hv₁ : Real.toNNReal (u - s) ≠ 0 := by
    rw [ne_eq, Real.toNNReal_eq_zero, not_le]; exact hus
  have hv₂ : Real.toNNReal (t - u) ≠ 0 := by
    rw [ne_eq, Real.toNNReal_eq_zero, not_le]; exact htu
  have hv_add : Real.toNNReal (u - s) + Real.toNNReal (t - u) = Real.toNNReal (t - s) := by
    apply NNReal.coe_injective
    rw [NNReal.coe_add, Real.coe_toNNReal _ hus.le, Real.coe_toNNReal _ htu.le,
      Real.coe_toNNReal _ hts.le]
    ring
  have hpt : ∀ y : ℝ,
      timeVarDoobKernel sgn T s u x y * timeVarDoobKernel sgn T u t y z =
        (gaussianTailIntegral (sgn * z / Real.sqrt (T - t)) /
          gaussianTailIntegral (sgn * x / Real.sqrt (T - s))) *
          (gaussianPDFReal x (Real.toNNReal (u - s)) y *
            gaussianPDFReal y (Real.toNNReal (t - u)) z) := fun y ↦ by
    rw [timeVarDoobKernel_def, timeVarDoobKernel_def]
    have hmid := gaussianTailIntegral_ne_zero (sgn * y / Real.sqrt (T - u))
    field_simp [hmid]
  simp_rw [hpt, integral_const_mul, integral_gaussianPDFReal_mul_gaussianPDFReal x z hv₁ hv₂,
    hv_add, ← timeVarDoobKernel_def]

end DoobSemigroup

/-! ### Translated initial conditions, weak Dirac limits, and Kolmogorov forward equation -/
section TranslatedInitialCondition

/-- Spatial translation invariance of `kolmogorovForwardUnitOp`. -/
theorem kolmogorovForwardUnitOp_translate (μ q : ℝ → ℝ → ℝ) (t x x₀ : ℝ) :
    kolmogorovForwardUnitOp (fun s y ↦ μ s (y - x₀)) (fun s y ↦ q s (y - x₀)) t x =
      kolmogorovForwardUnitOp μ q t (x - x₀) := by
  rw [kolmogorovForwardUnitOp_apply, kolmogorovForwardUnitOp_apply]
  have hflux : deriv (fun y ↦ μ t (y - x₀) * q t (y - x₀)) x =
      deriv (fun z ↦ μ t z * q t z) (x - x₀) := by
    simpa [Function.comp_def] using deriv_comp_sub_const (fun z : ℝ ↦ μ t z * q t z) x₀ x
  have hq_fun : deriv (fun y ↦ q t (y - x₀)) = fun y ↦ deriv (q t) (y - x₀) :=
    funext fun y ↦ by simpa [Function.comp_def] using deriv_comp_sub_const (q t) x₀ y
  have hxx : deriv (deriv (fun y ↦ q t (y - x₀))) x = deriv (deriv (q t)) (x - x₀) := by
    rw [hq_fun]; simpa [Function.comp_def] using deriv_comp_sub_const (deriv (q t)) x₀ x
  rw [hflux, hxx]

/-- Kolmogorov forward equation for the extended-class density and drift translated to any
initial state $x_0 \in \mathbb{R}$. -/
theorem kolmogorovForwardUnitOp_translated_extendedClassPDF_eq_zero {sgn : ℝ} {ψ α : ℝ → ℝ}
    {t α' : ℝ} (ht : 0 < t) (hsgn : sgn = 1 ∨ sgn = -1) (hα : HasDerivAt α α' t)
    (hode : α' = (ψ t - 1 / 2) * α t ^ 3 + ((ψ t - 1) / t) * α t) (x x₀ : ℝ) :
    kolmogorovForwardUnitOp (fun s y ↦ extendedClassDrift sgn ψ α s (y - x₀))
      (fun s y ↦ extendedClassPDF sgn α s (y - x₀)) t x = 0 := by
  rw [kolmogorovForwardUnitOp_translate]
  exact kolmogorovForwardUnitOp_extendedClassPDF_eq_zero ht hsgn hα hode (x - x₀)

/-- Normalization of the translated extended-class transition density for $t > 0$. -/
theorem integral_translated_extendedClassPDF_eq_one (sgn : ℝ) (α : ℝ → ℝ) {t : ℝ} (ht : 0 < t)
    (x₀ : ℝ) : ∫ x : ℝ, extendedClassPDF sgn α t (x - x₀) = 1 := by
  rw [integral_sub_right_eq_self (extendedClassPDF sgn α t) x₀]
  exact integral_extendedClassPDF_eq_one sgn α ht

/-- Weak Dirac initial-condition limit $\lim_{t \to 0^+} Q^\pm(\cdot - x_0, t) = \delta_{x_0}$
for the translated extended-class density (and at $x_0 = 0$, the constant-skewness and
extended-class densities). -/
theorem tendsto_integral_translated_extendedClassPDF_nhdsGT (sgn : ℝ) (α : ℝ → ℝ) (x₀ : ℝ)
    {f : ℝ → ℝ} (hf_cont : Continuous f) (hf_bdd : ∃ B : ℝ, ∀ x, |f x| ≤ B) :
    Tendsto (fun t : ℝ ↦ ∫ x : ℝ, extendedClassPDF sgn α t (x - x₀) * f x) (𝓝[>] 0) (𝓝 (f x₀)) := by
  have hlim := tendsto_integral_extendedSkewNormalPDF_mul (l := 𝓝[>] (0 : ℝ))
    (ξ := fun _ ↦ x₀) (ω := fun t ↦ Real.sqrt t) (α := fun t ↦ sgn * α t * Real.sqrt t)
    (τ := fun _ ↦ 0) tendsto_const_nhds
    (by simpa [Real.sqrt_zero] using (Real.continuous_sqrt.tendsto 0).mono_left nhdsWithin_le_nhds)
    (eventually_nhdsWithin_of_forall fun _ ht ↦ Real.sqrt_pos.mpr ht)
    ⟨0, Filter.Eventually.of_forall fun _ ↦ le_rfl⟩ hf_cont hf_bdd
  refine hlim.congr' (eventually_nhdsWithin_of_forall fun t ht ↦ ?_)
  refine integral_congr_ae (ae_of_all _ fun x ↦ congrArg (· * f x) ?_)
  rw [extendedSkewNormalPDF_zero_tau, extendedClassPDF_eq_skewNormalPDF sgn α ht,
    TauCeti.Probability.skewNormalPDFReal_of_pos (Real.sqrt_pos.mpr ht),
    TauCeti.Probability.skewNormalPDFReal_of_pos (Real.sqrt_pos.mpr ht), sub_zero]

/-- Weak Dirac initial-condition limit $\lim_{t \to 0^+} Q^\pm(\cdot, t) = \delta_0$ for
the extended-class density (and in particular the constant-skewness density). -/
theorem tendsto_integral_extendedClassPDF_nhdsGT (sgn : ℝ) (α : ℝ → ℝ) {f : ℝ → ℝ}
    (hf_cont : Continuous f) (hf_bdd : ∃ B : ℝ, ∀ x, |f x| ≤ B) :
    Tendsto (fun t : ℝ ↦ ∫ x : ℝ, extendedClassPDF sgn α t x * f x) (𝓝[>] 0) (𝓝 (f 0)) := by
  simpa only [sub_zero] using
    tendsto_integral_translated_extendedClassPDF_nhdsGT sgn α 0 hf_cont hf_bdd

/-- Pathwise existence and uniqueness on $[0, T]$ ($T \ge 0$) starting at $x_0$ for the translated
extended-class SDE when $\psi$ and $\alpha$ are continuous on $[0, T]$. -/
theorem existsUnique_solvesTimeInhomogAdditiveSDE_translatedExtendedClass {sgn : ℝ}
    (hsgn : sgn = 1 ∨ sgn = -1) {ψ α : ℝ → ℝ} {T : ℝ} (hT : 0 ≤ T)
    (hψ : ContinuousOn ψ (Set.Icc 0 T)) (hα : ContinuousOn α (Set.Icc 0 T)) (x₀ : ℝ)
    {w : ℝ → ℝ} (hw : ContinuousOn w (Set.Icc 0 T)) :
    ∃ Y : ℝ → ℝ,
      SolvesTimeInhomogAdditiveSDE (fun s y ↦ extendedClassDrift sgn ψ α s (y - x₀)) T x₀ w Y ∧
      ∀ Y' : ℝ → ℝ,
        SolvesTimeInhomogAdditiveSDE (fun s y ↦ extendedClassDrift sgn ψ α s (y - x₀)) T x₀ w Y' →
          Set.EqOn Y' Y (Set.Icc 0 T) := by
  rcases exists_lipschitzWith_extendedClassDrift_on hsgn hT hψ hα with ⟨K, hK⟩
  have hcont : ContinuousOn (Function.uncurry (fun s y ↦ extendedClassDrift sgn ψ α s (y - x₀)))
      (Set.Icc 0 T ×ˢ Set.univ) :=
    (continuousOn_uncurry_extendedClassDrift sgn hψ hα).comp
      (continuous_fst.prodMk (continuous_snd.sub continuous_const)).continuousOn
      fun _ hp ↦ ⟨hp.1, Set.mem_univ _⟩
  exact existsUnique_solvesTimeInhomogAdditiveSDE hT hcont (fun s hs ↦
    LipschitzWith.of_dist_le_mul fun y₁ y₂ ↦ by
      simpa [Real.dist_eq] using (hK s hs).dist_le_mul (y₁ - x₀) (y₂ - x₀)) hw
end TranslatedInitialCondition
/-! ### Truncated-Gaussian first-moment identities for the drift -/
section TruncatedGaussianDrift

private lemma invSqVar_ne_zero {a : ℝ} (ha : 0 < a) :
    NNReal.mk (a ^ 2)⁻¹ (inv_nonneg.mpr (sq_nonneg a)) ≠ 0 := by
  rw [← NNReal.coe_ne_zero]; exact (inv_pos.mpr (sq_pos_of_pos ha)).ne'

private lemma sqrt_invSqVar {a : ℝ} (ha : 0 < a) :
    Real.sqrt ((NNReal.mk (a ^ 2)⁻¹ (inv_nonneg.mpr (sq_nonneg a)) : ℝ≥0) : ℝ) = a⁻¹ := by
  rw [NNReal.coe_mk, Real.sqrt_inv, Real.sqrt_sq ha.le]

/-- Upper truncated-Gaussian first-moment representation of $a\,r(a x)$ for $a > 0$ using a
centered normal variable of variance $1 / a^2$ truncated above $-x$. -/
theorem inverseMillsRatio_eq_truncatedGaussian_Ioi {a : ℝ} (ha : 0 < a) (x : ℝ) :
    a * inverseMillsRatio (a * x) = a ^ 2 * ((∫ z in Set.Ioi (-x), z * gaussianPDFReal 0
      (NNReal.mk (a ^ 2)⁻¹ (inv_nonneg.mpr (sq_nonneg a))) z) /
      (1 - cdf (gaussianReal 0 (NNReal.mk (a ^ 2)⁻¹ (inv_nonneg.mpr (sq_nonneg a)))) (-x))) := by
  rw [setIntegral_id_mul_gaussianPDFReal_Ioi_div_one_sub_cdf 0 (invSqVar_ne_zero ha) (-x),
    sqrt_invSqVar ha, zero_sub, neg_neg, div_inv_eq_mul, mul_comm x a, zero_add]
  field_simp [ha.ne']

/-- Lower truncated-Gaussian first-moment representation of $a\,r(a x)$ for $a > 0$ using a
centered normal variable of variance $1 / a^2$ truncated below $x$. -/
theorem inverseMillsRatio_eq_truncatedGaussian_Iic {a : ℝ} (ha : 0 < a) (x : ℝ) :
    a * inverseMillsRatio (a * x) = -(a ^ 2) * ((∫ z in Set.Iic x, z * gaussianPDFReal 0
      (NNReal.mk (a ^ 2)⁻¹ (inv_nonneg.mpr (sq_nonneg a))) z) /
      cdf (gaussianReal 0 (NNReal.mk (a ^ 2)⁻¹ (inv_nonneg.mpr (sq_nonneg a)))) x) := by
  rw [setIntegral_id_mul_gaussianPDFReal_Iic_div_cdf 0 (invSqVar_ne_zero ha) x,
    sqrt_invSqVar ha, sub_zero, div_inv_eq_mul, mul_comm x a, zero_sub]
  field_simp [ha.ne']

/-- Upper truncated-Gaussian first-moment representation of $-a\,r(-a x)$ for $a > 0$ using a
centered normal variable of variance $1 / a^2$ truncated above $x$. -/
theorem neg_inverseMillsRatio_neg_eq_truncatedGaussian_Ioi {a : ℝ} (ha : 0 < a) (x : ℝ) :
    -a * inverseMillsRatio (-a * x) = -(a ^ 2) * ((∫ z in Set.Ioi x, z * gaussianPDFReal 0
      (NNReal.mk (a ^ 2)⁻¹ (inv_nonneg.mpr (sq_nonneg a))) z) /
      (1 - cdf (gaussianReal 0 (NNReal.mk (a ^ 2)⁻¹ (inv_nonneg.mpr (sq_nonneg a)))) x)) := by
  simpa [mul_neg, neg_mul] using
    congrArg Neg.neg (inverseMillsRatio_eq_truncatedGaussian_Ioi ha (-x))

/-- Lower truncated-Gaussian first-moment representation of $-a\,r(-a x)$ for $a > 0$ using a
centered normal variable of variance $1 / a^2$ truncated below $-x$. -/
theorem neg_inverseMillsRatio_neg_eq_truncatedGaussian_Iic {a : ℝ} (ha : 0 < a) (x : ℝ) :
    -a * inverseMillsRatio (-a * x) = a ^ 2 * ((∫ z in Set.Iic (-x), z * gaussianPDFReal 0
      (NNReal.mk (a ^ 2)⁻¹ (inv_nonneg.mpr (sq_nonneg a))) z) /
      cdf (gaussianReal 0 (NNReal.mk (a ^ 2)⁻¹ (inv_nonneg.mpr (sq_nonneg a)))) (-x)) := by
  simpa [mul_neg, neg_mul] using
    congrArg Neg.neg (inverseMillsRatio_eq_truncatedGaussian_Iic ha (-x))

/-- Standardized upper truncated-Gaussian first-moment representation of $a\,r(a x)$ for all
$a, x \in \mathbb{R}$. -/
theorem inverseMillsRatio_eq_stdTruncatedGaussian_Ioi (a x : ℝ) :
    a * inverseMillsRatio (a * x) =
      a * ((∫ z in Set.Ioi (-a * x), z * stdGaussianPDF z) / (1 - stdGaussianCDF (-a * x))) := by
  have h := setIntegral_id_mul_gaussianPDFReal_Ioi_div_one_sub_cdf 0 one_ne_zero (-a * x)
  simp only [NNReal.coe_one, Real.sqrt_one, div_one, zero_sub, zero_add, one_mul] at h
  rw [show -(-a * x) = a * x by ring] at h
  simp_rw [← stdGaussianPDF_def, ← stdGaussianCDF_def] at h; rw [h]

/-- Standardized lower truncated-Gaussian first-moment representation of $a\,r(a x)$ for all
$a, x \in \mathbb{R}$. -/
theorem inverseMillsRatio_eq_stdTruncatedGaussian_Iic (a x : ℝ) :
    a * inverseMillsRatio (a * x) =
      -a * ((∫ z in Set.Iic (a * x), z * stdGaussianPDF z) / stdGaussianCDF (a * x)) := by
  have h := setIntegral_id_mul_gaussianPDFReal_Iic_div_cdf 0 one_ne_zero (a * x)
  simp only [NNReal.coe_one, Real.sqrt_one, div_one, sub_zero, zero_sub, one_mul] at h
  simp_rw [← stdGaussianPDF_def, ← stdGaussianCDF_def] at h; rw [h]; ring

/-- Upper truncated-Gaussian conditional-expectation form of `extendedClassDrift` when
$\mathrm{sgn} \in \{1, -1\}$ and $\alpha(t) > 0$. -/
theorem extendedClassDrift_eq_truncatedGaussian_Ioi {sgn : ℝ} (hsgn : sgn = 1 ∨ sgn = -1)
    (ψ α : ℝ → ℝ) {t : ℝ} (hα : 0 < α t) (x : ℝ) :
    extendedClassDrift sgn ψ α t x = ψ t * sgn * α t ^ 2 * ((∫ z in Set.Ioi (-(sgn * x)),
      z * gaussianPDFReal 0 (NNReal.mk (α t ^ 2)⁻¹ (inv_nonneg.mpr (sq_nonneg (α t)))) z) /
      (1 - cdf (gaussianReal 0 (NNReal.mk (α t ^ 2)⁻¹ (inv_nonneg.mpr (sq_nonneg (α t)))))
        (-(sgn * x)))) := by
  rcases hsgn with rfl | rfl
  · rw [extendedClassDrift_def, one_mul, one_mul, mul_one, mul_assoc (ψ t),
      inverseMillsRatio_eq_truncatedGaussian_Ioi hα x]; simp only [one_mul]; ring
  · have h := neg_inverseMillsRatio_neg_eq_truncatedGaussian_Ioi hα x
    rw [extendedClassDrift_def, show (-1 : ℝ) * ψ t * α t * inverseMillsRatio (-1 * α t * x) =
      ψ t * (-α t * inverseMillsRatio (-α t * x)) by simp only [neg_one_mul]; ring, h]
    simp only [neg_one_mul, neg_neg]; ring

/-- Lower truncated-Gaussian conditional-expectation form of `extendedClassDrift` when
$\mathrm{sgn} \in \{1, -1\}$ and $\alpha(t) > 0$. -/
theorem extendedClassDrift_eq_truncatedGaussian_Iic {sgn : ℝ} (hsgn : sgn = 1 ∨ sgn = -1)
    (ψ α : ℝ → ℝ) {t : ℝ} (hα : 0 < α t) (x : ℝ) :
    extendedClassDrift sgn ψ α t x = -(ψ t * sgn * α t ^ 2) * ((∫ z in Set.Iic (sgn * x),
      z * gaussianPDFReal 0 (NNReal.mk (α t ^ 2)⁻¹ (inv_nonneg.mpr (sq_nonneg (α t)))) z) /
      cdf (gaussianReal 0 (NNReal.mk (α t ^ 2)⁻¹ (inv_nonneg.mpr (sq_nonneg (α t)))))
        (sgn * x)) := by
  rcases hsgn with rfl | rfl
  · rw [extendedClassDrift_def, one_mul, one_mul, mul_one, mul_assoc (ψ t),
      inverseMillsRatio_eq_truncatedGaussian_Iic hα x]; simp only [one_mul]; ring
  · have h := neg_inverseMillsRatio_neg_eq_truncatedGaussian_Iic hα x
    rw [extendedClassDrift_def, show (-1 : ℝ) * ψ t * α t * inverseMillsRatio (-1 * α t * x) =
      ψ t * (-α t * inverseMillsRatio (-α t * x)) by simp only [neg_one_mul]; ring, h]
    simp only [neg_one_mul]; ring

/-- Standardized upper truncated-Gaussian conditional-expectation form of `extendedClassDrift` for
all real parameters. -/
theorem extendedClassDrift_eq_stdTruncatedGaussian_Ioi (sgn : ℝ) (ψ α : ℝ → ℝ) (t x : ℝ) :
    extendedClassDrift sgn ψ α t x = ψ t * sgn * α t *
      ((∫ z in Set.Ioi (-(sgn * α t * x)), z * stdGaussianPDF z) /
        (1 - stdGaussianCDF (-(sgn * α t * x)))) := by
  have h := inverseMillsRatio_eq_stdTruncatedGaussian_Ioi (sgn * α t) x
  rw [show -(sgn * α t) * x = -(sgn * α t * x) by ring] at h
  rw [extendedClassDrift_def, show sgn * ψ t * α t * inverseMillsRatio (sgn * α t * x) =
    ψ t * (sgn * α t * inverseMillsRatio (sgn * α t * x)) by ring, h]; ring

/-- Standardized lower truncated-Gaussian conditional-expectation form of `extendedClassDrift` for
all real parameters. -/
theorem extendedClassDrift_eq_stdTruncatedGaussian_Iic (sgn : ℝ) (ψ α : ℝ → ℝ) (t x : ℝ) :
    extendedClassDrift sgn ψ α t x = -(ψ t * sgn * α t) *
      ((∫ z in Set.Iic (sgn * α t * x), z * stdGaussianPDF z) /
        stdGaussianCDF (sgn * α t * x)) := by
  have h := inverseMillsRatio_eq_stdTruncatedGaussian_Iic (sgn * α t) x
  rw [extendedClassDrift_def, show sgn * ψ t * α t * inverseMillsRatio (sgn * α t * x) =
    ψ t * (sgn * α t * inverseMillsRatio (sgn * α t * x)) by ring, h]; ring

end TruncatedGaussianDrift

end Papers.arxiv_2301_09225

end
