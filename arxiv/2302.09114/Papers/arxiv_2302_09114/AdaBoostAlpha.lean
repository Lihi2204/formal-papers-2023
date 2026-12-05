module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tyler Sypherd, Nathan Stromberg, Richard
   Nock, Visar Berisha, Lalitha Sankar, "Smoothly Giving up: Robustness for Simple Models",
   arXiv:2302.09114 (v1), https://arxiv.org/abs/2302.09114v1. Original paper copyright (c) 2023
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Statistics.Classification.AlphaLoss
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul

/-!
# AdaBoost.alpha: Labels, Sigmoid Identities, Higher Derivatives, Calibration, and Boosting

This module formalizes the binary-classification conventions, sigmoid identities, exponential
higher-order derivative formulas for `ProbabilityTheory.marginAlphaLoss`, Bayes-optimal margin
sign consistency, and the `AdaBoost.\alpha` boosting algorithm
(`Algorithm \ref{algo:adaboost.alpha}`) for the extended-order margin-based $\alpha$-loss
$\tilde{l}^\alpha : \mathbb{R} \to \mathbb{R}_+$ ($\alpha \in (0, \infty]$):

1. **Binary labels, hard decisions, and sigmoid identities**: binary labels $y \in \{-1, +1\}$,
   hard threshold classification $\overline{H}(x) = \mathrm{sign}(H(x))$, and algebraic and
   differential identities for $\sigma(z) = (1 + e^{-z})^{-1}$.
2. **Exponential higher-order derivatives of `ProbabilityTheory.marginAlphaLoss`**: explicit
   exponential formulas for the second and third derivatives at finite $\alpha > 0$ and in the
   limiting $\alpha = \top$ regime.
3. **Bayes-optimal margin sign characterization**: sign agreement of the optimal margin
   $z^* = \alpha \log(\eta / (1 - \eta))$ with $2\eta - 1$ for $0 < \alpha < \top$ and
   classification consistency with `hardDecision`.
4. **Algorithm `AdaBoost.\alpha` and giving-up sample weights**: functional-gradient sample
   weights $\sigma'(z)\sigma(z)^{-1/\alpha} = -(\tilde{l}^\alpha)'(z)$, tail limits as
   $z \to -\infty$ demonstrating that weights vanish on large negative margins for $\alpha > 1$
   (while approaching $1$ at $\alpha = 1$ and diverging at $\alpha = 2^{-1}$), normalized sample
   distributions, weighted weak-learner error, step weights, recursive $T$-round additive
   ensemble, and hard classifier.

## Main declarations

- `Papers.arxiv_2302_09114.isBinaryLabel`, `Papers.arxiv_2302_09114.hardDecision`,
  `Papers.arxiv_2302_09114.sigmoid_eq_inv_one_add_exp_neg`,
  `Papers.arxiv_2302_09114.sigmoid_neg_eq_one_sub`,
  `Papers.arxiv_2302_09114.deriv_sigmoid_eq_mul_neg`,
  `Papers.arxiv_2302_09114.deriv_sigmoid_eq_exp_div`,
  `Papers.arxiv_2302_09114.deriv_sigmoid_even`: binary labels, hard decisions, and sigmoid
  identities.
- `Papers.arxiv_2302_09114.iteratedDeriv_two_marginAlphaLoss_ofReal`,
  `Papers.arxiv_2302_09114.iteratedDeriv_two_marginAlphaLoss_top`,
  `Papers.arxiv_2302_09114.iteratedDeriv_three_marginAlphaLoss_ofReal`,
  `Papers.arxiv_2302_09114.iteratedDeriv_three_marginAlphaLoss_top`: exponential second and
  third derivative formulas for `ProbabilityTheory.marginAlphaLoss`.
- `Papers.arxiv_2302_09114.optMargin_pos_iff`, `Papers.arxiv_2302_09114.optMargin_neg_iff`,
  `Papers.arxiv_2302_09114.optMargin_eq_zero_iff`,
  `Papers.arxiv_2302_09114.hardDecision_optMargin_eq`: sign trichotomy and Bayes decision
  agreement for the optimal margin.
- `Papers.arxiv_2302_09114.rawBoostWeight`,
  `Papers.arxiv_2302_09114.rawBoostWeight_eq_neg_deriv_marginAlphaLoss`,
  `Papers.arxiv_2302_09114.rawBoostWeight_pos`, `Papers.arxiv_2302_09114.rawBoostWeight_half`,
  `Papers.arxiv_2302_09114.rawBoostWeight_one`,
  `Papers.arxiv_2302_09114.tendsto_rawBoostWeight_atBot_of_one_lt`,
  `Papers.arxiv_2302_09114.tendsto_rawBoostWeight_atBot_one`,
  `Papers.arxiv_2302_09114.tendsto_rawBoostWeight_atBot_half`,
  `Papers.arxiv_2302_09114.boostNormFactor`,
  `Papers.arxiv_2302_09114.adaBoostAlphaWeights`,
  `Papers.arxiv_2302_09114.adaBoostAlphaWeights_pos`,
  `Papers.arxiv_2302_09114.sum_adaBoostAlphaWeights_eq_one`,
  `Papers.arxiv_2302_09114.weightedLearnerError`,
  `Papers.arxiv_2302_09114.weightedLearnerError_mem_Icc`,
  `Papers.arxiv_2302_09114.adaBoostStepWeight`,
  `Papers.arxiv_2302_09114.adaBoostStepWeight_pos`,
  `Papers.arxiv_2302_09114.adaBoostAlphaEnsemble`,
  `Papers.arxiv_2302_09114.adaBoostAlphaHardClassifier`,
  `Papers.arxiv_2302_09114.adaBoostAlpha_finFour_witness`: `AdaBoost.\alpha` sample weights,
  asymptotics, and recursive ensemble classifier.

## Source correspondence

Anchored to `main.tex` (`arXiv:2302.09114v1`), using the canonical
margin $\alpha$-loss `ProbabilityTheory.marginAlphaLoss` and conditional risk
`ProbabilityTheory.condAlphaRisk` from `PaperLib.Statistics.Classification.AlphaLoss` for
`Definition \ref{def:MarginLoss}`, `Proposition \ref{Prop:alpha-loss-convex}`, and the
classification-calibration infimum gap (`ProbabilityTheory.sInf_condAlphaRisk_lt_sInf_nonpos`):

- Section 2.1 (`\label{sec:marginbasedalphaloss}`, `\eqref{eq:DefSigmoid}`,
  `\eqref{eq:derivativepropertysigmoid}`): `isBinaryLabel`, `isBinaryLabel_one`,
  `isBinaryLabel_neg_one`, `isBinaryLabel_sq`, `abs_of_isBinaryLabel`, `isBinaryLabel_neg_iff`,
  `hardDecision`, `isBinaryLabel_hardDecision`, `hardDecision_pos`, `hardDecision_neg`,
  `sigmoid_eq_inv_one_add_exp_neg`, `sigmoid_neg_eq_one_sub`, `deriv_sigmoid_eq_mul_neg`,
  `deriv_sigmoid_eq_exp_div`, `deriv_sigmoid_even`.
- Appendix A (`Lemma \ref{lem:derivativesmarginalphaloss}`,
  `\eqref{eq:dermaralphaloss}`–`\eqref{eq:3ddermaralphaloss}`):
  `rawBoostWeight_eq_neg_deriv_marginAlphaLoss`, `iteratedDeriv_two_marginAlphaLoss_ofReal`,
  `iteratedDeriv_two_marginAlphaLoss_top`, `iteratedDeriv_three_marginAlphaLoss_ofReal`,
  `iteratedDeriv_three_marginAlphaLoss_top`.
- Appendix A (`\paragraph{Classification-Calibration}`): `optMargin_pos_iff`, `optMargin_neg_iff`,
  `optMargin_eq_zero_iff`, `hardDecision_optMargin_eq`.
- Section 2.2, Section 3.1, and Appendix A (`Algorithm \ref{algo:adaboost.alpha}`,
  `\eqref{eq:boostingclassificationfunction}`–`\eqref{eq:adaboostalpha}`): `rawBoostWeight`,
  `rawBoostWeight_eq_neg_deriv_marginAlphaLoss`, `rawBoostWeight_pos`, `rawBoostWeight_half`,
  `rawBoostWeight_one`, `tendsto_rawBoostWeight_atBot_of_one_lt`,
  `tendsto_rawBoostWeight_atBot_one`, `tendsto_rawBoostWeight_atBot_half`, `boostNormFactor`,
  `adaBoostAlphaWeights`, `adaBoostAlphaWeights_pos`, `sum_adaBoostAlphaWeights_eq_one`,
  `weightedLearnerError`, `weightedLearnerError_mem_Icc`, `adaBoostStepWeight`,
  `adaBoostStepWeight_pos`, `adaBoostAlphaEnsemble`, `adaBoostAlphaHardClassifier`,
  `adaBoostAlpha_finFour_witness`.

## Formalization Notes

None.
-/

public section

open Filter Topology
open scoped ENNReal

namespace Papers.arxiv_2302_09114

/-! ### Private sigmoid helpers -/

private lemma sigmoid_eq_exp_div_one_add_exp (z : ℝ) :
    Real.sigmoid z = Real.exp z / (1 + Real.exp z) := by
  have hexp : 0 < 1 + Real.exp z := by positivity
  have hexp_neg : 0 < 1 + Real.exp (-z) := by positivity
  rw [Real.sigmoid_def, inv_eq_iff_eq_inv, inv_div]
  field_simp [hexp.ne', hexp_neg.ne']
  rw [add_mul, one_mul, ← Real.exp_add, neg_add_cancel, Real.exp_zero, add_comm]

private lemma sigmoid_eq_sigmoid_neg_mul_exp (z : ℝ) :
    Real.sigmoid z = Real.sigmoid (-z) * Real.exp z := by
  calc
    Real.sigmoid z = Real.sigmoid z * (Real.exp (-z) * Real.exp z) := by
      rw [← Real.exp_add, neg_add_cancel, Real.exp_zero, mul_one]
    _ = Real.sigmoid (-z) * Real.exp z := by
      rw [← mul_assoc, Real.sigmoid_mul_rexp_neg]

/-! ### Binary labels, hard decisions, and sigmoid identities -/

section LabelsAndSigmoid

/-- Predicate characterizing binary classification labels $y \in \{-1, +1\}$. -/
def isBinaryLabel (y : ℝ) : Prop :=
  y = 1 ∨ y = -1

/-- Definitional expansion of `isBinaryLabel`. -/
theorem isBinaryLabel_iff (y : ℝ) : isBinaryLabel y ↔ y = 1 ∨ y = -1 := by
  rfl

/-- $+1$ is a valid binary label. -/
@[simp]
theorem isBinaryLabel_one : isBinaryLabel 1 := by
  rw [isBinaryLabel_iff]
  exact Or.inl rfl

/-- $-1$ is a valid binary label. -/
theorem isBinaryLabel_neg_one : isBinaryLabel (-1) := by
  rw [isBinaryLabel_iff]
  exact Or.inr rfl

/-- Every binary label $y \in \{-1, +1\}$ satisfies $y^2 = 1$. -/
theorem isBinaryLabel_sq {y : ℝ} (hy : isBinaryLabel y) : y ^ 2 = 1 := by
  rcases hy with rfl | rfl <;> norm_num

/-- Every binary label $y \in \{-1, +1\}$ has unit absolute value $|y| = 1$. -/
theorem abs_of_isBinaryLabel {y : ℝ} (hy : isBinaryLabel y) : |y| = 1 := by
  rcases hy with rfl | rfl <;> norm_num

/-- Negation preserves the binary label set $\{-1, +1\}$. -/
@[simp, grind =]
theorem isBinaryLabel_neg_iff {y : ℝ} : isBinaryLabel (-y) ↔ isBinaryLabel y := by
  constructor
  · rintro (h | h)
    · right
      linarith
    · left
      linarith
  · rintro (rfl | rfl)
    · right
      norm_num
    · left
      norm_num

/-- Hard binary decision function $\mathrm{sign}(z) \in \{-1, +1\}$, assigning $+1$ for
$z \ge 0$ and $-1$ for $z < 0$. -/
noncomputable def hardDecision (z : ℝ) : ℝ :=
  if 0 ≤ z then 1 else -1

/-- Definitional expansion of `hardDecision`. -/
theorem hardDecision_def (z : ℝ) : hardDecision z = if 0 ≤ z then 1 else -1 := by
  rfl

/-- `hardDecision z` always lies in $\{-1, +1\}$. -/
@[simp]
theorem isBinaryLabel_hardDecision (z : ℝ) : isBinaryLabel (hardDecision z) := by
  rw [hardDecision_def]
  split_ifs
  · exact isBinaryLabel_one
  · exact isBinaryLabel_neg_one

/-- On nonnegative inputs $z \ge 0$, `hardDecision z` equals $1$. -/
theorem hardDecision_nonneg {z : ℝ} (hz : 0 ≤ z) : hardDecision z = 1 := by
  rw [hardDecision_def]
  split_ifs
  rfl

/-- On strictly positive inputs $z > 0$, `hardDecision z` equals $1$. -/
theorem hardDecision_pos {z : ℝ} (hz : 0 < z) : hardDecision z = 1 :=
  hardDecision_nonneg hz.le

/-- On strictly negative inputs $z < 0$, `hardDecision z` equals $-1$. -/
theorem hardDecision_neg {z : ℝ} (hz : z < 0) : hardDecision z = -1 := by
  rw [hardDecision_def]
  split_ifs with h
  · exfalso
    linarith
  · rfl

/-- At $z = 0$, `hardDecision 0` equals $1$. -/
@[simp, grind =]
theorem hardDecision_zero : hardDecision 0 = 1 :=
  hardDecision_nonneg le_rfl

/-- Explicit exponential definition $\sigma(z) = (1 + e^{-z})^{-1}$ of `Real.sigmoid`. -/
theorem sigmoid_eq_inv_one_add_exp_neg (z : ℝ) :
    Real.sigmoid z = (1 + Real.exp (-z))⁻¹ :=
  Real.sigmoid_def z

/-- Reflection identity $\sigma(-z) = 1 - \sigma(z)$ for `Real.sigmoid`. -/
theorem sigmoid_neg_eq_one_sub (z : ℝ) :
    Real.sigmoid (-z) = 1 - Real.sigmoid z :=
  Real.sigmoid_neg z

/-- Product formula $\sigma'(z) = \sigma(z)\sigma(-z)$ for the derivative of `Real.sigmoid`. -/
theorem deriv_sigmoid_eq_mul_neg (z : ℝ) :
    deriv Real.sigmoid z = Real.sigmoid z * Real.sigmoid (-z) := by
  rw [Real.deriv_sigmoid]
  dsimp only
  rw [← Real.sigmoid_neg]

/-- Exponential ratio formula $\sigma'(z) = e^z / (1 + e^z)^2$ for the derivative of
`Real.sigmoid`. -/
theorem deriv_sigmoid_eq_exp_div (z : ℝ) :
    deriv Real.sigmoid z = Real.exp z / (1 + Real.exp z) ^ 2 := by
  rw [deriv_sigmoid_eq_mul_neg, sigmoid_eq_exp_div_one_add_exp, Real.sigmoid_def, neg_neg,
    div_mul_eq_mul_div, div_eq_mul_inv, mul_assoc, ← mul_inv, ← sq, ← div_eq_mul_inv]

/-- Even symmetry $\sigma'(-z) = \sigma'(z)$ of the derivative of `Real.sigmoid`. -/
theorem deriv_sigmoid_even (z : ℝ) :
    deriv Real.sigmoid (-z) = deriv Real.sigmoid z := by
  rw [deriv_sigmoid_eq_mul_neg, deriv_sigmoid_eq_mul_neg, neg_neg, mul_comm]

/-- Strict positivity $\sigma'(z) > 0$ of the derivative of `Real.sigmoid`. -/
theorem deriv_sigmoid_pos (z : ℝ) : 0 < deriv Real.sigmoid z := by
  rw [deriv_sigmoid_eq_mul_neg]
  exact mul_pos (Real.sigmoid_pos z) (Real.sigmoid_pos (-z))

end LabelsAndSigmoid

/-! ### Exponential second and third derivatives of margin alpha-loss -/

section Derivatives

/-- Exponential formula for the second derivative of `ProbabilityTheory.marginAlphaLoss` at finite
$a > 0$: $(\tilde{l}^a)''(z) = e^z (a e^z - a + 1) / (a (e^{-z} + 1)^{-a^{-1}} (e^z + 1)^3)$. -/
theorem iteratedDeriv_two_marginAlphaLoss_ofReal {a : ℝ} (ha : 0 < a) (z : ℝ) :
    iteratedDeriv 2 (ProbabilityTheory.marginAlphaLoss (ENNReal.ofReal a)) z =
      Real.exp z * (a * Real.exp z - a + 1) /
        (a * (Real.exp (-z) + 1) ^ (-a⁻¹) * (Real.exp z + 1) ^ 3) := by
  have hα : 0 < ENNReal.ofReal a := ENNReal.ofReal_pos.mpr ha
  rw [congrFun (ProbabilityTheory.iteratedDeriv_two_marginAlphaLoss hα) z,
    ProbabilityTheory.marginAlphaLossDeriv2_eq_exp ha z]
  have h1e : 0 < Real.exp (-z) + 1 := by positivity
  have h1ez : 0 < Real.exp z + 1 := by positivity
  have hrpow :
      (1 + Real.exp (-z)) ^ (3 - a⁻¹) =
        (Real.exp (-z) + 1) ^ 3 * (Real.exp (-z) + 1) ^ (-a⁻¹) := by
    conv_lhs =>
      rw [add_comm 1 (Real.exp (-z)), sub_eq_add_neg, Real.rpow_add h1e]
    norm_cast
  have hbase : Real.exp (-z) + 1 = Real.exp (-z) * (Real.exp z + 1) := by
    rw [mul_add, ← Real.exp_add, neg_add_cancel, Real.exp_zero, mul_one, add_comm]
  have hexp_mul : Real.exp (-z) * Real.exp z = 1 := by
    rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
  have hexp_sq_mul : Real.exp (-z) ^ 2 * Real.exp z = Real.exp (-z) := by
    rw [sq, mul_assoc, hexp_mul, mul_one]
  have hexp_ne : Real.exp (-z) ≠ 0 := (Real.exp_pos (-z)).ne'
  have hrpow_ne : (Real.exp (-z) + 1) ^ (-a⁻¹) ≠ 0 := (Real.rpow_pos_of_pos h1e _).ne'
  rw [hrpow, hbase, mul_pow]
  field_simp [ha.ne', hexp_ne, hrpow_ne, h1ez.ne']
  calc
    a - Real.exp (-z) * (a - 1)
      = a * (Real.exp (-z) * Real.exp z) - a * Real.exp (-z) + Real.exp (-z) := by
          rw [hexp_mul]
          ring
    _ = Real.exp (-z) * (a * (Real.exp z - 1) + 1) := by ring
    _ = Real.exp (-z) ^ 2 * Real.exp z * (a * (Real.exp z - 1) + 1) := by
          rw [hexp_sq_mul]

/-- Limiting second derivative formula at $\alpha = \top$:
$(\tilde{l}^\top)''(z) = e^z (e^z - 1) / (e^z + 1)^3$. -/
theorem iteratedDeriv_two_marginAlphaLoss_top (z : ℝ) :
    iteratedDeriv 2 (ProbabilityTheory.marginAlphaLoss ⊤) z =
      Real.exp z * (Real.exp z - 1) / (Real.exp z + 1) ^ 3 := by
  rw [congrFun (ProbabilityTheory.iteratedDeriv_two_marginAlphaLoss ENNReal.zero_lt_top) z,
    ProbabilityTheory.marginAlphaLossDeriv2_top, sigmoid_eq_exp_div_one_add_exp,
    Real.sigmoid_def, neg_neg]
  have h1ez : 0 < Real.exp z + 1 := by positivity
  field_simp [h1ez.ne']
  ring

/-- Exponential formula for the third derivative of `ProbabilityTheory.marginAlphaLoss` at finite
$a > 0$: $(\tilde{l}^a)'''(z) = (-e^{2z} + 4e^z - 1 - (3e^z - 2)/a - 1/a^2) /
(e^{-z} (1 + e^{-z})^{-a^{-1}} (e^z + 1)^4)$. -/
theorem iteratedDeriv_three_marginAlphaLoss_ofReal {a : ℝ} (ha : 0 < a) (z : ℝ) :
    iteratedDeriv 3 (ProbabilityTheory.marginAlphaLoss (ENNReal.ofReal a)) z =
      (-Real.exp (2 * z) + 4 * Real.exp z - 1 - (3 * Real.exp z - 2) / a - 1 / a ^ 2) /
        (Real.exp (-z) * (1 + Real.exp (-z)) ^ (-a⁻¹) * (Real.exp z + 1) ^ 4) := by
  have hα : 0 < ENNReal.ofReal a := ENNReal.ofReal_pos.mpr ha
  rw [congrFun (ProbabilityTheory.iteratedDeriv_three_marginAlphaLoss hα) z,
    ProbabilityTheory.marginAlphaLossDeriv3_eq_exp ha z]
  have h1e : 0 < 1 + Real.exp (-z) := by positivity
  have h1ez : 0 < Real.exp z + 1 := by positivity
  have hrpow :
      (1 + Real.exp (-z)) ^ (4 - a⁻¹) =
        (1 + Real.exp (-z)) ^ 4 * (1 + Real.exp (-z)) ^ (-a⁻¹) := by
    conv_lhs =>
      rw [sub_eq_add_neg, Real.rpow_add h1e]
    norm_cast
  have hbase : 1 + Real.exp (-z) = Real.exp (-z) * (Real.exp z + 1) := by
    rw [mul_add, ← Real.exp_add, neg_add_cancel, Real.exp_zero, mul_one, add_comm]
  have hexp2 : Real.exp (2 * z) = Real.exp z ^ 2 := by
    rw [two_mul, Real.exp_add, sq]
  have hexp_neg2 : Real.exp (-2 * z) = Real.exp (-z) ^ 2 := by
    rw [show (-2 : ℝ) * z = (-z) + (-z) by ring, Real.exp_add, sq]
  have hexp_mul : Real.exp (-z) * Real.exp z = 1 := by
    rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
  have h1 : Real.exp (-z) ^ 2 * Real.exp z = Real.exp (-z) := by
    rw [sq, mul_assoc, hexp_mul, mul_one]
  have h2 : Real.exp (-z) ^ 2 * Real.exp z ^ 2 = 1 := by
    rw [← mul_pow, hexp_mul, one_pow]
  have hexp_ne : Real.exp (-z) ≠ 0 := (Real.exp_pos (-z)).ne'
  have hrpow_ne : (1 + Real.exp (-z)) ^ (-a⁻¹) ≠ 0 := (Real.rpow_pos_of_pos h1e _).ne'
  rw [hrpow, hbase, mul_pow, hexp2, hexp_neg2]
  field_simp [ha.ne', hexp_ne, hrpow_ne, h1ez.ne']
  calc
    a * (-a + Real.exp (-z) * (3 * (a - 1) + a)) - Real.exp (-z) ^ 2 * (a - 1) ^ 2
      = -a ^ 2 * 1 + (4 * a ^ 2 - 3 * a) * Real.exp (-z) +
          (-a ^ 2 + 2 * a - 1) * Real.exp (-z) ^ 2 := by ring
    _ = -a ^ 2 * (Real.exp (-z) ^ 2 * Real.exp z ^ 2) +
          (4 * a ^ 2 - 3 * a) * (Real.exp (-z) ^ 2 * Real.exp z) +
          (-a ^ 2 + 2 * a - 1) * Real.exp (-z) ^ 2 := by rw [h2, h1]
    _ = Real.exp (-z) ^ 2 *
          (a * (a * (Real.exp z * (-Real.exp z + 4) - 1) - (3 * Real.exp z - 2)) - 1) := by ring

/-- Limiting third derivative formula at $\alpha = \top$:
$(\tilde{l}^\top)'''(z) = (-e^{2z} + 4e^z - 1) / (e^{-z} (e^z + 1)^4)$. -/
theorem iteratedDeriv_three_marginAlphaLoss_top (z : ℝ) :
    iteratedDeriv 3 (ProbabilityTheory.marginAlphaLoss ⊤) z =
      (-Real.exp (2 * z) + 4 * Real.exp z - 1) /
        (Real.exp (-z) * (Real.exp z + 1) ^ 4) := by
  rw [congrFun (ProbabilityTheory.iteratedDeriv_three_marginAlphaLoss ENNReal.zero_lt_top) z,
    ProbabilityTheory.marginAlphaLossDeriv3_top, sigmoid_eq_exp_div_one_add_exp,
    Real.sigmoid_def, neg_neg]
  have h1ez : 0 < Real.exp z + 1 := by positivity
  have hexp2 : Real.exp (2 * z) = Real.exp z ^ 2 := by
    rw [two_mul, Real.exp_add, sq]
  have hexp_mul : Real.exp z * Real.exp (-z) = 1 := by
    rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
  have hexp_ne : Real.exp (-z) ≠ 0 := (Real.exp_pos (-z)).ne'
  rw [hexp2]
  field_simp [h1ez.ne', hexp_ne]
  calc
    Real.exp z * (Real.exp z * (-Real.exp z + 4) - 1) * Real.exp (-z) * (Real.exp z + 1) ^ 4
      = (Real.exp z + 1) ^ 4 * (Real.exp z * (-Real.exp z + 4) - 1) *
          (Real.exp z * Real.exp (-z)) := by ring
    _ = (1 + Real.exp z) ^ 4 * (Real.exp z * (-Real.exp z + 4) - 1) := by
          rw [hexp_mul, mul_one, add_comm 1 (Real.exp z)]

end Derivatives

/-! ### Bayes-optimal margin sign characterization -/

section Calibration

/-- For finite $0 < \alpha < \top$ and $\eta \in (0, 1)$, the optimal margin
$z^* = \alpha.\mathrm{toReal} \cdot \log(\eta / (1 - \eta))$ is strictly positive if and only
if $2\eta - 1 > 0$. -/
theorem optMargin_pos_iff {α : ℝ≥0∞} (hα0 : 0 < α) (hα_top : α < ⊤) {η : ℝ}
    (hη : η ∈ Set.Ioo (0 : ℝ) 1) :
    0 < α.toReal * Real.log (η / (1 - η)) ↔ 0 < 2 * η - 1 := by
  rw [← ProbabilityTheory.condAlphaOptMargin_def,
    ProbabilityTheory.condAlphaOptMargin_pos_iff hα0 hα_top hη]
  constructor <;> intro h <;> linarith

/-- For finite $0 < \alpha < \top$ and $\eta \in (0, 1)$, the optimal margin
$z^* = \alpha.\mathrm{toReal} \cdot \log(\eta / (1 - \eta))$ is strictly negative if and only
if $2\eta - 1 < 0$. -/
theorem optMargin_neg_iff {α : ℝ≥0∞} (hα0 : 0 < α) (hα_top : α < ⊤) {η : ℝ}
    (hη : η ∈ Set.Ioo (0 : ℝ) 1) :
    α.toReal * Real.log (η / (1 - η)) < 0 ↔ 2 * η - 1 < 0 := by
  rw [← ProbabilityTheory.condAlphaOptMargin_def,
    ProbabilityTheory.condAlphaOptMargin_neg_iff hα0 hα_top hη]
  constructor <;> intro h <;> linarith

/-- For finite $0 < \alpha < \top$ and $\eta \in (0, 1)$, the optimal margin
$z^* = \alpha.\mathrm{toReal} \cdot \log(\eta / (1 - \eta))$ vanishes if and only if
$2\eta - 1 = 0$. -/
theorem optMargin_eq_zero_iff {α : ℝ≥0∞} (hα0 : 0 < α) (hα_top : α < ⊤) {η : ℝ}
    (hη : η ∈ Set.Ioo (0 : ℝ) 1) :
    α.toReal * Real.log (η / (1 - η)) = 0 ↔ 2 * η - 1 = 0 := by
  rw [← ProbabilityTheory.condAlphaOptMargin_def,
    ProbabilityTheory.condAlphaOptMargin_eq_zero_iff hα0 hα_top hη]
  constructor <;> intro h <;> linarith

/-- For finite $0 < \alpha < \top$ and $\eta \in (0, 1)$, the hard decision of the optimal margin
matches the Bayes decision `hardDecision (2 * η - 1)`. -/
theorem hardDecision_optMargin_eq {α : ℝ≥0∞} (hα0 : 0 < α) (hα_top : α < ⊤) {η : ℝ}
    (hη : η ∈ Set.Ioo (0 : ℝ) 1) :
    hardDecision (α.toReal * Real.log (η / (1 - η))) = hardDecision (2 * η - 1) := by
  rcases lt_trichotomy (2 * η - 1) 0 with hneg | hzero | hpos
  · have hz : α.toReal * Real.log (η / (1 - η)) < 0 :=
      (optMargin_neg_iff hα0 hα_top hη).mpr hneg
    rw [hardDecision_neg hz, hardDecision_neg hneg]
  · have hz : α.toReal * Real.log (η / (1 - η)) = 0 :=
      (optMargin_eq_zero_iff hα0 hα_top hη).mpr hzero
    rw [hz, hzero]
  · have hz : 0 < α.toReal * Real.log (η / (1 - η)) :=
      (optMargin_pos_iff hα0 hα_top hη).mpr hpos
    rw [hardDecision_pos hz, hardDecision_pos hpos]

end Calibration

/-! ### Algorithm `AdaBoost.\alpha` and giving-up sample weights -/

section AdaBoostAlpha

/-- Unnormalized boosting sample weight $w_\alpha(z) := \sigma'(z)\sigma(z)^{-\alpha^{-1}}$
for $\alpha \in \mathbb{R}_{\ge 0}^\infty$ and margin $z \in \mathbb{R}$. -/
noncomputable def rawBoostWeight (α : ℝ≥0∞) (z : ℝ) : ℝ :=
  deriv Real.sigmoid z * Real.sigmoid z ^ (-α⁻¹.toReal)

/-- Definitional expansion of `rawBoostWeight`. -/
theorem rawBoostWeight_def (α : ℝ≥0∞) (z : ℝ) :
    rawBoostWeight α z = deriv Real.sigmoid z * Real.sigmoid z ^ (-α⁻¹.toReal) := by
  rfl

/-- Functional-gradient identity $w_\alpha(z) = -(\tilde{l}^\alpha)'(z)$ for all $\alpha > 0$. -/
theorem rawBoostWeight_eq_neg_deriv_marginAlphaLoss {α : ℝ≥0∞} (hα : 0 < α) (z : ℝ) :
    rawBoostWeight α z = -deriv (ProbabilityTheory.marginAlphaLoss α) z := by
  rw [ProbabilityTheory.deriv_marginAlphaLoss hα, ProbabilityTheory.marginAlphaLossDeriv_def,
    rawBoostWeight_def, deriv_sigmoid_eq_mul_neg]
  have hs : 0 < Real.sigmoid z := Real.sigmoid_pos z
  have hpow : Real.sigmoid z * Real.sigmoid z ^ (-α⁻¹.toReal) =
      Real.sigmoid z ^ (1 - α⁻¹.toReal) := by
    conv_lhs =>
      arg 1
      rw [← Real.rpow_one (Real.sigmoid z)]
    rw [← Real.rpow_add hs, sub_eq_add_neg]
  calc
    Real.sigmoid z * Real.sigmoid (-z) * Real.sigmoid z ^ (-α⁻¹.toReal)
      = Real.sigmoid z * Real.sigmoid z ^ (-α⁻¹.toReal) * Real.sigmoid (-z) := by ring
    _ = Real.sigmoid z ^ (1 - α⁻¹.toReal) * Real.sigmoid (-z) := by rw [hpow]
    _ = -(-Real.sigmoid z ^ (1 - α⁻¹.toReal) * Real.sigmoid (-z)) := by ring

/-- `rawBoostWeight α z` is strictly positive for all $\alpha$ and $z$. -/
theorem rawBoostWeight_pos (α : ℝ≥0∞) (z : ℝ) : 0 < rawBoostWeight α z := by
  rw [rawBoostWeight_def]
  exact mul_pos (deriv_sigmoid_pos z) (Real.rpow_pos_of_pos (Real.sigmoid_pos z) _)

/-- `rawBoostWeight α z` is nonnegative for all $\alpha$ and $z$. -/
theorem rawBoostWeight_nonneg (α : ℝ≥0∞) (z : ℝ) : 0 ≤ rawBoostWeight α z :=
  (rawBoostWeight_pos α z).le

/-- At $\alpha = \top$, `rawBoostWeight ⊤ z` reduces to $\sigma'(z)$. -/
@[simp, grind =]
theorem rawBoostWeight_top (z : ℝ) : rawBoostWeight ⊤ z = deriv Real.sigmoid z := by
  simp [rawBoostWeight_def]

/-- At $\alpha = 1$, `rawBoostWeight 1 z` reduces to the LogAdaBoost weight $\sigma(-z)$. -/
@[simp, grind =]
theorem rawBoostWeight_one (z : ℝ) : rawBoostWeight 1 z = Real.sigmoid (-z) := by
  rw [rawBoostWeight_def, deriv_sigmoid_eq_mul_neg]
  simp only [inv_one, ENNReal.toReal_one, Real.rpow_neg_one]
  have hs : Real.sigmoid z ≠ 0 := (Real.sigmoid_pos z).ne'
  field_simp [hs]

/-- At $\alpha = 2^{-1}$, `rawBoostWeight 2⁻¹ z` reduces to the vanilla AdaBoost exponential
weight $e^{-z}$. -/
@[simp, grind =]
theorem rawBoostWeight_half (z : ℝ) : rawBoostWeight 2⁻¹ z = Real.exp (-z) := by
  have hinv : ((2⁻¹ : ℝ≥0∞)⁻¹).toReal = 2 := by
    rw [inv_inv, ENNReal.toReal_ofNat]
  have hrpow : Real.sigmoid z ^ (-(2 : ℝ)) = (Real.sigmoid z ^ 2)⁻¹ := by
    rw [Real.rpow_neg (Real.sigmoid_nonneg z)]
    norm_cast
  have hs : Real.sigmoid z ≠ 0 := (Real.sigmoid_pos z).ne'
  have hs_neg : Real.sigmoid (-z) ≠ 0 := (Real.sigmoid_pos (-z)).ne'
  rw [rawBoostWeight_def, hinv, hrpow, deriv_sigmoid_eq_mul_neg, sigmoid_eq_sigmoid_neg_mul_exp z]
  field_simp [hs, hs_neg]
  rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]

/-- Giving-up property for $\alpha > 1$: `rawBoostWeight α z → 0` as $z \to -\infty$, so large
negative margins receive vanishing sample weight. -/
theorem tendsto_rawBoostWeight_atBot_of_one_lt {α : ℝ≥0∞} (hα : 1 < α) :
    Tendsto (rawBoostWeight α) atBot (𝓝 0) := by
  have hq : 0 < 1 - α⁻¹.toReal := by
    by_cases htop : α = ⊤
    · subst htop
      simp
    · have ha1 : 1 < α.toReal := by
        simpa using (ENNReal.toReal_lt_toReal ENNReal.one_ne_top htop).mpr hα
      rw [ENNReal.toReal_inv]
      exact sub_pos.mpr (inv_lt_one_of_one_lt₀ ha1)
  have heq :
      rawBoostWeight α = fun z : ℝ ↦ Real.sigmoid z ^ (1 - α⁻¹.toReal) * Real.sigmoid (-z) := by
    ext z
    rw [rawBoostWeight_def, deriv_sigmoid_eq_mul_neg]
    have hpow : Real.sigmoid z * Real.sigmoid z ^ (-α⁻¹.toReal) =
        Real.sigmoid z ^ (1 - α⁻¹.toReal) := by
      conv_lhs =>
        arg 1
        rw [← Real.rpow_one (Real.sigmoid z)]
      rw [← Real.rpow_add (Real.sigmoid_pos z), sub_eq_add_neg]
    calc
      Real.sigmoid z * Real.sigmoid (-z) * Real.sigmoid z ^ (-α⁻¹.toReal)
        = (Real.sigmoid z * Real.sigmoid z ^ (-α⁻¹.toReal)) * Real.sigmoid (-z) := by ring
      _ = Real.sigmoid z ^ (1 - α⁻¹.toReal) * Real.sigmoid (-z) := by rw [hpow]
  have hrpow_cont : Continuous (fun u : ℝ ↦ u ^ (1 - α⁻¹.toReal)) :=
    Real.continuous_rpow_const hq.le
  have ht1 : Tendsto (fun z : ℝ ↦ Real.sigmoid z ^ (1 - α⁻¹.toReal)) atBot (𝓝 0) := by
    rw [← Real.zero_rpow hq.ne']
    exact (hrpow_cont.tendsto 0).comp Real.tendsto_sigmoid_atBot
  have ht2 : Tendsto (fun z : ℝ ↦ Real.sigmoid (-z)) atBot (𝓝 1) :=
    Real.tendsto_sigmoid_atTop.comp tendsto_neg_atBot_atTop
  rw [heq]
  simpa using ht1.mul ht2

/-- Boundary weight saturation at $\alpha = 1$: `rawBoostWeight 1 z → 1` as $z \to -\infty$. -/
theorem tendsto_rawBoostWeight_atBot_one :
    Tendsto (rawBoostWeight 1) atBot (𝓝 1) := by
  have heq : rawBoostWeight 1 = fun z : ℝ ↦ Real.sigmoid (-z) := funext rawBoostWeight_one
  rw [heq]
  exact Real.tendsto_sigmoid_atTop.comp tendsto_neg_atBot_atTop

/-- Boundary weight divergence at $\alpha = 2^{-1}$: `rawBoostWeight 2⁻¹ z → +∞` as
$z \to -\infty$. -/
theorem tendsto_rawBoostWeight_atBot_half :
    Tendsto (rawBoostWeight 2⁻¹) atBot atTop := by
  have heq : rawBoostWeight 2⁻¹ = fun z : ℝ ↦ Real.exp (-z) := funext rawBoostWeight_half
  rw [heq]
  exact Real.tendsto_exp_atTop.comp tendsto_neg_atBot_atTop

/-- Normalization factor
$\mathcal{Z} = \sum_{i} \sigma'(y^i H(x^i))\sigma(y^i H(x^i))^{-\alpha^{-1}}$
for `AdaBoost.\alpha` sample weights. -/
noncomputable def boostNormFactor {ι 𝒳 : Type*} [Fintype ι] (α : ℝ≥0∞)
    (x : ι → 𝒳) (y : ι → ℝ) (H : 𝒳 → ℝ) : ℝ :=
  ∑ i : ι, rawBoostWeight α (y i * H (x i))

/-- Definitional expansion of `boostNormFactor`. -/
theorem boostNormFactor_def {ι 𝒳 : Type*} [Fintype ι] (α : ℝ≥0∞)
    (x : ι → 𝒳) (y : ι → ℝ) (H : 𝒳 → ℝ) :
    boostNormFactor α x y H = ∑ i : ι, rawBoostWeight α (y i * H (x i)) := by
  rfl

/-- On any nonempty training sample, `boostNormFactor α x y H` is strictly positive. -/
theorem boostNormFactor_pos {ι 𝒳 : Type*} [Fintype ι] [Nonempty ι] (α : ℝ≥0∞)
    (x : ι → 𝒳) (y : ι → ℝ) (H : 𝒳 → ℝ) :
    0 < boostNormFactor α x y H :=
  Finset.sum_pos (fun i _ ↦ rawBoostWeight_pos α (y i * H (x i))) Finset.univ_nonempty

/-- Normalized sample distribution $D(i) = w_\alpha(y^i H(x^i)) / \mathcal{Z}$ in
`AdaBoost.\alpha`. -/
noncomputable def adaBoostAlphaWeights {ι 𝒳 : Type*} [Fintype ι] (α : ℝ≥0∞)
    (x : ι → 𝒳) (y : ι → ℝ) (H : 𝒳 → ℝ) (i : ι) : ℝ :=
  rawBoostWeight α (y i * H (x i)) / boostNormFactor α x y H

/-- Definitional expansion of `adaBoostAlphaWeights`. -/
theorem adaBoostAlphaWeights_def {ι 𝒳 : Type*} [Fintype ι] (α : ℝ≥0∞)
    (x : ι → 𝒳) (y : ι → ℝ) (H : 𝒳 → ℝ) (i : ι) :
    adaBoostAlphaWeights α x y H i =
      rawBoostWeight α (y i * H (x i)) / boostNormFactor α x y H := by
  rfl

/-- Every normalized sample weight `adaBoostAlphaWeights α x y H i` is strictly positive on a
nonempty sample. -/
theorem adaBoostAlphaWeights_pos {ι 𝒳 : Type*} [Fintype ι] [Nonempty ι] (α : ℝ≥0∞)
    (x : ι → 𝒳) (y : ι → ℝ) (H : 𝒳 → ℝ) (i : ι) :
    0 < adaBoostAlphaWeights α x y H i :=
  div_pos (rawBoostWeight_pos α (y i * H (x i))) (boostNormFactor_pos α x y H)

/-- Every normalized sample weight `adaBoostAlphaWeights α x y H i` is nonnegative. -/
theorem adaBoostAlphaWeights_nonneg {ι 𝒳 : Type*} [Fintype ι] (α : ℝ≥0∞)
    (x : ι → 𝒳) (y : ι → ℝ) (H : 𝒳 → ℝ) (i : ι) :
    0 ≤ adaBoostAlphaWeights α x y H i :=
  div_nonneg (rawBoostWeight_nonneg α (y i * H (x i)))
    (Finset.sum_nonneg fun j _ ↦ rawBoostWeight_nonneg α (y j * H (x j)))

/-- On any nonempty sample, `adaBoostAlphaWeights α x y H` sums to $1$. -/
theorem sum_adaBoostAlphaWeights_eq_one {ι 𝒳 : Type*} [Fintype ι] [Nonempty ι] (α : ℝ≥0∞)
    (x : ι → 𝒳) (y : ι → ℝ) (H : 𝒳 → ℝ) :
    ∑ i : ι, adaBoostAlphaWeights α x y H i = 1 := by
  simp only [adaBoostAlphaWeights_def, ← Finset.sum_div]
  exact div_self (boostNormFactor_pos α x y H).ne'

/-- At initialization $H_0 = 0$, `adaBoostAlphaWeights` is the uniform distribution on the
nonempty sample. -/
theorem adaBoostAlphaWeights_zero {ι 𝒳 : Type*} [Fintype ι] [Nonempty ι] (α : ℝ≥0∞)
    (x : ι → 𝒳) (y : ι → ℝ) (i : ι) :
    adaBoostAlphaWeights α x y 0 i = (Fintype.card ι : ℝ)⁻¹ := by
  have hw : 0 < rawBoostWeight α 0 := rawBoostWeight_pos α 0
  have hcard : (Fintype.card ι : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  rw [adaBoostAlphaWeights_def, boostNormFactor_def]
  simp only [Pi.zero_apply, mul_zero, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  field_simp [hw.ne', hcard]

/-- At $\alpha = 2^{-1}$, `adaBoostAlphaWeights 2⁻¹` recovers the vanilla AdaBoost exponential
sample weights $e^{-y^i H(x^i)} / \sum_j e^{-y^j H(x^j)}$. -/
theorem adaBoostAlphaWeights_half {ι 𝒳 : Type*} [Fintype ι] (x : ι → 𝒳) (y : ι → ℝ)
    (H : 𝒳 → ℝ) (i : ι) :
    adaBoostAlphaWeights 2⁻¹ x y H i =
      Real.exp (-(y i * H (x i))) / ∑ j : ι, Real.exp (-(y j * H (x j))) := by
  simp only [adaBoostAlphaWeights_def, boostNormFactor_def, rawBoostWeight_half]

/-- At $\alpha = 1$, `adaBoostAlphaWeights 1` recovers the LogAdaBoost sample weights
$\sigma(-y^i H(x^i)) / \sum_j \sigma(-y^j H(x^j))$. -/
theorem adaBoostAlphaWeights_one {ι 𝒳 : Type*} [Fintype ι] (x : ι → 𝒳) (y : ι → ℝ)
    (H : 𝒳 → ℝ) (i : ι) :
    adaBoostAlphaWeights 1 x y H i =
      Real.sigmoid (-(y i * H (x i))) / ∑ j : ι, Real.sigmoid (-(y j * H (x j))) := by
  simp only [adaBoostAlphaWeights_def, boostNormFactor_def, rawBoostWeight_one]

/-- Weighted classification error $\epsilon = \sum_{i : h(x^i) \neq y^i} D(i)$ of a weak
hypothesis $h : \mathcal{X} \to \mathbb{R}$ under sample distribution $D$. -/
noncomputable def weightedLearnerError {ι 𝒳 : Type*} [Fintype ι] (D : ι → ℝ)
    (x : ι → 𝒳) (y : ι → ℝ) (h : 𝒳 → ℝ) : ℝ :=
  ∑ i ∈ Finset.univ.filter (fun i ↦ h (x i) ≠ y i), D i

/-- Definitional expansion of `weightedLearnerError`. -/
theorem weightedLearnerError_def {ι 𝒳 : Type*} [Fintype ι] (D : ι → ℝ)
    (x : ι → 𝒳) (y : ι → ℝ) (h : 𝒳 → ℝ) :
    weightedLearnerError D x y h = ∑ i ∈ Finset.univ.filter (fun i ↦ h (x i) ≠ y i), D i := by
  rfl

/-- Whenever $D(i) \ge 0$ and $\sum_i D(i) = 1$, `weightedLearnerError D x y h` lies in
$[0, 1]$. -/
theorem weightedLearnerError_mem_Icc {ι 𝒳 : Type*} [Fintype ι] {D : ι → ℝ}
    (hD_nonneg : ∀ i, 0 ≤ D i) (hD_sum : ∑ i, D i = 1) (x : ι → 𝒳) (y : ι → ℝ)
    (h : 𝒳 → ℝ) :
    weightedLearnerError D x y h ∈ Set.Icc (0 : ℝ) 1 := by
  rw [weightedLearnerError_def]
  refine ⟨Finset.sum_nonneg fun i _ ↦ hD_nonneg i, ?_⟩
  exact (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
    (fun i _ _ ↦ hD_nonneg i)).trans hD_sum.le

/-- Weak-learner step weight $\theta = \frac{1}{2}\log\left(\frac{1 - \epsilon}{\epsilon}\right)$
in `AdaBoost.\alpha`. -/
noncomputable def adaBoostStepWeight (ε : ℝ) : ℝ :=
  (1 / 2 : ℝ) * Real.log ((1 - ε) / ε)

/-- Definitional expansion of `adaBoostStepWeight`. -/
theorem adaBoostStepWeight_def (ε : ℝ) :
    adaBoostStepWeight ε = (1 / 2 : ℝ) * Real.log ((1 - ε) / ε) := by
  rfl

/-- For weak-learner error $\epsilon \in (0, 1/2)$, `adaBoostStepWeight ε` is strictly positive. -/
theorem adaBoostStepWeight_pos {ε : ℝ} (hε0 : 0 < ε) (hε : ε < 1 / 2) :
    0 < adaBoostStepWeight ε := by
  rw [adaBoostStepWeight_def]
  have h1 : 1 < (1 - ε) / ε := by
    rw [one_lt_div hε0]
    linarith
  exact mul_pos (by norm_num) (Real.log_pos h1)

/-- Recursive $T$-round additive ensemble classifier $H_T : \mathcal{X} \to \mathbb{R}$ produced by
`AdaBoost.\alpha` from training sample $(x, y)$ and weak-learning procedure `weakLearn`. -/
noncomputable def adaBoostAlphaEnsemble {ι 𝒳 : Type*} [Fintype ι] (α : ℝ≥0∞)
    (x : ι → 𝒳) (y : ι → ℝ) (weakLearn : (ι → ℝ) → (𝒳 → ℝ)) : ℕ → 𝒳 → ℝ
  | 0 => fun _ ↦ 0
  | T + 1 =>
    let HPrev := adaBoostAlphaEnsemble α x y weakLearn T
    let D := adaBoostAlphaWeights α x y HPrev
    let h := weakLearn D
    let ε := weightedLearnerError D x y h
    let θ := adaBoostStepWeight ε
    fun z ↦ HPrev z + θ * h z

/-- At round $T = 0$, `adaBoostAlphaEnsemble` initializes to $H_0 = 0$. -/
@[simp, grind =]
theorem adaBoostAlphaEnsemble_zero {ι 𝒳 : Type*} [Fintype ι] (α : ℝ≥0∞)
    (x : ι → 𝒳) (y : ι → ℝ) (weakLearn : (ι → ℝ) → (𝒳 → ℝ)) :
    adaBoostAlphaEnsemble α x y weakLearn 0 = 0 := by
  rfl

/-- Recursive update step $H_{T+1}(z) = H_T(z) + \theta_{T+1} h_{T+1}(z)$ of
`adaBoostAlphaEnsemble`. -/
theorem adaBoostAlphaEnsemble_succ {ι 𝒳 : Type*} [Fintype ι] (α : ℝ≥0∞)
    (x : ι → 𝒳) (y : ι → ℝ) (weakLearn : (ι → ℝ) → (𝒳 → ℝ)) (T : ℕ) (z : 𝒳) :
    adaBoostAlphaEnsemble α x y weakLearn (T + 1) z =
      adaBoostAlphaEnsemble α x y weakLearn T z +
        adaBoostStepWeight
          (weightedLearnerError
            (adaBoostAlphaWeights α x y (adaBoostAlphaEnsemble α x y weakLearn T)) x y
            (weakLearn (adaBoostAlphaWeights α x y (adaBoostAlphaEnsemble α x y weakLearn T)))) *
          weakLearn (adaBoostAlphaWeights α x y (adaBoostAlphaEnsemble α x y weakLearn T)) z := by
  rfl

/-- Closed-form sum representation $H_T(z) = \sum_{t=0}^{T-1} \theta_{t+1} h_{t+1}(z)$ of the
$T$-round `AdaBoost.\alpha` ensemble. -/
theorem adaBoostAlphaEnsemble_eq_sum {ι 𝒳 : Type*} [Fintype ι] (α : ℝ≥0∞)
    (x : ι → 𝒳) (y : ι → ℝ) (weakLearn : (ι → ℝ) → (𝒳 → ℝ)) (T : ℕ) (z : 𝒳) :
    adaBoostAlphaEnsemble α x y weakLearn T z =
      ∑ t ∈ Finset.range T,
        adaBoostStepWeight
          (weightedLearnerError
            (adaBoostAlphaWeights α x y (adaBoostAlphaEnsemble α x y weakLearn t)) x y
            (weakLearn (adaBoostAlphaWeights α x y (adaBoostAlphaEnsemble α x y weakLearn t)))) *
          weakLearn (adaBoostAlphaWeights α x y (adaBoostAlphaEnsemble α x y weakLearn t)) z := by
  induction T with
  | zero => simp
  | succ T ih =>
    rw [Finset.sum_range_succ, ← ih, adaBoostAlphaEnsemble_succ]

/-- Final hard binary classifier $\overline{H}(z) = \mathrm{sign}(H_T(z))$ returned after $T$
rounds of `AdaBoost.\alpha`. -/
noncomputable def adaBoostAlphaHardClassifier {ι 𝒳 : Type*} [Fintype ι] (α : ℝ≥0∞)
    (x : ι → 𝒳) (y : ι → ℝ) (weakLearn : (ι → ℝ) → (𝒳 → ℝ)) (T : ℕ) (z : 𝒳) : ℝ :=
  hardDecision (adaBoostAlphaEnsemble α x y weakLearn T z)

/-- Definitional expansion of `adaBoostAlphaHardClassifier`. -/
theorem adaBoostAlphaHardClassifier_def {ι 𝒳 : Type*} [Fintype ι] (α : ℝ≥0∞)
    (x : ι → 𝒳) (y : ι → ℝ) (weakLearn : (ι → ℝ) → (𝒳 → ℝ)) (T : ℕ) (z : 𝒳) :
    adaBoostAlphaHardClassifier α x y weakLearn T z =
      hardDecision (adaBoostAlphaEnsemble α x y weakLearn T z) := by
  rfl

/-- `adaBoostAlphaHardClassifier` always outputs a valid binary label in $\{-1, +1\}$. -/
@[simp]
theorem isBinaryLabel_adaBoostAlphaHardClassifier {ι 𝒳 : Type*} [Fintype ι] (α : ℝ≥0∞)
    (x : ι → 𝒳) (y : ι → ℝ) (weakLearn : (ι → ℝ) → (𝒳 → ℝ)) (T : ℕ) (z : 𝒳) :
    isBinaryLabel (adaBoostAlphaHardClassifier α x y weakLearn T z) :=
  isBinaryLabel_hardDecision _

/-- Non-vacuity witness on a four-example labeled dataset with a threshold stump weak learner:
the initial `AdaBoost.\alpha` sample distribution has weighted error $1 / 4$, strictly positive
step weight $(1 / 2) \log 3$, and binary hard-classifier predictions. -/
theorem adaBoostAlpha_finFour_witness (α : ℝ≥0∞) :
    let x : Fin 4 → ℝ := fun i ↦ if i = 0 then -2 else if i = 1 then 0 else if i = 2 then 1 else 2
    let y : Fin 4 → ℝ := fun i ↦ if i.1 < 2 then -1 else 1
    let stump : ℝ → ℝ := fun z ↦ if (-1 : ℝ) ≤ z then 1 else -1
    let D₀ := adaBoostAlphaWeights α x y (adaBoostAlphaEnsemble α x y (fun _ ↦ stump) 0)
    (∀ i, isBinaryLabel (y i)) ∧
      weightedLearnerError D₀ x y stump = 1 / 4 ∧
      0 < adaBoostStepWeight (weightedLearnerError D₀ x y stump) ∧
      adaBoostAlphaHardClassifier α x y (fun _ ↦ stump) 1 (-2) = -1 ∧
      adaBoostAlphaHardClassifier α x y (fun _ ↦ stump) 1 2 = 1 := by
  intro x y stump D₀
  have hy : ∀ i, isBinaryLabel (y i) := by
    intro i
    fin_cases i <;> simp [y]
  have hD₀ : ∀ i, D₀ i = 4⁻¹ := by
    intro i
    simpa [D₀] using adaBoostAlphaWeights_zero α x y i
  have herr : weightedLearnerError D₀ x y stump = 1 / 4 := by
    rw [weightedLearnerError_def]
    have hfilt :
        Finset.univ.filter (fun i : Fin 4 ↦ stump (x i) ≠ y i) = {1} := by
      ext i
      fin_cases i <;> norm_num [x, y, stump]
    rw [hfilt, Finset.sum_singleton, hD₀ 1]
    norm_num
  have hstep : 0 < adaBoostStepWeight (weightedLearnerError D₀ x y stump) := by
    rw [herr]
    exact adaBoostStepWeight_pos (by norm_num) (by norm_num)
  have hneg2 : adaBoostAlphaHardClassifier α x y (fun _ ↦ stump) 1 (-2) = -1 := by
    rw [adaBoostAlphaHardClassifier_def, adaBoostAlphaEnsemble_succ, adaBoostAlphaEnsemble_zero]
    have hst : stump (-2) = -1 := by norm_num [stump]
    have hθ : 0 < adaBoostStepWeight (weightedLearnerError D₀ x y stump) := hstep
    change
      hardDecision (0 + adaBoostStepWeight (weightedLearnerError D₀ x y stump) * stump (-2)) = -1
    rw [hst, zero_add]
    exact hardDecision_neg (by linarith)
  have hpos2 : adaBoostAlphaHardClassifier α x y (fun _ ↦ stump) 1 2 = 1 := by
    rw [adaBoostAlphaHardClassifier_def, adaBoostAlphaEnsemble_succ, adaBoostAlphaEnsemble_zero]
    have hst : stump 2 = 1 := by norm_num [stump]
    have hθ : 0 < adaBoostStepWeight (weightedLearnerError D₀ x y stump) := hstep
    change
      hardDecision (0 + adaBoostStepWeight (weightedLearnerError D₀ x y stump) * stump 2) = 1
    rw [hst, zero_add]
    exact hardDecision_pos (by linarith)
  exact ⟨hy, herr, hstep, hneg2, hpos2⟩

end AdaBoostAlpha

end Papers.arxiv_2302_09114
