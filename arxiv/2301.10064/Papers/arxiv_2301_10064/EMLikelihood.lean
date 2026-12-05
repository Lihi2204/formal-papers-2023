module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Meilin Jiang, Seonjoo Lee, James O'Malley,
   Yaakov Stern, Zhigang Li, "A Novel Causal Mediation Analysis Approach for Zero-Inflated
   Mediators", arXiv:2301.10064 (v1), https://arxiv.org/abs/2301.10064. Original paper copyright
   (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Probability.Distributions.Gaussian.Real
public import Papers.arxiv_2301_10064.CausalMediation
public import Papers.arxiv_2301_10064.ZeroInflatedDistributions

import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Probability.ConditionalProbability

/-!
# EM Algorithm Log-Likelihood and ZILoN Likelihood Contributions

Formalizes Section 4.1, Section 4.2, Appendix A, and Appendix B of Jiang, Lee, O'Malley,
Stern, and Li (`arXiv:2301.10064 (v1)`) under standard Lean axioms:

1. **Complete-data log-likelihood and group decomposition** (Section 4.1, Appendix A.1, eq. (25)):
   `subjectCompleteLogLik`, `completeLogLik`, exponential recovery `exp_subjectCompleteLogLik`,
   and the partition `completeLogLik_eq_group_sum` into Group 1 (`R_i = 1`) and Group 2 (`R_i = 0`).
2. **Bayes E-step posterior and `Q(Θ | Θ⁰)` surrogate** (Section 4.1, Appendix A.2, eq. (26)):
   posterior weights `posteriorProbZero` and `posteriorProbOne`, discrete posterior probability
   measure `posteriorCMeasure`, measure-theoretic Bayes conditioning
   `cond_univ_priorJointCY_eq_posteriorCMeasure`, and the surrogate expansion
   `qSurrogate_eq_group_sum`.
3. **ZILoN log-likelihood contributions** (Section 4.2, Appendix B):
   outcome conditional density `outcomeCondDensity`, Group 1 (`r_i = 1`) log-likelihood
   `log_zilonGroup1Lik_eq`, Group 2 true-zero (`r_i = 0, c_i = 0`) log-likelihood
   `log_zilonGroup2TrueZeroLik_eq`, and Group 2 false-zero (`r_i = 0, c_i = 1`) integral
   representation `log_zilonGroup2FalseZeroLik_eq` and half-line extension
   `zilonGroup2FalseZeroLik_eq_Ioi_integral`.
-/

public section

namespace Papers.arxiv_2301_10064

open MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal NNReal

/-! ### 1. Complete-Data Log-Likelihood and Group Decomposition -/

/-- Single-subject complete-data log-likelihood contribution for latent indicator `c : Bool`. -/
noncomputable def subjectCompleteLogLik (Δ f₀ f₁ : ℝ) (c : Bool) : ℝ :=
  if c then Real.log (1 - Δ) + Real.log f₁ else Real.log Δ + Real.log f₀

/-- Definitional unfolding of `subjectCompleteLogLik`. -/
theorem subjectCompleteLogLik_def : subjectCompleteLogLik = fun Δ f₀ f₁ c ↦
    if c then Real.log (1 - Δ) + Real.log f₁ else Real.log Δ + Real.log f₀ := by rfl

/-- Evaluation of `subjectCompleteLogLik`. -/
@[simp] theorem subjectCompleteLogLik_apply (Δ f₀ f₁ : ℝ) (c : Bool) :
    subjectCompleteLogLik Δ f₀ f₁ c =
      if c then Real.log (1 - Δ) + Real.log f₁ else Real.log Δ + Real.log f₀ := by rfl

/-- Evaluation of `subjectCompleteLogLik` when `c = true` (`C_i = 1`). -/
theorem subjectCompleteLogLik_true (Δ f₀ f₁ : ℝ) :
    subjectCompleteLogLik Δ f₀ f₁ true = Real.log (1 - Δ) + Real.log f₁ := by rfl

/-- Evaluation of `subjectCompleteLogLik` when `c = false` (`C_i = 0`). -/
theorem subjectCompleteLogLik_false (Δ f₀ f₁ : ℝ) :
    subjectCompleteLogLik Δ f₀ f₁ false = Real.log Δ + Real.log f₀ := by rfl

/-- Complete-data log-likelihood summed across `N` independent subjects. -/
noncomputable def completeLogLik {N : ℕ} (Δ f₀ f₁ : Fin N → ℝ) (c : Fin N → Bool) : ℝ :=
  ∑ i, subjectCompleteLogLik (Δ i) (f₀ i) (f₁ i) (c i)

/-- Definitional unfolding of `completeLogLik`. -/
theorem completeLogLik_def {N : ℕ} : @completeLogLik N = fun Δ f₀ f₁ c ↦
    ∑ i, subjectCompleteLogLik (Δ i) (f₀ i) (f₁ i) (c i) := by rfl

/-- Evaluation of `completeLogLik`. -/
@[simp] theorem completeLogLik_apply {N : ℕ} (Δ f₀ f₁ : Fin N → ℝ) (c : Fin N → Bool) :
    completeLogLik Δ f₀ f₁ c = ∑ i, subjectCompleteLogLik (Δ i) (f₀ i) (f₁ i) (c i) := by rfl

/-- Exponential of `subjectCompleteLogLik` recovers the single-subject complete-data likelihood. -/
theorem exp_subjectCompleteLogLik {Δ f₀ f₁ : ℝ} (hΔ₀ : 0 < Δ) (hΔ₁ : Δ < 1)
    (hf₀ : 0 < f₀) (hf₁ : 0 < f₁) (c : Bool) :
    Real.exp (subjectCompleteLogLik Δ f₀ f₁ c) =
      (if c then 1 else Δ * f₀) * (if c then (1 - Δ) * f₁ else 1) := by
  cases c with
  | false =>
    simp only [subjectCompleteLogLik_false, Bool.false_eq_true, ↓reduceIte, mul_one]
    rw [Real.exp_add, Real.exp_log hΔ₀, Real.exp_log hf₀]
  | true =>
    simp only [subjectCompleteLogLik_true, ↓reduceIte, one_mul]
    rw [Real.exp_add, Real.exp_log (sub_pos.mpr hΔ₁), Real.exp_log hf₁]

/-- Exponential indicator-power form of `subjectCompleteLogLik`. -/
theorem exp_subjectCompleteLogLik_pow {Δ f₀ f₁ : ℝ} (hΔ₀ : 0 < Δ) (hΔ₁ : Δ < 1)
    (hf₀ : 0 < f₀) (hf₁ : 0 < f₁) (c : Bool) :
    Real.exp (subjectCompleteLogLik Δ f₀ f₁ c) =
      (Δ * f₀) ^ (if c then (0 : ℕ) else 1) * ((1 - Δ) * f₁) ^ (if c then 1 else 0) := by
  rw [exp_subjectCompleteLogLik hΔ₀ hΔ₁ hf₀ hf₁ c]; cases c <;> simp

/-- Logarithm of the product of single-subject likelihoods equals `completeLogLik`. -/
theorem log_prod_exp_subjectCompleteLogLik {N : ℕ} (Δ f₀ f₁ : Fin N → ℝ) (c : Fin N → Bool) :
    Real.log (∏ i, Real.exp (subjectCompleteLogLik (Δ i) (f₀ i) (f₁ i) (c i))) =
      completeLogLik Δ f₀ f₁ c := by
  rw [Real.log_prod (fun i _ ↦ (Real.exp_pos _).ne')]
  simp only [Real.log_exp, completeLogLik_apply]

/-- Decomposition of the complete-data log-likelihood into Group 1 (`R_i = 1`, where `C_i = 1`
is observed) and Group 2 (`R_i = 0`, where `C_i` is latent). -/
theorem completeLogLik_eq_group_sum {N : ℕ} (Δ f₀ f₁ : Fin N → ℝ)
    (r c : Fin N → Bool) (hc : ∀ i, r i = true → c i = true) :
    completeLogLik Δ f₀ f₁ c =
      (∑ i ∈ Finset.univ.filter (fun i ↦ r i = true),
        (Real.log (1 - Δ i) + Real.log (f₁ i))) +
      (∑ i ∈ Finset.univ.filter (fun i ↦ r i = false),
        (if c i then Real.log (1 - Δ i) + Real.log (f₁ i)
         else Real.log (Δ i) + Real.log (f₀ i))) := by
  have hpart := (Finset.sum_filter_add_sum_filter_not Finset.univ (fun i ↦ r i = true)
    (fun i ↦ subjectCompleteLogLik (Δ i) (f₀ i) (f₁ i) (c i))).symm
  rw [completeLogLik_apply, hpart]
  refine congrArg₂ HAdd.hAdd (Finset.sum_congr rfl fun i hi ↦ ?_) ?_
  · rw [hc i (Finset.mem_filter.mp hi).2, subjectCompleteLogLik_true]
  · have hfilt : Finset.univ.filter (fun i ↦ ¬(r i = true)) =
        Finset.univ.filter (fun i ↦ r i = false) := by ext i; simp [Bool.not_eq_true]
    rw [hfilt]
    exact Finset.sum_congr rfl fun i _ ↦ subjectCompleteLogLik_apply (Δ i) (f₀ i) (f₁ i) (c i)

/-! ### 2. Bayes E-Step Posterior and `Q(Θ | Θ⁰)` Surrogate -/

/-- Posterior probability `τ_{i0}(Θ⁰) = P(C_i = 0 | y_i, m_i^* = 0, r_i = 0, x_i, Θ⁰)`
for a Group 2 subject. -/
noncomputable def posteriorProbZero (Δ₀ L₀ L₁ : ℝ) : ℝ :=
  (Δ₀ * L₀) / (Δ₀ * L₀ + (1 - Δ₀) * L₁)

/-- Definitional unfolding of `posteriorProbZero`. -/
theorem posteriorProbZero_def : posteriorProbZero = fun Δ₀ L₀ L₁ ↦
    (Δ₀ * L₀) / (Δ₀ * L₀ + (1 - Δ₀) * L₁) := by rfl

/-- Evaluation of `posteriorProbZero`. -/
@[simp] theorem posteriorProbZero_apply (Δ₀ L₀ L₁ : ℝ) :
    posteriorProbZero Δ₀ L₀ L₁ = (Δ₀ * L₀) / (Δ₀ * L₀ + (1 - Δ₀) * L₁) := by rfl

/-- Posterior probability `τ_{i1}(Θ⁰) = 1 - τ_{i0}(Θ⁰)` for a Group 2 subject. -/
noncomputable def posteriorProbOne (Δ₀ L₀ L₁ : ℝ) : ℝ :=
  1 - posteriorProbZero Δ₀ L₀ L₁

/-- Definitional unfolding of `posteriorProbOne`. -/
theorem posteriorProbOne_def : posteriorProbOne = fun Δ₀ L₀ L₁ ↦
    1 - posteriorProbZero Δ₀ L₀ L₁ := by rfl

/-- Evaluation of `posteriorProbOne`. -/
@[simp] theorem posteriorProbOne_apply (Δ₀ L₀ L₁ : ℝ) :
    posteriorProbOne Δ₀ L₀ L₁ = 1 - posteriorProbZero Δ₀ L₀ L₁ := by rfl

private lemma posterior_denom_pos {Δ₀ L₀ L₁ : ℝ} (hΔ₀ : 0 < Δ₀) (hΔ₁ : Δ₀ < 1)
    (hL₀ : 0 < L₀) (hL₁ : 0 < L₁) :
    0 < Δ₀ * L₀ + (1 - Δ₀) * L₁ :=
  add_pos (mul_pos hΔ₀ hL₀) (mul_pos (sub_pos.mpr hΔ₁) hL₁)

/-- Strict positivity of `posteriorProbZero` for `Δ₀ ∈ (0, 1)` and `L₀, L₁ > 0`. -/
theorem posteriorProbZero_pos {Δ₀ L₀ L₁ : ℝ} (hΔ₀ : 0 < Δ₀) (hΔ₁ : Δ₀ < 1)
    (hL₀ : 0 < L₀) (hL₁ : 0 < L₁) :
    0 < posteriorProbZero Δ₀ L₀ L₁ :=
  div_pos (mul_pos hΔ₀ hL₀) (posterior_denom_pos hΔ₀ hΔ₁ hL₀ hL₁)

/-- Strict upper bound `posteriorProbZero < 1` for `Δ₀ ∈ (0, 1)` and `L₀, L₁ > 0`. -/
theorem posteriorProbZero_lt_one {Δ₀ L₀ L₁ : ℝ} (hΔ₀ : 0 < Δ₀) (hΔ₁ : Δ₀ < 1)
    (hL₀ : 0 < L₀) (hL₁ : 0 < L₁) :
    posteriorProbZero Δ₀ L₀ L₁ < 1 := by
  rw [posteriorProbZero_apply, div_lt_one (posterior_denom_pos hΔ₀ hΔ₁ hL₀ hL₁)]
  exact lt_add_of_pos_right _ (mul_pos (sub_pos.mpr hΔ₁) hL₁)

/-- Rational form of `posteriorProbOne`: `((1 - Δ₀) * L₁) / (Δ₀ * L₀ + (1 - Δ₀) * L₁)`. -/
theorem posteriorProbOne_eq_div {Δ₀ L₀ L₁ : ℝ} (hΔ₀ : 0 < Δ₀) (hΔ₁ : Δ₀ < 1)
    (hL₀ : 0 < L₀) (hL₁ : 0 < L₁) :
    posteriorProbOne Δ₀ L₀ L₁ = ((1 - Δ₀) * L₁) / (Δ₀ * L₀ + (1 - Δ₀) * L₁) := by
  have hden : Δ₀ * L₀ + (1 - Δ₀) * L₁ ≠ 0 := (posterior_denom_pos hΔ₀ hΔ₁ hL₀ hL₁).ne'
  rw [posteriorProbOne_apply, posteriorProbZero_apply]; field_simp; ring

/-- Strict positivity of `posteriorProbOne` for `Δ₀ ∈ (0, 1)` and `L₀, L₁ > 0`. -/
theorem posteriorProbOne_pos {Δ₀ L₀ L₁ : ℝ} (hΔ₀ : 0 < Δ₀) (hΔ₁ : Δ₀ < 1)
    (hL₀ : 0 < L₀) (hL₁ : 0 < L₁) :
    0 < posteriorProbOne Δ₀ L₀ L₁ :=
  sub_pos.mpr (posteriorProbZero_lt_one hΔ₀ hΔ₁ hL₀ hL₁)

/-- Strict upper bound `posteriorProbOne < 1` for `Δ₀ ∈ (0, 1)` and `L₀, L₁ > 0`. -/
theorem posteriorProbOne_lt_one {Δ₀ L₀ L₁ : ℝ} (hΔ₀ : 0 < Δ₀) (hΔ₁ : Δ₀ < 1)
    (hL₀ : 0 < L₀) (hL₁ : 0 < L₁) :
    posteriorProbOne Δ₀ L₀ L₁ < 1 :=
  sub_lt_self 1 (posteriorProbZero_pos hΔ₀ hΔ₁ hL₀ hL₁)

/-- Log-likelihood exponential form of `τ_{i0}(Θ⁰)`. -/
theorem posteriorProbZero_of_logLik (Δ₀ ℓ₀ ℓ₁ : ℝ) :
    posteriorProbZero Δ₀ (Real.exp ℓ₀) (Real.exp ℓ₁) =
      (Δ₀ * Real.exp ℓ₀) / (Δ₀ * Real.exp ℓ₀ + (1 - Δ₀) * Real.exp ℓ₁) := by rfl

/-- Conditional distribution of latent `C_i : Bool` given Group 2 observation `(y_i, 0, 0, x_i)`
at parameter `Θ⁰`. -/
noncomputable def posteriorCMeasure (Δ₀ L₀ L₁ : ℝ) : Measure Bool :=
  ENNReal.ofReal (posteriorProbZero Δ₀ L₀ L₁) • Measure.dirac false +
    ENNReal.ofReal (1 - posteriorProbZero Δ₀ L₀ L₁) • Measure.dirac true

/-- Definitional unfolding of `posteriorCMeasure`. -/
theorem posteriorCMeasure_def : posteriorCMeasure = fun Δ₀ L₀ L₁ ↦
    ENNReal.ofReal (posteriorProbZero Δ₀ L₀ L₁) • Measure.dirac false +
      ENNReal.ofReal (1 - posteriorProbZero Δ₀ L₀ L₁) • Measure.dirac true := by rfl

/-- Evaluation of `posteriorCMeasure` on a set of Booleans. -/
@[simp] theorem posteriorCMeasure_apply (Δ₀ L₀ L₁ : ℝ) (s : Set Bool) :
    posteriorCMeasure Δ₀ L₀ L₁ s =
      ENNReal.ofReal (posteriorProbZero Δ₀ L₀ L₁) * s.indicator 1 false +
        ENNReal.ofReal (1 - posteriorProbZero Δ₀ L₀ L₁) * s.indicator 1 true := by
  simp [posteriorCMeasure]

/-- `posteriorCMeasure Δ₀ L₀ L₁` is a probability measure whenever `Δ₀ ∈ (0, 1)` and `L₀, L₁ > 0`.
-/
theorem isProbabilityMeasure_posteriorCMeasure {Δ₀ L₀ L₁ : ℝ} (hΔ₀ : 0 < Δ₀) (hΔ₁ : Δ₀ < 1)
    (hL₀ : 0 < L₀) (hL₁ : 0 < L₁) :
    IsProbabilityMeasure (posteriorCMeasure Δ₀ L₀ L₁) where
  measure_univ := by
    have hp₀ : 0 ≤ posteriorProbZero Δ₀ L₀ L₁ := (posteriorProbZero_pos hΔ₀ hΔ₁ hL₀ hL₁).le
    have hp₁ : 0 ≤ 1 - posteriorProbZero Δ₀ L₀ L₁ := (posteriorProbOne_pos hΔ₀ hΔ₁ hL₀ hL₁).le
    simp only [posteriorCMeasure_apply, indicator_univ, Pi.one_apply, mul_one]
    rw [← ENNReal.ofReal_add hp₀ hp₁, add_sub_cancel, ENNReal.ofReal_one]

/-- Prior Bernoulli measure on latent `C_i : Bool` with `P(C_i = 0) = Δ₀` and `P(C_i = 1) = 1 - Δ₀`.
-/
noncomputable def priorCMeasure (Δ₀ : ℝ) : Measure Bool :=
  ENNReal.ofReal Δ₀ • Measure.dirac false + ENNReal.ofReal (1 - Δ₀) • Measure.dirac true

/-- Definitional unfolding of `priorCMeasure`. -/
theorem priorCMeasure_def : priorCMeasure = fun Δ₀ ↦
    ENNReal.ofReal Δ₀ • Measure.dirac false + ENNReal.ofReal (1 - Δ₀) • Measure.dirac true := by rfl

/-- Evaluation of `priorCMeasure` on a set of Booleans. -/
@[simp] theorem priorCMeasure_apply (Δ₀ : ℝ) (s : Set Bool) :
    priorCMeasure Δ₀ s =
      ENNReal.ofReal Δ₀ * s.indicator 1 false + ENNReal.ofReal (1 - Δ₀) * s.indicator 1 true := by
  simp [priorCMeasure]

/-- Conditional likelihood weight `L_c = f(y_i, m_i^* = 0, r_i = 0 | c, x_i, Θ⁰)` on `Bool`. -/
def obsLikGivenC (L₀ L₁ : ℝ) (c : Bool) : ℝ :=
  if c then L₁ else L₀

/-- Definitional unfolding of `obsLikGivenC`. -/
theorem obsLikGivenC_def : obsLikGivenC = fun L₀ L₁ c ↦ if c then L₁ else L₀ := by rfl

/-- Evaluation of `obsLikGivenC`. -/
@[simp] theorem obsLikGivenC_apply (L₀ L₁ : ℝ) (c : Bool) :
    obsLikGivenC L₀ L₁ c = if c then L₁ else L₀ := by rfl

/-- Joint prior-likelihood measure `f(y_i, m_i^* = 0, r_i = 0, c | x_i, Θ⁰)` on `Bool`. -/
noncomputable def priorJointC (Δ₀ L₀ L₁ : ℝ) : Measure Bool :=
  (priorCMeasure Δ₀).withDensity (fun c ↦ ENNReal.ofReal (obsLikGivenC L₀ L₁ c))

/-- Definitional unfolding of `priorJointC`. -/
theorem priorJointC_def : priorJointC = fun Δ₀ L₀ L₁ ↦
    (priorCMeasure Δ₀).withDensity (fun c ↦ ENNReal.ofReal (obsLikGivenC L₀ L₁ c)) := by rfl

private lemma priorJointC_singleton_false {Δ₀ L₀ L₁ : ℝ} (hΔ₀ : 0 ≤ Δ₀) :
    priorJointC Δ₀ L₀ L₁ {false} = ENNReal.ofReal (Δ₀ * L₀) := by
  rw [priorJointC_def, withDensity_apply _ (measurableSet_singleton false),
    ← lintegral_indicator (measurableSet_singleton false)]
  have hind : ({false} : Set Bool).indicator (fun c ↦ ENNReal.ofReal (obsLikGivenC L₀ L₁ c)) =
      ({false} : Set Bool).indicator (fun _ ↦ ENNReal.ofReal L₀) := by
    ext c; cases c <;> simp [obsLikGivenC_apply]
  rw [hind, lintegral_indicator_const (measurableSet_singleton false), priorCMeasure_apply]
  simp only [Set.mem_singleton_iff, Bool.true_eq_false, not_false_eq_true, indicator_of_mem,
    indicator_of_notMem, Pi.one_apply, mul_one, mul_zero, add_zero]
  rw [mul_comm, ← ENNReal.ofReal_mul hΔ₀]

private lemma priorJointC_singleton_true {Δ₀ L₀ L₁ : ℝ} (hΔ₁ : Δ₀ ≤ 1) :
    priorJointC Δ₀ L₀ L₁ {true} = ENNReal.ofReal ((1 - Δ₀) * L₁) := by
  rw [priorJointC_def, withDensity_apply _ (measurableSet_singleton true),
    ← lintegral_indicator (measurableSet_singleton true)]
  have hind : ({true} : Set Bool).indicator (fun c ↦ ENNReal.ofReal (obsLikGivenC L₀ L₁ c)) =
      ({true} : Set Bool).indicator (fun _ ↦ ENNReal.ofReal L₁) := by
    ext c; cases c <;> simp [obsLikGivenC_apply]
  rw [hind, lintegral_indicator_const (measurableSet_singleton true), priorCMeasure_apply]
  simp only [Set.mem_singleton_iff, Bool.false_eq_true, not_false_eq_true, indicator_of_notMem,
    indicator_of_mem, Pi.one_apply, mul_zero, mul_one, zero_add]
  rw [mul_comm, ← ENNReal.ofReal_mul (sub_nonneg.mpr hΔ₁)]

private lemma priorJointC_univ {Δ₀ L₀ L₁ : ℝ} (hΔ₀ : 0 ≤ Δ₀) (hΔ₁ : Δ₀ ≤ 1)
    (hL₀ : 0 ≤ L₀) (hL₁ : 0 ≤ L₁) :
    priorJointC Δ₀ L₀ L₁ Set.univ = ENNReal.ofReal (Δ₀ * L₀ + (1 - Δ₀) * L₁) := by
  have huniv : (Set.univ : Set Bool) = {false} ∪ {true} := by ext c; cases c <;> simp
  rw [huniv, measure_union (by simp) (measurableSet_singleton true),
    priorJointC_singleton_false hΔ₀, priorJointC_singleton_true hΔ₁,
    ← ENNReal.ofReal_add (mul_nonneg hΔ₀ hL₀) (mul_nonneg (sub_nonneg.mpr hΔ₁) hL₁)]

/-- Measure-theoretic Bayes theorem for the E-step posterior: conditioning the joint
prior-likelihood measure `priorJointC Δ₀ L₀ L₁` on the observed event `Set.univ` recovers
`posteriorCMeasure Δ₀ L₀ L₁`. -/
theorem cond_univ_priorJointCY_eq_posteriorCMeasure {Δ₀ L₀ L₁ : ℝ} (hΔ₀ : 0 < Δ₀) (hΔ₁ : Δ₀ < 1)
    (hL₀ : 0 < L₀) (hL₁ : 0 < L₁) :
    (priorJointC Δ₀ L₀ L₁)[|Set.univ] = posteriorCMeasure Δ₀ L₀ L₁ := by
  have hden_pos := posterior_denom_pos hΔ₀ hΔ₁ hL₀ hL₁
  refine Measure.ext_of_singleton fun c ↦ ?_
  rw [cond_apply MeasurableSet.univ, Set.univ_inter, priorJointC_univ hΔ₀.le hΔ₁.le hL₀.le hL₁.le,
    ← ENNReal.ofReal_inv_of_pos hden_pos]
  cases c with
  | false =>
    rw [priorJointC_singleton_false hΔ₀.le,
      ← ENNReal.ofReal_mul (inv_nonneg.mpr hden_pos.le), inv_mul_eq_div]
    simp [posteriorCMeasure_apply, posteriorProbZero_apply]
  | true =>
    rw [priorJointC_singleton_true hΔ₁.le,
      ← ENNReal.ofReal_mul (inv_nonneg.mpr hden_pos.le), inv_mul_eq_div,
      ← posteriorProbOne_eq_div hΔ₀ hΔ₁ hL₀ hL₁, posteriorProbOne_apply]
    simp [posteriorCMeasure_apply]

/-- Expectation of any real-valued function under `posteriorCMeasure Δ₀ L₀ L₁`. -/
theorem integral_posteriorCMeasure {Δ₀ L₀ L₁ : ℝ} (hΔ₀ : 0 < Δ₀) (hΔ₁ : Δ₀ < 1)
    (hL₀ : 0 < L₀) (hL₁ : 0 < L₁) (g : Bool → ℝ) :
    ∫ c, g c ∂posteriorCMeasure Δ₀ L₀ L₁ =
      posteriorProbZero Δ₀ L₀ L₁ * g false + posteriorProbOne Δ₀ L₀ L₁ * g true := by
  have hp₀ : 0 ≤ posteriorProbZero Δ₀ L₀ L₁ := (posteriorProbZero_pos hΔ₀ hΔ₁ hL₀ hL₁).le
  have hp₁ : 0 ≤ 1 - posteriorProbZero Δ₀ L₀ L₁ := (posteriorProbOne_pos hΔ₀ hΔ₁ hL₀ hL₁).le
  have hint_f : Integrable g (ENNReal.ofReal (posteriorProbZero Δ₀ L₀ L₁) • Measure.dirac false) :=
    (integrable_dirac (by simp)).smul_measure ENNReal.ofReal_ne_top
  have hint_t : Integrable g
      (ENNReal.ofReal (1 - posteriorProbZero Δ₀ L₀ L₁) • Measure.dirac true) :=
    (integrable_dirac (by simp)).smul_measure ENNReal.ofReal_ne_top
  rw [posteriorCMeasure_def, integral_add_measure hint_f hint_t, integral_smul_measure,
    integral_smul_measure, integral_dirac, integral_dirac, smul_eq_mul, smul_eq_mul,
    ENNReal.toReal_ofReal hp₀, ENNReal.toReal_ofReal hp₁, posteriorProbOne_apply]

/-- Posterior expectation `τ_{i1}(Θ⁰) = E[1_{(C_i = 1)} | y_i, 0, 0, x_i, Θ⁰]` equals
`posteriorProbOne Δ₀ L₀ L₁`. -/
theorem integral_indicator_one_posteriorCMeasure {Δ₀ L₀ L₁ : ℝ} (hΔ₀ : 0 < Δ₀) (hΔ₁ : Δ₀ < 1)
    (hL₀ : 0 < L₀) (hL₁ : 0 < L₁) :
    ∫ c, (if c then (1 : ℝ) else 0) ∂posteriorCMeasure Δ₀ L₀ L₁ =
      posteriorProbOne Δ₀ L₀ L₁ := by
  rw [integral_posteriorCMeasure hΔ₀ hΔ₁ hL₀ hL₁]; simp

/-- Posterior expectation `τ_{i0}(Θ⁰) = E[1_{(C_i = 0)} | y_i, 0, 0, x_i, Θ⁰]` equals
`posteriorProbZero Δ₀ L₀ L₁`. -/
theorem integral_indicator_zero_posteriorCMeasure {Δ₀ L₀ L₁ : ℝ} (hΔ₀ : 0 < Δ₀) (hΔ₁ : Δ₀ < 1)
    (hL₀ : 0 < L₀) (hL₁ : 0 < L₁) :
    ∫ c, (if c then (0 : ℝ) else 1) ∂posteriorCMeasure Δ₀ L₀ L₁ =
      posteriorProbZero Δ₀ L₀ L₁ := by
  rw [integral_posteriorCMeasure hΔ₀ hΔ₁ hL₀ hL₁]; simp

/-- Product conditional distribution of latent indicators `c : Fin N → Bool` given observed
data and current parameter `Θ⁰`: degenerate at `true` on Group 1 (`r i = true`) and equal to
`posteriorCMeasure (Δ₀ i) (L₀ i) (L₁ i)` on Group 2 (`r i = false`). -/
noncomputable def posteriorProductMeasure {N : ℕ} (r : Fin N → Bool)
    (Δ₀ L₀ L₁ : Fin N → ℝ) : Measure (Fin N → Bool) :=
  Measure.pi (fun i ↦ if r i then Measure.dirac true else posteriorCMeasure (Δ₀ i) (L₀ i) (L₁ i))

/-- Definitional unfolding of `posteriorProductMeasure`. -/
theorem posteriorProductMeasure_def {N : ℕ} : @posteriorProductMeasure N = fun r Δ₀ L₀ L₁ ↦
    Measure.pi
      (fun i ↦ if r i then Measure.dirac true else posteriorCMeasure (Δ₀ i) (L₀ i) (L₁ i)) := by
  rfl

/-- EM surrogate objective `Q(Θ | Θ⁰) = E_{C | Y, M^*, R, X, Θ⁰}[ℓ(Θ)]`. -/
noncomputable def qSurrogate {N : ℕ} (Δ f₀ f₁ : Fin N → ℝ)
    (r : Fin N → Bool) (Δ₀ L₀ L₁ : Fin N → ℝ) : ℝ :=
  ∫ c, completeLogLik Δ f₀ f₁ c ∂posteriorProductMeasure r Δ₀ L₀ L₁

/-- Definitional unfolding of `qSurrogate`. -/
theorem qSurrogate_def {N : ℕ} : @qSurrogate N = fun Δ f₀ f₁ r Δ₀ L₀ L₁ ↦
    ∫ c, completeLogLik Δ f₀ f₁ c ∂posteriorProductMeasure r Δ₀ L₀ L₁ := by rfl

/-- Evaluation of `qSurrogate`. -/
@[simp] theorem qSurrogate_apply {N : ℕ} (Δ f₀ f₁ : Fin N → ℝ)
    (r : Fin N → Bool) (Δ₀ L₀ L₁ : Fin N → ℝ) :
    qSurrogate Δ f₀ f₁ r Δ₀ L₀ L₁ =
      ∫ c, completeLogLik Δ f₀ f₁ c ∂posteriorProductMeasure r Δ₀ L₀ L₁ := by rfl

/-- Closed-form group expansion of `Q(Θ | Θ⁰)` in the E-step. -/
theorem qSurrogate_eq_group_sum {N : ℕ} (Δ f₀ f₁ : Fin N → ℝ)
    (r : Fin N → Bool) (Δ₀ L₀ L₁ : Fin N → ℝ)
    (hΔ₀ : ∀ i, 0 < Δ₀ i) (hΔ₁ : ∀ i, Δ₀ i < 1)
    (hL₀ : ∀ i, 0 < L₀ i) (hL₁ : ∀ i, 0 < L₁ i) :
    qSurrogate Δ f₀ f₁ r Δ₀ L₀ L₁ =
      (∑ i ∈ Finset.univ.filter (fun i ↦ r i = true),
        (Real.log (1 - Δ i) + Real.log (f₁ i))) +
      (∑ i ∈ Finset.univ.filter (fun i ↦ r i = false),
        (posteriorProbZero (Δ₀ i) (L₀ i) (L₁ i) * (Real.log (Δ i) + Real.log (f₀ i)) +
         posteriorProbOne (Δ₀ i) (L₀ i) (L₁ i) * (Real.log (1 - Δ i) + Real.log (f₁ i)))) := by
  let μ : Fin N → Measure Bool :=
    fun i ↦ if r i then Measure.dirac true else posteriorCMeasure (Δ₀ i) (L₀ i) (L₁ i)
  have hprob : ∀ i, IsProbabilityMeasure (μ i) := fun i ↦ by
    dsimp only [μ]; split_ifs
    · infer_instance
    · exact isProbabilityMeasure_posteriorCMeasure (hΔ₀ i) (hΔ₁ i) (hL₀ i) (hL₁ i)
  have hint : ∀ i ∈ (Finset.univ : Finset (Fin N)),
      Integrable (fun c : Fin N → Bool ↦ subjectCompleteLogLik (Δ i) (f₀ i) (f₁ i) (c i))
        (Measure.pi μ) := fun _ _ ↦ Integrable.of_finite
  rw [qSurrogate_apply, posteriorProductMeasure_def]
  change ∫ c, ∑ i, subjectCompleteLogLik (Δ i) (f₀ i) (f₁ i) (c i) ∂Measure.pi μ = _
  have hpart := (Finset.sum_filter_add_sum_filter_not Finset.univ (fun i ↦ r i = true)
    (fun i ↦ ∫ c, subjectCompleteLogLik (Δ i) (f₀ i) (f₁ i) (c i) ∂Measure.pi μ)).symm
  rw [integral_finsetSum Finset.univ hint, hpart]
  have hfilt : Finset.univ.filter (fun i ↦ ¬(r i = true)) =
      Finset.univ.filter (fun i ↦ r i = false) := by ext i; simp [Bool.not_eq_true]
  rw [hfilt]
  have heval : ∀ i, ∫ c, subjectCompleteLogLik (Δ i) (f₀ i) (f₁ i) (c i) ∂Measure.pi μ =
      ∫ b, subjectCompleteLogLik (Δ i) (f₀ i) (f₁ i) b ∂μ i := fun i ↦ by
    rw [← (measurePreserving_eval μ i).map_eq,
      integral_map_of_stronglyMeasurable (measurable_pi_apply (X := fun _ : Fin N ↦ Bool) i)
        (Measurable.stronglyMeasurable (measurable_of_finite _))]
  refine congrArg₂ HAdd.hAdd (Finset.sum_congr rfl fun i hi ↦ ?_)
    (Finset.sum_congr rfl fun i hi ↦ ?_)
  · have hμi : μ i = Measure.dirac true := by simp [μ, (Finset.mem_filter.mp hi).2]
    rw [heval i, hμi, integral_dirac, subjectCompleteLogLik_true]
  · have hμi : μ i = posteriorCMeasure (Δ₀ i) (L₀ i) (L₁ i) := by
      simp [μ, (Finset.mem_filter.mp hi).2]
    rw [heval i, hμi, integral_posteriorCMeasure (hΔ₀ i) (hΔ₁ i) (hL₀ i) (hL₁ i),
      subjectCompleteLogLik_false, subjectCompleteLogLik_true]

/-! ### 3. ZILoN Log-Likelihood Contributions -/

/-- Conditional normal density `f(y | X = x, M = m, C = d)` for the outcome model
`Y = β₀ + β₁ m + β₂ d + β₃ x + β₄ x d + β₅ x m + ε` with `ε ~ N(0, δ²)`. -/
noncomputable def outcomeCondDensity (β₀ β₁ β₂ β₃ β₄ β₅ δ x m d y : ℝ) : ℝ :=
  ProbabilityTheory.gaussianPDFReal
    (outcomeLinearPredictor β₀ β₁ β₂ β₃ β₄ β₅ x m d) (⟨δ ^ 2, sq_nonneg δ⟩ : ℝ≥0) y

/-- Definitional unfolding of `outcomeCondDensity`. -/
theorem outcomeCondDensity_def : outcomeCondDensity = fun β₀ β₁ β₂ β₃ β₄ β₅ δ x m d y ↦
    ProbabilityTheory.gaussianPDFReal
      (outcomeLinearPredictor β₀ β₁ β₂ β₃ β₄ β₅ x m d) (⟨δ ^ 2, sq_nonneg δ⟩ : ℝ≥0) y := by rfl

/-- Evaluation of `outcomeCondDensity`. -/
@[simp] theorem outcomeCondDensity_apply (β₀ β₁ β₂ β₃ β₄ β₅ δ x m d y : ℝ) :
    outcomeCondDensity β₀ β₁ β₂ β₃ β₄ β₅ δ x m d y =
      ProbabilityTheory.gaussianPDFReal
        (outcomeLinearPredictor β₀ β₁ β₂ β₃ β₄ β₅ x m d) (⟨δ ^ 2, sq_nonneg δ⟩ : ℝ≥0) y := by rfl

private lemma outcomeCondDensity_eq_of_pos (β₀ β₁ β₂ β₃ β₄ β₅ : ℝ) {δ : ℝ} (hδ : 0 < δ)
    (x m d y : ℝ) :
    outcomeCondDensity β₀ β₁ β₂ β₃ β₄ β₅ δ x m d y =
      (√(2 * Real.pi) * δ)⁻¹ *
        Real.exp (-(y - outcomeLinearPredictor β₀ β₁ β₂ β₃ β₄ β₅ x m d) ^ 2 / (2 * δ ^ 2)) := by
  let v : ℝ≥0 := ⟨δ ^ 2, sq_nonneg δ⟩
  have hpdf := congrFun (ProbabilityTheory.gaussianPDFReal_def
    (outcomeLinearPredictor β₀ β₁ β₂ β₃ β₄ β₅ x m d) v) y
  have hsqrt : √(2 * Real.pi * δ ^ 2) = √(2 * Real.pi) * δ := by
    rw [Real.sqrt_mul (by positivity), Real.sqrt_sq hδ.le]
  rw [outcomeCondDensity_apply]
  change ProbabilityTheory.gaussianPDFReal _ v y = _
  rw [hpdf, show (v : ℝ) = δ ^ 2 from rfl, hsqrt]

private lemma outcomeCondDensity_pos (β₀ β₁ β₂ β₃ β₄ β₅ : ℝ) {δ : ℝ} (hδ : 0 < δ)
    (x m d y : ℝ) :
    0 < outcomeCondDensity β₀ β₁ β₂ β₃ β₄ β₅ δ x m d y := by
  rw [outcomeCondDensity_eq_of_pos β₀ β₁ β₂ β₃ β₄ β₅ hδ x m d y]; positivity

private lemma outcomeCondDensity_le_inv (β₀ β₁ β₂ β₃ β₄ β₅ : ℝ) {δ : ℝ} (hδ : 0 < δ)
    (x m d y : ℝ) :
    outcomeCondDensity β₀ β₁ β₂ β₃ β₄ β₅ δ x m d y ≤ (√(2 * Real.pi) * δ)⁻¹ := by
  rw [outcomeCondDensity_eq_of_pos β₀ β₁ β₂ β₃ β₄ β₅ hδ x m d y]
  refine mul_le_of_le_one_right (by positivity) (Real.exp_le_one_iff.mpr ?_)
  exact div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg _)) (by positivity)

/-- Group 1 (`r_i = 1`, `m^* > 0`) conditional likelihood `f(y_i, m_i^*, r_i = 1 | x_i, c_i = 1)`
under a ZILoN mediator. -/
noncomputable def zilonGroup1Lik (β₀ β₁ β₂ β₃ β₄ β₅ δ μ σ B η x mStar y : ℝ) : ℝ :=
  outcomeCondDensity β₀ β₁ β₂ β₃ β₄ β₅ δ x mStar 1 y *
    (1 - falseZeroProb B η mStar) *
    TauCeti.Probability.logNormalPDFReal μ (⟨σ ^ 2, sq_nonneg σ⟩ : ℝ≥0) mStar

/-- Definitional unfolding of `zilonGroup1Lik`. -/
theorem zilonGroup1Lik_def : zilonGroup1Lik = fun β₀ β₁ β₂ β₃ β₄ β₅ δ μ σ B η x mStar y ↦
    outcomeCondDensity β₀ β₁ β₂ β₃ β₄ β₅ δ x mStar 1 y *
      (1 - falseZeroProb B η mStar) *
      TauCeti.Probability.logNormalPDFReal μ (⟨σ ^ 2, sq_nonneg σ⟩ : ℝ≥0) mStar := by rfl

/-- Evaluation of `zilonGroup1Lik`. -/
@[simp] theorem zilonGroup1Lik_apply (β₀ β₁ β₂ β₃ β₄ β₅ δ μ σ B η x mStar y : ℝ) :
    zilonGroup1Lik β₀ β₁ β₂ β₃ β₄ β₅ δ μ σ B η x mStar y =
      outcomeCondDensity β₀ β₁ β₂ β₃ β₄ β₅ δ x mStar 1 y *
        (1 - falseZeroProb B η mStar) *
        TauCeti.Probability.logNormalPDFReal μ (⟨σ ^ 2, sq_nonneg σ⟩ : ℝ≥0) mStar := by rfl

/-- Closed-form Group 1 log-likelihood formula `ℓ_{i1}^1` for ZILoN mediators. -/
noncomputable def zilonGroup1LogLikFormula (β₀ β₁ β₂ β₃ β₄ β₅ δ μ σ B η x mStar y : ℝ) : ℝ :=
  -Real.log δ -
    (y - β₀ - β₁ * mStar - β₂ - (β₃ + β₄) * x - β₅ * x * mStar) ^ 2 / (2 * δ ^ 2) +
    Real.log (1 - (if mStar ≤ B then 1 else 0) * Real.exp (-η ^ 2 * mStar)) -
    Real.log (mStar * σ) - (Real.log mStar - μ) ^ 2 / (2 * σ ^ 2) - Real.log (2 * Real.pi)

/-- Definitional unfolding of `zilonGroup1LogLikFormula`. -/
theorem zilonGroup1LogLikFormula_def :
    zilonGroup1LogLikFormula = fun β₀ β₁ β₂ β₃ β₄ β₅ δ μ σ B η x mStar y ↦
      -Real.log δ -
        (y - β₀ - β₁ * mStar - β₂ - (β₃ + β₄) * x - β₅ * x * mStar) ^ 2 / (2 * δ ^ 2) +
        Real.log (1 - (if mStar ≤ B then 1 else 0) * Real.exp (-η ^ 2 * mStar)) -
        Real.log (mStar * σ) - (Real.log mStar - μ) ^ 2 / (2 * σ ^ 2) -
        Real.log (2 * Real.pi) := by rfl

/-- Evaluation of `zilonGroup1LogLikFormula`. -/
@[simp] theorem zilonGroup1LogLikFormula_apply (β₀ β₁ β₂ β₃ β₄ β₅ δ μ σ B η x mStar y : ℝ) :
    zilonGroup1LogLikFormula β₀ β₁ β₂ β₃ β₄ β₅ δ μ σ B η x mStar y =
      -Real.log δ -
        (y - β₀ - β₁ * mStar - β₂ - (β₃ + β₄) * x - β₅ * x * mStar) ^ 2 / (2 * δ ^ 2) +
        Real.log (1 - (if mStar ≤ B then 1 else 0) * Real.exp (-η ^ 2 * mStar)) -
        Real.log (mStar * σ) - (Real.log mStar - μ) ^ 2 / (2 * σ ^ 2) -
        Real.log (2 * Real.pi) := by rfl

/-- Exact Group 1 log-likelihood identity `ℓ_{i1}^1` for ZILoN mediators. -/
theorem log_zilonGroup1Lik_eq (β₀ β₁ β₂ β₃ β₄ β₅ : ℝ) {δ μ σ B η x mStar y : ℝ}
    (hδ : 0 < δ) (hσ : 0 < σ) (hmStar : 0 < mStar) (hη : mStar ≤ B → η ≠ 0) :
    Real.log (zilonGroup1Lik β₀ β₁ β₂ β₃ β₄ β₅ δ μ σ B η x mStar y) =
      zilonGroup1LogLikFormula β₀ β₁ β₂ β₃ β₄ β₅ δ μ σ B η x mStar y := by
  have h1 := outcomeCondDensity_pos β₀ β₁ β₂ β₃ β₄ β₅ hδ x mStar 1 y
  have h2 := one_sub_falseZeroProb_pos hmStar hη
  have h3 : 0 < TauCeti.Probability.logNormalPDFReal μ (⟨σ ^ 2, sq_nonneg σ⟩ : ℝ≥0) mStar := by
    rw [logNormalPDFReal_sq_eq μ hσ hmStar]; positivity
  rw [zilonGroup1Lik_apply, Real.log_mul (mul_pos h1 h2).ne' h3.ne', Real.log_mul h1.ne' h2.ne']
  have hlog1 : Real.log (outcomeCondDensity β₀ β₁ β₂ β₃ β₄ β₅ δ x mStar 1 y) =
      -(1 / 2 : ℝ) * Real.log (2 * Real.pi) - Real.log δ -
        (y - β₀ - β₁ * mStar - β₂ - (β₃ + β₄) * x - β₅ * x * mStar) ^ 2 / (2 * δ ^ 2) := by
    rw [outcomeCondDensity_eq_of_pos β₀ β₁ β₂ β₃ β₄ β₅ hδ x mStar 1 y,
      Real.log_mul (by positivity) (Real.exp_pos _).ne',
      Real.log_inv, Real.log_mul (by positivity) hδ.ne', Real.log_sqrt (by positivity),
      Real.log_exp, outcomeLinearPredictor_apply]
    ring
  have hfz : falseZeroProb B η mStar =
      (if mStar ≤ B then 1 else 0) * Real.exp (-η ^ 2 * mStar) := by
    by_cases hmB : mStar ≤ B <;> simp [falseZeroProb_def, hmB]
  have hlog3 :
      Real.log (TauCeti.Probability.logNormalPDFReal μ (⟨σ ^ 2, sq_nonneg σ⟩ : ℝ≥0) mStar) =
        -Real.log (mStar * σ) - (1 / 2 : ℝ) * Real.log (2 * Real.pi) -
          (Real.log mStar - μ) ^ 2 / (2 * σ ^ 2) := by
    rw [logNormalPDFReal_sq_eq μ hσ hmStar, Real.log_mul (by positivity) (Real.exp_pos _).ne',
      Real.log_inv, Real.log_mul (by positivity) (by positivity), Real.log_sqrt (by positivity),
      Real.log_exp]
    ring
  rw [hlog1, hfz, hlog3, zilonGroup1LogLikFormula_apply]; ring

/-- Group 2 true-zero (`r_i = 0`, `c_i = 0`, `m^* = m = 0`) conditional likelihood
`f(y_i, m_i^* = 0, r_i = 0 | x_i, c_i = 0)`. -/
noncomputable def zilonGroup2TrueZeroLik (β₀ β₁ β₂ β₃ β₄ β₅ δ x y : ℝ) : ℝ :=
  outcomeCondDensity β₀ β₁ β₂ β₃ β₄ β₅ δ x 0 0 y

/-- Definitional unfolding of `zilonGroup2TrueZeroLik`. -/
theorem zilonGroup2TrueZeroLik_def :
    zilonGroup2TrueZeroLik = fun β₀ β₁ β₂ β₃ β₄ β₅ δ x y ↦
      outcomeCondDensity β₀ β₁ β₂ β₃ β₄ β₅ δ x 0 0 y := by rfl

/-- Evaluation of `zilonGroup2TrueZeroLik`. -/
@[simp] theorem zilonGroup2TrueZeroLik_apply (β₀ β₁ β₂ β₃ β₄ β₅ δ x y : ℝ) :
    zilonGroup2TrueZeroLik β₀ β₁ β₂ β₃ β₄ β₅ δ x y =
      outcomeCondDensity β₀ β₁ β₂ β₃ β₄ β₅ δ x 0 0 y := by rfl

/-- Closed-form Group 2 true-zero log-likelihood formula `ℓ_{i0}^2`. -/
noncomputable def zilonGroup2TrueZeroLogLikFormula (β₀ β₃ δ x y : ℝ) : ℝ :=
  -Real.log δ - (y - β₀ - β₃ * x) ^ 2 / (2 * δ ^ 2) - (1 / 2 : ℝ) * Real.log (2 * Real.pi)

/-- Definitional unfolding of `zilonGroup2TrueZeroLogLikFormula`. -/
theorem zilonGroup2TrueZeroLogLikFormula_def :
    zilonGroup2TrueZeroLogLikFormula = fun β₀ β₃ δ x y ↦
      -Real.log δ - (y - β₀ - β₃ * x) ^ 2 / (2 * δ ^ 2) - (1 / 2 : ℝ) * Real.log (2 * Real.pi) := by
  rfl

/-- Evaluation of `zilonGroup2TrueZeroLogLikFormula`. -/
@[simp] theorem zilonGroup2TrueZeroLogLikFormula_apply (β₀ β₃ δ x y : ℝ) :
    zilonGroup2TrueZeroLogLikFormula β₀ β₃ δ x y =
      -Real.log δ - (y - β₀ - β₃ * x) ^ 2 / (2 * δ ^ 2) - (1 / 2 : ℝ) * Real.log (2 * Real.pi) := by
  rfl

/-- Exact Group 2 true-zero log-likelihood identity `ℓ_{i0}^2`. -/
theorem log_zilonGroup2TrueZeroLik_eq (β₀ β₁ β₂ β₃ β₄ β₅ : ℝ) {δ x y : ℝ} (hδ : 0 < δ) :
    Real.log (zilonGroup2TrueZeroLik β₀ β₁ β₂ β₃ β₄ β₅ δ x y) =
      zilonGroup2TrueZeroLogLikFormula β₀ β₃ δ x y := by
  rw [zilonGroup2TrueZeroLik_apply, outcomeCondDensity_eq_of_pos β₀ β₁ β₂ β₃ β₄ β₅ hδ x 0 0 y,
    Real.log_mul (by positivity) (Real.exp_pos _).ne',
    Real.log_inv, Real.log_mul (by positivity) hδ.ne', Real.log_sqrt (by positivity),
    Real.log_exp, outcomeLinearPredictor_apply, zilonGroup2TrueZeroLogLikFormula_apply]
  ring

/-- Unnormalized false-zero integrand kernel `h_i(m)`. -/
noncomputable def zilonFalseZeroKernel (β₀ β₁ β₂ β₃ β₄ β₅ δ μ σ η x y m : ℝ) : ℝ :=
  m⁻¹ * Real.exp (-(Real.log m - μ) ^ 2 / (2 * σ ^ 2) -
    (y - β₀ - β₁ * m - β₂ - (β₃ + β₄) * x - β₅ * x * m) ^ 2 / (2 * δ ^ 2) - η ^ 2 * m)

/-- Definitional unfolding of `zilonFalseZeroKernel`. -/
theorem zilonFalseZeroKernel_def :
    zilonFalseZeroKernel = fun β₀ β₁ β₂ β₃ β₄ β₅ δ μ σ η x y m ↦
      m⁻¹ * Real.exp (-(Real.log m - μ) ^ 2 / (2 * σ ^ 2) -
        (y - β₀ - β₁ * m - β₂ - (β₃ + β₄) * x - β₅ * x * m) ^ 2 / (2 * δ ^ 2) - η ^ 2 * m) := by
  rfl

/-- Evaluation of `zilonFalseZeroKernel`. -/
@[simp] theorem zilonFalseZeroKernel_apply (β₀ β₁ β₂ β₃ β₄ β₅ δ μ σ η x y m : ℝ) :
    zilonFalseZeroKernel β₀ β₁ β₂ β₃ β₄ β₅ δ μ σ η x y m =
      m⁻¹ * Real.exp (-(Real.log m - μ) ^ 2 / (2 * σ ^ 2) -
        (y - β₀ - β₁ * m - β₂ - (β₃ + β₄) * x - β₅ * x * m) ^ 2 / (2 * δ ^ 2) - η ^ 2 * m) := by
  rfl

/-- Group 2 false-zero (`r_i = 0`, `c_i = 1`, `m^* = 0`, `m > 0`) marginal likelihood
`f(y_i, m_i^* = 0, r_i = 0 | x_i, c_i = 1)` integrated over `(0, B]`. -/
noncomputable def zilonGroup2FalseZeroLik (β₀ β₁ β₂ β₃ β₄ β₅ δ μ σ B η x y : ℝ) : ℝ :=
  ∫ m in Set.Ioc 0 B,
    outcomeCondDensity β₀ β₁ β₂ β₃ β₄ β₅ δ x m 1 y *
      falseZeroProb B η m *
      TauCeti.Probability.logNormalPDFReal μ (⟨σ ^ 2, sq_nonneg σ⟩ : ℝ≥0) m

/-- Definitional unfolding of `zilonGroup2FalseZeroLik`. -/
theorem zilonGroup2FalseZeroLik_def :
    zilonGroup2FalseZeroLik = fun β₀ β₁ β₂ β₃ β₄ β₅ δ μ σ B η x y ↦
      ∫ m in Set.Ioc 0 B,
        outcomeCondDensity β₀ β₁ β₂ β₃ β₄ β₅ δ x m 1 y *
          falseZeroProb B η m *
          TauCeti.Probability.logNormalPDFReal μ (⟨σ ^ 2, sq_nonneg σ⟩ : ℝ≥0) m := by rfl

/-- Evaluation of `zilonGroup2FalseZeroLik`. -/
@[simp] theorem zilonGroup2FalseZeroLik_apply (β₀ β₁ β₂ β₃ β₄ β₅ δ μ σ B η x y : ℝ) :
    zilonGroup2FalseZeroLik β₀ β₁ β₂ β₃ β₄ β₅ δ μ σ B η x y =
      ∫ m in Set.Ioc 0 B,
        outcomeCondDensity β₀ β₁ β₂ β₃ β₄ β₅ δ x m 1 y *
          falseZeroProb B η m *
          TauCeti.Probability.logNormalPDFReal μ (⟨σ ^ 2, sq_nonneg σ⟩ : ℝ≥0) m := by rfl

private lemma integrable_logNormalPDFReal (μ : ℝ) {v : ℝ≥0} (hv : v ≠ 0) :
    Integrable (TauCeti.Probability.logNormalPDFReal μ v) volume := by
  refine ⟨(TauCeti.Probability.measurable_logNormalPDFReal μ v).aestronglyMeasurable, ?_⟩
  have hlint : ∫⁻ m, ‖TauCeti.Probability.logNormalPDFReal μ v m‖ₑ =
      ∫⁻ m, TauCeti.Probability.logNormalPDF μ v m := lintegral_congr fun m ↦ by
    rw [Real.eNorm_eq_ofReal (TauCeti.Probability.logNormalPDFReal_nonneg μ v m),
      TauCeti.Probability.logNormalPDF_eq_ofReal]
  have huniv : TauCeti.Probability.logNormalMeasure μ v Set.univ = 1 := measure_univ
  rw [TauCeti.Probability.logNormalMeasure_eq_withDensity μ hv,
    withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ] at huniv
  rw [hasFiniteIntegral_iff_eNorm, hlint, huniv]; exact ENNReal.one_lt_top

private lemma measurable_zilonFalseZeroIntegrand (β₀ β₁ β₂ β₃ β₄ β₅ δ μ σ B η x y : ℝ) :
    Measurable (fun m ↦
      outcomeCondDensity β₀ β₁ β₂ β₃ β₄ β₅ δ x m 1 y *
        falseZeroProb B η m *
        TauCeti.Probability.logNormalPDFReal μ (⟨σ ^ 2, sq_nonneg σ⟩ : ℝ≥0) m) := by
  let vδ : ℝ≥0 := ⟨δ ^ 2, sq_nonneg δ⟩
  have hout : Measurable (fun m ↦ outcomeCondDensity β₀ β₁ β₂ β₃ β₄ β₅ δ x m 1 y) := by
    have heq : (fun m ↦ outcomeCondDensity β₀ β₁ β₂ β₃ β₄ β₅ δ x m 1 y) =
        fun m ↦ (√(2 * Real.pi * vδ))⁻¹ *
          Real.exp (-(y - outcomeLinearPredictor β₀ β₁ β₂ β₃ β₄ β₅ x m 1) ^ 2 / (2 * vδ)) := by
      ext m; rw [outcomeCondDensity_apply]
      exact congrFun (ProbabilityTheory.gaussianPDFReal_def _ vδ) y
    rw [heq]; simp only [outcomeLinearPredictor_apply]; fun_prop
  exact (hout.mul (measurable_falseZeroProb B η)).mul
    (TauCeti.Probability.measurable_logNormalPDFReal μ ⟨σ ^ 2, sq_nonneg σ⟩)

private lemma zilonFalseZeroIntegrand_nonneg (β₀ β₁ β₂ β₃ β₄ β₅ δ μ σ B η x y m : ℝ) :
    0 ≤ outcomeCondDensity β₀ β₁ β₂ β₃ β₄ β₅ δ x m 1 y *
      falseZeroProb B η m *
      TauCeti.Probability.logNormalPDFReal μ (⟨σ ^ 2, sq_nonneg σ⟩ : ℝ≥0) m :=
  mul_nonneg
    (mul_nonneg (ProbabilityTheory.gaussianPDFReal_nonneg _ _ _) (falseZeroProb_nonneg B η m))
    (TauCeti.Probability.logNormalPDFReal_nonneg μ _ m)

private lemma integrable_zilonFalseZeroIntegrand (β₀ β₁ β₂ β₃ β₄ β₅ : ℝ) {δ : ℝ} (hδ : 0 < δ)
    (μ : ℝ) {σ : ℝ} (hσ : 0 < σ) (B η x y : ℝ) :
    Integrable (fun m ↦
      outcomeCondDensity β₀ β₁ β₂ β₃ β₄ β₅ δ x m 1 y *
        falseZeroProb B η m *
        TauCeti.Probability.logNormalPDFReal μ (⟨σ ^ 2, sq_nonneg σ⟩ : ℝ≥0) m) volume := by
  let vσ : ℝ≥0 := ⟨σ ^ 2, sq_nonneg σ⟩
  have hv : vσ ≠ 0 := fun h ↦ hσ.ne' (sq_eq_zero_iff.mp (congrArg Subtype.val h))
  refine ((integrable_logNormalPDFReal μ hv).const_mul (√(2 * Real.pi) * δ)⁻¹).mono'
    (measurable_zilonFalseZeroIntegrand β₀ β₁ β₂ β₃ β₄ β₅ δ μ σ B η x y).aestronglyMeasurable
    (Filter.Eventually.of_forall fun m ↦ ?_)
  rw [Real.norm_of_nonneg (zilonFalseZeroIntegrand_nonneg β₀ β₁ β₂ β₃ β₄ β₅ δ μ σ B η x y m)]
  change outcomeCondDensity β₀ β₁ β₂ β₃ β₄ β₅ δ x m 1 y * falseZeroProb B η m *
      TauCeti.Probability.logNormalPDFReal μ vσ m ≤
    (√(2 * Real.pi) * δ)⁻¹ * TauCeti.Probability.logNormalPDFReal μ vσ m
  rcases le_or_gt m 0 with hm | hm
  · rw [TauCeti.Probability.logNormalPDFReal_of_nonpos hm, mul_zero, mul_zero]
  · have h1 := outcomeCondDensity_le_inv β₀ β₁ β₂ β₃ β₄ β₅ hδ x m 1 y
    have h2 := falseZeroProb_le_one B η hm.le
    have h3 := TauCeti.Probability.logNormalPDFReal_nonneg μ vσ m
    simpa only [mul_one] using mul_le_mul_of_nonneg_right
      (mul_le_mul h1 h2 (falseZeroProb_nonneg B η m) (by positivity)) h3

/-- Integrability of the Group 2 false-zero integrand on `Set.Ioc 0 B`. -/
theorem integrableOn_zilonFalseZeroIntegrand (β₀ β₁ β₂ β₃ β₄ β₅ : ℝ) {δ : ℝ} (hδ : 0 < δ)
    (μ : ℝ) {σ : ℝ} (hσ : 0 < σ) (B η x y : ℝ) :
    IntegrableOn (fun m ↦
      outcomeCondDensity β₀ β₁ β₂ β₃ β₄ β₅ δ x m 1 y *
        falseZeroProb B η m *
        TauCeti.Probability.logNormalPDFReal μ (⟨σ ^ 2, sq_nonneg σ⟩ : ℝ≥0) m) (Set.Ioc 0 B) :=
  (integrable_zilonFalseZeroIntegrand β₀ β₁ β₂ β₃ β₄ β₅ hδ μ hσ B η x y).integrableOn

private lemma zilonFalseZeroIntegrand_eq_kernel_on_Ioc (β₀ β₁ β₂ β₃ β₄ β₅ : ℝ)
    {δ : ℝ} (hδ : 0 < δ) (μ : ℝ) {σ : ℝ} (hσ : 0 < σ) (B η x y : ℝ) :
    Set.EqOn
      (fun m ↦ outcomeCondDensity β₀ β₁ β₂ β₃ β₄ β₅ δ x m 1 y * falseZeroProb B η m *
        TauCeti.Probability.logNormalPDFReal μ (⟨σ ^ 2, sq_nonneg σ⟩ : ℝ≥0) m)
      (fun m ↦ (1 / (2 * Real.pi * δ * σ)) *
        zilonFalseZeroKernel β₀ β₁ β₂ β₃ β₄ β₅ δ μ σ η x y m) (Set.Ioc 0 B) := by
  intro m ⟨hm0, hmB⟩; dsimp only
  rw [outcomeCondDensity_eq_of_pos β₀ β₁ β₂ β₃ β₄ β₅ hδ x m 1 y, falseZeroProb_of_le hmB,
    logNormalPDFReal_sq_eq μ hσ hm0, zilonFalseZeroKernel_apply, outcomeLinearPredictor_apply]
  have hsq : √(2 * Real.pi) * √(2 * Real.pi) = 2 * Real.pi := by
    rw [← sq, Real.sq_sqrt (by positivity)]
  have hconst : (√(2 * Real.pi) * δ)⁻¹ * (m * σ * √(2 * Real.pi))⁻¹ =
      (1 / (2 * Real.pi * δ * σ)) * m⁻¹ := by
    calc (√(2 * Real.pi) * δ)⁻¹ * (m * σ * √(2 * Real.pi))⁻¹
        = ((√(2 * Real.pi) * √(2 * Real.pi)) * δ * σ)⁻¹ * m⁻¹ := by simp only [mul_inv]; ring
      _ = (1 / (2 * Real.pi * δ * σ)) * m⁻¹ := by rw [hsq, one_div]
  have hexp :
      Real.exp (-(y - (β₀ + β₁ * m + β₂ * 1 + β₃ * x + β₄ * x * 1 + β₅ * x * m)) ^ 2 /
        (2 * δ ^ 2)) * Real.exp (-η ^ 2 * m) * Real.exp (-(Real.log m - μ) ^ 2 / (2 * σ ^ 2)) =
      Real.exp (-(Real.log m - μ) ^ 2 / (2 * σ ^ 2) -
        (y - β₀ - β₁ * m - β₂ - (β₃ + β₄) * x - β₅ * x * m) ^ 2 / (2 * δ ^ 2) - η ^ 2 * m) := by
    rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
  calc (√(2 * Real.pi) * δ)⁻¹ *
        Real.exp (-(y - (β₀ + β₁ * m + β₂ * 1 + β₃ * x + β₄ * x * 1 + β₅ * x * m)) ^ 2 /
          (2 * δ ^ 2)) * Real.exp (-η ^ 2 * m) *
        ((m * σ * √(2 * Real.pi))⁻¹ * Real.exp (-(Real.log m - μ) ^ 2 / (2 * σ ^ 2)))
      = ((√(2 * Real.pi) * δ)⁻¹ * (m * σ * √(2 * Real.pi))⁻¹) *
          (Real.exp (-(y - (β₀ + β₁ * m + β₂ * 1 + β₃ * x + β₄ * x * 1 + β₅ * x * m)) ^ 2 /
            (2 * δ ^ 2)) * Real.exp (-η ^ 2 * m) *
            Real.exp (-(Real.log m - μ) ^ 2 / (2 * σ ^ 2))) := by ring
    _ = (1 / (2 * Real.pi * δ * σ)) * (m⁻¹ * Real.exp (-(Real.log m - μ) ^ 2 / (2 * σ ^ 2) -
          (y - β₀ - β₁ * m - β₂ - (β₃ + β₄) * x - β₅ * x * m) ^ 2 / (2 * δ ^ 2) -
            η ^ 2 * m)) := by rw [hconst, hexp]; ring

/-- Factorization of `zilonGroup2FalseZeroLik` as `(1 / (2π δ σ)) ∫_0^B h_i(m) dm`. -/
theorem zilonGroup2FalseZeroLik_eq_div_integral (β₀ β₁ β₂ β₃ β₄ β₅ : ℝ) {δ : ℝ} (hδ : 0 < δ)
    (μ : ℝ) {σ : ℝ} (hσ : 0 < σ) (B η x y : ℝ) :
    zilonGroup2FalseZeroLik β₀ β₁ β₂ β₃ β₄ β₅ δ μ σ B η x y =
      (1 / (2 * Real.pi * δ * σ)) *
        ∫ m in Set.Ioc 0 B, zilonFalseZeroKernel β₀ β₁ β₂ β₃ β₄ β₅ δ μ σ η x y m := by
  rw [zilonGroup2FalseZeroLik_apply, setIntegral_congr_fun measurableSet_Ioc
    (zilonFalseZeroIntegrand_eq_kernel_on_Ioc β₀ β₁ β₂ β₃ β₄ β₅ hδ μ hσ B η x y),
    integral_const_mul]

/-- Strict positivity of `zilonGroup2FalseZeroLik` for `δ > 0`, `σ > 0`, and `B > 0`. -/
theorem zilonGroup2FalseZeroLik_pos (β₀ β₁ β₂ β₃ β₄ β₅ : ℝ) {δ : ℝ} (hδ : 0 < δ)
    (μ : ℝ) {σ : ℝ} (hσ : 0 < σ) {B : ℝ} (hB : 0 < B) (η x y : ℝ) :
    0 < zilonGroup2FalseZeroLik β₀ β₁ β₂ β₃ β₄ β₅ δ μ σ B η x y := by
  rw [zilonGroup2FalseZeroLik_apply, setIntegral_pos_iff_support_of_nonneg_ae
    (Filter.Eventually.of_forall
      (zilonFalseZeroIntegrand_nonneg β₀ β₁ β₂ β₃ β₄ β₅ δ μ σ B η x y))
    (integrableOn_zilonFalseZeroIntegrand β₀ β₁ β₂ β₃ β₄ β₅ hδ μ hσ B η x y)]
  have hsub : Set.Ioc 0 B ⊆ Function.support (fun m ↦
      outcomeCondDensity β₀ β₁ β₂ β₃ β₄ β₅ δ x m 1 y * falseZeroProb B η m *
        TauCeti.Probability.logNormalPDFReal μ (⟨σ ^ 2, sq_nonneg σ⟩ : ℝ≥0) m) ∩ Set.Ioc 0 B := by
    intro m hm; have hm0 : 0 < m := hm.1
    refine ⟨Function.mem_support.mpr ?_, hm⟩
    have h1 := outcomeCondDensity_pos β₀ β₁ β₂ β₃ β₄ β₅ hδ x m 1 y
    have h2 : 0 < falseZeroProb B η m := by rw [falseZeroProb_of_le hm.2]; exact Real.exp_pos _
    have h3 : 0 < TauCeti.Probability.logNormalPDFReal μ (⟨σ ^ 2, sq_nonneg σ⟩ : ℝ≥0) m := by
      rw [logNormalPDFReal_sq_eq μ hσ hm0]; positivity
    exact (mul_pos (mul_pos h1 h2) h3).ne'
  refine lt_of_lt_of_le ?_ (measure_mono hsub)
  rw [Real.volume_Ioc, sub_zero, ENNReal.ofReal_pos]; exact hB

/-- Group 2 false-zero log-likelihood identity `ℓ_{i1}^2 = log ((1 / (2π δ σ)) ∫_0^B h_i(m) dm)`.
-/
theorem log_zilonGroup2FalseZeroLik_eq (β₀ β₁ β₂ β₃ β₄ β₅ : ℝ) {δ : ℝ} (hδ : 0 < δ)
    (μ : ℝ) {σ : ℝ} (hσ : 0 < σ) (B η x y : ℝ) :
    Real.log (zilonGroup2FalseZeroLik β₀ β₁ β₂ β₃ β₄ β₅ δ μ σ B η x y) =
      Real.log ((1 / (2 * Real.pi * δ * σ)) *
        ∫ m in Set.Ioc 0 B, zilonFalseZeroKernel β₀ β₁ β₂ β₃ β₄ β₅ δ μ σ η x y m) := by
  rw [zilonGroup2FalseZeroLik_eq_div_integral β₀ β₁ β₂ β₃ β₄ β₅ hδ μ hσ B η x y]

/-- Extension of the false-zero integral from `(0, B]` to `(0, ∞)` using `P(M^* = 0 | M = m) = 0`
for `m > B`. -/
theorem zilonGroup2FalseZeroLik_eq_Ioi_integral (β₀ β₁ β₂ β₃ β₄ β₅ δ μ σ B η x y : ℝ) :
    zilonGroup2FalseZeroLik β₀ β₁ β₂ β₃ β₄ β₅ δ μ σ B η x y =
      ∫ m in Set.Ioi 0,
        outcomeCondDensity β₀ β₁ β₂ β₃ β₄ β₅ δ x m 1 y *
          falseZeroProb B η m *
          TauCeti.Probability.logNormalPDFReal μ (⟨σ ^ 2, sq_nonneg σ⟩ : ℝ≥0) m := by
  rw [zilonGroup2FalseZeroLik_apply,
    ← integral_indicator measurableSet_Ioc, ← integral_indicator measurableSet_Ioi]
  refine integral_congr_ae (Filter.Eventually.of_forall fun m ↦ ?_)
  by_cases hm0 : 0 < m
  · by_cases hmB : m ≤ B
    · simp [Set.mem_Ioc, Set.mem_Ioi, hm0, hmB]
    · simp [Set.mem_Ioc, Set.mem_Ioi, hm0, hmB, falseZeroProb_of_gt (not_le.mp hmB)]
  · simp [Set.mem_Ioc, Set.mem_Ioi, hm0]

end Papers.arxiv_2301_10064
