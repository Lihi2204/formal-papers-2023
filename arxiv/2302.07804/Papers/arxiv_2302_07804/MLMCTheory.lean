module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alexander Litvinenko, Dmitry Logashenko,
   Raul Tempone, Ekaterina Vasilyeva, Gabriel Wittum, "Uncertainty quantification in coastal
   aquifers using the multilevel Monte Carlo method", arXiv:2302.07804 (v1),
   https://arxiv.org/abs/2302.07804v1. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.MonteCarlo.Multilevel.Complexity

import Mathlib.Probability.Independence.InfinitePi

/-!
# Multilevel Monte Carlo Theory and Complexity

This module formalizes Section 3 of Alexander Litvinenko, Dmitry Logashenko,
Raul Tempone, Ekaterina Vasilyeva, and Gabriel Wittum, *"Uncertainty quantification in coastal
aquifers using the multilevel Monte Carlo method"* (`arXiv:2302.07804v1`), in Lean with standard
axioms:

1. **Two-level MLMC estimator and optimal sample ratio**: `twoLevelMLMCEstimator`, its
   unbiasedness `integral_twoLevelMLMCEstimator_eq`, and the Cauchy--Schwarz variance--cost product
   inequality with exact equality characterization `twoLevelMLMC_optimal_ratio`.
2. **Multilevel telescoping and Lagrange sample allocation**: `mlmcTelescopingExpectation` and
   `mlmcTelescopingExpectation_eq`, the cost--variance Lagrangian `mlmcLagrangeFunctional` and
   its coordinate criticality equivalence `deriv_mlmcLagrangeFunctional_eq_zero_iff`, and the
   continuous optimal allocation `mlmcOptimalSampleAllocation` together with its closed-form
   formula, exact variance attainment, closed-form cost, and global cost optimality.
3. **Level sample means, full multilevel estimator, and MSE bias--variance decomposition**:
   `mlmcLevelSampleMean`, `mlmcFullEstimator`, sum decompositions, expectations, level and total
   variances, mean squared error bias--variance identity, and a Rademacher infinite-product
   counterexample refuting the subscript typo in Definition 1.
4. **Multilevel Monte Carlo complexity theorem and Monte Carlo comparison**: `costMLMC_theorem`
   and `costMLMC_le_mcCost`.

## Main declarations

- `Papers.arxiv_2302_07804.twoLevelMLMCEstimator`,
  `Papers.arxiv_2302_07804.integral_twoLevelMLMCEstimator_eq`,
  `Papers.arxiv_2302_07804.twoLevelMLMC_optimal_ratio`.
- `Papers.arxiv_2302_07804.mlmcTelescopingExpectation`,
  `Papers.arxiv_2302_07804.mlmcTelescopingExpectation_eq`,
  `Papers.arxiv_2302_07804.mlmcLagrangeFunctional`,
  `Papers.arxiv_2302_07804.deriv_mlmcLagrangeFunctional_eq_zero_iff`,
  `Papers.arxiv_2302_07804.mlmcOptimalSampleAllocation`,
  `Papers.arxiv_2302_07804.mlmcOptimalSampleAllocation_eq`,
  `Papers.arxiv_2302_07804.mlmcTotalVariance_mlmcOptimalSampleAllocation_eq`,
  `Papers.arxiv_2302_07804.mlmcTotalCost_mlmcOptimalSampleAllocation_eq`,
  `Papers.arxiv_2302_07804.mlmcTotalCost_mlmcOptimalSampleAllocation_le`.
- `Papers.arxiv_2302_07804.LevelSampleIdx`,
  `Papers.arxiv_2302_07804.mlmcLevelSampleMean`,
  `Papers.arxiv_2302_07804.mlmcFullEstimator`,
  `Papers.arxiv_2302_07804.mlmcFullEstimator_eq_sum`,
  `Papers.arxiv_2302_07804.mlmcFullEstimator_eq_add_sum_Ico`,
  `Papers.arxiv_2302_07804.integral_mlmcLevelSampleMean_eq`,
  `Papers.arxiv_2302_07804.integral_mlmcFullEstimator_eq`,
  `Papers.arxiv_2302_07804.variance_mlmcLevelSampleMean_eq`,
  `Papers.arxiv_2302_07804.variance_mlmcFullEstimator_eq`,
  `Papers.arxiv_2302_07804.meanSquaredError_mlmcFullEstimator_eq`,
  `Papers.arxiv_2302_07804.erratum_def1_variance_subscript_counterexample`.
- `Papers.arxiv_2302_07804.costMLMC_theorem`,
  `Papers.arxiv_2302_07804.costMLMC_le_mcCost`.

## Source correspondence

- Section 3: entire module.
- Eq. `\ref{eq:2levelMC}` and optimal two-level ratio: `twoLevelMLMCEstimator`,
  `integral_twoLevelMLMCEstimator_eq`, `twoLevelMLMC_optimal_ratio`.
- Eqs. `\ref{eq:EgL}` and `\ref{eq:A}`: `mlmcTelescopingExpectation`,
  `mlmcTelescopingExpectation_eq`, `mlmcFullEstimator_eq_add_sum_Ico`.
- Eqs. `\ref{eq:goal_function}` and `\ref{eq:M_ell}`: `mlmcLagrangeFunctional`,
  `deriv_mlmcLagrangeFunctional_eq_zero_iff`, `mlmcOptimalSampleAllocation`,
  `mlmcOptimalSampleAllocation_eq`, `mlmcTotalVariance_mlmcOptimalSampleAllocation_eq`,
  `mlmcTotalCost_mlmcOptimalSampleAllocation_eq`, `mlmcTotalCost_mlmcOptimalSampleAllocation_le`.
- Definition 1 and Eq. `\ref{eq:Yell}`: `mlmcLevelSampleMean`, `mlmcFullEstimator`,
  `mlmcFullEstimator_eq_sum`, `integral_mlmcLevelSampleMean_eq`, `integral_mlmcFullEstimator_eq`,
  `variance_mlmcLevelSampleMean_eq`, `variance_mlmcFullEstimator_eq`,
  `erratum_def1_variance_subscript_counterexample`.
- Eq. `\ref{eq:MSE}`: `meanSquaredError_mlmcFullEstimator_eq`.
- Theorem 2, Eqs. `\ref{eq:q1q2}` and `\ref{eq:mlmc_iso_work}`, and
  single-level MC complexity comparison: `costMLMC_theorem`, `costMLMC_le_mcCost`.

## Formalization Notes

- Definition 1 (`Henry_problem_under_uncertainty.tex`, `arXiv:2302.07804v1`, line 653): the paper
  states $\mathbb{V}[Y_\ell] = \sum_{\ell=0}^L m_\ell^{-1} V_\ell$, placing a subscript $\ell$ on
  $Y_\ell$ rather than writing $\mathbb{V}[Y] = \sum_{\ell=0}^L m_\ell^{-1} V_\ell$. In truth,
  $\mathbb{V}[Y_\ell] = m_\ell^{-1} V_\ell$ (`variance_mlmcLevelSampleMean_eq`) while
  $\mathbb{V}[Y] = \sum_{\ell=0}^L m_\ell^{-1} V_\ell$ (`variance_mlmcFullEstimator_eq`), as
  refuted on a Rademacher infinite-product probability space in
  `erratum_def1_variance_subscript_counterexample`.
-/

@[expose] public section

namespace Papers.arxiv_2302_07804

open Finset MeasureTheory
open scoped ENNReal

section TwoLevelMLMC

/-- Two-level multilevel Monte Carlo estimator combining $m_0$ coarse samples of $g_0$ and $m_1$
coupled fine--coarse difference samples of $g_1 - g_0$. -/
noncomputable def twoLevelMLMCEstimator {Ω : Type*} (m₀ m₁ : ℕ) (g₀ g₁ : ℕ → Ω → ℝ)
    (ω : Ω) : ℝ :=
  ProbabilityTheory.mcSampleMean m₀ (fun i ↦ g₀ i ω) +
    ProbabilityTheory.mcSampleMean m₁ (fun j ↦ g₁ j ω - g₀ j ω)

/-- Definitional expansion of `twoLevelMLMCEstimator` in terms of
`ProbabilityTheory.mcSampleMean`. -/
lemma twoLevelMLMCEstimator_def {Ω : Type*} (m₀ m₁ : ℕ) (g₀ g₁ : ℕ → Ω → ℝ) (ω : Ω) :
    twoLevelMLMCEstimator m₀ m₁ g₀ g₁ ω =
      ProbabilityTheory.mcSampleMean m₀ (fun i ↦ g₀ i ω) +
        ProbabilityTheory.mcSampleMean m₁ (fun j ↦ g₁ j ω - g₀ j ω) :=
  rfl

/-- Expanded finite-sum evaluation formula for `twoLevelMLMCEstimator`. -/
@[simp, grind =]
lemma twoLevelMLMCEstimator_apply {Ω : Type*} (m₀ m₁ : ℕ) (g₀ g₁ : ℕ → Ω → ℝ) (ω : Ω) :
    twoLevelMLMCEstimator m₀ m₁ g₀ g₁ ω =
      (m₀ : ℝ)⁻¹ * ∑ i ∈ range m₀, g₀ i ω +
        (m₁ : ℝ)⁻¹ * ∑ j ∈ range m₁, (g₁ j ω - g₀ j ω) := by
  rw [twoLevelMLMCEstimator_def, ProbabilityTheory.mcSampleMean_apply,
    ProbabilityTheory.mcSampleMean_apply]

/-- Unbiasedness of `twoLevelMLMCEstimator` for $\mathbb{E}[g_1]$ when $m_0, m_1 \ge 1$ and the
coarse and fine samples are integrable with common expectations $\mu_0$ and $\mu_1$. -/
theorem integral_twoLevelMLMCEstimator_eq {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {m₀ m₁ : ℕ} (hm₀ : 1 ≤ m₀) (hm₁ : 1 ≤ m₁) {g₀ g₁ : ℕ → Ω → ℝ} {μ₀ μ₁ : ℝ}
    (hg₀ : ∀ i < max m₀ m₁, Integrable (g₀ i) μ)
    (hg₁ : ∀ j < m₁, Integrable (g₁ j) μ)
    (hμ₀ : ∀ i < max m₀ m₁, ∫ ω, g₀ i ω ∂μ = μ₀)
    (hμ₁ : ∀ j < m₁, ∫ ω, g₁ j ω ∂μ = μ₁) :
    ∫ ω, twoLevelMLMCEstimator m₀ m₁ g₀ g₁ ω ∂μ = μ₁ := by
  have hint0 : Integrable
      (fun ω ↦ ProbabilityTheory.mcSampleMean m₀ (fun i ↦ g₀ i ω)) μ :=
    ProbabilityTheory.integrable_mcSampleMean
      (fun i hi ↦ hg₀ i (lt_of_lt_of_le hi (le_max_left m₀ m₁)))
  have hint1 : Integrable
      (fun ω ↦ ProbabilityTheory.mcSampleMean m₁ (fun j ↦ g₁ j ω - g₀ j ω)) μ :=
    ProbabilityTheory.integrable_mcSampleMean (fun j hj ↦
      (hg₁ j hj).sub (hg₀ j (lt_of_lt_of_le hj (le_max_right m₀ m₁))))
  have heq : (fun ω ↦ twoLevelMLMCEstimator m₀ m₁ g₀ g₁ ω) =
      fun ω ↦ ProbabilityTheory.mcSampleMean m₀ (fun i ↦ g₀ i ω) +
        ProbabilityTheory.mcSampleMean m₁ (fun j ↦ g₁ j ω - g₀ j ω) := by
    ext ω
    exact twoLevelMLMCEstimator_def m₀ m₁ g₀ g₁ ω
  rw [heq, integral_add hint0 hint1]
  have hI0 : ∫ ω, ProbabilityTheory.mcSampleMean m₀ (fun i ↦ g₀ i ω) ∂μ = μ₀ :=
    ProbabilityTheory.integral_mcSampleMean_eq hm₀
      (fun i hi ↦ hg₀ i (lt_of_lt_of_le hi (le_max_left m₀ m₁)))
      (fun i hi ↦ hμ₀ i (lt_of_lt_of_le hi (le_max_left m₀ m₁)))
  have hI1 : ∫ ω, ProbabilityTheory.mcSampleMean m₁ (fun j ↦ g₁ j ω - g₀ j ω) ∂μ = μ₁ - μ₀ := by
    refine ProbabilityTheory.integral_mcSampleMean_eq hm₁ (fun j hj ↦
      (hg₁ j hj).sub (hg₀ j (lt_of_lt_of_le hj (le_max_right m₀ m₁))))
      (fun j hj ↦ ?_)
    rw [integral_sub (hg₁ j hj)
        (hg₀ j (lt_of_lt_of_le hj (le_max_right m₀ m₁))),
      hμ₁ j hj, hμ₀ j (lt_of_lt_of_le hj (le_max_right m₀ m₁))]
  rw [hI0, hI1]
  ring

/-- Two-level Cauchy--Schwarz variance--cost product lower bound and optimal sample-ratio
characterization: for positive $m_0, m_1, V_0, V_1, s_0, s_1$,
$(\sqrt{V_0 s_0} + \sqrt{V_1 s_1})^2 \le (V_0 / m_0 + V_1 / m_1)(m_0 s_0 + m_1 s_1)$, with
equality if and only if $m_1 = m_0 \sqrt{V_1 / s_1} / \sqrt{V_0 / s_0}$. -/
theorem twoLevelMLMC_optimal_ratio {m₀ m₁ V₀ V₁ s₀ s₁ : ℝ}
    (hm₀ : 0 < m₀) (hm₁ : 0 < m₁) (hV₀ : 0 < V₀) (hV₁ : 0 < V₁)
    (hs₀ : 0 < s₀) (hs₁ : 0 < s₁) :
    (Real.sqrt (V₀ * s₀) + Real.sqrt (V₁ * s₁)) ^ 2 ≤
        (V₀ / m₀ + V₁ / m₁) * (m₀ * s₀ + m₁ * s₁) ∧
      ((Real.sqrt (V₀ * s₀) + Real.sqrt (V₁ * s₁)) ^ 2 =
        (V₀ / m₀ + V₁ / m₁) * (m₀ * s₀ + m₁ * s₁) ↔
          m₁ = m₀ * (Real.sqrt (V₁ / s₁) / Real.sqrt (V₀ / s₀))) := by
  let A : ℝ := Real.sqrt (V₀ / m₀) * Real.sqrt (m₁ * s₁)
  let B : ℝ := Real.sqrt (V₁ / m₁) * Real.sqrt (m₀ * s₀)
  have hA_sq : A ^ 2 = (V₀ / m₀) * (m₁ * s₁) := by
    rw [mul_pow, Real.sq_sqrt (div_nonneg hV₀.le hm₀.le), Real.sq_sqrt (mul_nonneg hm₁.le hs₁.le)]
  have hB_sq : B ^ 2 = (V₁ / m₁) * (m₀ * s₀) := by
    rw [mul_pow, Real.sq_sqrt (div_nonneg hV₁.le hm₁.le), Real.sq_sqrt (mul_nonneg hm₀.le hs₀.le)]
  have hAB : A * B = Real.sqrt (V₀ * s₀) * Real.sqrt (V₁ * s₁) := by
    have h1 : A * B = Real.sqrt ((V₀ / m₀) * (m₁ * s₁) * ((V₁ / m₁) * (m₀ * s₀))) := by
      dsimp [A, B]
      rw [← Real.sqrt_mul (div_nonneg hV₀.le hm₀.le), ← Real.sqrt_mul (div_nonneg hV₁.le hm₁.le),
        ← Real.sqrt_mul (mul_nonneg (div_nonneg hV₀.le hm₀.le) (mul_nonneg hm₁.le hs₁.le))]
    have h2 : (V₀ / m₀) * (m₁ * s₁) * ((V₁ / m₁) * (m₀ * s₀)) = (V₀ * s₀) * (V₁ * s₁) := by
      field_simp [hm₀.ne', hm₁.ne']
    rw [h1, h2, Real.sqrt_mul (mul_nonneg hV₀.le hs₀.le)]
  have hdiff : (V₀ / m₀ + V₁ / m₁) * (m₀ * s₀ + m₁ * s₁) -
      (Real.sqrt (V₀ * s₀) + Real.sqrt (V₁ * s₁)) ^ 2 = (A - B) ^ 2 := by
    have h0 : Real.sqrt (V₀ * s₀) ^ 2 = V₀ * s₀ := Real.sq_sqrt (mul_nonneg hV₀.le hs₀.le)
    have h1 : Real.sqrt (V₁ * s₁) ^ 2 = V₁ * s₁ := Real.sq_sqrt (mul_nonneg hV₁.le hs₁.le)
    have hexp : (V₀ / m₀ + V₁ / m₁) * (m₀ * s₀ + m₁ * s₁) =
        V₀ * s₀ + V₁ * s₁ + (V₀ / m₀) * (m₁ * s₁) + (V₁ / m₁) * (m₀ * s₀) := by
      field_simp [hm₀.ne', hm₁.ne']; ring
    linarith [show (A - B) ^ 2 = A ^ 2 - 2 * (A * B) + B ^ 2 by ring,
      show (Real.sqrt (V₀ * s₀) + Real.sqrt (V₁ * s₁)) ^ 2 =
        Real.sqrt (V₀ * s₀) ^ 2 + 2 * (Real.sqrt (V₀ * s₀) * Real.sqrt (V₁ * s₁)) +
          Real.sqrt (V₁ * s₁) ^ 2 by ring]
  refine ⟨by linarith [sq_nonneg (A - B)], ?_⟩
  have hA_nonneg : 0 ≤ A := mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
  have hB_nonneg : 0 ≤ B := mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
  have hq0 : 0 < Real.sqrt (V₀ / s₀) := Real.sqrt_pos.mpr (div_pos hV₀ hs₀)
  have hq1 : 0 < Real.sqrt (V₁ / s₁) := Real.sqrt_pos.mpr (div_pos hV₁ hs₁)
  have hrhs_pos : 0 < m₀ * (Real.sqrt (V₁ / s₁) / Real.sqrt (V₀ / s₀)) := by positivity
  constructor
  · intro heq
    have hAB_sq : A ^ 2 = B ^ 2 := by
      rw [sub_eq_zero.mp (sq_eq_zero_iff.mp (by linarith : (A - B) ^ 2 = 0))]
    rw [hA_sq, hB_sq] at hAB_sq
    have hm1_sq : m₁ ^ 2 = (m₀ * (Real.sqrt (V₁ / s₁) / Real.sqrt (V₀ / s₀))) ^ 2 := by
      rw [mul_pow, div_pow, Real.sq_sqrt (div_nonneg hV₁.le hs₁.le),
        Real.sq_sqrt (div_nonneg hV₀.le hs₀.le)]
      field_simp [hm₀.ne', hm₁.ne', hV₀.ne', hs₀.ne', hs₁.ne'] at hAB_sq ⊢
      linarith
    nlinarith
  · intro hm1_eq
    have hAB_sq : A ^ 2 = B ^ 2 := by
      rw [hA_sq, hB_sq, hm1_eq]
      field_simp [hm₀.ne', hq0.ne', hq1.ne', hs₀.ne', hs₁.ne', hV₀.ne']
      rw [Real.sq_sqrt (div_nonneg hV₁.le hs₁.le), Real.sq_sqrt (div_nonneg hV₀.le hs₀.le)]
      field_simp [hs₀.ne', hs₁.ne']
    have hAB_eq : A = B := by nlinarith
    linarith [show (A - B) ^ 2 = 0 by rw [hAB_eq, sub_self, zero_pow two_ne_zero]]

end TwoLevelMLMC

section TelescopingAndLagrangeAllocation

/-- Telescoping expectation sum $\mathbb{E}[g_0] + \sum_{\ell=1}^L \mathbb{E}[g_\ell - g_{\ell-1}]$
across levels $0 \le \ell \le L$. -/
noncomputable def mlmcTelescopingExpectation {Ω : Type*} [MeasurableSpace Ω]
    (L : ℕ) (gHat : ℕ → Ω → ℝ) (μ : Measure Ω) : ℝ :=
  (∫ ω, gHat 0 ω ∂μ) + ∑ ℓ ∈ Ico 1 (L + 1), ∫ ω, (gHat ℓ ω - gHat (ℓ - 1) ω) ∂μ

/-- Definitional expansion of `mlmcTelescopingExpectation`. -/
lemma mlmcTelescopingExpectation_def {Ω : Type*} [MeasurableSpace Ω]
    (L : ℕ) (gHat : ℕ → Ω → ℝ) (μ : Measure Ω) :
    mlmcTelescopingExpectation L gHat μ =
      (∫ ω, gHat 0 ω ∂μ) + ∑ ℓ ∈ Ico 1 (L + 1), ∫ ω, (gHat ℓ ω - gHat (ℓ - 1) ω) ∂μ :=
  rfl

/-- Definitional evaluation formula for `mlmcTelescopingExpectation`. -/
@[simp, grind =]
lemma mlmcTelescopingExpectation_apply {Ω : Type*} [MeasurableSpace Ω]
    (L : ℕ) (gHat : ℕ → Ω → ℝ) (μ : Measure Ω) :
    mlmcTelescopingExpectation L gHat μ =
      (∫ ω, gHat 0 ω ∂μ) + ∑ ℓ ∈ Ico 1 (L + 1), ∫ ω, (gHat ℓ ω - gHat (ℓ - 1) ω) ∂μ :=
  rfl

/-- Telescoping identity $\mathbb{E}[g_0] + \sum_{\ell=1}^L \mathbb{E}[g_\ell - g_{\ell-1}] =
\mathbb{E}[g_L]$ for integrable level approximations $g_0, \dots, g_L$. -/
theorem mlmcTelescopingExpectation_eq {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    (L : ℕ) {gHat : ℕ → Ω → ℝ} (hint : ∀ ℓ ≤ L, Integrable (gHat ℓ) μ) :
    mlmcTelescopingExpectation L gHat μ = ∫ ω, gHat L ω ∂μ := by
  have h := ProbabilityTheory.integral_mlmcLevelDiff_telescoping (L := L + 1)
    (Nat.le_add_left 1 L) (fun ℓ hℓ ↦ hint ℓ (Nat.lt_succ_iff.mp hℓ))
  simpa [mlmcTelescopingExpectation_def] using h.symm

/-- Multilevel Monte Carlo cost--variance Lagrangian over levels $0 \le \ell \le L$,
$\sum_{\ell=0}^L m_\ell s_\ell + \lambda (\sum_{\ell=0}^L V_\ell / m_\ell - v_{\mathrm{target}})$.
-/
noncomputable def mlmcLagrangeFunctional (L : ℕ) (m V s : ℕ → ℝ) (lam targetVar : ℝ) : ℝ :=
  ProbabilityTheory.mlmcLagrange (L + 1) m V s lam targetVar

/-- Definitional expansion of `mlmcLagrangeFunctional` via `ProbabilityTheory.mlmcLagrange`. -/
lemma mlmcLagrangeFunctional_def (L : ℕ) (m V s : ℕ → ℝ) (lam targetVar : ℝ) :
    mlmcLagrangeFunctional L m V s lam targetVar =
      ProbabilityTheory.mlmcLagrange (L + 1) m V s lam targetVar :=
  rfl

/-- Expanded sum evaluation formula for `mlmcLagrangeFunctional`. -/
@[simp, grind =]
lemma mlmcLagrangeFunctional_apply (L : ℕ) (m V s : ℕ → ℝ) (lam targetVar : ℝ) :
    mlmcLagrangeFunctional L m V s lam targetVar =
      (∑ ℓ ∈ range (L + 1), m ℓ * s ℓ) +
        lam * ((∑ ℓ ∈ range (L + 1), V ℓ / m ℓ) - targetVar) :=
  ProbabilityTheory.mlmcLagrange_apply (L + 1) m V s lam targetVar

/-- First-order criticality condition for `mlmcLagrangeFunctional` at multiplier $\mu^2$:
for $\ell \le L$, $x > 0$, $\mu \ge 0$, $V_\ell \ge 0$, and $s_\ell > 0$, the partial derivative
with respect to $m_\ell$ vanishes at $x$ if and only if $x = \mu \sqrt{V_\ell / s_\ell}$. -/
theorem deriv_mlmcLagrangeFunctional_eq_zero_iff {L ℓ : ℕ} (hℓ : ℓ ≤ L) (m V s : ℕ → ℝ)
    {μ_lag ε x : ℝ} (hx : 0 < x) (hμ : 0 ≤ μ_lag) (hV : 0 ≤ V ℓ) (hs : 0 < s ℓ) :
    deriv (fun y ↦ mlmcLagrangeFunctional L (Function.update m ℓ y) V s (μ_lag ^ 2) (ε ^ 2)) x =
        0 ↔
      x = μ_lag * Real.sqrt (V ℓ / s ℓ) := by
  have hfun : (fun y ↦ mlmcLagrangeFunctional L (Function.update m ℓ y) V s
      (μ_lag ^ 2) (ε ^ 2)) =
      fun y ↦ ProbabilityTheory.mlmcLagrange (L + 1) (Function.update m ℓ y) V s
        (μ_lag ^ 2) (ε ^ 2) :=
    rfl
  rw [hfun, ProbabilityTheory.deriv_mlmcLagrange_eq_zero_iff (Nat.lt_succ_of_le hℓ)
    m V s hx (sq_nonneg μ_lag) hV hs]
  have hsq : μ_lag ^ 2 * V ℓ / s ℓ = μ_lag ^ 2 * (V ℓ / s ℓ) := by ring
  rw [hsq, Real.sqrt_mul (sq_nonneg μ_lag), Real.sqrt_sq hμ]

/-- Continuous variance-constrained optimal sample allocation across levels $0 \le \ell \le L$
for target variance $\varepsilon^2$. -/
noncomputable def mlmcOptimalSampleAllocation (L : ℕ) (ε : ℝ) (V s : ℕ → ℝ) (ℓ : ℕ) : ℝ :=
  ProbabilityTheory.mlmcOptimalSampleReal (L + 1) (2 * ε ^ 2) V s ℓ

/-- Definitional expansion of `mlmcOptimalSampleAllocation` via
`ProbabilityTheory.mlmcOptimalSampleReal`. -/
lemma mlmcOptimalSampleAllocation_def (L : ℕ) (ε : ℝ) (V s : ℕ → ℝ) (ℓ : ℕ) :
    mlmcOptimalSampleAllocation L ε V s ℓ =
      ProbabilityTheory.mlmcOptimalSampleReal (L + 1) (2 * ε ^ 2) V s ℓ :=
  rfl

/-- Expanded closed-form evaluation formula for `mlmcOptimalSampleAllocation`. -/
@[simp, grind =]
lemma mlmcOptimalSampleAllocation_apply (L : ℕ) (ε : ℝ) (V s : ℕ → ℝ) (ℓ : ℕ) :
    mlmcOptimalSampleAllocation L ε V s ℓ =
      (ε ^ 2)⁻¹ * Real.sqrt (V ℓ / s ℓ) * ∑ k ∈ range (L + 1), Real.sqrt (V k * s k) := by
  rw [mlmcOptimalSampleAllocation_def, ProbabilityTheory.mlmcOptimalSampleReal_apply]
  have h2 : (2 : ℝ) / (2 * ε ^ 2) = (ε ^ 2)⁻¹ := by
    rw [show (2 : ℝ) / (2 * ε ^ 2) = (2 * 1) / (2 * ε ^ 2) by ring,
      mul_div_mul_left 1 (ε ^ 2) two_ne_zero, one_div]
  rw [h2]

/-- Closed-form expression $m_\ell = \varepsilon^{-2} \sqrt{V_\ell / s_\ell}
\sum_{i=0}^L \sqrt{V_i s_i}$ for `mlmcOptimalSampleAllocation` when $\varepsilon \neq 0$. -/
theorem mlmcOptimalSampleAllocation_eq (L : ℕ) {ε : ℝ} (hε : ε ≠ 0) (V s : ℕ → ℝ) (ℓ : ℕ) :
    mlmcOptimalSampleAllocation L ε V s ℓ =
      ε ^ (-(2 : ℝ)) * Real.sqrt (V ℓ / s ℓ) * ∑ i ∈ range (L + 1), Real.sqrt (V i * s i) := by
  rw [mlmcOptimalSampleAllocation_apply]
  have hrpow : (ε ^ 2)⁻¹ = ε ^ (-(2 : ℝ)) := by
    have hε2 : ε ^ 2 ≠ 0 := pow_ne_zero 2 hε
    have hneg : ε ^ (-(2 : ℝ)) = ε ^ (-2 : ℤ) := by
      rw [← Real.rpow_intCast]
      norm_num
    rw [← one_div, div_eq_iff hε2, hneg, ← zpow_natCast ε 2, ← zpow_add₀ hε]
    norm_num
  rw [hrpow]

/-- Exact variance attainment $\sum_{\ell=0}^L V_\ell / m_\ell = \varepsilon^2$ for
`mlmcOptimalSampleAllocation` when $\varepsilon > 0$ and $V_\ell > 0, s_\ell > 0$ for
$0 \le \ell \le L$. -/
theorem mlmcTotalVariance_mlmcOptimalSampleAllocation_eq (L : ℕ) {ε : ℝ} (hε : 0 < ε)
    {V s : ℕ → ℝ} (hV : ∀ ℓ ≤ L, 0 < V ℓ) (hs : ∀ ℓ ≤ L, 0 < s ℓ) :
    ProbabilityTheory.mlmcTotalVariance (L + 1) (mlmcOptimalSampleAllocation L ε V s) V =
      ε ^ 2 := by
  have heq : mlmcOptimalSampleAllocation L ε V s =
      ProbabilityTheory.mlmcOptimalSampleReal (L + 1) (2 * ε ^ 2) V s :=
    rfl
  rw [heq, ProbabilityTheory.mlmcTotalVariance_mlmcOptimalSampleReal_eq (Nat.le_add_left 1 L)
    (by positivity) (fun ℓ hℓ ↦ hV ℓ (Nat.lt_succ_iff.mp hℓ))
    (fun ℓ hℓ ↦ hs ℓ (Nat.lt_succ_iff.mp hℓ))]
  ring

/-- Closed-form total computational cost
$\sum_{\ell=0}^L m_\ell s_\ell = \varepsilon^{-2} (\sum_{\ell=0}^L \sqrt{V_\ell s_\ell})^2$
for `mlmcOptimalSampleAllocation` when $V_\ell \ge 0$ and $s_\ell \ge 0$ for $0 \le \ell \le L$. -/
theorem mlmcTotalCost_mlmcOptimalSampleAllocation_eq (L : ℕ) (ε : ℝ) {V s : ℕ → ℝ}
    (hV : ∀ ℓ ≤ L, 0 ≤ V ℓ) (hs : ∀ ℓ ≤ L, 0 ≤ s ℓ) :
    ProbabilityTheory.mlmcTotalCost (L + 1) (mlmcOptimalSampleAllocation L ε V s) s =
      ε ^ (-(2 : ℝ)) * (∑ ℓ ∈ range (L + 1), Real.sqrt (V ℓ * s ℓ)) ^ 2 := by
  have heq : mlmcOptimalSampleAllocation L ε V s =
      ProbabilityTheory.mlmcOptimalSampleReal (L + 1) (2 * ε ^ 2) V s :=
    rfl
  rw [heq, ProbabilityTheory.mlmcTotalCost_mlmcOptimalSampleReal_eq (2 * ε ^ 2)
    (fun ℓ hℓ ↦ hV ℓ (Nat.lt_succ_iff.mp hℓ)) (fun ℓ hℓ ↦ hs ℓ (Nat.lt_succ_iff.mp hℓ))]
  have h2 : (2 : ℝ) / (2 * ε ^ 2) = ε ^ (-(2 : ℝ)) := by
    rw [show (2 : ℝ) / (2 * ε ^ 2) = (2 * 1) / (2 * ε ^ 2) by ring,
      mul_div_mul_left 1 (ε ^ 2) two_ne_zero, one_div,
      ← zpow_natCast ε 2, ← zpow_neg, ← Real.rpow_intCast]
    norm_num
  rw [h2]

/-- Global cost optimality of `mlmcOptimalSampleAllocation`: among all positive sample allocations
$m_\ell > 0$ ($0 \le \ell \le L$) achieving total variance $\le \varepsilon^2$ ($\varepsilon > 0$),
`mlmcOptimalSampleAllocation` minimizes total computational cost. -/
theorem mlmcTotalCost_mlmcOptimalSampleAllocation_le (L : ℕ) {ε : ℝ} (hε : 0 < ε)
    {m V s : ℕ → ℝ} (hV : ∀ ℓ ≤ L, 0 ≤ V ℓ) (hs : ∀ ℓ ≤ L, 0 ≤ s ℓ)
    (hm : ∀ ℓ ≤ L, 0 < m ℓ)
    (hvar : ProbabilityTheory.mlmcTotalVariance (L + 1) m V ≤ ε ^ 2) :
    ProbabilityTheory.mlmcTotalCost (L + 1) (mlmcOptimalSampleAllocation L ε V s) s ≤
      ProbabilityTheory.mlmcTotalCost (L + 1) m s := by
  have heq : mlmcOptimalSampleAllocation L ε V s =
      ProbabilityTheory.mlmcOptimalSampleReal (L + 1) (2 * ε ^ 2) V s :=
    rfl
  rw [heq]
  exact ProbabilityTheory.mlmcTotalCost_mlmcOptimalSampleReal_le (by positivity)
    (fun ℓ hℓ ↦ hV ℓ (Nat.lt_succ_iff.mp hℓ))
    (fun ℓ hℓ ↦ hs ℓ (Nat.lt_succ_iff.mp hℓ))
    (fun ℓ hℓ ↦ hm ℓ (Nat.lt_succ_iff.mp hℓ))
    (by linarith)

end TelescopingAndLagrangeAllocation

section LevelEstimatorsAndMSE

/-- Level-$\ell$ empirical sample mean $Y_\ell(\omega) = m_\ell^{-1} \sum_{i=0}^{m_\ell-1}
Y_{\ell, i}(\omega)$ of level-difference samples. -/
noncomputable def mlmcLevelSampleMean {Ω : Type*} (m : ℕ → ℕ) (Ydiff : ℕ → ℕ → Ω → ℝ)
    (ℓ : ℕ) (ω : Ω) : ℝ :=
  ProbabilityTheory.mcSampleMean (m ℓ) (fun i ↦ Ydiff ℓ i ω)

/-- Definitional expansion of `mlmcLevelSampleMean` via `ProbabilityTheory.mcSampleMean`. -/
lemma mlmcLevelSampleMean_def {Ω : Type*} (m : ℕ → ℕ) (Ydiff : ℕ → ℕ → Ω → ℝ)
    (ℓ : ℕ) (ω : Ω) :
    mlmcLevelSampleMean m Ydiff ℓ ω =
      ProbabilityTheory.mcSampleMean (m ℓ) (fun i ↦ Ydiff ℓ i ω) :=
  rfl

/-- Expanded finite-sum evaluation formula for `mlmcLevelSampleMean`. -/
@[simp, grind =]
lemma mlmcLevelSampleMean_apply {Ω : Type*} (m : ℕ → ℕ) (Ydiff : ℕ → ℕ → Ω → ℝ)
    (ℓ : ℕ) (ω : Ω) :
    mlmcLevelSampleMean m Ydiff ℓ ω =
      (m ℓ : ℝ)⁻¹ * ∑ i ∈ range (m ℓ), Ydiff ℓ i ω :=
  ProbabilityTheory.mcSampleMean_apply (m ℓ) (fun i ↦ Ydiff ℓ i ω)

/-- Full multilevel Monte Carlo estimator $Y(\omega) = \sum_{\ell=0}^L Y_\ell(\omega)$ over
levels $0 \le \ell \le L$. -/
noncomputable def mlmcFullEstimator {Ω : Type*} (L : ℕ) (m : ℕ → ℕ)
    (Ydiff : ℕ → ℕ → Ω → ℝ) (ω : Ω) : ℝ :=
  ProbabilityTheory.randomMLMCEstimator (L + 1) m Ydiff ω

/-- Definitional expansion of `mlmcFullEstimator` via `ProbabilityTheory.randomMLMCEstimator`. -/
lemma mlmcFullEstimator_def {Ω : Type*} (L : ℕ) (m : ℕ → ℕ)
    (Ydiff : ℕ → ℕ → Ω → ℝ) (ω : Ω) :
    mlmcFullEstimator L m Ydiff ω =
      ProbabilityTheory.randomMLMCEstimator (L + 1) m Ydiff ω :=
  rfl

/-- Expanded double-sum evaluation formula for `mlmcFullEstimator`. -/
@[simp, grind =]
lemma mlmcFullEstimator_apply {Ω : Type*} (L : ℕ) (m : ℕ → ℕ)
    (Ydiff : ℕ → ℕ → Ω → ℝ) (ω : Ω) :
    mlmcFullEstimator L m Ydiff ω =
      ∑ ℓ ∈ range (L + 1), (m ℓ : ℝ)⁻¹ * ∑ i ∈ range (m ℓ), Ydiff ℓ i ω :=
  ProbabilityTheory.randomMLMCEstimator_apply (L + 1) m Ydiff ω

/-- Decomposition of `mlmcFullEstimator` as the sum $\sum_{\ell=0}^L Y_\ell(\omega)$ of level
sample means. -/
theorem mlmcFullEstimator_eq_sum {Ω : Type*} (L : ℕ) (m : ℕ → ℕ)
    (Ydiff : ℕ → ℕ → Ω → ℝ) (ω : Ω) :
    mlmcFullEstimator L m Ydiff ω =
      ∑ ℓ ∈ range (L + 1), mlmcLevelSampleMean m Ydiff ℓ ω := by
  simp only [mlmcFullEstimator_apply, mlmcLevelSampleMean_apply]

/-- Split representation of `mlmcFullEstimator` separating base level $\ell = 0$ from correction
levels $1 \le \ell \le L$. -/
theorem mlmcFullEstimator_eq_add_sum_Ico {Ω : Type*} (L : ℕ) (m : ℕ → ℕ)
    (Ydiff : ℕ → ℕ → Ω → ℝ) (ω : Ω) :
    mlmcFullEstimator L m Ydiff ω =
      mlmcLevelSampleMean m Ydiff 0 ω +
        ∑ ℓ ∈ Ico 1 (L + 1), mlmcLevelSampleMean m Ydiff ℓ ω := by
  rw [mlmcFullEstimator_eq_sum, range_eq_Ico, sum_eq_sum_Ico_succ_bot (Nat.succ_pos L)]

/-- Expectation of `mlmcLevelSampleMean`: when $m_\ell \ge 1$ and the level-$\ell$ samples are
integrable with mean $\mathbb{E}[\Delta_\ell g]$, $\mathbb{E}[Y_\ell]$ equals $\mathbb{E}[g_0]$
for $\ell = 0$ and $\mathbb{E}[g_\ell - g_{\ell-1}]$ for $\ell > 0$. -/
theorem integral_mlmcLevelSampleMean_eq {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {m : ℕ → ℕ} {Ydiff : ℕ → ℕ → Ω → ℝ} {gHat : ℕ → Ω → ℝ} {ℓ : ℕ}
    (hm : 1 ≤ m ℓ) (hint : ∀ i < m ℓ, Integrable (Ydiff ℓ i) μ)
    (hmean : ∀ i < m ℓ, ∫ ω, Ydiff ℓ i ω ∂μ = ∫ ω, ProbabilityTheory.mlmcLevelDiff gHat ℓ ω ∂μ) :
    ∫ ω, mlmcLevelSampleMean m Ydiff ℓ ω ∂μ =
      if ℓ = 0 then ∫ ω, gHat 0 ω ∂μ else ∫ ω, (gHat ℓ ω - gHat (ℓ - 1) ω) ∂μ := by
  have heq : (fun ω ↦ mlmcLevelSampleMean m Ydiff ℓ ω) =
      fun ω ↦ ProbabilityTheory.mcSampleMean (m ℓ) (fun i ↦ Ydiff ℓ i ω) := by
    ext ω
    exact mlmcLevelSampleMean_def m Ydiff ℓ ω
  rw [heq, ProbabilityTheory.integral_mcSampleMean_eq hm hint hmean]
  rcases eq_or_ne ℓ 0 with rfl | hℓ
  · simp [ProbabilityTheory.mlmcLevelDiff_zero]
  · have hfun : ProbabilityTheory.mlmcLevelDiff gHat ℓ =
        fun ω ↦ gHat ℓ ω - gHat (ℓ - 1) ω := by
      ext ω
      exact ProbabilityTheory.mlmcLevelDiff_of_pos gHat (Nat.pos_of_ne_zero hℓ) ω
    rw [ite_eq_right_iff.mpr fun h0 ↦ False.elim (hℓ h0), hfun]

/-- Unbiasedness of `mlmcFullEstimator` for $\mathbb{E}[g_L]$ when $m_\ell \ge 1$ and all level
samples have mean $\mathbb{E}[\Delta_\ell g]$ for $0 \le \ell \le L$. -/
theorem integral_mlmcFullEstimator_eq {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    (L : ℕ) {m : ℕ → ℕ} {Ydiff : ℕ → ℕ → Ω → ℝ} {gHat : ℕ → Ω → ℝ}
    (hm : ∀ ℓ ≤ L, 1 ≤ m ℓ)
    (hintG : ∀ ℓ ≤ L, Integrable (gHat ℓ) μ)
    (hintY : ∀ ℓ ≤ L, ∀ i < m ℓ, Integrable (Ydiff ℓ i) μ)
    (hmean : ∀ ℓ ≤ L, ∀ i < m ℓ,
      ∫ ω, Ydiff ℓ i ω ∂μ = ∫ ω, ProbabilityTheory.mlmcLevelDiff gHat ℓ ω ∂μ) :
    ∫ ω, mlmcFullEstimator L m Ydiff ω ∂μ = ∫ ω, gHat L ω ∂μ := by
  have heq : mlmcFullEstimator L m Ydiff =
      ProbabilityTheory.randomMLMCEstimator (L + 1) m Ydiff := by
    ext ω
    exact mlmcFullEstimator_def L m Ydiff ω
  rw [heq]
  simpa using ProbabilityTheory.integral_randomMLMCEstimator_eq (L := L + 1)
    (Nat.le_add_left 1 L) (fun ℓ hℓ ↦ hm ℓ (Nat.lt_succ_iff.mp hℓ))
    (fun ℓ hℓ ↦ hintG ℓ (Nat.lt_succ_iff.mp hℓ))
    (fun ℓ hℓ ↦ hintY ℓ (Nat.lt_succ_iff.mp hℓ))
    (fun ℓ hℓ ↦ hmean ℓ (Nat.lt_succ_iff.mp hℓ))

/-- Variance of the single-level sample mean `mlmcLevelSampleMean`: for $m_\ell \ge 1$ and pairwise
independent $L^2(\mu)$ samples at level $\ell$ with variance $V_\ell$,
$\mathrm{Var}_\mu(Y_\ell) = m_\ell^{-1} V_\ell$. -/
theorem variance_mlmcLevelSampleMean_eq {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {m : ℕ → ℕ} {Ydiff : ℕ → ℕ → Ω → ℝ} {V : ℕ → ℝ} {ℓ : ℕ}
    (hm : 1 ≤ m ℓ) (hmem : ∀ i < m ℓ, MemLp (Ydiff ℓ i) 2 μ)
    (hindep : (↑(range (m ℓ)) : Set ℕ).Pairwise
      (fun i j ↦ ProbabilityTheory.IndepFun (Ydiff ℓ i) (Ydiff ℓ j) μ))
    (hvar : ∀ i < m ℓ, ProbabilityTheory.variance (Ydiff ℓ i) μ = V ℓ) :
    ProbabilityTheory.variance (mlmcLevelSampleMean m Ydiff ℓ) μ = (m ℓ : ℝ)⁻¹ * V ℓ := by
  have h_eq : mlmcLevelSampleMean m Ydiff ℓ =
      (m ℓ : ℝ)⁻¹ • ∑ i ∈ range (m ℓ), Ydiff ℓ i := by
    ext ω
    simp [mlmcLevelSampleMean_apply]
  rw [h_eq, ProbabilityTheory.variance_smul,
    ProbabilityTheory.IndepFun.variance_sum
      (fun i hi ↦ hmem i (mem_range.mp hi)) hindep]
  have hsum : ∑ i ∈ range (m ℓ), ProbabilityTheory.variance (Ydiff ℓ i) μ =
      (m ℓ : ℝ) * V ℓ := by
    rw [sum_congr rfl fun i hi ↦ hvar i (mem_range.mp hi), sum_const, card_range, nsmul_eq_mul]
  rw [hsum]
  have hm_ne : (m ℓ : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  field_simp [hm_ne]

/-- Index pair $(\ell, i)$ for sample $i$ at MLMC level $\ell$. -/
abbrev LevelSampleIdx : Type := Σ _ : ℕ, ℕ

/-- Variance of the full multilevel estimator `mlmcFullEstimator`: for $m_\ell \ge 1$ and
pairwise independent $L^2(\mu)$ samples across all levels $0 \le \ell \le L$ with level variances
$V_\ell$, $\mathrm{Var}_\mu(Y) = \sum_{\ell=0}^L m_\ell^{-1} V_\ell$. -/
theorem variance_mlmcFullEstimator_eq {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    (L : ℕ) {m : ℕ → ℕ} {Ydiff : ℕ → ℕ → Ω → ℝ} {V : ℕ → ℝ}
    (hm : ∀ ℓ ≤ L, 1 ≤ m ℓ)
    (hmem : ∀ ℓ ≤ L, ∀ i < m ℓ, MemLp (Ydiff ℓ i) 2 μ)
    (hindep : (↑((range (L + 1)).sigma (fun ℓ ↦ range (m ℓ))) : Set LevelSampleIdx).Pairwise
      (fun p q ↦ ProbabilityTheory.IndepFun (Ydiff p.1 p.2) (Ydiff q.1 q.2) μ))
    (hvar : ∀ ℓ ≤ L, ∀ i < m ℓ, ProbabilityTheory.variance (Ydiff ℓ i) μ = V ℓ) :
    ProbabilityTheory.variance (mlmcFullEstimator L m Ydiff) μ =
      ∑ ℓ ∈ range (L + 1), (m ℓ : ℝ)⁻¹ * V ℓ := by
  have heq : mlmcFullEstimator L m Ydiff =
      ProbabilityTheory.randomMLMCEstimator (L + 1) m Ydiff := by
    ext ω
    exact mlmcFullEstimator_def L m Ydiff ω
  rw [heq, ProbabilityTheory.variance_randomMLMCEstimator_eq
    (fun ℓ hℓ ↦ hm ℓ (Nat.lt_succ_iff.mp hℓ))
    (fun ℓ hℓ ↦ hmem ℓ (Nat.lt_succ_iff.mp hℓ))
    hindep
    (fun ℓ hℓ ↦ hvar ℓ (Nat.lt_succ_iff.mp hℓ))]
  refine sum_congr rfl fun ℓ _hℓ ↦ ?_
  rw [div_eq_inv_mul]

/-- Bias--variance decomposition of the mean squared error for `mlmcFullEstimator` on a
probability space: $\mathrm{MSE}(Y, \mathbb{E}[g]) = \mathrm{Var}(Y) + (\mathbb{E}[Y] -
\mathbb{E}[g])^2$. -/
theorem meanSquaredError_mlmcFullEstimator_eq {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] (L : ℕ) {m : ℕ → ℕ} {Ydiff : ℕ → ℕ → Ω → ℝ} (g : Ω → ℝ)
    (hmem : ∀ ℓ ≤ L, ∀ i < m ℓ, MemLp (Ydiff ℓ i) 2 μ) :
    ProbabilityTheory.meanSquaredError (mlmcFullEstimator L m Ydiff) (∫ ω, g ω ∂μ) μ =
      ProbabilityTheory.variance (mlmcFullEstimator L m Ydiff) μ +
        (∫ ω, mlmcFullEstimator L m Ydiff ω ∂μ - ∫ ω, g ω ∂μ) ^ 2 := by
  have hmem_full : MemLp (mlmcFullEstimator L m Ydiff) 2 μ := by
    have heq : mlmcFullEstimator L m Ydiff =
        ProbabilityTheory.randomMLMCEstimator (L + 1) m Ydiff := by
      ext ω
      exact mlmcFullEstimator_def L m Ydiff ω
    rw [heq]
    exact ProbabilityTheory.memLp_randomMLMCEstimator
      (fun ℓ hℓ ↦ hmem ℓ (Nat.lt_succ_iff.mp hℓ))
  rw [ProbabilityTheory.meanSquaredError_eq_variance_add_estimatorBias_sq hmem_full
      (∫ ω, g ω ∂μ),
    ProbabilityTheory.estimatorBias_apply]

private noncomputable def rademacherProb : Measure ℝ :=
  (1 / 2 : ℝ≥0∞) • Measure.dirac 1 + (1 / 2 : ℝ≥0∞) • Measure.dirac (-1)

private lemma isProbabilityMeasure_rademacherProb : IsProbabilityMeasure rademacherProb := by
  refine ⟨?_⟩
  simp [rademacherProb, ENNReal.inv_two_add_inv_two]

private lemma integrable_rademacherProb (f : ℝ → ℝ) : Integrable f rademacherProb :=
  ((integrable_dirac (by simp)).smul_measure (by norm_num)).add_measure
    ((integrable_dirac (by simp)).smul_measure (by norm_num))

private lemma integral_rademacherProb (f : ℝ → ℝ) :
    ∫ x, f x ∂rademacherProb = (1 / 2 : ℝ) * f 1 + (1 / 2 : ℝ) * f (-1) := by
  rw [rademacherProb, integral_add_measure
      ((integrable_dirac (by simp)).smul_measure (by norm_num))
      ((integrable_dirac (by simp)).smul_measure (by norm_num)),
    integral_smul_measure, integral_smul_measure, integral_dirac, integral_dirac,
    smul_eq_mul, smul_eq_mul]
  norm_num

private lemma variance_id_rademacherProb :
    ProbabilityTheory.variance (id : ℝ → ℝ) rademacherProb = 1 := by
  have hprob : IsProbabilityMeasure rademacherProb := isProbabilityMeasure_rademacherProb
  have hmean : ∫ y, y ∂rademacherProb = 0 := by
    rw [integral_rademacherProb]
    norm_num
  rw [ProbabilityTheory.variance_eq_integral measurable_id.aemeasurable]
  simp only [id_eq, hmean, sub_zero, integral_rademacherProb]
  norm_num

/-- Counterexample refuting the subscript typo $\mathbb{V}[Y_\ell] = \sum_{\ell=0}^L m_\ell^{-1}
V_\ell$ on a genuine Rademacher infinite-product probability space with $L = 1$, $m_0 = m_1 = 1$,
and $V_0 = V_1 = 1$: $\mathbb{V}[Y_0] = 1 \neq 2 = \sum_{\ell=0}^1 m_\ell^{-1} V_\ell$. -/
theorem erratum_def1_variance_subscript_counterexample :
    ∃ (Ω : Type) (mΩ : MeasurableSpace Ω) (μ : @Measure Ω mΩ)
      (gHat : ℕ → Ω → ℝ) (Ydiff : ℕ → ℕ → Ω → ℝ) (m : ℕ → ℕ) (V : ℕ → ℝ),
      IsProbabilityMeasure μ ∧
      m 0 = 1 ∧ m 1 = 1 ∧ V 0 = 1 ∧ V 1 = 1 ∧
      (∀ ℓ, Integrable (gHat ℓ) μ) ∧
      (∀ ℓ i, MemLp (Ydiff ℓ i) 2 μ) ∧
      Pairwise (fun p q : LevelSampleIdx ↦
        ProbabilityTheory.IndepFun (Ydiff p.1 p.2) (Ydiff q.1 q.2) μ) ∧
      (∀ ℓ i, ∫ ω, Ydiff ℓ i ω ∂μ = ∫ ω, ProbabilityTheory.mlmcLevelDiff gHat ℓ ω ∂μ) ∧
      (∀ ℓ i, ProbabilityTheory.variance (Ydiff ℓ i) μ = V ℓ) ∧
      (∀ ℓ ≤ 1, ProbabilityTheory.variance (ProbabilityTheory.mlmcLevelDiff gHat ℓ) μ = V ℓ) ∧
      ProbabilityTheory.variance (mlmcLevelSampleMean m Ydiff 0) μ = 1 ∧
      ProbabilityTheory.variance (mlmcLevelSampleMean m Ydiff 0) μ ≠
        ∑ ℓ ∈ range 2, (m ℓ : ℝ)⁻¹ * V ℓ := by
  have hprob_rad : IsProbabilityMeasure rademacherProb := isProbabilityMeasure_rademacherProb
  let Ω : Type := LevelSampleIdx → ℝ
  let μ : Measure Ω := Measure.infinitePi (fun _p : LevelSampleIdx ↦ rademacherProb)
  let gHat : ℕ → Ω → ℝ := fun ℓ ω ↦ if ℓ = 0 then ω ⟨2, 0⟩ else ω ⟨2, 0⟩ + ω ⟨2, 1⟩
  let Ydiff : ℕ → ℕ → Ω → ℝ := fun ℓ i ω ↦ ω ⟨ℓ, i⟩
  let m : ℕ → ℕ := fun _ℓ ↦ 1
  let V : ℕ → ℝ := fun _ℓ ↦ 1
  have hmp : ∀ p : LevelSampleIdx, MeasurePreserving (Function.eval p) μ rademacherProb :=
    fun p ↦ measurePreserving_eval_infinitePi (fun _q : LevelSampleIdx ↦ rademacherProb) p
  have hindep_coord : ProbabilityTheory.iIndepFun (fun (p : LevelSampleIdx) ω ↦ ω p) μ :=
    ProbabilityTheory.iIndepFun_infinitePi
      (X := fun (_p : LevelSampleIdx) (x : ℝ) ↦ x) (fun _p ↦ measurable_id)
  have hmem_coord : ∀ p : LevelSampleIdx, MemLp (fun ω : Ω ↦ ω p) 2 μ := fun p ↦
    ((memLp_two_iff_integrable_sq measurable_id.aestronglyMeasurable).mpr
      (integrable_rademacherProb _)).comp_measurePreserving (hmp p)
  have hint_coord : ∀ p : LevelSampleIdx, Integrable (fun ω : Ω ↦ ω p) μ :=
    fun p ↦ (hmem_coord p).integrable one_le_two
  have hmean_coord : ∀ p : LevelSampleIdx, ∫ ω, ω p ∂μ = 0 := by
    intro p
    have hmap : ∫ ω, id (Function.eval p ω) ∂μ =
        ∫ y, id y ∂(Measure.map (Function.eval p) μ) :=
      (integral_map (μ := μ) (φ := Function.eval p) (f := id)
        (measurable_pi_apply p).aemeasurable measurable_id.aestronglyMeasurable).symm
    change ∫ ω, id (Function.eval p ω) ∂μ = 0
    rw [hmap, (hmp p).map_eq, integral_rademacherProb]; norm_num
  have hvar_coord : ∀ p : LevelSampleIdx,
      ProbabilityTheory.variance (fun ω : Ω ↦ ω p) μ = 1 := by
    intro p
    rw [← variance_id_rademacherProb, ← (hmp p).map_eq, ProbabilityTheory.variance_map
      measurable_id.aemeasurable (measurable_pi_apply p).aemeasurable]
    rfl
  have hintG : ∀ ℓ, Integrable (gHat ℓ) μ := by
    intro ℓ
    rcases eq_or_ne ℓ 0 with rfl | hℓ
    · exact hint_coord ⟨2, 0⟩
    · rw [show gHat ℓ = fun ω ↦ ω ⟨2, 0⟩ + ω ⟨2, 1⟩ by ext ω; simp [gHat, hℓ]]
      exact (hint_coord ⟨2, 0⟩).add (hint_coord ⟨2, 1⟩)
  have hmemY : ∀ ℓ i, MemLp (Ydiff ℓ i) 2 μ := fun ℓ i ↦ hmem_coord ⟨ℓ, i⟩
  have hindepY : Pairwise (fun p q : LevelSampleIdx ↦
      ProbabilityTheory.IndepFun (Ydiff p.1 p.2) (Ydiff q.1 q.2) μ) :=
    fun _p _q hpq ↦ hindep_coord.indepFun hpq
  have hdiff0 : ProbabilityTheory.mlmcLevelDiff gHat 0 = fun ω : Ω ↦ ω ⟨2, 0⟩ := by
    ext ω; simp [ProbabilityTheory.mlmcLevelDiff_zero, gHat]
  have hdiff1 : ProbabilityTheory.mlmcLevelDiff gHat 1 = fun ω : Ω ↦ ω ⟨2, 1⟩ := by
    ext ω; simp [ProbabilityTheory.mlmcLevelDiff_succ, gHat]
  have hmeanY : ∀ ℓ i, ∫ ω, Ydiff ℓ i ω ∂μ =
      ∫ ω, ProbabilityTheory.mlmcLevelDiff gHat ℓ ω ∂μ := by
    intro ℓ i; rw [hmean_coord ⟨ℓ, i⟩]
    rcases ℓ with _ | _ | k
    · rw [hdiff0, hmean_coord ⟨2, 0⟩]
    · rw [hdiff1, hmean_coord ⟨2, 1⟩]
    · rw [show ProbabilityTheory.mlmcLevelDiff gHat (k + 2) = fun _ω : Ω ↦ (0 : ℝ) by
        ext ω; simp [ProbabilityTheory.mlmcLevelDiff_succ, gHat], integral_zero]
  have hvarY : ∀ ℓ i, ProbabilityTheory.variance (Ydiff ℓ i) μ = V ℓ :=
    fun ℓ i ↦ hvar_coord ⟨ℓ, i⟩
  have hvarG : ∀ ℓ ≤ 1,
      ProbabilityTheory.variance (ProbabilityTheory.mlmcLevelDiff gHat ℓ) μ = V ℓ := by
    intro ℓ hℓ
    rcases ℓ with _ | _ | k
    · rw [hdiff0, hvar_coord ⟨2, 0⟩]
    · rw [hdiff1, hvar_coord ⟨2, 1⟩]
    · omega
  have hvarY0 : ProbabilityTheory.variance (mlmcLevelSampleMean m Ydiff 0) μ = 1 := by
    simpa [m, V] using variance_mlmcLevelSampleMean_eq (m := m) (Ydiff := Ydiff) (V := V) (ℓ := 0)
      le_rfl (fun i _hi ↦ hmemY 0 i)
      (fun i _hi j _hj hij ↦ hindepY (fun h ↦ hij (eq_of_heq (Sigma.mk.inj h).2)))
      (fun i _hi ↦ hvarY 0 i)
  have hne : ProbabilityTheory.variance (mlmcLevelSampleMean m Ydiff 0) μ ≠
      ∑ ℓ ∈ range 2, (m ℓ : ℝ)⁻¹ * V ℓ := by
    rw [hvarY0, sum_range_succ, sum_range_one]; simp only [m, V]; norm_num
  exact ⟨Ω, inferInstance, μ, gHat, Ydiff, m, V, inferInstance,
    rfl, rfl, rfl, rfl, hintG, hmemY, hindepY, hmeanY, hvarY, hvarG, hvarY0, hne⟩

end LevelEstimatorsAndMSE

section MLMCComplexityTheorem

/-- Multilevel Monte Carlo complexity theorem: on a probability space $(\Omega, \mu)$ in spatial
dimension $d \ge 1$ with positive weak-convergence, strong-convergence, and work-growth rates
$\alpha, \beta, \gamma > 0$ satisfying $\alpha \ge \frac{1}{2}\min(\beta, \gamma d)$, weak
bias $|\mathbb{E}[g_\ell - g]| \le c_1 2^{-\alpha \ell}$, correction variance
$V_\ell \le c_2 2^{-\beta \ell}$, and level work $0 \le S_\ell \le c_3 2^{d \gamma \ell}$, there
exists $c_4 > 0$ such that for every tolerance $\varepsilon \in (0, e^{-1})$, some finest level $L$
and positive sample counts $m_\ell \ge 1$ ($0 \le \ell \le L$) achieve mean squared error
$< \varepsilon^2$ at total work $\sum_{\ell=0}^L m_\ell S_\ell \le c_4 g(\alpha, \beta, d\gamma,
\varepsilon)$. -/
theorem costMLMC_theorem
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {d : ℕ} (hd : 0 < d) {α β γ c₁ c₂ c₃ : ℝ}
    (hα : 0 < α) (hβ : 0 < β) (hγ : 0 < γ)
    (hc₁ : 0 < c₁) (hc₂ : 0 < c₂) (hc₃ : 0 < c₃)
    (hαMin : min β (γ * (d : ℝ)) / 2 ≤ α)
    {g : Ω → ℝ} {gHat : ℕ → Ω → ℝ} {Ydiff : ℕ → ℕ → Ω → ℝ} {V S : ℕ → ℝ}
    (hintG : Integrable g μ) (hintGHat : ∀ ℓ, Integrable (gHat ℓ) μ)
    (hmem : ∀ ℓ i, MemLp (Ydiff ℓ i) 2 μ)
    (hindep : Pairwise (fun p q : LevelSampleIdx ↦
      ProbabilityTheory.IndepFun (Ydiff p.1 p.2) (Ydiff q.1 q.2) μ))
    (hmean : ∀ ℓ i, ∫ ω, Ydiff ℓ i ω ∂μ = ∫ ω, ProbabilityTheory.mlmcLevelDiff gHat ℓ ω ∂μ)
    (hvar : ∀ ℓ i, ProbabilityTheory.variance (Ydiff ℓ i) μ = V ℓ)
    (hB : ∀ ℓ, |∫ ω, (gHat ℓ ω - g ω) ∂μ| ≤ c₁ * (2 : ℝ) ^ (-α * (ℓ : ℝ)))
    (hV : ∀ ℓ, V ℓ ≤ c₂ * (2 : ℝ) ^ (-β * (ℓ : ℝ)))
    (hS : ∀ ℓ, 0 ≤ S ℓ ∧ S ℓ ≤ c₃ * (2 : ℝ) ^ ((d : ℝ) * γ * (ℓ : ℝ))) :
    ∃ c₄ > 0, ∀ ε ∈ Set.Ioo 0 (Real.exp (-1)),
      ∃ L : ℕ, ∃ m : ℕ → ℕ,
        (∀ ℓ ≤ L, 1 ≤ m ℓ) ∧
          ProbabilityTheory.meanSquaredError (mlmcFullEstimator L m Ydiff)
            (∫ ω, g ω ∂μ) μ < ε ^ 2 ∧
          ProbabilityTheory.mlmcTotalCost (L + 1) (fun ℓ ↦ (m ℓ : ℝ)) S ≤
            c₄ * (if (d : ℝ) * γ < β then ε ^ (-(2 : ℝ))
              else if β = (d : ℝ) * γ then ε ^ (-(2 : ℝ)) * (Real.log ε) ^ 2
              else ε ^ (-(2 + ((d : ℝ) * γ - β) / α))) := by
  let w : ℝ := (d : ℝ) * γ
  have hw : 0 < w := mul_pos (Nat.cast_pos.mpr hd) hγ
  have hαMin' : min β w / 2 ≤ α := by simpa [w, mul_comm] using hαMin
  let M₁ : ℝ := max (Real.sqrt 2 * c₁) 2
  have hM₁_gt_one : 1 < M₁ := lt_of_lt_of_le one_lt_two (le_max_right _ _)
  have hM₁_pos : 0 < M₁ := lt_trans zero_lt_one hM₁_gt_one
  let K : ℝ := (1 + Real.log M₁) / (α * Real.log 2) + 2
  have hK_pos : 0 < K :=
    add_pos (div_pos (add_pos zero_lt_one (Real.log_pos hM₁_gt_one))
      (mul_pos hα (Real.log_pos one_lt_two))) zero_lt_two
  let A : ℝ := 2 * M₁ ^ (1 / α)
  have hA_pos : 0 < A := by positivity
  let L_fn : ℝ → ℕ := fun ε ↦ Nat.floor (Real.logb 2 (Real.sqrt 2 * c₁ / ε) / α) + 1
  let Vtilde : ℕ → ℝ := fun ℓ ↦ c₂ * (2 : ℝ) ^ (-β * (ℓ : ℝ))
  let Stilde : ℕ → ℝ := fun ℓ ↦ c₃ * (2 : ℝ) ^ (w * (ℓ : ℝ))
  let m_fn : ℝ → ℕ → ℕ :=
    fun ε ↦ ProbabilityTheory.mlmcOptimalSampleCount (L_fn ε + 1) (ε ^ 2) Vtilde Stilde
  have hsqrt_eq : ∀ ℓ : ℕ, Real.sqrt (Vtilde ℓ * Stilde ℓ) =
      Real.sqrt (c₂ * c₃) * (2 : ℝ) ^ (((w - β) / 2) * (ℓ : ℝ)) := by
    intro ℓ
    have hprod : Vtilde ℓ * Stilde ℓ = (c₂ * c₃) * ((2 : ℝ) ^ (((w - β) / 2) * (ℓ : ℝ))) ^ 2 := by
      dsimp [Vtilde, Stilde]
      rw [← Real.rpow_natCast ((2 : ℝ) ^ _), ← Real.rpow_mul zero_le_two,
        mul_mul_mul_comm, ← Real.rpow_add zero_lt_two]
      congr 2; push_cast; ring
    rw [hprod, Real.sqrt_mul (mul_pos hc₂ hc₃).le, Real.sqrt_sq (Real.rpow_nonneg zero_le_two _)]
  have hL_le_logb : ∀ ε ∈ Set.Ioo 0 (Real.exp (-1)),
      (L_fn ε : ℝ) ≤ Real.logb 2 (M₁ / ε) / α + 1 := by
    intro ε hε
    have hε0 : 0 < ε := hε.1
    have hε1 : ε < 1 := lt_trans hε.2 (Real.exp_lt_one_iff.mpr (by norm_num))
    have hlogb_le : Real.logb 2 (Real.sqrt 2 * c₁ / ε) ≤ Real.logb 2 (M₁ / ε) :=
      Real.logb_le_logb_of_le one_lt_two
        (div_pos (mul_pos (Real.sqrt_pos.mpr zero_lt_two) hc₁) hε0)
        (div_le_div_of_nonneg_right (le_max_left _ _) hε0.le)
    have hx_nonneg : 0 ≤ Real.logb 2 (M₁ / ε) / α := div_nonneg
      (Real.logb_nonneg one_lt_two ((one_le_div hε0).mpr (le_trans hε1.le hM₁_gt_one.le))) hα.le
    dsimp [L_fn]; rw [Nat.cast_add, Nat.cast_one]
    linarith [(Nat.cast_le.mpr (Nat.floor_mono
      (div_le_div_of_nonneg_right hlogb_le hα.le))).trans (Nat.floor_le hx_nonneg)]
  have hL_add_le : ∀ ε ∈ Set.Ioo 0 (Real.exp (-1)),
      (L_fn ε : ℝ) + 1 ≤ K * (-Real.log ε) := by
    intro ε hε
    have hε0 : 0 < ε := hε.1
    have hneg_log_gt_one : 1 < -Real.log ε := by
      have hlt := Real.log_lt_log hε0 hε.2; rw [Real.log_exp] at hlt; linarith
    have hconst_nonneg : 0 ≤ Real.log M₁ / (α * Real.log 2) + 2 :=
      add_nonneg (div_nonneg (Real.log_nonneg hM₁_gt_one.le)
        (mul_pos hα (Real.log_pos one_lt_two)).le) zero_le_two
    have hlogb_eq : Real.logb 2 (M₁ / ε) / α =
        (-Real.log ε) / (α * Real.log 2) + Real.log M₁ / (α * Real.log 2) := by
      rw [Real.logb, Real.log_div hM₁_pos.ne' hε0.ne']; ring
    calc (L_fn ε : ℝ) + 1
        ≤ (-Real.log ε) / (α * Real.log 2) + (Real.log M₁ / (α * Real.log 2) + 2) := by
          linarith [hL_le_logb ε hε, hlogb_eq]
      _ ≤ (-Real.log ε) / (α * Real.log 2) +
            (Real.log M₁ / (α * Real.log 2) + 2) * (-Real.log ε) := by
          gcongr; exact le_mul_of_one_le_right hconst_nonneg hneg_log_gt_one.le
      _ = K * (-Real.log ε) := by dsimp [K]; ring
  have h2L_rpow : ∀ {p : ℝ} (hp : 0 < p) {ε : ℝ} (hε : ε ∈ Set.Ioo 0 (Real.exp (-1))),
      ((2 : ℝ) ^ (L_fn ε : ℝ)) ^ p ≤ A ^ p * ε ^ (-(p / α)) := by
    intro p hp ε hε
    have hε0 : 0 < ε := hε.1
    have h2L : (2 : ℝ) ^ (L_fn ε : ℝ) ≤ A * ε ^ (-(1 / α)) := by
      calc (2 : ℝ) ^ (L_fn ε : ℝ)
          ≤ (2 : ℝ) ^ (Real.logb 2 (M₁ / ε) / α + 1) :=
            Real.rpow_le_rpow_of_exponent_le one_le_two (hL_le_logb ε hε)
        _ = 2 * ((2 : ℝ) ^ Real.logb 2 (M₁ / ε)) ^ (1 / α) := by
            rw [Real.rpow_add zero_lt_two, Real.rpow_one, mul_comm 2, div_eq_mul_one_div,
              Real.rpow_mul zero_le_two]
        _ = 2 * (M₁ ^ (1 / α) / ε ^ (1 / α)) := by
            rw [Real.rpow_logb zero_lt_two (by norm_num) (div_pos hM₁_pos hε0),
              Real.div_rpow hM₁_pos.le hε0.le]
        _ = A * ε ^ (-(1 / α)) := by
            rw [Real.rpow_neg hε0.le, div_eq_mul_inv]; dsimp [A]; ring
    have h1 := Real.rpow_le_rpow (Real.rpow_nonneg zero_le_two _) h2L hp.le
    rw [Real.mul_rpow hA_pos.le (Real.rpow_nonneg hε0.le _), ← Real.rpow_mul hε0.le,
      show -(1 / α) * p = -(p / α) by ring] at h1
    exact h1
  have hrpow_dom : ∀ ε ∈ Set.Ioo 0 (Real.exp (-1)),
      ε ^ (-(w / α)) ≤ ProbabilityTheory.gilesCostFactor α β w ε := by
    intro ε hε
    rcases le_or_gt w β with hle | hgt
    · exact ProbabilityTheory.rpow_neg_div_le_gilesCostFactor hα hαMin' hε
    · have hε0 : 0 < ε := hε.1
      have hε1 : ε < 1 := lt_trans hε.2 (Real.exp_lt_one_iff.mpr (by norm_num))
      rw [ProbabilityTheory.gilesCostFactor_of_gt α hgt]
      have hmin : β / 2 ≤ α := by simpa [min_eq_left hgt.le] using hαMin'
      have hβα_pos : 0 < β / α := div_pos hβ hα
      have hαβ_ge : 1 / 2 ≤ α / β := by
        rw [← inv_div β α, ← one_div]
        exact one_div_le_one_div_of_le hβα_pos ((div_le_iff₀ hα).mpr (by linarith))
      have hβα : β / α ≤ 2 := by
        have hinv := inv_anti₀ (by norm_num : (0 : ℝ) < 1 / 2) hαβ_ge
        rwa [inv_div, one_div, inv_inv] at hinv
      exact Real.rpow_le_rpow_of_exponent_ge hε0 hε1.le
        (neg_le_neg (by linarith [show w / α = β / α + (w - β) / α by ring]))
  have hterm1 : ∃ C₁ > 0, ∀ ε ∈ Set.Ioo 0 (Real.exp (-1)),
      (2 / ε ^ 2) * (∑ ℓ ∈ range (L_fn ε + 1), Real.sqrt (Vtilde ℓ * Stilde ℓ)) ^ 2 ≤
        C₁ * ProbabilityTheory.gilesCostFactor α β w ε := by
    have hpref : ∀ ε : ℝ, 0 < ε →
        ∀ S : ℝ, (2 / ε ^ 2) * (c₂ * c₃ * S) = (2 * c₂ * c₃ * ε ^ (-(2 : ℝ))) * S := by
      intro ε hε0 S; rw [Real.rpow_neg hε0.le, Real.rpow_two]; ring
    rcases lt_trichotomy w β with hlt | heq | hgt
    · have hden : 0 < 1 - (2 : ℝ) ^ ((w - β) / 2) :=
        sub_pos.mpr (Real.rpow_lt_one_of_one_lt_of_neg one_lt_two (by linarith))
      refine ⟨2 * c₂ * c₃ * ((1 - (2 : ℝ) ^ ((w - β) / 2))⁻¹) ^ 2, by positivity, fun ε hε ↦ ?_⟩
      have hε0 : 0 < ε := hε.1
      rw [ProbabilityTheory.gilesCostFactor_of_lt α hlt, sum_congr rfl fun ℓ _hℓ ↦ hsqrt_eq ℓ,
        ← mul_sum, mul_pow, Real.sq_sqrt (mul_pos hc₂ hc₃).le, hpref ε hε0]
      have hS_sq : (∑ ℓ ∈ range (L_fn ε + 1), (2 : ℝ) ^ (((w - β) / 2) * (ℓ : ℝ))) ^ 2 ≤
          ((1 - (2 : ℝ) ^ ((w - β) / 2))⁻¹) ^ 2 :=
        pow_le_pow_left₀ (sum_nonneg fun _ℓ _hℓ ↦ Real.rpow_nonneg zero_le_two _)
          (ProbabilityTheory.sum_range_two_pow_mul_le_of_neg (L_fn ε) (by linarith)) 2
      have h := mul_le_mul_of_nonneg_left hS_sq (by positivity : 0 ≤ 2 * c₂ * c₃ * ε ^ (-(2 : ℝ)))
      linarith
    · refine ⟨2 * c₂ * c₃ * K ^ 2, by positivity, fun ε hε ↦ ?_⟩
      have hε0 : 0 < ε := hε.1
      rw [ProbabilityTheory.gilesCostFactor_of_eq α heq.symm, sum_congr rfl fun ℓ _hℓ ↦ hsqrt_eq ℓ]
      simp only [show (w - β) / 2 = 0 by linarith, zero_mul, Real.rpow_zero, mul_one,
        sum_const, card_range, nsmul_eq_mul, mul_pow, Nat.cast_add, Nat.cast_one,
        Real.sq_sqrt (mul_pos hc₂ hc₃).le]
      rw [show (2 / ε ^ 2) * (((L_fn ε : ℝ) + 1) ^ 2 * (c₂ * c₃)) =
        (2 * c₂ * c₃ * ε ^ (-(2 : ℝ))) * ((L_fn ε : ℝ) + 1) ^ 2 by
          rw [Real.rpow_neg hε0.le, Real.rpow_two]; ring]
      have hL_sq : ((L_fn ε : ℝ) + 1) ^ 2 ≤ K ^ 2 * (Real.log ε) ^ 2 := by
        calc ((L_fn ε : ℝ) + 1) ^ 2
            ≤ (K * (-Real.log ε)) ^ 2 := pow_le_pow_left₀ (by positivity) (hL_add_le ε hε) 2
          _ = K ^ 2 * (Real.log ε) ^ 2 := by ring
      have h := mul_le_mul_of_nonneg_left hL_sq (by positivity : 0 ≤ 2 * c₂ * c₃ * ε ^ (-(2 : ℝ)))
      linarith
    · have hden : 0 < (2 : ℝ) ^ ((w - β) / 2) - 1 :=
        sub_pos.mpr (Real.one_lt_rpow one_lt_two (by linarith))
      let R : ℝ := (2 : ℝ) ^ ((w - β) / 2) / ((2 : ℝ) ^ ((w - β) / 2) - 1)
      refine ⟨2 * c₂ * c₃ * R ^ 2 * A ^ (w - β), by positivity, fun ε hε ↦ ?_⟩
      have hε0 : 0 < ε := hε.1
      rw [ProbabilityTheory.gilesCostFactor_of_gt α hgt, sum_congr rfl fun ℓ _hℓ ↦ hsqrt_eq ℓ,
        ← mul_sum, mul_pow, Real.sq_sqrt (mul_pos hc₂ hc₃).le, hpref ε hε0]
      have hS_sq : (∑ ℓ ∈ range (L_fn ε + 1), (2 : ℝ) ^ (((w - β) / 2) * (ℓ : ℝ))) ^ 2 ≤
          R ^ 2 * ((2 : ℝ) ^ (L_fn ε : ℝ)) ^ (w - β) := by
        have h1 := pow_le_pow_left₀ (sum_nonneg fun _ℓ _hℓ ↦ Real.rpow_nonneg zero_le_two _)
          (ProbabilityTheory.sum_range_two_pow_mul_le_of_pos (L_fn ε) (r := (w - β) / 2)
            (by linarith)) 2
        have hpow_sq : ((2 : ℝ) ^ (((w - β) / 2) * (L_fn ε : ℝ))) ^ 2 =
            ((2 : ℝ) ^ (L_fn ε : ℝ)) ^ (w - β) := by
          rw [← Real.rpow_natCast ((2 : ℝ) ^ _), ← Real.rpow_mul zero_le_two,
            ← Real.rpow_mul zero_le_two]
          congr 1; push_cast; ring
        rwa [mul_pow, hpow_sq] at h1
      have hcomb_exp : ε ^ (-(2 : ℝ)) * ε ^ (-((w - β) / α)) = ε ^ (-(2 + (w - β) / α)) := by
        rw [← Real.rpow_add hε0]; congr 1; ring
      calc (2 * c₂ * c₃ * ε ^ (-(2 : ℝ))) * (∑ ℓ ∈ range (L_fn ε + 1),
              (2 : ℝ) ^ (((w - β) / 2) * (ℓ : ℝ))) ^ 2
          ≤ (2 * c₂ * c₃ * ε ^ (-(2 : ℝ))) * (R ^ 2 * ((2 : ℝ) ^ (L_fn ε : ℝ)) ^ (w - β)) :=
            mul_le_mul_of_nonneg_left hS_sq (by positivity)
        _ = 2 * c₂ * c₃ * R ^ 2 * ε ^ (-(2 : ℝ)) * ((2 : ℝ) ^ (L_fn ε : ℝ)) ^ (w - β) := by ring
        _ ≤ 2 * c₂ * c₃ * R ^ 2 * ε ^ (-(2 : ℝ)) * (A ^ (w - β) * ε ^ (-((w - β) / α))) :=
            mul_le_mul_of_nonneg_left (h2L_rpow (sub_pos.mpr hgt) hε) (by positivity)
        _ = 2 * c₂ * c₃ * R ^ 2 * A ^ (w - β) * ε ^ (-(2 + (w - β) / α)) := by
            rw [← hcomb_exp]; ring
  have hden2 : 0 < (2 : ℝ) ^ w - 1 := sub_pos.mpr (Real.one_lt_rpow one_lt_two hw)
  let C₂ : ℝ := c₃ * ((2 : ℝ) ^ w / ((2 : ℝ) ^ w - 1)) * A ^ w
  have hC₂_pos : 0 < C₂ := by positivity
  have hterm2 : ∀ ε ∈ Set.Ioo 0 (Real.exp (-1)),
      ∑ ℓ ∈ range (L_fn ε + 1), Stilde ℓ ≤ C₂ * ProbabilityTheory.gilesCostFactor α β w ε := by
    intro ε hε
    have hpow_w : (2 : ℝ) ^ (w * (L_fn ε : ℝ)) = ((2 : ℝ) ^ (L_fn ε : ℝ)) ^ w := by
      rw [← Real.rpow_mul zero_le_two, mul_comm w (L_fn ε : ℝ)]
    have hratio_w : 0 ≤ (2 : ℝ) ^ w / ((2 : ℝ) ^ w - 1) :=
      div_nonneg (Real.rpow_nonneg zero_le_two _) hden2.le
    calc ∑ ℓ ∈ range (L_fn ε + 1), c₃ * (2 : ℝ) ^ (w * (ℓ : ℝ))
        = c₃ * ∑ ℓ ∈ range (L_fn ε + 1), (2 : ℝ) ^ (w * (ℓ : ℝ)) := by rw [← mul_sum]
      _ ≤ c₃ * ((2 : ℝ) ^ w / ((2 : ℝ) ^ w - 1)) * ((2 : ℝ) ^ (L_fn ε : ℝ)) ^ w := by
          have h := mul_le_mul_of_nonneg_left
            (ProbabilityTheory.sum_range_two_pow_mul_le_of_pos (L_fn ε) hw) hc₃.le
          rw [hpow_w] at h; linarith
      _ ≤ C₂ * ε ^ (-(w / α)) := by
          have h := mul_le_mul_of_nonneg_left (h2L_rpow hw hε) (mul_nonneg hc₃.le hratio_w)
          dsimp [C₂]; linarith
      _ ≤ C₂ * ProbabilityTheory.gilesCostFactor α β w ε :=
          mul_le_mul_of_nonneg_left (hrpow_dom ε hε) hC₂_pos.le
  obtain ⟨C₁, hC₁_pos, hterm1_bound⟩ := hterm1
  refine ⟨C₁ + C₂, add_pos hC₁_pos hC₂_pos, fun ε hε ↦ ?_⟩
  have hε0 : 0 < ε := hε.1
  let L : ℕ := L_fn ε
  let m : ℕ → ℕ := m_fn ε
  have hVtilde_pos : ∀ ℓ < L + 1, 0 < Vtilde ℓ :=
    fun ℓ _hℓ ↦ mul_pos hc₂ (Real.rpow_pos_of_pos zero_lt_two _)
  have hStilde_pos : ∀ ℓ < L + 1, 0 < Stilde ℓ :=
    fun ℓ _hℓ ↦ mul_pos hc₃ (Real.rpow_pos_of_pos zero_lt_two _)
  have hm_pos : ∀ ℓ ≤ L, 1 ≤ m ℓ := fun ℓ hℓ ↦
    ProbabilityTheory.mlmcOptimalSampleCount_pos (Nat.le_add_left 1 L)
      (sq_pos_of_ne_zero hε0.ne') hVtilde_pos hStilde_pos (Nat.lt_succ_of_le hℓ)
  refine ⟨L, m, hm_pos, ?_, ?_⟩
  · have hest : mlmcFullEstimator L m Ydiff =
        ProbabilityTheory.randomMLMCEstimator (L + 1) m Ydiff := by
      ext ω; exact mlmcFullEstimator_def L m Ydiff ω
    have hmse_eq : ProbabilityTheory.meanSquaredError (mlmcFullEstimator L m Ydiff)
        (∫ ω, g ω ∂μ) μ =
        ProbabilityTheory.mlmcTheoreticalMSE (L + 1) (fun ℓ ↦ (m ℓ : ℝ)) V
          (∫ ω, (gHat L ω - g ω) ∂μ) := by
      have h := ProbabilityTheory.meanSquaredError_randomMLMCEstimator_eq_mlmcTheoreticalMSE
        (Nat.le_add_left 1 L) (fun ℓ hℓ ↦ hm_pos ℓ (Nat.lt_succ_iff.mp hℓ))
        (fun ℓ _hℓ ↦ hintGHat ℓ) hintG (fun ℓ _hℓ i _hi ↦ hmem ℓ i) (hindep.set_pairwise _)
        (fun ℓ _hℓ i _hi ↦ hmean ℓ i) (fun ℓ _hℓ i _hi ↦ hvar ℓ i)
      rwa [Nat.add_sub_cancel, ← hest] at h
    have hvar_tilde : ProbabilityTheory.mlmcTotalVariance (L + 1) (fun ℓ ↦ (m ℓ : ℝ)) Vtilde ≤
        ε ^ 2 / 2 :=
      ProbabilityTheory.mlmcTotalVariance_mlmcOptimalSampleCount_le
        (Nat.le_add_left 1 L) (sq_pos_of_ne_zero hε0.ne') hVtilde_pos hStilde_pos
    have hvar_le : ProbabilityTheory.mlmcTotalVariance (L + 1) (fun ℓ ↦ (m ℓ : ℝ)) V ≤
        ProbabilityTheory.mlmcTotalVariance (L + 1) (fun ℓ ↦ (m ℓ : ℝ)) Vtilde := by
      rw [ProbabilityTheory.mlmcTotalVariance_apply, ProbabilityTheory.mlmcTotalVariance_apply]
      exact sum_le_sum fun ℓ _hℓ ↦ div_le_div_of_nonneg_right (hV ℓ) (Nat.cast_nonneg _)
    have hsqrt2 : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr zero_lt_two
    have hlt_L : Real.logb 2 (Real.sqrt 2 * c₁ / ε) / α < (L : ℝ) := by
      dsimp [L, L_fn]; rw [Nat.cast_add, Nat.cast_one]; exact Nat.lt_floor_add_one _
    have hpow : Real.sqrt 2 * c₁ / ε < (2 : ℝ) ^ (α * (L : ℝ)) := by
      have hmono := Real.rpow_lt_rpow_of_exponent_lt one_lt_two ((div_lt_iff₀' hα).mp hlt_L)
      rwa [Real.rpow_logb zero_lt_two (by norm_num)
        (div_pos (mul_pos hsqrt2 hc₁) hε0)] at hmono
    have hpos_pow : 0 < (2 : ℝ) ^ (α * (L : ℝ)) := Real.rpow_pos_of_pos zero_lt_two _
    have hbias_lt : |∫ ω, (gHat L ω - g ω) ∂μ| < ε / Real.sqrt 2 := by
      calc |∫ ω, (gHat L ω - g ω) ∂μ|
          ≤ c₁ * (2 : ℝ) ^ (-α * (L : ℝ)) := hB L
        _ = (ε / Real.sqrt 2) * ((Real.sqrt 2 * c₁ / ε) * ((2 : ℝ) ^ (α * (L : ℝ)))⁻¹) := by
            rw [show -α * (L : ℝ) = -(α * (L : ℝ)) by ring, Real.rpow_neg zero_le_two]
            field_simp [hε0.ne', hsqrt2.ne']
        _ < (ε / Real.sqrt 2) * ((2 : ℝ) ^ (α * (L : ℝ)) * ((2 : ℝ) ^ (α * (L : ℝ)))⁻¹) := by
            gcongr
        _ = ε / Real.sqrt 2 := by rw [mul_inv_cancel₀ hpos_pow.ne', mul_one]
    have hbias_sq : (∫ ω, (gHat L ω - g ω) ∂μ) ^ 2 < ε ^ 2 / 2 := by
      have hsq := pow_lt_pow_left₀ hbias_lt (abs_nonneg _) two_ne_zero
      rwa [sq_abs, div_pow, Real.sq_sqrt zero_le_two] at hsq
    rw [hmse_eq, ProbabilityTheory.mlmcTheoreticalMSE_apply]
    linarith
  · have hcost_le : ProbabilityTheory.mlmcTotalCost (L + 1) (fun ℓ ↦ (m ℓ : ℝ)) S ≤
        ProbabilityTheory.mlmcTotalCost (L + 1) (fun ℓ ↦ (m ℓ : ℝ)) Stilde := by
      rw [ProbabilityTheory.mlmcTotalCost_apply, ProbabilityTheory.mlmcTotalCost_apply]
      exact sum_le_sum fun ℓ _hℓ ↦ mul_le_mul_of_nonneg_left (hS ℓ).2 (Nat.cast_nonneg _)
    have hcost_tilde : ProbabilityTheory.mlmcTotalCost (L + 1) (fun ℓ ↦ (m ℓ : ℝ)) Stilde ≤
        (2 / ε ^ 2) * (∑ ℓ ∈ range (L + 1), Real.sqrt (Vtilde ℓ * Stilde ℓ)) ^ 2 +
          ∑ ℓ ∈ range (L + 1), Stilde ℓ :=
      ProbabilityTheory.mlmcTotalCost_mlmcOptimalSampleCount_le (sq_nonneg ε)
        (fun ℓ hℓ ↦ (hVtilde_pos ℓ hℓ).le) (fun ℓ hℓ ↦ (hStilde_pos ℓ hℓ).le)
    simpa [w, ProbabilityTheory.gilesCostFactor_apply] using
      (by linarith [hcost_le, hcost_tilde, hterm1_bound ε hε, hterm2 ε hε] :
        ProbabilityTheory.mlmcTotalCost (L + 1) (fun ℓ ↦ (m ℓ : ℝ)) S ≤
          (C₁ + C₂) * ProbabilityTheory.gilesCostFactor α β w ε)

/-- Asymptotic domination of the three-regime multilevel Monte Carlo complexity factor by the
single-level Monte Carlo cost $\varepsilon^{-(2 + d\gamma / \alpha)}$ on $\varepsilon \in
(0, e^{-1})$ for $d \ge 1$ and $\alpha, \beta, \gamma > 0$. -/
theorem costMLMC_le_mcCost {d : ℕ} (hd : 0 < d) {α β γ : ℝ}
    (hα : 0 < α) (hβ : 0 < β) (hγ : 0 < γ) :
    ∃ c > 0, ∀ ε ∈ Set.Ioo 0 (Real.exp (-1)),
      (if (d : ℝ) * γ < β then ε ^ (-(2 : ℝ))
        else if β = (d : ℝ) * γ then ε ^ (-(2 : ℝ)) * (Real.log ε) ^ 2
        else ε ^ (-(2 + ((d : ℝ) * γ - β) / α))) ≤
        c * ε ^ (-(2 + (d : ℝ) * γ / α)) := by
  obtain ⟨c, hc_pos, hle⟩ := ProbabilityTheory.exists_gilesCostFactor_le_mcCost
    hα hβ (mul_pos (Nat.cast_pos.mpr hd) hγ)
  refine ⟨c, hc_pos, fun ε hε ↦ ?_⟩
  simpa [ProbabilityTheory.gilesCostFactor_apply] using hle ε hε

end MLMCComplexityTheorem

end Papers.arxiv_2302_07804
