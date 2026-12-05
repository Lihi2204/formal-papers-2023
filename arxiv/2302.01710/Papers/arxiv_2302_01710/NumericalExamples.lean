module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tapas Mondal, Akshay Kumar Ojha, Sabyasachi
   Pani, "Geometric Programming Problems with Triangular and Trapezoidal Two-fold Uncertainty
   Distributions", arXiv:2302.01710, https://arxiv.org/abs/2302.01710. Original paper copyright
   (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2302_01710.ReducedQuantileIntegrals

import Mathlib.Tactic.FinCases

/-!
# Analytical Reduction Examples and Numerical GP Benchmarks

This module formalizes under standard Lean axioms the analytical two-fold reduction examples
(Examples 1 and 2) together with the three-variable posynomial geometric programming benchmark
under both triangular two-fold uncertainty (Case I) and trapezoidal two-fold uncertainty (Case II),
connecting the genuine product uncertainty-space realization (`exists_uncertainGP_of_reducedUDs`)
to the parametric closed-form primal-dual benchmark solution (`benchmarkGP`, `benchmarkPrimalSol`,
`benchmarkOptVal`), verifying all eighteen confidence-level rows ($\gamma = 0.1, 0.2, \ldots, 0.9$),
proving strict monotonicity of the optimal expected objective value and optimal primal decision
coordinates with respect to the confidence level $\gamma \in (0, 1)$, and establishing exact
counterexamples and bounds for the Case II source discrepancies.

## Main declarations

* `Papers.arxiv_2302_01710.example1_tri_opt`, `Papers.arxiv_2302_01710.example1_tri_pes`,
  `Papers.arxiv_2302_01710.example1_tri_exp`, `Papers.arxiv_2302_01710.example2_tra_opt`,
  `Papers.arxiv_2302_01710.example2_tra_pes`, `Papers.arxiv_2302_01710.example2_tra_exp`:
  Concrete piecewise evaluations for Examples 1 and 2.
* `Papers.arxiv_2302_01710.benchmarkAlphaObj`, `Papers.arxiv_2302_01710.benchmarkAlphaIneq`,
  `Papers.arxiv_2302_01710.exists_benchmarkUncertainGP`,
  `Papers.arxiv_2302_01710.strictMonoOn_benchmarkOptVal_invUD`,
  `Papers.arxiv_2302_01710.strictMonoOn_benchmarkPrimalSol_invUD`: Exponent matrices, genuine
  uncertainty-space realization of the three-variable benchmark GP, and strict monotonicity in
  the confidence parameter $\gamma \in (0, 1)$.
* `Papers.arxiv_2302_01710.caseIBeta10UD`, `Papers.arxiv_2302_01710.caseIBeta20UD`,
  `Papers.arxiv_2302_01710.caseIBeta30UD`, `Papers.arxiv_2302_01710.caseIBeta11UD`,
  `Papers.arxiv_2302_01710.caseIBeta10Exp`, `Papers.arxiv_2302_01710.caseIBeta20Exp`,
  `Papers.arxiv_2302_01710.caseIBeta30Exp`,
  `Papers.arxiv_2302_01710.exists_caseI_uncertainGP`,
  `Papers.arxiv_2302_01710.caseIRoundedGP`, `Papers.arxiv_2302_01710.caseI_table1_all_rows`:
  Case I reduced distributions, quantile inverses, exact and rounded expected coefficients,
  primal-dual optimality, strict monotonicity in $\gamma$, and verification of all nine rows.
* `Papers.arxiv_2302_01710.caseIIBeta10UD`, `Papers.arxiv_2302_01710.caseIIBeta20UD`,
  `Papers.arxiv_2302_01710.caseIIBeta30UD`, `Papers.arxiv_2302_01710.caseIIBeta11UD`,
  `Papers.arxiv_2302_01710.caseII_beta10_invUD_at_three_quarters_ne_printed`,
  `Papers.arxiv_2302_01710.caseII_beta30_invUD_at_three_quarters_ne_printed`,
  `Papers.arxiv_2302_01710.caseII_beta10_exp_bounds_and_discrepancy`,
  `Papers.arxiv_2302_01710.caseII_beta20_exp_bounds_and_discrepancy`,
  `Papers.arxiv_2302_01710.caseII_beta30_exp_bounds_and_discrepancy`,
  `Papers.arxiv_2302_01710.exists_caseII_uncertainGP`,
  `Papers.arxiv_2302_01710.caseIIExactGP`, `Papers.arxiv_2302_01710.caseIIPrintedGP`,
  `Papers.arxiv_2302_01710.caseII_table2_all_rows`:
  Case II reduced distributions, repaired quantile inverses, discrepancy witnesses, exact and
  printed-coefficient GP solutions, strict monotonicity in $\gamma$, and verification of all nine
  rows.

## Source correspondence

* `Reduction_of_Type-2_Uncertainty.tex` (`arXiv:2302.01710v1`):
  - Section 3.2 analytical examples: Example 1 (lines 611–654) and Example 2 (lines 868–920).
  - Section 5 benchmark uncertain GP: `\label{eq.8}` (`benchmarkAlphaObj`,
    `benchmarkAlphaIneq`, `exists_benchmarkUncertainGP`).
  - Case I (triangular two-fold uncertainty): lines 1034–1177, and `\label{fig:11}`.
  - Case II (trapezoidal two-fold uncertainty): lines 1179–1339, and `\label{fig:12}`.

## Formalization Notes

* In `Reduction_of_Type-2_Uncertainty.tex` (`arXiv:2302.01710v1`, lines 1250 and 1274), the fifth
  branch ($\frac{3}{4} \le \gamma \le \frac{141}{160}$) of
  $\Phi_{\tilde{\beta}_{10}^1}^{-1}(\gamma)$
  and $\Phi_{\tilde{\beta}_{30}^1}^{-1}(\gamma)$ is written with $-\frac{200}{21}\gamma$ under the
  square root rather than $-\frac{2000}{21}\gamma$. At $\gamma = \frac{3}{4}$, the true quantiles
  equal $20$ and $25$, whereas $25 - \sqrt{\frac{675}{7} - \frac{200}{21}\cdot\frac{3}{4}} =
  25 - \sqrt{\frac{625}{7}} \ne 20$ and $30 - \sqrt{\frac{625}{7}} \ne 25$
  (`caseII_beta10_invUD_at_three_quarters_ne_printed`,
  `caseII_beta30_invUD_at_three_quarters_ne_printed`). The repaired formulas are proved in
  `caseII_beta10_Inv_eq` and `caseII_beta30_Inv_eq`.
* In `Reduction_of_Type-2_Uncertainty.tex` (`arXiv:2302.01710v1`, line 1291), the Case II expected
  objective coefficients are reported as $\beta_{10} \approx 17.745$, $\beta_{20} \approx 44.779$,
  and $\beta_{30} \approx 21.775$ (with difference $21.775 - 17.745 = 4.03 \ne 5$). Exact
  integration yields $\beta_{10} = \frac{1669 + 4\sqrt{2}}{96} \in (17.4443, 17.4444)$,
  $\beta_{20} = \frac{1069 + 4\sqrt{2}}{24} \in (44.7773, 44.7774)$, and
  $\beta_{30} = \beta_{10} + 5 = \frac{2149 + 4\sqrt{2}}{96} \in (22.4443, 22.4444)$
  (`caseII_beta10_exp_bounds_and_discrepancy`, `caseII_beta20_exp_bounds_and_discrepancy`,
  `caseII_beta30_exp_bounds_and_discrepancy`). Both the exact integral model (`caseIIExactGP`,
  `exists_caseII_uncertainGP`) and the printed-coefficient model (`caseIIPrintedGP`, matching
  `\label{table.2}` via `caseII_table2_all_rows`) are formalized.
-/

@[expose] public section

namespace Papers.arxiv_2302_01710

/-! ### 0. Analytical Two-Fold Reduction Examples 1 and 2 -/

/-- Concrete piecewise formula for the optimistically reduced single-fold distribution of
$\mathcal{TRI}(2, 4, 5; 1/2, 3/5)$. -/
theorem example1_tri_opt (α x : ℝ) :
    reducedTriOptUD 2 4 5 (1 / 2) (3 / 5) α x =
      if x ≤ 2 then 0
      else if x ≤ 2 + Real.sqrt 2 then (x - 2) ^ 2 / 6 - (11 / 10 * α - 3 / 5) * ((x - 2) ^ 2 / 6)
      else if x < 4 then (x - 2) ^ 2 / 6 - (11 / 10 * α - 3 / 5) * (2 / 3 - (x - 2) ^ 2 / 6)
      else if x = 4 then 2 / 3
      else if x ≤ 5 - 1 / Real.sqrt 2 then
        1 - (5 - x) ^ 2 / 3 - (11 / 10 * α - 3 / 5) * (1 / 3 - (5 - x) ^ 2 / 3)
      else if x < 5 then 1 - (5 - x) ^ 2 / 3 - (11 / 10 * α - 3 / 5) * ((5 - x) ^ 2 / 3)
      else 1 := by
  have hs2 : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  have hb1 : (4 - 2 : ℝ) / Real.sqrt 2 = Real.sqrt 2 := by
    rw [show (4 - 2 : ℝ) = (Real.sqrt 2) ^ 2 by rw [Real.sq_sqrt (by norm_num)]; norm_num,
      sq, mul_div_cancel_right₀ _ hs2.ne']
  have hb2 : (5 - 4 : ℝ) = 1 := by norm_num
  have hc : α * (1 / 2 : ℝ) - (1 - α) * (3 / 5) = 11 / 10 * α - 3 / 5 := by ring
  simp only [reducedTriOptUD_def, hb1, hb2, hc]; norm_num

/-- Concrete piecewise formula for the pessimistically reduced single-fold distribution of
$\mathcal{TRI}(2, 4, 5; 1/2, 3/5)$. -/
theorem example1_tri_pes (α x : ℝ) :
    reducedTriPesUD 2 4 5 (1 / 2) (3 / 5) α x =
      if x ≤ 2 then 0
      else if x ≤ 2 + Real.sqrt 2 then (x - 2) ^ 2 / 6 - (1 / 2 - 11 / 10 * α) * ((x - 2) ^ 2 / 6)
      else if x < 4 then (x - 2) ^ 2 / 6 - (1 / 2 - 11 / 10 * α) * (2 / 3 - (x - 2) ^ 2 / 6)
      else if x = 4 then 2 / 3
      else if x ≤ 5 - 1 / Real.sqrt 2 then
        1 - (5 - x) ^ 2 / 3 - (1 / 2 - 11 / 10 * α) * (1 / 3 - (5 - x) ^ 2 / 3)
      else if x < 5 then 1 - (5 - x) ^ 2 / 3 - (1 / 2 - 11 / 10 * α) * ((5 - x) ^ 2 / 3)
      else 1 := by
  rw [reducedTriPesUD_eq_opt_one_sub, example1_tri_opt]
  simp only [show (11 / 10 : ℝ) * (1 - α) - 3 / 5 = 1 / 2 - 11 / 10 * α by ring]

/-- Concrete piecewise formula for the expected-value reduced single-fold distribution of
$\mathcal{TRI}(2, 4, 5; 1/2, 3/5)$. -/
theorem example1_tri_exp (x : ℝ) :
    reducedTriExpUD 2 4 5 (1 / 2) (3 / 5) x =
      if x ≤ 2 then 0
      else if x ≤ 2 + Real.sqrt 2 then (x - 2) ^ 2 / 6 + 1 / 20 * ((x - 2) ^ 2 / 6)
      else if x < 4 then (x - 2) ^ 2 / 6 + 1 / 20 * (2 / 3 - (x - 2) ^ 2 / 6)
      else if x = 4 then 2 / 3
      else if x ≤ 5 - 1 / Real.sqrt 2 then 1 - (5 - x) ^ 2 / 3 + 1 / 20 * (1 / 3 - (5 - x) ^ 2 / 3)
      else if x < 5 then 1 - (5 - x) ^ 2 / 3 + 1 / 20 * ((5 - x) ^ 2 / 3)
      else 1 := by
  rw [reducedTriExpUD_eq_opt_half, example1_tri_opt]; split_ifs <;> ring

/-- Concrete piecewise formula for the optimistically reduced single-fold distribution of
$\mathcal{TRA}(2, 4, 6, 8; 1/2, 3/5)$. -/
theorem example2_tra_opt (α x : ℝ) :
    reducedTraOptUD 2 4 6 8 (1 / 2) (3 / 5) α x =
      if x ≤ 2 then 0
      else if x ≤ 2 + Real.sqrt 2 then
        (x - 2) ^ 2 / 16 - (11 / 10 * α - 3 / 5) * ((x - 2) ^ 2 / 16)
      else if x < 4 then
        (x - 2) ^ 2 / 16 - (11 / 10 * α - 3 / 5) * (1 / 4 - (x - 2) ^ 2 / 16)
      else if x = 4 then 1 / 4
      else if x ≤ 5 then (x - 3) / 4 - (11 / 10 * α - 3 / 5) * ((x - 4) / 4)
      else if x < 6 then (x - 3) / 4 - (11 / 10 * α - 3 / 5) * ((6 - x) / 4)
      else if x = 6 then 3 / 4
      else if x ≤ 8 - Real.sqrt 2 then
        1 - (8 - x) ^ 2 / 16 - (11 / 10 * α - 3 / 5) * (1 / 4 - (8 - x) ^ 2 / 16)
      else if x < 8 then
        1 - (8 - x) ^ 2 / 16 - (11 / 10 * α - 3 / 5) * ((8 - x) ^ 2 / 16)
      else 1 := by
  have hs2 : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  have hb1 : (4 - 2 : ℝ) / Real.sqrt 2 = Real.sqrt 2 := by
    rw [show (4 - 2 : ℝ) = (Real.sqrt 2) ^ 2 by rw [Real.sq_sqrt (by norm_num)]; norm_num,
      sq, mul_div_cancel_right₀ _ hs2.ne']
  have hb2 : (8 - 6 : ℝ) / Real.sqrt 2 = Real.sqrt 2 := by
    rw [show (8 - 6 : ℝ) = (Real.sqrt 2) ^ 2 by rw [Real.sq_sqrt (by norm_num)]; norm_num,
      sq, mul_div_cancel_right₀ _ hs2.ne']
  have hb3 : (4 + 6 : ℝ) / 2 = 5 := by norm_num
  have hD : (8 + 6 - 2 - 4 : ℝ) = 8 := by norm_num
  have hc : α * (1 / 2 : ℝ) - (1 - α) * (3 / 5) = 11 / 10 * α - 3 / 5 := by ring
  rw [reducedTraOptUD_def]; dsimp only; simp only [hb1, hb2, hb3, hD, hc]; split_ifs <;> ring

/-- Concrete piecewise formula for the pessimistically reduced single-fold distribution of
$\mathcal{TRA}(2, 4, 6, 8; 1/2, 3/5)$. -/
theorem example2_tra_pes (α x : ℝ) :
    reducedTraPesUD 2 4 6 8 (1 / 2) (3 / 5) α x =
      if x ≤ 2 then 0
      else if x ≤ 2 + Real.sqrt 2 then
        (x - 2) ^ 2 / 16 - (1 / 2 - 11 / 10 * α) * ((x - 2) ^ 2 / 16)
      else if x < 4 then
        (x - 2) ^ 2 / 16 - (1 / 2 - 11 / 10 * α) * (1 / 4 - (x - 2) ^ 2 / 16)
      else if x = 4 then 1 / 4
      else if x ≤ 5 then (x - 3) / 4 - (1 / 2 - 11 / 10 * α) * ((x - 4) / 4)
      else if x < 6 then (x - 3) / 4 - (1 / 2 - 11 / 10 * α) * ((6 - x) / 4)
      else if x = 6 then 3 / 4
      else if x ≤ 8 - Real.sqrt 2 then
        1 - (8 - x) ^ 2 / 16 - (1 / 2 - 11 / 10 * α) * (1 / 4 - (8 - x) ^ 2 / 16)
      else if x < 8 then
        1 - (8 - x) ^ 2 / 16 - (1 / 2 - 11 / 10 * α) * ((8 - x) ^ 2 / 16)
      else 1 := by
  rw [reducedTraPesUD_eq_opt_one_sub, example2_tra_opt]
  simp only [show (11 / 10 : ℝ) * (1 - α) - 3 / 5 = 1 / 2 - 11 / 10 * α by ring]

/-- Concrete piecewise formula for the expected-value reduced single-fold distribution of
$\mathcal{TRA}(2, 4, 6, 8; 1/2, 3/5)$. -/
theorem example2_tra_exp (x : ℝ) :
    reducedTraExpUD 2 4 6 8 (1 / 2) (3 / 5) x =
      if x ≤ 2 then 0
      else if x ≤ 2 + Real.sqrt 2 then (x - 2) ^ 2 / 16 + 1 / 20 * ((x - 2) ^ 2 / 16)
      else if x < 4 then (x - 2) ^ 2 / 16 + 1 / 20 * (1 / 4 - (x - 2) ^ 2 / 16)
      else if x = 4 then 1 / 4
      else if x ≤ 5 then (x - 3) / 4 + 1 / 20 * ((x - 4) / 4)
      else if x < 6 then (x - 3) / 4 + 1 / 20 * ((6 - x) / 4)
      else if x = 6 then 3 / 4
      else if x ≤ 8 - Real.sqrt 2 then 1 - (8 - x) ^ 2 / 16 + 1 / 20 * (1 / 4 - (8 - x) ^ 2 / 16)
      else if x < 8 then 1 - (8 - x) ^ 2 / 16 + 1 / 20 * ((8 - x) ^ 2 / 16)
      else 1 := by
  rw [reducedTraExpUD_eq_opt_half, example2_tra_opt]; split_ifs <;> ring

/-! ### 1. Benchmark Uncertain GP Realization and Numerical Verification Helpers -/

/-- Objective exponent matrix of the three-variable benchmark geometric program:
monomials $x_0 x_1$, $x_1 x_2$, and $x_0 x_2$. -/
def benchmarkAlphaObj : Fin 3 → Fin 3 → ℝ :=
  ![![1, 1, 0], ![0, 1, 1], ![1, 0, 1]]

/-- Definitional unfolding of `benchmarkAlphaObj`. -/
theorem benchmarkAlphaObj_def :
    benchmarkAlphaObj = ![![1, 1, 0], ![0, 1, 1], ![1, 0, 1]] := rfl

/-- Constraint exponent family of the three-variable benchmark geometric program:
single monomial $x_0^{-1} x_1^{-1} x_2^{-1}$. -/
def benchmarkAlphaIneq : Fin 1 → Fin 1 → Fin 3 → ℝ :=
  fun _ ↦ ![![-1, -1, -1]]

/-- Definitional unfolding of `benchmarkAlphaIneq`. -/
theorem benchmarkAlphaIneq_def :
    benchmarkAlphaIneq = fun _ ↦ ![![-1, -1, -1]] := rfl

/-- Three-decimal-place rounding accuracy of the unique benchmark dual optimal weights
$\delta_1^* = \delta_2^* = \delta_3^* = 1/3 \approx 0.333$ and $\delta_4^* = 2/3 \approx 0.667$. -/
theorem benchmarkDualSol_approx :
    |(1 / 3 : ℝ) - 333 / 1000| < 1 / 1000 ∧ |(2 / 3 : ℝ) - 667 / 1000| < 1 / 1000 := by
  norm_num

/-- **Uncertainty-space realization and closed-form solution of the three-variable benchmark
uncertain GP**: given regular `[0, 1]`-valued distributions `Φ₁₀, Φ₂₀, Φ₃₀, Φ₁₁` vanishing at `0`
with integrable objective quantile inverses and `γ ∈ (0, 1)`, there exists an uncertainty space
`(Γ, M)` carrying independent measurable coefficients `(βObj, βIneq)` with those marginal
distributions such that chance-constrained feasibility and optimality coincide with `benchmarkGP`,
and `x` is globally optimal if and only if
`x = benchmarkPrimalSol (∫ τ in 0..1, invUD Φ₁₀ τ) (∫ τ in 0..1, invUD Φ₂₀ τ)
  (∫ τ in 0..1, invUD Φ₃₀ τ) (invUD Φ₁₁ γ)`. -/
theorem exists_benchmarkUncertainGP
    {Φ₁₀ Φ₂₀ Φ₃₀ Φ₁₁ : ℝ → ℝ}
    (hreg₁₀ : IsRegularUD Φ₁₀) (hIcc₁₀ : ∀ x, Φ₁₀ x ∈ Set.Icc (0 : ℝ) 1) (h0₁₀ : Φ₁₀ 0 = 0)
    (hint₁₀ : MeasureTheory.IntegrableOn (invUD Φ₁₀) (Set.Ioo (0 : ℝ) 1) MeasureTheory.volume)
    (hreg₂₀ : IsRegularUD Φ₂₀) (hIcc₂₀ : ∀ x, Φ₂₀ x ∈ Set.Icc (0 : ℝ) 1) (h0₂₀ : Φ₂₀ 0 = 0)
    (hint₂₀ : MeasureTheory.IntegrableOn (invUD Φ₂₀) (Set.Ioo (0 : ℝ) 1) MeasureTheory.volume)
    (hreg₃₀ : IsRegularUD Φ₃₀) (hIcc₃₀ : ∀ x, Φ₃₀ x ∈ Set.Icc (0 : ℝ) 1) (h0₃₀ : Φ₃₀ 0 = 0)
    (hint₃₀ : MeasureTheory.IntegrableOn (invUD Φ₃₀) (Set.Ioo (0 : ℝ) 1) MeasureTheory.volume)
    (hreg₁₁ : IsRegularUD Φ₁₁) (hIcc₁₁ : ∀ x, Φ₁₁ x ∈ Set.Icc (0 : ℝ) 1) (h0₁₁ : Φ₁₁ 0 = 0)
    {γ : ℝ} (hγ : γ ∈ Set.Ioo (0 : ℝ) 1) :
    ∃ (Γ : Type) (inst : MeasurableSpace Γ) (M : Set Γ → ℝ) (_ : @IsUncertainMeasure Γ inst M)
      (βObj : Fin 3 → Γ → ℝ) (βIneq : Fin 1 → Fin 1 → Γ → ℝ),
      (∀ i, @Measurable Γ ℝ inst _ (βObj i)) ∧
      (∀ k i, @Measurable Γ ℝ inst _ (βIneq k i)) ∧
      IsUncertainIndependent M (jointGPCoeffs βObj βIneq) ∧
      uncertaintyDist M (βObj 0) = Φ₁₀ ∧
      uncertaintyDist M (βObj 1) = Φ₂₀ ∧
      uncertaintyDist M (βObj 2) = Φ₃₀ ∧
      uncertaintyDist M (βIneq 0 0) = Φ₁₁ ∧
      (∀ x, IsUncertainGPFeasible M βIneq benchmarkAlphaIneq γ x ↔
        (benchmarkGP.{0}
          (∫ τ in (0 : ℝ)..1, invUD Φ₁₀ τ)
          (∫ τ in (0 : ℝ)..1, invUD Φ₂₀ τ)
          (∫ τ in (0 : ℝ)..1, invUD Φ₃₀ τ)
          (invUD Φ₁₁ γ)
          (intervalIntegral_invUD_pos_of_apply_zero hreg₁₀ hIcc₁₀ h0₁₀ hint₁₀)
          (intervalIntegral_invUD_pos_of_apply_zero hreg₂₀ hIcc₂₀ h0₂₀ hint₂₀)
          (intervalIntegral_invUD_pos_of_apply_zero hreg₃₀ hIcc₃₀ h0₃₀ hint₃₀)
          (invUD_pos_of_apply_zero hreg₁₁ hIcc₁₁ h0₁₁ hγ)).IsFeasible x) ∧
      (∀ x, IsUncertainGPOpt M βObj benchmarkAlphaObj βIneq benchmarkAlphaIneq γ x ↔
        x = benchmarkPrimalSol
          (∫ τ in (0 : ℝ)..1, invUD Φ₁₀ τ)
          (∫ τ in (0 : ℝ)..1, invUD Φ₂₀ τ)
          (∫ τ in (0 : ℝ)..1, invUD Φ₃₀ τ)
          (invUD Φ₁₁ γ)) := by
  let ΦObj : Fin 3 → ℝ → ℝ := ![Φ₁₀, Φ₂₀, Φ₃₀]
  let ΦIneq : Fin 1 → Fin 1 → ℝ → ℝ := fun _ ↦ ![Φ₁₁]
  have hΦObj_reg : ∀ i, IsRegularUD (ΦObj i) := fun i ↦ by
    fin_cases i <;> assumption
  have hΦObj_Icc : ∀ i x, ΦObj i x ∈ Set.Icc (0 : ℝ) 1 := fun i ↦ by
    fin_cases i <;> assumption
  have hΦObj_0 : ∀ i, ΦObj i 0 = 0 := fun i ↦ by
    fin_cases i <;> assumption
  have hΦObj_int : ∀ i, MeasureTheory.IntegrableOn (invUD (ΦObj i)) (Set.Ioo (0 : ℝ) 1)
      MeasureTheory.volume := fun i ↦ by
    fin_cases i <;> assumption
  have hΦIneq_reg : ∀ k i, IsRegularUD (ΦIneq k i) := fun k i ↦ by
    fin_cases k; fin_cases i; exact hreg₁₁
  have hΦIneq_Icc : ∀ k i x, ΦIneq k i x ∈ Set.Icc (0 : ℝ) 1 := fun k i ↦ by
    fin_cases k; fin_cases i; exact hIcc₁₁
  have hΦIneq_0 : ∀ k i, ΦIneq k i 0 = 0 := fun k i ↦ by
    fin_cases k; fin_cases i; exact h0₁₁
  have hne : Nonempty (Fin 3 ⊕ Σ _ : Fin 1, Fin 1) := ⟨Sum.inl 0⟩
  rcases @exists_uncertainGP_of_reducedUDs (Fin 3) (Fin 3) (Fin 1) (fun _ ↦ Fin 1)
      _ _ _ _ hne ΦObj benchmarkAlphaObj ΦIneq benchmarkAlphaIneq
      hΦObj_reg hΦObj_Icc hΦObj_0 hΦObj_int hΦIneq_reg hΦIneq_Icc hΦIneq_0 γ hγ with
    ⟨Γ, inst, M, hM, βObj, βIneq, hmeasO, hmeasI, hind, hdistO, hdistI, hfeas, hopt⟩
  let h₁₀ := intervalIntegral_invUD_pos_of_apply_zero hreg₁₀ hIcc₁₀ h0₁₀ hint₁₀
  let h₂₀ := intervalIntegral_invUD_pos_of_apply_zero hreg₂₀ hIcc₂₀ h0₂₀ hint₂₀
  let h₃₀ := intervalIntegral_invUD_pos_of_apply_zero hreg₃₀ hIcc₃₀ h0₃₀ hint₃₀
  let h₁₁ := invUD_pos_of_apply_zero hreg₁₁ hIcc₁₁ h0₁₁ hγ
  let G₀ : Optimization.GeometricProgram (Fin 3) (Fin 3) PEmpty.{1} (Fin 1) (fun _ ↦ Fin 1) :=
    { obj := ⟨fun i ↦
        { coeff := ∫ τ in (0 : ℝ)..1, invUD (ΦObj i) τ
          coeff_pos := intervalIntegral_invUD_pos_of_apply_zero
            (hΦObj_reg i) (hΦObj_Icc i) (hΦObj_0 i) (hΦObj_int i)
          exp := benchmarkAlphaObj i }⟩
      eqCon := PEmpty.elim
      ineqCon := fun k ↦ ⟨fun i ↦
        { coeff := invUD (ΦIneq k i) γ
          coeff_pos := invUD_pos_of_apply_zero
            (hΦIneq_reg k i) (hΦIneq_Icc k i) (hΦIneq_0 k i) hγ
          exp := benchmarkAlphaIneq k i }⟩ }
  have hG_eq : G₀ = benchmarkGP
      (∫ τ in (0 : ℝ)..1, invUD Φ₁₀ τ) (∫ τ in (0 : ℝ)..1, invUD Φ₂₀ τ)
      (∫ τ in (0 : ℝ)..1, invUD Φ₃₀ τ) (invUD Φ₁₁ γ) h₁₀ h₂₀ h₃₀ h₁₁ := by
    rw [benchmarkGP_def]
    have hobj : G₀.obj = ⟨![⟨∫ τ in (0 : ℝ)..1, invUD Φ₁₀ τ, h₁₀, ![1, 1, 0]⟩,
        ⟨∫ τ in (0 : ℝ)..1, invUD Φ₂₀ τ, h₂₀, ![0, 1, 1]⟩,
        ⟨∫ τ in (0 : ℝ)..1, invUD Φ₃₀ τ, h₃₀, ![1, 0, 1]⟩]⟩ := by
      ext i
      · fin_cases i <;> rfl
      · fin_cases i <;> rfl
    have hineq : G₀.ineqCon = fun _ ↦ ⟨![⟨invUD Φ₁₁ γ, h₁₁, ![-1, -1, -1]⟩]⟩ := by
      funext k; ext i
      · fin_cases k; fin_cases i; rfl
      · fin_cases k; fin_cases i; rfl
    rcases G₀ with ⟨o₁, e₁, i₁⟩
    dsimp only at hobj hineq
    have heq : e₁ = PEmpty.elim := funext fun z ↦ z.elim
    subst hobj hineq heq
    rfl
  refine ⟨Γ, inst, M, hM, βObj, βIneq, hmeasO, hmeasI, hind,
    hdistO 0, hdistO 1, hdistO 2, hdistI 0 0, ?_, ?_⟩
  · intro x
    exact (hfeas x).trans (by change G₀.IsFeasible x ↔ _; rw [hG_eq])
  · intro x
    exact (hopt x).trans
      (by change G₀.IsPrimalOpt x ↔ _; rw [hG_eq, isPrimalOpt_benchmarkGP_iff h₁₀ h₂₀ h₃₀ h₁₁])

/-- Strict monotonicity of the optimal expected objective value
`γ ↦ benchmarkOptVal β₁₀ β₂₀ β₃₀ (invUD Φ₁₁ γ)` on `Set.Ioo 0 1` for any positive-supported
regular constraint distribution `Φ₁₁`. -/
theorem strictMonoOn_benchmarkOptVal_invUD {β₁₀ β₂₀ β₃₀ : ℝ}
    (h₁₀ : 0 < β₁₀) (h₂₀ : 0 < β₂₀) (h₃₀ : 0 < β₃₀)
    {Φ₁₁ : ℝ → ℝ} (hreg : IsRegularUD Φ₁₁) (hIcc : ∀ x, Φ₁₁ x ∈ Set.Icc (0 : ℝ) 1)
    (h0 : Φ₁₁ 0 = 0) :
    StrictMonoOn (fun γ ↦ benchmarkOptVal β₁₀ β₂₀ β₃₀ (invUD Φ₁₁ γ)) (Set.Ioo (0 : ℝ) 1) :=
  fun _ hγ₁ _ hγ₂ hlt ↦ benchmarkOptVal_lt_of_lt_right h₁₀ h₂₀ h₃₀
    (invUD_pos_of_apply_zero hreg hIcc h0 hγ₁) (hreg.strictMonoOn_invUD hIcc hγ₁ hγ₂ hlt)

/-- Strict monotonicity of each optimal primal coordinate
`γ ↦ benchmarkPrimalSol β₁₀ β₂₀ β₃₀ (invUD Φ₁₁ γ) j` on `Set.Ioo 0 1` for any positive-supported
regular constraint distribution `Φ₁₁`. -/
theorem strictMonoOn_benchmarkPrimalSol_invUD {β₁₀ β₂₀ β₃₀ : ℝ}
    (h₁₀ : 0 < β₁₀) (h₂₀ : 0 < β₂₀) (h₃₀ : 0 < β₃₀)
    {Φ₁₁ : ℝ → ℝ} (hreg : IsRegularUD Φ₁₁) (hIcc : ∀ x, Φ₁₁ x ∈ Set.Icc (0 : ℝ) 1)
    (h0 : Φ₁₁ 0 = 0) (j : Fin 3) :
    StrictMonoOn (fun γ ↦ benchmarkPrimalSol β₁₀ β₂₀ β₃₀ (invUD Φ₁₁ γ) j) (Set.Ioo (0 : ℝ) 1) :=
  fun _ hγ₁ _ hγ₂ hlt ↦ benchmarkPrimalSol_lt_of_lt_right h₁₀ h₂₀ h₃₀
    (invUD_pos_of_apply_zero hreg hIcc h0 hγ₁) (hreg.strictMonoOn_invUD hIcc hγ₁ hγ₂ hlt) j

private lemma sqrt_two_bounds :
    (1414213 / 1000000 : ℝ) < Real.sqrt 2 ∧ Real.sqrt 2 < 1414214 / 1000000 := by
  refine ⟨?_, ?_⟩
  · rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 1414213 / 1000000)]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  · rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 1414214 / 1000000)]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)

private lemma div_sqrt_two_eq (d k : ℝ) (hd : d = 2 * k) : d / Real.sqrt 2 = k * Real.sqrt 2 := by
  calc d / Real.sqrt 2 = (Real.sqrt 2 ^ 2 * k) / Real.sqrt 2 := by
        rw [hd, Real.sq_sqrt (by norm_num)]
    _ = k * Real.sqrt 2 := by
        field_simp [Real.sqrt_ne_zero'.mpr (by norm_num : (0 : ℝ) < 2)]

private lemma add_sqrt_mem_Icc {base q slo shi : ℝ} (hslo0 : 0 ≤ slo) (hshi0 : 0 ≤ shi)
    (hlo : slo ^ 2 ≤ q) (hhi : q ≤ shi ^ 2) :
    base + slo ≤ base + Real.sqrt q ∧ base + Real.sqrt q ≤ base + shi := by
  have h1 : slo ≤ Real.sqrt q := by rw [← Real.sqrt_sq hslo0]; exact Real.sqrt_le_sqrt hlo
  have h2 : Real.sqrt q ≤ shi := by rw [← Real.sqrt_sq hshi0]; exact Real.sqrt_le_sqrt hhi
  exact ⟨by linarith, by linarith⟩

private lemma sub_sqrt_mem_Icc {base q slo shi : ℝ} (hslo0 : 0 ≤ slo) (hshi0 : 0 ≤ shi)
    (hlo : slo ^ 2 ≤ q) (hhi : q ≤ shi ^ 2) :
    base - shi ≤ base - Real.sqrt q ∧ base - Real.sqrt q ≤ base - slo := by
  have h1 : slo ≤ Real.sqrt q := by rw [← Real.sqrt_sq hslo0]; exact Real.sqrt_le_sqrt hlo
  have h2 : Real.sqrt q ≤ shi := by rw [← Real.sqrt_sq hshi0]; exact Real.sqrt_le_sqrt hhi
  exact ⟨by linarith, by linarith⟩

private lemma benchmark_table_row_approx {β₁₀ β₂₀ β₃₀ b blo bhi vlo vhi tx₁ tx₂ tx₃ tV : ℝ}
    (h₁₀ : 0 < β₁₀) (h₂₀ : 0 < β₂₀) (h₃₀ : 0 < β₃₀)
    (hblo : 0 < blo) (hb : blo ≤ b ∧ b ≤ bhi)
    (hvlo : 0 < vlo) (hvhi : 0 < vhi)
    (hc1 : vlo ^ 3 < 27 * (β₁₀ * β₂₀ * β₃₀) * blo ^ 2)
    (hc2 : 27 * (β₁₀ * β₂₀ * β₃₀) * bhi ^ 2 < vhi ^ 3)
    (hx1 : tx₁ - 1 / 1000 < 3 * blo * β₂₀ / vhi ∧ 3 * bhi * β₂₀ / vlo < tx₁ + 1 / 1000)
    (hx2 : tx₂ - 1 / 1000 < 3 * blo * β₃₀ / vhi ∧ 3 * bhi * β₃₀ / vlo < tx₂ + 1 / 1000)
    (hx3 : tx₃ - 1 / 1000 < 3 * blo * β₁₀ / vhi ∧ 3 * bhi * β₁₀ / vlo < tx₃ + 1 / 1000)
    (hV : tV - 2 / 100 < vlo ∧ vhi < tV + 2 / 100) :
    |benchmarkPrimalSol β₁₀ β₂₀ β₃₀ b 0 - tx₁| < 1 / 1000 ∧
      |benchmarkPrimalSol β₁₀ β₂₀ β₃₀ b 1 - tx₂| < 1 / 1000 ∧
      |benchmarkPrimalSol β₁₀ β₂₀ β₃₀ b 2 - tx₃| < 1 / 1000 ∧
      |benchmarkOptVal β₁₀ β₂₀ β₃₀ b - tV| < 2 / 100 := by
  have hb_pos : 0 < b := hblo.trans_le hb.1
  have hP : 0 < β₁₀ * β₂₀ * β₃₀ := mul_pos (mul_pos h₁₀ h₂₀) h₃₀
  set V := benchmarkOptVal β₁₀ β₂₀ β₃₀ b
  have hV_pos : 0 < V := benchmarkOptVal_pos h₁₀ h₂₀ h₃₀ hb_pos
  have hV3 : V ^ 3 = 27 * (β₁₀ * β₂₀ * β₃₀) * b ^ 2 :=
    benchmarkOptVal_pow_three h₁₀.le h₂₀.le h₃₀.le hb_pos.le
  have hb2_lo : blo ^ 2 ≤ b ^ 2 := by nlinarith [hb.1]
  have hb2_hi : b ^ 2 ≤ bhi ^ 2 := by nlinarith [hb.2]
  have hV3_gt : vlo ^ 3 < V ^ 3 := hc1.trans_le (by rw [hV3]; nlinarith)
  have hV3_lt : V ^ 3 < vhi ^ 3 := (by rw [hV3]; nlinarith : V ^ 3 ≤ _).trans_lt hc2
  have hV_gt : vlo < V := by
    by_contra! hle
    nlinarith [sq_nonneg V, sq_nonneg vlo, mul_nonneg hV_pos.le hvlo.le]
  have hV_lt : V < vhi := by
    by_contra! hle
    nlinarith [sq_nonneg V, sq_nonneg vhi, mul_nonneg hV_pos.le hvhi.le]
  have hprod_lo : blo * V < b * vhi := by nlinarith [hb.1]
  have hprod_hi : b * vlo < bhi * V := by nlinarith [hb.2]
  have hcoord (c t : ℝ) (hc : 0 < c)
      (ht : t - 1 / 1000 < 3 * blo * c / vhi ∧ 3 * bhi * c / vlo < t + 1 / 1000) :
      |3 * b * c / V - t| < 1 / 1000 := by
    have hlo : 3 * blo * c / vhi < 3 * b * c / V := by
      rw [div_lt_div_iff₀ hvhi hV_pos]
      have hm := mul_lt_mul_of_pos_left hprod_lo (show 0 < 3 * c by linarith)
      linarith
    have hhi : 3 * b * c / V < 3 * bhi * c / vlo := by
      rw [div_lt_div_iff₀ hV_pos hvlo]
      have hm := mul_lt_mul_of_pos_left hprod_hi (show 0 < 3 * c by linarith)
      linarith
    exact abs_lt.mpr ⟨by linarith [ht.1], by linarith [ht.2]⟩
  rw [benchmarkPrimalSol_zero, benchmarkPrimalSol_one, benchmarkPrimalSol_two]
  exact ⟨hcoord β₂₀ tx₁ h₂₀ hx1, hcoord β₃₀ tx₂ h₃₀ hx2, hcoord β₁₀ tx₃ h₁₀ hx3,
    abs_lt.mpr ⟨by linarith [hV.1], by linarith [hV.2]⟩⟩

/-! ### 2. Case I: Triangular Two-Fold Uncertainty -/

/-- Case I expected-value reduced distribution of $\tilde{\beta}_{10}^2 =
\mathcal{TRI}(10, 20, 25; 1/2, 3/5)$. -/
noncomputable def caseIBeta10UD (x : ℝ) : ℝ :=
  reducedTriExpUD 10 20 25 (1 / 2) (3 / 5) x

/-- Definitional unfolding of `caseIBeta10UD`. -/
theorem caseIBeta10UD_def (x : ℝ) :
    caseIBeta10UD x = reducedTriExpUD 10 20 25 (1 / 2) (3 / 5) x := rfl

/-- Case I expected-value reduced distribution of $\tilde{\beta}_{20}^2 =
\mathcal{TRI}(30, 40, 50; 2/5, 3/5)$. -/
noncomputable def caseIBeta20UD (x : ℝ) : ℝ :=
  reducedTriExpUD 30 40 50 (2 / 5) (3 / 5) x

/-- Definitional unfolding of `caseIBeta20UD`. -/
theorem caseIBeta20UD_def (x : ℝ) :
    caseIBeta20UD x = reducedTriExpUD 30 40 50 (2 / 5) (3 / 5) x := rfl

/-- Case I expected-value reduced distribution of $\tilde{\beta}_{30}^2 =
\mathcal{TRI}(15, 25, 30; 2/5, 1/2)$. -/
noncomputable def caseIBeta30UD (x : ℝ) : ℝ :=
  reducedTriExpUD 15 25 30 (2 / 5) (1 / 2) x

/-- Definitional unfolding of `caseIBeta30UD`. -/
theorem caseIBeta30UD_def (x : ℝ) :
    caseIBeta30UD x = reducedTriExpUD 15 25 30 (2 / 5) (1 / 2) x := rfl

/-- Case I expected-value reduced distribution of $\tilde{\beta}_{11}^2 =
\mathcal{TRI}(6, 8, 9; 1/2, 7/10)$. -/
noncomputable def caseIBeta11UD (x : ℝ) : ℝ :=
  reducedTriExpUD 6 8 9 (1 / 2) (7 / 10) x

/-- Definitional unfolding of `caseIBeta11UD`. -/
theorem caseIBeta11UD_def (x : ℝ) :
    caseIBeta11UD x = reducedTriExpUD 6 8 9 (1 / 2) (7 / 10) x := rfl

/-- Explicit 7-branch piecewise formula for `caseIBeta10UD`. -/
theorem caseI_beta10_UD_eq (x : ℝ) :
    caseIBeta10UD x =
      if x ≤ 10 then 0
      else if x ≤ 10 + 5 * Real.sqrt 2 then
        (x - 10) ^ 2 / 150 + 1 / 20 * ((x - 10) ^ 2 / 150)
      else if x < 20 then
        (x - 10) ^ 2 / 150 + 1 / 20 * (2 / 3 - (x - 10) ^ 2 / 150)
      else if x = 20 then 2 / 3
      else if x ≤ 25 - 5 / Real.sqrt 2 then
        1 - (25 - x) ^ 2 / 75 + 1 / 20 * (1 / 3 - (25 - x) ^ 2 / 75)
      else if x < 25 then
        1 - (25 - x) ^ 2 / 75 + 1 / 20 * ((25 - x) ^ 2 / 75)
      else 1 := by
  rw [caseIBeta10UD_def, reducedTriExpUD_def, div_sqrt_two_eq _ 5 (by norm_num)]
  norm_num

/-- Explicit 7-branch piecewise formula for `caseIBeta20UD`. -/
theorem caseI_beta20_UD_eq (x : ℝ) :
    caseIBeta20UD x =
      if x ≤ 30 then 0
      else if x ≤ 30 + 5 * Real.sqrt 2 then
        (x - 30) ^ 2 / 200 + 1 / 10 * ((x - 30) ^ 2 / 200)
      else if x < 40 then
        (x - 30) ^ 2 / 200 + 1 / 10 * (1 / 2 - (x - 30) ^ 2 / 200)
      else if x = 40 then 1 / 2
      else if x ≤ 50 - 5 * Real.sqrt 2 then
        1 - (50 - x) ^ 2 / 200 + 1 / 10 * (1 / 2 - (50 - x) ^ 2 / 200)
      else if x < 50 then
        1 - (50 - x) ^ 2 / 200 + 1 / 10 * ((50 - x) ^ 2 / 200)
      else 1 := by
  rw [caseIBeta20UD_def, reducedTriExpUD_def, div_sqrt_two_eq _ 5 (by norm_num),
    div_sqrt_two_eq _ 5 (by norm_num)]
  norm_num

/-- Explicit 7-branch piecewise formula for `caseIBeta30UD`. -/
theorem caseI_beta30_UD_eq (x : ℝ) :
    caseIBeta30UD x =
      if x ≤ 15 then 0
      else if x ≤ 15 + 5 * Real.sqrt 2 then
        (x - 15) ^ 2 / 150 + 1 / 20 * ((x - 15) ^ 2 / 150)
      else if x < 25 then
        (x - 15) ^ 2 / 150 + 1 / 20 * (2 / 3 - (x - 15) ^ 2 / 150)
      else if x = 25 then 2 / 3
      else if x ≤ 30 - 5 / Real.sqrt 2 then
        1 - (30 - x) ^ 2 / 75 + 1 / 20 * (1 / 3 - (30 - x) ^ 2 / 75)
      else if x < 30 then
        1 - (30 - x) ^ 2 / 75 + 1 / 20 * ((30 - x) ^ 2 / 75)
      else 1 := by
  rw [caseIBeta30UD_def, reducedTriExpUD_def, div_sqrt_two_eq _ 5 (by norm_num)]
  norm_num

/-- Explicit 7-branch piecewise formula for `caseIBeta11UD`. -/
theorem caseI_beta11_UD_eq (x : ℝ) :
    caseIBeta11UD x =
      if x ≤ 6 then 0
      else if x ≤ 6 + Real.sqrt 2 then
        (x - 6) ^ 2 / 6 + 1 / 10 * ((x - 6) ^ 2 / 6)
      else if x < 8 then
        (x - 6) ^ 2 / 6 + 1 / 10 * (2 / 3 - (x - 6) ^ 2 / 6)
      else if x = 8 then 2 / 3
      else if x ≤ 9 - 1 / Real.sqrt 2 then
        1 - (9 - x) ^ 2 / 3 + 1 / 10 * (1 / 3 - (9 - x) ^ 2 / 3)
      else if x < 9 then
        1 - (9 - x) ^ 2 / 3 + 1 / 10 * ((9 - x) ^ 2 / 3)
      else 1 := by
  rw [caseIBeta11UD_def, reducedTriExpUD_def,
    show (8 - 6 : ℝ) / Real.sqrt 2 = Real.sqrt 2 from
      (div_sqrt_two_eq _ 1 (by norm_num)).trans (one_mul _)]
  norm_num

/-- Translation symmetry `caseIBeta30UD (x + 5) = caseIBeta10UD x`. -/
theorem caseI_beta30_UD_add_five (x : ℝ) :
    caseIBeta30UD (x + 5) = caseIBeta10UD x := by
  have hle (y : ℝ) : x + 5 ≤ y ↔ x ≤ y - 5 := ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩
  have hlt (y : ℝ) : x + 5 < y ↔ x < y - 5 := ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩
  have heq (y : ℝ) : x + 5 = y ↔ x = y - 5 := ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩
  rw [caseI_beta30_UD_eq, caseI_beta10_UD_eq]
  simp only [hle, hlt, heq,
    show (15 + 5 * Real.sqrt 2 - 5 : ℝ) = 10 + 5 * Real.sqrt 2 by ring,
    show (30 - 5 / Real.sqrt 2 - 5 : ℝ) = 25 - 5 / Real.sqrt 2 by ring,
    show (x + 5 - 15 : ℝ) = x - 10 by ring,
    show (30 - (x + 5) : ℝ) = 25 - x by ring]
  norm_num

/-- Explicit 4-branch quantile inverse of `caseIBeta10UD` on `(0, 1)`. -/
theorem caseI_beta10_Inv_eq {γ : ℝ} (hγ : γ ∈ Set.Ioo (0 : ℝ) 1) :
    invUD caseIBeta10UD γ =
      if γ ≤ 7 / 20 then 10 + Real.sqrt (1000 / 7 * γ)
      else if γ ≤ 2 / 3 then 10 + Real.sqrt (3000 / 19 * γ - 100 / 19)
      else if γ ≤ 101 / 120 then 25 - Real.sqrt (1525 / 21 - 500 / 7 * γ)
      else 25 - Real.sqrt (1500 / 19 - 1500 / 19 * γ) := by
  rw [show caseIBeta10UD = reducedTriExpUD 10 20 25 (1 / 2) (3 / 5) from rfl,
    invUD_reducedTriExpUD (by norm_num) (by norm_num) (by norm_num) (by norm_num) hγ,
    reducedTriExpInv_def, reducedTriOptInv_def]
  dsimp only; split_ifs <;> first | linarith | (congr 1; congr 1; ring)

/-- Explicit 4-branch quantile inverse of `caseIBeta20UD` on `(0, 1)`. -/
theorem caseI_beta20_Inv_eq {γ : ℝ} (hγ : γ ∈ Set.Ioo (0 : ℝ) 1) :
    invUD caseIBeta20UD γ =
      if γ ≤ 11 / 40 then 30 + Real.sqrt (2000 / 11 * γ)
      else if γ ≤ 1 / 2 then 30 + Real.sqrt (2000 / 9 * γ - 100 / 9)
      else if γ ≤ 31 / 40 then 50 - Real.sqrt (2100 / 11 - 2000 / 11 * γ)
      else 50 - Real.sqrt (2000 / 9 - 2000 / 9 * γ) := by
  rw [show caseIBeta20UD = reducedTriExpUD 30 40 50 (2 / 5) (3 / 5) from rfl,
    invUD_reducedTriExpUD (by norm_num) (by norm_num) (by norm_num) (by norm_num) hγ,
    reducedTriExpInv_def, reducedTriOptInv_def]
  dsimp only; split_ifs <;> first | linarith | (congr 1; congr 1; ring)

/-- Explicit 4-branch quantile inverse of `caseIBeta30UD` on `(0, 1)`. -/
theorem caseI_beta30_Inv_eq {γ : ℝ} (hγ : γ ∈ Set.Ioo (0 : ℝ) 1) :
    invUD caseIBeta30UD γ =
      if γ ≤ 7 / 20 then 15 + Real.sqrt (1000 / 7 * γ)
      else if γ ≤ 2 / 3 then 15 + Real.sqrt (3000 / 19 * γ - 100 / 19)
      else if γ ≤ 101 / 120 then 30 - Real.sqrt (1525 / 21 - 500 / 7 * γ)
      else 30 - Real.sqrt (1500 / 19 - 1500 / 19 * γ) := by
  rw [show caseIBeta30UD = reducedTriExpUD 15 25 30 (2 / 5) (1 / 2) from rfl,
    invUD_reducedTriExpUD (by norm_num) (by norm_num) (by norm_num) (by norm_num) hγ,
    reducedTriExpInv_def, reducedTriOptInv_def]
  dsimp only; split_ifs <;> first | linarith | (congr 1; congr 1; ring)

/-- Explicit 4-branch quantile inverse of `caseIBeta11UD` on `(0, 1)`. -/
theorem caseI_beta11_Inv_eq {γ : ℝ} (hγ : γ ∈ Set.Ioo (0 : ℝ) 1) :
    invUD caseIBeta11UD γ =
      if γ ≤ 11 / 30 then 6 + Real.sqrt (60 / 11 * γ)
      else if γ ≤ 2 / 3 then 6 + Real.sqrt (20 / 3 * γ - 4 / 9)
      else if γ ≤ 51 / 60 then 9 - Real.sqrt (31 / 11 - 30 / 11 * γ)
      else 9 - Real.sqrt (10 / 3 - 10 / 3 * γ) := by
  rw [show caseIBeta11UD = reducedTriExpUD 6 8 9 (1 / 2) (7 / 10) from rfl,
    invUD_reducedTriExpUD (by norm_num) (by norm_num) (by norm_num) (by norm_num) hγ,
    reducedTriExpInv_def, reducedTriOptInv_def]
  dsimp only; split_ifs <;> first | linarith | (congr 1; congr 1; ring)

/-- Quantile shift identity `invUD caseIBeta30UD γ = invUD caseIBeta10UD γ + 5` on `(0, 1)`. -/
theorem caseI_beta30_Inv_eq_add_five {γ : ℝ} (hγ : γ ∈ Set.Ioo (0 : ℝ) 1) :
    invUD caseIBeta30UD γ = invUD caseIBeta10UD γ + 5 := by
  rw [caseI_beta30_Inv_eq hγ, caseI_beta10_Inv_eq hγ]; split_ifs <;> ring

/-- Exact Case I expected objective coefficient
$\beta_{10} = \int_0^1 \Phi_{\tilde{\beta}_{10}^1}^{-1}(\gamma)\,d\gamma$. -/
noncomputable def caseIBeta10Exp : ℝ :=
  ∫ γ in (0 : ℝ)..1, invUD caseIBeta10UD γ

/-- Definitional unfolding of `caseIBeta10Exp`. -/
theorem caseIBeta10Exp_def :
    caseIBeta10Exp = ∫ γ in (0 : ℝ)..1, invUD caseIBeta10UD γ := rfl

/-- Exact Case I expected objective coefficient
$\beta_{20} = \int_0^1 \Phi_{\tilde{\beta}_{20}^1}^{-1}(\gamma)\,d\gamma$. -/
noncomputable def caseIBeta20Exp : ℝ :=
  ∫ γ in (0 : ℝ)..1, invUD caseIBeta20UD γ

/-- Definitional unfolding of `caseIBeta20Exp`. -/
theorem caseIBeta20Exp_def :
    caseIBeta20Exp = ∫ γ in (0 : ℝ)..1, invUD caseIBeta20UD γ := rfl

/-- Exact Case I expected objective coefficient
$\beta_{30} = \int_0^1 \Phi_{\tilde{\beta}_{30}^1}^{-1}(\gamma)\,d\gamma$. -/
noncomputable def caseIBeta30Exp : ℝ :=
  ∫ γ in (0 : ℝ)..1, invUD caseIBeta30UD γ

/-- Definitional unfolding of `caseIBeta30Exp`. -/
theorem caseIBeta30Exp_def :
    caseIBeta30Exp = ∫ γ in (0 : ℝ)..1, invUD caseIBeta30UD γ := rfl

/-- Exact closed-form evaluation `caseIBeta10Exp = (650 + 5 * Real.sqrt 2) / 36`. -/
theorem caseI_beta10_exp_eq :
    caseIBeta10Exp = (650 + 5 * Real.sqrt 2) / 36 := by
  rw [caseIBeta10Exp_def,
    show caseIBeta10UD = reducedTriExpUD 10 20 25 (1 / 2) (3 / 5) from rfl,
    integral_invUD_reducedTriExpUD (by norm_num) (by norm_num) (by norm_num) (by norm_num)]
  ring

/-- Exact closed-form evaluation `caseIBeta20Exp = (118 + Real.sqrt 2) / 3`. -/
theorem caseI_beta20_exp_eq :
    caseIBeta20Exp = (118 + Real.sqrt 2) / 3 := by
  rw [caseIBeta20Exp_def,
    show caseIBeta20UD = reducedTriExpUD 30 40 50 (2 / 5) (3 / 5) from rfl,
    integral_invUD_reducedTriExpUD (by norm_num) (by norm_num) (by norm_num) (by norm_num)]
  ring

/-- Exact closed-form evaluation `caseIBeta30Exp = (830 + 5 * Real.sqrt 2) / 36`. -/
theorem caseI_beta30_exp_eq :
    caseIBeta30Exp = (830 + 5 * Real.sqrt 2) / 36 := by
  rw [caseIBeta30Exp_def,
    show caseIBeta30UD = reducedTriExpUD 15 25 30 (2 / 5) (1 / 2) from rfl,
    integral_invUD_reducedTriExpUD (by norm_num) (by norm_num) (by norm_num) (by norm_num)]
  ring

/-- Exact shift relation `caseIBeta30Exp = caseIBeta10Exp + 5`. -/
theorem caseI_beta30_exp_eq_add_five :
    caseIBeta30Exp = caseIBeta10Exp + 5 := by
  rw [caseI_beta30_exp_eq, caseI_beta10_exp_eq]; ring

/-- Tight rational enclosure `18.2519 < caseIBeta10Exp < 18.2520` and rounding bound
`|caseIBeta10Exp - 18.252| < 10⁻³`. -/
theorem caseI_beta10_exp_bounds :
    182519 / 10000 < caseIBeta10Exp ∧ caseIBeta10Exp < 182520 / 10000 ∧
      |caseIBeta10Exp - 18252 / 1000| < 1 / 1000 := by
  rcases sqrt_two_bounds with ⟨hlo, hhi⟩
  rw [caseI_beta10_exp_eq]
  exact ⟨by linarith, by linarith, abs_lt.mpr ⟨by linarith, by linarith⟩⟩

/-- Tight rational enclosure `39.8047 < caseIBeta20Exp < 39.8048` and rounding bound
`|caseIBeta20Exp - 39.804| < 10⁻³`. -/
theorem caseI_beta20_exp_bounds :
    398047 / 10000 < caseIBeta20Exp ∧ caseIBeta20Exp < 398048 / 10000 ∧
      |caseIBeta20Exp - 39804 / 1000| < 1 / 1000 := by
  rcases sqrt_two_bounds with ⟨hlo, hhi⟩
  rw [caseI_beta20_exp_eq]
  exact ⟨by linarith, by linarith, abs_lt.mpr ⟨by linarith, by linarith⟩⟩

/-- Tight rational enclosure `23.2519 < caseIBeta30Exp < 23.2520` and rounding bound
`|caseIBeta30Exp - 23.252| < 10⁻³`. -/
theorem caseI_beta30_exp_bounds :
    232519 / 10000 < caseIBeta30Exp ∧ caseIBeta30Exp < 232520 / 10000 ∧
      |caseIBeta30Exp - 23252 / 1000| < 1 / 1000 := by
  rcases sqrt_two_bounds with ⟨hlo, hhi⟩
  rw [caseI_beta30_exp_eq]
  exact ⟨by linarith, by linarith, abs_lt.mpr ⟨by linarith, by linarith⟩⟩

/-- **Case I uncertainty-space realization and exact primal solution**: for every confidence level
`γ ∈ (0, 1)`, there exists a concrete uncertainty space realizing the four independent reduced
triangular coefficients of Case I such that `x` solves the chance-constrained GP if and only if
`x = benchmarkPrimalSol caseIBeta10Exp caseIBeta20Exp caseIBeta30Exp
  (invUD caseIBeta11UD γ)`. -/
theorem exists_caseI_uncertainGP {γ : ℝ} (hγ : γ ∈ Set.Ioo (0 : ℝ) 1) :
    ∃ (Γ : Type) (inst : MeasurableSpace Γ) (M : Set Γ → ℝ) (_ : @IsUncertainMeasure Γ inst M)
      (βObj : Fin 3 → Γ → ℝ) (βIneq : Fin 1 → Fin 1 → Γ → ℝ),
      (∀ i, @Measurable Γ ℝ inst _ (βObj i)) ∧
      (∀ k i, @Measurable Γ ℝ inst _ (βIneq k i)) ∧
      IsUncertainIndependent M (jointGPCoeffs βObj βIneq) ∧
      uncertaintyDist M (βObj 0) = caseIBeta10UD ∧
      uncertaintyDist M (βObj 1) = caseIBeta20UD ∧
      uncertaintyDist M (βObj 2) = caseIBeta30UD ∧
      uncertaintyDist M (βIneq 0 0) = caseIBeta11UD ∧
      (∀ x, IsUncertainGPOpt M βObj benchmarkAlphaObj βIneq benchmarkAlphaIneq γ x ↔
        x = benchmarkPrimalSol caseIBeta10Exp caseIBeta20Exp caseIBeta30Exp
          (invUD caseIBeta11UD γ)) := by
  rcases exists_benchmarkUncertainGP
    (Φ₁₀ := reducedTriExpUD 10 20 25 (1 / 2) (3 / 5))
    (Φ₂₀ := reducedTriExpUD 30 40 50 (2 / 5) (3 / 5))
    (Φ₃₀ := reducedTriExpUD 15 25 30 (2 / 5) (1 / 2))
    (Φ₁₁ := reducedTriExpUD 6 8 9 (1 / 2) (7 / 10))
    (isRegularUD_reducedTriExpUD (by norm_num) (by norm_num) (by norm_num) (by norm_num))
    (reducedTriExpUD_mem_Icc (by norm_num) (by norm_num) (by norm_num) (by norm_num))
    (reducedTriExpUD_apply_zero (by norm_num) _ _ _ _)
    (integrableOn_invUD_reducedTriExpUD (by norm_num) (by norm_num) (by norm_num) (by norm_num))
    (isRegularUD_reducedTriExpUD (by norm_num) (by norm_num) (by norm_num) (by norm_num))
    (reducedTriExpUD_mem_Icc (by norm_num) (by norm_num) (by norm_num) (by norm_num))
    (reducedTriExpUD_apply_zero (by norm_num) _ _ _ _)
    (integrableOn_invUD_reducedTriExpUD (by norm_num) (by norm_num) (by norm_num) (by norm_num))
    (isRegularUD_reducedTriExpUD (by norm_num) (by norm_num) (by norm_num) (by norm_num))
    (reducedTriExpUD_mem_Icc (by norm_num) (by norm_num) (by norm_num) (by norm_num))
    (reducedTriExpUD_apply_zero (by norm_num) _ _ _ _)
    (integrableOn_invUD_reducedTriExpUD (by norm_num) (by norm_num) (by norm_num) (by norm_num))
    (isRegularUD_reducedTriExpUD (by norm_num) (by norm_num) (by norm_num) (by norm_num))
    (reducedTriExpUD_mem_Icc (by norm_num) (by norm_num) (by norm_num) (by norm_num))
    (reducedTriExpUD_apply_zero (by norm_num) _ _ _ _) hγ with
    ⟨Γ, inst, M, hM, βObj, βIneq, hmeasO, hmeasI, hind, hd0, hd1, hd2, hd11, _, hopt⟩
  exact ⟨Γ, inst, M, hM, βObj, βIneq, hmeasO, hmeasI, hind, hd0, hd1, hd2, hd11, hopt⟩

/-- Deterministic Case I posynomial geometric program with rounded objective coefficients
`(18.252, 39.804, 23.252)` and exact quantile constraint coefficient `invUD caseIBeta11UD γ`. -/
noncomputable def caseIRoundedGP {γ : ℝ} (hγ : γ ∈ Set.Ioo (0 : ℝ) 1) :
    Optimization.GeometricProgram (Fin 3) (Fin 3) PEmpty (Fin 1) (fun _ ↦ Fin 1) :=
  benchmarkGP (18252 / 1000) (39804 / 1000) (23252 / 1000) (invUD caseIBeta11UD γ)
    (by norm_num) (by norm_num) (by norm_num)
    (invUD_reducedTriExpUD_pos (a := 6) (b := 8) (c := 9) (θl := 1 / 2) (θr := 7 / 10)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hγ)

theorem caseIRoundedGP_def {γ : ℝ} (hγ : γ ∈ Set.Ioo (0 : ℝ) 1) :
    caseIRoundedGP hγ = benchmarkGP (18252 / 1000) (39804 / 1000) (23252 / 1000)
      (invUD caseIBeta11UD γ) (by norm_num) (by norm_num) (by norm_num)
      (invUD_reducedTriExpUD_pos (a := 6) (b := 8) (c := 9) (θl := 1 / 2) (θr := 7 / 10)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hγ) := rfl

/-- Primal-dual optimality and uniqueness for `caseIRoundedGP` at every `γ ∈ (0, 1)`. -/
theorem caseI_roundedGP_opt {γ : ℝ} (hγ : γ ∈ Set.Ioo (0 : ℝ) 1) :
    (∀ x, (caseIRoundedGP hγ).IsPrimalOpt x ↔
      x = benchmarkPrimalSol (18252 / 1000) (39804 / 1000) (23252 / 1000)
        (invUD caseIBeta11UD γ)) ∧
    IsGPDualOpt (caseIRoundedGP hγ) ![1 / 3, 1 / 3, 1 / 3] (fun _ ↦ ![2 / 3]) ∧
    gpDualObj (caseIRoundedGP hγ) ![1 / 3, 1 / 3, 1 / 3] (fun _ ↦ ![2 / 3]) =
      benchmarkOptVal (18252 / 1000) (39804 / 1000) (23252 / 1000) (invUD caseIBeta11UD γ) := by
  have h11 := invUD_reducedTriExpUD_pos (a := 6) (b := 8) (c := 9) (θl := 1 / 2) (θr := 7 / 10)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hγ
  exact ⟨fun _ ↦ isPrimalOpt_benchmarkGP_iff (by norm_num) (by norm_num) (by norm_num) h11,
    isGPDualOpt_benchmarkDualSol (by norm_num) (by norm_num) (by norm_num) h11,
    gpDualObj_benchmarkGP (by norm_num) (by norm_num) (by norm_num) h11⟩

/-- Strict monotonicity of the exact Case I optimal expected objective value on `Set.Ioo 0 1`. -/
theorem strictMonoOn_caseI_exactOptVal :
    StrictMonoOn (fun γ ↦ benchmarkOptVal caseIBeta10Exp caseIBeta20Exp caseIBeta30Exp
      (invUD caseIBeta11UD γ)) (Set.Ioo (0 : ℝ) 1) :=
  strictMonoOn_benchmarkOptVal_invUD (Φ₁₁ := reducedTriExpUD 6 8 9 (1 / 2) (7 / 10))
    (by linarith [caseI_beta10_exp_bounds.1])
    (by linarith [caseI_beta20_exp_bounds.1])
    (by linarith [caseI_beta30_exp_bounds.1])
    (isRegularUD_reducedTriExpUD (by norm_num) (by norm_num) (by norm_num) (by norm_num))
    (reducedTriExpUD_mem_Icc (by norm_num) (by norm_num) (by norm_num) (by norm_num))
    (reducedTriExpUD_apply_zero (by norm_num) _ _ _ _)

/-- Strict monotonicity of the rounded Case I optimal expected objective value on `Set.Ioo 0 1`. -/
theorem strictMonoOn_caseI_roundedOptVal :
    StrictMonoOn (fun γ ↦ benchmarkOptVal (18252 / 1000) (39804 / 1000) (23252 / 1000)
      (invUD caseIBeta11UD γ)) (Set.Ioo (0 : ℝ) 1) :=
  strictMonoOn_benchmarkOptVal_invUD (Φ₁₁ := reducedTriExpUD 6 8 9 (1 / 2) (7 / 10))
    (by norm_num) (by norm_num) (by norm_num)
    (isRegularUD_reducedTriExpUD (by norm_num) (by norm_num) (by norm_num) (by norm_num))
    (reducedTriExpUD_mem_Icc (by norm_num) (by norm_num) (by norm_num) (by norm_num))
    (reducedTriExpUD_apply_zero (by norm_num) _ _ _ _)

/-- Strict monotonicity of each Case I optimal primal decision coordinate on `Set.Ioo 0 1`. -/
theorem strictMonoOn_caseI_exactPrimalSol (j : Fin 3) :
    StrictMonoOn (fun γ ↦ benchmarkPrimalSol caseIBeta10Exp caseIBeta20Exp caseIBeta30Exp
      (invUD caseIBeta11UD γ) j) (Set.Ioo (0 : ℝ) 1) :=
  strictMonoOn_benchmarkPrimalSol_invUD (Φ₁₁ := reducedTriExpUD 6 8 9 (1 / 2) (7 / 10))
    (by linarith [caseI_beta10_exp_bounds.1])
    (by linarith [caseI_beta20_exp_bounds.1])
    (by linarith [caseI_beta30_exp_bounds.1])
    (isRegularUD_reducedTriExpUD (by norm_num) (by norm_num) (by norm_num) (by norm_num))
    (reducedTriExpUD_mem_Icc (by norm_num) (by norm_num) (by norm_num) (by norm_num))
    (reducedTriExpUD_apply_zero (by norm_num) _ _ _ _) j

/-- Numerical verification of all nine Case I confidence-level rows ($\gamma = 0.1, \ldots, 0.9$):
every primal coordinate agrees within $10^{-3}$ and every expected objective value agrees within
$2 \times 10^{-2}$. -/
theorem caseI_table1_all_rows :
    let sol (γ : ℝ) :=
      benchmarkPrimalSol (18252 / 1000) (39804 / 1000) (23252 / 1000) (invUD caseIBeta11UD γ)
    let val (γ : ℝ) :=
      benchmarkOptVal (18252 / 1000) (39804 / 1000) (23252 / 1000) (invUD caseIBeta11UD γ)
    (|sol (1 / 10) 0 - 2930 / 1000| < 1 / 1000 ∧ |sol (1 / 10) 1 - 1712 / 1000| < 1 / 1000 ∧
      |sol (1 / 10) 2 - 1344 / 1000| < 1 / 1000 ∧ |val (1 / 10) - 274632 / 1000| < 2 / 100) ∧
    (|sol (2 / 10) 0 - 2974 / 1000| < 1 / 1000 ∧ |sol (2 / 10) 1 - 1737 / 1000| < 1 / 1000 ∧
      |sol (2 / 10) 2 - 1364 / 1000| < 1 / 1000 ∧ |val (2 / 10) - 282857 / 1000| < 2 / 100) ∧
    (|sol (3 / 10) 0 - 3006 / 1000| < 1 / 1000 ∧ |sol (3 / 10) 1 - 1756 / 1000| < 1 / 1000 ∧
      |sol (3 / 10) 2 - 1379 / 1000| < 1 / 1000 ∧ |val (3 / 10) - 289113 / 1000| < 2 / 100) ∧
    (|sol (4 / 10) 0 - 3035 / 1000| < 1 / 1000 ∧ |sol (4 / 10) 1 - 1773 / 1000| < 1 / 1000 ∧
      |sol (4 / 10) 2 - 1392 / 1000| < 1 / 1000 ∧ |val (4 / 10) - 294700 / 1000| < 2 / 100) ∧
    (|sol (5 / 10) 0 - 3063 / 1000| < 1 / 1000 ∧ |sol (5 / 10) 1 - 1789 / 1000| < 1 / 1000 ∧
      |sol (5 / 10) 2 - 1405 / 1000| < 1 / 1000 ∧ |val (5 / 10) - 300156 / 1000| < 2 / 100) ∧
    (|sol (6 / 10) 0 - 3088 / 1000| < 1 / 1000 ∧ |sol (6 / 10) 1 - 1804 / 1000| < 1 / 1000 ∧
      |sol (6 / 10) 2 - 1416 / 1000| < 1 / 1000 ∧ |val (6 / 10) - 304971 / 1000| < 2 / 100) ∧
    (|sol (7 / 10) 0 - 3109 / 1000| < 1 / 1000 ∧ |sol (7 / 10) 1 - 1816 / 1000| < 1 / 1000 ∧
      |sol (7 / 10) 2 - 1425 / 1000| < 1 / 1000 ∧ |val (7 / 10) - 309107 / 1000| < 2 / 100) ∧
    (|sol (8 / 10) 0 - 3128 / 1000| < 1 / 1000 ∧ |sol (8 / 10) 1 - 1828 / 1000| < 1 / 1000 ∧
      |sol (8 / 10) 2 - 1435 / 1000| < 1 / 1000 ∧ |val (8 / 10) - 313064 / 1000| < 2 / 100) ∧
    (|sol (9 / 10) 0 - 3156 / 1000| < 1 / 1000 ∧ |sol (9 / 10) 1 - 1844 / 1000| < 1 / 1000 ∧
      |sol (9 / 10) 2 - 1447 / 1000| < 1 / 1000 ∧ |val (9 / 10) - 318663 / 1000| < 2 / 100) := by
  dsimp only
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · refine benchmark_table_row_approx (blo := 336927 / 50000) (bhi := 134771 / 20000)
      (vlo := 171637 / 625) (vhi := 686549 / 2500) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) ?_ (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num)
    rw [caseI_beta11_Inv_eq (by norm_num)]; norm_num
    simpa [show (6 : ℝ) + 36927 / 50000 = 336927 / 50000 by norm_num,
      show (6 : ℝ) + 14771 / 20000 = 134771 / 20000 by norm_num] using
      add_sqrt_mem_Icc (base := 6) (q := 6 / 11) (slo := 36927 / 50000) (shi := 14771 / 20000)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · refine benchmark_table_row_approx (blo := 352223 / 50000) (bhi := 704447 / 100000)
      (vlo := 2828691 / 10000) (vhi := 1414347 / 5000) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) ?_ (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num)
    rw [caseI_beta11_Inv_eq (by norm_num)]; norm_num
    simpa [show (6 : ℝ) + 52223 / 50000 = 352223 / 50000 by norm_num,
      show (6 : ℝ) + 104447 / 100000 = 704447 / 100000 by norm_num] using
      add_sqrt_mem_Icc (base := 6) (q := 12 / 11) (slo := 52223 / 50000) (shi := 104447 / 100000)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · refine benchmark_table_row_approx (blo := 9099 / 1250) (bhi := 727921 / 100000)
      (vlo := 2891187 / 10000) (vhi := 289119 / 1000) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) ?_ (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num)
    rw [caseI_beta11_Inv_eq (by norm_num)]; norm_num
    simpa [show (6 : ℝ) + 1599 / 1250 = 9099 / 1250 by norm_num,
      show (6 : ℝ) + 127921 / 100000 = 727921 / 100000 by norm_num] using
      add_sqrt_mem_Icc (base := 6) (q := 18 / 11) (slo := 1599 / 1250) (shi := 127921 / 100000)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · refine benchmark_table_row_approx (blo := 749071 / 100000) (bhi := 46817 / 6250)
      (vlo := 736731 / 2500) (vhi := 184183 / 625) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) ?_ (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num)
    rw [caseI_beta11_Inv_eq (by norm_num)]; norm_num
    simpa [show (6 : ℝ) + 149071 / 100000 = 749071 / 100000 by norm_num,
      show (6 : ℝ) + 9317 / 6250 = 46817 / 6250 by norm_num] using
      add_sqrt_mem_Icc (base := 6) (q := 20 / 9) (slo := 149071 / 100000) (shi := 9317 / 6250)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · refine benchmark_table_row_approx (blo := 769967 / 100000) (bhi := 48123 / 6250)
      (vlo := 3001477 / 10000) (vhi := 3001481 / 10000) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) ?_ (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num)
    rw [caseI_beta11_Inv_eq (by norm_num)]; norm_num
    simpa [show (6 : ℝ) + 169967 / 100000 = 769967 / 100000 by norm_num,
      show (6 : ℝ) + 10623 / 6250 = 48123 / 6250 by norm_num] using
      add_sqrt_mem_Icc (base := 6) (q := 26 / 9) (slo := 169967 / 100000) (shi := 10623 / 6250)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · refine benchmark_table_row_approx (blo := 788561 / 100000) (bhi := 394281 / 50000)
      (vlo := 3049607 / 10000) (vhi := 3049611 / 10000) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) ?_ (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num)
    rw [caseI_beta11_Inv_eq (by norm_num)]; norm_num
    simpa [show (6 : ℝ) + 188561 / 100000 = 788561 / 100000 by norm_num,
      show (6 : ℝ) + 94281 / 50000 = 394281 / 50000 by norm_num] using
      add_sqrt_mem_Icc (base := 6) (q := 32 / 9) (slo := 188561 / 100000) (shi := 94281 / 50000)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · refine benchmark_table_row_approx (blo := 804653 / 100000) (bhi := 402327 / 50000)
      (vlo := 772739 / 2500) (vhi := 3090959 / 10000) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) ?_ (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num)
    rw [caseI_beta11_Inv_eq (by norm_num)]; norm_num
    simpa [show (9 : ℝ) - 95347 / 100000 = 804653 / 100000 by norm_num,
      show (9 : ℝ) - 47673 / 50000 = 402327 / 50000 by norm_num] using
      sub_sqrt_mem_Icc (base := 9) (q := 10 / 11) (slo := 47673 / 50000) (shi := 95347 / 100000)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · refine benchmark_table_row_approx (blo := 820227 / 100000) (bhi := 205057 / 25000)
      (vlo := 391339 / 1250) (vhi := 626143 / 2000) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) ?_ (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num)
    rw [caseI_beta11_Inv_eq (by norm_num)]; norm_num
    simpa [show (9 : ℝ) - 79773 / 100000 = 820227 / 100000 by norm_num,
      show (9 : ℝ) - 19943 / 25000 = 205057 / 25000 by norm_num] using
      sub_sqrt_mem_Icc (base := 9) (q := 7 / 11) (slo := 19943 / 25000) (shi := 79773 / 100000)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · refine benchmark_table_row_approx (blo := 105283 / 12500) (bhi := 168453 / 20000)
      (vlo := 3186539 / 10000) (vhi := 1593271 / 5000) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) ?_ (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num)
    rw [caseI_beta11_Inv_eq (by norm_num)]; norm_num
    simpa [show (9 : ℝ) - 7217 / 12500 = 105283 / 12500 by norm_num,
      show (9 : ℝ) - 11547 / 20000 = 168453 / 20000 by norm_num] using
      sub_sqrt_mem_Icc (base := 9) (q := 1 / 3) (slo := 11547 / 20000) (shi := 7217 / 12500)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num)

/-! ### 3. Case II: Trapezoidal Two-Fold Uncertainty and Source Discrepancies -/

/-- Case II expected-value reduced distribution of $\tilde{\beta}_{10}^2 =
\mathcal{TRA}(10, 15, 20, 25; 1/2, 3/5)$. -/
noncomputable def caseIIBeta10UD (x : ℝ) : ℝ :=
  reducedTraExpUD 10 15 20 25 (1 / 2) (3 / 5) x

/-- Definitional unfolding of `caseIIBeta10UD`. -/
theorem caseIIBeta10UD_def (x : ℝ) :
    caseIIBeta10UD x = reducedTraExpUD 10 15 20 25 (1 / 2) (3 / 5) x := rfl

/-- Case II expected-value reduced distribution of $\tilde{\beta}_{20}^2 =
\mathcal{TRA}(30, 40, 50, 60; 2/5, 3/5)$. -/
noncomputable def caseIIBeta20UD (x : ℝ) : ℝ :=
  reducedTraExpUD 30 40 50 60 (2 / 5) (3 / 5) x

/-- Definitional unfolding of `caseIIBeta20UD`. -/
theorem caseIIBeta20UD_def (x : ℝ) :
    caseIIBeta20UD x = reducedTraExpUD 30 40 50 60 (2 / 5) (3 / 5) x := rfl

/-- Case II expected-value reduced distribution of $\tilde{\beta}_{30}^2 =
\mathcal{TRA}(15, 20, 25, 30; 2/5, 1/2)$. -/
noncomputable def caseIIBeta30UD (x : ℝ) : ℝ :=
  reducedTraExpUD 15 20 25 30 (2 / 5) (1 / 2) x

/-- Definitional unfolding of `caseIIBeta30UD`. -/
theorem caseIIBeta30UD_def (x : ℝ) :
    caseIIBeta30UD x = reducedTraExpUD 15 20 25 30 (2 / 5) (1 / 2) x := rfl

/-- Case II expected-value reduced distribution of $\tilde{\beta}_{11}^2 =
\mathcal{TRA}(6, 7, 8, 9; 1/2, 7/10)$. -/
noncomputable def caseIIBeta11UD (x : ℝ) : ℝ :=
  reducedTraExpUD 6 7 8 9 (1 / 2) (7 / 10) x

/-- Definitional unfolding of `caseIIBeta11UD`. -/
theorem caseIIBeta11UD_def (x : ℝ) :
    caseIIBeta11UD x = reducedTraExpUD 6 7 8 9 (1 / 2) (7 / 10) x := rfl

/-- Explicit 10-branch piecewise formula for `caseIIBeta10UD`. -/
theorem caseII_beta10_UD_eq (x : ℝ) :
    caseIIBeta10UD x =
      if x ≤ 10 then 0
      else if x ≤ 10 + 5 / Real.sqrt 2 then
        (x - 10) ^ 2 / 100 + 1 / 20 * ((x - 10) ^ 2 / 100)
      else if x < 15 then
        (x - 10) ^ 2 / 100 + 1 / 20 * (1 / 4 - (x - 10) ^ 2 / 100)
      else if x = 15 then 1 / 4
      else if x ≤ 35 / 2 then
        (2 * x - 25) / 20 + 1 / 20 * ((2 * x - 25) / 20 - 1 / 4)
      else if x < 20 then
        (2 * x - 25) / 20 + 1 / 20 * (3 / 4 - (2 * x - 25) / 20)
      else if x = 20 then 3 / 4
      else if x ≤ 25 - 5 / Real.sqrt 2 then
        1 - (25 - x) ^ 2 / 100 + 1 / 20 * (1 / 4 - (25 - x) ^ 2 / 100)
      else if x < 25 then
        1 - (25 - x) ^ 2 / 100 + 1 / 20 * ((25 - x) ^ 2 / 100)
      else 1 := by
  rw [caseIIBeta10UD_def, reducedTraExpUD_def]
  norm_num; split_ifs <;> ring

/-- Explicit 10-branch piecewise formula for `caseIIBeta20UD`. -/
theorem caseII_beta20_UD_eq (x : ℝ) :
    caseIIBeta20UD x =
      if x ≤ 30 then 0
      else if x ≤ 30 + 5 * Real.sqrt 2 then
        (x - 30) ^ 2 / 400 + 1 / 10 * ((x - 30) ^ 2 / 400)
      else if x < 40 then
        (x - 30) ^ 2 / 400 + 1 / 10 * (1 / 4 - (x - 30) ^ 2 / 400)
      else if x = 40 then 1 / 4
      else if x ≤ 45 then
        (2 * x - 70) / 40 + 1 / 10 * ((2 * x - 70) / 40 - 1 / 4)
      else if x < 50 then
        (2 * x - 70) / 40 + 1 / 10 * (3 / 4 - (2 * x - 70) / 40)
      else if x = 50 then 3 / 4
      else if x ≤ 60 - 5 * Real.sqrt 2 then
        1 - (60 - x) ^ 2 / 400 + 1 / 10 * (1 / 4 - (60 - x) ^ 2 / 400)
      else if x < 60 then
        1 - (60 - x) ^ 2 / 400 + 1 / 10 * ((60 - x) ^ 2 / 400)
      else 1 := by
  rw [caseIIBeta20UD_def, reducedTraExpUD_def, div_sqrt_two_eq _ 5 (by norm_num),
    div_sqrt_two_eq _ 5 (by norm_num)]
  norm_num; split_ifs <;> ring

/-- Explicit 10-branch piecewise formula for `caseIIBeta30UD`. -/
theorem caseII_beta30_UD_eq (x : ℝ) :
    caseIIBeta30UD x =
      if x ≤ 15 then 0
      else if x ≤ 15 + 5 / Real.sqrt 2 then
        (x - 15) ^ 2 / 100 + 1 / 20 * ((x - 15) ^ 2 / 100)
      else if x < 20 then
        (x - 15) ^ 2 / 100 + 1 / 20 * (1 / 4 - (x - 15) ^ 2 / 100)
      else if x = 20 then 1 / 4
      else if x ≤ 45 / 2 then
        (2 * x - 35) / 20 + 1 / 20 * ((2 * x - 35) / 20 - 1 / 4)
      else if x < 25 then
        (2 * x - 35) / 20 + 1 / 20 * (3 / 4 - (2 * x - 35) / 20)
      else if x = 25 then 3 / 4
      else if x ≤ 30 - 5 / Real.sqrt 2 then
        1 - (30 - x) ^ 2 / 100 + 1 / 20 * (1 / 4 - (30 - x) ^ 2 / 100)
      else if x < 30 then
        1 - (30 - x) ^ 2 / 100 + 1 / 20 * ((30 - x) ^ 2 / 100)
      else 1 := by
  rw [caseIIBeta30UD_def, reducedTraExpUD_def]
  norm_num; split_ifs <;> ring

/-- Explicit 10-branch piecewise formula for `caseIIBeta11UD`. -/
theorem caseII_beta11_UD_eq (x : ℝ) :
    caseIIBeta11UD x =
      if x ≤ 6 then 0
      else if x ≤ 6 + 1 / Real.sqrt 2 then
        (x - 6) ^ 2 / 4 + 1 / 10 * ((x - 6) ^ 2 / 4)
      else if x < 7 then
        (x - 6) ^ 2 / 4 + 1 / 10 * (1 / 4 - (x - 6) ^ 2 / 4)
      else if x = 7 then 1 / 4
      else if x ≤ 15 / 2 then
        (2 * x - 13) / 4 + 1 / 10 * ((2 * x - 13) / 4 - 1 / 4)
      else if x < 8 then
        (2 * x - 13) / 4 + 1 / 10 * (3 / 4 - (2 * x - 13) / 4)
      else if x = 8 then 3 / 4
      else if x ≤ 9 - 1 / Real.sqrt 2 then
        1 - (9 - x) ^ 2 / 4 + 1 / 10 * (1 / 4 - (9 - x) ^ 2 / 4)
      else if x < 9 then
        1 - (9 - x) ^ 2 / 4 + 1 / 10 * ((9 - x) ^ 2 / 4)
      else 1 := by
  rw [caseIIBeta11UD_def, reducedTraExpUD_def]
  norm_num; split_ifs <;> ring

/-- Translation symmetry `caseIIBeta30UD (x + 5) = caseIIBeta10UD x`. -/
theorem caseII_beta30_UD_add_five (x : ℝ) :
    caseIIBeta30UD (x + 5) = caseIIBeta10UD x := by
  have hle (y : ℝ) : x + 5 ≤ y ↔ x ≤ y - 5 := ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩
  have hlt (y : ℝ) : x + 5 < y ↔ x < y - 5 := ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩
  have heq (y : ℝ) : x + 5 = y ↔ x = y - 5 := ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩
  rw [caseII_beta30_UD_eq, caseII_beta10_UD_eq]
  simp only [hle, hlt, heq,
    show (15 + 5 / Real.sqrt 2 - 5 : ℝ) = 10 + 5 / Real.sqrt 2 by ring,
    show (30 - 5 / Real.sqrt 2 - 5 : ℝ) = 25 - 5 / Real.sqrt 2 by ring,
    show (x + 5 - 15 : ℝ) = x - 10 by ring,
    show (2 * (x + 5) - 35 : ℝ) = 2 * x - 25 by ring,
    show (30 - (x + 5) : ℝ) = 25 - x by ring]
  norm_num

/-- Explicit 6-branch quantile inverse of `caseIIBeta10UD` on `(0, 1)`, with the fifth-branch
linear coefficient `-2000 / 21 * γ` under the radical. -/
theorem caseII_beta10_Inv_eq {γ : ℝ} (hγ : γ ∈ Set.Ioo (0 : ℝ) 1) :
    invUD caseIIBeta10UD γ =
      if γ ≤ 21 / 160 then 10 + Real.sqrt (2000 / 21 * γ)
      else if γ ≤ 1 / 4 then 10 + Real.sqrt (2000 / 19 * γ - 25 / 19)
      else if γ ≤ 41 / 80 then 200 / 21 * γ + 265 / 21
      else if γ ≤ 3 / 4 then 200 / 19 * γ + 230 / 19
      else if γ ≤ 141 / 160 then 25 - Real.sqrt (675 / 7 - 2000 / 21 * γ)
      else 25 - Real.sqrt (2000 / 19 - 2000 / 19 * γ) := by
  rw [show caseIIBeta10UD = reducedTraExpUD 10 15 20 25 (1 / 2) (3 / 5) from rfl,
    invUD_reducedTraExpUD (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hγ,
    reducedTraExpInv_def, reducedTraOptInv_def]
  dsimp only; split_ifs <;> first | linarith | ring1 | (congr 1; congr 1; ring1)

/-- Explicit 6-branch quantile inverse of `caseIIBeta20UD` on `(0, 1)`. -/
theorem caseII_beta20_Inv_eq {γ : ℝ} (hγ : γ ∈ Set.Ioo (0 : ℝ) 1) :
    invUD caseIIBeta20UD γ =
      if γ ≤ 11 / 80 then 30 + Real.sqrt (4000 / 11 * γ)
      else if γ ≤ 1 / 4 then 30 + Real.sqrt (4000 / 9 * γ - 100 / 9)
      else if γ ≤ 21 / 40 then 200 / 11 * γ + 390 / 11
      else if γ ≤ 3 / 4 then 200 / 9 * γ + 100 / 3
      else if γ ≤ 71 / 80 then 60 - Real.sqrt (4100 / 11 - 4000 / 11 * γ)
      else 60 - Real.sqrt (4000 / 9 - 4000 / 9 * γ) := by
  rw [show caseIIBeta20UD = reducedTraExpUD 30 40 50 60 (2 / 5) (3 / 5) from rfl,
    invUD_reducedTraExpUD (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hγ,
    reducedTraExpInv_def, reducedTraOptInv_def]
  dsimp only; split_ifs <;> first | linarith | ring1 | (congr 1; congr 1; ring1)

/-- Explicit 6-branch quantile inverse of `caseIIBeta30UD` on `(0, 1)`, with the fifth-branch
linear coefficient `-2000 / 21 * γ` under the radical. -/
theorem caseII_beta30_Inv_eq {γ : ℝ} (hγ : γ ∈ Set.Ioo (0 : ℝ) 1) :
    invUD caseIIBeta30UD γ =
      if γ ≤ 21 / 160 then 15 + Real.sqrt (2000 / 21 * γ)
      else if γ ≤ 1 / 4 then 15 + Real.sqrt (2000 / 19 * γ - 25 / 19)
      else if γ ≤ 41 / 80 then 200 / 21 * γ + 370 / 21
      else if γ ≤ 3 / 4 then 200 / 19 * γ + 325 / 19
      else if γ ≤ 141 / 160 then 30 - Real.sqrt (675 / 7 - 2000 / 21 * γ)
      else 30 - Real.sqrt (2000 / 19 - 2000 / 19 * γ) := by
  rw [show caseIIBeta30UD = reducedTraExpUD 15 20 25 30 (2 / 5) (1 / 2) from rfl,
    invUD_reducedTraExpUD (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hγ,
    reducedTraExpInv_def, reducedTraOptInv_def]
  dsimp only; split_ifs <;> first | linarith | ring1 | (congr 1; congr 1; ring1)

/-- Explicit 6-branch quantile inverse of `caseIIBeta11UD` on `(0, 1)`. -/
theorem caseII_beta11_Inv_eq {γ : ℝ} (hγ : γ ∈ Set.Ioo (0 : ℝ) 1) :
    invUD caseIIBeta11UD γ =
      if γ ≤ 11 / 80 then 6 + Real.sqrt (40 / 11 * γ)
      else if γ ≤ 1 / 4 then 6 + Real.sqrt (40 / 9 * γ - 1 / 9)
      else if γ ≤ 21 / 40 then 20 / 11 * γ + 72 / 11
      else if γ ≤ 3 / 4 then 20 / 9 * γ + 19 / 3
      else if γ ≤ 71 / 80 then 9 - Real.sqrt (41 / 11 - 40 / 11 * γ)
      else 9 - Real.sqrt (40 / 9 - 40 / 9 * γ) := by
  rw [show caseIIBeta11UD = reducedTraExpUD 6 7 8 9 (1 / 2) (7 / 10) from rfl,
    invUD_reducedTraExpUD (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hγ,
    reducedTraExpInv_def, reducedTraOptInv_def]
  dsimp only; split_ifs <;> first | linarith | ring1 | (congr 1; congr 1; ring1)

/-- Quantile shift identity `invUD caseIIBeta30UD γ = invUD caseIIBeta10UD γ + 5` on `(0, 1)`.
-/
theorem caseII_beta30_Inv_eq_add_five {γ : ℝ} (hγ : γ ∈ Set.Ioo (0 : ℝ) 1) :
    invUD caseIIBeta30UD γ = invUD caseIIBeta10UD γ + 5 := by
  rw [caseII_beta30_Inv_eq hγ, caseII_beta10_Inv_eq hγ]; split_ifs <;> ring

/-- **Counterexample to the unscaled fifth-branch radical coefficient `-200 / 21 * γ` for
`caseIIBeta10UD`**: at `γ = 3 / 4 ∈ [3 / 4, 141 / 160]`, `invUD caseIIBeta10UD (3 / 4) = 20`,
whereas `25 - Real.sqrt (675 / 7 - 200 / 21 * (3 / 4)) ≠ 20`. -/
theorem caseII_beta10_invUD_at_three_quarters_ne_printed :
    (3 / 4 : ℝ) ∈ Set.Icc (3 / 4 : ℝ) (141 / 160) ∧
      invUD caseIIBeta10UD (3 / 4) = 20 ∧
      invUD caseIIBeta10UD (3 / 4) ≠ 25 - Real.sqrt (675 / 7 - 200 / 21 * (3 / 4)) := by
  have hval : invUD caseIIBeta10UD (3 / 4) = 20 := by
    rw [caseII_beta10_Inv_eq (by norm_num)]; norm_num
  refine ⟨by norm_num, hval, ?_⟩
  rw [hval]; intro heq
  have hsq : Real.sqrt (625 / 7 : ℝ) ^ 2 = (5 : ℝ) ^ 2 := by
    congr 1
    have hr : (675 / 7 - 200 / 21 * (3 / 4) : ℝ) = 625 / 7 := by norm_num
    rw [hr] at heq; linarith
  rw [Real.sq_sqrt (by norm_num)] at hsq
  norm_num at hsq

/-- **Counterexample to the unscaled fifth-branch radical coefficient `-200 / 21 * γ` for
`caseIIBeta30UD`**: at `γ = 3 / 4 ∈ [3 / 4, 141 / 160]`, `invUD caseIIBeta30UD (3 / 4) = 25`,
whereas `30 - Real.sqrt (675 / 7 - 200 / 21 * (3 / 4)) ≠ 25`. -/
theorem caseII_beta30_invUD_at_three_quarters_ne_printed :
    (3 / 4 : ℝ) ∈ Set.Icc (3 / 4 : ℝ) (141 / 160) ∧
      invUD caseIIBeta30UD (3 / 4) = 25 ∧
      invUD caseIIBeta30UD (3 / 4) ≠ 30 - Real.sqrt (675 / 7 - 200 / 21 * (3 / 4)) := by
  have hval : invUD caseIIBeta30UD (3 / 4) = 25 := by
    rw [caseII_beta30_Inv_eq (by norm_num)]; norm_num
  refine ⟨by norm_num, hval, ?_⟩
  rw [hval]; intro heq
  have hsq : Real.sqrt (625 / 7 : ℝ) ^ 2 = (5 : ℝ) ^ 2 := by
    congr 1
    have hr : (675 / 7 - 200 / 21 * (3 / 4) : ℝ) = 625 / 7 := by norm_num
    rw [hr] at heq; linarith
  rw [Real.sq_sqrt (by norm_num)] at hsq
  norm_num at hsq

/-- Exact Case II expected objective coefficient
$\beta_{10} = \int_0^1 \Phi_{\tilde{\beta}_{10}^1}^{-1}(\gamma)\,d\gamma$. -/
noncomputable def caseIIBeta10Exp : ℝ :=
  ∫ γ in (0 : ℝ)..1, invUD caseIIBeta10UD γ

/-- Definitional unfolding of `caseIIBeta10Exp`. -/
theorem caseIIBeta10Exp_def :
    caseIIBeta10Exp = ∫ γ in (0 : ℝ)..1, invUD caseIIBeta10UD γ := rfl

/-- Exact Case II expected objective coefficient
$\beta_{20} = \int_0^1 \Phi_{\tilde{\beta}_{20}^1}^{-1}(\gamma)\,d\gamma$. -/
noncomputable def caseIIBeta20Exp : ℝ :=
  ∫ γ in (0 : ℝ)..1, invUD caseIIBeta20UD γ

/-- Definitional unfolding of `caseIIBeta20Exp`. -/
theorem caseIIBeta20Exp_def :
    caseIIBeta20Exp = ∫ γ in (0 : ℝ)..1, invUD caseIIBeta20UD γ := rfl

/-- Exact Case II expected objective coefficient
$\beta_{30} = \int_0^1 \Phi_{\tilde{\beta}_{30}^1}^{-1}(\gamma)\,d\gamma$. -/
noncomputable def caseIIBeta30Exp : ℝ :=
  ∫ γ in (0 : ℝ)..1, invUD caseIIBeta30UD γ

/-- Definitional unfolding of `caseIIBeta30Exp`. -/
theorem caseIIBeta30Exp_def :
    caseIIBeta30Exp = ∫ γ in (0 : ℝ)..1, invUD caseIIBeta30UD γ := rfl

/-- Exact closed-form evaluation `caseIIBeta10Exp = (1669 + 4 * Real.sqrt 2) / 96`. -/
theorem caseII_beta10_exp_eq :
    caseIIBeta10Exp = (1669 + 4 * Real.sqrt 2) / 96 := by
  rw [caseIIBeta10Exp_def,
    show caseIIBeta10UD = reducedTraExpUD 10 15 20 25 (1 / 2) (3 / 5) from rfl,
    integral_invUD_reducedTraExpUD (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num)]
  ring

/-- Exact closed-form evaluation `caseIIBeta20Exp = (1069 + 4 * Real.sqrt 2) / 24`. -/
theorem caseII_beta20_exp_eq :
    caseIIBeta20Exp = (1069 + 4 * Real.sqrt 2) / 24 := by
  rw [caseIIBeta20Exp_def,
    show caseIIBeta20UD = reducedTraExpUD 30 40 50 60 (2 / 5) (3 / 5) from rfl,
    integral_invUD_reducedTraExpUD (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num)]
  ring

/-- Exact closed-form evaluation `caseIIBeta30Exp = (2149 + 4 * Real.sqrt 2) / 96`. -/
theorem caseII_beta30_exp_eq :
    caseIIBeta30Exp = (2149 + 4 * Real.sqrt 2) / 96 := by
  rw [caseIIBeta30Exp_def,
    show caseIIBeta30UD = reducedTraExpUD 15 20 25 30 (2 / 5) (1 / 2) from rfl,
    integral_invUD_reducedTraExpUD (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num)]
  ring

/-- Exact shift relation `caseIIBeta30Exp = caseIIBeta10Exp + 5`. -/
theorem caseII_beta30_exp_eq_add_five :
    caseIIBeta30Exp = caseIIBeta10Exp + 5 := by
  rw [caseII_beta30_exp_eq, caseII_beta10_exp_eq]; ring

/-- Tight enclosure `17.4443 < caseIIBeta10Exp < 17.4444` and separation `> 0.3` from the
printed value `17.745`. -/
theorem caseII_beta10_exp_bounds_and_discrepancy :
    174443 / 10000 < caseIIBeta10Exp ∧ caseIIBeta10Exp < 174444 / 10000 ∧
      3 / 10 < |caseIIBeta10Exp - 17745 / 1000| := by
  rcases sqrt_two_bounds with ⟨hlo, hhi⟩
  rw [caseII_beta10_exp_eq]
  have hlt : (1669 + 4 * Real.sqrt 2) / 96 - 17745 / 1000 < 0 := by linarith
  exact ⟨by linarith, by linarith, by rw [abs_of_neg hlt]; linarith⟩

/-- Tight enclosure `44.7773 < caseIIBeta20Exp < 44.7774` and separation `> 10⁻³` from the
printed value `44.779`. -/
theorem caseII_beta20_exp_bounds_and_discrepancy :
    447773 / 10000 < caseIIBeta20Exp ∧ caseIIBeta20Exp < 447774 / 10000 ∧
      1 / 1000 < |caseIIBeta20Exp - 44779 / 1000| := by
  rcases sqrt_two_bounds with ⟨hlo, hhi⟩
  rw [caseII_beta20_exp_eq]
  have hlt : (1069 + 4 * Real.sqrt 2) / 24 - 44779 / 1000 < 0 := by linarith
  exact ⟨by linarith, by linarith, by rw [abs_of_neg hlt]; linarith⟩

/-- Tight enclosure `22.4443 < caseIIBeta30Exp < 22.4444`, separation `> 0.6` from the printed
value `21.775`, and shift mismatch `21.775 - 17.745 ≠ 5`. -/
theorem caseII_beta30_exp_bounds_and_discrepancy :
    224443 / 10000 < caseIIBeta30Exp ∧ caseIIBeta30Exp < 224444 / 10000 ∧
      6 / 10 < |caseIIBeta30Exp - 21775 / 1000| ∧
      (21775 / 1000 : ℝ) - 17745 / 1000 ≠ 5 := by
  rcases sqrt_two_bounds with ⟨hlo, hhi⟩
  rw [caseII_beta30_exp_eq]
  have hgt : 0 < (2149 + 4 * Real.sqrt 2) / 96 - 21775 / 1000 := by linarith
  exact ⟨by linarith, by linarith, by rw [abs_of_pos hgt]; linarith, by norm_num⟩

/-- **Case II uncertainty-space realization and exact primal solution**: for every confidence level
`γ ∈ (0, 1)`, there exists a concrete uncertainty space realizing the four independent reduced
trapezoidal coefficients of Case II such that `x` solves the chance-constrained GP if and only if
`x = benchmarkPrimalSol caseIIBeta10Exp caseIIBeta20Exp caseIIBeta30Exp
  (invUD caseIIBeta11UD γ)`. -/
theorem exists_caseII_uncertainGP {γ : ℝ} (hγ : γ ∈ Set.Ioo (0 : ℝ) 1) :
    ∃ (Γ : Type) (inst : MeasurableSpace Γ) (M : Set Γ → ℝ) (_ : @IsUncertainMeasure Γ inst M)
      (βObj : Fin 3 → Γ → ℝ) (βIneq : Fin 1 → Fin 1 → Γ → ℝ),
      (∀ i, @Measurable Γ ℝ inst _ (βObj i)) ∧
      (∀ k i, @Measurable Γ ℝ inst _ (βIneq k i)) ∧
      IsUncertainIndependent M (jointGPCoeffs βObj βIneq) ∧
      uncertaintyDist M (βObj 0) = caseIIBeta10UD ∧
      uncertaintyDist M (βObj 1) = caseIIBeta20UD ∧
      uncertaintyDist M (βObj 2) = caseIIBeta30UD ∧
      uncertaintyDist M (βIneq 0 0) = caseIIBeta11UD ∧
      (∀ x, IsUncertainGPOpt M βObj benchmarkAlphaObj βIneq benchmarkAlphaIneq γ x ↔
        x = benchmarkPrimalSol caseIIBeta10Exp caseIIBeta20Exp caseIIBeta30Exp
          (invUD caseIIBeta11UD γ)) := by
  rcases exists_benchmarkUncertainGP
    (Φ₁₀ := reducedTraExpUD 10 15 20 25 (1 / 2) (3 / 5))
    (Φ₂₀ := reducedTraExpUD 30 40 50 60 (2 / 5) (3 / 5))
    (Φ₃₀ := reducedTraExpUD 15 20 25 30 (2 / 5) (1 / 2))
    (Φ₁₁ := reducedTraExpUD 6 7 8 9 (1 / 2) (7 / 10))
    (isRegularUD_reducedTraExpUD (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num))
    (reducedTraExpUD_mem_Icc (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num))
    (reducedTraExpUD_apply_zero (by norm_num) _ _ _ _ _)
    (integrableOn_invUD_reducedTraExpUD (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num))
    (isRegularUD_reducedTraExpUD (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num))
    (reducedTraExpUD_mem_Icc (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num))
    (reducedTraExpUD_apply_zero (by norm_num) _ _ _ _ _)
    (integrableOn_invUD_reducedTraExpUD (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num))
    (isRegularUD_reducedTraExpUD (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num))
    (reducedTraExpUD_mem_Icc (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num))
    (reducedTraExpUD_apply_zero (by norm_num) _ _ _ _ _)
    (integrableOn_invUD_reducedTraExpUD (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num))
    (isRegularUD_reducedTraExpUD (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num))
    (reducedTraExpUD_mem_Icc (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num))
    (reducedTraExpUD_apply_zero (by norm_num) _ _ _ _ _) hγ with
    ⟨Γ, inst, M, hM, βObj, βIneq, hmeasO, hmeasI, hind, hd0, hd1, hd2, hd11, _, hopt⟩
  exact ⟨Γ, inst, M, hM, βObj, βIneq, hmeasO, hmeasI, hind, hd0, hd1, hd2, hd11, hopt⟩

/-- Deterministic Case II posynomial geometric program with exact integral objective coefficients
`(caseIIBeta10Exp, caseIIBeta20Exp, caseIIBeta30Exp)` and exact quantile constraint
coefficient `invUD caseIIBeta11UD γ`. -/
noncomputable def caseIIExactGP {γ : ℝ} (hγ : γ ∈ Set.Ioo (0 : ℝ) 1) :
    Optimization.GeometricProgram (Fin 3) (Fin 3) PEmpty (Fin 1) (fun _ ↦ Fin 1) :=
  benchmarkGP caseIIBeta10Exp caseIIBeta20Exp caseIIBeta30Exp (invUD caseIIBeta11UD γ)
    (by linarith [caseII_beta10_exp_bounds_and_discrepancy.1])
    (by linarith [caseII_beta20_exp_bounds_and_discrepancy.1])
    (by linarith [caseII_beta30_exp_bounds_and_discrepancy.1])
    (invUD_reducedTraExpUD_pos (a := 6) (b := 7) (c := 8) (d := 9) (θl := 1 / 2) (θr := 7 / 10)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hγ)

theorem caseIIExactGP_def {γ : ℝ} (hγ : γ ∈ Set.Ioo (0 : ℝ) 1) :
    caseIIExactGP hγ = benchmarkGP caseIIBeta10Exp caseIIBeta20Exp caseIIBeta30Exp
      (invUD caseIIBeta11UD γ) (by linarith [caseII_beta10_exp_bounds_and_discrepancy.1])
      (by linarith [caseII_beta20_exp_bounds_and_discrepancy.1])
      (by linarith [caseII_beta30_exp_bounds_and_discrepancy.1])
      (invUD_reducedTraExpUD_pos (a := 6) (b := 7) (c := 8) (d := 9) (θl := 1 / 2) (θr := 7 / 10)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hγ) :=
  rfl

/-- Deterministic Case II posynomial geometric program with printed objective coefficients
`(17.745, 44.779, 21.775)` and exact quantile constraint coefficient `invUD caseIIBeta11UD γ`. -/
noncomputable def caseIIPrintedGP {γ : ℝ} (hγ : γ ∈ Set.Ioo (0 : ℝ) 1) :
    Optimization.GeometricProgram (Fin 3) (Fin 3) PEmpty (Fin 1) (fun _ ↦ Fin 1) :=
  benchmarkGP (17745 / 1000) (44779 / 1000) (21775 / 1000) (invUD caseIIBeta11UD γ)
    (by norm_num) (by norm_num) (by norm_num)
    (invUD_reducedTraExpUD_pos (a := 6) (b := 7) (c := 8) (d := 9) (θl := 1 / 2) (θr := 7 / 10)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hγ)

theorem caseIIPrintedGP_def {γ : ℝ} (hγ : γ ∈ Set.Ioo (0 : ℝ) 1) :
    caseIIPrintedGP hγ = benchmarkGP (17745 / 1000) (44779 / 1000) (21775 / 1000)
      (invUD caseIIBeta11UD γ) (by norm_num) (by norm_num) (by norm_num)
      (invUD_reducedTraExpUD_pos (a := 6) (b := 7) (c := 8) (d := 9) (θl := 1 / 2) (θr := 7 / 10)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hγ) :=
  rfl

/-- Primal-dual optimality and uniqueness for `caseIIPrintedGP` at every `γ ∈ (0, 1)`. -/
theorem caseII_printedGP_opt {γ : ℝ} (hγ : γ ∈ Set.Ioo (0 : ℝ) 1) :
    (∀ x, (caseIIPrintedGP hγ).IsPrimalOpt x ↔
      x = benchmarkPrimalSol (17745 / 1000) (44779 / 1000) (21775 / 1000)
        (invUD caseIIBeta11UD γ)) ∧
    IsGPDualOpt (caseIIPrintedGP hγ) ![1 / 3, 1 / 3, 1 / 3] (fun _ ↦ ![2 / 3]) ∧
    gpDualObj (caseIIPrintedGP hγ) ![1 / 3, 1 / 3, 1 / 3] (fun _ ↦ ![2 / 3]) =
      benchmarkOptVal (17745 / 1000) (44779 / 1000) (21775 / 1000) (invUD caseIIBeta11UD γ) := by
  have h11 := invUD_reducedTraExpUD_pos (a := 6) (b := 7) (c := 8) (d := 9) (θl := 1 / 2)
    (θr := 7 / 10) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) hγ
  exact ⟨fun _ ↦ isPrimalOpt_benchmarkGP_iff (by norm_num) (by norm_num) (by norm_num) h11,
    isGPDualOpt_benchmarkDualSol (by norm_num) (by norm_num) (by norm_num) h11,
    gpDualObj_benchmarkGP (by norm_num) (by norm_num) (by norm_num) h11⟩

/-- Strict monotonicity of the exact Case II optimal expected objective value on `Set.Ioo 0 1`. -/
theorem strictMonoOn_caseII_exactOptVal :
    StrictMonoOn (fun γ ↦ benchmarkOptVal caseIIBeta10Exp caseIIBeta20Exp caseIIBeta30Exp
      (invUD caseIIBeta11UD γ)) (Set.Ioo (0 : ℝ) 1) :=
  strictMonoOn_benchmarkOptVal_invUD (Φ₁₁ := reducedTraExpUD 6 7 8 9 (1 / 2) (7 / 10))
    (by linarith [caseII_beta10_exp_bounds_and_discrepancy.1])
    (by linarith [caseII_beta20_exp_bounds_and_discrepancy.1])
    (by linarith [caseII_beta30_exp_bounds_and_discrepancy.1])
    (isRegularUD_reducedTraExpUD (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num))
    (reducedTraExpUD_mem_Icc (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num))
    (reducedTraExpUD_apply_zero (by norm_num) _ _ _ _ _)

/-- Strict monotonicity of the printed Case II optimal expected objective value on `Set.Ioo 0 1`. -/
theorem strictMonoOn_caseII_printedOptVal :
    StrictMonoOn (fun γ ↦ benchmarkOptVal (17745 / 1000) (44779 / 1000) (21775 / 1000)
      (invUD caseIIBeta11UD γ)) (Set.Ioo (0 : ℝ) 1) :=
  strictMonoOn_benchmarkOptVal_invUD (Φ₁₁ := reducedTraExpUD 6 7 8 9 (1 / 2) (7 / 10))
    (by norm_num) (by norm_num) (by norm_num)
    (isRegularUD_reducedTraExpUD (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num))
    (reducedTraExpUD_mem_Icc (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num))
    (reducedTraExpUD_apply_zero (by norm_num) _ _ _ _ _)

/-- Strict monotonicity of each Case II optimal primal decision coordinate on `Set.Ioo 0 1`. -/
theorem strictMonoOn_caseII_exactPrimalSol (j : Fin 3) :
    StrictMonoOn (fun γ ↦ benchmarkPrimalSol caseIIBeta10Exp caseIIBeta20Exp caseIIBeta30Exp
      (invUD caseIIBeta11UD γ) j) (Set.Ioo (0 : ℝ) 1) :=
  strictMonoOn_benchmarkPrimalSol_invUD (Φ₁₁ := reducedTraExpUD 6 7 8 9 (1 / 2) (7 / 10))
    (by linarith [caseII_beta10_exp_bounds_and_discrepancy.1])
    (by linarith [caseII_beta20_exp_bounds_and_discrepancy.1])
    (by linarith [caseII_beta30_exp_bounds_and_discrepancy.1])
    (isRegularUD_reducedTraExpUD (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num))
    (reducedTraExpUD_mem_Icc (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num))
    (reducedTraExpUD_apply_zero (by norm_num) _ _ _ _ _) j

/-- Numerical verification of all nine Case II confidence-level rows ($\gamma = 0.1, \ldots, 0.9$)
for `caseIIPrintedGP`: every primal coordinate agrees within $10^{-3}$ and every expected
objective value agrees within $2 \times 10^{-2}$. -/
theorem caseII_table2_all_rows :
    let sol (γ : ℝ) :=
      benchmarkPrimalSol (17745 / 1000) (44779 / 1000) (21775 / 1000) (invUD caseIIBeta11UD γ)
    let val (γ : ℝ) :=
      benchmarkOptVal (17745 / 1000) (44779 / 1000) (21775 / 1000) (invUD caseIIBeta11UD γ)
    (|sol (1 / 10) 0 - 3248 / 1000| < 1 / 1000 ∧ |sol (1 / 10) 1 - 1579 / 1000| < 1 / 1000 ∧
      |sol (1 / 10) 2 - 1287 / 1000| < 1 / 1000 ∧ |val (1 / 10) - 273098 / 1000| < 2 / 100) ∧
    (|sol (2 / 10) 0 - 3293 / 1000| < 1 / 1000 ∧ |sol (2 / 10) 1 - 1601 / 1000| < 1 / 1000 ∧
      |sol (2 / 10) 2 - 1305 / 1000| < 1 / 1000 ∧ |val (2 / 10) - 280738 / 1000| < 2 / 100) ∧
    (|sol (3 / 10) 0 - 3326 / 1000| < 1 / 1000 ∧ |sol (3 / 10) 1 - 1617 / 1000| < 1 / 1000 ∧
      |sol (3 / 10) 2 - 1318 / 1000| < 1 / 1000 ∧ |val (3 / 10) - 286393 / 1000| < 2 / 100) ∧
    (|sol (4 / 10) 0 - 3354 / 1000| < 1 / 1000 ∧ |sol (4 / 10) 1 - 1631 / 1000| < 1 / 1000 ∧
      |sol (4 / 10) 2 - 1329 / 1000| < 1 / 1000 ∧ |val (4 / 10) - 291273 / 1000| < 2 / 100) ∧
    (|sol (5 / 10) 0 - 3382 / 1000| < 1 / 1000 ∧ |sol (5 / 10) 1 - 1645 / 1000| < 1 / 1000 ∧
      |sol (5 / 10) 2 - 1340 / 1000| < 1 / 1000 ∧ |val (5 / 10) - 296112 / 1000| < 2 / 100) ∧
    (|sol (6 / 10) 0 - 3414 / 1000| < 1 / 1000 ∧ |sol (6 / 10) 1 - 1660 / 1000| < 1 / 1000 ∧
      |sol (6 / 10) 2 - 1353 / 1000| < 1 / 1000 ∧ |val (6 / 10) - 301699 / 1000| < 2 / 100) ∧
    (|sol (7 / 10) 0 - 3447 / 1000| < 1 / 1000 ∧ |sol (7 / 10) 1 - 1676 / 1000| < 1 / 1000 ∧
      |sol (7 / 10) 2 - 1366 / 1000| < 1 / 1000 ∧ |val (7 / 10) - 307496 / 1000| < 2 / 100) ∧
    (|sol (8 / 10) 0 - 3476 / 1000| < 1 / 1000 ∧ |sol (8 / 10) 1 - 1690 / 1000| < 1 / 1000 ∧
      |sol (8 / 10) 2 - 1378 / 1000| < 1 / 1000 ∧ |val (8 / 10) - 312825 / 1000| < 2 / 100) ∧
    (|sol (9 / 10) 0 - 3510 / 1000| < 1 / 1000 ∧ |sol (9 / 10) 1 - 1707 / 1000| < 1 / 1000 ∧
      |sol (9 / 10) 2 - 1391 / 1000| < 1 / 1000 ∧ |val (9 / 10) - 318927 / 1000| < 2 / 100) := by
  dsimp only
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · refine benchmark_table_row_approx (blo := 330151 / 50000) (bhi := 660303 / 100000)
      (vlo := 341373 / 1250) (vhi := 2730987 / 10000) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) ?_ (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num)
    rw [caseII_beta11_Inv_eq (by norm_num)]; norm_num
    simpa [show (6 : ℝ) + 30151 / 50000 = 330151 / 50000 by norm_num,
      show (6 : ℝ) + 60303 / 100000 = 660303 / 100000 by norm_num] using
      add_sqrt_mem_Icc (base := 6) (q := 4 / 11) (slo := 30151 / 50000) (shi := 60303 / 100000)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · refine benchmark_table_row_approx (blo := 688191 / 100000) (bhi := 21506 / 3125)
      (vlo := 2807351 / 10000) (vhi := 561471 / 2000) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) ?_ (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num)
    rw [caseII_beta11_Inv_eq (by norm_num)]; norm_num
    simpa [show (6 : ℝ) + 88191 / 100000 = 688191 / 100000 by norm_num,
      show (6 : ℝ) + 2756 / 3125 = 21506 / 3125 by norm_num] using
      add_sqrt_mem_Icc (base := 6) (q := 7 / 9) (slo := 88191 / 100000) (shi := 2756 / 3125)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · refine benchmark_table_row_approx (blo := 78 / 11) (bhi := 78 / 11)
      (vlo := 572781 / 2000) (vhi := 1431953 / 5000) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) ?_ (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num)
    rw [caseII_beta11_Inv_eq (by norm_num)]; norm_num
  · refine benchmark_table_row_approx (blo := 80 / 11) (bhi := 80 / 11)
      (vlo := 1456327 / 5000) (vhi := 582531 / 2000) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) ?_ (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num)
    rw [caseII_beta11_Inv_eq (by norm_num)]; norm_num
  · refine benchmark_table_row_approx (blo := 82 / 11) (bhi := 82 / 11)
      (vlo := 1480499 / 5000) (vhi := 2960999 / 10000) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) ?_ (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num)
    rw [caseII_beta11_Inv_eq (by norm_num)]; norm_num
  · refine benchmark_table_row_approx (blo := 23 / 3) (bhi := 23 / 3)
      (vlo := 1508453 / 5000) (vhi := 3016907 / 10000) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) ?_ (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num)
    rw [caseII_beta11_Inv_eq (by norm_num)]; norm_num
  · refine benchmark_table_row_approx (blo := 71 / 9) (bhi := 71 / 9)
      (vlo := 122997 / 400) (vhi := 1537463 / 5000) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) ?_ (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num)
    rw [caseII_beta11_Inv_eq (by norm_num)]; norm_num
  · refine benchmark_table_row_approx (blo := 404773 / 50000) (bhi := 809547 / 100000)
      (vlo := 782093 / 2500) (vhi := 391047 / 1250) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) ?_ (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num)
    rw [caseII_beta11_Inv_eq (by norm_num)]; norm_num
    simpa [show (9 : ℝ) - 45227 / 50000 = 404773 / 50000 by norm_num,
      show (9 : ℝ) - 90453 / 100000 = 809547 / 100000 by norm_num] using
      sub_sqrt_mem_Icc (base := 9) (q := 9 / 11) (slo := 90453 / 100000) (shi := 45227 / 50000)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · refine benchmark_table_row_approx (blo := 833333 / 100000) (bhi := 416667 / 50000)
      (vlo := 3189357 / 10000) (vhi := 39867 / 125) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) ?_ (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num)
    rw [caseII_beta11_Inv_eq (by norm_num)]; norm_num
    simpa [show (9 : ℝ) - 66667 / 100000 = 833333 / 100000 by norm_num,
      show (9 : ℝ) - 33333 / 50000 = 416667 / 50000 by norm_num] using
      sub_sqrt_mem_Icc (base := 9) (q := 4 / 9) (slo := 33333 / 50000) (shi := 66667 / 100000)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num)

end Papers.arxiv_2302_01710
