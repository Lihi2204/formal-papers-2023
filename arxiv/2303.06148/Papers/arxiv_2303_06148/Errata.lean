module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Andrius Grigutis, "Probabilistic Overview
   of Probabilities of Default for Low Default Portfolios by K. Pluto and D. Tasche",
   arXiv:2303.06148 (v1), https://arxiv.org/abs/2303.06148v1, DOI:
   https://doi.org/10.17721/1812-5409.2023/2.7. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2303_06148/README.md.
-/

public import Papers.arxiv_2303_06148.Examples

/-!
# Source Discrepancy Counterexamples for `arXiv:2303.06148v1`

Formalizes mathematical counterexamples and direction-of-inequality witnesses for all six
typographical discrepancies in `elsarticle-template-harv.tex`
(`arXiv:2303.06148v1`) of Andrius Grigutis, *Probabilistic Overview of Probabilities of Default
for Low Default Portfolios by K. Pluto and D. Tasche*.

## Main declarations

- `Papers.arxiv_2303_06148.erratum_beta_density_integral_ne_one`:
  Section 1 (line 169) prints Beta density exponents $x^\alpha (1-x)^\beta$ instead of
  $x^{\alpha-1}(1-x)^{\beta-1}$; for $\alpha = \beta = 1$ the unshifted integrand integrates to
  $1/6 \ne 1$.
- `Papers.arxiv_2303_06148.erratum_logReturn_variance_missing_sq`:
  Section 2.2 (line 277) prints $\mathrm{Var}(r_{\log}) = \beta^2 \sigma_1^2 + \sigma_2$
  without squaring $\sigma_2$; for $\beta = 0, \sigma_1 = 1, \sigma_2 = 2$ the true Gaussian
  variance is $4 \ne 2$.
- `Papers.arxiv_2303_06148.erratum_prop1_proof_complement`:
  Section 4 (Proof of Proposition 1, lines 513–514) states
  $1 - \mathcal{B}in_{n,p}(k) = \mathcal{B}_{n-k, k+1}(1 - p)$ without complementing the left-hand
  side; for $n = 1, k = 0, p = 1/4$ the left-hand side is $1/4$ while the right-hand side is $3/4$.
- `Papers.arxiv_2303_06148.erratum_corollary_shift_denominator`:
  Section 4 (Proof of Corollary 1, line 565) writes the shift parameter $b$ with denominator
  $\sqrt{1 - p}$ instead of $\sqrt{1 - \varrho}$.
- `Papers.arxiv_2303_06148.erratum_table4_missing_one_sub`,
  `Papers.arxiv_2303_06148.erratum_table4_line709_reversed_ineq`:
  Section 5 (Table 4, lines 697–703) omits the leading $1 -$ in the row headers, and line 709
  prints $\mathcal{B}^{-1}_{396, 5}(1/2) > \mathcal{B}^{-1}_{149, 2}(1/2)$ with the inequality
  sign reversed ($p_D < p_C$ requires $\mathcal{B}^{-1}_{396, 5}(1/2) < \mathcal{B}^{-1}_{149,
  2}(1/2)$).
- `Papers.arxiv_2303_06148.erratum_line751_reversed_quantile_direction`:
  Section 5 (line 751) prints $F^{-1}_{396, 5, \varrho}(1/2) > F^{-1}_{149, 2, \varrho}(1/2)$ as
  equivalent to $p_D < p_C$, whereas $p_D < p_C$ holds if and only if
  $F^{-1}_{396, 5, \varrho}(1/2) < F^{-1}_{149, 2, \varrho}(1/2)$ for $\varrho < 1$.
-/

public section

open MeasureTheory ProbabilityTheory Set
open scoped NNReal

namespace Papers.arxiv_2303_06148

/-- Erratum counterexample for Section 1 (`elsarticle-template-harv.tex`, line 169):
for $\alpha = 1 > 0$ and $\beta = 1 > 0$, the printed formula
$x^\alpha (1 - x)^\beta / B(\alpha, \beta)$ integrates to $1/6 \ne 1$ over $(0, 1)$. -/
theorem erratum_beta_density_integral_ne_one :
    ∫ x in (0 : ℝ)..1, x ^ (1 : ℝ) * (1 - x) ^ (1 : ℝ) / ProbabilityTheory.beta 1 1 ≠ 1 := by
  have hbeta : ProbabilityTheory.beta 1 1 = 1 := by
    rw [ProbabilityTheory.beta_eq_betaIntegralReal 1 1 zero_lt_one zero_lt_one]
    simp only [Complex.ofReal_one]
    rw [Complex.betaIntegral_eval_one_right (by norm_num)]
    norm_num
  have hfn : (fun x : ℝ ↦ x ^ (1 : ℝ) * (1 - x) ^ (1 : ℝ) / ProbabilityTheory.beta 1 1) =
      fun x : ℝ ↦ x - x ^ 2 := by
    ext x
    rw [hbeta]
    simp only [Real.rpow_one, div_one]
    ring
  rw [hfn, intervalIntegral.integral_sub
      (Continuous.intervalIntegrable (by fun_prop) 0 1)
      (Continuous.intervalIntegrable (by fun_prop) 0 1),
    integral_id, integral_pow]
  norm_num

/-- Erratum counterexample for Section 2.2 (`elsarticle-template-harv.tex`, line 277):
for $\beta = 0$, $\sigma_1 = 1$, and $\sigma_2 = 2$, the variance of the Gaussian log-return
$r_{\log} = \beta S + \xi \sim \mathcal{N}(0, \beta^2 \sigma_1^2 + \sigma_2^2)$ is $4$, whereas
the printed expression $\beta^2 \sigma_1^2 + \sigma_2$ (missing the square on $\sigma_2$) equals
$2 \ne 4$. -/
theorem erratum_logReturn_variance_missing_sq :
    Var[id; gaussianReal (0 : ℝ) (⟨((0 : ℝ) * 1) ^ 2 + 2 ^ 2, by positivity⟩ : ℝ≥0)] ≠
      (0 : ℝ) ^ 2 * 1 ^ 2 + 2 := by
  have hvar : Var[id; gaussianReal (0 : ℝ) (⟨((0 : ℝ) * 1) ^ 2 + 2 ^ 2, by positivity⟩ : ℝ≥0)] =
      ((⟨((0 : ℝ) * 1) ^ 2 + 2 ^ 2, by positivity⟩ : ℝ≥0) : ℝ) :=
    variance_id_gaussianReal
  rw [hvar]
  norm_num

/-- Erratum counterexample for Section 4 (`elsarticle-template-harv.tex`, Proof of Proposition 1,
lines 513–514): for $n = 1$, $k = 0$, and $p = 1/4$, the printed identity
$1 - \mathcal{B}in_{n, p}(k) = \mathcal{B}_{n - k, k + 1}(1 - p)$ fails because the left-hand
side equals $1/4$ while the right-hand side equals $\mathcal{B}in_{1, 1/4}(0) = 3/4$. -/
theorem erratum_prop1_proof_complement :
    1 - binomCDF 1 0 (1 / 4 : ℝ) ≠
      TauCeti.regularizedIncompleteBeta ((1 : ℝ) - (0 : ℝ)) ((0 : ℝ) + 1) (1 - (1 / 4 : ℝ)) := by
  have h := regularizedIncompleteBeta_eq_binomCDF (n := 1) (k := 0) (p := 1 / 4)
    (by decide) (by norm_num) (by norm_num)
  rw [binomCDF_zero] at h ⊢
  norm_num at h ⊢

/-- Erratum counterexample for Section 4 (`elsarticle-template-harv.tex`, Proof of Corollary 1,
line 565): for $p = 1/2 \in (0, 1)$ and $\varrho = 1/4 \in [0, 1)$, the printed shift denominator
$\sqrt{1 - p}$ differs from the true Vasicek shift denominator $\sqrt{1 - \varrho}$. -/
theorem erratum_corollary_shift_denominator :
    √(1 - (1 / 2 : ℝ)) ≠ √(1 - (1 / 4 : ℝ)) := by
  intro h
  have hsq : (√(1 - (1 / 2 : ℝ))) ^ 2 = (√(1 - (1 / 4 : ℝ))) ^ 2 := congrArg (· ^ 2) h
  rw [Real.sq_sqrt (by norm_num), Real.sq_sqrt (by norm_num)] at hsq
  norm_num at hsq

/-- Erratum counterexample for Section 5 (`elsarticle-template-harv.tex`, Table 4, lines 697–703):
for $n = 150, k = 1, \gamma = 1/2$, the Table 4 row-label expression
$\mathcal{B}^{-1}_{149, 2}(1 - \gamma)$ exceeds $9885 / 10000$, whereas the Clopper–Pearson upper
bound $1 - \mathcal{B}^{-1}_{149, 2}(1 - \gamma)$ is strictly below $115 / 10000$. -/
theorem erratum_table4_missing_one_sub :
    9885 / 10000 <
      TauCeti.inverseRegularizedIncompleteBeta 149 2 (1 - (1 / 2 : ℝ)) ∧
    clopperPearsonUpperBound 150 1 (1 / 2) < 115 / 10000 := by
  have h := example2_table4_reversal.2.1
  have hcp := h
  rw [clopperPearsonUpperBound_apply] at hcp
  norm_num at hcp
  exact ⟨by linarith, h⟩

/-- Erratum counterexample for Section 5 (`elsarticle-template-harv.tex`, line 709):
at $\gamma = 1/2$, the Example 2 quantiles satisfy
$\mathcal{B}^{-1}_{396, 5}(1/2) < \mathcal{B}^{-1}_{149, 2}(1/2)$ (reversed from the
$\mathcal{B}^{-1}_{396, 5}(1/2) > \mathcal{B}^{-1}_{149, 2}(1/2)$ printed on line 709),
corresponding to $p_D < p_C$. -/
theorem erratum_table4_line709_reversed_ineq :
    TauCeti.inverseRegularizedIncompleteBeta 396 5 (1 / 2) <
      TauCeti.inverseRegularizedIncompleteBeta 149 2 (1 / 2) := by
  have h := example2_table4_reversal.2.2.2
  simp only [clopperPearsonUpperBound_apply] at h
  norm_num at h
  linarith

/-- Erratum counterexample for Section 5 (`elsarticle-template-harv.tex`, line 751):
for every $\varrho < 1$, the Table 6 upper-bound reversal $p_D < p_C$ at $\gamma = 1/2$ holds if
and only if $F^{-1}_{396, 5, \varrho}(1/2) < F^{-1}_{149, 2, \varrho}(1/2)$ (the reverse of the
inequality $F^{-1}_{396, 5, \varrho}(1/2) > F^{-1}_{149, 2, \varrho}(1/2)$ printed on line 751). -/
theorem erratum_line751_reversed_quantile_direction {ρ : ℝ} (hρ1 : ρ < 1) :
    plutoTascheUpperBound 150 1 ρ (1 / 2) < plutoTascheUpperBound 400 4 ρ (1 / 2) ↔
      plutoTascheMixInvCDF 396 5 ρ (1 / 2) < plutoTascheMixInvCDF 149 2 ρ (1 / 2) := by
  convert plutoTascheUpperBound_lt_iff_mixInvCDF_gt 150 1 400 4 (γ := 1 / 2) hρ1 using 2 <;>
    norm_num

end Papers.arxiv_2303_06148
