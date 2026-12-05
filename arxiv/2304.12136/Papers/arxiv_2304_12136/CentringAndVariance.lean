module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Patrick N. Raanes, Andreas S. Stordal, Rolf J. Lorentzen, "Review of ensemble gradients for
robust optimisation", arXiv:2304.12136 (v1), https://arxiv.org/abs/2304.12136. Original paper
copyright (c) 2023 the authors, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original authors
is implied. See README.md. -/

public import Papers.arxiv_2304_12136.Estimators
public import PaperLib.Probability.Moments.SecondMomentMatrix
public import Mathlib.Probability.Independence.Integration
public import Mathlib.Probability.Moments.Covariance
public import Mathlib.Probability.Moments.Variance
public import TauCeti.Probability.Moments.SampleMean

import Mathlib.Probability.Distributions.Gaussian.Real

/-!
# Centring Analysis, Unbiasedness of Covariance Estimators, and Variance Reduction

This module formalizes the probabilistic finite-sample theory from Section 2.1, Sections 4.2–4.3,
Appendix A (`sec:centring`), and Appendix C (`sec:variance_reduction`) of Raanes, Stordal, and
Lorentzen (*Review of ensemble gradients for robust optimisation*, `arXiv:2304.12136v1`):

1. **Unbiasedness of cross-covariance estimators** (Section 2.1):
   - `integral_sampleCrossCov_eq`: for i.i.d. square-integrable control samples $u_1, \dots, u_N$
     with $N \ge 2$, the sample cross-covariance $\bar{C}_{f, u}$ (`eq:ens_cov`) is unbiased:
     $\mathbb{E}[\bar{C}_{f, u}] = C_{f, u}$.
   - `integral_knownMeanCrossCov_eq`: for i.i.d. square-integrable control samples with known
     mean $\mu$ ($N \ge 1$), the known-mean estimator (`eq:cov_estim_true_mean`) is also unbiased:
     $\mathbb{E}[\frac{1}{N} \sum_n f(u_n) (u_n - \mu)^{\mathsf{T}}] = C_{f, u}$.
2. **Centring comparison and Appendix A errata** (`sec:centring`):
   - `sampleCrossCov_const_scalar`, `knownMeanCrossCov_const_scalar`: for constant $f(u) = \beta$,
     $\bar{C}_{f, u} = 0$ (zero variance), while the known-mean estimator equals
     $\beta (\bar{u} - \mu)$ with variance $\beta^2 \mathrm{Var}(u) / N$
     (`variance_knownMeanCrossCov_const_scalar`).
   - `sampleCrossCov_linear_scalar` and `knownMeanCrossCov_linear_scalar`: for linear
     $f(u) = \alpha u + \beta$, $\bar{C}_{f, u} = \frac{\alpha}{N - 1} \sum_n (u_n - \bar{u})^2$,
     while the known-mean estimator equals
     $\frac{\alpha}{N} \sum_n (u_n - \mu)^2 + (\alpha \mu + \beta) (\bar{u} - \mu)$.
   - Counterexamples to the two typos in Appendix A (`knownMeanCrossCov_const_variance_erratum`
     and `knownMeanCrossCov_linear_sign_erratum`, documented in `README.md#formalization-notes`).
3. **Unbiasedness of preconditioned paired and StoSAG estimators** (Sections 4.2 & 4.3):
   - `integral_paired_avg_eq_unpaired_avg`: for independent ensembles $X, U$, the expected
     paired average equals the expected unpaired (nested) average
     (`eq:nested_and_joint_sample_averages`).
   - `integral_baseRow_mul_centered_transpose_eq_zero`: when $X$ and $U$ are independent and the
     centered control anomalies have zero mean,
     $\mathbb{E}[\ell(X, \mu) \tilde{U}^{\mathsf{T}}] = 0$,
     so the preconditioned StoSAG correction has zero expectation and preserves unbiasedness.
4. **Variance reduction analysis** (Appendix C, `sec:variance_reduction`):
   - `variance_sub_eq`:
     $\mathrm{Var}(a - b) = \mathrm{Var}(a) + \mathrm{Var}(b) - 2 \mathrm{Cov}(a, b)$
     (`eq:var_reduction`).
   - `variance_reduction_pos_iff`: with $r = \sqrt{\mathrm{Var}(b) / \mathrm{Var}(a)}$ and
     correlation $\rho = \mathrm{Cov}(a, b) / \sqrt{\mathrm{Var}(a) \mathrm{Var}(b)}$, the
     relative variance improvement $(\mathrm{Var}(a) - \mathrm{Var}(a - b)) / \mathrm{Var}(a)$
     equals $r (2 \rho - r)$ (`relativeVarianceImprovement_eq`), which is strictly positive iff
     $\rho > r / 2$ (and nonnegative iff $\rho \ge r / 2$); see `README.md#formalization-notes` for
     the paper's
     inverted inequality $\rho \ge 1 / (2 r)$ (`variance_reduction_criterion_erratum`).
   - `crossCovMatrix_sub_eq`: the multivariate matrix counterpart
     $\mathrm{Cov}(\mathbf{a} - \mathbf{b}) = \mathrm{Cov}(\mathbf{a}) + \mathrm{Cov}(\mathbf{b})
     - \mathrm{Cov}(\mathbf{a}, \mathbf{b}) - \mathrm{Cov}(\mathbf{a}, \mathbf{b})^{\mathsf{T}}$.
   - `integral_stosag_correction_eq_zero`: if $X$ and $U$ are independent and
     $\mathbb{E}[\tilde{U}^+] = 0$, then the StoSAG correction vector
     $\mathbf{b} = \ell(X, \mu) \tilde{U}^+$ has zero expectation.

## Main declarations

- `Papers.arxiv_2304_12136.integral_knownMeanCrossCov_eq`,
  `Papers.arxiv_2304_12136.integral_sampleCrossCov_eq`.
- `Papers.arxiv_2304_12136.sampleCrossCov_const_scalar`,
  `Papers.arxiv_2304_12136.knownMeanCrossCov_const_scalar`,
  `Papers.arxiv_2304_12136.variance_knownMeanCrossCov_const_scalar`,
  `Papers.arxiv_2304_12136.sampleCrossCov_linear_scalar`,
  `Papers.arxiv_2304_12136.knownMeanCrossCov_linear_scalar`.
- `Papers.arxiv_2304_12136.integral_paired_avg_eq_unpaired_avg`,
  `Papers.arxiv_2304_12136.integral_baseRow_mul_centered_transpose_eq_zero`,
  `Papers.arxiv_2304_12136.integral_stosag_correction_eq_zero`.
- `Papers.arxiv_2304_12136.variance_sub_eq`,
  `Papers.arxiv_2304_12136.relativeVarianceImprovement_eq`,
  `Papers.arxiv_2304_12136.variance_reduction_pos_iff`,
  `Papers.arxiv_2304_12136.crossCovMatrix_sub_eq`.
- Errata counterexamples:
  `Papers.arxiv_2304_12136.knownMeanCrossCov_const_variance_erratum`,
  `Papers.arxiv_2304_12136.knownMeanCrossCov_linear_sign_erratum`,
  `Papers.arxiv_2304_12136.variance_reduction_criterion_erratum`.

## Source correspondence

From `EnOpt-review.tex` (`arXiv:2304.12136v1`):

- `\label{eq:ens_cov}`, `\label{eq:cov_estim_true_mean}` (unbiasedness):
  `integral_sampleCrossCov_eq`, `integral_knownMeanCrossCov_eq`.
- `\label{eq:nested_and_joint_sample_averages}`, `\label{sub:StoSAG}`:
  `integral_paired_avg_eq_unpaired_avg`, `integral_baseRow_mul_centered_transpose_eq_zero`,
  `integral_stosag_correction_eq_zero`.
- `\label{sec:centring}` (Appendix A): `sampleCrossCov_const_scalar`,
  `knownMeanCrossCov_const_scalar`, `variance_knownMeanCrossCov_const_scalar`,
  `sampleCrossCov_linear_scalar`, `knownMeanCrossCov_linear_scalar`,
  `knownMeanCrossCov_const_variance_erratum`, `knownMeanCrossCov_linear_sign_erratum`.
- `\label{sec:variance_reduction}`, `\label{eq:var_reduction}` (Appendix C):
  `variance_sub_eq`, `relativeVarianceImprovement_eq`, `variance_reduction_pos_iff`,
  `crossCovMatrix_sub_eq`, `variance_reduction_criterion_erratum`.

## Formalization Notes

Documents and provides compiling counterexamples plus repaired statements for three statement
discrepancies in `arXiv:2304.12136v1` (see `README.md#formalization-notes`):

1. Appendix A (`sec:centring`, lines 1516–1517): for $f(u) = \beta$, the variance of
   $\beta (\bar{u} - \mu)$ is $\beta^2 \mathrm{Var}(u) / N$ (not $\beta C_{f, u} / N$, which
   equals $0$ since $C_{f, u} = 0$ for constant $f$).
2. Appendix A (`sec:centring`, lines 1523, 1531): for $f(u) = \alpha u + \beta$, the extra term
   has coefficient $\eta = \mathbb{E}[f(u)] = \alpha \mu + \beta$ (not $\alpha \mu - \beta$).
3. Appendix C (`sec:variance_reduction`, lines 1597–1599): with
   $r = \sqrt{\mathrm{Var}(b) / \mathrm{Var}(a)}$, the condition for
   $\mathrm{Var}(a) - \mathrm{Var}(a - b) > 0$ is $\rho > r / 2$ (equivalently
   $\rho \ge r / 2$ for $\ge 0$), not $\rho \ge 1 / (2 r)$ (which corresponds to $1 / r$).
-/

@[expose] public section

namespace Papers.arxiv_2304_12136

open MeasureTheory ProbabilityTheory Matrix Finset
open scoped Matrix

/-! ### Unbiasedness of sample and known-mean cross-covariance estimators (Section 2.1) -/

section CovarianceUnbiasedness

variable {Ω d p N : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  [Fintype N]

/-- **Unbiasedness of the known-mean cross-covariance estimator** (`eq:cov_estim_true_mean`):
if the ensemble columns $u_1, \dots, u_N$ are identically distributed with common mean $\mu$, then
for any nonempty $N$ and measurable $f$ with square-integrable coordinates,
$\mathbb{E}[\frac{1}{N} \sum_n f(u_n) (u_n - \mu)^{\mathsf{T}}]_{j, i} =
\mathrm{Cov}(f(u_0)_j, u_{0, i})$. -/
theorem integral_knownMeanCrossCov_eq [Nonempty N]
    {U : Ω → Matrix d N ℝ} (f : (d → ℝ) → (p → ℝ)) (μ : d → ℝ)
    (hmean : ∀ (n : N) (i : d), ∫ ω, U ω i n ∂P = μ i)
    (hfu : ∀ (n : N) (j : p), MemLp (fun ω ↦ f (fun k ↦ U ω k n) j) 2 P)
    (hu : ∀ (n : N) (i : d), MemLp (fun ω ↦ U ω i n) 2 P)
    (hcov : ∀ (n m : N) (j : p) (i : d),
      cov[fun ω ↦ f (fun k ↦ U ω k n) j, fun ω ↦ U ω i n; P] =
        cov[fun ω ↦ f (fun k ↦ U ω k m) j, fun ω ↦ U ω i m; P])
    (n₀ : N) (j : p) (i : d) :
    ∫ ω, knownMeanCrossCov f μ (U ω) j i ∂P =
      cov[fun ω ↦ f (fun k ↦ U ω k n₀) j, fun ω ↦ U ω i n₀; P] := by
  have hcard : (Fintype.card N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have hint_term : ∀ n : N,
      Integrable (fun ω ↦ f (fun k ↦ U ω k n) j * (U ω i n - μ i)) P := fun n ↦
    (hfu n j).integrable_mul ((hu n i).sub (memLp_const (μ i)))
  have hterm_eq : ∀ n : N,
      ∫ ω, f (fun k ↦ U ω k n) j * (U ω i n - μ i) ∂P =
        cov[fun ω ↦ f (fun k ↦ U ω k n) j, fun ω ↦ U ω i n; P] := fun n ↦ by
    rw [covariance_eq_sub (hfu n j) (hu n i), hmean n i]
    have hsplit : (fun ω ↦ f (fun k ↦ U ω k n) j * (U ω i n - μ i)) =
        fun ω ↦ f (fun k ↦ U ω k n) j * U ω i n - f (fun k ↦ U ω k n) j * μ i := by
      ext ω; ring
    have hint1 : Integrable (fun ω ↦ f (fun k ↦ U ω k n) j * U ω i n) P :=
      (hfu n j).integrable_mul (hu n i)
    have hint2 : Integrable (fun ω ↦ f (fun k ↦ U ω k n) j * μ i) P :=
      ((hfu n j).integrable one_le_two).mul_const (μ i)
    rw [hsplit, integral_sub hint1 hint2, integral_mul_const]
    rfl
  simp_rw [knownMeanCrossCov_apply]
  rw [integral_const_mul, integral_finsetSum Finset.univ fun n _ ↦ hint_term n]
  simp_rw [hterm_eq, hcov _ n₀ j i, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  field_simp [hcard]

/-- **Unbiasedness of the sample cross-covariance estimator** (`eq:ens_cov`):
for pairwise independent, identically distributed ensemble columns $u_1, \dots, u_N$ with
$2 \le |N|$, $\mathbb{E}[\bar{C}_{f, u}]_{j, i} = \mathrm{Cov}(f(u_{n_0})_j, u_{n_0, i})$. -/
theorem integral_sampleCrossCov_eq [Nonempty N] (hN : 2 ≤ Fintype.card N)
    {U : Ω → Matrix d N ℝ} (f : (d → ℝ) → (p → ℝ))
    (hfu : ∀ (n : N) (j : p), MemLp (fun ω ↦ f (fun k ↦ U ω k n) j) 2 P)
    (hu : ∀ (n : N) (i : d), MemLp (fun ω ↦ U ω i n) 2 P)
    (hmean_f : ∀ (n m : N) (j : p),
      ∫ ω, f (fun k ↦ U ω k n) j ∂P = ∫ ω, f (fun k ↦ U ω k m) j ∂P)
    (hmean_u : ∀ (n m : N) (i : d), ∫ ω, U ω i n ∂P = ∫ ω, U ω i m ∂P)
    (hcov : ∀ (n m : N) (j : p) (i : d),
      cov[fun ω ↦ f (fun k ↦ U ω k n) j, fun ω ↦ U ω i n; P] =
        cov[fun ω ↦ f (fun k ↦ U ω k m) j, fun ω ↦ U ω i m; P])
    (hindep : Pairwise fun n m : N ↦
      IndepFun (fun ω ↦ fun k ↦ U ω k n) (fun ω ↦ fun k ↦ U ω k m) P)
    (hf_meas : ∀ j : p, Measurable fun u : d → ℝ ↦ f u j)
    (n₀ : N) (j : p) (i : d) :
    ∫ ω, sampleCrossCov f (U ω) j i ∂P =
      cov[fun ω ↦ f (fun k ↦ U ω k n₀) j, fun ω ↦ U ω i n₀; P] := by
  classical
  have hcard0 : (Fintype.card N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have hcard1 : (Fintype.card N : ℝ) - 1 ≠ 0 := by
    have : (2 : ℝ) ≤ Fintype.card N := by exact_mod_cast hN
    linarith
  have hpair_indep : ∀ {n m : N}, n ≠ m →
      IndepFun (fun ω ↦ f (fun k ↦ U ω k n) j) (fun ω ↦ U ω i m) P := fun {n m} hnm ↦
    (hindep hnm).comp (hf_meas j) (measurable_pi_apply i)
  have hint_prod : ∀ n m : N,
      Integrable (fun ω ↦ f (fun k ↦ U ω k n) j * U ω i m) P := fun n m ↦
    (hfu n j).integrable_mul (hu m i)
  have hexp_prod : ∀ n m : N,
      ∫ ω, f (fun k ↦ U ω k n) j * U ω i m ∂P =
        (if n = m then cov[fun ω ↦ f (fun k ↦ U ω k n₀) j, fun ω ↦ U ω i n₀; P] else 0) +
          (∫ ω, f (fun k ↦ U ω k n₀) j ∂P) * (∫ ω, U ω i n₀ ∂P) := by
    intro n m
    by_cases hnm : n = m
    · subst hnm
      simp only [↓reduceIte]
      rw [← hcov n n₀ j i, ← hmean_f n n₀ j, ← hmean_u n n₀ i, covariance_eq_sub (hfu n j) (hu n i)]
      change ∫ ω, f (fun k ↦ U ω k n) j * U ω i n ∂P =
        (∫ ω, f (fun k ↦ U ω k n) j * U ω i n ∂P -
          (∫ ω, f (fun k ↦ U ω k n) j ∂P) * ∫ ω, U ω i n ∂P) +
        (∫ ω, f (fun k ↦ U ω k n) j ∂P) * ∫ ω, U ω i n ∂P
      ring
    · simp only [hnm, ↓reduceIte, zero_add]
      rw [(hpair_indep hnm).integral_fun_mul_eq_mul_integral
          (hfu n j).aestronglyMeasurable (hu m i).aestronglyMeasurable,
        hmean_f n n₀ j, hmean_u m n₀ i]
  have hmean_memLp : MemLp (fun ω ↦ ensembleMean (U ω) i) 2 P := by
    simp_rw [ensembleMean_apply]
    exact (memLp_finsetSum Finset.univ fun m _ ↦ hu m i).const_mul _
  have hint_term : ∀ n : N,
      Integrable (fun ω ↦ f (fun k ↦ U ω k n) j * centeredMatrix (U ω) i n) P := fun n ↦
    (hfu n j).integrable_mul ((hu n i).sub hmean_memLp)
  have hterm_val : ∀ n : N,
      ∫ ω, f (fun k ↦ U ω k n) j * centeredMatrix (U ω) i n ∂P =
        ((Fintype.card N : ℝ) - 1) / (Fintype.card N : ℝ) *
          cov[fun ω ↦ f (fun k ↦ U ω k n₀) j, fun ω ↦ U ω i n₀; P] := by
    intro n
    have hsplit : (fun ω ↦ f (fun k ↦ U ω k n) j * centeredMatrix (U ω) i n) =
        fun ω ↦ f (fun k ↦ U ω k n) j * U ω i n -
          (Fintype.card N : ℝ)⁻¹ * ∑ m : N, f (fun k ↦ U ω k n) j * U ω i m := by
      ext ω
      simp only [centeredMatrix_apply, ensembleMean_apply, mul_sub]
      congr 1
      rw [← mul_assoc, mul_comm (f (fun k ↦ U ω k n) j), mul_assoc, Finset.mul_sum]
    rw [hsplit, integral_sub (hint_prod n n)
      ((integrable_finsetSum Finset.univ fun m _ ↦ hint_prod n m).const_mul _),
      integral_const_mul, integral_finsetSum Finset.univ fun m _ ↦ hint_prod n m]
    simp_rw [hexp_prod]
    rw [Finset.sum_add_distrib, Finset.sum_ite_eq Finset.univ n,
      Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    simp only [Finset.mem_univ, ↓reduceIte]
    field_simp [hcard0]
    ring
  simp_rw [sampleCrossCov_apply]
  rw [integral_const_mul, integral_finsetSum Finset.univ fun n _ ↦ hint_term n]
  simp_rw [hterm_val, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  field_simp [hcard0, hcard1]

end CovarianceUnbiasedness

/-! ### Centring analysis and Appendix A identities (`sec:centring`) -/

section ScalarEnsembleDefs

variable {N : Type*}

/-- Scalar 1D helper wrapping a vector `u : N → ℝ` as a `1 × N` ensemble matrix
`Matrix Unit N ℝ`. -/
def scalarEnsemble (u : N → ℝ) : Matrix Unit N ℝ :=
  fun _ n ↦ u n

theorem scalarEnsemble_def (u : N → ℝ) :
    scalarEnsemble u = fun _ n ↦ u n := rfl

@[simp, grind =]
theorem scalarEnsemble_apply (u : N → ℝ) (k : Unit) (n : N) :
    scalarEnsemble u k n = u n := rfl

end ScalarEnsembleDefs

section CentringAnalysis

variable {N : Type*} [Fintype N]

/-- **Constant function case of Appendix A** (`sec:centring`):
for $f(u) = \beta$, the sample cross-covariance vanishes identically: $\bar{C}_{f, u} = 0$. -/
theorem sampleCrossCov_const_scalar [Nonempty N] (β : ℝ) (u : N → ℝ) :
    sampleCrossCov (fun (_ : Unit → ℝ) (_ : Unit) ↦ β) (scalarEnsemble u) () () = 0 := by
  simp only [sampleCrossCov_apply, ← Finset.mul_sum, sum_centeredMatrix_row, mul_zero]

/-- **Constant function case of Appendix A** (`sec:centring`):
for $f(u) = \beta$, the known-mean estimator (`eq:cov_estim_true_mean`) equals
$\beta (\bar{u} - \mu)$. -/
theorem knownMeanCrossCov_const_scalar [Nonempty N] (β μ : ℝ) (u : N → ℝ) :
    knownMeanCrossCov (fun (_ : Unit → ℝ) (_ : Unit) ↦ β) (fun _ ↦ μ) (scalarEnsemble u) () () =
      β * (ensembleMean (scalarEnsemble u) () - μ) := by
  have hcard : (Fintype.card N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  simp only [knownMeanCrossCov_apply, scalarEnsemble_apply, ensembleMean_apply,
    ← Finset.mul_sum, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  field_simp [hcard]

/-- **Repaired variance formula for constant $f(u) = \beta$ in Appendix A** (`sec:centring`):
for pairwise independent, square-integrable samples $u_1, \dots, u_N$ with common mean $\mu$ and
variance $\sigma^2$, the known-mean estimator $\beta (\bar{u} - \mu)$ has variance
$\beta^2 \sigma^2 / N$ (whereas $\bar{C}_{f, u} = 0$ has variance $0$). -/
theorem variance_knownMeanCrossCov_const_scalar [Nonempty N]
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {u : N → Ω → ℝ} {μ σsq : ℝ} (β : ℝ)
    (hu : ∀ n : N, MemLp (u n) 2 P)
    (hmean : ∀ n : N, ∫ ω, u n ω ∂P = μ)
    (hvar : ∀ n : N, Var[u n; P] = σsq)
    (hindep : Pairwise fun n m : N ↦ IndepFun (u n) (u m) P) :
    Var[fun ω ↦
      knownMeanCrossCov (fun (_ : Unit → ℝ) (_ : Unit) ↦ β) (fun _ ↦ μ)
        (scalarEnsemble fun n ↦ u n ω) () (); P] =
      β ^ 2 * σsq / (Fintype.card N : ℝ) := by
  have hcard : (Fintype.card N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have hfun : (fun ω ↦
      knownMeanCrossCov (fun (_ : Unit → ℝ) (_ : Unit) ↦ β) (fun _ ↦ μ)
        (scalarEnsemble fun n ↦ u n ω) () ()) =
      fun ω ↦ β * (TauCeti.finiteMean ℝ (u · ω) - μ) := by
    ext ω
    rw [knownMeanCrossCov_const_scalar]
    simp only [ensembleMean_apply, scalarEnsemble_apply, TauCeti.finiteMean_eq_inv_smul_sum,
      smul_eq_mul]
  rw [hfun, variance_const_mul]
  have hmean_avg : ∫ ω, (TauCeti.finiteMean ℝ (u · ω) - μ) ∂P = 0 := by
    simp_rw [TauCeti.finiteMean_eq_inv_smul_sum, smul_eq_mul]
    rw [integral_sub ((integrable_finsetSum Finset.univ fun n _ ↦
      (hu n).integrable one_le_two).const_mul _) (integrable_const μ),
      integral_const_mul, integral_finsetSum Finset.univ fun n _ ↦
        (hu n).integrable one_le_two]
    simp_rw [hmean, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, integral_const,
      probReal_univ, one_smul]
    field_simp [hcard]
    ring
  have hvar_avg : Var[fun ω ↦ TauCeti.finiteMean ℝ (u · ω) - μ; P] =
      ∫ ω, (TauCeti.finiteMean ℝ (u · ω) - μ) ^ 2 ∂P := by
    have hmem : MemLp (fun ω ↦ TauCeti.finiteMean ℝ (u · ω) - μ) 2 P := by
      simp_rw [TauCeti.finiteMean_eq_inv_smul_sum, smul_eq_mul]
      exact ((memLp_finsetSum Finset.univ fun n _ ↦ hu n).const_mul _).sub (memLp_const μ)
    rw [variance_eq_integral hmem.aemeasurable, hmean_avg]
    simp
  have hsq : ∀ n : N, ∫ ω, (u n ω - μ) ^ 2 ∂P = σsq := fun n ↦ by
    rw [← hvar n, variance_eq_integral (hu n).aemeasurable, hmean n]
  rw [hvar_avg, TauCeti.integral_finiteMean_sub_sq hu hmean hindep]
  simp_rw [hsq, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  field_simp [hcard]

/-- **Linear function case of Appendix A** (`sec:centring`):
for $f(u) = \alpha u + \beta$, the sample cross-covariance equals
$\frac{\alpha}{N - 1} \sum_n (u_n - \bar{u})^2$. -/
theorem sampleCrossCov_linear_scalar [Nonempty N] (α β : ℝ) (u : N → ℝ) :
    sampleCrossCov (fun (x : Unit → ℝ) (_ : Unit) ↦ α * x () + β) (scalarEnsemble u) () () =
      ((Fintype.card N : ℝ) - 1)⁻¹ * α *
        ∑ n : N, (u n - ensembleMean (scalarEnsemble u) ()) ^ 2 := by
  simp only [sampleCrossCov_apply, scalarEnsemble_apply, centeredMatrix_apply]
  have hexp :
      ∑ n : N, (α * u n + β) * (u n - ensembleMean (scalarEnsemble u) ()) =
        α * ∑ n : N, (u n - ensembleMean (scalarEnsemble u) ()) ^ 2 := by
    have h0 : ∑ n : N, (u n - ensembleMean (scalarEnsemble u) ()) = 0 := by
      have hrow := sum_centeredMatrix_row (scalarEnsemble u) ()
      simp only [centeredMatrix_apply, scalarEnsemble_apply] at hrow
      exact hrow
    have hdiff : ∀ n : N,
        (α * u n + β) * (u n - ensembleMean (scalarEnsemble u) ()) -
        α * (u n - ensembleMean (scalarEnsemble u) ()) ^ 2 =
        (α * ensembleMean (scalarEnsemble u) () + β) *
          (u n - ensembleMean (scalarEnsemble u) ()) := fun n ↦ by ring
    have hzero :
        ∑ n : N, ((α * u n + β) * (u n - ensembleMean (scalarEnsemble u) ()) -
          α * (u n - ensembleMean (scalarEnsemble u) ()) ^ 2) = 0 := by
      simp_rw [hdiff, ← Finset.mul_sum, h0, mul_zero]
    rw [Finset.sum_sub_distrib, ← Finset.mul_sum] at hzero
    linarith
  rw [hexp]
  ring

/-- **Repaired linear function formula of Appendix A** (`sec:centring`):
for $f(u) = \alpha u + \beta$, the known-mean estimator (`eq:cov_estim_true_mean`) equals
$\frac{\alpha}{N} \sum_n (u_n - \mu)^2 + (\alpha \mu + \beta) (\bar{u} - \mu)$
(with $\eta = \mathbb{E}[f(u)] = \alpha \mu + \beta$, correcting the sign typo $\alpha \mu - \beta$
in `arXiv:2304.12136v1`). -/
theorem knownMeanCrossCov_linear_scalar [Nonempty N] (α β μ : ℝ) (u : N → ℝ) :
    knownMeanCrossCov (fun (x : Unit → ℝ) (_ : Unit) ↦ α * x () + β) (fun _ ↦ μ)
      (scalarEnsemble u) () () =
      (Fintype.card N : ℝ)⁻¹ * α * ∑ n : N, (u n - μ) ^ 2 +
        (α * μ + β) * (ensembleMean (scalarEnsemble u) () - μ) := by
  have hcard : (Fintype.card N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  simp only [knownMeanCrossCov_apply, scalarEnsemble_apply, ensembleMean_apply]
  have hsplit : ∀ n : N,
      (α * u n + β) * (u n - μ) = α * (u n - μ) ^ 2 + (α * μ + β) * (u n - μ) := fun n ↦ by ring
  simp_rw [hsplit, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_sub_distrib,
    Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  field_simp [hcard]

/-- **Erratum counterexample 1** (Appendix A, `sec:centring`, lines 1516–1517 of
`arXiv:2304.12136v1`): for constant $f(u) = \beta = 2$ with $u_n \sim \mathcal{N}(0, 1)$ i.i.d.
($N = 2$), the true variance of the known-mean estimator $\beta(\bar{u} - \mu)$ is
$\beta^2 \mathrm{Var}(u) / N = 2 \neq 0 = \beta C_{f, u} / N$. -/
theorem knownMeanCrossCov_const_variance_erratum :
    let P : Measure (Fin 2 → ℝ) := Measure.pi fun _ : Fin 2 ↦ gaussianReal 0 1
    let β : ℝ := 2
    let f : (Unit → ℝ) → (Unit → ℝ) := fun _ _ ↦ β
    Var[fun ω : Fin 2 → ℝ ↦
      knownMeanCrossCov f (fun _ ↦ 0) (scalarEnsemble ω) () (); P] = 2 ∧
    β * cov[fun ω : Fin 2 → ℝ ↦ f (fun _ ↦ ω 0) (), fun ω : Fin 2 → ℝ ↦ ω 0; P] /
      (Fintype.card (Fin 2) : ℝ) = 0 := by
  intro P β f
  have hmp : ∀ n : Fin 2, MeasurePreserving (fun ω : Fin 2 → ℝ ↦ ω n) P (gaussianReal 0 1) :=
    fun n ↦ MeasureTheory.measurePreserving_eval (fun _ : Fin 2 ↦ gaussianReal 0 1) n
  have hmem : ∀ n : Fin 2, MemLp (fun ω : Fin 2 → ℝ ↦ ω n) 2 P := fun n ↦ by
    have hstd : MemLp (id : ℝ → ℝ) 2 (gaussianReal 0 1) := memLp_id_gaussianReal 2
    exact hstd.comp_measurePreserving (hmp n)
  have hmean : ∀ n : Fin 2, ∫ ω : Fin 2 → ℝ, ω n ∂P = 0 := fun n ↦ by
    have hmap : P.map (fun ω : Fin 2 → ℝ ↦ ω n) = gaussianReal 0 1 := (hmp n).map_eq
    have hi := integral_map (μ := P) (φ := fun ω : Fin 2 → ℝ ↦ ω n) (f := (id : ℝ → ℝ))
      (measurable_pi_apply n).aemeasurable continuous_id.aestronglyMeasurable
    rw [hmap] at hi
    simpa using hi.symm
  have hvar : ∀ n : Fin 2, Var[fun ω : Fin 2 → ℝ ↦ ω n; P] = 1 := fun n ↦ by
    have hmeas : Measurable (fun ω : Fin 2 → ℝ ↦ ω n) := measurable_pi_apply n
    rw [variance_eq_integral hmeas.aemeasurable, hmean n]
    have hmap : P.map (fun ω : Fin 2 → ℝ ↦ ω n) = gaussianReal 0 1 := (hmp n).map_eq
    have hi := integral_map (μ := P) (φ := fun ω : Fin 2 → ℝ ↦ ω n)
      (f := fun x : ℝ ↦ (x - 0) ^ 2) hmeas.aemeasurable (by fun_prop)
    rw [hmap] at hi
    have hstd : Var[id; gaussianReal 0 1] = 1 := by simp
    rw [variance_eq_integral measurable_id.aemeasurable] at hstd
    simp only [id_eq, integral_id_gaussianReal] at hstd
    exact hi.symm.trans hstd
  have hindep : Pairwise fun n m : Fin 2 ↦
      IndepFun (fun ω : Fin 2 → ℝ ↦ ω n) (fun ω : Fin 2 → ℝ ↦ ω m) P := by
    intro n m hnm
    exact (ProbabilityTheory.iIndepFun_pi (μ := fun _ : Fin 2 ↦ gaussianReal 0 1)
      (X := fun _ x ↦ x) fun _ ↦ measurable_id.aemeasurable).indepFun hnm
  refine ⟨?_, ?_⟩
  · have hv := variance_knownMeanCrossCov_const_scalar (N := Fin 2) (P := P) (u := fun n ω ↦ ω n)
      (μ := 0) (σsq := 1) β hmem hmean hvar hindep
    rw [hv]
    norm_num [β]
  · simp [f, covariance_const_left]

/-- **Erratum counterexample 2** (Appendix A, `sec:centring`, lines 1523 and 1531 of
`arXiv:2304.12136v1`): for $f(u) = \alpha u + \beta$ with $\alpha = 1$, $\beta = 1$, $\mu = 0$,
and $u = (1, 1)$ ($N = 2$), the known-mean estimator equals $2$, matching the repaired formula
$\frac{\alpha}{N} \sum_n (u_n - \mu)^2 + (\alpha \mu + \beta)(\bar{u} - \mu) = 2$, whereas the
printed expression with $(\alpha \mu - \beta)$ evaluates to $0 \neq 2$. -/
theorem knownMeanCrossCov_linear_sign_erratum :
    let u : Fin 2 → ℝ := fun _ ↦ 1
    let α : ℝ := 1
    let β : ℝ := 1
    let μ : ℝ := 0
    knownMeanCrossCov (fun (x : Unit → ℝ) (_ : Unit) ↦ α * x () + β) (fun _ ↦ μ)
      (scalarEnsemble u) () () = 2 ∧
    (Fintype.card (Fin 2) : ℝ)⁻¹ * α * ∑ n : Fin 2, (u n - μ) ^ 2 +
      (α * μ - β) * (ensembleMean (scalarEnsemble u) () - μ) = 0 := by
  intro u α β μ
  constructor
  · rw [knownMeanCrossCov_linear_scalar]
    simp [u, α, β, μ, ensembleMean_apply, scalarEnsemble_apply]
    norm_num
  · simp [u, α, β, μ, ensembleMean_apply, scalarEnsemble_apply]

end CentringAnalysis

/-! ### Unbiasedness of paired and StoSAG preconditioned estimators (Sections 4.2 & 4.3) -/

section PairedAndStosagExpectations

variable {Ω dx du M : Type*} [MeasurableSpace Ω] {P : Measure Ω} [Fintype M]

/-- **Equivalence of nested (unpaired) and joint (paired) sample expectations**
(`eq:nested_and_joint_sample_averages`, Section 4.2):
for identically distributed $(x_m)$ and identically distributed $(u_n)$ such that each pair
$(x_m, u_n)$ has the same joint law (in particular when the ensembles $X$ and $U$ are independent
i.i.d. samples), the expected nested sample average equals the expected paired sample average. -/
theorem integral_paired_avg_eq_unpaired_avg [Nonempty M]
    {X : Ω → Matrix dx M ℝ} {U : Ω → Matrix du M ℝ}
    (g : (dx → ℝ) → (du → ℝ) → ℝ)
    (hint : ∀ m n : M, Integrable (fun ω ↦ g (fun i ↦ X ω i m) (fun j ↦ U ω j n)) P)
    (hident : ∀ m₁ n₁ m₂ n₂ : M,
      ∫ ω, g (fun i ↦ X ω i m₁) (fun j ↦ U ω j n₁) ∂P =
        ∫ ω, g (fun i ↦ X ω i m₂) (fun j ↦ U ω j n₂) ∂P) :
    ∫ ω, (Fintype.card M : ℝ)⁻¹ *
        ∑ n : M, (Fintype.card M : ℝ)⁻¹ * ∑ m : M,
          g (fun i ↦ X ω i m) (fun j ↦ U ω j n) ∂P =
      ∫ ω, (Fintype.card M : ℝ)⁻¹ *
        ∑ n : M, g (fun i ↦ X ω i n) (fun j ↦ U ω j n) ∂P := by
  have hcard : (Fintype.card M : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  obtain ⟨m₀⟩ := ‹Nonempty M›
  rw [integral_const_mul, integral_const_mul,
    integral_finsetSum Finset.univ fun n _ ↦
      (integrable_finsetSum Finset.univ fun m _ ↦ hint m n).const_mul _,
    integral_finsetSum Finset.univ fun n _ ↦ hint n n]
  simp_rw [integral_const_mul]
  have hinner : ∀ n : M,
      ∫ ω, ∑ m : M, g (fun i ↦ X ω i m) (fun j ↦ U ω j n) ∂P =
        (Fintype.card M : ℝ) * ∫ ω, g (fun i ↦ X ω i m₀) (fun j ↦ U ω j m₀) ∂P := fun n ↦ by
    rw [integral_finsetSum Finset.univ fun m _ ↦ hint m n]
    simp_rw [hident _ n m₀ m₀, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  simp_rw [hinner, hident _ _ m₀ m₀, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  field_simp [hcard]

/-- **Zero expectation of the preconditioned StoSAG correction** (Section 4.3, below
`eq:ensgrad_StoSAG`): if $X$ and $U$ are independent and each anomaly column of $\tilde{U}$ has
zero mean, then $\mathbb{E}[\ell(X, \mu) \tilde{U}^{\mathsf{T}}] = 0$, so subtracting
$\ell(X, \mu)$ preserves unbiasedness of the preconditioned gradient estimator. -/
theorem integral_baseRow_mul_centered_transpose_eq_zero
    {X : Ω → Matrix dx M ℝ} {U : Ω → Matrix du M ℝ}
    (loss : (dx → ℝ) → (du → ℝ) → ℝ) (μ : du → ℝ)
    (hX_meas : ∀ m : M, AEStronglyMeasurable (fun ω ↦ loss (fun i ↦ X ω i m) μ) P)
    (hU_meas : ∀ (j : du) (m : M), AEStronglyMeasurable (fun ω ↦ centeredMatrix (U ω) j m) P)
    (hindep : ∀ (j : du) (m : M),
      IndepFun (fun ω ↦ loss (fun i ↦ X ω i m) μ) (fun ω ↦ centeredMatrix (U ω) j m) P)
    (hint : ∀ (j : du) (m : M),
      Integrable (fun ω ↦ loss (fun i ↦ X ω i m) μ * centeredMatrix (U ω) j m) P)
    (hmean_U : ∀ (j : du) (m : M), ∫ ω, centeredMatrix (U ω) j m ∂P = 0)
    (j : du) :
    ∫ ω, (baseRow loss (X ω) μ * (centeredMatrix (U ω))ᵀ) () j ∂P = 0 := by
  simp_rw [Matrix.mul_apply, baseRow_apply, Matrix.transpose_apply]
  rw [integral_finsetSum Finset.univ fun m _ ↦ hint j m]
  refine Finset.sum_eq_zero fun m _ ↦ ?_
  rw [(hindep j m).integral_fun_mul_eq_mul_integral (hX_meas m) (hU_meas j m), hmean_U j m,
    mul_zero]

/-- **Zero expectation of the non-preconditioned StoSAG correction vector** (Appendix C,
`sec:variance_reduction`): if $X$ and $U$ are independent and $\mathbb{E}[\tilde{U}^+] = 0$,
then $\mathbb{E}[\ell(X, \mu) \tilde{U}^+] = 0$. -/
theorem integral_stosag_correction_eq_zero [Fintype du]
    {X : Ω → Matrix dx M ℝ} {U : Ω → Matrix du M ℝ}
    (loss : (dx → ℝ) → (du → ℝ) → ℝ) (μ : du → ℝ)
    (hX_meas : ∀ m : M, AEStronglyMeasurable (fun ω ↦ loss (fun i ↦ X ω i m) μ) P)
    (hU_meas : ∀ (m : M) (j : du), AEStronglyMeasurable (fun ω ↦ (centeredMatrix (U ω)).pinv m j) P)
    (hindep : ∀ (m : M) (j : du),
      IndepFun (fun ω ↦ loss (fun i ↦ X ω i m) μ) (fun ω ↦ (centeredMatrix (U ω)).pinv m j) P)
    (hint : ∀ (m : M) (j : du),
      Integrable (fun ω ↦ loss (fun i ↦ X ω i m) μ * (centeredMatrix (U ω)).pinv m j) P)
    (hmean_pinv : ∀ (m : M) (j : du), ∫ ω, (centeredMatrix (U ω)).pinv m j ∂P = 0)
    (j : du) :
    ∫ ω, (baseRow loss (X ω) μ * (centeredMatrix (U ω)).pinv) () j ∂P = 0 := by
  simp_rw [Matrix.mul_apply, baseRow_apply]
  rw [integral_finsetSum Finset.univ fun m _ ↦ hint m j]
  refine Finset.sum_eq_zero fun m _ ↦ ?_
  rw [(hindep m j).integral_fun_mul_eq_mul_integral (hX_meas m) (hU_meas m j), hmean_pinv m j,
    mul_zero]

end PairedAndStosagExpectations

/-! ### Variance reduction analysis (Appendix C, `sec:variance_reduction`) -/

section VarianceReduction

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]

/-- **Scalar variance of a difference** (`eq:var_reduction`, Appendix C):
$\mathrm{Var}(a - b) = \mathrm{Var}(a) + \mathrm{Var}(b) - 2 \mathrm{Cov}(a, b)$. -/
theorem variance_sub_eq {a b : Ω → ℝ} (ha : MemLp a 2 P) (hb : MemLp b 2 P) :
    Var[fun ω ↦ a ω - b ω; P] = Var[a; P] + Var[b; P] - 2 * cov[a, b; P] := by
  have hsub : (fun ω ↦ a ω - b ω) = a - b := rfl
  rw [hsub, ← covariance_self (ha.sub hb).aemeasurable,
    covariance_sub_left ha hb (ha.sub hb),
    covariance_sub_right ha ha hb,
    covariance_sub_right hb ha hb,
    covariance_self ha.aemeasurable,
    covariance_self hb.aemeasurable,
    covariance_comm b a]
  ring

/-- **Relative variance improvement identity** (Appendix C, lines 1640–1642):
with $r = \sqrt{\mathrm{Var}(b) / \mathrm{Var}(a)}$ and
$\rho = \mathrm{Cov}(a, b) / \sqrt{\mathrm{Var}(a) \mathrm{Var}(b)}$,
when $\mathrm{Var}(a) > 0$ and $\mathrm{Var}(b) > 0$,
$(\mathrm{Var}(a) - \mathrm{Var}(a - b)) / \mathrm{Var}(a) = r (2 \rho - r)$. -/
theorem relativeVarianceImprovement_eq {a b : Ω → ℝ} (ha : MemLp a 2 P) (hb : MemLp b 2 P)
    (hva : 0 < Var[a; P]) (hvb : 0 < Var[b; P]) :
    let r := Real.sqrt (Var[b; P] / Var[a; P])
    let ρ := cov[a, b; P] / Real.sqrt (Var[a; P] * Var[b; P])
    (Var[a; P] - Var[fun ω ↦ a ω - b ω; P]) / Var[a; P] = r * (2 * ρ - r) := by
  intro r ρ
  rw [variance_sub_eq ha hb]
  have hva_ne : Var[a; P] ≠ 0 := hva.ne'
  have hsq_a : 0 < Real.sqrt (Var[a; P]) := Real.sqrt_pos.mpr hva
  have hsq_b : 0 < Real.sqrt (Var[b; P]) := Real.sqrt_pos.mpr hvb
  have hsq_a_ne : Real.sqrt (Var[a; P]) ≠ 0 := hsq_a.ne'
  have hsq_b_ne : Real.sqrt (Var[b; P]) ≠ 0 := hsq_b.ne'
  have hr_eq : r = Real.sqrt (Var[b; P]) / Real.sqrt (Var[a; P]) :=
    Real.sqrt_div hvb.le (Var[a; P])
  have hρ_eq : ρ = cov[a, b; P] / (Real.sqrt (Var[a; P]) * Real.sqrt (Var[b; P])) := by
    simp only [ρ, Real.sqrt_mul hva.le]
  rw [hr_eq, hρ_eq]
  have hmul_sq_a : Real.sqrt (Var[a; P]) ^ 2 = Var[a; P] := Real.sq_sqrt hva.le
  have hmul_sq_b : Real.sqrt (Var[b; P]) ^ 2 = Var[b; P] := Real.sq_sqrt hvb.le
  field_simp [hva_ne, hsq_a_ne, hsq_b_ne]
  rw [hmul_sq_a, hmul_sq_b]
  ring

/-- **Repaired variance reduction criterion** (Appendix C, lines 1595–1599):
for $\mathrm{Var}(a) > 0$ and $\mathrm{Var}(b) > 0$,
$\mathrm{Var}(a) - \mathrm{Var}(a - b) > 0 \iff \rho > r / 2$, where
$r = \sqrt{\mathrm{Var}(b) / \mathrm{Var}(a)}$ and
$\rho = \mathrm{Cov}(a, b) / \sqrt{\mathrm{Var}(a) \mathrm{Var}(b)}$. -/
theorem variance_reduction_pos_iff {a b : Ω → ℝ} (ha : MemLp a 2 P) (hb : MemLp b 2 P)
    (hva : 0 < Var[a; P]) (hvb : 0 < Var[b; P]) :
    let r := Real.sqrt (Var[b; P] / Var[a; P])
    let ρ := cov[a, b; P] / Real.sqrt (Var[a; P] * Var[b; P])
    0 < Var[a; P] - Var[fun ω ↦ a ω - b ω; P] ↔ r / 2 < ρ := by
  intro r ρ
  have hr_pos : 0 < r := Real.sqrt_pos.mpr (div_pos hvb hva)
  have hrel := relativeVarianceImprovement_eq ha hb hva hvb
  constructor
  · intro hpos
    have hdiv : 0 < (Var[a; P] - Var[fun ω ↦ a ω - b ω; P]) / Var[a; P] := div_pos hpos hva
    rw [hrel] at hdiv
    have h2 : 0 < 2 * ρ - r := (mul_pos_iff_of_pos_left hr_pos).mp hdiv
    linarith
  · intro hρ
    have h2 : 0 < 2 * ρ - r := by linarith
    have hdiv : 0 < (Var[a; P] - Var[fun ω ↦ a ω - b ω; P]) / Var[a; P] := by
      rw [hrel]
      exact mul_pos hr_pos h2
    exact (div_pos_iff_of_pos_right hva).mp hdiv

/-- **Multivariate covariance matrix of a difference** (Appendix C, lines 1624–1626):
$\mathrm{Cov}(\mathbf{a} - \mathbf{b}) = \mathrm{Cov}(\mathbf{a}) + \mathrm{Cov}(\mathbf{b}) -
\mathrm{Cov}(\mathbf{a}, \mathbf{b}) - \mathrm{Cov}(\mathbf{a}, \mathbf{b})^{\mathsf{T}}$. -/
theorem crossCovMatrix_sub_eq {ι : Type*}
    {a b : Ω → EuclideanSpace ℝ ι}
    (ha : ∀ i : ι, MemLp (fun ω ↦ a ω i) 2 P)
    (hb : ∀ i : ι, MemLp (fun ω ↦ b ω i) 2 P) :
    crossCovMatrix P (fun ω ↦ a ω - b ω) (fun ω ↦ a ω - b ω) =
      crossCovMatrix P a a + crossCovMatrix P b b -
        crossCovMatrix P a b - (crossCovMatrix P a b)ᵀ := by
  ext i j
  simp only [crossCovMatrix_apply, Matrix.sub_apply, Matrix.add_apply, Matrix.transpose_apply,
    PiLp.sub_apply]
  change cov[(fun ω ↦ a ω i) - (fun ω ↦ b ω i), (fun ω ↦ a ω j) - (fun ω ↦ b ω j); P] = _
  rw [covariance_sub_left (ha i) (hb i) ((ha j).sub (hb j)),
    covariance_sub_right (ha i) (ha j) (hb j),
    covariance_sub_right (hb i) (ha j) (hb j),
    covariance_comm (fun ω ↦ b ω i) (fun ω ↦ a ω j)]
  ring

/-- **Erratum counterexample 3** (Appendix C, `sec:variance_reduction`, lines 1597–1599 of
`arXiv:2304.12136v1`): for $Z \sim \mathcal{N}(0, 1)$, $a = Z$, and $b = 3 Z$, we have
$\mathrm{Var}(a) = 1$, $\mathrm{Var}(b) = 9$, $r = \sqrt{\mathrm{Var}(b) / \mathrm{Var}(a)} = 3$,
and $\rho = 1$. The printed criterion $\rho \ge 1 / (2 r)$ holds ($1 \ge 1 / 6$), yet
$\mathrm{Var}(a) - \mathrm{Var}(a - b) = 1 - 4 = -3 < 0$. -/
theorem variance_reduction_criterion_erratum :
    let P : Measure ℝ := gaussianReal 0 1
    let a : ℝ → ℝ := id
    let b : ℝ → ℝ := fun z ↦ 3 * z
    let r : ℝ := Real.sqrt (Var[b; P] / Var[a; P])
    let ρ : ℝ := cov[a, b; P] / Real.sqrt (Var[a; P] * Var[b; P])
    1 / (2 * r) ≤ ρ ∧ Var[a; P] - Var[fun z ↦ a z - b z; P] = -3 := by
  intro P a b r ρ
  have hva : Var[a; P] = 1 := by simp [a, P]
  have hvb : Var[b; P] = 9 := by
    have h := variance_const_mul (3 : ℝ) id P
    change Var[fun ω ↦ 3 * id ω; P] = 9
    rw [h]
    norm_num [P]
  have hcov : cov[a, b; P] = 3 := by
    have h := covariance_const_mul_right (X := id) (Y := id) (μ := P) (3 : ℝ)
    rw [covariance_self measurable_id.aemeasurable] at h
    simpa [a, b, P] using h
  have hsq9 : Real.sqrt 9 = 3 := by
    rw [show (9 : ℝ) = 3 ^ 2 by norm_num, Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 3)]
  have hr : r = 3 := by
    simp only [r, hva, hvb, div_one, hsq9]
  have hρ : ρ = 1 := by
    simp only [ρ, hva, hvb, hcov, one_mul, hsq9]
    norm_num
  have hsub : Var[fun z ↦ a z - b z; P] = 4 := by
    have hfun : (fun z ↦ a z - b z) = fun z ↦ (-2 : ℝ) * id z := by
      ext z; simp [a, b]; ring
    rw [hfun, variance_const_mul]
    norm_num [P]
  refine ⟨?_, ?_⟩
  · rw [hr, hρ]; norm_num
  · rw [hva, hsub]; norm_num

end VarianceReduction

end Papers.arxiv_2304_12136
