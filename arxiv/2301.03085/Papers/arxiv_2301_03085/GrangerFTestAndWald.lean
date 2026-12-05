module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Hugo J. Bello, "Granger causality test for heteroskedastic and structural-break time series using
generalized least squares", arXiv:2301.03085 (v1), https://arxiv.org/abs/2301.03085v1. Original
paper copyright (c) 2023 Hugo J. Bello, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original author is implied. See
Papers/arxiv_2301_03085/README.md. -/

public import PaperLib.Statistics.LinearModel.GeneralizedLeastSquares
public import TauCeti.Probability.Distributions.Gaussian.Affine

import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Basic

/-!
# Granger Causality F-Test, Generalized Least Squares, and Wald Test Equivalence

Formalization of Section 1 (, subsections ,
*Generalized Least Squares*, *Wald Test*, and *Granger F-test as a Wald Test*) of Hugo J. Bello,
*Granger causality test for heteroskedastic and structural-break time series using generalized least
squares*, `arXiv:2301.03085v1` (`https://arxiv.org/abs/2301.03085v1`).

## Main declarations

* `Papers.arxiv_2301_03085.backshift`: backward shift operator $(B^k x)_t = x_{t - k}$ on
  two-sided sequences $x : \mathbb{Z} \to \mathbb{R}$, with composition and identity laws.
* `Papers.arxiv_2301_03085.grangerResponse`, `Papers.arxiv_2301_03085.grangerRestrictedDesign`,
  `Papers.arxiv_2301_03085.grangerUnrestrictedDesign`,
  `Papers.arxiv_2301_03085.grangerRestrictionMatrix`: finite-sample response vector, restricted
  autoregressive design matrix (`\eqref{eq_granger_rm}`), unrestricted bivariate autoregressive
  design matrix (`\eqref{eq_granger_ur}`, `\eqref{eq_granger_wald}`), and linear zero-lag
  hypothesis matrix $R \in \mathbb{R}^{p \times (1 + 2p)}$ (`\eqref{granger_hip_test2}`).
* `Papers.arxiv_2301_03085.grangerRestrictedSSR`,
  `Papers.arxiv_2301_03085.grangerUnrestrictedSSR`, `Papers.arxiv_2301_03085.grangerFStat`:
  restricted and unrestricted residual sums of squares and the Granger causality $F$-test
  statistic (`\eqref{eq_granger_f}` with repaired degrees of freedom $p$ and $N - 2p - 1$).
* `Papers.arxiv_2301_03085.isMinOn_glsResidualSq_iff`,
  `Papers.arxiv_2301_03085.glsEstimator_spherical_eq_ols`,
  `Papers.arxiv_2301_03085.glsEstimator_mean_and_cov`,
  `Papers.arxiv_2301_03085.glsEstimator_gaussian_law`,
  `Papers.arxiv_2301_03085.glsEstimator_aitken_blue`,
  `Papers.arxiv_2301_03085.ols_homoscedastic_uncorrelated_cov_eq`: variational characterization
  of GLS (`\eqref{eq_gls}`), spherical OLS specialization (`\eqref{eq_ols}`), finite-sample mean,
  covariance, and Gaussian distribution under `(P6)` (`\eqref{eq_var_gls}`), Aitken BLUE
  covariance dominance, and specialization to the classical OLS assumptions `(P1)`--`(P5)`.
* `Papers.arxiv_2301_03085.olsObjective_constrained_granger_eq_grangerRestrictedSSR`,
  `Papers.arxiv_2301_03085.grangerFStat_eq_linearFStat`,
  `Papers.arxiv_2301_03085.grangerFStat_eq_div_p_linearWaldStat`,
  `Papers.arxiv_2301_03085.hasLaw_grangerFStat_fisherSnedecor`: exact coincidence of the Granger
  $F$-test with the constrained linear-model $F$ and scaled Wald tests (`\eqref{eq_wald}`,
  `\eqref{granger_hip_test}`--`\eqref{granger_hip_test2}`) and its exact finite-sample
  $F(p, N - 2p - 1)$ null distribution under Gaussian errors.
* `Papers.arxiv_2301_03085.grangerFTest_lag_one_witness`: concrete non-vacuity witness on a
  lag-$1$, $5$-observation bivariate time series with full-rank design matrix and exact $F(1, 2)$
  null law.

## Source correspondence

From `granger_generalized_least_squares2.tex` (`arXiv:2301.03085v1`):

* , `\eqref{eq_granger_rm}`, `\eqref{eq_granger_ur}`,
  `\eqref{eq_granger_f}`: `grangerResponse`, `grangerRestrictedDesign`,
  `grangerUnrestrictedDesign`, `grangerRestrictedSSR`, `grangerUnrestrictedSSR`, `grangerFStat`,
  `hasLaw_grangerFStat_fisherSnedecor`.
* : `backshift`, `grangerRestrictedDesign_mulVec`,
  `grangerUnrestrictedDesign_mulVec`,
  `olsObjective_constrained_granger_eq_grangerRestrictedSSR`.
* `\eqref{eq_lin_mod}`, `(P1)`--`(P6)`, `\eqref{eq_gls}`, `\eqref{eq_ols}`, `\eqref{eq_var_gls}`:
  `isMinOn_glsResidualSq_iff`, `glsEstimator_spherical_eq_ols`, `glsEstimator_mean_and_cov`,
  `glsEstimator_aitken_blue`, `ols_homoscedastic_uncorrelated_cov_eq`.
* `\eqref{eq_wald}`, `\eqref{eq_granger_wald}`, `\eqref{granger_hip_test}`,
  `\eqref{granger_hip_test2}`: `grangerRestrictionMatrix`,
  `grangerRestrictionMatrix_mulVec_eq_zero_iff`, `grangerFStat_eq_linearFStat`,
  `grangerFStat_eq_div_p_linearWaldStat`, `grangerFTest_lag_one_witness`.

## Formalization Notes

* `\eqref{eq_granger_f}` (line 141) prints degrees-of-freedom divisors `N` and `(N - 2)(p - 1)`
  rather than `p` and `N - 2p - 1` (the degrees of freedom matching line 152's $F(p, N - 2p - 1)$
  null law); `\eqref{eq_gls}` (line 203) writes $\Omega$ instead of $\Omega^{-1}$ in the quadratic
  objective; and `\eqref{eq_wald}` (line 237, lines 240 and 288--289) inserts an extraneous $1 / n$
  factor inside $(R \hat{V} R^\top \cdot 1/n)^{-1}$ and omits the restriction-count divisor $Q$
  relating $W$ to $F(Q, N - p)$. Counterexamples to the printed formulas are formalized in
  `Papers/arxiv_2301_03085/Errata.lean`.
-/

@[expose] public section

open Finset MeasureTheory ProbabilityTheory TauCeti.Probability
open scoped Matrix RealInnerProductSpace

namespace Papers.arxiv_2301_03085

/-! ### Backward Shift Operator and Granger Regression Matrices -/

section GrangerMatrices

/-- Backward shift operator $(B^k x)_t = x_{t - k}$ for $k \in \mathbb{N}$ on a discrete-time
sequence $x : \mathbb{Z} \to \mathbb{R}$. -/
def backshift (k : ℕ) (x : ℤ → ℝ) (t : ℤ) : ℝ :=
  x (t - (k : ℤ))

/-- Unfolding equation for `Papers.arxiv_2301_03085.backshift`. -/
lemma backshift_def (k : ℕ) (x : ℤ → ℝ) :
    backshift k x = fun t ↦ x (t - (k : ℤ)) := rfl

/-- Pointwise evaluation of `Papers.arxiv_2301_03085.backshift`. -/
@[simp, grind =]
lemma backshift_apply (k : ℕ) (x : ℤ → ℝ) (t : ℤ) :
    backshift k x t = x (t - (k : ℤ)) := rfl

/-- Zero-lag backshift is the identity operator. -/
@[simp]
lemma backshift_zero (x : ℤ → ℝ) : backshift 0 x = x := by
  ext t
  simp [backshift_apply]

/-- Composition law $B^m (B^n x) = B^{m + n} x$ for the backward shift operator. -/
lemma backshift_add (m n : ℕ) (x : ℤ → ℝ) :
    backshift m (backshift n x) = backshift (m + n) x := by
  ext t
  simp only [backshift_apply, Nat.cast_add]
  ring_nf

/-- Finite-sample response vector $y_{\mathrm{vec}} \in \mathbb{R}^{\mathrm{Fin}\, N}$ extracted
from $y : \mathbb{Z} \to \mathbb{R}$ starting at observation time $t_0 \in \mathbb{Z}$. -/
def grangerResponse (y : ℤ → ℝ) (t₀ : ℤ) (N : ℕ) : Fin N → ℝ :=
  fun i ↦ y (t₀ + (i : ℤ))

/-- Unfolding equation for `Papers.arxiv_2301_03085.grangerResponse`. -/
lemma grangerResponse_def (y : ℤ → ℝ) (t₀ : ℤ) (N : ℕ) :
    grangerResponse y t₀ N = fun (i : Fin N) ↦ y (t₀ + (i : ℤ)) := rfl

/-- Entrywise evaluation of `Papers.arxiv_2301_03085.grangerResponse`. -/
@[simp, grind =]
lemma grangerResponse_apply (y : ℤ → ℝ) (t₀ : ℤ) (N : ℕ) (i : Fin N) :
    grangerResponse y t₀ N i = y (t₀ + (i : ℤ)) := rfl

/-- Restricted autoregressive design matrix $X_{\mathrm{RM}} \in \mathbb{R}^{\mathrm{Fin}\, N
\times \mathrm{Fin}\, (1 + p)}$ with intercept column $1$ at index $0$ and lagged $y$ columns
$B^{k + 1} y$ at indices $1 + k$ ($k \in \mathrm{Fin}\, p$). -/
def grangerRestrictedDesign (y : ℤ → ℝ) (p : ℕ) (t₀ : ℤ) (N : ℕ) :
    Matrix (Fin N) (Fin (1 + p)) ℝ :=
  Matrix.of fun i j ↦
    if j.val = 0 then 1 else backshift j.val y (t₀ + (i : ℤ))

/-- Unfolding equation for `Papers.arxiv_2301_03085.grangerRestrictedDesign`. -/
lemma grangerRestrictedDesign_def (y : ℤ → ℝ) (p : ℕ) (t₀ : ℤ) (N : ℕ) :
    grangerRestrictedDesign y p t₀ N =
      Matrix.of fun (i : Fin N) (j : Fin (1 + p)) ↦
        if j.val = 0 then 1 else backshift j.val y (t₀ + (i : ℤ)) := rfl

/-- Entrywise evaluation of `Papers.arxiv_2301_03085.grangerRestrictedDesign`. -/
@[simp, grind =]
lemma grangerRestrictedDesign_apply (y : ℤ → ℝ) (p : ℕ) (t₀ : ℤ) (N : ℕ)
    (i : Fin N) (j : Fin (1 + p)) :
    grangerRestrictedDesign y p t₀ N i j =
      if j.val = 0 then 1 else backshift j.val y (t₀ + (i : ℤ)) := rfl

/-- Linear predictor expansion of the restricted autoregressive model:
$(X_{\mathrm{RM}} \beta)_i = \beta_0 + \sum_{k = 0}^{p - 1} \beta_{1 + k} (B^{k + 1} y)_{t_0 + i}$.
-/
lemma grangerRestrictedDesign_mulVec (y : ℤ → ℝ) (p : ℕ) (t₀ : ℤ) (N : ℕ)
    (β : Fin (1 + p) → ℝ) (i : Fin N) :
    (grangerRestrictedDesign y p t₀ N *ᵥ β) i =
      β 0 + ∑ k : Fin p, β ⟨1 + k.val, by omega⟩ * backshift (k.val + 1) y (t₀ + (i : ℤ)) := by
  rw [Matrix.mulVec, dotProduct, Fin.sum_univ_add, Fin.sum_univ_one]
  simp only [grangerRestrictedDesign_apply, Fin.val_castAdd, Fin.val_zero, ↓reduceIte,
    one_mul, Fin.val_natAdd]
  congr 2
  funext k
  have hback : backshift (1 + k.val) y (t₀ + (i : ℤ)) =
      backshift (k.val + 1) y (t₀ + (i : ℤ)) := by rw [add_comm]
  rw [ite_eq_right (by omega : ¬ (1 + k.val = 0)), mul_comm, hback]
  rfl

/-- Unrestricted bivariate autoregressive design matrix
$X_{\mathrm{UM}} \in \mathbb{R}^{\mathrm{Fin}\, N \times \mathrm{Fin}\, (1 + p + p)}$ containing
intercept $1$ at index $0$, lagged $y$ columns $B^{k + 1} y$ at indices $1 + k$, and lagged $x$
columns $B^{k + 1} x$ at indices $1 + p + k$. -/
def grangerUnrestrictedDesign (x y : ℤ → ℝ) (p : ℕ) (t₀ : ℤ) (N : ℕ) :
    Matrix (Fin N) (Fin (1 + p + p)) ℝ :=
  Matrix.of fun i j ↦
    if j.val = 0 then 1
    else if j.val ≤ p then backshift j.val y (t₀ + (i : ℤ))
    else backshift (j.val - p) x (t₀ + (i : ℤ))

/-- Unfolding equation for `Papers.arxiv_2301_03085.grangerUnrestrictedDesign`. -/
lemma grangerUnrestrictedDesign_def (x y : ℤ → ℝ) (p : ℕ) (t₀ : ℤ) (N : ℕ) :
    grangerUnrestrictedDesign x y p t₀ N =
      Matrix.of fun (i : Fin N) (j : Fin (1 + p + p)) ↦
        if j.val = 0 then 1
        else if j.val ≤ p then backshift j.val y (t₀ + (i : ℤ))
        else backshift (j.val - p) x (t₀ + (i : ℤ)) := rfl

/-- Entrywise evaluation of `Papers.arxiv_2301_03085.grangerUnrestrictedDesign`. -/
@[simp, grind =]
lemma grangerUnrestrictedDesign_apply (x y : ℤ → ℝ) (p : ℕ) (t₀ : ℤ) (N : ℕ)
    (i : Fin N) (j : Fin (1 + p + p)) :
    grangerUnrestrictedDesign x y p t₀ N i j =
      if j.val = 0 then 1
      else if j.val ≤ p then backshift j.val y (t₀ + (i : ℤ))
      else backshift (j.val - p) x (t₀ + (i : ℤ)) := rfl

/-- Linear predictor expansion of the unrestricted bivariate autoregressive model:
$(X_{\mathrm{UM}} \theta)_i = \theta_0 + \sum_{k = 0}^{p - 1} \theta_{1 + k}
(B^{k + 1} y)_{t_0 + i} + \sum_{k = 0}^{p - 1} \theta_{1 + p + k} (B^{k + 1} x)_{t_0 + i}$. -/
lemma grangerUnrestrictedDesign_mulVec (x y : ℤ → ℝ) (p : ℕ) (t₀ : ℤ) (N : ℕ)
    (θ : Fin (1 + p + p) → ℝ) (i : Fin N) :
    (grangerUnrestrictedDesign x y p t₀ N *ᵥ θ) i =
      θ 0 +
        (∑ k : Fin p, θ ⟨1 + k.val, by omega⟩ * backshift (k.val + 1) y (t₀ + (i : ℤ))) +
        (∑ k : Fin p,
          θ ⟨1 + p + k.val, by omega⟩ * backshift (k.val + 1) x (t₀ + (i : ℤ))) := by
  rw [Matrix.mulVec, dotProduct, Fin.sum_univ_add]
  have hleft : (∑ j : Fin (1 + p),
      grangerUnrestrictedDesign x y p t₀ N i (Fin.castAdd p j) * θ (Fin.castAdd p j)) =
      θ 0 + ∑ k : Fin p, θ ⟨1 + k.val, by omega⟩ * backshift (k.val + 1) y (t₀ + (i : ℤ)) := by
    rw [Fin.sum_univ_add, Fin.sum_univ_one]
    simp only [grangerUnrestrictedDesign_apply, Fin.val_castAdd, Fin.val_zero, ↓reduceIte,
      one_mul, Fin.val_natAdd]
    congr 2
    funext k
    have hk1 : ¬ (1 + k.val = 0) := by omega
    have hk2 : 1 + k.val ≤ p := by omega
    have hback : backshift (1 + k.val) y (t₀ + (i : ℤ)) =
        backshift (k.val + 1) y (t₀ + (i : ℤ)) := by rw [add_comm]
    rw [ite_eq_right hk1, ite_eq_left hk2, mul_comm, hback]
    rfl
  have hright : (∑ k : Fin p,
      grangerUnrestrictedDesign x y p t₀ N i (Fin.natAdd (1 + p) k) *
        θ (Fin.natAdd (1 + p) k)) =
      ∑ k : Fin p, θ ⟨1 + p + k.val, by omega⟩ * backshift (k.val + 1) x (t₀ + (i : ℤ)) := by
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    simp only [grangerUnrestrictedDesign_apply, Fin.val_natAdd]
    rw [ite_eq_right (by omega : ¬ (1 + p + k.val = 0)),
      ite_eq_right (by omega : ¬ (1 + p + k.val ≤ p)),
      show 1 + p + k.val - p = k.val + 1 by omega, mul_comm]
    rfl
  rw [hleft, hright, add_assoc]

/-- Block restriction matrix $R = [0_{p \times (1 + p)} \mid I_p] \in \mathbb{R}^{\mathrm{Fin}\, p
\times \mathrm{Fin}\, (1 + p + p)}$ selecting the $p$ lagged-$x$ coefficients $\beta'_1, \dots,
\beta'_p$. -/
def grangerRestrictionMatrix (p : ℕ) : Matrix (Fin p) (Fin (1 + p + p)) ℝ :=
  Matrix.of fun q j ↦ if j.val = 1 + p + q.val then 1 else 0

/-- Unfolding equation for `Papers.arxiv_2301_03085.grangerRestrictionMatrix`. -/
lemma grangerRestrictionMatrix_def (p : ℕ) :
    grangerRestrictionMatrix p =
      Matrix.of fun (q : Fin p) (j : Fin (1 + p + p)) ↦
        if j.val = 1 + p + q.val then 1 else 0 := rfl

/-- Entrywise evaluation of `Papers.arxiv_2301_03085.grangerRestrictionMatrix`. -/
@[simp, grind =]
lemma grangerRestrictionMatrix_apply (p : ℕ) (q : Fin p) (j : Fin (1 + p + p)) :
    grangerRestrictionMatrix p q j = if j.val = 1 + p + q.val then 1 else 0 := rfl

/-- Action of `grangerRestrictionMatrix p` on a parameter vector
$\theta \in \mathbb{R}^{\mathrm{Fin}\, (1 + p + p)}$ extracts the lagged-$x$ coefficients
$(\theta_{1 + p + q})_{q \in \mathrm{Fin}\, p}$. -/
@[simp, grind =]
lemma grangerRestrictionMatrix_mulVec (p : ℕ) (θ : Fin (1 + p + p) → ℝ) (q : Fin p) :
    (grangerRestrictionMatrix p *ᵥ θ) q = θ ⟨1 + p + q.val, by omega⟩ := by
  rw [Matrix.mulVec, dotProduct]
  let j₀ : Fin (1 + p + p) := ⟨1 + p + q.val, by omega⟩
  rw [Finset.sum_eq_single j₀]
  · simp [j₀]
  · intro j _ hj
    have hne : j.val ≠ 1 + p + q.val := fun h ↦ hj (Fin.ext h)
    simp [hne]
  · intro hmem
    exact absurd (Finset.mem_univ j₀) hmem

/-- Equivalence between the matrix null hypothesis $R \theta = 0$ and vanishing of all $p$
lagged-$x$ coefficients $\theta_{1 + p + q} = 0$. -/
theorem grangerRestrictionMatrix_mulVec_eq_zero_iff (p : ℕ) (θ : Fin (1 + p + p) → ℝ) :
    grangerRestrictionMatrix p *ᵥ θ = 0 ↔
      ∀ q : Fin p, θ ⟨1 + p + q.val, by omega⟩ = 0 := by
  simp [funext_iff]

/-- Full row rank of `grangerRestrictionMatrix p`: $u \mapsto R^\top u$ is injective on
$\mathbb{R}^{\mathrm{Fin}\, p}$ for every lag order $p \in \mathbb{N}$. -/
theorem injective_transpose_mulVec_grangerRestrictionMatrix (p : ℕ) :
    Function.Injective (grangerRestrictionMatrix p)ᵀ.mulVec := by
  intro u v huv
  ext q
  have hq := congrFun huv ⟨1 + p + q.val, by omega⟩
  rw [Matrix.mulVec, Matrix.mulVec, dotProduct, dotProduct, Finset.sum_eq_single q,
    Finset.sum_eq_single q] at hq
  · simpa [Matrix.transpose_apply] using hq
  · intro r _ hr
    have hne : q.val ≠ r.val := Fin.val_ne_of_ne hr.symm
    simp [Matrix.transpose_apply, grangerRestrictionMatrix_apply, hne]
  · intro hmem
    exact absurd (Finset.mem_univ q) hmem
  · intro r _ hr
    have hne : q.val ≠ r.val := Fin.val_ne_of_ne hr.symm
    simp [Matrix.transpose_apply, grangerRestrictionMatrix_apply, hne]
  · intro hmem
    exact absurd (Finset.mem_univ q) hmem

/-- Restricted-model residual sum of squares $\mathrm{SSR}_{\mathrm{RM}}$ for lag $p$, start
index $t_0$, and sample count $N$. -/
noncomputable def grangerRestrictedSSR (y : ℤ → ℝ) (p : ℕ) (t₀ : ℤ) (N : ℕ) : ℝ :=
  olsObjective (grangerRestrictedDesign y p t₀ N) (grangerResponse y t₀ N)
    (multipleOlsEstimate (grangerRestrictedDesign y p t₀ N) (grangerResponse y t₀ N))

/-- Unfolding equation for `Papers.arxiv_2301_03085.grangerRestrictedSSR`. -/
lemma grangerRestrictedSSR_def (y : ℤ → ℝ) (p : ℕ) (t₀ : ℤ) (N : ℕ) :
    grangerRestrictedSSR y p t₀ N =
      olsObjective (grangerRestrictedDesign y p t₀ N) (grangerResponse y t₀ N)
        (multipleOlsEstimate (grangerRestrictedDesign y p t₀ N) (grangerResponse y t₀ N)) :=
  rfl

/-- Unrestricted-model residual sum of squares $\mathrm{SSR}_{\mathrm{UM}}$ for lag $p$, start
index $t_0$, and sample count $N$. -/
noncomputable def grangerUnrestrictedSSR (x y : ℤ → ℝ) (p : ℕ) (t₀ : ℤ) (N : ℕ) : ℝ :=
  olsObjective (grangerUnrestrictedDesign x y p t₀ N) (grangerResponse y t₀ N)
    (multipleOlsEstimate (grangerUnrestrictedDesign x y p t₀ N) (grangerResponse y t₀ N))

/-- Unfolding equation for `Papers.arxiv_2301_03085.grangerUnrestrictedSSR`. -/
lemma grangerUnrestrictedSSR_def (x y : ℤ → ℝ) (p : ℕ) (t₀ : ℤ) (N : ℕ) :
    grangerUnrestrictedSSR x y p t₀ N =
      olsObjective (grangerUnrestrictedDesign x y p t₀ N) (grangerResponse y t₀ N)
        (multipleOlsEstimate (grangerUnrestrictedDesign x y p t₀ N) (grangerResponse y t₀ N)) :=
  rfl

/-- Classical Granger causality $F$-statistic comparing the restricted and unrestricted
autoregressive models with numerator degrees of freedom $p$ and denominator degrees of freedom
$N - 2p - 1$:
$$F_{\mathrm{Granger}}(x, y, p, t_0, N) =
\frac{(\mathrm{SSR}_{\mathrm{RM}} - \mathrm{SSR}_{\mathrm{UM}}) / p}
{\mathrm{SSR}_{\mathrm{UM}} / (N - 2p - 1)}.$$ -/
noncomputable def grangerFStat (x y : ℤ → ℝ) (p : ℕ) (t₀ : ℤ) (N : ℕ) : ℝ :=
  ((grangerRestrictedSSR y p t₀ N - grangerUnrestrictedSSR x y p t₀ N) / p) /
    (grangerUnrestrictedSSR x y p t₀ N / ((N : ℝ) - (2 * p + 1)))

/-- Unfolding equation for `Papers.arxiv_2301_03085.grangerFStat`. -/
lemma grangerFStat_def (x y : ℤ → ℝ) (p : ℕ) (t₀ : ℤ) (N : ℕ) :
    grangerFStat x y p t₀ N =
      ((grangerRestrictedSSR y p t₀ N - grangerUnrestrictedSSR x y p t₀ N) / p) /
        (grangerUnrestrictedSSR x y p t₀ N / ((N : ℝ) - (2 * p + 1))) :=
  rfl

/-- Pointwise evaluation of `Papers.arxiv_2301_03085.grangerFStat`. -/
@[simp, grind =]
lemma grangerFStat_apply (x y : ℤ → ℝ) (p : ℕ) (t₀ : ℤ) (N : ℕ) :
    grangerFStat x y p t₀ N =
      ((grangerRestrictedSSR y p t₀ N - grangerUnrestrictedSSR x y p t₀ N) / p) /
        (grangerUnrestrictedSSR x y p t₀ N / ((N : ℝ) - (2 * p + 1))) :=
  rfl

end GrangerMatrices

/-! ### Generalized Least Squares Optimality, Moments, and Classical OLS Reduction -/

section GLSSection

/-- Variational characterization of generalized least squares: for symmetric positive definite
$\Omega$ and injective $v \mapsto X v$, $\beta$ globally minimizes the inverse-covariance quadratic
objective $(y - X \beta)^\top \Omega^{-1} (y - X \beta)$ on $\mathbb{R}^K$ if and only if
$\beta = \hat{\beta}_{\mathrm{GLS}}(\Omega, X, y)$. -/
theorem isMinOn_glsResidualSq_iff
    {N K : Type*} [Fintype N] [DecidableEq N] [Fintype K] [DecidableEq K]
    {Ω : Matrix N N ℝ} (hΩ : Ω.PosDef) {X : Matrix N K ℝ} (hX : Function.Injective X.mulVec)
    (y : N → ℝ) (β : K → ℝ) :
    IsMinOn (glsResidualSq Ω X y) Set.univ β ↔ β = glsEstimator Ω X y := by
  refine ⟨fun hmin ↦ ?_, fun hβ β' _ ↦ ?_⟩
  · have hle : glsResidualSq Ω X y β ≤ glsResidualSq Ω X y (glsEstimator Ω X y) :=
      hmin (Set.mem_univ _)
    have hge : glsResidualSq Ω X y (glsEstimator Ω X y) ≤ glsResidualSq Ω X y β :=
      glsResidualSq_glsEstimator_le hΩ hX y β
    exact (glsResidualSq_eq_glsEstimator_iff hΩ hX y β).mp (le_antisymm hle hge)
  · subst hβ
    exact glsResidualSq_glsEstimator_le hΩ hX y β'

/-- Spherical covariance specialization of GLS (`\eqref{eq_ols}`): when $\Omega = \sigma^2 I_N$
with $\sigma^2 \neq 0$ and $\det(X^\top X)$ invertible, $\hat{\beta}_{\mathrm{GLS}}(\sigma^2 I_N,
X, y) = \hat{\beta}_{\mathrm{OLS}}(X, y)$ and $\Gamma(\sigma^2 I_N, X) = \sigma^2 (X^\top X)^{-1}$.
-/
theorem glsEstimator_spherical_eq_ols
    {N K : Type*} [Fintype N] [DecidableEq N] [Fintype K] [DecidableEq K]
    {σSq : ℝ} (hσ : σSq ≠ 0) {X : Matrix N K ℝ} (hX : IsUnit (gramMatrix X).det)
    (y : N → ℝ) :
    glsEstimator (σSq • (1 : Matrix N N ℝ)) X y = multipleOlsEstimate X y ∧
      glsDispersionMatrix (σSq • (1 : Matrix N N ℝ)) X = σSq • (gramMatrix X)⁻¹ :=
  ⟨glsEstimator_smul_one hσ hX y, glsDispersionMatrix_smul_one hσ hX⟩

/-- Finite-sample expectation and covariance matrix of GLS (`\eqref{eq_var_gls}`): in the linear
model $Y = X \beta + \varepsilon$ with $\mathbb{E}[\varepsilon_i] = 0$ and
$\mathrm{Cov}(\varepsilon_i, \varepsilon_{i'}) = \Omega_{i, i'}$ for symmetric positive definite
$\Omega$ and injective $v \mapsto X v$, $\mathbb{E}[\hat{\beta}_{\mathrm{GLS}, j}] = \beta_j$ and
$\mathrm{Cov}(\hat{\beta}_{\mathrm{GLS}, j}, \hat{\beta}_{\mathrm{GLS}, k}) =
\bigl((X^\top \Omega^{-1} X)^{-1}\bigr)_{j, k}$. -/
theorem glsEstimator_mean_and_cov
    {Ω' : Type*} [MeasurableSpace Ω'] {μ : Measure Ω'} [IsProbabilityMeasure μ]
    {N K : Type*} [Fintype N] [DecidableEq N] [Fintype K] [DecidableEq K]
    (Ω : Matrix N N ℝ) (X : Matrix N K ℝ) (β : K → ℝ)
    (Y : Ω' → N → ℝ) (ε : Ω' → N → ℝ)
    (hY : ∀ ω i, Y ω i = (X *ᵥ β) i + ε ω i)
    (hε_mem : ∀ i, MemLp (fun ω ↦ ε ω i) 2 μ)
    (hε_mean : ∀ i, ∫ ω, ε ω i ∂μ = 0)
    (hε_cov : ∀ i i', cov[fun ω ↦ ε ω i, fun ω ↦ ε ω i'; μ] = Ω i i')
    (hΩ : Ω.PosDef) (hX : Function.Injective X.mulVec) :
    (∀ j : K, ∫ ω, glsEstimator Ω X (Y ω) j ∂μ = β j) ∧
      (∀ j k : K,
        cov[fun ω ↦ glsEstimator Ω X (Y ω) j, fun ω ↦ glsEstimator Ω X (Y ω) k; μ] =
          glsDispersionMatrix Ω X j k) :=
  ⟨integral_glsEstimator Ω X β Y ε hY (fun i ↦ (hε_mem i).integrable one_le_two) hε_mean hΩ hX,
    cov_glsEstimator Ω X β Y ε hY hε_mem hε_cov hΩ hX⟩

/-- Aitken's Generalized Gauss--Markov BLUE covariance dominance: for any unbiased linear estimator
matrix $C \in \mathbb{R}^{K \times N}$ satisfying $C X = I_K$ (including OLS when $X$ has full
column rank), $C \Omega C^\top - \Gamma(\Omega, X)$ is symmetric positive semidefinite. -/
theorem glsEstimator_aitken_blue
    {N K : Type*} [Fintype N] [DecidableEq N] [Fintype K] [DecidableEq K]
    {Ω : Matrix N N ℝ} (hΩ : Ω.PosDef) {X : Matrix N K ℝ} (hX : Function.Injective X.mulVec)
    {C : Matrix K N ℝ} (hC : C * X = 1) :
    (C * Ω * Cᵀ - glsDispersionMatrix Ω X).PosSemidef :=
  aitken_blue_cov_sub_posSemidef hΩ hX hC

/-- Under the classical homoskedastic `(P4)` and uncorrelated `(P5)` residual assumptions
$\mathrm{Var}(\varepsilon_i) = \sigma^2$ and $\mathrm{Cov}(\varepsilon_i, \varepsilon_j) = 0$
($i \neq j$), the residual covariance matrix equals $\sigma^2 I_N$ and OLS coincides with GLS,
achieving unbiasedness and exact covariance $\sigma^2 (X^\top X)^{-1}$. -/
theorem ols_homoscedastic_uncorrelated_cov_eq
    {Ω' : Type*} [MeasurableSpace Ω'] {μ : Measure Ω'} [IsProbabilityMeasure μ]
    {N K : Type*} [Fintype N] [DecidableEq N] [Fintype K] [DecidableEq K]
    (X : Matrix N K ℝ) (β : K → ℝ) (σ : ℝ)
    (Y : Ω' → N → ℝ) (ε : Ω' → N → ℝ)
    (hY : ∀ ω i, Y ω i = (X *ᵥ β) i + ε ω i)
    (hε_mem : ∀ i, MemLp (fun ω ↦ ε ω i) 2 μ)
    (hε_mean : ∀ i, ∫ ω, ε ω i ∂μ = 0)
    (hε_var : ∀ i, Var[fun ω ↦ ε ω i; μ] = σ ^ 2)
    (hε_cov : ∀ i j, i ≠ j → cov[fun ω ↦ ε ω i, fun ω ↦ ε ω j; μ] = 0)
    (hσ : σ ≠ 0) (hX : Function.Injective X.mulVec) :
    (∀ i j : N, cov[fun ω ↦ ε ω i, fun ω ↦ ε ω j; μ] =
        (σ ^ 2 • (1 : Matrix N N ℝ)) i j) ∧
      (∀ ω, multipleOlsEstimate X (Y ω) = glsEstimator (σ ^ 2 • (1 : Matrix N N ℝ)) X (Y ω)) ∧
      (∀ j : K, ∫ ω, multipleOlsEstimate X (Y ω) j ∂μ = β j) ∧
      (∀ j k : K,
        cov[fun ω ↦ multipleOlsEstimate X (Y ω) j, fun ω ↦ multipleOlsEstimate X (Y ω) k; μ] =
          (σ ^ 2 • (gramMatrix X)⁻¹) j k) := by
  have hσSq_pos : 0 < σ ^ 2 := sq_pos_of_ne_zero hσ
  have hΩ : (σ ^ 2 • (1 : Matrix N N ℝ)).PosDef :=
    Matrix.PosDef.smul Matrix.PosDef.one hσSq_pos
  have hX_unit : IsUnit (gramMatrix X).det := (isUnit_det_gramMatrix_iff_injective X).mpr hX
  have hcov_mat : ∀ i j : N,
      cov[fun ω ↦ ε ω i, fun ω ↦ ε ω j; μ] = (σ ^ 2 • (1 : Matrix N N ℝ)) i j := by
    intro i j
    by_cases hij : i = j
    · subst hij
      rw [covariance_self (hε_mem i).aemeasurable, hε_var i]
      simp
    · rw [hε_cov i j hij]
      simp [hij]
  have heq_est : ∀ ω,
      multipleOlsEstimate X (Y ω) = glsEstimator (σ ^ 2 • (1 : Matrix N N ℝ)) X (Y ω) :=
    fun ω ↦ (glsEstimator_smul_one hσSq_pos.ne' hX_unit (Y ω)).symm
  obtain ⟨hmean, hcov⟩ := glsEstimator_mean_and_cov (σ ^ 2 • (1 : Matrix N N ℝ)) X β Y ε
    hY hε_mem hε_mean hcov_mat hΩ hX
  refine ⟨hcov_mat, heq_est, fun j ↦ ?_, fun j k ↦ ?_⟩
  · simp_rw [heq_est]
    exact hmean j
  · simp_rw [heq_est]
    rw [hcov j k, glsDispersionMatrix_smul_one hσSq_pos.ne' hX_unit]

/-- Finite-sample Gaussian distribution of the GLS estimator under `(P6)` normality
(`\eqref{eq_var_gls}` and line 221): when $Y = X \beta + \varepsilon$ with $\varepsilon \sim
\mathcal{N}(0, \Omega)$, $\Omega \succ 0$, and injective $v \mapsto X v$, the GLS estimator has
exact multivariate Gaussian law $\hat{\beta}_{\mathrm{GLS}} \sim \mathcal{N}(\beta, V)$ with
$V = (X^\top \Omega^{-1} X)^{-1}$, and $\sqrt{|N|}(\hat{\beta}_{\mathrm{GLS}} - \beta) \sim
\mathcal{N}(0, |N| V)$. -/
theorem glsEstimator_gaussian_law
    {Ω' : Type*} [MeasurableSpace Ω'] {P : Measure Ω'}
    {N K : Type*} [Fintype N] [DecidableEq N] [Fintype K] [DecidableEq K]
    (Ω : Matrix N N ℝ) (X : Matrix N K ℝ) (β : K → ℝ)
    (Y : Ω' → N → ℝ) (ε : Ω' → EuclideanSpace ℝ N)
    (hY : ∀ ω i, Y ω i = (X *ᵥ β) i + (ε ω).ofLp i)
    (hε : HasLaw ε (multivariateGaussian 0 Ω) P)
    (hΩ : Ω.PosDef) (hX : Function.Injective X.mulVec) :
    HasLaw (fun ω ↦ WithLp.toLp 2 (glsEstimator Ω X (Y ω)))
        (multivariateGaussian (WithLp.toLp 2 β) (glsDispersionMatrix Ω X)) P ∧
      HasLaw (fun ω ↦
          Real.sqrt (Fintype.card N : ℝ) •
            (WithLp.toLp 2 (glsEstimator Ω X (Y ω)) - WithLp.toLp 2 β))
        (multivariateGaussian 0 ((Fintype.card N : ℝ) • glsDispersionMatrix Ω X)) P := by
  let A : Matrix K N ℝ := glsDispersionMatrix Ω X * Xᵀ * Ω⁻¹
  have hAX : A * X = 1 := by
    calc
      glsDispersionMatrix Ω X * Xᵀ * Ω⁻¹ * X
          = glsDispersionMatrix Ω X * (Xᵀ * Ω⁻¹ * X) := by simp only [Matrix.mul_assoc]
      _ = glsDispersionMatrix Ω X * glsGramMatrix Ω X := by rw [glsGramMatrix_def]
      _ = 1 := glsDispersionMatrix_mul_glsGramMatrix hΩ hX
  have hAΩA : A * Ω * Aᵀ = glsDispersionMatrix Ω X := by
    have hΩinv_symm : (Ω⁻¹)ᵀ = Ω⁻¹ := hΩ.inv.isHermitian.isSymm.eq
    have hΓ_symm : (glsDispersionMatrix Ω X)ᵀ = glsDispersionMatrix Ω X :=
      (isSymm_glsDispersionMatrix hΩ.isHermitian.isSymm X).eq
    have hAT : Aᵀ = Ω⁻¹ * X * glsDispersionMatrix Ω X := by
      dsimp only [A]
      rw [Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose,
        hΩinv_symm, hΓ_symm, Matrix.mul_assoc]
    have hΩinv : Ω⁻¹ * Ω = 1 := Matrix.nonsing_inv_mul _ hΩ.det_pos.ne'.isUnit
    rw [hAT]
    calc
      glsDispersionMatrix Ω X * Xᵀ * Ω⁻¹ * Ω * (Ω⁻¹ * X * glsDispersionMatrix Ω X)
          = glsDispersionMatrix Ω X * Xᵀ * (Ω⁻¹ * Ω) * Ω⁻¹ * X *
              glsDispersionMatrix Ω X := by simp only [Matrix.mul_assoc]
      _ = glsDispersionMatrix Ω X * (Xᵀ * Ω⁻¹ * X) * glsDispersionMatrix Ω X := by
            rw [hΩinv, Matrix.mul_one]
            simp only [Matrix.mul_assoc]
      _ = (glsDispersionMatrix Ω X * glsGramMatrix Ω X) * glsDispersionMatrix Ω X := by
            rw [glsGramMatrix_def]
      _ = glsDispersionMatrix Ω X := by
            rw [glsDispersionMatrix_mul_glsGramMatrix hΩ hX, Matrix.one_mul]
  have hlin_eq : ∀ ω, WithLp.toLp 2 (glsEstimator Ω X (Y ω)) =
      A.toEuclideanLin (ε ω) + WithLp.toLp 2 β := by
    intro ω
    apply WithLp.ofLp_injective 2
    ext j
    have hY_vec : Y ω = X *ᵥ β + (ε ω).ofLp := funext (hY ω)
    have hgls_mul : glsEstimator Ω X (Y ω) = A *ᵥ Y ω := by
      rw [glsEstimator_def]
      simp only [A, Matrix.mul_assoc, Matrix.mulVec_mulVec]
    have hA_act : A *ᵥ (X *ᵥ β + (ε ω).ofLp) = β + A *ᵥ (ε ω).ofLp := by
      rw [Matrix.mulVec_add, Matrix.mulVec_mulVec, hAX, Matrix.one_mulVec]
    rw [hgls_mul, hY_vec, hA_act]
    simp [Matrix.toEuclideanLin, Matrix.toLpLin_apply, add_comm]
  have hlaw1 : HasLaw (fun ω ↦ WithLp.toLp 2 (glsEstimator Ω X (Y ω)))
      (multivariateGaussian (WithLp.toLp 2 β) (glsDispersionMatrix Ω X)) P := by
    have hmap : HasLaw (fun x : EuclideanSpace ℝ N ↦ A.toEuclideanLin x + WithLp.toLp 2 β)
        (multivariateGaussian (WithLp.toLp 2 β) (glsDispersionMatrix Ω X))
        (multivariateGaussian 0 Ω) := by
      refine ⟨by fun_prop, ?_⟩
      simpa [hAΩA] using
        map_affine_multivariateGaussian 0 hΩ.posSemidef A (WithLp.toLp 2 β)
    have hcomp := hmap.fun_comp hε
    simpa only [Function.comp_def, ← hlin_eq] using hcomp
  refine ⟨hlaw1, ?_⟩
  let c : ℝ := Real.sqrt (Fintype.card N : ℝ)
  have hΓ_psd : (glsDispersionMatrix Ω X).PosSemidef :=
    (posDef_glsDispersionMatrix hΩ hX).posSemidef
  have hmap2 : HasLaw (fun z : EuclideanSpace ℝ K ↦ (-(c • WithLp.toLp 2 β)) + c • z)
      (multivariateGaussian 0 ((Fintype.card N : ℝ) • glsDispersionMatrix Ω X))
      (multivariateGaussian (WithLp.toLp 2 β) (glsDispersionMatrix Ω X)) := by
    refine ⟨by fun_prop, ?_⟩
    have hm := map_add_smul_multivariateGaussian (WithLp.toLp 2 β) hΓ_psd
      (-(c • WithLp.toLp 2 β)) c
    have hmean0 : -(c • WithLp.toLp 2 β) + c • WithLp.toLp 2 β = 0 := neg_add_cancel _
    have hcsq : c ^ 2 = (Fintype.card N : ℝ) := Real.sq_sqrt (Nat.cast_nonneg _)
    rwa [hmean0, hcsq] at hm
  have hcomp2 := hmap2.fun_comp hlaw1
  have hvec_eq : (fun ω ↦ (-(c • WithLp.toLp 2 β)) +
      c • WithLp.toLp 2 (glsEstimator Ω X (Y ω))) =
      fun ω ↦ c • (WithLp.toLp 2 (glsEstimator Ω X (Y ω)) - WithLp.toLp 2 β) := by
    funext ω
    rw [smul_sub, neg_add_eq_sub]
  simpa only [Function.comp_def, hvec_eq] using hcomp2

end GLSSection

/-! ### Granger F-Test as a Constrained Wald Test and Exact Null Distribution -/

section GrangerWaldEquivalence

private def extendRestrictedParam {p : ℕ} (β : Fin (1 + p) → ℝ) : Fin (1 + p + p) → ℝ :=
  fun j ↦ if hj : j.val < 1 + p then β ⟨j.val, hj⟩ else 0

private def restrictUnrestrictedParam {p : ℕ} (θ : Fin (1 + p + p) → ℝ) : Fin (1 + p) → ℝ :=
  fun j ↦ θ (Fin.castAdd p j)

private lemma extendRestrictedParam_mulVec (x y : ℤ → ℝ) (p : ℕ) (t₀ : ℤ) (N : ℕ)
    (β : Fin (1 + p) → ℝ) :
    grangerUnrestrictedDesign x y p t₀ N *ᵥ extendRestrictedParam β =
      grangerRestrictedDesign y p t₀ N *ᵥ β := by
  ext i
  rw [grangerUnrestrictedDesign_mulVec, grangerRestrictedDesign_mulVec]
  have h0 : extendRestrictedParam β 0 = β 0 := by
    simp [extendRestrictedParam]
  have h1 : ∀ k : Fin p,
      extendRestrictedParam β ⟨1 + k.val, by omega⟩ = β ⟨1 + k.val, by omega⟩ := fun k ↦ by
    simp [extendRestrictedParam, k.isLt]
  have h2 : ∀ k : Fin p, extendRestrictedParam β ⟨1 + p + k.val, by omega⟩ = 0 := fun k ↦ by
    simp [extendRestrictedParam]
  simp_rw [h0, h1, h2, zero_mul, Finset.sum_const_zero, add_zero]

private lemma grangerRestrictionMatrix_extendRestrictedParam {p : ℕ} (β : Fin (1 + p) → ℝ) :
    grangerRestrictionMatrix p *ᵥ extendRestrictedParam β = 0 := by
  rw [grangerRestrictionMatrix_mulVec_eq_zero_iff]
  intro q
  simp [extendRestrictedParam]

private lemma extend_restrictUnrestrictedParam_eq {p : ℕ} {θ : Fin (1 + p + p) → ℝ}
    (hθ : grangerRestrictionMatrix p *ᵥ θ = 0) :
    extendRestrictedParam (restrictUnrestrictedParam θ) = θ := by
  rw [grangerRestrictionMatrix_mulVec_eq_zero_iff] at hθ
  ext j
  by_cases hj : j.val < 1 + p
  · simp [extendRestrictedParam, restrictUnrestrictedParam, hj, Fin.castAdd]
  · have hq_lt : j.val - (1 + p) < p := by omega
    let q : Fin p := ⟨j.val - (1 + p), hq_lt⟩
    have hj_eq : j = ⟨1 + p + q.val, by omega⟩ := Fin.ext (by simp [q]; omega)
    simp only [extendRestrictedParam, hj, ↓reduceDIte]
    rw [hj_eq]
    exact (hθ q).symm

/-- Exact equivalence between the constrained unrestricted OLS residual sum of squares under
$R \theta = 0$ and the restricted autoregressive OLS residual sum of squares
$\mathrm{SSR}_{\mathrm{RM}}$. -/
theorem olsObjective_constrained_granger_eq_grangerRestrictedSSR
    (x y : ℤ → ℝ) (p : ℕ) (t₀ : ℤ) (N : ℕ)
    (hX : IsUnit (gramMatrix (grangerUnrestrictedDesign x y p t₀ N)).det) :
    olsObjective (grangerUnrestrictedDesign x y p t₀ N) (grangerResponse y t₀ N)
        (constrainedOlsEstimate (grangerUnrestrictedDesign x y p t₀ N)
          (grangerRestrictionMatrix p) 0 (grangerResponse y t₀ N)) =
      grangerRestrictedSSR y p t₀ N := by
  let XUM := grangerUnrestrictedDesign x y p t₀ N
  let XRM := grangerRestrictedDesign y p t₀ N
  let yVec := grangerResponse y t₀ N
  let R := grangerRestrictionMatrix p
  let θTilde := constrainedOlsEstimate XUM R 0 yVec
  let βHatRM := multipleOlsEstimate XRM yVec
  have hR_inj : Function.Injective Rᵀ.mulVec :=
    injective_transpose_mulVec_grangerRestrictionMatrix p
  have hfeasible : R *ᵥ θTilde = 0 := mulVec_constrainedOlsEstimate hX hR_inj 0 yVec
  have hθTilde_eq : XUM *ᵥ θTilde = XRM *ᵥ restrictUnrestrictedParam θTilde := by
    conv_lhs => rw [← extend_restrictUnrestrictedParam_eq hfeasible]
    exact extendRestrictedParam_mulVec x y p t₀ N (restrictUnrestrictedParam θTilde)
  have hobj_ge : grangerRestrictedSSR y p t₀ N ≤ olsObjective XUM yVec θTilde := by
    have hobj_eq : olsObjective XUM yVec θTilde =
        olsObjective XRM yVec (restrictUnrestrictedParam θTilde) := by
      simp only [olsObjective_apply, hθTilde_eq]
    rw [hobj_eq, grangerRestrictedSSR_def]
    exact olsObjective_multipleOlsEstimate_le (by
      rw [isUnit_det_gramMatrix_iff_injective]
      intro u v huv
      have hX_inj : Function.Injective XUM.mulVec :=
        (isUnit_det_gramMatrix_iff_injective XUM).mp hX
      have huv' : XUM *ᵥ extendRestrictedParam u = XUM *ᵥ extendRestrictedParam v := by
        rw [extendRestrictedParam_mulVec, extendRestrictedParam_mulVec, huv]
      have hext := hX_inj huv'
      ext j
      simpa [extendRestrictedParam, j.isLt] using congrFun hext ⟨j.val, by omega⟩) yVec _
  have hobj_le : olsObjective XUM yVec θTilde ≤ grangerRestrictedSSR y p t₀ N := by
    have hmin : IsMinOn (olsObjective XUM yVec) {θ | R *ᵥ θ = 0} θTilde :=
      ((isMinOn_olsObjective_constrained_iff hX hR_inj 0 yVec θTilde).mpr rfl).2
    have hmem : extendRestrictedParam βHatRM ∈ {θ | R *ᵥ θ = 0} :=
      grangerRestrictionMatrix_extendRestrictedParam βHatRM
    have hle := hmin hmem
    have hobj_ext : olsObjective XUM yVec (extendRestrictedParam βHatRM) =
        grangerRestrictedSSR y p t₀ N := by
      rw [grangerRestrictedSSR_def]
      dsimp only [XUM, yVec, XRM, βHatRM]
      simp only [olsObjective_apply, extendRestrictedParam_mulVec]
    exact hobj_ext ▸ hle
  exact le_antisymm hobj_le hobj_ge

/-- The Granger causality $F$-statistic `grangerFStat` coincides identically with
`linearFStat` applied to the unrestricted design matrix $X_{\mathrm{UM}}$ and the zero-lag
restriction matrix $R = [0_{p \times (1 + p)} \mid I_p]$ whenever $X_{\mathrm{UM}}$ has full
column rank. -/
theorem grangerFStat_eq_linearFStat
    (x y : ℤ → ℝ) (p : ℕ) (t₀ : ℤ) (N : ℕ)
    (hX : IsUnit (gramMatrix (grangerUnrestrictedDesign x y p t₀ N)).det) :
    grangerFStat x y p t₀ N =
      linearFStat (grangerUnrestrictedDesign x y p t₀ N)
        (grangerRestrictionMatrix p) 0 (grangerResponse y t₀ N) := by
  rw [grangerFStat_def, linearFStat_def,
    olsObjective_constrained_granger_eq_grangerRestrictedSSR x y p t₀ N hX,
    grangerUnrestrictedSSR_def]
  simp only [Fintype.card_fin, Nat.cast_add, Nat.cast_one]
  ring

/-- **Granger $F$-test as a Wald test** (`\eqref{eq_granger_f}` and `\eqref{eq_wald}`): for
lag $p > 0$, sample size $N > 2p + 1$, full-rank unrestricted design matrix $X_{\mathrm{UM}}$,
and $\mathrm{SSR}_{\mathrm{UM}} \neq 0$, `grangerFStat` equals the linear Wald statistic divided
by $p$ at the unbiased OLS residual variance plug-in covariance matrix
$\hat{V}_{\mathrm{OLS}} = \frac{\mathrm{SSR}_{\mathrm{UM}}}{N - 2p - 1}
(X_{\mathrm{UM}}^\top X_{\mathrm{UM}})^{-1}$. -/
theorem grangerFStat_eq_div_p_linearWaldStat
    (x y : ℤ → ℝ) {p : ℕ} (hp : 0 < p) (t₀ : ℤ) {N : ℕ} (hN : 2 * p + 1 < N)
    (hX : IsUnit (gramMatrix (grangerUnrestrictedDesign x y p t₀ N)).det)
    (hRSS : grangerUnrestrictedSSR x y p t₀ N ≠ 0) :
    let XUM := grangerUnrestrictedDesign x y p t₀ N
    let yVec := grangerResponse y t₀ N
    let VHat : Matrix (Fin (1 + p + p)) (Fin (1 + p + p)) ℝ :=
      (grangerUnrestrictedSSR x y p t₀ N / ((N : ℝ) - (2 * p + 1))) • (gramMatrix XUM)⁻¹
    grangerFStat x y p t₀ N =
      linearWaldStat (grangerRestrictionMatrix p) 0 (multipleOlsEstimate XUM yVec) VHat / p := by
  intro XUM yVec VHat
  have hQ : 0 < Fintype.card (Fin p) := by simpa using hp
  have hKN : Fintype.card (Fin (1 + p + p)) < Fintype.card (Fin N) := by
    simp only [Fintype.card_fin]
    omega
  have hRSS' : olsObjective XUM yVec (multipleOlsEstimate XUM yVec) ≠ 0 := by
    dsimp only [XUM, yVec]
    rw [← grangerUnrestrictedSSR_def]
    exact hRSS
  have hVHat : VHat =
      (olsObjective XUM yVec (multipleOlsEstimate XUM yVec) /
        (Fintype.card (Fin N) - Fintype.card (Fin (1 + p + p)) : ℝ)) •
          (gramMatrix XUM)⁻¹ := by
    dsimp only [VHat, XUM, yVec]
    rw [grangerUnrestrictedSSR_def]
    congr 2
    simp only [Fintype.card_fin, Nat.cast_add, Nat.cast_one]
    ring
  have hFW := linearFStat_eq_div_card_linearWaldStat (X := XUM) (R := grangerRestrictionMatrix p)
    0 yVec hQ hKN hRSS' hX (injective_transpose_mulVec_grangerRestrictionMatrix p) hVHat
  rw [grangerFStat_eq_linearFStat x y p t₀ N hX, hFW, Fintype.card_fin]

/-- **Exact finite-sample Fisher--Snedecor null distribution of the Granger $F$-test**:
under the Gaussian autoregressive null model $Y = X_{\mathrm{UM}} \theta + \sigma U$ with
$U \sim \mathcal{N}(0, I_N)$, $\sigma \neq 0$, full column rank $X_{\mathrm{UM}}$, $p > 0$,
$N > 2p + 1$, and zero causal coefficients $\theta_{1 + p + q} = 0$ ($q \in \mathrm{Fin}\, p$),
the linear Granger $F$-statistic follows `fisherSnedecorMeasure p (N - (2 * p + 1))`. -/
theorem hasLaw_grangerFStat_fisherSnedecor
    (x y : ℤ → ℝ) {p : ℕ} (hp : 0 < p) (t₀ : ℤ) {N : ℕ} (hN : 2 * p + 1 < N)
    (θ : Fin (1 + p + p) → ℝ) (σ : ℝ)
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {U : Ω → EuclideanSpace ℝ (Fin N)}
    (Y : Ω → Fin N → ℝ)
    (hY : ∀ ω, Y ω = ((grangerUnrestrictedDesign x y p t₀ N).toEuclideanLin
      (WithLp.toLp 2 θ) + σ • U ω).ofLp)
    (hU : HasLaw U (stdGaussian (EuclideanSpace ℝ (Fin N))) P)
    (hσ : σ ≠ 0) (hH0 : ∀ q : Fin p, θ ⟨1 + p + q.val, by omega⟩ = 0)
    (hX : Function.Injective (grangerUnrestrictedDesign x y p t₀ N).mulVec) :
    HasLaw (fun ω ↦ linearFStat (grangerUnrestrictedDesign x y p t₀ N)
        (grangerRestrictionMatrix p) 0 (Y ω))
      (fisherSnedecorMeasure p (N - (2 * p + 1))) P := by
  have hQ : 0 < Fintype.card (Fin p) := by simpa using hp
  have hKN : Fintype.card (Fin (1 + p + p)) < Fintype.card (Fin N) := by
    simp only [Fintype.card_fin]
    omega
  have hRθ : grangerRestrictionMatrix p *ᵥ θ = 0 :=
    (grangerRestrictionMatrix_mulVec_eq_zero_iff p θ).mpr hH0
  have hlaw := hasLaw_linearFStat_fisherSnedecor
    (grangerUnrestrictedDesign x y p t₀ N) (grangerRestrictionMatrix p) θ σ Y hY hU hσ hRθ
    hQ hKN hX (injective_transpose_mulVec_grangerRestrictionMatrix p)
  rw [Fintype.card_fin, Fintype.card_fin, Fintype.card_fin] at hlaw
  have hcast : ((N : ℝ) - ((1 + p + p : ℕ) : ℝ)) = (N : ℝ) - (2 * (p : ℝ) + 1) := by
    push_cast
    ring
  rwa [hcast] at hlaw

end GrangerWaldEquivalence

/-! ### Concrete Non-Vacuity Witness for the Granger F-Test and Wald Equivalence -/

section ConcreteWitness

/-- Sample explanatory time series $x_t$ for the $5$-observation lag-$1$ witness. -/
def witnessXSeries (t : ℤ) : ℝ :=
  if t = 0 then 1 else if t = 2 then 1 else if t = 3 then -1 else 0

/-- Unfolding equation for `Papers.arxiv_2301_03085.witnessXSeries`. -/
lemma witnessXSeries_def :
    witnessXSeries = fun t : ℤ ↦
      if t = 0 then 1 else if t = 2 then 1 else if t = 3 then -1 else 0 := rfl

/-- Pointwise evaluation of `Papers.arxiv_2301_03085.witnessXSeries`. -/
@[simp, grind =]
lemma witnessXSeries_apply (t : ℤ) :
    witnessXSeries t =
      if t = 0 then 1 else if t = 2 then 1 else if t = 3 then -1 else 0 := rfl

/-- Sample response time series $y_t$ for the $5$-observation lag-$1$ witness. -/
def witnessYSeries (t : ℤ) : ℝ :=
  if t = 1 then 1 else if t = 4 then 1 else if t = 5 then 1 else 0

/-- Unfolding equation for `Papers.arxiv_2301_03085.witnessYSeries`. -/
lemma witnessYSeries_def :
    witnessYSeries = fun t : ℤ ↦
      if t = 1 then 1 else if t = 4 then 1 else if t = 5 then 1 else 0 := rfl

/-- Pointwise evaluation of `Papers.arxiv_2301_03085.witnessYSeries`. -/
@[simp, grind =]
lemma witnessYSeries_apply (t : ℤ) :
    witnessYSeries t =
      if t = 1 then 1 else if t = 4 then 1 else if t = 5 then 1 else 0 := rfl

private lemma witnessXRM_eq :
    grangerRestrictedDesign witnessYSeries 1 1 5 =
      Matrix.of fun (i : Fin 5) (j : Fin 2) ↦
        (if i = 1 ∨ i = 4 then ![1, 1] else ![1, 0]) j := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [grangerRestrictedDesign_apply, backshift_apply, witnessYSeries]

/-- Explicit $5 \times 3$ unrestricted autoregressive design matrix for `witnessXSeries` and
`witnessYSeries` at lag $p = 1$, $t_0 = 1$, $N = 5$. -/
theorem witnessXUM_eq :
    grangerUnrestrictedDesign witnessXSeries witnessYSeries 1 1 5 =
      Matrix.of fun (i : Fin 5) (j : Fin 3) ↦
        (if i.val = 0 then ![1, 0, 1]
         else if i.val = 1 then ![1, 1, 0]
         else if i.val = 2 then ![1, 0, 1]
         else if i.val = 3 then ![1, 0, -1]
         else ![1, 1, 0]) j := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [grangerUnrestrictedDesign_apply, backshift_apply, witnessXSeries, witnessYSeries]

/-- Explicit $5$-entry response vector for `witnessYSeries` at $t_0 = 1$, $N = 5$. -/
theorem witnessYVec_eq :
    grangerResponse witnessYSeries 1 5 = ![1, 0, 0, 1, 1] := by
  ext i
  fin_cases i <;> simp [grangerResponse_apply, witnessYSeries]

/-- Concrete non-vacuity witness on a lag-$1$, $5$-observation bivariate time series ($t_0 = 1$,
$N = 5$, $p = 1$, denominator degrees of freedom $N - 2p - 1 = 2$): verifies full column rank of
both the restricted ($5 \times 2$) and unrestricted ($5 \times 3$) autoregressive design matrices,
strict positivity of the Granger $F$ and Wald statistics, exact $F = W / 1$ coincidence, and the
exact $F(1, 2)$ null distribution under Gaussian errors. -/
theorem grangerFTest_lag_one_witness :
    let XUM := grangerUnrestrictedDesign witnessXSeries witnessYSeries 1 1 5
    let yVec := grangerResponse witnessYSeries 1 5
    let VHat : Matrix (Fin 3) (Fin 3) ℝ :=
      (grangerUnrestrictedSSR witnessXSeries witnessYSeries 1 1 5 /
        ((5 : ℝ) - (2 * 1 + 1))) • (gramMatrix XUM)⁻¹
    let P₅ := stdGaussian (EuclideanSpace ℝ (Fin 5))
    let θ₀ : Fin 3 → ℝ := ![1, -1, 0]
    IsUnit (gramMatrix XUM).det ∧
      0 < grangerFStat witnessXSeries witnessYSeries 1 1 5 ∧
      grangerFStat witnessXSeries witnessYSeries 1 1 5 =
        linearWaldStat (grangerRestrictionMatrix 1) 0 (multipleOlsEstimate XUM yVec) VHat / 1 ∧
      HasLaw (fun u : EuclideanSpace ℝ (Fin 5) ↦
        linearFStat XUM (grangerRestrictionMatrix 1) 0
          ((XUM.toEuclideanLin (WithLp.toLp 2 θ₀) + (2 : ℝ) • u).ofLp))
        (fisherSnedecorMeasure 1 2) P₅ := by
  intro XUM yVec VHat P₅ θ₀
  have hXUM_lit : XUM =
      Matrix.of fun (i : Fin 5) (j : Fin 3) ↦
        (if i.val = 0 then ![1, 0, 1]
         else if i.val = 1 then ![1, 1, 0]
         else if i.val = 2 then ![1, 0, 1]
         else if i.val = 3 then ![1, 0, -1]
         else ![1, 1, 0]) j := witnessXUM_eq
  have hyVec_lit : yVec = ![1, 0, 0, 1, 1] := witnessYVec_eq
  have hgram : gramMatrix XUM =
      Matrix.of fun (i j : Fin 3) ↦
        (if i.val = 0 then ![5, 2, 1] else if i.val = 1 then ![2, 2, 0] else ![1, 0, 3]) j := by
    rw [hXUM_lit]
    ext i j
    simp only [gramMatrix_apply, Fin.sum_univ_five]
    fin_cases i <;> fin_cases j <;> simp <;> norm_num
  have hdet_eq : (gramMatrix XUM).det = 16 := by
    rw [hgram, Matrix.det_fin_three]
    norm_num
  have hX_unit : IsUnit (gramMatrix XUM).det := by
    rw [hdet_eq, isUnit_iff_ne_zero]
    norm_num
  have hX_inj : Function.Injective XUM.mulVec :=
    (isUnit_det_gramMatrix_iff_injective XUM).mp hX_unit
  have hXRM_gram : gramMatrix (grangerRestrictedDesign witnessYSeries 1 1 5) =
      Matrix.of fun (i j : Fin 2) ↦ (if i = 0 then ![5, 2] else ![2, 2]) j := by
    rw [witnessXRM_eq]
    ext i j
    simp only [gramMatrix_apply, Fin.sum_univ_five]
    fin_cases i <;> fin_cases j <;> simp <;> norm_num
  have hXRM_inv : (gramMatrix (grangerRestrictedDesign witnessYSeries 1 1 5))⁻¹ =
      Matrix.of fun (i j : Fin 2) ↦
        (if i = 0 then ![1 / 3, -1 / 3] else ![-1 / 3, 5 / 6]) j := by
    refine Matrix.inv_eq_left_inv ?_
    rw [hXRM_gram]
    ext i j
    simp only [Matrix.mul_apply, Matrix.one_apply, Fin.sum_univ_two]
    fin_cases i <;> fin_cases j <;> simp <;> norm_num
  have hXUM_inv : (gramMatrix XUM)⁻¹ =
      Matrix.of fun (i j : Fin 3) ↦
        (if i.val = 0 then ![3 / 8, -3 / 8, -1 / 8]
         else if i.val = 1 then ![-3 / 8, 7 / 8, 1 / 8]
         else ![-1 / 8, 1 / 8, 3 / 8]) j := by
    refine Matrix.inv_eq_left_inv ?_
    rw [hgram]
    ext i j
    simp only [Matrix.mul_apply, Matrix.one_apply, Fin.sum_univ_three]
    fin_cases i <;> fin_cases j <;> simp <;> norm_num
  have hSSR_RM : grangerRestrictedSSR witnessYSeries 1 1 5 = 7 / 6 := by
    have hβ : multipleOlsEstimate (grangerRestrictedDesign witnessYSeries 1 1 5)
        (grangerResponse witnessYSeries 1 5) = ![2 / 3, -1 / 6] := by
      rw [multipleOlsEstimate_def, hXRM_inv, witnessXRM_eq, witnessYVec_eq]
      ext j
      simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_succ, Fin.sum_univ_zero]
      fin_cases j <;> simp <;> norm_num
    rw [grangerRestrictedSSR_def, hβ, witnessXRM_eq, witnessYVec_eq, olsObjective_def]
    simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, Matrix.mulVec, dotProduct]
    norm_num
  have hSSR_UM : grangerUnrestrictedSSR witnessXSeries witnessYSeries 1 1 5 = 1 := by
    have hθ : multipleOlsEstimate XUM yVec = ![3 / 4, -1 / 4, -1 / 4] := by
      rw [multipleOlsEstimate_def, hXUM_inv, hXUM_lit, hyVec_lit]
      ext j
      simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_succ, Fin.sum_univ_zero]
      fin_cases j <;> simp <;> norm_num
    rw [grangerUnrestrictedSSR_def]
    change olsObjective XUM yVec (multipleOlsEstimate XUM yVec) = 1
    rw [hθ, hXUM_lit, hyVec_lit, olsObjective_def]
    simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, Matrix.mulVec, dotProduct]
    norm_num
  have hF_eq : grangerFStat witnessXSeries witnessYSeries 1 1 5 = 1 / 3 := by
    rw [grangerFStat_def, hSSR_RM, hSSR_UM]
    norm_num
  have hF_pos : 0 < grangerFStat witnessXSeries witnessYSeries 1 1 5 := by
    rw [hF_eq]
    norm_num
  have hRSS_ne : grangerUnrestrictedSSR witnessXSeries witnessYSeries 1 1 5 ≠ 0 := by
    rw [hSSR_UM]
    norm_num
  have hFW := grangerFStat_eq_div_p_linearWaldStat witnessXSeries witnessYSeries
    (by decide : 0 < 1) 1 (by decide : 2 * 1 + 1 < 5) hX_unit hRSS_ne
  rw [Nat.cast_one] at hFW
  have hH0 : ∀ q : Fin 1, θ₀ ⟨1 + 1 + q.val, by omega⟩ = 0 := fun q ↦ by
    fin_cases q
    rfl
  have hU : HasLaw (id : EuclideanSpace ℝ (Fin 5) → EuclideanSpace ℝ (Fin 5)) P₅ P₅ :=
    ⟨aemeasurable_id, Measure.map_id⟩
  have hlaw := hasLaw_grangerFStat_fisherSnedecor witnessXSeries witnessYSeries
    (by decide : 0 < 1) 1 (by decide : 2 * 1 + 1 < 5) θ₀ (2 : ℝ)
    (fun u ↦ (XUM.toEuclideanLin (WithLp.toLp 2 θ₀) + (2 : ℝ) • u).ofLp)
    (fun _ ↦ rfl) hU (by norm_num) hH0 hX_inj
  rw [Nat.cast_one, show ((5 : ℕ) : ℝ) - (2 * 1 + 1) = 2 by norm_num] at hlaw
  exact ⟨hX_unit, hF_pos, hFW, hlaw⟩

end ConcreteWitness

end Papers.arxiv_2301_03085
