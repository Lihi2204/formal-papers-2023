module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Hugo J. Bello, "Granger causality test for heteroskedastic and structural-break time series using
generalized least squares", arXiv:2301.03085 (v1), https://arxiv.org/abs/2301.03085v1. Original
paper copyright (c) 2023 Hugo J. Bello, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original author is implied. See
Papers/arxiv_2301_03085/README.md. -/

public import Papers.arxiv_2301_03085.GLSGrangerTest
public import Papers.arxiv_2301_03085.GrangerFTestAndWald
public import Papers.arxiv_2301_03085.SlidingAutocovariance

import TauCeti.Probability.Distributions.FisherSnedecor.Moments

/-!
# Source Statement Discrepancies and Counterexamples for arXiv:2301.03085v1

Formal counterexamples on genuine mathematical carriers (matrices, Gaussian linear models, and
infinite-product Rademacher structural-break processes) documenting eight statement discrepancies in
the compiled LaTeX source `granger_generalized_least_squares2.tex`
(`arXiv:2301.03085v1`, strictly before `\end{document}`), paired with references to the sharp
repaired statements.

## Main declarations

* `Papers.arxiv_2301_03085.erratum_eq_gls_objective_disproof`: counterexample to `\eqref{eq_gls}`
  (line 203), where the GLS objective is written $(y - X\beta)^\top \Omega (y - X\beta)$ instead
  of $(y - X\beta)^\top \Omega^{-1} (y - X\beta)$; on $\mathrm{Fin}\, 2 \times \mathrm{Fin}\, 1$
  with $\Omega = \mathrm{diag}(1, 2) \succ 0$, $X = (1, 1)^\top$, and $y = (0, 3)^\top$,
  $\hat{\beta}_{\mathrm{GLS}} = (1)$ fails to minimize $(y - X\beta)^\top \Omega (y - X\beta)$,
  whose unique minimizer is $(2)$ with strictly smaller objective $6 < 9$.
* `Papers.arxiv_2301_03085.printedGrangerFStat`,
  `Papers.arxiv_2301_03085.evalPrintedGrangerF`,
  `Papers.arxiv_2301_03085.erratum_granger_f_stat_disproof`: counterexample to
  `\eqref{eq_granger_f}` (line 141) vs line 152, where the $F$-statistic divides by $N$ and
  $(N - 2)(p - 1)$ instead of $p$ and $N - 2p - 1$; at $p = 1$ the denominator divisor
  $(N - 2)(p - 1)$ vanishes identically, and on a $10$-observation, lag-$2$ full-rank Gaussian
  autoregressive null model $Y = X_{\mathrm{UM}}\theta + U$ ($U \sim \mathcal{N}(0, I_{10})$),
  the printed statistic equals $\frac{8}{25} F_{\mathrm{Granger}}$ with expectation
  $\frac{8}{15} \neq \frac{5}{3}$ and therefore does not follow $F(2, 5)$.
* `Papers.arxiv_2301_03085.printedWaldStat`,
  `Papers.arxiv_2301_03085.erratum_wald_stat_disproof`: counterexample to `\eqref{eq_wald}`
  (line 237) and lines 240, 288--289, where an extraneous $1 / n$ factor appears inside
  $(R \hat{V} R^\top \cdot \frac{1}{n})^{-1}$ and the restriction count $Q$ is omitted; on a
  $6$-observation, $3$-parameter, $2$-restriction full-rank Gaussian linear model ($N - p = 3$),
  the printed Wald statistic equals $12 F$ (and the unscaled Wald statistic $W$ equals $2 F$),
  neither of which equals $F$ or follows $F(2, 3)$, whereas $W / 2$ follows $F(2, 3)$.
* `Papers.arxiv_2301_03085.printedKnownMeanWindowedAutocov`,
  `Papers.arxiv_2301_03085.erratum_known_mean_windowed_divisor_disproof`,
  `Papers.arxiv_2301_03085.erratum_break_argmin_vs_min_disproof`: counterexamples to
  `\eqref{def_windowed_sample}` (line 403), the Observation (lines 447--452), and Property
  `\ref{proper_estimator}` (line 418), showing that dividing the $(\tau + 1)$-term backward sum
  $\sum_{k = 0}^\tau$ by $\tau$ gives expectation $(\tau + 1)/\tau \neq 1$ on the Rademacher
  structural-break process, and that taking $\tau = \mathrm{argmin}_m |t - t_m|$ yields a
  $1$-based regime index ($\tau = 2$ for breaks $t_1 = 2, t_2 = 4$ at $t = 4$) whose window
  crosses both break points instead of the minimum boundary distance $\min_m |t - t_m| = 0$.
* `Papers.arxiv_2301_03085.erratum_sqrt_n_gls_cov_disproof`: counterexample to line 221, where
  $\sqrt{N}(\hat{\beta}_{\mathrm{GLS}} - \beta_{\mathrm{GLS}})$ is assigned the finite-sample
  covariance $V = (X^\top \Omega^{-1} X)^{-1}$ from line 218 rather than $N \cdot V =
  (\frac{1}{N} X^\top \Omega^{-1} X)^{-1}$; for every $N \ge 2$ on $\Omega = I_N$, $X =
  \mathbf{1}_N$,
  $\sqrt{N}(\hat{\beta}_{\mathrm{GLS}} - \beta_0)$ has law $\mathcal{N}(0, 1)$, not
  $\mathcal{N}(0, N^{-1})$.
* `Papers.arxiv_2301_03085.printedGrangerRestrictionMatrix`,
  `Papers.arxiv_2301_03085.erratum_printed_restriction_matrix_singular_disproof`: counterexample
  to lines 260--267 and 288--289, where the $2p \times 2p$ matrix $R = \mathrm{diag}(0_p, I_p)$
  makes $R V R^\top$ singular ($\det = 0$, not positive definite) for every $p \ge 1$ and every
  $V \in \mathbb{R}^{2p \times 2p}$.
* `Papers.arxiv_2301_03085.erratum_sliding_cov_singular_of_lt_disproof`: counterexample to
  unregularized inversion of $\Omega_\tau$ in `Method \ref{meth_gls_granger}` Step 3
  (lines 519--522) for the paper's window choices $\tau = N / 3$ (line 487) and $\tau = N / 5$
  (line 639), showing $\det = 0$ and failure of positive definiteness for every $N \ge 1$.

## Source correspondence

From `granger_generalized_least_squares2.tex` (`arXiv:2301.03085v1`):

* `\eqref{eq_gls}` (line 203): `erratum_eq_gls_objective_disproof`.
* `\eqref{eq_granger_f}` & line 152 (lines 141, 152): `printedGrangerFStat`,
  `evalPrintedGrangerF`, `erratum_granger_f_stat_disproof`.
* `\eqref{eq_wald}` & lines 240, 288--289 (lines 237--240, 288--289): `printedWaldStat`,
  `erratum_wald_stat_disproof`.
* `\eqref{def_windowed_sample}`, , & Observation (lines 403, 418,
  447--452): `printedKnownMeanWindowedAutocov`,
  `erratum_known_mean_windowed_divisor_disproof`, `erratum_break_argmin_vs_min_disproof`.
* Line 221 vs line 218: `erratum_sqrt_n_gls_cov_disproof`.
* Lines 260--267 & 288--289: `printedGrangerRestrictionMatrix`,
  `erratum_printed_restriction_matrix_singular_disproof`.
* `Method \ref{meth_gls_granger}` Step 3 (lines 519--522) with $\tau = N / 3$ (line 487) and
  $\tau = N / 5$ (line 639): `erratum_sliding_cov_singular_of_lt_disproof`.

## Source notes

See `Papers/arxiv_2301_03085/README.md` (`## Formalization Notes`) for prose documentation of
these eight items and the repaired theorems.
-/

@[expose] public section

open Finset MeasureTheory ProbabilityTheory TauCeti.Probability
open scoped Matrix RealInnerProductSpace

namespace Papers.arxiv_2301_03085

/-! ### Erratum 1: Missing Matrix Inverse on Ω in the GLS Objective (`\eqref{eq_gls}`) -/

section ErratumGLSObjective

/-- Counterexample to `\eqref{eq_gls}` (`granger_generalized_least_squares2.tex`, line 203):
the printed objective $\beta \mapsto (y - X \beta)^\top \Omega (y - X \beta)$ (with $\Omega$
instead of $\Omega^{-1}$) is not minimized at $\hat{\beta}_{\mathrm{GLS}}(\Omega, X, y)$.
On $\mathrm{Fin}\, 2 \times \mathrm{Fin}\, 1$ with positive definite $\Omega = \mathrm{diag}(1,
2)$, injective design $X = (1, 1)^\top$, and $y = (0, 3)^\top$, one has $\hat{\beta}_{\mathrm{GLS}}
= (1)$ with objective $9$, whereas $\beta = (2)$ achieves the unique global minimum $6 < 9$. -/
theorem erratum_eq_gls_objective_disproof :
    let Ω : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![1, 2]
    let X : Matrix (Fin 2) (Fin 1) ℝ := Matrix.of fun _ _ ↦ 1
    let y : Fin 2 → ℝ := ![0, 3]
    let objPrinted : (Fin 1 → ℝ) → ℝ := fun β ↦ (y - X *ᵥ β) ⬝ᵥ (Ω *ᵥ (y - X *ᵥ β))
    Ω.PosDef ∧
      Function.Injective X.mulVec ∧
      glsEstimator Ω X y = ![1] ∧
      IsMinOn objPrinted Set.univ ![2] ∧
      objPrinted ![2] < objPrinted (glsEstimator Ω X y) ∧
      ¬ IsMinOn objPrinted Set.univ (glsEstimator Ω X y) := by
  intro Ω X y objPrinted
  have hΩ : Ω.PosDef := Matrix.PosDef.diagonal fun i ↦ by fin_cases i <;> norm_num
  have hX : Function.Injective X.mulVec := fun u v huv ↦ by
    ext j
    fin_cases j
    simpa [X, Matrix.mulVec, dotProduct] using congrFun huv 0
  have hΩinv : Ω⁻¹ = Matrix.diagonal ![1, 1 / 2] := by
    refine Matrix.inv_eq_left_inv ?_
    rw [Matrix.diagonal_mul_diagonal]
    ext i j
    fin_cases i <;> fin_cases j <;> simp
  have hgls : glsEstimator Ω X y = ![1] := by
    have hgram : glsGramMatrix Ω X = Matrix.diagonal ![3 / 2] := by
      rw [glsGramMatrix_def, hΩinv]
      ext i j
      fin_cases i
      fin_cases j
      simp [X, Matrix.mul_apply, Fin.sum_univ_two]
      norm_num
    have hdisp : glsDispersionMatrix Ω X = Matrix.diagonal ![2 / 3] := by
      rw [glsDispersionMatrix_def, hgram]
      refine Matrix.inv_eq_left_inv ?_
      rw [Matrix.diagonal_mul_diagonal]
      ext i j
      fin_cases i
      fin_cases j
      simp
    rw [glsEstimator_def, hdisp, hΩinv]
    ext j
    fin_cases j
    simp [X, y, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
    norm_num
  have hobj_formula : ∀ β : Fin 1 → ℝ, objPrinted β = 3 * (β 0 - 2) ^ 2 + 6 := by
    intro β
    change (∑ i : Fin 2, (y i - ∑ j : Fin 1, X i j * β j) *
      ∑ k : Fin 2, Ω i k * (y k - ∑ j : Fin 1, X k j * β j)) = _
    simp only [Fin.sum_univ_two, Fin.sum_univ_one, Ω, X, y, Matrix.diagonal_apply,
      Matrix.of_apply, Fin.isValue, ↓reduceIte, zero_ne_one, one_ne_zero,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
    ring
  have hmin2 : IsMinOn objPrinted Set.univ ![2] := by
    intro β _
    change objPrinted ![2] ≤ objPrinted β
    rw [hobj_formula, hobj_formula]
    simp only [Matrix.cons_val_zero, sub_self, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
      zero_pow, mul_zero, zero_add]
    nlinarith [sq_nonneg (β 0 - 2)]
  have hlt : objPrinted ![2] < objPrinted (glsEstimator Ω X y) := by
    rw [hgls, hobj_formula, hobj_formula]
    norm_num
  have hnot : ¬ IsMinOn objPrinted Set.univ (glsEstimator Ω X y) := fun h ↦ by
    have hle : objPrinted (glsEstimator Ω X y) ≤ objPrinted ![2] := h (Set.mem_univ _)
    linarith
  exact ⟨hΩ, hX, hgls, hmin2, hlt, hnot⟩

end ErratumGLSObjective

/-! ### Erratum 2: Degrees-of-Freedom Divisors in `\eqref{eq_granger_f}` vs Line 152 -/

section ErratumGrangerFStat

/-- Verbatim printed Granger $F$-statistic formula from `\eqref{eq_granger_f}` (line 141):
$$\frac{(\mathrm{SSR}_{\mathrm{RM}} - \mathrm{SSR}_{\mathrm{UM}}) / N}
{\mathrm{SSR}_{\mathrm{UM}} / ((N - 2)(p - 1))}.$$ -/
noncomputable def printedGrangerFStat (x y : ℤ → ℝ) (p : ℕ) (t₀ : ℤ) (N : ℕ) : ℝ :=
  ((grangerRestrictedSSR y p t₀ N - grangerUnrestrictedSSR x y p t₀ N) / (N : ℝ)) /
    (grangerUnrestrictedSSR x y p t₀ N / (((N : ℝ) - 2) * ((p : ℝ) - 1)))

/-- Unfolding equation for `Papers.arxiv_2301_03085.printedGrangerFStat`. -/
lemma printedGrangerFStat_def (x y : ℤ → ℝ) (p : ℕ) (t₀ : ℤ) (N : ℕ) :
    printedGrangerFStat x y p t₀ N =
      ((grangerRestrictedSSR y p t₀ N - grangerUnrestrictedSSR x y p t₀ N) / (N : ℝ)) /
        (grangerUnrestrictedSSR x y p t₀ N / (((N : ℝ) - 2) * ((p : ℝ) - 1))) := rfl

/-- Explanatory series $x_t = \mathbf{1}_{\{t = 4\}}$ for the $10$-observation lag-$2$
counterexample to `\eqref{eq_granger_f}`. -/
def erratum10XSeries (t : ℤ) : ℝ :=
  if t = 4 then 1 else 0

/-- Unfolding equation for `Papers.arxiv_2301_03085.erratum10XSeries`. -/
lemma erratum10XSeries_def :
    erratum10XSeries = fun t : ℤ ↦ if t = 4 then 1 else 0 := rfl

/-- Lagged response series $y_t = \mathbf{1}_{\{t = 2\}}$ defining the lag-$2$ design matrix for
the $10$-observation counterexample to `\eqref{eq_granger_f}`. -/
def erratum10YSeries (t : ℤ) : ℝ :=
  if t = 2 then 1 else 0

/-- Unfolding equation for `Papers.arxiv_2301_03085.erratum10YSeries`. -/
lemma erratum10YSeries_def :
    erratum10YSeries = fun t : ℤ ↦ if t = 2 then 1 else 0 := rfl

/-- Evaluation of the printed Granger $F$-statistic formula `\eqref{eq_granger_f}` on a response
vector $y_{\mathrm{vec}} \in \mathbb{R}^{\mathrm{Fin}\, N}$ with unrestricted design matrix
$X_{\mathrm{UM}}$. -/
noncomputable def evalPrintedGrangerF (x y : ℤ → ℝ) (p : ℕ) (t₀ : ℤ) (N : ℕ)
    (yVec : Fin N → ℝ) : ℝ :=
  let XUM := grangerUnrestrictedDesign x y p t₀ N
  let R := grangerRestrictionMatrix p
  let ssrRM := olsObjective XUM yVec (constrainedOlsEstimate XUM R 0 yVec)
  let ssrUM := olsObjective XUM yVec (multipleOlsEstimate XUM yVec)
  ((ssrRM - ssrUM) / (N : ℝ)) / (ssrUM / (((N : ℝ) - 2) * ((p : ℝ) - 1)))

/-- Unfolding equation for `Papers.arxiv_2301_03085.evalPrintedGrangerF`. -/
lemma evalPrintedGrangerF_def (x y : ℤ → ℝ) (p : ℕ) (t₀ : ℤ) (N : ℕ) (yVec : Fin N → ℝ) :
    evalPrintedGrangerF x y p t₀ N yVec =
      let XUM := grangerUnrestrictedDesign x y p t₀ N
      let R := grangerRestrictionMatrix p
      let ssrRM := olsObjective XUM yVec (constrainedOlsEstimate XUM R 0 yVec)
      let ssrUM := olsObjective XUM yVec (multipleOlsEstimate XUM yVec)
      ((ssrRM - ssrUM) / (N : ℝ)) / (ssrUM / (((N : ℝ) - 2) * ((p : ℝ) - 1))) := rfl

/-- Counterexample to `\eqref{eq_granger_f}` (`granger_generalized_least_squares2.tex`, line 141)
and the null-distribution claim on line 152:
1. At lag $p = 1$, the denominator divisor $(N - 2)(p - 1)$ vanishes identically.
2. On a $10$-observation, lag-$2$ full-rank Gaussian autoregressive null model
   $Y = X_{\mathrm{UM}} \theta + U$ with $U \sim \mathcal{N}(0, I_{10})$ and $\theta_3 = \theta_4 =
   0$, the true Granger $F$-statistic has law $F(2, 5)$ with expectation $5 / 3$, whereas the
   printed formula equals $\frac{8}{25} F_{\mathrm{Granger}}$ with expectation $\frac{8}{15} \neq
   \frac{5}{3}$ and therefore cannot follow $F(2, 5)$. -/
theorem erratum_granger_f_stat_disproof :
    (∀ N : ℕ, (((N : ℝ) - 2) * (((1 : ℕ) : ℝ) - 1)) = 0) ∧
      let XUM := grangerUnrestrictedDesign erratum10XSeries erratum10YSeries 2 2 10
      let P₁₀ := stdGaussian (EuclideanSpace ℝ (Fin 10))
      let θ₀ : Fin 5 → ℝ := ![1, 1 / 2, -1 / 4, 0, 0]
      let Y : EuclideanSpace ℝ (Fin 10) → Fin 10 → ℝ :=
        fun u ↦ (XUM.toEuclideanLin (WithLp.toLp 2 θ₀) + u).ofLp
      Function.Injective XUM.mulVec ∧
        (∀ q : Fin 2, θ₀ ⟨1 + 2 + q.val, by omega⟩ = 0) ∧
        HasLaw (fun u ↦ linearFStat XUM (grangerRestrictionMatrix 2) 0 (Y u))
          (fisherSnedecorMeasure 2 5) P₁₀ ∧
        (∀ u, evalPrintedGrangerF erratum10XSeries erratum10YSeries 2 2 10 (Y u) =
          (8 / 25 : ℝ) * linearFStat XUM (grangerRestrictionMatrix 2) 0 (Y u)) ∧
        ¬ HasLaw (fun u ↦ evalPrintedGrangerF erratum10XSeries erratum10YSeries 2 2 10 (Y u))
          (fisherSnedecorMeasure 2 5) P₁₀ := by
  refine ⟨fun _ ↦ by norm_num, ?_⟩
  intro XUM P₁₀ θ₀ Y
  have hX_inj : Function.Injective XUM.mulVec := by
    intro v w huv
    have hrow : ∀ i : Fin 10, (XUM *ᵥ v) i = (XUM *ᵥ w) i := fun i ↦ congrFun huv i
    have h0 := hrow 0
    have h1 := hrow 1
    have h2 := hrow 2
    have h3 := hrow 3
    have h4 := hrow 4
    simp only [XUM, grangerUnrestrictedDesign_mulVec, backshift_apply, erratum10XSeries,
      erratum10YSeries, Fin.sum_univ_succ, Fin.sum_univ_zero] at h0 h1 h2 h3 h4
    norm_num at h0 h1 h2 h3 h4
    have hv0 : v 0 = w 0 := by linarith
    have hv1 : v 1 = w 1 := by linarith
    have hv2 : v 2 = w 2 := by linarith
    have hv3 : v 3 = w 3 := by linarith
    have hv4 : v 4 = w 4 := by linarith
    ext j
    fin_cases j
    · exact hv0
    · exact hv1
    · exact hv2
    · exact hv3
    · exact hv4
  have hH0 : ∀ q : Fin 2, θ₀ ⟨1 + 2 + q.val, by omega⟩ = 0 := fun q ↦ by
    fin_cases q <;> rfl
  have hU : HasLaw (id : EuclideanSpace ℝ (Fin 10) → EuclideanSpace ℝ (Fin 10)) P₁₀ P₁₀ :=
    ⟨aemeasurable_id, Measure.map_id⟩
  have hlaw := hasLaw_grangerFStat_fisherSnedecor erratum10XSeries erratum10YSeries
    (by decide : 0 < 2) 2 (by decide : 2 * 2 + 1 < 10) θ₀ (1 : ℝ) Y
    (fun u ↦ by simp [Y, XUM]) hU (by norm_num) hH0 hX_inj
  rw [Nat.cast_ofNat, show ((10 : ℕ) : ℝ) - (2 * 2 + 1) = 5 by norm_num] at hlaw
  have hscale : ∀ u, evalPrintedGrangerF erratum10XSeries erratum10YSeries 2 2 10 (Y u) =
      (8 / 25 : ℝ) * linearFStat XUM (grangerRestrictionMatrix 2) 0 (Y u) := fun u ↦ by
    rw [evalPrintedGrangerF_def, linearFStat_apply, Fintype.card_fin, Fintype.card_fin,
      Fintype.card_fin]
    change ((_ - _) / (10 : ℝ)) / (_ / (((10 : ℝ) - 2) * ((2 : ℝ) - 1))) =
      (8 / 25 : ℝ) * (((_ - _) / (2 : ℝ)) / (_ / ((10 : ℝ) - 5)))
    ring
  refine ⟨hX_inj, hH0, hlaw, hscale, fun hbad ↦ ?_⟩
  have hmean_true :
      ∫ u, linearFStat XUM (grangerRestrictionMatrix 2) 0 (Y u) ∂P₁₀ = 5 / 3 := by
    rw [hlaw.integral_eq, integral_id_fisherSnedecorMeasure (by norm_num) (by norm_num)]
    norm_num
  have hmean_bad :
      ∫ u, evalPrintedGrangerF erratum10XSeries erratum10YSeries 2 2 10 (Y u) ∂P₁₀ = 5 / 3 := by
    rw [hbad.integral_eq, integral_id_fisherSnedecorMeasure (by norm_num) (by norm_num)]
    norm_num
  have hmean_scaled :
      ∫ u, evalPrintedGrangerF erratum10XSeries erratum10YSeries 2 2 10 (Y u) ∂P₁₀ =
        (8 / 25 : ℝ) * (5 / 3) := by
    simp_rw [hscale, integral_const_mul, hmean_true]
  linarith

end ErratumGrangerFStat

/-! ### Erratum 3: Extraneous $1 / n$ Scaling and Missing $Q$ Divisor in `\eqref{eq_wald}` -/

section ErratumWaldStat

/-- Verbatim printed Wald statistic from `\eqref{eq_wald}` (line 237):
$$(R \hat{\beta} - r)^\top \left(R \hat{V} R^\top \cdot \frac{1}{n}\right)^{-1}
(R \hat{\beta} - r),$$
where $\hat{V}$ already denotes the covariance matrix estimate of $\hat{\beta}$. -/
noncomputable def printedWaldStat {K Q : Type*} [Fintype K] [Fintype Q] [DecidableEq Q]
    (n : ℕ) (R : Matrix Q K ℝ) (r : Q → ℝ) (βHat : K → ℝ) (VHat : Matrix K K ℝ) : ℝ :=
  (R *ᵥ βHat - r) ⬝ᵥ (((R * VHat * Rᵀ) * ((1 / (n : ℝ)) • (1 : Matrix Q Q ℝ)))⁻¹ *ᵥ
    (R *ᵥ βHat - r))

/-- Unfolding equation for `Papers.arxiv_2301_03085.printedWaldStat`. -/
lemma printedWaldStat_def {K Q : Type*} [Fintype K] [Fintype Q] [DecidableEq Q]
    (n : ℕ) (R : Matrix Q K ℝ) (r : Q → ℝ) (βHat : K → ℝ) (VHat : Matrix K K ℝ) :
    printedWaldStat n R r βHat VHat =
      (R *ᵥ βHat - r) ⬝ᵥ (((R * VHat * Rᵀ) * ((1 / (n : ℝ)) • (1 : Matrix Q Q ℝ)))⁻¹ *ᵥ
        (R *ᵥ βHat - r)) := rfl

/-- Counterexample to `\eqref{eq_wald}` (`granger_generalized_least_squares2.tex`, line 237) and
the distributional / coincidence claims on lines 240 and 288--289:
on a $6$-observation, $3$-parameter, $2$-restriction full-rank Gaussian linear model
$Y = X \beta + \sigma U$ ($U \sim \mathcal{N}(0, I_6)$, $\sigma = 3$, $R \beta = 0$, $N - p = 3$),
with plug-in covariance $\hat{V} = \frac{\mathrm{RSS}}{N - p} (X^\top X)^{-1}$:
1. The printed statistic `printedWaldStat 6 R 0 βHat VHat` equals $12 \cdot F(X, R, 0, Y)$, and
   the unscaled Wald statistic `linearWaldStat R 0 βHat VHat` equals $2 \cdot F(X, R, 0, Y)$.
2. Neither `printedWaldStat 6 R 0 βHat VHat` (mean $36 \neq 3$) nor `linearWaldStat R 0 βHat VHat`
   (mean $6 \neq 3$) follows `fisherSnedecorMeasure 2 3`, whereas `linearWaldStat R 0 βHat VHat / 2`
   follows `fisherSnedecorMeasure 2 3`. -/
theorem erratum_wald_stat_disproof :
    let X : Matrix (Fin 6) (Fin 3) ℝ := Matrix.of fun i j ↦
      (if i.val = 0 then ![1, 0, 0]
       else if i.val = 1 then ![0, 1, 0]
       else if i.val = 2 ∨ i.val = 3 then ![0, 0, 1]
       else ![0, 0, 0]) j
    let R : Matrix (Fin 2) (Fin 3) ℝ :=
      Matrix.of fun q k ↦ if (q : ℕ) = (k : ℕ) then 1 else 0
    let P₆ := stdGaussian (EuclideanSpace ℝ (Fin 6))
    let β₀ : Fin 3 → ℝ := ![0, 0, 1]
    let Y : EuclideanSpace ℝ (Fin 6) → Fin 6 → ℝ :=
      fun u ↦ (X.toEuclideanLin (WithLp.toLp 2 β₀) + (3 : ℝ) • u).ofLp
    let βHat : EuclideanSpace ℝ (Fin 6) → Fin 3 → ℝ := fun u ↦ multipleOlsEstimate X (Y u)
    let VHat : EuclideanSpace ℝ (Fin 6) → Matrix (Fin 3) (Fin 3) ℝ := fun u ↦
      (olsObjective X (Y u) (βHat u) / (6 - 3 : ℝ)) • (gramMatrix X)⁻¹
    Function.Injective X.mulVec ∧
      Function.Injective Rᵀ.mulVec ∧
      R *ᵥ β₀ = 0 ∧
      (∀ u, printedWaldStat 6 R 0 (βHat u) (VHat u) = 6 * linearWaldStat R 0 (βHat u) (VHat u)) ∧
      (∀ u, olsObjective X (Y u) (βHat u) ≠ 0 →
        linearWaldStat R 0 (βHat u) (VHat u) = 2 * linearFStat X R 0 (Y u) ∧
          printedWaldStat 6 R 0 (βHat u) (VHat u) = 12 * linearFStat X R 0 (Y u)) ∧
      HasLaw (fun u ↦ linearFStat X R 0 (Y u)) (fisherSnedecorMeasure 2 3) P₆ ∧
      ¬ HasLaw (fun u ↦ linearWaldStat R 0 (βHat u) (VHat u)) (fisherSnedecorMeasure 2 3) P₆ ∧
      ¬ HasLaw (fun u ↦ printedWaldStat 6 R 0 (βHat u) (VHat u))
        (fisherSnedecorMeasure 2 3) P₆ := by
  intro X R P₆ β₀ Y βHat VHat
  have hgram : gramMatrix X = Matrix.diagonal ![1, 1, 2] := by
    ext i j
    (fin_cases i <;> fin_cases j <;> simp [gramMatrix_apply, X, Fin.sum_univ_six])
    norm_num
  have hX_unit : IsUnit (gramMatrix X).det := by
    rw [hgram, Matrix.det_diagonal, Fin.prod_univ_three, isUnit_iff_ne_zero]
    norm_num
  have hX_inj : Function.Injective X.mulVec :=
    (isUnit_det_gramMatrix_iff_injective X).mp hX_unit
  have hR_inj : Function.Injective Rᵀ.mulVec := fun u v huv ↦ by
    ext q
    fin_cases q
    · simpa [R, Matrix.mulVec, dotProduct] using congrFun huv 0
    · simpa [R, Matrix.mulVec, dotProduct] using congrFun huv 1
  have hRβ : R *ᵥ β₀ = 0 := by
    ext q
    fin_cases q <;> simp [R, β₀, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
  have hprinted_eq : ∀ u,
      printedWaldStat 6 R 0 (βHat u) (VHat u) = 6 * linearWaldStat R 0 (βHat u) (VHat u) := by
    intro u
    rw [printedWaldStat_def, linearWaldStat_def, Nat.cast_ofNat]
    set M : Matrix (Fin 2) (Fin 2) ℝ := R * VHat u * Rᵀ
    have hM_mul : M * ((1 / (6 : ℝ)) • (1 : Matrix (Fin 2) (Fin 2) ℝ)) = (1 / (6 : ℝ)) • M := by
      rw [Matrix.mul_smul, Matrix.mul_one]
    have hM_inv : ((1 / (6 : ℝ)) • M)⁻¹ = (6 : ℝ) • M⁻¹ := by
      by_cases hMu : IsUnit M.det
      · refine Matrix.inv_eq_left_inv ?_
        rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, show (6 : ℝ) * (1 / 6) = 1 by norm_num,
          one_smul, Matrix.nonsing_inv_mul _ hMu]
      · have hzero : ((1 / (6 : ℝ)) • M).det = 0 := by
          rw [Matrix.det_smul, Fintype.card_fin]
          have hMd : M.det = 0 := by
            by_contra hne
            exact hMu (isUnit_iff_ne_zero.mpr hne)
          simp [hMd]
        have hnot : ¬ IsUnit ((1 / (6 : ℝ)) • M).det := by
          rw [isUnit_iff_ne_zero]
          exact not_not.mpr hzero
        rw [Matrix.inv_def, Ring.inverse_non_unit _ hnot, zero_smul, Matrix.inv_def,
          Ring.inverse_non_unit _ hMu, zero_smul, smul_zero]
    rw [hM_mul, hM_inv, Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul]
  have hratio : ∀ u, olsObjective X (Y u) (βHat u) ≠ 0 →
      linearWaldStat R 0 (βHat u) (VHat u) = 2 * linearFStat X R 0 (Y u) ∧
        printedWaldStat 6 R 0 (βHat u) (VHat u) = 12 * linearFStat X R 0 (Y u) := by
    intro u hRSS
    have hVHat_eq : VHat u =
        (olsObjective X (Y u) (multipleOlsEstimate X (Y u)) /
          (Fintype.card (Fin 6) - Fintype.card (Fin 3) : ℝ)) • (gramMatrix X)⁻¹ := by
      dsimp only [VHat, βHat]
      rw [Fintype.card_fin, Fintype.card_fin]
      norm_num
    have hFW := linearFStat_eq_div_card_linearWaldStat (X := X) (R := R) 0 (Y u)
      (by decide : 0 < Fintype.card (Fin 2))
      (by decide : Fintype.card (Fin 3) < Fintype.card (Fin 6))
      hRSS hX_unit hR_inj hVHat_eq
    simp only [Fintype.card_fin] at hFW
    have hW : linearWaldStat R 0 (βHat u) (VHat u) = 2 * linearFStat X R 0 (Y u) := by linarith
    refine ⟨hW, ?_⟩
    rw [hprinted_eq u, hW]
    ring
  have hU : HasLaw (id : EuclideanSpace ℝ (Fin 6) → EuclideanSpace ℝ (Fin 6)) P₆ P₆ :=
    ⟨aemeasurable_id, Measure.map_id⟩
  have hlawF : HasLaw (fun u ↦ linearFStat X R 0 (Y u)) (fisherSnedecorMeasure 2 3) P₆ := by
    convert hasLaw_linearFStat_fisherSnedecor X R β₀ (3 : ℝ) Y (fun _ ↦ rfl) hU
      (by norm_num) hRβ (by decide) (by decide) hX_inj hR_inj using 2 <;> norm_num
  have hRSS_ae : ∀ᵐ u ∂P₆, olsObjective X (Y u) (βHat u) ≠ 0 := by
    have hpos_ae : ∀ᵐ x : ℝ ∂fisherSnedecorMeasure 2 3, (0 : ℝ) < x :=
      ae_mem_Ioi_fisherSnedecorMeasure 2 3
    have hF_pos : ∀ᵐ u ∂P₆, 0 < linearFStat X R 0 (Y u) :=
      (hlawF.ae_iff (measurable_const.lt measurable_id)).mpr hpos_ae
    filter_upwards [hF_pos] with u hu h0
    rw [linearFStat_apply, h0, zero_div, div_zero] at hu
    exact lt_irrefl 0 hu
  have hmeanF : ∫ u, linearFStat X R 0 (Y u) ∂P₆ = 3 := by
    rw [hlawF.integral_eq, integral_id_fisherSnedecorMeasure (by norm_num) (by norm_num)]
    norm_num
  have hW_ae : (fun u ↦ linearWaldStat R 0 (βHat u) (VHat u)) =ᵐ[P₆]
      fun u ↦ 2 * linearFStat X R 0 (Y u) := by
    filter_upwards [hRSS_ae] with u hu
    exact (hratio u hu).1
  have hP_ae : (fun u ↦ printedWaldStat 6 R 0 (βHat u) (VHat u)) =ᵐ[P₆]
      fun u ↦ 12 * linearFStat X R 0 (Y u) := by
    filter_upwards [hRSS_ae] with u hu
    exact (hratio u hu).2
  refine ⟨hX_inj, hR_inj, hRβ, hprinted_eq, hratio, hlawF, fun hbadW ↦ ?_, fun hbadP ↦ ?_⟩
  · have hmean1 : ∫ u, linearWaldStat R 0 (βHat u) (VHat u) ∂P₆ = 3 := by
      rw [hbadW.integral_eq, integral_id_fisherSnedecorMeasure (by norm_num) (by norm_num)]
      norm_num
    have hmean2 : ∫ u, linearWaldStat R 0 (βHat u) (VHat u) ∂P₆ = 2 * 3 := by
      rw [integral_congr_ae hW_ae, integral_const_mul, hmeanF]
    linarith
  · have hmean1 : ∫ u, printedWaldStat 6 R 0 (βHat u) (VHat u) ∂P₆ = 3 := by
      rw [hbadP.integral_eq, integral_id_fisherSnedecorMeasure (by norm_num) (by norm_num)]
      norm_num
    have hmean2 : ∫ u, printedWaldStat 6 R 0 (βHat u) (VHat u) ∂P₆ = 12 * 3 := by
      rw [integral_congr_ae hP_ae, integral_const_mul, hmeanF]
    linarith

end ErratumWaldStat

/-! ### Erratum 4: Window Divisor `1 / τ` and Break Distance `argmin`
(`\eqref{def_windowed_sample}` & `\ref{proper_estimator}`) -/

section ErratumSlidingAutocovariance

/-- Printed known-mean windowed autocovariance from `\eqref{def_windowed_sample}` (line 403) and
the Observation (lines 447--452), where the $(\tau + 1)$-point sum $\sum_{k = 0}^\tau$ is
divided by $\tau$ rather than $\tau + 1$. -/
noncomputable def printedKnownMeanWindowedAutocov {Ω : Type*} [MeasurableSpace Ω]
    (X : ℤ → Ω → ℝ) (μ : Measure Ω) (τ : ℕ) (t t' : ℤ) (ω : Ω) : ℝ :=
  (τ : ℝ)⁻¹ * ∑ k : Fin (τ + 1),
    (X (t - (k : ℤ)) ω - ∫ ω', X (t - (k : ℤ)) ω' ∂μ) *
      (X (t' - (k : ℤ)) ω - ∫ ω', X (t' - (k : ℤ)) ω' ∂μ)

/-- Unfolding equation for `Papers.arxiv_2301_03085.printedKnownMeanWindowedAutocov`. -/
lemma printedKnownMeanWindowedAutocov_def {Ω : Type*} [MeasurableSpace Ω]
    (X : ℤ → Ω → ℝ) (μ : Measure Ω) (τ : ℕ) (t t' : ℤ) (ω : Ω) :
    printedKnownMeanWindowedAutocov X μ τ t t' ω =
      (τ : ℝ)⁻¹ * ∑ k : Fin (τ + 1),
        (X (t - (k : ℤ)) ω - ∫ ω', X (t - (k : ℤ)) ω' ∂μ) *
          (X (t' - (k : ℤ)) ω - ∫ ω', X (t' - (k : ℤ)) ω' ∂μ) := rfl

/-- Counterexample to `\eqref{def_windowed_sample}` (line 403) and the Observation (lines 447--452):
replacing sample means by population expectations in the $1 / \tau$-normalized $(\tau + 1)$-point
sum does not produce an unbiased estimator; on the Rademacher structural-break process away from
boundaries ($\mathrm{Var}(X_t) = 1$), its expectation is $(\tau + 1)/\tau \neq 1$ for every
$\tau \ge 1$ (and $0 \neq 1$ for $\tau = 0$). -/
theorem erratum_known_mean_windowed_divisor_disproof
    (α δ : ℝ) (TB : ℤ) (τ : ℕ) (t : ℤ) (hτt : (τ : ℤ) ≤ t)
    (hdist : (τ : ℤ) ≤ |t - (TB + 1)|) :
    let μ := Measure.infinitePi (Function.const ℤ fairCoinMeasure)
    let X := structuralBreakProcess α δ TB rademacherCoordProcess
    cov[X t, X t; μ] = 1 ∧
      ∫ ω, printedKnownMeanWindowedAutocov X μ τ t t ω ∂μ ≠ cov[X t, X t; μ] := by
  intro μ X
  have hε := isWhiteNoise_rademacherCoordProcess
  have hLJS := isLocallyJointlyStationary_structuralBreakProcess α δ TB hε.isWeaklyStationary
    (Set.Ici 0)
  have hcov1 : cov[X t, X t; μ] = 1 := by
    rw [show X t = fun ω ↦ (α + δ * structuralBreakIndicator TB t) +
        rademacherCoordProcess t ω from rfl,
      covariance_const_add_left ((hε.memLp t).integrable one_le_two) _,
      covariance_const_add_right ((hε.memLp t).integrable one_le_two) _,
      covariance_self (hε.memLp t).aemeasurable, hε.variance_eq t]
  have hor := hLJS.integral_oracleWindowedAutocov (by omega) (by omega) hτt hτt
    (fun _ ↦ ⟨hdist, hdist⟩)
  rw [hcov1] at hor
  rcases Nat.eq_zero_or_pos τ with rfl | hτ
  · refine ⟨hcov1, fun heq ↦ ?_⟩
    simp only [printedKnownMeanWindowedAutocov, Nat.cast_zero, inv_zero, zero_mul,
      integral_zero, hcov1] at heq
    norm_num at heq
  · have hτ_ne : (τ : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hτ.ne'
    have hτ1_ne : (τ : ℝ) + 1 ≠ 0 := by positivity
    have hscale : (τ : ℝ) * ∫ ω, printedKnownMeanWindowedAutocov X μ τ t t ω ∂μ =
        ((τ : ℝ) + 1) * ∫ ω, oracleWindowedAutocov X μ τ t t ω ∂μ := by
      simp only [printedKnownMeanWindowedAutocov, oracleWindowedAutocov_apply]
      rw [integral_const_mul, integral_const_mul, ← mul_assoc, mul_inv_cancel₀ hτ_ne, one_mul,
        ← mul_assoc, mul_inv_cancel₀ hτ1_ne, one_mul]
    refine ⟨hcov1, fun heq ↦ ?_⟩
    rw [heq, hcov1, hor, mul_one, mul_one] at hscale
    linarith

/-- Counterexample to the `\mathrm{argmin}` break-distance formula in Property
`\ref{proper_estimator}` (`granger_generalized_least_squares2.tex`, line 418):
with strictly increasing positive break points $t_1 = 2 < t_2 = 4$ and evaluation points $t = t' =
4$, the unique $1$-based minimizer index $\mathrm{argmin}_{m \in \{1, 2\}} |t - t_m|$ is
$m = 2$, whereas the minimum boundary distance is $|4 - 4| = 0 \neq 2$, and taking window radius
$\tau = 2$ includes $t - 2 = 2 < 4 = t_2$ across the break point $t_2$. -/
theorem erratum_break_argmin_vs_min_disproof :
    let b : Fin 2 → ℤ := ![2, 4]
    let t : ℤ := 4
    let mStar : Fin 2 := ⟨1, by decide⟩
    StrictMono b ∧
      (∀ m : Fin 2, 0 < b m) ∧
      (∀ m : Fin 2, m ≠ mStar → |t - b mStar| < |t - b m|) ∧
      |t - b mStar| ≠ (mStar.val + 1 : ℤ) ∧
      breakMinDist (by decide : 0 < 2) b t t = 0 ∧
      ¬ ((mStar.val + 1 : ℤ) ≤ |t - b mStar|) := by
  intro b t mStar
  refine ⟨fun i j hij ↦ by fin_cases i <;> fin_cases j <;> simp_all [b],
    fun m ↦ by fin_cases m <;> simp [b],
    fun m hm ↦ by
      fin_cases m
      · simp [b, t, mStar]
      · exact absurd rfl hm,
    by simp [b, t, mStar],
    by
      rw [breakMinDist_def]
      decide,
    by simp [b, t, mStar]⟩

end ErratumSlidingAutocovariance

/-! ### Erratum 6: Finite-Sample $V$ vs Rescaled $N \cdot V$ in
$\sqrt{N}(\hat{\beta}_{\mathrm{GLS}} - \beta_0)$ (Line 221) -/

section ErratumSqrtNGLSCov

/-- Counterexample to line 221 (`granger_generalized_least_squares2.tex`, lines 218--221):
for every $N \ge 2$ on $\Omega = I_N$ and $X = \mathbf{1}_N \in \mathbb{R}^{\mathrm{Fin}\, N
\times \mathrm{Fin}\, 1}$, the finite-sample dispersion matrix is $V = (X^\top \Omega^{-1} X)^{-1}
= (N^{-1})$, so $\sqrt{N}(\hat{\beta}_{\mathrm{GLS}} - \beta_0)$ has exact distribution
$\mathcal{N}(0, N \cdot V) = \mathcal{N}(0, 1)$, and therefore cannot have distribution
$\mathcal{N}(0, V) = \mathcal{N}(0, N^{-1})$. -/
theorem erratum_sqrt_n_gls_cov_disproof {N : ℕ} (hN : 2 ≤ N) :
    let Ω : Matrix (Fin N) (Fin N) ℝ := 1
    let X : Matrix (Fin N) (Fin 1) ℝ := Matrix.of fun _ _ ↦ 1
    let β₀ : Fin 1 → ℝ := 0
    let P := multivariateGaussian (0 : EuclideanSpace ℝ (Fin N)) Ω
    let Y : EuclideanSpace ℝ (Fin N) → Fin N → ℝ := fun ε i ↦ (X *ᵥ β₀) i + ε.ofLp i
    Ω.PosDef ∧
      Function.Injective X.mulVec ∧
      glsDispersionMatrix Ω X = Matrix.of (fun _ _ ↦ (N : ℝ)⁻¹) ∧
      HasLaw (fun ε ↦ Real.sqrt (N : ℝ) •
          (WithLp.toLp 2 (glsEstimator Ω X (Y ε)) - WithLp.toLp 2 β₀))
        (multivariateGaussian 0 (1 : Matrix (Fin 1) (Fin 1) ℝ)) P ∧
      ¬ HasLaw (fun ε ↦ Real.sqrt (N : ℝ) •
          (WithLp.toLp 2 (glsEstimator Ω X (Y ε)) - WithLp.toLp 2 β₀))
        (multivariateGaussian 0 (glsDispersionMatrix Ω X)) P := by
  intro Ω X β₀ P Y
  have hΩ : Ω.PosDef := Matrix.PosDef.one
  have hX : Function.Injective X.mulVec := fun u v huv ↦ by
    ext j
    fin_cases j
    have h0 := congrFun huv ⟨0, by omega⟩
    simpa [X, Matrix.mulVec, dotProduct] using h0
  have hN_pos : (0 : ℝ) < (N : ℝ) := by positivity
  have hgram : glsGramMatrix Ω X = Matrix.of (fun _ _ ↦ (N : ℝ)) := by
    rw [glsGramMatrix_def]
    ext i j
    fin_cases i
    fin_cases j
    simp [Ω, X, Matrix.mul_apply]
  have hdisp : glsDispersionMatrix Ω X = Matrix.of (fun _ _ ↦ (N : ℝ)⁻¹) := by
    rw [glsDispersionMatrix_def, hgram]
    refine Matrix.inv_eq_left_inv ?_
    ext i j
    fin_cases i
    fin_cases j
    simp [Matrix.mul_apply, inv_mul_cancel₀ hN_pos.ne']
  have hε : HasLaw (id : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N))
      (multivariateGaussian 0 Ω) P := ⟨aemeasurable_id, Measure.map_id⟩
  have hlaw : HasLaw (fun ε ↦ Real.sqrt (N : ℝ) •
      (WithLp.toLp 2 (glsEstimator Ω X (Y ε)) - WithLp.toLp 2 β₀))
      (multivariateGaussian 0 (1 : Matrix (Fin 1) (Fin 1) ℝ)) P := by
    have hraw := (glsEstimator_gaussian_law Ω X β₀ Y id (fun _ _ ↦ rfl) hε hΩ hX).2
    rw [Fintype.card_fin] at hraw
    have hsmul : (N : ℝ) • glsDispersionMatrix Ω X = (1 : Matrix (Fin 1) (Fin 1) ℝ) := by
      rw [hdisp]
      ext i j
      fin_cases i
      fin_cases j
      simp [mul_inv_cancel₀ hN_pos.ne']
    rwa [hsmul] at hraw
  refine ⟨hΩ, hX, hdisp, hlaw, fun hbad ↦ ?_⟩
  have hmeas_eq :
      multivariateGaussian (0 : EuclideanSpace ℝ (Fin 1)) (1 : Matrix (Fin 1) (Fin 1) ℝ) =
        multivariateGaussian 0 (glsDispersionMatrix Ω X) :=
    hlaw.map_eq.symm.trans hbad.map_eq
  have hv1 :
      Var[fun x : EuclideanSpace ℝ (Fin 1) ↦ x.ofLp 0;
        multivariateGaussian 0 (1 : Matrix (Fin 1) (Fin 1) ℝ)] = 1 :=
    variance_eval_multivariateGaussian (Matrix.PosSemidef.one (R := ℝ) (n := Fin 1)) 0
  have hv2 :
      Var[fun x : EuclideanSpace ℝ (Fin 1) ↦ x.ofLp 0;
        multivariateGaussian 0 (glsDispersionMatrix Ω X)] = (N : ℝ)⁻¹ := by
    rw [variance_eval_multivariateGaussian (posDef_glsDispersionMatrix hΩ hX).posSemidef 0, hdisp]
    rfl
  rw [hmeas_eq, hv2] at hv1
  have hN_real : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  have hinv_lt : (N : ℝ)⁻¹ < 1 := inv_lt_one_of_one_lt₀ (by linarith)
  linarith

end ErratumSqrtNGLSCov

/-! ### Erratum 7: Singularity of the Printed $2p \times 2p$ Diagonal Restriction Matrix
(Lines 260--267) -/

section ErratumPrintedRestrictionMatrix

/-- Printed $2p \times 2p$ diagonal restriction matrix $R = \mathrm{diag}(0_p, I_p)$ from
`granger_generalized_least_squares2.tex` (lines 260--267), which pads with $p$ leading zero rows
and omits the intercept parameter. -/
def printedGrangerRestrictionMatrix (p : ℕ) : Matrix (Fin (p + p)) (Fin (p + p)) ℝ :=
  Matrix.diagonal fun i ↦ if i.val < p then 0 else 1

/-- Unfolding equation for `Papers.arxiv_2301_03085.printedGrangerRestrictionMatrix`. -/
lemma printedGrangerRestrictionMatrix_def (p : ℕ) :
    printedGrangerRestrictionMatrix p =
      Matrix.diagonal fun i : Fin (p + p) ↦ if i.val < p then 0 else 1 := rfl

/-- Entrywise evaluation of `Papers.arxiv_2301_03085.printedGrangerRestrictionMatrix`. -/
@[simp, grind =]
lemma printedGrangerRestrictionMatrix_apply (p : ℕ) (i j : Fin (p + p)) :
    printedGrangerRestrictionMatrix p i j =
      if i = j then (if i.val < p then 0 else 1) else 0 := by
  simp [printedGrangerRestrictionMatrix, Matrix.diagonal_apply]

/-- Counterexample to lines 260--267 and 288--289 (`granger_generalized_least_squares2.tex`):
for every lag $p \ge 1$ and every $2p \times 2p$ matrix $V$, the sandwiched matrix
$R V R^\top$ using $R = \mathrm{diag}(0_p, I_p)$ has an identically zero first row, hence
$\det(R V R^\top) = 0$ and $R V R^\top$ is never positive definite (so $(R V R^\top)^{-1}$ is
singular). -/
theorem erratum_printed_restriction_matrix_singular_disproof {p : ℕ} (hp : 0 < p)
    (V : Matrix (Fin (p + p)) (Fin (p + p)) ℝ) :
    (printedGrangerRestrictionMatrix p * V * (printedGrangerRestrictionMatrix p)ᵀ).det = 0 ∧
      ¬ (printedGrangerRestrictionMatrix p * V * (printedGrangerRestrictionMatrix p)ᵀ).PosDef := by
  have hrow : ∀ j : Fin (p + p),
      (printedGrangerRestrictionMatrix p * V *
        (printedGrangerRestrictionMatrix p)ᵀ) ⟨0, by omega⟩ j = 0 := fun j ↦ by
    simp [Matrix.mul_apply, printedGrangerRestrictionMatrix_apply, hp]
  have hdet :
      (printedGrangerRestrictionMatrix p * V * (printedGrangerRestrictionMatrix p)ᵀ).det = 0 :=
    Matrix.det_eq_zero_of_row_eq_zero ⟨0, by omega⟩ hrow
  exact ⟨hdet, fun hpd ↦ absurd hdet hpd.det_pos.ne'⟩

end ErratumPrintedRestrictionMatrix

/-! ### Erratum 8: Singularity of Unregularized Sliding Autocovariance Matrices for $\tau =
  N / 3, N / 5$ -/

section ErratumSlidingCovWindow

/-- Counterexample to unregularized inversion of $\Omega_\tau$ in `Method \ref{meth_gls_granger}`
Step 3 (`granger_generalized_least_squares2.tex`, lines 519--522) for the paper's window choices
$\tau = N / 3$ (line 487) and $\tau = N / 5$ (line 639): whenever $N \ge 1$, both $N / 3 < N$ and
$N / 5 < N$, so both `slidingAutocovMatrix x (N / 3) N` and the Step 2 residual matrix
`glsGrangerSlidingCov x y p (N / 5) t₀ N` have determinant $0$ and fail to be positive definite. -/
theorem erratum_sliding_cov_singular_of_lt_disproof
    (x y : ℤ → ℝ) (p : ℕ) (t₀ : ℤ) {N : ℕ} (hN : 0 < N) :
    (slidingAutocovMatrix x (N / 3) N).det = 0 ∧
      ¬ (slidingAutocovMatrix x (N / 3) N).PosDef ∧
      (glsGrangerSlidingCov x y p (N / 5) t₀ N).det = 0 ∧
      ¬ (glsGrangerSlidingCov x y p (N / 5) t₀ N).PosDef := by
  refine ⟨det_slidingAutocovMatrix_eq_zero_of_lt x (by omega),
    not_posDef_slidingAutocovMatrix_of_lt x (by omega), ?_, ?_⟩
  · rw [glsGrangerSlidingCov_def]
    exact det_slidingAutocovMatrix_eq_zero_of_lt _ (by omega)
  · rw [glsGrangerSlidingCov_def]
    exact not_posDef_slidingAutocovMatrix_of_lt _ (by omega)

end ErratumSlidingCovWindow

end Papers.arxiv_2301_03085
