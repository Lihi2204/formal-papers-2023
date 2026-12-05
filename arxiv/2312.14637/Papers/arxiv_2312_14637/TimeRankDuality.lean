module
/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
John Fry, Tom Brighton, and Silvio Fanzon, "Faster identification of faster Formula 1 drivers
via time-rank duality", arXiv:2312.14637 (v1), https://arxiv.org/abs/2312.14637 (Economics
Letters, 237, 111671, 2024, https://doi.org/10.1016/j.econlet.2024.111671). Original paper
copyright (c) 2023-2024 John Fry, Tom Brighton, and Silvio Fanzon, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is
implied. See README.md. -/

public import Papers.arxiv_2312_14637.ExponentialRace
public import Papers.arxiv_2312_14637.RankRegression

/-!
# Time-Rank Duality and Driver-Effect Distillation in Formula 1

This module formalizes the time-rank duality synthesis across Sections 2, 3, 5, 6, and the
Appendix of John Fry, Tom Brighton, and Silvio Fanzon, *Faster identification of faster Formula 1
drivers via time-rank duality* (`arXiv:2312.14637`).

In the probabilistic finishing-time model (Section 2, Proposition 1 and Appendix, Proposition 2),
car finishing times $T_1, \dots, T_n$ are independent exponential or rate-parameterized Weibull
random variables with rate parameters $\lambda_1, \dots, \lambda_n > 0$ (and common shape $k > 0$),
yielding the exact closed-form race-winning probabilities
$$p_j = \Pr(\text{Car } j \text{ wins}) = \frac{\lambda_j}{\sum_{i=1}^n \lambda_i}.$$
In the econometric rank regression model (Section 3, Equations (2)–(4)), car $j$'s final rank
$r_j \sim N(\mu_j, \sigma^2)$ yields the continuity-corrected race-winning probability
$$p_j = \Pr(r_j \le 1.5) = \Phi\!\left(\frac{1.5 - \mu_j}{\sigma}\right).$$

Equating the race-winning probabilities of the two models establishes a bidirectional duality
between finishing-time rate parameterizations and homoscedastic Gaussian rank regression
parameterizations:
1. **Time-to-rank duality**: Every positive rate profile $\lambda : \iota \to (0, \infty)$ on a grid
   of $n \ge 3$ cars uniquely determines a homoscedastic Gaussian rank parameterization
   $(\mu_i(\lambda), \sigma(\lambda)) =
   (\text{dualRankMean}(\lambda)_i, \text{dualRankStd}(\lambda))$
   that is invariant under positive rescaling of $\lambda$, satisfies the total rank-sum constraint
   $\sum_{i=1}^n \mu_i(\lambda) = \frac{n(n+1)}{2}$, and matches the Weibull and exponential
   race-winning probabilities
   $\Pr(r_j \le 1.5) = \Pr(\forall i, T_j \le T_i) = \lambda_j / \sum_i \lambda_i$.
2. **Rank-to-time duality**: Conversely, any Gaussian rank parameterization $(\mu, \sigma)$ and
   total rate scale $c > 0$ determine a positive finishing-time rate parameterization
   $\lambda_i = c \Phi((1.5 - \mu_i) / \sigma_i)$ (`dualTimeRate c μ σ`) whose Weibull and
   exponential race-winning probabilities recover the normalized Gaussian rank win probabilities,
   and invert `dualRankMean`/`dualRankStd` exactly.
3. **Driver-effect distillation**: Under time-rank duality, faster finishing-time rates strictly
   improve (decrease) expected finishing ranks
   ($\hat{\mu}_i < \hat{\mu}_j \iff \lambda_j < \lambda_i$), and the Section 5 teammate
   out-performance threshold $\hat{\mu}_j - \hat{\mu}_i > 1.013$ (Equation (5))
   translates directly into a normal-quantile separation of normalized finishing-time rates.

## Main declarations

* `Papers.arxiv_2312_14637.dualRankStd`, `Papers.arxiv_2312_14637.dualRankMean`: the implied
  homoscedastic Gaussian rank standard deviation $\sigma(\lambda)$ and expected ranks
  $\mu_i(\lambda)$ dual to a finishing-time rate vector $\lambda$.
* `Papers.arxiv_2312_14637.dualRankStd_const_mul`,
  `Papers.arxiv_2312_14637.dualRankMean_const_mul`: scale invariance of the dual rank parameters
  under nonzero rescaling of finishing-time rates.
* `Papers.arxiv_2312_14637.dualRankStd_pos`, `Papers.arxiv_2312_14637.sum_dualRankMean_eq`,
  `Papers.arxiv_2312_14637.rankWinProb_dualRankMean`,
  `Papers.arxiv_2312_14637.eq_dualRankMean_and_std_iff`: positivity, rank-sum conservation,
  win-probability preservation, and uniqueness characterization of the dual rank parameters for
  $n \ge 3$ cars.
* `Papers.arxiv_2312_14637.measureReal_rank_eq_measureReal_forall_le_rateWeibullMeasure`,
  `Papers.arxiv_2312_14637.measureReal_rank_eq_measureReal_forall_le_expMeasure`,
  `Papers.arxiv_2312_14637.cdf_gaussianReal_dualRankMean_eq_rateWeibullRaceMeasure`:
  measure-theoretic time-rank duality equating $\Pr(r_j \le 1.5)$ in the dual Gaussian rank model
  with $\Pr(\forall i, T_j \le T_i)$ in the Weibull and exponential finishing-time models.
* `Papers.arxiv_2312_14637.dualTimeRate`: the finishing-time rate parameterization
  $\lambda_i = c \Phi((1.5 - \mu_i) / \sigma_i)$ dual to Gaussian rank parameters $(\mu, \sigma)$ at
  total rate scale $c$.
* `Papers.arxiv_2312_14637.measureReal_forall_le_rateWeibullMeasure_dualTimeRate`,
  `Papers.arxiv_2312_14637.measureReal_forall_le_expMeasure_dualTimeRate`: in a Weibull or
  exponential race with rates `dualTimeRate c μ σ`, car $j$'s win probability equals the normalized
  Gaussian rank win probability.
* `Papers.arxiv_2312_14637.dualTimeRate_sum_dualRankMean`,
  `Papers.arxiv_2312_14637.dualRankStd_dualTimeRate_dualRankMean`,
  `Papers.arxiv_2312_14637.dualRankMean_dualTimeRate_dualRankMean`,
  `Papers.arxiv_2312_14637.dualRankStd_dualTimeRate`,
  `Papers.arxiv_2312_14637.dualRankMean_dualTimeRate`: round-trip inversion theorems between
  time-rate and Gaussian rank parameterizations.
* `Papers.arxiv_2312_14637.dualRankMean_sub_dualRankMean`,
  `Papers.arxiv_2312_14637.dualRankMean_lt_dualRankMean_iff`,
  `Papers.arxiv_2312_14637.dualRankMean_eq_dualRankMean_iff`,
  `Papers.arxiv_2312_14637.secondDriverCIMax_lt_dualRankMean_sub_iff`: Section 5 teammate rank
  differentials and driver-effect distillation criteria in terms of finishing-time rates.

## Source correspondence

* Abstract (line 52), Section 1 (lines 80–84), Section 2 Proposition 1(iii) (lines 103–106),
  Section 3 Equations (2)–(4) (lines 180–193), and Appendix Proposition 2(iii) (lines 309–313):
  `dualRankStd`, `dualRankMean`, `dualRankStd_pos`, `sum_dualRankMean_eq`,
  `rankWinProb_dualRankMean`, `eq_dualRankMean_and_std_iff`,
  `measureReal_rank_eq_measureReal_forall_le_rateWeibullMeasure`,
  `measureReal_rank_eq_measureReal_forall_le_expMeasure`,
  `cdf_gaussianReal_dualRankMean_eq_rateWeibullRaceMeasure`.
* Section 1 (lines 83–84), Section 3 (lines 180–183), and Section 6 (lines 295): `dualTimeRate`,
  `measureReal_forall_le_rateWeibullMeasure_dualTimeRate`,
  `measureReal_forall_le_expMeasure_dualTimeRate`, `dualTimeRate_sum_dualRankMean`,
  `dualRankStd_dualTimeRate_dualRankMean`, `dualRankMean_dualTimeRate_dualRankMean`.
* Section 5 Equation (5) (lines 282–290): `dualRankMean_sub_dualRankMean`,
  `dualRankMean_lt_dualRankMean_iff`, `dualRankMean_eq_dualRankMean_iff`,
  `secondDriverCIMax_lt_dualRankMean_sub_iff`.
-/

public section

open MeasureTheory ProbabilityTheory Set
open scoped NNReal

namespace Papers.arxiv_2312_14637

/-! ### Normalized Finishing-Time Rate Probabilities and Exponential Race Win Probability -/

section NormalizedRates

variable {ι : Type*} [Fintype ι]

private lemma div_sum_pos {lam : ι → ℝ} (hlam : ∀ i, 0 < lam i) (i : ι) :
    0 < lam i / ∑ j, lam j := by
  have : Nonempty ι := ⟨i⟩
  exact div_pos (hlam i) (Finset.sum_pos (fun j _ ↦ hlam j) Finset.univ_nonempty)

private lemma sum_div_sum_eq_one [Nonempty ι] {lam : ι → ℝ} (hlam : ∀ i, 0 < lam i) :
    (∑ i, lam i / ∑ j, lam j) = 1 := by
  have hsum : 0 < ∑ j, lam j := Finset.sum_pos (fun j _ ↦ hlam j) Finset.univ_nonempty
  rw [← Finset.sum_div, div_self hsum.ne']

private lemma div_sum_const_mul {c : ℝ} (hc : c ≠ 0) (lam : ι → ℝ) (i : ι) :
    (c * lam i) / (∑ j, c * lam j) = lam i / ∑ j, lam j := by
  rw [← Finset.mul_sum, mul_div_mul_left (lam i) (∑ j, lam j) hc]

end NormalizedRates

/-! ### Time-to-Rank Duality (Sections 2–3, Equations (2)–(4)) -/

/-- The homoscedastic Gaussian rank standard deviation $\sigma(\lambda)$ dual to a finishing-time
rate vector $\lambda : \iota \to \mathbb{R}$, obtained by substituting the exponential/Weibull
race-winning probabilities $p_i = \lambda_i / \sum_j \lambda_j$ into Equation (4):
$$\sigma(\lambda) =
  \frac{n - \frac{n^2}{2}}{
    \sum_{i=1}^n \Phi^{-1}\!\left(\frac{\lambda_i}{\sum_j \lambda_j}\right)}.$$ -/
noncomputable def dualRankStd {ι : Type*} [Fintype ι] (lam : ι → ℝ) : ℝ :=
  impliedRankStd (fun i ↦ lam i / ∑ j, lam j)

/-- Defining equation for `Papers.arxiv_2312_14637.dualRankStd` in terms of `impliedRankStd`. -/
theorem dualRankStd_def {ι : Type*} [Fintype ι] (lam : ι → ℝ) :
    dualRankStd lam = impliedRankStd (fun i ↦ lam i / ∑ j, lam j) := (rfl)

/-- Explicit formula for `Papers.arxiv_2312_14637.dualRankStd` in terms of the grid size and
standard normal quantiles of the normalized rate shares. -/
theorem dualRankStd_eq {ι : Type*} [Fintype ι] (lam : ι → ℝ) :
    dualRankStd lam =
      ((Fintype.card ι : ℝ) - (Fintype.card ι : ℝ) ^ 2 / 2) /
        ∑ i, (gaussianReal 0 1).quantile (lam i / ∑ j, lam j) := by
  rw [dualRankStd_def, impliedRankStd_def]

/-- The expected Gaussian rank $\mu_i(\lambda)$ of car $i$ dual to a finishing-time rate vector
$\lambda : \iota \to \mathbb{R}$, obtained by substituting the exponential/Weibull race-winning
probabilities $p_j = \lambda_j / \sum_m \lambda_m$ into Equations (3)–(4):
$$\mu_i(\lambda) =
  1.5 - \sigma(\lambda)\,\Phi^{-1}\!\left(\frac{\lambda_i}{\sum_m \lambda_m}\right).$$ -/
noncomputable def dualRankMean {ι : Type*} [Fintype ι] (lam : ι → ℝ) (i : ι) : ℝ :=
  impliedRankMean (fun j ↦ lam j / ∑ m, lam m) i

/-- Defining equation for `Papers.arxiv_2312_14637.dualRankMean` in terms of `impliedRankMean`. -/
theorem dualRankMean_def {ι : Type*} [Fintype ι] (lam : ι → ℝ) (i : ι) :
    dualRankMean lam i = impliedRankMean (fun j ↦ lam j / ∑ m, lam m) i := (rfl)

/-- Explicit formula for `Papers.arxiv_2312_14637.dualRankMean` in terms of `dualRankStd` and the
standard normal quantile of car $i$'s rate share. -/
theorem dualRankMean_eq {ι : Type*} [Fintype ι] (lam : ι → ℝ) (i : ι) :
    dualRankMean lam i =
      3 / 2 - dualRankStd lam * (gaussianReal 0 1).quantile (lam i / ∑ m, lam m) := by
  rw [dualRankMean_def, impliedRankMean_eq, dualRankStd_def]

/-- Scale invariance of `dualRankStd`: rescaling the finishing-time rate vector $\lambda$ by any
nonzero constant $c \ne 0$ leaves the dual Gaussian rank standard deviation unchanged. -/
theorem dualRankStd_const_mul {ι : Type*} [Fintype ι] {c : ℝ} (hc : c ≠ 0) (lam : ι → ℝ) :
    dualRankStd (fun i ↦ c * lam i) = dualRankStd lam := by
  simp only [dualRankStd_def, div_sum_const_mul hc]

/-- Scale invariance of `dualRankMean`: rescaling the finishing-time rate vector $\lambda$ by any
nonzero constant $c \ne 0$ leaves the dual expected rank of every car unchanged. -/
theorem dualRankMean_const_mul {ι : Type*} [Fintype ι] {c : ℝ} (hc : c ≠ 0) (lam : ι → ℝ)
    (i : ι) :
    dualRankMean (fun j ↦ c * lam j) i = dualRankMean lam i := by
  simp only [dualRankMean_def, div_sum_const_mul hc]

/-- For a race with $n \ge 3$ cars and strictly positive finishing-time rates $\lambda_i > 0$,
the dual Gaussian rank standard deviation `dualRankStd lam` is strictly positive. -/
theorem dualRankStd_pos {ι : Type*} [Fintype ι] (hcard : 3 ≤ Fintype.card ι)
    {lam : ι → ℝ} (hlam : ∀ i, 0 < lam i) :
    0 < dualRankStd lam := by
  have : Nonempty ι := Fintype.card_pos_iff.mp (by omega)
  exact impliedRankStd_pos hcard (div_sum_pos hlam) (sum_div_sum_eq_one hlam)

/-- For a race with $n \ge 3$ cars and strictly positive finishing-time rates $\lambda_i > 0$,
the dual expected ranks `dualRankMean lam i` sum to the total rank sum $\frac{n(n+1)}{2}$
(Section 3, Equation (4)). -/
theorem sum_dualRankMean_eq {ι : Type*} [Fintype ι] (hcard : 3 ≤ Fintype.card ι)
    {lam : ι → ℝ} (hlam : ∀ i, 0 < lam i) :
    ∑ i, dualRankMean lam i = (Fintype.card ι : ℝ) * ((Fintype.card ι : ℝ) + 1) / 2 := by
  have : Nonempty ι := Fintype.card_pos_iff.mp (by omega)
  exact sum_impliedRankMean_eq_of_simplex hcard (div_sum_pos hlam) (sum_div_sum_eq_one hlam)

/-- Exact win-probability duality (Sections 2–3, Proposition 1(iii) and Equations (2)–(4)):
for $n \ge 3$ cars and strictly positive finishing-time rates $\lambda_i > 0$, the Gaussian rank
win probability $\Phi((1.5 - \mu_j(\lambda)) / \sigma(\lambda))$ of car $j$ under the dual rank
parameters equals the finishing-time race-winning probability $\lambda_j / \sum_i \lambda_i$. -/
@[simp]
theorem rankWinProb_dualRankMean {ι : Type*} [Fintype ι] (hcard : 3 ≤ Fintype.card ι)
    {lam : ι → ℝ} (hlam : ∀ i, 0 < lam i) (j : ι) :
    rankWinProb (dualRankMean lam j) (dualRankStd lam) = lam j / ∑ i, lam i := by
  have : Nonempty ι := ⟨j⟩
  exact rankWinProb_impliedRankMean hcard (div_sum_pos hlam) (sum_div_sum_eq_one hlam) j

/-- Uniqueness of the dual Gaussian rank parameters (Sections 2–3, Equations (2)–(4)):
for $n \ge 3$ cars and strictly positive finishing-time rates $\lambda_i > 0$, a homoscedastic
Gaussian rank parameter pair $(\mu, \sigma)$ with $\sigma \ne 0$ matches the time-model win
probabilities $\lambda_j / \sum_i \lambda_i$ for all cars $j$ and satisfies the total rank-sum
constraint $\sum_{i=1}^n \mu_i = \frac{n(n+1)}{2}$ if and only if
$\mu = \text{dualRankMean}(\lambda)$ and $\sigma = \text{dualRankStd}(\lambda)$. -/
theorem eq_dualRankMean_and_std_iff {ι : Type*} [Fintype ι]
    (hcard : 3 ≤ Fintype.card ι) {lam : ι → ℝ} (hlam : ∀ i, 0 < lam i)
    {μ : ι → ℝ} {σ : ℝ} (hσ : σ ≠ 0) :
    (∀ j, rankWinProb (μ j) σ = lam j / ∑ i, lam i) ∧
        (∑ i, μ i = (Fintype.card ι : ℝ) * ((Fintype.card ι : ℝ) + 1) / 2) ↔
      (∀ i, μ i = dualRankMean lam i) ∧ σ = dualRankStd lam := by
  have : Nonempty ι := Fintype.card_pos_iff.mp (by omega)
  exact eq_impliedRankMean_and_std_iff hcard (div_sum_pos hlam) (sum_div_sum_eq_one hlam) hσ

/-- Measure-theoretic time-rank duality for Weibull races (combining Appendix Proposition 2(iii)
and Section 3 Equations (2)–(4)): if $n \ge 3$ cars have independent finishing times
$T_i \sim \mathrm{Weibull}(\lambda_i, k)$ with $\lambda_i > 0$ and $k > 0$, and $r_j$ is a final
rank random variable with the dual Gaussian law
$N(\mu_j(\lambda), \sigma(\lambda)^2)$, then the rank-model winning probability $\Pr(r_j \le 1.5)$
equals the time-model winning probability $\Pr(\forall i, T_j \le T_i)$. -/
theorem measureReal_rank_eq_measureReal_forall_le_rateWeibullMeasure
    {Ω Ω' ι : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω'] [Fintype ι]
    {P : Measure Ω} {P' : Measure Ω'} {T : ι → Ω → ℝ} {r : Ω' → ℝ} {lam : ι → ℝ} {k : ℝ}
    (hcard : 3 ≤ Fintype.card ι) (j : ι)
    (hindep : iIndepFun T P)
    (hlaw : ∀ i, HasLaw (T i) (rateWeibullMeasure (lam i) k) P)
    (hlam : ∀ i, 0 < lam i) (hk : 0 < k)
    (hr : HasLaw r (gaussianReal (dualRankMean lam j) ((dualRankStd lam) ^ 2).toNNReal) P') :
    P'.real {ω' | r ω' ≤ 3 / 2} = P.real {ω | ∀ i, T j ω ≤ T i ω} := by
  rw [measureReal_le_three_div_two_of_hasLaw_gaussianReal (dualRankStd_pos hcard hlam) hr,
    rankWinProb_dualRankMean hcard hlam j,
    measureReal_forall_le_rateWeibullMeasure j hindep hlaw hlam hk]

/-- Measure-theoretic time-rank duality for exponential races (combining Section 2
Proposition 1(iii) and Section 3 Equations (2)–(4)): if $n \ge 3$ cars have independent
exponentially distributed finishing times $T_i \sim \mathrm{Exp}(\lambda_i)$ with $\lambda_i > 0$,
and $r_j$ has the dual Gaussian law $N(\mu_j(\lambda), \sigma(\lambda)^2)$, then
$\Pr(r_j \le 1.5) = \Pr(\forall i, T_j \le T_i)$. -/
theorem measureReal_rank_eq_measureReal_forall_le_expMeasure
    {Ω Ω' ι : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω'] [Fintype ι]
    {P : Measure Ω} {P' : Measure Ω'} {T : ι → Ω → ℝ} {r : Ω' → ℝ} {lam : ι → ℝ}
    (hcard : 3 ≤ Fintype.card ι) (j : ι)
    (hindep : iIndepFun T P)
    (hlaw : ∀ i, HasLaw (T i) (expMeasure (lam i)) P)
    (hlam : ∀ i, 0 < lam i)
    (hr : HasLaw r (gaussianReal (dualRankMean lam j) ((dualRankStd lam) ^ 2).toNNReal) P') :
    P'.real {ω' | r ω' ≤ 3 / 2} = P.real {ω | ∀ i, T j ω ≤ T i ω} := by
  rw [measureReal_le_three_div_two_of_hasLaw_gaussianReal (dualRankStd_pos hcard hlam) hr,
    rankWinProb_dualRankMean hcard hlam j,
    measureReal_forall_le_expMeasure j hindep hlaw hlam]

/-- Concrete measure-theoretic time-rank duality on the canonical product race space
`rateWeibullRaceMeasure lam k` and the Gaussian measure
`gaussianReal (dualRankMean lam j) ((dualRankStd lam) ^ 2).toNNReal`: for $n \ge 3$ cars,
$\lambda_i > 0$, and $k > 0$, the cumulative distribution function of car $j$'s dual Gaussian rank
law at $3 / 2$ coincides with car $j$'s winning probability under the canonical product Weibull
race measure. -/
theorem cdf_gaussianReal_dualRankMean_eq_rateWeibullRaceMeasure
    {ι : Type*} [Fintype ι] {lam : ι → ℝ} {k : ℝ}
    (hcard : 3 ≤ Fintype.card ι) (hlam : ∀ i, 0 < lam i) (hk : 0 < k) (j : ι) :
    cdf (gaussianReal (dualRankMean lam j) ((dualRankStd lam) ^ 2).toNNReal) (3 / 2) =
      (rateWeibullRaceMeasure lam k).real {ω | ∀ i, ω j ≤ ω i} := by
  rw [cdf_gaussianReal_three_div_two (dualRankStd_pos hcard hlam),
    rankWinProb_dualRankMean hcard hlam j,
    measureReal_forall_le_rateWeibullRaceMeasure j hlam hk]

/-- Concrete measure-theoretic time-rank duality for the closed interval $(-\infty, 3/2]$ under
`gaussianReal` and the winning event under `rateWeibullRaceMeasure`. -/
theorem measureReal_Iic_gaussianReal_dualRankMean_eq_rateWeibullRaceMeasure
    {ι : Type*} [Fintype ι] {lam : ι → ℝ} {k : ℝ}
    (hcard : 3 ≤ Fintype.card ι) (hlam : ∀ i, 0 < lam i) (hk : 0 < k) (j : ι) :
    (gaussianReal (dualRankMean lam j) ((dualRankStd lam) ^ 2).toNNReal).real (Iic (3 / 2)) =
      (rateWeibullRaceMeasure lam k).real {ω | ∀ i, ω j ≤ ω i} := by
  rw [← cdf_eq_real, cdf_gaussianReal_dualRankMean_eq_rateWeibullRaceMeasure hcard hlam hk j]

/-! ### Rank-to-Time Duality and Round-Trip Inversion (Section 1, lines 83–84 & Section 3) -/

/-- The finishing-time rate parameterization
$$\lambda_i = c\,\Phi\!\left(\frac{1.5 - \mu_i}{\sigma_i}\right)$$
dual to a Gaussian rank model $r_i \sim N(\mu_i, \sigma_i^2)$ at total rate scale $c$
(Section 1, lines 83–84 and Section 3, Equation (2)). -/
noncomputable def dualTimeRate {ι : Type*} (c : ℝ) (μ σ : ι → ℝ) (i : ι) : ℝ :=
  c * rankWinProb (μ i) (σ i)

/-- Defining formula for `Papers.arxiv_2312_14637.dualTimeRate`. -/
theorem dualTimeRate_def {ι : Type*} (c : ℝ) (μ σ : ι → ℝ) (i : ι) :
    dualTimeRate c μ σ i = c * rankWinProb (μ i) (σ i) := (rfl)

/-- For any positive scale factor $c > 0$ and any Gaussian rank parameters $\mu, \sigma$, the dual
finishing-time rates `dualTimeRate c μ σ i` are strictly positive for all cars $i$. -/
theorem dualTimeRate_pos {ι : Type*} {c : ℝ} (hc : 0 < c) (μ σ : ι → ℝ) (i : ι) :
    0 < dualTimeRate c μ σ i :=
  mul_pos hc (rankWinProb_pos (μ i) (σ i))

/-- For any nonzero scale factor $c \ne 0$, the normalized rate share of car $j$ under
`dualTimeRate c μ σ` equals the normalized Gaussian rank win probability of car $j$. -/
theorem dualTimeRate_div_sum {ι : Type*} [Fintype ι] {c : ℝ} (hc : c ≠ 0)
    (μ σ : ι → ℝ) (j : ι) :
    dualTimeRate c μ σ j / ∑ i, dualTimeRate c μ σ i =
      rankWinProb (μ j) (σ j) / ∑ i, rankWinProb (μ i) (σ i) :=
  div_sum_const_mul hc (fun i ↦ rankWinProb (μ i) (σ i)) j

/-- Rank-to-time duality for Weibull races (Section 1, lines 83–84 and Section 3, line 182):
in an $n$-car Weibull race with rates $\lambda_i = \text{dualTimeRate}(c, \mu, \sigma)_i$ ($c > 0$,
$k > 0$), car $j$ wins with probability equal to its normalized Gaussian rank win probability. -/
theorem measureReal_forall_le_rateWeibullMeasure_dualTimeRate
    {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι] {P : Measure Ω}
    {T : ι → Ω → ℝ} {c k : ℝ} {μ σ : ι → ℝ} (j : ι)
    (hindep : iIndepFun T P)
    (hlaw : ∀ i, HasLaw (T i) (rateWeibullMeasure (dualTimeRate c μ σ i) k) P)
    (hc : 0 < c) (hk : 0 < k) :
    P.real {ω | ∀ i, T j ω ≤ T i ω} =
      rankWinProb (μ j) (σ j) / ∑ i, rankWinProb (μ i) (σ i) := by
  rw [measureReal_forall_le_rateWeibullMeasure j hindep hlaw (dualTimeRate_pos hc μ σ) hk,
    dualTimeRate_div_sum hc.ne' μ σ j]

/-- Rank-to-time duality for exponential races (Section 1, lines 83–84 and Section 3, line 182):
in an $n$-car exponential race with rates $\lambda_i = \text{dualTimeRate}(c, \mu, \sigma)_i$
($c > 0$), car $j$ wins with probability equal to its normalized Gaussian rank win probability. -/
theorem measureReal_forall_le_expMeasure_dualTimeRate
    {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι] {P : Measure Ω}
    {T : ι → Ω → ℝ} {c : ℝ} {μ σ : ι → ℝ} (j : ι)
    (hindep : iIndepFun T P)
    (hlaw : ∀ i, HasLaw (T i) (expMeasure (dualTimeRate c μ σ i)) P)
    (hc : 0 < c) :
    P.real {ω | ∀ i, T j ω ≤ T i ω} =
      rankWinProb (μ j) (σ j) / ∑ i, rankWinProb (μ i) (σ i) := by
  rw [measureReal_forall_le_expMeasure j hindep hlaw (dualTimeRate_pos hc μ σ),
    dualTimeRate_div_sum hc.ne' μ σ j]

/-- When the Gaussian rank win probabilities sum to $1$, an $n$-car Weibull race with rates
`dualTimeRate c μ σ` ($c > 0$, $k > 0$) has winning probability for car $j$ equal to
`rankWinProb (μ j) (σ j)`. -/
theorem measureReal_forall_le_rateWeibullMeasure_dualTimeRate_of_sum_eq_one
    {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι] {P : Measure Ω}
    {T : ι → Ω → ℝ} {c k : ℝ} {μ σ : ι → ℝ} (j : ι)
    (hindep : iIndepFun T P)
    (hlaw : ∀ i, HasLaw (T i) (rateWeibullMeasure (dualTimeRate c μ σ i) k) P)
    (hc : 0 < c) (hk : 0 < k)
    (hsum : ∑ i, rankWinProb (μ i) (σ i) = 1) :
    P.real {ω | ∀ i, T j ω ≤ T i ω} = rankWinProb (μ j) (σ j) := by
  rw [measureReal_forall_le_rateWeibullMeasure_dualTimeRate j hindep hlaw hc hk, hsum, div_one]

/-- Measure-theoretic rank-to-time duality for Weibull races: when the Gaussian rank win
probabilities sum to $1$, the winning probability $\Pr(\forall i, T_j \le T_i)$ in a Weibull race
with rates `dualTimeRate c μ σ` ($c > 0$, $k > 0$) coincides with $\Pr(r_j \le 1.5)$ for
$r_j \sim N(\mu_j, \sigma_j^2)$ ($\sigma_j > 0$). -/
theorem measureReal_forall_le_rateWeibullMeasure_dualTimeRate_eq_measureReal_rank
    {Ω Ω' ι : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω'] [Fintype ι]
    {P : Measure Ω} {P' : Measure Ω'} {T : ι → Ω → ℝ} {r : Ω' → ℝ}
    {c k : ℝ} {μ σ : ι → ℝ} (j : ι)
    (hindep : iIndepFun T P)
    (hlaw : ∀ i, HasLaw (T i) (rateWeibullMeasure (dualTimeRate c μ σ i) k) P)
    (hc : 0 < c) (hk : 0 < k) (hσ : 0 < σ j)
    (hsum : ∑ i, rankWinProb (μ i) (σ i) = 1)
    (hr : HasLaw r (gaussianReal (μ j) ((σ j) ^ 2).toNNReal) P') :
    P.real {ω | ∀ i, T j ω ≤ T i ω} = P'.real {ω' | r ω' ≤ 3 / 2} := by
  rw [measureReal_forall_le_rateWeibullMeasure_dualTimeRate_of_sum_eq_one j hindep hlaw hc hk hsum,
    measureReal_le_three_div_two_of_hasLaw_gaussianReal hσ hr]

/-- Measure-theoretic rank-to-time duality for exponential races: when the Gaussian rank win
probabilities sum to $1$, the winning probability $\Pr(\forall i, T_j \le T_i)$ in an exponential
race with rates `dualTimeRate c μ σ` ($c > 0$) coincides with $\Pr(r_j \le 1.5)$ for
$r_j \sim N(\mu_j, \sigma_j^2)$ ($\sigma_j > 0$). -/
theorem measureReal_forall_le_expMeasure_dualTimeRate_eq_measureReal_rank
    {Ω Ω' ι : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω'] [Fintype ι]
    {P : Measure Ω} {P' : Measure Ω'} {T : ι → Ω → ℝ} {r : Ω' → ℝ}
    {c : ℝ} {μ σ : ι → ℝ} (j : ι)
    (hindep : iIndepFun T P)
    (hlaw : ∀ i, HasLaw (T i) (expMeasure (dualTimeRate c μ σ i)) P)
    (hc : 0 < c) (hσ : 0 < σ j)
    (hsum : ∑ i, rankWinProb (μ i) (σ i) = 1)
    (hr : HasLaw r (gaussianReal (μ j) ((σ j) ^ 2).toNNReal) P') :
    P.real {ω | ∀ i, T j ω ≤ T i ω} = P'.real {ω' | r ω' ≤ 3 / 2} := by
  rw [measureReal_forall_le_expMeasure_dualTimeRate j hindep hlaw hc, hsum, div_one,
    measureReal_le_three_div_two_of_hasLaw_gaussianReal hσ hr]

/-- Applying `dualTimeRate` at scale $c$ to the dual Gaussian rank parameters
`(dualRankMean lam, dualRankStd lam)` rescales the normalized rate share of car $j$ by $c$. -/
theorem dualTimeRate_dualRankMean {ι : Type*} [Fintype ι]
    (hcard : 3 ≤ Fintype.card ι) {lam : ι → ℝ} (hlam : ∀ i, 0 < lam i) (c : ℝ) (j : ι) :
    dualTimeRate c (dualRankMean lam) (fun _ ↦ dualRankStd lam) j =
      c * (lam j / ∑ i, lam i) := by
  rw [dualTimeRate_def, rankWinProb_dualRankMean hcard hlam j]

/-- Exact time-to-rank-to-time round-trip identity: for $n \ge 3$ cars and strictly positive rates
$\lambda_i > 0$, applying `dualTimeRate` with total rate scale $c = \sum_i \lambda_i$ to the dual
Gaussian rank parameters `(dualRankMean lam, dualRankStd lam)` recovers $\lambda_j$ for every
car $j$. -/
@[simp]
theorem dualTimeRate_sum_dualRankMean {ι : Type*} [Fintype ι]
    (hcard : 3 ≤ Fintype.card ι) {lam : ι → ℝ} (hlam : ∀ i, 0 < lam i) (j : ι) :
    dualTimeRate (∑ i, lam i) (dualRankMean lam) (fun _ ↦ dualRankStd lam) j = lam j := by
  have : Nonempty ι := ⟨j⟩
  have hsum : 0 < ∑ i, lam i := Finset.sum_pos (fun i _ ↦ hlam i) Finset.univ_nonempty
  rw [dualTimeRate_dualRankMean hcard hlam (∑ i, lam i) j, mul_div_cancel₀ _ hsum.ne']

/-- Exact rank-std round-trip identity: for $n \ge 3$ cars, $\lambda_i > 0$, and any nonzero scale
factor $c \ne 0$, the dual rank standard deviation of
`dualTimeRate c (dualRankMean lam) (fun _ ↦ dualRankStd lam)` equals `dualRankStd lam`. -/
@[simp]
theorem dualRankStd_dualTimeRate_dualRankMean {ι : Type*} [Fintype ι]
    (hcard : 3 ≤ Fintype.card ι) {lam : ι → ℝ} (hlam : ∀ i, 0 < lam i)
    {c : ℝ} (hc : c ≠ 0) :
    dualRankStd (dualTimeRate c (dualRankMean lam) (fun _ ↦ dualRankStd lam)) =
      dualRankStd lam := by
  have : Nonempty ι := Fintype.card_pos_iff.mp (by omega)
  have hsum : (∑ i, lam i) ≠ 0 :=
    (Finset.sum_pos (fun i _ ↦ hlam i) Finset.univ_nonempty).ne'
  have hfun :
      dualTimeRate c (dualRankMean lam) (fun _ ↦ dualRankStd lam) =
        fun j ↦ (c / ∑ i, lam i) * lam j := by
    ext j
    rw [dualTimeRate_dualRankMean hcard hlam c j]
    ring
  rw [hfun, dualRankStd_const_mul (div_ne_zero hc hsum)]

/-- Exact rank-mean round-trip identity: for $n \ge 3$ cars, $\lambda_i > 0$, and any nonzero scale
factor $c \ne 0$, the dual expected rank of
`dualTimeRate c (dualRankMean lam) (fun _ ↦ dualRankStd lam)` equals `dualRankMean lam j`. -/
@[simp]
theorem dualRankMean_dualTimeRate_dualRankMean {ι : Type*} [Fintype ι]
    (hcard : 3 ≤ Fintype.card ι) {lam : ι → ℝ} (hlam : ∀ i, 0 < lam i)
    {c : ℝ} (hc : c ≠ 0) (j : ι) :
    dualRankMean (dualTimeRate c (dualRankMean lam) (fun _ ↦ dualRankStd lam)) j =
      dualRankMean lam j := by
  have : Nonempty ι := ⟨j⟩
  have hsum : (∑ i, lam i) ≠ 0 :=
    (Finset.sum_pos (fun i _ ↦ hlam i) Finset.univ_nonempty).ne'
  have hfun :
      dualTimeRate c (dualRankMean lam) (fun _ ↦ dualRankStd lam) =
        fun m ↦ (c / ∑ i, lam i) * lam m := by
    ext m
    rw [dualTimeRate_dualRankMean hcard hlam c m]
    ring
  rw [hfun, dualRankMean_const_mul (div_ne_zero hc hsum)]

/-- Reverse rank-to-time-to-rank round-trip identity for standard deviation: if homoscedastic
Gaussian rank parameters $(\mu, \sigma)$ on $n \ge 3$ cars satisfy $\sigma \ne 0$,
$\sum_i \Phi((1.5 - \mu_i) / \sigma) = 1$, and $\sum_i \mu_i = \frac{n(n+1)}{2}$, then for any
$c \ne 0$ the dual rank standard deviation of `dualTimeRate c μ (fun _ ↦ σ)` recovers $\sigma$. -/
theorem dualRankStd_dualTimeRate {ι : Type*} [Fintype ι]
    (hcard : 3 ≤ Fintype.card ι) {μ : ι → ℝ} {σ c : ℝ} (hσ : σ ≠ 0) (hc : c ≠ 0)
    (hprob_sum : ∑ i, rankWinProb (μ i) σ = 1)
    (hmean_sum : ∑ i, μ i = (Fintype.card ι : ℝ) * ((Fintype.card ι : ℝ) + 1) / 2) :
    dualRankStd (dualTimeRate c μ (fun _ ↦ σ)) = σ := by
  have huniq := (eq_impliedRankMean_and_std_iff hcard (fun i ↦ rankWinProb_pos (μ i) σ)
    hprob_sum hσ).mp ⟨fun _ ↦ rfl, hmean_sum⟩
  have hdiv : (fun i ↦ dualTimeRate c μ (fun _ ↦ σ) i / ∑ j, dualTimeRate c μ (fun _ ↦ σ) j) =
      fun i ↦ rankWinProb (μ i) σ := by
    ext i
    rw [dualTimeRate_div_sum hc μ (fun _ ↦ σ) i, hprob_sum, div_one]
  rw [dualRankStd_def, hdiv, ← huniq.2]

/-- Reverse rank-to-time-to-rank round-trip identity for expected ranks: if homoscedastic
Gaussian rank parameters $(\mu, \sigma)$ on $n \ge 3$ cars satisfy $\sigma \ne 0$,
$\sum_i \Phi((1.5 - \mu_i) / \sigma) = 1$, and $\sum_i \mu_i = \frac{n(n+1)}{2}$, then for any
$c \ne 0$ the dual expected rank of `dualTimeRate c μ (fun _ ↦ σ)` recovers $\mu_j$ for every
car $j$. -/
theorem dualRankMean_dualTimeRate {ι : Type*} [Fintype ι]
    (hcard : 3 ≤ Fintype.card ι) {μ : ι → ℝ} {σ c : ℝ} (hσ : σ ≠ 0) (hc : c ≠ 0)
    (hprob_sum : ∑ i, rankWinProb (μ i) σ = 1)
    (hmean_sum : ∑ i, μ i = (Fintype.card ι : ℝ) * ((Fintype.card ι : ℝ) + 1) / 2) (j : ι) :
    dualRankMean (dualTimeRate c μ (fun _ ↦ σ)) j = μ j := by
  have huniq := (eq_impliedRankMean_and_std_iff hcard (fun i ↦ rankWinProb_pos (μ i) σ)
    hprob_sum hσ).mp ⟨fun _ ↦ rfl, hmean_sum⟩
  have hdiv : (fun i ↦ dualTimeRate c μ (fun _ ↦ σ) i / ∑ m, dualTimeRate c μ (fun _ ↦ σ) m) =
      fun i ↦ rankWinProb (μ i) σ := by
    ext i
    rw [dualTimeRate_div_sum hc μ (fun _ ↦ σ) i, hprob_sum, div_one]
  rw [dualRankMean_def, hdiv, ← huniq.1 j]

/-! ### Section 5: Driver-Effect Distillation under Time-Rank Duality (Equation (5)) -/

/-- Under time-rank duality, the difference $\mu_j(\lambda) - \mu_i(\lambda)$ between the dual
expected finishing ranks of drivers $j$ and $i$ equals $\sigma(\lambda)$ times the difference
between the standard normal quantiles of their normalized finishing-time rate shares
(Section 3, Equation (3) and Section 5, lines 282–290). -/
theorem dualRankMean_sub_dualRankMean {ι : Type*} [Fintype ι]
    (lam : ι → ℝ) (i j : ι) :
    dualRankMean lam j - dualRankMean lam i =
      dualRankStd lam *
        ((gaussianReal 0 1).quantile (lam i / ∑ m, lam m) -
          (gaussianReal 0 1).quantile (lam j / ∑ m, lam m)) :=
  impliedRankMean_sub_impliedRankMean (fun m ↦ lam m / ∑ l, lam l) i j

/-- Order-reversing monotonicity of time-rank duality (Sections 2, 3, and 5): for $n \ge 3$ cars
with strictly positive finishing-time rates $\lambda_m > 0$, driver $i$ has a strictly better
(smaller) dual expected finishing rank $\mu_i(\lambda) < \mu_j(\lambda)$ than driver $j$ if and
only if driver $i$ has a strictly larger finishing-time rate $\lambda_j < \lambda_i$. -/
theorem dualRankMean_lt_dualRankMean_iff {ι : Type*} [Fintype ι]
    (hcard : 3 ≤ Fintype.card ι) {lam : ι → ℝ} (hlam : ∀ m, 0 < lam m) (i j : ι) :
    dualRankMean lam i < dualRankMean lam j ↔ lam j < lam i := by
  have : Nonempty ι := ⟨i⟩
  have hsum : 0 < ∑ m, lam m := Finset.sum_pos (fun m _ ↦ hlam m) Finset.univ_nonempty
  rw [dualRankMean_def, dualRankMean_def,
    impliedRankMean_lt_impliedRankMean_iff hcard (div_sum_pos hlam) (sum_div_sum_eq_one hlam) i j,
    div_lt_div_iff_of_pos_right hsum]

/-- Injectivity of dual expected ranks with respect to finishing-time rates: for $n \ge 3$ cars
with strictly positive finishing-time rates $\lambda_m > 0$, two drivers $i$ and $j$ have equal
dual expected finishing ranks $\mu_i(\lambda) = \mu_j(\lambda)$ if and only if their finishing-time
rates are equal ($\lambda_i = \lambda_j$). -/
theorem dualRankMean_eq_dualRankMean_iff {ι : Type*} [Fintype ι]
    (hcard : 3 ≤ Fintype.card ι) {lam : ι → ℝ} (hlam : ∀ m, 0 < lam m) (i j : ι) :
    dualRankMean lam i = dualRankMean lam j ↔ lam i = lam j := by
  rw [le_antisymm_iff, ← not_lt, ← not_lt,
    dualRankMean_lt_dualRankMean_iff hcard hlam j i,
    dualRankMean_lt_dualRankMean_iff hcard hlam i j,
    not_lt, not_lt, ← le_antisymm_iff, eq_comm]

/-- Criterion for a teammate dual expected rank differential $\mu_j(\lambda) - \mu_i(\lambda)$ to
exceed a threshold $\tau$ (Section 5, lines 282–290): for $n \ge 3$ cars and strictly positive
finishing-time rates $\lambda_m > 0$,
$$\tau < \mu_j(\lambda) - \mu_i(\lambda) \iff
  \frac{\tau}{\sigma(\lambda)} <
    \Phi^{-1}\!\left(\frac{\lambda_i}{\sum_m \lambda_m}\right) -
      \Phi^{-1}\!\left(\frac{\lambda_j}{\sum_m \lambda_m}\right).$$ -/
theorem lt_dualRankMean_sub_iff {ι : Type*} [Fintype ι]
    (hcard : 3 ≤ Fintype.card ι) {lam : ι → ℝ} (hlam : ∀ m, 0 < lam m)
    (i j : ι) (τ : ℝ) :
    τ < dualRankMean lam j - dualRankMean lam i ↔
      τ / dualRankStd lam <
        (gaussianReal 0 1).quantile (lam i / ∑ m, lam m) -
          (gaussianReal 0 1).quantile (lam j / ∑ m, lam m) := by
  have : Nonempty ι := ⟨i⟩
  exact lt_impliedRankMean_sub_iff hcard (div_sum_pos hlam) (sum_div_sum_eq_one hlam) i j τ

/-- Section 5 driver-effect distillation criterion under time-rank duality (Equation (5),
lines 285–290): for $n \ge 3$ cars with strictly positive finishing-time rates
$\lambda_m > 0$, lead driver $i$ outperforms teammate $j$ by more than the 95% confidence upper
bound `secondDriverCIMax` ($1.013$) if and only if the standard-normal quantile separation of
their normalized finishing-time rates exceeds `secondDriverCIMax / dualRankStd lam`. -/
theorem secondDriverCIMax_lt_dualRankMean_sub_iff {ι : Type*} [Fintype ι]
    (hcard : 3 ≤ Fintype.card ι) {lam : ι → ℝ} (hlam : ∀ m, 0 < lam m) (i j : ι) :
    secondDriverCIMax < dualRankMean lam j - dualRankMean lam i ↔
      secondDriverCIMax / dualRankStd lam <
        (gaussianReal 0 1).quantile (lam i / ∑ m, lam m) -
          (gaussianReal 0 1).quantile (lam j / ∑ m, lam m) :=
  lt_dualRankMean_sub_iff hcard hlam i j secondDriverCIMax

/-- When lead driver $i$ outperforms teammate $j$ by more than `secondDriverCIMax` ($1.013$),
their dual expected rank differential strictly exceeds the unit rank spacing $1$ of the pure
car-ordered grid baseline (Section 5, lines 287–289). -/
theorem one_lt_dualRankMean_sub_of_secondDriverCIMax_lt {ι : Type*} [Fintype ι]
    {lam : ι → ℝ} {i j : ι}
    (h : secondDriverCIMax < dualRankMean lam j - dualRankMean lam i) :
    1 < dualRankMean lam j - dualRankMean lam i :=
  one_lt_secondDriverCIMax.trans h

/-- When lead driver $i$ outperforms teammate $j$ by more than `secondDriverCIMax` ($1.013$) in a
race with $n \ge 3$ cars and $\lambda_m > 0$, driver $i$ necessarily has a strictly higher
finishing-time rate $\lambda_j < \lambda_i$. -/
theorem rate_lt_of_secondDriverCIMax_lt_dualRankMean_sub {ι : Type*} [Fintype ι]
    (hcard : 3 ≤ Fintype.card ι) {lam : ι → ℝ} (hlam : ∀ m, 0 < lam m) {i j : ι}
    (h : secondDriverCIMax < dualRankMean lam j - dualRankMean lam i) :
    lam j < lam i := by
  rw [← dualRankMean_lt_dualRankMean_iff hcard hlam i j, ← sub_pos]
  linarith [one_lt_dualRankMean_sub_of_secondDriverCIMax_lt h]

end Papers.arxiv_2312_14637
