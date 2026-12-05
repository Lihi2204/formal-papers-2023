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

public import Mathlib.Probability.Distributions.Gaussian.Real
public import TauCeti.Probability.Quantile
import TauCeti.Probability.Distributions.Gaussian.Quantile

/-!
# Econometric Rank Regression and Driver-Level Effects in Formula 1

This module formalizes Section 3 ("Econometric modelling of the final race ranking") and
Section 5 ("Distilling driver-level effects") of John Fry, Tom Brighton, and Silvio Fanzon,
*Faster identification of faster Formula 1 drivers via time-rank duality* (`arXiv:2312.14637`).

Under the Gaussian rank regression model $r_i \sim N(\mu_i, \sigma_i^2)$, the continuity-corrected
probability that car $i$ wins the race is approximated by
$$p_i = \Pr(r_i \le 1.5) = \Phi\!\left(\frac{1.5 - \mu_i}{\sigma_i}\right).$$
Under homoscedasticity ($\sigma_i^2 = \sigma^2$), inverting the standard normal cumulative
distribution function $\Phi$ expresses each expected rank as
$$\mu_i = 1.5 - \sigma \Phi^{-1}(p_i),$$
and constraining the expected ranks to sum to $\sum_{k=1}^n k = \frac{n(n+1)}{2}$ yields the
unique implied homoscedastic scale parameter
$$\sigma = \frac{n - \frac{n^2}{2}}{\sum_{i=1}^n \Phi^{-1}(p_i)}$$
whenever $n \ge 3$ and $(p_1, \dots, p_n)$ lies in the interior of the probability simplex.

## Main declarations

* `Papers.arxiv_2312_14637.winRankThreshold`: the continuity-corrected winning rank threshold
  $1.5 = 3/2$ in Equation (2).
* `Papers.arxiv_2312_14637.rankWinProb`: the Gaussian rank win probability
  $\Phi((1.5 - \mu) / \sigma)$ in Equation (2).
* `Papers.arxiv_2312_14637.measureReal_le_three_div_two_of_hasLaw_gaussianReal`: measure-theoretic
  bridge identifying $\Pr(r_i \le 1.5)$ for $r_i \sim N(\mu_i, \sigma_i^2)$ with `rankWinProb`.
* `Papers.arxiv_2312_14637.rankMeanOfProb`: the homoscedastic rank mean inversion
  $\mu_i = 1.5 - \sigma \Phi^{-1}(p_i)$ in Equation (3).
* `Papers.arxiv_2312_14637.rankWinProb_eq_iff`: equivalence between $\Phi((1.5 - \mu)/\sigma) = p$
  and $\mu = 1.5 - \sigma \Phi^{-1}(p)$.
* `Papers.arxiv_2312_14637.sum_Icc_ranks_eq`: the rank-sum identity
  $\sum_{k=1}^n k = \frac{n(n+1)}{2}$.
* `impliedRankStd` and `impliedRankMean`: the implied
  homoscedastic regression parameters $\sigma$ and $\mu_i$ from Equations (3)–(4).
* `Papers.arxiv_2312_14637.sum_quantile_gaussianReal_zero_one_neg` and
  `Papers.arxiv_2312_14637.impliedRankStd_pos`: for $n \ge 3$ and strictly positive probabilities
  summing to $1$, $\sum_{i=1}^n \Phi^{-1}(p_i) < 0$ and the implied standard deviation $\sigma$ is
  strictly positive.
* `Papers.arxiv_2312_14637.eq_impliedRankMean_and_std_iff`: uniqueness characterization of the
  implied homoscedastic rank regression parameters $(\mu_i, \sigma)$ matching both the win
  probabilities $p_i$ and the total rank sum $n(n+1)/2$.
* `Papers.arxiv_2312_14637.sum_quantile_eq_zero_of_card_two` and
  `Papers.arxiv_2312_14637.sum_rankMeanOfProb_eq_three_of_card_two`: boundary analysis at $n = 2$,
  where $\sum_{i=1}^2 \Phi^{-1}(p_i) = 0$ and $\sum_{i=1}^2 \mu_i = 3$ holds identically for all
  $\sigma$.
* `Papers.arxiv_2312_14637.secondDriverCIMin`, `Papers.arxiv_2312_14637.secondDriverCIMax`,
  `Papers.arxiv_2312_14637.carOrderedLeadRank`, `Papers.arxiv_2312_14637.carOrderedSecondRank`,
  `Papers.arxiv_2312_14637.impliedRankMean_sub_impliedRankMean`, and
  `Papers.arxiv_2312_14637.lt_impliedRankMean_sub_iff`: Section 5 confidence interval bounds, pure
  car-ordered grid baseline, and teammate implied rank differential comparison.

## Source correspondence

* Section 3, Equation (2), line 182: `winRankThreshold`, `rankWinProb`,
  `cdf_gaussianReal_three_div_two`, `measureReal_le_three_div_two_of_hasLaw_gaussianReal`.
* Section 3, Equation (3), line 186: `rankMeanOfProb`, `rankWinProb_rankMeanOfProb`,
  `rankMeanOfProb_rankWinProb`, `rankWinProb_eq_iff`.
* Section 3, Equation (4), lines 188–193: `sum_Icc_ranks_eq`,
  `three_div_two_mul_sub_rank_sum`, `impliedRankStd`, `impliedRankMean`,
  `sum_quantile_gaussianReal_zero_one_neg`, `impliedRankStd_pos`, `sum_impliedRankMean_eq`,
  `rankWinProb_impliedRankMean`, `eq_impliedRankMean_and_std_iff`.
* Section 4, Table 3, line 261 & Section 5, Equation (5), lines 282–290:
  `secondDriverEstimate`, `secondDriverHalfWidth`, `secondDriverCIMin`, `secondDriverCIMax`,
  `carOrderedLeadRank`, `carOrderedSecondRank`, `impliedRankMean_sub_impliedRankMean`,
  `impliedRankMean_lt_impliedRankMean_iff`, `lt_impliedRankMean_sub_iff`.
-/

public section

open MeasureTheory ProbabilityTheory Set
open scoped NNReal

namespace Papers.arxiv_2312_14637

/-! ### Section 3: Gaussian Rank Win Probability (Equation (2)) -/

/-- The continuity-corrected winning rank threshold $1.5 = 3/2$ used in Equation (2)
to approximate winning a race ($\text{rank} = 1$) under a continuous Gaussian model for final race
rankings. -/
noncomputable def winRankThreshold : ℝ := 3 / 2

/-- Defining formula for `Papers.arxiv_2312_14637.winRankThreshold`. -/
theorem winRankThreshold_def : winRankThreshold = 3 / 2 := (rfl)

/-- The Gaussian rank win probability
$$p_i = \Phi\!\left(\frac{1.5 - \mu_i}{\sigma_i}\right)$$
from Section 3, Equation (2), where $\Phi$ is the cumulative distribution function of the standard
normal law `gaussianReal 0 1`. -/
noncomputable def rankWinProb (μ σ : ℝ) : ℝ :=
  cdf (gaussianReal 0 1) ((3 / 2 - μ) / σ)

/-- Defining formula for `Papers.arxiv_2312_14637.rankWinProb`. -/
theorem rankWinProb_def (μ σ : ℝ) :
    rankWinProb μ σ = cdf (gaussianReal 0 1) ((3 / 2 - μ) / σ) := (rfl)

/-- Rewriting `Papers.arxiv_2312_14637.rankWinProb` in terms of
`Papers.arxiv_2312_14637.winRankThreshold`. -/
theorem rankWinProb_eq_cdf_winRankThreshold (μ σ : ℝ) :
    rankWinProb μ σ = cdf (gaussianReal 0 1) ((winRankThreshold - μ) / σ) := (rfl)

/-- The Gaussian rank win probability `rankWinProb μ σ` is strictly positive for all parameters
$\mu, \sigma \in \mathbb{R}$. -/
theorem rankWinProb_pos (μ σ : ℝ) : 0 < rankWinProb μ σ :=
  TauCeti.Probability.cdf_gaussianReal_pos 0 one_ne_zero ((3 / 2 - μ) / σ)

/-- The Gaussian rank win probability `rankWinProb μ σ` is strictly less than $1$ for all
parameters $\mu, \sigma \in \mathbb{R}$. -/
theorem rankWinProb_lt_one (μ σ : ℝ) : rankWinProb μ σ < 1 :=
  TauCeti.Probability.cdf_gaussianReal_lt_one 0 one_ne_zero ((3 / 2 - μ) / σ)

/-- The Gaussian rank win probability `rankWinProb μ σ` always lies in the open unit interval
$(0, 1)$. -/
theorem rankWinProb_mem_Ioo (μ σ : ℝ) : rankWinProb μ σ ∈ Ioo 0 1 :=
  ⟨rankWinProb_pos μ σ, rankWinProb_lt_one μ σ⟩

/-- Standardization identity for Equation (2): for $\sigma > 0$, the cumulative distribution
function of $N(\mu, \sigma^2)$ evaluated at $3 / 2$ equals `rankWinProb μ σ`. -/
theorem cdf_gaussianReal_three_div_two {μ σ : ℝ} (hσ : 0 < σ) :
    cdf (gaussianReal μ (σ ^ 2).toNNReal) (3 / 2) = rankWinProb μ σ := by
  have hv : (σ ^ 2).toNNReal ≠ 0 := (Real.toNNReal_pos.mpr (sq_pos_of_pos hσ)).ne'
  rw [TauCeti.Probability.cdf_gaussianReal_eq_cdf_zero_one μ hv (3 / 2),
    Real.coe_toNNReal (σ ^ 2) (sq_nonneg σ), Real.sqrt_sq hσ.le, rankWinProb_def]

/-- Measure-theoretic formulation of Equation (2): if a car's final ranking
$r : \Omega \to \mathbb{R}$ has Gaussian law $N(\mu, \sigma^2)$ with $\sigma > 0$, then
$\Pr(r \le 1.5) = \Phi((1.5 - \mu) / \sigma)$. -/
theorem measureReal_le_three_div_two_of_hasLaw_gaussianReal {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {r : Ω → ℝ} {μ σ : ℝ} (hσ : 0 < σ)
    (hr : HasLaw r (gaussianReal μ (σ ^ 2).toNNReal) P) :
    P.real {ω | r ω ≤ 3 / 2} = rankWinProb μ σ := by
  rw [hr.measureReal_eq (p := fun y : ℝ => y ≤ 3 / 2) measurableSet_Iic, Set.Iic_def,
    ← cdf_eq_real, cdf_gaussianReal_three_div_two hσ]

/-! ### Standard Normal Quantile Properties and Equation (3) -/

/-- The standard normal cumulative distribution function $\Phi$ is a left inverse of the standard
normal quantile function $\Phi^{-1}$ on the open unit interval $(0, 1)$. -/
@[simp]
theorem cdf_gaussianReal_zero_one_quantile {p : ℝ} (hp : p ∈ Ioo 0 1) :
    cdf (gaussianReal 0 1) ((gaussianReal 0 1).quantile p) = p := by
  have hy : 2 * p - 1 ∈ Ioo (-1 : ℝ) 1 := ⟨by linarith [hp.1], by linarith [hp.2]⟩
  have hsqrt : (√2 : ℝ) ≠ 0 := Real.sqrt_ne_zero'.mpr zero_lt_two
  rw [TauCeti.Probability.quantile_gaussianReal_zero_one hp,
    TauCeti.Probability.cdf_gaussianReal_zero_one, mul_div_cancel_left₀ _ hsqrt,
    Real.erf_erfInv hy]
  ring

/-- The standard normal quantile function $\Phi^{-1}$ is a left inverse of the standard normal
cumulative distribution function $\Phi$ on all of $\mathbb{R}$. -/
@[simp]
theorem quantile_gaussianReal_zero_one_cdf (z : ℝ) :
    (gaussianReal 0 1).quantile (cdf (gaussianReal 0 1) z) = z := by
  have hcdf : cdf (gaussianReal 0 1) z ∈ Ioo 0 1 :=
    ⟨TauCeti.Probability.cdf_gaussianReal_pos 0 one_ne_zero z,
      TauCeti.Probability.cdf_gaussianReal_lt_one 0 one_ne_zero z⟩
  have hsqrt : (√2 : ℝ) ≠ 0 := Real.sqrt_ne_zero'.mpr zero_lt_two
  rw [TauCeti.Probability.quantile_gaussianReal_zero_one hcdf,
    TauCeti.Probability.cdf_gaussianReal_zero_one]
  have harg : 2 * ((1 + TauCeti.Real.erf (z / √2)) / 2) - 1 = TauCeti.Real.erf (z / √2) := by
    ring
  rw [harg, Real.erfInv_erf, mul_div_cancel₀ z hsqrt]

/-- Reflection symmetry of the standard normal quantile function on $(0, 1)$:
$\Phi^{-1}(1 - p) = -\Phi^{-1}(p)$. -/
theorem quantile_gaussianReal_zero_one_one_sub {p : ℝ} (hp : p ∈ Ioo 0 1) :
    (gaussianReal 0 1).quantile (1 - p) = -(gaussianReal 0 1).quantile p := by
  have hp' : 1 - p ∈ Ioo 0 1 := ⟨by linarith [hp.2], by linarith [hp.1]⟩
  rw [TauCeti.Probability.quantile_gaussianReal_zero_one hp',
    TauCeti.Probability.quantile_gaussianReal_zero_one hp]
  have harg : 2 * (1 - p) - 1 = -(2 * p - 1) := by ring
  rw [harg, Real.erfInv_neg, mul_neg]

/-- The median of the standard normal distribution is $0$: $\Phi^{-1}(1 / 2) = 0$. -/
theorem quantile_gaussianReal_zero_one_one_half :
    (gaussianReal 0 1).quantile (1 / 2) = 0 := by
  have hp : (1 / 2 : ℝ) ∈ Ioo 0 1 := by constructor <;> norm_num
  rw [TauCeti.Probability.quantile_gaussianReal_zero_one hp]
  have harg : (2 * (1 / 2) - 1 : ℝ) = 0 := by ring
  rw [harg, Real.erfInv_zero, mul_zero]

/-- The standard normal quantile function $\Phi^{-1}$ is strictly increasing on $(0, 1)$. -/
theorem strictMonoOn_quantile_gaussianReal_zero_one :
    StrictMonoOn (gaussianReal 0 1).quantile (Ioo 0 1) := by
  intro a ha b hb hab
  have ha' : 2 * a - 1 ∈ Ioo (-1 : ℝ) 1 := ⟨by linarith [ha.1], by linarith [ha.2]⟩
  have hb' : 2 * b - 1 ∈ Ioo (-1 : ℝ) 1 := ⟨by linarith [hb.1], by linarith [hb.2]⟩
  have hab' : 2 * a - 1 < 2 * b - 1 := by linarith
  rw [TauCeti.Probability.quantile_gaussianReal_zero_one ha,
    TauCeti.Probability.quantile_gaussianReal_zero_one hb]
  exact mul_lt_mul_of_pos_left (Real.strictMonoOn_erfInv ha' hb' hab')
    (Real.sqrt_pos.mpr zero_lt_two)

/-- For $p \in (0, 1)$, the standard normal quantile $\Phi^{-1}(p)$ is strictly negative if and
only if $p < 1 / 2$. -/
theorem quantile_gaussianReal_zero_one_neg_iff {p : ℝ} (hp : p ∈ Ioo 0 1) :
    (gaussianReal 0 1).quantile p < 0 ↔ p < 1 / 2 := by
  have hhalf : (1 / 2 : ℝ) ∈ Ioo 0 1 := by constructor <;> norm_num
  have h := strictMonoOn_quantile_gaussianReal_zero_one.lt_iff_lt hp hhalf
  rwa [quantile_gaussianReal_zero_one_one_half] at h

/-- For $p \in (0, 1)$, the standard normal quantile $\Phi^{-1}(p)$ is strictly positive if and
only if $1 / 2 < p$. -/
theorem quantile_gaussianReal_zero_one_pos_iff {p : ℝ} (hp : p ∈ Ioo 0 1) :
    0 < (gaussianReal 0 1).quantile p ↔ 1 / 2 < p := by
  have hhalf : (1 / 2 : ℝ) ∈ Ioo 0 1 := by constructor <;> norm_num
  have h := strictMonoOn_quantile_gaussianReal_zero_one.lt_iff_lt hhalf hp
  rwa [quantile_gaussianReal_zero_one_one_half] at h

/-- The homoscedastic expected rank formula
$$\mu_i = 1.5 - \sigma \Phi^{-1}(p_i)$$
from Section 3, Equation (3), expressing the expected rank $\mu_i$ in terms of the common standard
deviation $\sigma$ and the win probability $p_i$. -/
noncomputable def rankMeanOfProb (σ p : ℝ) : ℝ :=
  3 / 2 - σ * (gaussianReal 0 1).quantile p

/-- Defining formula for `Papers.arxiv_2312_14637.rankMeanOfProb`. -/
theorem rankMeanOfProb_def (σ p : ℝ) :
    rankMeanOfProb σ p = 3 / 2 - σ * (gaussianReal 0 1).quantile p := (rfl)

/-- For $\sigma \ne 0$ and $p \in (0, 1)$, the expected rank `rankMeanOfProb σ p` has Gaussian
rank win probability equal to $p$ (Equation (3)). -/
@[simp]
theorem rankWinProb_rankMeanOfProb {σ p : ℝ} (hσ : σ ≠ 0) (hp : p ∈ Ioo 0 1) :
    rankWinProb (rankMeanOfProb σ p) σ = p := by
  rw [rankWinProb_def, rankMeanOfProb_def]
  have harg : (3 / 2 - (3 / 2 - σ * (gaussianReal 0 1).quantile p)) / σ =
      (gaussianReal 0 1).quantile p := by
    field_simp
    ring
  rw [harg, cdf_gaussianReal_zero_one_quantile hp]

/-- For $\sigma \ne 0$, inverting the Gaussian rank win probability `rankWinProb μ σ` via
`rankMeanOfProb σ` recovers the mean rank $\mu$ (Equation (3)). -/
@[simp]
theorem rankMeanOfProb_rankWinProb {μ σ : ℝ} (hσ : σ ≠ 0) :
    rankMeanOfProb σ (rankWinProb μ σ) = μ := by
  rw [rankMeanOfProb_def, rankWinProb_def, quantile_gaussianReal_zero_one_cdf]
  field_simp
  ring

/-- Equivalence of the two forms in Section 3, Equation (3): for $\sigma \ne 0$ and $p \in (0, 1)$,
$\Phi((1.5 - \mu) / \sigma) = p$ holds if and only if $\mu = 1.5 - \sigma \Phi^{-1}(p)$. -/
theorem rankWinProb_eq_iff {μ σ p : ℝ} (hσ : σ ≠ 0) (hp : p ∈ Ioo 0 1) :
    rankWinProb μ σ = p ↔ μ = rankMeanOfProb σ p := by
  constructor
  · intro h
    rw [← h, rankMeanOfProb_rankWinProb hσ]
  · rintro rfl
    exact rankWinProb_rankMeanOfProb hσ hp

/-! ### Section 3: Rank-Sum Identity and Implied Regression Parameters (Equation (4)) -/

/-- The sum of the $n$ race ranks $1, 2, \dots, n$ is $\frac{n(n+1)}{2}$
(Section 3, line 188). -/
theorem sum_Icc_ranks_eq (n : ℕ) :
    (∑ k ∈ Finset.Icc 1 n, (k : ℝ)) = (n : ℝ) * ((n : ℝ) + 1) / 2 := by
  induction n with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_Icc_succ_top (by omega : 1 ≤ m + 1), ih]
    push_cast
    ring

/-- The algebraic simplification in Section 3, Equation (4):
$$1.5 n - \frac{n(n+1)}{2} = n - \frac{n^2}{2}.$$ -/
theorem three_div_two_mul_sub_rank_sum (n : ℝ) :
    (3 / 2 : ℝ) * n - n * (n + 1) / 2 = n - n ^ 2 / 2 := by
  ring

/-- The implied homoscedastic rank standard deviation
$$\sigma = \frac{n - \frac{n^2}{2}}{\sum_{i=1}^n \Phi^{-1}(p_i)}$$
from Section 3, Equation (4), reverse-engineered from a profile of race-winning probabilities
$p : \iota \to \mathbb{R}$. -/
noncomputable def impliedRankStd {ι : Type*} [Fintype ι] (p : ι → ℝ) : ℝ :=
  ((Fintype.card ι : ℝ) - (Fintype.card ι : ℝ) ^ 2 / 2) /
    ∑ i, (gaussianReal 0 1).quantile (p i)

/-- Defining formula for `Papers.arxiv_2312_14637.impliedRankStd`. -/
theorem impliedRankStd_def {ι : Type*} [Fintype ι] (p : ι → ℝ) :
    impliedRankStd p =
      ((Fintype.card ι : ℝ) - (Fintype.card ι : ℝ) ^ 2 / 2) /
        ∑ i, (gaussianReal 0 1).quantile (p i) := (rfl)

/-- The implied expected rank
$$\mu_i = 1.5 - \sigma \Phi^{-1}(p_i)$$
of car $i$ obtained by combining Equations (3) and (4). -/
noncomputable def impliedRankMean {ι : Type*} [Fintype ι] (p : ι → ℝ) (i : ι) : ℝ :=
  rankMeanOfProb (impliedRankStd p) (p i)

/-- Defining formula for `Papers.arxiv_2312_14637.impliedRankMean`. -/
theorem impliedRankMean_def {ι : Type*} [Fintype ι] (p : ι → ℝ) (i : ι) :
    impliedRankMean p i = rankMeanOfProb (impliedRankStd p) (p i) := (rfl)

/-- Explicit expansion of `Papers.arxiv_2312_14637.impliedRankMean` in terms of `impliedRankStd`
and the standard normal quantile function. -/
theorem impliedRankMean_eq {ι : Type*} [Fintype ι] (p : ι → ℝ) (i : ι) :
    impliedRankMean p i = 3 / 2 - impliedRankStd p * (gaussianReal 0 1).quantile (p i) := (rfl)

/-- In a race with at least two cars and strictly positive win probabilities summing to $1$, each
car's win probability lies in the open unit interval $(0, 1)$. -/
theorem mem_Ioo_of_pos_of_sum_eq_one {ι : Type*} [Fintype ι]
    (hcard : 2 ≤ Fintype.card ι) {p : ι → ℝ} (hp_pos : ∀ i, 0 < p i)
    (hp_sum : ∑ i, p i = 1) (i : ι) : p i ∈ Ioo 0 1 := by
  classical
  have : Nontrivial ι := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  obtain ⟨j, hji⟩ := exists_ne i
  have hle : p i + p j ≤ ∑ k, p k := by
    rw [← Finset.sum_pair hji.symm]
    exact Finset.sum_le_univ_sum_of_nonneg fun k => (hp_pos k).le
  exact ⟨hp_pos i, by linarith [hp_pos j]⟩

/-- In a race with at least three cars and strictly positive win probabilities summing to $1$, the
win probabilities of any two distinct cars sum to strictly less than $1$. -/
theorem add_lt_one_of_pos_of_sum_eq_one {ι : Type*} [Fintype ι]
    (hcard : 3 ≤ Fintype.card ι) {p : ι → ℝ} (hp_pos : ∀ i, 0 < p i)
    (hp_sum : ∑ i, p i = 1) {i j : ι} (hij : i ≠ j) : p i + p j < 1 := by
  classical
  have hcard_erase : 0 < ((Finset.univ.erase j).erase i).card := by
    rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hij, Finset.mem_univ i⟩),
      Finset.card_erase_of_mem (Finset.mem_univ j), Finset.card_univ]
    omega
  obtain ⟨k, hk⟩ := Finset.card_pos.mp hcard_erase
  have hki : k ≠ i := (Finset.mem_erase.mp hk).1
  have hkj : k ≠ j := (Finset.mem_erase.mp (Finset.mem_erase.mp hk).2).1
  have hsum3 : ∑ m ∈ ({i, j, k} : Finset ι), p m = p i + p j + p k := by
    rw [Finset.sum_insert (by simp [hij, hki.symm]),
      Finset.sum_pair hkj.symm]
    ring
  have hle : p i + p j + p k ≤ 1 := by
    rw [← hp_sum, ← hsum3]
    exact Finset.sum_le_univ_sum_of_nonneg fun m => (hp_pos m).le
  linarith [hp_pos k]

/-- In a race with at least three cars and strictly positive win probabilities summing to $1$, the
standard normal quantiles of any two distinct cars sum to a strictly negative number:
$$\Phi^{-1}(p_i) + \Phi^{-1}(p_j) < 0 \quad (i \ne j).$$ -/
theorem quantile_add_quantile_neg_of_ne {ι : Type*} [Fintype ι]
    (hcard : 3 ≤ Fintype.card ι) {p : ι → ℝ} (hp_pos : ∀ i, 0 < p i)
    (hp_sum : ∑ i, p i = 1) {i j : ι} (hij : i ≠ j) :
    (gaussianReal 0 1).quantile (p i) + (gaussianReal 0 1).quantile (p j) < 0 := by
  have hpi : p i ∈ Ioo 0 1 := mem_Ioo_of_pos_of_sum_eq_one (by omega) hp_pos hp_sum i
  have hpj : p j ∈ Ioo 0 1 := mem_Ioo_of_pos_of_sum_eq_one (by omega) hp_pos hp_sum j
  have hpj' : 1 - p j ∈ Ioo 0 1 := ⟨by linarith [hpj.2], by linarith [hpj.1]⟩
  have hlt : p i < 1 - p j := by
    linarith [add_lt_one_of_pos_of_sum_eq_one hcard hp_pos hp_sum hij]
  have hq : (gaussianReal 0 1).quantile (p i) < (gaussianReal 0 1).quantile (1 - p j) :=
    strictMonoOn_quantile_gaussianReal_zero_one hpi hpj' hlt
  rw [quantile_gaussianReal_zero_one_one_sub hpj] at hq
  linarith

/-- For any race with $n \ge 3$ cars and strictly positive win probabilities $p_1, \dots, p_n$
summing to $1$, the denominator $\sum_{i=1}^n \Phi^{-1}(p_i)$ of Equation (4) is strictly
negative. -/
theorem sum_quantile_gaussianReal_zero_one_neg {ι : Type*} [Fintype ι]
    (hcard : 3 ≤ Fintype.card ι) {p : ι → ℝ} (hp_pos : ∀ i, 0 < p i)
    (hp_sum : ∑ i, p i = 1) :
    ∑ i, (gaussianReal 0 1).quantile (p i) < 0 := by
  classical
  by_cases h : ∃ j, 0 ≤ (gaussianReal 0 1).quantile (p j)
  · obtain ⟨j, hj⟩ := h
    rw [← Finset.add_sum_erase Finset.univ (fun i => (gaussianReal 0 1).quantile (p i))
      (Finset.mem_univ j)]
    have hne : (Finset.univ.erase j : Finset ι).Nonempty := by
      rw [ ← Finset.card_pos, Finset.card_erase_of_mem (Finset.mem_univ j), Finset.card_univ]
      omega
    have hsum_lt :
        ∑ i ∈ Finset.univ.erase j, (gaussianReal 0 1).quantile (p i) <
          ∑ _i ∈ Finset.univ.erase j, -(gaussianReal 0 1).quantile (p j) := by
      refine Finset.sum_lt_sum_of_nonempty hne fun i hi => ?_
      have hij : i ≠ j := (Finset.mem_erase.mp hi).1
      linarith [quantile_add_quantile_neg_of_ne hcard hp_pos hp_sum hij]
    rw [Finset.sum_const, nsmul_eq_mul, Finset.card_erase_of_mem (Finset.mem_univ j),
      Finset.card_univ] at hsum_lt
    have hcard_ge : (2 : ℝ) ≤ ((Fintype.card ι - 1 : ℕ) : ℝ) := by
      exact_mod_cast (by omega : 2 ≤ Fintype.card ι - 1)
    nlinarith
  · push Not at h
    have hne : (Finset.univ : Finset ι).Nonempty :=
      Finset.univ_nonempty_iff.mpr (Fintype.card_pos_iff.mp (by omega))
    exact Finset.sum_neg (fun i _ => h i) hne

/-- For any race with $n \ge 3$ cars and strictly positive win probabilities summing to $1$, the
implied homoscedastic standard deviation $\sigma$ from Equation (4) is strictly positive. -/
theorem impliedRankStd_pos {ι : Type*} [Fintype ι]
    (hcard : 3 ≤ Fintype.card ι) {p : ι → ℝ} (hp_pos : ∀ i, 0 < p i)
    (hp_sum : ∑ i, p i = 1) :
    0 < impliedRankStd p := by
  rw [impliedRankStd_def]
  have hden : ∑ i, (gaussianReal 0 1).quantile (p i) < 0 :=
    sum_quantile_gaussianReal_zero_one_neg hcard hp_pos hp_sum
  have hcard_real : (3 : ℝ) ≤ (Fintype.card ι : ℝ) := by exact_mod_cast hcard
  have hnum : (Fintype.card ι : ℝ) - (Fintype.card ι : ℝ) ^ 2 / 2 < 0 := by
    nlinarith
  exact div_pos_of_neg_of_neg hnum hden

/-- Whenever $\sum_{i=1}^n \Phi^{-1}(p_i) \ne 0$, the implied expected ranks `impliedRankMean p i`
sum to $\frac{n(n+1)}{2}$ (Section 3, Equation (4)). -/
theorem sum_impliedRankMean_eq {ι : Type*} [Fintype ι] {p : ι → ℝ}
    (hsum : ∑ i, (gaussianReal 0 1).quantile (p i) ≠ 0) :
    ∑ i, impliedRankMean p i = (Fintype.card ι : ℝ) * ((Fintype.card ι : ℝ) + 1) / 2 := by
  simp only [impliedRankMean_eq, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
    nsmul_eq_mul, ← Finset.mul_sum, impliedRankStd_def, div_mul_cancel₀ _ hsum]
  ring

/-- For any race with $n \ge 3$ cars and strictly positive win probabilities summing to $1$, the
implied expected ranks sum to $\frac{n(n+1)}{2}$ (Section 3, Equation (4)). -/
theorem sum_impliedRankMean_eq_of_simplex {ι : Type*} [Fintype ι]
    (hcard : 3 ≤ Fintype.card ι) {p : ι → ℝ} (hp_pos : ∀ i, 0 < p i)
    (hp_sum : ∑ i, p i = 1) :
    ∑ i, impliedRankMean p i = (Fintype.card ι : ℝ) * ((Fintype.card ι : ℝ) + 1) / 2 :=
  sum_impliedRankMean_eq (sum_quantile_gaussianReal_zero_one_neg hcard hp_pos hp_sum).ne

/-- For any race with $n \ge 3$ cars and strictly positive win probabilities summing to $1$, the
implied regression parameters `(impliedRankMean p i, impliedRankStd p)` reproduce the win
probability $p_i$ of every car $i$ under Equation (2). -/
@[simp]
theorem rankWinProb_impliedRankMean {ι : Type*} [Fintype ι]
    (hcard : 3 ≤ Fintype.card ι) {p : ι → ℝ} (hp_pos : ∀ i, 0 < p i)
    (hp_sum : ∑ i, p i = 1) (i : ι) :
    rankWinProb (impliedRankMean p i) (impliedRankStd p) = p i :=
  rankWinProb_rankMeanOfProb (impliedRankStd_pos hcard hp_pos hp_sum).ne'
    (mem_Ioo_of_pos_of_sum_eq_one (by omega) hp_pos hp_sum i)

/-- Uniqueness theorem for Section 3, Equations (3)–(4): for $n \ge 3$ cars and strictly positive
win probabilities $p_i$ summing to $1$, a homoscedastic parameter pair $(\mu, \sigma)$ with
$\sigma \ne 0$ satisfies $\Phi((1.5 - \mu_i) / \sigma) = p_i$ for all $i$ and
$\sum_{i=1}^n \mu_i = \frac{n(n+1)}{2}$ if and only if $\mu_i$ and $\sigma$ are given by
`impliedRankMean p` and `impliedRankStd p`. -/
theorem eq_impliedRankMean_and_std_iff {ι : Type*} [Fintype ι]
    (hcard : 3 ≤ Fintype.card ι) {p : ι → ℝ} (hp_pos : ∀ i, 0 < p i)
    (hp_sum : ∑ i, p i = 1) {μ : ι → ℝ} {σ : ℝ} (hσ : σ ≠ 0) :
    (∀ i, rankWinProb (μ i) σ = p i) ∧
        (∑ i, μ i = (Fintype.card ι : ℝ) * ((Fintype.card ι : ℝ) + 1) / 2) ↔
      (∀ i, μ i = impliedRankMean p i) ∧ σ = impliedRankStd p := by
  constructor
  · rintro ⟨hprob, hsum⟩
    have hμ : ∀ i, μ i = rankMeanOfProb σ (p i) := fun i =>
      (rankWinProb_eq_iff hσ (mem_Ioo_of_pos_of_sum_eq_one (by omega) hp_pos hp_sum i)).mp
        (hprob i)
    have hsum' : ∑ i, μ i =
        (Fintype.card ι : ℝ) * (3 / 2) - σ * ∑ i, (gaussianReal 0 1).quantile (p i) := by
      simp only [hμ, rankMeanOfProb_def, Finset.sum_sub_distrib, Finset.sum_const,
        Finset.card_univ, nsmul_eq_mul, ← Finset.mul_sum]
    have hq_ne : ∑ i, (gaussianReal 0 1).quantile (p i) ≠ 0 :=
      (sum_quantile_gaussianReal_zero_one_neg hcard hp_pos hp_sum).ne
    have hσ_eq : σ = impliedRankStd p := by
      rw [impliedRankStd_def, eq_div_iff hq_ne]
      linarith
    refine ⟨fun i => ?_, hσ_eq⟩
    rw [hμ i, hσ_eq, impliedRankMean_def]
  · rintro ⟨hμ, rfl⟩
    refine ⟨fun i => ?_, ?_⟩
    · rw [hμ i, rankWinProb_impliedRankMean hcard hp_pos hp_sum i]
    · simp_rw [hμ]
      exact sum_impliedRankMean_eq_of_simplex hcard hp_pos hp_sum

/-- Boundary case $n = 2$ for Equation (4): for a two-car race with strictly positive win
probabilities summing to $1$, $\Phi^{-1}(p_1) + \Phi^{-1}(p_2) = 0$ by the reflection symmetry
$\Phi^{-1}(1 - p) = -\Phi^{-1}(p)$. -/
theorem sum_quantile_eq_zero_of_card_two {ι : Type*} [Fintype ι]
    (hcard : Fintype.card ι = 2) {p : ι → ℝ} (hp_pos : ∀ i, 0 < p i)
    (hp_sum : ∑ i, p i = 1) :
    ∑ i, (gaussianReal 0 1).quantile (p i) = 0 := by
  classical
  have hcard' : (Finset.univ : Finset ι).card = 2 := by rwa [Finset.card_univ]
  obtain ⟨a, b, hab, huniv⟩ := Finset.card_eq_two.mp hcard'
  have hpa : p a ∈ Ioo 0 1 := mem_Ioo_of_pos_of_sum_eq_one (by omega) hp_pos hp_sum a
  have hsum_ab : p a + p b = 1 := by
    rw [← hp_sum, huniv, Finset.sum_pair hab]
  have hpb : p b = 1 - p a := by linarith
  rw [huniv, Finset.sum_pair hab, hpb, quantile_gaussianReal_zero_one_one_sub hpa, add_neg_cancel]

/-- Boundary case $n = 2$ for Equations (3)–(4): in a two-car race with strictly positive win
probabilities summing to $1$, the expected ranks $\mu_i = 1.5 - \sigma \Phi^{-1}(p_i)$ sum to
$\frac{2(2+1)}{2} = 3$ for **every** $\sigma \in \mathbb{R}$. -/
theorem sum_rankMeanOfProb_eq_three_of_card_two {ι : Type*} [Fintype ι]
    (hcard : Fintype.card ι = 2) {p : ι → ℝ} (hp_pos : ∀ i, 0 < p i)
    (hp_sum : ∑ i, p i = 1) (σ : ℝ) :
    ∑ i, rankMeanOfProb σ (p i) = 3 := by
  simp only [rankMeanOfProb_def, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
    hcard, nsmul_eq_mul, ← Finset.mul_sum, sum_quantile_eq_zero_of_card_two hcard hp_pos hp_sum]
  norm_num

/-! ### Section 5: Distilling Driver-Level Effects (Equation (5)) -/

/-- The point estimate $0.2160 = 216 / 1000$ for the second-driver dummy coefficient in the
stepwise rank regression reported in Section 4, Table 3 (line 261). -/
noncomputable def secondDriverEstimate : ℝ := 216 / 1000

/-- Defining formula for `Papers.arxiv_2312_14637.secondDriverEstimate`. -/
theorem secondDriverEstimate_def : secondDriverEstimate = 216 / 1000 := (rfl)

/-- The half-width $0.797 = 797 / 1000$ of the 95% confidence interval for the second-driver term
in Section 5, Equation (5). -/
noncomputable def secondDriverHalfWidth : ℝ := 797 / 1000

/-- Defining formula for `Papers.arxiv_2312_14637.secondDriverHalfWidth`. -/
theorem secondDriverHalfWidth_def : secondDriverHalfWidth = 797 / 1000 := (rfl)

/-- The lower bound $-0.581 = -581 / 1000$ of the 95% confidence interval for the second-driver
regression coefficient in Section 5, Equation (5). -/
noncomputable def secondDriverCIMin : ℝ := -581 / 1000

/-- Defining formula for `Papers.arxiv_2312_14637.secondDriverCIMin`. -/
theorem secondDriverCIMin_def : secondDriverCIMin = -581 / 1000 := (rfl)

/-- The upper bound $1.013 = 1013 / 1000$ of the 95% confidence interval for the second-driver
regression coefficient in Section 5, Equation (5). -/
noncomputable def secondDriverCIMax : ℝ := 1013 / 1000

/-- Defining formula for `Papers.arxiv_2312_14637.secondDriverCIMax`. -/
theorem secondDriverCIMax_def : secondDriverCIMax = 1013 / 1000 := (rfl)

/-- The lower endpoint $-0.581$ of the 95% confidence interval in Equation (5)
is the point estimate $0.216$ minus the half-width $0.797$. -/
theorem secondDriverCIMin_eq_sub :
    secondDriverCIMin = secondDriverEstimate - secondDriverHalfWidth := by
  rw [secondDriverCIMin_def, secondDriverEstimate_def, secondDriverHalfWidth_def]
  norm_num

/-- The upper endpoint $1.013$ of the 95% confidence interval in Equation (5)
is the point estimate $0.216$ plus the half-width $0.797$. -/
theorem secondDriverCIMax_eq_add :
    secondDriverCIMax = secondDriverEstimate + secondDriverHalfWidth := by
  rw [secondDriverCIMax_def, secondDriverEstimate_def, secondDriverHalfWidth_def]
  norm_num

/-- The upper confidence bound $1.013$ in Equation (5) exceeds the adjacent-rank
spacing threshold $1$ (Section 5, lines 287–289). -/
theorem one_lt_secondDriverCIMax : 1 < secondDriverCIMax := by
  rw [secondDriverCIMax_def]
  norm_num

/-- In the pure car-ordered grid baseline of Section 5 (line 287), where race orderings are
completely determined by constructor quality, the lead driver of the $(m+1)$-th best team
($m : \mathbb{N}$, 0-indexed) occupies rank $2m + 1$ (positions $1, 3, 5, \dots$). -/
noncomputable def carOrderedLeadRank (m : ℕ) : ℝ := 2 * (m : ℝ) + 1

/-- Defining formula for `Papers.arxiv_2312_14637.carOrderedLeadRank`. -/
theorem carOrderedLeadRank_def (m : ℕ) : carOrderedLeadRank m = 2 * (m : ℝ) + 1 := (rfl)

/-- In the pure car-ordered grid baseline of Section 5 (line 287), the second driver of the
$(m+1)$-th best team ($m : \mathbb{N}$, 0-indexed) occupies rank $2m + 2$
(positions $2, 4, 6, \dots$). -/
noncomputable def carOrderedSecondRank (m : ℕ) : ℝ := 2 * (m : ℝ) + 2

/-- Defining formula for `Papers.arxiv_2312_14637.carOrderedSecondRank`. -/
theorem carOrderedSecondRank_def (m : ℕ) : carOrderedSecondRank m = 2 * (m : ℝ) + 2 := (rfl)

/-- In the pure car-ordered grid baseline, the rank difference between a team's second driver and
lead driver is identically $1$ (Section 5, line 287). -/
@[simp]
theorem carOrderedSecondRank_sub_carOrderedLeadRank (m : ℕ) :
    carOrderedSecondRank m - carOrderedLeadRank m = 1 := by
  rw [carOrderedSecondRank_def, carOrderedLeadRank_def]
  ring

/-- In the pure car-ordered grid baseline, the rank difference between the lead driver of the
next-best team $(m + 1)$ and the second driver of team $m$ is identically $1$: thus a teammate
average ranking difference exceeding $1$ shifts the lead driver ahead of the next-best car on the
grid (Section 5, line 287). -/
@[simp]
theorem carOrderedLeadRank_succ_sub_carOrderedSecondRank (m : ℕ) :
    carOrderedLeadRank (m + 1) - carOrderedSecondRank m = 1 := by
  rw [carOrderedLeadRank_def, carOrderedSecondRank_def]
  push_cast
  ring

/-- The difference $\mu_j - \mu_i$ between the implied expected ranks of two drivers $j$ and $i$
equals the implied standard deviation $\sigma$ times the difference of their standard normal
quantiles $\Phi^{-1}(p_i) - \Phi^{-1}(p_j)$ (Section 3, Eq. (3) and Section 5, line 289). -/
theorem impliedRankMean_sub_impliedRankMean {ι : Type*} [Fintype ι]
    (p : ι → ℝ) (i j : ι) :
    impliedRankMean p j - impliedRankMean p i =
      impliedRankStd p *
        ((gaussianReal 0 1).quantile (p i) - (gaussianReal 0 1).quantile (p j)) := by
  rw [impliedRankMean_eq, impliedRankMean_eq]
  ring

/-- For $n \ge 3$ cars with strictly positive win probabilities summing to $1$, driver $i$ has a
strictly better (smaller) implied expected rank $\mu_i < \mu_j$ than driver $j$ if and only if
driver $i$ has a strictly higher win probability $p_j < p_i$. -/
theorem impliedRankMean_lt_impliedRankMean_iff {ι : Type*} [Fintype ι]
    (hcard : 3 ≤ Fintype.card ι) {p : ι → ℝ} (hp_pos : ∀ k, 0 < p k)
    (hp_sum : ∑ k, p k = 1) (i j : ι) :
    impliedRankMean p i < impliedRankMean p j ↔ p j < p i := by
  have hσ : 0 < impliedRankStd p := impliedRankStd_pos hcard hp_pos hp_sum
  have hpi : p i ∈ Ioo 0 1 := mem_Ioo_of_pos_of_sum_eq_one (by omega) hp_pos hp_sum i
  have hpj : p j ∈ Ioo 0 1 := mem_Ioo_of_pos_of_sum_eq_one (by omega) hp_pos hp_sum j
  rw [← sub_pos, impliedRankMean_sub_impliedRankMean, mul_pos_iff_of_pos_left hσ, sub_pos,
    strictMonoOn_quantile_gaussianReal_zero_one.lt_iff_lt hpj hpi]

/-- Criterion for a teammate implied rank difference $\mu_j - \mu_i$ to exceed a threshold $\tau$
(such as the upper confidence limit $\tau = 1.013$ in Section 5, Equation (5)):
for $n \ge 3$ cars with strictly positive win probabilities summing to $1$,
$$\tau < \mu_j - \mu_i \iff \frac{\tau}{\sigma} < \Phi^{-1}(p_i) - \Phi^{-1}(p_j).$$ -/
theorem lt_impliedRankMean_sub_iff {ι : Type*} [Fintype ι]
    (hcard : 3 ≤ Fintype.card ι) {p : ι → ℝ} (hp_pos : ∀ k, 0 < p k)
    (hp_sum : ∑ k, p k = 1) (i j : ι) (τ : ℝ) :
    τ < impliedRankMean p j - impliedRankMean p i ↔
      τ / impliedRankStd p <
        (gaussianReal 0 1).quantile (p i) - (gaussianReal 0 1).quantile (p j) := by
  have hσ : 0 < impliedRankStd p := impliedRankStd_pos hcard hp_pos hp_sum
  rw [impliedRankMean_sub_impliedRankMean, div_lt_iff₀' hσ]

end Papers.arxiv_2312_14637
