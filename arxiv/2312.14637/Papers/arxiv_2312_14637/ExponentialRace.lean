module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
John Fry, Tom Brighton, and Silvio Fanzon, "Faster identification of faster Formula 1 drivers
via time-rank duality", arXiv:2312.14637 (v2), https://arxiv.org/abs/2312.14637 (Economics
Letters, 237, 111671, 2024, https://doi.org/10.1016/j.econlet.2024.111671). Original paper
copyright (c) 2023-2024 John Fry, Tom Brighton, and Silvio Fanzon, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is
implied. See README.md. -/

public import Papers.arxiv_2312_14637.WeibullRace

/-!
# Exponential Formula 1 races, winning probabilities, and bookmakers' odds calibration

This module formalizes Section 2 of Fry, Brighton, and Fanzon (`arXiv:2312.14637v2`), modeling a
Formula 1 race with $n$ cars whose finishing times $T_1, \dots, T_n$ are independent exponential
random variables with positive rate parameters $\lambda_1, \dots, \lambda_n$.

Following the Appendix of the source paper (line 298), Proposition 1 is derived directly on
Mathlib's `ProbabilityTheory.expMeasure` as the unit-shape specialization $k = 1$ of Proposition 2
(`WeibullRace.lean`) via `rateWeibullMeasure_one_eq_expMeasure`. We then formalize
the closed-form race-winning probability $\lambda_j / \sum_i \lambda_i$, the Residual Sum of
Squares (RSS) calibration objective (Section 2, Equation (1)), scale-invariance and exact zero-RSS
recovery of rate parameters up to a positive multiplicative constant, and the conversion of
bookmakers' fractional odds into raw and Štrumbelj-renormalized implied winning probabilities.

## Main declarations

* `hasLaw_min_expMeasure`, `hasLaw_finsetInf_expMeasure`:
  Proposition 1(i), showing that the minimum of independent exponential random variables with rates
  $\lambda_i > 0$ is exponentially distributed with rate $\sum_i \lambda_i$.
* `Papers.arxiv_2312_14637.measureReal_le_of_indepFun_expMeasure`,
  `measureReal_lt_of_indepFun_expMeasure`: Proposition 1(ii), showing that for
  independent $X \sim \exp(\lambda_X)$ and $Y \sim \exp(\lambda_Y)$,
  $\Pr(X \le Y) = \Pr(X < Y) = \lambda_X / (\lambda_X + \lambda_Y)$.
* `Papers.arxiv_2312_14637.measureReal_forall_le_expMeasure`,
  `measureReal_le_min_expMeasure`: Proposition 1(iii), giving the closed-form
  race-winning probability $\Pr(\text{Car } j \text{ wins}) = \lambda_j / \sum_i \lambda_i$.
* `expRaceMeasure`: canonical product probability measure on `ι → ℝ` witnessing
  jointly independent exponential finishing times.
* `Papers.arxiv_2312_14637.raceWinProb`: the closed-form race-winning probability function
  $\lambda_j / \sum_i \lambda_i$, together with simplex properties (`raceWinProb_pos`,
  `raceWinProb_lt_one`, `sum_raceWinProb`) and scale invariance (`raceWinProb_const_mul`).
* `Papers.arxiv_2312_14637.raceWinRSS`: the Residual Sum of Squares
  $\mathrm{RSS}(\lambda, p) = \sum_i (\lambda_i / \sum_j \lambda_j - p_i)^2$ from Equation (1),
  together with nonnegativity, scale invariance, and exact zero-residual characterizations
  (`raceWinRSS_eq_zero_iff`, `raceWinRSS_eq_zero_iff_eq_sum_mul`,
  `raceWinRSS_const_mul_self_eq_zero`).
* `oddsToRawProb`, `oddsToImpliedProb`: conversion of
  fractional bookmakers' odds $o$ via $(1 - p) / p = o \iff p = (1 + o)^{-1}$ (including the
  explicit 25/1 Lewis Hamilton calibration check) and Štrumbelj renormalization to implied winning
  probabilities summing to $1$.

## Source correspondence

* Section 2, lines 86–120, and Appendix, line 298 (`arXiv:2312.14637v2`):
  * Proposition 1(i) (lines 95–98): `Papers.arxiv_2312_14637.hasLaw_min_expMeasure`,
    `Papers.arxiv_2312_14637.hasLaw_finsetInf_expMeasure`.
  * Proposition 1(ii) (lines 99–102):
    `Papers.arxiv_2312_14637.measureReal_le_of_indepFun_expMeasure`,
    `Papers.arxiv_2312_14637.measureReal_lt_of_indepFun_expMeasure`.
  * Proposition 1(iii) (lines 103–107):
    `Papers.arxiv_2312_14637.measureReal_forall_le_expMeasure`,
    `Papers.arxiv_2312_14637.measureReal_le_min_expMeasure`,
    `Papers.arxiv_2312_14637.measureReal_forall_le_expMeasure_eq_raceWinProb`.
  * Equation (1) (line 113): `Papers.arxiv_2312_14637.raceWinRSS`,
    `Papers.arxiv_2312_14637.raceWinRSS_eq_zero_iff`,
    `Papers.arxiv_2312_14637.raceWinRSS_eq_zero_iff_eq_sum_mul`,
    `Papers.arxiv_2312_14637.raceWinRSS_const_mul_self_eq_zero`.
  * Bookmakers' odds conversion and Štrumbelj renormalization (lines 116–120):
    `oddsToRawProb`, `one_sub_div_eq_iff_eq_oddsToRawProb`,
    `oddsToRawProb_twenty_five`, `lewisHamilton_odds_check`,
    `Papers.arxiv_2312_14637.oddsToImpliedProb`, `Papers.arxiv_2312_14637.sum_oddsToImpliedProb`,
    `Papers.arxiv_2312_14637.raceWinRSS_oddsToRawProb_eq_zero`.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Set

namespace Papers.arxiv_2312_14637

/-! ### Proposition 1: Exponential race finishing times as the $k = 1$ Weibull specialization -/

section Proposition1

variable {Ω ι : Type*} [MeasurableSpace Ω] {P : Measure Ω} {T : ι → Ω → ℝ} {lam : ι → ℝ}

/-- **Proposition 1(i)** (`arXiv:2312.14637v2`, Section 2, lines 95–98): if $T_1, \dots, T_n$ are
independent and exponentially distributed with positive parameters $\lambda_1, \dots, \lambda_n$,
then $\min_i T_i \sim \exp(\sum_i \lambda_i)$. Derived as the $k = 1$ special case of
Proposition 2(i). -/
theorem hasLaw_min_expMeasure [Fintype ι] [Nonempty ι]
    (hindep : iIndepFun T P)
    (hlaw : ∀ i, HasLaw (T i) (expMeasure (lam i)) P)
    (hlam : ∀ i, 0 < lam i) :
    HasLaw (fun ω ↦ Finset.univ.inf' Finset.univ_nonempty (fun i ↦ T i ω))
      (expMeasure (∑ i, lam i)) P := by
  rw [← rateWeibullMeasure_one_eq_expMeasure]
  refine hasLaw_min_rateWeibullMeasure hindep (fun i ↦ ?_) hlam zero_lt_one
  rw [rateWeibullMeasure_one_eq_expMeasure]
  exact hlaw i

/-- For any nonempty finite index set $s$, the minimum $\inf'_{i \in s} T_i$ of independent
exponential random variables with rates $\lambda_i > 0$ has law $\exp(\sum_{i \in s} \lambda_i)$. -/
theorem hasLaw_finsetInf_expMeasure {s : Finset ι} (hs : s.Nonempty)
    (hindep : iIndepFun T P)
    (hlaw : ∀ i, HasLaw (T i) (expMeasure (lam i)) P)
    (hlam : ∀ i, 0 < lam i) :
    HasLaw (fun ω ↦ s.inf' hs (fun i ↦ T i ω))
      (expMeasure (∑ i ∈ s, lam i)) P := by
  rw [← rateWeibullMeasure_one_eq_expMeasure]
  refine hasLaw_finsetInf_rateWeibullMeasure hs hindep (fun i ↦ ?_) hlam zero_lt_one
  rw [rateWeibullMeasure_one_eq_expMeasure]
  exact hlaw i

variable {X Y : Ω → ℝ} {lamX lamY : ℝ}

/-- **Proposition 1(ii)** (`arXiv:2312.14637v2`, Section 2, lines 99–102): if
$X \sim \exp(\lambda_X)$ and $Y \sim \exp(\lambda_Y)$ are independent with
$\lambda_X, \lambda_Y > 0$, then $\Pr(X \le Y) = \lambda_X / (\lambda_X + \lambda_Y)$. Derived as
the $k = 1$ special case of Proposition 2(ii). -/
theorem measureReal_le_of_indepFun_expMeasure
    (hXY : IndepFun X Y P)
    (hX : HasLaw X (expMeasure lamX) P)
    (hY : HasLaw Y (expMeasure lamY) P)
    (hlamX : 0 < lamX) (hlamY : 0 < lamY) :
    P.real {ω | X ω ≤ Y ω} = lamX / (lamX + lamY) := by
  rw [← rateWeibullMeasure_one_eq_expMeasure] at hX hY
  exact measureReal_le_of_indepFun_rateWeibullMeasure hXY hX hY hlamX hlamY zero_lt_one

/-- Strict-inequality companion to Proposition 1(ii): for independent $X \sim \exp(\lambda_X)$ and
$Y \sim \exp(\lambda_Y)$ with $\lambda_X, \lambda_Y > 0$,
$\Pr(X < Y) = \lambda_X / (\lambda_X + \lambda_Y)$. -/
theorem measureReal_lt_of_indepFun_expMeasure
    (hXY : IndepFun X Y P)
    (hX : HasLaw X (expMeasure lamX) P)
    (hY : HasLaw Y (expMeasure lamY) P)
    (hlamX : 0 < lamX) (hlamY : 0 < lamY) :
    P.real {ω | X ω < Y ω} = lamX / (lamX + lamY) := by
  rw [← rateWeibullMeasure_one_eq_expMeasure] at hX hY
  exact measureReal_lt_of_indepFun_rateWeibullMeasure hXY hX hY hlamX hlamY zero_lt_one

/-- **Proposition 1(iii)** (`arXiv:2312.14637v2`, Section 2, lines 103–107): in a Formula 1 race
with finitely many cars whose finishing times $T_i \sim \exp(\lambda_i)$ are independent with
$\lambda_i > 0$, the probability that car $j$ wins ($\forall i, T_j \le T_i$) is
$\lambda_j / \sum_i \lambda_i$. Derived as the $k = 1$ special case of Proposition 2(iii). -/
theorem measureReal_forall_le_expMeasure [Fintype ι] (j : ι)
    (hindep : iIndepFun T P)
    (hlaw : ∀ i, HasLaw (T i) (expMeasure (lam i)) P)
    (hlam : ∀ i, 0 < lam i) :
    P.real {ω | ∀ i, T j ω ≤ T i ω} = lam j / ∑ i, lam i := by
  refine measureReal_forall_le_rateWeibullMeasure (k := 1) j hindep (fun i ↦ ?_) hlam zero_lt_one
  rw [rateWeibullMeasure_one_eq_expMeasure]
  exact hlaw i

/-- Minimum-form formulation of Proposition 1(iii): in a nonempty finite race with independent
exponential finishing times $T_i \sim \exp(\lambda_i)$ ($\lambda_i > 0$), the probability that
$T_j \le \min_i T_i$ is $\lambda_j / \sum_i \lambda_i$. -/
theorem measureReal_le_min_expMeasure [Fintype ι] [Nonempty ι] (j : ι)
    (hindep : iIndepFun T P)
    (hlaw : ∀ i, HasLaw (T i) (expMeasure (lam i)) P)
    (hlam : ∀ i, 0 < lam i) :
    P.real {ω | T j ω ≤ Finset.univ.inf' Finset.univ_nonempty (fun i ↦ T i ω)} =
      lam j / ∑ i, lam i := by
  refine measureReal_le_min_rateWeibullMeasure (k := 1) j hindep (fun i ↦ ?_) hlam zero_lt_one
  rw [rateWeibullMeasure_one_eq_expMeasure]
  exact hlaw i

end Proposition1

/-! ### Canonical product probability space for an exponential race -/

section CanonicalExpRace

variable {ι : Type*} [Fintype ι] {lam : ι → ℝ}

/-- The canonical product measure on `ι → ℝ` under which car $i$'s finishing time is independently
distributed according to `expMeasure (lam i)`. -/
def expRaceMeasure (lam : ι → ℝ) : Measure (ι → ℝ) :=
  Measure.pi (fun i ↦ expMeasure (lam i))

/-- Defining equation for `expRaceMeasure` as the product measure of the marginal `expMeasure`
laws. -/
theorem expRaceMeasure_def (lam : ι → ℝ) :
    expRaceMeasure lam = Measure.pi (fun i ↦ expMeasure (lam i)) := by
  rfl

/-- At unit shape $k = 1$, the canonical Weibull race measure `rateWeibullRaceMeasure lam 1`
coincides with `expRaceMeasure lam`. -/
@[simp]
theorem expRaceMeasure_eq_rateWeibullRaceMeasure_one (lam : ι → ℝ) :
    expRaceMeasure lam = rateWeibullRaceMeasure lam 1 := by
  simp [expRaceMeasure_def, rateWeibullRaceMeasure_def]

/-- For positive rates $\lambda_i > 0$, `expRaceMeasure lam` is a probability measure on
`ι → ℝ`. -/
theorem isProbabilityMeasure_expRaceMeasure (hlam : ∀ i, 0 < lam i) :
    IsProbabilityMeasure (expRaceMeasure lam) := by
  rw [expRaceMeasure_eq_rateWeibullRaceMeasure_one]
  exact isProbabilityMeasure_rateWeibullRaceMeasure hlam zero_lt_one

/-- Under `expRaceMeasure lam`, the coordinate projections `ω ↦ ω i` are mutually independent. -/
theorem iIndepFun_eval_expRaceMeasure (hlam : ∀ i, 0 < lam i) :
    iIndepFun (fun i (ω : ι → ℝ) ↦ ω i) (expRaceMeasure lam) := by
  rw [expRaceMeasure_eq_rateWeibullRaceMeasure_one]
  exact iIndepFun_eval_rateWeibullRaceMeasure hlam zero_lt_one

/-- Under `expRaceMeasure lam`, each coordinate projection `ω ↦ ω i` has law
`expMeasure (lam i)`. -/
theorem hasLaw_eval_expRaceMeasure (hlam : ∀ i, 0 < lam i) (i : ι) :
    HasLaw (fun (ω : ι → ℝ) ↦ ω i) (expMeasure (lam i)) (expRaceMeasure lam) := by
  rw [expRaceMeasure_eq_rateWeibullRaceMeasure_one, ← rateWeibullMeasure_one_eq_expMeasure]
  exact hasLaw_eval_rateWeibullRaceMeasure hlam zero_lt_one i

/-- Under the canonical product measure `expRaceMeasure lam`, the probability that car $j$ has the
minimum finishing time among all cars is $\lambda_j / \sum_i \lambda_i$. -/
theorem measureReal_forall_le_expRaceMeasure (j : ι) (hlam : ∀ i, 0 < lam i) :
    (expRaceMeasure lam).real {ω | ∀ i, ω j ≤ ω i} = lam j / ∑ i, lam i := by
  rw [expRaceMeasure_eq_rateWeibullRaceMeasure_one]
  exact measureReal_forall_le_rateWeibullRaceMeasure j hlam zero_lt_one

end CanonicalExpRace

/-! ### Closed-form race-winning probabilities and Residual Sum of Squares (Equation (1)) -/

section Calibration

variable {ι : Type*} [Fintype ι]

/-- The closed-form race-winning probability $\lambda_j / \sum_i \lambda_i$ of car $j$ under
rate parameters $\lambda$ (`arXiv:2312.14637v2`, Proposition 1(iii) and Proposition 2(iii)). -/
def raceWinProb (lam : ι → ℝ) (j : ι) : ℝ :=
  lam j / ∑ i, lam i

/-- Defining equation for `raceWinProb`. -/
@[grind =]
theorem raceWinProb_def (lam : ι → ℝ) (j : ι) :
    raceWinProb lam j = lam j / ∑ i, lam i := by
  rfl

/-- If all rates $\lambda_i$ are strictly positive, every car's race-winning probability is
strictly positive. -/
theorem raceWinProb_pos [Nonempty ι] {lam : ι → ℝ} (hlam : ∀ i, 0 < lam i) (j : ι) :
    0 < raceWinProb lam j :=
  div_pos (hlam j) (Finset.sum_pos (fun i _ ↦ hlam i) Finset.univ_nonempty)

/-- In a race with at least two cars and strictly positive rates $\lambda_i > 0$, each car's
winning probability is strictly less than $1$. -/
theorem raceWinProb_lt_one {lam : ι → ℝ} (hcard : 2 ≤ Fintype.card ι)
    (hlam : ∀ i, 0 < lam i) (j : ι) :
    raceWinProb lam j < 1 := by
  classical
  have hne : (Finset.univ.erase j).Nonempty := by
    rw [ ← Finset.card_pos, Finset.card_erase_of_mem (Finset.mem_univ j), Finset.card_univ]
    omega
  have hsum_erase : 0 < ∑ i ∈ Finset.univ.erase j, lam i :=
    Finset.sum_pos (fun i _ ↦ hlam i) hne
  have hlt : lam j < ∑ i, lam i := by
    rw [← Finset.add_sum_erase Finset.univ lam (Finset.mem_univ j)]
    linarith
  have hsum_pos : 0 < ∑ i, lam i := lt_trans (hlam j) hlt
  rw [raceWinProb_def, div_lt_one hsum_pos]
  exact hlt

/-- For a nonempty field of cars with positive rates $\lambda_i > 0$, the closed-form race-winning
probabilities sum to $1$. -/
@[simp]
theorem sum_raceWinProb [Nonempty ι] {lam : ι → ℝ} (hlam : ∀ i, 0 < lam i) :
    ∑ j, raceWinProb lam j = 1 := by
  have hsum_pos : 0 < ∑ i, lam i := Finset.sum_pos (fun i _ ↦ hlam i) Finset.univ_nonempty
  simp_rw [raceWinProb_def, ← Finset.sum_div]
  exact div_self hsum_pos.ne'

/-- The race-winning probabilities are invariant under rescaling the rate vector $\lambda$ by any
nonzero constant $c \ne 0$. -/
@[simp]
theorem raceWinProb_const_mul {lam : ι → ℝ} {c : ℝ} (hc : c ≠ 0) (j : ι) :
    raceWinProb (fun i ↦ c * lam i) j = raceWinProb lam j := by
  rw [raceWinProb_def, raceWinProb_def, ← Finset.mul_sum, mul_div_mul_left _ _ hc]

/-- Proposition 1(iii) expressed directly in terms of `raceWinProb`. -/
theorem measureReal_forall_le_expMeasure_eq_raceWinProb
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {T : ι → Ω → ℝ} {lam : ι → ℝ} (j : ι)
    (hindep : iIndepFun T P)
    (hlaw : ∀ i, HasLaw (T i) (expMeasure (lam i)) P)
    (hlam : ∀ i, 0 < lam i) :
    P.real {ω | ∀ i, T j ω ≤ T i ω} = raceWinProb lam j :=
  measureReal_forall_le_expMeasure j hindep hlaw hlam

/-- Proposition 2(iii) expressed directly in terms of `raceWinProb`, highlighting that the
race-winning probability depends only on the rates $\lambda_i$ and is independent of the common
Weibull shape parameter $k > 0$. -/
theorem measureReal_forall_le_rateWeibullMeasure_eq_raceWinProb
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {T : ι → Ω → ℝ} {lam : ι → ℝ} {k : ℝ} (j : ι)
    (hindep : iIndepFun T P)
    (hlaw : ∀ i, HasLaw (T i) (rateWeibullMeasure (lam i) k) P)
    (hlam : ∀ i, 0 < lam i) (hk : 0 < k) :
    P.real {ω | ∀ i, T j ω ≤ T i ω} = raceWinProb lam j :=
  measureReal_forall_le_rateWeibullMeasure j hindep hlaw hlam hk

/-- The Residual Sum of Squares (RSS) objective from Section 2, Equation (1) (line 113) of
`arXiv:2312.14637v2`, measuring the squared Euclidean discrepancy between the model race-winning
probabilities $\lambda_i / \sum_j \lambda_j$ and target win probabilities $p_i$. -/
def raceWinRSS (lam p : ι → ℝ) : ℝ :=
  ∑ i, (raceWinProb lam i - p i) ^ 2

/-- Defining equation for `raceWinRSS`. -/
theorem raceWinRSS_def (lam p : ι → ℝ) :
    raceWinRSS lam p = ∑ i, (raceWinProb lam i - p i) ^ 2 := by
  rfl

/-- The Residual Sum of Squares `raceWinRSS lam p` is always nonnegative. -/
theorem raceWinRSS_nonneg (lam p : ι → ℝ) : 0 ≤ raceWinRSS lam p :=
  Finset.sum_nonneg fun i _ ↦ sq_nonneg (raceWinProb lam i - p i)

/-- The Residual Sum of Squares is invariant under rescaling the rate vector $\lambda$ by any
nonzero constant $c \ne 0$. -/
@[simp]
theorem raceWinRSS_const_mul {lam p : ι → ℝ} {c : ℝ} (hc : c ≠ 0) :
    raceWinRSS (fun i ↦ c * lam i) p = raceWinRSS lam p := by
  simp [raceWinRSS_def, raceWinProb_const_mul hc]

/-- The Residual Sum of Squares vanishes if and only if the model race-winning probability matches
the target probability $p_i$ for every car $i$. -/
theorem raceWinRSS_eq_zero_iff (lam p : ι → ℝ) :
    raceWinRSS lam p = 0 ↔ ∀ i, raceWinProb lam i = p i := by
  rw [raceWinRSS_def, Finset.sum_eq_zero_iff_of_nonneg (fun i _ ↦ sq_nonneg _)]
  simp [sub_eq_zero]

/-- When the total rate $\sum_j \lambda_j$ is nonzero, `raceWinRSS lam p = 0` if and only if the
rate vector satisfies $\lambda_i = (\sum_j \lambda_j) p_i$ for every car $i$. -/
theorem raceWinRSS_eq_zero_iff_eq_sum_mul {lam p : ι → ℝ} (hsum : ∑ j, lam j ≠ 0) :
    raceWinRSS lam p = 0 ↔ ∀ i, lam i = (∑ j, lam j) * p i := by
  rw [raceWinRSS_eq_zero_iff]
  refine forall_congr' fun i ↦ ?_
  rw [raceWinProb_def, div_eq_iff hsum, mul_comm]

/-- Any nonzero positive or nonvanishing multiple $\lambda_i = c p_i$ ($c \ne 0$) of a probability
vector $p$ summing to $1$ achieves `raceWinRSS = 0`. -/
theorem raceWinRSS_const_mul_self_eq_zero {p : ι → ℝ} {c : ℝ} (hc : c ≠ 0)
    (hp : ∑ i, p i = 1) :
    raceWinRSS (fun i ↦ c * p i) p = 0 := by
  rw [raceWinRSS_const_mul hc, raceWinRSS_eq_zero_iff]
  intro i
  rw [raceWinProb_def, hp, div_one]

/-! ### Bookmakers' fractional odds conversion and Štrumbelj renormalization -/

/-- Conversion of bookmakers' fractional odds $o$ (quoted as $o / 1$, satisfying
$(1 - p) / p = o$) into the unnormalized raw win probability $p = (1 + o)^{-1}$
(`arXiv:2312.14637v2`, Section 2, lines 116–119). -/
def oddsToRawProb (o : ℝ) : ℝ :=
  (1 + o)⁻¹

/-- Defining equation for `oddsToRawProb`. -/
@[grind =]
theorem oddsToRawProb_def (o : ℝ) : oddsToRawProb o = (1 + o)⁻¹ := by
  rfl

/-- For any fractional odds $o > -1$ (in particular, all positive bookmakers' odds $o > 0$), the
raw probability `oddsToRawProb o` is strictly positive. -/
theorem oddsToRawProb_pos {o : ℝ} (ho : -1 < o) : 0 < oddsToRawProb o :=
  inv_pos.mpr (by linarith)

/-- For strictly positive fractional odds $o > 0$, the raw probability `oddsToRawProb o` is
strictly less than $1$. -/
theorem oddsToRawProb_lt_one {o : ℝ} (ho : 0 < o) : oddsToRawProb o < 1 :=
  inv_lt_one_of_one_lt₀ (by linarith)

/-- The raw probability $p = (1 + o)^{-1}$ satisfies the odds identity $(1 - p) / p = o$. -/
@[simp]
theorem one_sub_div_oddsToRawProb {o : ℝ} (ho : -1 < o) :
    (1 - oddsToRawProb o) / oddsToRawProb o = o := by
  have h1 : 1 + o ≠ 0 := by linarith
  rw [oddsToRawProb_def]
  field_simp
  ring

/-- For $p > 0$ and $o > -1$, the bookmakers' odds relation $(1 - p) / p = o$ holds if and only if
$p = (1 + o)^{-1}$ (`arXiv:2312.14637v2`, Section 2, line 118). -/
theorem one_sub_div_eq_iff_eq_oddsToRawProb {p o : ℝ} (hp : 0 < p) (ho : -1 < o) :
    (1 - p) / p = o ↔ p = oddsToRawProb o := by
  have hp0 : p ≠ 0 := hp.ne'
  have ho1 : 1 + o ≠ 0 := by linarith
  rw [oddsToRawProb_def, div_eq_iff hp0]
  constructor
  · intro h
    apply mul_right_cancel₀ ho1
    rw [inv_mul_cancel₀ ho1]
    linarith
  · intro h
    have hmul : p * (1 + o) = 1 := by
      rw [h, inv_mul_cancel₀ ho1]
    linarith

/-- Explicit check from Section 2, line 118 of `arXiv:2312.14637v2`: odds of $25/1$ for a Lewis
Hamilton victory correspond to raw win probability $p = 1/26$. -/
theorem oddsToRawProb_twenty_five : oddsToRawProb 25 = 1 / 26 := by
  rw [oddsToRawProb_def]
  norm_num

/-- Explicit verification of the Lewis Hamilton $25/1$ odds equation
$(1 - p) / p = 25$ at $p = 1/26$ (`arXiv:2312.14637v2`, Section 2, line 118). -/
theorem lewisHamilton_odds_check : (1 - (1 / 26 : ℝ)) / (1 / 26) = 25 := by
  norm_num

/-- Štrumbelj (2014) renormalization of bookmakers' fractional odds $o_1, \dots, o_n$ into implied
race-winning probabilities summing to $1$ (`arXiv:2312.14637v2`, Section 2, line 120, and fourth
column of Table 1). -/
def oddsToImpliedProb (o : ι → ℝ) (i : ι) : ℝ :=
  raceWinProb (fun j ↦ oddsToRawProb (o j)) i

/-- Defining equation for `oddsToImpliedProb`. -/
theorem oddsToImpliedProb_def (o : ι → ℝ) (i : ι) :
    oddsToImpliedProb o i = raceWinProb (fun j ↦ oddsToRawProb (o j)) i := by
  rfl

/-- Every driver's Štrumbelj-renormalized implied winning probability is strictly positive when all
fractional odds satisfy $o_j > -1$. -/
theorem oddsToImpliedProb_pos [Nonempty ι] {o : ι → ℝ} (ho : ∀ j, -1 < o j) (i : ι) :
    0 < oddsToImpliedProb o i :=
  raceWinProb_pos (fun j ↦ oddsToRawProb_pos (ho j)) i

/-- In a race with at least two drivers and fractional odds $o_j > -1$, every driver's implied
winning probability is strictly less than $1$. -/
theorem oddsToImpliedProb_lt_one {o : ι → ℝ} (hcard : 2 ≤ Fintype.card ι)
    (ho : ∀ j, -1 < o j) (i : ι) :
    oddsToImpliedProb o i < 1 :=
  raceWinProb_lt_one hcard (fun j ↦ oddsToRawProb_pos (ho j)) i

/-- The Štrumbelj-renormalized implied winning probabilities sum to $1$ across all drivers
(`arXiv:2312.14637v2`, Section 2, line 120). -/
@[simp]
theorem sum_oddsToImpliedProb [Nonempty ι] {o : ι → ℝ} (ho : ∀ j, -1 < o j) :
    ∑ i, oddsToImpliedProb o i = 1 :=
  sum_raceWinProb (fun j ↦ oddsToRawProb_pos (ho j))

/-- Taking the exponential rate parameters $\lambda_i$ equal to the unnormalized raw odds
probabilities $(1 + o_i)^{-1}$ (or any nonzero scalar multiple thereof) achieves zero Residual Sum
of Squares against the Štrumbelj-renormalized implied probabilities. -/
@[simp]
theorem raceWinRSS_oddsToRawProb_eq_zero (o : ι → ℝ) :
    raceWinRSS (fun i ↦ oddsToRawProb (o i)) (oddsToImpliedProb o) = 0 := by
  rw [raceWinRSS_eq_zero_iff]
  intro i
  rfl

end Calibration

end Papers.arxiv_2312_14637
