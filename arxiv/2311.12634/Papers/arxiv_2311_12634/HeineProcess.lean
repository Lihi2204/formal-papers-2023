module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Malvina Vamvakari, "On q-Order Statistics", arXiv:2311.12634 (published in Seminaire Lotharingien
de Combinatoire 87B, 2023, Article 9), https://arxiv.org/abs/2311.12634. Original paper copyright
(c) 2023 Malvina Vamvakari, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original author is implied.
See README.md. -/

public import Papers.arxiv_2311_12634.QUniformBivariateOrderLaws
public import Mathlib.Probability.Independence.InfinitePi
public import Mathlib.Topology.Instances.ENat

import Mathlib.MeasureTheory.OuterMeasure.BorelCantelli

/-!
# The Heine Process and Conditional Joint $q$-Density of Its Waiting Times

Formalization of the Heine process, its independent Bernoulli increments on geometric grid intervals
$(q^{m+1} t, q^m t]$, the Heine counting distribution, and the conditional joint $q$-density and
marginal $q$-order laws of its waiting times from Malvina Vamvakari, *On $q$-Order Statistics*
(`arXiv:2311.12634`).

## Main declarations

* **Euler $q$-exponential and Heine Bernoulli increments**:
  - `Papers.arxiv_2311_12634.qExp`, `Papers.arxiv_2311_12634.qExp_neg_pos`,
    `Papers.arxiv_2311_12634.qExp_neg_eq_tprod`: Euler's $q$-exponential
    $e_q(z) = ((1-q)z; q)_\infty^{-1}$ and its strictly positive infinite product at negative
    arguments $-\lambda t$.
  - `Papers.arxiv_2311_12634.heineBernoulliProb`,
    `Papers.arxiv_2311_12634.bernoulliBoolMeasure`,
    `Papers.arxiv_2311_12634.heineProcessMeasure`,
    `Papers.arxiv_2311_12634.isProbabilityMeasure_heineProcessMeasure`: canonical infinite-product
    probability space $(\mathbb{N} \to \mathrm{Bool})$ for the Heine process with parameters
    $0 < q < 1$, $\lambda > 0$, $t > 0$.
* **Counting process and Heine distribution**:
  - `Papers.arxiv_2311_12634.heineArrivalSet`, `Papers.arxiv_2311_12634.heineGridCount`,
    `Papers.arxiv_2311_12634.heineIncrement`,
    `Papers.arxiv_2311_12634.heineGridCount_eq_heineIncrement_add`: arrival index set, grid
    counts $X(q^m t)$, and unit increments.
  - `Papers.arxiv_2311_12634.heineProcess_increment_one`,
    `Papers.arxiv_2311_12634.heineProcess_increment_zero`,
    `Papers.arxiv_2311_12634.heineProcess_iIndepFun_increments`: increment marginal laws and
    mutual independence.
  - `Papers.arxiv_2311_12634.heineProcess_exact_finset_prob`,
    `Papers.arxiv_2311_12634.measurableSet_heineGridCount_zero_eq`,
    `Papers.arxiv_2311_12634.heineProcess_count_pmf`,
    `Papers.arxiv_2311_12634.ae_finite_heineArrivalSet`,
    `Papers.arxiv_2311_12634.heineProcess_count_grid_pmf`,
    `Papers.arxiv_2311_12634.heineContinuousTime_impossible`: exact cylinder-limit probability of a
    finite arrival set, measurability of level sets, the Heine PMF at $t$ and at grid points
    $q^m t$, almost-sure finiteness of arrivals, and impossibility of a single continuous-time
    process satisfying Definition 2.1 for all $t > 0$ simultaneously.
* **Waiting times, conditional joint $q$-density, and marginal $q$-order laws**:
  - `Papers.arxiv_2311_12634.heineWaitingTime`,
    `Papers.arxiv_2311_12634.measurable_heineWaitingTime`,
    `Papers.arxiv_2311_12634.heineWaiting_mem_range_strictAnti`,
    `Papers.arxiv_2311_12634.heineWaiting_eq_grid_event`,
    `Papers.arxiv_2311_12634.heineWaitingTimes_cond_prob`,
    `Papers.arxiv_2311_12634.heineWaitingTimes_cond_qDensity`,
    `Papers.arxiv_2311_12634.heineWaitingTimes_cond_qDensity_adjacent`: waiting times $T_k$
    ordered from smallest to largest, measurability, grid characterization, and the conditional
    joint $q$-density $[\nu]_q! / (q^{\binom{\nu}{2}} t^\nu)$ given $X(t) = \nu$.
  - `Papers.arxiv_2311_12634.heineWaitingTimes_cond_isProbabilityMeasure`,
    `Papers.arxiv_2311_12634.heineWaitingTimes_cond_isMultivariateQContinuousOn`,
    `Papers.arxiv_2311_12634.heineWaitingTimes_cond_isQContinuousOn_order`,
    `Papers.arxiv_2311_12634.heineWaitingTimes_cond_isQContinuousOn_max`,
    `Papers.arxiv_2311_12634.heineWaitingTimes_cond_isQContinuousOn_min`,
    `Papers.arxiv_2311_12634.heineWaitingTimes_cond_isMultivariateQContinuousOn_minMax`,
    `Papers.arxiv_2311_12634.heineWaitingTimes_cond_isMultivariateQContinuousOn_kr`: packaging the
    conditional waiting-time law as `IsMultivariateQContinuousOn` for
    `qUniformJointOrderClosedQDensity` and deriving all univariate and bivariate marginal laws
    (Theorems 3.3, 3.6, 3.8, Corollary 3.11, and Theorem 3.12).
  - `Papers.arxiv_2311_12634.basic1_missing_arrival_ratio`,
    `Papers.arxiv_2311_12634.basic1_missing_arrival_ratio_ne`: exact algebraic check of the
    $(\nu - 1)$-arrival proof-step expression in `Vamvakari.tex`.

## Source correspondence

* `Vamvakari.tex`:
  - Definition 2.1: `Papers.arxiv_2311_12634.qExp`,
    `Papers.arxiv_2311_12634.heineBernoulliProb`,
    `Papers.arxiv_2311_12634.bernoulliBoolMeasure`,
    `Papers.arxiv_2311_12634.heineProcessMeasure`,
    `Papers.arxiv_2311_12634.isProbabilityMeasure_heineProcessMeasure`,
    `Papers.arxiv_2311_12634.heineGridCount`, `Papers.arxiv_2311_12634.heineIncrement`,
    `Papers.arxiv_2311_12634.heineProcess_increment_one`,
    `Papers.arxiv_2311_12634.heineProcess_increment_zero`,
    `Papers.arxiv_2311_12634.heineProcess_iIndepFun_increments`,
    `Papers.arxiv_2311_12634.heineContinuousTime_impossible`.
  - Eq. (16): `Papers.arxiv_2311_12634.heineProcess_count_pmf`,
    `Papers.arxiv_2311_12634.heineProcess_count_grid_pmf`.
  - Theorem 3.12 and Eq. (76): `Papers.arxiv_2311_12634.heineWaitingTime`,
    `Papers.arxiv_2311_12634.heineWaitingTimes_cond_prob`,
    `Papers.arxiv_2311_12634.heineWaitingTimes_cond_qDensity`,
    `Papers.arxiv_2311_12634.heineWaitingTimes_cond_qDensity_adjacent`,
    `Papers.arxiv_2311_12634.heineWaitingTimes_cond_isMultivariateQContinuousOn`, and its
    univariate and bivariate marginal theorems.

## Formalization Notes

* In `Vamvakari.tex`, Definition 2.1 (lines 184–208) states "the following three assumptions hold"
  while printing only (a) $X(0) = 0$ and (b) $P(X(t) - X(qt) = 1) = p(t)$,
  $P(X(t) - X(qt) = 0) = 1 - p(t)$, omitting the third assumption of independent increments
  (used in Eq. (16) and Theorem 3.12). Moreover, no nondecreasing $\mathbb{N}$-valued
  continuous-time process $\{X(t), t > 0\}$ on a single probability space can satisfy
  independent increments and assumption (b) simultaneously for all $t > 0$
  (`Papers.arxiv_2311_12634.heineContinuousTime_impossible`). Consequently,
  `Papers.arxiv_2311_12634.heineProcessMeasure` constructs the Heine process for each fixed
  horizon $t > 0$ on the geometric grid $\{q^m t : m \in \mathbb{N}\}$, where all three
  assumptions hold.
* In `Vamvakari.tex`, in the statement and proof of
  Theorem 3.12 (lines 1037 and 1048–1054):
  1. Line 1037 lists $i = 1, \dots, \nu - 1$ for $t_i \in (q^{\nu - i + 1} t, q^{\nu - i} t]$,
     omitting the $\nu$-th arrival $t_\nu \in (qt, t]$ (covered for all $i \in \mathrm{Fin}\,\nu$ in
     `Papers.arxiv_2311_12634.heineWaitingTimes_cond_qDensity_adjacent` and
     `Papers.arxiv_2311_12634.heineWaitingTimes_cond_isMultivariateQContinuousOn`).
  2. Lines 1048–1054 write only $\nu - 1$ arrival factors in $(q^\nu t, q t]$ together with
     $P(X((1-q)t) = 0)$ in $(qt, t]$ and divide by $\prod_{i=1}^{\nu-1} q^i (1-q)t$; as shown in
     `Papers.arxiv_2311_12634.basic1_missing_arrival_ratio`, that intermediate ratio evaluates to
     $[\nu]_q! / (\lambda q^{\binom{\nu}{2}} t^\nu)$, differing by $\lambda^{-1}$ from
     Eq. (76) whenever $\lambda \ne 1$.
-/

public section

namespace Papers.arxiv_2311_12634

open MeasureTheory ProbabilityTheory Filter

open scoped ENNReal Topology ProbabilityTheory

/-! ### Euler $q$-exponential and Heine Bernoulli increments -/

section EulerQExpAndBernoulli

/-- Euler's $q$-exponential $e_q(z) = ((1 - q) z; q)_\infty^{-1}$ over `ℝ`. -/
@[expose, nolint defsWithUnderscore]
noncomputable def qExp (q z : ℝ) : ℝ := (TauCeti.qPochhammerInf ((1 - q) * z) q)⁻¹

/-- Unfolding identity for `ProbabilityTheory.qExp`. -/
theorem qExp_def (q z : ℝ) : qExp q z = (TauCeti.qPochhammerInf ((1 - q) * z) q)⁻¹ := rfl

/-- At $z = 0$, Euler's $q$-exponential evaluates to `1`. -/
@[simp, grind =]
theorem qExp_zero_right (q : ℝ) : qExp q 0 = 1 := by
  simp [qExp_def]

private lemma norm_lt_one_of_pos_lt_one {q : ℝ} (hq₀ : 0 < q) (hq₁ : q < 1) : ‖q‖ < 1 := by
  rw [Real.norm_of_nonneg hq₀.le]
  exact hq₁

private lemma qPochhammer_neg_ge_one {q a : ℝ} (hq₀ : 0 ≤ q) (ha : a ≤ 0) (m : ℕ) :
    1 ≤ TauCeti.qPochhammer a q m := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [TauCeti.qPochhammer_succ]
    have hfac : 1 ≤ 1 - a * q ^ m := by
      have : a * q ^ m ≤ 0 := mul_nonpos_of_nonpos_of_nonneg ha (pow_nonneg hq₀ m)
      linarith
    exact one_le_mul_of_one_le_of_one_le ih hfac

private lemma qPochhammerInf_neg_ge_one {q a : ℝ} (hq₀ : 0 < q) (hq₁ : q < 1) (ha : a ≤ 0) :
    1 ≤ TauCeti.qPochhammerInf a q := by
  refine ge_of_tendsto (TauCeti.tendsto_qPochhammer (norm_lt_one_of_pos_lt_one hq₀ hq₁) a) ?_
  exact Eventually.of_forall (qPochhammer_neg_ge_one hq₀.le ha)

/-- Positivity of $e_q(-\lambda t)$ for $0 < q < 1$, $\lambda > 0$, and $t > 0$. -/
theorem qExp_neg_pos {q lam t : ℝ} (hq₀ : 0 < q) (hq₁ : q < 1) (hlam : 0 < lam)
    (ht : 0 < t) : 0 < qExp q (-(lam * t)) := by
  have ha : (1 - q) * (-(lam * t)) ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr hq₁.le) (neg_nonpos.mpr (mul_pos hlam ht).le)
  have hge : 1 ≤ TauCeti.qPochhammerInf ((1 - q) * (-(lam * t))) q :=
    qPochhammerInf_neg_ge_one hq₀ hq₁ ha
  rw [qExp_def]
  exact inv_pos.mpr (zero_lt_one.trans_le hge)

private lemma summable_heine_factor {q lam t : ℝ} (hq₀ : 0 < q) (hq₁ : q < 1) :
    Summable fun n : ℕ ↦ ‖lam * (1 - q) * q ^ n * t‖ := by
  have hgeom : Summable fun n : ℕ ↦ ‖q‖ ^ n :=
    summable_geometric_of_lt_one (norm_nonneg q) (norm_lt_one_of_pos_lt_one hq₀ hq₁)
  refine (hgeom.mul_left ‖lam * (1 - q) * t‖).congr fun n ↦ ?_
  have h1 : ‖(lam * (1 - q) * t) * q ^ n‖ = ‖lam * (1 - q) * t‖ * ‖q‖ ^ n := by
    rw [norm_mul, norm_pow]
  rw [← h1]
  congr 1
  ring

/-- Infinite-product representation
$e_q(-\lambda t) = \prod_{n=0}^\infty (1 + \lambda (1 - q) q^n t)^{-1}$
for $0 < q < 1$, $\lambda > 0$, and $t > 0$. -/
theorem qExp_neg_eq_tprod {q lam t : ℝ} (hq₀ : 0 < q) (hq₁ : q < 1) (hlam : 0 < lam)
    (ht : 0 < t) :
    qExp q (-(lam * t)) = ∏' n : ℕ, (1 + lam * (1 - q) * q ^ n * t)⁻¹ := by
  have ha : (1 - q) * (-(lam * t)) ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr hq₁.le) (neg_nonpos.mpr (mul_pos hlam ht).le)
  have hq_norm := norm_lt_one_of_pos_lt_one hq₀ hq₁
  have hmult : Multipliable fun n : ℕ ↦ 1 + lam * (1 - q) * q ^ n * t :=
    multipliable_one_add_of_summable (summable_heine_factor hq₀ hq₁)
  have hpoch : TauCeti.qPochhammerInf ((1 - q) * (-(lam * t))) q =
      ∏' n : ℕ, (1 + lam * (1 - q) * q ^ n * t) := by
    rw [TauCeti.qPochhammerInf_def]
    have hshift : (1 + lam * (1 - q) * q ^ 0 * t) *
        ∏' n : ℕ, (1 + lam * (1 - q) * q ^ (n + 1) * t) =
        ∏' n : ℕ, (1 + lam * (1 - q) * q ^ n * t) := by
      refine (tprod_eq_zero_mul' (f := fun n : ℕ ↦ 1 + lam * (1 - q) * q ^ n * t) ?_).symm
      exact (TauCeti.multipliable_one_sub_pow_mul hq_norm (-(lam * (1 - q) * t))).congr
        fun n ↦ by ring
    simpa only [pow_zero, mul_one] using
      (by
        convert hshift using 2
        · ring
        · refine tprod_congr fun n ↦ by ring)
  have hne : (∏' n : ℕ, (1 + lam * (1 - q) * q ^ n * t)) ≠ 0 := by
    rw [← hpoch]
    exact (zero_lt_one.trans_le (qPochhammerInf_neg_ge_one hq₀ hq₁ ha)).ne'
  rw [qExp_def, hpoch, hmult.tprod_inv₀ hne]

/-- Shift relation between $e_q(-\lambda q^\nu t)$ and $e_q(-\lambda t)$:
$e_q(-\lambda q^\nu t) \prod_{i=0}^{\nu-1} (1 + \lambda (1 - q) q^i t)^{-1} = e_q(-\lambda t)$
for $0 < q < 1$, $\lambda > 0$, $t > 0$, and $\nu \in \mathbb{N}$. -/
theorem qExp_neg_mul_prod_range {q lam t : ℝ} (hq₀ : 0 < q) (hq₁ : q < 1) (_hlam : 0 < lam)
    (_ht : 0 < t) (ν : ℕ) :
    qExp q (-(lam * q ^ ν * t)) *
        (∏ i ∈ Finset.range ν, (1 + lam * (1 - q) * q ^ i * t)⁻¹) =
      qExp q (-(lam * t)) := by
  have hq_norm := norm_lt_one_of_pos_lt_one hq₀ hq₁
  have hmul := TauCeti.qPochhammerInf_eq_qPochhammer_mul hq_norm ((1 - q) * (-(lam * t))) ν
  have harg : (1 - q) * (-(lam * t)) * q ^ ν = (1 - q) * (-(lam * q ^ ν * t)) := by ring
  have hfin : TauCeti.qPochhammer ((1 - q) * (-(lam * t))) q ν =
      ∏ i ∈ Finset.range ν, (1 + lam * (1 - q) * q ^ i * t) := by
    rw [TauCeti.qPochhammer_def]
    exact Finset.prod_congr rfl fun i _ ↦ by ring
  rw [harg, hfin] at hmul
  rw [qExp_def, qExp_def, Finset.prod_inv_distrib, ← mul_inv, mul_comm, ← hmul]

/-- The Heine Bernoulli increment probability in $(q^{n+1} t, q^n t]$:
$p_n = \frac{\lambda (1 - q) q^n t}{1 + \lambda (1 - q) q^n t}$. -/
@[expose, nolint defsWithUnderscore]
noncomputable def heineBernoulliProb (q lam t : ℝ) (n : ℕ) : ℝ :=
  lam * (1 - q) * q ^ n * t / (1 + lam * (1 - q) * q ^ n * t)

/-- Unfolding identity for `ProbabilityTheory.heineBernoulliProb`. -/
theorem heineBernoulliProb_def (q lam t : ℝ) (n : ℕ) :
    heineBernoulliProb q lam t n =
      lam * (1 - q) * q ^ n * t / (1 + lam * (1 - q) * q ^ n * t) := rfl

private lemma heineRate_pos {q lam t : ℝ} (hq₀ : 0 < q) (hq₁ : q < 1) (hlam : 0 < lam)
    (ht : 0 < t) (n : ℕ) : 0 < lam * (1 - q) * q ^ n * t := by
  have h1q : 0 < 1 - q := sub_pos.mpr hq₁
  have hqn : 0 < q ^ n := pow_pos hq₀ n
  positivity

/-- Strict positivity of `ProbabilityTheory.heineBernoulliProb` for $0 < q < 1$, $\lambda > 0$,
and $t > 0$. -/
theorem heineBernoulliProb_pos {q lam t : ℝ} (hq₀ : 0 < q) (hq₁ : q < 1) (hlam : 0 < lam)
    (ht : 0 < t) (n : ℕ) : 0 < heineBernoulliProb q lam t n := by
  have hr := heineRate_pos hq₀ hq₁ hlam ht n
  rw [heineBernoulliProb_def]
  positivity

/-- Strict upper bound `heineBernoulliProb q lam t n < 1` for $0 < q < 1$, $\lambda > 0$, and
$t > 0$. -/
theorem heineBernoulliProb_lt_one {q lam t : ℝ} (hq₀ : 0 < q) (hq₁ : q < 1) (hlam : 0 < lam)
    (ht : 0 < t) (n : ℕ) : heineBernoulliProb q lam t n < 1 := by
  have hr := heineRate_pos hq₀ hq₁ hlam ht n
  rw [heineBernoulliProb_def, div_lt_one (by linarith)]
  linarith

/-- Complement probability $1 - p_n = (1 + \lambda (1 - q) q^n t)^{-1}$ for $0 < q < 1$,
$\lambda > 0$, and $t > 0$. -/
theorem one_sub_heineBernoulliProb {q lam t : ℝ} (hq₀ : 0 < q) (hq₁ : q < 1) (hlam : 0 < lam)
    (ht : 0 < t) (n : ℕ) :
    1 - heineBernoulliProb q lam t n = (1 + lam * (1 - q) * q ^ n * t)⁻¹ := by
  have hr := heineRate_pos hq₀ hq₁ hlam ht n
  have hden : 1 + lam * (1 - q) * q ^ n * t ≠ 0 := by linarith
  rw [heineBernoulliProb_def]
  field_simp
  ring

/-- Index-shift scaling law $p_{m+j}(q, \lambda, t) = p_j(q, \lambda, q^m t)$. -/
theorem heineBernoulliProb_add (q lam t : ℝ) (m j : ℕ) :
    heineBernoulliProb q lam t (m + j) = heineBernoulliProb q lam (q ^ m * t) j := by
  simp only [heineBernoulliProb_def, pow_add]
  ring

/-- Bernoulli probability measure on `Bool` with parameter `p` on `true` and `1 - p` on `false`. -/
@[expose, nolint defsWithUnderscore]
noncomputable def bernoulliBoolMeasure (p : ℝ) : Measure Bool :=
  ENNReal.ofReal p • Measure.dirac true + ENNReal.ofReal (1 - p) • Measure.dirac false

/-- Unfolding identity for `ProbabilityTheory.bernoulliBoolMeasure`. -/
theorem bernoulliBoolMeasure_def (p : ℝ) :
    bernoulliBoolMeasure p =
      ENNReal.ofReal p • Measure.dirac true + ENNReal.ofReal (1 - p) • Measure.dirac false := rfl

/-- Evaluation of `ProbabilityTheory.bernoulliBoolMeasure` on `{true}`. -/
@[grind =]
theorem bernoulliBoolMeasure_singleton_true (p : ℝ) :
    bernoulliBoolMeasure p {true} = ENNReal.ofReal p := by
  simp [bernoulliBoolMeasure_def]

/-- Evaluation of `ProbabilityTheory.bernoulliBoolMeasure` on `{false}`. -/
@[grind =]
theorem bernoulliBoolMeasure_singleton_false (p : ℝ) :
    bernoulliBoolMeasure p {false} = ENNReal.ofReal (1 - p) := by
  simp [bernoulliBoolMeasure_def]

/-- Evaluation of `ProbabilityTheory.bernoulliBoolMeasure` on an arbitrary singleton `{b}`. -/
@[simp, grind =]
theorem bernoulliBoolMeasure_singleton (p : ℝ) (b : Bool) :
    bernoulliBoolMeasure p {b} = if b then ENNReal.ofReal p else ENNReal.ofReal (1 - p) := by
  cases b <;> simp [bernoulliBoolMeasure_singleton_true, bernoulliBoolMeasure_singleton_false]

/-- `ProbabilityTheory.bernoulliBoolMeasure p` is a probability measure whenever `0 ≤ p ≤ 1`. -/
theorem isProbabilityMeasure_bernoulliBoolMeasure {p : ℝ} (hp₀ : 0 ≤ p) (hp₁ : p ≤ 1) :
    IsProbabilityMeasure (bernoulliBoolMeasure p) := by
  refine ⟨?_⟩
  rw [bernoulliBoolMeasure_def, add_apply, smul_apply, smul_apply,
    measure_univ, measure_univ, smul_eq_mul, smul_eq_mul, mul_one, mul_one,
    ← ENNReal.ofReal_add hp₀ (sub_nonneg.mpr hp₁)]
  simp

private lemma isProbabilityMeasure_bernoulliBoolMeasure_heine {q lam t : ℝ} (hq₀ : 0 < q)
    (hq₁ : q < 1) (hlam : 0 < lam) (ht : 0 < t) (n : ℕ) :
    IsProbabilityMeasure (bernoulliBoolMeasure (heineBernoulliProb q lam t n)) :=
  isProbabilityMeasure_bernoulliBoolMeasure
    (heineBernoulliProb_pos hq₀ hq₁ hlam ht n).le
    (heineBernoulliProb_lt_one hq₀ hq₁ hlam ht n).le

/-- Canonical infinite-product measure on `ℕ → Bool` for the Heine process with parameters
$0 < q < 1$, $\lambda > 0$, and $t > 0$. -/
@[expose, nolint defsWithUnderscore]
noncomputable def heineProcessMeasure (q lam t : ℝ) : Measure (ℕ → Bool) :=
  Measure.infinitePi fun n ↦ bernoulliBoolMeasure (heineBernoulliProb q lam t n)

/-- Unfolding identity for `ProbabilityTheory.heineProcessMeasure`. -/
theorem heineProcessMeasure_def (q lam t : ℝ) :
    heineProcessMeasure q lam t =
      Measure.infinitePi fun n ↦ bernoulliBoolMeasure (heineBernoulliProb q lam t n) := rfl

/-- `ProbabilityTheory.heineProcessMeasure` is a probability measure for $0 < q < 1$,
$\lambda > 0$, and $t > 0$. -/
theorem isProbabilityMeasure_heineProcessMeasure {q lam t : ℝ} (hq₀ : 0 < q) (hq₁ : q < 1)
    (hlam : 0 < lam) (ht : 0 < t) :
    IsProbabilityMeasure (heineProcessMeasure q lam t) := by
  have hprob := isProbabilityMeasure_bernoulliBoolMeasure_heine hq₀ hq₁ hlam ht
  rw [heineProcessMeasure_def]
  infer_instance

end EulerQExpAndBernoulli

/-! ### Counting process, increments, and the Heine distribution -/

section CountingAndPMF

/-- Set of geometric interval indices `n` at which an arrival occurs (`ω n = true`). -/
@[expose, nolint defsWithUnderscore]
def heineArrivalSet (ω : ℕ → Bool) : Set ℕ := {n : ℕ | ω n = true}

/-- Unfolding identity for `ProbabilityTheory.heineArrivalSet`. -/
theorem heineArrivalSet_def (ω : ℕ → Bool) : heineArrivalSet ω = {n : ℕ | ω n = true} := rfl

/-- Membership characterization for `ProbabilityTheory.heineArrivalSet`. -/
@[simp, grind =]
theorem mem_heineArrivalSet (ω : ℕ → Bool) (n : ℕ) : n ∈ heineArrivalSet ω ↔ ω n = true :=
  Iff.rfl

/-- Arrival count $X(q^m t)$ in $(0, q^m t]$, given in `ℕ∞` by summing arrival indicators
for indices $n \ge m$. -/
@[expose, nolint defsWithUnderscore] noncomputable def heineGridCount (m : ℕ) (ω : ℕ → Bool) : ℕ∞ :=
  ∑' n : ℕ, if m ≤ n ∧ ω n = true then 1 else 0

/-- Unfolding identity for `ProbabilityTheory.heineGridCount`. -/
theorem heineGridCount_def (m : ℕ) (ω : ℕ → Bool) :
    heineGridCount m ω = ∑' n : ℕ, if m ≤ n ∧ ω n = true then 1 else 0 := rfl

/-- Unit increment $X(q^m t) - X(q^{m+1} t)$ across the geometric interval $(q^{m+1} t, q^m t]$. -/
@[expose, nolint defsWithUnderscore]
def heineIncrement (m : ℕ) (ω : ℕ → Bool) : ℕ := if ω m = true then 1 else 0

/-- Unfolding identity for `ProbabilityTheory.heineIncrement`. -/
theorem heineIncrement_def (m : ℕ) (ω : ℕ → Bool) :
    heineIncrement m ω = if ω m = true then 1 else 0 := rfl

/-- Measurability of `ProbabilityTheory.heineIncrement m`. -/
theorem measurable_heineIncrement (m : ℕ) : Measurable (heineIncrement m) := by
  refine Measurable.ite ?_ measurable_const measurable_const
  exact (measurableSet_singleton (true : Bool)).preimage (measurable_pi_apply m)

/-- Equivalence characterizing unit increment `1`. -/
@[simp, grind =]
theorem heineIncrement_eq_one_iff (m : ℕ) (ω : ℕ → Bool) :
    heineIncrement m ω = 1 ↔ ω m = true := by
  cases h : ω m <;> simp [heineIncrement_def, h]

/-- Equivalence characterizing unit increment `0`. -/
@[simp, grind =]
theorem heineIncrement_eq_zero_iff (m : ℕ) (ω : ℕ → Bool) :
    heineIncrement m ω = 0 ↔ ω m = false := by
  cases h : ω m <;> simp [heineIncrement_def, h]

/-- Decomposition $X(q^m t) = (X(q^m t) - X(q^{m+1} t)) + X(q^{m+1} t)$ in `ℕ∞`. -/
theorem heineGridCount_eq_heineIncrement_add (m : ℕ) (ω : ℕ → Bool) :
    heineGridCount m ω = (heineIncrement m ω : ℕ∞) + heineGridCount (m + 1) ω := by
  let f : ℕ → ℕ∞ := fun n ↦ if m ≤ n ∧ ω n = true then 1 else 0
  have hsplit := Summable.tsum_eq_add_tsum_ite' (f := f) m CompleteLattice.summable
  have hm : f m = (heineIncrement m ω : ℕ∞) := by
    cases h : ω m <;> simp [f, heineIncrement_def, h]
  have htail : (∑' n : ℕ, if n = m then 0 else f n) = heineGridCount (m + 1) ω := by
    rw [heineGridCount_def]
    refine tsum_congr fun n ↦ ?_
    by_cases hnm : n = m
    · subst hnm; simp
    · have hge : (m + 1 ≤ n) ↔ (m ≤ n) := by omega
      simp [f, hnm, hge]
  rw [heineGridCount_def]
  exact hsplit.trans (by rw [hm, htail])

/-- Grid-shift invariance of `ProbabilityTheory.heineGridCount`:
$X(q^m t)(\omega) = X(t)(j \mapsto \omega(m + j))$. -/
theorem heineGridCount_eq_zero_shift (m : ℕ) (ω : ℕ → Bool) :
    heineGridCount m ω = heineGridCount 0 (fun j ↦ ω (m + j)) := by
  let f : ℕ → ℕ∞ := fun n ↦ if m ≤ n ∧ ω n = true then 1 else 0
  have hrange : ∀ n ∉ Set.range (fun j : ℕ ↦ m + j), f n = 0 := by
    intro n hn
    have hlt : ¬ m ≤ n := fun hmn ↦ hn ⟨n - m, Nat.add_sub_of_le hmn⟩
    simp [f, hlt]
  have hinj : Function.Injective (fun j : ℕ ↦ m + j) := fun a b hab ↦ by
    dsimp at hab; omega
  have heq := (Function.Injective.hasSum_iff hinj hrange).mpr
    (CompleteLattice.summable (f := f)).hasSum
  rw [heineGridCount_def, heineGridCount_def, ← heq.tsum_eq]
  refine tsum_congr fun j ↦ ?_
  simp [f]

private lemma heineProcess_eval_prob {q lam t : ℝ} (hq₀ : 0 < q) (hq₁ : q < 1) (hlam : 0 < lam)
    (ht : 0 < t) (m : ℕ) (b : Bool) :
    (heineProcessMeasure q lam t).real {ω | ω m = b} =
      (bernoulliBoolMeasure (heineBernoulliProb q lam t m) {b}).toReal := by
  have hprob := isProbabilityMeasure_bernoulliBoolMeasure_heine hq₀ hq₁ hlam ht
  have hev : {ω : ℕ → Bool | ω m = b} = (fun ω : ℕ → Bool ↦ ω m) ⁻¹' {b} := rfl
  rw [heineProcessMeasure_def, Measure.real, hev,
    ← Measure.map_apply (measurable_pi_apply m) (measurableSet_singleton b),
    Measure.infinitePi_map_eval]

/-- Increment probability $P(X(q^m t) - X(q^{m+1} t) = 1)$ for $0 < q < 1$, $\lambda > 0$,
and $t > 0$. -/
theorem heineProcess_increment_one {q lam t : ℝ} (hq₀ : 0 < q) (hq₁ : q < 1) (hlam : 0 < lam)
    (ht : 0 < t) (m : ℕ) :
    (heineProcessMeasure q lam t).real {ω | heineIncrement m ω = 1} =
      lam * (1 - q) * q ^ m * t / (1 + lam * (1 - q) * q ^ m * t) := by
  have hset : {ω : ℕ → Bool | heineIncrement m ω = 1} = {ω : ℕ → Bool | ω m = true} := by
    ext ω; exact heineIncrement_eq_one_iff m ω
  rw [hset, heineProcess_eval_prob hq₀ hq₁ hlam ht m true, bernoulliBoolMeasure_singleton_true,
    ENNReal.toReal_ofReal (heineBernoulliProb_pos hq₀ hq₁ hlam ht m).le, heineBernoulliProb_def]

/-- Increment probability $P(X(q^m t) - X(q^{m+1} t) = 0)$ for $0 < q < 1$, $\lambda > 0$,
and $t > 0$. -/
theorem heineProcess_increment_zero {q lam t : ℝ} (hq₀ : 0 < q) (hq₁ : q < 1) (hlam : 0 < lam)
    (ht : 0 < t) (m : ℕ) :
    (heineProcessMeasure q lam t).real {ω | heineIncrement m ω = 0} =
      (1 + lam * (1 - q) * q ^ m * t)⁻¹ := by
  have hset : {ω : ℕ → Bool | heineIncrement m ω = 0} = {ω : ℕ → Bool | ω m = false} := by
    ext ω; exact heineIncrement_eq_zero_iff m ω
  rw [hset, heineProcess_eval_prob hq₀ hq₁ hlam ht m false, bernoulliBoolMeasure_singleton_false,
    ENNReal.toReal_ofReal (sub_nonneg.mpr (heineBernoulliProb_lt_one hq₀ hq₁ hlam ht m).le),
    one_sub_heineBernoulliProb hq₀ hq₁ hlam ht m]

/-- Mutual independence of the Heine increments `ProbabilityTheory.heineIncrement m` under
`ProbabilityTheory.heineProcessMeasure q lam t`. -/
theorem heineProcess_iIndepFun_increments {q lam t : ℝ} (hq₀ : 0 < q) (hq₁ : q < 1)
    (hlam : 0 < lam) (ht : 0 < t) :
    iIndepFun heineIncrement (heineProcessMeasure q lam t) := by
  have hprob := isProbabilityMeasure_bernoulliBoolMeasure_heine hq₀ hq₁ hlam ht
  rw [heineProcessMeasure_def]
  exact iIndepFun_infinitePi (X := fun _ (b : Bool) ↦ if b = true then (1 : ℕ) else 0)
    fun _ ↦ measurable_of_finite _

private lemma measurableSet_singleton_pi {ω₀ : ℕ → Bool} :
    MeasurableSet ({ω₀} : Set (ℕ → Bool)) := by
  rw [← Set.univ_pi_singleton]
  exact MeasurableSet.univ_pi fun _ ↦ measurableSet_singleton _

/-- Exact probability of a finite-support configuration $\{ \omega \mid \forall n, \omega(n) =
\mathrm{decide}(n \in S) \}$ for $S \in \mathrm{Finset}\,\mathbb{N}$, $0 < q < 1$, $\lambda > 0$,
and $t > 0$. -/
theorem heineProcess_exact_finset_prob {q lam t : ℝ} (hq₀ : 0 < q) (hq₁ : q < 1)
    (hlam : 0 < lam) (ht : 0 < t) (S : Finset ℕ) :
    (heineProcessMeasure q lam t).real {ω | ∀ n : ℕ, ω n = decide (n ∈ S)} =
      qExp q (-(lam * t)) * (lam * (1 - q) * t) ^ S.card * q ^ (∑ n ∈ S, n) := by
  classical
  have hprob := isProbabilityMeasure_bernoulliBoolMeasure_heine hq₀ hq₁ hlam ht
  have hisprob : IsProbabilityMeasure (heineProcessMeasure q lam t) :=
    isProbabilityMeasure_heineProcessMeasure hq₀ hq₁ hlam ht
  let cyl : ℕ → Set (ℕ → Bool) := fun N ↦
    (Finset.range N : Set ℕ).pi fun n ↦ ({decide (n ∈ S)} : Set Bool)
  have hcyl_eq : {ω : ℕ → Bool | ∀ n : ℕ, ω n = decide (n ∈ S)} = ⋂ N : ℕ, cyl N := by
    ext ω
    simp only [cyl, Set.mem_ofPred_eq, Set.mem_iInter, Set.mem_pi, Finset.mem_coe,
      Finset.mem_range, Set.mem_singleton_iff]
    exact ⟨fun h _ _ _ ↦ h _, fun h n ↦ h (n + 1) n (Nat.lt_succ_self n)⟩
  have hcyl_meas : ∀ N : ℕ, NullMeasurableSet (cyl N) (heineProcessMeasure q lam t) := fun N ↦
    (MeasurableSet.pi (Finset.countable_toSet _) fun _ _ ↦
      measurableSet_singleton _).nullMeasurableSet
  have hcyl_anti : Antitone cyl := fun M N hMN ω hω n hn ↦
    hω n (Finset.mem_coe.mpr (Finset.mem_range.mpr ((Finset.mem_range.mp hn).trans_le hMN)))
  have hcyl_ne_top : ∃ N, heineProcessMeasure q lam t (cyl N) ≠ ∞ :=
    ⟨0, measure_ne_top _ _⟩
  have htend_enn : Tendsto (fun N : ℕ ↦ heineProcessMeasure q lam t (cyl N)) atTop
      (𝓝 (heineProcessMeasure q lam t {ω | ∀ n : ℕ, ω n = decide (n ∈ S)})) := by
    rw [hcyl_eq]
    exact tendsto_measure_iInter_atTop hcyl_meas hcyl_anti hcyl_ne_top
  have htend_real : Tendsto (fun N : ℕ ↦ (heineProcessMeasure q lam t).real (cyl N)) atTop
      (𝓝 ((heineProcessMeasure q lam t).real {ω | ∀ n : ℕ, ω n = decide (n ∈ S)})) :=
    (ENNReal.tendsto_toReal (measure_ne_top _ _)).comp htend_enn
  obtain ⟨N₀, hN₀⟩ : ∃ N₀ : ℕ, ∀ n ∈ S, n < N₀ :=
    ⟨S.sup id + 1, fun n hn ↦ Nat.lt_succ_of_le (Finset.le_sup (f := id) hn)⟩
  have hevent : ∀ᶠ N : ℕ in atTop,
      (heineProcessMeasure q lam t).real (cyl N) =
        (TauCeti.qPochhammer ((1 - q) * (-(lam * t))) q N)⁻¹ *
          ((lam * (1 - q) * t) ^ S.card * q ^ (∑ n ∈ S, n)) := by
    filter_upwards [eventually_ge_atTop N₀] with N hN
    have hS_sub : S ⊆ Finset.range N := fun n hn ↦
      Finset.mem_range.mpr ((hN₀ n hn).trans_le hN)
    rw [Measure.real, heineProcessMeasure_def,
      Measure.infinitePi_pi _ (fun _ _ ↦ measurableSet_singleton _)]
    have hfac : ∀ n ∈ Finset.range N,
        bernoulliBoolMeasure (heineBernoulliProb q lam t n) {decide (n ∈ S)} =
          ENNReal.ofReal ((1 + lam * (1 - q) * q ^ n * t)⁻¹ *
            (if n ∈ S then lam * (1 - q) * t * q ^ n else 1)) := fun n _ ↦ by
      by_cases hn : n ∈ S
      · have hr := heineRate_pos hq₀ hq₁ hlam ht n
        simp only [hn, decide_true, bernoulliBoolMeasure_singleton_true, ↓reduceIte,
          heineBernoulliProb_def]
        congr 1; ring
      · simp only [hn, decide_false, bernoulliBoolMeasure_singleton_false, ↓reduceIte, mul_one,
          one_sub_heineBernoulliProb hq₀ hq₁ hlam ht n]
    rw [Finset.prod_congr rfl hfac, ENNReal.toReal_prod]
    have htoReal : ∀ n ∈ Finset.range N,
        (ENNReal.ofReal ((1 + lam * (1 - q) * q ^ n * t)⁻¹ *
          (if n ∈ S then lam * (1 - q) * t * q ^ n else 1))).toReal =
          (1 + lam * (1 - q) * q ^ n * t)⁻¹ *
            (if n ∈ S then lam * (1 - q) * t * q ^ n else 1) := fun n _ ↦ by
      refine ENNReal.toReal_ofReal (mul_nonneg ?_ ?_)
      · have hr := heineRate_pos hq₀ hq₁ hlam ht n; positivity
      · split_ifs
        · have h1q : 0 < 1 - q := sub_pos.mpr hq₁
          have hqn : 0 < q ^ n := pow_pos hq₀ n
          positivity
        · exact zero_le_one
    rw [Finset.prod_congr rfl htoReal, Finset.prod_mul_distrib, Finset.prod_ite_mem,
      Finset.inter_eq_right.mpr hS_sub]
    have hpoch : (∏ n ∈ Finset.range N, (1 + lam * (1 - q) * q ^ n * t)⁻¹) =
        (TauCeti.qPochhammer ((1 - q) * (-(lam * t))) q N)⁻¹ := by
      rw [TauCeti.qPochhammer_def, Finset.prod_inv_distrib]
      congr 1
      exact Finset.prod_congr rfl fun n _ ↦ by ring
    have hS_prod : (∏ n ∈ S, lam * (1 - q) * t * q ^ n) =
        (lam * (1 - q) * t) ^ S.card * q ^ (∑ n ∈ S, n) := by
      rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.prod_pow_eq_pow_sum]
    rw [hpoch, hS_prod]
  have hpoch_lim : Tendsto
      (fun N : ℕ ↦ (TauCeti.qPochhammer ((1 - q) * (-(lam * t))) q N)⁻¹ *
        ((lam * (1 - q) * t) ^ S.card * q ^ (∑ n ∈ S, n)))
      atTop
      (𝓝 (qExp q (-(lam * t)) * ((lam * (1 - q) * t) ^ S.card * q ^ (∑ n ∈ S, n)))) := by
    have ha : (1 - q) * (-(lam * t)) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr hq₁.le) (neg_nonpos.mpr (mul_pos hlam ht).le)
    have hne : TauCeti.qPochhammerInf ((1 - q) * (-(lam * t))) q ≠ 0 :=
      (zero_lt_one.trans_le (qPochhammerInf_neg_ge_one hq₀ hq₁ ha)).ne'
    have hten := (TauCeti.tendsto_qPochhammer (norm_lt_one_of_pos_lt_one hq₀ hq₁)
      ((1 - q) * (-(lam * t)))).inv₀ hne
    simpa only [qExp_def] using hten.mul_const _
  have heq := tendsto_nhds_unique htend_real (hpoch_lim.congr' (hevent.mono fun _ h ↦ h.symm))
  rw [heq]; ring

private lemma heineGridCount_zero_eq_coe_iff (ω : ℕ → Bool) (k : ℕ) :
    heineGridCount 0 ω = (k : ℕ∞) ↔
      ∃ S : {S : Finset ℕ // S.card = k}, ∀ n : ℕ, ω n = decide (n ∈ S.1) := by
  classical
  constructor
  · intro hk
    have hfin : (heineArrivalSet ω).Finite := by
      by_contra hinf
      obtain ⟨s, hs_sub, hs_card⟩ := Set.Infinite.exists_subset_card_eq hinf (k + 1)
      have hle : ∑ n ∈ s, (if 0 ≤ n ∧ ω n = true then (1 : ℕ∞) else 0) ≤ heineGridCount 0 ω := by
        rw [heineGridCount_def]
        exact sum_le_tsum s
      have hsum : ∑ n ∈ s, (if 0 ≤ n ∧ ω n = true then (1 : ℕ∞) else 0) = ((k + 1 : ℕ) : ℕ∞) := by
        have hterm : ∀ n ∈ s, (if 0 ≤ n ∧ ω n = true then (1 : ℕ∞) else 0) = 1 := by
          intro n hn
          have hmem : ω n = true := hs_sub hn
          simp [hmem]
        rw [Finset.sum_congr rfl hterm, Finset.sum_const, hs_card, nsmul_eq_mul, mul_one]
      rw [hsum, hk, Nat.cast_le] at hle
      omega
    have hcard : hfin.toFinset.card = k := by
      have hsum : heineGridCount 0 ω = (hfin.toFinset.card : ℕ∞) := by
        rw [heineGridCount_def, tsum_eq_sum (s := hfin.toFinset)]
        · have hterm : ∀ n ∈ hfin.toFinset,
              (if 0 ≤ n ∧ ω n = true then (1 : ℕ∞) else 0) = 1 := fun n hn ↦ by
            have hmem : ω n = true := (hfin.mem_toFinset).mp hn
            simp [hmem]
          rw [Finset.sum_congr rfl hterm, Finset.sum_const, nsmul_eq_mul, mul_one]
        · intro n hn
          have hnot : ω n ≠ true := fun h ↦ hn ((hfin.mem_toFinset).mpr h)
          simp [hnot]
      exact Nat.cast_injective (hsum.symm.trans hk)
    refine ⟨⟨hfin.toFinset, hcard⟩, fun n ↦ ?_⟩
    cases hω : ω n with
    | true =>
      have hn : n ∈ hfin.toFinset := (hfin.mem_toFinset).mpr hω
      simp [hn]
    | false =>
      have hn : n ∉ hfin.toFinset := fun h ↦ by
        have ht : ω n = true := (hfin.mem_toFinset).mp h
        rw [hω] at ht
        exact Bool.false_ne_true ht
      simp [hn]
  · rintro ⟨⟨S, hS⟩, hω⟩
    rw [heineGridCount_def, tsum_eq_sum (s := S)]
    · have hterm : ∀ n ∈ S, (if 0 ≤ n ∧ ω n = true then (1 : ℕ∞) else 0) = 1 := fun n hn ↦ by
        simp [hω n, hn]
      rw [Finset.sum_congr rfl hterm, Finset.sum_const, hS, nsmul_eq_mul, mul_one]
    · intro n hn
      simp [hω n, hn]

/-- Measurability of the level set $\{ \omega \mid X(t)(\omega) = k \}$ for $k \in \mathbb{N}$. -/
theorem measurableSet_heineGridCount_zero_eq (k : ℕ) :
    MeasurableSet {ω : ℕ → Bool | heineGridCount 0 ω = (k : ℕ∞)} := by
  have heq : {ω : ℕ → Bool | heineGridCount 0 ω = (k : ℕ∞)} =
      ⋃ S : {S : Finset ℕ // S.card = k}, {ω : ℕ → Bool | ∀ n : ℕ, ω n = decide (n ∈ S.1)} := by
    ext ω; simp [heineGridCount_zero_eq_coe_iff ω k]
  rw [heq]
  refine MeasurableSet.iUnion fun S ↦ ?_
  have hs : {ω : ℕ → Bool | ∀ n : ℕ, ω n = decide (n ∈ S.1)} =
      {fun n ↦ decide (n ∈ S.1)} := by ext ω; simp [funext_iff]
  rw [hs]
  exact measurableSet_singleton_pi

/-- The Heine distribution PMF: for $0 < q < 1$, $\lambda > 0$, $t > 0$,
and $k \in \mathbb{N}$,
$P(X(t) = k) = e_q(-\lambda t) \frac{q^{\binom{k}{2}} (\lambda t)^k}{[k]_q!}$. -/
theorem heineProcess_count_pmf {q lam t : ℝ} (hq₀ : 0 < q) (hq₁ : q < 1) (hlam : 0 < lam)
    (ht : 0 < t) (k : ℕ) :
    (heineProcessMeasure q lam t).real {ω | heineGridCount 0 ω = k} =
      qExp q (-(lam * t)) * (q ^ (k.choose 2) * (lam * t) ^ k / QAnalogue.qFactorial q k) := by
  have hisprob : IsProbabilityMeasure (heineProcessMeasure q lam t) :=
    isProbabilityMeasure_heineProcessMeasure hq₀ hq₁ hlam ht
  have heq : {ω : ℕ → Bool | heineGridCount 0 ω = k} =
      ⋃ S : {S : Finset ℕ // S.card = k}, {ω : ℕ → Bool | ∀ n : ℕ, ω n = decide (n ∈ S.1)} := by
    ext ω; simp [heineGridCount_zero_eq_coe_iff ω k]
  have hdisj : Pairwise (Function.onFun Disjoint fun S : {S : Finset ℕ // S.card = k} ↦
      {ω : ℕ → Bool | ∀ n : ℕ, ω n = decide (n ∈ S.1)}) := by
    intro S₁ S₂ hne
    dsimp only [Function.onFun]
    rw [Set.disjoint_left]
    intro ω h₁ h₂
    apply hne
    apply Subtype.ext
    ext n
    have hn : decide (n ∈ S₁.1) = decide (n ∈ S₂.1) := (h₁ n).symm.trans (h₂ n)
    simpa only [decide_eq_decide] using hn
  have hmeas : ∀ S : {S : Finset ℕ // S.card = k},
      MeasurableSet {ω : ℕ → Bool | ∀ n : ℕ, ω n = decide (n ∈ S.1)} := fun S ↦ by
    have hs : {ω : ℕ → Bool | ∀ n : ℕ, ω n = decide (n ∈ S.1)} =
        {fun n ↦ decide (n ∈ S.1)} := by
      ext ω
      simp [funext_iff]
    rw [hs]
    exact measurableSet_singleton_pi
  have hsum : (heineProcessMeasure q lam t).real {ω | heineGridCount 0 ω = k} =
      ∑' S : {S : Finset ℕ // S.card = k},
        (heineProcessMeasure q lam t).real {ω | ∀ n : ℕ, ω n = decide (n ∈ S.1)} := by
    rw [heq, Measure.real, measure_iUnion hdisj hmeas,
      ENNReal.tsum_toReal_eq (fun _ ↦ measure_ne_top _ _)]
    rfl
  rw [hsum]
  have hterm : (∑' S : {S : Finset ℕ // S.card = k},
      (heineProcessMeasure q lam t).real {ω | ∀ n : ℕ, ω n = decide (n ∈ S.1)}) =
      ∑' S : {S : Finset ℕ // S.card = k},
        (qExp q (-(lam * t)) * (lam * (1 - q) * t) ^ k) * q ^ (∑ n ∈ S.1, n) := by
    refine tsum_congr fun S ↦ ?_
    rw [heineProcess_exact_finset_prob hq₀ hq₁ hlam ht S.1, S.2]
  rw [hterm, tsum_mul_left, tsum_finset_card_pow_sum hq₀ hq₁ k]
  have h1q : 1 - q ≠ 0 := (sub_pos.mpr hq₁).ne'
  have hfac : QAnalogue.qFactorial q k ≠ 0 := (QCalculus.qFactorial_pos hq₀.le k).ne'
  rw [show lam * (1 - q) * t = (1 - q) * (lam * t) by ring, mul_pow]
  field_simp

/-- Almost surely under `ProbabilityTheory.heineProcessMeasure`, the set of arrival indices is
finite. -/
theorem ae_finite_heineArrivalSet {q lam t : ℝ} (hq₀ : 0 < q) (hq₁ : q < 1) (hlam : 0 < lam)
    (ht : 0 < t) :
    ∀ᵐ ω ∂(heineProcessMeasure q lam t), (heineArrivalSet ω).Finite := by
  have hisprob : IsProbabilityMeasure (heineProcessMeasure q lam t) :=
    isProbabilityMeasure_heineProcessMeasure hq₀ hq₁ hlam ht
  have hs : ∀ n : ℕ, heineProcessMeasure q lam t {ω : ℕ → Bool | ω n = true} ≤
      ENNReal.ofReal (lam * (1 - q) * t * q ^ n) := fun n ↦ by
    have hm : heineProcessMeasure q lam t {ω : ℕ → Bool | ω n = true} =
        ENNReal.ofReal ((heineProcessMeasure q lam t).real {ω : ℕ → Bool | ω n = true}) := by
      rw [Measure.real, ENNReal.ofReal_toReal (measure_ne_top _ _)]
    have hprob_eq : (heineProcessMeasure q lam t).real {ω : ℕ → Bool | ω n = true} =
        lam * (1 - q) * q ^ n * t / (1 + lam * (1 - q) * q ^ n * t) := by
      simpa only [heineIncrement_eq_one_iff] using heineProcess_increment_one hq₀ hq₁ hlam ht n
    rw [hm, hprob_eq]
    refine ENNReal.ofReal_le_ofReal ?_
    have hr := heineRate_pos hq₀ hq₁ hlam ht n
    have hden : 1 ≤ 1 + lam * (1 - q) * q ^ n * t := by linarith
    calc lam * (1 - q) * q ^ n * t / (1 + lam * (1 - q) * q ^ n * t)
        ≤ lam * (1 - q) * q ^ n * t / 1 := by gcongr
      _ = lam * (1 - q) * t * q ^ n := by ring
  have hsum_le : (∑' n : ℕ, heineProcessMeasure q lam t {ω : ℕ → Bool | ω n = true}) ≠ ∞ := by
    have hgeom : Summable fun n : ℕ ↦ lam * (1 - q) * t * q ^ n :=
      (summable_geometric_of_lt_one hq₀.le hq₁).mul_left (lam * (1 - q) * t)
    have hnn : ∀ n : ℕ, 0 ≤ lam * (1 - q) * t * q ^ n := fun n ↦ by
      have h1q : 0 ≤ 1 - q := sub_nonneg.mpr hq₁.le
      have hqn : 0 ≤ q ^ n := pow_nonneg hq₀.le n
      positivity
    have hle : (∑' n : ℕ, heineProcessMeasure q lam t {ω : ℕ → Bool | ω n = true}) ≤
        ∑' n : ℕ, ENNReal.ofReal (lam * (1 - q) * t * q ^ n) :=
      tsum_le_tsum hs
    have hfin : (∑' n : ℕ, ENNReal.ofReal (lam * (1 - q) * t * q ^ n)) ≠ ∞ := by
      rw [← ENNReal.ofReal_tsum_of_nonneg hnn hgeom]
      exact ENNReal.ofReal_ne_top
    exact ne_top_of_le_ne_top hfin hle
  simpa only [heineArrivalSet_def, Set.mem_ofPred_eq] using ae_finite_setOfPred_mem hsum_le

/-- Heine distribution PMF at an arbitrary grid point $q^m t$ ($m \in \mathbb{N}$):
$P(X(q^m t) = k) = e_q(-\lambda q^m t) \frac{q^{\binom{k}{2}} (\lambda q^m t)^k}{[k]_q!}$. -/
theorem heineProcess_count_grid_pmf {q lam t : ℝ} (hq₀ : 0 < q) (hq₁ : q < 1) (hlam : 0 < lam)
    (ht : 0 < t) (m k : ℕ) :
    (heineProcessMeasure q lam t).real {ω | heineGridCount m ω = k} =
      qExp q (-(lam * (q ^ m * t))) *
        (q ^ (k.choose 2) * (lam * (q ^ m * t)) ^ k / QAnalogue.qFactorial q k) := by
  have hprob := isProbabilityMeasure_bernoulliBoolMeasure_heine hq₀ hq₁ hlam ht
  have hinj : Function.Injective (fun j : ℕ ↦ m + j) := fun a b hab ↦ by
    dsimp at hab; omega
  have hmap : (heineProcessMeasure q lam t).map (fun ω j ↦ ω (m + j)) =
      heineProcessMeasure q lam (q ^ m * t) := by
    rw [heineProcessMeasure_def, Measure.map_infinitePi_infinitePi_of_inj hinj,
      heineProcessMeasure_def]
    congr 1; funext j; rw [heineBernoulliProb_add]
  have hmeas0 : MeasurableSet {ω : ℕ → Bool | heineGridCount 0 ω = (k : ℕ∞)} :=
    measurableSet_heineGridCount_zero_eq k
  have hpre : {ω : ℕ → Bool | heineGridCount m ω = (k : ℕ∞)} =
      (fun (ω : ℕ → Bool) j ↦ ω (m + j)) ⁻¹' {ω : ℕ → Bool | heineGridCount 0 ω = (k : ℕ∞)} := by
    ext ω; simp [heineGridCount_eq_zero_shift]
  have hmap_real : (heineProcessMeasure q lam t).real {ω | heineGridCount m ω = k} =
      (heineProcessMeasure q lam (q ^ m * t)).real {ω | heineGridCount 0 ω = k} := by
    rw [Measure.real, Measure.real, hpre, ← Measure.map_apply (by fun_prop) hmeas0, hmap]
  rw [hmap_real]
  exact heineProcess_count_pmf hq₀ hq₁ hlam (mul_pos (pow_pos hq₀ m) ht) k

/-- Impossibility of a continuous-time Heine process (`Vamvakari.tex` Definition 2.1, lines
184--208): for any $0 < q < 1$ and $\lambda > 0$, there is no probability space $(\Omega, P)$ and
nondecreasing $\mathbb{N}$-valued process $\{X(t), t > 0\}$ with independent increments on
consecutive intervals $(a, b], (b, c]$ satisfying
$P(X(t) - X(qt) = 1) = \frac{\lambda (1 - q) t}{1 + \lambda (1 - q) t}$ and
$P(X(t) - X(qt) = 0) = \frac{1}{1 + \lambda (1 - q) t}$ for all $t > 0$. -/
theorem heineContinuousTime_impossible {q lam : ℝ} (hq₀ : 0 < q) (hq₁ : q < 1) (hlam : 0 < lam)
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {X : ℝ → Ω → ℕ}
    (hX_meas : ∀ t > 0, Measurable (X t))
    (hX_mono : ∀ ⦃a b : ℝ⦄, 0 < a → a ≤ b → ∀ ω, X a ω ≤ X b ω)
    (hX_indep : ∀ ⦃a b c : ℝ⦄, 0 < a → a < b → b < c →
      IndepFun (fun ω ↦ X b ω - X a ω) (fun ω ↦ X c ω - X b ω) P)
    (hX_one : ∀ t > 0,
      P.real {ω | X t ω - X (q * t) ω = 1} = lam * (1 - q) * t / (1 + lam * (1 - q) * t))
    (hX_zero : ∀ t > 0,
      P.real {ω | X t ω - X (q * t) ω = 0} = 1 / (1 + lam * (1 - q) * t)) :
    False := by
  have h1q : 0 < 1 - q := sub_pos.mpr hq₁
  have hdich : ∀ {t u : ℝ}, 0 < t → q * t < u → u < t →
      (∀ᵐ ω ∂P, X u ω - X (q * t) ω = 0) ∨ (∀ᵐ ω ∂P, X t ω - X u ω = 0) := by
    intro t u ht hqu hut
    have hqt_pos : 0 < q * t := mul_pos hq₀ ht
    have hu_pos : 0 < u := hqt_pos.trans hqu
    let D : Ω → ℕ := fun ω ↦ X t ω - X (q * t) ω
    have hDm : Measurable D := (hX_meas t ht).sub (hX_meas (q * t) hqt_pos)
    have hdisj : Disjoint {ω | D ω = 0} {ω | D ω = 1} :=
      Set.disjoint_left.mpr fun ω h0 h1 ↦ by simp_all
    have hu : {ω | D ω ≤ 1} = {ω | D ω = 0} ∪ {ω | D ω = 1} := by ext ω; simp; omega
    have hsum1 : P.real {ω | D ω ≤ 1} = 1 := by
      rw [hu, measureReal_union hdisj (hDm (measurableSet_singleton 1)), hX_zero t ht, hX_one t ht]
      have hden : 1 + lam * (1 - q) * t ≠ 0 := by positivity
      field_simp [hden]
    have hge2 : P {ω | 2 ≤ D ω} = 0 := by
      have hc : {ω | 2 ≤ D ω} = {ω | D ω ≤ 1}ᶜ := by ext ω; simp; omega
      have hm1 : MeasurableSet {ω | D ω ≤ 1} := hDm measurableSet_Iic
      have h0 : P.real {ω | 2 ≤ D ω} = 0 := by
        rw [hc, measureReal_compl hm1, measureReal_def, measure_univ, ENNReal.toReal_one, hsum1,
          sub_self]
      exact (measureReal_eq_zero_iff (measure_ne_top P _)).mp h0
    let f : Ω → ℕ := fun ω ↦ X u ω - X (q * t) ω
    let g : Ω → ℕ := fun ω ↦ X t ω - X u ω
    have hsub : f ⁻¹' Set.Ici 1 ∩ g ⁻¹' Set.Ici 1 ⊆ {ω | 2 ≤ D ω} := fun ω ⟨hf, hg⟩ ↦ by
      have := hX_mono hqt_pos hqu.le ω; have := hX_mono hu_pos hut.le ω
      simp only [Set.mem_preimage, Set.mem_Ici, f, g, Set.mem_ofPred_eq, D] at *; omega
    have hind := (hX_indep hqt_pos hqu hut).measure_inter_preimage_eq_mul
      (Set.Ici 1) (Set.Ici 1) measurableSet_Ici measurableSet_Ici
    rw [measure_mono_null hsub hge2] at hind
    rcases mul_eq_zero.mp hind.symm with hf0 | hg0
    · left; rw [ae_iff]; convert hf0 using 2; ext ω; simp; omega
    · right; rw [ae_iff]; convert hg0 using 2; ext ω; simp; omega
  let s : ℝ := (1 + q) / 2
  have hqs : q < s := by dsimp [s]; linarith
  have hs1 : s < 1 := by dsimp [s]; linarith
  have hs_pos : 0 < s := hq₀.trans hqs
  have hqqs : q * q < q * s := mul_lt_mul_of_pos_left hqs hq₀
  have hqsq : q * s < q := mul_lt_of_lt_one_right hq₀ hs1
  have hqs_pos : 0 < q * s := mul_pos hq₀ hs_pos
  have hqq_pos : 0 < q * q := mul_pos hq₀ hq₀
  have hp_inj : ∀ {a b : ℝ}, 0 < a → 0 < b →
      P.real {ω | X a ω - X (q * a) ω = 1} = P.real {ω | X b ω - X (q * b) ω = 1} → a = b := by
    intro a b ha hb heq
    rw [hX_one a ha, hX_one b hb] at heq
    have hda : 1 + lam * (1 - q) * a ≠ 0 := by positivity
    have hdb : 1 + lam * (1 - q) * b ≠ 0 := by positivity
    rw [div_eq_div_iff hda hdb] at heq
    have hmul : lam * (1 - q) * (a - b) = 0 := by linarith
    exact sub_eq_zero.mp ((mul_eq_zero.mp hmul).resolve_left (mul_ne_zero hlam.ne' h1q.ne'))
  have hzero_lt_one : ∀ {a : ℝ}, 0 < a → (∀ᵐ ω ∂P, X a ω - X (q * a) ω = 0) → False := by
    intro a ha hae
    have hden : 0 < 1 + lam * (1 - q) * a := by positivity
    have hm0 : MeasurableSet {ω | X a ω - X (q * a) ω = 0} :=
      ((hX_meas a ha).sub (hX_meas (q * a) (mul_pos hq₀ ha))) (measurableSet_singleton 0)
    have h0 : P.real {ω | X a ω - X (q * a) ω = 0}ᶜ = 0 := by
      rw [show {ω | X a ω - X (q * a) ω = 0}ᶜ = {ω | X a ω - X (q * a) ω ≠ 0} from rfl,
        measureReal_def, ae_iff.mp hae, ENNReal.toReal_zero]
    rw [measureReal_compl hm0, measureReal_def, measure_univ, ENNReal.toReal_one,
      hX_zero a ha] at h0
    have heq : 1 = 1 + lam * (1 - q) * a := (div_eq_one_iff_eq hden.ne').mp (by linarith)
    linarith [mul_pos (mul_pos hlam h1q) ha]
  have hcase_sq : (∀ᵐ ω ∂P, X s ω - X q ω = 0) → False := by
    intro hsq
    rcases hdich hq₀ hqqs hqsq with hqsqq | hqqs'
    · refine hqs.ne (hp_inj hq₀ hs_pos (measureReal_congr ?_))
      filter_upwards [hsq, hqsqq] with ω h1 h2
      have m1 := hX_mono hqq_pos hqqs.le ω; have m2 := hX_mono hqs_pos hqsq.le ω
      have m3 := hX_mono hq₀ hqs.le ω
      have heq : X q ω - X (q * q) ω = X s ω - X (q * s) ω := by omega
      simp [heq]
    · refine hzero_lt_one hs_pos ?_
      filter_upwards [hsq, hqqs'] with ω h1 h2
      have m1 := hX_mono hqs_pos hqsq.le ω; have m2 := hX_mono hq₀ hqs.le ω; omega
  rcases hdich zero_lt_one (by simpa using hqs) hs1 with hsq | h1s
  · exact hcase_sq (by simpa only [mul_one] using hsq)
  · rcases hdich hs_pos hqsq hqs with hqqs' | hsq
    · refine hs1.ne (hp_inj hs_pos zero_lt_one (measureReal_congr ?_))
      filter_upwards [h1s, hqqs'] with ω h1 h2
      have m1 := hX_mono hqs_pos hqsq.le ω; have m2 := hX_mono hq₀ hqs.le ω
      have m3 := hX_mono hs_pos hs1.le ω
      have heq : X s ω - X (q * s) ω = X 1 ω - X (q * 1) ω := by rw [mul_one]; omega
      simp [heq]
    · exact hcase_sq hsq

end CountingAndPMF

/-! ### Waiting times and conditional joint $q$-density -/

section WaitingTimesAndBasic1

/-- The $k$-th waiting time $T_{k+1}$ (0-indexed) of the Heine process: when the arrival index set
is finite with at least `k + 1` elements, it takes the `k`-th largest arrival index `n` (smallest
waiting time $t q^n$); otherwise `0`. -/
@[expose, nolint defsWithUnderscore]
noncomputable def heineWaitingTime (q t : ℝ) (k : ℕ) (ω : ℕ → Bool) : ℝ := by
  classical
  exact if h : (heineArrivalSet ω).Finite then
    if hk : k < h.toFinset.card then
      t * q ^ ((h.toFinset.sort (· ≥ ·))[k]'(by simpa [Finset.length_sort] using hk))
    else 0
  else 0

/-- Unfolding identity for `ProbabilityTheory.heineWaitingTime`. -/
theorem heineWaitingTime_def (q t : ℝ) (k : ℕ) (ω : ℕ → Bool) :
    heineWaitingTime q t k ω = by
      classical
      exact if h : (heineArrivalSet ω).Finite then
        if hk : k < h.toFinset.card then
          t * q ^ ((h.toFinset.sort (· ≥ ·))[k]'(by simpa [Finset.length_sort] using hk))
        else 0
      else 0 := rfl

/-- Measurability of the $k$-th waiting time `ProbabilityTheory.heineWaitingTime q t k` on
`ℕ → Bool`. -/
theorem measurable_heineWaitingTime (q t : ℝ) (k : ℕ) : Measurable (heineWaitingTime q t k) := by
  classical
  have hzero : ∀ ω : ℕ → Bool, (∀ S : Finset ℕ, ω ≠ fun m ↦ decide (m ∈ S)) →
      heineWaitingTime q t k ω = 0 := by
    intro ω hω
    have hinf : ¬ (heineArrivalSet ω).Finite := by
      intro hfin
      apply hω hfin.toFinset
      ext m
      cases h : ω m <;> simp [hfin.mem_toFinset, h]
    rw [heineWaitingTime_def, dite_eq_right hinf]
  intro U _
  by_cases h0 : (0 : ℝ) ∈ U
  · have hcomp : (heineWaitingTime q t k ⁻¹' U)ᶜ =
        ⋃ (S : Finset ℕ) (_ : heineWaitingTime q t k (fun m ↦ decide (m ∈ S)) ∉ U),
          ({fun m : ℕ ↦ decide (m ∈ S)} : Set (ℕ → Bool)) := by
      ext ω
      simp only [Set.mem_compl_iff, Set.mem_preimage, Set.mem_iUnion, Set.mem_singleton_iff]
      constructor
      · intro hnot
        by_contra hnone
        push Not at hnone
        exact hnot (hzero ω (fun S hS ↦ hnone S (hS ▸ hnot) hS) ▸ h0)
      · rintro ⟨S, hS, rfl⟩
        exact hS
    rw [← MeasurableSet.compl_iff, hcomp]
    exact MeasurableSet.iUnion fun _ ↦ MeasurableSet.iUnion fun _ ↦ measurableSet_singleton_pi
  · have hpre : heineWaitingTime q t k ⁻¹' U =
        ⋃ (S : Finset ℕ) (_ : heineWaitingTime q t k (fun m ↦ decide (m ∈ S)) ∈ U),
          ({fun m : ℕ ↦ decide (m ∈ S)} : Set (ℕ → Bool)) := by
      ext ω
      simp only [Set.mem_preimage, Set.mem_iUnion, Set.mem_singleton_iff]
      constructor
      · intro hmem
        by_contra hnone
        push Not at hnone
        exact h0 (hzero ω (fun S hS ↦ hnone S (hS ▸ hmem) hS) ▸ hmem)
      · rintro ⟨S, hS, rfl⟩
        exact hS
    rw [hpre]
    exact MeasurableSet.iUnion fun _ ↦ MeasurableSet.iUnion fun _ ↦ measurableSet_singleton_pi

private lemma heineWaitingTime_of_eq_finset {q t : ℝ} {k : ℕ} {ω : ℕ → Bool}
    (S : Finset ℕ) (hω : ∀ m : ℕ, ω m = decide (m ∈ S)) (hk : k < S.card) :
    heineWaitingTime q t k ω =
      t * q ^ ((S.sort (· ≥ ·))[k]'(by rw [Finset.length_sort]; exact hk)) := by
  classical
  have hfin : (heineArrivalSet ω).Finite := by
    refine S.finite_toSet.subset fun m hm ↦ ?_
    simpa [hω m] using hm
  have htoFin : hfin.toFinset = S := by
    ext m
    simp [hfin.mem_toFinset, hω m]
  rw [heineWaitingTime_def, dite_eq_left hfin]
  have hk' : k < hfin.toFinset.card := htoFin ▸ hk
  rw [dite_eq_left hk']
  congr 2
  have hsort : hfin.toFinset.sort (· ≥ ·) = S.sort (· ≥ ·) := by rw [htoFin]
  simp only [hsort]

private lemma sort_image_strictAnti {ν : ℕ} {n : Fin ν → ℕ} (hn : StrictAnti n) :
    (Finset.univ.image n).sort (· ≥ ·) = List.ofFn n := by
  classical
  let l := List.ofFn n
  have hnodup : l.Nodup := by
    rw [List.nodup_ofFn]
    exact hn.injective
  have hpair : l.Pairwise (· ≥ ·) := by
    rw [List.pairwise_iff_getElem]
    intro i j hi hj hij
    simp only [l, List.getElem_ofFn]
    exact (hn (Fin.mk_lt_mk.mpr hij)).le
  have htoFin : l.toFinset = Finset.univ.image n := by
    ext x
    simp [l, List.mem_ofFn]
  rw [← htoFin]
  exact (List.toFinset_sort (· ≥ ·) hnodup).mpr hpair

private lemma heineWaiting_event_eq {q t : ℝ} (hq₀ : 0 < q) (hq₁ : q < 1) (ht : 0 < t)
    {ν : ℕ} {n : Fin ν → ℕ} (hn : StrictAnti n) :
    {ω : ℕ → Bool | heineGridCount 0 ω = (ν : ℕ∞) ∧
      ∀ i : Fin ν, q * (t * q ^ (n i)) < heineWaitingTime q t i ω ∧
        heineWaitingTime q t i ω ≤ t * q ^ (n i)} =
      {ω : ℕ → Bool | ∀ m : ℕ, ω m = decide (m ∈ Finset.univ.image n)} := by
  classical
  let S : Finset ℕ := Finset.univ.image n
  have hcard : S.card = ν := by
    rw [Finset.card_image_of_injective _ hn.injective, Finset.card_fin]
  have hsort : S.sort (· ≥ ·) = List.ofFn n := sort_image_strictAnti hn
  ext ω
  constructor
  · rintro ⟨hcnt, hwait⟩
    have hfin : (heineArrivalSet ω).Finite := by
      obtain ⟨S', hS'⟩ := (heineGridCount_zero_eq_coe_iff ω ν).mp hcnt
      refine S'.1.finite_toSet.subset fun m hm ↦ ?_
      simpa [hS' m] using hm
    have htoFin_card : hfin.toFinset.card = ν := by
      obtain ⟨S', hS'⟩ := (heineGridCount_zero_eq_coe_iff ω ν).mp hcnt
      have heqS : hfin.toFinset = S'.1 := by
        ext m; simp [hfin.mem_toFinset, hS' m]
      rw [heqS, S'.2]
    let s := hfin.toFinset.sort (· ≥ ·)
    have hs_len : s.length = ν := by rw [Finset.length_sort, htoFin_card]
    have hs_eq : ∀ i : Fin ν, s[i.1]'(by rw [hs_len]; exact i.2) = n i := by
      intro i
      have hwi := hwait i
      have hi_lt : (i : ℕ) < hfin.toFinset.card := htoFin_card ▸ i.2
      have hwait_i : heineWaitingTime q t i ω =
          t * q ^ (s[i.1]'(by rw [hs_len]; exact i.2)) := by
        rw [heineWaitingTime_def, dite_eq_left hfin, dite_eq_left hi_lt]
      rw [hwait_i] at hwi
      have h1 : q ^ (n i + 1) < q ^ (s[i.1]'(by rw [hs_len]; exact i.2)) := by
        have hlt := (mul_lt_mul_iff_right₀ ht).mp (by
          calc t * q ^ (n i + 1) = q * (t * q ^ (n i)) := by rw [pow_succ']; ring
            _ < t * q ^ (s[i.1]'(by rw [hs_len]; exact i.2)) := hwi.1)
        exact hlt
      have h2 : q ^ (s[i.1]'(by rw [hs_len]; exact i.2)) ≤ q ^ (n i) :=
        (mul_le_mul_iff_right₀ ht).mp hwi.2
      have hanti : StrictAnti (fun k : ℕ ↦ q ^ k) := pow_right_strictAnti₀ hq₀ hq₁
      have hk1 : s[i.1]'(by rw [hs_len]; exact i.2) < n i + 1 :=
        hanti.lt_iff_gt.mp h1
      have hk2 : n i ≤ s[i.1]'(by rw [hs_len]; exact i.2) :=
        hanti.le_iff_ge.mp h2
      omega
    have hs_list : s = List.ofFn n := by
      refine List.ext_getElem (by rw [hs_len, List.length_ofFn]) fun j hj₁ hj₂ ↦ ?_
      rw [List.getElem_ofFn]
      exact hs_eq ⟨j, by rwa [List.length_ofFn] at hj₂⟩
    have htoFin_eq : hfin.toFinset = S := by
      have hmem : ∀ m, m ∈ hfin.toFinset ↔ m ∈ s := fun m ↦ (Finset.mem_sort _).symm
      ext m
      rw [hmem, hs_list, List.mem_ofFn]
      simp [S]
    intro m
    cases hωm : ω m with
    | true =>
      have hm : m ∈ S := htoFin_eq ▸ (hfin.mem_toFinset).mpr hωm
      exact (decide_eq_true hm).symm
    | false =>
      have hm : m ∉ S := fun hmS ↦ by
        have ht' : ω m = true := (hfin.mem_toFinset).mp (htoFin_eq ▸ hmS)
        rw [hωm] at ht'
        exact Bool.false_ne_true ht'
      exact (decide_eq_false hm).symm
  · intro hω
    refine ⟨(heineGridCount_zero_eq_coe_iff ω ν).mpr ⟨⟨S, hcard⟩, hω⟩, fun i ↦ ?_⟩
    have hwi : heineWaitingTime q t i ω = t * q ^ (n i) := by
      have hbase := @heineWaitingTime_of_eq_finset q t i.1 ω S hω (by rw [hcard]; exact i.2)
      simp only [hsort, List.getElem_ofFn] at hbase
      exact hbase
    rw [hwi]
    refine ⟨?_, le_rfl⟩
    have hpos : 0 < t * q ^ (n i) := mul_pos ht (pow_pos hq₀ (n i))
    exact mul_lt_of_lt_one_left hpos hq₁

/-- Whenever $X(t)(\omega) = \nu \in \mathbb{N}$, the $\nu$ waiting times $T_1(\omega), \dots,
T_\nu(\omega)$ equal $t q^{n_i}$ for a strictly decreasing index sequence `n : Fin ν → ℕ`. -/
theorem heineWaiting_mem_range_strictAnti (q t : ℝ) {ν : ℕ} {ω : ℕ → Bool}
    (hcnt : heineGridCount 0 ω = (ν : ℕ∞)) :
    ∃ n : Fin ν → ℕ, StrictAnti n ∧
      ∀ i : Fin ν, heineWaitingTime q t i.1 ω = t * q ^ (n i) := by
  classical
  obtain ⟨⟨S, hS⟩, hω⟩ := (heineGridCount_zero_eq_coe_iff ω ν).mp hcnt
  let n : Fin ν → ℕ :=
    fun i ↦ (S.sort (· ≥ ·))[i.1]'(by rw [Finset.length_sort, hS]; exact i.2)
  have hpair : (S.sort (· ≥ ·)).Pairwise (· ≥ ·) := S.pairwise_sort (· ≥ ·)
  have hnodup : (S.sort (· ≥ ·)).Nodup := S.sort_nodup (· ≥ ·)
  have hn : StrictAnti n := by
    intro i j hij
    have hi_len : i.1 < (S.sort (· ≥ ·)).length := by rw [Finset.length_sort, hS]; exact i.2
    have hj_len : j.1 < (S.sort (· ≥ ·)).length := by rw [Finset.length_sort, hS]; exact j.2
    have hge : n j ≤ n i := List.pairwise_iff_getElem.mp hpair i.1 j.1 hi_len hj_len hij
    have hne : n i ≠ n j := fun h ↦
      hij.ne (Fin.ext ((hnodup.getElem_inj_iff).mp h))
    exact lt_of_le_of_ne hge (Ne.symm hne)
  refine ⟨n, hn, fun i ↦ ?_⟩
  exact @heineWaitingTime_of_eq_finset q t i.1 ω S hω (by rw [hS]; exact i.2)

/-- Exact cylinder characterization of realizing a given grid waiting-time vector
$t q^{n_i}$ ($n$ strictly decreasing) when $X(t) = \nu$:
$\{ \omega \mid X(t)(\omega) = \nu \land \forall i,\; T_{i+1}(\omega) = t q^{n_i} \} =
 \{ \omega \mid \forall m,\; \omega(m) = \mathrm{decide}(m \in \mathrm{image}(n)) \}$. -/
theorem heineWaiting_eq_grid_event {q t : ℝ} (hq₀ : 0 < q) (hq₁ : q < 1) (ht : 0 < t)
    {ν : ℕ} {n : Fin ν → ℕ} (hn : StrictAnti n) :
    {ω : ℕ → Bool | heineGridCount 0 ω = (ν : ℕ∞) ∧
      ∀ i : Fin ν, heineWaitingTime q t i.1 ω = t * q ^ (n i)} =
      {ω : ℕ → Bool | ∀ m : ℕ, ω m = decide (m ∈ Finset.univ.image n)} := by
  rw [← heineWaiting_event_eq hq₀ hq₁ ht hn]
  ext ω
  simp only [Set.mem_ofPred_eq, and_congr_right_iff]
  intro hcnt
  constructor
  · intro h i
    rw [h i]
    have hpos : 0 < t * q ^ (n i) := mul_pos ht (pow_pos hq₀ (n i))
    exact ⟨mul_lt_of_lt_one_left hpos hq₁, le_rfl⟩
  · intro h
    have hmem : ω ∈ {ω : ℕ → Bool | ∀ m : ℕ, ω m = decide (m ∈ Finset.univ.image n)} := by
      rw [← heineWaiting_event_eq hq₀ hq₁ ht hn]
      exact ⟨hcnt, h⟩
    intro i
    let S : Finset ℕ := Finset.univ.image n
    have hcard : S.card = ν := by
      rw [Finset.card_image_of_injective _ hn.injective, Finset.card_fin]
    have hsort : S.sort (· ≥ ·) = List.ofFn n := sort_image_strictAnti hn
    have hbase := @heineWaitingTime_of_eq_finset q t i.1 ω S hmem (by rw [hcard]; exact i.2)
    simp only [hsort, List.getElem_ofFn] at hbase
    exact hbase

/-- Conditional probability for the waiting times of the Heine process:
for $0 < q < 1$, $\lambda > 0$, $t > 0$, $\nu \in \mathbb{N}$, and any strictly decreasing
`n : Fin ν → ℕ` (so $t_i = t q^{n_i}$ are strictly increasing waiting-time grid points),
$$P\big(\forall i,\; q t_i < T_{i+1} \le t_i \;\big|\; X(t) = \nu\big) =
  \frac{[\nu]_q!}{q^{\binom{\nu}{2}} t^\nu} \prod_{i=0}^{\nu-1} (1 - q) t_i.$$ -/
theorem heineWaitingTimes_cond_prob {q lam t : ℝ} (hq₀ : 0 < q) (hq₁ : q < 1) (hlam : 0 < lam)
    (ht : 0 < t) {ν : ℕ} {n : Fin ν → ℕ} (hn : StrictAnti n) :
    (heineProcessMeasure q lam t).real
        {ω | heineGridCount 0 ω = ν ∧
          ∀ i : Fin ν, q * (t * q ^ (n i)) < heineWaitingTime q t i ω ∧
            heineWaitingTime q t i ω ≤ t * q ^ (n i)} /
      (heineProcessMeasure q lam t).real {ω | heineGridCount 0 ω = ν} =
      (QAnalogue.qFactorial q ν / (q ^ (ν.choose 2) * t ^ ν)) *
        ∏ i : Fin ν, ((1 - q) * (t * q ^ (n i))) := by
  let S : Finset ℕ := Finset.univ.image n
  have hcard : S.card = ν := by
    rw [Finset.card_image_of_injective _ hn.injective, Finset.card_fin]
  have hsum_idx : ∑ m ∈ S, m = ∑ i : Fin ν, n i :=
    Finset.sum_image (fun _ _ _ _ h ↦ hn.injective h)
  rw [heineWaiting_event_eq hq₀ hq₁ ht hn,
    heineProcess_exact_finset_prob hq₀ hq₁ hlam ht S,
    heineProcess_count_pmf hq₀ hq₁ hlam ht ν, hcard, hsum_idx]
  have heqExp : qExp q (-(lam * t)) ≠ 0 := (qExp_neg_pos hq₀ hq₁ hlam ht).ne'
  have hqpow : q ^ (ν.choose 2) ≠ 0 := (pow_pos hq₀ (ν.choose 2)).ne'
  have hlamt : (lam * t) ^ ν ≠ 0 := (pow_pos (mul_pos hlam ht) ν).ne'
  have hqfac : QAnalogue.qFactorial q ν ≠ 0 := (QCalculus.qFactorial_pos hq₀.le ν).ne'
  have htpow : t ^ ν ≠ 0 := (pow_pos ht ν).ne'
  have hprod : (∏ i : Fin ν, ((1 - q) * (t * q ^ (n i)))) =
      (1 - q) ^ ν * t ^ ν * q ^ (∑ i : Fin ν, n i) := by
    rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib, Finset.prod_const,
      Finset.prod_const, Finset.card_fin, Finset.prod_pow_eq_pow_sum]
    ring
  rw [hprod, show lam * (1 - q) * t = (1 - q) * (lam * t) by ring, mul_pow]
  field_simp

/-- Conditional joint $q$-density (Eq. (76) in Theorem 3.12): dividing the
conditional probability in `ProbabilityTheory.heineWaitingTimes_cond_prob` by the grid cell
volume $\prod_{i=0}^{\nu-1} (1 - q) t_i$ yields $[\nu]_q! / (q^{\binom{\nu}{2}} t^\nu)$,
independent of $\lambda$ and of the choice of strictly decreasing grid indices `n`. -/
theorem heineWaitingTimes_cond_qDensity {q lam t : ℝ} (hq₀ : 0 < q) (hq₁ : q < 1) (hlam : 0 < lam)
    (ht : 0 < t) {ν : ℕ} {n : Fin ν → ℕ} (hn : StrictAnti n) :
    ((heineProcessMeasure q lam t).real
          {ω | heineGridCount 0 ω = ν ∧
            ∀ i : Fin ν, q * (t * q ^ (n i)) < heineWaitingTime q t i ω ∧
              heineWaitingTime q t i ω ≤ t * q ^ (n i)} /
        (heineProcessMeasure q lam t).real {ω | heineGridCount 0 ω = ν}) /
      (∏ i : Fin ν, ((1 - q) * (t * q ^ (n i)))) =
      QAnalogue.qFactorial q ν / (q ^ (ν.choose 2) * t ^ ν) := by
  rw [heineWaitingTimes_cond_prob hq₀ hq₁ hlam ht hn]
  have hprod_ne : (∏ i : Fin ν, ((1 - q) * (t * q ^ (n i)))) ≠ 0 := by
    refine Finset.prod_ne_zero_iff.mpr fun i _ ↦ ?_
    have h1q : 0 < 1 - q := sub_pos.mpr hq₁
    have hqn : 0 < q ^ (n i) := pow_pos hq₀ (n i)
    positivity
  exact mul_div_cancel_right₀ _ hprod_ne

/-- Adjacent-interval specialization of `ProbabilityTheory.heineWaitingTimes_cond_qDensity` with
`n i = ν - 1 - i`, corresponding to $T_{i+1} \in (q^{\nu - i} t, q^{\nu - 1 - i} t]$ for all
$i \in \mathrm{Fin}\,\nu$. -/
theorem heineWaitingTimes_cond_qDensity_adjacent {q lam t : ℝ} (hq₀ : 0 < q) (hq₁ : q < 1)
    (hlam : 0 < lam) (ht : 0 < t) {ν : ℕ} :
    ((heineProcessMeasure q lam t).real
          {ω | heineGridCount 0 ω = ν ∧
            ∀ i : Fin ν,
              q * (t * q ^ (ν - 1 - i.1)) < heineWaitingTime q t i ω ∧
                heineWaitingTime q t i ω ≤ t * q ^ (ν - 1 - i.1)} /
        (heineProcessMeasure q lam t).real {ω | heineGridCount 0 ω = ν}) /
      (∏ i : Fin ν, ((1 - q) * (t * q ^ (ν - 1 - i.1)))) =
      QAnalogue.qFactorial q ν / (q ^ (ν.choose 2) * t ^ ν) := by
  have hn : StrictAnti (fun i : Fin ν ↦ ν - 1 - i.1) := fun i j hij ↦ by
    have hi : i.1 < ν := i.2
    have hj : j.1 < ν := j.2
    have hij' : i.1 < j.1 := hij
    dsimp; omega
  exact heineWaitingTimes_cond_qDensity hq₀ hq₁ hlam ht hn

/-- The conditional measure `heineProcessMeasure q lam t[| {ω | heineGridCount 0 ω = (ν : ℕ∞)}]`
is a probability measure for all `0 < q < 1`, `0 < lam`, `0 < t`, and `ν : ℕ`. -/
theorem heineWaitingTimes_cond_isProbabilityMeasure {q lam t : ℝ} (hq₀ : 0 < q) (hq₁ : q < 1)
    (hlam : 0 < lam) (ht : 0 < t) (ν : ℕ) :
    IsProbabilityMeasure
      ((heineProcessMeasure q lam t)[| {ω | heineGridCount 0 ω = (ν : ℕ∞)}]) := by
  have hprob := isProbabilityMeasure_heineProcessMeasure hq₀ hq₁ hlam ht
  have hne_real :
      (heineProcessMeasure q lam t).real {ω | heineGridCount 0 ω = (ν : ℕ∞)} ≠ 0 := by
    rw [heineProcess_count_pmf hq₀ hq₁ hlam ht ν]
    have heq : 0 < qExp q (-(lam * t)) := qExp_neg_pos hq₀ hq₁ hlam ht
    have hfac : 0 < QAnalogue.qFactorial q ν := QCalculus.qFactorial_pos hq₀.le ν
    positivity
  have hne : heineProcessMeasure q lam t {ω | heineGridCount 0 ω = (ν : ℕ∞)} ≠ 0 := by
    intro h0
    apply hne_real
    simp [measureReal_def, h0]
  exact cond_isProbabilityMeasure hne

/-- Packaging the conditional Heine waiting times given `X(t) = ν` as a multivariate
$q$-continuous random vector with density `qUniformJointOrderClosedQDensity q t ν`
(`Vamvakari.tex` Corollary 3.11 and Theorem 3.12). -/
theorem heineWaitingTimes_cond_isMultivariateQContinuousOn {q lam t : ℝ} (hq₀ : 0 < q)
    (hq₁ : q < 1) (hlam : 0 < lam) (ht : 0 < t) (ν : ℕ) :
    IsMultivariateQContinuousOn q t
      ((heineProcessMeasure q lam t)[| {ω | heineGridCount 0 ω = (ν : ℕ∞)}])
      (fun i : Fin ν ↦ heineWaitingTime q t i.1)
      (qUniformJointOrderClosedQDensity q t ν) := by
  classical
  let μ := heineProcessMeasure q lam t
  let B : Set (ℕ → Bool) := {ω | heineGridCount 0 ω = (ν : ℕ∞)}
  let P := μ[| B]
  let T : Fin ν → (ℕ → Bool) → ℝ := fun i ω ↦ heineWaitingTime q t i.1 ω
  have hμprob : IsProbabilityMeasure μ := isProbabilityMeasure_heineProcessMeasure hq₀ hq₁ hlam ht
  have hPprob : IsProbabilityMeasure P :=
    heineWaitingTimes_cond_isProbabilityMeasure hq₀ hq₁ hlam ht ν
  have hBmeas : MeasurableSet B := measurableSet_heineGridCount_zero_eq ν
  have hTm : AEMeasurable (fun ω i ↦ T i ω) P :=
    (measurable_pi_iff.mpr fun i : Fin ν ↦ measurable_heineWaitingTime q t i.1).aemeasurable
  have hgrid_anti_iff : ∀ n : Fin ν → ℕ,
      (fun i ↦ t * q ^ (n i)) ∈ qorderedClosedSet q t ν ↔ StrictAnti n := by
    intro n
    rw [qorderedClosedSet_def]
    constructor
    · rintro ⟨_, hstep⟩ i j hij
      have hsucc : ∀ (a b : ℕ) (hab : a < b) (hb : b < ν),
          n ⟨b, hb⟩ < n ⟨a, Nat.lt_trans hab hb⟩ := by
        intro a b hab hb
        induction b, hab using Nat.le_induction with
        | base =>
          have hst := hstep ⟨a, by omega⟩ hb
          have hpos : 0 < t * q ^ (n ⟨a + 1, hb⟩) := mul_pos ht (pow_pos hq₀ _)
          have hlt' : t * q ^ (n ⟨a, Nat.lt_trans (Nat.lt_succ_self a) hb⟩) <
              t * q ^ (n ⟨a + 1, hb⟩) :=
            hst.trans_lt (mul_lt_of_lt_one_left hpos hq₁)
          exact (pow_right_strictAnti₀ hq₀ hq₁).lt_iff_gt.mp ((mul_lt_mul_iff_right₀ ht).mp hlt')
        | succ m hm ih =>
          have hst := hstep ⟨m, by omega⟩ hb
          have hpos : 0 < t * q ^ (n ⟨m + 1, hb⟩) := mul_pos ht (pow_pos hq₀ _)
          have hlt' : t * q ^ (n ⟨m, by omega⟩) < t * q ^ (n ⟨m + 1, hb⟩) :=
            hst.trans_lt (mul_lt_of_lt_one_left hpos hq₁)
          exact ((pow_right_strictAnti₀ hq₀ hq₁).lt_iff_gt.mp
            ((mul_lt_mul_iff_right₀ ht).mp hlt')).trans (ih (by omega))
      exact hsucc i.1 j.1 hij j.2
    · intro hn
      refine ⟨fun i ↦ ⟨mul_pos ht (pow_pos hq₀ _),
          mul_le_of_le_one_right ht.le (pow_le_one₀ hq₀.le hq₁.le)⟩, fun i hi ↦ ?_⟩
      have hni : n ⟨i.1 + 1, hi⟩ + 1 ≤ n i := hn (Fin.mk_lt_mk.mpr (Nat.lt_succ_self i.1))
      have hpow : q ^ (n i) ≤ q ^ (n ⟨i.1 + 1, hi⟩ + 1) :=
        (pow_right_strictAnti₀ hq₀ hq₁).antitone hni
      calc t * q ^ (n i) ≤ t * q ^ (n ⟨i.1 + 1, hi⟩ + 1) :=
            mul_le_mul_of_nonneg_left hpow ht.le
        _ = q * (t * q ^ (n ⟨i.1 + 1, hi⟩)) := by rw [pow_succ']; ring
  have hsupp : (P.map fun ω i ↦ T i ω)
      (Set.range fun n : Fin ν → ℕ ↦ fun i ↦ t * q ^ (n i))ᶜ = 0 := by
    rw [Measure.map_apply_of_aemeasurable hTm (Set.countable_range _).measurableSet.compl]
    have hpre_disj :
        Disjoint ((fun ω i ↦ T i ω) ⁻¹' (Set.range fun n : Fin ν → ℕ ↦ fun i ↦ t * q ^ (n i))ᶜ)
          B := by
      rw [Set.disjoint_left]
      intro ω hω hBmem
      apply hω
      obtain ⟨n, _, hn_eq⟩ := heineWaiting_mem_range_strictAnti q t hBmem
      exact ⟨n, funext fun i ↦ (hn_eq i).symm⟩
    simp only [P, ProbabilityTheory.cond, smul_apply, smul_eq_mul]
    rw [Measure.restrict_apply₀' hBmeas.nullMeasurableSet, hpre_disj.inter_eq, measure_empty,
      mul_zero]
  refine isMultivariateQContinuousOn_of_singleton_grid hq₀ hq₁ ht hTm hsupp
    (fun _ ↦ qUniformJointOrderClosedQDensity_nonneg hq₀.le ht.le ν _) (fun n ↦ ?_)
  · by_cases hn : StrictAnti n
    · have hmem : (fun i ↦ t * q ^ (n i)) ∈ qorderedClosedSet q t ν :=
        (hgrid_anti_iff n).mpr hn
      have hcond_real : P.real {ω | ∀ i : Fin ν, T i ω = t * q ^ (n i)} =
          μ.real ({ω | ∀ i : Fin ν, T i ω = t * q ^ (n i)} ∩ B) / μ.real B := by
        dsimp only [P]
        rw [measureReal_def, ProbabilityTheory.cond, smul_apply, smul_eq_mul,
          Measure.restrict_apply₀' hBmeas.nullMeasurableSet, ENNReal.toReal_mul,
          ENNReal.toReal_inv, ← measureReal_def, ← measureReal_def, div_eq_mul_inv, mul_comm]
      have hinter_eq : {ω | ∀ i : Fin ν, T i ω = t * q ^ (n i)} ∩ B =
          {ω | heineGridCount 0 ω = (ν : ℕ∞) ∧
            ∀ i : Fin ν, q * (t * q ^ (n i)) < heineWaitingTime q t i.1 ω ∧
              heineWaitingTime q t i.1 ω ≤ t * q ^ (n i)} := by
        rw [heineWaiting_event_eq hq₀ hq₁ ht hn, ← heineWaiting_eq_grid_event hq₀ hq₁ ht hn]
        ext ω
        simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, B, T, and_comm]
      rw [hcond_real, hinter_eq, heineWaitingTimes_cond_prob hq₀ hq₁ hlam ht hn,
        qUniformJointOrderClosedQDensity_of_mem hmem]
      have hprod_eq : (∏ i : Fin ν, (1 - q) * (t * q ^ (n i))) =
          ∏ i : Fin ν, (1 - q) * t * q ^ (n i) :=
        Finset.prod_congr rfl fun i _ ↦ by ring
      rw [hprod_eq, mul_comm]
    · have hinter_empty : {ω | ∀ i : Fin ν, T i ω = t * q ^ (n i)} ∩ B = ∅ := by
        ext ω
        simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false,
          not_and, B, T]
        intro hT hBmem
        obtain ⟨n', hn'_anti, hT'⟩ := heineWaiting_mem_range_strictAnti q t hBmem
        have hn_eq : n = n' := funext fun i ↦ by
          have hpow : t * q ^ (n i) = t * q ^ (n' i) := (hT i).symm.trans (hT' i)
          exact (pow_right_strictAnti₀ hq₀ hq₁).injective ((mul_right_injective₀ ht.ne') hpow)
        exact hn (hn_eq ▸ hn'_anti)
      have hP0 : P.real {ω | ∀ i : Fin ν, T i ω = t * q ^ (n i)} = 0 := by
        dsimp only [P]
        rw [measureReal_def, ProbabilityTheory.cond, smul_apply, smul_eq_mul,
          Measure.restrict_apply₀' hBmeas.nullMeasurableSet, hinter_empty, measure_empty, mul_zero,
          ENNReal.toReal_zero]
      have hnot_mem : (fun i ↦ t * q ^ (n i)) ∉ qorderedClosedSet q t ν := by
        rwa [hgrid_anti_iff]
      change P.real {ω | ∀ i : Fin ν, T i ω = t * q ^ (n i)} = _
      rw [hP0, qUniformJointOrderClosedQDensity_of_notMem hnot_mem, mul_zero]

/-- Conditional $k$-th waiting time marginal law given `X(t) = ν`: matches
`qUniformOrderQDensity q t ν k` (`Vamvakari.tex` Theorems 3.3 and 3.12). -/
theorem heineWaitingTimes_cond_isQContinuousOn_order {q lam t : ℝ} (hq₀ : 0 < q) (hq₁ : q < 1)
    (hlam : 0 < lam) (ht : 0 < t) {ν k : ℕ} (hk1 : 1 ≤ k) (hkν : k ≤ ν) :
    IsQContinuousOn q t
      ((heineProcessMeasure q lam t)[| {ω | heineGridCount 0 ω = (ν : ℕ∞)}])
      (heineWaitingTime q t (k - 1))
      (qUniformOrderQDensity q t ν k) := by
  have := heineWaitingTimes_cond_isProbabilityMeasure hq₀ hq₁ hlam ht ν
  exact IsMultivariateQContinuousOn.qUniformJointOrder_isQContinuousOn_order
    (heineWaitingTimes_cond_isMultivariateQContinuousOn hq₀ hq₁ hlam ht ν) hq₀ hq₁ ht hk1 hkν

/-- Conditional largest waiting time marginal law given `X(t) = ν`: matches
`qUniformMaxQDensity q t ν` (`Vamvakari.tex` Eq. (42) and Theorem 3.12). -/
theorem heineWaitingTimes_cond_isQContinuousOn_max {q lam t : ℝ} (hq₀ : 0 < q) (hq₁ : q < 1)
    (hlam : 0 < lam) (ht : 0 < t) {ν : ℕ} (hν : 1 ≤ ν) :
    IsQContinuousOn q t
      ((heineProcessMeasure q lam t)[| {ω | heineGridCount 0 ω = (ν : ℕ∞)}])
      (heineWaitingTime q t (ν - 1))
      (qUniformMaxQDensity q t ν) := by
  have := heineWaitingTimes_cond_isProbabilityMeasure hq₀ hq₁ hlam ht ν
  exact IsMultivariateQContinuousOn.qUniformJointOrder_isQContinuousOn_max
    (heineWaitingTimes_cond_isMultivariateQContinuousOn hq₀ hq₁ hlam ht ν) hq₀ hq₁ ht hν

/-- Conditional smallest waiting time marginal law given `X(t) = ν`: matches
`qUniformMinQDensity q t ν` (`Vamvakari.tex` Eq. (44) and Theorem 3.12). -/
theorem heineWaitingTimes_cond_isQContinuousOn_min {q lam t : ℝ} (hq₀ : 0 < q) (hq₁ : q < 1)
    (hlam : 0 < lam) (ht : 0 < t) {ν : ℕ} (hν : 1 ≤ ν) :
    IsQContinuousOn q t
      ((heineProcessMeasure q lam t)[| {ω | heineGridCount 0 ω = (ν : ℕ∞)}])
      (heineWaitingTime q t 0)
      (qUniformMinQDensity q t ν) := by
  have := heineWaitingTimes_cond_isProbabilityMeasure hq₀ hq₁ hlam ht ν
  exact IsMultivariateQContinuousOn.qUniformJointOrder_isQContinuousOn_min
    (heineWaitingTimes_cond_isMultivariateQContinuousOn hq₀ hq₁ hlam ht ν) hq₀ hq₁ ht hν

/-- Conditional bivariate extreme waiting-time law `(T₁, T_ν)` given `X(t) = ν`: matches
`qUniformMinMaxSupportQDensity q t ν` (`Vamvakari.tex` Theorems 3.6 and 3.12). -/
theorem heineWaitingTimes_cond_isMultivariateQContinuousOn_minMax {q lam t : ℝ} (hq₀ : 0 < q)
    (hq₁ : q < 1) (hlam : 0 < lam) (ht : 0 < t) {ν : ℕ} (hν : 2 ≤ ν) :
    IsMultivariateQContinuousOn q t
      ((heineProcessMeasure q lam t)[| {ω | heineGridCount 0 ω = (ν : ℕ∞)}])
      ![heineWaitingTime q t 0, heineWaitingTime q t (ν - 1)]
      (qUniformMinMaxSupportQDensity q t ν) := by
  have := heineWaitingTimes_cond_isProbabilityMeasure hq₀ hq₁ hlam ht ν
  exact IsMultivariateQContinuousOn.qUniformJointOrder_isMultivariateQContinuousOn_minMax
    (heineWaitingTimes_cond_isMultivariateQContinuousOn hq₀ hq₁ hlam ht ν) hq₀ hq₁ ht hν

/-- Conditional bivariate `(k, r)`-th waiting-time law `(T_k, T_r)` given `X(t) = ν`: matches
`qUniformKRSupportQDensity q t ν k r` (`Vamvakari.tex` Theorems 3.8 and 3.12). -/
theorem heineWaitingTimes_cond_isMultivariateQContinuousOn_kr {q lam t : ℝ} (hq₀ : 0 < q)
    (hq₁ : q < 1) (hlam : 0 < lam) (ht : 0 < t) {ν k r : ℕ} (hk1 : 1 ≤ k) (hkr : k < r)
    (hrν : r ≤ ν) :
    IsMultivariateQContinuousOn q t
      ((heineProcessMeasure q lam t)[| {ω | heineGridCount 0 ω = (ν : ℕ∞)}])
      ![heineWaitingTime q t (k - 1), heineWaitingTime q t (r - 1)]
      (qUniformKRSupportQDensity q t ν k r) := by
  have := heineWaitingTimes_cond_isProbabilityMeasure hq₀ hq₁ hlam ht ν
  exact IsMultivariateQContinuousOn.qUniformJointOrder_isMultivariateQContinuousOn_kr
    (heineWaitingTimes_cond_isMultivariateQContinuousOn hq₀ hq₁ hlam ht ν) hq₀ hq₁ ht hk1 hkr hrν

private lemma sum_Ico_one_id (ν : ℕ) : ∑ i ∈ Finset.Ico 1 ν, i = ν.choose 2 := by
  rcases eq_or_lt_of_le (Nat.zero_le ν) with rfl | hν
  · simp
  · have hsplit := Finset.sum_range_eq_add_Ico (fun i : ℕ ↦ i) hν
    rw [Finset.sum_range_id, zero_add] at hsplit
    rw [← hsplit, Nat.choose_two_right]

/-- Exact algebraic evaluation of the $(\nu - 1)$-arrival proof-step ratio in `Vamvakari.tex`
(lines 1048–1054 of Theorem 3.12): omitting the arrival in $(qt, t]$ and dividing by
$\prod_{i=1}^{\nu-1} (1 - q) q^i t$ produces
$\frac{[\nu]_q!}{\lambda q^{\binom{\nu}{2}} t^\nu}$. -/
theorem basic1_missing_arrival_ratio {q lam t : ℝ} (hq₀ : 0 < q) (hq₁ : q < 1) (hlam : 0 < lam)
    (ht : 0 < t) (ν : ℕ) (hν : 1 ≤ ν) :
    (qExp q (-(lam * q ^ ν * t)) *
        (∏ i ∈ Finset.Ico 1 ν, heineBernoulliProb q lam t i) *
        (1 - heineBernoulliProb q lam t 0) *
        ((heineProcessMeasure q lam t).real {ω | heineGridCount 0 ω = ν})⁻¹) /
      (∏ i ∈ Finset.Ico 1 ν, (1 - q) * q ^ i * t) =
      QAnalogue.qFactorial q ν / (lam * q ^ (ν.choose 2) * t ^ ν) := by
  have h1 : ∀ i ∈ Finset.Ico 1 ν,
      heineBernoulliProb q lam t i =
        (lam * (1 - q) * q ^ i * t) * (1 + lam * (1 - q) * q ^ i * t)⁻¹ := fun i _ ↦ by
    rw [heineBernoulliProb_def, div_eq_mul_inv]
  rw [Finset.prod_congr rfl h1, Finset.prod_mul_distrib,
    one_sub_heineBernoulliProb hq₀ hq₁ hlam ht 0, pow_zero, mul_one]
  have hrange : (∏ i ∈ Finset.Ico 1 ν, (1 + lam * (1 - q) * q ^ i * t)⁻¹) *
      (1 + lam * (1 - q) * t)⁻¹ =
      ∏ i ∈ Finset.range ν, (1 + lam * (1 - q) * q ^ i * t)⁻¹ := by
    have hsplit := Finset.prod_eq_mul_prod_sdiff_singleton 0
      (fun i : ℕ ↦ (1 + lam * (1 - q) * q ^ i * t)⁻¹)
      (fun h ↦ absurd (Finset.mem_range.mpr hν) h)
    have hsdiff : Finset.range ν \ {0} = Finset.Ico 1 ν := by
      ext i; simp only [Finset.mem_sdiff, Finset.mem_range, Finset.mem_singleton, Finset.mem_Ico]
      omega
    rw [hsdiff, pow_zero, mul_one, mul_comm] at hsplit
    simpa [mul_comm, mul_left_comm, mul_assoc] using hsplit.symm
  have hcombine : qExp q (-(lam * q ^ ν * t)) *
      ((∏ i ∈ Finset.Ico 1 ν, lam * (1 - q) * q ^ i * t) *
        ∏ i ∈ Finset.Ico 1 ν, (1 + lam * (1 - q) * q ^ i * t)⁻¹) *
      (1 + lam * (1 - q) * t)⁻¹ =
      qExp q (-(lam * t)) * ∏ i ∈ Finset.Ico 1 ν, lam * (1 - q) * q ^ i * t := by
    calc qExp q (-(lam * q ^ ν * t)) *
          ((∏ i ∈ Finset.Ico 1 ν, lam * (1 - q) * q ^ i * t) *
            ∏ i ∈ Finset.Ico 1 ν, (1 + lam * (1 - q) * q ^ i * t)⁻¹) *
          (1 + lam * (1 - q) * t)⁻¹
        = (qExp q (-(lam * q ^ ν * t)) *
            ((∏ i ∈ Finset.Ico 1 ν, (1 + lam * (1 - q) * q ^ i * t)⁻¹) *
              (1 + lam * (1 - q) * t)⁻¹)) *
            ∏ i ∈ Finset.Ico 1 ν, lam * (1 - q) * q ^ i * t := by ring
      _ = (qExp q (-(lam * q ^ ν * t)) *
            ∏ i ∈ Finset.range ν, (1 + lam * (1 - q) * q ^ i * t)⁻¹) *
            ∏ i ∈ Finset.Ico 1 ν, lam * (1 - q) * q ^ i * t := by rw [hrange]
      _ = qExp q (-(lam * t)) * ∏ i ∈ Finset.Ico 1 ν, lam * (1 - q) * q ^ i * t := by
            rw [qExp_neg_mul_prod_range hq₀ hq₁ hlam ht ν]
  rw [hcombine, heineProcess_count_pmf hq₀ hq₁ hlam ht ν]
  have hnum_prod : (∏ i ∈ Finset.Ico 1 ν, lam * (1 - q) * q ^ i * t) =
      lam ^ (ν - 1) * ∏ i ∈ Finset.Ico 1 ν, (1 - q) * q ^ i * t := by
    have hmul : ∀ i ∈ Finset.Ico 1 ν,
        lam * (1 - q) * q ^ i * t = lam * ((1 - q) * q ^ i * t) := fun i _ ↦ by ring
    rw [Finset.prod_congr rfl hmul, Finset.prod_mul_distrib, Finset.prod_const, Nat.card_Ico]
  rw [hnum_prod]
  have hden_ne : (∏ i ∈ Finset.Ico 1 ν, (1 - q) * q ^ i * t) ≠ 0 := by
    refine Finset.prod_ne_zero_iff.mpr fun i _ ↦ ?_
    have h1q : 0 < 1 - q := sub_pos.mpr hq₁
    have hqi : 0 < q ^ i := pow_pos hq₀ i
    positivity
  have hlam_pow : (lam * t) ^ ν = lam * lam ^ (ν - 1) * t ^ ν := by
    rw [mul_pow, ← pow_succ' lam (ν - 1), Nat.sub_add_cancel hν]
  have heqExp : qExp q (-(lam * t)) ≠ 0 := (qExp_neg_pos hq₀ hq₁ hlam ht).ne'
  have hqpow : q ^ (ν.choose 2) ≠ 0 := (pow_pos hq₀ (ν.choose 2)).ne'
  have hqfac : QAnalogue.qFactorial q ν ≠ 0 := (QCalculus.qFactorial_pos hq₀.le ν).ne'
  have hlam_ne : lam ≠ 0 := hlam.ne'
  have hlam_p_ne : lam ^ (ν - 1) ≠ 0 := (pow_pos hlam (ν - 1)).ne'
  have htpow : t ^ ν ≠ 0 := (pow_pos ht ν).ne'
  rw [hlam_pow]
  field_simp

/-- Discrepancy witness for `ProbabilityTheory.basic1_missing_arrival_ratio`: whenever
$\lambda \ne 1$, the $(\nu - 1)$-arrival expression from `Vamvakari.tex` differs from
$[\nu]_q! / (q^{\binom{\nu}{2}} t^\nu)$. -/
theorem basic1_missing_arrival_ratio_ne {q lam t : ℝ} (hq₀ : 0 < q) (hq₁ : q < 1) (hlam : 0 < lam)
    (hlam1 : lam ≠ 1) (ht : 0 < t) (ν : ℕ) (hν : 1 ≤ ν) :
    (qExp q (-(lam * q ^ ν * t)) *
        (∏ i ∈ Finset.Ico 1 ν, heineBernoulliProb q lam t i) *
        (1 - heineBernoulliProb q lam t 0) *
        ((heineProcessMeasure q lam t).real {ω | heineGridCount 0 ω = ν})⁻¹) /
      (∏ i ∈ Finset.Ico 1 ν, (1 - q) * q ^ i * t) ≠
      QAnalogue.qFactorial q ν / (q ^ (ν.choose 2) * t ^ ν) := by
  rw [basic1_missing_arrival_ratio hq₀ hq₁ hlam ht ν hν]
  have hqfac : QAnalogue.qFactorial q ν ≠ 0 := (QCalculus.qFactorial_pos hq₀.le ν).ne'
  have hden : q ^ (ν.choose 2) * t ^ ν ≠ 0 :=
    mul_ne_zero (pow_pos hq₀ (ν.choose 2)).ne' (pow_pos ht ν).ne'
  intro heq
  apply hlam1
  have hmul := congrArg (fun x ↦ x * (lam * q ^ (ν.choose 2) * t ^ ν) / QAnalogue.qFactorial q ν)
    heq
  have hlam_ne : lam ≠ 0 := hlam.ne'
  field_simp at hmul
  exact hmul.symm

end WaitingTimesAndBasic1

end Papers.arxiv_2311_12634
