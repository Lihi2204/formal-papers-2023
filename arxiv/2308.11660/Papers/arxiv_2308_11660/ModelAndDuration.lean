module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: K. K. Anakha, V. M. Chacko, "Type I-Type II
   Mixture Censoring Scheme for Lifetime Data Analysis", arXiv:2308.11660 (v1),
   https://arxiv.org/abs/2308.11660, DOI: https://doi.org/10.1080/03610918.2025.2531153.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Statistics.Survival.Defs
public import TauCeti.Data.Fin.Tuple.OrderStatistic
public import TauCeti.Probability.Distributions.OrderStatistic.Basic
public import TauCeti.Probability.Distributions.Weibull.Basic
public import TauCeti.Probability.Distributions.Weibull.Scaling

import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# Type I–Type II Mixture Censoring Scheme: Model and Weibull Likelihood

Formalizes Sections 1–2 (and Weibull scaling prerequisites for Section 3) of K. K. Anakha and
V. M. Chacko, *Type I-Type II Mixture Censoring Scheme for Lifetime Data Analysis*
(`arXiv:2308.11660v1`):

1. **Type I–Type II (T1–T2) mixture censoring stopping time, failure count, and observed order
   statistics** (§1–§2, `mixture.tex:99, 113-117`):
   - `t1t2StoppingTime m S x = min (orderStatistic (Fin.last n) x) (orderStatistic m x + S)` built
     on `TauCeti.orderStatistic`, reducing to conventional Type-II censoring at `S = 0`
     (`t1t2StoppingTime_zero`) and complete sampling when `m = Fin.last n` and `0 ≤ S`
     (`t1t2StoppingTime_last`), with positive scale homogeneity `t1t2StoppingTime_const_mul`.
   - Observed failure count `observedFailureCount m S x = #{i | x i ≤ t1t2StoppingTime m S x}`
     satisfying `m.val + 1 ≤ observedFailureCount m S x ≤ n + 1` for `0 ≤ S`, equaling `n + 1` in
     Case I (`observedFailureCount_eq_of_last_le`) and strictly less than `n + 1` in strict Case II
     (`observedFailureCount_lt_of_last_gt`), with scale invariance `observedFailureCount_const_mul`.
   - Observed ordered failure sample `observedOrderStats m S x` of length
     `observedFailureCount m S x`, bridging Section 1 directly to the Case I and Case II censored
     likelihood formulas (`censoredLikelihood_observedOrderStats_case_one`,
     `censoredLikelihood_observedOrderStats_case_two`).
2. **General and Weibull rate-parameterized T1–T2 censored likelihoods** (§2, Eqs. (1)–(2),
   `mixture.tex:119-147`):
   - `censoredLikelihood` for general density `f` and distribution function `F`.
   - `weibullRateMeasure γ δ` and `weibullRatePDFReal γ δ` bridged directly to
     `TauCeti.Probability.weibullMeasure γ (δ ^ (-1 / γ))` and
     `TauCeti.Probability.weibullPDFReal γ (δ ^ (-1 / γ))`, matching Eq. (1)
     `f(x; γ, δ) = γ δ x^(γ - 1) exp(-δ x^γ)` (`weibullRatePDFReal_eq`), Eq. (2)
     `F(x; γ, δ) = 1 - exp(-δ x^γ)` (`cdf_weibullRateMeasure_eq`), atomlessness
     (`nullSingletonClass_weibullRateMeasure`), and scaling (`weibullRateMeasure_map_const_mul`).
   - `weibullCensoredLikelihood` and `weibullCensoredLogLikelihood`, with the exact logarithmic
     identity `log_weibullCensoredLikelihood_eq` and `w ≤ n` cast identity
     `weibullCensoredLogLikelihood_eq_cast`.

## Main declarations

- `Papers.arxiv_2308_11660.t1t2StoppingTime`, `Papers.arxiv_2308_11660.observedFailureCount`,
  `Papers.arxiv_2308_11660.observedOrderStats`
- `Papers.arxiv_2308_11660.censoredLikelihood`
- `Papers.arxiv_2308_11660.weibullRateMeasure`, `Papers.arxiv_2308_11660.weibullRatePDFReal`
- `Papers.arxiv_2308_11660.weibullCensoredLikelihood`,
  `Papers.arxiv_2308_11660.weibullCensoredLogLikelihood`

## Source correspondence

- `mixture.tex:99` (T1–T2 stopping time $T^* = \min\{X_{n:n}, X_{m:n} + S\}$, $S = 0$ limit, and
  $m \le K \le n$ bounds): `t1t2StoppingTime`, `t1t2StoppingTime_zero`, `t1t2StoppingTime_last`,
  `observedFailureCount`, `le_observedFailureCount`, `observedFailureCount_le`,
  `lt_observedFailureCount_iff`.
- `mixture.tex:113-125` (Case I and Case II data vectors and likelihood): `observedOrderStats`,
  `observedFailureCount_eq_of_last_le`, `observedFailureCount_lt_of_last_gt`,
  `censoredLikelihood`, `censoredLikelihood_case_one`, `censoredLikelihood_case_two`,
  `censoredLikelihood_observedOrderStats_case_one`,
  `censoredLikelihood_observedOrderStats_case_two`.
- `mixture.tex:132, 135` (Eqs. (1)–(2), Weibull PDF and CDF): `weibullRateMeasure`,
  `weibullRatePDFReal`, `weibullRatePDFReal_eq`, `cdf_weibullRateMeasure_eq`,
  `survivalFun_weibullRateMeasure_eq`, `weibullRateMeasure_map_const_mul`.
- `mixture.tex:138-147` (Weibull T1–T2 log-likelihood): `weibullCensoredLikelihood`,
  `weibullCensoredLogLikelihood`, `log_weibullCensoredLikelihood_eq`.
-/

public section

namespace Papers.arxiv_2308_11660

open Filter Finset Function MeasureTheory ProbabilityTheory Real Set TauCeti TauCeti.Probability
open scoped ENNReal Topology

/-! ### 1. Type I–Type II Mixture Censoring Stopping Time and Observed Failure Count -/

section CensoringScheme

variable {n : ℕ}

/-- The **Type I–Type II (T1–T2) mixture censoring stopping time**
$T^* = \min\{X_{n:n}, X_{m:n} + S\}$ for a sample tuple `x : Fin (n + 1) → ℝ`, effective sample
index `m : Fin (n + 1)` (representing the $(m + 1)$-th failure in 0-indexed
`TauCeti.orderStatistic`), and supplementary time `S : ℝ` (`mixture.tex:99`). -/
@[expose] noncomputable def t1t2StoppingTime (m : Fin (n + 1)) (S : ℝ)
    (x : Fin (n + 1) → ℝ) : ℝ :=
  min (orderStatistic (Fin.last n) x) (orderStatistic m x + S)

/-- Definitional expansion of `t1t2StoppingTime`. -/
theorem t1t2StoppingTime_def (m : Fin (n + 1)) (S : ℝ) (x : Fin (n + 1) → ℝ) :
    t1t2StoppingTime m S x =
      min (orderStatistic (Fin.last n) x) (orderStatistic m x + S) := rfl

/-- `t1t2StoppingTime` is a measurable function of the sample tuple `x`. -/
@[fun_prop]
theorem measurable_t1t2StoppingTime (m : Fin (n + 1)) (S : ℝ) :
    Measurable (t1t2StoppingTime m S) :=
  (measurable_orderStatistic (Fin.last n)).min ((measurable_orderStatistic m).add_const S)

/-- `t1t2StoppingTime` is invariant under permutations of the sample tuple. -/
@[simp]
theorem t1t2StoppingTime_comp_perm (m : Fin (n + 1)) (S : ℝ) (x : Fin (n + 1) → ℝ)
    (σ : Equiv.Perm (Fin (n + 1))) :
    t1t2StoppingTime m S (x ∘ σ) = t1t2StoppingTime m S x := by
  simp [t1t2StoppingTime_def]

/-- Every order statistic of `x` is bounded above by the maximum order statistic
`orderStatistic (Fin.last n) x`. -/
theorem orderStatistic_le_last (m : Fin (n + 1)) (x : Fin (n + 1) → ℝ) :
    orderStatistic m x ≤ orderStatistic (Fin.last n) x := by
  rw [orderStatistic_def, orderStatistic_def]
  exact Tuple.monotone_sort x (Fin.le_last m)

/-- The T1–T2 stopping time never exceeds the largest order statistic $X_{n:n}$. -/
theorem t1t2StoppingTime_le_last (m : Fin (n + 1)) (S : ℝ) (x : Fin (n + 1) → ℝ) :
    t1t2StoppingTime m S x ≤ orderStatistic (Fin.last n) x :=
  min_le_left _ _

/-- For nonnegative supplementary time $S \ge 0$, the T1–T2 stopping time is at least the $m$-th
order statistic $X_{m:n}$. -/
theorem orderStatistic_le_t1t2StoppingTime (m : Fin (n + 1)) {S : ℝ} (hS : 0 ≤ S)
    (x : Fin (n + 1) → ℝ) :
    orderStatistic m x ≤ t1t2StoppingTime m S x :=
  le_min (orderStatistic_le_last m x) (le_add_of_nonneg_right hS)

/-- If all sample lifetimes and the supplementary time $S$ are nonnegative, then the T1–T2 stopping
time is nonnegative. -/
theorem t1t2StoppingTime_nonneg (m : Fin (n + 1)) {S : ℝ} (hS : 0 ≤ S) {x : Fin (n + 1) → ℝ}
    (hx : ∀ i, 0 ≤ x i) :
    0 ≤ t1t2StoppingTime m S x := by
  have h0 : 0 ≤ orderStatistic m x := by
    rw [orderStatistic_def]
    exact hx (Tuple.sort x m)
  exact h0.trans (orderStatistic_le_t1t2StoppingTime m hS x)

/-- If all sample lifetimes are strictly positive and $S \ge 0$, then the T1–T2 stopping time is
strictly positive. -/
theorem t1t2StoppingTime_pos (m : Fin (n + 1)) {S : ℝ} (hS : 0 ≤ S) {x : Fin (n + 1) → ℝ}
    (hx : ∀ i, 0 < x i) :
    0 < t1t2StoppingTime m S x := by
  have h0 : 0 < orderStatistic m x := by
    rw [orderStatistic_def]
    exact hx (Tuple.sort x m)
  exact lt_of_lt_of_le h0 (orderStatistic_le_t1t2StoppingTime m hS x)

/-- For $S = 0$, the T1–T2 mixture censoring stopping time reduces to the conventional Type-II
censoring stopping time $X_{m:n}$ (`mixture.tex:99`). -/
@[simp]
theorem t1t2StoppingTime_zero (m : Fin (n + 1)) (x : Fin (n + 1) → ℝ) :
    t1t2StoppingTime m 0 x = orderStatistic m x := by
  rw [t1t2StoppingTime_def, add_zero, min_eq_right (orderStatistic_le_last m x)]

/-- When the effective sample size equals the full sample size (`m = Fin.last n`) and $S \ge 0$,
the T1–T2 stopping time equals the complete-sample termination time $X_{n:n}$. -/
@[simp]
theorem t1t2StoppingTime_last {S : ℝ} (hS : 0 ≤ S) (x : Fin (n + 1) → ℝ) :
    t1t2StoppingTime (Fin.last n) S x = orderStatistic (Fin.last n) x := by
  rw [t1t2StoppingTime_def, min_eq_left (le_add_of_nonneg_right hS)]

/-- Multiplying every entry of a tuple `x : Fin (n + 1) → ℝ` by a nonnegative constant
$\alpha \ge 0$ multiplies its $k$-th order statistic by $\alpha$. -/
theorem orderStatistic_const_mul (k : Fin (n + 1)) {α : ℝ} (hα : 0 ≤ α)
    (x : Fin (n + 1) → ℝ) :
    orderStatistic k (fun i ↦ α * x i) = α * orderStatistic k x :=
  orderStatistic_comp_of_monotone (fun t ↦ α * t) (monotone_id.const_mul hα) k x

/-- Pointwise positive homogeneity of `t1t2StoppingTime`: multiplying all sample lifetimes and $S$
by $\alpha \ge 0$ multiplies $T^* = \min\{X_{n:n}, X_{m:n} + S\}$ by $\alpha$ (`mixture.tex:193`).
-/
theorem t1t2StoppingTime_const_mul (m : Fin (n + 1)) (S : ℝ) {α : ℝ} (hα : 0 ≤ α)
    (x : Fin (n + 1) → ℝ) :
    t1t2StoppingTime m (α * S) (fun i ↦ α * x i) = α * t1t2StoppingTime m S x := by
  rw [t1t2StoppingTime_def, t1t2StoppingTime_def,
    orderStatistic_const_mul (Fin.last n) hα x,
    orderStatistic_const_mul m hα x, ← mul_add, mul_min_of_nonneg _ _ hα]

/-- The **observed failure count** $K$ under the T1–T2 mixture censoring scheme: the number of
units whose failure times do not exceed $T^* = \min\{X_{n:n}, X_{m:n} + S\}$
(`mixture.tex:99, 113, 150`). -/
@[expose] noncomputable def observedFailureCount (m : Fin (n + 1)) (S : ℝ)
    (x : Fin (n + 1) → ℝ) : ℕ :=
  #{i : Fin (n + 1) | x i ≤ t1t2StoppingTime m S x}

/-- Definitional expansion of `observedFailureCount`. -/
theorem observedFailureCount_def (m : Fin (n + 1)) (S : ℝ) (x : Fin (n + 1) → ℝ) :
    observedFailureCount m S x = #{i : Fin (n + 1) | x i ≤ t1t2StoppingTime m S x} := rfl

/-- The observed failure count never exceeds the total number of units $n + 1$
(`mixture.tex:99`). -/
theorem observedFailureCount_le (m : Fin (n + 1)) (S : ℝ) (x : Fin (n + 1) → ℝ) :
    observedFailureCount m S x ≤ n + 1 := by
  simpa [observedFailureCount_def] using
    (Finset.card_filter_le (Finset.univ : Finset (Fin (n + 1)))
      (fun i ↦ x i ≤ t1t2StoppingTime m S x))

/-- Exact order-statistic characterization of the observed failure count: `k.val < K` if and only
if the `k`-th order statistic does not exceed `t1t2StoppingTime m S x`. -/
theorem lt_observedFailureCount_iff (m k : Fin (n + 1)) (S : ℝ) (x : Fin (n + 1) → ℝ) :
    (k : ℕ) < observedFailureCount m S x ↔
      orderStatistic k x ≤ t1t2StoppingTime m S x := by
  rw [observedFailureCount_def, ← orderStatistic_le_iff]

/-- For nonnegative supplementary time $S \ge 0$, the T1–T2 mixture censoring scheme guarantees at
least $m + 1$ observed failures (in 0-indexed `Fin (n + 1)`, i.e., at least the prefixed effective
sample size, `mixture.tex:99`). -/
theorem le_observedFailureCount (m : Fin (n + 1)) {S : ℝ} (hS : 0 ≤ S) (x : Fin (n + 1) → ℝ) :
    (m : ℕ) + 1 ≤ observedFailureCount m S x := by
  rw [Nat.add_one_le_iff, lt_observedFailureCount_iff]
  exact orderStatistic_le_t1t2StoppingTime m hS x

/-- In Case I ($T^* = X_{n:n}$, i.e., $X_{n:n} \le X_{m:n} + S$), all $n + 1$ units fail by time
$T^*$ (`mixture.tex:115`). -/
theorem observedFailureCount_eq_of_last_le (m : Fin (n + 1)) (S : ℝ) (x : Fin (n + 1) → ℝ)
    (hcase1 : orderStatistic (Fin.last n) x ≤ orderStatistic m x + S) :
    observedFailureCount m S x = n + 1 := by
  have hstop : t1t2StoppingTime m S x = orderStatistic (Fin.last n) x := min_eq_left hcase1
  have hle : (Fin.last n : ℕ) < observedFailureCount m S x := by
    rw [lt_observedFailureCount_iff, hstop]
  rw [Fin.val_last] at hle
  have hge := observedFailureCount_le m S x
  omega

/-- In strict Case II ($X_{m:n} + S < X_{n:n}$), the stopping time equals $X_{m:n} + S$ and
strictly fewer than $n + 1$ units fail before termination (`mixture.tex:116`). -/
theorem observedFailureCount_lt_of_last_gt (m : Fin (n + 1)) (S : ℝ) (x : Fin (n + 1) → ℝ)
    (hcase2 : orderStatistic m x + S < orderStatistic (Fin.last n) x) :
    observedFailureCount m S x < n + 1 := by
  have hstop : t1t2StoppingTime m S x = orderStatistic m x + S := min_eq_right hcase2.le
  have hnot : ¬ (Fin.last n : ℕ) < observedFailureCount m S x := by
    rw [lt_observedFailureCount_iff, hstop]
    exact not_le.mpr hcase2
  rw [Fin.val_last] at hnot
  omega

/-- Scaling invariance of `observedFailureCount` under any positive scale factor $\alpha > 0$
(`mixture.tex:180-186`). -/
theorem observedFailureCount_const_mul (m : Fin (n + 1)) (S : ℝ) {α : ℝ} (hα : 0 < α)
    (x : Fin (n + 1) → ℝ) :
    observedFailureCount m (α * S) (fun i ↦ α * x i) = observedFailureCount m S x := by
  simp only [observedFailureCount_def, t1t2StoppingTime_const_mul m S hα.le x,
    mul_le_mul_iff_right₀ hα]

/-- The tuple of observed ordered failure times $\{X_{1:n}, \dots, X_{K:n}\}$ up to the stopping
time $T^*$ (`mixture.tex:115-116`). -/
@[expose] noncomputable def observedOrderStats (m : Fin (n + 1)) (S : ℝ)
    (x : Fin (n + 1) → ℝ) : Fin (observedFailureCount m S x) → ℝ :=
  fun i ↦ orderStatistic ⟨i.1, lt_of_lt_of_le i.2 (observedFailureCount_le m S x)⟩ x

/-- Pointwise evaluation of `observedOrderStats`. -/
@[simp]
theorem observedOrderStats_apply (m : Fin (n + 1)) (S : ℝ) (x : Fin (n + 1) → ℝ)
    (i : Fin (observedFailureCount m S x)) :
    observedOrderStats m S x i =
      orderStatistic ⟨i.1, lt_of_lt_of_le i.2 (observedFailureCount_le m S x)⟩ x := rfl

/-- The observed ordered failure times are nondecreasing. -/
theorem monotone_observedOrderStats (m : Fin (n + 1)) (S : ℝ) (x : Fin (n + 1) → ℝ) :
    Monotone (observedOrderStats m S x) := by
  intro i j hij
  simp only [observedOrderStats_apply, orderStatistic_def]
  exact Tuple.monotone_sort x hij

/-- Every observed ordered failure time is at most $T^* = \min\{X_{n:n}, X_{m:n} + S\}$, hence at
most the Case II censoring threshold $X_{m:n} + S$. -/
theorem observedOrderStats_le_t1t2StoppingTime (m : Fin (n + 1)) (S : ℝ) (x : Fin (n + 1) → ℝ)
    (i : Fin (observedFailureCount m S x)) :
    observedOrderStats m S x i ≤ t1t2StoppingTime m S x := by
  rw [observedOrderStats_apply, ← lt_observedFailureCount_iff]
  exact i.2

/-- Every observed ordered failure time is bounded above by $X_{m:n} + S$. -/
theorem observedOrderStats_le_threshold (m : Fin (n + 1)) (S : ℝ) (x : Fin (n + 1) → ℝ)
    (i : Fin (observedFailureCount m S x)) :
    observedOrderStats m S x i ≤ orderStatistic m x + S :=
  (observedOrderStats_le_t1t2StoppingTime m S x i).trans (min_le_right _ _)

/-- Positivity of sample lifetimes passes to all observed ordered failure times. -/
theorem observedOrderStats_pos (m : Fin (n + 1)) (S : ℝ) {x : Fin (n + 1) → ℝ}
    (hx : ∀ j, 0 < x j) (i : Fin (observedFailureCount m S x)) :
    0 < observedOrderStats m S x i := by
  rw [observedOrderStats_apply, orderStatistic_def]
  exact hx _

/-- Product over all order statistics equals the product over the unordered sample. -/
theorem prod_orderStatistic_eq {M : Type*} [CommMonoid M] (f : ℝ → M)
    (x : Fin (n + 1) → ℝ) :
    ∏ i : Fin (n + 1), f (orderStatistic i x) = ∏ i : Fin (n + 1), f (x i) := by
  simp_rw [orderStatistic_def]
  exact Equiv.prod_comp (Tuple.sort x) (fun i ↦ f (x i))

/-- Sum over all order statistics equals the sum over the unordered sample. -/
theorem sum_orderStatistic_eq {M : Type*} [AddCommMonoid M] (f : ℝ → M)
    (x : Fin (n + 1) → ℝ) :
    ∑ i : Fin (n + 1), f (orderStatistic i x) = ∑ i : Fin (n + 1), f (x i) := by
  simp_rw [orderStatistic_def]
  exact Equiv.sum_comp (Tuple.sort x) (fun i ↦ f (x i))

end CensoringScheme

/-! ### 2. General and Weibull Rate-Parameterized T1–T2 Censored Likelihood -/

section WeibullLikelihood

/-- General Type I–Type II mixture censoring likelihood kernel (`mixture.tex:120-125`):
for $w$ observed failure times `x : Fin w → ℝ`, total sample size $n$, and censoring threshold
$U = X_{m:n} + S$, the likelihood is $\left(\prod_{i=1}^w f(x_i)\right) (1 - F(U))^{n - w}$.
When $w = n$ (Case I, $T^* = X_{n:n}$), the survival factor $(1 - F(U))^0 = 1$ drops out. -/
@[expose] noncomputable def censoredLikelihood (n w : ℕ) (f F : ℝ → ℝ) (x : Fin w → ℝ)
    (U : ℝ) : ℝ :=
  (∏ i : Fin w, f (x i)) * (1 - F U) ^ (n - w)

/-- Definitional expansion of `censoredLikelihood`. -/
theorem censoredLikelihood_def (n w : ℕ) (f F : ℝ → ℝ) (x : Fin w → ℝ) (U : ℝ) :
    censoredLikelihood n w f F x U = (∏ i : Fin w, f (x i)) * (1 - F U) ^ (n - w) := rfl

/-- In Case I ($w = n$), `censoredLikelihood` reduces to the complete-sample product
$\prod_{i=1}^n f(x_i)$ (`mixture.tex:121`). -/
@[simp]
theorem censoredLikelihood_case_one (n : ℕ) (f F : ℝ → ℝ) (x : Fin n → ℝ) (U : ℝ) :
    censoredLikelihood n n f F x U = ∏ i : Fin n, f (x i) := by
  simp [censoredLikelihood_def]

/-- In Case II ($w = r \le n$), `censoredLikelihood` has the censored product form
$\left(\prod_{i=1}^r f(x_i)\right) (1 - F(X_{m:n} + S))^{n - r}$ (`mixture.tex:122`). -/
theorem censoredLikelihood_case_two (n r : ℕ) (f F : ℝ → ℝ) (x : Fin r → ℝ) (x_m S : ℝ) :
    censoredLikelihood n r f F x (x_m + S) =
      (∏ i : Fin r, f (x i)) * (1 - F (x_m + S)) ^ (n - r) := rfl

/-- Sample-level Case I likelihood identity (`mixture.tex:115, 121`): when $T^* = X_{n:n}$,
evaluating `censoredLikelihood` on the observed order-statistic vector `observedOrderStats` equals
the complete-sample density product $\prod_{i=1}^{n+1} f(x_i)$. -/
theorem censoredLikelihood_observedOrderStats_case_one {n : ℕ} (m : Fin (n + 1)) (S : ℝ)
    (f F : ℝ → ℝ) (x : Fin (n + 1) → ℝ)
    (hcase1 : orderStatistic (Fin.last n) x ≤ orderStatistic m x + S) :
    censoredLikelihood (n + 1) (observedFailureCount m S x) f F (observedOrderStats m S x)
        (orderStatistic m x + S) =
      ∏ i : Fin (n + 1), f (x i) := by
  have hcount : observedFailureCount m S x = n + 1 :=
    observedFailureCount_eq_of_last_le m S x hcase1
  have hexp : n + 1 - observedFailureCount m S x = 0 := by rw [hcount, Nat.sub_self]
  rw [censoredLikelihood_def, hexp, pow_zero, mul_one]
  let e : Fin (n + 1) ≃ Fin (observedFailureCount m S x) := finCongr hcount.symm
  calc ∏ i : Fin (observedFailureCount m S x), f (observedOrderStats m S x i)
      = ∏ j : Fin (n + 1), f (observedOrderStats m S x (e j)) :=
        (Equiv.prod_comp e (fun i ↦ f (observedOrderStats m S x i))).symm
    _ = ∏ j : Fin (n + 1), f (orderStatistic j x) := by
        refine Finset.prod_congr rfl fun j _ ↦ ?_
        rw [observedOrderStats_apply]
        congr 2
    _ = ∏ j : Fin (n + 1), f (x j) := prod_orderStatistic_eq f x

/-- Sample-level Case II likelihood identity (`mixture.tex:116, 122`): in strict Case II
($X_{m:n} + S < X_{n:n}$), the censoring threshold is $U = X_{m:n} + S$ and
$K = \mathrm{observedFailureCount} < n + 1$ units contribute density terms while the remaining
$(n + 1) - K$ units contribute survival factors $(1 - F(X_{m:n} + S))^{(n + 1) - K}$. -/
theorem censoredLikelihood_observedOrderStats_case_two {n : ℕ} (m : Fin (n + 1)) (S : ℝ)
    (f F : ℝ → ℝ) (x : Fin (n + 1) → ℝ) :
    censoredLikelihood (n + 1) (observedFailureCount m S x) f F (observedOrderStats m S x)
        (orderStatistic m x + S) =
      (∏ i : Fin (observedFailureCount m S x), f (observedOrderStats m S x i)) *
        (1 - F (orderStatistic m x + S)) ^ (n + 1 - observedFailureCount m S x) := rfl

/-- The Weibull probability measure in the paper's shape-rate parameterization $(\gamma, \delta)$
(`mixture.tex:132, 135`), defined on the canonical `TauCeti.Probability.weibullMeasure` carrier with
shape $\gamma$ and scale $\lambda = \delta^{-1/\gamma}$. -/
@[expose] noncomputable def weibullRateMeasure (γ δ : ℝ) : Measure ℝ :=
  weibullMeasure γ (δ ^ (-1 / γ))

/-- Definitional expansion of `weibullRateMeasure`. -/
theorem weibullRateMeasure_def (γ δ : ℝ) :
    weibullRateMeasure γ δ = weibullMeasure γ (δ ^ (-1 / γ)) := rfl

/-- The real-valued Weibull density in the paper's shape-rate parameterization $(\gamma, \delta)$,
defined on the canonical `TauCeti.Probability.weibullPDFReal` carrier with shape $\gamma$ and scale
$\lambda = \delta^{-1/\gamma}$. -/
@[expose] noncomputable def weibullRatePDFReal (γ δ x : ℝ) : ℝ :=
  weibullPDFReal γ (δ ^ (-1 / γ)) x

/-- Definitional expansion of `weibullRatePDFReal`. -/
theorem weibullRatePDFReal_def (γ δ x : ℝ) :
    weibullRatePDFReal γ δ x = weibullPDFReal γ (δ ^ (-1 / γ)) x := rfl

private lemma rpow_neg_one_div_pos {γ δ : ℝ} (hδ : 0 < δ) : 0 < δ ^ (-1 / γ) :=
  Real.rpow_pos_of_pos hδ (-1 / γ)

private lemma rpow_neg_one_div_rpow {γ δ : ℝ} (hγ : 0 < γ) (hδ : 0 < δ) :
    (δ ^ (-1 / γ)) ^ γ = δ⁻¹ := by
  rw [← Real.rpow_mul hδ.le, div_mul_cancel₀ (-1) hγ.ne', Real.rpow_neg_one]

private lemma div_rpow_neg_one_div_eq {γ δ x : ℝ} (hγ : 0 < γ) (hδ : 0 < δ) (hx : 0 < x) :
    (x / δ ^ (-1 / γ)) ^ γ = δ * x ^ γ := by
  have hlam : 0 < δ ^ (-1 / γ) := rpow_neg_one_div_pos hδ
  rw [Real.div_rpow hx.le hlam.le, rpow_neg_one_div_rpow hγ hδ, div_inv_eq_mul, mul_comm]

/-- Density presentation `weibullRateMeasure γ δ = volume.withDensity (ENNReal.ofReal ∘ f)`. -/
theorem weibullRateMeasure_eq_withDensity (γ δ : ℝ) :
    weibullRateMeasure γ δ =
      volume.withDensity fun x ↦ ENNReal.ofReal (weibullRatePDFReal γ δ x) := by
  rw [weibullRateMeasure_def, weibullMeasure_def]
  congr 1
  funext x
  rw [weibullPDF_eq_ofReal, weibullRatePDFReal_def]

/-- For $\gamma > 0$ and $\delta > 0$, `weibullRateMeasure γ δ` is a probability measure. -/
theorem isProbabilityMeasure_weibullRateMeasure {γ δ : ℝ} (hγ : 0 < γ) (hδ : 0 < δ) :
    IsProbabilityMeasure (weibullRateMeasure γ δ) :=
  isProbabilityMeasure_weibullMeasure hγ (rpow_neg_one_div_pos hδ)

/-- `weibullRateMeasure γ δ` is atomless (`NullSingletonClass`) because it is absolutely
continuous with respect to Lebesgue measure. -/
theorem nullSingletonClass_weibullRateMeasure (γ δ : ℝ) :
    NullSingletonClass (weibullRateMeasure γ δ) where
  measure_singleton x := by
    rw [weibullRateMeasure_eq_withDensity]
    exact withDensity_absolutelyContinuous _ _ (measure_singleton x)

/-- `weibullRatePDFReal γ δ x` vanishes for $x \le 0$. -/
theorem weibullRatePDFReal_of_nonpos {x : ℝ} (hx : x ≤ 0) (γ δ : ℝ) :
    weibullRatePDFReal γ δ x = 0 :=
  weibullPDFReal_of_nonpos hx γ _

/-- `weibullRatePDFReal γ δ x` is nonnegative everywhere on $\mathbb{R}$. -/
theorem weibullRatePDFReal_nonneg (γ δ x : ℝ) : 0 ≤ weibullRatePDFReal γ δ x :=
  weibullPDFReal_nonneg γ _ x

/-- Measurability of `weibullRatePDFReal γ δ`. -/
@[fun_prop]
theorem measurable_weibullRatePDFReal (γ δ : ℝ) : Measurable (weibullRatePDFReal γ δ) :=
  measurable_weibullPDFReal γ _

/-- For $\gamma, \delta > 0$, `weibullRatePDFReal γ δ` integrates to $1$ over $\mathbb{R}$. -/
theorem integral_weibullRatePDFReal_eq_one {γ δ : ℝ} (hγ : 0 < γ) (hδ : 0 < δ) :
    ∫ x, weibullRatePDFReal γ δ x = 1 :=
  integral_weibullPDFReal hγ (rpow_neg_one_div_pos hδ)

/-- **Equation (1) (`mixture.tex:132`)**: for $x, \delta, \gamma > 0$, the rate-parameterized
Weibull density equals $f(x; \gamma, \delta) = \gamma \delta x^{\gamma - 1} e^{-\delta x^\gamma}$.
-/
theorem weibullRatePDFReal_eq {γ δ x : ℝ} (hγ : 0 < γ) (hδ : 0 < δ) (hx : 0 < x) :
    weibullRatePDFReal γ δ x = γ * δ * x ^ (γ - 1) * Real.exp (-δ * x ^ γ) := by
  have hlam : 0 < δ ^ (-1 / γ) := rpow_neg_one_div_pos hδ
  rw [weibullRatePDFReal_def, weibullPDFReal_of_pos hγ hlam hx]
  have hexp : -(x / δ ^ (-1 / γ)) ^ γ = -δ * x ^ γ := by
    rw [div_rpow_neg_one_div_eq hγ hδ hx, neg_mul]
  have hpow : (γ / δ ^ (-1 / γ)) * (x / δ ^ (-1 / γ)) ^ (γ - 1) = γ * δ * x ^ (γ - 1) := by
    rw [Real.div_rpow hx.le hlam.le, Real.rpow_sub hlam, Real.rpow_one,
      rpow_neg_one_div_rpow hγ hδ]
    field_simp [hlam.ne', hδ.ne']
  rw [hexp, hpow]

/-- **Equation (2) (`mixture.tex:135`)**: for $x, \delta, \gamma > 0$, the cumulative distribution
function of `weibullRateMeasure γ δ` equals $F(x; \gamma, \delta) = 1 - e^{-\delta x^\gamma}$. -/
theorem cdf_weibullRateMeasure_eq {γ δ x : ℝ} (hγ : 0 < γ) (hδ : 0 < δ) (hx : 0 < x) :
    cdf (weibullRateMeasure γ δ) x = 1 - Real.exp (-δ * x ^ γ) := by
  have hlam : 0 < δ ^ (-1 / γ) := rpow_neg_one_div_pos hδ
  rw [weibullRateMeasure_def, cdf_weibullMeasure_eq hγ hlam x, ite_eq_right (not_le.mpr hx),
    div_rpow_neg_one_div_eq hγ hδ hx, neg_mul]

/-- For $\gamma, \delta > 0$, `cdf (weibullRateMeasure γ δ) x < 1` everywhere on $\mathbb{R}$. -/
theorem cdf_weibullRateMeasure_lt_one {γ δ : ℝ} (hγ : 0 < γ) (hδ : 0 < δ) (x : ℝ) :
    cdf (weibullRateMeasure γ δ) x < 1 :=
  cdf_weibullMeasure_lt_one hγ (rpow_neg_one_div_pos hδ) x

/-- For $x, \delta, \gamma > 0$, the survival function of `weibullRateMeasure γ δ` equals
$1 - F(x; \gamma, \delta) = e^{-\delta x^\gamma}$. -/
theorem survivalFun_weibullRateMeasure_eq {γ δ x : ℝ} (hγ : 0 < γ) (hδ : 0 < δ) (hx : 0 < x) :
    survivalFun (weibullRateMeasure γ δ) x = Real.exp (-δ * x ^ γ) := by
  rw [survivalFun_def, cdf_weibullRateMeasure_eq hγ hδ hx, sub_sub_cancel]

/-- At shape $\gamma = 1$ and $\delta > 0$, `weibullRateMeasure 1 δ` coincides with Mathlib's
exponential distribution `expMeasure δ`. -/
theorem weibullRateMeasure_one_eq_expMeasure (δ : ℝ) :
    weibullRateMeasure 1 δ = expMeasure δ := by
  have hpow : δ ^ (-1 / (1 : ℝ)) = δ⁻¹ := by simp [Real.rpow_neg_one]
  rw [weibullRateMeasure_def, weibullMeasure_one_eq_expMeasure, hpow, inv_inv]

/-- **Distributional Weibull scaling law (Lemma 1 prerequisite)**: for $\alpha, \gamma, \delta > 0$,
scaling a `weibullRateMeasure γ δ` lifetime by $\alpha$ produces
`weibullRateMeasure γ (α ^ (-γ) * δ)` via `TauCeti.Probability.weibullMeasure_map_const_mul`. -/
theorem weibullRateMeasure_map_const_mul {α γ δ : ℝ} (hα : 0 < α) (hγ : 0 < γ) (hδ : 0 < δ) :
    (weibullRateMeasure γ δ).map (fun t ↦ α * t) =
      weibullRateMeasure γ (α ^ (-γ) * δ) := by
  rw [weibullRateMeasure_def, weibullMeasure_map_const_mul hα, weibullRateMeasure_def]
  congr 1
  have hmul : -γ * (-1 / γ) = 1 := by field_simp [hγ.ne']
  rw [Real.mul_rpow (Real.rpow_nonneg hα.le _) hδ.le, ← Real.rpow_mul hα.le, hmul, Real.rpow_one]

/-- Product-measure Weibull scaling: scaling every coordinate of an i.i.d. Weibull sample by
$\alpha > 0$ yields an i.i.d. sample with induced rate $\alpha^{-\gamma} \delta$. -/
theorem pi_weibullRateMeasure_map_const_mul (n : ℕ) {α γ δ : ℝ}
    (hα : 0 < α) (hγ : 0 < γ) (hδ : 0 < δ) :
    (Measure.pi fun _ : Fin n ↦ weibullRateMeasure γ δ).map (fun x i ↦ α * x i) =
      Measure.pi fun _ : Fin n ↦ weibullRateMeasure γ (α ^ (-γ) * δ) := by
  have hδ' : 0 < α ^ (-γ) * δ := mul_pos (Real.rpow_pos_of_pos hα (-γ)) hδ
  have hsf : ∀ _ : Fin n,
      SigmaFinite (Measure.map (fun x : ℝ ↦ α * x) (weibullRateMeasure γ δ)) := fun _ ↦ by
    rw [weibullRateMeasure_map_const_mul hα hγ hδ]
    have := isProbabilityMeasure_weibullRateMeasure hγ hδ'
    infer_instance
  rw [Measure.pi_map_pi (hμ := hsf) (fun _ ↦ (measurable_const_mul α).aemeasurable)]
  congr 1
  funext _
  exact weibullRateMeasure_map_const_mul hα hγ hδ

/-- The Weibull T1–T2 censored likelihood function for $w$ observed failure times `x : Fin w → ℝ`,
total sample size $n$, and censoring threshold $U = X_{m:n} + S$ (`mixture.tex:120-125, 138-147`).
-/
@[expose] noncomputable def weibullCensoredLikelihood (n w : ℕ) (x : Fin w → ℝ)
    (U γ δ : ℝ) : ℝ :=
  censoredLikelihood n w (weibullRatePDFReal γ δ) (cdf (weibullRateMeasure γ δ)) x U

/-- Definitional expansion of `weibullCensoredLikelihood`. -/
theorem weibullCensoredLikelihood_def (n w : ℕ) (x : Fin w → ℝ) (U γ δ : ℝ) :
    weibullCensoredLikelihood n w x U γ δ =
      censoredLikelihood n w (weibullRatePDFReal γ δ) (cdf (weibullRateMeasure γ δ)) x U := rfl

/-- Closed-form product expression for `weibullCensoredLikelihood` at positive parameters and
sample points:
$L(\gamma, \delta) = \gamma^w \delta^w \left(\prod_{i=1}^w x_i^{\gamma - 1}\right)
\exp\left(-\delta \sum_{i=1}^w x_i^\gamma - \delta (n - w) U^\gamma\right)$. -/
theorem weibullCensoredLikelihood_eq {n w : ℕ} {x : Fin w → ℝ} {U γ δ : ℝ}
    (hγ : 0 < γ) (hδ : 0 < δ) (hx : ∀ i, 0 < x i) (hU : 0 < U) :
    weibullCensoredLikelihood n w x U γ δ =
      γ ^ w * δ ^ w * (∏ i : Fin w, x i ^ (γ - 1)) *
        Real.exp (-δ * (∑ i : Fin w, x i ^ γ) - δ * (n - w : ℕ) * U ^ γ) := by
  rw [weibullCensoredLikelihood_def, censoredLikelihood_def]
  have hprod : ∏ i : Fin w, weibullRatePDFReal γ δ (x i) =
      γ ^ w * δ ^ w * (∏ i : Fin w, x i ^ (γ - 1)) *
        Real.exp (-δ * ∑ i : Fin w, x i ^ γ) := by
    calc ∏ i : Fin w, weibullRatePDFReal γ δ (x i)
        = ∏ i : Fin w, ((γ * δ * x i ^ (γ - 1)) * Real.exp (-δ * x i ^ γ)) := by
          refine Finset.prod_congr rfl fun i _ ↦ ?_
          rw [weibullRatePDFReal_eq hγ hδ (hx i)]
      _ = (∏ i : Fin w, (γ * δ * x i ^ (γ - 1))) *
            ∏ i : Fin w, Real.exp (-δ * x i ^ γ) := Finset.prod_mul_distrib
      _ = γ ^ w * δ ^ w * (∏ i : Fin w, x i ^ (γ - 1)) *
            Real.exp (-δ * ∑ i : Fin w, x i ^ γ) := by
          rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib, Finset.prod_const,
            Finset.prod_const, Finset.card_univ, Fintype.card_fin, ← Real.exp_sum,
            ← Finset.mul_sum]
  have hsurv : (1 - cdf (weibullRateMeasure γ δ) U) ^ (n - w) =
      Real.exp (-δ * (n - w : ℕ) * U ^ γ) := by
    have hsub : 1 - cdf (weibullRateMeasure γ δ) U = Real.exp (-δ * U ^ γ) := by
      rw [← survivalFun_def, survivalFun_weibullRateMeasure_eq hγ hδ hU]
    rw [hsub, ← Real.exp_nat_mul]
    congr 1
    ring
  rw [hprod, hsurv, mul_assoc, ← Real.exp_add]
  ring_nf

/-- In Case I ($w = n$), `weibullCensoredLikelihood` equals the complete-sample density product. -/
theorem weibullCensoredLikelihood_case_one (n : ℕ) (x : Fin n → ℝ) (U γ δ : ℝ) :
    weibullCensoredLikelihood n n x U γ δ = ∏ i : Fin n, weibullRatePDFReal γ δ (x i) := by
  simp [weibullCensoredLikelihood_def]

/-- The Weibull T1–T2 censored log-likelihood function (`mixture.tex:138-147`):
$\ell(\gamma, \delta) = w \log \gamma + w \log \delta + (\gamma - 1) \sum_{i=1}^w \log x_i -
\delta \sum_{i=1}^w x_i^\gamma - \delta (n - w) U^\gamma$. -/
@[expose] noncomputable def weibullCensoredLogLikelihood (n w : ℕ) (x : Fin w → ℝ)
    (U γ δ : ℝ) : ℝ :=
  (w : ℝ) * Real.log γ + (w : ℝ) * Real.log δ + (γ - 1) * (∑ i : Fin w, Real.log (x i)) -
    δ * (∑ i : Fin w, x i ^ γ) - δ * (n - w : ℕ) * U ^ γ

/-- Definitional expansion of `weibullCensoredLogLikelihood`. -/
theorem weibullCensoredLogLikelihood_def (n w : ℕ) (x : Fin w → ℝ) (U γ δ : ℝ) :
    weibullCensoredLogLikelihood n w x U γ δ =
      (w : ℝ) * Real.log γ + (w : ℝ) * Real.log δ + (γ - 1) * (∑ i : Fin w, Real.log (x i)) -
        δ * (∑ i : Fin w, x i ^ γ) - δ * (n - w : ℕ) * U ^ γ := rfl

/-- Explicit real-subtraction formula for `weibullCensoredLogLikelihood` under the censoring bound
$w \le n$, avoiding truncated natural-number subtraction. -/
theorem weibullCensoredLogLikelihood_eq_cast {n w : ℕ} (hwn : w ≤ n) (x : Fin w → ℝ)
    (U γ δ : ℝ) :
    weibullCensoredLogLikelihood n w x U γ δ =
      (w : ℝ) * Real.log γ + (w : ℝ) * Real.log δ + (γ - 1) * (∑ i : Fin w, Real.log (x i)) -
        δ * (∑ i : Fin w, x i ^ γ) - δ * ((n : ℝ) - (w : ℝ)) * U ^ γ := by
  rw [weibullCensoredLogLikelihood_def, Nat.cast_sub hwn]

/-- In Case I ($w = n$), `weibullCensoredLogLikelihood` reduces to the first branch of
`mixture.tex:141`:
$n \log \gamma + n \log \delta + (\gamma - 1) \sum_{i=1}^n \log x_i -
\delta \sum_{i=1}^n x_i^\gamma$. -/
@[simp]
theorem weibullCensoredLogLikelihood_case_one (n : ℕ) (x : Fin n → ℝ) (U γ δ : ℝ) :
    weibullCensoredLogLikelihood n n x U γ δ =
      (n : ℝ) * Real.log γ + (n : ℝ) * Real.log δ + (γ - 1) * (∑ i : Fin n, Real.log (x i)) -
        δ * (∑ i : Fin n, x i ^ γ) := by
  simp [weibullCensoredLogLikelihood_def]

/-- **Weibull log-likelihood identity (`mixture.tex:138-147`)**: for $\gamma, \delta, x_i, U > 0$,
the logarithm of `weibullCensoredLikelihood` equals `weibullCensoredLogLikelihood`. -/
theorem log_weibullCensoredLikelihood_eq {n w : ℕ} {x : Fin w → ℝ} {U γ δ : ℝ}
    (hγ : 0 < γ) (hδ : 0 < δ) (hx : ∀ i, 0 < x i) (hU : 0 < U) :
    Real.log (weibullCensoredLikelihood n w x U γ δ) =
      weibullCensoredLogLikelihood n w x U γ δ := by
  rw [weibullCensoredLikelihood_eq hγ hδ hx hU, weibullCensoredLogLikelihood_def]
  have hpow_pos : ∀ i : Fin w, 0 < x i ^ (γ - 1) := fun i ↦ Real.rpow_pos_of_pos (hx i) (γ - 1)
  have hprod_pos : 0 < ∏ i : Fin w, x i ^ (γ - 1) :=
    Finset.prod_pos fun i _ ↦ hpow_pos i
  rw [Real.log_mul (mul_pos (mul_pos (pow_pos hγ w) (pow_pos hδ w)) hprod_pos).ne'
      (Real.exp_pos _).ne',
    Real.log_mul (mul_pos (pow_pos hγ w) (pow_pos hδ w)).ne' hprod_pos.ne',
    Real.log_mul (pow_pos hγ w).ne' (pow_pos hδ w).ne',
    Real.log_pow, Real.log_pow, Real.log_exp,
    Real.log_prod (fun i _ ↦ (hpow_pos i).ne')]
  have hsum : ∑ i : Fin w, Real.log (x i ^ (γ - 1)) =
      (γ - 1) * ∑ i : Fin w, Real.log (x i) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Real.log_rpow (hx i), mul_comm]
  rw [hsum]
  ring

/-- Case I ($w = n$) Weibull log-likelihood identity (`mixture.tex:141`), independent of $U$. -/
theorem log_weibullCensoredLikelihood_case_one_eq {n : ℕ} {x : Fin n → ℝ} {U γ δ : ℝ}
    (hγ : 0 < γ) (hδ : 0 < δ) (hx : ∀ i, 0 < x i) :
    Real.log (weibullCensoredLikelihood n n x U γ δ) =
      weibullCensoredLogLikelihood n n x U γ δ := by
  rw [weibullCensoredLikelihood_case_one, weibullCensoredLogLikelihood_case_one]
  have hpos : ∀ i : Fin n, 0 < weibullRatePDFReal γ δ (x i) := fun i ↦ by
    have hrpow : 0 < x i ^ (γ - 1) := Real.rpow_pos_of_pos (hx i) (γ - 1)
    rw [weibullRatePDFReal_eq hγ hδ (hx i)]
    positivity
  rw [Real.log_prod (fun i _ ↦ (hpos i).ne')]
  have hterm : ∀ i : Fin n, Real.log (weibullRatePDFReal γ δ (x i)) =
      Real.log γ + Real.log δ + (γ - 1) * Real.log (x i) - δ * x i ^ γ := fun i ↦ by
    rw [weibullRatePDFReal_eq hγ hδ (hx i),
      Real.log_mul (mul_pos (mul_pos hγ hδ) (Real.rpow_pos_of_pos (hx i) _)).ne'
        (Real.exp_pos _).ne',
      Real.log_mul (mul_pos hγ hδ).ne' (Real.rpow_pos_of_pos (hx i) _).ne',
      Real.log_mul hγ.ne' hδ.ne', Real.log_rpow (hx i), Real.log_exp]
    ring
  simp_rw [hterm]
  rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_add_distrib,
    Finset.sum_const, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    ← Finset.mul_sum, ← Finset.mul_sum, nsmul_eq_mul, nsmul_eq_mul]

end WeibullLikelihood

end Papers.arxiv_2308_11660
