module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: S. R. Mane, "Structure of the probability
   mass function of the Poisson distribution of order $k$", arXiv:2309.13493,
   https://arxiv.org/abs/2309.13493. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2309_13493.FirstDoubleMode

import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Median of the Poisson Distribution of Order $k$, Zero-Median Criterion, and Bounds

This module formalizes the cumulative distribution function, the integer median $\nu_k(\lambda)$,
the proof of the zero-median implies zero-mode conjecture, and the non-asymptotic median bounds
for the Poisson distribution of order $k$ (`arXiv:2309.13493`, Sections 2 and 4):

1. **Cumulative distribution function and integer median (Section 2)**:
   $F_k(\nu; \lambda) = P(Y_{k,\lambda} \le \nu) = \sum_{n=0}^{\nu} f_k(n; \lambda)$
   (`orderPoissonCdf`) and the unique integer median
   $\nu_k(\lambda) = \min\{\nu \in \mathbb{N} : F_k(\nu; \lambda) \ge 1/2\}$ (`orderPoissonMedian`).
2. **Zero-median criterion and proof of zero-median implies zero-mode (Section 2 Remark & Proof,
   Section 4 Item 1)**:
   - $\nu_k(\lambda) = 0 \iff \lambda \le (\ln 2) / k$ (`orderPoissonMedian_eq_zero_iff`).
   - $(\ln 2) / k < 2 / (k + 1)$ for all $k \ge 1$ (`log_two_div_lt_two_div_succ`).
   - Consequently, for every $k \ge 1$ and $\lambda > 0$, $\nu_k(\lambda) = 0$ implies that $0$
     is the unique mode (`isUniqueOrderPoissonMode_zero_of_median_eq_zero`,
     `isUniqueOrderPoissonMode_zero_of_median_eq_zero_all`).
3. **Asymptotic shift inequality, non-asymptotic conjectures, and counterexample (Section 4)**:
   - $\frac{\kappa}{k} \ln 2 = \frac{1}{2}(k + 1)\ln 2 > \lfloor (k + 4)/8 \rfloor$ for all
     $k \ge 1$ (`half_succ_mul_log_two_gt_floor`).
   - Canonical `Prop` definitions for the conjectured non-asymptotic lower and upper
     median bounds in $\lambda \in ((\ln 2)/k, 1)$ (`OrderPoissonMedianLowerBoundConjecture`,
     `OrderPoissonMedianUpperBoundConjecture`, eqs. `eq:non_asymp_median_lower_bound` and
     `eq:non_asymp_median_upper_bound`).
   - Explicit counterexample showing $\nu_k(\lambda) \le \lfloor \kappa \lambda \rfloor -
     \lfloor (k + 4)/8 \rfloor$ fails for $\lambda < 1$
     (`not_forall_orderPoissonMedian_le_floor_sub_shift`, Section 4 Item 1).

## Main declarations

- `Papers.arxiv_2309_13493.orderPoissonCdf`: cumulative distribution function
  $P(Y_{k,\lambda} \le \nu)$.
- `Papers.arxiv_2309_13493.orderPoissonMedian`: unique integer median $\nu_k(\lambda)$.
- `Papers.arxiv_2309_13493.orderPoissonMedian_eq_zero_iff`:
  $\nu_k(\lambda) = 0 \iff \lambda \le (\ln 2)/k$.
- `Papers.arxiv_2309_13493.isUniqueOrderPoissonMode_zero_of_median_eq_zero`: Section 2 proof
  that zero median implies unique zero mode.
- `Papers.arxiv_2309_13493.half_succ_mul_log_two_gt_floor`: Section 4 inequality
  $\frac{1}{2}(k + 1)\ln 2 > \lfloor (k + 4)/8 \rfloor$.
- `Papers.arxiv_2309_13493.OrderPoissonMedianLowerBoundConjecture`,
  `Papers.arxiv_2309_13493.OrderPoissonMedianUpperBoundConjecture`: Section 4 conjectured bounds.
- `Papers.arxiv_2309_13493.not_forall_orderPoissonMedian_le_floor_sub_shift`: Section 4 Item 1
  counterexample for $\lambda < 1$.

## Source correspondence

- `CC23_6.tex`, Section 2 (median definition & Remark/Proof on
  zero median): `orderPoissonCdf`, `orderPoissonMedian`, `orderPoissonMedian_eq_zero_iff`,
  `log_two_div_lt_two_div_succ`, `isUniqueOrderPoissonMode_zero_of_median_eq_zero`.
- `CC23_6.tex`, Section 4 (`\label{sec:median}`, Conjecture
  `eq:non_asymp_median_lower_bound`, `eq:non_asymp_median_upper_bound`, Items 1–2):
  `half_succ_mul_log_two_gt_floor`, `OrderPoissonMedianLowerBoundConjecture`,
  `OrderPoissonMedianUpperBoundConjecture`, `orderPoissonMedian_bounds_of_conjectures`,
  `not_forall_orderPoissonMedian_le_floor_sub_shift`.
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Set Topology
open scoped BigOperators ENNReal Nat

namespace Papers.arxiv_2309_13493

/-! ### Cumulative Distribution Function and Integer Median (Section 2) -/

/-- Cumulative distribution function $F_k(\nu; \lambda) = \sum_{n=0}^{\nu} f_k(n; \lambda)$ of the
Poisson distribution of order $k$ (Section 2). -/
def orderPoissonCdf (k : ℕ) (lam : ℝ) (ν : ℕ) : ℝ :=
  ∑ n ∈ Finset.range (ν + 1), orderPoissonPmfReal k lam n

/-- Unfolding formula for `orderPoissonCdf`. -/
theorem orderPoissonCdf_def (k : ℕ) (lam : ℝ) (ν : ℕ) :
    orderPoissonCdf k lam ν = ∑ n ∈ Finset.range (ν + 1), orderPoissonPmfReal k lam n := rfl

/-- At $\nu = 0$, $F_k(0; \lambda) = e^{-k\lambda}$. -/
@[simp]
theorem orderPoissonCdf_zero (k : ℕ) (lam : ℝ) :
    orderPoissonCdf k lam 0 = Real.exp (-((k : ℝ) * lam)) := by
  simp [orderPoissonCdf_def]

/-- Step relation $F_k(\nu + 1; \lambda) = F_k(\nu; \lambda) + f_k(\nu + 1; \lambda)$. -/
theorem orderPoissonCdf_succ (k : ℕ) (lam : ℝ) (ν : ℕ) :
    orderPoissonCdf k lam (ν + 1) =
      orderPoissonCdf k lam ν + orderPoissonPmfReal k lam (ν + 1) := by
  simp [orderPoissonCdf_def, Finset.sum_range_succ]

/-- For $\lambda \ge 0$, $\nu \mapsto F_k(\nu; \lambda)$ is monotone increasing. -/
theorem monotone_orderPoissonCdf (k : ℕ) {lam : ℝ} (hlam : 0 ≤ lam) :
    Monotone (orderPoissonCdf k lam) := by
  refine monotone_nat_of_le_succ fun ν ↦ ?_
  rw [orderPoissonCdf_succ]
  linarith [orderPoissonPmfReal_nonneg k hlam (ν + 1)]

/-- Identification $P(Y_{k,\lambda} \le \nu) = F_k(\nu; \lambda)$ on the canonical probability
measure `orderPoissonMeasure`. -/
theorem orderPoissonMeasure_real_Iic (k : ℕ) (hk : 1 ≤ k) (lam : ℝ) (hlam : 0 < lam) (ν : ℕ) :
    (orderPoissonMeasure k hk lam hlam).real (Set.Iic ν) = orderPoissonCdf k lam ν := by
  have hIic : (Set.Iic ν : Set ℕ) = ↑(Finset.range (ν + 1)) := by
    ext n; simp
  rw [hIic, ← toMeasure_orderPoissonPMF, Measure.real, PMF.toMeasure_apply_finset,
    ENNReal.toReal_sum (fun n _ ↦ by simp)]
  simp [orderPoissonCdf_def, ENNReal.toReal_ofReal (orderPoissonPmfReal_nonneg k hlam.le _)]

/-- Since $\sum_{n=0}^{\infty} f_k(n; \lambda) = 1$, there exists $\nu \in \mathbb{N}$ with
$F_k(\nu; \lambda) \ge 1/2$. -/
theorem exists_orderPoissonCdf_ge_half (k : ℕ) (hk : 1 ≤ k) (lam : ℝ) (hlam : 0 < lam) :
    ∃ ν : ℕ, 1 / 2 ≤ orderPoissonCdf k lam ν := by
  have htend := (hasSum_orderPoissonPmfReal hk hlam.le).tendsto_sum_nat
  have hev := (tendsto_order.mp htend).1 (1 / 2 : ℝ) (by norm_num)
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp hev
  refine ⟨N, ?_⟩
  have hgt := hN (N + 1) (Nat.le_succ N)
  simpa [orderPoissonCdf_def] using hgt.le

/-- Classical decidability for $1 / 2 \le F_k(\nu; \lambda)$. -/
local instance instDecidablePredCdfGeHalf (k : ℕ) (lam : ℝ) :
    DecidablePred (fun ν : ℕ ↦ 1 / 2 ≤ orderPoissonCdf k lam ν) :=
  Classical.decPred _

/-- The median $\nu_k(\lambda)$ of the Poisson distribution of order $k$ with rate $\lambda > 0$,
defined as the smallest integer $\nu$ such that $P(Y_{k,\lambda} \le \nu) \ge 1/2$ (Section 2). -/
def orderPoissonMedian (k : ℕ) (hk : 1 ≤ k) (lam : ℝ) (hlam : 0 < lam) : ℕ :=
  Nat.find (exists_orderPoissonCdf_ge_half k hk lam hlam)

/-- Minimal-CDF specification of `orderPoissonMedian`: $F_k(\nu_k(\lambda); \lambda) \ge 1/2$ and
$F_k(m; \lambda) < 1/2$ for all $m < \nu_k(\lambda)$. -/
theorem orderPoissonMedian_spec (k : ℕ) (hk : 1 ≤ k) (lam : ℝ) (hlam : 0 < lam) :
    1 / 2 ≤ orderPoissonCdf k lam (orderPoissonMedian k hk lam hlam) ∧
      ∀ m < orderPoissonMedian k hk lam hlam, orderPoissonCdf k lam m < 1 / 2 := by
  refine ⟨Nat.find_spec (exists_orderPoissonCdf_ge_half k hk lam hlam), fun m hm ↦ ?_⟩
  exact not_le.mp (Nat.find_min (exists_orderPoissonCdf_ge_half k hk lam hlam) hm)

/-- Characterization $\nu_k(\lambda) \le \nu \iff F_k(\nu; \lambda) \ge 1/2$. -/
theorem orderPoissonMedian_le_iff (k : ℕ) (hk : 1 ≤ k) (lam : ℝ) (hlam : 0 < lam) (ν : ℕ) :
    orderPoissonMedian k hk lam hlam ≤ ν ↔ 1 / 2 ≤ orderPoissonCdf k lam ν := by
  constructor
  · intro hle
    exact (orderPoissonMedian_spec k hk lam hlam).1.trans
      (monotone_orderPoissonCdf k hlam.le hle)
  · intro hge
    exact Nat.find_min' (exists_orderPoissonCdf_ge_half k hk lam hlam) hge

/-! ### Zero-Median Criterion and Zero-Median Implies Zero-Mode Proof (Section 2) -/

/-- **Zero-median characterization (Section 2 Proof & Section 4 Item 1)**: for $k \ge 1$ and
$\lambda > 0$, $\nu_k(\lambda) = 0 \iff \lambda \le (\ln 2) / k$. -/
theorem orderPoissonMedian_eq_zero_iff (k : ℕ) (hk : 1 ≤ k) (lam : ℝ) (hlam : 0 < lam) :
    orderPoissonMedian k hk lam hlam = 0 ↔ lam ≤ Real.log 2 / (k : ℝ) := by
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (by omega)
  rw [← Nat.le_zero, orderPoissonMedian_le_iff, orderPoissonCdf_zero, le_div_iff₀ hk_pos]
  constructor
  · intro hexp
    have hlog := Real.log_le_log (by norm_num : (0 : ℝ) < 1 / 2) hexp
    rw [Real.log_exp, one_div, Real.log_inv] at hlog
    linarith
  · intro hmul
    have hle : -Real.log 2 ≤ -((k : ℝ) * lam) := by linarith
    have hexp := Real.exp_le_exp.mpr hle
    rw [Real.exp_neg, Real.exp_log (by norm_num : (0 : ℝ) < 2)] at hexp
    linarith

/-- **Section 2 Inequality (`CC23_6.tex`, eq. `3.12`)**: for all $k \ge 1$,
$$\frac{\ln 2}{k} < \frac{2}{k + 1} \,.$$ -/
theorem log_two_div_lt_two_div_succ {k : ℕ} (hk : 1 ≤ k) :
    Real.log 2 / (k : ℝ) < 2 / ((k : ℝ) + 1) := by
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (by omega)
  have hkp1_pos : (0 : ℝ) < (k : ℝ) + 1 := by positivity
  rw [div_lt_div_iff₀ hk_pos hkp1_pos]
  have hlog_lt1 : Real.log 2 < 1 := Real.log_two_lt_d9.trans (by norm_num)
  have hk_ge1 : (1 : ℝ) ≤ (k : ℝ) := Nat.one_le_cast.mpr hk
  nlinarith

/-- **Section 2 Remark & Proof**: if $k \ge 2$ and $\nu_k(\lambda) = 0$, then $0$ is the unique
mode of the Poisson distribution of order $k$. -/
theorem isUniqueOrderPoissonMode_zero_of_median_eq_zero {k : ℕ} (hk : 2 ≤ k) {lam : ℝ}
    (hlam : 0 < lam) (hmed : orderPoissonMedian k (by omega) lam hlam = 0) :
    IsUniqueOrderPoissonMode k lam 0 := by
  have hk1 : 1 ≤ k := by omega
  have hle : lam ≤ Real.log 2 / (k : ℝ) :=
    (orderPoissonMedian_eq_zero_iff k hk1 lam hlam).mp hmed
  have hlt : lam < 2 / ((k : ℝ) + 1) := hle.trans_lt (log_two_div_lt_two_div_succ hk1)
  exact isUniqueOrderPoissonMode_zero_of_lt_two_div_succ hk hlam hlt

/-- For $k = 1$ as well, if $\nu_1(\lambda) = 0$, then $0$ is the unique mode. -/
theorem isUniqueOrderPoissonMode_one_zero_of_median_eq_zero {lam : ℝ} (hlam : 0 < lam)
    (hmed : orderPoissonMedian 1 le_rfl lam hlam = 0) :
    IsUniqueOrderPoissonMode 1 lam 0 := by
  have hle : lam ≤ Real.log 2 / (1 : ℕ) :=
    (orderPoissonMedian_eq_zero_iff 1 le_rfl lam hlam).mp hmed
  rw [Nat.cast_one, div_one] at hle
  have hlt1 : lam < 1 := hle.trans_lt (Real.log_two_lt_d9.trans (by norm_num))
  exact isUniqueOrderPoissonMode_one_zero hlam hlt1

/-- Combined zero-median implies unique zero-mode theorem for all $k \ge 1$ (Section 2). -/
theorem isUniqueOrderPoissonMode_zero_of_median_eq_zero_all {k : ℕ} (hk : 1 ≤ k) {lam : ℝ}
    (hlam : 0 < lam) (hmed : orderPoissonMedian k hk lam hlam = 0) :
    IsUniqueOrderPoissonMode k lam 0 := by
  rcases eq_or_lt_of_le hk with rfl | hk2
  · exact isUniqueOrderPoissonMode_one_zero_of_median_eq_zero hlam hmed
  · exact isUniqueOrderPoissonMode_zero_of_median_eq_zero hk2 hlam hmed

/-! ### Non-Asymptotic Median Bounds and Counterexample (Section 4) -/

/-- **Section 4 Inequality (`CC23_6.tex`, line 731)**: for all $k \ge 1$,
$$\frac{\kappa}{k} \ln 2 = \frac{1}{2}(k + 1)\ln 2 >
\Bigl\lfloor \frac{k + 4}{8} \Bigr\rfloor \,.$$ -/
theorem half_succ_mul_log_two_gt_floor {k : ℕ} (hk : 1 ≤ k) :
    (((k + 4) / 8 : ℕ) : ℝ) < ((k : ℝ) + 1) / 2 * Real.log 2 := by
  have hlog : (0.6931471803 : ℝ) < Real.log 2 := Real.log_two_gt_d9
  have hdiv_le : (((k + 4) / 8 : ℕ) : ℝ) ≤ ((k : ℝ) + 4) / 8 := by
    have hmul : 8 * ((k + 4) / 8) ≤ k + 4 := Nat.mul_div_le (k + 4) 8
    have hmul_r : (8 : ℝ) * (((k + 4) / 8 : ℕ) : ℝ) ≤ (k : ℝ) + 4 := by exact_mod_cast hmul
    linarith
  have hk_ge1 : (1 : ℝ) ≤ (k : ℝ) := Nat.one_le_cast.mpr hk
  have hkp1_pos : (0 : ℝ) < ((k : ℝ) + 1) / 2 := by positivity
  have h1 : ((k : ℝ) + 4) / 8 < ((k : ℝ) + 1) / 2 * 0.6931471803 := by linarith
  have h2 : ((k : ℝ) + 1) / 2 * 0.6931471803 < ((k : ℝ) + 1) / 2 * Real.log 2 :=
    mul_lt_mul_of_pos_left hlog hkp1_pos
  linarith

/-- **Section 4 Conjectured Median Lower Bound (`eq:non_asymp_median_lower_bound`)**: for every
$k \ge 2$ and $\lambda \in ((\ln 2)/k, 1)$,
$$\nu_k(\lambda) \ge \max\Bigl\{0, \lfloor \kappa \lambda \rfloor -
\frac{1}{2}(k + 1)\ln 2\Bigr\} \,.$$ -/
def OrderPoissonMedianLowerBoundConjecture : Prop :=
  ∀ (k : ℕ) (hk : 2 ≤ k) (lam : ℝ) (hlam : 0 < lam),
    Real.log 2 / (k : ℝ) < lam → lam < 1 →
      max 0 ((⌊(kappa k : ℝ) * lam⌋ : ℝ) - ((k : ℝ) + 1) / 2 * Real.log 2) ≤
        (orderPoissonMedian k (by omega) lam hlam : ℝ)

/-- **Section 4 Conjectured Median Upper Bound (`eq:non_asymp_median_upper_bound`)**: for every
$k \ge 2$ and $\lambda \in ((\ln 2)/k, 1)$,
$$\nu_k(\lambda) \le \lfloor \kappa \lambda \rfloor + c_0 \,,$$
where $c_0 = 1$ if $k \le 3$ and $c_0 = 0$ if $k \ge 4$. -/
def OrderPoissonMedianUpperBoundConjecture : Prop :=
  ∀ (k : ℕ) (hk : 2 ≤ k) (lam : ℝ) (hlam : 0 < lam),
    Real.log 2 / (k : ℝ) < lam → lam < 1 →
      (orderPoissonMedian k (by omega) lam hlam : ℤ) ≤
        ⌊(kappa k : ℝ) * lam⌋ + (if k ≤ 3 then 1 else 0)

/-- Combined two-sided median bounds in $\lambda \in ((\ln 2)/k, 1)$ under the two Section 4
conjectures (`CC23_6.tex`, Section 4 Item 2). -/
theorem orderPoissonMedian_bounds_of_conjectures
    (hlow : OrderPoissonMedianLowerBoundConjecture)
    (hhigh : OrderPoissonMedianUpperBoundConjecture)
    {k : ℕ} (hk : 2 ≤ k) {lam : ℝ} (hlam : 0 < lam)
    (hgt : Real.log 2 / (k : ℝ) < lam) (hlt : lam < 1) :
    max 0 ((⌊(kappa k : ℝ) * lam⌋ : ℝ) - ((k : ℝ) + 1) / 2 * Real.log 2) ≤
        (orderPoissonMedian k (by omega) lam hlam : ℝ) ∧
      (orderPoissonMedian k (by omega) lam hlam : ℤ) ≤
        ⌊(kappa k : ℝ) * lam⌋ + (if k ≤ 3 then 1 else 0) :=
  ⟨hlow k hk lam hlam hgt hlt, hhigh k hk lam hlam hgt hlt⟩

/-- **Section 4 Item 1 Counterexample**: the large-$\lambda$ upper bound
$\nu_k(\lambda) \le \lfloor \kappa \lambda \rfloor - \lfloor (k + 4)/8 \rfloor$ does not hold
for all $k \ge 2$ and $\lambda \in ((\ln 2)/k, 1)$ (witnessed at $k = 4, \lambda = 1/4$, where
$\lfloor \kappa \lambda \rfloor - \lfloor (k + 4)/8 \rfloor = 2 - 1 = 1 < 2 \le \nu_4(1/4)$). -/
theorem not_forall_orderPoissonMedian_le_floor_sub_shift :
    ¬ (∀ (k : ℕ) (hk : 2 ≤ k) (lam : ℝ) (hlam : 0 < lam),
        Real.log 2 / (k : ℝ) < lam → lam < 1 →
          (orderPoissonMedian k (by omega) lam hlam : ℤ) ≤
            ⌊(kappa k : ℝ) * lam⌋ - (((k + 4) / 8 : ℕ) : ℤ)) := by
  intro hall
  have hlam0 : (0 : ℝ) < 1 / 4 := by norm_num
  have hlam1 : (1 / 4 : ℝ) < 1 := by norm_num
  have hgt : Real.log 2 / (4 : ℕ) < (1 / 4 : ℝ) := by
    have hlog : Real.log 2 < 0.6931471808 := Real.log_two_lt_d9
    norm_num at hlog ⊢
    linarith
  have hbound := hall 4 (by omega) (1 / 4) hlam0 hgt hlam1
  have hkappa4 : kappa 4 = 10 := rfl
  have hfloor : ⌊(kappa 4 : ℝ) * (1 / 4 : ℝ)⌋ = 2 := by
    rw [hkappa4]
    norm_num
  have hshift : ((4 + 4) / 8 : ℕ) = 1 := rfl
  rw [hfloor, hshift] at hbound
  have hmed_le1 : orderPoissonMedian 4 (by omega) (1 / 4) hlam0 ≤ 1 := by omega
  have hcdf_ge := (orderPoissonMedian_le_iff 4 (by omega) (1 / 4) hlam0 1).mp hmed_le1
  have hcdf1 : orderPoissonCdf 4 (1 / 4) 1 = Real.exp (-1) * (5 / 4) := by
    rw [orderPoissonCdf_succ, orderPoissonCdf_zero, orderPoissonPmfReal_def,
      orderPoissonScaledPmf_one_arg (by omega : 1 ≤ 4)]
    norm_num
    ring
  rw [hcdf1] at hcdf_ge
  have hexp1 : (2.7182818283 : ℝ) < Real.exp 1 := Real.exp_one_gt_d9
  have hexp_neg : Real.exp (-1) = (Real.exp 1)⁻¹ := Real.exp_neg 1
  rw [hexp_neg] at hcdf_ge
  have hexp_pos : (0 : ℝ) < Real.exp 1 := Real.exp_pos 1
  have hmul : (1 / 2 : ℝ) * Real.exp 1 ≤ 5 / 4 := by
    have := mul_le_mul_of_nonneg_right hcdf_ge hexp_pos.le
    rw [mul_comm ((Real.exp 1)⁻¹), mul_assoc, inv_mul_cancel₀ hexp_pos.ne', mul_one] at this
    linarith
  linarith

end Papers.arxiv_2309_13493
