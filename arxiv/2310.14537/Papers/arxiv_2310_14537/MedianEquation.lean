module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: S. R. Mane, "Scaling behavior for the
   median of the Poisson distribution of order $k$", arXiv:2310.14537v1,
   https://arxiv.org/abs/2310.14537v1. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.SpecialFunctions.LambertWBranches
public import PaperLib.Probability.Distributions.PoissonOrder.Combinatorics
public import PaperLib.Probability.Distributions.PoissonOrder.MedianMode
public import Papers.arxiv_2310_14537.Foundations

/-!
# Equation for the Median Threshold Rate $\lambda_{\nu,*}$ for $\nu \in [0, k]$

This module formalizes Section 3 (`\label{sec:median1k}`) of S. R. Mane, *Scaling behavior for the
median of the Poisson distribution of order $k$* (`arXiv:2310.14537`):

- the exact polynomial-exponential equation
  $\frac{1}{2}e^{k\lambda} = \sum_{j=0}^\nu \binom{\nu}{j} \frac{\lambda^j}{j!}$
  determining the median threshold rate $\lambda_{\nu,*}$ for $0 \le \nu \le k$ (Proposition
  `\label{eq:eq_median_1k}`), together with the hockey-stick derivation and the $\nu = 0$
  specialization $\lambda_{0,*} = (\ln 2)/k$;
- the $\nu = k + 1$ boundary identity illustrating why $\nu > k$ introduces subtraction terms from
  Kostadinova–Minkova's inclusion-exclusion series (Remark, lines 280–283);
- the closed-form lower-branch Lambert $W_{-1}$ representation
  $\lambda_{1,*} = -1 - \frac{1}{k} W_{-1}\!\left(-\frac{k e^{-k}}{2}\right)$, logarithmic
  fixed-point equation, and rigorous one-step and two-step iterative bounds for $\nu = 1$
  (lines 285–316);
- strict monotonicity $\nu \mapsto \lambda_{\nu,*}$ for fixed $k$, the universal upper bound
  $\lambda_{\nu,*} \le \frac{\ln 2}{k - \nu}$ for $\nu < k$, and the large-$k$ asymptotic
  $(k - \nu)\lambda_{\nu,*} \to \ln 2$ for fixed $\nu$ (Remark, lines 317–328).

## Main declarations

- `Papers.«arxiv-2310.14537».hockey_stick_laguerre_sum`: the hockey-stick triangular summation
  step
  $1 + \sum_{s=1}^\nu \sum_{j=1}^s \binom{s-1}{j-1}\frac{r^j}{j!}
  = \sum_{j=0}^\nu \binom{\nu}{j}\frac{r^j}{j!}$.
- `Papers.«arxiv-2310.14537».median_rate_equation_iff`,
  `Papers.«arxiv-2310.14537».median_rate_equation`,
  `Papers.«arxiv-2310.14537».median_rate_zero`: exact threshold-rate equation
  $\frac{1}{2}e^{k\lambda} = \sum_{j=0}^\nu \binom{\nu}{j}\frac{\lambda^j}{j!}$ for
  $0 \le \nu \le k$.
- `Papers.«arxiv-2310.14537».median_rate_equation_succ_k`: explicit subtraction correction at
  $\nu = k + 1$ when $\nu > k$.
- `Papers.«arxiv-2310.14537».median_rate_equation_one`,
  `Papers.«arxiv-2310.14537».median_rate_one_log_equation`,
  `Papers.«arxiv-2310.14537».median_rate_one_eq_lambertWNeg`,
  `Papers.«arxiv-2310.14537».median_rate_one_first_approx_bounds`,
  `Papers.«arxiv-2310.14537».median_rate_one_second_approx_bounds`: exact Lambert $W_{-1}$ formula
  and first- and second-order iterative bounds for $\lambda_{1,*}$.
- `Papers.«arxiv-2310.14537».median_rate_strictMono_in_nu`,
  `Papers.«arxiv-2310.14537».median_rate_le_log_two_div_sub`,
  `Papers.«arxiv-2310.14537».tendsto_sub_mul_median_rate`: monotonicity in $\nu$, upper bound
  $\lambda_{\nu,*} \le (\ln 2)/(k - \nu)$, and $(k - \nu)\lambda_{\nu,*} \to \ln 2$ as
  $k \to \infty$.

## Source correspondence

- `CC23_10.tex` (`arXiv:2310.14537`, Section 3
  `\label{sec:median1k}`):
  - Proposition (`\label{eq:eq_median_1k}`, lines 256–279): `hockey_stick_laguerre_sum`,
    `median_rate_equation_iff`, `median_rate_equation`, `median_rate_zero`.
  - Remark (lines 280–283): `median_rate_equation_succ_k`.
  - Lines 285–316 ($\nu = 1$ Lambert-$W$ and iterative expansion): `median_rate_equation_one`,
    `median_rate_one_log_equation`, `median_rate_one_eq_lambertWNeg`,
    `median_rate_one_first_approx_bounds`, `median_rate_one_second_approx_bounds`.
  - Remark (lines 317–328): `median_rate_strictMono_in_nu`, `median_rate_le_log_two_div_sub`,
    `tendsto_sub_mul_median_rate`.
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Real Set
open scoped BigOperators NNReal Nat Topology

namespace Papers.arxiv_2310_14537

/-! ### Private combinatorial and analytic helpers -/

private lemma choose_le_pow_self (ν j : ℕ) : Nat.choose ν j ≤ ν ^ j := by
  induction ν generalizing j with
  | zero =>
    cases j <;> simp
  | succ m ih =>
    cases j with
    | zero => simp
    | succ j =>
      rw [Nat.choose_succ_succ]
      have h1 : Nat.choose m j ≤ (m + 1) ^ j :=
        (ih j).trans (Nat.pow_le_pow_left (Nat.le_succ m) j)
      have h2 : Nat.choose m (j + 1) ≤ m * (m + 1) ^ j := by
        calc
          Nat.choose m (j + 1) ≤ m ^ (j + 1) := ih (j + 1)
          _ = m * m ^ j := pow_succ' m j
          _ ≤ m * (m + 1) ^ j :=
            Nat.mul_le_mul_left m (Nat.pow_le_pow_left (Nat.le_succ m) j)
      calc
        Nat.choose m j + Nat.choose m (j + 1)
            ≤ (m + 1) ^ j + m * (m + 1) ^ j := Nat.add_le_add h1 h2
        _ = (m + 1) * (m + 1) ^ j := by ring
        _ = (m + 1) ^ (j + 1) := (pow_succ' (m + 1) j).symm

private lemma poissonOrderMeasure_real_Iic_of_le {k : ℕ} (hk : 1 ≤ k) (r : ℝ≥0) {ν : ℕ}
    (hν : ν ≤ k) :
    (poissonOrderMeasure k r).real (Set.Iic ν) =
      Real.exp (-(k : ℝ) * (r : ℝ)) *
        ∑ j ∈ Finset.range (ν + 1),
          (Nat.choose ν j : ℝ) * (r : ℝ) ^ j / (j.factorial : ℝ) := by
  induction ν with
  | zero =>
    have hIic0 : (Set.Iic (0 : ℕ) : Set ℕ) = {0} := by ext m; simp
    rw [hIic0, poissonOrderMeasure_real_singleton_zero]
    simp
  | succ m ih =>
    have hIic_succ :
        (poissonOrderMeasure k r).real (Set.Iic (m + 1)) =
          (poissonOrderMeasure k r).real (Set.Iic m) +
            (poissonOrderMeasure k r).real {m + 1} := by
      have hs1 : (Set.Iic (m + 1) : Set ℕ) = ((Finset.range (m + 2) : Finset ℕ) : Set ℕ) := by
        ext s; simp only [Set.mem_Iic, Finset.coe_range, Set.mem_Iio]; omega
      have hs0 : (Set.Iic m : Set ℕ) = ((Finset.range (m + 1) : Finset ℕ) : Set ℕ) := by
        ext s; simp only [Set.mem_Iic, Finset.coe_range, Set.mem_Iio]; omega
      rw [hs1, hs0, ← sum_measureReal_singleton, ← sum_measureReal_singleton, Finset.sum_range_succ]
    rw [hIic_succ, ih (by omega),
      kostadinova_minkova_pmf_le_k hk r (Nat.succ_pos m) hν, ← mul_add]
    congr 1
    have hsplit : Finset.range (m + 2) = insert (0 : ℕ) (Finset.Icc 1 (m + 1)) := by
      ext s; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]; omega
    have hsplit0 : Finset.range (m + 1) = insert (0 : ℕ) (Finset.Icc 1 m) := by
      ext s; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]; omega
    rw [hsplit, Finset.sum_insert (by simp), hsplit0, Finset.sum_insert (by simp)]
    simp only [Nat.choose_zero_right, Nat.cast_one, pow_zero, mul_one, Nat.factorial_zero, div_one]
    have htop1 :
        ∑ j ∈ Finset.Icc 1 (m + 1),
            (Nat.choose m (j - 1) : ℝ) * (r : ℝ) ^ j / (j.factorial : ℝ) =
          (∑ j ∈ Finset.Icc 1 m,
              (Nat.choose m (j - 1) : ℝ) * (r : ℝ) ^ j / (j.factorial : ℝ)) +
            (Nat.choose m m : ℝ) * (r : ℝ) ^ (m + 1) / ((m + 1).factorial : ℝ) := by
      rw [Finset.sum_Icc_succ_top (Nat.le_add_left 1 m), Nat.add_sub_cancel]
    have htop2 :
        ∑ j ∈ Finset.Icc 1 (m + 1),
            (Nat.choose (m + 1) j : ℝ) * (r : ℝ) ^ j / (j.factorial : ℝ) =
          (∑ j ∈ Finset.Icc 1 m,
              (Nat.choose (m + 1) j : ℝ) * (r : ℝ) ^ j / (j.factorial : ℝ)) +
            (Nat.choose (m + 1) (m + 1) : ℝ) * (r : ℝ) ^ (m + 1) / ((m + 1).factorial : ℝ) := by
      rw [Finset.sum_Icc_succ_top (Nat.le_add_left 1 m)]
    simp only [Nat.succ_eq_add_one, Nat.add_sub_cancel]
    rw [htop1, htop2]
    simp only [Nat.choose_self, Nat.cast_one]
    have hmid :
        (∑ j ∈ Finset.Icc 1 m, (Nat.choose m j : ℝ) * (r : ℝ) ^ j / (j.factorial : ℝ)) +
          ∑ j ∈ Finset.Icc 1 m,
            (Nat.choose m (j - 1) : ℝ) * (r : ℝ) ^ j / (j.factorial : ℝ) =
        ∑ j ∈ Finset.Icc 1 m,
          (Nat.choose (m + 1) j : ℝ) * (r : ℝ) ^ j / (j.factorial : ℝ) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      have hj1 : 1 ≤ j := (Finset.mem_Icc.mp hj).1
      have hj_eq : j - 1 + 1 = j := by omega
      have hpascal : Nat.choose m (j - 1) + Nat.choose m j = Nat.choose (m + 1) j := by
        simpa only [hj_eq] using (Nat.choose_succ_succ' m (j - 1)).symm
      calc
        (Nat.choose m j : ℝ) * (r : ℝ) ^ j / (j.factorial : ℝ) +
            (Nat.choose m (j - 1) : ℝ) * (r : ℝ) ^ j / (j.factorial : ℝ)
            = ((Nat.choose m (j - 1) + Nat.choose m j : ℕ) : ℝ) *
                (r : ℝ) ^ j / (j.factorial : ℝ) := by
              push_cast; ring
        _ = (Nat.choose (m + 1) j : ℝ) * (r : ℝ) ^ j / (j.factorial : ℝ) := by rw [hpascal]
    linarith [hmid]

private lemma log_one_add_gt_sub_sq_div_two {x : ℝ} (hx : 0 < x) :
    x - x ^ 2 / 2 < Real.log (1 + x) := by
  let f : ℝ → ℝ := fun t ↦ Real.log (1 + t) - (t - t ^ 2 / 2)
  have hderiv : ∀ t ∈ Set.Ioi (0 : ℝ),
      HasDerivAt f (t ^ 2 / (1 + t)) t := by
    intro t ht
    have ht1 : 1 + t ≠ 0 := by
      have : (0 : ℝ) < t := ht
      linarith
    have hd1 : HasDerivAt (fun u : ℝ ↦ Real.log (1 + u)) (1 / (1 + t)) t :=
      ((hasDerivAt_id t).const_add 1).log ht1
    have hd2 : HasDerivAt (fun u : ℝ ↦ u - u ^ 2 / 2) (1 - (2 * t ^ 1) / 2) t :=
      (hasDerivAt_id t).sub ((hasDerivAt_pow 2 t).div_const 2)
    convert hd1.sub hd2 using 1
    field_simp [ht1]
    ring
  have hmono : StrictMonoOn f (Set.Ici (0 : ℝ)) := by
    refine strictMonoOn_of_deriv_pos (convex_Ici 0) ?_ ?_
    · refine ContinuousOn.sub ?_ (by fun_prop)
      refine ContinuousOn.log (by fun_prop) fun t ht ↦ ?_
      exact ne_of_gt (add_pos_of_pos_of_nonneg zero_lt_one ht)
    · intro t ht
      rw [interior_Ici] at ht
      rw [(hderiv t ht).deriv]
      have ht_pos : 0 < t := ht
      positivity
  have hlt : f 0 < f x := hmono (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr hx.le) hx
  simp only [f, add_zero, Real.log_one, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
    zero_div, sub_self] at hlt
  linarith

private lemma log_one_add_lt_self {x : ℝ} (hx : 0 < x) : Real.log (1 + x) < x := by
  have h1 : 1 + x < Real.exp x := by linarith [Real.add_one_lt_exp hx.ne']
  calc
    Real.log (1 + x) < Real.log (Real.exp x) := Real.log_lt_log (by positivity) h1
    _ = x := Real.log_exp x

/-! ### Proposition (`eq:eq_median_1k`): exact equation for the median rate for $\nu \in [0, k]$ -/

/-- Hockey-stick summation identity underlying the proof of Proposition (`eq:eq_median_1k`):
$1 + \sum_{s=1}^\nu \sum_{j=1}^s \binom{s - 1}{j - 1} \frac{r^j}{j!}
= \sum_{j=0}^\nu \binom{\nu}{j} \frac{r^j}{j!}$ for every $\nu \in \mathbb{N}$ and
$r \in [0, \infty)$. -/
theorem hockey_stick_laguerre_sum (r : ℝ≥0) (ν : ℕ) :
    1 + ∑ s ∈ Finset.Icc 1 ν, ∑ j ∈ Finset.Icc 1 s,
        (Nat.choose (s - 1) (j - 1) : ℝ) * (r : ℝ) ^ j / (j.factorial : ℝ) =
      ∑ j ∈ Finset.range (ν + 1),
        (Nat.choose ν j : ℝ) * (r : ℝ) ^ j / (j.factorial : ℝ) := by
  let k := ν + 1
  have hk : 1 ≤ k := Nat.succ_pos ν
  have hν : ν ≤ k := Nat.le_succ ν
  have hcdf := poissonOrderMeasure_real_Iic_of_le hk r hν
  have hIic : (Set.Iic ν : Set ℕ) = ((Finset.range (ν + 1) : Finset ℕ) : Set ℕ) := by
    ext s; simp
  have hrange : Finset.range (ν + 1) = insert 0 (Finset.Icc 1 ν) := by
    ext s
    simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]
    omega
  conv_lhs at hcdf =>
    rw [hIic, ← sum_measureReal_singleton, hrange, Finset.sum_insert (by simp),
      poissonOrderMeasure_real_singleton_zero]
  have hpos :
      ∑ s ∈ Finset.Icc 1 ν, (poissonOrderMeasure k r).real {s} =
        Real.exp (-(k : ℝ) * (r : ℝ)) *
          ∑ s ∈ Finset.Icc 1 ν, ∑ j ∈ Finset.Icc 1 s,
            (Nat.choose (s - 1) (j - 1) : ℝ) * (r : ℝ) ^ j / (j.factorial : ℝ) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun s hs ↦ ?_
    have hs_mem := Finset.mem_Icc.mp hs
    exact kostadinova_minkova_pmf_le_k hk r hs_mem.1 (hs_mem.2.trans hν)
  rw [hpos, ← mul_one_add] at hcdf
  exact mul_left_cancel₀ (Real.exp_ne_zero _) hcdf

/-- Proposition (`eq:eq_median_1k`): for fixed $k \ge 1$ (in particular $k \ge 2$) and
$\nu \in \{0, \dots, k\}$, a rate $r \in [0, \infty)$ satisfies
$\mathbb{P}(Y_{k, r} \le \nu) = \frac{1}{2}$ (equivalently `poissonOrderMedianRate k ν = r`) if and
only if $\frac{1}{2}e^{kr} = \sum_{j=0}^\nu \binom{\nu}{j}\frac{r^j}{j!}$. -/
theorem median_rate_equation_iff {k : ℕ} (hk : 1 ≤ k) {ν : ℕ} (hν : ν ≤ k) (r : ℝ≥0) :
    (poissonOrderMeasure k r).real (Set.Iic ν) = 1 / 2 ↔
      Real.exp ((k : ℝ) * (r : ℝ)) / 2 =
        ∑ j ∈ Finset.range (ν + 1),
          (Nat.choose ν j : ℝ) * (r : ℝ) ^ j / (j.factorial : ℝ) := by
  rw [poissonOrderMeasure_real_Iic_of_le hk r hν]
  have hexp_pos : 0 < Real.exp ((k : ℝ) * (r : ℝ)) := Real.exp_pos _
  have hneg : Real.exp (-(k : ℝ) * (r : ℝ)) = (Real.exp ((k : ℝ) * (r : ℝ)))⁻¹ := by
    rw [← Real.exp_neg]
    ring_nf
  rw [hneg]
  constructor
  · intro h
    calc
      Real.exp ((k : ℝ) * (r : ℝ)) / 2
          = Real.exp ((k : ℝ) * (r : ℝ)) * (1 / 2) := by ring
      _ = Real.exp ((k : ℝ) * (r : ℝ)) *
            ((Real.exp ((k : ℝ) * (r : ℝ)))⁻¹ *
              ∑ j ∈ Finset.range (ν + 1),
                (Nat.choose ν j : ℝ) * (r : ℝ) ^ j / (j.factorial : ℝ)) := by rw [h]
      _ = ∑ j ∈ Finset.range (ν + 1),
            (Nat.choose ν j : ℝ) * (r : ℝ) ^ j / (j.factorial : ℝ) := by
          rw [← mul_assoc, mul_inv_cancel₀ hexp_pos.ne', one_mul]
  · intro h
    calc
      (Real.exp ((k : ℝ) * (r : ℝ)))⁻¹ *
            ∑ j ∈ Finset.range (ν + 1),
              (Nat.choose ν j : ℝ) * (r : ℝ) ^ j / (j.factorial : ℝ)
          = (Real.exp ((k : ℝ) * (r : ℝ)))⁻¹ * (Real.exp ((k : ℝ) * (r : ℝ)) / 2) := by rw [h]
      _ = ((Real.exp ((k : ℝ) * (r : ℝ)))⁻¹ * Real.exp ((k : ℝ) * (r : ℝ))) / 2 := by ring
      _ = 1 / 2 := by rw [inv_mul_cancel₀ hexp_pos.ne']

/-- For fixed $k \ge 1$ (in particular $k \ge 2$) and $\nu \in \{0, \dots, k\}$, the unique median
threshold rate $\lambda_{\nu,*} = \mathrm{poissonOrderMedianRate}\,k\,\nu$ solves
$\frac{1}{2}e^{k\lambda_{\nu,*}} = \sum_{j=0}^\nu \binom{\nu}{j}\frac{\lambda_{\nu,*}^j}{j!}$. -/
theorem median_rate_equation {k : ℕ} (hk : 1 ≤ k) {ν : ℕ} (hν : ν ≤ k) :
    Real.exp ((k : ℝ) * (poissonOrderMedianRate k ν : ℝ)) / 2 =
      ∑ j ∈ Finset.range (ν + 1),
        (Nat.choose ν j : ℝ) * (poissonOrderMedianRate k ν : ℝ) ^ j / (j.factorial : ℝ) :=
  (median_rate_equation_iff hk hν (poissonOrderMedianRate k ν)).mp
    (poissonOrderMeasure_real_Iic_poissonOrderMedianRate hk ν)

/-- At $\nu = 0$, the threshold-rate equation reduces to $\frac{1}{2}e^{k\lambda} = 1$, with
exact solution $\lambda_{0,*} = (\ln 2) / k$. -/
theorem median_rate_zero {k : ℕ} (hk : 1 ≤ k) :
    Real.exp ((k : ℝ) * (poissonOrderMedianRate k 0 : ℝ)) / 2 = 1 ∧
      (poissonOrderMedianRate k 0 : ℝ) = Real.log 2 / (k : ℝ) := by
  refine ⟨?_, coe_poissonOrderMedianRate_zero hk⟩
  simpa using median_rate_equation hk (Nat.zero_le k)

/-! ### Boundary case $\nu = k + 1$ illustrating subtraction terms for $\nu > k$ -/

/-- Remark (Section 3, lines 280–283): at $\nu = k + 1$, the first inclusion-exclusion
subtraction term ($i = 1$) from Kostadinova–Minkova's formula enters $p_{k+1}$, modifying
`eq:eq_median_1k` by subtracting $r$. -/
theorem median_rate_equation_succ_k {k : ℕ} (hk : 1 ≤ k) (r : ℝ≥0) :
    (poissonOrderMeasure k r).real (Set.Iic (k + 1)) = 1 / 2 ↔
      Real.exp ((k : ℝ) * (r : ℝ)) / 2 =
        (∑ j ∈ Finset.range (k + 2),
          (Nat.choose (k + 1) j : ℝ) * (r : ℝ) ^ j / (j.factorial : ℝ)) - (r : ℝ) := by
  have hIic_succ :
      (poissonOrderMeasure k r).real (Set.Iic (k + 1)) =
        (poissonOrderMeasure k r).real (Set.Iic k) + (poissonOrderMeasure k r).real {k + 1} := by
    have hs1 : (Set.Iic (k + 1) : Set ℕ) = ((Finset.range (k + 2) : Finset ℕ) : Set ℕ) := by
      ext s; simp only [Set.mem_Iic, Finset.coe_range, Set.mem_Iio]; omega
    have hs0 : (Set.Iic k : Set ℕ) = ((Finset.range (k + 1) : Finset ℕ) : Set ℕ) := by
      ext s; simp only [Set.mem_Iic, Finset.coe_range, Set.mem_Iio]; omega
    rw [hs1, hs0, ← sum_measureReal_singleton, ← sum_measureReal_singleton, Finset.sum_range_succ]
  have hpk1 :
      (poissonOrderMeasure k r).real {k + 1} =
        Real.exp (-(k : ℝ) * (r : ℝ)) *
          ((∑ j ∈ Finset.Icc 1 (k + 1),
              (Nat.choose k (j - 1) : ℝ) * (r : ℝ) ^ j / (j.factorial : ℝ)) - (r : ℝ)) := by
    have hmul := kostadinova_minkova_pmf_gt_k hk r
      (ℓ := 1) (m := 0) (n := k + 1) le_rfl (Nat.zero_le k) (by ring)
    rw [hmul]
    congr 2
    simp
  have hsum_k :
      (∑ j ∈ Finset.range (k + 1),
          (Nat.choose k j : ℝ) * (r : ℝ) ^ j / (j.factorial : ℝ)) +
        ∑ j ∈ Finset.Icc 1 (k + 1),
          (Nat.choose k (j - 1) : ℝ) * (r : ℝ) ^ j / (j.factorial : ℝ) =
      ∑ j ∈ Finset.range (k + 2),
        (Nat.choose (k + 1) j : ℝ) * (r : ℝ) ^ j / (j.factorial : ℝ) := by
    have hsplit : Finset.range (k + 2) = insert (0 : ℕ) (Finset.Icc 1 (k + 1)) := by
      ext s; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]; omega
    have hsplit0 : Finset.range (k + 1) = insert (0 : ℕ) (Finset.Icc 1 k) := by
      ext s; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]; omega
    rw [hsplit, Finset.sum_insert (by simp), hsplit0, Finset.sum_insert (by simp)]
    simp only [Nat.choose_zero_right, Nat.cast_one, pow_zero, mul_one, Nat.factorial_zero, div_one]
    have htop :
        ∑ j ∈ Finset.Icc 1 (k + 1),
            (Nat.choose k (j - 1) : ℝ) * (r : ℝ) ^ j / (j.factorial : ℝ) =
          (∑ j ∈ Finset.Icc 1 k,
              (Nat.choose k (j - 1) : ℝ) * (r : ℝ) ^ j / (j.factorial : ℝ)) +
            (Nat.choose k k : ℝ) * (r : ℝ) ^ (k + 1) / ((k + 1).factorial : ℝ) := by
      rw [Finset.sum_Icc_succ_top (Nat.le_add_left 1 k), Nat.add_sub_cancel]
    have htop2 :
        ∑ j ∈ Finset.Icc 1 (k + 1),
            (Nat.choose (k + 1) j : ℝ) * (r : ℝ) ^ j / (j.factorial : ℝ) =
          (∑ j ∈ Finset.Icc 1 k,
              (Nat.choose (k + 1) j : ℝ) * (r : ℝ) ^ j / (j.factorial : ℝ)) +
            (Nat.choose (k + 1) (k + 1) : ℝ) * (r : ℝ) ^ (k + 1) / ((k + 1).factorial : ℝ) := by
      rw [Finset.sum_Icc_succ_top (Nat.le_add_left 1 k)]
    rw [htop, htop2]
    simp only [Nat.choose_self, Nat.cast_one]
    have hmid :
        (∑ j ∈ Finset.Icc 1 k, (Nat.choose k j : ℝ) * (r : ℝ) ^ j / (j.factorial : ℝ)) +
          ∑ j ∈ Finset.Icc 1 k,
            (Nat.choose k (j - 1) : ℝ) * (r : ℝ) ^ j / (j.factorial : ℝ) =
        ∑ j ∈ Finset.Icc 1 k,
          (Nat.choose (k + 1) j : ℝ) * (r : ℝ) ^ j / (j.factorial : ℝ) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      have hj1 : 1 ≤ j := (Finset.mem_Icc.mp hj).1
      have hj_eq : j - 1 + 1 = j := by omega
      have hpascal : Nat.choose k (j - 1) + Nat.choose k j = Nat.choose (k + 1) j := by
        simpa only [hj_eq] using (Nat.choose_succ_succ' k (j - 1)).symm
      calc
        (Nat.choose k j : ℝ) * (r : ℝ) ^ j / (j.factorial : ℝ) +
            (Nat.choose k (j - 1) : ℝ) * (r : ℝ) ^ j / (j.factorial : ℝ)
            = ((Nat.choose k (j - 1) + Nat.choose k j : ℕ) : ℝ) *
                (r : ℝ) ^ j / (j.factorial : ℝ) := by
              push_cast; ring
        _ = (Nat.choose (k + 1) j : ℝ) * (r : ℝ) ^ j / (j.factorial : ℝ) := by rw [hpascal]
    linarith [hmid]
  rw [hIic_succ, poissonOrderMeasure_real_Iic_of_le hk r le_rfl, hpk1, ← mul_add]
  have hexp_pos : 0 < Real.exp ((k : ℝ) * (r : ℝ)) := Real.exp_pos _
  have hneg : Real.exp (-(k : ℝ) * (r : ℝ)) = (Real.exp ((k : ℝ) * (r : ℝ)))⁻¹ := by
    rw [← Real.exp_neg]; ring_nf
  rw [hneg]
  constructor
  · intro h
    calc
      Real.exp ((k : ℝ) * (r : ℝ)) / 2
          = Real.exp ((k : ℝ) * (r : ℝ)) * (1 / 2) := by ring
      _ = Real.exp ((k : ℝ) * (r : ℝ)) *
            ((Real.exp ((k : ℝ) * (r : ℝ)))⁻¹ *
              ((∑ j ∈ Finset.range (k + 1),
                  (Nat.choose k j : ℝ) * (r : ℝ) ^ j / (j.factorial : ℝ)) +
                ((∑ j ∈ Finset.Icc 1 (k + 1),
                    (Nat.choose k (j - 1) : ℝ) * (r : ℝ) ^ j / (j.factorial : ℝ)) - (r : ℝ)))) := by
            rw [h]
      _ = (∑ j ∈ Finset.range (k + 2),
              (Nat.choose (k + 1) j : ℝ) * (r : ℝ) ^ j / (j.factorial : ℝ)) - (r : ℝ) := by
            rw [← mul_assoc, mul_inv_cancel₀ hexp_pos.ne', one_mul]
            linarith [hsum_k]
  · intro h
    have hcomb :
        (∑ j ∈ Finset.range (k + 1),
            (Nat.choose k j : ℝ) * (r : ℝ) ^ j / (j.factorial : ℝ)) +
          ((∑ j ∈ Finset.Icc 1 (k + 1),
              (Nat.choose k (j - 1) : ℝ) * (r : ℝ) ^ j / (j.factorial : ℝ)) - (r : ℝ)) =
        Real.exp ((k : ℝ) * (r : ℝ)) / 2 := by
      linarith [hsum_k, h]
    rw [hcomb]
    calc
      (Real.exp ((k : ℝ) * (r : ℝ)))⁻¹ * (Real.exp ((k : ℝ) * (r : ℝ)) / 2)
          = ((Real.exp ((k : ℝ) * (r : ℝ)))⁻¹ * Real.exp ((k : ℝ) * (r : ℝ))) / 2 := by ring
      _ = 1 / 2 := by rw [inv_mul_cancel₀ hexp_pos.ne']

/-! ### Case $\nu = 1$: exact Lambert $W_{-1}$ solution and iterative bounds -/

/-- Equation for $\nu = 1$ (`CC23_10.tex:288`): for $1 \le k$,
$\frac{1}{2}e^{k\lambda_{1,*}} = 1 + \lambda_{1,*}$. -/
theorem median_rate_equation_one {k : ℕ} (hk : 1 ≤ k) :
    Real.exp ((k : ℝ) * (poissonOrderMedianRate k 1 : ℝ)) / 2 =
      1 + (poissonOrderMedianRate k 1 : ℝ) := by
  have h := median_rate_equation hk hk
  have hrange : Finset.range 2 = {0, 1} := by decide
  rw [hrange, Finset.sum_pair (by decide)] at h
  simpa using h

/-- Logarithmic fixed-point equation for $\nu = 1$ (`CC23_10.tex:295`, `299`):
$k\lambda_{1,*} = \ln 2 + \ln(1 + \lambda_{1,*})$, and for $k \ge 2$,
$\lambda_{1,*} = \frac{\ln 2}{k - 1} + \frac{\ln(1 + \lambda_{1,*}) - \lambda_{1,*}}{k - 1}$. -/
theorem median_rate_one_log_equation {k : ℕ} (hk : 1 ≤ k) :
    (k : ℝ) * (poissonOrderMedianRate k 1 : ℝ) =
      Real.log 2 + Real.log (1 + (poissonOrderMedianRate k 1 : ℝ)) := by
  have heq := median_rate_equation_one hk
  have hpos : 0 < 1 + (poissonOrderMedianRate k 1 : ℝ) := by
    linarith [(poissonOrderMedianRate k 1).coe_nonneg]
  have hexp : Real.exp ((k : ℝ) * (poissonOrderMedianRate k 1 : ℝ)) =
      2 * (1 + (poissonOrderMedianRate k 1 : ℝ)) := by linarith
  have hlog := congrArg Real.log hexp
  rw [Real.log_exp, Real.log_mul two_ne_zero hpos.ne'] at hlog
  exact hlog

/-- Exact lower-branch Lambert $W$ solution for $\nu = 1$ (`CC23_10.tex:290`): for every $k \ge 1$,
$\lambda_{1,*} = -1 - \frac{1}{k} W_{-1}\!\left(-\frac{k e^{-k}}{2}\right)$. -/
theorem median_rate_one_eq_lambertWNeg {k : ℕ} (hk : 1 ≤ k) :
    (poissonOrderMedianRate k 1 : ℝ) =
      -1 - Real.lambertWNeg (-((k : ℝ) * Real.exp (-(k : ℝ)) / 2)) / (k : ℝ) := by
  let r : ℝ := (poissonOrderMedianRate k 1 : ℝ)
  have hr_pos : 0 < r := NNReal.coe_pos.mpr (poissonOrderMedianRate_pos hk 1)
  have hk_ge1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have hk_ne : (k : ℝ) ≠ 0 := by linarith
  have heq : Real.exp ((k : ℝ) * r) = 2 * (1 + r) := by
    linarith [median_rate_equation_one hk]
  have h1r_ne : 1 + r ≠ 0 := by linarith
  let w : ℝ := -(k : ℝ) * (1 + r)
  have hw_le : w ≤ -1 := by
    dsimp [w]
    nlinarith
  have hw_exp : w * Real.exp w = -((k : ℝ) * Real.exp (-(k : ℝ)) / 2) := by
    have hexp_w : Real.exp w = Real.exp (-(k : ℝ)) * (Real.exp ((k : ℝ) * r))⁻¹ := by
      have hw_split : w = -(k : ℝ) + -((k : ℝ) * r) := by dsimp [w]; ring
      rw [hw_split, Real.exp_add, Real.exp_neg, Real.exp_neg]
    dsimp [w]
    rw [hexp_w, heq]
    field_simp [h1r_ne]
  have hlam := Real.lambertWNeg_mul_exp_self hw_le
  rw [hw_exp] at hlam
  dsimp [w] at hlam
  field_simp [hk_ne]
  linarith

/-- First-order iterative bounds for $\lambda_{1,*}$ (`CC23_10.tex:303`, `315`): for every
$k \ge 2$, $\frac{\ln 2}{k} < \lambda_{1,*} < \frac{\ln 2}{k - 1}$. -/
theorem median_rate_one_first_approx_bounds {k : ℕ} (hk : 2 ≤ k) :
    Real.log 2 / (k : ℝ) < (poissonOrderMedianRate k 1 : ℝ) ∧
      (poissonOrderMedianRate k 1 : ℝ) < Real.log 2 / ((k : ℝ) - 1) := by
  have hk1 : 1 ≤ k := by omega
  have hmono : poissonOrderMedianRate k 0 < poissonOrderMedianRate k 1 :=
    strictMono_poissonOrderMedianRate hk1 Nat.zero_lt_one
  have hlo : Real.log 2 / (k : ℝ) < (poissonOrderMedianRate k 1 : ℝ) := by
    rw [← coe_poissonOrderMedianRate_zero hk1]
    exact NNReal.coe_lt_coe.mpr hmono
  let x : ℝ := (poissonOrderMedianRate k 1 : ℝ)
  have hx_pos : 0 < x := NNReal.coe_pos.mpr (poissonOrderMedianRate_pos hk1 1)
  have hlog_eq : (k : ℝ) * x = Real.log 2 + Real.log (1 + x) := median_rate_one_log_equation hk1
  have hlog_lt : Real.log (1 + x) < x := log_one_add_lt_self hx_pos
  have hk_gt1 : (1 : ℝ) < (k : ℝ) := by exact_mod_cast hk
  have hhi : x < Real.log 2 / ((k : ℝ) - 1) := by
    rw [lt_div_iff₀ (by linarith)]
    linarith
  exact ⟨hlo, hhi⟩

/-- Second-order iterative lower bound for $\lambda_{1,*}$ (`CC23_10.tex:307`): for every $k \ge 2$,
$\frac{\ln 2}{k - 1} - \frac{(\ln 2)^2}{2(k - 1)^3} < \lambda_{1,*}$. -/
theorem median_rate_one_second_approx_bounds {k : ℕ} (hk : 2 ≤ k) :
    Real.log 2 / ((k : ℝ) - 1) - (Real.log 2) ^ 2 / (2 * ((k : ℝ) - 1) ^ 3) <
      (poissonOrderMedianRate k 1 : ℝ) := by
  have hk1 : 1 ≤ k := by omega
  let x : ℝ := (poissonOrderMedianRate k 1 : ℝ)
  have hx_pos : 0 < x := NNReal.coe_pos.mpr (poissonOrderMedianRate_pos hk1 1)
  have hx_hi : x < Real.log 2 / ((k : ℝ) - 1) := (median_rate_one_first_approx_bounds hk).2
  have hk_gt1 : (1 : ℝ) < (k : ℝ) := by exact_mod_cast hk
  have hkm1_pos : (0 : ℝ) < (k : ℝ) - 1 := by linarith
  have hlog_eq : (k : ℝ) * x = Real.log 2 + Real.log (1 + x) := median_rate_one_log_equation hk1
  have hlog_gt : x - x ^ 2 / 2 < Real.log (1 + x) := log_one_add_gt_sub_sq_div_two hx_pos
  have hsq_lt : x ^ 2 < (Real.log 2 / ((k : ℝ) - 1)) ^ 2 := by nlinarith
  have hmul_gt : Real.log 2 - (Real.log 2) ^ 2 / (2 * ((k : ℝ) - 1) ^ 2) <
      ((k : ℝ) - 1) * x := by
    have h1 : Real.log 2 - x ^ 2 / 2 < ((k : ℝ) - 1) * x := by linarith
    have h2 : (Real.log 2 / ((k : ℝ) - 1)) ^ 2 / 2 =
        (Real.log 2) ^ 2 / (2 * ((k : ℝ) - 1) ^ 2) := by
      field_simp [hkm1_pos.ne']
    linarith
  have h3 : (Real.log 2 / ((k : ℝ) - 1) - (Real.log 2) ^ 2 / (2 * ((k : ℝ) - 1) ^ 3)) *
      ((k : ℝ) - 1) = Real.log 2 - (Real.log 2) ^ 2 / (2 * ((k : ℝ) - 1) ^ 2) := by
    field_simp [hkm1_pos.ne']
  have h4 : (Real.log 2 / ((k : ℝ) - 1) - (Real.log 2) ^ 2 / (2 * ((k : ℝ) - 1) ^ 3)) *
      ((k : ℝ) - 1) < x * ((k : ℝ) - 1) := by
    rw [h3, mul_comm x]
    exact hmul_gt
  exact (mul_lt_mul_iff_of_pos_right hkm1_pos).mp h4

/-! ### Monotonicity in $\nu$, upper bound $(\ln 2)/(k - \nu)$, and large-$k$ asymptotic -/

/-- Remark (`CC23_10.tex:324`): for fixed order $k \ge 1$, the threshold rate $\lambda_{\nu,*}$
increases strictly with $\nu$. -/
theorem median_rate_strictMono_in_nu {k : ℕ} (hk : 1 ≤ k) :
    StrictMono (poissonOrderMedianRate k) :=
  strictMono_poissonOrderMedianRate hk

/-- Remark (`CC23_10.tex:321`): for every $0 \le \nu < k$, the median threshold rate satisfies
$\frac{\ln 2}{k} \le \lambda_{\nu,*} \le \frac{\ln 2}{k - \nu}$. -/
theorem median_rate_le_log_two_div_sub {k ν : ℕ} (hνk : ν < k) :
    Real.log 2 / (k : ℝ) ≤ (poissonOrderMedianRate k ν : ℝ) ∧
      (poissonOrderMedianRate k ν : ℝ) ≤ Real.log 2 / ((k : ℝ) - (ν : ℝ)) := by
  have hk1 : 1 ≤ k := by omega
  have hlo : Real.log 2 / (k : ℝ) ≤ (poissonOrderMedianRate k ν : ℝ) := by
    rw [← coe_poissonOrderMedianRate_zero hk1]
    exact NNReal.coe_le_coe.mpr ((strictMono_poissonOrderMedianRate hk1).monotone (Nat.zero_le ν))
  let r : ℝ := (poissonOrderMedianRate k ν : ℝ)
  have hr_nn : 0 ≤ r := (poissonOrderMedianRate k ν).coe_nonneg
  have heq := median_rate_equation hk1 hνk.le
  have hpoly_le :
      (∑ j ∈ Finset.range (ν + 1),
          (Nat.choose ν j : ℝ) * r ^ j / (j.factorial : ℝ)) ≤ Real.exp ((ν : ℝ) * r) := by
    have hterm :
        (∑ j ∈ Finset.range (ν + 1),
            (Nat.choose ν j : ℝ) * r ^ j / (j.factorial : ℝ)) ≤
          ∑ j ∈ Finset.range (ν + 1), ((ν : ℝ) * r) ^ j / (j.factorial : ℝ) := by
      refine Finset.sum_le_sum fun j _ ↦ ?_
      have hc : (Nat.choose ν j : ℝ) ≤ (ν : ℝ) ^ j := by exact_mod_cast choose_le_pow_self ν j
      rw [mul_pow]
      exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hc (pow_nonneg hr_nn j))
        (Nat.cast_nonneg _)
    exact hterm.trans (Real.sum_le_exp_of_nonneg (mul_nonneg (Nat.cast_nonneg ν) hr_nn) (ν + 1))
  have hexp_le : Real.exp ((k : ℝ) * r) ≤ 2 * Real.exp ((ν : ℝ) * r) := by linarith
  have hexp_diff : Real.exp (((k : ℝ) - (ν : ℝ)) * r) ≤ 2 := by
    have hmul_pos : 0 < Real.exp ((ν : ℝ) * r) := Real.exp_pos _
    rw [sub_mul, Real.exp_sub, div_le_iff₀ hmul_pos]
    exact hexp_le
  have hlin_le : ((k : ℝ) - (ν : ℝ)) * r ≤ Real.log 2 := by
    rw [← Real.log_exp (((k : ℝ) - (ν : ℝ)) * r)]
    exact Real.log_le_log (Real.exp_pos _) hexp_diff
  have hsub_pos : (0 : ℝ) < (k : ℝ) - (ν : ℝ) := by
    have : (ν : ℝ) < (k : ℝ) := Nat.cast_lt.mpr hνk
    linarith
  refine ⟨hlo, ?_⟩
  change r ≤ Real.log 2 / ((k : ℝ) - (ν : ℝ))
  exact (le_div_iff₀ hsub_pos).mpr (by linarith)

/-- Asymptotic justification of $\lambda_{\nu,*} \simeq \frac{\ln 2}{k - \nu}$ for fixed $\nu$ as
$k \to \infty$ (`CC23_10.tex:321`): $\lim_{k \to \infty} (k - \nu)\lambda_{\nu,*} = \ln 2$. -/
theorem tendsto_sub_mul_median_rate (ν : ℕ) :
    Filter.Tendsto (fun k : ℕ ↦ ((k : ℝ) - (ν : ℝ)) * (poissonOrderMedianRate k ν : ℝ))
      Filter.atTop (nhds (Real.log 2)) := by
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le'
    (g := fun k : ℕ ↦ ((k : ℝ) - (ν : ℝ)) / (k : ℝ) * Real.log 2)
    (h := fun _ : ℕ ↦ Real.log 2) ?_ tendsto_const_nhds ?_ ?_
  · have hdiv : Filter.Tendsto (fun k : ℕ ↦ 1 - (ν : ℝ) / (k : ℝ)) Filter.atTop (nhds 1) := by
      simpa using tendsto_const_nhds.sub
        (tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop (R := ℝ)))
    have hcongr : (fun k : ℕ ↦ 1 - (ν : ℝ) / (k : ℝ)) =ᶠ[Filter.atTop]
        fun k : ℕ ↦ ((k : ℝ) - (ν : ℝ)) / (k : ℝ) := by
      refine eventually_atTop.mpr ⟨1, fun k hk ↦ ?_⟩
      have hk0 : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      field_simp [hk0]
    simpa using (hdiv.congr' hcongr).mul_const (Real.log 2)
  · refine eventually_atTop.mpr ⟨ν + 1, fun k hk ↦ ?_⟩
    have hνk : ν < k := by omega
    have hsub_nn : (0 : ℝ) ≤ (k : ℝ) - (ν : ℝ) := by
      have : (ν : ℝ) ≤ (k : ℝ) := Nat.cast_le.mpr hνk.le
      linarith
    calc
      ((k : ℝ) - (ν : ℝ)) / (k : ℝ) * Real.log 2
          = ((k : ℝ) - (ν : ℝ)) * (Real.log 2 / (k : ℝ)) := by ring
      _ ≤ ((k : ℝ) - (ν : ℝ)) * (poissonOrderMedianRate k ν : ℝ) :=
          mul_le_mul_of_nonneg_left (median_rate_le_log_two_div_sub hνk).1 hsub_nn
  · refine eventually_atTop.mpr ⟨ν + 1, fun k hk ↦ ?_⟩
    have hνk : ν < k := by omega
    have hsub_pos : (0 : ℝ) < (k : ℝ) - (ν : ℝ) := by
      have : (ν : ℝ) < (k : ℝ) := Nat.cast_lt.mpr hνk
      linarith
    calc
      ((k : ℝ) - (ν : ℝ)) * (poissonOrderMedianRate k ν : ℝ)
          ≤ ((k : ℝ) - (ν : ℝ)) * (Real.log 2 / ((k : ℝ) - (ν : ℝ))) :=
            mul_le_mul_of_nonneg_left (median_rate_le_log_two_div_sub hνk).2 hsub_pos.le
      _ = Real.log 2 := mul_div_cancel₀ _ hsub_pos.ne'

end Papers.arxiv_2310_14537
