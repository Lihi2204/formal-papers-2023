module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Piet Groeneboom and Geurt Jongbloed, "Confidence intervals in monotone regression",
arXiv:2303.17988 (v1), https://arxiv.org/abs/2303.17988. Original paper copyright (c) 2023
the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4;
no endorsement by the original authors is implied. See README.md. -/

public import Mathlib.Data.Fin.Tuple.Sort
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.MeasureTheory.Measure.Typeclasses.NullSingletonClass
public import Mathlib.Probability.Independence.Basic
public import Mathlib.Probability.Moments.SubGaussian

import PaperLib.Probability.Independence.BorelCantelli
import PaperLib.Statistics.HighDimensional.SubgaussianProcess
import PaperLib.Statistics.Nonparametric.EmpiricalCdf
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.MeasureTheory.OuterMeasure.BorelCantelli

/-!
# Deterministic Abel-Summation, Sub-Gaussian Maximal, and Empirical-Process Bounds

This module provides deterministic Abel-summation (summation-by-parts) bounds, empirical-process
integration bounds for bounded monotone functions weighted by Lipschitz test functions, finite
sub-Gaussian maximal inequalities for partial sums and block averages, almost-sure Kolmogorov–
Smirnov convergence rates, order-statistic spacing bounds, and almost-sure injectivity of
independent atomless samples. These probabilistic and analytic primitives support the asymptotic
normality, bootstrap consistency, and second-derivative bias analysis of the smoothed least squares
estimator in monotone regression.

## Main declarations

- `Papers.arxiv_2303_17988.discreteTV`: discrete total variation of a finite vector.
- `Papers.arxiv_2303_17988.abs_sum_mul_le_abel`: exact Abel-summation bound for
  weighted finite sums in terms of endpoint value, discrete total variation, and maximal prefix sum.
- `Papers.arxiv_2303_17988.discreteTV_comp_monotone`,
  `Papers.arxiv_2303_17988.discreteTV_sub_le`: total variation under monotone
  reparametrization of a Lipschitz function and subadditivity under differences.
- `Papers.arxiv_2303_17988.abs_emp_sub_integral_monotone_le`: deterministic
  empirical-minus-population integral bound for a bounded monotone function weighted by a
  compactly supported Lipschitz test function against a density with bounded CDF discrepancy.
- `Papers.arxiv_2303_17988.measureReal_sup_abs_sum_ge_le_of_hasSubgaussianMGF`:
  maximal tail bound for prefix sums of independent sub-Gaussian random variables.
- `Papers.arxiv_2303_17988.measureReal_exists_prefix_blockAvg_ge_le`,
  `Papers.arxiv_2303_17988.measureReal_exists_suffix_blockAvg_le_neg_le`,
  `Papers.arxiv_2303_17988.measureReal_sup_blockAvg_ge_le_of_hasSubgaussianMGF`:
  maximal sub-Gaussian block-average tail bounds for isotonic regression rate arguments.
- `Papers.arxiv_2303_17988.eventually_kolmogorovSmirnov_le_ae`: almost-sure
  $O(n^{-\alpha})$ Kolmogorov–Smirnov empirical CDF convergence rate for every $\alpha < 1/2$.
- `Papers.arxiv_2303_17988.eventually_max_abs_subgaussian_le_ae`: almost-sure
  $\sqrt{6 c \log n}$ maximal growth bound for identically distributed sub-Gaussian sequences.
- `Papers.arxiv_2303_17988.order_stat_gap_le`,
  `Papers.arxiv_2303_17988.card_mem_Ioc_le_of_cdf_dist`,
  `Papers.arxiv_2303_17988.le_card_mem_Ioc_of_cdf_dist`: deterministic order-statistic
  spacing and interval-count bounds from empirical CDF discrepancy.
- `Papers.arxiv_2303_17988.ae_injective_of_nullSingletonClass`: almost-sure
  injectivity of finite prefixes of independent samples with atomless marginal laws.

## Source correspondence

Supports the empirical-process and isotonic-regression rate steps in
`SLSE.tex` (arXiv:2303.17988v1):
- Appendix proof of `\label{th:limit_SLSE}`: monotone-function empirical-process remainder,
  sub-Gaussian block-average rates, and weighted noise maximal bounds.
- Appendix proof of `\label{th:bootstrap_SLSE}`: almost-sure Kolmogorov–Smirnov rate, maximal
  sub-Gaussian residual envelope, and conditional sub-Gaussian maximal bounds.
- Appendix proof of `\label{lemma:bias_term}`: empirical-process and maximal noise bounds for the
  second-derivative estimator.

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

open Filter Finset MeasureTheory Real Set
open scoped ENNReal NNReal ProbabilityTheory Topology

namespace Papers.arxiv_2303_17988

open ProbabilityTheory

/-! ### 1. Deterministic Abel Summation and Discrete Total Variation -/

section AbelSummation

/-- Discrete total variation $\sum_{k=0}^{m-2} |w_{k+1} - w_k|$ of a real vector
$w : \mathrm{Fin}\,m \to \mathbb{R}$. -/
def discreteTV {m : ℕ} (w : Fin m → ℝ) : ℝ :=
  ∑ k : Fin (m - 1), |w ⟨k.val + 1, by omega⟩ - w ⟨k.val, by omega⟩|

/-- Unfolding identity for `discreteTV`. -/
lemma discreteTV_def {m : ℕ} (w : Fin m → ℝ) :
    discreteTV w = ∑ k : Fin (m - 1), |w ⟨k.val + 1, by omega⟩ - w ⟨k.val, by omega⟩| :=
  rfl

/-- Discrete total variation is always nonnegative. -/
lemma discreteTV_nonneg {m : ℕ} (w : Fin m → ℝ) : 0 ≤ discreteTV w := by
  rw [discreteTV_def]
  exact Finset.sum_nonneg fun _ _ ↦ abs_nonneg _

/-- Discrete total variation of a constant vector is zero. -/
@[simp]
lemma discreteTV_const {m : ℕ} (c : ℝ) : discreteTV (fun _ : Fin m ↦ c) = 0 := by
  simp [discreteTV_def]

/-- Discrete total variation of a vector of length at most $1$ is zero. -/
lemma discreteTV_of_le_one {m : ℕ} (hm : m ≤ 1) (w : Fin m → ℝ) : discreteTV w = 0 := by
  have hm0 : m - 1 = 0 := by omega
  rw [discreteTV_def]
  exact Finset.sum_eq_zero fun k _ ↦ (Nat.not_lt_zero k.val (hm0 ▸ k.isLt)).elim

/-- Discrete total variation is subadditive under pointwise differences. -/
theorem discreteTV_sub_le {m : ℕ} (u v : Fin m → ℝ) :
    discreteTV (fun j ↦ u j - v j) ≤ discreteTV u + discreteTV v := by
  rw [discreteTV_def, discreteTV_def, discreteTV_def, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun k _ ↦ ?_
  have hrew : (u ⟨k.val + 1, by omega⟩ - v ⟨k.val + 1, by omega⟩) -
      (u ⟨k.val, by omega⟩ - v ⟨k.val, by omega⟩) =
      (u ⟨k.val + 1, by omega⟩ - u ⟨k.val, by omega⟩) -
      (v ⟨k.val + 1, by omega⟩ - v ⟨k.val, by omega⟩) := by ring
  rw [hrew]
  exact abs_sub _ _

/-- Telescoping sum of successive differences over `Fin r`. -/
private lemma sum_fin_sub_succ {r : ℕ} (h : ℕ → ℝ) :
    ∑ k : Fin r, (h (k.val + 1) - h k.val) = h r - h 0 := by
  rw [Fin.sum_univ_eq_sum_range (fun k ↦ h (k + 1) - h k)]
  induction r with
  | zero => simp
  | succ r ih => rw [Finset.sum_range_succ, ih]; ring

/-- Discrete total variation of a monotone vector $s : \mathrm{Fin}\,m \to [a, b]$ composed with
an $L$-Lipschitz function $\varphi$ on $[a, b]$ is at most $L (b - a)$. -/
theorem discreteTV_comp_monotone {m : ℕ} {a b L : ℝ} (hab : a ≤ b) (hL : 0 ≤ L)
    {s : Fin m → ℝ} (hs_mono : Monotone s) (hs_mem : ∀ j, s j ∈ Set.Icc a b)
    {φ : ℝ → ℝ} (hφ : ∀ x ∈ Set.Icc a b, ∀ y ∈ Set.Icc a b, |φ x - φ y| ≤ L * |x - y|) :
    discreteTV (φ ∘ s) ≤ L * (b - a) := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · rw [discreteTV_of_le_one (by omega)]
    exact mul_nonneg hL (sub_nonneg.mpr hab)
  · let sExt : ℕ → ℝ := fun k ↦ if hk : k < m then s ⟨k, hk⟩ else 0
    have hsExt : ∀ k (hk : k < m), sExt k = s ⟨k, hk⟩ := fun k hk ↦ dite_eq_left hk
    rw [discreteTV_def]
    calc
      ∑ k : Fin (m - 1), |(φ ∘ s) ⟨k.val + 1, by omega⟩ - (φ ∘ s) ⟨k.val, by omega⟩|
        ≤ ∑ k : Fin (m - 1), L * (sExt (k.val + 1) - sExt k.val) := by
          refine Finset.sum_le_sum fun k _ ↦ ?_
          rw [hsExt (k.val + 1) (by omega), hsExt k.val (by omega)]
          have hle : s ⟨k.val, by omega⟩ ≤ s ⟨k.val + 1, by omega⟩ :=
            hs_mono (Fin.mk_le_mk.mpr (Nat.le_succ _))
          have hlip := hφ _ (hs_mem ⟨k.val + 1, by omega⟩) _ (hs_mem ⟨k.val, by omega⟩)
          rwa [abs_of_nonneg (sub_nonneg.mpr hle)] at hlip
      _ = L * ∑ k : Fin (m - 1), (sExt (k.val + 1) - sExt k.val) := by rw [← Finset.mul_sum]
      _ = L * (s ⟨m - 1, by omega⟩ - s ⟨0, hm⟩) := by
          rw [sum_fin_sub_succ sExt, hsExt (m - 1) (by omega), hsExt 0 hm]
      _ ≤ L * (b - a) := by
          have h1 := (hs_mem ⟨m - 1, by omega⟩).2
          have h0 := (hs_mem ⟨0, hm⟩).1
          exact mul_le_mul_of_nonneg_left (by linarith) hL

/-- General Abel summation identity for increment sums $\sum_{k=0}^{N-1} c_k (d_{k+1} - d_k)$
with $d_0 = 0$. -/
private lemma sum_mul_sub_eq_abel_d0 {N : ℕ} (hN : 0 < N) (c : Fin N → ℝ) (d : ℕ → ℝ)
    (hd0 : d 0 = 0) :
    ∑ k : Fin N, c k * (d (k.val + 1) - d k.val) =
      c ⟨N - 1, by omega⟩ * d N -
        ∑ k : Fin (N - 1),
          (c ⟨k.val + 1, by omega⟩ - c ⟨k.val, by omega⟩) * d (k.val + 1) := by
  let cExt : ℕ → ℝ := fun k ↦ if hk : k < N then c ⟨k, hk⟩ else 0
  have hcExt : ∀ k (hk : k < N), cExt k = c ⟨k, hk⟩ := fun k hk ↦ dite_eq_left hk
  have hind : ∀ r : ℕ, r < N →
      ∑ k ∈ Finset.range (r + 1), cExt k * (d (k + 1) - d k) =
      cExt r * d (r + 1) - ∑ k ∈ Finset.range r, (cExt (k + 1) - cExt k) * d (k + 1) := by
    intro r
    induction r with
    | zero => intro _; simp [hd0]
    | succ r ih =>
      intro hr
      rw [Finset.sum_range_succ, ih (by omega), Finset.sum_range_succ]
      ring
  have hlhs : ∑ k : Fin N, c k * (d (k.val + 1) - d k.val) =
      ∑ k ∈ Finset.range N, cExt k * (d (k + 1) - d k) := by
    rw [← Fin.sum_univ_eq_sum_range (fun k ↦ cExt k * (d (k + 1) - d k))]
    exact Finset.sum_congr rfl fun k _ ↦ by rw [hcExt k.val k.isLt]
  have hrhs : ∑ k : Fin (N - 1), (c ⟨k.val + 1, by omega⟩ - c ⟨k.val, by omega⟩) * d (k.val + 1) =
      ∑ k ∈ Finset.range (N - 1), (cExt (k + 1) - cExt k) * d (k + 1) := by
    rw [← Fin.sum_univ_eq_sum_range (fun k ↦ (cExt (k + 1) - cExt k) * d (k + 1))]
    exact Finset.sum_congr rfl fun k _ ↦ by
      rw [hcExt (k.val + 1) (by omega), hcExt k.val (by omega)]
  rw [hlhs, hrhs]
  have hmain := hind (N - 1) (by omega)
  have hN1 : N - 1 + 1 = N := by omega
  rwa [hN1, hcExt (N - 1) (by omega)] at hmain

/-- General Abel summation identity for increment sums when $c_0 = 0$. -/
private lemma sum_mul_sub_eq_abel_c0 {N : ℕ} (hN : 0 < N) (c : Fin N → ℝ) (d : ℕ → ℝ)
    (hc0 : c ⟨0, hN⟩ = 0) :
    ∑ k : Fin N, c k * (d (k.val + 1) - d k.val) =
      c ⟨N - 1, by omega⟩ * d N -
        ∑ k : Fin (N - 1),
          (c ⟨k.val + 1, by omega⟩ - c ⟨k.val, by omega⟩) * d (k.val + 1) := by
  have hshift := sum_mul_sub_eq_abel_d0 hN c (fun k ↦ d k - d 0) (sub_self _)
  have hlhs : ∀ k : Fin N, c k * ((d (k.val + 1) - d 0) - (d k.val - d 0)) =
      c k * (d (k.val + 1) - d k.val) := fun _ ↦ by ring
  simp_rw [hlhs] at hshift
  rw [hshift]
  have htel : ∑ k : Fin (N - 1), (c ⟨k.val + 1, by omega⟩ - c ⟨k.val, by omega⟩) =
      c ⟨N - 1, by omega⟩ - c ⟨0, hN⟩ := by
    let cExt : ℕ → ℝ := fun k ↦ if hk : k < N then c ⟨k, hk⟩ else 0
    have hcExt : ∀ k (hk : k < N), cExt k = c ⟨k, hk⟩ := fun k hk ↦ dite_eq_left hk
    have hcongr : ∑ k : Fin (N - 1), (c ⟨k.val + 1, by omega⟩ - c ⟨k.val, by omega⟩) =
        ∑ k : Fin (N - 1), (cExt (k.val + 1) - cExt k.val) :=
      Finset.sum_congr rfl fun k _ ↦ by rw [hcExt _ (by omega), hcExt _ (by omega)]
    rw [hcongr, sum_fin_sub_succ cExt, hcExt (N - 1) (by omega), hcExt 0 hN]
  have hsub_split :
      ∑ k : Fin (N - 1), (c ⟨k.val + 1, by omega⟩ - c ⟨k.val, by omega⟩) * (d (k.val + 1) - d 0) =
      (∑ k : Fin (N - 1), (c ⟨k.val + 1, by omega⟩ - c ⟨k.val, by omega⟩) * d (k.val + 1)) -
        (∑ k : Fin (N - 1), (c ⟨k.val + 1, by omega⟩ - c ⟨k.val, by omega⟩)) * d 0 := by
    simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul]
  rw [hsub_split, htel, hc0, sub_zero]
  ring

/-- **Abel-summation bound**: for positive $m$ and vectors $w, \varepsilon : \mathrm{Fin}\,m \to
\mathbb{R}$, the weighted sum $|\sum_j w_j \varepsilon_j|$ is bounded by
$(|w_{m-1}| + \mathrm{TV}(w)) \max_{0 \le k \le m} |\sum_{j < k} \varepsilon_j|$. -/
theorem abs_sum_mul_le_abel {m : ℕ} (hm : 0 < m) (w ε : Fin m → ℝ) :
    let S : ℕ → ℝ := fun k ↦ ∑ j ∈ Finset.univ.filter (fun j : Fin m ↦ j.val < k), ε j
    |∑ j : Fin m, w j * ε j| ≤
      (|w ⟨m - 1, by omega⟩| + discreteTV w) *
        (Finset.univ.sup' ⟨⟨0, Nat.zero_lt_succ m⟩, Finset.mem_univ _⟩
          fun k : Fin (m + 1) ↦ |S k.val|) := by
  intro S
  set M := Finset.univ.sup' ⟨⟨0, Nat.zero_lt_succ m⟩, Finset.mem_univ _⟩
    fun k : Fin (m + 1) ↦ |S k.val|
  have hM_ge : ∀ k : Fin (m + 1), |S k.val| ≤ M := fun k ↦
    Finset.le_sup' (fun k : Fin (m + 1) ↦ |S k.val|) (Finset.mem_univ k)
  have hS_step : ∀ j : Fin m, S (j.val + 1) - S j.val = ε j := fun j ↦ by
    have hfilt : Finset.univ.filter (fun i : Fin m ↦ i.val < j.val + 1) =
        insert j (Finset.univ.filter (fun i : Fin m ↦ i.val < j.val)) := by
      ext i
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.ext_iff]
      omega
    have hnotmem : j ∉ Finset.univ.filter (fun i : Fin m ↦ i.val < j.val) := by simp
    simp only [S, hfilt, Finset.sum_insert hnotmem]; ring
  have hsum_eq : ∑ j : Fin m, w j * ε j = ∑ j : Fin m, w j * (S (j.val + 1) - S j.val) :=
    Finset.sum_congr rfl fun j _ ↦ by rw [hS_step j]
  rw [hsum_eq, sum_mul_sub_eq_abel_d0 hm w S (by simp [S])]
  calc |w ⟨m - 1, by omega⟩ * S m -
          ∑ k : Fin (m - 1), (w ⟨k.val + 1, by omega⟩ - w ⟨k.val, by omega⟩) * S (k.val + 1)|
      ≤ |w ⟨m - 1, by omega⟩| * |S m| +
          ∑ k : Fin (m - 1), |w ⟨k.val + 1, by omega⟩ - w ⟨k.val, by omega⟩| * |S (k.val + 1)| := by
        refine (abs_sub _ _).trans ?_; rw [abs_mul]
        exact add_le_add le_rfl ((Finset.abs_sum_le_sum_abs _ _).trans
          (Finset.sum_le_sum fun k _ ↦ by rw [abs_mul]))
    _ ≤ |w ⟨m - 1, by omega⟩| * M +
          ∑ k : Fin (m - 1), |w ⟨k.val + 1, by omega⟩ - w ⟨k.val, by omega⟩| * M :=
        add_le_add (mul_le_mul_of_nonneg_left (hM_ge ⟨m, Nat.lt_succ_self m⟩) (abs_nonneg _))
          (Finset.sum_le_sum fun k _ ↦
            mul_le_mul_of_nonneg_left (hM_ge ⟨k.val + 1, by omega⟩) (abs_nonneg _))
    _ = (|w ⟨m - 1, by omega⟩| + discreteTV w) * M := by
        rw [← Finset.sum_mul, discreteTV_def, add_mul]

end AbelSummation

/-! ### 2. Deterministic Empirical-Process Bound for Bounded Monotone Functions -/

section MonotoneEmpiricalBound

/-- Splitting an interval integral over a uniform $N$-grid. -/
private lemma intervalIntegral_eq_sum_grid {a b : ℝ} {h : ℝ → ℝ} (N : ℕ) (hN : 0 < N)
    (hh : IntervalIntegrable h volume a b) :
    let x : ℕ → ℝ := fun k ↦ a + (k : ℝ) * ((b - a) / (N : ℝ))
    ∫ t in a..b, h t = ∑ k : Fin N, ∫ t in x k.val..x (k.val + 1), h t := by
  intro x
  have hN_ne : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
  have hx0 : x 0 = a := by simp [x]
  have hxN : x N = b := by simp only [x]; field_simp [hN_ne]; ring
  have hx_mem : ∀ k ≤ N, x k ∈ Set.uIcc a b := by
    intro k hk
    have hk0 : (0 : ℝ) ≤ (k : ℝ) / (N : ℝ) := by positivity
    have hk1 : (k : ℝ) / (N : ℝ) ≤ 1 := by
      rw [div_le_one (by positivity : (0 : ℝ) < N)]
      exact_mod_cast hk
    have hx_eq : x k = (1 - (k : ℝ) / (N : ℝ)) * a + ((k : ℝ) / (N : ℝ)) * b := by
      simp only [x]; ring
    rw [hx_eq]
    rcases le_total a b with hab | hba
    · rw [Set.uIcc_of_le hab]; exact ⟨by nlinarith, by nlinarith⟩
    · rw [Set.uIcc_of_ge hba]; exact ⟨by nlinarith, by nlinarith⟩
  have hind : ∀ r ≤ N, ∫ t in a..x r, h t =
      ∑ k ∈ Finset.range r, ∫ t in x k..x (k + 1), h t := by
    intro r
    induction r with
    | zero => intro _; simp [hx0]
    | succ r ih =>
      intro hr
      rw [Finset.sum_range_succ, ← ih (by omega)]
      have h1 : IntervalIntegrable h volume a (x r) :=
        hh.mono_set (Set.uIcc_subset_uIcc Set.left_mem_uIcc (hx_mem r (by omega)))
      have h2 : IntervalIntegrable h volume (x r) (x (r + 1)) :=
        hh.mono_set (Set.uIcc_subset_uIcc (hx_mem r (by omega)) (hx_mem (r + 1) hr))
      exact (intervalIntegral.integral_add_adjacent_intervals h1 h2).symm
  have hmain := hind N le_rfl
  rw [hxN] at hmain
  rw [hmain, ← Fin.sum_univ_eq_sum_range (fun k ↦ ∫ t in x k..x (k + 1), h t)]

/-- Count of sample points in $(u, v]$ equals the difference of prefix counts. -/
private lemma card_filter_Ioc_eq_sub {n : ℕ} (X : Fin n → ℝ) {u v : ℝ} (huv : u ≤ v) :
    ((Finset.univ.filter (fun i : Fin n ↦ u < X i ∧ X i ≤ v)).card : ℝ) =
      ((Finset.univ.filter (fun i : Fin n ↦ X i ≤ v)).card : ℝ) -
        ((Finset.univ.filter (fun i : Fin n ↦ X i ≤ u)).card : ℝ) := by
  have hdisj : Disjoint
      (Finset.univ.filter (fun i : Fin n ↦ X i ≤ u))
      (Finset.univ.filter (fun i : Fin n ↦ u < X i ∧ X i ≤ v)) := by
    rw [Finset.disjoint_filter]
    intro i _ h1 h2
    linarith [h2.1]
  have hunion :
      Finset.univ.filter (fun i : Fin n ↦ X i ≤ v) =
        Finset.univ.filter (fun i : Fin n ↦ X i ≤ u) ∪
          Finset.univ.filter (fun i : Fin n ↦ u < X i ∧ X i ≤ v) := by
    ext i
    simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · intro h
      rcases le_or_gt (X i) u with h1 | h1
      · exact Or.inl h1
      · exact Or.inr ⟨h1, h⟩
    · rintro (h | h)
      · exact h.trans huv
      · exact h.2
  rw [hunion, Finset.card_union_of_disjoint hdisj, Nat.cast_add]
  ring

/-- Partitioning the sum of $\varphi(X_i) f(X_i)$ over a uniform $N$-grid when $\varphi$ vanishes
at $a$ and outside $[a, b]$. -/
private lemma sum_emp_eq_sum_grid {a b : ℝ} (hab : a < b) {f φ : ℝ → ℝ}
    (hφ_a : φ a = 0) (hφ_zero : ∀ x, x ∉ Set.Icc a b → φ x = 0)
    {n N : ℕ} (hN : 0 < N) (X : Fin n → ℝ) :
    let x : ℕ → ℝ := fun k ↦ a + (k : ℝ) * ((b - a) / (N : ℝ))
    ∑ i : Fin n, φ (X i) * f (X i) =
      ∑ k : Fin N,
        ∑ i ∈ Finset.univ.filter (fun i : Fin n ↦ x k.val < X i ∧ X i ≤ x (k.val + 1)),
          φ (X i) * f (X i) := by
  intro x
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have hδ_pos : 0 < (b - a) / (N : ℝ) := div_pos (sub_pos.mpr hab) hN_pos
  have hx0 : x 0 = a := by simp [x]
  have hxN : x N = b := by simp only [x]; field_simp [hN_pos.ne']; ring
  have hx_mono : ∀ k l : ℕ, k ≤ l → x k ≤ x l := fun k l hkl ↦ by
    have : (k : ℝ) ≤ (l : ℝ) := by exact_mod_cast hkl
    simp only [x]; nlinarith
  set Bset : Fin N → Finset (Fin n) := fun k ↦
    Finset.univ.filter (fun i : Fin n ↦ x k.val < X i ∧ X i ≤ x (k.val + 1))
  have hBdisj : Set.PairwiseDisjoint (Finset.univ : Finset (Fin N)) Bset := by
    intro k₁ _ k₂ _ hne
    rw [Function.onFun, Finset.disjoint_filter]
    intro i _ h1 h2
    rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hgt
    · have := hx_mono _ _ (Nat.succ_le_of_lt hlt); linarith [h1.2, h2.1]
    · have := hx_mono _ _ (Nat.succ_le_of_lt hgt); linarith [h2.2, h1.1]
  rw [← Finset.sum_biUnion hBdisj]
  symm
  refine Finset.sum_subset (Finset.subset_univ _) fun i _ hi ↦ ?_
  have hnotIoc : ¬ (a < X i ∧ X i ≤ b) := by
    intro hIoc; apply hi; rw [Finset.mem_biUnion]
    have hS_ne : (Finset.univ.filter (fun k : Fin N ↦ x k.val < X i)).Nonempty :=
      ⟨⟨0, hN⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx0.symm ▸ hIoc.1⟩⟩
    let k0 := (Finset.univ.filter (fun k : Fin N ↦ x k.val < X i)).max' hS_ne
    have hk0_mem := Finset.mem_filter.mp (Finset.max'_mem _ hS_ne)
    refine ⟨k0, Finset.mem_univ _, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hk0_mem.2, ?_⟩⟩
    by_cases hlast : k0.val + 1 = N
    · rw [hlast, hxN]; exact hIoc.2
    · by_contra hgt; push Not at hgt
      have hk1_mem : (⟨k0.val + 1, by omega⟩ : Fin N) ∈
          Finset.univ.filter (fun k : Fin N ↦ x k.val < X i) :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, hgt⟩
      exact Nat.not_succ_le_self k0.val (Finset.le_max' _ _ hk1_mem)
  by_cases hmem : X i ∈ Set.Icc a b
  · rcases eq_or_lt_of_le hmem.1 with heq | hlt
    · rw [← heq, hφ_a, zero_mul]
    · exact (hnotIoc ⟨hlt, hmem.2⟩).elim
  · rw [hφ_zero (X i) hmem, zero_mul]

/-- Fixed-grid upper bound in the monotone empirical-process estimate before passing to
$N \to \infty$. -/
private lemma abs_emp_sub_integral_monotone_grid_le {a b M B L g_max D : ℝ}
    (hab : a < b) (hM : 0 ≤ M) (hB : 0 ≤ B) (hL : 0 ≤ L) (hg_max : 0 ≤ g_max) (hD : 0 ≤ D)
    {f φ g G : ℝ → ℝ}
    (hf_mono : MonotoneOn f (Set.Icc a b))
    (hf_bound : ∀ x ∈ Set.Icc a b, |f x| ≤ M)
    (hφ_a : φ a = 0) (hφ_b : φ b = 0)
    (hφ_zero : ∀ x, x ∉ Set.Icc a b → φ x = 0)
    (hφ_bound : ∀ x ∈ Set.Icc a b, |φ x| ≤ B)
    (hφ_lip : ∀ x ∈ Set.Icc a b, ∀ y ∈ Set.Icc a b, |φ x - φ y| ≤ L * |x - y|)
    (hg_nonneg : ∀ x ∈ Set.Icc a b, 0 ≤ g x)
    (hg_le : ∀ x ∈ Set.Icc a b, g x ≤ g_max)
    (hG : ∀ u v, a ≤ u → u ≤ v → v ≤ b → G v - G u = ∫ t in u..v, g t)
    (hφfg_int : IntervalIntegrable (fun x ↦ φ x * f x * g x) volume a b)
    (hg_int : IntervalIntegrable g volume a b)
    {n N : ℕ} (hn : 0 < n) (hN : 0 < N) (X : Fin n → ℝ)
    (hKS : ∀ x ∈ Set.Icc a b,
      |(n : ℝ)⁻¹ * ((Finset.univ.filter (fun i : Fin n ↦ X i ≤ x)).card : ℝ) - G x| ≤ D) :
    |(n : ℝ)⁻¹ * ∑ i : Fin n, φ (X i) * f (X i) - ∫ x in a..b, φ x * f x * g x| ≤
      D * (6 * B * M + M * L * (b - a)) +
        (b - a) * (4 * B * M * g_max + M * L * (1 + g_max * (b - a)) + M * L * D) / (N : ℝ) := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hba_pos : 0 < b - a := sub_pos.mpr hab
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have hN_ne : (N : ℝ) ≠ 0 := hN_pos.ne'
  set Gn : ℝ → ℝ := fun x ↦
    (n : ℝ)⁻¹ * ((Finset.univ.filter (fun i : Fin n ↦ X i ≤ x)).card : ℝ)
  set δ : ℝ := (b - a) / (N : ℝ)
  have hδ_pos : 0 < δ := div_pos hba_pos hN_pos
  set x : ℕ → ℝ := fun k ↦ a + (k : ℝ) * δ
  have hx0 : x 0 = a := by simp [x]
  have hxN : x N = b := by simp only [x, δ]; field_simp [hN_ne]; ring
  have hx_step : ∀ k : ℕ, x (k + 1) - x k = δ := fun k ↦ by
    simp only [x, Nat.cast_add, Nat.cast_one]; ring
  have hx_mono : ∀ k l : ℕ, k ≤ l → x k ≤ x l := fun k l hkl ↦ by
    have : (k : ℝ) ≤ (l : ℝ) := by exact_mod_cast hkl
    simp only [x]; nlinarith
  have hx_mem : ∀ k ≤ N, x k ∈ Set.Icc a b := fun k hk ↦
    ⟨hx0 ▸ hx_mono 0 k (Nat.zero_le k), hxN ▸ hx_mono k N hk⟩
  set Bset : Fin N → Finset (Fin n) := fun k ↦
    Finset.univ.filter (fun i : Fin n ↦ x k.val < X i ∧ X i ≤ x (k.val + 1))
  have hBdisj : Set.PairwiseDisjoint (Finset.univ : Finset (Fin N)) Bset := by
    intro k₁ _ k₂ _ hne
    rw [Function.onFun, Finset.disjoint_filter]
    intro i _ h1 h2
    rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hgt
    · have := hx_mono _ _ (Nat.succ_le_of_lt hlt); linarith [h1.2, h2.1]
    · have := hx_mono _ _ (Nat.succ_le_of_lt hgt); linarith [h2.2, h1.1]
  have hGn_inc : ∀ k : Fin N, Gn (x (k.val + 1)) - Gn (x k.val) =
      (n : ℝ)⁻¹ * ((Bset k).card : ℝ) := fun k ↦ by
    simp only [Gn, ← mul_sub, Bset]
    rw [card_filter_Ioc_eq_sub X (hx_mono k.val (k.val + 1) (Nat.le_succ _))]
  have hemp_split := sum_emp_eq_sum_grid (f := f) hab hφ_a hφ_zero hN X
  set c : Fin N → ℝ := fun k ↦ φ (x k.val) * f (x k.val)
  set d : ℕ → ℝ := fun k ↦ Gn (x k) - G (x k)
  set E1 : ℝ := (n : ℝ)⁻¹ * ∑ k : Fin N, ∑ i ∈ Bset k, (φ (X i) * f (X i) - c k)
  set E2 : ℝ := ∑ k : Fin N, ∫ t in x k.val..x (k.val + 1), (φ t * f t - c k) * g t
  set E3 : ℝ := ∑ k : Fin N, c k * (d (k.val + 1) - d k.val)
  have hdecomp :
      (n : ℝ)⁻¹ * ∑ i : Fin n, φ (X i) * f (X i) - ∫ t in a..b, φ t * f t * g t =
        E1 - E2 + E3 := by
    have h1 : (n : ℝ)⁻¹ * ∑ i : Fin n, φ (X i) * f (X i) =
        E1 + ∑ k : Fin N, c k * (Gn (x (k.val + 1)) - Gn (x k.val)) := by
      rw [hemp_split]
      simp only [E1, hGn_inc, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, mul_sub]
      have hsum_eq : (n : ℝ)⁻¹ * ∑ k : Fin N, ((Bset k).card : ℝ) * c k =
          ∑ k : Fin N, c k * ((n : ℝ)⁻¹ * ((Bset k).card : ℝ)) := by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun k _ ↦ by ring
      rw [hsum_eq]; ring
    have h2 : ∫ t in a..b, φ t * f t * g t =
        E2 + ∑ k : Fin N, c k * (G (x (k.val + 1)) - G (x k.val)) := by
      rw [intervalIntegral_eq_sum_grid N hN hφfg_int]
      have hsub : ∀ k : Fin N,
          ∫ t in x k.val..x (k.val + 1), φ t * f t * g t =
            (∫ t in x k.val..x (k.val + 1), (φ t * f t - c k) * g t) +
              c k * (G (x (k.val + 1)) - G (x k.val)) := by
        intro k
        have hk_sub : Set.uIcc (x k.val) (x (k.val + 1)) ⊆ Set.uIcc a b :=
          Set.uIcc_subset_uIcc (Set.uIcc_of_le hab.le ▸ hx_mem k.val (by omega))
            (Set.uIcc_of_le hab.le ▸ hx_mem (k.val + 1) (by omega))
        have h1i := hφfg_int.mono_set hk_sub
        have h2i := (hg_int.mono_set hk_sub).const_mul (c k)
        rw [hG _ _ (hx_mem k.val (by omega)).1 (hx_mono _ _ (Nat.le_succ _))
          (hx_mem (k.val + 1) (by omega)).2, ← intervalIntegral.integral_const_mul,
          ← intervalIntegral.integral_add ((h1i.sub h2i).congr fun t _ ↦ by ring) h2i]
        exact intervalIntegral.integral_congr fun t _ ↦ by ring
      rw [Finset.sum_congr rfl fun k _ ↦ hsub k, Finset.sum_add_distrib]
    have hE3 : E3 =
        ∑ k : Fin N, c k * (Gn (x (k.val + 1)) - Gn (x k.val)) -
          ∑ k : Fin N, c k * (G (x (k.val + 1)) - G (x k.val)) := by
      simp only [E3, d, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun k _ ↦ by ring
    rw [h1, h2, hE3]; ring
  have hf_tel : ∑ k : Fin N, (f (x (k.val + 1)) - f (x k.val)) ≤ 2 * M := by
    rw [sum_fin_sub_succ (fun k ↦ f (x k)), hxN, hx0]
    linarith [(abs_le.mp (hf_bound b ⟨hab.le, le_rfl⟩)).2,
      (abs_le.mp (hf_bound a ⟨le_rfl, hab.le⟩)).1]
  have hG_inc_le : ∀ k : Fin N, G (x (k.val + 1)) - G (x k.val) ≤ g_max * δ := by
    intro k
    have hle_k := hx_mono k.val (k.val + 1) (Nat.le_succ _)
    rw [hG _ _ (hx_mem k.val (by omega)).1 hle_k (hx_mem (k.val + 1) (by omega)).2]
    have hk_sub : Set.uIcc (x k.val) (x (k.val + 1)) ⊆ Set.uIcc a b :=
      Set.uIcc_subset_uIcc (Set.uIcc_of_le hab.le ▸ hx_mem k.val (by omega))
        (Set.uIcc_of_le hab.le ▸ hx_mem (k.val + 1) (by omega))
    calc ∫ t in x k.val..x (k.val + 1), g t
        ≤ ∫ _ in x k.val..x (k.val + 1), g_max :=
          intervalIntegral.integral_mono_on hle_k (hg_int.mono_set hk_sub)
            intervalIntegrable_const fun t ht ↦ hg_le t
              ⟨(hx_mem k.val (by omega)).1.trans ht.1,
               ht.2.trans (hx_mem (k.val + 1) (by omega)).2⟩
      _ = g_max * δ := by rw [intervalIntegral.integral_const, smul_eq_mul, hx_step, mul_comm]
  have hGn_inc_le : ∀ k : Fin N, Gn (x (k.val + 1)) - Gn (x k.val) ≤ g_max * δ + 2 * D := fun k ↦ by
    have hd1 := abs_le.mp (hKS (x (k.val + 1)) (hx_mem (k.val + 1) (by omega)))
    have hd0 := abs_le.mp (hKS (x k.val) (hx_mem k.val (by omega)))
    linarith [hG_inc_le k]
  have hpt_bound : ∀ k : Fin N, ∀ t ∈ Set.Icc (x k.val) (x (k.val + 1)),
      |φ t * f t - c k| ≤ B * (f (x (k.val + 1)) - f (x k.val)) + M * L * δ := by
    intro k t ht
    have ht_ab : t ∈ Set.Icc a b :=
      ⟨(hx_mem k.val (by omega)).1.trans ht.1, ht.2.trans (hx_mem (k.val + 1) (by omega)).2⟩
    have hxk_ab := hx_mem k.val (by omega)
    have hf_nn : 0 ≤ f t - f (x k.val) := sub_nonneg.mpr (hf_mono hxk_ab ht_ab ht.1)
    have hf_le : f t - f (x k.val) ≤ f (x (k.val + 1)) - f (x k.val) :=
      sub_le_sub_right (hf_mono ht_ab (hx_mem (k.val + 1) (by omega)) ht.2) _
    have hφ_diff : |φ t - φ (x k.val)| ≤ L * δ := by
      have hlip := hφ_lip t ht_ab (x k.val) hxk_ab
      rw [abs_of_nonneg (sub_nonneg.mpr ht.1)] at hlip
      exact hlip.trans (by
        rw [← hx_step k.val]; exact mul_le_mul_of_nonneg_left (by linarith [ht.2]) hL)
    have hrew : φ t * f t - c k =
        φ t * (f t - f (x k.val)) + (φ t - φ (x k.val)) * f (x k.val) := by simp only [c]; ring
    rw [hrew]
    calc |φ t * (f t - f (x k.val)) + (φ t - φ (x k.val)) * f (x k.val)|
        ≤ |φ t| * (f t - f (x k.val)) + |φ t - φ (x k.val)| * |f (x k.val)| := by
          refine (abs_add_le _ _).trans ?_; rw [abs_mul, abs_mul, abs_of_nonneg hf_nn]
      _ ≤ B * (f (x (k.val + 1)) - f (x k.val)) + (L * δ) * M :=
          add_le_add (mul_le_mul (hφ_bound t ht_ab) hf_le hf_nn hB)
            (mul_le_mul hφ_diff (hf_bound _ hxk_ab) (abs_nonneg _) (mul_nonneg hL hδ_pos.le))
      _ = B * (f (x (k.val + 1)) - f (x k.val)) + M * L * δ := by ring
  have hE1 : |E1| ≤ 4 * B * M * D + 2 * B * M * g_max * δ + M * L * δ := by
    have hsum_card : ∑ k : Fin N, ((Bset k).card : ℝ) ≤ (n : ℝ) := by
      have hle_nat : (Finset.univ.biUnion Bset).card ≤ n := by
        simpa using Finset.card_le_univ (Finset.univ.biUnion Bset)
      rw [Finset.card_biUnion hBdisj] at hle_nat; exact_mod_cast hle_nat
    calc |E1| = (n : ℝ)⁻¹ * |∑ k : Fin N, ∑ i ∈ Bset k, (φ (X i) * f (X i) - c k)| := by
          rw [abs_mul, abs_of_pos (inv_pos.mpr hn_pos)]
      _ ≤ (n : ℝ)⁻¹ * ∑ k : Fin N, ∑ i ∈ Bset k, |φ (X i) * f (X i) - c k| :=
          mul_le_mul_of_nonneg_left ((Finset.abs_sum_le_sum_abs _ _).trans
            (Finset.sum_le_sum fun k _ ↦ Finset.abs_sum_le_sum_abs _ _)) (inv_nonneg.mpr hn_pos.le)
      _ ≤ (n : ℝ)⁻¹ * ∑ k : Fin N, ∑ _i ∈ Bset k,
            (B * (f (x (k.val + 1)) - f (x k.val)) + M * L * δ) :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun k _ ↦
            Finset.sum_le_sum fun i hi ↦
              hpt_bound k (X i) ⟨(Finset.mem_filter.mp hi).2.1.le, (Finset.mem_filter.mp hi).2.2⟩)
            (inv_nonneg.mpr hn_pos.le)
      _ = ∑ k : Fin N, (B * (f (x (k.val + 1)) - f (x k.val))) *
            ((n : ℝ)⁻¹ * ((Bset k).card : ℝ)) +
          M * L * δ * ((n : ℝ)⁻¹ * ∑ k : Fin N, ((Bset k).card : ℝ)) := by
          simp only [Finset.sum_const, nsmul_eq_mul, mul_add, Finset.sum_add_distrib,
            Finset.mul_sum]
          congr 1 <;> exact Finset.sum_congr rfl fun k _ ↦ by ring
      _ ≤ ∑ k : Fin N, (B * (f (x (k.val + 1)) - f (x k.val))) * (g_max * δ + 2 * D) +
          M * L * δ * 1 := by
          refine add_le_add (Finset.sum_le_sum fun k _ ↦ ?_) ?_
          · rw [← hGn_inc k]
            exact mul_le_mul_of_nonneg_left (hGn_inc_le k)
              (mul_nonneg hB (sub_nonneg.mpr (hf_mono (hx_mem k.val (by omega))
                (hx_mem (k.val + 1) (by omega)) (hx_mono _ _ (Nat.le_succ _)))))
          · refine mul_le_mul_of_nonneg_left ?_ (mul_nonneg (mul_nonneg hM hL) hδ_pos.le)
            rw [inv_mul_le_iff₀ hn_pos, mul_one]; exact hsum_card
      _ = B * (g_max * δ + 2 * D) * ∑ k : Fin N, (f (x (k.val + 1)) - f (x k.val)) +
          M * L * δ := by rw [← Finset.sum_mul, ← Finset.mul_sum]; ring
      _ ≤ 4 * B * M * D + 2 * B * M * g_max * δ + M * L * δ := by
          have hcoef : 0 ≤ B * (g_max * δ + 2 * D) :=
            mul_nonneg hB (add_nonneg (mul_nonneg hg_max hδ_pos.le) (by linarith))
          linarith [mul_le_mul_of_nonneg_left hf_tel hcoef]
  have hE2 : |E2| ≤ 2 * B * M * g_max * δ + M * L * g_max * (b - a) * δ := by
    have hG_sum : ∑ k : Fin N, (G (x (k.val + 1)) - G (x k.val)) ≤ g_max * (b - a) := by
      calc ∑ k : Fin N, (G (x (k.val + 1)) - G (x k.val))
          ≤ ∑ _k : Fin N, (g_max * δ) := Finset.sum_le_sum fun k _ ↦ hG_inc_le k
        _ = g_max * (b - a) := by
            rw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul]; simp only [δ]; field_simp [hN_ne]
    calc |E2| ≤ ∑ k : Fin N, |∫ t in x k.val..x (k.val + 1), (φ t * f t - c k) * g t| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ k : Fin N,
            (B * (f (x (k.val + 1)) - f (x k.val)) + M * L * δ) *
              (G (x (k.val + 1)) - G (x k.val)) := by
          refine Finset.sum_le_sum fun k _ ↦ ?_
          have hle_k := hx_mono k.val (k.val + 1) (Nat.le_succ _)
          have hk_sub : Set.uIcc (x k.val) (x (k.val + 1)) ⊆ Set.uIcc a b :=
            Set.uIcc_subset_uIcc (Set.uIcc_of_le hab.le ▸ hx_mem k.val (by omega))
              (Set.uIcc_of_le hab.le ▸ hx_mem (k.val + 1) (by omega))
          have hint_k : IntervalIntegrable (fun t ↦ (φ t * f t - c k) * g t) volume
              (x k.val) (x (k.val + 1)) :=
            ((hφfg_int.mono_set hk_sub).sub ((hg_int.mono_set hk_sub).const_mul (c k))).congr
              fun t _ ↦ by ring
          rw [hG _ _ (hx_mem k.val (by omega)).1 hle_k (hx_mem (k.val + 1) (by omega)).2,
            ← intervalIntegral.integral_const_mul]
          refine (intervalIntegral.abs_integral_le_integral_abs hle_k).trans
            (intervalIntegral.integral_mono_on hle_k hint_k.abs
              ((hg_int.mono_set hk_sub).const_mul _) fun t ht ↦ ?_)
          have ht_ab : t ∈ Set.Icc a b :=
            ⟨(hx_mem k.val (by omega)).1.trans ht.1, ht.2.trans (hx_mem (k.val + 1) (by omega)).2⟩
          rw [abs_mul, abs_of_nonneg (hg_nonneg t ht_ab)]
          exact mul_le_mul_of_nonneg_right (hpt_bound k t ht) (hg_nonneg t ht_ab)
      _ = ∑ k : Fin N, (B * (f (x (k.val + 1)) - f (x k.val))) *
            (G (x (k.val + 1)) - G (x k.val)) +
          M * L * δ * ∑ k : Fin N, (G (x (k.val + 1)) - G (x k.val)) := by
          simp only [add_mul, Finset.sum_add_distrib, Finset.mul_sum]
      _ ≤ ∑ k : Fin N, (B * (f (x (k.val + 1)) - f (x k.val))) * (g_max * δ) +
          M * L * δ * (g_max * (b - a)) :=
          add_le_add (Finset.sum_le_sum fun k _ ↦
            mul_le_mul_of_nonneg_left (hG_inc_le k)
              (mul_nonneg hB (sub_nonneg.mpr (hf_mono (hx_mem k.val (by omega))
                (hx_mem (k.val + 1) (by omega)) (hx_mono _ _ (Nat.le_succ _))))))
            (mul_le_mul_of_nonneg_left hG_sum (mul_nonneg (mul_nonneg hM hL) hδ_pos.le))
      _ = B * (g_max * δ) * ∑ k : Fin N, (f (x (k.val + 1)) - f (x k.val)) +
          M * L * g_max * (b - a) * δ := by rw [← Finset.sum_mul, ← Finset.mul_sum]; ring
      _ ≤ 2 * B * M * g_max * δ + M * L * g_max * (b - a) * δ := by
          have hcoef : 0 ≤ B * (g_max * δ) := mul_nonneg hB (mul_nonneg hg_max hδ_pos.le)
          linarith [mul_le_mul_of_nonneg_left hf_tel hcoef]
  have hE3 : |E3| ≤ D * (2 * B * M + M * L * (b - a)) + M * L * D * δ := by
    have hc0 : c ⟨0, hN⟩ = 0 := by simp [c, hx0, hφ_a]
    rw [show E3 = ∑ k : Fin N, c k * (d (k.val + 1) - d k.val) from rfl,
      sum_mul_sub_eq_abel_c0 hN c d hc0]
    have hd_le : ∀ k ≤ N, |d k| ≤ D := fun k hk ↦ hKS (x k) (hx_mem k hk)
    have hc_last : |c ⟨N - 1, by omega⟩| ≤ M * L * δ := by
      have hmem_last := hx_mem (N - 1) (by omega)
      have hstep_last : b - x (N - 1) = δ := by
        have := hx_step (N - 1); rwa [show N - 1 + 1 = N by omega, hxN] at this
      have hφ_last : |φ (x (N - 1))| ≤ L * δ := by
        have hlip := hφ_lip (x (N - 1)) hmem_last b ⟨hab.le, le_rfl⟩
        rwa [hφ_b, sub_zero, abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hmem_last.2),
          hstep_last] at hlip
      calc |c ⟨N - 1, by omega⟩| = |φ (x (N - 1))| * |f (x (N - 1))| := abs_mul _ _
        _ ≤ (L * δ) * M := mul_le_mul hφ_last (hf_bound _ hmem_last) (abs_nonneg _)
              (mul_nonneg hL hδ_pos.le)
        _ = M * L * δ := by ring
    have hTV_c : ∑ k : Fin (N - 1), |c ⟨k.val + 1, by omega⟩ - c ⟨k.val, by omega⟩| ≤
        2 * B * M + M * L * (b - a) := by
      calc ∑ k : Fin (N - 1), |c ⟨k.val + 1, by omega⟩ - c ⟨k.val, by omega⟩|
          ≤ ∑ k : Fin (N - 1), (B * (f (x (k.val + 1)) - f (x k.val)) + M * L * δ) :=
            Finset.sum_le_sum fun k _ ↦
              hpt_bound ⟨k.val, by omega⟩ (x (k.val + 1)) ⟨hx_mono _ _ (Nat.le_succ _), le_rfl⟩
        _ = B * ∑ k : Fin (N - 1), (f (x (k.val + 1)) - f (x k.val)) +
              ((N - 1 : ℕ) : ℝ) * (M * L * δ) := by
            rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_fin,
              nsmul_eq_mul]
        _ ≤ B * (2 * M) + (N : ℝ) * (M * L * δ) := by
            refine add_le_add (mul_le_mul_of_nonneg_left ?_ hB)
              (mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.sub_le N 1)
                (mul_nonneg (mul_nonneg hM hL) hδ_pos.le))
            rw [sum_fin_sub_succ (fun k ↦ f (x k)), hx0]
            linarith [(abs_le.mp (hf_bound (x (N - 1)) (hx_mem (N - 1) (by omega)))).2,
              (abs_le.mp (hf_bound a ⟨le_rfl, hab.le⟩)).1]
        _ = 2 * B * M + M * L * (b - a) := by simp only [δ]; field_simp [hN_ne]
    calc |c ⟨N - 1, by omega⟩ * d N -
            ∑ k : Fin (N - 1),
              (c ⟨k.val + 1, by omega⟩ - c ⟨k.val, by omega⟩) * d (k.val + 1)|
        ≤ |c ⟨N - 1, by omega⟩| * |d N| +
            ∑ k : Fin (N - 1),
              |c ⟨k.val + 1, by omega⟩ - c ⟨k.val, by omega⟩| * |d (k.val + 1)| := by
          refine (abs_sub _ _).trans ?_; rw [abs_mul]
          exact add_le_add le_rfl ((Finset.abs_sum_le_sum_abs _ _).trans
            (Finset.sum_le_sum fun k _ ↦ by rw [abs_mul]))
      _ ≤ (M * L * δ) * D +
            ∑ k : Fin (N - 1), |c ⟨k.val + 1, by omega⟩ - c ⟨k.val, by omega⟩| * D :=
          add_le_add (mul_le_mul hc_last (hd_le N le_rfl) (abs_nonneg _)
              (mul_nonneg (mul_nonneg hM hL) hδ_pos.le))
            (Finset.sum_le_sum fun k _ ↦
              mul_le_mul_of_nonneg_left (hd_le (k.val + 1) (by omega)) (abs_nonneg _))
      _ = M * L * D * δ +
            D * ∑ k : Fin (N - 1), |c ⟨k.val + 1, by omega⟩ - c ⟨k.val, by omega⟩| := by
          rw [← Finset.sum_mul]; ring
      _ ≤ D * (2 * B * M + M * L * (b - a)) + M * L * D * δ := by
          linarith [mul_le_mul_of_nonneg_left hTV_c hD]
  rw [hdecomp]
  have htri : |E1 - E2 + E3| ≤ |E1| + |E2| + |E3| :=
    (abs_add_le _ _).trans (add_le_add (abs_sub _ _) le_rfl)
  have hsum_eq :
      (4 * B * M * D + 2 * B * M * g_max * δ + M * L * δ) +
      (2 * B * M * g_max * δ + M * L * g_max * (b - a) * δ) +
      (D * (2 * B * M + M * L * (b - a)) + M * L * D * δ) =
      D * (6 * B * M + M * L * (b - a)) +
        (b - a) * (4 * B * M * g_max + M * L * (1 + g_max * (b - a)) + M * L * D) / (N : ℝ) := by
    simp only [δ]; field_simp [hN_ne]; ring
  linarith [hE1, hE2, hE3, htri, hsum_eq]

/-- **Master deterministic monotone empirical-process bound**: for bounded monotone $f$ on $[a, b]$,
Lipschitz $\varphi$ vanishing outside $(a, b)$, continuous density $0 \le g \le g_{\max}$ on
$[a, b]$ with primitive $G$, and sample $X_1, \dots, X_n$ with empirical CDF within $D$ of $G$,
$\left|n^{-1} \sum_i \varphi(X_i) f(X_i) - \int_a^b \varphi(x) f(x) g(x)\,dx\right| \le
D (6 B M + M L (b - a))$. -/
theorem abs_emp_sub_integral_monotone_le {a b M B L g_max D : ℝ}
    (hab : a < b) (hM : 0 ≤ M) (hB : 0 ≤ B) (hL : 0 ≤ L) (hg_max : 0 ≤ g_max) (hD : 0 ≤ D)
    {f φ g G : ℝ → ℝ}
    (hf_mono : MonotoneOn f (Set.Icc a b))
    (hf_bound : ∀ x ∈ Set.Icc a b, |f x| ≤ M)
    (hφ_a : φ a = 0) (hφ_b : φ b = 0)
    (hφ_zero : ∀ x, x ∉ Set.Icc a b → φ x = 0)
    (hφ_bound : ∀ x ∈ Set.Icc a b, |φ x| ≤ B)
    (hφ_lip : ∀ x ∈ Set.Icc a b, ∀ y ∈ Set.Icc a b, |φ x - φ y| ≤ L * |x - y|)
    (hg_cont : ContinuousOn g (Set.Icc a b))
    (hg_nonneg : ∀ x ∈ Set.Icc a b, 0 ≤ g x)
    (hg_le : ∀ x ∈ Set.Icc a b, g x ≤ g_max)
    (hG : ∀ u v, a ≤ u → u ≤ v → v ≤ b → G v - G u = ∫ t in u..v, g t)
    {n : ℕ} (hn : 0 < n) (X : Fin n → ℝ)
    (hKS : ∀ x ∈ Set.Icc a b,
      |(n : ℝ)⁻¹ * ((Finset.univ.filter (fun i : Fin n ↦ X i ≤ x)).card : ℝ) - G x| ≤ D) :
    |(n : ℝ)⁻¹ * ∑ i : Fin n, φ (X i) * f (X i) - ∫ x in a..b, φ x * f x * g x| ≤
      D * (6 * B * M + M * L * (b - a)) := by
  have hφ_cont : ContinuousOn φ (Set.Icc a b) := by
    intro x hx
    rw [Metric.continuousWithinAt_iff]
    intro ε hε
    refine ⟨ε / (L + 1), div_pos hε (by linarith), fun y hy hxy ↦ ?_⟩
    rw [Real.dist_eq] at hxy ⊢
    calc |φ y - φ x| ≤ L * |y - x| := hφ_lip y hy x hx
      _ ≤ (L + 1) * |y - x| := mul_le_mul_of_nonneg_right (by linarith) (abs_nonneg _)
      _ < (L + 1) * (ε / (L + 1)) := mul_lt_mul_of_pos_left hxy (by linarith)
      _ = ε := mul_div_cancel₀ ε (by linarith)
  have hf_int : IntervalIntegrable f volume a b :=
    (show MonotoneOn f (Set.uIcc a b) by rwa [Set.uIcc_of_le hab.le]).intervalIntegrable
  have hφfg_int : IntervalIntegrable (fun x ↦ φ x * f x * g x) volume a b := by
    have hφg : ContinuousOn (fun x ↦ φ x * g x) (Set.uIcc a b) := by
      rw [Set.uIcc_of_le hab.le]; exact hφ_cont.mul hg_cont
    exact (hf_int.mul_continuousOn hφg).congr fun x _ ↦ by ring
  have hg_int : IntervalIntegrable g volume a b :=
    (show ContinuousOn g (Set.uIcc a b) by rwa [Set.uIcc_of_le hab.le]).intervalIntegrable
  set C_err : ℝ := (b - a) * (4 * B * M * g_max + M * L * (1 + g_max * (b - a)) + M * L * D)
  exact le_of_forall_pos_le_add fun ε hε ↦ by
    obtain ⟨N, hN⟩ := exists_nat_gt (C_err / ε)
    have hN1_gt : C_err / ε < ((N + 1 : ℕ) : ℝ) :=
      hN.trans (by exact_mod_cast Nat.lt_succ_self N)
    have hdiv_lt : C_err / ((N + 1 : ℕ) : ℝ) < ε := by
      rw [div_lt_iff₀ (by positivity : (0 : ℝ) < ((N + 1 : ℕ) : ℝ))]
      rw [div_lt_iff₀ hε] at hN1_gt
      linarith
    exact (abs_emp_sub_integral_monotone_grid_le hab hM hB hL hg_max hD hf_mono hf_bound
      hφ_a hφ_b hφ_zero hφ_bound hφ_lip hg_nonneg hg_le hG hφfg_int hg_int hn
      (Nat.succ_pos N) X hKS).trans (by linarith)

end MonotoneEmpiricalBound

/-! ### 3. Sub-Gaussian Maximal Inequalities for Partial Sums and Block Averages -/

section SubgaussianMaximal

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}

/-- Cardinality of a closed interval `Finset.Icc a b` in `Fin n`. -/
private lemma card_fin_Icc {n : ℕ} {a b : Fin n} (hab : a ≤ b) :
    (Finset.Icc a b).card = b.val - a.val + 1 := by
  have hbij : (Finset.Icc a b).card = (Finset.Icc a.val b.val).card := by
    refine Finset.card_bij (fun x _ ↦ x.val) ?_ ?_ ?_
    · intro x hx; rw [Finset.mem_Icc] at hx ⊢; exact ⟨hx.1, hx.2⟩
    · intro x _ y _ hxy; exact Fin.ext hxy
    · intro k hk
      rw [Finset.mem_Icc] at hk
      exact ⟨⟨k, lt_of_le_of_lt hk.2 b.isLt⟩, Finset.mem_Icc.mpr ⟨hk.1, hk.2⟩, rfl⟩
  rw [hbij, Nat.card_Icc]
  have : a.val ≤ b.val := hab
  omega

/-- Single-block one-sided sub-Gaussian tail bound for a block average of length at least $L$. -/
private lemma measureReal_blockSum_ge_le {n L : ℕ}
    {ε : Fin n → Ω → ℝ} {c : ℝ≥0} (hindep : iIndepFun ε μ)
    (hsub : ∀ j : Fin n, HasSubgaussianMGF (ε j) c μ) (hc : 0 < c)
    {a b : Fin n} (hab : a ≤ b) (hlen : L ≤ b.val - a.val + 1) {δ : ℝ} (hδ : 0 ≤ δ) :
    μ.real {ω | ((b.val - a.val + 1 : ℕ) : ℝ) * δ ≤ ∑ j ∈ Finset.Icc a b, ε j ω} ≤
      Real.exp (-(L : ℝ) * δ ^ 2 / (2 * (c : ℝ))) := by
  have hc_pos : (0 : ℝ) < c := mod_cast hc
  have hcard : (Finset.Icc a b).card = b.val - a.val + 1 := card_fin_Icc hab
  set k : ℕ := b.val - a.val + 1
  have hk_pos : (0 : ℝ) < k := by positivity
  have hsum_sub := HasSubgaussianMGF.sum_of_iIndepFun hindep (s := Finset.Icc a b)
    (c := fun _ ↦ c) (fun j _ ↦ hsub j)
  have hpar_eq : ∑ _j ∈ Finset.Icc a b, c = (k : ℝ≥0) * c := by
    rw [Finset.sum_const, hcard, nsmul_eq_mul]
  have hpar_pos : (0 : ℝ≥0) < (k : ℝ≥0) * c := mul_pos (Nat.cast_pos.mpr (by omega)) hc
  have htail := (hpar_eq ▸ hsum_sub).measure_ge_le_of_pos hpar_pos (mul_nonneg hk_pos.le hδ)
  refine htail.trans (Real.exp_le_exp.mpr ?_)
  have hL_le : (L : ℝ) ≤ (k : ℝ) := by exact_mod_cast hlen
  have hsimp : -((k : ℝ) * δ) ^ 2 / (2 * (((k : ℝ≥0) * c : ℝ≥0) : ℝ)) =
      -((k : ℝ) * δ ^ 2) / (2 * (c : ℝ)) := by
    push_cast; field_simp [hk_pos.ne', hc_pos.ne']
  rw [hsimp]
  exact div_le_div_of_nonneg_right (by nlinarith [sq_nonneg δ]) (by positivity)

/-- **Maximal tail bound for prefix sums of independent sub-Gaussian random variables**: for
mutually independent $c$-sub-Gaussian random variables $(\varepsilon_j)_{j < m}$ with $c > 0$ and
$m \ge 1$, the maximum absolute partial sum satisfies
$\mu^{\mathrm{real}}\{\max_{0 \le k \le m} |\sum_{j < k} \varepsilon_j| \ge \lambda\} \le
2 (m + 1) \exp(-\lambda^2 / (2 m c))$ for every $\lambda \ge 0$. -/
theorem measureReal_sup_abs_sum_ge_le_of_hasSubgaussianMGF {m : ℕ} (hm : 0 < m)
    {ε : Fin m → Ω → ℝ} {c : ℝ≥0} (hindep : iIndepFun ε μ)
    (hsub : ∀ j : Fin m, HasSubgaussianMGF (ε j) c μ) (hc : 0 < c)
    {lam : ℝ} (hlam : 0 ≤ lam) :
    μ.real {ω | lam ≤ Finset.univ.sup' ⟨⟨0, Nat.zero_lt_succ m⟩, Finset.mem_univ _⟩
      fun k : Fin (m + 1) ↦
        |∑ j ∈ Finset.univ.filter (fun j : Fin m ↦ j.val < k.val), ε j ω|} ≤
      2 * ((m : ℝ) + 1) * Real.exp (-lam ^ 2 / (2 * (m : ℝ) * (c : ℝ))) := by
  have hS_sub : ∀ k : Fin (m + 1),
      HasSubgaussianMGF
        (fun ω ↦ ∑ j ∈ Finset.univ.filter (fun j : Fin m ↦ j.val < k.val), ε j ω)
        ((m : ℝ≥0) * c) μ := by
    intro k
    have hcard : (Finset.univ.filter (fun j : Fin m ↦ j.val < k.val)).card ≤ m := by
      simpa using Finset.card_le_univ (Finset.univ.filter (fun j : Fin m ↦ j.val < k.val))
    have hraw := HasSubgaussianMGF.sum_of_iIndepFun hindep
      (s := Finset.univ.filter (fun j : Fin m ↦ j.val < k.val))
      (c := fun _ ↦ c) (fun j _ ↦ hsub j)
    refine hraw.mono ?_
    rw [Finset.sum_const, nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast hcard) zero_le
  have hmc_pos : (0 : ℝ≥0) < (m : ℝ≥0) * c := mul_pos (Nat.cast_pos.mpr hm) hc
  have hmax := measure_sup'_abs_ge_le_of_hasSubgaussianMGF
    (s := (Finset.univ : Finset (Fin (m + 1))))
    ⟨⟨0, Nat.zero_lt_succ m⟩, Finset.mem_univ _⟩
    (fun k _ ↦ hS_sub k) hmc_pos hlam
  refine hmax.trans_eq ?_
  rw [Finset.card_fin]
  push_cast
  ring_nf

/-- One-sided maximal tail bound for prefix block averages ending at $b$ and containing $i \le b$
with block length at least $L \ge 1$. -/
theorem measureReal_exists_prefix_blockAvg_ge_le {n L : ℕ}
    {ε : Fin n → Ω → ℝ} {c : ℝ≥0} (hindep : iIndepFun ε μ)
    (hsub : ∀ j : Fin n, HasSubgaussianMGF (ε j) c μ) (hc : 0 < c)
    (i b : Fin n) (hib : i ≤ b) (hlen : L ≤ b.val - i.val + 1)
    {δ : ℝ} (hδ : 0 ≤ δ) :
    μ.real {ω | ∃ a : Fin n, a ≤ i ∧
      δ ≤ (∑ j ∈ Finset.Icc a b, ε j ω) / ((b.val - a.val + 1 : ℕ) : ℝ)} ≤
      (n : ℝ) * Real.exp (-(L : ℝ) * δ ^ 2 / (2 * (c : ℝ))) := by
  have hfin : IsFiniteMeasure μ := (hsub i).isFiniteMeasure
  have hset :
      {ω | ∃ a : Fin n, a ≤ i ∧
        δ ≤ (∑ j ∈ Finset.Icc a b, ε j ω) / ((b.val - a.val + 1 : ℕ) : ℝ)} ⊆
      ⋃ a ∈ Finset.univ.filter (fun a : Fin n ↦ a ≤ i),
        {ω | ((b.val - a.val + 1 : ℕ) : ℝ) * δ ≤ ∑ j ∈ Finset.Icc a b, ε j ω} := by
    intro ω ⟨a, hai, hge⟩
    refine Set.mem_iUnion.mpr
      ⟨a, Set.mem_iUnion.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ a, hai⟩, ?_⟩⟩
    have hden_pos : (0 : ℝ) < ((b.val - a.val + 1 : ℕ) : ℝ) := by positivity
    rwa [le_div_iff₀ hden_pos, mul_comm] at hge
  calc μ.real {ω | ∃ a : Fin n, a ≤ i ∧
        δ ≤ (∑ j ∈ Finset.Icc a b, ε j ω) / ((b.val - a.val + 1 : ℕ) : ℝ)}
      ≤ ∑ a ∈ Finset.univ.filter (fun a : Fin n ↦ a ≤ i),
          μ.real {ω | ((b.val - a.val + 1 : ℕ) : ℝ) * δ ≤ ∑ j ∈ Finset.Icc a b, ε j ω} :=
        (measureReal_mono hset (measure_ne_top μ _)).trans (measureReal_biUnion_finset_le _ _)
    _ ≤ ∑ _a ∈ Finset.univ.filter (fun a : Fin n ↦ a ≤ i),
          Real.exp (-(L : ℝ) * δ ^ 2 / (2 * (c : ℝ))) :=
        Finset.sum_le_sum fun a ha ↦ by
          have hai : a ≤ i := (Finset.mem_filter.mp ha).2
          have hlen_a : L ≤ b.val - a.val + 1 := by have : a.val ≤ i.val := hai; omega
          exact measureReal_blockSum_ge_le hindep hsub hc (le_trans hai hib) hlen_a hδ
    _ ≤ (n : ℝ) * Real.exp (-(L : ℝ) * δ ^ 2 / (2 * (c : ℝ))) := by
        rw [Finset.sum_const, nsmul_eq_mul]
        refine mul_le_mul_of_nonneg_right ?_ (Real.exp_nonneg _)
        exact_mod_cast (Finset.card_le_univ _).trans_eq (Fintype.card_fin n)

/-- Symmetric one-sided maximal tail bound for suffix block averages starting at $a$ and containing
$i \ge a$ with block length at least $L \ge 1$. -/
theorem measureReal_exists_suffix_blockAvg_le_neg_le {n L : ℕ}
    {ε : Fin n → Ω → ℝ} {c : ℝ≥0} (hindep : iIndepFun ε μ)
    (hsub : ∀ j : Fin n, HasSubgaussianMGF (ε j) c μ) (hc : 0 < c)
    (a i : Fin n) (hai : a ≤ i) (hlen : L ≤ i.val - a.val + 1)
    {δ : ℝ} (hδ : 0 ≤ δ) :
    μ.real {ω | ∃ b : Fin n, i ≤ b ∧
      (∑ j ∈ Finset.Icc a b, ε j ω) / ((b.val - a.val + 1 : ℕ) : ℝ) ≤ -δ} ≤
      (n : ℝ) * Real.exp (-(L : ℝ) * δ ^ 2 / (2 * (c : ℝ))) := by
  have hfin : IsFiniteMeasure μ := (hsub i).isFiniteMeasure
  have hindep_neg : iIndepFun (fun j ↦ -ε j) μ :=
    hindep.comp (fun _ x ↦ -x) (fun _ ↦ measurable_neg)
  have hsub_neg : ∀ j : Fin n, HasSubgaussianMGF (-ε j) c μ := fun j ↦ (hsub j).neg
  have hset :
      {ω | ∃ b : Fin n, i ≤ b ∧
        (∑ j ∈ Finset.Icc a b, ε j ω) / ((b.val - a.val + 1 : ℕ) : ℝ) ≤ -δ} ⊆
      ⋃ b ∈ Finset.univ.filter (fun b : Fin n ↦ i ≤ b),
        {ω | ((b.val - a.val + 1 : ℕ) : ℝ) * δ ≤ ∑ j ∈ Finset.Icc a b, (-ε j) ω} := by
    intro ω ⟨b, hib, hle⟩
    refine Set.mem_iUnion.mpr
      ⟨b, Set.mem_iUnion.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ b, hib⟩, ?_⟩⟩
    have hden_pos : (0 : ℝ) < ((b.val - a.val + 1 : ℕ) : ℝ) := by positivity
    rw [div_le_iff₀ hden_pos] at hle
    change ((b.val - a.val + 1 : ℕ) : ℝ) * δ ≤ ∑ j ∈ Finset.Icc a b, -(ε j ω)
    rw [Finset.sum_neg_distrib]; linarith
  calc μ.real {ω | ∃ b : Fin n, i ≤ b ∧
        (∑ j ∈ Finset.Icc a b, ε j ω) / ((b.val - a.val + 1 : ℕ) : ℝ) ≤ -δ}
      ≤ ∑ b ∈ Finset.univ.filter (fun b : Fin n ↦ i ≤ b),
          μ.real {ω | ((b.val - a.val + 1 : ℕ) : ℝ) * δ ≤ ∑ j ∈ Finset.Icc a b, (-ε j) ω} :=
        (measureReal_mono hset (measure_ne_top μ _)).trans (measureReal_biUnion_finset_le _ _)
    _ ≤ ∑ _b ∈ Finset.univ.filter (fun b : Fin n ↦ i ≤ b),
          Real.exp (-(L : ℝ) * δ ^ 2 / (2 * (c : ℝ))) :=
        Finset.sum_le_sum fun b hb ↦ by
          have hib : i ≤ b := (Finset.mem_filter.mp hb).2
          have hlen_b : L ≤ b.val - a.val + 1 := by have : i.val ≤ b.val := hib; omega
          exact measureReal_blockSum_ge_le hindep_neg hsub_neg hc (le_trans hai hib) hlen_b hδ
    _ ≤ (n : ℝ) * Real.exp (-(L : ℝ) * δ ^ 2 / (2 * (c : ℝ))) := by
        rw [Finset.sum_const, nsmul_eq_mul]
        refine mul_le_mul_of_nonneg_right ?_ (Real.exp_nonneg _)
        exact_mod_cast (Finset.card_le_univ _).trans_eq (Fintype.card_fin n)

/-- **Uniform two-sided maximal block-average tail bound** over all blocks $[a, b] \subseteq
\mathrm{Fin}\,n$ of length $b - a + 1 \ge L$:
$\mu^{\mathrm{real}}\{\exists a \le b,\ L \le b - a + 1 \land
|(b - a + 1)^{-1} \sum_{j=a}^b \varepsilon_j| \ge \delta\} \le
2 n^2 \exp(-L \delta^2 / (2 c))$. -/
theorem measureReal_sup_blockAvg_ge_le_of_hasSubgaussianMGF {n L : ℕ} (hL : 0 < L)
    {ε : Fin n → Ω → ℝ} {c : ℝ≥0} (hindep : iIndepFun ε μ)
    (hsub : ∀ j : Fin n, HasSubgaussianMGF (ε j) c μ) (hc : 0 < c)
    {δ : ℝ} (hδ : 0 ≤ δ) :
    μ.real {ω | ∃ a b : Fin n, a ≤ b ∧ L ≤ b.val - a.val + 1 ∧
      δ ≤ |(∑ j ∈ Finset.Icc a b, ε j ω) / ((b.val - a.val + 1 : ℕ) : ℝ)|} ≤
      2 * (n : ℝ) ^ 2 * Real.exp (-(L : ℝ) * δ ^ 2 / (2 * (c : ℝ))) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · have hempty : {ω : Ω | ∃ a b : Fin 0, a ≤ b ∧ L ≤ b.val - a.val + 1 ∧
        δ ≤ |(∑ j ∈ Finset.Icc a b, ε j ω) / ((b.val - a.val + 1 : ℕ) : ℝ)|} = ∅ := by
      ext ω; simp
    rw [hempty, measureReal_empty]; positivity
  · have hfin : IsFiniteMeasure μ := (hsub ⟨0, hn⟩).isFiniteMeasure
    have hset :
        {ω | ∃ a b : Fin n, a ≤ b ∧ L ≤ b.val - a.val + 1 ∧
          δ ≤ |(∑ j ∈ Finset.Icc a b, ε j ω) / ((b.val - a.val + 1 : ℕ) : ℝ)|} ⊆
        (⋃ b : Fin n, {ω | ∃ a : Fin n, a ≤ b ∧ L ≤ b.val - a.val + 1 ∧
          δ ≤ (∑ j ∈ Finset.Icc a b, ε j ω) / ((b.val - a.val + 1 : ℕ) : ℝ)}) ∪
        (⋃ a : Fin n, {ω | ∃ b : Fin n, a ≤ b ∧ L ≤ b.val - a.val + 1 ∧
          (∑ j ∈ Finset.Icc a b, ε j ω) / ((b.val - a.val + 1 : ℕ) : ℝ) ≤ -δ}) := by
      intro ω ⟨a, b, hab, hlen, hge⟩
      rcases le_abs.mp hge with h1 | h2
      · exact Or.inl (Set.mem_iUnion.mpr ⟨b, a, hab, hlen, h1⟩)
      · exact Or.inr (Set.mem_iUnion.mpr ⟨a, b, hab, hlen, by linarith⟩)
    have hpos_branch : ∀ b : Fin n,
        μ.real {ω | ∃ a : Fin n, a ≤ b ∧ L ≤ b.val - a.val + 1 ∧
          δ ≤ (∑ j ∈ Finset.Icc a b, ε j ω) / ((b.val - a.val + 1 : ℕ) : ℝ)} ≤
          (n : ℝ) * Real.exp (-(L : ℝ) * δ ^ 2 / (2 * (c : ℝ))) := fun b ↦ by
      by_cases hb : L ≤ b.val + 1
      · let i : Fin n := ⟨b.val + 1 - L, by omega⟩
        have hsub_set :
            {ω | ∃ a : Fin n, a ≤ b ∧ L ≤ b.val - a.val + 1 ∧
              δ ≤ (∑ j ∈ Finset.Icc a b, ε j ω) / ((b.val - a.val + 1 : ℕ) : ℝ)} ⊆
            {ω | ∃ a : Fin n, a ≤ i ∧
              δ ≤ (∑ j ∈ Finset.Icc a b, ε j ω) / ((b.val - a.val + 1 : ℕ) : ℝ)} :=
          fun ω ⟨a, _, hlen_ab, hge⟩ ↦
            ⟨a, Fin.le_def.mpr (by change a.val ≤ b.val + 1 - L; omega), hge⟩
        exact (measureReal_mono hsub_set (measure_ne_top μ _)).trans
          (measureReal_exists_prefix_blockAvg_ge_le hindep hsub hc i b (Fin.mk_le_mk.mpr (by omega))
            (by dsimp [i]; omega) hδ)
      · have hempty : {ω : Ω | ∃ a : Fin n, a ≤ b ∧ L ≤ b.val - a.val + 1 ∧
            δ ≤ (∑ j ∈ Finset.Icc a b, ε j ω) / ((b.val - a.val + 1 : ℕ) : ℝ)} = ∅ := by
          ext ω
          simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_exists, not_and]
          intro a _ hlen_ab; omega
        rw [hempty, measureReal_empty]; positivity
    have hneg_branch : ∀ a : Fin n,
        μ.real {ω | ∃ b : Fin n, a ≤ b ∧ L ≤ b.val - a.val + 1 ∧
          (∑ j ∈ Finset.Icc a b, ε j ω) / ((b.val - a.val + 1 : ℕ) : ℝ) ≤ -δ} ≤
          (n : ℝ) * Real.exp (-(L : ℝ) * δ ^ 2 / (2 * (c : ℝ))) := fun a ↦ by
      by_cases ha : a.val + L ≤ n
      · let i : Fin n := ⟨a.val + L - 1, by omega⟩
        have hsub_set :
            {ω | ∃ b : Fin n, a ≤ b ∧ L ≤ b.val - a.val + 1 ∧
              (∑ j ∈ Finset.Icc a b, ε j ω) / ((b.val - a.val + 1 : ℕ) : ℝ) ≤ -δ} ⊆
            {ω | ∃ b : Fin n, i ≤ b ∧
              (∑ j ∈ Finset.Icc a b, ε j ω) / ((b.val - a.val + 1 : ℕ) : ℝ) ≤ -δ} :=
          fun ω ⟨b, _, hlen_ab, hle⟩ ↦
            ⟨b, Fin.le_def.mpr (by change a.val + L - 1 ≤ b.val; omega), hle⟩
        exact (measureReal_mono hsub_set (measure_ne_top μ _)).trans
          (measureReal_exists_suffix_blockAvg_le_neg_le hindep hsub hc a i
            (Fin.mk_le_mk.mpr (by omega)) (by dsimp [i]; omega) hδ)
      · have hempty : {ω : Ω | ∃ b : Fin n, a ≤ b ∧ L ≤ b.val - a.val + 1 ∧
            (∑ j ∈ Finset.Icc a b, ε j ω) / ((b.val - a.val + 1 : ℕ) : ℝ) ≤ -δ} = ∅ := by
          ext ω
          simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_exists, not_and]
          intro b _ hlen_ab; have := b.isLt; omega
        rw [hempty, measureReal_empty]; positivity
    calc μ.real {ω | ∃ a b : Fin n, a ≤ b ∧ L ≤ b.val - a.val + 1 ∧
          δ ≤ |(∑ j ∈ Finset.Icc a b, ε j ω) / ((b.val - a.val + 1 : ℕ) : ℝ)|}
        ≤ (∑ b : Fin n, μ.real {ω | ∃ a : Fin n, a ≤ b ∧ L ≤ b.val - a.val + 1 ∧
              δ ≤ (∑ j ∈ Finset.Icc a b, ε j ω) / ((b.val - a.val + 1 : ℕ) : ℝ)}) +
            (∑ a : Fin n, μ.real {ω | ∃ b : Fin n, a ≤ b ∧ L ≤ b.val - a.val + 1 ∧
              (∑ j ∈ Finset.Icc a b, ε j ω) / ((b.val - a.val + 1 : ℕ) : ℝ) ≤ -δ}) :=
          ((measureReal_mono hset (measure_ne_top μ _)).trans (measureReal_union_le _ _)).trans
            (add_le_add (measureReal_iUnion_fintype_le _) (measureReal_iUnion_fintype_le _))
      _ ≤ (∑ _b : Fin n, (n : ℝ) * Real.exp (-(L : ℝ) * δ ^ 2 / (2 * (c : ℝ)))) +
            (∑ _a : Fin n, (n : ℝ) * Real.exp (-(L : ℝ) * δ ^ 2 / (2 * (c : ℝ)))) :=
          add_le_add (Finset.sum_le_sum fun b _ ↦ hpos_branch b)
            (Finset.sum_le_sum fun a _ ↦ hneg_branch a)
      _ = 2 * (n : ℝ) ^ 2 * Real.exp (-(L : ℝ) * δ ^ 2 / (2 * (c : ℝ))) := by
          simp only [Finset.sum_const, Finset.card_fin, nsmul_eq_mul]; ring

end SubgaussianMaximal

/-! ### 4. Almost-Sure Empirical CDF Rate, Maximal Sub-Gaussian Envelope, and Spacing -/

section AlmostSureRates

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}

/-- Auxiliary exponential-times-power summability: for $a > 0$, $p \in \mathbb{R}$, and $q > 0$,
the sequence $n \mapsto (n : \mathbb{R})^p \exp(-a (n : \mathbb{R})^q)$ is summable. -/
private lemma summable_rpow_mul_exp_neg_rpow {a p q : ℝ} (ha : 0 < a) (hq : 0 < q) :
    Summable (fun n : ℕ ↦ (n : ℝ) ^ p * Real.exp (-a * (n : ℝ) ^ q)) := by
  have h1 : Tendsto (fun x : ℝ ↦ x ^ ((p + 2) / q) * Real.exp (-(a * x))) atTop (𝓝 0) := by
    have hcomp : Tendsto (fun y : ℝ ↦ y ^ ((p + 2) / q) * Real.exp (-y)) atTop (𝓝 0) := by
      simpa [Real.exp_neg, div_eq_mul_inv] using
        tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero ((p + 2) / q) 1 one_pos
    have hres :=
      (hcomp.comp (Tendsto.const_mul_atTop ha tendsto_id)).const_mul (a ^ (-((p + 2) / q)))
    simp only [mul_zero] at hres
    refine hres.congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
    simp only [Function.comp_apply, id_eq]
    rw [Real.mul_rpow ha.le hx.le]
    have hinv : a ^ (-((p + 2) / q)) * a ^ ((p + 2) / q) = 1 := by
      rw [← Real.rpow_add ha, neg_add_cancel, Real.rpow_zero]
    calc
      a ^ (-((p + 2) / q)) * (a ^ ((p + 2) / q) * x ^ ((p + 2) / q) * Real.exp (-(a * x)))
        = (a ^ (-((p + 2) / q)) * a ^ ((p + 2) / q)) *
            (x ^ ((p + 2) / q) * Real.exp (-(a * x))) := by ring
      _ = x ^ ((p + 2) / q) * Real.exp (-(a * x)) := by rw [hinv, one_mul]
  have hnat : Tendsto (fun n : ℕ ↦ ((n : ℝ) ^ q) ^ ((p + 2) / q) *
      Real.exp (-(a * (n : ℝ) ^ q))) atTop (𝓝 0) :=
    h1.comp ((tendsto_rpow_atTop hq).comp tendsto_natCast_atTop_atTop)
  have hev : ∀ᶠ n : ℕ in atTop,
      (n : ℝ) ^ p * Real.exp (-a * (n : ℝ) ^ q) ≤ (n : ℝ) ^ (-2 : ℝ) := by
    filter_upwards [hnat.eventually (gt_mem_nhds one_pos),
      eventually_ge_atTop (1 : ℕ)] with n hn h1n
    have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
    have hrpow_eq : ((n : ℝ) ^ q) ^ ((p + 2) / q) = (n : ℝ) ^ (p + 2) := by
      rw [← Real.rpow_mul hn_pos.le, mul_div_cancel₀ _ hq.ne']
    rw [hrpow_eq] at hn
    have hle : (n : ℝ) ^ (p + 2) * Real.exp (-a * (n : ℝ) ^ q) ≤ 1 := by
      simpa [neg_mul] using hn.le
    calc
      (n : ℝ) ^ p * Real.exp (-a * (n : ℝ) ^ q)
        = (n : ℝ) ^ (-2 : ℝ) * ((n : ℝ) ^ (p + 2) * Real.exp (-a * (n : ℝ) ^ q)) := by
          rw [← mul_assoc, ← Real.rpow_add hn_pos]; ring_nf
      _ ≤ (n : ℝ) ^ (-2 : ℝ) * 1 :=
          mul_le_mul_of_nonneg_left hle (Real.rpow_nonneg hn_pos.le _)
      _ = (n : ℝ) ^ (-2 : ℝ) := mul_one _
  have hdom : Summable (fun n : ℕ ↦ (n : ℝ) ^ (-2 : ℝ)) :=
    Real.summable_nat_rpow.mpr (by norm_num)
  refine Summable.of_norm_bounded_eventually hdom ?_
  rw [Nat.cofinite_eq_atTop]
  filter_upwards [hev] with n hn
  rw [Real.norm_of_nonneg (by positivity)]
  exact hn

/-- Hoeffding tail bound for the empirical frequency of a measurable set under i.i.d. sampling. -/
private lemma measureReal_emp_indicator_sub_ge_le [IsProbabilityMeasure μ]
    {μX : Measure ℝ} {X : ℕ → Ω → ℝ} (hX : ∀ i, Measurable (X i))
    (hindep : iIndepFun X μ) (hmap : ∀ i, μ.map (X i) = μX)
    {n : ℕ} (hn : 0 < n) {B : Set ℝ} (hB : MeasurableSet B) {δ : ℝ} (hδ : 0 ≤ δ) :
    μ.real {ω | δ ≤ |(n : ℝ)⁻¹ * ∑ i : Fin n, B.indicator (1 : ℝ → ℝ) (X i.val ω) -
        μX.real B|} ≤ 2 * Real.exp (-2 * (n : ℝ) * δ ^ 2) := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  let Y : Fin n → Ω → ℝ := fun i ω ↦ B.indicator (1 : ℝ → ℝ) (X i.val ω) - μX.real B
  have hBm : Measurable (B.indicator (1 : ℝ → ℝ)) := measurable_const.indicator hB
  have hY_sub : ∀ i : Fin n, HasSubgaussianMGF (Y i) ((1 / 2 : ℝ≥0) ^ 2) μ := fun i ↦ by
    have hmean : ∫ ω, B.indicator (1 : ℝ → ℝ) (X i.val ω) ∂μ = μX.real B := by
      have hpre : (fun ω ↦ B.indicator (1 : ℝ → ℝ) (X i.val ω)) =
          (X i.val ⁻¹' B).indicator (1 : Ω → ℝ) := by
        ext ω; by_cases h : X i.val ω ∈ B <;> simp [h]
      rw [hpre, integral_indicator_one (hX i.val hB),
        ← map_measureReal_apply (hX i.val) hB, hmap i.val]
    have hraw := hasSubgaussianMGF_of_mem_Icc (μ := μ) (a := (0 : ℝ)) (b := 1)
      (X := fun ω ↦ B.indicator (1 : ℝ → ℝ) (X i.val ω))
      (hBm.comp (hX i.val)).aemeasurable
      (ae_of_all _ fun ω ↦ by by_cases h : X i.val ω ∈ B <;> simp [h])
    rw [hmean] at hraw
    convert hraw using 1; ext; norm_num
  have hY_indep : iIndepFun Y μ :=
    (hindep.precomp Fin.val_injective).comp
      (fun _ x ↦ B.indicator (1 : ℝ → ℝ) x - μX.real B) (fun _ ↦ hBm.sub_const _)
  have hsum_sub := HasSubgaussianMGF.sum_of_iIndepFun hY_indep (s := Finset.univ)
    (c := fun _ ↦ (1 / 2 : ℝ≥0) ^ 2) (fun i _ ↦ hY_sub i)
  have hpar_pos : (0 : ℝ≥0) < ∑ _i : Fin n, (1 / 2 : ℝ≥0) ^ 2 := by
    rw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul]; positivity
  have hset_eq :
      {ω | δ ≤ |(n : ℝ)⁻¹ * ∑ i : Fin n, B.indicator (1 : ℝ → ℝ) (X i.val ω) - μX.real B|} =
      {ω | (n : ℝ) * δ ≤ |∑ i : Fin n, Y i ω|} := by
    ext ω
    simp only [Set.mem_ofPred_eq, Y, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_fin,
      nsmul_eq_mul]
    have hrew : (n : ℝ)⁻¹ * ∑ i : Fin n, B.indicator (1 : ℝ → ℝ) (X i.val ω) - μX.real B =
        (n : ℝ)⁻¹ * ((∑ i : Fin n, B.indicator (1 : ℝ → ℝ) (X i.val ω)) -
          (n : ℝ) * μX.real B) := by field_simp [hn_pos.ne']
    rw [hrew, abs_mul, abs_of_pos (inv_pos.mpr hn_pos), inv_mul_eq_div, le_div_iff₀ hn_pos,
      mul_comm]
  rw [hset_eq]
  refine (hsum_sub.measure_abs_ge_le hpar_pos (mul_nonneg hn_pos.le hδ)).trans_eq ?_
  rw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul]; push_cast; congr 2; field_simp [hn_pos.ne']

/-- **Almost-sure Kolmogorov–Smirnov convergence rate**: for an i.i.d. sequence
$X : \mathbb{N} \to \Omega \to \mathbb{R}$ with law $\mu_X$ and any exponent $0 < \alpha < 1/2$,
almost surely for all sufficiently large $n$,
$\sup_{x \in \mathbb{R}} |n^{-1} \#\{i < n : X_i \le x\} - \mu_X((-\infty, x])| \le n^{-\alpha}$. -/
theorem eventually_kolmogorovSmirnov_le_ae [IsProbabilityMeasure μ]
    {μX : Measure ℝ} [IsProbabilityMeasure μX]
    {X : ℕ → Ω → ℝ} (hX : ∀ i, Measurable (X i))
    (hindep : iIndepFun X μ) (hmap : ∀ i, μ.map (X i) = μX)
    {α : ℝ} (hα0 : 0 < α) (hα : α < 1 / 2) :
    ∀ᵐ ω ∂μ, ∀ᶠ n : ℕ in atTop, ∀ x : ℝ,
      |(n : ℝ)⁻¹ * ((Finset.univ.filter (fun i : Fin n ↦ X i.val ω ≤ x)).card : ℝ) -
        μX.real (Set.Iic x)| ≤ (n : ℝ) ^ (-α) := by
  let E : ℕ → Set Ω := fun n ↦
    if n = 0 then ∅ else
      {ω | ¬ ∀ x : ℝ,
        |(n : ℝ)⁻¹ * ((Finset.univ.filter (fun i : Fin n ↦ X i.val ω ≤ x)).card : ℝ) -
          μX.real (Set.Iic x)| ≤ (n : ℝ) ^ (-α)}
  have hE_bound : ∀ᶠ n : ℕ in atTop,
      μ.real (E n) ≤ 16 * (n : ℝ) ^ α * Real.exp (-(1 / 2 : ℝ) * (n : ℝ) ^ (1 - 2 * α)) := by
    have hpow_top : Tendsto (fun n : ℕ ↦ (n : ℝ) ^ α) atTop atTop :=
      (tendsto_rpow_atTop hα0).comp tendsto_natCast_atTop_atTop
    filter_upwards [eventually_ge_atTop (1 : ℕ),
      hpow_top.eventually_ge_atTop (2 : ℝ)] with n hn1 hnα
    have hn_pos : 0 < n := by omega
    have hn_rpos : (0 : ℝ) < n := Nat.cast_pos.mpr hn_pos
    have : Nonempty (Fin n) := ⟨⟨0, hn_pos⟩⟩
    let m : ℕ := Nat.ceil (2 * (n : ℝ) ^ α)
    have hm_ge_real : 2 * (n : ℝ) ^ α ≤ (m : ℝ) := Nat.le_ceil _
    have hm2 : 2 ≤ m := by exact_mod_cast (show (2 : ℝ) ≤ (m : ℝ) by linarith)
    have hm_pos : (0 : ℝ) < m := by exact_mod_cast (by omega : 0 < m)
    have hm_le : (m : ℝ) ≤ 4 * (n : ℝ) ^ α := by
      linarith [Nat.ceil_lt_add_one (show 0 ≤ 2 * (n : ℝ) ^ α by positivity)]
    have h1m : 1 / (m : ℝ) ≤ (1 / 2 : ℝ) * (n : ℝ) ^ (-α) := by
      rw [div_le_iff₀ hm_pos, Real.rpow_neg hn_rpos.le]
      have hpos_pow : 0 < (n : ℝ) ^ α := Real.rpow_pos_of_pos hn_rpos α
      calc (1 : ℝ) = (1 / 2) * ((n : ℝ) ^ α)⁻¹ * (2 * (n : ℝ) ^ α) := by field_simp [hpos_pow.ne']
        _ ≤ (1 / 2) * ((n : ℝ) ^ α)⁻¹ * (m : ℝ) := by gcongr
    let δ : ℝ := (1 / 2 : ℝ) * (n : ℝ) ^ (-α)
    have hδ_pos : 0 < δ := by positivity
    let q : ℕ → ℝ := fun k ↦ μX.quantile ((k : ℝ) / (m : ℝ))
    have hsub : E n ⊆
        (⋃ k ∈ Finset.Ico 1 m,
          {ω | δ ≤ |(n : ℝ)⁻¹ * ∑ i : Fin n, (Set.Iic (q k)).indicator (1 : ℝ → ℝ) (X i.val ω) -
              μX.real (Set.Iic (q k))|}) ∪
        (⋃ k ∈ Finset.Ico 1 m,
          {ω | δ ≤ |(n : ℝ)⁻¹ * ∑ i : Fin n, (Set.Iio (q k)).indicator (1 : ℝ → ℝ) (X i.val ω) -
              μX.real (Set.Iio (q k))|}) := by
      intro ω hω
      simp only [E, ite_eq_right hn_pos.ne', Set.mem_ofPred_eq] at hω
      by_contra hnot; rw [Set.mem_union, not_or] at hnot
      apply hω; intro x
      let Pn : Measure ℝ :=
        (TauCeti.Probability.empiricalMeasureOfFintype (fun i : Fin n ↦ X i.val ω) : Measure ℝ)
      have hPn_apply : ∀ (B : Set ℝ), MeasurableSet B →
          Pn.real B = (n : ℝ)⁻¹ * ∑ i : Fin n, B.indicator (1 : ℝ → ℝ) (X i.val ω) := fun B hB ↦ by
        rw [Measure.real, TauCeti.Probability.empiricalMeasureOfFintype_apply hB, Fintype.card_fin,
          ENNReal.toReal_mul, ENNReal.toReal_inv, ENNReal.toReal_natCast, ENNReal.toReal_sum]
        · congr 1; exact Finset.sum_congr rfl fun i _ ↦ by by_cases h : X i.val ω ∈ B <;> simp [h]
        · intro i _; by_cases h : X i.val ω ∈ B <;> simp [h]
      have hPn_Iic : Pn.real (Set.Iic x) =
          (n : ℝ)⁻¹ * ((Finset.univ.filter (fun i : Fin n ↦ X i.val ω ≤ x)).card : ℝ) := by
        rw [hPn_apply (Set.Iic x) measurableSet_Iic, Finset.card_filter, Nat.cast_sum]
        congr 1; exact Finset.sum_congr rfl fun i _ ↦ by by_cases h : X i.val ω ≤ x <;> simp [h]
      have hks_le : |Pn.real (Set.Iic x) - μX.real (Set.Iic x)| ≤ kolmogorovSmirnovDist Pn μX := by
        rw [← cdf_eq_real Pn, ← cdf_eq_real μX]
        exact abs_cdf_sub_le_kolmogorovSmirnovDist Pn μX x
      have hgrid := kolmogorovSmirnovDist_le_inv_add_sup_quantile Pn μX hm2
      have hsup_le :
          ((Finset.Ico 1 m).sup' (Finset.nonempty_Ico.mpr (by omega)) fun k ↦
            max |Pn.real (Set.Iic (q k)) - μX.real (Set.Iic (q k))|
                |Pn.real (Set.Iio (q k)) - μX.real (Set.Iio (q k))|) ≤ δ := by
        rw [Finset.sup'_le_iff]
        intro k hk
        rw [hPn_apply _ measurableSet_Iic, hPn_apply _ measurableSet_Iio]
        exact max_le
          (le_of_not_ge fun hc ↦ hnot.1 (Set.mem_iUnion.mpr ⟨k, Set.mem_iUnion.mpr ⟨hk, hc⟩⟩))
          (le_of_not_ge fun hc ↦ hnot.2 (Set.mem_iUnion.mpr ⟨k, Set.mem_iUnion.mpr ⟨hk, hc⟩⟩))
      rw [← hPn_Iic]
      calc |Pn.real (Set.Iic x) - μX.real (Set.Iic x)| ≤ 1 / (m : ℝ) + δ := by linarith
        _ ≤ (n : ℝ) ^ (-α) := by dsimp only [δ]; linarith
    have hexp_eq : -2 * (n : ℝ) * δ ^ 2 = -(1 / 2 : ℝ) * (n : ℝ) ^ (1 - 2 * α) := by
      have hpow' : (n : ℝ) * ((n : ℝ) ^ (-α)) ^ 2 = (n : ℝ) ^ (1 - 2 * α) := by
        calc (n : ℝ) * ((n : ℝ) ^ (-α)) ^ 2
            = (n : ℝ) ^ (1 : ℝ) * (n : ℝ) ^ (-α * (2 : ℕ)) := by
              rw [Real.rpow_one, ← Real.rpow_natCast ((n : ℝ) ^ (-α)) 2, ← Real.rpow_mul hn_rpos.le]
          _ = (n : ℝ) ^ (1 + -α * (2 : ℕ)) := (Real.rpow_add hn_rpos _ _).symm
          _ = (n : ℝ) ^ (1 - 2 * α) := by congr 1; push_cast; ring
      calc -2 * (n : ℝ) * δ ^ 2 = -(1 / 2 : ℝ) * ((n : ℝ) * ((n : ℝ) ^ (-α)) ^ 2) := by
            dsimp only [δ]; ring
        _ = -(1 / 2 : ℝ) * (n : ℝ) ^ (1 - 2 * α) := by rw [hpow']
    calc μ.real (E n)
        ≤ (∑ k ∈ Finset.Ico 1 m,
              μ.real {ω | δ ≤ |(n : ℝ)⁻¹ * ∑ i : Fin n,
                (Set.Iic (q k)).indicator (1 : ℝ → ℝ) (X i.val ω) - μX.real (Set.Iic (q k))|}) +
            (∑ k ∈ Finset.Ico 1 m,
              μ.real {ω | δ ≤ |(n : ℝ)⁻¹ * ∑ i : Fin n,
                (Set.Iio (q k)).indicator (1 : ℝ → ℝ) (X i.val ω) - μX.real (Set.Iio (q k))|}) :=
          ((measureReal_mono hsub).trans (measureReal_union_le _ _)).trans
            (add_le_add (measureReal_biUnion_finset_le _ _) (measureReal_biUnion_finset_le _ _))
      _ ≤ (∑ _k ∈ Finset.Ico 1 m, 2 * Real.exp (-2 * (n : ℝ) * δ ^ 2)) +
            (∑ _k ∈ Finset.Ico 1 m, 2 * Real.exp (-2 * (n : ℝ) * δ ^ 2)) :=
          add_le_add
            (Finset.sum_le_sum fun k _ ↦
              measureReal_emp_indicator_sub_ge_le hX hindep hmap hn_pos measurableSet_Iic hδ_pos.le)
            (Finset.sum_le_sum fun k _ ↦
              measureReal_emp_indicator_sub_ge_le hX hindep hmap hn_pos measurableSet_Iio hδ_pos.le)
      _ = 4 * ((Finset.Ico 1 m).card : ℝ) * Real.exp (-(1 / 2 : ℝ) * (n : ℝ) ^ (1 - 2 * α)) := by
          simp only [Finset.sum_const, nsmul_eq_mul, hexp_eq]; ring
      _ ≤ 4 * (m : ℝ) * Real.exp (-(1 / 2 : ℝ) * (n : ℝ) ^ (1 - 2 * α)) := by
          have hcard_le : ((Finset.Ico 1 m).card : ℝ) ≤ (m : ℝ) := by
            rw [Nat.card_Ico]; exact_mod_cast Nat.sub_le m 1
          gcongr
      _ ≤ 16 * (n : ℝ) ^ α * Real.exp (-(1 / 2 : ℝ) * (n : ℝ) ^ (1 - 2 * α)) := by
          have hexp_nn : 0 ≤ Real.exp (-(1 / 2 : ℝ) * (n : ℝ) ^ (1 - 2 * α)) := Real.exp_nonneg _
          nlinarith
  have hsum_dom : Summable (fun n : ℕ ↦
      16 * (n : ℝ) ^ α * Real.exp (-(1 / 2 : ℝ) * (n : ℝ) ^ (1 - 2 * α))) := by
    simpa [mul_assoc] using (summable_rpow_mul_exp_neg_rpow (a := (1 / 2 : ℝ)) (p := α)
      (q := 1 - 2 * α) (by norm_num) (by linarith)).mul_left 16
  have hsum_E : Summable (fun n : ℕ ↦ μ.real (E n)) := by
    refine Summable.of_norm_bounded_eventually hsum_dom ?_
    rw [Nat.cofinite_eq_atTop]
    filter_upwards [hE_bound] with n hn
    rwa [Real.norm_of_nonneg measureReal_nonneg]
  filter_upwards [MeasureTheory.ae_eventually_notMem
    ((tsum_measure_ne_top_iff_summable_measureReal E).mpr hsum_E)] with ω hω
  filter_upwards [hω, eventually_ge_atTop (1 : ℕ)] with n hn h1n
  simpa [E, ite_eq_right (by omega : n ≠ 0), Set.mem_ofPred_eq] using hn

/-- **Almost-sure maximal growth envelope for sub-Gaussian sequences**: if
$\varepsilon : \mathbb{N} \to \Omega \to \mathbb{R}$ are $c$-sub-Gaussian ($c > 0$), then almost
surely for all sufficiently large $n$, every $i < n$ satisfies
$|\varepsilon_i| \le \sqrt{6 c \log n}$. -/
theorem eventually_max_abs_subgaussian_le_ae [IsProbabilityMeasure μ]
    {ε : ℕ → Ω → ℝ} {c : ℝ≥0} (hsub : ∀ i : ℕ, HasSubgaussianMGF (ε i) c μ) (hc : 0 < c) :
    ∀ᵐ ω ∂μ, ∀ᶠ n : ℕ in atTop, ∀ i : Fin n,
      |ε i.val ω| ≤ √(6 * (c : ℝ)) * √(Real.log n) := by
  have hc_pos : (0 : ℝ) < c := mod_cast hc
  let E : ℕ → Set Ω := fun n ↦
    if n < 2 then ∅ else
      {ω | ∃ i : Fin n, √(6 * (c : ℝ)) * √(Real.log n) < |ε i.val ω|}
  have hE_bound : ∀ᶠ n : ℕ in atTop, μ.real (E n) ≤ 2 * (n : ℝ) ^ (-2 : ℝ) := by
    filter_upwards [eventually_ge_atTop (2 : ℕ)] with n hn2
    have hn_pos : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
    have hlog_pos : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < n))
    let τ : ℝ := √(6 * (c : ℝ)) * √(Real.log n)
    have hτ_nn : 0 ≤ τ := by positivity
    have hsub_set : E n ⊆ ⋃ i : Fin n, {ω | τ ≤ |ε i.val ω|} := by
      intro ω hω
      simp only [E, ite_eq_right (by omega : ¬ n < 2), Set.mem_ofPred_eq] at hω
      rcases hω with ⟨i, hi⟩
      exact Set.mem_iUnion.mpr ⟨i, hi.le⟩
    have hexp_eq : Real.exp (-τ ^ 2 / (2 * (c : ℝ))) = (n : ℝ) ^ (-3 : ℝ) := by
      have hτ_sq : τ ^ 2 = 6 * (c : ℝ) * Real.log (n : ℝ) := by
        simp only [τ, mul_pow, Real.sq_sqrt (by positivity : 0 ≤ 6 * (c : ℝ)),
          Real.sq_sqrt hlog_pos.le]
      rw [hτ_sq, show -(6 * (c : ℝ) * Real.log (n : ℝ)) / (2 * (c : ℝ)) = -3 * Real.log (n : ℝ) by
        field_simp [hc_pos.ne']; ring, Real.rpow_def_of_pos hn_pos, mul_comm]
    calc μ.real (E n)
        ≤ ∑ i : Fin n, μ.real {ω | τ ≤ |ε i.val ω|} :=
          (measureReal_mono hsub_set).trans (measureReal_iUnion_fintype_le _)
      _ ≤ ∑ _i : Fin n, 2 * Real.exp (-τ ^ 2 / (2 * (c : ℝ))) :=
          Finset.sum_le_sum fun i _ ↦ (hsub i.val).measure_abs_ge_le hc hτ_nn
      _ = 2 * ((n : ℝ) ^ (1 : ℝ) * (n : ℝ) ^ (-3 : ℝ)) := by
          rw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul, hexp_eq, Real.rpow_one]; ring
      _ = 2 * (n : ℝ) ^ (-2 : ℝ) := by
          rw [← Real.rpow_add hn_pos]; norm_num
  have hsum_E : Summable (fun n : ℕ ↦ μ.real (E n)) := by
    refine Summable.of_norm_bounded_eventually
      ((Real.summable_nat_rpow (p := (-2 : ℝ))).mpr (by norm_num) |>.mul_left 2) ?_
    rw [Nat.cofinite_eq_atTop]
    filter_upwards [hE_bound] with n hn
    rwa [Real.norm_of_nonneg measureReal_nonneg]
  filter_upwards [MeasureTheory.ae_eventually_notMem
    ((tsum_measure_ne_top_iff_summable_measureReal E).mpr hsum_E)] with ω hω
  filter_upwards [hω, eventually_ge_atTop (2 : ℕ)] with n hn hn2 i
  simp only [E, ite_eq_right (by omega : ¬ n < 2), Set.mem_ofPred_eq, not_exists, not_lt] at hn
  exact hn i

/-- **Deterministic order-statistic spacing bound**: if $G$ has a continuous density $g \ge g_{\min}
> 0$ on $[0, 1]$, all $X_i \in [0, 1]$, and the empirical CDF is within $D$ of $G$ on $[0, 1]$,
then the sorted sample $x_{(k)} = X_{\mathrm{sort}(X)(k)}$ satisfies
$x_{(j_2)} - x_{(j_1)} \le ((j_2 - j_1) / n + 2 D) / g_{\min}$ for all $j_1 \le j_2$. -/
theorem order_stat_gap_le {n : ℕ} (hn : 0 < n) {g_min D : ℝ} (hg_min : 0 < g_min)
    {g G : ℝ → ℝ} (hg_cont : ContinuousOn g (Set.Icc (0 : ℝ) 1))
    (hg_ge : ∀ x ∈ Set.Icc (0 : ℝ) 1, g_min ≤ g x)
    (hG : ∀ u v, (0 : ℝ) ≤ u → u ≤ v → v ≤ 1 → G v - G u = ∫ t in u..v, g t)
    {X : Fin n → ℝ} (hX_mem : ∀ i, X i ∈ Set.Icc (0 : ℝ) 1)
    (hKS : ∀ x ∈ Set.Icc (0 : ℝ) 1,
      |(n : ℝ)⁻¹ * ((Finset.univ.filter (fun i : Fin n ↦ X i ≤ x)).card : ℝ) - G x| ≤ D)
    {j₁ j₂ : Fin n} (hj : j₁ ≤ j₂) :
    let xs := fun k : Fin n ↦ X (Tuple.sort X k)
    xs j₂ - xs j₁ ≤ (((j₂.val - j₁.val : ℕ) : ℝ) / (n : ℝ) + 2 * D) / g_min := by
  intro xs
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hxs_mono : Monotone xs := Tuple.monotone_sort X
  have hxs_le : xs j₁ ≤ xs j₂ := hxs_mono hj
  have h1_mem : xs j₁ ∈ Set.Icc (0 : ℝ) 1 := hX_mem _
  have h2_mem : xs j₂ ∈ Set.Icc (0 : ℝ) 1 := hX_mem _
  have hg_int : IntervalIntegrable g volume (0 : ℝ) 1 := by
    have hcont' : ContinuousOn g (Set.uIcc (0 : ℝ) 1) := by
      rwa [Set.uIcc_of_le (zero_le_one' ℝ)]
    exact hcont'.intervalIntegrable
  have hG_lb : g_min * (xs j₂ - xs j₁) ≤ G (xs j₂) - G (xs j₁) := by
    rw [hG (xs j₁) (xs j₂) h1_mem.1 hxs_le h2_mem.2]
    have hsub : Set.uIcc (xs j₁) (xs j₂) ⊆ Set.uIcc (0 : ℝ) 1 :=
      Set.uIcc_subset_uIcc (Set.uIcc_of_le (zero_le_one' ℝ) ▸ h1_mem)
        (Set.uIcc_of_le (zero_le_one' ℝ) ▸ h2_mem)
    calc
      g_min * (xs j₂ - xs j₁) = ∫ _ in xs j₁..xs j₂, g_min := by
        rw [intervalIntegral.integral_const, smul_eq_mul, mul_comm]
      _ ≤ ∫ t in xs j₁..xs j₂, g t :=
        intervalIntegral.integral_mono_on hxs_le intervalIntegrable_const (hg_int.mono_set hsub)
          fun t ht ↦ hg_ge t ⟨h1_mem.1.trans ht.1, ht.2.trans h2_mem.2⟩
  have hcard1 : j₁.val + 1 ≤ (Finset.univ.filter (fun i : Fin n ↦ X i ≤ xs j₁)).card := by
    let s : Finset (Fin n) := Finset.univ.filter (fun k : Fin n ↦ k ≤ j₁)
    have himg_sub : s.image (Tuple.sort X) ⊆ Finset.univ.filter (fun i : Fin n ↦ X i ≤ xs j₁) := by
      intro i hi
      rcases Finset.mem_image.mp hi with ⟨k, hk, rfl⟩
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hxs_mono (Finset.mem_filter.mp hk).2⟩
    have hcard_s : s.card = j₁.val + 1 := by
      have hbij : s.card = (Finset.range (j₁.val + 1)).card := by
        refine Finset.card_bij (fun k _ ↦ k.val) ?_ ?_ ?_
        · intro k hk; exact Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.mem_filter.mp hk).2)
        · intro a _ b _ hab; exact Fin.ext hab
        · intro m hm
          rw [Finset.mem_range] at hm
          exact ⟨⟨m, lt_of_lt_of_le hm (Nat.succ_le_of_lt j₁.isLt)⟩,
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, Fin.mk_le_mk.mpr (Nat.lt_succ_iff.mp hm)⟩,
            rfl⟩
      rw [hbij, Finset.card_range]
    calc
      j₁.val + 1 = s.card := hcard_s.symm
      _ = (s.image (Tuple.sort X)).card :=
        (Finset.card_image_of_injective s (Tuple.sort X).injective).symm
      _ ≤ (Finset.univ.filter (fun i : Fin n ↦ X i ≤ xs j₁)).card := Finset.card_le_card himg_sub
  have hG1_lb : ((j₁.val + 1 : ℕ) : ℝ) / (n : ℝ) - D ≤ G (xs j₁) := by
    have hd1 := abs_le.mp (hKS (xs j₁) h1_mem)
    have hc1 : ((j₁.val + 1 : ℕ) : ℝ) / (n : ℝ) ≤
        (n : ℝ)⁻¹ * ((Finset.univ.filter (fun i : Fin n ↦ X i ≤ xs j₁)).card : ℝ) := by
      rw [div_eq_inv_mul]
      exact mul_le_mul_of_nonneg_left (by exact_mod_cast hcard1) (inv_nonneg.mpr hn_pos.le)
    linarith
  rcases eq_or_lt_of_le hxs_le with heq | hlt
  · rw [heq, sub_self]
    have hD_nn : 0 ≤ D := (abs_nonneg _).trans (hKS (xs j₁) h1_mem)
    positivity
  · have h2_pos : 0 < xs j₂ := lt_of_le_of_lt h1_mem.1 hlt
    have hG_lt_ub : ∀ x : ℝ, 0 ≤ x → x < xs j₂ → G x ≤ (j₂.val : ℝ) / (n : ℝ) + D := by
      intro x hx0 hlt2
      have hx_mem : x ∈ Set.Icc (0 : ℝ) 1 := ⟨hx0, hlt2.le.trans h2_mem.2⟩
      have hcard_x : (Finset.univ.filter (fun i : Fin n ↦ X i ≤ x)).card ≤ j₂.val := by
        let t : Finset (Fin n) := Finset.univ.filter (fun k : Fin n ↦ xs k ≤ x)
        have hsub_t : t ⊆ Finset.univ.filter (fun k : Fin n ↦ k.val < j₂.val) := by
          intro k hk
          refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
          by_contra hge
          push Not at hge
          have hle2 : xs j₂ ≤ xs k := hxs_mono (Fin.le_def.mpr hge)
          linarith [(Finset.mem_filter.mp hk).2]
        have hcard_eq : (Finset.univ.filter (fun i : Fin n ↦ X i ≤ x)).card = t.card := by
          refine Finset.card_bij (fun i _ ↦ (Tuple.sort X).symm i) ?_ ?_ ?_
          · intro i hi
            refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
            simpa [xs] using (Finset.mem_filter.mp hi).2
          · intro a _ b _ hab; exact (Tuple.sort X).symm.injective hab
          · intro k hk
            exact ⟨Tuple.sort X k, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
              (Finset.mem_filter.mp hk).2⟩, (Tuple.sort X).symm_apply_apply k⟩
        have hcard_lt : (Finset.univ.filter (fun k : Fin n ↦ k.val < j₂.val)).card = j₂.val := by
          have hbij : (Finset.univ.filter (fun k : Fin n ↦ k.val < j₂.val)).card =
              (Finset.range j₂.val).card := by
            refine Finset.card_bij (fun k _ ↦ k.val) ?_ ?_ ?_
            · intro k hk; exact Finset.mem_range.mpr (Finset.mem_filter.mp hk).2
            · intro a _ b _ hab; exact Fin.ext hab
            · intro m hm
              rw [Finset.mem_range] at hm
              exact ⟨⟨m, lt_trans hm j₂.isLt⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hm⟩, rfl⟩
          rw [hbij, Finset.card_range]
        rw [hcard_eq]
        exact (Finset.card_le_card hsub_t).trans_eq hcard_lt
      have hdx := abs_le.mp (hKS x hx_mem)
      have hc_le : (n : ℝ)⁻¹ * ((Finset.univ.filter (fun i : Fin n ↦ X i ≤ x)).card : ℝ) ≤
          (j₂.val : ℝ) / (n : ℝ) := by
        rw [div_eq_inv_mul]
        exact mul_le_mul_of_nonneg_left (by exact_mod_cast hcard_x) (inv_nonneg.mpr hn_pos.le)
      linarith
    have hG_cont : ContinuousOn G (Set.Icc (0 : ℝ) 1) := by
      have hprim : ContinuousOn (fun x ↦ G 0 + ∫ t in (0 : ℝ)..x, g t) (Set.Icc (0 : ℝ) 1) := by
        refine continuousOn_const.add ?_
        have h1 := intervalIntegral.continuousOn_primitive_interval' hg_int
          (Set.left_mem_uIcc (a := (0 : ℝ)) (b := 1))
        rwa [Set.uIcc_of_le (zero_le_one' ℝ)] at h1
      exact hprim.congr fun x hx ↦ by linarith [hG 0 x le_rfl hx.1 hx.2]
    have hG2_ub : G (xs j₂) ≤ (j₂.val : ℝ) / (n : ℝ) + D := by
      have hm_bounds : ∀ m : ℕ, 0 < xs j₂ / ((m + 2 : ℕ) : ℝ) ∧
          xs j₂ / ((m + 2 : ℕ) : ℝ) ≤ xs j₂ := fun m ↦ by
        have hm2 : (2 : ℝ) ≤ ((m + 2 : ℕ) : ℝ) := by exact_mod_cast (by omega : 2 ≤ m + 2)
        exact ⟨div_pos h2_pos (by linarith), div_le_self h2_pos.le (by linarith)⟩
      have htend : Tendsto (fun m : ℕ ↦ xs j₂ - xs j₂ / ((m + 2 : ℕ) : ℝ)) atTop
          (𝓝[Set.Icc (0 : ℝ) 1] (xs j₂)) := by
        rw [tendsto_nhdsWithin_iff]
        refine ⟨?_, Eventually.of_forall fun m ↦ ⟨by linarith [(hm_bounds m).2],
            by linarith [(hm_bounds m).1, h2_mem.2]⟩⟩
        have hdiv :=
          (tendsto_const_div_atTop_nhds_zero_nat (xs j₂)).comp (tendsto_add_atTop_nat 2)
        simpa using tendsto_const_nhds.sub hdiv
      refine le_of_tendsto ((hG_cont (xs j₂) h2_mem).tendsto.comp htend)
        (Eventually.of_forall fun m ↦ hG_lt_ub _ (by linarith [(hm_bounds m).2])
          (by linarith [(hm_bounds m).1]))
    rw [le_div_iff₀ hg_min, mul_comm]
    have hdiff_le : (j₂.val : ℝ) / (n : ℝ) - ((j₁.val + 1 : ℕ) : ℝ) / (n : ℝ) ≤
        ((j₂.val - j₁.val : ℕ) : ℝ) / (n : ℝ) := by
      have hj_le : j₁.val ≤ j₂.val := hj
      rw [Nat.cast_sub hj_le, Nat.cast_add, Nat.cast_one]
      have : ((j₂.val : ℝ) - ((j₁.val : ℝ) + 1)) / (n : ℝ) ≤
          ((j₂.val : ℝ) - (j₁.val : ℝ)) / (n : ℝ) := by gcongr; linarith
      linarith [sub_div (j₂.val : ℝ) ((j₁.val : ℝ) + 1) (n : ℝ)]
    linarith

/-- Deterministic upper bound on the number of sample points falling in $(a, b]$ from empirical
CDF discrepancy $D$. -/
theorem card_mem_Ioc_le_of_cdf_dist {n : ℕ} (hn : 0 < n) {a b D : ℝ} (hab : a ≤ b)
    {G : ℝ → ℝ} {X : Fin n → ℝ}
    (hKS_a : |(n : ℝ)⁻¹ * ((Finset.univ.filter (fun i : Fin n ↦ X i ≤ a)).card : ℝ) - G a| ≤ D)
    (hKS_b : |(n : ℝ)⁻¹ * ((Finset.univ.filter (fun i : Fin n ↦ X i ≤ b)).card : ℝ) - G b| ≤ D) :
    ((Finset.univ.filter (fun i : Fin n ↦ a < X i ∧ X i ≤ b)).card : ℝ) ≤
      (n : ℝ) * (G b - G a + 2 * D) := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have ha := abs_le.mp hKS_a; have hb := abs_le.mp hKS_b
  rw [← inv_mul_le_iff₀ hn_pos, card_filter_Ioc_eq_sub X hab, mul_sub]; linarith

/-- Deterministic lower bound on the number of sample points falling in $(a, b]$ from empirical
CDF discrepancy $D$. -/
theorem le_card_mem_Ioc_of_cdf_dist {n : ℕ} (hn : 0 < n) {a b D : ℝ} (hab : a ≤ b)
    {G : ℝ → ℝ} {X : Fin n → ℝ}
    (hKS_a : |(n : ℝ)⁻¹ * ((Finset.univ.filter (fun i : Fin n ↦ X i ≤ a)).card : ℝ) - G a| ≤ D)
    (hKS_b : |(n : ℝ)⁻¹ * ((Finset.univ.filter (fun i : Fin n ↦ X i ≤ b)).card : ℝ) - G b| ≤ D) :
    (n : ℝ) * (G b - G a - 2 * D) ≤
      ((Finset.univ.filter (fun i : Fin n ↦ a < X i ∧ X i ≤ b)).card : ℝ) := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have ha := abs_le.mp hKS_a; have hb := abs_le.mp hKS_b
  rw [← le_inv_mul_iff₀ hn_pos, card_filter_Ioc_eq_sub X hab, mul_sub]; linarith

/-- **Almost-sure injectivity of independent atomless samples**: if $(X_i)_{i \in \mathbb{N}}$ are
pairwise independent measurable real random variables whose marginal laws have no atoms
(`NullSingletonClass`), then almost surely every finite prefix $i \mapsto X_i(\omega)$ on
$\mathrm{Fin}\,n$ is injective. -/
theorem ae_injective_of_nullSingletonClass [IsProbabilityMeasure μ]
    {X : ℕ → Ω → ℝ} (hX : ∀ i, Measurable (X i))
    (hindep : Pairwise fun i j ↦ IndepFun (X i) (X j) μ)
    (hatom : ∀ i, NullSingletonClass (μ.map (X i))) :
    ∀ᵐ ω ∂μ, ∀ n : ℕ, Function.Injective (fun i : Fin n ↦ X i.val ω) := by
  have hpair : ∀ i j : ℕ, i ≠ j → ∀ᵐ ω ∂μ, X i ω ≠ X j ω := fun i j hij ↦ by
    rw [ae_iff]; simp only [not_not]
    have hdiag : MeasurableSet {p : ℝ × ℝ | p.1 = p.2} :=
      (isClosed_eq continuous_fst continuous_snd).measurableSet
    have hpre : {ω | X i ω = X j ω} = (fun ω ↦ (X i ω, X j ω)) ⁻¹' {p : ℝ × ℝ | p.1 = p.2} := rfl
    rw [hpre, ← Measure.map_apply ((hX i).prodMk (hX j)) hdiag,
      (hindep hij).map_prod_eq_prod_map_map (hX i).aemeasurable (hX j).aemeasurable]
    have : IsProbabilityMeasure (μ.map (X i)) :=
      (Measure.isProbabilityMeasure_map_iff (hX i).aemeasurable).mpr inferInstance
    have : IsProbabilityMeasure (μ.map (X j)) :=
      (Measure.isProbabilityMeasure_map_iff (hX j).aemeasurable).mpr inferInstance
    have : NullSingletonClass (μ.map (X j)) := hatom j
    rw [Measure.prod_apply hdiag, lintegral_eq_zero_iff (measurable_measure_prodMk_left hdiag)]
    refine ae_of_all _ fun x ↦ ?_
    change (μ.map (X j)) (Prod.mk x ⁻¹' {p : ℝ × ℝ | p.1 = p.2}) = 0
    rw [show Prod.mk x ⁻¹' {p : ℝ × ℝ | p.1 = p.2} = {x} by ext y; simp [eq_comm],
      measure_singleton]
  have hall : ∀ᵐ ω ∂μ, ∀ i j : ℕ, i ≠ j → X i ω ≠ X j ω := by
    rw [ae_all_iff]; intro i; rw [ae_all_iff]; intro j
    by_cases hij : i = j
    · exact ae_of_all _ fun _ h ↦ (h hij).elim
    · filter_upwards [hpair i j hij] with ω hω _ using hω
  filter_upwards [hall] with ω hω n a b hab
  by_contra hne
  exact hω a.val b.val (Fin.val_ne_of_ne hne) hab

end AlmostSureRates

end Papers.arxiv_2303_17988
