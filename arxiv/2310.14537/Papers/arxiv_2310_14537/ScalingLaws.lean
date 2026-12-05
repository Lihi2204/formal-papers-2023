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

public import PaperLib.Probability.Distributions.PoissonOrder.MedianMode
public import Papers.arxiv_2310_14537.Foundations
public import Papers.arxiv_2310_14537.MedianEquation

/-!
# Breakpoint ($\nu = k$) and Scaling Laws for the Median of the Poisson Distribution of Order $k$

This module formalizes Sections 4, 5, and 6 (`\label{sec:median_eq_k}`,
`\label{sec:median_scaling1}`, `\label{sec:median_scaling2}`) of S. R. Mane, *Scaling behavior for
the median of the Poisson distribution of order $k$* (`arXiv:2310.14537`):

- **Section 4 ($\nu = k$ breakpoint)**: exact mean formula $\mu_{\nu,*} = \kappa(k)\lambda_{\nu,*}$,
  two-sided $O(1/k)$ bounds $\frac{1}{k} \le \lambda_{k,*} \le \frac{6}{k}$ (via Markov's and
  Chebyshev's inequalities) and $\frac{k+1}{2} \le \mu_{k,*} \le 3(k+1)$, together with the
  breakpoint excess $\Delta_k = \mu_{k,*} - k$ and its Laurent fit residual;
- **Section 5 (Scaling of median I)**: exact $k$-invariant normalized value
  $\frac{\mu_{0,*}}{k + 1} = \frac{\ln 2}{2}$ at $\nu = 0$, the identity
  $\frac{\mu_{\nu,*}}{k + 1} = \frac{k}{2}\lambda_{\nu,*}$, uniform bounds
  $\frac{\ln 2}{2} \le \frac{\mu_{\nu,*}}{k + 1} \le 3$ across the unit interval
  $\nu / k \in [0, 1]$, and exact vanishing of the cubic residual at $\nu = 0$;
- **Section 6 (Scaling of median II)**: exact integer-mean parameterization
  $\mu_k(n/\kappa) = n$, the $\lambda < 1 \iff n < \kappa$ regime characterization, the base
  median $\nu_{\mathrm{base}} = n - \lfloor(k + 4)/8\rfloor$, and the rigorous left-edge limit
  $\lim_{k \to \infty} (\nu_{\mathrm{base}}(k, n_0(k)) - \nu_k(n_0(k)/\kappa))/k
  = \frac{\ln 2}{2} - \frac{1}{8}$
  at the zero-median boundary $n_0(k) = \lfloor\frac{1}{2}(k + 1)\ln 2\rfloor$.

## Main declarations

- `Papers.«arxiv-2310.14537».median_rate_at_k_bounds`,
  `Papers.«arxiv-2310.14537».medianThresholdMean_at_k_bounds`,
  `Papers.«arxiv-2310.14537».medianBreakDiff_eq_fit_add_residual`: two-sided $1/k$ scaling of
  $\lambda_{k,*}$, linear scaling of $\mu_{k,*}$, and residual decomposition of $\Delta_k$.
- `Papers.«arxiv-2310.14537».scaledThresholdMean_zero`,
  `Papers.«arxiv-2310.14537».scaledThresholdMean_eq_half_k_mul_rate`,
  `Papers.«arxiv-2310.14537».scaledThresholdMean_bounds_on_unit_interval`,
  `Papers.«arxiv-2310.14537».scaledMeanResidual_zero`: exact value at $\nu = 0$ and uniform
  bounds for $\mu_{\nu,*}/(k + 1)$ on $\nu/k \in [0, 1]$.
- `Papers.«arxiv-2310.14537».mean_at_integerMeanRate`,
  `Papers.«arxiv-2310.14537».integerMeanRate_lt_one_iff`,
  `Papers.«arxiv-2310.14537».zero_median_at_left_edge`,
  `Papers.«arxiv-2310.14537».tendsto_left_edge_scaledBaseMedianDiff`: integer-mean regime
  identities and the exact left-edge limit $\frac{\ln 2}{2} - \frac{1}{8}$ of
  $(\nu_{\mathrm{base}} - \nu)/k$.

## Source correspondence

- `CC23_10.tex` (`arXiv:2310.14537`):
  - Section 4 (`\label{sec:median_eq_k}`, lines 332–370): `median_rate_at_k_bounds`,
    `medianThresholdMean_at_k_bounds`, `medianBreakDiff_eq_fit_add_residual`.
  - Section 5 (`\label{sec:median_scaling1}`, lines 373–424): `scaledThresholdMean_zero`,
    `scaledThresholdMean_eq_half_k_mul_rate`, `scaledThresholdMean_bounds_on_unit_interval`,
    `scaledMeanResidual_zero`.
  - Section 6 (`\label{sec:median_scaling2}`, lines 428–466): `mean_at_integerMeanRate`,
    `integerMeanRate_lt_one_iff`, `zero_median_at_left_edge`,
    `tendsto_left_edge_scaledBaseMedianDiff`.
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Real Set
open scoped BigOperators NNReal Nat Topology

namespace Papers.arxiv_2310_14537

/-! ### Private Chebyshev bound and floor-division asymptotic helpers -/

private lemma chebyshev_Iic_le (k : ℕ) (r : ℝ≥0) {c : ℝ}
    (hkc : (k : ℝ) ≤ c) (hc : c < meanPoissonOrder k r) :
    (meanPoissonOrder k r - c) ^ 2 * (poissonOrderMeasure k r).real (Set.Iic k) ≤
      varPoissonOrder k r := by
  let μ := poissonOrderMeasure k r
  let m : ℝ := meanPoissonOrder k r
  have hint_sq : Integrable (fun n : ℕ ↦ ((n : ℝ) - m) ^ 2) μ := by
    have hmem := (memLp_two_natCast_poissonOrderMeasure k r).sub (memLp_const m)
    simpa only [Pi.sub_apply] using hmem.integrable_sq
  have hvar : ∫ n : ℕ, ((n : ℝ) - m) ^ 2 ∂μ = varPoissonOrder k r := by
    rw [varPoissonOrder_def,
      variance_eq_integral (Measurable.of_discrete.aemeasurable)]
    rfl
  have hind_int : Integrable
      (Set.indicator (Set.Iic k) (fun _ : ℕ ↦ (m - c) ^ 2)) μ :=
    (integrable_const ((m - c) ^ 2)).indicator measurableSet_Iic
  have hle : ∀ n : ℕ,
      Set.indicator (Set.Iic k) (fun _ : ℕ ↦ (m - c) ^ 2) n ≤ ((n : ℝ) - m) ^ 2 := by
    intro n
    by_cases hn : n ∈ Set.Iic k
    · rw [Set.indicator_of_mem hn]
      have hnk : (n : ℝ) ≤ (k : ℝ) := Nat.cast_le.mpr hn
      have h1 : 0 ≤ m - c := sub_nonneg.mpr hc.le
      have h2 : m - c ≤ m - (n : ℝ) := sub_le_sub_left (hnk.trans hkc) m
      nlinarith
    · rw [Set.indicator_of_notMem hn]
      exact sq_nonneg _
  calc
    (m - c) ^ 2 * μ.real (Set.Iic k)
        = ∫ n : ℕ, Set.indicator (Set.Iic k) (fun _ : ℕ ↦ (m - c) ^ 2) n ∂μ := by
          rw [integral_indicator_const _ measurableSet_Iic, smul_eq_mul, mul_comm]
    _ ≤ ∫ n : ℕ, ((n : ℝ) - m) ^ 2 ∂μ := integral_mono hind_int hint_sq hle
    _ = varPoissonOrder k r := hvar

private lemma tendsto_floor_mul_div_self {c : ℝ} (hc : 0 ≤ c) :
    Filter.Tendsto (fun k : ℕ ↦ (⌊((k : ℝ) + 1) * c⌋₊ : ℝ) / (k : ℝ))
      Filter.atTop (nhds c) := by
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le'
    (g := fun k : ℕ ↦ (((k : ℝ) + 1) * c - 1) / (k : ℝ))
    (h := fun k : ℕ ↦ (((k : ℝ) + 1) * c) / (k : ℝ)) ?_ ?_ ?_ ?_
  · have h1 : Filter.Tendsto (fun k : ℕ ↦ (1 + 1 / (k : ℝ)) * c - 1 / (k : ℝ))
        Filter.atTop (nhds ((1 + 0) * c - 0)) :=
      ((tendsto_const_nhds.add
        (tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop)).mul_const c).sub
        (tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop)
    rw [add_zero, one_mul, sub_zero] at h1
    refine h1.congr' (eventually_atTop.mpr ⟨1, fun k hk ↦ ?_⟩)
    have hk0 : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    field_simp [hk0]
  · have h2 : Filter.Tendsto (fun k : ℕ ↦ (1 + 1 / (k : ℝ)) * c)
        Filter.atTop (nhds ((1 + 0) * c)) :=
      (tendsto_const_nhds.add
        (tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop)).mul_const c
    rw [add_zero, one_mul] at h2
    refine h2.congr' (eventually_atTop.mpr ⟨1, fun k hk ↦ ?_⟩)
    have hk0 : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    field_simp [hk0]
  · refine eventually_atTop.mpr ⟨1, fun k hk ↦ ?_⟩
    have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk
    have hnn : 0 ≤ ((k : ℝ) + 1) * c := by positivity
    have hlt := Nat.lt_floor_add_one (((k : ℝ) + 1) * c)
    exact div_le_div_of_nonneg_right (by linarith) hk_pos.le
  · refine eventually_atTop.mpr ⟨1, fun k hk ↦ ?_⟩
    have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk
    have hnn : 0 ≤ ((k : ℝ) + 1) * c := by positivity
    exact div_le_div_of_nonneg_right (Nat.floor_le hnn) hk_pos.le

private lemma tendsto_add_four_div_eight_div_self :
    Filter.Tendsto (fun k : ℕ ↦ (((k + 4) / 8 : ℕ) : ℝ) / (k : ℝ))
      Filter.atTop (nhds (1 / 8 : ℝ)) := by
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le'
    (g := fun k : ℕ ↦ ((k : ℝ) - 4) / (8 * (k : ℝ)))
    (h := fun k : ℕ ↦ ((k : ℝ) + 4) / (8 * (k : ℝ))) ?_ ?_ ?_ ?_
  · have h1 : Filter.Tendsto (fun k : ℕ ↦ 1 / 8 - 4 / (8 * (k : ℝ)))
        Filter.atTop (nhds (1 / 8 - 0)) :=
      tendsto_const_nhds.sub (tendsto_const_nhds.div_atTop
        (Filter.Tendsto.const_mul_atTop (by norm_num) tendsto_natCast_atTop_atTop))
    rw [sub_zero] at h1
    refine h1.congr' (eventually_atTop.mpr ⟨1, fun k hk ↦ ?_⟩)
    have hk0 : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    field_simp [hk0]
  · have h2 : Filter.Tendsto (fun k : ℕ ↦ 1 / 8 + 4 / (8 * (k : ℝ)))
        Filter.atTop (nhds (1 / 8 + 0)) :=
      tendsto_const_nhds.add (tendsto_const_nhds.div_atTop
        (Filter.Tendsto.const_mul_atTop (by norm_num) tendsto_natCast_atTop_atTop))
    rw [add_zero] at h2
    refine h2.congr' (eventually_atTop.mpr ⟨1, fun k hk ↦ ?_⟩)
    have hk0 : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    field_simp [hk0]
  · refine eventually_atTop.mpr ⟨1, fun k hk ↦ ?_⟩
    have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk
    have hnat : k ≤ 8 * ((k + 4) / 8) + 4 := by omega
    have hreal : (k : ℝ) ≤ 8 * (((k + 4) / 8 : ℕ) : ℝ) + 4 := by exact_mod_cast hnat
    rw [div_le_div_iff₀ (by positivity) hk_pos]
    nlinarith
  · refine eventually_atTop.mpr ⟨1, fun k hk ↦ ?_⟩
    have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk
    have hnat : 8 * ((k + 4) / 8) ≤ k + 4 := Nat.mul_div_le (k + 4) 8
    have hreal : 8 * (((k + 4) / 8 : ℕ) : ℝ) ≤ (k : ℝ) + 4 := by exact_mod_cast hnat
    rw [div_le_div_iff₀ hk_pos (by positivity)]
    nlinarith

/-! ### Section 4 (`\label{sec:median_eq_k}`): $\nu = k$ breakpoint and $O(1/k)$ scaling -/

/-- Section 4 (`CC23_10.tex:344`, `362`): for every order $k \ge 1$, the threshold rate
$\lambda_{k,*}$ at the breakpoint $\nu = k$ scales as $\Theta(1/k)$:
$\frac{1}{k} \le \lambda_{k,*} \le \frac{6}{k}$. -/
theorem median_rate_at_k_bounds {k : ℕ} (hk : 1 ≤ k) :
    1 / (k : ℝ) ≤ (poissonOrderMedianRate k k : ℝ) ∧
      (poissonOrderMedianRate k k : ℝ) ≤ 6 / (k : ℝ) := by
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk
  have hlo : 1 / (k : ℝ) ≤ (poissonOrderMedianRate k k : ℝ) := by
    have hm := div_le_coe_poissonOrderMedianRate hk k
    have heq : (((k + 1 : ℕ) : ℝ)) / ((k : ℝ) * ((k : ℝ) + 1)) = 1 / (k : ℝ) := by
      push_cast
      field_simp [hk_pos.ne']
    rwa [heq] at hm
  let r₀ : ℝ≥0 := ⟨6 / (k : ℝ), by positivity⟩
  have hm0 : meanPoissonOrder k r₀ = 3 * ((k : ℝ) + 1) := by
    rw [meanPoissonOrder_eq_kappa_mul, kappa_def]
    change (k : ℝ) * ((k : ℝ) + 1) / 2 * (6 / (k : ℝ)) = 3 * ((k : ℝ) + 1)
    field_simp [hk_pos.ne']
    ring
  have hv0 : varPoissonOrder k r₀ = ((k : ℝ) + 1) * (2 * (k : ℝ) + 1) := by
    rw [varPoissonOrder_eq]
    change (k : ℝ) * ((k : ℝ) + 1) * (2 * (k : ℝ) + 1) / 6 * (6 / (k : ℝ)) =
      ((k : ℝ) + 1) * (2 * (k : ℝ) + 1)
    field_simp [hk_pos.ne']
  have hcheb := chebyshev_Iic_le k r₀ (c := (k : ℝ)) le_rfl (by linarith)
  rw [hm0, hv0] at hcheb
  have hdiff : 3 * ((k : ℝ) + 1) - (k : ℝ) = 2 * (k : ℝ) + 3 := by ring
  rw [hdiff] at hcheb
  have hsq_pos : (0 : ℝ) < (2 * (k : ℝ) + 3) ^ 2 := by positivity
  have hvar_lt : ((k : ℝ) + 1) * (2 * (k : ℝ) + 1) < (2 * (k : ℝ) + 3) ^ 2 / 2 := by nlinarith
  have hcdf_lt : (poissonOrderMeasure k r₀).real (Set.Iic k) < 1 / 2 := by nlinarith
  have hmed_gt : k < poissonOrderMedian k r₀ := (lt_poissonOrderMedian_iff k r₀ k).mpr hcdf_lt
  have hr_lt : poissonOrderMedianRate k k < r₀ :=
    (lt_poissonOrderMedian_iff_rate_lt hk r₀ k).mp hmed_gt
  exact ⟨hlo, (NNReal.coe_lt_coe.mpr hr_lt).le⟩

/-- Section 4 (`CC23_10.tex:345`): at the breakpoint $\nu = k$, the threshold mean
$\mu_{k,*} = \kappa(k)\lambda_{k,*}$ grows linearly in $k$:
$\frac{k + 1}{2} \le \mu_{k,*} \le 3(k + 1)$. -/
theorem medianThresholdMean_at_k_bounds {k : ℕ} (hk : 1 ≤ k) :
    ((k : ℝ) + 1) / 2 ≤ medianThresholdMean k k ∧
      medianThresholdMean k k ≤ 3 * ((k : ℝ) + 1) := by
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk
  obtain ⟨hlo, hhi⟩ := median_rate_at_k_bounds hk
  rw [medianThresholdMean_eq_kappa_mul, kappa_def]
  have hκ_pos : 0 ≤ (k : ℝ) * ((k : ℝ) + 1) / 2 := by positivity
  refine ⟨?_, ?_⟩
  · calc
      ((k : ℝ) + 1) / 2
          = ((k : ℝ) * ((k : ℝ) + 1) / 2) * (1 / (k : ℝ)) := by field_simp [hk_pos.ne']
      _ ≤ ((k : ℝ) * ((k : ℝ) + 1) / 2) * (poissonOrderMedianRate k k : ℝ) :=
          mul_le_mul_of_nonneg_left hlo hκ_pos
  · calc
      ((k : ℝ) * ((k : ℝ) + 1) / 2) * (poissonOrderMedianRate k k : ℝ)
          ≤ ((k : ℝ) * ((k : ℝ) + 1) / 2) * (6 / (k : ℝ)) :=
            mul_le_mul_of_nonneg_left hhi hκ_pos
      _ = 3 * ((k : ℝ) + 1) := by field_simp [hk_pos.ne']; ring

/-- Exact decomposition of the $\nu = k$ breakpoint difference (`CC23_10.tex:354`, `358`, `365`):
$\mu_{k,*} - k = \Delta_k^{\mathrm{fit}} + \mathrm{residual}_k$. -/
theorem medianBreakDiff_eq_fit_add_residual (k : ℕ) :
    medianThresholdMean k k - (k : ℝ) = medianBreakDiffFit k + medianBreakDiffResidual k := by
  rw [medianBreakDiffResidual_def, medianBreakDiff_def]
  ring

/-! ### Section 5 (`\label{sec:median_scaling1}`): scaling of $\mu_{\nu,*}/(k + 1)$ on $[0, 1]$ -/

/-- Section 5 (`CC23_10.tex:379-380`): at $\nu = 0$, the scaled threshold mean equals
$\frac{\mu_{0,*}}{k + 1} = \frac{\ln 2}{2}$ identically for every $k \ge 1$. -/
theorem scaledThresholdMean_zero {k : ℕ} (hk : 1 ≤ k) :
    scaledThresholdMean k 0 = Real.log 2 / 2 := by
  rw [scaledThresholdMean_def, medianThresholdMean_eq_kappa_mul, kappa_def,
    coe_poissonOrderMedianRate_zero hk]
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk
  have hk1_ne : (k : ℝ) + 1 ≠ 0 := by linarith
  field_simp [hk_pos.ne', hk1_ne]

/-- Exact relation $\frac{\mu_{\nu,*}}{k + 1} = \frac{k}{2}\lambda_{\nu,*}$ for all $k, \nu$. -/
theorem scaledThresholdMean_eq_half_k_mul_rate (k ν : ℕ) :
    scaledThresholdMean k ν = (k : ℝ) / 2 * (poissonOrderMedianRate k ν : ℝ) := by
  rw [scaledThresholdMean_def, medianThresholdMean_eq_kappa_mul, kappa_def]
  have hk1_ne : (k : ℝ) + 1 ≠ 0 := by positivity
  field_simp [hk1_ne]

/-- Uniform bounds on the unit interval $\nu / k \in [0, 1]$: for every $1 \le k$ and
$0 \le \nu \le k$, $\frac{\ln 2}{2} \le \frac{\mu_{\nu,*}}{k + 1} \le 3$. -/
theorem scaledThresholdMean_bounds_on_unit_interval {k ν : ℕ} (hk : 1 ≤ k) (hν : ν ≤ k) :
    Real.log 2 / 2 ≤ scaledThresholdMean k ν ∧ scaledThresholdMean k ν ≤ 3 := by
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk
  have hmono := (strictMono_poissonOrderMedianRate hk).monotone
  have hlo_rate : (poissonOrderMedianRate k 0 : ℝ) ≤ (poissonOrderMedianRate k ν : ℝ) :=
    NNReal.coe_le_coe.mpr (hmono (Nat.zero_le ν))
  have hhi_rate : (poissonOrderMedianRate k ν : ℝ) ≤ (poissonOrderMedianRate k k : ℝ) :=
    NNReal.coe_le_coe.mpr (hmono hν)
  have hlo : scaledThresholdMean k 0 ≤ scaledThresholdMean k ν := by
    rw [scaledThresholdMean_eq_half_k_mul_rate, scaledThresholdMean_eq_half_k_mul_rate]
    exact mul_le_mul_of_nonneg_left hlo_rate (by positivity)
  rw [scaledThresholdMean_zero hk] at hlo
  have hhi : scaledThresholdMean k ν ≤ 3 := by
    rw [scaledThresholdMean_eq_half_k_mul_rate]
    calc
      (k : ℝ) / 2 * (poissonOrderMedianRate k ν : ℝ)
          ≤ (k : ℝ) / 2 * (poissonOrderMedianRate k k : ℝ) :=
            mul_le_mul_of_nonneg_left hhi_rate (by positivity)
      _ ≤ (k : ℝ) / 2 * (6 / (k : ℝ)) :=
            mul_le_mul_of_nonneg_left (median_rate_at_k_bounds hk).2 (by positivity)
      _ = 3 := by field_simp [hk_pos.ne']; ring
  exact ⟨hlo, hhi⟩

/-- Exact vanishing of the cubic residual (`eq:nu1l_mu_series`, line 404) at $\nu = 0$ for every
$k \ge 1$. -/
theorem scaledMeanResidual_zero {k : ℕ} (hk : 1 ≤ k) :
    scaledMeanResidual k 0 = 0 := by
  rw [scaledMeanResidual_def, scaledThresholdMean_zero hk, scaledMeanCubicFit_def]
  simp

/-! ### Section 6 (`\label{sec:median_scaling2}`): integer-mean regime and left-edge limit -/

/-- Section 6 (`CC23_10.tex:184`, `434`): for $k \ge 1$ and $n \in \mathbb{N}$, setting
$\lambda = n / \kappa(k)$ yields exact integer mean $\mu_k(n / \kappa(k)) = n$. -/
theorem mean_at_integerMeanRate {k : ℕ} (hk : 1 ≤ k) (n : ℕ) :
    meanPoissonOrder k (integerMeanRate k n) = (n : ℝ) := by
  rw [meanPoissonOrder_eq_kappa_mul, coe_integerMeanRate]
  exact mul_div_cancel₀ _ (kappa_pos hk).ne'

/-- Regime equivalence (`CC23_10.tex:195`, `437`): for $k \ge 1$, $\lambda = n / \kappa(k) < 1$ if
and only if $n < \kappa(k)$ (and $\lambda \le 1 \iff n \le \kappa(k)$). -/
theorem integerMeanRate_lt_one_iff {k : ℕ} (hk : 1 ≤ k) (n : ℕ) :
    (integerMeanRate k n : ℝ) < 1 ↔ (n : ℝ) < kappa k := by
  rw [coe_integerMeanRate, div_lt_one (kappa_pos hk)]

/-- Remark (`CC23_10.tex:454-460`): at the integer-mean left edge
$n_0(k) = \lfloor \frac{1}{2}(k + 1)\ln 2 \rfloor$, the rate $n_0(k) / \kappa(k)$ lies at or below
$(\ln 2)/k$, so the median equals zero for every $k \ge 1$. -/
theorem zero_median_at_left_edge {k : ℕ} (hk : 1 ≤ k) :
    poissonOrderMedian k (integerMeanRate k ⌊((k : ℝ) + 1) * Real.log 2 / 2⌋₊) = 0 := by
  rw [poissonOrderMedian_eq_zero_iff hk, coe_integerMeanRate, kappa_def]
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk
  have hκ_pos : (0 : ℝ) < (k : ℝ) * ((k : ℝ) + 1) / 2 := by positivity
  have hnn : 0 ≤ ((k : ℝ) + 1) * Real.log 2 / 2 := by
    have : 0 ≤ Real.log 2 := Real.log_nonneg one_le_two
    positivity
  have hfl : (⌊((k : ℝ) + 1) * Real.log 2 / 2⌋₊ : ℝ) ≤ ((k : ℝ) + 1) * Real.log 2 / 2 :=
    Nat.floor_le hnn
  rw [div_le_div_iff₀ hκ_pos hk_pos]
  nlinarith

/-- Remark (`CC23_10.tex:457-460`): along the zero-median left edge
$n_0(k) = \lfloor \frac{1}{2}(k + 1)\ln 2 \rfloor$, the scaled difference
$(\nu_{\mathrm{base}}(k, n_0(k)) - \nu_k(n_0(k)/\kappa(k))) / k$ converges to
$\frac{\ln 2}{2} - \frac{1}{8}$ as $k \to \infty$. -/
theorem tendsto_left_edge_scaledBaseMedianDiff :
    Filter.Tendsto
      (fun k : ℕ ↦ scaledBaseMedianDiff k ⌊((k : ℝ) + 1) * Real.log 2 / 2⌋₊)
      Filter.atTop (nhds (Real.log 2 / 2 - 1 / 8)) := by
  have hdiff := (tendsto_floor_mul_div_self (c := Real.log 2 / 2)
    (div_nonneg (Real.log_nonneg one_le_two) (by norm_num))).sub
    tendsto_add_four_div_eight_div_self
  refine hdiff.congr' (eventually_atTop.mpr ⟨1, fun k hk ↦ ?_⟩)
  dsimp only
  rw [scaledBaseMedianDiff_def, baseMedian_def, zero_median_at_left_edge hk, mul_div_assoc]
  simp only [Int.ofNat_zero, sub_zero, Int.cast_sub, Int.cast_natCast]
  ring

end Papers.arxiv_2310_14537
