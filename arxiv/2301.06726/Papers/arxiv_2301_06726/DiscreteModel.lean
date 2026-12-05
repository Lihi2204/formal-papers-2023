module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Kotaro Sakuraba, Wataru Kurebayashi, Masato Hisakado, Shintaro Mori,
"Self-exciting negative binomial distribution process and critical properties of intensity
distribution", arXiv:2301.06726v2 (20230501.v2.2.tex), https://arxiv.org/abs/2301.06726.
Original paper copyright (c) 2023 the authors, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original authors
is implied. See README.md. -/

public import PaperLib.Probability.Distributions.BetaBinomialLimit

import TauCeti.Probability.Distributions.NegativeBinomial.Measurability
import TauCeti.Probability.Distributions.NegativeBinomial.Transforms

/-!
# Self-Exciting Negative Binomial Process: Discrete-Time Model and Phase Transition

This module formalizes the discrete-time self-exciting negative binomial distribution (DT-SE-NBD)
process with finite multi-exponential memory kernel, its multivariate stochastic difference
equation, its canonical Ionescu–Tulcea path measure, its conditional expectation and unconditional
mean recurrence, its phase transition at branching ratio `n = 1` (both for counts and for
conditional intensities), and its Pólya-urn double-scaling origin and Poisson limit.

## Main declarations

- **Discrete multi-exponential memory kernel**:
  `HawkesNBD.discreteExpKernel`, `HawkesNBD.discreteMemoryKernel`,
  `HawkesNBD.discreteExpKernel_pos`, `HawkesNBD.discreteExpKernel_nonneg`,
  `HawkesNBD.tsum_discreteExpKernel_eq_one`, `HawkesNBD.discreteMemoryKernel_nonneg`,
  `HawkesNBD.sum_mul_discreteMemoryKernel_eq`, `HawkesNBD.tsum_discreteMemoryKernel_eq_one`.
- **DT-SE-NBD state space and stochastic difference equation**:
  `HawkesNBD.dtExcessComponent`, `HawkesNBD.dtIntensity`, `HawkesNBD.dtExcessComponent_zero`,
  `HawkesNBD.dtExcessComponent_succ`, `HawkesNBD.dtExcessComponent_succ_sub`,
  `HawkesNBD.dtIntensity_zero`, `HawkesNBD.dtIntensity_eq_add_sum_memoryKernel`.
- **Canonical Ionescu–Tulcea process, conditional expectation, and phase transition**:
  `HawkesNBD.dtPrefixExtend`, `HawkesNBD.dtSeNbdKernel`, `HawkesNBD.dtSeNbdMeasure`,
  `HawkesNBD.isProbabilityMeasure_dtSeNbdMeasure`, `HawkesNBD.map_coord_zero_dtSeNbdMeasure`,
  `HawkesNBD.condDistrib_dtSeNbdMeasure`, `HawkesNBD.condDistrib_dtSeNbdMeasure_ae`,
  `HawkesNBD.integrable_coord_dtSeNbdMeasure`, `HawkesNBD.condExp_coord_succ_dtSeNbdMeasure`,
  `HawkesNBD.integral_coord_eq_integral_dtIntensity`,
  `HawkesNBD.integral_coord_dtSeNbdMeasure_recurrence`,
  `HawkesNBD.monotone_integral_coord_dtSeNbdMeasure`,
  `HawkesNBD.tendsto_integral_coord_dtSeNbdMeasure_subcritical`,
  `HawkesNBD.tendsto_integral_coord_dtSeNbdMeasure_critical_or_supercritical`,
  `HawkesNBD.tendsto_integral_dtIntensity_dtSeNbdMeasure_subcritical`,
  `HawkesNBD.tendsto_integral_dtIntensity_dtSeNbdMeasure_critical_or_supercritical`.
- **Multi-term Pólya urn double-scaling and DT-SE Poisson limits**:
  `HawkesNBD.polyaUrn_betaBinomial_real_singleton_tendsto`,
  `HawkesNBD.polyaUrn_betaBinomial_tvDist_tendsto`, `HawkesNBD.polyaUrn_pearson_correlation`,
  `HawkesNBD.dtSeNbd_real_singleton_tendsto_poisson`, `HawkesNBD.dtSeNbd_tvDist_tendsto_poisson`,
  `HawkesNBD.dtSeNbd_probabilityMeasure_tendsto_poisson`,
  `HawkesNBD.tendsto_tvDist_dtSeNbdKernel_poisson`.

## Source correspondence

- `20230501.v2.2.tex` (`\label{sec:model}`):
  - `\eqref{dmemory}`: `discreteExpKernel`, `discreteMemoryKernel`,
    `tsum_discreteExpKernel_eq_one`, `tsum_discreteMemoryKernel_eq_one`.
  - `\eqref{intensity}`: `dtExcessComponent`, `dtIntensity`, `dtIntensity_zero`,
    `dtIntensity_eq_add_sum_memoryKernel`.
  - `\eqref{NBD}`: `dtSeNbdKernel`, `dtSeNbdMeasure`, `isProbabilityMeasure_dtSeNbdMeasure`,
    `map_coord_zero_dtSeNbdMeasure`, `condDistrib_dtSeNbdMeasure`, `condDistrib_dtSeNbdMeasure_ae`.
  - Pólya urn double-scaling limit, Pearson correlation, and DT-SE Poisson limit (line 275):
    `polyaUrn_betaBinomial_real_singleton_tendsto`, `polyaUrn_betaBinomial_tvDist_tendsto`,
    `polyaUrn_pearson_correlation`, `dtSeNbd_real_singleton_tendsto_poisson`,
    `dtSeNbd_tvDist_tendsto_poisson`, `dtSeNbd_probabilityMeasure_tendsto_poisson`,
    `tendsto_tvDist_dtSeNbdKernel_poisson`.
  - Unconditional expectation recurrence and phase transition at `n = 1` (line 301):
    `condExp_coord_succ_dtSeNbdMeasure`, `integral_coord_eq_integral_dtIntensity`,
    `integral_coord_dtSeNbdMeasure_recurrence`, `monotone_integral_coord_dtSeNbdMeasure`,
    `tendsto_integral_coord_dtSeNbdMeasure_subcritical`,
    `tendsto_integral_coord_dtSeNbdMeasure_critical_or_supercritical`,
    `tendsto_integral_dtIntensity_dtSeNbdMeasure_subcritical`,
    `tendsto_integral_dtIntensity_dtSeNbdMeasure_critical_or_supercritical`.
  - `\eqref{MSDE}`: `dtExcessComponent_zero`, `dtExcessComponent_succ`,
    `dtExcessComponent_succ_sub`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2301_06726
namespace HawkesNBD

noncomputable section

open Filter MeasureTheory Preorder ProbabilityTheory Real Set
open scoped BigOperators ENNReal MeasureTheory NNReal Topology

/-! ### 1. Discrete multi-exponential memory kernel -/

/-- Single normalized discrete exponential kernel `h_t^k = (1 - exp (-1 / τ)) * exp (-t / τ)`. -/
def discreteExpKernel (τ : ℝ) (t : ℕ) : ℝ :=
  (1 - Real.exp (-1 / τ)) * Real.exp (-(t : ℝ) / τ)

/-- Definitional unfolding of `HawkesNBD.discreteExpKernel`. -/
theorem discreteExpKernel_def (τ : ℝ) (t : ℕ) :
    discreteExpKernel τ t = (1 - Real.exp (-1 / τ)) * Real.exp (-(t : ℝ) / τ) := rfl

/-- Evaluation of `discreteExpKernel` at `t = 0`. -/
@[simp, grind =]
theorem discreteExpKernel_zero (τ : ℝ) :
    discreteExpKernel τ 0 = 1 - Real.exp (-1 / τ) := by
  simp [discreteExpKernel]

/-- Shift recurrence `h_{t+1}^k = exp (-1 / τ) * h_t^k` for the discrete exponential kernel. -/
theorem discreteExpKernel_succ (τ : ℝ) (t : ℕ) :
    discreteExpKernel τ (t + 1) = Real.exp (-1 / τ) * discreteExpKernel τ t := by
  rw [discreteExpKernel_def, discreteExpKernel_def]
  have harg : -((t + 1 : ℕ) : ℝ) / τ = -1 / τ + -(t : ℝ) / τ := by
    push_cast
    ring
  rw [harg, Real.exp_add]
  ring

/-- Positivity of `discreteExpKernel τ t` for positive memory length `τ > 0`. -/
theorem discreteExpKernel_pos {τ : ℝ} (hτ : 0 < τ) (t : ℕ) :
    0 < discreteExpKernel τ t := by
  rw [discreteExpKernel_def]
  have hexp : Real.exp (-1 / τ) < 1 :=
    Real.exp_lt_one_iff.mpr (div_neg_of_neg_of_pos neg_one_lt_zero hτ)
  exact mul_pos (sub_pos.mpr hexp) (Real.exp_pos _)

/-- Nonnegativity of `discreteExpKernel τ t` for `τ ≥ 0`. -/
theorem discreteExpKernel_nonneg {τ : ℝ} (hτ : 0 ≤ τ) (t : ℕ) :
    0 ≤ discreteExpKernel τ t := by
  rcases hτ.eq_or_lt with rfl | hτ_pos
  · simp [discreteExpKernel]
  · exact (discreteExpKernel_pos hτ_pos t).le

/-- Geometric-series identity `HasSum (discreteExpKernel τ) 1` for `τ > 0`. -/
theorem hasSum_discreteExpKernel {τ : ℝ} (hτ : 0 < τ) :
    HasSum (discreteExpKernel τ) 1 := by
  have hr0 : 0 ≤ Real.exp (-1 / τ) := (Real.exp_pos _).le
  have hneg : -1 / τ < 0 := div_neg_of_neg_of_pos neg_one_lt_zero hτ
  have hr1 : Real.exp (-1 / τ) < 1 := Real.exp_lt_one_iff.mpr hneg
  have hgeom : HasSum (fun t : ℕ ↦ (Real.exp (-1 / τ)) ^ t) (1 - Real.exp (-1 / τ))⁻¹ :=
    hasSum_geometric_of_lt_one hr0 hr1
  have hmul := hgeom.mul_left (1 - Real.exp (-1 / τ))
  rw [mul_inv_cancel₀ (sub_pos.mpr hr1).ne'] at hmul
  refine hmul.congr_fun fun t ↦ ?_
  rw [discreteExpKernel_def, ← Real.exp_nat_mul]
  congr 2
  ring

/-- Summability of `discreteExpKernel τ` for `τ > 0`. -/
theorem summable_discreteExpKernel {τ : ℝ} (hτ : 0 < τ) :
    Summable (discreteExpKernel τ) :=
  (hasSum_discreteExpKernel hτ).summable

/-- Normalization `∑' t : ℕ, discreteExpKernel τ t = 1` for `τ > 0`. -/
theorem tsum_discreteExpKernel_eq_one {τ : ℝ} (hτ : 0 < τ) :
    ∑' t : ℕ, discreteExpKernel τ t = 1 :=
  (hasSum_discreteExpKernel hτ).tsum_eq

/-- Every finite partial sum of `discreteExpKernel τ` is at most `1` for `τ > 0`. -/
theorem sum_range_discreteExpKernel_le_one {τ : ℝ} (hτ : 0 < τ) (T : ℕ) :
    ∑ t ∈ Finset.range T, discreteExpKernel τ t ≤ 1 := by
  rw [← tsum_discreteExpKernel_eq_one hτ]
  exact (summable_discreteExpKernel hτ).sum_le_tsum (Finset.range T)
    (fun t _ ↦ discreteExpKernel_nonneg hτ.le t)

/-- Finite-mixture discrete memory kernel
`h_t = (∑ k, n_k * h_t^k) / (∑ k, n_k)`. -/
def discreteMemoryKernel {K : ℕ} (nVec τVec : Fin K → ℝ) (t : ℕ) : ℝ :=
  (∑ k, nVec k * discreteExpKernel (τVec k) t) / (∑ k, nVec k)

/-- Definitional unfolding of `HawkesNBD.discreteMemoryKernel`. -/
theorem discreteMemoryKernel_def {K : ℕ} (nVec τVec : Fin K → ℝ) (t : ℕ) :
    discreteMemoryKernel nVec τVec t =
      (∑ k, nVec k * discreteExpKernel (τVec k) t) / (∑ k, nVec k) := rfl

/-- Nonnegativity of `discreteMemoryKernel` when weights and memory lengths are nonnegative. -/
theorem discreteMemoryKernel_nonneg {K : ℕ} {nVec τVec : Fin K → ℝ}
    (hn : ∀ k, 0 ≤ nVec k) (hτ : ∀ k, 0 ≤ τVec k) (t : ℕ) :
    0 ≤ discreteMemoryKernel nVec τVec t := by
  rw [discreteMemoryKernel_def]
  exact div_nonneg
    (Finset.sum_nonneg fun k _ ↦ mul_nonneg (hn k) (discreteExpKernel_nonneg (hτ k) t))
    (Finset.sum_nonneg fun k _ ↦ hn k)

/-- Branching-ratio-weighted memory identity `(∑ k, n_k) * h_t = ∑ k, n_k * h_t^k`. -/
theorem sum_mul_discreteMemoryKernel_eq {K : ℕ} {nVec τVec : Fin K → ℝ}
    (hsum : ∑ k, nVec k ≠ 0) (t : ℕ) :
    (∑ k, nVec k) * discreteMemoryKernel nVec τVec t =
      ∑ k, nVec k * discreteExpKernel (τVec k) t := by
  rw [discreteMemoryKernel_def, mul_div_cancel₀ _ hsum]

/-- Series normalization `HasSum (discreteMemoryKernel nVec τVec) 1` when `0 < ∑ k, nVec k` and
all memory lengths are positive. -/
theorem hasSum_discreteMemoryKernel {K : ℕ} {nVec τVec : Fin K → ℝ}
    (hsum : 0 < ∑ k, nVec k) (hτ : ∀ k, 0 < τVec k) :
    HasSum (discreteMemoryKernel nVec τVec) 1 := by
  have hterm (k : Fin K) :
      HasSum (fun t : ℕ ↦ (nVec k / ∑ j, nVec j) * discreteExpKernel (τVec k) t)
        (nVec k / ∑ j, nVec j) := by
    simpa only [mul_one] using (hasSum_discreteExpKernel (hτ k)).mul_left (nVec k / ∑ j, nVec j)
  have hfin := hasSum_sum (s := Finset.univ) fun k _ ↦ hterm k
  have htot : ∑ k : Fin K, nVec k / ∑ j, nVec j = 1 := by
    rw [← Finset.sum_div, div_self hsum.ne']
  rw [htot] at hfin
  refine hfin.congr_fun fun t ↦ ?_
  rw [discreteMemoryKernel_def, Finset.sum_div]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  ring

/-- Summability of `discreteMemoryKernel nVec τVec`. -/
theorem summable_discreteMemoryKernel {K : ℕ} {nVec τVec : Fin K → ℝ}
    (hsum : 0 < ∑ k, nVec k) (hτ : ∀ k, 0 < τVec k) :
    Summable (discreteMemoryKernel nVec τVec) :=
  (hasSum_discreteMemoryKernel hsum hτ).summable

/-- Normalization `∑' t : ℕ, discreteMemoryKernel nVec τVec t = 1`. -/
theorem tsum_discreteMemoryKernel_eq_one {K : ℕ} {nVec τVec : Fin K → ℝ}
    (hsum : 0 < ∑ k, nVec k) (hτ : ∀ k, 0 < τVec k) :
    ∑' t : ℕ, discreteMemoryKernel nVec τVec t = 1 :=
  (hasSum_discreteMemoryKernel hsum hτ).tsum_eq

/-! ### 2. DT-SE-NBD state-space and multivariate stochastic difference equation -/

/-- The `k`-th excess intensity component `ẑ_t^k = n_k ∑_{s=0}^{t-1} h_{t-1-s}^k x_s`, where
`x : ℕ → ℕ` encodes `(X₁, X₂, ...)`. -/
def dtExcessComponent {K : ℕ} (nVec τVec : Fin K → ℝ) (x : ℕ → ℕ) (t : ℕ) (k : Fin K) : ℝ :=
  nVec k * ∑ s ∈ Finset.range t, discreteExpKernel (τVec k) (t - 1 - s) * (x s : ℝ)

/-- Definitional unfolding of `HawkesNBD.dtExcessComponent`. -/
theorem dtExcessComponent_def {K : ℕ} (nVec τVec : Fin K → ℝ) (x : ℕ → ℕ) (t : ℕ) (k : Fin K) :
    dtExcessComponent nVec τVec x t k =
      nVec k * ∑ s ∈ Finset.range t, discreteExpKernel (τVec k) (t - 1 - s) * (x s : ℝ) := rfl

/-- Initial vanishing `ẑ_0^k = 0`. -/
@[simp, grind =]
theorem dtExcessComponent_zero {K : ℕ} (nVec τVec : Fin K → ℝ) (x : ℕ → ℕ) (k : Fin K) :
    dtExcessComponent nVec τVec x 0 k = 0 := by
  simp [dtExcessComponent]

/-- Nonnegativity of `dtExcessComponent` under nonnegative weights and memory lengths. -/
theorem dtExcessComponent_nonneg {K : ℕ} {nVec τVec : Fin K → ℝ}
    (hn : ∀ k, 0 ≤ nVec k) (hτ : ∀ k, 0 ≤ τVec k) (x : ℕ → ℕ) (t : ℕ) (k : Fin K) :
    0 ≤ dtExcessComponent nVec τVec x t k := by
  rw [dtExcessComponent_def]
  exact mul_nonneg (hn k) (Finset.sum_nonneg fun s _ ↦
    mul_nonneg (discreteExpKernel_nonneg (hτ k) _) (Nat.cast_nonneg _))

/-- Prefix invariance of `dtExcessComponent nVec τVec x t k`: it depends only on `x s` for
`s < t`. -/
theorem dtExcessComponent_congr {K : ℕ} (nVec τVec : Fin K → ℝ) {x y : ℕ → ℕ} {t : ℕ}
    (hxy : ∀ s < t, x s = y s) (k : Fin K) :
    dtExcessComponent nVec τVec x t k = dtExcessComponent nVec τVec y t k := by
  rw [dtExcessComponent_def, dtExcessComponent_def]
  congr 1
  refine Finset.sum_congr rfl fun s hs ↦ ?_
  rw [hxy s (Finset.mem_range.mp hs)]

/-- Exact multiplicative recurrence
`ẑ_{t+1}^k = exp (-1 / τ_k) * ẑ_t^k + n_k * h_0^k * x_t`. -/
theorem dtExcessComponent_succ {K : ℕ} (nVec τVec : Fin K → ℝ) (x : ℕ → ℕ) (t : ℕ) (k : Fin K) :
    dtExcessComponent nVec τVec x (t + 1) k =
      Real.exp (-1 / τVec k) * dtExcessComponent nVec τVec x t k +
        nVec k * discreteExpKernel (τVec k) 0 * (x t : ℝ) := by
  rw [dtExcessComponent_def, Finset.sum_range_succ, dtExcessComponent_def]
  have hsub : t + 1 - 1 - t = 0 := by omega
  have hsum :
      ∑ s ∈ Finset.range t, discreteExpKernel (τVec k) (t + 1 - 1 - s) * (x s : ℝ) =
        Real.exp (-1 / τVec k) *
          ∑ s ∈ Finset.range t, discreteExpKernel (τVec k) (t - 1 - s) * (x s : ℝ) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun s hs ↦ ?_
    have hst : s < t := Finset.mem_range.mp hs
    have hidx : t + 1 - 1 - s = (t - 1 - s) + 1 := by omega
    rw [hidx, discreteExpKernel_succ]
    ring
  rw [hsum, hsub]
  ring

/-- Multivariate stochastic difference equation:
`ẑ_{t+1}^k - ẑ_t^k = (exp (-1 / τ_k) - 1) * ẑ_t^k + n_k * h_0^k * x_t`. -/
theorem dtExcessComponent_succ_sub {K : ℕ} (nVec τVec : Fin K → ℝ) (x : ℕ → ℕ) (t : ℕ)
    (k : Fin K) :
    dtExcessComponent nVec τVec x (t + 1) k - dtExcessComponent nVec τVec x t k =
      (Real.exp (-1 / τVec k) - 1) * dtExcessComponent nVec τVec x t k +
        nVec k * discreteExpKernel (τVec k) 0 * (x t : ℝ) := by
  rw [dtExcessComponent_succ]
  ring

/-- Conditional intensity `λ̂_t = ν₀ + ∑ k, ẑ_t^k` of the DT-SE-NBD process. -/
def dtIntensity {K : ℕ} (ν₀ : ℝ) (nVec τVec : Fin K → ℝ) (x : ℕ → ℕ) (t : ℕ) : ℝ :=
  ν₀ + ∑ k, dtExcessComponent nVec τVec x t k

/-- Definitional unfolding of `HawkesNBD.dtIntensity`. -/
theorem dtIntensity_def {K : ℕ} (ν₀ : ℝ) (nVec τVec : Fin K → ℝ) (x : ℕ → ℕ) (t : ℕ) :
    dtIntensity ν₀ nVec τVec x t = ν₀ + ∑ k, dtExcessComponent nVec τVec x t k := rfl

/-- Initial intensity `λ̂_0 = ν₀`. -/
@[simp, grind =]
theorem dtIntensity_zero {K : ℕ} (ν₀ : ℝ) (nVec τVec : Fin K → ℝ) (x : ℕ → ℕ) :
    dtIntensity ν₀ nVec τVec x 0 = ν₀ := by
  simp [dtIntensity]

/-- Nonnegativity of `dtIntensity` under nonnegative baseline, weights, and memory lengths. -/
theorem dtIntensity_nonneg {K : ℕ} {ν₀ : ℝ} {nVec τVec : Fin K → ℝ}
    (hν₀ : 0 ≤ ν₀) (hn : ∀ k, 0 ≤ nVec k) (hτ : ∀ k, 0 ≤ τVec k) (x : ℕ → ℕ) (t : ℕ) :
    0 ≤ dtIntensity ν₀ nVec τVec x t := by
  rw [dtIntensity_def]
  exact add_nonneg hν₀ (Finset.sum_nonneg fun k _ ↦ dtExcessComponent_nonneg hn hτ x t k)

/-- Prefix invariance of `dtIntensity ν₀ nVec τVec x t`: it depends only on `x s` for `s < t`. -/
theorem dtIntensity_congr {K : ℕ} (ν₀ : ℝ) (nVec τVec : Fin K → ℝ) {x y : ℕ → ℕ} {t : ℕ}
    (hxy : ∀ s < t, x s = y s) :
    dtIntensity ν₀ nVec τVec x t = dtIntensity ν₀ nVec τVec y t := by
  rw [dtIntensity_def, dtIntensity_def]
  congr 1
  refine Finset.sum_congr rfl fun k _ ↦ dtExcessComponent_congr nVec τVec hxy k

/-- Equivalent memory-kernel form of the intensity:
`λ̂_t = ν₀ + (∑ k, n_k) * ∑_{s=0}^{t-1} h_{t-1-s} * x_s` whenever `∑ k, n_k ≠ 0`. -/
theorem dtIntensity_eq_add_sum_memoryKernel {K : ℕ} (ν₀ : ℝ) {nVec τVec : Fin K → ℝ}
    (hsum : ∑ k, nVec k ≠ 0) (x : ℕ → ℕ) (t : ℕ) :
    dtIntensity ν₀ nVec τVec x t =
      ν₀ + (∑ k, nVec k) *
        ∑ s ∈ Finset.range t, discreteMemoryKernel nVec τVec (t - 1 - s) * (x s : ℝ) := by
  rw [dtIntensity_def]
  congr 1
  simp_rw [dtExcessComponent_def, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  rw [← mul_assoc, sum_mul_discreteMemoryKernel_eq hsum (t - 1 - s), Finset.sum_mul]
  refine Finset.sum_congr rfl fun k _ ↦ by ring

/-! ### 3. Canonical Ionescu–Tulcea construction of the DT-SE-NBD process -/

/-- Zero-extended path obtained from a finite trajectory prefix `u : Finset.Iic t → ℕ`. -/
def dtPrefixExtend (t : ℕ) (u : Finset.Iic t → ℕ) : ℕ → ℕ :=
  fun s ↦ if h : s ≤ t then u ⟨s, Finset.mem_Iic.mpr h⟩ else 0

/-- Definitional unfolding of `HawkesNBD.dtPrefixExtend`. -/
theorem dtPrefixExtend_def (t : ℕ) (u : Finset.Iic t → ℕ) (s : ℕ) :
    dtPrefixExtend t u s = if h : s ≤ t then u ⟨s, Finset.mem_Iic.mpr h⟩ else 0 := rfl

/-- Evaluation of `dtPrefixExtend` inside the prefix horizon `s ≤ t`. -/
@[simp, grind =]
theorem dtPrefixExtend_of_le {t s : ℕ} (hs : s ≤ t) (u : Finset.Iic t → ℕ) :
    dtPrefixExtend t u s = u ⟨s, Finset.mem_Iic.mpr hs⟩ := by
  simp [dtPrefixExtend, hs]

private lemma dtPrefixExtend_frestrictLe (t : ℕ) (x : ℕ → ℕ) {s : ℕ} (hs : s < t + 1) :
    dtPrefixExtend t (frestrictLe t x) s = x s := by
  rw [dtPrefixExtend_of_le (Nat.lt_succ_iff.mp hs)]
  rfl

private lemma measurable_dtPrefixExtend_eval (t s : ℕ) :
    Measurable fun u : Finset.Iic t → ℕ ↦ dtPrefixExtend t u s := by
  by_cases hs : s ≤ t
  · simp_rw [dtPrefixExtend_of_le hs]
    exact measurable_pi_apply (⟨s, Finset.mem_Iic.mpr hs⟩ : Finset.Iic t)
  · have hzero : (fun u : Finset.Iic t → ℕ ↦ dtPrefixExtend t u s) = fun _ ↦ 0 := by
      funext u
      simp [dtPrefixExtend, hs]
    rw [hzero]
    exact measurable_const

private lemma measurable_dtIntensity_prefix {K : ℕ} (ν₀ : ℝ) (nVec τVec : Fin K → ℝ) (t : ℕ) :
    Measurable fun u : Finset.Iic t → ℕ ↦
      dtIntensity ν₀ nVec τVec (dtPrefixExtend t u) (t + 1) := by
  simp_rw [dtIntensity_def, dtExcessComponent_def]
  refine measurable_const.add (Finset.measurable_sum Finset.univ fun k _ ↦ ?_)
  refine measurable_const.mul (Finset.measurable_sum (Finset.range (t + 1)) fun s _ ↦ ?_)
  exact measurable_const.mul ((measurable_from_top).comp (measurable_dtPrefixExtend_eval t s))

/-- One-step Markov transition kernel for `X_{t+2}` given `(X₁, ..., X_{t+1})` in the DT-SE-NBD
process. Outside the valid parameter domain `0 < ω, 0 ≤ ν₀, 0 ≤ nVec, 0 ≤ τVec`, it defaults
to `Measure.dirac 0` so that it is unconditionally a Markov kernel. -/
def dtSeNbdKernel {K : ℕ} (ν₀ ω : ℝ) (nVec τVec : Fin K → ℝ) (t : ℕ) :
    Kernel (Finset.Iic t → ℕ) ℕ where
  toFun u :=
    if 0 < ω ∧ 0 ≤ ν₀ ∧ (∀ k, 0 ≤ nVec k) ∧ (∀ k, 0 ≤ τVec k) then
      TauCeti.Probability.negativeBinomialMeasure
        (dtIntensity ν₀ nVec τVec (dtPrefixExtend t u) (t + 1) / ω) (1 / (ω + 1))
    else Measure.dirac 0
  measurable' := by
    by_cases h : 0 < ω ∧ 0 ≤ ν₀ ∧ (∀ k, 0 ≤ nVec k) ∧ (∀ k, 0 ≤ τVec k)
    · simp only [ite_eq_left h]
      exact TauCeti.Probability.measurable_negativeBinomialMeasure.comp
        (((measurable_dtIntensity_prefix ν₀ nVec τVec t).div_const ω).prodMk measurable_const)
    · simp only [ite_eq_right h]
      exact measurable_const

/-- Definitional evaluation of `HawkesNBD.dtSeNbdKernel`. -/
theorem dtSeNbdKernel_def {K : ℕ} (ν₀ ω : ℝ) (nVec τVec : Fin K → ℝ) (t : ℕ)
    (u : Finset.Iic t → ℕ) :
    dtSeNbdKernel ν₀ ω nVec τVec t u =
      if 0 < ω ∧ 0 ≤ ν₀ ∧ (∀ k, 0 ≤ nVec k) ∧ (∀ k, 0 ≤ τVec k) then
        TauCeti.Probability.negativeBinomialMeasure
          (dtIntensity ν₀ nVec τVec (dtPrefixExtend t u) (t + 1) / ω) (1 / (ω + 1))
      else Measure.dirac 0 := rfl

/-- Evaluation of `dtSeNbdKernel` in the valid parameter regime. -/
@[simp, grind =]
theorem dtSeNbdKernel_apply {K : ℕ} {ν₀ ω : ℝ} {nVec τVec : Fin K → ℝ}
    (hν₀ : 0 ≤ ν₀) (hω : 0 < ω) (hn : ∀ k, 0 ≤ nVec k) (hτ : ∀ k, 0 ≤ τVec k)
    (t : ℕ) (u : Finset.Iic t → ℕ) :
    dtSeNbdKernel ν₀ ω nVec τVec t u =
      TauCeti.Probability.negativeBinomialMeasure
        (dtIntensity ν₀ nVec τVec (dtPrefixExtend t u) (t + 1) / ω) (1 / (ω + 1)) := by
  rw [dtSeNbdKernel_def, ite_eq_left ⟨hω, hν₀, hn, hτ⟩]

/-- Evaluation of `dtSeNbdKernel` along the prefix restriction `frestrictLe t x` of a path `x`. -/
theorem dtSeNbdKernel_frestrictLe {K : ℕ} {ν₀ ω : ℝ} {nVec τVec : Fin K → ℝ}
    (hν₀ : 0 ≤ ν₀) (hω : 0 < ω) (hn : ∀ k, 0 ≤ nVec k) (hτ : ∀ k, 0 ≤ τVec k)
    (t : ℕ) (x : ℕ → ℕ) :
    dtSeNbdKernel ν₀ ω nVec τVec t (frestrictLe t x) =
      TauCeti.Probability.negativeBinomialMeasure
        (dtIntensity ν₀ nVec τVec x (t + 1) / ω) (1 / (ω + 1)) := by
  rw [dtSeNbdKernel_apply hν₀ hω hn hτ]
  congr 2
  exact dtIntensity_congr ν₀ nVec τVec fun s hs ↦ dtPrefixExtend_frestrictLe t x hs

/-- Every transition kernel `dtSeNbdKernel ν₀ ω nVec τVec t` is a Markov kernel. -/
instance isMarkovKernel_dtSeNbdKernel {K : ℕ} (ν₀ ω : ℝ) (nVec τVec : Fin K → ℝ) (t : ℕ) :
    IsMarkovKernel (dtSeNbdKernel ν₀ ω nVec τVec t) := by
  constructor
  intro u
  by_cases h : 0 < ω ∧ 0 ≤ ν₀ ∧ (∀ k, 0 ≤ nVec k) ∧ (∀ k, 0 ≤ τVec k)
  · rcases h with ⟨hω, hν₀, hn, hτ⟩
    rw [dtSeNbdKernel_apply hν₀ hω hn hτ]
    exact TauCeti.Probability.isProbabilityMeasure_negativeBinomialMeasure
      (div_nonneg (dtIntensity_nonneg hν₀ hn hτ _ _) hω.le)
      (one_div_pos.mpr (by linarith)) (div_le_one_of_le₀ (by linarith) (by linarith))
  · rw [dtSeNbdKernel_def, ite_eq_right h]
    infer_instance

/-- Canonical probability measure on path space `ℕ → ℕ` for the DT-SE-NBD process
`{X_{t+1}}_{t ≥ 0}`, constructed via Ionescu–Tulcea (`ProbabilityTheory.Kernel.trajMeasure`).
Outside `0 ≤ ν₀ ∧ 0 < ω ∧ (∀ k, 0 ≤ nVec k) ∧ (∀ k, 0 ≤ τVec k)`, the measure is totalized to
`0`. -/
def dtSeNbdMeasure {K : ℕ} (ν₀ ω : ℝ) (nVec τVec : Fin K → ℝ) : Measure (ℕ → ℕ) :=
  if h : 0 ≤ ν₀ ∧ 0 < ω ∧ (∀ k, 0 ≤ nVec k) ∧ (∀ k, 0 ≤ τVec k) then
    let _ : IsProbabilityMeasure
        (TauCeti.Probability.negativeBinomialMeasure (ν₀ / ω) (1 / (ω + 1))) :=
      TauCeti.Probability.isProbabilityMeasure_negativeBinomialMeasure
        (div_nonneg h.1 h.2.1.le)
        (one_div_pos.mpr (by linarith [h.2.1]))
        (div_le_one_of_le₀ (by linarith [h.2.1]) (by linarith [h.2.1]))
    ProbabilityTheory.Kernel.trajMeasure
      (TauCeti.Probability.negativeBinomialMeasure (ν₀ / ω) (1 / (ω + 1)))
      (dtSeNbdKernel ν₀ ω nVec τVec)
  else 0

/-- Definitional unfolding of `HawkesNBD.dtSeNbdMeasure` in the valid parameter regime. -/
theorem dtSeNbdMeasure_def {K : ℕ} {ν₀ ω : ℝ} {nVec τVec : Fin K → ℝ}
    (hν₀ : 0 ≤ ν₀) (hω : 0 < ω) (hn : ∀ k, 0 ≤ nVec k) (hτ : ∀ k, 0 ≤ τVec k) :
    let _ : IsProbabilityMeasure
        (TauCeti.Probability.negativeBinomialMeasure (ν₀ / ω) (1 / (ω + 1))) :=
      TauCeti.Probability.isProbabilityMeasure_negativeBinomialMeasure
        (div_nonneg hν₀ hω.le)
        (one_div_pos.mpr (by linarith))
        (div_le_one_of_le₀ (by linarith) (by linarith))
    dtSeNbdMeasure ν₀ ω nVec τVec =
      ProbabilityTheory.Kernel.trajMeasure
        (TauCeti.Probability.negativeBinomialMeasure (ν₀ / ω) (1 / (ω + 1)))
        (dtSeNbdKernel ν₀ ω nVec τVec) := by
  dsimp only
  rw [dtSeNbdMeasure, dite_eq_left ⟨hν₀, hω, hn, hτ⟩]

/-- Outside the valid parameter domain, `dtSeNbdMeasure` is totalized to the zero measure. -/
@[simp]
theorem dtSeNbdMeasure_eq_zero_of_invalid {K : ℕ} {ν₀ ω : ℝ} {nVec τVec : Fin K → ℝ}
    (h : ¬ (0 ≤ ν₀ ∧ 0 < ω ∧ (∀ k, 0 ≤ nVec k) ∧ (∀ k, 0 ≤ τVec k))) :
    dtSeNbdMeasure ν₀ ω nVec τVec = 0 := by
  rw [dtSeNbdMeasure, dite_eq_right h]

/-- `dtSeNbdMeasure` is always either the zero measure or a probability measure. -/
instance isZeroOrProbabilityMeasure_dtSeNbdMeasure {K : ℕ} (ν₀ ω : ℝ) (nVec τVec : Fin K → ℝ) :
    IsZeroOrProbabilityMeasure (dtSeNbdMeasure ν₀ ω nVec τVec) := by
  by_cases h : 0 ≤ ν₀ ∧ 0 < ω ∧ (∀ k, 0 ≤ nVec k) ∧ (∀ k, 0 ≤ τVec k)
  · rcases h with ⟨hν₀, hω, hn, hτ⟩
    let _ : IsProbabilityMeasure
        (TauCeti.Probability.negativeBinomialMeasure (ν₀ / ω) (1 / (ω + 1))) :=
      TauCeti.Probability.isProbabilityMeasure_negativeBinomialMeasure
        (div_nonneg hν₀ hω.le)
        (one_div_pos.mpr (by linarith))
        (div_le_one_of_le₀ (by linarith) (by linarith))
    rw [dtSeNbdMeasure_def hν₀ hω hn hτ]
    infer_instance
  · rw [dtSeNbdMeasure_eq_zero_of_invalid h]
    infer_instance

/-- In the valid parameter range, `dtSeNbdMeasure ν₀ ω nVec τVec` is a probability measure. -/
theorem isProbabilityMeasure_dtSeNbdMeasure {K : ℕ} {ν₀ ω : ℝ} {nVec τVec : Fin K → ℝ}
    (hν₀ : 0 ≤ ν₀) (hω : 0 < ω) (hn : ∀ k, 0 ≤ nVec k) (hτ : ∀ k, 0 ≤ τVec k) :
    IsProbabilityMeasure (dtSeNbdMeasure ν₀ ω nVec τVec) := by
  let _ : IsProbabilityMeasure
      (TauCeti.Probability.negativeBinomialMeasure (ν₀ / ω) (1 / (ω + 1))) :=
    TauCeti.Probability.isProbabilityMeasure_negativeBinomialMeasure
      (div_nonneg hν₀ hω.le)
      (one_div_pos.mpr (by linarith))
      (div_le_one_of_le₀ (by linarith) (by linarith))
  rw [dtSeNbdMeasure_def hν₀ hω hn hτ]
  infer_instance

/-- Marginal law of the initial count `x 0` (`X₁`) under `dtSeNbdMeasure ν₀ ω nVec τVec`:
`NBD(ν₀ / ω, 1 / (ω + 1))`. -/
@[simp, grind =]
theorem map_coord_zero_dtSeNbdMeasure {K : ℕ} {ν₀ ω : ℝ} {nVec τVec : Fin K → ℝ}
    (hν₀ : 0 ≤ ν₀) (hω : 0 < ω) (hn : ∀ k, 0 ≤ nVec k) (hτ : ∀ k, 0 ≤ τVec k) :
    (dtSeNbdMeasure ν₀ ω nVec τVec).map (fun x : ℕ → ℕ ↦ x 0) =
      TauCeti.Probability.negativeBinomialMeasure (ν₀ / ω) (1 / (ω + 1)) := by
  let μ₀ := TauCeti.Probability.negativeBinomialMeasure (ν₀ / ω) (1 / (ω + 1))
  let _ : IsProbabilityMeasure μ₀ :=
    TauCeti.Probability.isProbabilityMeasure_negativeBinomialMeasure
      (div_nonneg hν₀ hω.le)
      (one_div_pos.mpr (by linarith))
      (div_le_one_of_le₀ (by linarith) (by linarith))
  have h0 : (fun x : ℕ → ℕ ↦ x 0) =
      (MeasurableEquiv.piUnique (fun _ : Finset.Iic 0 ↦ ℕ)) ∘ frestrictLe 0 := rfl
  rw [dtSeNbdMeasure_def hν₀ hω hn hτ, h0,
    ← Measure.map_map (MeasurableEquiv.piUnique (fun _ : Finset.Iic 0 ↦ ℕ)).measurable
      (measurable_frestrictLe 0),
    Kernel.trajMeasure, Measure.map_comp _ _ (by fun_prop), Kernel.traj_map_frestrictLe,
    Kernel.partialTraj_self, Measure.id_comp,
    Measure.map_map (MeasurableEquiv.piUnique (fun _ : Finset.Iic 0 ↦ ℕ)).measurable
      (MeasurableEquiv.piUnique (fun _ : Finset.Iic 0 ↦ ℕ)).symm.measurable,
    MeasurableEquiv.self_comp_symm, Measure.map_id]

/-- Regular conditional distribution of `x (t + 1)` (`X_{t+2}`) given the prefix `frestrictLe t`
under `dtSeNbdMeasure` coincides a.e. with `dtSeNbdKernel ν₀ ω nVec τVec t`. -/
theorem condDistrib_dtSeNbdMeasure {K : ℕ} {ν₀ ω : ℝ} {nVec τVec : Fin K → ℝ}
    (hν₀ : 0 ≤ ν₀) (hω : 0 < ω) (hn : ∀ k, 0 ≤ nVec k) (hτ : ∀ k, 0 ≤ τVec k) (t : ℕ) :
    condDistrib (fun x : ℕ → ℕ ↦ x (t + 1)) (frestrictLe t) (dtSeNbdMeasure ν₀ ω nVec τVec)
      =ᵐ[(dtSeNbdMeasure ν₀ ω nVec τVec).map (frestrictLe t)]
        dtSeNbdKernel ν₀ ω nVec τVec t := by
  let μ₀ := TauCeti.Probability.negativeBinomialMeasure (ν₀ / ω) (1 / (ω + 1))
  let _ : IsProbabilityMeasure μ₀ :=
    TauCeti.Probability.isProbabilityMeasure_negativeBinomialMeasure
      (div_nonneg hν₀ hω.le)
      (one_div_pos.mpr (by linarith))
      (div_le_one_of_le₀ (by linarith) (by linarith))
  refine condDistrib_ae_eq_of_measure_eq_compProd_of_measurable (by fun_prop) (by fun_prop) ?_
  let P := dtSeNbdMeasure ν₀ ω nVec τVec
  have hP : P = ProbabilityTheory.Kernel.trajMeasure μ₀ (dtSeNbdKernel ν₀ ω nVec τVec) :=
    dtSeNbdMeasure_def hν₀ hω hn hτ
  change P.map (fun x : ℕ → ℕ ↦ (frestrictLe t x, x (t + 1))) =
      P.map (frestrictLe t) ⊗ₘ dtSeNbdKernel ν₀ ω nVec τVec t
  rw [hP]
  exact Kernel.map_frestrictLe_trajMeasure_compProd_eq_map_trajMeasure.symm

/-- Almost-sure conditional law of `x (t + 1)` (`X_{t+2}`) given `frestrictLe t x` under
`dtSeNbdMeasure`: `NBD(dtIntensity ν₀ nVec τVec x (t + 1) / ω, 1 / (ω + 1))`. -/
theorem condDistrib_dtSeNbdMeasure_ae {K : ℕ} {ν₀ ω : ℝ} {nVec τVec : Fin K → ℝ}
    (hν₀ : 0 ≤ ν₀) (hω : 0 < ω) (hn : ∀ k, 0 ≤ nVec k) (hτ : ∀ k, 0 ≤ τVec k) (t : ℕ) :
    ∀ᵐ x ∂dtSeNbdMeasure ν₀ ω nVec τVec,
      condDistrib (fun y : ℕ → ℕ ↦ y (t + 1)) (frestrictLe t)
          (dtSeNbdMeasure ν₀ ω nVec τVec) (frestrictLe t x) =
        TauCeti.Probability.negativeBinomialMeasure
          (dtIntensity ν₀ nVec τVec x (t + 1) / ω) (1 / (ω + 1)) := by
  have hae := ae_of_ae_map (measurable_frestrictLe t).aemeasurable
    (condDistrib_dtSeNbdMeasure hν₀ hω hn hτ t)
  filter_upwards [hae] with x hx
  rw [hx, dtSeNbdKernel_frestrictLe hν₀ hω hn hτ]

private lemma integral_natCast_nbd_intensity {r ω : ℝ} (hr : 0 ≤ r) (hω : 0 < ω) :
    ∫ k : ℕ, (k : ℝ) ∂TauCeti.Probability.negativeBinomialMeasure (r / ω) (1 / (ω + 1)) = r := by
  have hp0 : 0 < (1 : ℝ) / (ω + 1) := one_div_pos.mpr (by linarith)
  have hp1 : (1 : ℝ) / (ω + 1) ≤ 1 := div_le_one_of_le₀ (by linarith) (by linarith)
  have hmap := TauCeti.Probability.integral_id_map_cast_negativeBinomialMeasure
    (div_nonneg hr hω.le) hp0 hp1
  rw [integral_map (by fun_prop) (by fun_prop)] at hmap
  rw [hmap]
  field_simp [hω.ne']
  ring

private lemma integrable_natCast_nbd_intensity {r ω : ℝ} (_hr : 0 ≤ r) (_hω : 0 < ω) :
    Integrable (fun k : ℕ ↦ (k : ℝ))
      (TauCeti.Probability.negativeBinomialMeasure (r / ω) (1 / (ω + 1))) := by
  have hmem : MemLp id (1 : ℝ≥0∞)
      ((TauCeti.Probability.negativeBinomialMeasure (r / ω) (1 / (ω + 1))).map
        (Nat.cast : ℕ → ℝ)) := by
    simpa only [ENNReal.coe_one, Nat.cast_one] using
      (TauCeti.Probability.memLp_id_map_cast_negativeBinomialMeasure 1 :
        MemLp id _ ((TauCeti.Probability.negativeBinomialMeasure (r / ω) (1 / (ω + 1))).map
          (Nat.cast : ℕ → ℝ)))
  rw [memLp_one_iff_integrable] at hmem
  exact (integrable_map_measure hmem.1 (by fun_prop)).mp hmem

/-- Integrability of every coordinate `x ↦ (x t : ℝ)` under `dtSeNbdMeasure ν₀ ω nVec τVec`. -/
theorem integrable_coord_dtSeNbdMeasure {K : ℕ} {ν₀ ω : ℝ} {nVec τVec : Fin K → ℝ}
    (hν₀ : 0 ≤ ν₀) (hω : 0 < ω) (hn : ∀ k, 0 ≤ nVec k) (hτ : ∀ k, 0 ≤ τVec k) (t : ℕ) :
    Integrable (fun x : ℕ → ℕ ↦ (x t : ℝ)) (dtSeNbdMeasure ν₀ ω nVec τVec) := by
  induction t using Nat.case_strong_induction_on with
  | zero =>
    have h0 := integrable_natCast_nbd_intensity hν₀ hω
    rw [← map_coord_zero_dtSeNbdMeasure hν₀ hω hn hτ] at h0
    exact (integrable_map_measure h0.1 (measurable_pi_apply 0).aemeasurable).mp h0
  | succ t ih =>
    let P := dtSeNbdMeasure ν₀ ω nVec τVec
    let _ : IsProbabilityMeasure P := isProbabilityMeasure_dtSeNbdMeasure hν₀ hω hn hτ
    let _ : IsProbabilityMeasure
        (TauCeti.Probability.negativeBinomialMeasure (ν₀ / ω) (1 / (ω + 1))) :=
      TauCeti.Probability.isProbabilityMeasure_negativeBinomialMeasure
        (div_nonneg hν₀ hω.le)
        (one_div_pos.mpr (by linarith))
        (div_le_one_of_le₀ (by linarith) (by linarith))
    have hcomp : P.map (frestrictLe t) ⊗ₘ dtSeNbdKernel ν₀ ω nVec τVec t =
        P.map (fun x : ℕ → ℕ ↦ (frestrictLe t x, x (t + 1))) := by
      rw [show P = _ from dtSeNbdMeasure_def hν₀ hω hn hτ]
      exact Kernel.map_frestrictLe_trajMeasure_compProd_eq_map_trajMeasure
    have hmeas_pair : Measurable (fun x : ℕ → ℕ ↦ (frestrictLe t x, x (t + 1))) := by
      fun_prop
    have hf_meas : AEStronglyMeasurable (fun q : (Finset.Iic t → ℕ) × ℕ ↦ (q.2 : ℝ))
        (P.map (frestrictLe t) ⊗ₘ dtSeNbdKernel ν₀ ω nVec τVec t) :=
      ((Measurable.of_discrete).comp measurable_snd).aestronglyMeasurable
    have h_ae_int : ∀ᵐ u ∂P.map (frestrictLe t),
        Integrable (fun y : ℕ ↦ (y : ℝ)) (dtSeNbdKernel ν₀ ω nVec τVec t u) := by
      refine ae_of_all _ fun u ↦ ?_
      rw [dtSeNbdKernel_apply hν₀ hω hn hτ]
      exact integrable_natCast_nbd_intensity (dtIntensity_nonneg hν₀ hn hτ _ _) hω
    have h_int_norm : Integrable
        (fun u : Finset.Iic t → ℕ ↦
          ∫ y : ℕ, ‖(y : ℝ)‖ ∂dtSeNbdKernel ν₀ ω nVec τVec t u)
        (P.map (frestrictLe t)) := by
      have h_eq (u : Finset.Iic t → ℕ) :
          ∫ y : ℕ, ‖(y : ℝ)‖ ∂dtSeNbdKernel ν₀ ω nVec τVec t u =
            dtIntensity ν₀ nVec τVec (dtPrefixExtend t u) (t + 1) := by
        simp_rw [Real.norm_of_nonneg (Nat.cast_nonneg _), dtSeNbdKernel_apply hν₀ hω hn hτ]
        exact integral_natCast_nbd_intensity (dtIntensity_nonneg hν₀ hn hτ _ _) hω
      simp_rw [h_eq]
      refine (integrable_map_measure ?_ (by fun_prop)).mpr ?_
      · exact (measurable_dtIntensity_prefix ν₀ nVec τVec t).aestronglyMeasurable
      · have h_pull :
            (fun x : ℕ → ℕ ↦
                dtIntensity ν₀ nVec τVec (dtPrefixExtend t (frestrictLe t x)) (t + 1)) =
              fun x : ℕ → ℕ ↦ dtIntensity ν₀ nVec τVec x (t + 1) := by
          funext x
          exact dtIntensity_congr ν₀ nVec τVec fun s hs ↦ dtPrefixExtend_frestrictLe t x hs
        dsimp only [Function.comp_def]
        rw [h_pull]
        simp_rw [dtIntensity_def, dtExcessComponent_def]
        refine (integrable_const ν₀).add (integrable_finsetSum Finset.univ fun k _ ↦ ?_)
        refine (integrable_finsetSum (Finset.range (t + 1)) fun s hs ↦ ?_).const_mul (nVec k)
        exact (ih s (Nat.lt_succ_iff.mp (Finset.mem_range.mp hs))).const_mul _
    have h_prod_int : Integrable (fun q : (Finset.Iic t → ℕ) × ℕ ↦ (q.2 : ℝ))
        (P.map (fun x : ℕ → ℕ ↦ (frestrictLe t x, x (t + 1)))) := by
      rw [← hcomp]
      exact (Measure.integrable_compProd_iff hf_meas).mpr ⟨h_ae_int, h_int_norm⟩
    exact (integrable_map_measure h_prod_int.1 hmeas_pair.aemeasurable).mp h_prod_int

/-- Integrability of the conditional intensity `x ↦ dtIntensity ν₀ nVec τVec x t` under
`dtSeNbdMeasure`. -/
theorem integrable_dtIntensity_dtSeNbdMeasure {K : ℕ} {ν₀ ω : ℝ} {nVec τVec : Fin K → ℝ}
    (hν₀ : 0 ≤ ν₀) (hω : 0 < ω) (hn : ∀ k, 0 ≤ nVec k) (hτ : ∀ k, 0 ≤ τVec k) (t : ℕ) :
    Integrable (fun x : ℕ → ℕ ↦ dtIntensity ν₀ nVec τVec x t)
      (dtSeNbdMeasure ν₀ ω nVec τVec) := by
  let _ : IsProbabilityMeasure (dtSeNbdMeasure ν₀ ω nVec τVec) :=
    isProbabilityMeasure_dtSeNbdMeasure hν₀ hω hn hτ
  simp_rw [dtIntensity_def, dtExcessComponent_def]
  refine (integrable_const ν₀).add (integrable_finsetSum Finset.univ fun k _ ↦ ?_)
  refine (integrable_finsetSum (Finset.range t) fun s _ ↦ ?_).const_mul (nVec k)
  exact (integrable_coord_dtSeNbdMeasure hν₀ hω hn hτ s).const_mul _

/-- Conditional expectation identity `E[X_{t+2} | F_{t+1}] = λ̂_{t+1}` almost surely under
`dtSeNbdMeasure`, with respect to the canonical coordinate filtration `Filtration.piLE`. -/
theorem condExp_coord_succ_dtSeNbdMeasure {K : ℕ} {ν₀ ω : ℝ} {nVec τVec : Fin K → ℝ}
    (hν₀ : 0 ≤ ν₀) (hω : 0 < ω) (hn : ∀ k, 0 ≤ nVec k) (hτ : ∀ k, 0 ≤ τVec k) (t : ℕ) :
    (dtSeNbdMeasure ν₀ ω nVec τVec)[fun x : ℕ → ℕ ↦ (x (t + 1) : ℝ) |
        Filtration.piLE (X := fun _ : ℕ ↦ ℕ) t]
      =ᵐ[dtSeNbdMeasure ν₀ ω nVec τVec]
        fun x : ℕ → ℕ ↦ dtIntensity ν₀ nVec τVec x (t + 1) := by
  let P := dtSeNbdMeasure ν₀ ω nVec τVec
  let _ : IsProbabilityMeasure P := isProbabilityMeasure_dtSeNbdMeasure hν₀ hω hn hτ
  rw [Filtration.piLE_eq_comap_frestrictLe]
  have hX : Measurable (frestrictLe t : (ℕ → ℕ) → (Finset.Iic t → ℕ)) :=
    measurable_frestrictLe t
  have hce := condExp_ae_eq_integral_condDistrib (μ := P)
    (X := (frestrictLe t : (ℕ → ℕ) → (Finset.Iic t → ℕ)))
    (Y := fun x : ℕ → ℕ ↦ x (t + 1)) hX
    (measurable_pi_apply (t + 1)).aemeasurable
    (f := (Nat.cast : ℕ → ℝ)) (Measurable.of_discrete).stronglyMeasurable
    (integrable_coord_dtSeNbdMeasure hν₀ hω hn hτ (t + 1))
  filter_upwards [hce, condDistrib_dtSeNbdMeasure_ae hν₀ hω hn hτ t] with x h1 h2
  rw [h1, h2]
  exact integral_natCast_nbd_intensity (dtIntensity_nonneg hν₀ hn hτ x (t + 1)) hω

/-- Equality of unconditional expectations `E[X_{t+1}] = E[λ̂_t]` for all `t : ℕ`. -/
theorem integral_coord_eq_integral_dtIntensity {K : ℕ} {ν₀ ω : ℝ} {nVec τVec : Fin K → ℝ}
    (hν₀ : 0 ≤ ν₀) (hω : 0 < ω) (hn : ∀ k, 0 ≤ nVec k) (hτ : ∀ k, 0 ≤ τVec k) (t : ℕ) :
    ∫ x : ℕ → ℕ, (x t : ℝ) ∂dtSeNbdMeasure ν₀ ω nVec τVec =
      ∫ x : ℕ → ℕ, dtIntensity ν₀ nVec τVec x t ∂dtSeNbdMeasure ν₀ ω nVec τVec := by
  let P := dtSeNbdMeasure ν₀ ω nVec τVec
  let _ : IsProbabilityMeasure P := isProbabilityMeasure_dtSeNbdMeasure hν₀ hω hn hτ
  cases t with
  | zero =>
    have hmap : ∫ x : ℕ → ℕ, (x 0 : ℝ) ∂P =
        ∫ k : ℕ, (k : ℝ) ∂P.map (fun x : ℕ → ℕ ↦ x 0) :=
      (integral_map (measurable_pi_apply 0).aemeasurable (by fun_prop)).symm
    rw [hmap, map_coord_zero_dtSeNbdMeasure hν₀ hω hn hτ, integral_natCast_nbd_intensity hν₀ hω]
    simp [dtIntensity_zero]
  | succ t =>
    rw [← integral_condExp (Filtration.piLE.le t)]
    exact integral_congr_ae (condExp_coord_succ_dtSeNbdMeasure hν₀ hω hn hτ t)

/-- Initial unconditional expectation `E[X₁] = ν₀`. -/
@[simp, grind =]
theorem integral_coord_zero_dtSeNbdMeasure {K : ℕ} {ν₀ ω : ℝ} {nVec τVec : Fin K → ℝ}
    (hν₀ : 0 ≤ ν₀) (hω : 0 < ω) (hn : ∀ k, 0 ≤ nVec k) (hτ : ∀ k, 0 ≤ τVec k) :
    ∫ x : ℕ → ℕ, (x 0 : ℝ) ∂dtSeNbdMeasure ν₀ ω nVec τVec = ν₀ := by
  let _ : IsProbabilityMeasure (dtSeNbdMeasure ν₀ ω nVec τVec) :=
    isProbabilityMeasure_dtSeNbdMeasure hν₀ hω hn hτ
  rw [integral_coord_eq_integral_dtIntensity hν₀ hω hn hτ 0]
  simp [dtIntensity_zero]

/-- Exact linear convolution recurrence for the unconditional mean `m_t = E[X_{t+1}]`:
`m_t = ν₀ + ∑ k, n_k * ∑_{s=0}^{t-1} h_{t-1-s}^k * m_s`. -/
theorem integral_coord_dtSeNbdMeasure_recurrence {K : ℕ} {ν₀ ω : ℝ} {nVec τVec : Fin K → ℝ}
    (hν₀ : 0 ≤ ν₀) (hω : 0 < ω) (hn : ∀ k, 0 ≤ nVec k) (hτ : ∀ k, 0 ≤ τVec k) (t : ℕ) :
    ∫ x : ℕ → ℕ, (x t : ℝ) ∂dtSeNbdMeasure ν₀ ω nVec τVec =
      ν₀ + ∑ k : Fin K, nVec k * ∑ s ∈ Finset.range t,
        discreteExpKernel (τVec k) (t - 1 - s) *
          ∫ x : ℕ → ℕ, (x s : ℝ) ∂dtSeNbdMeasure ν₀ ω nVec τVec := by
  let P := dtSeNbdMeasure ν₀ ω nVec τVec
  let _ : IsProbabilityMeasure P := isProbabilityMeasure_dtSeNbdMeasure hν₀ hω hn hτ
  rw [integral_coord_eq_integral_dtIntensity hν₀ hω hn hτ t]
  simp_rw [dtIntensity_def, dtExcessComponent_def]
  have hsum_int : Integrable (fun x : ℕ → ℕ ↦ ∑ k : Fin K, nVec k *
      ∑ s ∈ Finset.range t, discreteExpKernel (τVec k) (t - 1 - s) * (x s : ℝ)) P := by
    refine integrable_finsetSum Finset.univ fun k _ ↦ ?_
    exact (integrable_finsetSum (Finset.range t) fun s _ ↦
      (integrable_coord_dtSeNbdMeasure hν₀ hω hn hτ s).const_mul _).const_mul _
  rw [integral_add (integrable_const ν₀) hsum_int, integral_const, probReal_univ, one_smul]
  congr 1
  rw [integral_finsetSum Finset.univ fun k _ ↦
    (integrable_finsetSum (Finset.range t) fun s _ ↦
      (integrable_coord_dtSeNbdMeasure hν₀ hω hn hτ s).const_mul _).const_mul _]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [integral_const_mul,
    integral_finsetSum (Finset.range t) fun s _ ↦
      (integrable_coord_dtSeNbdMeasure hν₀ hω hn hτ s).const_mul _]
  congr 1
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  rw [integral_const_mul]

/-- Equivalent memory-kernel recurrence for the unconditional mean when `∑ k, n_k ≠ 0`. -/
theorem integral_coord_dtSeNbdMeasure_recurrence_memoryKernel {K : ℕ} {ν₀ ω : ℝ}
    {nVec τVec : Fin K → ℝ} (hν₀ : 0 ≤ ν₀) (hω : 0 < ω) (hn : ∀ k, 0 ≤ nVec k)
    (hτ : ∀ k, 0 ≤ τVec k) (hsum : ∑ k, nVec k ≠ 0) (t : ℕ) :
    ∫ x : ℕ → ℕ, (x t : ℝ) ∂dtSeNbdMeasure ν₀ ω nVec τVec =
      ν₀ + (∑ k, nVec k) * ∑ s ∈ Finset.range t,
        discreteMemoryKernel nVec τVec (t - 1 - s) *
          ∫ x : ℕ → ℕ, (x s : ℝ) ∂dtSeNbdMeasure ν₀ ω nVec τVec := by
  rw [integral_coord_dtSeNbdMeasure_recurrence hν₀ hω hn hτ t]
  congr 1
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  rw [← mul_assoc, sum_mul_discreteMemoryKernel_eq hsum (t - 1 - s), Finset.sum_mul]
  refine Finset.sum_congr rfl fun k _ ↦ by ring

private lemma mean_recurrence_rev {K : ℕ} (ν₀ : ℝ) (nVec τVec : Fin K → ℝ) (m : ℕ → ℝ)
    (hm : ∀ t, m t = ν₀ + ∑ k : Fin K, nVec k * ∑ s ∈ Finset.range t,
      discreteExpKernel (τVec k) (t - 1 - s) * m s) (t : ℕ) :
    m t = ν₀ + ∑ k : Fin K, nVec k * ∑ j ∈ Finset.range t,
      discreteExpKernel (τVec k) j * m (t - 1 - j) := by
  rw [hm t]
  congr 1
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  congr 1
  rw [← Finset.sum_range_reflect (fun j ↦ discreteExpKernel (τVec k) j * m (t - 1 - j)) t]
  refine Finset.sum_congr rfl fun s hs ↦ ?_
  have hst : s < t := Finset.mem_range.mp hs
  rw [show t - 1 - (t - 1 - s) = s by omega]

/-- Monotonicity of the unconditional mean sequence `t ↦ ∫ x, (x t : ℝ) ∂dtSeNbdMeasure`. -/
theorem monotone_integral_coord_dtSeNbdMeasure {K : ℕ} {ν₀ ω : ℝ} {nVec τVec : Fin K → ℝ}
    (hν₀ : 0 ≤ ν₀) (hω : 0 < ω) (hn : ∀ k, 0 ≤ nVec k) (hτ : ∀ k, 0 ≤ τVec k) :
    Monotone (fun t : ℕ ↦ ∫ x : ℕ → ℕ, (x t : ℝ) ∂dtSeNbdMeasure ν₀ ω nVec τVec) := by
  let m : ℕ → ℝ := fun t ↦ ∫ x : ℕ → ℕ, (x t : ℝ) ∂dtSeNbdMeasure ν₀ ω nVec τVec
  have hm_nonneg (t : ℕ) : 0 ≤ m t :=
    integral_nonneg fun x ↦ Nat.cast_nonneg (x t)
  have hm_rec (t : ℕ) : m t = ν₀ + ∑ k : Fin K, nVec k * ∑ j ∈ Finset.range t,
      discreteExpKernel (τVec k) j * m (t - 1 - j) :=
    mean_recurrence_rev ν₀ nVec τVec m
      (integral_coord_dtSeNbdMeasure_recurrence hν₀ hω hn hτ) t
  have hmono_le (t : ℕ) : ∀ a ≤ t, ∀ b ≤ t, a ≤ b → m a ≤ m b := by
    induction t with
    | zero =>
      intro a ha b hb _
      rw [Nat.le_zero.mp ha, Nat.le_zero.mp hb]
    | succ t ih =>
      have hsucc : m t ≤ m (t + 1) := by
        rw [hm_rec t, hm_rec (t + 1)]
        refine add_le_add_right (Finset.sum_le_sum fun k _ ↦ ?_) ν₀
        refine mul_le_mul_of_nonneg_left ?_ (hn k)
        rw [Finset.sum_range_succ, Nat.add_sub_cancel]
        refine le_add_of_le_of_nonneg (Finset.sum_le_sum fun j hj ↦ ?_)
          (mul_nonneg (discreteExpKernel_nonneg (hτ k) t) (hm_nonneg _))
        have hjt : j < t := Finset.mem_range.mp hj
        refine mul_le_mul_of_nonneg_left (ih (t - 1 - j) (by omega) (t - j) (by omega) (by omega))
          (discreteExpKernel_nonneg (hτ k) j)
      intro a ha b hb hab
      rcases Nat.eq_or_lt_of_le hb with rfl | hbt
      · rcases Nat.eq_or_lt_of_le ha with rfl | hat
        · exact le_rfl
        · exact (ih a (Nat.lt_succ_iff.mp hat) t le_rfl (Nat.lt_succ_iff.mp hat)).trans hsucc
      · exact ih a (hab.trans (Nat.lt_succ_iff.mp hbt)) b (Nat.lt_succ_iff.mp hbt) hab
  exact fun a b hab ↦ hmono_le b a hab b le_rfl hab

private lemma mean_lower_bound_limit {K : ℕ} {ν₀ : ℝ} {nVec τVec : Fin K → ℝ}
    (hν₀ : 0 ≤ ν₀) (hn : ∀ k, 0 ≤ nVec k) (hτ : ∀ k, 0 < τVec k) {m : ℕ → ℝ} (hm_mono : Monotone m)
    (hm_rec : ∀ t, m t = ν₀ + ∑ k : Fin K, nVec k * ∑ j ∈ Finset.range t,
      discreteExpKernel (τVec k) j * m (t - 1 - j))
    {L : ℝ} (hm_lim : Tendsto m atTop (𝓝 L)) :
    ν₀ + (∑ k, nVec k) * L ≤ L := by
  have hJ (J : ℕ) :
      ν₀ + (∑ k : Fin K, nVec k * ∑ j ∈ Finset.range J, discreteExpKernel (τVec k) j) * L ≤ L := by
    have hlhs : Tendsto (fun t : ℕ ↦ ν₀ +
        (∑ k : Fin K, nVec k * ∑ j ∈ Finset.range J, discreteExpKernel (τVec k) j) * m (t - J))
        atTop (𝓝 (ν₀ +
          (∑ k : Fin K, nVec k * ∑ j ∈ Finset.range J, discreteExpKernel (τVec k) j) * L)) := by
      have hshift : Tendsto (fun t : ℕ ↦ t - J) atTop atTop :=
        tendsto_atTop_atTop.mpr fun B ↦ ⟨B + J, fun t ht ↦ by omega⟩
      exact tendsto_const_nhds.add (tendsto_const_nhds.mul (hm_lim.comp hshift))
    have hle : ∀ᶠ t : ℕ in atTop,
        ν₀ + (∑ k : Fin K, nVec k * ∑ j ∈ Finset.range J, discreteExpKernel (τVec k) j) *
          m (t - J) ≤ m (t + 1) := by
      refine eventually_atTop.mpr ⟨J, fun t ht ↦ ?_⟩
      rw [hm_rec (t + 1), Finset.sum_mul]
      refine add_le_add_right (Finset.sum_le_sum fun k _ ↦ ?_) ν₀
      rw [mul_assoc]
      refine mul_le_mul_of_nonneg_left ?_ (hn k)
      calc
        (∑ j ∈ Finset.range J, discreteExpKernel (τVec k) j) * m (t - J)
            = ∑ j ∈ Finset.range J, discreteExpKernel (τVec k) j * m (t - J) := Finset.sum_mul ..
        _ ≤ ∑ j ∈ Finset.range J, discreteExpKernel (τVec k) j * m (t - j) := by
            refine Finset.sum_le_sum fun j hj ↦ ?_
            have hjJ : j ≤ J := (Finset.mem_range.mp hj).le
            exact mul_le_mul_of_nonneg_left (hm_mono (by omega))
              (discreteExpKernel_nonneg (hτ k).le j)
        _ ≤ ∑ j ∈ Finset.range (t + 1), discreteExpKernel (τVec k) j * m (t - j) := by
            refine Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (by omega)) ?_
            intro j _ _
            have hm0 : 0 ≤ m (t - j) := by
              have h0 : 0 ≤ m 0 := by
                have hzero := hm_rec 0
                simp only [Finset.range_zero, Finset.sum_empty, mul_zero,
                  Finset.sum_const_zero, add_zero] at hzero
                linarith
              exact h0.trans (hm_mono (Nat.zero_le (t - j)))
            exact mul_nonneg (discreteExpKernel_nonneg (hτ k).le j) hm0
    have hm_lim1 : Tendsto (fun t : ℕ ↦ m (t + 1)) atTop (𝓝 L) :=
      hm_lim.comp (tendsto_add_atTop_nat 1)
    exact le_of_tendsto_of_tendsto hlhs hm_lim1 hle
  have hlimJ : Tendsto
      (fun J : ℕ ↦ ν₀ +
        (∑ k : Fin K, nVec k * ∑ j ∈ Finset.range J, discreteExpKernel (τVec k) j) * L)
      atTop (𝓝 (ν₀ + (∑ k, nVec k) * L)) := by
    have hkern (k : Fin K) :
        Tendsto (fun J : ℕ ↦ nVec k * ∑ j ∈ Finset.range J, discreteExpKernel (τVec k) j)
          atTop (𝓝 (nVec k)) := by
      simpa only [mul_one] using
        tendsto_const_nhds.mul (hasSum_discreteExpKernel (hτ k)).tendsto_sum_nat
    have hsum : Tendsto
        (fun J : ℕ ↦ ∑ k : Fin K, nVec k * ∑ j ∈ Finset.range J, discreteExpKernel (τVec k) j)
        atTop (𝓝 (∑ k : Fin K, nVec k)) :=
      tendsto_finsetSum Finset.univ fun k _ ↦ hkern k
    exact tendsto_const_nhds.add (hsum.mul tendsto_const_nhds)
  exact le_of_tendsto hlimJ (Eventually.of_forall hJ)

/-- **Subcritical steady-state expectation (`∑ k, n_k < 1`)**: the unconditional mean
`E[X_{t+1}]` converges to `ν₀ / (1 - ∑ k, n_k)`. -/
theorem tendsto_integral_coord_dtSeNbdMeasure_subcritical {K : ℕ} {ν₀ ω : ℝ}
    {nVec τVec : Fin K → ℝ} (hν₀ : 0 ≤ ν₀) (hω : 0 < ω) (hn : ∀ k, 0 ≤ nVec k)
    (hτ : ∀ k, 0 < τVec k) (hsub : ∑ k, nVec k < 1) :
    Tendsto (fun t : ℕ ↦ ∫ x : ℕ → ℕ, (x t : ℝ) ∂dtSeNbdMeasure ν₀ ω nVec τVec)
      atTop (𝓝 (ν₀ / (1 - ∑ k, nVec k))) := by
  let m : ℕ → ℝ := fun t ↦ ∫ x : ℕ → ℕ, (x t : ℝ) ∂dtSeNbdMeasure ν₀ ω nVec τVec
  have hτ_le (k : Fin K) : 0 ≤ τVec k := (hτ k).le
  have hm_mono : Monotone m := monotone_integral_coord_dtSeNbdMeasure hν₀ hω hn hτ_le
  have hm_rec (t : ℕ) : m t = ν₀ + ∑ k : Fin K, nVec k * ∑ j ∈ Finset.range t,
      discreteExpKernel (τVec k) j * m (t - 1 - j) :=
    mean_recurrence_rev ν₀ nVec τVec m
      (integral_coord_dtSeNbdMeasure_recurrence hν₀ hω hn hτ_le) t
  let n : ℝ := ∑ k, nVec k
  let M : ℝ := ν₀ / (1 - n)
  have h1n : 0 < 1 - n := sub_pos.mpr hsub
  have hn_nn : 0 ≤ n := Finset.sum_nonneg fun k _ ↦ hn k
  have hM_nn : 0 ≤ M := div_nonneg hν₀ h1n.le
  have hM_eq : ν₀ + n * M = M := by
    dsimp only [M]
    field_simp [h1n.ne']
    ring
  have hm_le_M : ∀ t : ℕ, m t ≤ M := by
    intro t
    induction t using Nat.strong_induction_on with
    | ind t ih =>
      rw [hm_rec t]
      calc
        ν₀ + ∑ k : Fin K, nVec k * ∑ j ∈ Finset.range t,
            discreteExpKernel (τVec k) j * m (t - 1 - j)
            ≤ ν₀ + ∑ k : Fin K, nVec k * ∑ j ∈ Finset.range t,
                discreteExpKernel (τVec k) j * M := by
              refine add_le_add_right (Finset.sum_le_sum fun k _ ↦ ?_) ν₀
              refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j hj ↦ ?_) (hn k)
              have hjt : j < t := Finset.mem_range.mp hj
              exact mul_le_mul_of_nonneg_left (ih (t - 1 - j) (by omega))
                (discreteExpKernel_nonneg (hτ_le k) j)
        _ ≤ ν₀ + ∑ k : Fin K, nVec k * M := by
              refine add_le_add_right (Finset.sum_le_sum fun k _ ↦ ?_) ν₀
              rw [← Finset.sum_mul]
              refine mul_le_mul_of_nonneg_left ?_ (hn k)
              exact mul_le_of_le_one_left hM_nn (sum_range_discreteExpKernel_le_one (hτ k) t)
        _ = M := by rw [← Finset.sum_mul]; exact hM_eq
  have hbdd : BddAbove (Set.range m) := ⟨M, by rintro _ ⟨t, rfl⟩; exact hm_le_M t⟩
  have hconv : Tendsto m atTop (𝓝 (⨆ t : ℕ, m t)) := tendsto_atTop_ciSup hm_mono hbdd
  have hL_le : ⨆ t : ℕ, m t ≤ M := ciSup_le hm_le_M
  have hL_ge : ν₀ + n * (⨆ t : ℕ, m t) ≤ ⨆ t : ℕ, m t :=
    mean_lower_bound_limit hν₀ hn hτ hm_mono hm_rec hconv
  have hM_le_L : M ≤ ⨆ t : ℕ, m t := by
    dsimp only [M]
    rw [div_le_iff₀ h1n]
    linarith
  have hL_eq : ⨆ t : ℕ, m t = M := le_antisymm hL_le hM_le_L
  rwa [hL_eq] at hconv

/-- **Critical and supercritical phase transition (`1 ≤ ∑ k, n_k`, `0 < ν₀`)**: the unconditional
mean `E[X_{t+1}]` diverges to `+∞`. -/
theorem tendsto_integral_coord_dtSeNbdMeasure_critical_or_supercritical {K : ℕ} {ν₀ ω : ℝ}
    {nVec τVec : Fin K → ℝ} (hν₀ : 0 < ν₀) (hω : 0 < ω) (hn : ∀ k, 0 ≤ nVec k)
    (hτ : ∀ k, 0 < τVec k) (hcrit : 1 ≤ ∑ k, nVec k) :
    Tendsto (fun t : ℕ ↦ ∫ x : ℕ → ℕ, (x t : ℝ) ∂dtSeNbdMeasure ν₀ ω nVec τVec)
      atTop atTop := by
  let m : ℕ → ℝ := fun t ↦ ∫ x : ℕ → ℕ, (x t : ℝ) ∂dtSeNbdMeasure ν₀ ω nVec τVec
  have hτ_le (k : Fin K) : 0 ≤ τVec k := (hτ k).le
  have hm_mono : Monotone m := monotone_integral_coord_dtSeNbdMeasure hν₀.le hω hn hτ_le
  by_contra hnot
  have hbdd : BddAbove (Set.range m) := by
    by_contra hnbdd
    rw [bddAbove_def] at hnbdd
    push Not at hnbdd
    refine hnot (tendsto_atTop_atTop.mpr fun B ↦ ?_)
    obtain ⟨_, ⟨t₀, rfl⟩, ht₀⟩ := hnbdd B
    exact ⟨t₀, fun t ht ↦ ht₀.le.trans (hm_mono ht)⟩
  have hm_rec (t : ℕ) : m t = ν₀ + ∑ k : Fin K, nVec k * ∑ j ∈ Finset.range t,
      discreteExpKernel (τVec k) j * m (t - 1 - j) :=
    mean_recurrence_rev ν₀ nVec τVec m
      (integral_coord_dtSeNbdMeasure_recurrence hν₀.le hω hn hτ_le) t
  have hconv : Tendsto m atTop (𝓝 (⨆ t : ℕ, m t)) := tendsto_atTop_ciSup hm_mono hbdd
  have hm0 : m 0 = ν₀ := integral_coord_zero_dtSeNbdMeasure hν₀.le hω hn hτ_le
  have hL_pos : 0 < ⨆ t : ℕ, m t :=
    lt_of_lt_of_le hν₀ (hm0 ▸ le_ciSup hbdd 0)
  have hL_ge := mean_lower_bound_limit hν₀.le hn hτ hm_mono hm_rec hconv
  have hmul : ⨆ t : ℕ, m t ≤ (∑ k, nVec k) * (⨆ t : ℕ, m t) :=
    le_mul_of_one_le_left hL_pos.le hcrit
  linarith

/-- **Subcritical steady-state intensity expectation (`∑ k, n_k < 1`)**: the ensemble-averaged
conditional intensity `E[λ̂_t]` converges to `ν₀ / (1 - ∑ k, n_k)`. -/
theorem tendsto_integral_dtIntensity_dtSeNbdMeasure_subcritical {K : ℕ} {ν₀ ω : ℝ}
    {nVec τVec : Fin K → ℝ} (hν₀ : 0 ≤ ν₀) (hω : 0 < ω) (hn : ∀ k, 0 ≤ nVec k)
    (hτ : ∀ k, 0 < τVec k) (hsub : ∑ k, nVec k < 1) :
    Tendsto
      (fun t : ℕ ↦ ∫ x : ℕ → ℕ, dtIntensity ν₀ nVec τVec x t ∂dtSeNbdMeasure ν₀ ω nVec τVec)
      atTop (𝓝 (ν₀ / (1 - ∑ k, nVec k))) :=
  (tendsto_integral_coord_dtSeNbdMeasure_subcritical hν₀ hω hn hτ hsub).congr fun t ↦
    integral_coord_eq_integral_dtIntensity hν₀ hω hn (fun k ↦ (hτ k).le) t

/-- **Critical and supercritical intensity phase transition (`1 ≤ ∑ k, n_k`, `0 < ν₀`)**: the
ensemble-averaged conditional intensity `E[λ̂_t]` diverges to `+∞`. -/
theorem tendsto_integral_dtIntensity_dtSeNbdMeasure_critical_or_supercritical {K : ℕ} {ν₀ ω : ℝ}
    {nVec τVec : Fin K → ℝ} (hν₀ : 0 < ν₀) (hω : 0 < ω) (hn : ∀ k, 0 ≤ nVec k)
    (hτ : ∀ k, 0 < τVec k) (hcrit : 1 ≤ ∑ k, nVec k) :
    Tendsto
      (fun t : ℕ ↦ ∫ x : ℕ → ℕ, dtIntensity ν₀ nVec τVec x t ∂dtSeNbdMeasure ν₀ ω nVec τVec)
      atTop atTop :=
  (tendsto_integral_coord_dtSeNbdMeasure_critical_or_supercritical hν₀ hω hn hτ hcrit).congr
    fun t ↦ integral_coord_eq_integral_dtIntensity hν₀.le hω hn (fun k ↦ (hτ k).le) t

/-! ### 4. Pólya-urn double-scaling limit and DT-SE Poisson limit -/

/-- **Multi-term Pólya-urn double-scaling limit (singleton masses)**: for `0 < λ_t` and `0 < ω`,
if `N i → ∞` and `n₀ i / N i → 1`, the Beta–Binomial probabilities
`BBD(N i, λ_t / ω, (n₀ i - λ_t) / ω)` converge pointwise to `NBD(λ_t / ω, 1 / (ω + 1))`. -/
theorem polyaUrn_betaBinomial_real_singleton_tendsto
    {ι : Type*} {l : Filter ι} {lam ω : ℝ} (hlam : 0 < lam) (hω : 0 < ω)
    {N : ι → ℕ} {n₀ : ι → ℝ} (hN : Tendsto N l atTop)
    (hn₀ : Tendsto (fun i ↦ n₀ i / (N i : ℝ)) l (𝓝 1)) (k : ℕ) :
    Tendsto (fun i ↦
        (TauCeti.Probability.betaBinomialMeasure (N i) (lam / ω) ((n₀ i - lam) / ω)).real {k})
      l (𝓝 ((TauCeti.Probability.negativeBinomialMeasure (lam / ω) (1 / (ω + 1))).real {k})) :=
  ProbabilityTheory.betaBinomialMeasure_real_singleton_tendsto_of_n0 hlam hω hN hn₀ k

/-- **Multi-term Pólya-urn double-scaling limit (total variation)**: under `N i → ∞` and
`n₀ i / N i → 1`, `BBD(N i, λ_t / ω, (n₀ i - λ_t) / ω)` converges in total variation to
`NBD(λ_t / ω, 1 / (ω + 1))`. -/
theorem polyaUrn_betaBinomial_tvDist_tendsto
    {ι : Type*} {l : Filter ι} {lam ω : ℝ} (hlam : 0 < lam) (hω : 0 < ω)
    {N : ι → ℕ} {n₀ : ι → ℝ} (hN : Tendsto N l atTop)
    (hn₀ : Tendsto (fun i ↦ n₀ i / (N i : ℝ)) l (𝓝 1)) :
    Tendsto (fun i ↦ tvDist
        (TauCeti.Probability.betaBinomialMeasure (N i) (lam / ω) ((n₀ i - lam) / ω))
        (TauCeti.Probability.negativeBinomialMeasure (lam / ω) (1 / (ω + 1))))
      l (𝓝 0) :=
  ProbabilityTheory.tendsto_tvDist_betaBinomialMeasure_of_n0 hlam hω hN hn₀

/-- **Pólya-urn intra-class Pearson correlation**: for `0 < λ_t < n₀` and `0 < ω`, two draws
from an urn with `α = λ_t / ω` red and `β = (n₀ - λ_t) / ω` blue balls have Pearson correlation
`1 / (1 + n₀ / ω)`. -/
theorem polyaUrn_pearson_correlation {lam n₀ ω : ℝ} (hlam : 0 < lam) (hω : 0 < ω)
    (hn₀ : lam < n₀) :
    cov[fun q : ℕ × ℕ ↦ (q.1 : ℝ), fun q : ℕ × ℕ ↦ (q.2 : ℝ);
        ProbabilityTheory.polyaUrnPairMeasure (lam / ω) ((n₀ - lam) / ω)] /
      (Real.sqrt (Var[fun q : ℕ × ℕ ↦ (q.1 : ℝ);
          ProbabilityTheory.polyaUrnPairMeasure (lam / ω) ((n₀ - lam) / ω)]) *
        Real.sqrt (Var[fun q : ℕ × ℕ ↦ (q.2 : ℝ);
          ProbabilityTheory.polyaUrnPairMeasure (lam / ω) ((n₀ - lam) / ω)])) =
      1 / (1 + n₀ / ω) :=
  ProbabilityTheory.correlation_polyaUrnPairMeasure_of_add_eq
    (div_pos hlam hω) (div_pos (sub_pos.mpr hn₀) hω) (by ring)

/-- **DT-SE-NBD to DT-SE Poisson limit (singleton masses)**: as `ω → 0⁺`, for any `0 ≤ λ_t`,
`NBD(λ_t / ω, 1 / (ω + 1))` converges pointwise to `Po(λ_t)`. -/
theorem dtSeNbd_real_singleton_tendsto_poisson {lam : ℝ} (hlam : 0 ≤ lam) (k : ℕ) :
    Tendsto (fun ω : ℝ ↦
        (TauCeti.Probability.negativeBinomialMeasure (lam / ω) (1 / (ω + 1))).real {k})
      (𝓝[>] 0) (𝓝 ((poissonMeasure lam.toNNReal).real {k})) :=
  ProbabilityTheory.negativeBinomialMeasure_real_singleton_tendsto_poissonMeasure hlam k

/-- **DT-SE-NBD to DT-SE Poisson limit (total variation)**: as `ω → 0⁺`, `NBD(λ_t / ω, 1 / (ω + 1))`
converges in total variation to `Po(λ_t)`. -/
theorem dtSeNbd_tvDist_tendsto_poisson {lam : ℝ} (hlam : 0 ≤ lam) :
    Tendsto (fun ω : ℝ ↦
        tvDist (TauCeti.Probability.negativeBinomialMeasure (lam / ω) (1 / (ω + 1)))
          (poissonMeasure lam.toNNReal))
      (𝓝[>] 0) (𝓝 0) :=
  ProbabilityTheory.tendsto_tvDist_negativeBinomialMeasure_poissonMeasure hlam

/-- **DT-SE-NBD to DT-SE Poisson weak convergence in `ProbabilityMeasure ℕ`**: along any positive
sequence `ω i → 0`, `NBD(λ_t / ω i, 1 / (ω i + 1))` converges weakly to `Po(λ_t)`. -/
theorem dtSeNbd_probabilityMeasure_tendsto_poisson {ι : Type*} {l : Filter ι} {lam : ℝ}
    (hlam : 0 ≤ lam) {ω : ι → ℝ} (hω_pos : ∀ i, 0 < ω i) (hω : Tendsto ω l (𝓝 0)) :
    Tendsto (β := ProbabilityMeasure ℕ)
      (fun i ↦ ⟨TauCeti.Probability.negativeBinomialMeasure (lam / ω i) (1 / (ω i + 1)),
        TauCeti.Probability.isProbabilityMeasure_negativeBinomialMeasure
          (div_nonneg hlam (hω_pos i).le) (one_div_pos.mpr (by linarith [hω_pos i]))
          (div_le_one_of_le₀ (by linarith [hω_pos i]) (by linarith [hω_pos i]))⟩)
      l (𝓝 (poissonMeasure lam.toNNReal).toProbabilityMeasure) :=
  ProbabilityTheory.tendsto_probabilityMeasure_negativeBinomialMeasure_poissonMeasure
    hlam hω_pos hω

/-- **DT-SE-NBD kernel to DT-SE Poisson limit (total variation)**: for any history prefix `u`,
the transition kernel `dtSeNbdKernel ν₀ ω nVec τVec t u` converges in total variation as `ω → 0⁺`
to the Poisson law with rate `dtIntensity ν₀ nVec τVec (dtPrefixExtend t u) (t + 1)`. -/
theorem tendsto_tvDist_dtSeNbdKernel_poisson {K : ℕ} {ν₀ : ℝ} {nVec τVec : Fin K → ℝ}
    (hν₀ : 0 ≤ ν₀) (hn : ∀ k, 0 ≤ nVec k) (hτ : ∀ k, 0 ≤ τVec k) (t : ℕ)
    (u : Finset.Iic t → ℕ) :
    Tendsto (fun ω : ℝ ↦
        tvDist (dtSeNbdKernel ν₀ ω nVec τVec t u)
          (poissonMeasure (dtIntensity ν₀ nVec τVec (dtPrefixExtend t u) (t + 1)).toNNReal))
      (𝓝[>] 0) (𝓝 0) := by
  refine (dtSeNbd_tvDist_tendsto_poisson
    (dtIntensity_nonneg hν₀ hn hτ (dtPrefixExtend t u) (t + 1))).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with ω (hω : 0 < ω)
  rw [dtSeNbdKernel_apply hν₀ hω hn hτ]

end

end HawkesNBD
end Papers.arxiv_2301_06726
