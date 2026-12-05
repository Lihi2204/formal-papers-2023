module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Iddo Ben-Ari, Rinaldo B. Schinazi, "Can a
   single migrant per generation rescue a dying population?", arXiv:2304.06478,
   https://arxiv.org/abs/2304.06478. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2304_06478.EventuallyBoundedDrops
public import Papers.arxiv_2304_06478.LawOfLargeNumbers
public import Papers.arxiv_2304_06478.RecurrenceTransience

import Mathlib.Analysis.PSeries
import Papers.arxiv_2304_06478.FundamentalLemma

/-!
# Power-Law Mortality Family and Concrete Phase-Regime Instantiations

This module formalizes the power-law mortality family
$$c_a(k) = \frac{1}{k^a + 1} \qquad (k \in \mathbb{N}_+)$$
for the single-migrant population Markov chain on `ℕ+` studied in Section 5 of Ben-Ari and Schinazi
(`arXiv:2304.06478v1`), together with concrete mortality sequences witnessing finite positive
scaling limits `ρ ∈ (0, 1) ∪ (1, ∞)` and critical recurrence at `ρ = 1`.

Because `(k : ℝ) > 0` implies `0 < (k : ℝ) ^ a` for every real exponent `a : ℝ`, the mortality rate
`powerMortality a k` lies strictly in `(0, 1)` for all `a : ℝ` and `k : ℕ+` (with `c_a(1) = 1 / 2`),
making `migrantKernel (powerMortality a)` irreducible on `ℕ+`:

1. **Positive recurrence (`a < 1`)**: `k c_a(k) → +∞`, so every state of
   `migrantKernel (powerMortality a)` is positive recurrent and there exists a unique stationary
   probability measure on `ℕ+`.
2. **Transience, unit linear speed, and fine drop thresholds (`a > 1`)**: `k c_a(k) → 0`, so every
   state is transient and `X_n / n → 1` in probability. Moreover, consecutive mortality ratios have
   finite `limsup`, and for `γ ≥ 0` the series `∑_{k ≥ 1} (k c_a(k))^{1 + γ}` converges if and only
   if `γ > -1 + 1 / (a - 1)`:
   * When `a > 2`, `minDropBound (powerMortality a) = 0` and almost surely `X_{n + 1} = X_n + 1`
     for all sufficiently large `n`.
   * When `1 < a ≤ 2`, there exists a unique `k_a : ℕ+` satisfying
     `(k_a + 2) / (k_a + 1) < a ≤ (k_a + 1) / k_a`; then `minDropBound (powerMortality a) = k_a`,
     so almost surely the generation drops `Y_n` are eventually at most `k_a` and hit every
     `0 ≤ j ≤ k_a` infinitely often.
3. **Critical transience (`a = 1`) and absence of null recurrence**: `k c_1(k) = 1 - 1 / (1 + k)`,
   giving `η(k) = -1 / (1 + k)`, so `migrantKernel (powerMortality 1)` is transient with
   `X_n / n → 0` in probability. Combining `a < 1` and `a ≥ 1`, for no parameter `a : ℝ` is
   `migrantKernel (powerMortality a)` null recurrent.
4. **Concrete witnesses across finite-`ρ` and critical-recurrent regimes**:
   * `scaledMortality ρ hρ` (`c(k) = ρ / (k + ρ + 1)`) realizes every finite scaling limit `ρ ≥ 0`,
     yielding irreducible transient chains with strictly sub-unit positive speed `1 - ρ ∈ (0, 1)`
     for `0 < ρ < 1` and irreducible positive recurrent chains for `1 < ρ < ∞`.
   * `criticalRecurrentMortality` (`c(1) = 1 / 2`, `c(k) = 1 / k` for `k ≥ 2`) yields an
     irreducible recurrent chain at the critical limit `ρ = 1`.
   * `harmonicMortality` (`c(k) = 1 / k`) realizes exact unit mean deaths `k c(k) = 1` everywhere,
     making `t ↦ 1 / (N + X_t)` a submartingale for every `N ≥ 0`.

## Main declarations

* `Papers.«arxiv-2304.06478».powerMortality`, `Papers.«arxiv-2304.06478».coe_powerMortality`,
  `Papers.«arxiv-2304.06478».powerMortality_one`,
  `Papers.«arxiv-2304.06478».coe_powerMortality_one`,
  `Papers.«arxiv-2304.06478».pos_and_lt_one_powerMortality`,
  `Papers.«arxiv-2304.06478».isIrreducible_migrantKernel_powerMortality`: power-law mortality
  sequence `c_a(k) = 1 / (k^a + 1)` on `ℕ+` and irreducibility of
  `migrantKernel (powerMortality a)`.
* `Papers.«arxiv-2304.06478».tendsto_mul_powerMortality_atTop`,
  `Papers.«arxiv-2304.06478».tendsto_ofReal_mul_powerMortality_nhds_top`,
  `Papers.«arxiv-2304.06478».isPositiveRecurrent_migrantKernel_powerMortality_of_lt_one`,
  `Papers.«arxiv-2304.06478».existsUnique_invariant_migrantKernel_powerMortality_of_lt_one`:
  divergence `k c_a(k) → +∞`, positive recurrence, and unique stationary probability measure for
  `a < 1`.
* `Papers.«arxiv-2304.06478».tendsto_mul_powerMortality_zero`,
  `Papers.«arxiv-2304.06478».isTransient_migrantKernel_powerMortality_of_one_lt`,
  `Papers.«arxiv-2304.06478».tendstoInMeasure_div_powerMortality_of_one_lt`,
  `Papers.«arxiv-2304.06478».IsMarkovChain.tendstoInMeasure_div_powerMortality_of_one_lt`:
  transience and weak law `X_n / n → 1` in probability for `a > 1`.
* `Papers.«arxiv-2304.06478».limsup_div_powerMortality_lt_top`,
  `Papers.«arxiv-2304.06478».summable_rpow_mul_powerMortality_iff`,
  `Papers.«arxiv-2304.06478».summable_pow_mul_powerMortality_iff`,
  `Papers.«arxiv-2304.06478».exists_summable_rpow_powerMortality_of_one_lt`: ratio regularity and
  exact `p`-series convergence criterion `γ > -1 + 1 / (a - 1)` for `a > 1`.
* `Papers.«arxiv-2304.06478».minDropBound_powerMortality_of_two_lt`,
  `Papers.«arxiv-2304.06478».ae_eventually_succ_eq_add_one_powerMortality_of_two_lt`,
  `Papers.«arxiv-2304.06478».IsMarkovChain.ae_eventually_succ_eq_add_one_powerMortality_of_two_lt`:
  eventual zero drops `X_{n + 1} = X_n + 1` when `a > 2`.
* `Papers.«arxiv-2304.06478».existsUnique_powerMortality_threshold`,
  `Papers.«arxiv-2304.06478».minDropBound_powerMortality_eq_of_mem_Ioc`,
  `Papers.«arxiv-2304.06478».exists_unique_and_minDropBound_powerMortality_eq`,
  `Papers.«arxiv-2304.06478».ae_eventually_le_and_infinite_eq_powerMortality_of_mem_Ioc`, and
  its `Papers.«arxiv-2304.06478»` filtered-process counterpart
  `IsMarkovChain.ae_eventually_le_and_infinite_eq_powerMortality_of_mem_Ioc`:
  unique threshold `k_a` and exact drop behavior for `1 < a ≤ 2`.
* `Papers.«arxiv-2304.06478».mul_powerMortality_one`,
  `Papers.«arxiv-2304.06478».isTransient_migrantKernel_powerMortality_one`,
  `Papers.«arxiv-2304.06478».tendstoInMeasure_div_powerMortality_one`,
  `Papers.«arxiv-2304.06478».IsMarkovChain.tendstoInMeasure_div_powerMortality_one`,
  `Papers.«arxiv-2304.06478».isTransient_migrantKernel_powerMortality_of_one_le`,
  `Papers.«arxiv-2304.06478».not_isNullRecurrent_migrantKernel_powerMortality`:
  critical transience at `a = 1`, zero linear speed `X_n / n → 0`, transience for all `a ≥ 1`,
  and non-existence of null recurrence for every `a : ℝ`.
* `Papers.«arxiv-2304.06478».scaledMortality`,
  `Papers.«arxiv-2304.06478».criticalRecurrentMortality`,
  `Papers.«arxiv-2304.06478».harmonicMortality`,
  `Papers.«arxiv-2304.06478».exists_nondegenerate_migrantChain_witnesses`: concrete mortality
  sequences witnessing sub-unit ballistic speed (`0 < ρ < 1`), finite-`ρ` positive recurrence
  (`1 < ρ < ∞`), critical recurrence (`ρ = 1`), the shifted-reciprocal submartingale property
  (`η = 0`), and simultaneous non-vacuous filtered realizations across all regimes.

## Source correspondence

* `main.tex` (`arXiv:2304.06478v1`):
  * Section 1, lines 76–77 and Section 5 (`\label{sec:example}`, lines 394–398):
    `powerMortality`, `coe_powerMortality`, `powerMortality_one`, `coe_powerMortality_one`,
    `pos_and_lt_one_powerMortality`, `isIrreducible_migrantKernel_powerMortality`,
    `isTransient_migrantKernel_powerMortality_of_one_le`,
    `not_isNullRecurrent_migrantKernel_powerMortality`.
  * Section 5.1 (lines 406–413): `tendsto_mul_powerMortality_atTop`,
    `tendsto_ofReal_mul_powerMortality_nhds_top`,
    `isPositiveRecurrent_migrantKernel_powerMortality_of_lt_one`,
    `existsUnique_invariant_migrantKernel_powerMortality_of_lt_one`.
  * Section 5.2 (lines 418–454): `tendsto_mul_powerMortality_zero`,
    `isTransient_migrantKernel_powerMortality_of_one_lt`,
    `tendstoInMeasure_div_powerMortality_of_one_lt`,
    `IsMarkovChain.tendstoInMeasure_div_powerMortality_of_one_lt`,
    `limsup_div_powerMortality_lt_top`, `summable_rpow_mul_powerMortality_iff`,
    `summable_pow_mul_powerMortality_iff`, `exists_summable_rpow_powerMortality_of_one_lt`,
    `minDropBound_powerMortality_of_two_lt`,
    `ae_eventually_succ_eq_add_one_powerMortality_of_two_lt`,
    `IsMarkovChain.ae_eventually_succ_eq_add_one_powerMortality_of_two_lt`,
    `existsUnique_powerMortality_threshold`, `minDropBound_powerMortality_eq_of_mem_Ioc`,
    `exists_unique_and_minDropBound_powerMortality_eq`,
    `ae_eventually_le_and_infinite_eq_powerMortality_of_mem_Ioc`,
    `IsMarkovChain.ae_eventually_le_and_infinite_eq_powerMortality_of_mem_Ioc`.
  * Section 5.3 (lines 455–463): `mul_powerMortality_one`,
    `isTransient_migrantKernel_powerMortality_one`,
    `tendstoInMeasure_div_powerMortality_one`,
    `IsMarkovChain.tendstoInMeasure_div_powerMortality_one`.
  * Concrete regime witnesses for Sections 2, 3.1, and 4 (`\label{th:transition}`,
    `\label{th:LLN}`, `\label{thm:recurr_crit}`, `\label{lem:sub_MG}`):
    `scaledMortality`, `isTransient_migrantKernel_scaledMortality_of_lt_one`,
    `tendstoInMeasure_div_scaledMortality_of_lt_one`,
    `IsMarkovChain.tendstoInMeasure_div_scaledMortality_of_lt_one`,
    `isPositiveRecurrent_migrantKernel_scaledMortality_of_one_lt`,
    `existsUnique_invariant_migrantKernel_scaledMortality_of_one_lt`,
    `criticalRecurrentMortality`, `isIrreducible_and_isRecurrent_criticalRecurrentMortality`,
    `harmonicMortality`, `submartingale_inv_add_markovChainLaw_harmonicMortality`,
    `submartingale_inv_add_dirac_two_harmonicMortality`,
    `exists_nondegenerate_migrantChain_witnesses`.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2304_06478

open Filter Function MeasureTheory ProbabilityTheory Set TauCeti.Probability
open scoped ENNReal BigOperators Topology unitInterval Papers.arxiv_2304_06478

/-! ### 1. Power-law mortality sequence `c_a(k) = 1 / (k^a + 1)` and irreducibility -/

/-- Power-law size-dependent mortality sequence `c_a(k) = 1 / (k^a + 1)` on `ℕ+`, defined for every
real parameter `a : ℝ`. -/
noncomputable def powerMortality (a : ℝ) (k : ℕ+) : unitInterval :=
  ⟨1 / ((k : ℝ) ^ a + 1), by
    have hk : 0 < (k : ℝ) ^ a := Real.rpow_pos_of_pos (Nat.cast_pos.mpr k.pos) a
    exact ⟨by positivity, div_le_one_of_le₀ (by linarith) (by positivity)⟩⟩

/-- Definitional unfolding of `Papers.«arxiv-2304.06478».powerMortality`. -/
theorem powerMortality_def (a : ℝ) (k : ℕ+) :
    powerMortality a k =
      ⟨1 / ((k : ℝ) ^ a + 1),
        ⟨div_nonneg zero_le_one (add_pos (Real.rpow_pos_of_pos (Nat.cast_pos.mpr k.pos) a)
          zero_lt_one).le,
         div_le_one_of_le₀
          (le_add_of_nonneg_left (Real.rpow_pos_of_pos (Nat.cast_pos.mpr k.pos) a).le)
          (add_pos (Real.rpow_pos_of_pos (Nat.cast_pos.mpr k.pos) a) zero_lt_one).le⟩⟩ := by rfl

@[simp, grind =]
theorem coe_powerMortality (a : ℝ) (k : ℕ+) :
    (powerMortality a k : ℝ) = 1 / ((k : ℝ) ^ a + 1) := by rfl

/-- At state `k = 1`, `powerMortality a 1` equals `1 / 2` in `unitInterval` for every `a : ℝ`. -/
@[simp, grind =]
theorem powerMortality_one (a : ℝ) : powerMortality a 1 = ⟨1 / 2, by norm_num⟩ := by
  ext
  rw [coe_powerMortality, PNat.one_coe, Nat.cast_one, Real.one_rpow]
  norm_num

/-- Real-coerced value `(powerMortality a 1 : ℝ) = 1 / 2` for every `a : ℝ`. -/
@[grind =]
theorem coe_powerMortality_one (a : ℝ) : (powerMortality a 1 : ℝ) = 1 / 2 := by
  simp

/-- Every entry of `powerMortality a` lies strictly inside `(0, 1)`. -/
theorem pos_and_lt_one_powerMortality (a : ℝ) (k : ℕ+) :
    0 < (powerMortality a k : ℝ) ∧ (powerMortality a k : ℝ) < 1 := by
  rw [coe_powerMortality]
  have hk : 0 < (k : ℝ) ^ a := Real.rpow_pos_of_pos (Nat.cast_pos.mpr k.pos) a
  exact ⟨by positivity, div_lt_one (by positivity) |>.mpr (by linarith)⟩

/-- Because `0 < powerMortality a k < 1` for all `k : ℕ+`, `migrantKernel (powerMortality a)` is
irreducible with respect to counting measure on `ℕ+` for every `a : ℝ`. -/
theorem isIrreducible_migrantKernel_powerMortality (a : ℝ) :
    (migrantKernel (powerMortality a)).IsIrreducible Measure.count :=
  isIrreducible_migrantKernel (pos_and_lt_one_powerMortality a)

private lemma tendsto_pnat_coe_atTop : Tendsto (fun k : ℕ+ ↦ (k : ℝ)) atTop atTop := by
  rw [tendsto_atTop_atTop]
  intro b
  obtain ⟨N, hN⟩ := exists_nat_ge b
  refine ⟨⟨N + 1, Nat.succ_pos N⟩, fun k hk ↦ ?_⟩
  have hNk : (N : ℝ) ≤ (k : ℝ) := by
    have hle : N + 1 ≤ (k : ℕ) := hk
    exact_mod_cast (Nat.le_succ N).trans hle
  exact hN.trans hNk

private lemma mul_powerMortality_le_rpow (a : ℝ) (k : ℕ+) :
    (k : ℝ) * (powerMortality a k : ℝ) ≤ (k : ℝ) ^ (1 - a) := by
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr k.pos
  have hka_pos : 0 < (k : ℝ) ^ a := Real.rpow_pos_of_pos hk_pos a
  rw [coe_powerMortality, mul_one_div, Real.rpow_sub hk_pos, Real.rpow_one]
  exact div_le_div_of_nonneg_left hk_pos.le hka_pos (by linarith)

private lemma half_mul_rpow_le_mul_powerMortality {a : ℝ} (ha : 0 ≤ a) (k : ℕ+) :
    (1 / 2 : ℝ) * (k : ℝ) ^ (1 - a) ≤ (k : ℝ) * (powerMortality a k : ℝ) := by
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr k.pos
  have hk_ge1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast k.pos
  have hka_pos : 0 < (k : ℝ) ^ a := Real.rpow_pos_of_pos hk_pos a
  have hka_ge1 : 1 ≤ (k : ℝ) ^ a := Real.one_le_rpow hk_ge1 ha
  rw [coe_powerMortality, mul_one_div, Real.rpow_sub hk_pos, Real.rpow_one,
    show (1 / 2 : ℝ) * ((k : ℝ) / (k : ℝ) ^ a) = (k : ℝ) / (2 * (k : ℝ) ^ a) by ring]
  exact div_le_div_of_nonneg_left hk_pos.le (by positivity) (by linarith)

/-! ### 2. Positive recurrence for `a < 1` (Section 5.1) -/

/-- When `a < 1`, the expected death scaling `k * powerMortality a k` diverges to `+∞`. -/
theorem tendsto_mul_powerMortality_atTop {a : ℝ} (ha : a < 1) :
    Tendsto (fun k : ℕ+ ↦ (k : ℝ) * (powerMortality a k : ℝ)) atTop atTop := by
  rcases le_or_gt 0 a with ha0 | ha_neg
  · have hlim : Tendsto (fun k : ℕ+ ↦ (1 / 2 : ℝ) * (k : ℝ) ^ (1 - a)) atTop atTop :=
      ((tendsto_rpow_atTop (sub_pos.mpr ha)).comp tendsto_pnat_coe_atTop).const_mul_atTop
        (by positivity)
    exact tendsto_atTop_mono (half_mul_rpow_le_mul_powerMortality ha0) hlim
  · have hlim : Tendsto (fun k : ℕ+ ↦ (1 / 2 : ℝ) * (k : ℝ)) atTop atTop :=
      tendsto_pnat_coe_atTop.const_mul_atTop (by positivity)
    refine tendsto_atTop_mono (fun k ↦ ?_) hlim
    have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr k.pos
    have hk_ge1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast k.pos
    have hka_pos : 0 < (k : ℝ) ^ a := Real.rpow_pos_of_pos hk_pos a
    have hka_le1 : (k : ℝ) ^ a ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hk_ge1 ha_neg.le
    rw [coe_powerMortality, mul_one_div, show (1 / 2 : ℝ) * (k : ℝ) = (k : ℝ) / 2 by ring]
    exact div_le_div_of_nonneg_left hk_pos.le (by positivity) (by linarith)

/-- Extended-nonnegative limit `ENNReal.ofReal (k * powerMortality a k) → ∞` when `a < 1`. -/
theorem tendsto_ofReal_mul_powerMortality_nhds_top {a : ℝ} (ha : a < 1) :
    Tendsto (fun k : ℕ+ ↦ ENNReal.ofReal ((k : ℝ) * (powerMortality a k : ℝ))) atTop (𝓝 ∞) :=
  tendsto_ofReal_mul_nhds_top_iff.mpr (tendsto_mul_powerMortality_atTop ha)

/-- **Positive recurrence for `a < 1`.** Every state of `migrantKernel (powerMortality a)` is
positive recurrent when `a < 1`. -/
theorem isPositiveRecurrent_migrantKernel_powerMortality_of_lt_one {a : ℝ} (ha : a < 1) (x : ℕ+) :
    (migrantKernel (powerMortality a)).IsPositiveRecurrent x :=
  isPositiveRecurrent_migrantKernel_of_tendsto_atTop (pos_and_lt_one_powerMortality a)
    (tendsto_mul_powerMortality_atTop ha) x

/-- When `a < 1`, `migrantKernel (powerMortality a)` admits a unique invariant probability measure
on `ℕ+`. -/
theorem existsUnique_invariant_migrantKernel_powerMortality_of_lt_one {a : ℝ} (ha : a < 1) :
    ∃! π : Measure ℕ+, IsProbabilityMeasure π ∧ (migrantKernel (powerMortality a)).Invariant π :=
  existsUnique_invariant_migrantKernel_of_one_lt (pos_and_lt_one_powerMortality a)
    (tendsto_ofReal_mul_powerMortality_nhds_top ha) ENNReal.one_lt_top

/-! ### 3. Transience, ballistic growth, and fine drop thresholds for `a > 1` (Section 5.2) -/

/-- When `1 < a`, the expected death scaling `k * powerMortality a k` converges to `0`. -/
theorem tendsto_mul_powerMortality_zero {a : ℝ} (ha : 1 < a) :
    Tendsto (fun k : ℕ+ ↦ (k : ℝ) * (powerMortality a k : ℝ)) atTop (𝓝 0) := by
  have hrpow0 : Tendsto (fun k : ℕ+ ↦ (k : ℝ) ^ (1 - a)) atTop (𝓝 0) := by
    have hinv : Tendsto (fun k : ℕ+ ↦ ((k : ℝ) ^ (a - 1))⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp
        ((tendsto_rpow_atTop (sub_pos.mpr ha)).comp tendsto_pnat_coe_atTop)
    refine hinv.congr fun k ↦ ?_
    rw [← Real.rpow_neg (Nat.cast_nonneg (k : ℕ)), neg_sub]
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hrpow0
    (fun k ↦ mul_nonneg (Nat.cast_nonneg _) (powerMortality a k).2.1)
    (mul_powerMortality_le_rpow a)

/-- **Transience for `a > 1`.** Every state of `migrantKernel (powerMortality a)` is transient when
`1 < a`. -/
theorem isTransient_migrantKernel_powerMortality_of_one_lt {a : ℝ} (ha : 1 < a) (x : ℕ+) :
    (migrantKernel (powerMortality a)).IsTransient x :=
  isTransient_migrantKernel_of_tendsto_real (pos_and_lt_one_powerMortality a)
    (tendsto_mul_powerMortality_zero ha) zero_lt_one x

/-- **Ballistic unit speed for `a > 1`.** Under
`markovChainLaw ν (migrantKernel (powerMortality a))` for any finite initial measure `ν` on `ℕ+`,
`ω n / n` converges in measure to `1` when `1 < a`. -/
theorem tendstoInMeasure_div_powerMortality_of_one_lt {a : ℝ} (ha : 1 < a)
    (ν : Measure ℕ+) [IsFiniteMeasure ν] :
    TendstoInMeasure (markovChainLaw ν (migrantKernel (powerMortality a)))
      (fun (n : ℕ) (ω : ℕ → ℕ+) ↦ ((ω n : ℕ) : ℝ) / (n : ℝ))
      atTop (fun _ ↦ (1 : ℝ)) := by
  simpa only [sub_zero] using
    tendstoInMeasure_div_migrantKernel_of_tendsto_real (pos_and_lt_one_powerMortality a)
      (tendsto_mul_powerMortality_zero ha) zero_lt_one ν

/-- Filtered-process version of `tendstoInMeasure_div_powerMortality_of_one_lt` on any finite
measure space. -/
theorem IsMarkovChain.tendstoInMeasure_div_powerMortality_of_one_lt
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {ℱ : Filtration ℕ mΩ}
    {X : ℕ → Ω → ℕ+} {a : ℝ} {P : Measure Ω} [IsFiniteMeasure P]
    (hMC : IsMarkovChain ℱ X (migrantKernel (powerMortality a)) P) (ha : 1 < a) :
    TendstoInMeasure P (fun n ω ↦ ((X n ω : ℕ) : ℝ) / (n : ℝ))
      atTop (fun _ ↦ (1 : ℝ)) := by
  simpa only [sub_zero] using
    IsMarkovChain.tendstoInMeasure_div_migrantKernel_of_tendsto_real hMC
      (pos_and_lt_one_powerMortality a) (tendsto_mul_powerMortality_zero ha) zero_lt_one

/-- Ratio regularity for `powerMortality a`: for every `a : ℝ`, the `limsup` of consecutive
mortality ratios `powerMortality a k / powerMortality a (k + 1)` is finite. -/
theorem limsup_div_powerMortality_lt_top (a : ℝ) :
    limsup (fun k : ℕ+ ↦ ENNReal.ofReal
      ((powerMortality a k : ℝ) / (powerMortality a (k + 1) : ℝ))) atTop < ∞ := by
  rw [limsup_ofReal_div_lt_top_iff]
  refine ⟨max ((2 : ℝ) ^ a) 1, Eventually.of_forall fun k ↦ ?_⟩
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr k.pos
  have hk_ge1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast k.pos
  have hka_pos : 0 < (k : ℝ) ^ a := Real.rpow_pos_of_pos hk_pos a
  have hk1_coe : ((k + 1 : ℕ+) : ℝ) = (k : ℝ) + 1 := by simp [PNat.add_coe]
  have hdiv : (powerMortality a k : ℝ) / (powerMortality a (k + 1) : ℝ) =
      (((k : ℝ) + 1) ^ a + 1) / ((k : ℝ) ^ a + 1) := by
    have hk1a_pos : 0 < ((k : ℝ) + 1) ^ a := Real.rpow_pos_of_pos (by linarith) a
    rw [coe_powerMortality, coe_powerMortality, hk1_coe]
    field_simp [(show (k : ℝ) ^ a + 1 ≠ 0 by linarith),
      (show ((k : ℝ) + 1) ^ a + 1 ≠ 0 by linarith)]
  rw [hdiv]
  rcases le_or_gt 0 a with ha0 | ha_neg
  · have hle_2a : (((k : ℝ) + 1) ^ a + 1) / ((k : ℝ) ^ a + 1) ≤ (2 : ℝ) ^ a := by
      have h1 : ((k : ℝ) + 1) ^ a ≤ (2 * (k : ℝ)) ^ a :=
        Real.rpow_le_rpow (by positivity) (by linarith) ha0
      rw [Real.mul_rpow zero_le_two hk_pos.le] at h1
      have h2 : (1 : ℝ) ≤ (2 : ℝ) ^ a := Real.one_le_rpow one_le_two ha0
      rw [div_le_iff₀ (by linarith)]
      linarith
    exact hle_2a.trans (le_max_left _ _)
  · have hle_1 : (((k : ℝ) + 1) ^ a + 1) / ((k : ℝ) ^ a + 1) ≤ 1 := by
      have hpos1 : 0 < (k : ℝ) ^ (-a) := Real.rpow_pos_of_pos hk_pos (-a)
      have hmono : (k : ℝ) ^ (-a) ≤ ((k : ℝ) + 1) ^ (-a) :=
        Real.rpow_le_rpow hk_pos.le (by linarith) (by linarith)
      have h1 : ((k : ℝ) + 1) ^ a ≤ (k : ℝ) ^ a := by
        rw [show a = -(-a) by ring, Real.rpow_neg (by positivity), Real.rpow_neg hk_pos.le]
        exact inv_anti₀ hpos1 hmono
      exact div_le_one_of_le₀ (by linarith) (by linarith)
    exact hle_1.trans (le_max_right _ _)

private lemma summable_pnat_rpow_inv_iff {p : ℝ} :
    Summable (fun k : ℕ+ ↦ ((k : ℝ) ^ p)⁻¹) ↔ 1 < p := by
  rw [← Equiv.pnatEquivNat.symm.summable_iff]
  have hcomp : ((fun k : ℕ+ ↦ ((k : ℝ) ^ p)⁻¹) ∘ Equiv.pnatEquivNat.symm) =
      fun n : ℕ ↦ (((n + 1 : ℕ) : ℝ) ^ p)⁻¹ := by
    ext n
    rfl
  rw [hcomp, _root_.summable_nat_add_iff (f := fun m : ℕ ↦ ((m : ℝ) ^ p)⁻¹) 1,
    Real.summable_nat_rpow_inv]

/-- **Exact `p`-series characterization for `powerMortality a`.** For `1 < a` and `0 ≤ γ`, the
series `∑_{k ∈ ℕ+} (k * powerMortality a k)^{1 + γ}` converges if and only if
`-1 + 1 / (a - 1) < γ`. -/
theorem summable_rpow_mul_powerMortality_iff {a γ : ℝ} (ha : 1 < a) (hγ : 0 ≤ γ) :
    Summable (fun k : ℕ+ ↦ ((k : ℝ) * (powerMortality a k : ℝ)) ^ (1 + γ)) ↔
      -1 + 1 / (a - 1) < γ := by
  set p : ℝ := (a - 1) * (1 + γ)
  have ha0 : 0 ≤ a := zero_le_one.trans ha.le
  have h1γ_pos : 0 < 1 + γ := by linarith
  have ha1_pos : 0 < a - 1 := sub_pos.mpr ha
  have hrpow_eq (k : ℕ+) : (((k : ℝ) ^ (1 - a)) ^ (1 + γ)) = ((k : ℝ) ^ p)⁻¹ := by
    rw [← Real.rpow_mul (Nat.cast_nonneg (k : ℕ)),
      show (1 - a) * (1 + γ) = -p by dsimp only [p]; ring,
      Real.rpow_neg (Nat.cast_nonneg (k : ℕ))]
  have hub (k : ℕ+) : ((k : ℝ) * (powerMortality a k : ℝ)) ^ (1 + γ) ≤ ((k : ℝ) ^ p)⁻¹ := by
    rw [← hrpow_eq k]
    exact Real.rpow_le_rpow (mul_nonneg (Nat.cast_nonneg _) (powerMortality a k).2.1)
      (mul_powerMortality_le_rpow a k) h1γ_pos.le
  have hlb (k : ℕ+) :
      (1 / 2 : ℝ) ^ (1 + γ) * ((k : ℝ) ^ p)⁻¹ ≤
        ((k : ℝ) * (powerMortality a k : ℝ)) ^ (1 + γ) := by
    have hk_nn : 0 ≤ (k : ℝ) ^ (1 - a) := Real.rpow_nonneg (Nat.cast_nonneg _) _
    calc
      (1 / 2 : ℝ) ^ (1 + γ) * ((k : ℝ) ^ p)⁻¹
        = ((1 / 2 : ℝ) * (k : ℝ) ^ (1 - a)) ^ (1 + γ) := by
            rw [← hrpow_eq k, Real.mul_rpow (by positivity) hk_nn]
      _ ≤ ((k : ℝ) * (powerMortality a k : ℝ)) ^ (1 + γ) :=
            Real.rpow_le_rpow (by positivity) (half_mul_rpow_le_mul_powerMortality ha0 k)
              h1γ_pos.le
  have hiff_p :
      Summable (fun k : ℕ+ ↦ ((k : ℝ) * (powerMortality a k : ℝ)) ^ (1 + γ)) ↔
        Summable (fun k : ℕ+ ↦ ((k : ℝ) ^ p)⁻¹) := by
    constructor
    · intro hs
      set c₀ : ℝ := (1 / 2 : ℝ) ^ (1 + γ)
      have hc₀_pos : 0 < c₀ := Real.rpow_pos_of_pos (by positivity) _
      have hs_mul : Summable (fun k : ℕ+ ↦ c₀ * ((k : ℝ) ^ p)⁻¹) :=
        Summable.of_nonneg_of_le (fun k ↦ by positivity) hlb hs
      exact (hs_mul.mul_left c₀⁻¹).congr fun k ↦ inv_mul_cancel_left₀ hc₀_pos.ne' _
    · intro hs
      exact Summable.of_nonneg_of_le
        (fun k ↦ Real.rpow_nonneg (mul_nonneg (Nat.cast_nonneg _) (powerMortality a k).2.1) _)
        hub hs
  rw [hiff_p, summable_pnat_rpow_inv_iff]
  dsimp only [p]
  constructor
  · intro hp
    have hdiv : 1 / (a - 1) < 1 + γ := (div_lt_iff₀ ha1_pos).mpr (by linarith)
    linarith
  · intro hγ_gt
    have hdiv : 1 / (a - 1) < 1 + γ := by linarith
    have hmul := (div_lt_iff₀ ha1_pos).mp hdiv
    linarith

/-- Integer-exponent specialization of `summable_rpow_mul_powerMortality_iff`: for `1 < a` and
`m : ℕ`, `∑_{k ∈ ℕ+} (k * powerMortality a k)^{1 + m} < ∞` iff `-1 + 1 / (a - 1) < m`. -/
theorem summable_pow_mul_powerMortality_iff {a : ℝ} (ha : 1 < a) (m : ℕ) :
    Summable (fun k : ℕ+ ↦ ((k : ℝ) * (powerMortality a k : ℝ)) ^ (1 + m)) ↔
      -1 + 1 / (a - 1) < (m : ℝ) := by
  rw [← summable_rpow_mul_powerMortality_iff ha (Nat.cast_nonneg m)]
  refine summable_congr fun k ↦ ?_
  rw [← Real.rpow_natCast ((k : ℝ) * (powerMortality a k : ℝ)) (1 + m)]
  push_cast
  rfl

/-- For every `1 < a`, there exists `γ ≥ 0` such that
`∑_{k ∈ ℕ+} (k * powerMortality a k)^{1 + γ} < ∞`. -/
theorem exists_summable_rpow_powerMortality_of_one_lt {a : ℝ} (ha : 1 < a) :
    ∃ γ : ℝ, 0 ≤ γ ∧ Summable (fun k : ℕ+ ↦ ((k : ℝ) * (powerMortality a k : ℝ)) ^ (1 + γ)) := by
  have ha1_pos : 0 < a - 1 := sub_pos.mpr ha
  refine ⟨1 / (a - 1), by positivity, ?_⟩
  rw [summable_rpow_mul_powerMortality_iff ha (by positivity)]
  linarith

/-- **Zero minimal drop bound for `a > 2`.** When `2 < a`, `minDropBound (powerMortality a) = 0`. -/
theorem minDropBound_powerMortality_of_two_lt {a : ℝ} (ha : 2 < a) :
    minDropBound (powerMortality a) = 0 := by
  have ha1 : 1 < a := by linarith
  have ha_sub : 1 < a - 1 := by linarith
  have hdiv_lt : 1 / (a - 1) < 1 := (div_lt_one (by linarith)).mpr ha_sub
  have hs0 : Summable (fun k : ℕ+ ↦ ((k : ℝ) * (powerMortality a k : ℝ)) ^ (1 + 0)) :=
    (summable_pow_mul_powerMortality_iff ha1 0).mpr (by push_cast; linarith)
  exact minDropBound_eq_zero_of_summable (by simpa using hs0)

/-- **Eventual deterministic growth for `a > 2`.** When `2 < a`, for every finite initial measure
`ν` on `ℕ+`, almost every trajectory under `markovChainLaw ν (migrantKernel (powerMortality a))`
eventually satisfies `ω (n + 1) = ω n + 1`. -/
theorem ae_eventually_succ_eq_add_one_powerMortality_of_two_lt {a : ℝ} (ha : 2 < a)
    (ν : Measure ℕ+) [IsFiniteMeasure ν] :
    ∀ᵐ ω ∂markovChainLaw ν (migrantKernel (powerMortality a)),
      ∃ n₀ : ℕ, ∀ n ≥ n₀, ω (n + 1) = ω n + 1 := by
  have ha1 : 1 < a := by linarith
  have hae_drop := ae_eventually_pathDrop_le_minDropBound (pos_and_lt_one_powerMortality a)
    (exists_summable_rpow_powerMortality_of_one_lt ha1) (limsup_div_powerMortality_lt_top a) ν
  rw [minDropBound_powerMortality_of_two_lt ha] at hae_drop
  filter_upwards [hae_drop, ae_step_le_add_one_markovChainLaw ν (powerMortality a)] with
    ω ⟨n₀, hn₀⟩ hstep
  refine ⟨n₀, fun n hn ↦ ?_⟩
  have hdrop0 : pathDrop ω (n + 1) ≤ 0 := hn₀ (n + 1) (by omega)
  have hle : (ω (n + 1) : ℕ) ≤ (ω n : ℕ) + 1 := by
    simpa [PNat.add_coe] using (show (ω (n + 1) : ℕ) ≤ (ω n + 1 : ℕ+) from hstep n)
  rw [pathDrop_succ] at hdrop0
  apply PNat.eq
  rw [PNat.add_coe, PNat.one_coe]
  omega

/-- Filtered-process version of `ae_eventually_succ_eq_add_one_powerMortality_of_two_lt` on any
finite measure space. -/
theorem IsMarkovChain.ae_eventually_succ_eq_add_one_powerMortality_of_two_lt
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {ℱ : Filtration ℕ mΩ}
    {X : ℕ → Ω → ℕ+} {a : ℝ} {P : Measure Ω} [IsFiniteMeasure P]
    (hMC : IsMarkovChain ℱ X (migrantKernel (powerMortality a)) P) (ha : 2 < a) :
    ∀ᵐ ω ∂P, ∃ n₀ : ℕ, ∀ n ≥ n₀, X (n + 1) ω = X n ω + 1 := by
  have hlaw := hasLaw_markovChainLaw_of_isMarkovChain hMC
  have : IsFiniteMeasure (P.map (X 0)) := Measure.isFiniteMeasure_map P (X 0)
  have hae :=
    Papers.arxiv_2304_06478.ae_eventually_succ_eq_add_one_powerMortality_of_two_lt
      ha (P.map (X 0))
  rw [← hlaw.map_eq] at hae
  exact ae_of_ae_map hlaw.aemeasurable hae

private lemma powerMortality_threshold_iff {a : ℝ} (ha1 : 1 < a) (k : ℕ+) :
    (((k : ℝ) + 2) / ((k : ℝ) + 1) < a ∧ a ≤ ((k : ℝ) + 1) / (k : ℝ)) ↔
      ((k : ℝ) ≤ 1 / (a - 1) ∧ 1 / (a - 1) < (k : ℝ) + 1) := by
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr k.pos
  have hk1_pos : (0 : ℝ) < (k : ℝ) + 1 := by linarith
  have ha1_pos : 0 < a - 1 := sub_pos.mpr ha1
  have hleft : ((k : ℝ) + 2) / ((k : ℝ) + 1) < a ↔ 1 / (a - 1) < (k : ℝ) + 1 := by
    rw [div_lt_iff₀ hk1_pos, div_lt_iff₀ ha1_pos]
    exact ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩
  have hright : a ≤ ((k : ℝ) + 1) / (k : ℝ) ↔ (k : ℝ) ≤ 1 / (a - 1) := by
    rw [le_div_iff₀ hk_pos, le_div_iff₀ ha1_pos]
    exact ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩
  rw [hleft, hright, and_comm]

/-- **Unique integer threshold for `1 < a ≤ 2`.** For every `a` with `1 < a ≤ 2`, there exists a
unique positive integer `k : ℕ+` satisfying `(k + 2) / (k + 1) < a ≤ (k + 1) / k`. -/
theorem existsUnique_powerMortality_threshold {a : ℝ} (ha1 : 1 < a) (ha2 : a ≤ 2) :
    ∃! k : ℕ+, ((k : ℝ) + 2) / ((k : ℝ) + 1) < a ∧ a ≤ ((k : ℝ) + 1) / (k : ℝ) := by
  have ha1_pos : 0 < a - 1 := sub_pos.mpr ha1
  have hge1 : 1 ≤ 1 / (a - 1) := (one_le_div ha1_pos).mpr (by linarith)
  set n : ℕ := ⌊1 / (a - 1)⌋₊
  have hn_pos : 0 < n := Nat.floor_pos.mpr hge1
  let k₀ : ℕ+ := ⟨n, hn_pos⟩
  refine ⟨k₀, ?_, fun k hk ↦ ?_⟩
  · dsimp only
    rw [powerMortality_threshold_iff ha1]
    exact ⟨Nat.floor_le (by positivity), Nat.lt_floor_add_one _⟩
  · obtain ⟨hk_le, hk_gt⟩ := (powerMortality_threshold_iff ha1 k).mp hk
    have hn_le : n ≤ (k : ℕ) := by
      have hlt : (n : ℝ) < ((k : ℕ) + 1 : ℕ) := by
        push_cast
        exact (Nat.floor_le (by positivity)).trans_lt hk_gt
      exact Nat.lt_succ_iff.mp (Nat.cast_lt.mp hlt)
    have hk_le_n : (k : ℕ) ≤ n := by
      have hlt : ((k : ℕ) : ℝ) < ((n + 1 : ℕ) : ℝ) := by
        push_cast
        exact hk_le.trans_lt (Nat.lt_floor_add_one _)
      exact Nat.lt_succ_iff.mp (Nat.cast_lt.mp hlt)
    exact PNat.eq (le_antisymm hk_le_n hn_le)

/-- **Exact minimal drop bound for `1 < a ≤ 2`.** Whenever `1 < a` and `k : ℕ+` satisfies
`(k + 2) / (k + 1) < a ≤ (k + 1) / k`, one has `minDropBound (powerMortality a) = k`. -/
theorem minDropBound_powerMortality_eq_of_mem_Ioc {a : ℝ} {k : ℕ+} (ha1 : 1 < a)
    (hk : ((k : ℝ) + 2) / ((k : ℝ) + 1) < a ∧ a ≤ ((k : ℝ) + 1) / (k : ℝ)) :
    minDropBound (powerMortality a) = (k : ℕ) := by
  obtain ⟨hk_le, hk_gt⟩ := (powerMortality_threshold_iff ha1 k).mp hk
  refine minDropBound_eq_of_summable_of_forall_lt ?_ fun j hj ↦ ?_
  · rw [summable_pow_mul_powerMortality_iff ha1]
    linarith
  · rw [summable_pow_mul_powerMortality_iff ha1]
    have hj_le : (j : ℝ) + 1 ≤ (k : ℝ) := by exact_mod_cast Nat.succ_le_of_lt hj
    linarith

/-- Combined existence, uniqueness, and `minDropBound` identification for `1 < a ≤ 2`. -/
theorem exists_unique_and_minDropBound_powerMortality_eq {a : ℝ} (ha1 : 1 < a) (ha2 : a ≤ 2) :
    ∃! k : ℕ+,
      (((k : ℝ) + 2) / ((k : ℝ) + 1) < a ∧ a ≤ ((k : ℝ) + 1) / (k : ℝ)) ∧
        minDropBound (powerMortality a) = (k : ℕ) := by
  obtain ⟨k₀, hk₀, huniq⟩ := existsUnique_powerMortality_threshold ha1 ha2
  exact ⟨k₀, ⟨hk₀, minDropBound_powerMortality_eq_of_mem_Ioc ha1 hk₀⟩,
    fun k hk ↦ huniq k hk.1⟩

/-- **Fine drop behavior for `1 < a ≤ 2` on canonical path space.** When `1 < a` and `k : ℕ+`
satisfies `(k + 2) / (k + 1) < a ≤ (k + 1) / k`, almost surely under
`markovChainLaw ν (migrantKernel (powerMortality a))` the drops `pathDrop ω n` are eventually at
most `k` and attain every integer `0 ≤ j ≤ k` infinitely often. -/
theorem ae_eventually_le_and_infinite_eq_powerMortality_of_mem_Ioc
    {a : ℝ} {k : ℕ+} (ha1 : 1 < a)
    (hk : ((k : ℝ) + 2) / ((k : ℝ) + 1) < a ∧ a ≤ ((k : ℝ) + 1) / (k : ℝ))
    (ν : Measure ℕ+) [IsFiniteMeasure ν] :
    ∀ᵐ ω ∂markovChainLaw ν (migrantKernel (powerMortality a)),
      (∃ n₀ : ℕ, ∀ n ≥ n₀, pathDrop ω n ≤ (k : ℕ)) ∧
        ∀ j ≤ (k : ℕ), {n : ℕ | pathDrop ω n = j}.Infinite := by
  rw [← minDropBound_powerMortality_eq_of_mem_Ioc ha1 hk]
  exact ae_eventually_le_and_infinite_eq_pathDrop (pos_and_lt_one_powerMortality a)
    (exists_summable_rpow_powerMortality_of_one_lt ha1) (limsup_div_powerMortality_lt_top a) ν

/-- Filtered-process version of `ae_eventually_le_and_infinite_eq_powerMortality_of_mem_Ioc` for
any coupled realization `(X, Y)` satisfying `X_{n + 1} = X_n - Y_{n + 1} + 1`. -/
theorem IsMarkovChain.ae_eventually_le_and_infinite_eq_powerMortality_of_mem_Ioc
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {ℱ : Filtration ℕ mΩ}
    {X : ℕ → Ω → ℕ+} {Y : ℕ → Ω → ℕ} {a : ℝ} {k : ℕ+} {P : Measure Ω}
    [IsFiniteMeasure P] (hMC : IsMarkovChain ℱ X (migrantKernel (powerMortality a)) P)
    (hstep : ∀ (n : ℕ) (ω : Ω),
      ((X (n + 1) ω : ℕ) : ℤ) = ((X n ω : ℕ) : ℤ) - (Y (n + 1) ω : ℤ) + 1)
    (ha1 : 1 < a)
    (hk : ((k : ℝ) + 2) / ((k : ℝ) + 1) < a ∧ a ≤ ((k : ℝ) + 1) / (k : ℝ)) :
    ∀ᵐ ω ∂P,
      (∃ n₀ : ℕ, ∀ n ≥ n₀, Y n ω ≤ (k : ℕ)) ∧
        ∀ j ≤ (k : ℕ), {n : ℕ | Y n ω = j}.Infinite := by
  rw [← minDropBound_powerMortality_eq_of_mem_Ioc ha1 hk]
  exact IsMarkovChain.ae_eventually_le_and_infinite_eq_drop hMC hstep
    (pos_and_lt_one_powerMortality a) (exists_summable_rpow_powerMortality_of_one_lt ha1)
    (limsup_div_powerMortality_lt_top a)

/-! ### 4. Critical case `a = 1`, transience for `a ≥ 1`, and absence of null recurrence -/

/-- Exact critical decomposition `k * powerMortality 1 k = 1 - 1 / (1 + k)`. -/
theorem mul_powerMortality_one (k : ℕ+) :
    (k : ℝ) * (powerMortality 1 k : ℝ) = 1 - 1 / (1 + (k : ℝ)) := by
  have hpos : (0 : ℝ) < 1 + (k : ℝ) := by positivity
  rw [coe_powerMortality, Real.rpow_one]
  field_simp [hpos.ne', (show (k : ℝ) + 1 ≠ 0 by linarith)]
  ring

private lemma coe_powerMortality_one_eq_eta (k : ℕ+) :
    (powerMortality 1 k : ℝ) = (1 + -(1 / (1 + (k : ℝ)))) / (k : ℝ) := by
  have hk_ne : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr k.ne_zero
  rw [eq_div_iff hk_ne, mul_comm, mul_powerMortality_one]
  ring

private lemma tendsto_neg_inv_one_add_zero :
    Tendsto (fun k : ℕ+ ↦ -(1 / (1 + (k : ℝ)))) atTop (𝓝 0) := by
  have h1k : Tendsto (fun k : ℕ+ ↦ 1 + (k : ℝ)) atTop atTop :=
    tendsto_const_nhds.add_atTop tendsto_pnat_coe_atTop
  simpa [one_div] using (tendsto_inv_atTop_zero.comp h1k).neg

/-- **Critical transience at `a = 1`.** Every state of `migrantKernel (powerMortality 1)` is
transient. -/
theorem isTransient_migrantKernel_powerMortality_one (x : ℕ+) :
    (migrantKernel (powerMortality 1)).IsTransient x :=
  isTransient_migrantKernel_of_eta_eventually_le (pos_and_lt_one_powerMortality 1)
    coe_powerMortality_one_eq_eta (Eventually.of_forall fun _ ↦ le_rfl) x

/-- **Sublinear growth (`X_n / n → 0`) at `a = 1`.** For every finite initial measure `ν` on `ℕ+`,
`ω n / n` converges in `markovChainLaw ν (migrantKernel (powerMortality 1))`-measure to `0`. -/
theorem tendstoInMeasure_div_powerMortality_one (ν : Measure ℕ+) [IsFiniteMeasure ν] :
    TendstoInMeasure (markovChainLaw ν (migrantKernel (powerMortality 1)))
      (fun (n : ℕ) (ω : ℕ → ℕ+) ↦ ((ω n : ℕ) : ℝ) / (n : ℝ))
      atTop (fun _ ↦ (0 : ℝ)) :=
  tendstoInMeasure_div_migrantKernel_of_eta_eventually_le (pos_and_lt_one_powerMortality 1)
    coe_powerMortality_one_eq_eta tendsto_neg_inv_one_add_zero
    (Eventually.of_forall fun _ ↦ le_rfl) ν

/-- Filtered-process version of `tendstoInMeasure_div_powerMortality_one` on any finite measure
space. -/
theorem IsMarkovChain.tendstoInMeasure_div_powerMortality_one
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {ℱ : Filtration ℕ mΩ}
    {X : ℕ → Ω → ℕ+} {P : Measure Ω} [IsFiniteMeasure P]
    (hMC : IsMarkovChain ℱ X (migrantKernel (powerMortality 1)) P) :
    TendstoInMeasure P (fun n ω ↦ ((X n ω : ℕ) : ℝ) / (n : ℝ))
      atTop (fun _ ↦ (0 : ℝ)) :=
  IsMarkovChain.tendstoInMeasure_div_migrantKernel_of_eta_eventually_le hMC
    (pos_and_lt_one_powerMortality 1) coe_powerMortality_one_eq_eta tendsto_neg_inv_one_add_zero
    (Eventually.of_forall fun _ ↦ le_rfl)

/-- **Transience for all `a ≥ 1`.** Every state of `migrantKernel (powerMortality a)` is transient
whenever `1 ≤ a`. -/
theorem isTransient_migrantKernel_powerMortality_of_one_le {a : ℝ} (ha : 1 ≤ a) (x : ℕ+) :
    (migrantKernel (powerMortality a)).IsTransient x := by
  rcases eq_or_lt_of_le ha with rfl | hlt
  · exact isTransient_migrantKernel_powerMortality_one x
  · exact isTransient_migrantKernel_powerMortality_of_one_lt hlt x

/-- **Absence of null recurrence across the entire power-law family.** For every `a : ℝ` and every
state `x : ℕ+`, `migrantKernel (powerMortality a)` is not null recurrent at `x`. -/
theorem not_isNullRecurrent_migrantKernel_powerMortality (a : ℝ) (x : ℕ+) :
    ¬ (migrantKernel (powerMortality a)).IsNullRecurrent x := by
  rcases lt_or_ge a 1 with ha | ha
  · exact (isPositiveRecurrent_migrantKernel_powerMortality_of_lt_one ha x).not_isNullRecurrent
  · exact (isTransient_migrantKernel_powerMortality_of_one_le ha x).not_isNullRecurrent

/-! ### 5. Concrete witnesses for finite positive `ρ` and critical recurrence -/

/-- Mortality sequence `c(k) = ρ / (k + ρ + 1)` on `ℕ+` for `ρ ≥ 0`, realizing the exact finite
scaling limit `lim_{k → ∞} k c(k) = ρ`. -/
noncomputable def scaledMortality (ρ : ℝ) (hρ : 0 ≤ ρ) (k : ℕ+) : unitInterval :=
  ⟨ρ / ((k : ℝ) + ρ + 1), by
    have hk : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr k.pos
    exact ⟨by positivity, div_le_one_of_le₀ (by linarith) (by linarith)⟩⟩

/-- Definitional unfolding of `Papers.«arxiv-2304.06478».scaledMortality`. -/
theorem scaledMortality_def (ρ : ℝ) (hρ : 0 ≤ ρ) (k : ℕ+) :
    scaledMortality ρ hρ k =
      ⟨ρ / ((k : ℝ) + ρ + 1),
        ⟨div_nonneg hρ (by have : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr k.pos; linarith),
         div_le_one_of_le₀ (by have : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr k.pos; linarith)
          (by have : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr k.pos; linarith)⟩⟩ := by rfl

@[simp, grind =]
theorem coe_scaledMortality (ρ : ℝ) (hρ : 0 ≤ ρ) (k : ℕ+) :
    (scaledMortality ρ hρ k : ℝ) = ρ / ((k : ℝ) + ρ + 1) := by rfl

/-- When `0 < ρ`, every entry of `scaledMortality ρ hρ.le` lies strictly in `(0, 1)`. -/
theorem pos_and_lt_one_scaledMortality {ρ : ℝ} (hρ : 0 < ρ) (k : ℕ+) :
    0 < (scaledMortality ρ hρ.le k : ℝ) ∧ (scaledMortality ρ hρ.le k : ℝ) < 1 := by
  rw [coe_scaledMortality]
  have hk : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr k.pos
  exact ⟨by positivity, (div_lt_one (by linarith)).mpr (by linarith)⟩

/-- When `0 < ρ`, `migrantKernel (scaledMortality ρ hρ.le)` is irreducible with respect to counting
measure on `ℕ+`. -/
theorem isIrreducible_migrantKernel_scaledMortality {ρ : ℝ} (hρ : 0 < ρ) :
    (migrantKernel (scaledMortality ρ hρ.le)).IsIrreducible Measure.count :=
  isIrreducible_migrantKernel (pos_and_lt_one_scaledMortality hρ)

/-- For every `ρ ≥ 0`, `k * scaledMortality ρ hρ k → ρ` as `k → ∞`. -/
theorem tendsto_mul_scaledMortality {ρ : ℝ} (hρ : 0 ≤ ρ) :
    Tendsto (fun k : ℕ+ ↦ (k : ℝ) * (scaledMortality ρ hρ k : ℝ)) atTop (𝓝 ρ) := by
  have hden : Tendsto (fun k : ℕ+ ↦ (k : ℝ) + ρ + 1) atTop atTop :=
    (tendsto_pnat_coe_atTop.atTop_add tendsto_const_nhds).atTop_add tendsto_const_nhds
  have hrem : Tendsto (fun k : ℕ+ ↦ ρ * (ρ + 1) / ((k : ℝ) + ρ + 1)) atTop (𝓝 0) := by
    simpa [div_eq_mul_inv] using
      (tendsto_const_nhds (x := ρ * (ρ + 1))).mul (tendsto_inv_atTop_zero.comp hden)
  have hlim : Tendsto (fun k : ℕ+ ↦ ρ - ρ * (ρ + 1) / ((k : ℝ) + ρ + 1)) atTop (𝓝 ρ) := by
    simpa using (tendsto_const_nhds (x := ρ)).sub hrem
  refine hlim.congr fun k ↦ ?_
  have hk : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr k.pos
  have hne : (k : ℝ) + ρ + 1 ≠ 0 := by linarith
  rw [coe_scaledMortality]
  field_simp [hne]
  ring

/-- For `0 < ρ < 1`, `migrantKernel (scaledMortality ρ hρ0.le)` is transient at every state. -/
theorem isTransient_migrantKernel_scaledMortality_of_lt_one {ρ : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ < 1)
    (x : ℕ+) :
    (migrantKernel (scaledMortality ρ hρ0.le)).IsTransient x :=
  isTransient_migrantKernel_of_tendsto_real (pos_and_lt_one_scaledMortality hρ0)
    (tendsto_mul_scaledMortality hρ0.le) hρ1 x

/-- For `0 < ρ < 1`, `migrantKernel (scaledMortality ρ hρ0.le)` has strictly positive sub-unit
asymptotic linear speed `1 - ρ ∈ (0, 1)` under `markovChainLaw ν`. -/
theorem tendstoInMeasure_div_scaledMortality_of_lt_one {ρ : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ < 1)
    (ν : Measure ℕ+) [IsFiniteMeasure ν] :
    (0 < 1 - ρ ∧ 1 - ρ < 1) ∧
      TendstoInMeasure (markovChainLaw ν (migrantKernel (scaledMortality ρ hρ0.le)))
        (fun (n : ℕ) (ω : ℕ → ℕ+) ↦ ((ω n : ℕ) : ℝ) / (n : ℝ))
        atTop (fun _ ↦ 1 - ρ) :=
  ⟨⟨by linarith, by linarith⟩,
    tendstoInMeasure_div_migrantKernel_of_tendsto_real (pos_and_lt_one_scaledMortality hρ0)
      (tendsto_mul_scaledMortality hρ0.le) hρ1 ν⟩

/-- Filtered-process version of `tendstoInMeasure_div_scaledMortality_of_lt_one` for `0 < ρ < 1`. -/
theorem IsMarkovChain.tendstoInMeasure_div_scaledMortality_of_lt_one
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {ℱ : Filtration ℕ mΩ}
    {X : ℕ → Ω → ℕ+} {ρ : ℝ} {P : Measure Ω} [IsFiniteMeasure P] (hρ0 : 0 < ρ) (hρ1 : ρ < 1)
    (hMC : IsMarkovChain ℱ X (migrantKernel (scaledMortality ρ hρ0.le)) P) :
    TendstoInMeasure P (fun n ω ↦ ((X n ω : ℕ) : ℝ) / (n : ℝ))
      atTop (fun _ ↦ 1 - ρ) :=
  IsMarkovChain.tendstoInMeasure_div_migrantKernel_of_tendsto_real hMC
    (pos_and_lt_one_scaledMortality hρ0) (tendsto_mul_scaledMortality hρ0.le) hρ1

/-- For any finite `1 < ρ`, every state of `migrantKernel (scaledMortality ρ ...)` is positive
recurrent. -/
theorem isPositiveRecurrent_migrantKernel_scaledMortality_of_one_lt {ρ : ℝ} (hρ : 1 < ρ)
    (x : ℕ+) :
    (migrantKernel (scaledMortality ρ (zero_lt_one.trans hρ).le)).IsPositiveRecurrent x :=
  isPositiveRecurrent_migrantKernel_of_tendsto_real
    (pos_and_lt_one_scaledMortality (zero_lt_one.trans hρ))
    (tendsto_mul_scaledMortality (zero_lt_one.trans hρ).le) hρ x

/-- For any finite `1 < ρ`, `migrantKernel (scaledMortality ρ ...)` admits a unique invariant
probability measure on `ℕ+`. -/
theorem existsUnique_invariant_migrantKernel_scaledMortality_of_one_lt {ρ : ℝ} (hρ : 1 < ρ) :
    ∃! π : Measure ℕ+, IsProbabilityMeasure π ∧
      (migrantKernel (scaledMortality ρ (zero_lt_one.trans hρ).le)).Invariant π := by
  have hρ0 : 0 < ρ := zero_lt_one.trans hρ
  have hgt_enn : (1 : ℝ≥0∞) < ENNReal.ofReal ρ := by
    rw [← ENNReal.ofReal_one]
    exact (ENNReal.ofReal_lt_ofReal_iff hρ0).mpr hρ
  exact existsUnique_invariant_migrantKernel_of_one_lt (pos_and_lt_one_scaledMortality hρ0)
    ((tendsto_ofReal_mul_nhds_ofReal_iff hρ0.le).mpr (tendsto_mul_scaledMortality hρ0.le)) hgt_enn

/-- Critical mortality sequence `c(1) = 1 / 2` and `c(k) = 1 / k` for `k ≥ 2`, satisfying
`0 < c(k) < 1` for every `k : ℕ+` and `c(k) = (1 + η(k)) / k` with `η(1) = -1 / 2` and `η(k) = 0`
for all `k ≥ 2`. -/
noncomputable def criticalRecurrentMortality (k : ℕ+) : unitInterval :=
  if k = 1 then ⟨1 / 2, by norm_num⟩
  else ⟨1 / (k : ℝ), by
    have hk : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast k.pos
    exact ⟨by positivity, div_le_one_of_le₀ hk (by positivity)⟩⟩

/-- Definitional unfolding of `Papers.«arxiv-2304.06478».criticalRecurrentMortality`. -/
theorem criticalRecurrentMortality_def (k : ℕ+) :
    criticalRecurrentMortality k =
      if k = 1 then ⟨1 / 2, by norm_num⟩
      else ⟨1 / (k : ℝ),
        ⟨div_nonneg zero_le_one (Nat.cast_nonneg _),
         div_le_one_of_le₀ (by exact_mod_cast k.pos)
          (Nat.cast_pos.mpr k.pos).le⟩⟩ := by rfl

@[simp, grind =]
theorem coe_criticalRecurrentMortality_one : (criticalRecurrentMortality 1 : ℝ) = 1 / 2 := by
  simp [criticalRecurrentMortality_def]

/-- Evaluation of `criticalRecurrentMortality k` at `k ≠ 1`. -/
theorem coe_criticalRecurrentMortality_of_ne_one {k : ℕ+} (hk : k ≠ 1) :
    (criticalRecurrentMortality k : ℝ) = 1 / (k : ℝ) := by
  simp [criticalRecurrentMortality_def, hk]

/-- Every entry of `criticalRecurrentMortality` lies strictly in `(0, 1)`. -/
theorem pos_and_lt_one_criticalRecurrentMortality (k : ℕ+) :
    0 < (criticalRecurrentMortality k : ℝ) ∧ (criticalRecurrentMortality k : ℝ) < 1 := by
  by_cases hk : k = 1
  · subst hk
    rw [coe_criticalRecurrentMortality_one]
    norm_num
  · rw [coe_criticalRecurrentMortality_of_ne_one hk]
    have hk_gt1 : 1 < (k : ℕ) := by
      have hpos := k.pos
      have hne : (k : ℕ) ≠ 1 := fun h ↦ hk (PNat.eq h)
      omega
    have hk_real : (1 : ℝ) < (k : ℝ) := by exact_mod_cast hk_gt1
    exact ⟨by positivity, (div_lt_one (by positivity)).mpr hk_real⟩

/-- **Critical recurrence witness (`ρ = 1`).** `migrantKernel criticalRecurrentMortality` is
irreducible with respect to counting measure on `ℕ+` and recurrent at every state `x : ℕ+`, with
`c(k) = (1 + η(k)) / k` where `η(k) → 0` and `η(k) ≥ 0` eventually. -/
theorem isIrreducible_and_isRecurrent_criticalRecurrentMortality :
    (migrantKernel criticalRecurrentMortality).IsIrreducible Measure.count ∧
      ∀ x : ℕ+, (migrantKernel criticalRecurrentMortality).IsRecurrent x := by
  let η : ℕ+ → ℝ := fun k ↦ if k = 1 then -(1 / 2) else 0
  have hc_eta : ∀ k : ℕ+, (criticalRecurrentMortality k : ℝ) = (1 + η k) / (k : ℝ) := fun k ↦ by
    by_cases hk : k = 1
    · subst hk
      simp [η]
      norm_num
    · rw [coe_criticalRecurrentMortality_of_ne_one hk]
      simp [η, hk]
  have hη_nonneg : ∀ᶠ k : ℕ+ in atTop, 0 ≤ η k := by
    filter_upwards [eventually_ge_atTop (2 : ℕ+)] with k hk
    have hne : k ≠ 1 := by
      intro h
      rw [h] at hk
      exact absurd hk (by decide)
    simp [η, hne]
  exact ⟨isIrreducible_migrantKernel pos_and_lt_one_criticalRecurrentMortality,
    isRecurrent_migrantKernel_of_eta_eventually_nonneg pos_and_lt_one_criticalRecurrentMortality
      hc_eta hη_nonneg⟩

/-- Harmonic mortality sequence `c(k) = 1 / k` on `ℕ+`, realizing exact unit expected deaths
`k c(k) = 1` (`η = 0`) at every state `k : ℕ+`. -/
noncomputable def harmonicMortality (k : ℕ+) : unitInterval :=
  ⟨1 / (k : ℝ), by
    have hk : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast k.pos
    exact ⟨by positivity, div_le_one_of_le₀ hk (by positivity)⟩⟩

/-- Definitional unfolding of `Papers.«arxiv-2304.06478».harmonicMortality`. -/
theorem harmonicMortality_def (k : ℕ+) :
    harmonicMortality k =
      ⟨1 / (k : ℝ),
        ⟨div_nonneg zero_le_one (Nat.cast_nonneg _),
         div_le_one_of_le₀ (by exact_mod_cast k.pos) (Nat.cast_pos.mpr k.pos).le⟩⟩ := by rfl

@[simp, grind =]
theorem coe_harmonicMortality (k : ℕ+) : (harmonicMortality k : ℝ) = 1 / (k : ℝ) := by rfl

/-- Under `markovChainLaw ν (migrantKernel harmonicMortality)` for any finite initial measure `ν`
on `ℕ+`, the shifted reciprocal `t ↦ 1 / (N + ω t)` is a submartingale for every `N ≥ 0`. -/
theorem submartingale_inv_add_markovChainLaw_harmonicMortality
    (ν : Measure ℕ+) [IsFiniteMeasure ν] {N : ℝ} (hN : 0 ≤ N) :
    Submartingale (fun t (ω : ℕ → ℕ+) ↦ 1 / (N + (ω t : ℝ))) Filtration.piLE
      (markovChainLaw ν (migrantKernel harmonicMortality)) :=
  submartingale_inv_add_markovChainLaw_of_eta_nonneg (η := fun _ ↦ 0) ν
    (fun k ↦ by simp) (fun _ ↦ le_rfl) hN

/-- Concrete shifted-reciprocal submartingale under `migrantKernel harmonicMortality` started from
the non-absorbing state `2 : ℕ+`. -/
theorem submartingale_inv_add_dirac_two_harmonicMortality {N : ℝ} (hN : 0 ≤ N) :
    Submartingale (fun t (ω : ℕ → ℕ+) ↦ 1 / (N + (ω t : ℝ))) Filtration.piLE
      (markovChainLaw (Measure.dirac 2) (migrantKernel harmonicMortality)) :=
  submartingale_inv_add_markovChainLaw_harmonicMortality (Measure.dirac 2) hN

private def clampedPath : ℕ → (ℕ → ℕ+) → ℕ+
  | 0, ω => ω 0
  | n + 1, ω => min (ω (n + 1)) (clampedPath n ω + 1)

private def clampedDrop (n : ℕ) (ω : ℕ → ℕ+) : ℕ :=
  pathDrop (fun j ↦ clampedPath j ω) n

private lemma intCast_clampedPath_succ (n : ℕ) (ω : ℕ → ℕ+) :
    ((clampedPath (n + 1) ω : ℕ) : ℤ) =
      ((clampedPath n ω : ℕ) : ℤ) - (clampedDrop (n + 1) ω : ℤ) + 1 := by
  have hle : (clampedPath (n + 1) ω : ℕ) ≤ (clampedPath n ω : ℕ) + 1 := by
    simpa [PNat.add_coe] using
      (show (clampedPath (n + 1) ω : ℕ) ≤ (clampedPath n ω + 1 : ℕ+) from min_le_right _ _)
  have hpos : 1 ≤ (clampedPath (n + 1) ω : ℕ) := (clampedPath (n + 1) ω).pos
  simp only [clampedDrop, pathDrop_succ]
  omega

private lemma adapted_clampedPath :
    Adapted (Filtration.piLE (X := fun _ : ℕ ↦ ℕ+)) clampedPath := by
  intro n
  induction n with
  | zero => exact Filtration.adapted_piLE 0
  | succ n ih =>
    have h1 : Measurable[Filtration.piLE (n + 1)] (fun ω : ℕ → ℕ+ ↦ ω (n + 1)) :=
      Filtration.adapted_piLE (n + 1)
    have h2 : Measurable[Filtration.piLE (n + 1)] (clampedPath n) :=
      ih.mono (Filtration.piLE.mono (Nat.le_succ n)) le_rfl
    exact (Measurable.of_discrete :
      Measurable (fun p : ℕ+ × ℕ+ ↦ min p.1 (p.2 + 1))).comp (h1.prodMk h2)

private lemma clampedPath_eq_of_forall_step {ω : ℕ → ℕ+}
    (hstep : ∀ n : ℕ, ω (n + 1) ≤ ω n + 1) (n : ℕ) :
    clampedPath n ω = ω n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [clampedPath, ih]
    exact min_eq_left (hstep n)

private lemma isMarkovChain_clampedPath (c : ℕ+ → unitInterval) (ν : Measure ℕ+)
    [IsFiniteMeasure ν] :
    IsMarkovChain Filtration.piLE clampedPath (migrantKernel c)
      (markovChainLaw ν (migrantKernel c)) := by
  refine ⟨adapted_clampedPath, fun n f hf hb ↦ ?_⟩
  have hcoord := (isMarkovChain_markovChainLaw ν (migrantKernel c)).condExp_eq n f hf hb
  have hae : ∀ᵐ ω ∂markovChainLaw ν (migrantKernel c), ∀ j : ℕ, clampedPath j ω = ω j := by
    filter_upwards [ae_step_le_add_one_markovChainLaw ν c] with ω hω j
    exact clampedPath_eq_of_forall_step hω j
  have hL : (fun ω ↦ f (clampedPath (n + 1) ω)) =ᵐ[markovChainLaw ν (migrantKernel c)]
      fun ω ↦ f (ω (n + 1)) := by
    filter_upwards [hae] with ω hω
    rw [hω (n + 1)]
  have hR : (fun ω ↦ ∫ y, f y ∂migrantKernel c (clampedPath n ω)) =ᵐ[
      markovChainLaw ν (migrantKernel c)]
      fun ω ↦ ∫ y, f y ∂migrantKernel c (ω n) := by
    filter_upwards [hae] with ω hω
    rw [hω n]
  exact (condExp_congr_ae hL).trans (hcoord.trans hR.symm)

/-- Simultaneous non-vacuous filtered Markov-chain realizations across all phase regimes studied in
Sections 2–5 (`scaledMortality` for `ρ = 1 / 2` and `ρ = 2`, `powerMortality` for `a = 1 / 2`,
`a = 1`, `a = 3`, and `a = 3 / 2` with `k_a = 2`, `criticalRecurrentMortality`, and
`harmonicMortality`), all started from a common non-minimal state `x₀ ≠ 1` on a genuine probability
space `(Ω, mΩ, ℱ)` with coupled generation drops `Y` satisfying `X_{n + 1} = X_n - Y_{n + 1} + 1`
pointwise. -/
theorem exists_nondegenerate_migrantChain_witnesses :
    ∃ (Ω : Type) (mΩ : MeasurableSpace Ω) (ℱ : Filtration ℕ mΩ)
      (X : ℕ → Ω → ℕ+) (Y : ℕ → Ω → ℕ) (x₀ : ℕ+),
      x₀ ≠ 1 ∧
      (∀ (n : ℕ) (ω : Ω),
        ((X (n + 1) ω : ℕ) : ℤ) = ((X n ω : ℕ) : ℤ) - (Y (n + 1) ω : ℤ) + 1) ∧
      (∃ P₁ : Measure Ω, IsProbabilityMeasure P₁ ∧ P₁.map (X 0) = Measure.dirac x₀ ∧
        (∀ᵐ ω ∂P₁, X 0 ω = x₀) ∧
        IsMarkovChain ℱ X (migrantKernel (scaledMortality (1 / 2) (by norm_num))) P₁ ∧
        (migrantKernel (scaledMortality (1 / 2) (by norm_num))).IsIrreducible Measure.count ∧
        (∀ x : ℕ+, (migrantKernel (scaledMortality (1 / 2) (by norm_num))).IsTransient x) ∧
        TendstoInMeasure P₁ (fun n ω ↦ ((X n ω : ℕ) : ℝ) / (n : ℝ)) atTop
          (fun _ ↦ 1 - (1 / 2 : ℝ)) ∧
        (∀ᵐ ω ∂P₁, Tendsto (fun n : ℕ ↦ X n ω) atTop atTop)) ∧
      (∃ P₂ : Measure Ω, IsProbabilityMeasure P₂ ∧ P₂.map (X 0) = Measure.dirac x₀ ∧
        (∀ᵐ ω ∂P₂, X 0 ω = x₀) ∧
        IsMarkovChain ℱ X (migrantKernel (scaledMortality 2 (by norm_num))) P₂ ∧
        (migrantKernel (scaledMortality 2 (by norm_num))).IsIrreducible Measure.count ∧
        (∀ x : ℕ+, (migrantKernel (scaledMortality 2 (by norm_num))).IsPositiveRecurrent x) ∧
        (∃! π : Measure ℕ+, IsProbabilityMeasure π ∧
          (migrantKernel (scaledMortality 2 (by norm_num))).Invariant π)) ∧
      (∃ P₃ : Measure Ω, IsProbabilityMeasure P₃ ∧ P₃.map (X 0) = Measure.dirac x₀ ∧
        (∀ᵐ ω ∂P₃, X 0 ω = x₀) ∧
        IsMarkovChain ℱ X (migrantKernel (powerMortality (1 / 2))) P₃ ∧
        (migrantKernel (powerMortality (1 / 2))).IsIrreducible Measure.count ∧
        (∀ x : ℕ+, (migrantKernel (powerMortality (1 / 2))).IsPositiveRecurrent x) ∧
        (∃! π : Measure ℕ+, IsProbabilityMeasure π ∧
          (migrantKernel (powerMortality (1 / 2))).Invariant π)) ∧
      (∃ P₄ : Measure Ω, IsProbabilityMeasure P₄ ∧ P₄.map (X 0) = Measure.dirac x₀ ∧
        (∀ᵐ ω ∂P₄, X 0 ω = x₀) ∧
        IsMarkovChain ℱ X (migrantKernel criticalRecurrentMortality) P₄ ∧
        (migrantKernel criticalRecurrentMortality).IsIrreducible Measure.count ∧
        (∀ x : ℕ+, (migrantKernel criticalRecurrentMortality).IsRecurrent x)) ∧
      (∃ P₅ : Measure Ω, IsProbabilityMeasure P₅ ∧ P₅.map (X 0) = Measure.dirac x₀ ∧
        (∀ᵐ ω ∂P₅, X 0 ω = x₀) ∧
        IsMarkovChain ℱ X (migrantKernel (powerMortality 1)) P₅ ∧
        (migrantKernel (powerMortality 1)).IsIrreducible Measure.count ∧
        (∀ x : ℕ+, (migrantKernel (powerMortality 1)).IsTransient x) ∧
        (∀ x : ℕ+, ¬ (migrantKernel (powerMortality 1)).IsNullRecurrent x) ∧
        TendstoInMeasure P₅ (fun n ω ↦ ((X n ω : ℕ) : ℝ) / (n : ℝ)) atTop (fun _ ↦ (0 : ℝ)) ∧
        (∀ᵐ ω ∂P₅, Tendsto (fun n : ℕ ↦ X n ω) atTop atTop)) ∧
      (∃ P₆ : Measure Ω, IsProbabilityMeasure P₆ ∧ P₆.map (X 0) = Measure.dirac x₀ ∧
        (∀ᵐ ω ∂P₆, X 0 ω = x₀) ∧
        IsMarkovChain ℱ X (migrantKernel (powerMortality 3)) P₆ ∧
        (migrantKernel (powerMortality 3)).IsIrreducible Measure.count ∧
        (∀ x : ℕ+, (migrantKernel (powerMortality 3)).IsTransient x) ∧
        minDropBound (powerMortality 3) = 0 ∧
        TendstoInMeasure P₆ (fun n ω ↦ ((X n ω : ℕ) : ℝ) / (n : ℝ)) atTop (fun _ ↦ (1 : ℝ)) ∧
        (∀ᵐ ω ∂P₆, ∃ n₀ : ℕ, ∀ n ≥ n₀, X (n + 1) ω = X n ω + 1)) ∧
      (∃ P₇ : Measure Ω, IsProbabilityMeasure P₇ ∧ P₇.map (X 0) = Measure.dirac x₀ ∧
        (∀ᵐ ω ∂P₇, X 0 ω = x₀) ∧
        IsMarkovChain ℱ X (migrantKernel (powerMortality (3 / 2))) P₇ ∧
        (migrantKernel (powerMortality (3 / 2))).IsIrreducible Measure.count ∧
        (∀ x : ℕ+, (migrantKernel (powerMortality (3 / 2))).IsTransient x) ∧
        minDropBound (powerMortality (3 / 2)) = 2 ∧
        TendstoInMeasure P₇ (fun n ω ↦ ((X n ω : ℕ) : ℝ) / (n : ℝ)) atTop (fun _ ↦ (1 : ℝ)) ∧
        (∀ᵐ ω ∂P₇,
          (∃ n₀ : ℕ, ∀ n ≥ n₀, Y n ω ≤ 2) ∧ ∀ j ≤ 2, {n : ℕ | Y n ω = j}.Infinite)) ∧
      (∃ P₈ : Measure Ω, IsProbabilityMeasure P₈ ∧ P₈.map (X 0) = Measure.dirac x₀ ∧
        (∀ᵐ ω ∂P₈, X 0 ω = x₀) ∧
        IsMarkovChain ℱ X (migrantKernel harmonicMortality) P₈ ∧
        (0 < (harmonicMortality x₀ : ℝ) ∧ (harmonicMortality x₀ : ℝ) < 1) ∧
        (∀ k : ℕ+, (k : ℝ) * (harmonicMortality k : ℝ) = 1) ∧
        (∀ N : ℝ, 0 ≤ N → Submartingale (fun t ω ↦ 1 / (N + (X t ω : ℝ))) ℱ P₈)) := by
  refine ⟨ℕ → ℕ+, inferInstance, Filtration.piLE (X := fun _ : ℕ ↦ ℕ+),
    clampedPath, clampedDrop, (2 : ℕ+), by decide, intCast_clampedPath_succ, ?_⟩
  have hdirac (c : ℕ+ → unitInterval) :
      (markovChainLaw (Measure.dirac (2 : ℕ+)) (migrantKernel c)).map (clampedPath 0) =
        Measure.dirac (2 : ℕ+) :=
    markovChainLaw_map_eval_zero (Measure.dirac (2 : ℕ+)) (migrantKernel c)
  have hae0 (c : ℕ+ → unitInterval) :
      ∀ᵐ ω ∂markovChainLaw (Measure.dirac (2 : ℕ+)) (migrantKernel c),
        clampedPath 0 ω = (2 : ℕ+) :=
    markovChainLaw_dirac_ae_apply_zero (κ := migrantKernel c) 2
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · set c₁ := scaledMortality (1 / 2) (by norm_num)
    set P₁ := markovChainLaw (Measure.dirac (2 : ℕ+)) (migrantKernel c₁)
    have hMC₁ : IsMarkovChain Filtration.piLE clampedPath (migrantKernel c₁) P₁ :=
      isMarkovChain_clampedPath c₁ (Measure.dirac 2)
    have htrans₁ : ∀ x : ℕ+, (migrantKernel c₁).IsTransient x :=
      isTransient_migrantKernel_scaledMortality_of_lt_one (by norm_num) (by norm_num)
    exact ⟨P₁, inferInstance, hdirac c₁, hae0 c₁, hMC₁,
      isIrreducible_migrantKernel_scaledMortality (by norm_num), htrans₁,
      IsMarkovChain.tendstoInMeasure_div_scaledMortality_of_lt_one (by norm_num) (by norm_num) hMC₁,
      IsMarkovChain.ae_tendsto_atTop_of_forall_isTransient hMC₁ htrans₁⟩
  · set c₂ := scaledMortality 2 (by norm_num)
    set P₂ := markovChainLaw (Measure.dirac (2 : ℕ+)) (migrantKernel c₂)
    exact ⟨P₂, inferInstance, hdirac c₂, hae0 c₂,
      isMarkovChain_clampedPath c₂ (Measure.dirac 2),
      isIrreducible_migrantKernel_scaledMortality (by norm_num),
      isPositiveRecurrent_migrantKernel_scaledMortality_of_one_lt (by norm_num),
      existsUnique_invariant_migrantKernel_scaledMortality_of_one_lt (by norm_num)⟩
  · set P₃ := markovChainLaw (Measure.dirac (2 : ℕ+)) (migrantKernel (powerMortality (1 / 2)))
    exact ⟨P₃, inferInstance, hdirac _, hae0 _,
      isMarkovChain_clampedPath (powerMortality (1 / 2)) (Measure.dirac 2),
      isIrreducible_migrantKernel_powerMortality (1 / 2),
      isPositiveRecurrent_migrantKernel_powerMortality_of_lt_one (by norm_num),
      existsUnique_invariant_migrantKernel_powerMortality_of_lt_one (by norm_num)⟩
  · set P₄ := markovChainLaw (Measure.dirac (2 : ℕ+)) (migrantKernel criticalRecurrentMortality)
    obtain ⟨hirr₄, hrec₄⟩ := isIrreducible_and_isRecurrent_criticalRecurrentMortality
    exact ⟨P₄, inferInstance, hdirac _, hae0 _,
      isMarkovChain_clampedPath criticalRecurrentMortality (Measure.dirac 2),
      hirr₄, hrec₄⟩
  · set P₅ := markovChainLaw (Measure.dirac (2 : ℕ+)) (migrantKernel (powerMortality 1))
    have hMC₅ :
        IsMarkovChain Filtration.piLE clampedPath (migrantKernel (powerMortality 1)) P₅ :=
      isMarkovChain_clampedPath (powerMortality 1) (Measure.dirac 2)
    exact ⟨P₅, inferInstance, hdirac _, hae0 _, hMC₅,
      isIrreducible_migrantKernel_powerMortality 1,
      isTransient_migrantKernel_powerMortality_one,
      not_isNullRecurrent_migrantKernel_powerMortality 1,
      IsMarkovChain.tendstoInMeasure_div_powerMortality_one hMC₅,
      IsMarkovChain.ae_tendsto_atTop_of_forall_isTransient hMC₅
        isTransient_migrantKernel_powerMortality_one⟩
  · set P₆ := markovChainLaw (Measure.dirac (2 : ℕ+)) (migrantKernel (powerMortality 3))
    have hMC₆ :
        IsMarkovChain Filtration.piLE clampedPath (migrantKernel (powerMortality 3)) P₆ :=
      isMarkovChain_clampedPath (powerMortality 3) (Measure.dirac 2)
    exact ⟨P₆, inferInstance, hdirac _, hae0 _, hMC₆,
      isIrreducible_migrantKernel_powerMortality 3,
      isTransient_migrantKernel_powerMortality_of_one_lt (by norm_num),
      minDropBound_powerMortality_of_two_lt (by norm_num),
      IsMarkovChain.tendstoInMeasure_div_powerMortality_of_one_lt hMC₆ (by norm_num),
      IsMarkovChain.ae_eventually_succ_eq_add_one_powerMortality_of_two_lt hMC₆ (by norm_num)⟩
  · set P₇ := markovChainLaw (Measure.dirac (2 : ℕ+)) (migrantKernel (powerMortality (3 / 2)))
    have hMC₇ :
        IsMarkovChain Filtration.piLE clampedPath (migrantKernel (powerMortality (3 / 2))) P₇ :=
      isMarkovChain_clampedPath (powerMortality (3 / 2)) (Measure.dirac 2)
    have hk₂ : (((2 : ℕ+) : ℝ) + 2) / (((2 : ℕ+) : ℝ) + 1) < (3 / 2 : ℝ) ∧
        (3 / 2 : ℝ) ≤ (((2 : ℕ+) : ℝ) + 1) / ((2 : ℕ+) : ℝ) := by
      rw [show ((2 : ℕ+) : ℕ) = 2 from rfl]
      norm_num
    exact ⟨P₇, inferInstance, hdirac _, hae0 _, hMC₇,
      isIrreducible_migrantKernel_powerMortality (3 / 2),
      isTransient_migrantKernel_powerMortality_of_one_lt (by norm_num),
      minDropBound_powerMortality_eq_of_mem_Ioc (by norm_num) hk₂,
      IsMarkovChain.tendstoInMeasure_div_powerMortality_of_one_lt hMC₇ (by norm_num),
      IsMarkovChain.ae_eventually_le_and_infinite_eq_powerMortality_of_mem_Ioc hMC₇
        intCast_clampedPath_succ (by norm_num) hk₂⟩
  · set P₈ := markovChainLaw (Measure.dirac (2 : ℕ+)) (migrantKernel harmonicMortality)
    have hMC₈ : IsMarkovChain Filtration.piLE clampedPath (migrantKernel harmonicMortality) P₈ :=
      isMarkovChain_clampedPath harmonicMortality (Measure.dirac 2)
    refine ⟨P₈, inferInstance, hdirac _, hae0 _, hMC₈, ?_, ?_, ?_⟩
    · rw [coe_harmonicMortality, show ((2 : ℕ+) : ℕ) = 2 from rfl]
      norm_num
    · intro k
      rw [coe_harmonicMortality, mul_one_div, div_self (Nat.cast_ne_zero.mpr k.ne_zero)]
    · intro N hN
      exact submartingale_inv_add_of_eta_nonneg hMC₈ (η := fun _ ↦ 0) (fun k ↦ by simp)
        (fun _ ↦ le_rfl) hN

end Papers.arxiv_2304_06478
