module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Alice Contat, Nicolas Curien, Perrine Lacroix, Etienne Lasalle, and Vincent Rivoirard,
"Eve, Adam and the Preferential Attachment Tree", arXiv:2303.04752,
https://arxiv.org/abs/2303.04752 (also published in Probability Theory and Related Fields, 2024,
DOI: https://doi.org/10.1007/s00440-023-01253-1). Original paper copyright (c) 2023 the authors,
licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
(Section 5, https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original authors
is implied. See README.md. -/

public import Mathlib.Probability.CDF
public import Mathlib.Probability.Distributions.Bernoulli
public import Mathlib.Probability.Distributions.Poisson.Basic
public import Mathlib.Probability.Martingale.Basic

import PaperLib.Probability.Concentration.SequentialChernoff
import PaperLib.Probability.Martingale.Concentration
import TauCeti.Probability.Distributions.Poisson.Sum
import TauCeti.Probability.StochasticOrder

/-!
# Maximal Inequalities, Sequential Exponential Bounds, and Bernoulli–Poisson Domination

This module collects the reusable martingale maximal bounds, stopped sequential exponential MGF
and Bennett-rate tail inequalities, and Bernoulli-to-Poisson stochastic domination results used in
the formalization of *Eve, Adam and the Preferential Attachment Tree* (`arXiv:2303.04752`):

1. **Shifted supermartingale maximal bound**: `ProbabilityTheory.shiftedFiltration` and
   `ProbabilityTheory.supermartingale_exists_ge_three_mul_le`, bounding
   `P.real (E ∩ {ω | ∃ n ≥ k, 3 * D k ω ≤ D n ω})` by `(1 / 3 : ℝ) * P.real E` via Ville's
   maximal inequality applied to the normalized stopped process
   `M m ω = if ω ∈ E then D (k + m) ω / D k ω else 0`.
2. **Stopped sequential exponential MGF and Bennett-rate tail bounds**: for a monotone filtration
   `ℋ`, nested predictable stopping events `A`, adapted `[0, 1]`-valued increments `J`, and upper
   conditional expectation bounds `p`, conditioning yields the product and exponential MGF bounds
   `ProbabilityTheory.integral_indicator_exp_mul_sum_range_le_prod` and
   `ProbabilityTheory.integral_indicator_exp_mul_sum_range_le_exp_sum`, and at tilt `u = log 2` the
   upper-tail inequality `ProbabilityTheory.measureReal_inter_sum_range_ge_le_exp_bennett_two`.
3. **Bernoulli-to-Poisson stochastic domination and Bennett Poisson tail**: Bennett's upper-tail
   bound `ProbabilityTheory.poissonMeasure_real_ge_two_mul_le` at level `2 * r`, single-trial
   stochastic domination `ProbabilityTheory.cdf_poissonMeasure_le_cdf_bernoulli_of_lt_half` of
   `bernoulliMeasure (1 : ℝ) 0 ⟨p, ...⟩` by `(poissonMeasure (2 * p).toNNReal).map Nat.cast` for
   `0 ≤ p < 1 / 2`, convolution monotonicity
   `ProbabilityTheory.cdf_map_sum_le_cdf_map_sum_of_iIndepFun` and
   `ProbabilityTheory.cdf_poissonMeasure_sum_le_of_independent` for sums of independent trials, and
   the resulting tail bound `ProbabilityTheory.measureReal_sum_ge_le_poissonMeasure_of_independent`.

## Main declarations

* `ProbabilityTheory.shiftedFiltration`,
  `ProbabilityTheory.shiftedFiltration_def`,
  `ProbabilityTheory.shiftedFiltration_apply`,
  `ProbabilityTheory.supermartingale_shifted`,
  `ProbabilityTheory.supermartingale_exists_ge_mul_le`,
  `ProbabilityTheory.supermartingale_exists_ge_three_mul_le`: shifted filtration and Ville maximal
  inequality from a starting time `k`.
* `ProbabilityTheory.integral_indicator_exp_mul_sum_range_le_prod`,
  `ProbabilityTheory.integral_indicator_exp_mul_sum_range_le_exp_sum`,
  `ProbabilityTheory.measureReal_inter_sum_range_ge_le_exp_bennett_two`: stopped sequential MGF and
  factor-`2` Bennett-rate upper-tail bounds for adapted `[0, 1]` variables.
* `ProbabilityTheory.poissonMeasure_real_ge_two_mul_le`,
  `ProbabilityTheory.cdf_poissonMeasure_le_cdf_bernoulli_of_lt_half`,
  `ProbabilityTheory.cdf_map_sum_le_cdf_map_sum_of_iIndepFun`,
  `ProbabilityTheory.cdf_poissonMeasure_sum_le_of_independent`,
  `ProbabilityTheory.cdf_map_sum_poissonMeasure_le_of_independent`,
  `ProbabilityTheory.measureReal_sum_ge_le_poissonMeasure_of_independent`: Bernoulli-to-Poisson
  stochastic domination and Bennett Poisson upper-tail bounds.

## Source correspondence

* `adam_BA.tex`, `\label{prop:adam_in_the_packet}` (lines 424–428):
  `ProbabilityTheory.shiftedFiltration`, `ProbabilityTheory.supermartingale_exists_ge_mul_le`,
  `ProbabilityTheory.supermartingale_exists_ge_three_mul_le`.
* `adam_BA.tex`, `\label{prop:size_packet}` (lines 635–675):
  `ProbabilityTheory.integral_indicator_exp_mul_sum_range_le_prod`,
  `ProbabilityTheory.integral_indicator_exp_mul_sum_range_le_exp_sum`,
  `ProbabilityTheory.measureReal_inter_sum_range_ge_le_exp_bennett_two`,
  `ProbabilityTheory.poissonMeasure_real_ge_two_mul_le`,
  `ProbabilityTheory.cdf_poissonMeasure_le_cdf_bernoulli_of_lt_half`,
  `ProbabilityTheory.cdf_poissonMeasure_sum_le_of_independent`,
  `ProbabilityTheory.cdf_map_sum_poissonMeasure_le_of_independent`,
  `ProbabilityTheory.measureReal_sum_ge_le_poissonMeasure_of_independent`.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2303_04752

open Filter MeasureTheory ProbabilityTheory Real Set
open scoped NNReal ENNReal MeasureTheory ProbabilityTheory

/-! ### Shifted supermartingale maximal inequality -/

section ShiftedVille

/-- Time-shifted discrete filtration `m ↦ ℱ (k + m)` starting at time `k : ℕ`. -/
def shiftedFiltration {Ω : Type*} {mΩ : MeasurableSpace Ω}
    (ℱ : Filtration ℕ mΩ) (k : ℕ) : Filtration ℕ mΩ where
  seq m := ℱ (k + m)
  mono' _ _ hij := ℱ.mono (Nat.add_le_add_left hij k)
  le' m := ℱ.le (k + m)

/-- Definitional equation for `shiftedFiltration`. -/
theorem shiftedFiltration_def {Ω : Type*} {mΩ : MeasurableSpace Ω}
    (ℱ : Filtration ℕ mΩ) (k : ℕ) :
    (shiftedFiltration ℱ k : ℕ → MeasurableSpace Ω) = fun m ↦ ℱ (k + m) :=
  rfl

/-- Pointwise evaluation of `shiftedFiltration`. -/
@[simp, grind =]
theorem shiftedFiltration_apply {Ω : Type*} {mΩ : MeasurableSpace Ω}
    (ℱ : Filtration ℕ mΩ) (k m : ℕ) :
    shiftedFiltration ℱ k m = ℱ (k + m) :=
  rfl

/-- Shifting a supermartingale by `k : ℕ` yields a supermartingale with respect to
`shiftedFiltration ℱ k`. -/
theorem supermartingale_shifted {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} {ℱ : Filtration ℕ mΩ} {D : ℕ → Ω → ℝ}
    (hD : Supermartingale D ℱ P) (k : ℕ) :
    Supermartingale (fun m ω ↦ D (k + m) ω) (shiftedFiltration ℱ k) P :=
  ⟨fun m ↦ hD.stronglyMeasurable (k + m),
    fun _ _ hij ↦ hD.condExp_ae_le (Nat.add_le_add_left hij k),
    fun m ↦ hD.integrable (k + m)⟩

/-- **Stopping-event Ville maximal bound for shifted nonnegative supermartingales**: on a
probability space `(Ω, P)`, if `m ↦ D (k + m)` is a supermartingale with respect to
`shiftedFiltration ℱ k` satisfying `0 ≤ᵐ[P] D n` for all `n ≥ k`, `E` is `ℱ k`-measurable, and
`0 < c ≤ D k ω` on `E`, then for every threshold `l > 0`,
`P.real (E ∩ {ω | ∃ n ≥ k, l * D k ω ≤ D n ω}) ≤ (1 / l) * P.real E`. -/
theorem supermartingale_exists_ge_mul_le {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] {ℱ : Filtration ℕ mΩ}
    {D : ℕ → Ω → ℝ} {k : ℕ}
    (hD : Supermartingale (fun m ω ↦ D (k + m) ω) (shiftedFiltration ℱ k) P)
    (hD_nonneg : ∀ n ≥ k, 0 ≤ᵐ[P] D n) {E : Set Ω} (hE : MeasurableSet[ℱ k] E)
    {c l : ℝ} (hc : 0 < c) (hDc : ∀ ω ∈ E, c ≤ D k ω) (hl : 0 < l) :
    P.real (E ∩ {ω | ∃ n ≥ k, l * D k ω ≤ D n ω}) ≤ (1 / l) * P.real E := by
  let ℱ' : Filtration ℕ mΩ := shiftedFiltration ℱ k
  let M : ℕ → Ω → ℝ := fun m ω ↦ E.indicator (fun ω' ↦ D (k + m) ω' / D k ω') ω
  have hDk_meas : StronglyMeasurable[ℱ k] (D k) := hD.stronglyMeasurable 0
  have hadp : StronglyAdapted ℱ' M := fun m ↦ by
    have hE_m : MeasurableSet[ℱ' m] E := ℱ.mono (Nat.le_add_right k m) E hE
    have hDk_m : StronglyMeasurable[ℱ' m] (D k) :=
      hDk_meas.mono (ℱ.mono (Nat.le_add_right k m))
    have hDkm : StronglyMeasurable[ℱ' m] (fun ω ↦ D (k + m) ω) := hD.stronglyMeasurable m
    exact (hDkm.measurable.div hDk_m.measurable).stronglyMeasurable.indicator hE_m
  have hint : ∀ m, Integrable (M m) P := fun m ↦ by
    have hbound : ∀ ω, ‖M m ω‖ ≤ c⁻¹ * ‖D (k + m) ω‖ := fun ω ↦ by
      by_cases hω : ω ∈ E
      · have hDk_pos : 0 < D k ω := hc.trans_le (hDc ω hω)
        have hinv : (D k ω)⁻¹ ≤ c⁻¹ := inv_anti₀ hc (hDc ω hω)
        have hnorm : ‖M m ω‖ = (D k ω)⁻¹ * ‖D (k + m) ω‖ := by
          simp only [M, Set.indicator_of_mem hω, Real.norm_eq_abs]
          rw [abs_div, abs_of_pos hDk_pos, div_eq_mul_inv, mul_comm]
        rw [hnorm]
        exact mul_le_mul_of_nonneg_right hinv (norm_nonneg _)
      · simp only [M, Set.indicator_of_notMem hω, norm_zero]
        exact mul_nonneg (inv_nonneg.mpr hc.le) (norm_nonneg _)
    exact ((hD.integrable m).norm.const_mul c⁻¹).mono'
      ((hadp m).mono (ℱ'.le m)).aestronglyMeasurable (ae_of_all P hbound)
  have hM_super : Supermartingale M ℱ' P := by
    refine supermartingale_nat hadp hint fun m ↦ ?_
    let W : Ω → ℝ := E.indicator (fun ω ↦ (D k ω)⁻¹)
    have hW_meas : StronglyMeasurable[ℱ' m] W :=
      (hDk_meas.mono (ℱ.mono (Nat.le_add_right k m))).measurable.inv.stronglyMeasurable.indicator
        (ℱ.mono (Nat.le_add_right k m) E hE)
    have hW_nn : ∀ ω, 0 ≤ W ω := fun ω ↦ by
      by_cases hω : ω ∈ E
      · simp only [W, Set.indicator_of_mem hω, inv_nonneg]
        exact (hc.trans_le (hDc ω hω)).le
      · simp only [W, Set.indicator_of_notMem hω, le_refl]
    have hfact : M (m + 1) = W * (fun ω ↦ D (k + (m + 1)) ω) := by
      ext ω
      by_cases hω : ω ∈ E
      · simp only [M, W, Pi.mul_apply, Set.indicator_of_mem hω, div_eq_mul_inv, mul_comm]
      · simp only [M, W, Pi.mul_apply, Set.indicator_of_notMem hω, zero_mul]
    have hpull : P[M (m + 1) | ℱ' m] =ᵐ[P] W * P[fun ω ↦ D (k + (m + 1)) ω | ℱ' m] := by
      rw [hfact]
      exact condExp_mul_of_stronglyMeasurable_left hW_meas (hfact ▸ hint (m + 1))
        (hD.integrable (m + 1))
    filter_upwards [hpull, hD.condExp_ae_le (Nat.le_succ m)] with ω h1 h2
    rw [h1, Pi.mul_apply]
    have hle : W ω * P[fun ω' ↦ D (k + (m + 1)) ω' | ℱ' m] ω ≤ W ω * D (k + m) ω :=
      mul_le_mul_of_nonneg_left h2 (hW_nn ω)
    refine hle.trans_eq ?_
    by_cases hω : ω ∈ E
    · simp only [M, W, Set.indicator_of_mem hω, div_eq_mul_inv, mul_comm]
    · simp only [M, W, Set.indicator_of_notMem hω, zero_mul]
  have hM_nn : ∀ m, 0 ≤ᵐ[P] M m := fun m ↦ by
    filter_upwards [hD_nonneg (k + m) (Nat.le_add_right k m)] with ω hω
    have hω' : 0 ≤ D (k + m) ω := hω
    by_cases hωE : ω ∈ E
    · simp only [M, Set.indicator_of_mem hωE]
      exact div_nonneg hω' (hc.trans_le (hDc ω hωE)).le
    · simp only [M, Set.indicator_of_notMem hωE]
      exact le_rfl
  have hville := hM_super.mul_measureReal_exists_ge_le hM_nn hl.le
  have hM0 : M 0 = E.indicator (1 : Ω → ℝ) := by
    ext ω
    by_cases hω : ω ∈ E
    · have hDk_ne : D k ω ≠ 0 := (hc.trans_le (hDc ω hω)).ne'
      simp only [M, Set.indicator_of_mem hω, add_zero, div_self hDk_ne, Pi.one_apply]
    · simp only [M, Set.indicator_of_notMem hω]
  have hintM0 : ∫ ω, M 0 ω ∂P = P.real E := by
    rw [hM0, integral_indicator_one (ℱ.le k E hE)]
  have hsub : E ∩ {ω | ∃ n ≥ k, l * D k ω ≤ D n ω} ⊆ {ω | ∃ m : ℕ, l ≤ M m ω} := by
    rintro ω ⟨hωE, n, hkn, hn⟩
    refine ⟨n - k, ?_⟩
    have hDk_pos : 0 < D k ω := hc.trans_le (hDc ω hωE)
    simp only [M, Set.indicator_of_mem hωE, Nat.add_sub_of_le hkn, le_div_iff₀ hDk_pos]
    exact hn
  have hle : l * P.real (E ∩ {ω | ∃ n ≥ k, l * D k ω ≤ D n ω}) ≤ P.real E := by
    calc l * P.real (E ∩ {ω | ∃ n ≥ k, l * D k ω ≤ D n ω})
        ≤ l * P.real {ω | ∃ m : ℕ, l ≤ M m ω} :=
          mul_le_mul_of_nonneg_left (measureReal_mono hsub) hl.le
      _ ≤ ∫ ω, M 0 ω ∂P := hville
      _ = P.real E := hintM0
  rw [one_div, inv_mul_eq_div, le_div_iff₀' hl]
  exact hle

/-- **Stopping-event Ville maximal bound at threshold `3`**: on a probability space `(Ω, P)`, if
`m ↦ D (k + m)` is a supermartingale with respect to `shiftedFiltration ℱ k` satisfying
`0 ≤ᵐ[P] D n` for all `n ≥ k`, `E` is `ℱ k`-measurable, and `0 < c ≤ D k ω` on `E`, then
`P.real (E ∩ {ω | ∃ n ≥ k, 3 * D k ω ≤ D n ω}) ≤ (1 / 3 : ℝ) * P.real E`. -/
theorem supermartingale_exists_ge_three_mul_le {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] {ℱ : Filtration ℕ mΩ}
    {D : ℕ → Ω → ℝ} {k : ℕ}
    (hD : Supermartingale (fun m ω ↦ D (k + m) ω) (shiftedFiltration ℱ k) P)
    (hD_nonneg : ∀ n ≥ k, 0 ≤ᵐ[P] D n) {E : Set Ω} (hE : MeasurableSet[ℱ k] E)
    {c : ℝ} (hc : 0 < c) (hDc : ∀ ω ∈ E, c ≤ D k ω) :
    P.real (E ∩ {ω | ∃ n ≥ k, 3 * D k ω ≤ D n ω}) ≤ (1 / 3 : ℝ) * P.real E :=
  supermartingale_exists_ge_mul_le hD hD_nonneg hE hc hDc (by norm_num)

end ShiftedVille

/-! ### Time-varying stopped sequential MGF and Bennett-rate tail bounds -/

section TimeVaryingSequentialMGF

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}

private lemma le_of_step_mono {ℋ : ℕ → MeasurableSpace Ω}
    (hℋ_mono : ∀ j, ℋ j ≤ ℋ (j + 1)) {i j : ℕ} (hij : i ≤ j) : ℋ i ≤ ℋ j := by
  induction hij with
  | refl => exact le_rfl
  | step _ ih => exact ih.trans (hℋ_mono _)

private lemma measurableSet_stopped {ℋ : ℕ → MeasurableSpace Ω}
    (hℋ_le : ∀ j, ℋ j ≤ mΩ) {A : ℕ → Set Ω} (hA0 : A 0 = Set.univ)
    (hA_meas : ∀ j, MeasurableSet[ℋ j] (A (j + 1))) :
    ∀ n, MeasurableSet[mΩ] (A n)
  | 0 => hA0 ▸ MeasurableSet.univ
  | n + 1 => hℋ_le n _ (hA_meas n)

private lemma stronglyMeasurable_sum_range {ℋ : ℕ → MeasurableSpace Ω}
    (hℋ_mono : ∀ j, ℋ j ≤ ℋ (j + 1)) {J : ℕ → Ω → ℝ}
    (hJ_meas : ∀ j, StronglyMeasurable[ℋ (j + 1)] (J j)) (n : ℕ) :
    StronglyMeasurable[ℋ n] (fun ω ↦ ∑ j ∈ Finset.range n, J j ω) :=
  Finset.stronglyMeasurable_fun_sum _ fun j hj ↦
    (hJ_meas j).mono (le_of_step_mono hℋ_mono (Nat.succ_le_of_lt (Finset.mem_range.mp hj)))

private lemma integrable_exp_mul_sum_range_on [IsFiniteMeasure P]
    {ℋ : ℕ → MeasurableSpace Ω} (hℋ_mono : ∀ j, ℋ j ≤ ℋ (j + 1))
    (hℋ_le : ∀ j, ℋ j ≤ mΩ) {A : ℕ → Set Ω} (hA0 : A 0 = Set.univ)
    (hA_meas : ∀ j, MeasurableSet[ℋ j] (A (j + 1))) {J : ℕ → Ω → ℝ}
    (hJ_meas : ∀ j, StronglyMeasurable[ℋ (j + 1)] (J j))
    (hJ01 : ∀ j, ∀ᵐ ω ∂P, J j ω ∈ Set.Icc (0 : ℝ) 1) (u : ℝ) (n : ℕ) :
    Integrable ((A n).indicator (fun ω ↦ Real.exp (u * ∑ j ∈ Finset.range n, J j ω))) P := by
  have hS_meas : StronglyMeasurable[mΩ] (fun ω ↦ ∑ j ∈ Finset.range n, J j ω) :=
    (stronglyMeasurable_sum_range hℋ_mono hJ_meas n).mono (hℋ_le n)
  have hA_m : MeasurableSet[mΩ] (A n) := measurableSet_stopped hℋ_le hA0 hA_meas n
  refine Integrable.of_bound
    ((Real.continuous_exp.comp_stronglyMeasurable (hS_meas.const_mul u)).indicator
      hA_m).aestronglyMeasurable
    (Real.exp (|u| * (n : ℝ))) ?_
  have hall : ∀ᵐ ω ∂P, ∀ j ∈ Finset.range n, J j ω ∈ Set.Icc (0 : ℝ) 1 :=
    (Filter.eventually_all_finset (Finset.range n)).mpr fun j _ ↦ hJ01 j
  filter_upwards [hall] with ω hω
  by_cases hωA : ω ∈ A n
  · simp only [Set.indicator_of_mem hωA, Real.norm_of_nonneg (Real.exp_pos _).le]
    have hsum_nn : 0 ≤ ∑ j ∈ Finset.range n, J j ω :=
      Finset.sum_nonneg fun j hj ↦ (hω j hj).1
    have hsum_le : ∑ j ∈ Finset.range n, J j ω ≤ (n : ℝ) := by
      simpa using Finset.sum_le_card_nsmul (Finset.range n) (fun j ↦ J j ω) 1
        fun j hj ↦ (hω j hj).2
    refine Real.exp_le_exp.mpr ?_
    calc u * ∑ j ∈ Finset.range n, J j ω
        ≤ |u| * ∑ j ∈ Finset.range n, J j ω := mul_le_mul_of_nonneg_right (le_abs_self u) hsum_nn
      _ ≤ |u| * (n : ℝ) := mul_le_mul_of_nonneg_left hsum_le (abs_nonneg u)
  · simp only [Set.indicator_of_notMem hωA, norm_zero]
    exact (Real.exp_pos _).le

private lemma integrable_exp_mul_of_ae_mem_Icc_step [IsFiniteMeasure P]
    {J : Ω → ℝ} (hJ : AEMeasurable J P) (h01 : ∀ᵐ ω ∂P, J ω ∈ Set.Icc (0 : ℝ) 1) (u : ℝ) :
    Integrable (fun ω ↦ Real.exp (u * J ω)) P := by
  refine Integrable.of_bound
    (Real.measurable_exp.comp_aemeasurable (hJ.const_mul u)).aestronglyMeasurable
    (Real.exp |u|) ?_
  filter_upwards [h01] with ω hω
  rw [Real.norm_of_nonneg (Real.exp_pos _).le, Real.exp_le_exp]
  calc u * J ω ≤ |u| * J ω := mul_le_mul_of_nonneg_right (le_abs_self u) hω.1
    _ ≤ |u| * 1 := mul_le_mul_of_nonneg_left hω.2 (abs_nonneg u)
    _ = |u| := mul_one _

/-- **Time-varying stopped sequential exponential MGF product bound**: on a probability space
`(Ω, P)` with monotone sub-σ-algebras `ℋ`, nested predictable stopping events `A`, adapted
`[0, 1]`-valued variables `J`, and nonnegative step bounds `p j` satisfying
`ω ∈ A (j + 1) → P[J j | ℋ j] ω ≤ p j` a.e. for all `j < n`, for every `u ≥ 0`:
`∫ ω in A n, exp (u * ∑ j ∈ range n, J j ω) ∂P ≤ ∏ j ∈ range n, (1 + p j * (exp u - 1))`. -/
theorem integral_indicator_exp_mul_sum_range_le_prod [IsProbabilityMeasure P]
    {ℋ : ℕ → MeasurableSpace Ω} (hℋ_mono : ∀ j, ℋ j ≤ ℋ (j + 1))
    (hℋ_le : ∀ j, ℋ j ≤ mΩ) {A : ℕ → Set Ω} (hA0 : A 0 = Set.univ)
    (hA_anti : ∀ j, A (j + 1) ⊆ A j) (hA_meas : ∀ j, MeasurableSet[ℋ j] (A (j + 1)))
    {J : ℕ → Ω → ℝ} (hJ_meas : ∀ j, StronglyMeasurable[ℋ (j + 1)] (J j))
    (hJ01 : ∀ j, ∀ᵐ ω ∂P, J j ω ∈ Set.Icc (0 : ℝ) 1) {p : ℕ → ℝ} (hp : ∀ j, 0 ≤ p j)
    {u : ℝ} (hu : 0 ≤ u) (n : ℕ)
    (hcond : ∀ j < n, ∀ᵐ ω ∂P, ω ∈ A (j + 1) → P[J j | ℋ j] ω ≤ p j) :
    ∫ ω in A n, Real.exp (u * ∑ j ∈ Finset.range n, J j ω) ∂P ≤
      ∏ j ∈ Finset.range n, (1 + p j * (Real.exp u - 1)) := by
  induction n with
  | zero =>
    simp only [hA0, Measure.restrict_univ, Finset.range_zero, Finset.sum_empty, mul_zero,
      Real.exp_zero, integral_const, smul_eq_mul, mul_one, probReal_univ, Finset.prod_empty,
      le_refl]
  | succ n ih =>
    have hIH := ih fun j hj ↦ hcond j (Nat.lt_succ_of_lt hj)
    let F : Ω → ℝ :=
      (A (n + 1)).indicator (fun ω ↦ Real.exp (u * ∑ j ∈ Finset.range n, J j ω))
    let G : Ω → ℝ := (A (n + 1)).indicator (fun ω ↦ Real.exp (u * J n ω))
    have hF_meas : StronglyMeasurable[ℋ n] F :=
      (Real.continuous_exp.comp_stronglyMeasurable
        ((stronglyMeasurable_sum_range hℋ_mono hJ_meas n).const_mul u)).indicator (hA_meas n)
    have hprod_eq :
        (A (n + 1)).indicator (fun ω ↦ Real.exp (u * ∑ j ∈ Finset.range (n + 1), J j ω)) =
          F * G := by
      ext ω
      by_cases hω : ω ∈ A (n + 1)
      · simp [F, G, Set.indicator_of_mem hω, Finset.sum_range_succ, mul_add, Real.exp_add]
      · simp [F, G, Set.indicator_of_notMem hω]
    have hprod_int : Integrable (F * G) P := by
      rw [← hprod_eq]
      exact integrable_exp_mul_sum_range_on hℋ_mono hℋ_le hA0 hA_meas hJ_meas hJ01 u (n + 1)
    have hJn_aem : AEMeasurable (J n) P := ((hJ_meas n).mono (hℋ_le (n + 1))).aemeasurable
    have hG_int : Integrable G P :=
      (integrable_exp_mul_of_ae_mem_Icc_step hJn_aem (hJ01 n) u).indicator
        (hℋ_le n _ (hA_meas n))
    have hAn_int :
        Integrable ((A n).indicator (fun ω ↦ Real.exp (u * ∑ j ∈ Finset.range n, J j ω))) P :=
      integrable_exp_mul_sum_range_on hℋ_mono hℋ_le hA0 hA_meas hJ_meas hJ01 u n
    let c : ℝ := 1 + p n * (Real.exp u - 1)
    have hc_nn : 0 ≤ c := by
      have hexp : 0 ≤ Real.exp u - 1 := sub_nonneg.mpr (Real.one_le_exp hu)
      have hmul : 0 ≤ p n * (Real.exp u - 1) := mul_nonneg (hp n) hexp
      dsimp only [c]
      linarith
    have hstep_G : P[G | ℋ n] ≤ᵐ[P] (A (n + 1)).indicator (fun _ ↦ c) := by
      have hexp_int := integrable_exp_mul_of_ae_mem_Icc_step hJn_aem (hJ01 n) u
      have hpos : 0 ≤ Real.exp u - 1 := sub_nonneg.mpr (Real.one_le_exp hu)
      filter_upwards [condExp_indicator hexp_int (hA_meas n),
        condExp_exp_mul_le_one_add_condExp_mul_exp_sub_one (hℋ_le n) hJn_aem (hJ01 n) u,
        hcond n (Nat.lt_succ_self n)] with ω h1 h2 h3
      change P[G | ℋ n] ω ≤ (A (n + 1)).indicator (fun _ ↦ c) ω
      rw [h1]
      by_cases hω : ω ∈ A (n + 1)
      · simp only [Set.indicator_of_mem hω, c]
        have hmul : P[J n | ℋ n] ω * (Real.exp u - 1) ≤ p n * (Real.exp u - 1) :=
          mul_le_mul_of_nonneg_right (h3 hω) hpos
        linarith
      · simp only [Set.indicator_of_notMem hω, le_refl]
    have hstep_FG :
        P[F * G | ℋ n] ≤ᵐ[P]
          c • (A n).indicator (fun ω ↦ Real.exp (u * ∑ j ∈ Finset.range n, J j ω)) := by
      filter_upwards [condExp_mul_of_stronglyMeasurable_left hF_meas hprod_int hG_int,
        hstep_G] with ω h1 h2
      rw [h1, Pi.mul_apply, Pi.smul_apply, smul_eq_mul]
      by_cases hω : ω ∈ A (n + 1)
      · have hωn : ω ∈ A n := hA_anti n hω
        have hF_val : F ω = Real.exp (u * ∑ j ∈ Finset.range n, J j ω) :=
          Set.indicator_of_mem hω _
        have h2' : P[G | ℋ n] ω ≤ c := by simpa [G, Set.indicator_of_mem hω] using h2
        rw [hF_val, Set.indicator_of_mem hωn]
        exact (mul_le_mul_of_nonneg_left h2' (Real.exp_pos _).le).trans_eq (mul_comm _ _)
      · have hF_zero : F ω = 0 := Set.indicator_of_notMem hω _
        rw [hF_zero, zero_mul]
        exact mul_nonneg hc_nn (Set.indicator_nonneg (fun _ _ ↦ (Real.exp_pos _).le) ω)
    have hA_succ_m : MeasurableSet[mΩ] (A (n + 1)) := hℋ_le n _ (hA_meas n)
    have hA_n_m : MeasurableSet[mΩ] (A n) := measurableSet_stopped hℋ_le hA0 hA_meas n
    calc ∫ ω in A (n + 1), Real.exp (u * ∑ j ∈ Finset.range (n + 1), J j ω) ∂P
        = ∫ ω, (F * G) ω ∂P := by rw [← integral_indicator hA_succ_m, hprod_eq]
      _ = ∫ ω, P[F * G | ℋ n] ω ∂P := (integral_condExp (hℋ_le n)).symm
      _ ≤ ∫ ω, c • (A n).indicator (fun ω ↦ Real.exp (u * ∑ j ∈ Finset.range n, J j ω)) ω ∂P :=
          integral_mono_ae integrable_condExp (hAn_int.smul c) hstep_FG
      _ = c * ∫ ω in A n, Real.exp (u * ∑ j ∈ Finset.range n, J j ω) ∂P := by
          rw [integral_smul, integral_indicator hA_n_m, smul_eq_mul]
      _ ≤ c * ∏ j ∈ Finset.range n, (1 + p j * (Real.exp u - 1)) :=
          mul_le_mul_of_nonneg_left hIH hc_nn
      _ = ∏ j ∈ Finset.range (n + 1), (1 + p j * (Real.exp u - 1)) := by
          rw [Finset.prod_range_succ, mul_comm]

/-- **Time-varying stopped sequential exponential MGF sum bound**: under the hypotheses of
`Papers.«arxiv-2303.04752».integral_indicator_exp_mul_sum_range_le_prod`, for every `u ≥ 0`:
`∫ ω in A n, exp (u * ∑ j ∈ range n, J j ω) ∂P ≤ exp ((exp u - 1) * ∑ j ∈ range n, p j)`. -/
theorem integral_indicator_exp_mul_sum_range_le_exp_sum [IsProbabilityMeasure P]
    {ℋ : ℕ → MeasurableSpace Ω} (hℋ_mono : ∀ j, ℋ j ≤ ℋ (j + 1))
    (hℋ_le : ∀ j, ℋ j ≤ mΩ) {A : ℕ → Set Ω} (hA0 : A 0 = Set.univ)
    (hA_anti : ∀ j, A (j + 1) ⊆ A j) (hA_meas : ∀ j, MeasurableSet[ℋ j] (A (j + 1)))
    {J : ℕ → Ω → ℝ} (hJ_meas : ∀ j, StronglyMeasurable[ℋ (j + 1)] (J j))
    (hJ01 : ∀ j, ∀ᵐ ω ∂P, J j ω ∈ Set.Icc (0 : ℝ) 1) {p : ℕ → ℝ} (hp : ∀ j, 0 ≤ p j)
    {u : ℝ} (hu : 0 ≤ u) (n : ℕ)
    (hcond : ∀ j < n, ∀ᵐ ω ∂P, ω ∈ A (j + 1) → P[J j | ℋ j] ω ≤ p j) :
    ∫ ω in A n, Real.exp (u * ∑ j ∈ Finset.range n, J j ω) ∂P ≤
      Real.exp ((Real.exp u - 1) * ∑ j ∈ Finset.range n, p j) := by
  refine (integral_indicator_exp_mul_sum_range_le_prod hℋ_mono hℋ_le hA0 hA_anti hA_meas hJ_meas
    hJ01 hp hu n hcond).trans ?_
  have hexp : 0 ≤ Real.exp u - 1 := sub_nonneg.mpr (Real.one_le_exp hu)
  calc ∏ j ∈ Finset.range n, (1 + p j * (Real.exp u - 1))
      ≤ ∏ j ∈ Finset.range n, Real.exp (p j * (Real.exp u - 1)) := by
        refine Finset.prod_le_prod₀ (fun j _ ↦ ?_) (fun j _ ↦ ?_)
        · exact add_nonneg zero_le_one (mul_nonneg (hp j) hexp)
        · linarith [Real.add_one_le_exp (p j * (Real.exp u - 1))]
    _ = Real.exp (∑ j ∈ Finset.range n, p j * (Real.exp u - 1)) := (Real.exp_sum _ _).symm
    _ = Real.exp ((Real.exp u - 1) * ∑ j ∈ Finset.range n, p j) := by
        rw [← Finset.sum_mul, mul_comm]

/-- **Time-varying stopped sequential factor-`2` Bennett-rate upper-tail bound**: under the
hypotheses of `Papers.«arxiv-2303.04752».integral_indicator_exp_mul_sum_range_le_prod`, for any
`Λ ≥ ∑ j ∈ range n, p j`,
`P.real (A n ∩ {ω | 2 * Λ ≤ ∑ j ∈ range n, J j ω}) ≤ exp (-Λ * (2 * log 2 - 1))`. -/
theorem measureReal_inter_sum_range_ge_le_exp_bennett_two [IsProbabilityMeasure P]
    {ℋ : ℕ → MeasurableSpace Ω} (hℋ_mono : ∀ j, ℋ j ≤ ℋ (j + 1))
    (hℋ_le : ∀ j, ℋ j ≤ mΩ) {A : ℕ → Set Ω} (hA0 : A 0 = Set.univ)
    (hA_anti : ∀ j, A (j + 1) ⊆ A j) (hA_meas : ∀ j, MeasurableSet[ℋ j] (A (j + 1)))
    {J : ℕ → Ω → ℝ} (hJ_meas : ∀ j, StronglyMeasurable[ℋ (j + 1)] (J j))
    (hJ01 : ∀ j, ∀ᵐ ω ∂P, J j ω ∈ Set.Icc (0 : ℝ) 1) {p : ℕ → ℝ} (hp : ∀ j, 0 ≤ p j)
    {n : ℕ} {Λ : ℝ} (hΛ : ∑ j ∈ Finset.range n, p j ≤ Λ)
    (hcond : ∀ j < n, ∀ᵐ ω ∂P, ω ∈ A (j + 1) → P[J j | ℋ j] ω ≤ p j) :
    P.real (A n ∩ {ω | 2 * Λ ≤ ∑ j ∈ Finset.range n, J j ω}) ≤
      Real.exp (-Λ * (2 * Real.log 2 - 1)) := by
  have hu : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
  have hmgf := integral_indicator_exp_mul_sum_range_le_exp_sum hℋ_mono hℋ_le hA0 hA_anti hA_meas
    hJ_meas hJ01 hp hu n hcond
  have hexp2 : Real.exp (Real.log 2) - 1 = 1 := by
    rw [Real.exp_log (by norm_num)]
    norm_num
  rw [hexp2, one_mul] at hmgf
  have hmgf_Λ : ∫ ω in A n, Real.exp (Real.log 2 * ∑ j ∈ Finset.range n, J j ω) ∂P ≤
      Real.exp Λ := hmgf.trans (Real.exp_le_exp.mpr hΛ)
  let S : Set Ω := A n ∩ {ω | 2 * Λ ≤ ∑ j ∈ Finset.range n, J j ω}
  have hS_meas : MeasurableSet[mΩ] S :=
    (measurableSet_stopped hℋ_le hA0 hA_meas n).inter
      (measurableSet_le measurable_const
        ((stronglyMeasurable_sum_range hℋ_mono hJ_meas n).mono (hℋ_le n)).measurable)
  have hAn_meas : MeasurableSet[mΩ] (A n) := measurableSet_stopped hℋ_le hA0 hA_meas n
  have hpt :
      S.indicator (fun _ ↦ Real.exp (2 * Real.log 2 * Λ)) ≤
        (A n).indicator (fun ω ↦ Real.exp (Real.log 2 * ∑ j ∈ Finset.range n, J j ω)) := by
    intro ω
    by_cases hω : ω ∈ S
    · simp only [Set.indicator_of_mem hω, Set.indicator_of_mem hω.1, Real.exp_le_exp]
      have hsum : 2 * Λ ≤ ∑ j ∈ Finset.range n, J j ω := by
        simpa only [S, Set.mem_inter_iff, Set.mem_ofPred_eq] using hω.2
      calc 2 * Real.log 2 * Λ = Real.log 2 * (2 * Λ) := by ring
        _ ≤ Real.log 2 * ∑ j ∈ Finset.range n, J j ω := mul_le_mul_of_nonneg_left hsum hu
    · simp only [Set.indicator_of_notMem hω]
      exact Set.indicator_nonneg (fun _ _ ↦ (Real.exp_pos _).le) ω
  have hint_S : Integrable (S.indicator (fun _ ↦ Real.exp (2 * Real.log 2 * Λ))) P :=
    (integrable_const _).indicator hS_meas
  have hint_An :
      Integrable ((A n).indicator (fun ω ↦ Real.exp (Real.log 2 * ∑ j ∈ Finset.range n, J j ω)))
        P :=
    integrable_exp_mul_sum_range_on hℋ_mono hℋ_le hA0 hA_meas hJ_meas hJ01 (Real.log 2) n
  have hmarkov : Real.exp (2 * Real.log 2 * Λ) * P.real S ≤ Real.exp Λ := by
    calc Real.exp (2 * Real.log 2 * Λ) * P.real S
        = ∫ ω, S.indicator (fun _ ↦ Real.exp (2 * Real.log 2 * Λ)) ω ∂P := by
          rw [integral_indicator hS_meas, setIntegral_const, smul_eq_mul, mul_comm]
      _ ≤ ∫ ω, (A n).indicator (fun ω ↦ Real.exp (Real.log 2 * ∑ j ∈ Finset.range n, J j ω)) ω
            ∂P :=
          integral_mono hint_S hint_An hpt
      _ = ∫ ω in A n, Real.exp (Real.log 2 * ∑ j ∈ Finset.range n, J j ω) ∂P :=
          integral_indicator hAn_meas
      _ ≤ Real.exp Λ := hmgf_Λ
  calc P.real S
      = Real.exp (-(2 * Real.log 2 * Λ)) * (Real.exp (2 * Real.log 2 * Λ) * P.real S) := by
        rw [← mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, one_mul]
    _ ≤ Real.exp (-(2 * Real.log 2 * Λ)) * Real.exp Λ :=
        mul_le_mul_of_nonneg_left hmarkov (Real.exp_pos _).le
    _ = Real.exp (-Λ * (2 * Real.log 2 - 1)) := by
        rw [← Real.exp_add]
        congr 1
        ring

end TimeVaryingSequentialMGF

/-! ### Bernoulli-to-Poisson stochastic domination and Bennett Poisson tail -/

section BernoulliPoissonDomination

/-- **Bennett upper-tail bound for Poisson at threshold `2 * r`**: for every `r : ℝ≥0` with
`0 < r`,
`(poissonMeasure r).real {k : ℕ | 2 * (r : ℝ) ≤ (k : ℝ)} ≤ exp (-(r : ℝ) * (2 * log 2 - 1))`. -/
theorem poissonMeasure_real_ge_two_mul_le {r : ℝ≥0} (hr : 0 < r) :
    (poissonMeasure r).real {k : ℕ | 2 * (r : ℝ) ≤ (k : ℝ)} ≤
      Real.exp (-(r : ℝ) * (2 * Real.log 2 - 1)) := by
  have hr_pos : 0 < (r : ℝ) := NNReal.coe_pos.mpr hr
  have hset :
      ({k : ℕ | 2 * (r : ℝ) ≤ (k : ℝ)} : Set ℕ) = {k : ℕ | (r : ℝ) ≤ (k : ℝ) - (r : ℝ)} := by
    ext k
    simp only [Set.mem_ofPred_eq]
    constructor <;> intro h <;> linarith
  have hrate : bennettRate ((r : ℝ) / (r : ℝ)) = 2 * Real.log 2 - 1 := by
    rw [div_self hr_pos.ne', bennettRate_def]
    norm_num
  rw [hset]
  simpa only [hrate] using poissonMeasure_real_sub_ge_le hr (t := (r : ℝ)) hr.le

/-- **Single-trial Bernoulli-to-Poisson stochastic domination**: for `0 ≤ p < 1 / 2`, the
real-valued Bernoulli law `bernoulliMeasure (1 : ℝ) 0 ⟨p, ...⟩` is stochastically dominated by the
real-valued Poisson law `(poissonMeasure (2 * p).toNNReal).map (Nat.cast : ℕ → ℝ)`. -/
theorem cdf_poissonMeasure_le_cdf_bernoulli_of_lt_half {p : ℝ} (hp0 : 0 ≤ p)
    (hp_half : p < 1 / 2) (x : ℝ) :
    cdf ((poissonMeasure (2 * p).toNNReal).map (Nat.cast : ℕ → ℝ)) x ≤
      cdf (bernoulliMeasure (1 : ℝ) 0 ⟨p, hp0, by linarith⟩) x := by
  let r : ℝ≥0 := (2 * p).toNNReal
  let q : unitInterval := ⟨p, hp0, by linarith⟩
  let μ : Measure ℝ := (poissonMeasure r).map (Nat.cast : ℕ → ℝ)
  let ν : Measure ℝ := bernoulliMeasure (1 : ℝ) 0 q
  rcases lt_or_ge x 0 with hx0 | hx0
  · have hpre : (Nat.cast : ℕ → ℝ) ⁻¹' Set.Iic x = ∅ := by
      ext k
      simp only [Set.mem_preimage, Set.mem_Iic, Set.mem_empty_iff_false, iff_false, not_le]
      exact hx0.trans_le (Nat.cast_nonneg k)
    have hμ0 : cdf μ x = 0 := by
      rw [Measure.cdf_map (poissonMeasure r) (Nat.cast : ℕ → ℝ) Measurable.of_discrete.aemeasurable,
        hpre, measureReal_empty]
    rw [hμ0]
    exact cdf_nonneg ν x
  · rcases lt_or_ge x 1 with hx1 | hx1
    · have hpre : (Nat.cast : ℕ → ℝ) ⁻¹' Set.Iic x = ({0} : Set ℕ) := by
        ext k
        simp only [Set.mem_preimage, Set.mem_Iic, Set.mem_singleton_iff]
        constructor
        · intro hk
          by_contra hk0
          have h1k : (1 : ℝ) ≤ (k : ℝ) := by
            exact_mod_cast Nat.succ_le_of_lt (Nat.pos_of_ne_zero hk0)
          linarith
        · rintro rfl
          simpa only [Nat.cast_zero] using hx0
      have hμ_val : cdf μ x = Real.exp (-(2 * p)) := by
        rw [Measure.cdf_map (poissonMeasure r) (Nat.cast : ℕ → ℝ)
            Measurable.of_discrete.aemeasurable,
          hpre, TauCeti.Probability.poissonMeasure_real_singleton_zero r,
          Real.coe_toNNReal (2 * p) (by linarith)]
      have hν_val : cdf ν x = 1 - p := by
        rw [cdf_eq_real]
        exact bernoulliMeasure_real_apply_of_notMem_of_mem q measurableSet_Iic
          (by simpa only [Set.mem_Iic, not_le] using hx1)
          (by simpa only [Set.mem_Iic] using hx0)
      have hexp_le : Real.exp (-(2 * p)) ≤ 1 - p := by
        have hconv := convexOn_exp.2 (Set.mem_univ (0 : ℝ)) (Set.mem_univ (-1 : ℝ))
          (by linarith : 0 ≤ 1 - 2 * p) (by linarith : 0 ≤ 2 * p) (by ring : 1 - 2 * p + 2 * p = 1)
        simp only [smul_eq_mul, mul_zero, zero_add, Real.exp_zero, mul_one, mul_neg_one] at hconv
        have hexp_neg1 : Real.exp (-1) ≤ 1 / 2 := by
          have h2 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
          rw [Real.exp_neg, ← one_div]
          exact one_div_le_one_div_of_le (by norm_num) h2
        calc Real.exp (-(2 * p))
            ≤ (1 - 2 * p) + 2 * p * Real.exp (-1) := hconv
          _ ≤ (1 - 2 * p) + 2 * p * (1 / 2) := by
              gcongr
          _ = 1 - p := by ring
      rw [hμ_val, hν_val]
      exact hexp_le
    · have hν1 : cdf ν x = 1 := by
        rw [cdf_eq_real]
        exact bernoulliMeasure_real_apply_of_mem_of_mem q measurableSet_Iic
          (by simpa only [Set.mem_Iic] using hx1)
          (by simpa only [Set.mem_Iic] using hx0)
      rw [hν1]
      exact cdf_le_one μ x

private lemma cdf_map_sum_le_cdf_map_sum_of_iIndepFun_all
    {Ω Ω' ι : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
    {P : Measure Ω} {Q : Measure Ω'}
    {X : ι → Ω → ℝ} {Y : ι → Ω' → ℝ}
    (hX_indep : iIndepFun X P) (hY_indep : iIndepFun Y Q)
    (hX_meas : ∀ i, AEMeasurable (X i) P)
    (hY_meas : ∀ i, AEMeasurable (Y i) Q)
    (s : Finset ι)
    (hcdf : ∀ i ∈ s, ∀ x : ℝ, cdf (Q.map (Y i)) x ≤ cdf (P.map (X i)) x)
    (x : ℝ) :
    cdf (Q.map fun ω ↦ ∑ i ∈ s, Y i ω) x ≤ cdf (P.map fun ω ↦ ∑ i ∈ s, X i ω) x := by
  classical
  have hP_prob : IsProbabilityMeasure P := hX_indep.isProbabilityMeasure
  have hQ_prob : IsProbabilityMeasure Q := hY_indep.isProbabilityMeasure
  induction s using Finset.induction_on generalizing x with
  | empty =>
    simp only [Finset.sum_empty]
    have hP0 : P.map (fun _ ↦ (0 : ℝ)) = Measure.dirac 0 := by simp
    have hQ0 : Q.map (fun _ ↦ (0 : ℝ)) = Measure.dirac 0 := by simp
    rw [hP0, hQ0]
  | @insert a s ha ih =>
    have hih : ∀ y, cdf (Q.map fun ω ↦ ∑ i ∈ s, Y i ω) y ≤
        cdf (P.map fun ω ↦ ∑ i ∈ s, X i ω) y :=
      ih (fun i hi ↦ hcdf i (Finset.mem_insert_of_mem hi))
    have hSX_aem : AEMeasurable (fun ω ↦ ∑ i ∈ s, X i ω) P :=
      Finset.aemeasurable_fun_sum s fun i _ ↦ hX_meas i
    have hSY_aem : AEMeasurable (fun ω ↦ ∑ i ∈ s, Y i ω) Q :=
      Finset.aemeasurable_fun_sum s fun i _ ↦ hY_meas i
    have hX_sum :
        P.map (fun ω ↦ ∑ i ∈ insert a s, X i ω) =
          (P.map fun ω ↦ ∑ i ∈ s, X i ω) ∗ P.map (X a) := by
      have hind := hX_indep.indepFun_finsetSum_of_notMem₀ hX_meas ha
      have hlaw := IndepFun.hasLaw_add
        (⟨Finset.aemeasurable_sum s fun i _ ↦ hX_meas i, rfl⟩ :
          HasLaw (∑ i ∈ s, X i) (P.map (∑ i ∈ s, X i)) P)
        (⟨hX_meas a, rfl⟩ : HasLaw (X a) (P.map (X a)) P) hind
      have hmap_s : P.map (∑ i ∈ s, X i) = P.map fun ω ↦ ∑ i ∈ s, X i ω := by
        congr 1; ext ω; simp only [Finset.sum_apply]
      have hfun : (∑ i ∈ s, X i) + X a = fun ω ↦ ∑ i ∈ insert a s, X i ω := by
        ext ω
        simp only [Pi.add_apply, Finset.sum_apply, Finset.sum_insert ha, add_comm]
      rw [← hfun, hlaw.map_eq, hmap_s]
    have hY_sum :
        Q.map (fun ω ↦ ∑ i ∈ insert a s, Y i ω) =
          (Q.map fun ω ↦ ∑ i ∈ s, Y i ω) ∗ Q.map (Y a) := by
      have hind := hY_indep.indepFun_finsetSum_of_notMem₀ hY_meas ha
      have hlaw := IndepFun.hasLaw_add
        (⟨Finset.aemeasurable_sum s fun i _ ↦ hY_meas i, rfl⟩ :
          HasLaw (∑ i ∈ s, Y i) (Q.map (∑ i ∈ s, Y i)) Q)
        (⟨hY_meas a, rfl⟩ : HasLaw (Y a) (Q.map (Y a)) Q) hind
      have hmap_s : Q.map (∑ i ∈ s, Y i) = Q.map fun ω ↦ ∑ i ∈ s, Y i ω := by
        congr 1; ext ω; simp only [Finset.sum_apply]
      have hfun : (∑ i ∈ s, Y i) + Y a = fun ω ↦ ∑ i ∈ insert a s, Y i ω := by
        ext ω
        simp only [Pi.add_apply, Finset.sum_apply, Finset.sum_insert ha, add_comm]
      rw [← hfun, hlaw.map_eq, hmap_s]
    have hP_s : IsProbabilityMeasure (P.map fun ω ↦ ∑ i ∈ s, X i ω) :=
      (Measure.isProbabilityMeasure_map_iff hSX_aem).mpr hP_prob
    have hQ_s : IsProbabilityMeasure (Q.map fun ω ↦ ∑ i ∈ s, Y i ω) :=
      (Measure.isProbabilityMeasure_map_iff hSY_aem).mpr hQ_prob
    have hP_a : IsProbabilityMeasure (P.map (X a)) :=
      (Measure.isProbabilityMeasure_map_iff (hX_meas a)).mpr hP_prob
    have hQ_a : IsProbabilityMeasure (Q.map (Y a)) :=
      (Measure.isProbabilityMeasure_map_iff (hY_meas a)).mpr hQ_prob
    rw [hX_sum, hY_sum]
    exact Measure.cdf_conv_le_cdf_conv hih (hcdf a (Finset.mem_insert_self a s)) x

/-- **Stochastic order for finite sums of independent real random variables**: if `(X i)` on
`(Ω, P)` and `(Y i)` on `(Ω', Q)` are mutually independent families such that `cdf (Q.map (Y i)) x
≤ cdf (P.map (X i)) x` for all `i ∈ s` and `x : ℝ`, then
`cdf (Q.map fun ω ↦ ∑ i ∈ s, Y i ω) x ≤ cdf (P.map fun ω ↦ ∑ i ∈ s, X i ω) x`. -/
theorem cdf_map_sum_le_cdf_map_sum_of_iIndepFun
    {Ω Ω' ι : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
    {P : Measure Ω} {Q : Measure Ω'} {s : Finset ι}
    {X : ι → Ω → ℝ} {Y : ι → Ω' → ℝ}
    (hX_indep : iIndepFun X P) (hY_indep : iIndepFun Y Q)
    (hX_meas : ∀ i ∈ s, AEMeasurable (X i) P)
    (hY_meas : ∀ i ∈ s, AEMeasurable (Y i) Q)
    (hcdf : ∀ i ∈ s, ∀ x : ℝ, cdf (Q.map (Y i)) x ≤ cdf (P.map (X i)) x)
    (x : ℝ) :
    cdf (Q.map fun ω ↦ ∑ i ∈ s, Y i ω) x ≤ cdf (P.map fun ω ↦ ∑ i ∈ s, X i ω) x := by
  have hX_sub : iIndepFun (fun i : {i // i ∈ s} ↦ X i.1) P :=
    hX_indep.precomp Subtype.val_injective
  have hY_sub : iIndepFun (fun i : {i // i ∈ s} ↦ Y i.1) Q :=
    hY_indep.precomp Subtype.val_injective
  have hsub := cdf_map_sum_le_cdf_map_sum_of_iIndepFun_all hX_sub hY_sub
    (fun i ↦ hX_meas i.1 i.2) (fun i ↦ hY_meas i.1 i.2) s.attach
    (fun i _ ↦ hcdf i.1 i.2) x
  have hsumX : (fun ω ↦ ∑ i ∈ s.attach, X i.1 ω) = fun ω ↦ ∑ i ∈ s, X i ω := by
    ext ω
    exact Finset.sum_attach s (fun i ↦ X i ω)
  have hsumY : (fun ω ↦ ∑ i ∈ s.attach, Y i.1 ω) = fun ω ↦ ∑ i ∈ s, Y i ω := by
    ext ω
    exact Finset.sum_attach s (fun i ↦ Y i ω)
  rwa [hsumX, hsumY] at hsub

/-- **Bernoulli-to-Poisson sum stochastic domination (independent Poisson vs Bernoulli sums)**:
if `(Y i)` are mutually independent Bernoulli variables on `(Ω, P)` with parameters `p i < 1 / 2`
for `i ∈ s`, and `(Z i)` are mutually independent Poisson variables on `(Ω', Q)` with rates
`(2 * p i).toNNReal` for `i ∈ s`, then `cdf (Q.map fun ω ↦ ((∑ i ∈ s, Z i ω : ℕ) : ℝ)) x ≤
cdf (P.map fun ω ↦ ∑ i ∈ s, Y i ω) x` for all `x : ℝ`. -/
theorem cdf_map_sum_poissonMeasure_le_of_independent
    {Ω Ω' ι : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
    {P : Measure Ω} {Q : Measure Ω'} {s : Finset ι} {p : ι → ℝ}
    (hp0 : ∀ i ∈ s, 0 ≤ p i) (hp_half : ∀ i ∈ s, p i < 1 / 2)
    {Y : ι → Ω → ℝ} (hY_indep : iIndepFun Y P)
    (hY_law : ∀ i (hi : i ∈ s),
      HasLaw (Y i) (bernoulliMeasure (1 : ℝ) 0
        ⟨p i, hp0 i hi, (hp_half i hi).le.trans (by norm_num)⟩) P)
    {Z : ι → Ω' → ℕ} (hZ_indep : iIndepFun Z Q)
    (hZ_law : ∀ i ∈ s, HasLaw (Z i) (poissonMeasure (2 * p i).toNNReal) Q) (x : ℝ) :
    cdf (Q.map fun ω ↦ ((∑ i ∈ s, Z i ω : ℕ) : ℝ)) x ≤
      cdf (P.map fun ω ↦ ∑ i ∈ s, Y i ω) x := by
  have hZ_real_indep : iIndepFun (fun i ω ↦ (Z i ω : ℝ)) Q :=
    hZ_indep.comp (fun _ ↦ (Nat.cast : ℕ → ℝ)) (fun _ ↦ Measurable.of_discrete)
  have hZ_real_law : ∀ i ∈ s,
      HasLaw (fun ω ↦ (Z i ω : ℝ)) ((poissonMeasure (2 * p i).toNNReal).map (Nat.cast : ℕ → ℝ))
        Q :=
    fun i hi ↦ (hasLaw_map Measurable.of_discrete.aemeasurable).fun_comp (hZ_law i hi)
  have hsum_cast : (fun ω ↦ ((∑ i ∈ s, Z i ω : ℕ) : ℝ)) = fun ω ↦ ∑ i ∈ s, (Z i ω : ℝ) := by
    ext ω
    exact Nat.cast_sum s (fun i ↦ Z i ω)
  rw [hsum_cast]
  refine cdf_map_sum_le_cdf_map_sum_of_iIndepFun hY_indep hZ_real_indep
    (fun i hi ↦ (hY_law i hi).aemeasurable) (fun i hi ↦ (hZ_real_law i hi).aemeasurable)
    (fun i hi y ↦ ?_) x
  rw [(hZ_real_law i hi).map_eq, (hY_law i hi).map_eq]
  exact cdf_poissonMeasure_le_cdf_bernoulli_of_lt_half (hp0 i hi) (hp_half i hi) y

/-- **Bernoulli-to-Poisson sum stochastic domination**: for mutually independent Bernoulli
variables `(Y i)` on `(Ω, P)` with parameters `0 ≤ p i < 1 / 2` (`i ∈ s`), the sum
`∑ i ∈ s, Y i` is stochastically dominated by the real-valued Poisson distribution of rate
`∑ i ∈ s, (2 * p i).toNNReal`. -/
theorem cdf_poissonMeasure_sum_le_of_independent
    {Ω ι : Type*} [MeasurableSpace Ω] {P : Measure Ω} {s : Finset ι} {p : ι → ℝ}
    (hp0 : ∀ i ∈ s, 0 ≤ p i) (hp_half : ∀ i ∈ s, p i < 1 / 2)
    {Y : ι → Ω → ℝ} (hY_indep : iIndepFun Y P)
    (hY_law : ∀ i (hi : i ∈ s),
      HasLaw (Y i) (bernoulliMeasure (1 : ℝ) 0
        ⟨p i, hp0 i hi, (hp_half i hi).le.trans (by norm_num)⟩) P) (x : ℝ) :
    cdf ((poissonMeasure (∑ i ∈ s, (2 * p i).toNNReal)).map (Nat.cast : ℕ → ℝ)) x ≤
      cdf (P.map fun ω ↦ ∑ i ∈ s, Y i ω) x := by
  let Q : Measure ({i // i ∈ s} → ℕ) :=
    Measure.pi fun i : {i // i ∈ s} ↦ poissonMeasure (2 * p i.1).toNNReal
  let Z : {i // i ∈ s} → ({i // i ∈ s} → ℕ) → ℕ := fun i ω ↦ ω i
  have hZ_indep : iIndepFun Z Q := iIndepFun_pi fun _ ↦ aemeasurable_id
  have hZ_law : ∀ i : {i // i ∈ s}, HasLaw (Z i) (poissonMeasure (2 * p i.1).toNNReal) Q :=
    fun i ↦ (measurePreserving_eval (fun j : {j // j ∈ s} ↦
      poissonMeasure (2 * p j.1).toNNReal) i).hasLaw
  have hsum_law :
      HasLaw (fun ω ↦ ∑ i ∈ s.attach, Z i ω)
        (poissonMeasure (∑ i ∈ s.attach, (2 * p i.1).toNNReal)) Q :=
    hZ_indep.hasLaw_sum_poissonMeasure fun i _ ↦ hZ_law i
  have hrate_eq : ∑ i ∈ s.attach, (2 * p i.1).toNNReal = ∑ i ∈ s, (2 * p i).toNNReal :=
    Finset.sum_attach s (fun i ↦ (2 * p i).toNNReal)
  have hmap_Z :
      Q.map (fun ω ↦ ((∑ i ∈ s.attach, Z i ω : ℕ) : ℝ)) =
        (poissonMeasure (∑ i ∈ s, (2 * p i).toNNReal)).map (Nat.cast : ℕ → ℝ) := by
    rw [← hrate_eq, ← hsum_law.map_eq,
      AEMeasurable.map_map_of_aemeasurable Measurable.of_discrete.aemeasurable
        hsum_law.aemeasurable]
    rfl
  have hY_sub : iIndepFun (fun i : {i // i ∈ s} ↦ Y i.1) P :=
    hY_indep.precomp Subtype.val_injective
  have hsum_Y : (fun ω ↦ ∑ i ∈ s.attach, Y i.1 ω) = fun ω ↦ ∑ i ∈ s, Y i ω := by
    ext ω
    exact Finset.sum_attach s (fun i ↦ Y i ω)
  rw [← hmap_Z, ← hsum_Y]
  exact cdf_map_sum_poissonMeasure_le_of_independent (fun i _ ↦ hp0 i.1 i.2)
    (fun i _ ↦ hp_half i.1 i.2) hY_sub (fun i _ ↦ hY_law i.1 i.2) hZ_indep
    (fun i _ ↦ hZ_law i) x

/-- **Upper-tail domination and Bennett Poisson bound for independent Bernoulli sums**: if
`(Y i)` are mutually independent Bernoulli variables on `(Ω, P)` with `0 ≤ p i < 1 / 2` for
`i ∈ s`, and `r := ∑ i ∈ s, (2 * p i).toNNReal` satisfies `0 < r`, then
`P.real {ω | 2 * (r : ℝ) ≤ ∑ i ∈ s, Y i ω} ≤ exp (-(r : ℝ) * (2 * log 2 - 1))`. -/
theorem measureReal_sum_ge_le_poissonMeasure_of_independent
    {Ω ι : Type*} [MeasurableSpace Ω] {P : Measure Ω} {s : Finset ι} {p : ι → ℝ}
    (hp0 : ∀ i ∈ s, 0 ≤ p i) (hp_half : ∀ i ∈ s, p i < 1 / 2)
    {Y : ι → Ω → ℝ} (hY_indep : iIndepFun Y P)
    (hY_law : ∀ i (hi : i ∈ s),
      HasLaw (Y i) (bernoulliMeasure (1 : ℝ) 0
        ⟨p i, hp0 i hi, (hp_half i hi).le.trans (by norm_num)⟩) P)
    (hr : 0 < ∑ i ∈ s, (2 * p i).toNNReal) :
    P.real {ω | 2 * ((∑ i ∈ s, (2 * p i).toNNReal : ℝ≥0) : ℝ) ≤ ∑ i ∈ s, Y i ω} ≤
      Real.exp (-((∑ i ∈ s, (2 * p i).toNNReal : ℝ≥0) : ℝ) * (2 * Real.log 2 - 1)) := by
  have hP_prob : IsProbabilityMeasure P := hY_indep.isProbabilityMeasure
  let r : ℝ≥0 := ∑ i ∈ s, (2 * p i).toNNReal
  let t : ℝ := 2 * (r : ℝ)
  let m : ℕ := Nat.ceil t
  let c : ℝ := (m : ℝ) - 1 / 2
  have hY_nat : ∀ i ∈ s, ∀ᵐ ω ∂P, ∃ k : ℕ, Y i ω = (k : ℝ) := fun i hi ↦ by
    let q : unitInterval := ⟨p i, hp0 i hi, (hp_half i hi).le.trans (by norm_num)⟩
    have h01_meas : MeasurableSet ({(0 : ℝ), 1} : Set ℝ) :=
      (measurableSet_singleton (1 : ℝ)).insert 0
    have h01_null : bernoulliMeasure (1 : ℝ) 0 q ({(0 : ℝ), 1}ᶜ) = 0 := by
      rw [bernoulliMeasure_apply_of_notMem_of_notMem q h01_meas.compl] <;> simp
    have hae : ∀ᵐ ω ∂P, Y i ω ∈ ({(0 : ℝ), 1} : Set ℝ) :=
      ((hY_law i hi).ae_iff (measurableSet_setOfPred.mp h01_meas)).mpr h01_null
    filter_upwards [hae] with ω hω
    rcases hω with h0 | h1
    · exact ⟨0, by simp [h0]⟩
    · exact ⟨1, by simp [Set.mem_singleton_iff.mp h1]⟩
  have hsum_nat : ∀ᵐ ω ∂P, ∃ k : ℕ, ∑ i ∈ s, Y i ω = (k : ℝ) := by
    have hall : ∀ᵐ ω ∂P, ∀ i ∈ s, ∃ k : ℕ, Y i ω = (k : ℝ) :=
      (Filter.eventually_all_finset s).mpr hY_nat
    filter_upwards [hall] with ω hω
    choose k hk using fun i : {i // i ∈ s} ↦ hω i.1 i.2
    refine ⟨∑ i ∈ s.attach, k i, ?_⟩
    rw [Nat.cast_sum, ← Finset.sum_attach s (fun i ↦ Y i ω)]
    exact Finset.sum_congr rfl fun i _ ↦ hk i
  have hnat_equiv : ∀ k : ℕ, (t ≤ (k : ℝ) ↔ c < (k : ℝ)) := fun k ↦ by
    constructor
    · intro hk
      have hmk : (m : ℝ) ≤ (k : ℝ) := by exact_mod_cast Nat.ceil_le.mpr hk
      dsimp only [c]
      linarith
    · intro hk
      have hmk : m ≤ k := by
        by_contra hlt
        push Not at hlt
        have hlt' : (k : ℝ) + 1 ≤ (m : ℝ) := by exact_mod_cast hlt
        dsimp only [c] at hk
        linarith
      exact (Nat.le_ceil t).trans (by exact_mod_cast hmk)
  have hP_ae_eq : ({ω | t ≤ ∑ i ∈ s, Y i ω} : Set Ω) =ᵐ[P] {ω | c < ∑ i ∈ s, Y i ω} := by
    filter_upwards [hsum_nat] with ω ⟨k, hk⟩
    change t ≤ ∑ i ∈ s, Y i ω ↔ c < ∑ i ∈ s, Y i ω
    rw [hk]
    exact hnat_equiv k
  let S : Ω → ℝ := fun ω ↦ ∑ i ∈ s, Y i ω
  have hS_aem : AEMeasurable S P :=
    Finset.aemeasurable_fun_sum s fun i hi ↦ (hY_law i hi).aemeasurable
  have hP_cdf : P.real {ω | c < S ω} = 1 - cdf (P.map S) c := by
    have hpre : {ω | c < S ω} = S ⁻¹' Set.Ioi c := rfl
    have hPs : IsProbabilityMeasure (P.map S) :=
      (Measure.isProbabilityMeasure_map_iff hS_aem).mpr hP_prob
    rw [hpre, ← map_measureReal_apply_of_aemeasurable hS_aem measurableSet_Ioi,
      Measure.measureReal_Ioi_eq_one_sub_cdf]
  have hPo_cdf :
      1 - cdf ((poissonMeasure r).map (Nat.cast : ℕ → ℝ)) c =
        (poissonMeasure r).real {k : ℕ | t ≤ (k : ℝ)} := by
    have hpre : (Nat.cast : ℕ → ℝ) ⁻¹' Set.Ioi c = {k : ℕ | t ≤ (k : ℝ)} := by
      ext k
      simp only [Set.mem_preimage, Set.mem_Ioi, Set.mem_ofPred_eq, hnat_equiv k]
    rw [← Measure.measureReal_Ioi_eq_one_sub_cdf,
      map_measureReal_apply Measurable.of_discrete measurableSet_Ioi, hpre]
  calc P.real {ω | t ≤ ∑ i ∈ s, Y i ω}
      = P.real {ω | c < S ω} := measureReal_congr hP_ae_eq
    _ = 1 - cdf (P.map S) c := hP_cdf
    _ ≤ 1 - cdf ((poissonMeasure r).map (Nat.cast : ℕ → ℝ)) c :=
        sub_le_sub_left (cdf_poissonMeasure_sum_le_of_independent hp0 hp_half hY_indep hY_law c) 1
    _ = (poissonMeasure r).real {k : ℕ | t ≤ (k : ℝ)} := hPo_cdf
    _ ≤ Real.exp (-(r : ℝ) * (2 * Real.log 2 - 1)) := poissonMeasure_real_ge_two_mul_le hr

end BernoulliPoissonDomination

end Papers.arxiv_2303_04752

end
