module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Shubhanshu Shekhar and Aaditya Ramdas, "Reducing sequential change detection to sequential
estimation", arXiv:2309.09111 (v2), https://arxiv.org/abs/2309.09111. Original paper copyright
(c) 2023 the authors, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See README.md. -/

public import PaperLib.Statistics.Sequential.EDetector
public import Mathlib.Probability.Independence.InfinitePi
public import Mathlib.Topology.MetricSpace.HausdorffDistance
public import Papers.arxiv_2309_09111.Defs

import PaperLib.Statistics.Sequential.WaldIdentity
import Mathlib.Probability.Distributions.Bernoulli

/-!
# Detection Delay Bounds for the Repeated-FCS Detector

This module formalizes Assumption 2.4 (deterministic width envelope for confidence sequences) and
Theorem 2.5 (expected detection delay bounds for non-partitioned and partitioned sequential change
detection) for the repeated forward confidence sequence (repeated-FCS) detector:

- **Deterministic width envelope (`HasWidthEnvelope`)**: a confidence sequence `C : ℕ → Ω → Set Θ`
  has deterministic width envelope `w : ℕ → ℝ` under `P` if `∀ n, 1 ≤ n → ∀ᵐ ω ∂P, ∀ θ' ∈ C n ω,
  ∀ θ'' ∈ C n ω, dist θ' θ'' ≤ w n` and `Filter.Tendsto w Filter.atTop (𝓝 0)` (compatible with
  `Metric.diam` via `HasWidthEnvelope.ae_diam_le`).
- **Detection delay scales (`nonPartitionedDelayScale`, `partitionedDelayScale`)**:
  `sInf {n : ℕ | 1 ≤ n ∧ w₀ + w₁ n < dist θ₀ θ₁}` and
  `sInf {n : ℕ | 1 ≤ n ∧ w₁ n < Metric.infDist θ₁ Θ₀}`, together with positive-separation
  existence and minimality APIs (`one_le_nonPartitionedDelayScale`,
  `add_lt_dist_of_nonPartitionedDelayScale`, `one_le_partitionedDelayScale`,
  `lt_infDist_of_partitionedDelayScale`).
- **Positive detection delay (`detectionDelay`)**: `detectionDelay τ T ω = ENat.toENNReal (τ ω) - T`
  in `ℝ≥0∞`, together with the block-partitioned tail-sum upper bound
  `lintegral_detectionDelay_le_tsum_block`.
- **Theorem 2.5 (Non-partitioned and partitioned SCD detection delay)**:
  Under pre-change coverage on `ℰ`, blockwise post-change width and miscoverage bounds, and mutual
  independence of the post-change block miscoverage events (together with independence from `ℰ` in
  the non-partitioned case), we prove both the sharp `u / (1 - α)` bound and the `(3 / (1 - α)) * u`
  bound:
  - Non-partitioned (`lintegral_detectionDelay_cond_le_div`,
    `lintegral_detectionDelay_cond_le_three_div`, `toReal_lintegral_detectionDelay_cond_le_div`,
    `toReal_lintegral_detectionDelay_cond_le_three_div`);
  - Partitioned (`lintegral_detectionDelay_partitioned_le_div`,
    `lintegral_detectionDelay_partitioned_le_three_div`,
    `toReal_lintegral_detectionDelay_partitioned_le_div`,
    `toReal_lintegral_detectionDelay_partitioned_le_three_div`).
- **Source discrepancy and edge-case witnesses**:
  `exists_partitioned_detectionDelay_strict_lt` exhibits a concrete probability space where all
  hypotheses of the partitioned bound hold and `E_T[(τ - T)^+] = 1 < (3 / (1 - α)) * u`, showing
  that the partitioned delay relation is an inequality `≤`.
  `partitionedDelayScale_empty_of_closure` shows why positive separation `0 < Metric.infDist θ₁ Θ₀`
  is needed when `w₁ ≥ 0` and `θ₁ ∈ closure Θ₀ \ Θ₀`.
- **Non-degenerate infinite-horizon witness**: `exists_nontrivial_detectionDelay_witness`
  constructs an explicit product-measure process on `ℕ → Bool` satisfying all hypotheses of
  both the non-partitioned and partitioned detection delay theorems simultaneously.

## Main declarations

- `Papers.arxiv_2309_09111.HasWidthEnvelope`, `Papers.arxiv_2309_09111.HasWidthEnvelope.ae_dist_le`,
  `Papers.arxiv_2309_09111.HasWidthEnvelope.tendsto_zero`,
  `Papers.arxiv_2309_09111.HasWidthEnvelope.ae_diam_le`.
- `Papers.arxiv_2309_09111.nonPartitionedDelayScale`,
  `Papers.arxiv_2309_09111.partitionedDelayScale`,
  `Papers.arxiv_2309_09111.detectionDelay`.
- `Papers.arxiv_2309_09111.lintegral_detectionDelay_cond_le_div`,
  `Papers.arxiv_2309_09111.lintegral_detectionDelay_cond_le_three_div`,
  `Papers.arxiv_2309_09111.toReal_lintegral_detectionDelay_cond_le_div`,
  `Papers.arxiv_2309_09111.toReal_lintegral_detectionDelay_cond_le_three_div`.
- `Papers.arxiv_2309_09111.lintegral_detectionDelay_partitioned_le_div`,
  `Papers.arxiv_2309_09111.lintegral_detectionDelay_partitioned_le_three_div`,
  `Papers.arxiv_2309_09111.toReal_lintegral_detectionDelay_partitioned_le_div`,
  `Papers.arxiv_2309_09111.toReal_lintegral_detectionDelay_partitioned_le_three_div`.
- `Papers.arxiv_2309_09111.exists_partitioned_detectionDelay_strict_lt`,
  `Papers.arxiv_2309_09111.partitionedDelayScale_empty_of_closure`,
  `Papers.arxiv_2309_09111.exists_alpha_k0_tail_exceeds_three_div`,
  `Papers.arxiv_2309_09111.exists_nontrivial_detectionDelay_witness`.

## Source correspondence

From `main.tex` (`arXiv:2309.09111v2`):

- `\label{assump:cs-width}`: `HasWidthEnvelope`, `HasWidthEnvelope.ae_dist_le`,
  `HasWidthEnvelope.tendsto_zero`, `HasWidthEnvelope.ae_diam_le`.
- `\label{prop:detection-delay-1}` and `\label{eq:u-def-problem-2}`:
  `nonPartitionedDelayScale`, `partitionedDelayScale`, `detectionDelay`,
  `lintegral_detectionDelay_cond_le_div`, `lintegral_detectionDelay_cond_le_three_div`,
  `lintegral_detectionDelay_partitioned_le_div`,
  `lintegral_detectionDelay_partitioned_le_three_div`.
- `\label{proof:detection-delay-1}`: `lintegral_detectionDelay_le_tsum_block`,
  `exists_partitioned_detectionDelay_strict_lt`, `partitionedDelayScale_empty_of_closure`,
  `exists_alpha_k0_tail_exceeds_three_div`, `exists_nontrivial_detectionDelay_witness`.
-/

@[expose] public section

open Filter Function MeasureTheory ProbabilityTheory Set Topology
open scoped ENNReal NNReal MeasureTheory ProbabilityTheory

namespace Papers.arxiv_2309_09111

/-! ### Deterministic width envelopes and delay scales -/

section WidthAndScale

variable {Ω Θ : Type*} [PseudoMetricSpace Θ]

/-- A confidence sequence `C : ℕ → Ω → Set Θ` satisfies the *deterministic width envelope*
property with width function `w : ℕ → ℝ` under measure `P` if for every `n ≥ 1`, `P`-almost surely
every pair of points in `C n ω` lies at distance at most `w n`, and `w n → 0` as `n → ∞`. -/
def HasWidthEnvelope {mΩ : MeasurableSpace Ω} (P : Measure Ω) (C : ℕ → Ω → Set Θ)
    (w : ℕ → ℝ) : Prop :=
  (∀ n, 1 ≤ n → ∀ᵐ ω ∂P, ∀ θ' ∈ C n ω, ∀ θ'' ∈ C n ω, dist θ' θ'' ≤ w n) ∧
    Tendsto w atTop (𝓝 0)

/-- Definitional expansion of `HasWidthEnvelope`. -/
lemma hasWidthEnvelope_def {mΩ : MeasurableSpace Ω} (P : Measure Ω) (C : ℕ → Ω → Set Θ)
    (w : ℕ → ℝ) :
    HasWidthEnvelope P C w =
      ((∀ n, 1 ≤ n → ∀ᵐ ω ∂P, ∀ θ' ∈ C n ω, ∀ θ'' ∈ C n ω, dist θ' θ'' ≤ w n) ∧
        Tendsto w atTop (𝓝 0)) :=
  rfl

/-- Characterization of `HasWidthEnvelope`. -/
lemma hasWidthEnvelope_iff {mΩ : MeasurableSpace Ω} {P : Measure Ω} {C : ℕ → Ω → Set Θ}
    {w : ℕ → ℝ} :
    HasWidthEnvelope P C w ↔
      (∀ n, 1 ≤ n → ∀ᵐ ω ∂P, ∀ θ' ∈ C n ω, ∀ θ'' ∈ C n ω, dist θ' θ'' ≤ w n) ∧
        Tendsto w atTop (𝓝 0) :=
  Iff.rfl

section WidthAPI

variable {mΩ : MeasurableSpace Ω} {P : Measure Ω} {C : ℕ → Ω → Set Θ} {w : ℕ → ℝ}

/-- Almost-sure pairwise distance bound from `HasWidthEnvelope`. -/
lemma HasWidthEnvelope.ae_dist_le (h : HasWidthEnvelope P C w) {n : ℕ} (hn : 1 ≤ n) :
    ∀ᵐ ω ∂P, ∀ θ' ∈ C n ω, ∀ θ'' ∈ C n ω, dist θ' θ'' ≤ w n :=
  h.1 n hn

/-- Convergence of the deterministic width envelope to `0`. -/
lemma HasWidthEnvelope.tendsto_zero (h : HasWidthEnvelope P C w) : Tendsto w atTop (𝓝 0) :=
  h.2

/-- Compatibility of `HasWidthEnvelope` with `Metric.diam` when `0 ≤ w n`. -/
lemma HasWidthEnvelope.ae_diam_le (h : HasWidthEnvelope P C w) {n : ℕ} (hn : 1 ≤ n)
    (hw : 0 ≤ w n) : ∀ᵐ ω ∂P, Metric.diam (C n ω) ≤ w n := by
  filter_upwards [h.ae_dist_le hn] with ω hω
  exact Metric.diam_le_of_forall_dist_le hw hω

end WidthAPI

/-- Critical post-change block length `u(θ₀, θ₁, T)` for non-partitioned sequential change
detection: `sInf {n : ℕ | 1 ≤ n ∧ w₀ + w₁ n < dist θ₀ θ₁}`. -/
noncomputable def nonPartitionedDelayScale (w₀ : ℝ) (w₁ : ℕ → ℝ) (θ₀ θ₁ : Θ) : ℕ :=
  sInf {n : ℕ | 1 ≤ n ∧ w₀ + w₁ n < dist θ₀ θ₁}

/-- Definitional formula for `nonPartitionedDelayScale`. -/
lemma nonPartitionedDelayScale_def (w₀ : ℝ) (w₁ : ℕ → ℝ) (θ₀ θ₁ : Θ) :
    nonPartitionedDelayScale w₀ w₁ θ₀ θ₁ = sInf {n : ℕ | 1 ≤ n ∧ w₀ + w₁ n < dist θ₀ θ₁} :=
  rfl

/-- Critical post-change block length `u(Θ₀, θ₁)` for partitioned sequential change detection:
`sInf {n : ℕ | 1 ≤ n ∧ w₁ n < Metric.infDist θ₁ Θ₀}`. -/
noncomputable def partitionedDelayScale (w₁ : ℕ → ℝ) (Θ₀ : Set Θ) (θ₁ : Θ) : ℕ :=
  sInf {n : ℕ | 1 ≤ n ∧ w₁ n < Metric.infDist θ₁ Θ₀}

/-- Definitional formula for `partitionedDelayScale`. -/
lemma partitionedDelayScale_def (w₁ : ℕ → ℝ) (Θ₀ : Set Θ) (θ₁ : Θ) :
    partitionedDelayScale w₁ Θ₀ θ₁ = sInf {n : ℕ | 1 ≤ n ∧ w₁ n < Metric.infDist θ₁ Θ₀} :=
  rfl

/-- Whenever `w₀ < dist θ₀ θ₁` and `w₁ n → 0`, the defining set for `nonPartitionedDelayScale` is
nonempty. -/
theorem nonPartitionedDelayScale_set_nonempty {w₀ : ℝ} {w₁ : ℕ → ℝ} {θ₀ θ₁ : Θ}
    (hw₀ : w₀ < dist θ₀ θ₁) (hw₁ : Tendsto w₁ atTop (𝓝 0)) :
    {n : ℕ | 1 ≤ n ∧ w₀ + w₁ n < dist θ₀ θ₁}.Nonempty := by
  have hε : 0 < dist θ₀ θ₁ - w₀ := sub_pos.mpr hw₀
  obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.mp hw₁) (dist θ₀ θ₁ - w₀) hε
  refine ⟨max N 1, le_max_right N 1, ?_⟩
  have hdist : |w₁ (max N 1)| < dist θ₀ θ₁ - w₀ := by
    simpa [Real.dist_eq, sub_zero] using hN (max N 1) (le_max_left N 1)
  have hlt : w₁ (max N 1) < dist θ₀ θ₁ - w₀ := (le_abs_self _).trans_lt hdist
  linarith

/-- Whenever `w₀ < dist θ₀ θ₁` and `w₁ n → 0`, `1 ≤ nonPartitionedDelayScale w₀ w₁ θ₀ θ₁`. -/
theorem one_le_nonPartitionedDelayScale {w₀ : ℝ} {w₁ : ℕ → ℝ} {θ₀ θ₁ : Θ}
    (hw₀ : w₀ < dist θ₀ θ₁) (hw₁ : Tendsto w₁ atTop (𝓝 0)) :
    1 ≤ nonPartitionedDelayScale w₀ w₁ θ₀ θ₁ :=
  (Nat.sInf_mem (nonPartitionedDelayScale_set_nonempty hw₀ hw₁)).1

/-- Whenever `w₀ < dist θ₀ θ₁` and `w₁ n → 0`, the non-partitioned delay scale satisfies
`w₀ + w₁ (nonPartitionedDelayScale w₀ w₁ θ₀ θ₁) < dist θ₀ θ₁`. -/
theorem add_lt_dist_of_nonPartitionedDelayScale {w₀ : ℝ} {w₁ : ℕ → ℝ} {θ₀ θ₁ : Θ}
    (hw₀ : w₀ < dist θ₀ θ₁) (hw₁ : Tendsto w₁ atTop (𝓝 0)) :
    w₀ + w₁ (nonPartitionedDelayScale w₀ w₁ θ₀ θ₁) < dist θ₀ θ₁ :=
  (Nat.sInf_mem (nonPartitionedDelayScale_set_nonempty hw₀ hw₁)).2

/-- Whenever `0 < Metric.infDist θ₁ Θ₀` and `w₁ n → 0`, the defining set for
`partitionedDelayScale` is nonempty. -/
theorem partitionedDelayScale_set_nonempty {w₁ : ℕ → ℝ} {Θ₀ : Set Θ} {θ₁ : Θ}
    (hsep : 0 < Metric.infDist θ₁ Θ₀) (hw₁ : Tendsto w₁ atTop (𝓝 0)) :
    {n : ℕ | 1 ≤ n ∧ w₁ n < Metric.infDist θ₁ Θ₀}.Nonempty := by
  obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.mp hw₁) (Metric.infDist θ₁ Θ₀) hsep
  refine ⟨max N 1, le_max_right N 1, ?_⟩
  have hdist : |w₁ (max N 1)| < Metric.infDist θ₁ Θ₀ := by
    simpa [Real.dist_eq, sub_zero] using hN (max N 1) (le_max_left N 1)
  exact (le_abs_self _).trans_lt hdist

/-- Whenever `0 < Metric.infDist θ₁ Θ₀` and `w₁ n → 0`, `1 ≤ partitionedDelayScale w₁ Θ₀ θ₁`. -/
theorem one_le_partitionedDelayScale {w₁ : ℕ → ℝ} {Θ₀ : Set Θ} {θ₁ : Θ}
    (hsep : 0 < Metric.infDist θ₁ Θ₀) (hw₁ : Tendsto w₁ atTop (𝓝 0)) :
    1 ≤ partitionedDelayScale w₁ Θ₀ θ₁ :=
  (Nat.sInf_mem (partitionedDelayScale_set_nonempty hsep hw₁)).1

/-- Whenever `0 < Metric.infDist θ₁ Θ₀` and `w₁ n → 0`, the partitioned delay scale satisfies
`w₁ (partitionedDelayScale w₁ Θ₀ θ₁) < Metric.infDist θ₁ Θ₀`. -/
theorem lt_infDist_of_partitionedDelayScale {w₁ : ℕ → ℝ} {Θ₀ : Set Θ} {θ₁ : Θ}
    (hsep : 0 < Metric.infDist θ₁ Θ₀) (hw₁ : Tendsto w₁ atTop (𝓝 0)) :
    w₁ (partitionedDelayScale w₁ Θ₀ θ₁) < Metric.infDist θ₁ Θ₀ :=
  (Nat.sInf_mem (partitionedDelayScale_set_nonempty hsep hw₁)).2

/-- When `θ₁ ∈ closure Θ₀` (for example `θ₁ ∈ closure Θ₀ \ Θ₀`) and `w₁ n ≥ 0` for all `n ≥ 1`,
`Metric.infDist θ₁ Θ₀ = 0`, so the defining set for `partitionedDelayScale w₁ Θ₀ θ₁` is empty
and `partitionedDelayScale w₁ Θ₀ θ₁ = 0`. -/
theorem partitionedDelayScale_empty_of_closure {w₁ : ℕ → ℝ} {Θ₀ : Set Θ} {θ₁ : Θ}
    (hclos : θ₁ ∈ closure Θ₀) (hw₁ : ∀ n, 1 ≤ n → 0 ≤ w₁ n) :
    {n : ℕ | 1 ≤ n ∧ w₁ n < Metric.infDist θ₁ Θ₀} = ∅ ∧
      partitionedDelayScale w₁ Θ₀ θ₁ = 0 := by
  have hzero : Metric.infDist θ₁ Θ₀ = 0 := Metric.infDist_zero_of_mem_closure hclos
  have hemp : {n : ℕ | 1 ≤ n ∧ w₁ n < Metric.infDist θ₁ Θ₀} = ∅ := by
    refine eq_empty_iff_forall_notMem.mpr fun n hn ↦ ?_
    rw [mem_ofPred_eq, hzero] at hn
    exact (hw₁ n hn.1).not_gt hn.2
  exact ⟨hemp, by rw [partitionedDelayScale_def, hemp, Nat.sInf_empty]⟩

end WidthAndScale

/-! ### Positive detection delay and block-tail summation -/

section DelayTail

variable {Ω : Type*}

/-- Positive detection delay `(τ - T)^+` in `ℝ≥0∞`:
`detectionDelay τ T ω = ENat.toENNReal (τ ω) - (T : ℝ≥0∞)`. -/
noncomputable def detectionDelay (τ : Ω → WithTop ℕ) (T : ℕ) (ω : Ω) : ℝ≥0∞ :=
  ENat.toENNReal (τ ω) - (T : ℝ≥0∞)

/-- Definitional formula for `detectionDelay`. -/
lemma detectionDelay_def (τ : Ω → WithTop ℕ) (T : ℕ) (ω : Ω) :
    detectionDelay τ T ω = ENat.toENNReal (τ ω) - (T : ℝ≥0∞) :=
  rfl

/-- At `τ ω = ⊤`, `detectionDelay τ T ω = ⊤`. -/
@[simp]
lemma detectionDelay_top {τ : Ω → WithTop ℕ} {T : ℕ} {ω : Ω} (h : τ ω = ⊤) :
    detectionDelay τ T ω = ⊤ := by
  rw [detectionDelay_def, h]
  change ENat.toENNReal (⊤ : ℕ∞) - (T : ℝ≥0∞) = ⊤
  rw [ENat.toENNReal_top, ENNReal.top_sub (ENNReal.natCast_ne_top T)]

/-- At a finite stopping time `τ ω = (n : WithTop ℕ)`,
`detectionDelay τ T ω = ((n - T : ℕ) : ℝ≥0∞)`. -/
@[simp]
lemma detectionDelay_coe {τ : Ω → WithTop ℕ} {T n : ℕ} {ω : Ω} (h : τ ω = (n : WithTop ℕ)) :
    detectionDelay τ T ω = ((n - T : ℕ) : ℝ≥0∞) := by
  rw [detectionDelay_def, h, show ENat.toENNReal (n : WithTop ℕ) = (n : ℝ≥0∞) from
    ENat.toENNReal_coe n]
  by_cases hTn : T ≤ n
  · refine ENNReal.sub_eq_of_eq_add (ENNReal.natCast_ne_top T) ?_
    norm_cast
    exact (Nat.sub_add_cancel hTn).symm
  · have hle : (n : ℝ≥0∞) ≤ (T : ℝ≥0∞) := Nat.cast_le.mpr (le_of_not_ge hTn)
    rw [tsub_eq_zero_of_le hle, Nat.sub_eq_zero_of_le (le_of_not_ge hTn), Nat.cast_zero]

private lemma detectionDelay_eq_tsum_indicator (τ : Ω → WithTop ℕ) (T : ℕ) (ω : Ω) :
    detectionDelay τ T ω =
      ∑' r : ℕ, {x : Ω | ((T + r : ℕ) : WithTop ℕ) < τ x}.indicator (fun _ ↦ (1 : ℝ≥0∞)) ω := by
  cases hτ : τ ω with
  | top =>
    have hlt : ∀ r : ℕ, ω ∈ {x : Ω | ((T + r : ℕ) : WithTop ℕ) < τ x} := fun r ↦ by
      simp [hτ]
    rw [detectionDelay_top hτ]
    simp_rw [Set.indicator_of_mem (hlt _)]
    exact (ENNReal.tsum_const_eq_top_of_ne_zero one_ne_zero).symm
  | coe n =>
    rw [detectionDelay_coe hτ, tsum_eq_sum (s := Finset.range (n - T))]
    · have hsum : ∑ r ∈ Finset.range (n - T),
          {x : Ω | ((T + r : ℕ) : WithTop ℕ) < τ x}.indicator (fun _ ↦ (1 : ℝ≥0∞)) ω =
          ∑ _ ∈ Finset.range (n - T), (1 : ℝ≥0∞) :=
        Finset.sum_congr rfl fun r hr ↦ by
          have hr_lt : T + r < n := by
            have := Finset.mem_range.mp hr
            omega
          have hmem : ω ∈ {x : Ω | ((T + r : ℕ) : WithTop ℕ) < τ x} := by
            change ((T + r : ℕ) : WithTop ℕ) < τ ω
            rw [hτ]
            exact WithTop.coe_lt_coe.mpr hr_lt
          rw [Set.indicator_of_mem hmem]
      rw [hsum]
      simp
    · intro r hr
      have hnot : ω ∉ {x : Ω | ((T + r : ℕ) : WithTop ℕ) < τ x} := by
        change ¬ ((T + r : ℕ) : WithTop ℕ) < τ ω
        rw [hτ, not_lt]
        have hr_ge : n ≤ T + r := by
          have := Finset.mem_range.not.mp hr
          omega
        exact WithTop.coe_le_coe.mpr hr_ge
      rw [Set.indicator_of_notMem hnot]

/-- Tail-sum identity for expected positive detection delay: for any measurable random time `τ` and
any measure `μ`,
`∫⁻ ω, detectionDelay τ T ω ∂μ = ∑' r : ℕ, μ {ω | ((T + r : ℕ) : WithTop ℕ) < τ ω}`. -/
theorem lintegral_detectionDelay_eq_tsum {mΩ : MeasurableSpace Ω} (μ : Measure Ω)
    {τ : Ω → WithTop ℕ} (hτ : Measurable τ) (T : ℕ) :
    ∫⁻ ω, detectionDelay τ T ω ∂μ =
      ∑' r : ℕ, μ {ω | ((T + r : ℕ) : WithTop ℕ) < τ ω} := by
  have hmeas (r : ℕ) : MeasurableSet {ω | ((T + r : ℕ) : WithTop ℕ) < τ ω} :=
    measurableSet_lt measurable_const hτ
  simp_rw [detectionDelay_eq_tsum_indicator]
  rw [lintegral_tsum fun r ↦ (measurable_const.indicator (hmeas r)).aemeasurable]
  congr 1 with r
  rw [lintegral_indicator (hmeas r), setLIntegral_const, one_mul]

/-- **Block-tail upper bound**: for any measurable random time `τ : Ω → WithTop ℕ`, any measure `μ`,
and any block size `u ≥ 1`, `∫⁻ ω, detectionDelay τ T ω ∂μ` is at most
`(u : ℝ≥0∞) * ∑' k : ℕ, μ {ω | ((T + k * u : ℕ) : WithTop ℕ) < τ ω}`. -/
theorem lintegral_detectionDelay_le_tsum_block {mΩ : MeasurableSpace Ω} (μ : Measure Ω)
    {τ : Ω → WithTop ℕ} (hτ : Measurable τ) (T : ℕ) {u : ℕ} (hu : 1 ≤ u) :
    ∫⁻ ω, detectionDelay τ T ω ∂μ ≤
      (u : ℝ≥0∞) * ∑' k : ℕ, μ {ω | ((T + k * u : ℕ) : WithTop ℕ) < τ ω} := by
  rw [lintegral_detectionDelay_eq_tsum μ hτ T]
  let φ : ℕ × Fin u → ℕ := fun p ↦ p.1 * u + p.2.1
  have hφ_bij : Function.Bijective φ := by
    constructor
    · intro ⟨k₁, j₁⟩ ⟨k₂, j₂⟩ h
      have hj₁ : j₁.1 < u := j₁.2
      have hj₂ : j₂.1 < u := j₂.2
      have hdiv : (k₁ * u + j₁.1) / u = (k₂ * u + j₂.1) / u := congrArg (· / u) h
      have hmod : (k₁ * u + j₁.1) % u = (k₂ * u + j₂.1) % u := congrArg (· % u) h
      have hu0 : 0 < u := hu
      rw [mul_comm k₁ u, mul_comm k₂ u, Nat.mul_add_div hu0, Nat.mul_add_div hu0,
        Nat.div_eq_of_lt hj₁, Nat.div_eq_of_lt hj₂, add_zero, add_zero] at hdiv
      rw [mul_comm k₁ u, mul_comm k₂ u, Nat.mul_add_mod, Nat.mul_add_mod,
        Nat.mod_eq_of_lt hj₁, Nat.mod_eq_of_lt hj₂] at hmod
      ext
      · exact hdiv
      · exact hmod
    · intro r
      refine ⟨⟨r / u, ⟨r % u, Nat.mod_lt r hu⟩⟩, ?_⟩
      dsimp only [φ]
      rw [mul_comm (r / u) u, Nat.div_add_mod]
  let e : ℕ × Fin u ≃ ℕ := Equiv.ofBijective φ hφ_bij
  have hreidx : ∑' r : ℕ, μ {ω | ((T + r : ℕ) : WithTop ℕ) < τ ω} =
      ∑' p : ℕ × Fin u, μ {ω | ((T + (p.1 * u + p.2.1) : ℕ) : WithTop ℕ) < τ ω} :=
    (e.tsum_eq fun r ↦ μ {ω | ((T + r : ℕ) : WithTop ℕ) < τ ω}).symm
  rw [hreidx]
  change ∑' p : ℕ × Fin u, μ {ω | ((T + (p.1 * u + p.2.1) : ℕ) : WithTop ℕ) < τ ω} ≤
      (u : ℝ≥0∞) * ∑' k : ℕ, μ {ω | ((T + k * u : ℕ) : WithTop ℕ) < τ ω}
  rw [tsum_prod' (ι := ℕ) (ι' := Fin u) (f := fun p ↦
    μ {ω | ((T + (p.1 * u + p.2.1) : ℕ) : WithTop ℕ) < τ ω})]
  have hrow (k : ℕ) :
      (∑' j : Fin u, μ {ω | ((T + (k * u + j.1) : ℕ) : WithTop ℕ) < τ ω}) ≤
        (u : ℝ≥0∞) * μ {ω | ((T + k * u : ℕ) : WithTop ℕ) < τ ω} := by
    rw [tsum_fintype]
    calc ∑ j : Fin u, μ {ω | ((T + (k * u + j.1) : ℕ) : WithTop ℕ) < τ ω}
        ≤ ∑ _ : Fin u, μ {ω | ((T + k * u : ℕ) : WithTop ℕ) < τ ω} := by
          refine Finset.sum_le_sum fun j _ ↦ measure_mono fun ω hω ↦ ?_
          have hle : ((T + k * u : ℕ) : WithTop ℕ) ≤ ((T + (k * u + j.1) : ℕ) : WithTop ℕ) :=
            WithTop.coe_le_coe.mpr (Nat.add_le_add_left (Nat.le_add_right (k * u) j.1) T)
          exact hle.trans_lt hω
      _ = (u : ℝ≥0∞) * μ {ω | ((T + k * u : ℕ) : WithTop ℕ) < τ ω} := by
          simp [Finset.sum_const, nsmul_eq_mul]
  calc ∑' k : ℕ, ∑' j : Fin u, μ {ω | ((T + (k * u + j.1) : ℕ) : WithTop ℕ) < τ ω}
      ≤ ∑' k : ℕ, (u : ℝ≥0∞) * μ {ω | ((T + k * u : ℕ) : WithTop ℕ) < τ ω} :=
        tsum_le_tsum hrow
    _ = (u : ℝ≥0∞) * ∑' k : ℕ, μ {ω | ((T + k * u : ℕ) : WithTop ℕ) < τ ω} := by
        rw [ENNReal.tsum_mul_left]

private lemma lintegral_detectionDelay_le_of_tail_geom {mΩ : MeasurableSpace Ω} (μ : Measure Ω)
    {τ : Ω → WithTop ℕ} (hτ : Measurable τ) (T : ℕ) {u : ℕ} (hu : 1 ≤ u) {α : ℝ}
    (hα0 : 0 ≤ α) (hα1 : α < 1)
    (htail : ∀ k : ℕ, μ {ω | ((T + k * u : ℕ) : WithTop ℕ) < τ ω} ≤ (ENNReal.ofReal α) ^ k) :
    ∫⁻ ω, detectionDelay τ T ω ∂μ ≤ ENNReal.ofReal ((u : ℝ) / (1 - α)) := by
  have h1α : 0 < 1 - α := sub_pos.mpr hα1
  have hgeom : (∑' k : ℕ, (ENNReal.ofReal α) ^ k) = ENNReal.ofReal (1 / (1 - α)) := by
    rw [ENNReal.tsum_geometric, ← ENNReal.ofReal_one, ← ENNReal.ofReal_sub 1 hα0,
      ← ENNReal.ofReal_inv_of_pos h1α, one_div]
  calc ∫⁻ ω, detectionDelay τ T ω ∂μ
      ≤ (u : ℝ≥0∞) * ∑' k : ℕ, μ {ω | ((T + k * u : ℕ) : WithTop ℕ) < τ ω} :=
        lintegral_detectionDelay_le_tsum_block μ hτ T hu
    _ ≤ (u : ℝ≥0∞) * ∑' k : ℕ, (ENNReal.ofReal α) ^ k :=
        mul_le_mul_right (tsum_le_tsum htail) _
    _ = ENNReal.ofReal (u : ℝ) * ENNReal.ofReal (1 / (1 - α)) := by
        rw [hgeom, ENNReal.ofReal_natCast]
    _ = ENNReal.ofReal ((u : ℝ) / (1 - α)) := by
        rw [← ENNReal.ofReal_mul (Nat.cast_nonneg u), mul_one_div]

end DelayTail

/-! ### Pathwise block-miscoverage inclusions for non-partitioned and partitioned SCD -/

section DelayInclusions

variable {Ω Θ : Type*} [PseudoMetricSpace Θ]

/-- **Pathwise block inclusion (non-partitioned)**: if `1 ≤ T`, `1 ≤ u`,
`w₀ + w₁ u < dist θ₀ θ₁`, `θ₀ ∈ C 0 T ω`, the width bounds hold on `C 0 T ω` (≤ `w₀`) and on
each post-change block `C (T + j * u) (T + (j + 1) * u) ω` (≤ `w₁ u`) for `j < k`, and
`T + k * u < nonPartitionedFCSStoppingTime C ω`, then every block `j < k` miscovers `θ₁` at time
`T + (j + 1) * u`. -/
theorem nonPartitioned_block_miscoverage_of_lt {C : ℕ → ℕ → Ω → Set Θ} {T u k : ℕ}
    {w₀ : ℝ} {w₁ : ℕ → ℝ} {θ₀ θ₁ : Θ} {ω : Ω}
    (hT : 1 ≤ T) (hu : 1 ≤ u) (hsep : w₀ + w₁ u < dist θ₀ θ₁)
    (hcov0 : θ₀ ∈ C 0 T ω)
    (hw0 : ∀ θ' ∈ C 0 T ω, ∀ θ'' ∈ C 0 T ω, dist θ' θ'' ≤ w₀)
    (hw1 : ∀ j < k, ∀ θ' ∈ C (T + j * u) (T + (j + 1) * u) ω,
      ∀ θ'' ∈ C (T + j * u) (T + (j + 1) * u) ω, dist θ' θ'' ≤ w₁ u)
    (hτ : ((T + k * u : ℕ) : WithTop ℕ) < nonPartitionedFCSStoppingTime C ω) :
    ∀ j < k, θ₁ ∉ C (T + j * u) (T + (j + 1) * u) ω := by
  intro j hjk hmem1
  have hle_j : ((T + (j + 1) * u : ℕ) : WithTop ℕ) ≤ ((T + k * u : ℕ) : WithTop ℕ) :=
    WithTop.coe_le_coe.mpr (Nat.add_le_add_left (Nat.mul_le_mul_right u hjk) T)
  have hlt_j : ((T + (j + 1) * u : ℕ) : WithTop ℕ) < nonPartitionedFCSStoppingTime C ω :=
    hle_j.trans_lt hτ
  rw [nonPartitionedFCSStoppingTime_apply, lt_repeatedFCSStoppingTime_iff] at hlt_j
  obtain ⟨θstar, hθstar⟩ := hlt_j (by omega)
  rw [mem_repeatedFCSRunningInter_iff] at hθstar
  have hstar0 : θstar ∈ C 0 T ω :=
    hθstar.2 0 (by omega) T (by omega) (Nat.le_add_right T ((j + 1) * u))
  have hstar1 : θstar ∈ C (T + j * u) (T + (j + 1) * u) ω := by
    refine hθstar.2 (T + j * u) ?_ (T + (j + 1) * u) ?_ le_rfl
    · rw [Nat.add_mul, one_mul]
      omega
    · rw [Nat.add_mul, one_mul]
      omega
  have hd0 : dist θ₀ θstar ≤ w₀ := hw0 θ₀ hcov0 θstar hstar0
  have hd1 : dist θstar θ₁ ≤ w₁ u := hw1 j hjk θstar hstar1 θ₁ hmem1
  have htri : dist θ₀ θ₁ ≤ dist θ₀ θstar + dist θstar θ₁ := dist_triangle θ₀ θstar θ₁
  linarith

/-- **Pathwise block inclusion (partitioned)**: if `1 ≤ u`, `w₁ u < Metric.infDist θ₁ Θ₀`, the
width bound `≤ w₁ u` holds on each post-change block `C (T + j * u) (T + (j + 1) * u) ω` for
`j < k`, and `T + k * u < repeatedFCSStoppingTime Θ₀ C ω`, then every block `j < k` miscovers `θ₁`
at time `T + (j + 1) * u`. -/
theorem partitioned_block_miscoverage_of_lt {Θ₀ : Set Θ} {C : ℕ → ℕ → Ω → Set Θ} {T u k : ℕ}
    {w₁ : ℕ → ℝ} {θ₁ : Θ} {ω : Ω}
    (hu : 1 ≤ u) (hsep : w₁ u < Metric.infDist θ₁ Θ₀)
    (hw1 : ∀ j < k, ∀ θ' ∈ C (T + j * u) (T + (j + 1) * u) ω,
      ∀ θ'' ∈ C (T + j * u) (T + (j + 1) * u) ω, dist θ' θ'' ≤ w₁ u)
    (hτ : ((T + k * u : ℕ) : WithTop ℕ) < repeatedFCSStoppingTime Θ₀ C ω) :
    ∀ j < k, θ₁ ∉ C (T + j * u) (T + (j + 1) * u) ω := by
  intro j hjk hmem1
  have hle_j : ((T + (j + 1) * u : ℕ) : WithTop ℕ) ≤ ((T + k * u : ℕ) : WithTop ℕ) :=
    WithTop.coe_le_coe.mpr (Nat.add_le_add_left (Nat.mul_le_mul_right u hjk) T)
  have hlt_j : ((T + (j + 1) * u : ℕ) : WithTop ℕ) < repeatedFCSStoppingTime Θ₀ C ω :=
    hle_j.trans_lt hτ
  rw [lt_repeatedFCSStoppingTime_iff] at hlt_j
  obtain ⟨θstar, hθstar⟩ := hlt_j (by
    have hmul : 1 * 1 ≤ (j + 1) * u := Nat.mul_le_mul (Nat.succ_pos j) hu
    omega)
  rw [mem_repeatedFCSRunningInter_iff] at hθstar
  have hstar_mem : θstar ∈ Θ₀ := hθstar.1
  have hstar1 : θstar ∈ C (T + j * u) (T + (j + 1) * u) ω := by
    refine hθstar.2 (T + j * u) ?_ (T + (j + 1) * u) ?_ le_rfl
    · rw [Nat.add_mul, one_mul]
      omega
    · rw [Nat.add_mul, one_mul]
      omega
  have hinf : Metric.infDist θ₁ Θ₀ ≤ dist θ₁ θstar := Metric.infDist_le_dist_of_mem hstar_mem
  have hd1 : dist θ₁ θstar ≤ w₁ u := hw1 j hjk θ₁ hmem1 θstar hstar1
  linarith

end DelayInclusions

/-! ### Theorem 2.5: Expected detection delay bounds -/

section DetectionDelayTheorems

variable {Ω Θ : Type*} [PseudoMetricSpace Θ] {mΩ : MeasurableSpace Ω}

private lemma lintegral_detectionDelay_cond_le_aux {P : Measure Ω} [IsProbabilityMeasure P]
    {C : ℕ → ℕ → Ω → Set Θ} {T : ℕ} {w₀ : ℝ} {w₁ : ℕ → ℝ} {θ₀ θ₁ : Θ} {α : ℝ}
    {ℰ : Set Ω} (hT : 1 ≤ T) (hα0 : 0 ≤ α) (hα1 : α < 1)
    (hw₀ : w₀ < dist θ₀ θ₁) (hw₁ : Tendsto w₁ atTop (𝓝 0))
    (hτ_meas : Measurable (nonPartitionedFCSStoppingTime C))
    (hℰ_meas : MeasurableSet ℰ) (hℰ_pos : P ℰ ≠ 0)
    (hℰ_sub : ℰ ⊆ {ω | θ₀ ∈ C 0 T ω})
    (hw0_ae : ∀ᵐ ω ∂P, ∀ θ' ∈ C 0 T ω, ∀ θ'' ∈ C 0 T ω, dist θ' θ'' ≤ w₀)
    (hw1_ae : ∀ j : ℕ, ∀ᵐ ω ∂P,
      ∀ θ' ∈ C (T + j * nonPartitionedDelayScale w₀ w₁ θ₀ θ₁)
          (T + (j + 1) * nonPartitionedDelayScale w₀ w₁ θ₀ θ₁) ω,
      ∀ θ'' ∈ C (T + j * nonPartitionedDelayScale w₀ w₁ θ₀ θ₁)
          (T + (j + 1) * nonPartitionedDelayScale w₀ w₁ θ₀ θ₁) ω,
        dist θ' θ'' ≤ w₁ (nonPartitionedDelayScale w₀ w₁ θ₀ θ₁))
    (hcov1 : ∀ j : ℕ,
      P {ω | θ₁ ∉ C (T + j * nonPartitionedDelayScale w₀ w₁ θ₀ θ₁)
          (T + (j + 1) * nonPartitionedDelayScale w₀ w₁ θ₀ θ₁) ω} ≤
        ENNReal.ofReal α)
    (hindep : iIndepSet
      (Option.elim · ℰ fun j ↦
        {ω | θ₁ ∉ C (T + j * nonPartitionedDelayScale w₀ w₁ θ₀ θ₁)
          (T + (j + 1) * nonPartitionedDelayScale w₀ w₁ θ₀ θ₁) ω}) P) :
    ∫⁻ ω, detectionDelay (nonPartitionedFCSStoppingTime C) T ω ∂(P[|ℰ]) ≤
      ENNReal.ofReal ((nonPartitionedDelayScale w₀ w₁ θ₀ θ₁ : ℝ) / (1 - α)) := by
  let u := nonPartitionedDelayScale w₀ w₁ θ₀ θ₁
  have hu : 1 ≤ u := one_le_nonPartitionedDelayScale hw₀ hw₁
  have hsep : w₀ + w₁ u < dist θ₀ θ₁ := add_lt_dist_of_nonPartitionedDelayScale hw₀ hw₁
  let A : ℕ → Set Ω := fun j ↦ {ω | θ₁ ∉ C (T + j * u) (T + (j + 1) * u) ω}
  have htail (k : ℕ) : P[|ℰ] {ω | ((T + k * u : ℕ) : WithTop ℕ) <
      nonPartitionedFCSStoppingTime C ω} ≤ (ENNReal.ofReal α) ^ k := by
    rw [cond_apply hℰ_meas]
    have hae_inter :
        (ℰ ∩ {ω | ((T + k * u : ℕ) : WithTop ℕ) < nonPartitionedFCSStoppingTime C ω}) ≤ᵐ[P]
          (ℰ ∩ ⋂ j ∈ Finset.range k, A j : Set Ω) := by
      have hw1_fin : ∀ᵐ ω ∂P, ∀ j ∈ Finset.range k,
          ∀ θ' ∈ C (T + j * u) (T + (j + 1) * u) ω,
          ∀ θ'' ∈ C (T + j * u) (T + (j + 1) * u) ω, dist θ' θ'' ≤ w₁ u :=
        (ae_ball_iff (Finset.countable_toSet (Finset.range k))).mpr fun j _ ↦ hw1_ae j
      filter_upwards [hw0_ae, hw1_fin] with ω hω0 hω1
      rintro ⟨hωℰ, hωτ⟩
      refine ⟨hωℰ, mem_iInter₂.mpr fun j hj ↦ ?_⟩
      exact nonPartitioned_block_miscoverage_of_lt hT hu hsep (hℰ_sub hωℰ) hω0
        (fun i hi ↦ hω1 i (Finset.mem_range.mpr hi)) hωτ j (Finset.mem_range.mp hj)
    have hmeas_le :
        P (ℰ ∩ {ω | ((T + k * u : ℕ) : WithTop ℕ) < nonPartitionedFCSStoppingTime C ω}) ≤
          P (ℰ ∩ ⋂ j ∈ Finset.range k, A j) :=
      measure_mono_ae hae_inter
    let S : Finset (Option ℕ) := insert none ((Finset.range k).image some)
    have hS_inter :
        (⋂ i ∈ S, Option.elim i ℰ A) = ℰ ∩ ⋂ j ∈ Finset.range k, A j := by
      ext ω
      simp only [S, Finset.mem_insert, Finset.mem_image, Finset.mem_range,
        mem_iInter, mem_inter_iff]
      constructor
      · intro h
        refine ⟨h none (Or.inl rfl), fun j hj ↦ ?_⟩
        exact h (some j) (Or.inr ⟨j, hj, rfl⟩)
      · rintro ⟨hℰ, hA⟩ i (rfl | ⟨j, hj, rfl⟩)
        · exact hℰ
        · exact hA j hj
    have hind_meas : P (ℰ ∩ ⋂ j ∈ Finset.range k, A j) = P ℰ * ∏ j ∈ Finset.range k, P (A j) := by
      rw [← hS_inter, hindep.meas_biInter S,
        Finset.prod_insert (by simp), Option.elim_none,
        Finset.prod_image (fun a _ b _ h ↦ Option.some.inj h)]
      rfl
    have hprod_le : ∏ j ∈ Finset.range k, P (A j) ≤ (ENNReal.ofReal α) ^ k := by
      calc ∏ j ∈ Finset.range k, P (A j)
          ≤ ∏ _ ∈ Finset.range k, ENNReal.ofReal α := Finset.prod_le_prod fun j _ ↦ hcov1 j
        _ = (ENNReal.ofReal α) ^ k := by simp
    calc (P ℰ)⁻¹ * P (ℰ ∩ {ω | ((T + k * u : ℕ) : WithTop ℕ) < nonPartitionedFCSStoppingTime C ω})
        ≤ (P ℰ)⁻¹ * P (ℰ ∩ ⋂ j ∈ Finset.range k, A j) := mul_le_mul_right hmeas_le _
      _ = (P ℰ)⁻¹ * (P ℰ * ∏ j ∈ Finset.range k, P (A j)) := by rw [hind_meas]
      _ = ((P ℰ)⁻¹ * P ℰ) * ∏ j ∈ Finset.range k, P (A j) := (mul_assoc _ _ _).symm
      _ = ∏ j ∈ Finset.range k, P (A j) := by
          rw [ENNReal.inv_mul_cancel hℰ_pos (measure_ne_top P ℰ), one_mul]
      _ ≤ (ENNReal.ofReal α) ^ k := hprod_le
  exact lintegral_detectionDelay_le_of_tail_geom (P[|ℰ]) hτ_meas T hu hα0 hα1 htail

/-- **Non-partitioned repeated-FCS expected delay (sharp `u / (1 - α)` bound)**:
under the pre-change good event `ℰ ⊆ {ω | θ₀ ∈ C 0 T ω}` (`P ℰ ≠ 0`), pre-change width bound `w₀`
at time `T ≥ 1`, post-change block width bounds `≤ w₁ u`, blockwise post-change miscoverage
bounds `≤ α`, and joint independence of `{ℰ} ∪ {θ₁ ∉ C (T + j*u) (T + (j+1)*u)}` under `P`, the
conditional expected positive detection delay satisfies
`∫⁻ ω, detectionDelay (nonPartitionedFCSStoppingTime C) T ω ∂(P[|ℰ]) ≤`
`ENNReal.ofReal (u / (1 - α))`. -/
theorem lintegral_detectionDelay_cond_le_div {P : Measure Ω} [IsProbabilityMeasure P]
    {C : ℕ → ℕ → Ω → Set Θ} {T : ℕ} {w₀ : ℝ} {w₁ : ℕ → ℝ} {θ₀ θ₁ : Θ} {α : ℝ}
    {ℰ : Set Ω} (hT : 1 ≤ T) (hα0 : 0 ≤ α) (hα1 : α < 1)
    (hw₀ : w₀ < dist θ₀ θ₁) (hw₁ : Tendsto w₁ atTop (𝓝 0))
    (hτ_meas : Measurable (nonPartitionedFCSStoppingTime C))
    (hℰ_meas : MeasurableSet ℰ) (hℰ_pos : P ℰ ≠ 0)
    (hℰ_sub : ℰ ⊆ {ω | θ₀ ∈ C 0 T ω})
    (hw0_ae : ∀ᵐ ω ∂P, ∀ θ' ∈ C 0 T ω, ∀ θ'' ∈ C 0 T ω, dist θ' θ'' ≤ w₀)
    (hw1_ae : ∀ j : ℕ, ∀ᵐ ω ∂P,
      ∀ θ' ∈ C (T + j * nonPartitionedDelayScale w₀ w₁ θ₀ θ₁)
          (T + (j + 1) * nonPartitionedDelayScale w₀ w₁ θ₀ θ₁) ω,
      ∀ θ'' ∈ C (T + j * nonPartitionedDelayScale w₀ w₁ θ₀ θ₁)
          (T + (j + 1) * nonPartitionedDelayScale w₀ w₁ θ₀ θ₁) ω,
        dist θ' θ'' ≤ w₁ (nonPartitionedDelayScale w₀ w₁ θ₀ θ₁))
    (hcov1 : ∀ j : ℕ,
      P {ω | θ₁ ∉ C (T + j * nonPartitionedDelayScale w₀ w₁ θ₀ θ₁)
          (T + (j + 1) * nonPartitionedDelayScale w₀ w₁ θ₀ θ₁) ω} ≤
        ENNReal.ofReal α)
    (hindep : iIndepSet
      (Option.elim · ℰ fun j ↦
        {ω | θ₁ ∉ C (T + j * nonPartitionedDelayScale w₀ w₁ θ₀ θ₁)
          (T + (j + 1) * nonPartitionedDelayScale w₀ w₁ θ₀ θ₁) ω}) P) :
    ∫⁻ ω, detectionDelay (nonPartitionedFCSStoppingTime C) T ω ∂(P[|ℰ]) ≤
      ENNReal.ofReal ((nonPartitionedDelayScale w₀ w₁ θ₀ θ₁ : ℝ) / (1 - α)) :=
  lintegral_detectionDelay_cond_le_aux hT hα0 hα1 hw₀ hw₁ hτ_meas hℰ_meas hℰ_pos hℰ_sub hw0_ae
    hw1_ae hcov1 hindep

/-- **Non-partitioned repeated-FCS expected delay (`(3 / (1 - α)) * u` bound)**:
under the hypotheses of `lintegral_detectionDelay_cond_le_div`, the conditional expected positive
detection delay is at most `ENNReal.ofReal ((3 / (1 - α)) * u)`. -/
theorem lintegral_detectionDelay_cond_le_three_div {P : Measure Ω} [IsProbabilityMeasure P]
    {C : ℕ → ℕ → Ω → Set Θ} {T : ℕ} {w₀ : ℝ} {w₁ : ℕ → ℝ} {θ₀ θ₁ : Θ} {α : ℝ}
    {ℰ : Set Ω} (hT : 1 ≤ T) (hα0 : 0 ≤ α) (hα1 : α < 1)
    (hw₀ : w₀ < dist θ₀ θ₁) (hw₁ : Tendsto w₁ atTop (𝓝 0))
    (hτ_meas : Measurable (nonPartitionedFCSStoppingTime C))
    (hℰ_meas : MeasurableSet ℰ) (hℰ_pos : P ℰ ≠ 0)
    (hℰ_sub : ℰ ⊆ {ω | θ₀ ∈ C 0 T ω})
    (hw0_ae : ∀ᵐ ω ∂P, ∀ θ' ∈ C 0 T ω, ∀ θ'' ∈ C 0 T ω, dist θ' θ'' ≤ w₀)
    (hw1_ae : ∀ j : ℕ, ∀ᵐ ω ∂P,
      ∀ θ' ∈ C (T + j * nonPartitionedDelayScale w₀ w₁ θ₀ θ₁)
          (T + (j + 1) * nonPartitionedDelayScale w₀ w₁ θ₀ θ₁) ω,
      ∀ θ'' ∈ C (T + j * nonPartitionedDelayScale w₀ w₁ θ₀ θ₁)
          (T + (j + 1) * nonPartitionedDelayScale w₀ w₁ θ₀ θ₁) ω,
        dist θ' θ'' ≤ w₁ (nonPartitionedDelayScale w₀ w₁ θ₀ θ₁))
    (hcov1 : ∀ j : ℕ,
      P {ω | θ₁ ∉ C (T + j * nonPartitionedDelayScale w₀ w₁ θ₀ θ₁)
          (T + (j + 1) * nonPartitionedDelayScale w₀ w₁ θ₀ θ₁) ω} ≤
        ENNReal.ofReal α)
    (hindep : iIndepSet
      (Option.elim · ℰ fun j ↦
        {ω | θ₁ ∉ C (T + j * nonPartitionedDelayScale w₀ w₁ θ₀ θ₁)
          (T + (j + 1) * nonPartitionedDelayScale w₀ w₁ θ₀ θ₁) ω}) P) :
    ∫⁻ ω, detectionDelay (nonPartitionedFCSStoppingTime C) T ω ∂(P[|ℰ]) ≤
      ENNReal.ofReal ((3 / (1 - α)) * (nonPartitionedDelayScale w₀ w₁ θ₀ θ₁ : ℝ)) := by
  refine (lintegral_detectionDelay_cond_le_div hT hα0 hα1 hw₀ hw₁ hτ_meas hℰ_meas hℰ_pos hℰ_sub
    hw0_ae hw1_ae hcov1 hindep).trans (ENNReal.ofReal_le_ofReal ?_)
  have h1α : 0 < 1 - α := sub_pos.mpr hα1
  have hu0 : (0 : ℝ) ≤ nonPartitionedDelayScale w₀ w₁ θ₀ θ₁ := Nat.cast_nonneg _
  rw [div_eq_mul_inv, div_eq_mul_inv, mul_assoc, mul_comm (1 - α)⁻¹, ← mul_assoc]
  exact mul_le_mul_of_nonneg_right (by linarith) (inv_nonneg.mpr h1α.le)

/-- **Real-valued `toReal` non-partitioned repeated-FCS expected delay (sharp `u / (1 - α)`
bound)**: under the hypotheses of `lintegral_detectionDelay_cond_le_div`, the conditional expected
delay is finite and its `.toReal` value is at most `u / (1 - α)`. -/
theorem toReal_lintegral_detectionDelay_cond_le_div {P : Measure Ω} [IsProbabilityMeasure P]
    {C : ℕ → ℕ → Ω → Set Θ} {T : ℕ} {w₀ : ℝ} {w₁ : ℕ → ℝ} {θ₀ θ₁ : Θ} {α : ℝ}
    {ℰ : Set Ω} (hT : 1 ≤ T) (hα0 : 0 ≤ α) (hα1 : α < 1)
    (hw₀ : w₀ < dist θ₀ θ₁) (hw₁ : Tendsto w₁ atTop (𝓝 0))
    (hτ_meas : Measurable (nonPartitionedFCSStoppingTime C))
    (hℰ_meas : MeasurableSet ℰ) (hℰ_pos : P ℰ ≠ 0)
    (hℰ_sub : ℰ ⊆ {ω | θ₀ ∈ C 0 T ω})
    (hw0_ae : ∀ᵐ ω ∂P, ∀ θ' ∈ C 0 T ω, ∀ θ'' ∈ C 0 T ω, dist θ' θ'' ≤ w₀)
    (hw1_ae : ∀ j : ℕ, ∀ᵐ ω ∂P,
      ∀ θ' ∈ C (T + j * nonPartitionedDelayScale w₀ w₁ θ₀ θ₁)
          (T + (j + 1) * nonPartitionedDelayScale w₀ w₁ θ₀ θ₁) ω,
      ∀ θ'' ∈ C (T + j * nonPartitionedDelayScale w₀ w₁ θ₀ θ₁)
          (T + (j + 1) * nonPartitionedDelayScale w₀ w₁ θ₀ θ₁) ω,
        dist θ' θ'' ≤ w₁ (nonPartitionedDelayScale w₀ w₁ θ₀ θ₁))
    (hcov1 : ∀ j : ℕ,
      P {ω | θ₁ ∉ C (T + j * nonPartitionedDelayScale w₀ w₁ θ₀ θ₁)
          (T + (j + 1) * nonPartitionedDelayScale w₀ w₁ θ₀ θ₁) ω} ≤
        ENNReal.ofReal α)
    (hindep : iIndepSet
      (Option.elim · ℰ fun j ↦
        {ω | θ₁ ∉ C (T + j * nonPartitionedDelayScale w₀ w₁ θ₀ θ₁)
          (T + (j + 1) * nonPartitionedDelayScale w₀ w₁ θ₀ θ₁) ω}) P) :
    (∫⁻ ω, detectionDelay (nonPartitionedFCSStoppingTime C) T ω ∂(P[|ℰ])).toReal ≤
      (nonPartitionedDelayScale w₀ w₁ θ₀ θ₁ : ℝ) / (1 - α) := by
  have hle := lintegral_detectionDelay_cond_le_div hT hα0 hα1 hw₀ hw₁ hτ_meas hℰ_meas hℰ_pos
    hℰ_sub hw0_ae hw1_ae hcov1 hindep
  have hnonneg : 0 ≤ (nonPartitionedDelayScale w₀ w₁ θ₀ θ₁ : ℝ) / (1 - α) :=
    div_nonneg (Nat.cast_nonneg _) (sub_pos.mpr hα1).le
  simpa only [ENNReal.toReal_ofReal hnonneg] using ENNReal.toReal_mono ENNReal.ofReal_ne_top hle

/-- **Real-valued `toReal` non-partitioned repeated-FCS expected delay (`(3 / (1 - α)) * u`
bound)**: under the hypotheses of `lintegral_detectionDelay_cond_le_div`, the `.toReal` conditional
expected delay is at most `(3 / (1 - α)) * u`. -/
theorem toReal_lintegral_detectionDelay_cond_le_three_div {P : Measure Ω} [IsProbabilityMeasure P]
    {C : ℕ → ℕ → Ω → Set Θ} {T : ℕ} {w₀ : ℝ} {w₁ : ℕ → ℝ} {θ₀ θ₁ : Θ} {α : ℝ}
    {ℰ : Set Ω} (hT : 1 ≤ T) (hα0 : 0 ≤ α) (hα1 : α < 1)
    (hw₀ : w₀ < dist θ₀ θ₁) (hw₁ : Tendsto w₁ atTop (𝓝 0))
    (hτ_meas : Measurable (nonPartitionedFCSStoppingTime C))
    (hℰ_meas : MeasurableSet ℰ) (hℰ_pos : P ℰ ≠ 0)
    (hℰ_sub : ℰ ⊆ {ω | θ₀ ∈ C 0 T ω})
    (hw0_ae : ∀ᵐ ω ∂P, ∀ θ' ∈ C 0 T ω, ∀ θ'' ∈ C 0 T ω, dist θ' θ'' ≤ w₀)
    (hw1_ae : ∀ j : ℕ, ∀ᵐ ω ∂P,
      ∀ θ' ∈ C (T + j * nonPartitionedDelayScale w₀ w₁ θ₀ θ₁)
          (T + (j + 1) * nonPartitionedDelayScale w₀ w₁ θ₀ θ₁) ω,
      ∀ θ'' ∈ C (T + j * nonPartitionedDelayScale w₀ w₁ θ₀ θ₁)
          (T + (j + 1) * nonPartitionedDelayScale w₀ w₁ θ₀ θ₁) ω,
        dist θ' θ'' ≤ w₁ (nonPartitionedDelayScale w₀ w₁ θ₀ θ₁))
    (hcov1 : ∀ j : ℕ,
      P {ω | θ₁ ∉ C (T + j * nonPartitionedDelayScale w₀ w₁ θ₀ θ₁)
          (T + (j + 1) * nonPartitionedDelayScale w₀ w₁ θ₀ θ₁) ω} ≤
        ENNReal.ofReal α)
    (hindep : iIndepSet
      (Option.elim · ℰ fun j ↦
        {ω | θ₁ ∉ C (T + j * nonPartitionedDelayScale w₀ w₁ θ₀ θ₁)
          (T + (j + 1) * nonPartitionedDelayScale w₀ w₁ θ₀ θ₁) ω}) P) :
    (∫⁻ ω, detectionDelay (nonPartitionedFCSStoppingTime C) T ω ∂(P[|ℰ])).toReal ≤
      (3 / (1 - α)) * (nonPartitionedDelayScale w₀ w₁ θ₀ θ₁ : ℝ) := by
  have hle := lintegral_detectionDelay_cond_le_three_div hT hα0 hα1 hw₀ hw₁ hτ_meas hℰ_meas
    hℰ_pos hℰ_sub hw0_ae hw1_ae hcov1 hindep
  have hnonneg : 0 ≤ (3 / (1 - α)) * (nonPartitionedDelayScale w₀ w₁ θ₀ θ₁ : ℝ) :=
    mul_nonneg (div_nonneg (by norm_num) (sub_pos.mpr hα1).le) (Nat.cast_nonneg _)
  simpa only [ENNReal.toReal_ofReal hnonneg] using ENNReal.toReal_mono ENNReal.ofReal_ne_top hle

/-- **Partitioned repeated-FCS expected delay (sharp `u / (1 - α)` bound)**:
for any finite changepoint `T : ℕ`, if `0 < Metric.infDist θ₁ Θ₀`, `w₁ n → 0`, the post-change
blocks have widths `≤ w₁ u` almost surely, each block miscovers `θ₁` with probability `≤ α`, and
the post-change block miscoverage events are mutually independent under `P`, then
`∫⁻ ω, detectionDelay (repeatedFCSStoppingTime Θ₀ C) T ω ∂P ≤ ENNReal.ofReal (u / (1 - α))`. -/
theorem lintegral_detectionDelay_partitioned_le_div {P : Measure Ω}
    {Θ₀ : Set Θ} {C : ℕ → ℕ → Ω → Set Θ} (T : ℕ) {w₁ : ℕ → ℝ} {θ₁ : Θ} {α : ℝ}
    (hα0 : 0 ≤ α) (hα1 : α < 1)
    (hsep : 0 < Metric.infDist θ₁ Θ₀) (hw₁ : Tendsto w₁ atTop (𝓝 0))
    (hτ_meas : Measurable (repeatedFCSStoppingTime Θ₀ C))
    (hw1_ae : ∀ j : ℕ, ∀ᵐ ω ∂P,
      ∀ θ' ∈ C (T + j * partitionedDelayScale w₁ Θ₀ θ₁)
          (T + (j + 1) * partitionedDelayScale w₁ Θ₀ θ₁) ω,
      ∀ θ'' ∈ C (T + j * partitionedDelayScale w₁ Θ₀ θ₁)
          (T + (j + 1) * partitionedDelayScale w₁ Θ₀ θ₁) ω,
        dist θ' θ'' ≤ w₁ (partitionedDelayScale w₁ Θ₀ θ₁))
    (hcov1 : ∀ j : ℕ,
      P {ω | θ₁ ∉ C (T + j * partitionedDelayScale w₁ Θ₀ θ₁)
          (T + (j + 1) * partitionedDelayScale w₁ Θ₀ θ₁) ω} ≤
        ENNReal.ofReal α)
    (hindep : iIndepSet
      (fun j ↦ {ω | θ₁ ∉ C (T + j * partitionedDelayScale w₁ Θ₀ θ₁)
        (T + (j + 1) * partitionedDelayScale w₁ Θ₀ θ₁) ω}) P) :
    ∫⁻ ω, detectionDelay (repeatedFCSStoppingTime Θ₀ C) T ω ∂P ≤
      ENNReal.ofReal ((partitionedDelayScale w₁ Θ₀ θ₁ : ℝ) / (1 - α)) := by
  let u := partitionedDelayScale w₁ Θ₀ θ₁
  have hu : 1 ≤ u := one_le_partitionedDelayScale hsep hw₁
  have hlt : w₁ u < Metric.infDist θ₁ Θ₀ := lt_infDist_of_partitionedDelayScale hsep hw₁
  let A : ℕ → Set Ω := fun j ↦ {ω | θ₁ ∉ C (T + j * u) (T + (j + 1) * u) ω}
  have htail (k : ℕ) :
      P {ω | ((T + k * u : ℕ) : WithTop ℕ) < repeatedFCSStoppingTime Θ₀ C ω} ≤
        (ENNReal.ofReal α) ^ k := by
    have hae_sub :
        {ω | ((T + k * u : ℕ) : WithTop ℕ) < repeatedFCSStoppingTime Θ₀ C ω} ≤ᵐ[P]
          (⋂ j ∈ Finset.range k, A j : Set Ω) := by
      have hw1_fin : ∀ᵐ ω ∂P, ∀ j ∈ Finset.range k,
          ∀ θ' ∈ C (T + j * u) (T + (j + 1) * u) ω,
          ∀ θ'' ∈ C (T + j * u) (T + (j + 1) * u) ω, dist θ' θ'' ≤ w₁ u :=
        (ae_ball_iff (Finset.countable_toSet (Finset.range k))).mpr fun j _ ↦ hw1_ae j
      filter_upwards [hw1_fin] with ω hω1 hωτ
      refine mem_iInter₂.mpr fun j hj ↦ ?_
      exact partitioned_block_miscoverage_of_lt hu hlt
        (fun i hi ↦ hω1 i (Finset.mem_range.mpr hi)) hωτ j (Finset.mem_range.mp hj)
    calc P {ω | ((T + k * u : ℕ) : WithTop ℕ) < repeatedFCSStoppingTime Θ₀ C ω}
        ≤ P (⋂ j ∈ Finset.range k, A j) := measure_mono_ae hae_sub
      _ = ∏ j ∈ Finset.range k, P (A j) := hindep.meas_biInter (Finset.range k)
      _ ≤ ∏ _ ∈ Finset.range k, ENNReal.ofReal α := Finset.prod_le_prod fun j _ ↦ hcov1 j
      _ = (ENNReal.ofReal α) ^ k := by simp
  exact lintegral_detectionDelay_le_of_tail_geom P hτ_meas T hu hα0 hα1 htail

/-- **Partitioned repeated-FCS expected delay (repaired `(3 / (1 - α)) * u` inequality)**:
under the hypotheses of `lintegral_detectionDelay_partitioned_le_div`,
`∫⁻ ω, detectionDelay (repeatedFCSStoppingTime Θ₀ C) T ω ∂P ≤ ENNReal.ofReal ((3 / (1 - α)) * u)`.
-/
theorem lintegral_detectionDelay_partitioned_le_three_div {P : Measure Ω}
    {Θ₀ : Set Θ} {C : ℕ → ℕ → Ω → Set Θ} (T : ℕ) {w₁ : ℕ → ℝ} {θ₁ : Θ} {α : ℝ}
    (hα0 : 0 ≤ α) (hα1 : α < 1)
    (hsep : 0 < Metric.infDist θ₁ Θ₀) (hw₁ : Tendsto w₁ atTop (𝓝 0))
    (hτ_meas : Measurable (repeatedFCSStoppingTime Θ₀ C))
    (hw1_ae : ∀ j : ℕ, ∀ᵐ ω ∂P,
      ∀ θ' ∈ C (T + j * partitionedDelayScale w₁ Θ₀ θ₁)
          (T + (j + 1) * partitionedDelayScale w₁ Θ₀ θ₁) ω,
      ∀ θ'' ∈ C (T + j * partitionedDelayScale w₁ Θ₀ θ₁)
          (T + (j + 1) * partitionedDelayScale w₁ Θ₀ θ₁) ω,
        dist θ' θ'' ≤ w₁ (partitionedDelayScale w₁ Θ₀ θ₁))
    (hcov1 : ∀ j : ℕ,
      P {ω | θ₁ ∉ C (T + j * partitionedDelayScale w₁ Θ₀ θ₁)
          (T + (j + 1) * partitionedDelayScale w₁ Θ₀ θ₁) ω} ≤
        ENNReal.ofReal α)
    (hindep : iIndepSet
      (fun j ↦ {ω | θ₁ ∉ C (T + j * partitionedDelayScale w₁ Θ₀ θ₁)
        (T + (j + 1) * partitionedDelayScale w₁ Θ₀ θ₁) ω}) P) :
    ∫⁻ ω, detectionDelay (repeatedFCSStoppingTime Θ₀ C) T ω ∂P ≤
      ENNReal.ofReal ((3 / (1 - α)) * (partitionedDelayScale w₁ Θ₀ θ₁ : ℝ)) := by
  refine (lintegral_detectionDelay_partitioned_le_div T hα0 hα1 hsep hw₁ hτ_meas hw1_ae hcov1
    hindep).trans (ENNReal.ofReal_le_ofReal ?_)
  have h1α : 0 < 1 - α := sub_pos.mpr hα1
  have hu0 : (0 : ℝ) ≤ partitionedDelayScale w₁ Θ₀ θ₁ := Nat.cast_nonneg _
  rw [div_eq_mul_inv, div_eq_mul_inv, mul_assoc, mul_comm (1 - α)⁻¹, ← mul_assoc]
  exact mul_le_mul_of_nonneg_right (by linarith) (inv_nonneg.mpr h1α.le)

/-- **Real-valued `toReal` partitioned repeated-FCS expected delay (sharp `u / (1 - α)` bound)**:
under the hypotheses of `lintegral_detectionDelay_partitioned_le_div`, the expected delay is
finite and its `.toReal` value is at most `u / (1 - α)`. -/
theorem toReal_lintegral_detectionDelay_partitioned_le_div {P : Measure Ω}
    {Θ₀ : Set Θ} {C : ℕ → ℕ → Ω → Set Θ} (T : ℕ) {w₁ : ℕ → ℝ} {θ₁ : Θ} {α : ℝ}
    (hα0 : 0 ≤ α) (hα1 : α < 1)
    (hsep : 0 < Metric.infDist θ₁ Θ₀) (hw₁ : Tendsto w₁ atTop (𝓝 0))
    (hτ_meas : Measurable (repeatedFCSStoppingTime Θ₀ C))
    (hw1_ae : ∀ j : ℕ, ∀ᵐ ω ∂P,
      ∀ θ' ∈ C (T + j * partitionedDelayScale w₁ Θ₀ θ₁)
          (T + (j + 1) * partitionedDelayScale w₁ Θ₀ θ₁) ω,
      ∀ θ'' ∈ C (T + j * partitionedDelayScale w₁ Θ₀ θ₁)
          (T + (j + 1) * partitionedDelayScale w₁ Θ₀ θ₁) ω,
        dist θ' θ'' ≤ w₁ (partitionedDelayScale w₁ Θ₀ θ₁))
    (hcov1 : ∀ j : ℕ,
      P {ω | θ₁ ∉ C (T + j * partitionedDelayScale w₁ Θ₀ θ₁)
          (T + (j + 1) * partitionedDelayScale w₁ Θ₀ θ₁) ω} ≤
        ENNReal.ofReal α)
    (hindep : iIndepSet
      (fun j ↦ {ω | θ₁ ∉ C (T + j * partitionedDelayScale w₁ Θ₀ θ₁)
        (T + (j + 1) * partitionedDelayScale w₁ Θ₀ θ₁) ω}) P) :
    (∫⁻ ω, detectionDelay (repeatedFCSStoppingTime Θ₀ C) T ω ∂P).toReal ≤
      (partitionedDelayScale w₁ Θ₀ θ₁ : ℝ) / (1 - α) := by
  have hle := lintegral_detectionDelay_partitioned_le_div T hα0 hα1 hsep hw₁ hτ_meas hw1_ae hcov1
    hindep
  have hnonneg : 0 ≤ (partitionedDelayScale w₁ Θ₀ θ₁ : ℝ) / (1 - α) :=
    div_nonneg (Nat.cast_nonneg _) (sub_pos.mpr hα1).le
  simpa only [ENNReal.toReal_ofReal hnonneg] using ENNReal.toReal_mono ENNReal.ofReal_ne_top hle

/-- **Real-valued `toReal` partitioned repeated-FCS expected delay (repaired `(3 / (1 - α)) * u`
inequality)**: under the hypotheses of `lintegral_detectionDelay_partitioned_le_div`, the `.toReal`
expected delay is at most `(3 / (1 - α)) * u`. -/
theorem toReal_lintegral_detectionDelay_partitioned_le_three_div {P : Measure Ω}
    {Θ₀ : Set Θ} {C : ℕ → ℕ → Ω → Set Θ} (T : ℕ) {w₁ : ℕ → ℝ} {θ₁ : Θ} {α : ℝ}
    (hα0 : 0 ≤ α) (hα1 : α < 1)
    (hsep : 0 < Metric.infDist θ₁ Θ₀) (hw₁ : Tendsto w₁ atTop (𝓝 0))
    (hτ_meas : Measurable (repeatedFCSStoppingTime Θ₀ C))
    (hw1_ae : ∀ j : ℕ, ∀ᵐ ω ∂P,
      ∀ θ' ∈ C (T + j * partitionedDelayScale w₁ Θ₀ θ₁)
          (T + (j + 1) * partitionedDelayScale w₁ Θ₀ θ₁) ω,
      ∀ θ'' ∈ C (T + j * partitionedDelayScale w₁ Θ₀ θ₁)
          (T + (j + 1) * partitionedDelayScale w₁ Θ₀ θ₁) ω,
        dist θ' θ'' ≤ w₁ (partitionedDelayScale w₁ Θ₀ θ₁))
    (hcov1 : ∀ j : ℕ,
      P {ω | θ₁ ∉ C (T + j * partitionedDelayScale w₁ Θ₀ θ₁)
          (T + (j + 1) * partitionedDelayScale w₁ Θ₀ θ₁) ω} ≤
        ENNReal.ofReal α)
    (hindep : iIndepSet
      (fun j ↦ {ω | θ₁ ∉ C (T + j * partitionedDelayScale w₁ Θ₀ θ₁)
        (T + (j + 1) * partitionedDelayScale w₁ Θ₀ θ₁) ω}) P) :
    (∫⁻ ω, detectionDelay (repeatedFCSStoppingTime Θ₀ C) T ω ∂P).toReal ≤
      (3 / (1 - α)) * (partitionedDelayScale w₁ Θ₀ θ₁ : ℝ) := by
  have hle := lintegral_detectionDelay_partitioned_le_three_div T hα0 hα1 hsep hw₁ hτ_meas hw1_ae
    hcov1 hindep
  have hnonneg : 0 ≤ (3 / (1 - α)) * (partitionedDelayScale w₁ Θ₀ θ₁ : ℝ) :=
    mul_nonneg (div_nonneg (by norm_num) (sub_pos.mpr hα1).le) (Nat.cast_nonneg _)
  simpa only [ENNReal.toReal_ofReal hnonneg] using ENNReal.toReal_mono ENNReal.ofReal_ne_top hle

end DetectionDelayTheorems

/-! ### Counterexample to `=` in partitioned delay and nontrivial witness -/

section Witnesses

/-- **Counterexample to equality `=` in the partitioned detection delay display**:
on `Ω = ℕ → ℝ`, `Θ = ℝ` with `Θ₀ = {0}`, `θ₀ = 0`, `θ₁ = 2`, `α = 2⁻¹`, `T = 1`, pre-change law
`P₀ = δ_{(0, 0, …)}`, post-change changepoint law `P = δ_{(0, 2, 2, …)}`, prefix filtration `ℱ`,
sample-mean confidence sequences `C m n ω = [xbar m n ω ± 1 / (2 * (n - m))]` (for `m < n`, and
`Set.univ` for `n ≤ m`), and width envelope `w₁ n = 1 / n`: every hypothesis of the partitioned
detection delay theorem (and `IsConditionalConfidenceSequence` under `P₀`) holds with `u = 1`, while
`∫⁻ ω, detectionDelay (repeatedFCSStoppingTime Θ₀ C) 1 ω ∂P = 1 < 6 = (3 / (1 - 2⁻¹)) * 1`. -/
theorem exists_partitioned_detectionDelay_strict_lt :
    Nontrivial (ℕ → ℝ) ∧
      ∃ (ℱ : Filtration ℕ (inferInstance : MeasurableSpace (ℕ → ℝ)))
        (P₀ P : Measure (ℕ → ℝ)) (Θ₀ : Set ℝ) (C : ℕ → ℕ → (ℕ → ℝ) → Set ℝ)
        (w₁ : ℕ → ℝ) (θ₁ : ℝ),
        IsProbabilityMeasure P₀ ∧
        IsProbabilityMeasure P ∧
        (∀ m, IsConditionalConfidenceSequence ℱ P₀ (C m) 0 m (2⁻¹ : ℝ)) ∧
        0 < Metric.infDist θ₁ Θ₀ ∧
        (∀ m, HasWidthEnvelope P (fun k ↦ C m (m + k)) w₁) ∧
        partitionedDelayScale w₁ Θ₀ θ₁ = 1 ∧
        Measurable (repeatedFCSStoppingTime Θ₀ C) ∧
        (∀ j : ℕ, ∀ᵐ ω ∂P,
          ∀ θ' ∈ C (1 + j * partitionedDelayScale w₁ Θ₀ θ₁)
              (1 + (j + 1) * partitionedDelayScale w₁ Θ₀ θ₁) ω,
          ∀ θ'' ∈ C (1 + j * partitionedDelayScale w₁ Θ₀ θ₁)
              (1 + (j + 1) * partitionedDelayScale w₁ Θ₀ θ₁) ω,
            dist θ' θ'' ≤ w₁ (partitionedDelayScale w₁ Θ₀ θ₁)) ∧
        (∀ j : ℕ,
          P {ω | θ₁ ∉ C (1 + j * partitionedDelayScale w₁ Θ₀ θ₁)
              (1 + (j + 1) * partitionedDelayScale w₁ Θ₀ θ₁) ω} ≤
            ENNReal.ofReal (2⁻¹ : ℝ)) ∧
        iIndepSet
          (fun j ↦ {ω | θ₁ ∉ C (1 + j * partitionedDelayScale w₁ Θ₀ θ₁)
            (1 + (j + 1) * partitionedDelayScale w₁ Θ₀ θ₁) ω}) P ∧
        ∫⁻ ω, detectionDelay (repeatedFCSStoppingTime Θ₀ C) 1 ω ∂P = (1 : ℝ≥0∞) ∧
        ∫⁻ ω, detectionDelay (repeatedFCSStoppingTime Θ₀ C) 1 ω ∂P <
          ENNReal.ofReal ((3 / (1 - (2⁻¹ : ℝ))) * (partitionedDelayScale w₁ Θ₀ θ₁ : ℝ)) := by
  let X : ℕ → (ℕ → ℝ) → ℝ := fun k ω ↦ ω k
  have hX_amb (k : ℕ) : Measurable (X k) := measurable_pi_apply k
  let ℱ := prefixFiltration X hX_amb
  let ω₀ : ℕ → ℝ := fun _ ↦ 0
  let ω₁ : ℕ → ℝ := fun k ↦ if k < 1 then 0 else 2
  let P₀ : Measure (ℕ → ℝ) := Measure.dirac ω₀
  let P : Measure (ℕ → ℝ) := Measure.dirac ω₁
  let Θ₀ : Set ℝ := {0}
  let xbar : ℕ → ℕ → (ℕ → ℝ) → ℝ := fun m n ω ↦
    (∑ k ∈ Finset.Ico m n, X k ω) / ((n - m : ℕ) : ℝ)
  let C : ℕ → ℕ → (ℕ → ℝ) → Set ℝ := fun m n ω ↦
    if m < n then
      Set.Icc (xbar m n ω - 1 / (2 * ((n - m : ℕ) : ℝ)))
        (xbar m n ω + 1 / (2 * ((n - m : ℕ) : ℝ)))
    else Set.univ
  let w₁ : ℕ → ℝ := fun n ↦ 1 / (n : ℝ)
  let θ₁ : ℝ := 2
  have hC_meas (m : ℕ) (θ : ℝ) (n : ℕ) : MeasurableSet[ℱ n] {ω | θ ∈ C m n ω} := by
    by_cases hmn : m < n
    · have hxbar_meas : Measurable[ℱ n] (xbar m n) := by
        dsimp only [xbar]
        refine Finset.measurable_sum (Finset.Ico m n) (fun k hk ↦ ?_) |>.div_const _
        exact measurable_prefixFiltration_of_lt X hX_amb (Finset.mem_Ico.mp hk).2
      let r : ℝ := 1 / (2 * ((n - m : ℕ) : ℝ))
      have heq : {ω | θ ∈ C m n ω} =
          {ω | xbar m n ω - r ≤ θ} ∩ {ω | θ ≤ xbar m n ω + r} := by
        ext ω
        simp only [mem_ofPred_eq, mem_inter_iff, C, ite_eq_left hmn, mem_Icc, r]
      rw [heq]
      let _ : MeasurableSpace (ℕ → ℝ) := ℱ n
      exact (measurableSet_le (hxbar_meas.sub_const r) measurable_const).inter
        (measurableSet_le measurable_const (hxbar_meas.add_const r))
    · have huniv : {ω | θ ∈ C m n ω} = Set.univ := by
        ext ω; simp [C, hmn]
      exact huniv ▸ @MeasurableSet.univ (ℕ → ℝ) (ℱ n)
  have hC_cond : ∀ m, IsConditionalConfidenceSequence ℱ P₀ (C m) 0 m (2⁻¹ : ℝ) := fun m ↦ by
    refine ⟨hC_meas m 0, fun A _ ↦ ?_⟩
    have hsub : A ∩ {ω | ∃ n : ℕ, m < n ∧ (0 : ℝ) ∉ C m n ω} ⊆ ({ω₀} : Set (ℕ → ℝ))ᶜ := by
      rintro ω ⟨_, n, hmn, hnot⟩ hEq
      have hω : ω = ω₀ := Set.mem_singleton_iff.mp hEq
      subst hω
      have hx0 : xbar m n ω₀ = 0 := by simp [xbar, X, ω₀]
      have hr0 : (0 : ℝ) ≤ 1 / (2 * ((n - m : ℕ) : ℝ)) := by positivity
      apply hnot
      simp only [C, ite_eq_left hmn, hx0, zero_sub, zero_add, mem_Icc]
      exact ⟨neg_nonpos.mpr hr0, hr0⟩
    have h0 : P₀ (A ∩ {ω | ∃ n : ℕ, m < n ∧ (0 : ℝ) ∉ C m n ω}) = 0 :=
      measure_mono_null hsub (by simp [P₀])
    rw [h0]; exact bot_le
  have hsep : 0 < Metric.infDist θ₁ Θ₀ := by
    rw [Metric.infDist_singleton, Real.dist_eq]
    norm_num [θ₁]
  have hw_ten : Tendsto w₁ atTop (𝓝 0) :=
    tendsto_one_div_atTop_nhds_zero_nat
  have hwidth : ∀ m, HasWidthEnvelope P (fun k ↦ C m (m + k)) w₁ := fun m ↦ by
    refine ⟨fun k hk ↦ Eventually.of_forall fun ω θ' h' θ'' h'' ↦ ?_, hw_ten⟩
    have hmk : m < m + k := by omega
    simp only [C, ite_eq_left hmk, Nat.add_sub_cancel_left, mem_Icc] at h' h''
    have hhalf : 1 / (2 * (k : ℝ)) + 1 / (2 * (k : ℝ)) = 1 / (k : ℝ) := by ring
    rw [Real.dist_eq, abs_le]
    dsimp only [w₁]
    constructor <;> linarith
  have hu : partitionedDelayScale w₁ Θ₀ θ₁ = 1 := by
    have hinf : Metric.infDist θ₁ Θ₀ = 2 := by
      rw [Metric.infDist_singleton, Real.dist_eq]
      norm_num [θ₁]
    have h1_mem : 1 ∈ {n : ℕ | 1 ≤ n ∧ w₁ n < Metric.infDist θ₁ Θ₀} := by
      rw [mem_ofPred_eq, hinf]
      refine ⟨le_rfl, ?_⟩
      dsimp only [w₁]
      norm_num
    refine le_antisymm (Nat.sInf_le h1_mem) (le_csInf ⟨1, h1_mem⟩ fun n hn ↦ hn.1)
  have hτ_meas : Measurable (repeatedFCSStoppingTime Θ₀ C) := by
    refine (isStoppingTime_repeatedFCSStoppingTime (ℱ := ℱ) fun n _ ↦ ?_).measurable'
    have heq : {ω : ℕ → ℝ | repeatedFCSRunningInter Θ₀ C n ω = ∅} =
        ⋃ m ∈ Finset.range n, ⋃ i ∈ Set.Ioc m n, {ω : ℕ → ℝ | (0 : ℝ) ∉ C m i ω} := by
      ext ω
      simp only [mem_ofPred_eq, eq_empty_iff_forall_notMem, mem_repeatedFCSRunningInter_iff,
        Θ₀, mem_singleton_iff, mem_iUnion, Finset.mem_range, mem_Ioc, exists_prop]
      constructor
      · intro h
        by_contra hnot
        push Not at hnot
        exact h 0 ⟨rfl, fun m hm i hmi hin ↦ hnot m hm i ⟨hmi, hin⟩⟩
      · rintro ⟨m, hmn, i, ⟨hmi, hin⟩, hi⟩ θ ⟨rfl, hθ⟩
        exact hi (hθ m hmn i hmi hin)
    rw [heq]
    exact MeasurableSet.biUnion (to_countable _) fun m _ ↦
      MeasurableSet.biUnion (to_countable _) fun i hi ↦ ℱ.mono hi.2 _ (hC_meas m 0 i).compl
  have hw1_ae : ∀ j : ℕ, ∀ᵐ ω ∂P,
      ∀ θ' ∈ C (1 + j * partitionedDelayScale w₁ Θ₀ θ₁)
          (1 + (j + 1) * partitionedDelayScale w₁ Θ₀ θ₁) ω,
      ∀ θ'' ∈ C (1 + j * partitionedDelayScale w₁ Θ₀ θ₁)
          (1 + (j + 1) * partitionedDelayScale w₁ Θ₀ θ₁) ω,
        dist θ' θ'' ≤ w₁ (partitionedDelayScale w₁ Θ₀ θ₁) := fun j ↦ by
    rw [hu]
    exact Eventually.of_forall fun ω θ' h' θ'' h'' ↦ by
      have hlt : 1 + j * 1 < 1 + (j + 1) * 1 := by omega
      have hsub : 1 + (j + 1) * 1 - (1 + j * 1) = 1 := by omega
      dsimp only [C] at h' h''
      rw [ite_eq_left hlt, hsub] at h' h''
      simp only [Nat.cast_one, mul_one, mem_Icc] at h' h''
      rw [Real.dist_eq, abs_le]
      dsimp only [w₁]
      constructor <;> norm_num <;> linarith
  have hP_miss_zero (j : ℕ) :
      P {ω | θ₁ ∉ C (1 + j * partitionedDelayScale w₁ Θ₀ θ₁)
          (1 + (j + 1) * partitionedDelayScale w₁ Θ₀ θ₁) ω} = 0 := by
    rw [hu]
    have hsub_null : {ω | θ₁ ∉ C (1 + j * 1) (1 + (j + 1) * 1) ω} ⊆
        ({ω₁} : Set (ℕ → ℝ))ᶜ := by
      intro ω hnot hEq
      have hω : ω = ω₁ := Set.mem_singleton_iff.mp hEq
      subst hω
      have hlt : 1 + j * 1 < 1 + (j + 1) * 1 := by omega
      have hsub : 1 + (j + 1) * 1 - (1 + j * 1) = 1 := by omega
      have hx : xbar (1 + j * 1) (1 + (j + 1) * 1) ω₁ = 2 := by
        dsimp only [xbar, X]
        rw [show 1 + (j + 1) * 1 = (1 + j * 1) + 1 by omega,
          Finset.sum_Ico_succ_top (by omega), Finset.Ico_self, Finset.sum_empty, zero_add,
          show (1 + j * 1) + 1 - (1 + j * 1) = 1 by omega, Nat.cast_one, div_one]
        simp [ω₁]
      apply hnot
      dsimp only [C]
      rw [ite_eq_left hlt, hx, hsub]
      simp only [Nat.cast_one, mul_one, mem_Icc, θ₁]
      constructor <;> norm_num
    exact measure_mono_null hsub_null (by simp [P])
  have hcov1 (j : ℕ) :
      P {ω | θ₁ ∉ C (1 + j * partitionedDelayScale w₁ Θ₀ θ₁)
          (1 + (j + 1) * partitionedDelayScale w₁ Θ₀ θ₁) ω} ≤ ENNReal.ofReal (2⁻¹ : ℝ) := by
    rw [hP_miss_zero j]; exact bot_le
  have hindep :
      iIndepSet
        (fun j ↦ {ω | θ₁ ∉ C (1 + j * partitionedDelayScale w₁ Θ₀ θ₁)
          (1 + (j + 1) * partitionedDelayScale w₁ Θ₀ θ₁) ω}) P := by
    have hmeas_set : ∀ j : ℕ,
        MeasurableSet {ω | θ₁ ∉ C (1 + j * partitionedDelayScale w₁ Θ₀ θ₁)
          (1 + (j + 1) * partitionedDelayScale w₁ Θ₀ θ₁) ω} := fun j ↦
      ℱ.le _ _ (hC_meas (1 + j * partitionedDelayScale w₁ Θ₀ θ₁) θ₁
        (1 + (j + 1) * partitionedDelayScale w₁ Θ₀ θ₁)).compl
    rw [iIndepSet_iff_meas_biInter hmeas_set]
    intro S
    by_cases hS : S = ∅
    · subst hS; simp
    · obtain ⟨j₀, hj₀⟩ := Finset.nonempty_iff_ne_empty.mpr hS
      have hlhs : P (⋂ j ∈ S, {ω | θ₁ ∉ C (1 + j * partitionedDelayScale w₁ Θ₀ θ₁)
          (1 + (j + 1) * partitionedDelayScale w₁ Θ₀ θ₁) ω}) = 0 :=
        le_antisymm ((measure_mono (Set.biInter_subset_of_mem hj₀)).trans_eq (hP_miss_zero j₀))
          bot_le
      have hrhs : (∏ j ∈ S, P {ω | θ₁ ∉ C (1 + j * partitionedDelayScale w₁ Θ₀ θ₁)
          (1 + (j + 1) * partitionedDelayScale w₁ Θ₀ θ₁) ω}) = 0 :=
        Finset.prod_eq_zero hj₀ (hP_miss_zero j₀)
      rw [hlhs, hrhs]
  have hτ_ω₁ : repeatedFCSStoppingTime Θ₀ C ω₁ = ((2 : ℕ) : WithTop ℕ) := by
    have h1_lt : ((1 : ℕ) : WithTop ℕ) < repeatedFCSStoppingTime Θ₀ C ω₁ := by
      rw [lt_repeatedFCSStoppingTime_iff]
      intro _
      refine ⟨0, mem_repeatedFCSRunningInter_iff.mpr ⟨mem_singleton 0, fun m hm1 i hmi hi1 ↦ ?_⟩⟩
      obtain rfl : m = 0 := by omega
      obtain rfl : i = 1 := by omega
      have hx0 : xbar 0 1 ω₁ = 0 := by
        dsimp only [xbar, X]
        rw [Finset.sum_Ico_succ_top (by omega), Finset.Ico_self, Finset.sum_empty, zero_add]
        simp [ω₁]
      simp only [C, show (0 : ℕ) < 1 by omega, ↓reduceIte, hx0, mem_Icc]
      constructor <;> norm_num
    have h2_le : ((2 : ℕ) : WithTop ℕ) ≤ repeatedFCSStoppingTime Θ₀ C ω₁ := by
      cases hτ : repeatedFCSStoppingTime Θ₀ C ω₁ with
      | top => exact le_top
      | coe k =>
        rw [hτ] at h1_lt
        exact WithTop.coe_le_coe.mpr (WithTop.coe_lt_coe.mp h1_lt)
    have hle_2 : repeatedFCSStoppingTime Θ₀ C ω₁ ≤ ((2 : ℕ) : WithTop ℕ) := by
      rw [repeatedFCSStoppingTime_le_iff]
      refine ⟨by omega, eq_empty_iff_forall_notMem.mpr fun θ hθ ↦ ?_⟩
      rw [mem_repeatedFCSRunningInter_iff] at hθ
      have h0 : θ ∈ Θ₀ := hθ.1
      have h2 : θ ∈ C 1 2 ω₁ := hθ.2 1 (by omega) 2 (by omega) le_rfl
      have hx1 : xbar 1 2 ω₁ = 2 := by
        dsimp only [xbar, X]
        rw [Finset.sum_Ico_succ_top (by omega), Finset.Ico_self, Finset.sum_empty, zero_add]
        simp [ω₁]
      simp only [Θ₀, mem_singleton_iff] at h0
      simp only [C, show (1 : ℕ) < 2 by omega, ↓reduceIte, hx1, mem_Icc] at h2
      linarith
    exact le_antisymm hle_2 h2_le
  have hdel : ∫⁻ ω, detectionDelay (repeatedFCSStoppingTime Θ₀ C) 1 ω ∂P = (1 : ℝ≥0∞) := by
    dsimp only [P]
    rw [lintegral_dirac, detectionDelay_coe hτ_ω₁]
    norm_num
  have hlt : (1 : ℝ≥0∞) < ENNReal.ofReal ((3 / (1 - (2⁻¹ : ℝ))) * (1 : ℕ)) := by
    rw [← ENNReal.ofReal_one]
    exact (ENNReal.ofReal_lt_ofReal_iff (by norm_num)).mpr (by norm_num)
  exact ⟨⟨⟨fun _ ↦ 0, fun _ ↦ 1, fun h ↦ by simpa using congrFun h 0⟩⟩,
    ℱ, P₀, P, Θ₀, C, w₁, θ₁, inferInstance, inferInstance, hC_cond, hsep, hwidth, hu, hτ_meas,
    hw1_ae, hcov1, hindep, hdel, by rwa [hdel, hu]⟩

/-- **Counterexample to naive geometric `k₀`-tail algebra**: at `α = 1023 / 1024 ∈ (0, 1)` and
`k₀ = Nat.ceil (Real.log (1 / (1 - α)) / Real.log (1 / α))`, the geometric series
`∑' k : ℕ, α ^ (k₀ + k) / (1 - α)` equals `α ^ k₀ / (1 - α) ^ 2` (strictly greater than
`α ^ k₀ / (1 - α)`), and even the underestimated expression `k₀ + α ^ k₀ / (1 - α)` strictly
exceeds `3 / (1 - α)`. -/
theorem exists_alpha_k0_tail_exceeds_three_div :
    ∃ α ∈ Set.Ioo (0 : ℝ) 1,
      let k₀ : ℕ := Nat.ceil (Real.log (1 / (1 - α)) / Real.log (1 / α))
      α ^ k₀ / (1 - α) < ∑' k : ℕ, α ^ (k₀ + k) / (1 - α) ∧
        3 / (1 - α) < (k₀ : ℝ) + α ^ k₀ / (1 - α) := by
  refine ⟨1023 / 1024, ⟨by norm_num, by norm_num⟩, ?_⟩
  intro k₀
  have hα0 : (0 : ℝ) < 1023 / 1024 := by norm_num
  have h1α : (1 : ℝ) - 1023 / 1024 = 1 / 1024 := by norm_num
  have hlog2 : (1 / 2 : ℝ) ≤ Real.log 2 := by
    linarith [Real.one_sub_inv_le_log_of_pos (by norm_num : (0 : ℝ) < 2)]
  have hlog_num : 5 ≤ Real.log (1 / (1 - (1023 / 1024 : ℝ))) := by
    rw [h1α, show (1 : ℝ) / (1 / 1024) = (2 : ℝ) ^ (10 : ℕ) by norm_num, Real.log_pow]
    norm_num
    linarith
  have hlog_den_pos : 0 < Real.log (1 / (1023 / 1024 : ℝ)) :=
    Real.log_pos (by norm_num)
  have hlog_den_le : Real.log (1 / (1023 / 1024 : ℝ)) ≤ 1 / 1023 := by
    have h1 := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 1 / (1023 / 1024) by norm_num)
    linarith
  have hratio : (3072 : ℝ) < Real.log (1 / (1 - (1023 / 1024 : ℝ))) /
      Real.log (1 / (1023 / 1024 : ℝ)) := by
    rw [lt_div_iff₀ hlog_den_pos]
    have hmul : 3072 * Real.log (1 / (1023 / 1024 : ℝ)) ≤ 3072 * (1 / 1023) :=
      mul_le_mul_of_nonneg_left hlog_den_le (by norm_num)
    linarith
  have hk₀_gt : (3072 : ℝ) < k₀ := hratio.trans_le (Nat.le_ceil _)
  have htsum : ∑' k : ℕ, (1023 / 1024 : ℝ) ^ (k₀ + k) / (1 - 1023 / 1024) =
      (1023 / 1024 : ℝ) ^ k₀ / (1 - 1023 / 1024) ^ 2 := by
    have hrew : (fun k : ℕ ↦ (1023 / 1024 : ℝ) ^ (k₀ + k) / (1 - 1023 / 1024)) =
        fun k : ℕ ↦ ((1023 / 1024 : ℝ) ^ k₀ / (1 - 1023 / 1024)) * (1023 / 1024 : ℝ) ^ k := by
      ext k; rw [pow_add]; ring
    rw [hrew, tsum_mul_left, tsum_geometric_of_lt_one hα0.le (by norm_num)]
    ring
  refine ⟨?_, ?_⟩
  · rw [htsum, h1α]
    have hpow_pos : (0 : ℝ) < (1023 / 1024 : ℝ) ^ k₀ := pow_pos hα0 k₀
    have hrew1 : (1023 / 1024 : ℝ) ^ k₀ / (1 / 1024 : ℝ) =
        1024 * (1023 / 1024 : ℝ) ^ k₀ := by ring
    have hrew2 : (1023 / 1024 : ℝ) ^ k₀ / (1 / 1024 : ℝ) ^ 2 =
        1048576 * (1023 / 1024 : ℝ) ^ k₀ := by ring
    rw [hrew1, hrew2]
    linarith
  · have hpow_nn : (0 : ℝ) ≤ (1023 / 1024 : ℝ) ^ k₀ / (1 - 1023 / 1024) := by
      rw [h1α]; positivity
    have h3eq : (3 : ℝ) / (1 - 1023 / 1024) = 3072 := by norm_num
    linarith

/-- **Non-degenerate infinite-horizon witness for blockwise detection-delay bounds**: on
`Ω = ℕ → Bool` under the product probability measure `P` with pre-change (`< T`, `T = 2`) fair
Bernoulli `(1 / 2)` coordinates and post-change (`≥ T`) biased Bernoulli `(3 / 4)` coordinates
(`θ₀ = 0`, `θ₁ = 4`, `Θ₀ = [-1, 1]`), block confidence sets `C m n ω` formed from
single-coordinate blocks at `n = m + 1` satisfy all hypotheses of both the non-partitioned and
partitioned detection delay theorems simultaneously (`u = 1`, `α = 2⁻¹`), with nonconstant
pre-change coverage event `ℰ = {ω | ω 1 = false}` (`P ℰ = 1 / 2`) and finite detection delay
bounds `≤ 2` and `≤ 6`. -/
theorem exists_nontrivial_detectionDelay_witness :
    Nontrivial (ℕ → Bool) ∧
      ∃ (P : Measure (ℕ → Bool)) (Θ₀ : Set ℝ) (C : ℕ → ℕ → (ℕ → Bool) → Set ℝ)
        (w₀ : ℝ) (w₁ : ℕ → ℝ) (θ₀ θ₁ : ℝ) (ℰ : Set (ℕ → Bool)),
        IsProbabilityMeasure P ∧
        w₀ < dist θ₀ θ₁ ∧
        0 < Metric.infDist θ₁ Θ₀ ∧
        Tendsto w₁ atTop (𝓝 0) ∧
        MeasurableSet ℰ ∧
        P ℰ ≠ 0 ∧
        ℰ ⊆ {ω | θ₀ ∈ C 0 2 ω} ∧
        (∀ᵐ ω ∂P, ∀ θ' ∈ C 0 2 ω, ∀ θ'' ∈ C 0 2 ω, dist θ' θ'' ≤ w₀) ∧
        (∀ j : ℕ, ∀ᵐ ω ∂P,
          ∀ θ' ∈ C (2 + j * nonPartitionedDelayScale w₀ w₁ θ₀ θ₁)
              (2 + (j + 1) * nonPartitionedDelayScale w₀ w₁ θ₀ θ₁) ω,
          ∀ θ'' ∈ C (2 + j * nonPartitionedDelayScale w₀ w₁ θ₀ θ₁)
              (2 + (j + 1) * nonPartitionedDelayScale w₀ w₁ θ₀ θ₁) ω,
            dist θ' θ'' ≤ w₁ (nonPartitionedDelayScale w₀ w₁ θ₀ θ₁)) ∧
        (∀ j : ℕ,
          P {ω | θ₁ ∉ C (2 + j * nonPartitionedDelayScale w₀ w₁ θ₀ θ₁)
              (2 + (j + 1) * nonPartitionedDelayScale w₀ w₁ θ₀ θ₁) ω} ≤
            ENNReal.ofReal (2⁻¹ : ℝ)) ∧
        iIndepSet
          (Option.elim · ℰ fun j ↦
            {ω | θ₁ ∉ C (2 + j * nonPartitionedDelayScale w₀ w₁ θ₀ θ₁)
              (2 + (j + 1) * nonPartitionedDelayScale w₀ w₁ θ₀ θ₁) ω}) P ∧
        ∫⁻ ω, detectionDelay (nonPartitionedFCSStoppingTime C) 2 ω ∂(P[|ℰ]) ≤
          ENNReal.ofReal ((3 / (1 - (2⁻¹ : ℝ))) *
            (nonPartitionedDelayScale w₀ w₁ θ₀ θ₁ : ℝ)) ∧
        ∫⁻ ω, detectionDelay (repeatedFCSStoppingTime Θ₀ C) 2 ω ∂P ≤
          ENNReal.ofReal ((3 / (1 - (2⁻¹ : ℝ))) *
            (partitionedDelayScale w₁ Θ₀ θ₁ : ℝ)) := by
  let ν₀ : Measure Bool := bernoulliMeasure true false ⟨2⁻¹, by constructor <;> norm_num⟩
  let ν₁ : Measure Bool := bernoulliMeasure true false ⟨3 / 4, by constructor <;> norm_num⟩
  let μ : ℕ → Measure Bool := fun n ↦ if n < 2 then ν₀ else ν₁
  let P : Measure (ℕ → Bool) := Measure.infinitePi μ
  let Θ₀ : Set ℝ := Set.Icc (-1 : ℝ) 1
  let θ₀ : ℝ := 0
  let θ₁ : ℝ := 4
  let w₀ : ℝ := 2
  let w₁ : ℕ → ℝ := fun n ↦ 1 / (n + 1 : ℝ)
  let C (m n : ℕ) (ω : ℕ → Bool) : Set ℝ :=
    if n < 2 then Set.Icc (-1 : ℝ) 5
    else if n = 2 ∧ m = 0 then
      if ω 1 = false then Set.Icc (-1 : ℝ) 1 else Set.Icc (3 : ℝ) 5
    else if n = m + 1 then
      if ω (m + 1) = true then Set.Icc (3.5 : ℝ) 4 else Set.Icc (-0.5 : ℝ) 0
    else Set.Icc (-1 : ℝ) 5
  let ℰ : Set (ℕ → Bool) := {ω | ω 1 = false}
  have hw₀ : w₀ < dist θ₀ θ₁ := by
    rw [Real.dist_eq]
    norm_num [w₀, θ₀, θ₁]
  have hsep : 0 < Metric.infDist θ₁ Θ₀ := by
    have hclosed : IsClosed Θ₀ := isClosed_Icc
    exact (hclosed.notMem_iff_infDist_pos ⟨0, by norm_num [Θ₀]⟩).mp (by norm_num [Θ₀, θ₁])
  have hw₁ : Tendsto w₁ atTop (𝓝 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat
  have hu_nonpart : nonPartitionedDelayScale w₀ w₁ θ₀ θ₁ = 1 := by
    have hdist : dist θ₀ θ₁ = 4 := by
      rw [Real.dist_eq]; norm_num [θ₀, θ₁]
    have h1_mem : 1 ∈ {n : ℕ | 1 ≤ n ∧ w₀ + w₁ n < dist θ₀ θ₁} := by
      rw [mem_ofPred_eq, hdist]
      refine ⟨le_rfl, ?_⟩
      dsimp only [w₀, w₁]
      norm_num
    refine le_antisymm (Nat.sInf_le h1_mem) (le_csInf ⟨1, h1_mem⟩ fun n hn ↦ hn.1)
  have hu_part : partitionedDelayScale w₁ Θ₀ θ₁ = 1 := by
    have hinf_pos : 1 ≤ Metric.infDist θ₁ Θ₀ := by
      rw [Metric.le_infDist ⟨0, by norm_num [Θ₀]⟩]
      intro y hy
      rw [mem_Icc] at hy
      rw [Real.dist_eq]
      have : 3 ≤ |θ₁ - y| := by
        rw [abs_of_nonneg (by norm_num [θ₁]; linarith)]
        norm_num [θ₁]
        linarith
      linarith
    have h1_mem : 1 ∈ {n : ℕ | 1 ≤ n ∧ w₁ n < Metric.infDist θ₁ Θ₀} := by
      rw [mem_ofPred_eq]
      refine ⟨le_rfl, lt_of_lt_of_le (by dsimp only [w₁]; norm_num) hinf_pos⟩
    refine le_antisymm (Nat.sInf_le h1_mem) (le_csInf ⟨1, h1_mem⟩ fun n hn ↦ hn.1)
  have hℰ_meas : MeasurableSet ℰ :=
    measurableSet_eq_fun (measurable_pi_apply 1) measurable_const
  have hPℰ : P ℰ = ENNReal.ofReal (2⁻¹ : ℝ) := by
    have hfib : ℰ = (fun ω : ℕ → Bool ↦ ω 1) ⁻¹' {false} := rfl
    rw [hfib, ← Measure.map_apply (measurable_pi_apply 1) (measurableSet_singleton false),
      Measure.infinitePi_map_eval]
    simp only [μ, show 1 < 2 by omega, ↓reduceIte, ν₀]
    rw [bernoulliMeasure_apply_of_notMem_of_mem _ (measurableSet_singleton false) (by simp) rfl]
    rw [← ENNReal.ofReal_coe_nnreal, ENNReal.ofReal_eq_ofReal_iff (by positivity) (by norm_num)]
    simp [unitInterval.coe_symm_eq]
    norm_num
  have hPℰ_ne : P ℰ ≠ 0 := by
    rw [hPℰ]
    exact (ENNReal.ofReal_pos.mpr (by norm_num)).ne'
  have hℰ_sub : ℰ ⊆ {ω | θ₀ ∈ C 0 2 ω} := by
    intro ω hω
    change ω 1 = false at hω
    simp [C, hω, θ₀]
  have hw0_ae : ∀ᵐ ω ∂P, ∀ θ' ∈ C 0 2 ω, ∀ θ'' ∈ C 0 2 ω, dist θ' θ'' ≤ w₀ := by
    refine Eventually.of_forall fun ω θ' h' θ'' h'' ↦ ?_
    have hC02 : C 0 2 ω = if ω 1 = false then Set.Icc (-1 : ℝ) 1 else Set.Icc (3 : ℝ) 5 := by
      simp [C]
    rw [hC02] at h' h''
    cases h1 : ω 1
    · simp only [h1, ↓reduceIte, mem_Icc] at h' h''
      rw [Real.dist_eq, abs_le]
      dsimp only [w₀]
      constructor <;> linarith
    · have hfalse : (true = false) = False := by decide
      simp only [h1, hfalse, ↓reduceIte, mem_Icc] at h' h''
      rw [Real.dist_eq, abs_le]
      dsimp only [w₀]
      constructor <;> linarith
  have hw1_ae_gen (u : ℕ) (hu : u = 1) (j : ℕ) : ∀ᵐ ω ∂P,
      ∀ θ' ∈ C (2 + j * u) (2 + (j + 1) * u) ω,
      ∀ θ'' ∈ C (2 + j * u) (2 + (j + 1) * u) ω, dist θ' θ'' ≤ w₁ u := by
    subst hu
    refine Eventually.of_forall fun ω θ' h' θ'' h'' ↦ ?_
    have hC_block : C (2 + j * 1) (2 + (j + 1) * 1) ω =
        if ω (2 + j * 1 + 1) = true then Set.Icc (3.5 : ℝ) 4 else Set.Icc (-0.5 : ℝ) 0 := by
      dsimp only [C]
      rw [ite_eq_right_iff.mpr (by intro h; omega), ite_eq_right_iff.mpr (by intro h; omega),
        ite_eq_left_iff.mpr (by intro h; omega)]
    rw [hC_block] at h' h''
    cases hval : ω (2 + j * 1 + 1)
    · simp only [hval, Bool.false_eq_true, ↓reduceIte, mem_Icc] at h' h''
      rw [Real.dist_eq, abs_le]
      dsimp only [w₁]
      constructor <;> norm_num <;> linarith
    · simp only [hval, ↓reduceIte, mem_Icc] at h' h''
      rw [Real.dist_eq, abs_le]
      dsimp only [w₁]
      constructor <;> norm_num <;> linarith
  have hmiscov_eq (j : ℕ) :
      {ω : ℕ → Bool | θ₁ ∉ C (2 + j * 1) (2 + (j + 1) * 1) ω} =
        {ω : ℕ → Bool | ω (j + 3) = false} := by
    ext ω
    have hC_block : C (2 + j * 1) (2 + (j + 1) * 1) ω =
        if ω (j + 3) = true then Set.Icc (3.5 : ℝ) 4 else Set.Icc (-0.5 : ℝ) 0 := by
      dsimp only [C]
      rw [ite_eq_right_iff.mpr (by intro h; omega), ite_eq_right_iff.mpr (by intro h; omega),
        ite_eq_left_iff.mpr (by intro h; omega), show 2 + j * 1 + 1 = j + 3 by omega]
    simp only [mem_ofPred_eq, hC_block]
    cases ω (j + 3)
    · simp [θ₁]
    · simp [θ₁]; norm_num
  have hcov1_1 (j : ℕ) :
      P {ω | θ₁ ∉ C (2 + j * 1) (2 + (j + 1) * 1) ω} ≤ ENNReal.ofReal (2⁻¹ : ℝ) := by
    rw [hmiscov_eq j]
    have hfib : {ω : ℕ → Bool | ω (j + 3) = false} =
        (fun ω : ℕ → Bool ↦ ω (j + 3)) ⁻¹' {false} := rfl
    rw [hfib, ← Measure.map_apply (measurable_pi_apply (j + 3)) (measurableSet_singleton false),
      Measure.infinitePi_map_eval]
    simp only [μ, show ¬ (j + 3 < 2) by omega, ↓reduceIte, ν₁]
    rw [bernoulliMeasure_apply_of_notMem_of_mem _ (measurableSet_singleton false) (by simp) rfl]
    rw [← ENNReal.ofReal_coe_nnreal]
    refine ENNReal.ofReal_le_ofReal ?_
    simp [unitInterval.coe_symm_eq]
    norm_num
  have hindep_coord : iIndepFun (fun i (ω : ℕ → Bool) ↦ ω i) P :=
    iIndepFun_infinitePi (X := fun _ b ↦ b) (fun _ ↦ measurable_id)
  let idx : Option ℕ → ℕ := fun o ↦ o.elim 1 (· + 3)
  have hidx_inj : Function.Injective idx := by
    intro a b hab
    rcases a with _ | a <;> rcases b with _ | b
    · rfl
    · simp only [idx, Option.elim_none, Option.elim_some] at hab
      exact absurd hab (by omega)
    · simp only [idx, Option.elim_some, Option.elim_none] at hab
      exact absurd hab (by omega)
    · simp only [idx, Option.elim_some] at hab
      congr 1; omega
  have hindep_1 : iIndepSet
      (Option.elim · ℰ fun j ↦ {ω | θ₁ ∉ C (2 + j * 1) (2 + (j + 1) * 1) ω}) P := by
    have hfun : iIndepFun (fun i ω ↦ ω (idx i)) P := hindep_coord.precomp hidx_inj
    have hseq :
        (Option.elim · ℰ fun j ↦ {ω | θ₁ ∉ C (2 + j * 1) (2 + (j + 1) * 1) ω}) =
          fun i ↦ (fun ω ↦ ω (idx i)) ⁻¹' {false} := by
      ext i ω
      rcases i with _ | j
      · rfl
      · rw [Option.elim_some, hmiscov_eq j]
        rfl
    rw [hseq, iIndepSet_iff_meas_biInter (fun i ↦
      (measurable_pi_apply (idx i)) (measurableSet_singleton false))]
    intro S
    exact hfun.meas_biInter fun i _ ↦ ⟨{false}, measurableSet_singleton false, rfl⟩
  have hindep_nonpart : iIndepSet
      (Option.elim · ℰ fun j ↦
        {ω | θ₁ ∉ C (2 + j * nonPartitionedDelayScale w₀ w₁ θ₀ θ₁)
          (2 + (j + 1) * nonPartitionedDelayScale w₀ w₁ θ₀ θ₁) ω}) P := by
    simpa only [hu_nonpart] using hindep_1
  have hindep_part : iIndepSet
      (fun j ↦
        {ω | θ₁ ∉ C (2 + j * partitionedDelayScale w₁ Θ₀ θ₁)
          (2 + (j + 1) * partitionedDelayScale w₁ Θ₀ θ₁) ω}) P := by
    rw [iIndepSet_iff_meas_biInter (fun j ↦ by
      rw [hu_part, hmiscov_eq j]
      exact measurableSet_eq_fun (measurable_pi_apply (j + 3)) measurable_const)]
    intro S
    have hlhs :
        (⋂ i ∈ S.image some, i.elim ℰ fun j ↦ {ω | θ₁ ∉ C (2 + j * 1) (2 + (j + 1) * 1) ω}) =
          ⋂ j ∈ S, {ω | θ₁ ∉ C (2 + j * partitionedDelayScale w₁ Θ₀ θ₁)
            (2 + (j + 1) * partitionedDelayScale w₁ Θ₀ θ₁) ω} := by
      ext ω
      simp [hu_part]
    have hrhs :
        (∏ i ∈ S.image some,
          P (i.elim ℰ fun j ↦ {ω | θ₁ ∉ C (2 + j * 1) (2 + (j + 1) * 1) ω})) =
          ∏ j ∈ S, P {ω | θ₁ ∉ C (2 + j * partitionedDelayScale w₁ Θ₀ θ₁)
            (2 + (j + 1) * partitionedDelayScale w₁ Θ₀ θ₁) ω} := by
      rw [Finset.prod_image (fun a _ b _ h ↦ Option.some.inj h)]
      simp [hu_part]
    rw [← hlhs, ← hrhs]
    exact hindep_1.meas_biInter (S.image some)
  have hτ_meas (A₀ : Set ℝ) : Measurable (repeatedFCSStoppingTime A₀ C) := by
    let ℱ : Filtration ℕ (inferInstance : MeasurableSpace (ℕ → Bool)) := ⊤
    refine (isStoppingTime_repeatedFCSStoppingTime (ℱ := ℱ) fun n _ ↦ ?_).measurable'
    change MeasurableSet {ω : ℕ → Bool | repeatedFCSRunningInter A₀ C n ω = ∅}
    have heq : {ω : ℕ → Bool | repeatedFCSRunningInter A₀ C n ω = ∅} =
        ((fun (ω : ℕ → Bool) (k : Fin (n + 1)) ↦ ω k.1) ⁻¹'
          {v : Fin (n + 1) → Bool |
            repeatedFCSRunningInter A₀ C n (fun i ↦ if h : i < n + 1 then v ⟨i, h⟩ else false) =
              ∅}) := by
      ext ω
      simp only [mem_preimage, mem_ofPred_eq]
      have hset : ∀ m < n, ∀ i, m < i → i ≤ n →
          C m i ω = C m i (fun k ↦ if h : k < n + 1 then ω k else false) := by
        intro m hmn i hmi hin
        dsimp only [C]
        by_cases h1 : i < 2
        · simp [h1]
        · by_cases h2 : i = 2 ∧ m = 0
          · simp [h2, show 1 < n + 1 by omega]
          · by_cases h3 : i = m + 1
            · subst h3
              simp only [h1, h2, ↓reduceIte]
              have hlt : m + 1 < n + 1 := by omega
              simp [hlt]
            · simp [h1, h2, h3]
      have hrun : repeatedFCSRunningInter A₀ C n ω =
          repeatedFCSRunningInter A₀ C n
            (fun k ↦ if h : k < n + 1 then ω k else false) := by
        ext θ
        simp only [mem_repeatedFCSRunningInter_iff]
        refine and_congr_right fun _ ↦
          forall₂_congr fun m hm ↦ forall₃_congr fun i hmi hin ↦ ?_
        rw [hset m hm i hmi hin]
      rw [hrun]
    rw [heq]
    exact (MeasurableSet.of_discrete).preimage (by fun_prop)
  have hτ_nonpart_meas : Measurable (nonPartitionedFCSStoppingTime C) := hτ_meas Set.univ
  have hτ_part_meas : Measurable (repeatedFCSStoppingTime Θ₀ C) := hτ_meas Θ₀
  have hbound_nonpart :
      ∫⁻ ω, detectionDelay (nonPartitionedFCSStoppingTime C) 2 ω ∂(P[|ℰ]) ≤
        ENNReal.ofReal ((3 / (1 - (2⁻¹ : ℝ))) * (nonPartitionedDelayScale w₀ w₁ θ₀ θ₁ : ℝ)) :=
    lintegral_detectionDelay_cond_le_three_div (by omega) (by norm_num) (by norm_num) hw₀ hw₁
      hτ_nonpart_meas hℰ_meas hPℰ_ne hℰ_sub hw0_ae
      (fun j ↦ by simpa only [hu_nonpart] using hw1_ae_gen 1 rfl j)
      (fun j ↦ by simpa only [hu_nonpart] using hcov1_1 j) hindep_nonpart
  have hbound_part :
      ∫⁻ ω, detectionDelay (repeatedFCSStoppingTime Θ₀ C) 2 ω ∂P ≤
        ENNReal.ofReal ((3 / (1 - (2⁻¹ : ℝ))) * (partitionedDelayScale w₁ Θ₀ θ₁ : ℝ)) :=
    lintegral_detectionDelay_partitioned_le_three_div 2 (by norm_num) (by norm_num) hsep hw₁
      hτ_part_meas (fun j ↦ by simpa only [hu_part] using hw1_ae_gen 1 rfl j)
      (fun j ↦ by simpa only [hu_part] using hcov1_1 j) hindep_part
  exact ⟨⟨⟨fun _ ↦ true, fun _ ↦ false, fun h ↦ by simpa using congrFun h 0⟩⟩,
    P, Θ₀, C, w₀, w₁, θ₀, θ₁, ℰ, inferInstance, hw₀, hsep, hw₁, hℰ_meas, hPℰ_ne, hℰ_sub,
    hw0_ae, fun j ↦ by simpa only [hu_nonpart] using hw1_ae_gen 1 rfl j,
    fun j ↦ by simpa only [hu_nonpart] using hcov1_1 j, hindep_nonpart, hbound_nonpart,
    hbound_part⟩

end Witnesses

end Papers.arxiv_2309_09111
